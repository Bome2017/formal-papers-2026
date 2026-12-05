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

public import Papers.arxiv_2605_05944.AcceleratedDescent

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Positivity

/-!
# Accelerated Convex Composite Convergence: Smooth Case and Unconstrained Reduction

This module formalizes the Section 5.2 convergence analysis of the adaptive accelerated proximal
gradient method of Wang and Yurtsever (`arXiv:2605.05944v1`) for convex `L`-smooth composite
optimization `F(x) = f(x) + h(x)` under bounded mirror iterates and `η > √2 * D / 2`, together
with the unconstrained `h = 0` reduction of Remark `rmk:nc-alg2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_05944.accAdaProx_smooth_pointwise`: pointwise telescoping inequalities for
  the convex `L`-smooth accelerated method.
* `Papers.arxiv_2605_05944.accSmoothConst`, `Papers.arxiv_2605_05944.accSmoothConst_pos`:
  explicit problem-dependent constant and its positivity for the accelerated smooth bounds.
* `Papers.arxiv_2605_05944.accAdaProx_stoch_convex_smooth_rate`: expected last-iterate
  `O((1 + log(1 + σ t^{3/2})) / t^2 + σ log(1 + σ t^{3/2}) / √t)` convergence rate valid for all
  `t ≥ 1`.
* `Papers.arxiv_2605_05944.accAdaProx_det_convex_smooth_rate`: deterministic `O(1 / t^2)`
  convergence corollary without probability-space hypotheses.
* `Papers.arxiv_2605_05944.accAdaProxZ_succ_zero_reg`,
  `Papers.arxiv_2605_05944.accAdaProxGradMap_zero_reg`,
  `Papers.arxiv_2605_05944.accAdaProxScale_sq_zero_reg`,
  `Papers.arxiv_2605_05944.accAdaProxScale_sq_le_of_sum_grad_sq_le`: unconstrained `h = 0`
  identities and `O(t^2)` scale growth under square-summable gradients.

## Source correspondence

Read against `main.tex` (`arXiv:2605.05944v1`):

* `\label{thm:smooth-acc}` (`main.tex:1276-1361`): `accAdaProx_smooth_pointwise`, `accSmoothConst`,
  `accAdaProx_stoch_convex_smooth_rate`.
* `\label{cor:smooth-acc-deter}` (`main.tex:1364-1369`): `accAdaProx_det_convex_smooth_rate`.
* `\label{rmk:nc-alg2}` (`main.tex:1371-1377`): `accAdaProxZ_succ_zero_reg`,
  `accAdaProxGradMap_zero_reg`, `accAdaProxScale_sq_zero_reg`,
  `accAdaProxScale_sq_le_of_sum_grad_sq_le`.

## Formalization Notes

* Unused stochastic assumption in `\label{cor:smooth-acc-deter}` (`main.tex:1365`, cf. Table 1 at
  `main.tex:174`): the deterministic corollary is proved purely deterministically without
  probability-space or stochastic-oracle hypotheses.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_05944

section AcceleratedSmooth

private lemma sqrt_add_le_add_sqrt_acc_sm {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
  have hsq : (Real.sqrt (u + v)) ^ 2 ≤ (Real.sqrt u + Real.sqrt v) ^ 2 := by
    rw [Real.sq_sqrt (by linarith), add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
    nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma log_two_ge_half_acc_sm : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at this; linarith

private lemma acc_smooth_r_bound {rad C R Clog : ℝ} (hrad : 0 ≤ rad) (hC : 0 ≤ C) (hR : 0 ≤ R)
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
        linarith [log_two_ge_half_acc_sm,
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

/-- Closed-form problem-dependent constant in the accelerated convex `L`-smooth convergence rates,
depending strictly on `(L, γ, η, D)`. -/
def accSmoothConst (L γ η D : ℝ) : ℝ :=
  let ρ := 1 - D ^ 2 / (2 * η ^ 2)
  let A₀ := 2 * L * (η ^ 2 + D ^ 2) / (γ * η * ρ)
  let B₀ := Real.sqrt (8 * (η ^ 2 + D ^ 2)) / (γ * η * ρ)
  let K := max (max A₀ B₀) 1
  let CS := γ * (K * (1 + Real.exp 1 * Real.log K) + 2 / ρ)
  let CL := max (L * (η ^ 2 + D ^ 2) * Real.log (L * η / γ) + L * D ^ 2 / 2) 0
  let rad := Real.sqrt (8 * (η ^ 2 + D ^ 2))
  let C := Real.sqrt (Real.log (CS / γ))
  4 * max (D ^ 2 / (2 * η) * CS + CL + rad * (C + 1))
    (D ^ 2 / (2 * η) * CS + rad * (2 * C + 3))

theorem accSmoothConst_def (L γ η D : ℝ) :
    accSmoothConst L γ η D =
      let ρ := 1 - D ^ 2 / (2 * η ^ 2)
      let A₀ := 2 * L * (η ^ 2 + D ^ 2) / (γ * η * ρ)
      let B₀ := Real.sqrt (8 * (η ^ 2 + D ^ 2)) / (γ * η * ρ)
      let K := max (max A₀ B₀) 1
      let CS := γ * (K * (1 + Real.exp 1 * Real.log K) + 2 / ρ)
      let CL := max (L * (η ^ 2 + D ^ 2) * Real.log (L * η / γ) + L * D ^ 2 / 2) 0
      let rad := Real.sqrt (8 * (η ^ 2 + D ^ 2))
      let C := Real.sqrt (Real.log (CS / γ))
      4 * max (D ^ 2 / (2 * η) * CS + CL + rad * (C + 1))
        (D ^ 2 / (2 * η) * CS + rad * (2 * C + 3)) := by rfl

/-- Positivity of `accSmoothConst L γ η D` for `L > 0, γ > 0, D > 0, η > √2 * D / 2`. -/
theorem accSmoothConst_pos {L γ η D : ℝ} (_hL : 0 < L) (hγ : 0 < γ) (hD : 0 < D)
    (hηD : Real.sqrt 2 * D / 2 < η) : 0 < accSmoothConst L γ η D := by
  have ⟨hη, hρ⟩ := accAdaProx_mirror_param_pos hD hηD
  rw [accSmoothConst_def]; dsimp only
  set ρ := 1 - D ^ 2 / (2 * η ^ 2)
  set A₀ := 2 * L * (η ^ 2 + D ^ 2) / (γ * η * ρ)
  set B₀ := Real.sqrt (8 * (η ^ 2 + D ^ 2)) / (γ * η * ρ)
  set K := max (max A₀ B₀) 1
  have hρ_pos : 0 < ρ := hρ
  have hK1 : 1 ≤ K := le_max_right _ _
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hCS_pos : 0 < γ * (K * (1 + Real.exp 1 * Real.log K) + 2 / ρ) := by positivity
  set T := Real.sqrt (8 * (η ^ 2 + D ^ 2)) *
      (2 * Real.sqrt (Real.log (γ * (K * (1 + Real.exp 1 * Real.log K) + 2 / ρ) / γ)) + 3)
  have hT_pos : 0 < T := by positivity
  have hA_nn : 0 ≤ D ^ 2 / (2 * η) * (γ * (K * (1 + Real.exp 1 * Real.log K) + 2 / ρ)) := by
    positivity
  exact mul_pos (by positivity)
    (lt_of_lt_of_le hT_pos (le_max_of_le_right (le_add_of_nonneg_left hA_nn)))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Pointwise telescoping bounds for the accelerated method with convex `L`-smooth `f`. -/
theorem accAdaProx_smooth_pointwise {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    {L : ℝ} (hL : 0 < L) {gradF : H → H} (hsmooth : HasLipschitzGrad L f gradF)
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) {z₀ xStar : H} (hz₀ : h z₀ ≠ ⊤)
    (hxStar : h xStar ≠ ⊤) (stepGrad : ℕ → H → H)
    (hz_step_bd : ∀ k,
      ‖accAdaProxZ stepGrad h γ η z₀ (k + 1) - accAdaProxZ stepGrad h γ η z₀ k‖ ≤ D)
    (hz_dist_bd : ∀ k, ‖accAdaProxZ stepGrad h γ η z₀ k - xStar‖ ≤ D) (t : ℕ) (ht : 1 ≤ t) :
    let ySeq := accAdaProxY stepGrad h γ η z₀
    let zSeq := accAdaProxZ stepGrad h γ η z₀
    let SSeq := accAdaProxScale stepGrad h γ η z₀
    let δ := fun k ↦ gradF (accAdaProxX stepGrad h γ η z₀ k) -
      stepGrad k (accAdaProxX stepGrad h γ η z₀ k)
    let CL := max (L * (η ^ 2 + D ^ 2) * Real.log (L * η / γ) + L * D ^ 2 / 2) 0
    (nesterovWeight (t - 1)) ^ 2 * (compositeObj f h (ySeq t) - compositeObj f h xStar) ≤
        CL + D ^ 2 / (2 * η) * SSeq t +
          ∑ k ∈ range t, nesterovWeight k * ⟪δ k, zSeq (k + 1) - zSeq k⟫ +
          ∑ k ∈ range t, nesterovWeight k * ⟪δ k, zSeq k - xStar⟫ ∧
      (η - D ^ 2 / (2 * η)) * SSeq t +
          (nesterovWeight (t - 1)) ^ 2 * (compositeObj f h (ySeq t) - compositeObj f h xStar) ≤
        γ * η + L * (η ^ 2 + D ^ 2) * Real.log (SSeq t / γ) +
          ∑ k ∈ range t, nesterovWeight k * ⟪δ k, zSeq (k + 1) - zSeq k⟫ +
          ∑ k ∈ range t, nesterovWeight k * ⟪δ k, zSeq k - xStar⟫ := by
  intro ySeq zSeq SSeq δ CL
  let GSeq := accAdaProxGradMap stepGrad h γ η z₀
  let Δ : ℕ → ℝ := fun k ↦ compositeObj f h (ySeq k) - compositeObj f h xStar
  have hstep : ∀ k, (nesterovWeight k) ^ 2 * Δ (k + 1) -
      ((if k = 0 then (0 : ℝ) else (nesterovWeight (k - 1)) ^ 2) * Δ k) ≤
      nesterovWeight k * ⟪δ k, zSeq (k + 1) - zSeq k⟫ + nesterovWeight k * ⟪δ k, zSeq k - xStar⟫ +
        (SSeq k / (2 * η)) * (‖zSeq k - xStar‖ ^ 2 - ‖zSeq (k + 1) - xStar‖ ^ 2) +
        (η ^ 2 / 2) * (L - SSeq k / η) * (‖GSeq k‖ ^ 2 / (SSeq k) ^ 2) := by
    intro k
    have hdesc := accAdaProx_convex_smooth_descent hf_conv hL hsmooth hh hlsc hh_conv
      hγ hη hz₀ stepGrad k hxStar
    have hcomb := accAdaProx_weighted_step_combine hγ hη z₀ xStar stepGrad gradF k hdesc
    have hα := (nesterovWeight_pos k).ne'
    have hS := (accAdaProxScale_pos stepGrad h hγ η z₀ k).ne'
    have hηk : accAdaProxStepSize stepGrad h γ η z₀ k = η / SSeq k :=
      accAdaProxStepSize_apply _ _ _ _ _ _
    have hdz : ‖zSeq (k + 1) - zSeq k‖ = η * (‖GSeq k‖ / SSeq k) := by
      rw [norm_accAdaProxZ_succ_sub _ h hγ hη z₀ k]; ring
    have hrem : (nesterovWeight k) ^ 2 *
        ((nesterovWeight k)⁻¹ ^ 2 / 2 * (L - 1 / accAdaProxStepSize stepGrad h γ η z₀ k) *
          ‖zSeq (k + 1) - zSeq k‖ ^ 2) =
        (η ^ 2 / 2) * (L - SSeq k / η) * (‖GSeq k‖ ^ 2 / (SSeq k) ^ 2) := by
      rw [hηk, hdz]; field_simp [hα, hη.ne', hS]
    linarith
  have hsum := sum_le_sum fun k (_ : k ∈ range t) ↦ hstep k
  rw [← accAdaProx_weighted_tel z₀ xStar stepGrad ht, sum_add_distrib, sum_add_distrib,
    sum_add_distrib] at hsum
  have hlog_prefix : ∀ m : ℕ,
      (η ^ 2 / 2) * (L * ∑ k ∈ range m, ‖GSeq k‖ ^ 2 / (SSeq k) ^ 2) ≤
        L * (η ^ 2 + D ^ 2) * Real.log (SSeq m / γ) := fun m ↦ by
    have hmul := mul_le_mul_of_nonneg_left
      (accAdaProx_gradMap_ratio_sq_sum_le hγ hη stepGrad hz_step_bd m)
      (by positivity : 0 ≤ (η ^ 2 / 2) * L)
    have hid : (η ^ 2 / 2) * L * (2 * (1 + D ^ 2 / η ^ 2) * Real.log (SSeq m / γ)) =
        L * (η ^ 2 + D ^ 2) * Real.log (SSeq m / γ) := by field_simp [hη.ne']
    linarith
  have hCL_bd : ∑ k ∈ range t, (η ^ 2 / 2) * (L - SSeq k / η) * (‖GSeq k‖ ^ 2 / (SSeq k) ^ 2) ≤
      CL := by
    by_cases hγL : L * η < γ
    · exact (sum_nonpos fun k _ ↦ by
        have hSk : L * η < SSeq k := hγL.trans_le (le_accAdaProxScale _ h hγ η z₀ k)
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (sub_nonpos.2 ((le_div_iff₀ hη).2 hSk.le))) (by positivity)).trans (le_max_right _ _)
    · push Not at hγL
      set A := {k ∈ range t | SSeq k ≤ L * η}
      have hne : A.Nonempty :=
        ⟨0, mem_filter.2 ⟨mem_range.2 ht, by
          change accAdaProxScale stepGrad h γ η z₀ 0 ≤ L * η
          simpa [accAdaProxScale_zero] using hγL⟩⟩
      set tStar := A.max' hne
      have htStar_mem := max'_mem A hne
      have htStar_lt : tStar < t := (mem_range.1 (mem_filter.1 htStar_mem).1)
      have htStar_le : SSeq tStar ≤ L * η := (mem_filter.1 htStar_mem).2
      have hsplit : ∑ k ∈ range t,
          (η ^ 2 / 2) * (L - SSeq k / η) * (‖GSeq k‖ ^ 2 / (SSeq k) ^ 2) ≤
          ∑ k ∈ range (tStar + 1),
            (η ^ 2 / 2) * (L - SSeq k / η) * (‖GSeq k‖ ^ 2 / (SSeq k) ^ 2) := by
        rw [← sum_range_add_sum_Ico _ (Nat.succ_le_of_lt htStar_lt)]
        have htail : ∑ k ∈ Ico (tStar + 1) t,
            (η ^ 2 / 2) * (L - SSeq k / η) * (‖GSeq k‖ ^ 2 / (SSeq k) ^ 2) ≤ 0 :=
          sum_nonpos fun k hk ↦ by
            have hnot : ¬ SSeq k ≤ L * η := fun hle ↦ by
              have := le_max' A k (mem_filter.2 ⟨mem_range.2 (Finset.mem_Ico.1 hk).2, hle⟩)
              have := (Finset.mem_Ico.1 hk).1
              omega
            push Not at hnot
            exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
              (sub_nonpos.2 ((le_div_iff₀ hη).2 hnot.le))) (by positivity)
        linarith
      have hhead : ∑ k ∈ range (tStar + 1),
          (η ^ 2 / 2) * (L - SSeq k / η) * (‖GSeq k‖ ^ 2 / (SSeq k) ^ 2) ≤
          (η ^ 2 / 2) * (L * ∑ k ∈ range tStar, ‖GSeq k‖ ^ 2 / (SSeq k) ^ 2) +
            (η ^ 2 / 2) * L * (‖GSeq tStar‖ ^ 2 / (SSeq tStar) ^ 2) := by
        calc ∑ k ∈ range (tStar + 1),
              (η ^ 2 / 2) * (L - SSeq k / η) * (‖GSeq k‖ ^ 2 / (SSeq k) ^ 2)
            ≤ ∑ k ∈ range (tStar + 1), (η ^ 2 / 2) * L * (‖GSeq k‖ ^ 2 / (SSeq k) ^ 2) :=
              sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (by
                have : 0 ≤ SSeq k / η := div_nonneg (accAdaProxScale_pos _ h hγ η z₀ k).le hη.le
                nlinarith [sq_nonneg η]) (by positivity)
          _ = (η ^ 2 / 2) * (L * ∑ k ∈ range tStar, ‖GSeq k‖ ^ 2 / (SSeq k) ^ 2) +
                (η ^ 2 / 2) * L * (‖GSeq tStar‖ ^ 2 / (SSeq tStar) ^ 2) := by
              rw [sum_range_succ, ← mul_sum]; ring
      have hlast : (η ^ 2 / 2) * L * (‖GSeq tStar‖ ^ 2 / (SSeq tStar) ^ 2) ≤ L * D ^ 2 / 2 := by
        have hdiv : ‖GSeq tStar‖ ^ 2 / (SSeq tStar) ^ 2 ≤ D ^ 2 / η ^ 2 := by
          rw [div_le_iff₀ (sq_pos_of_pos (accAdaProxScale_pos _ h hγ η z₀ tStar))]
          simpa [div_pow] using norm_accAdaProxGradMap_sq_le hγ hη (hz_step_bd tStar)
        have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ (η ^ 2 / 2) * L)
        linarith [show (η ^ 2 / 2) * L * (D ^ 2 / η ^ 2) = L * D ^ 2 / 2 by field_simp [hη.ne']]
      have hlog_bd : L * (η ^ 2 + D ^ 2) * Real.log (SSeq tStar / γ) ≤
          L * (η ^ 2 + D ^ 2) * Real.log (L * η / γ) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (accAdaProxScale_pos _ h hγ η z₀ tStar)
          hγ) (div_le_div_of_nonneg_right htStar_le hγ.le)) (by positivity)
      exact (hsplit.trans (hhead.trans (by linarith [hlog_prefix tStar, hlog_bd, hlast]))).trans
        (le_max_left _ _)
  have hquad_split : ∑ k ∈ range t,
      (η ^ 2 / 2) * (L - SSeq k / η) * (‖GSeq k‖ ^ 2 / (SSeq k) ^ 2) =
      (η ^ 2 / 2) * (L * ∑ k ∈ range t, ‖GSeq k‖ ^ 2 / (SSeq k) ^ 2) -
        ∑ k ∈ range t, (η / 2) * (‖GSeq k‖ ^ 2 / SSeq k) := by
    have hterm : ∀ k, (η ^ 2 / 2) * (L - SSeq k / η) * (‖GSeq k‖ ^ 2 / (SSeq k) ^ 2) =
        (η ^ 2 / 2) * L * (‖GSeq k‖ ^ 2 / (SSeq k) ^ 2) - (η / 2) * (‖GSeq k‖ ^ 2 / SSeq k) := by
      intro k; field_simp [hη.ne', (accAdaProxScale_pos _ h hγ η z₀ k).ne']
    simp_rw [hterm, sum_sub_distrib, ← mul_sum]; congr 1; rw [← mul_assoc]
  have habel := accAdaProx_abel_z_diff_sum SSeq zSeq xStar hη
    (fun k ↦ accAdaProxScale_pos _ h hγ η z₀ k) (accAdaProxScale_mono _ h hγ η z₀) hz_dist_bd t
  have hsqrt := accAdaProx_gradMap_sqrt_sum_lower hγ hη stepGrad hz_step_bd t
  have hlogt := hlog_prefix t
  exact ⟨by linarith, by linarith⟩

private lemma acc_smooth_scale_integral_le {L γ η D E R : ℝ} (hL : 0 < L) (hγ : 0 < γ)
    (hD : 0 < D) (hηD : Real.sqrt 2 * D / 2 < η) (hE_ge1 : 1 ≤ E) (hR_nn : 0 ≤ R)
    (hE_in : (γ * η * (1 - D ^ 2 / (2 * η ^ 2))) * E ≤
      γ * η + L * (η ^ 2 + D ^ 2) * Real.log E +
        Real.sqrt (8 * (η ^ 2 + D ^ 2)) * R * Real.sqrt (Real.log E)) :
    let ρ := 1 - D ^ 2 / (2 * η ^ 2)
    let A₀ := 2 * L * (η ^ 2 + D ^ 2) / (γ * η * ρ)
    let B₀ := Real.sqrt (8 * (η ^ 2 + D ^ 2)) / (γ * η * ρ)
    let K := max (max A₀ B₀) 1
    let CS := γ * (K * (1 + Real.exp 1 * Real.log K) + 2 / ρ)
    γ * E ≤ CS * (1 + (1 + R) * Real.log (1 + R)) := by
  intro ρ A₀ B₀ K CS
  have ⟨hη, hρ⟩ := accAdaProx_mirror_param_pos hD hηD
  have hρ_pos : 0 < ρ := hρ
  have hden_pos : 0 < γ * η * ρ := mul_pos (mul_pos hγ hη) hρ_pos
  have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one hE_ge1
  have hdiv : E ≤ 1 / ρ + (A₀ / 2) * Real.log E + B₀ * R * Real.sqrt (Real.log E) := by
    change (γ * η * ρ) * E ≤ _ at hE_in
    have h1 := (le_div_iff₀' hden_pos).2 hE_in
    have hR : (γ * η + L * (η ^ 2 + D ^ 2) * Real.log E +
        Real.sqrt (8 * (η ^ 2 + D ^ 2)) * R * Real.sqrt (Real.log E)) / (γ * η * ρ) =
        1 / ρ + (A₀ / 2) * Real.log E + B₀ * R * Real.sqrt (Real.log E) := by
      simp only [A₀, B₀]; field_simp [hγ.ne', hη.ne', hρ_pos.ne']
    linarith
  have hsqrt_amgm : Real.sqrt (Real.log E) ≤ (1 + Real.log E) / 2 := by
    have hsq := sq_nonneg (Real.sqrt (Real.log E) - 1)
    rw [sub_sq, Real.sq_sqrt (Real.log_nonneg hE_ge1)] at hsq; linarith
  set a := (A₀ + B₀ * R) / 2
  set b := 1 / ρ + B₀ * R / 2
  have hA₀_pos : 0 < A₀ :=
    div_pos (mul_pos (mul_pos two_pos hL) (add_pos (sq_pos_of_pos hη) (sq_pos_of_pos hD)))
      hden_pos
  have ha_pos : 0 < a := by positivity
  have hE_log_in : E ≤ a * Real.log E + b := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt_amgm (mul_nonneg (by positivity : 0 ≤ B₀) hR_nn)
    simp only [a, b]; linarith
  have hsolved := lemma_log ha_pos hE_pos hE_log_in
  rw [show 2 * a = A₀ + B₀ * R by simp only [a]; ring] at hsolved
  have hcancel : 2 * b - (A₀ + B₀ * R) = 2 / ρ - A₀ := by simp only [b]; ring
  have haff := affine_mul_log_le_const_mul hA₀_pos (by positivity : 0 ≤ B₀) hR_nn
  have h1_le_rate : 1 ≤ 1 + (1 + R) * Real.log (1 + R) := by
    nlinarith [Real.log_nonneg (by linarith : 1 ≤ 1 + R)]
  have hE_final : E ≤ (K * (1 + Real.exp 1 * Real.log K) + 2 / ρ) *
      (1 + (1 + R) * Real.log (1 + R)) := by
    have h2_le := le_mul_of_one_le_right (by positivity : 0 ≤ 2 / ρ) h1_le_rate
    have hsubA : -(A₀ : ℝ) ≤ 0 := neg_nonpos.2 hA₀_pos.le
    have hmul_rhs : (K * (1 + Real.exp 1 * Real.log K) + 2 / ρ) *
        (1 + (1 + R) * Real.log (1 + R)) =
        K * (1 + Real.exp 1 * Real.log K) * (1 + (1 + R) * Real.log (1 + R)) +
          (2 / ρ) * (1 + (1 + R) * Real.log (1 + R)) := by ring
    linarith only [hsolved, hcancel, haff, h2_le, hsubA, hmul_rhs]
  exact (mul_le_mul_of_nonneg_left hE_final hγ.le).trans_eq (by simp only [CS]; ring)

private lemma acc_smooth_sqrt_log_E_le {γ CS E R : ℝ} (hγ : 0 < γ) (hCS_pos : 0 < CS)
    (hCS_ge : γ ≤ CS) (hE_pos : 0 < E) (hR_nn : 0 ≤ R)
    (hS_scale : γ * E ≤ CS * (1 + (1 + R) * Real.log (1 + R))) :
    Real.sqrt (Real.log E) ≤ Real.sqrt (Real.log (CS / γ)) + Real.log (1 + R) + 1 := by
  have hrat_pos : 0 < CS / γ := div_pos hCS_pos hγ
  have h1_le_rate : 1 + (1 + R) * Real.log (1 + R) ≤ (1 + R) ^ 2 := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + R); nlinarith
  have hE_le' : E ≤ (CS / γ) * (1 + R) ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ, mul_comm E γ]
    exact hS_scale.trans (mul_le_mul_of_nonneg_left h1_le_rate hCS_pos.le)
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
        sqrt_add_le_add_sqrt_acc_sm (Real.log_nonneg ((one_le_div hγ).2 hCS_ge))
          (mul_nonneg two_pos.le hlogR_nn)
    _ ≤ Real.sqrt (Real.log (CS / γ)) + Real.log (1 + R) + 1 := by linarith

private lemma integrable_sum_range_acc_sm {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f' : ℕ → Ω → ℝ} (hf' : ∀ k, Integrable (f' k) μ) (n : ℕ) :
    Integrable (fun ω ↦ ∑ k ∈ range n, f' k ω) μ ∧
      ∫ ω, (∑ k ∈ range n, f' k ω) ∂μ = ∑ k ∈ range n, ∫ ω, f' k ω ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have heq : (fun ω ↦ ∑ k ∈ range (n + 1), f' k ω) =
        (fun ω ↦ (∑ k ∈ range n, f' k ω) + f' n ω) := by ext ω; simp [sum_range_succ]
    rw [heq]
    exact ⟨ih.1.add (hf' n), by rw [integral_add ih.1 (hf' n), ih.2, sum_range_succ]⟩

/-- Expected convergence rate of the accelerated iterate `y_t` for convex `L`-smooth `f` valid for
all `t ≥ 1`. -/
theorem accAdaProx_stoch_convex_smooth_rate {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    {L : ℝ} (hL : 0 < L) {gradF : H → H} (hsmooth : HasLipschitzGrad L f gradF)
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f h) univ xStar)
    {g : ℕ → Ω → H} (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    (hg_L2 : ∀ k, MemLp (g k) 2 μ)
    {γ η D : ℝ} (hγ : 0 < γ) (hD : 0 < D) (hηD : Real.sqrt 2 * D / 2 < η)
    {z₀ : H} (hz₀ : h z₀ ≠ ⊤)
    (hunbiased : ∀ k, μ[g k | ℱ k] =ᵐ[μ]
      fun ω ↦ gradF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k))
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ k, μ[fun ω ↦ ‖g k ω -
      gradF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hz_step_bd : ∀ ω k,
      ‖accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ (k + 1) -
        accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k‖ ≤ D)
    (hz_dist_bd : ∀ ω k, ‖accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k - xStar‖ ≤ D)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, (compositeObj f h (accAdaProxY (fun j _ ↦ g j ω) h γ η z₀ t) - optVal f h) ∂μ ≤
      accSmoothConst L γ η D *
        ((1 + Real.log (1 + σ * (t : ℝ) ^ ((3 : ℝ) / 2))) / (t : ℝ) ^ 2 +
          σ * Real.log (1 + σ * (t : ℝ) ^ ((3 : ℝ) / 2)) / Real.sqrt (t : ℝ)) := by
  have ⟨hη, hρ⟩ := accAdaProx_mirror_param_pos hD hηD
  have hbdd := bddBelow_of_isMinOn_erealCompositeObj hh hmin
  have hxStar : h xStar ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hh hmin
  have hopt : optVal f h = compositeObj f h xStar :=
    optVal_eq_of_isMinOn_erealCompositeObj hh hmin
  let y : ℕ → Ω → H := fun k ω ↦ accAdaProxY (fun j _ ↦ g j ω) h γ η z₀ k
  let z : ℕ → Ω → H := fun k ω ↦ accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k
  let S : ℕ → Ω → ℝ := fun k ω ↦ accAdaProxScale (fun j _ ↦ g j ω) h γ η z₀ k
  let δ : ℕ → Ω → H := fun k ω ↦ gradF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k) - g k ω
  set CL := max (L * (η ^ 2 + D ^ 2) * Real.log (L * η / γ) + L * D ^ 2 / 2) 0
  set ρ := 1 - D ^ 2 / (2 * η ^ 2)
  set A₀ := 2 * L * (η ^ 2 + D ^ 2) / (γ * η * ρ)
  set B₀ := Real.sqrt (8 * (η ^ 2 + D ^ 2)) / (γ * η * ρ)
  set K := max (max A₀ B₀) 1
  set CS := γ * (K * (1 + Real.exp 1 * Real.log K) + 2 / ρ)
  set rad := Real.sqrt (8 * (η ^ 2 + D ^ 2))
  set R := σ * (t : ℝ) ^ ((3 : ℝ) / 2)
  have hR_nn : 0 ≤ R := by positivity
  have hρ_le1 : ρ ≤ 1 := sub_le_self 1 (by positivity)
  have hK1 : 1 ≤ K := le_max_right _ _
  have hCS_pos : 0 < CS := by have := Real.log_nonneg hK1; positivity
  have hCS_ge : γ ≤ CS := by
    have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
    have h2ρ : 2 ≤ 2 / ρ := (le_div_iff₀ hρ).2 (by linarith)
    have h1_le : 1 ≤ K * (1 + Real.exp 1 * Real.log K) + 2 / ρ := by
      nlinarith [mul_nonneg (Real.exp_pos 1).le hlogK]
    exact le_mul_of_one_le_right hγ.le h1_le
  obtain ⟨hratio_ge, hratio_int, hlog_int, _⟩ :=
    accAdaProx_integrable_scale_log (μ := μ) ℱ hg_meas hh hlsc hh_conv hγ hη z₀ hz_step_bd t
  have hS_int : Integrable (S t) μ := by
    have hS_eq' : S t = fun ω ↦ γ * (S t ω / γ) := by ext ω; field_simp [hγ.ne']
    rw [hS_eq']; exact hratio_int.const_mul γ
  have hip1_term_int : ∀ k,
      Integrable (fun ω ↦ nesterovWeight k * ⟪δ k ω, z (k + 1) ω - z k ω⟫) μ := fun k ↦ by
    obtain ⟨hδ_L2, _, _⟩ := accAdaProx_stoch_noise_props ℱ hg_meas hg_L2 hunbiased hvar
    obtain ⟨_, _, hz_adapt, _, _⟩ :=
      stronglyAdapted_accAdaProx_of_seq ℱ hg_meas hh hlsc hh_conv hγ hη z₀
    have hdz_L2 : MemLp (fun ω ↦ z (k + 1) ω - z k ω) 2 μ := MemLp.of_bound
      (((hz_adapt (k + 1)).sub ((hz_adapt k).mono (ℱ.mono (Nat.le_succ k)))).mono
        (ℱ.le (k + 1))).aestronglyMeasurable D (Filter.Eventually.of_forall fun ω ↦ hz_step_bd ω k)
    exact (integrable_inner_of_memLp_two (hδ_L2 k) hdz_L2).const_mul _
  have hip1_int : Integrable (fun ω ↦ ∑ k ∈ range t,
      nesterovWeight k * ⟪δ k ω, z (k + 1) ω - z k ω⟫) μ :=
    (integrable_sum_range_acc_sm hip1_term_int t).1
  have hip2_eq : ∀ k, Integrable (fun ω ↦ nesterovWeight k * ⟪δ k ω, z k ω - xStar⟫) μ ∧
      ∫ ω, nesterovWeight k * ⟪δ k ω, z k ω - xStar⟫ ∂μ = 0 := fun k ↦ by
    have hk := accAdaProx_integrable_noise_z_sub_eq_zero (μ := μ) ℱ hh hlsc hh_conv hγ hη (D := D)
      hg_meas hg_L2 hunbiased hvar hz_dist_bd k
    exact ⟨hk.1.const_mul _, by rw [integral_const_mul, hk.2, mul_zero]⟩
  have hip2_sum := integrable_sum_range_acc_sm (fun k ↦ (hip2_eq k).1) t
  have hip2_int := hip2_sum.1
  have hip2_zero : ∫ ω, (∑ k ∈ range t, nesterovWeight k * ⟪δ k ω, z k ω - xStar⟫) ∂μ = 0 := by
    rw [hip2_sum.2]
    exact sum_eq_zero fun k _ ↦ (hip2_eq k).2
  have hpt_all := fun ω ↦ accAdaProx_smooth_pointwise hf_conv hL hsmooth hh hlsc hh_conv hγ hη
    hz₀ hxStar (fun j _ ↦ g j ω) (hz_step_bd ω) (hz_dist_bd ω) t ht
  have hpt1 : ∀ ω, (nesterovWeight (t - 1)) ^ 2 * (compositeObj f h (y t ω) - optVal f h) ≤
      (CL + D ^ 2 / (2 * η) * S t ω) +
        ∑ k ∈ range t, nesterovWeight k * ⟪δ k ω, z (k + 1) ω - z k ω⟫ +
        ∑ k ∈ range t, nesterovWeight k * ⟪δ k ω, z k ω - xStar⟫ := fun ω ↦ by
    rw [hopt]; exact (hpt_all ω).1
  have hB_int : Integrable (fun ω ↦ CL + D ^ 2 / (2 * η) * S t ω) μ :=
    (integrable_const _).add (hS_int.const_mul _)
  have hgap_int := accAdaProx_integrable_gap ℱ hsmooth.continuous hh hlsc hh_conv hγ hη hz₀ hmin
    hg_meas hg_L2 hunbiased hvar hz_step_bd hz_dist_bd hB_int hpt1
  set E := ∫ ω, S t ω / γ ∂μ
  have hE_ge : 1 ≤ E := by
    calc (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂μ := by simp
      _ ≤ E := integral_mono (integrable_const _) hratio_int hratio_ge
  have hjensen_log : ∫ ω, Real.log (S t ω / γ) ∂μ ≤ Real.log E :=
    integral_log_le_log_integral (Filter.Eventually.of_forall hratio_ge) hratio_int hlog_int
  have hip1_bd : ∫ ω, (∑ k ∈ range t, nesterovWeight k * ⟪δ k ω, z (k + 1) ω - z k ω⟫) ∂μ ≤
      rad * R * Real.sqrt (Real.log E) := by
    have h1 := accAdaProx_stoch_inner_sum_le ℱ hh hlsc hh_conv hγ hη hD z₀ hg_meas hg_L2
      hunbiased hσ hvar hz_step_bd ht
    have hW := accAdaProx_sqrt_sum_alpha_sq_le η D ht
    have hmul := mul_le_mul_of_nonneg_left hW hσ
    have h2 := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (Real.log E))
    exact h1.trans (h2.trans_eq (by simp only [rad, R]; ring))
  have hLogB_int : Integrable (fun ω ↦ γ * η + L * (η ^ 2 + D ^ 2) * Real.log (S t ω / γ)) μ :=
    (integrable_const _).add (hlog_int.const_mul _)
  have hR2_int : Integrable (fun ω ↦ (γ * η + L * (η ^ 2 + D ^ 2) * Real.log (S t ω / γ)) +
      ∑ k ∈ range t, nesterovWeight k * ⟪δ k ω, z (k + 1) ω - z k ω⟫) μ :=
    hLogB_int.add hip1_int
  have hLHS2_int : Integrable (fun ω ↦ (η - D ^ 2 / (2 * η)) * S t ω +
      (nesterovWeight (t - 1)) ^ 2 * (compositeObj f h (y t ω) - optVal f h)) μ :=
    (hS_int.const_mul _).add (hgap_int.const_mul _)
  have hint2 : ∫ ω, ((η - D ^ 2 / (2 * η)) * S t ω +
      (nesterovWeight (t - 1)) ^ 2 * (compositeObj f h (y t ω) - optVal f h)) ∂μ ≤
      ∫ ω, ((γ * η + L * (η ^ 2 + D ^ 2) * Real.log (S t ω / γ)) +
        ∑ k ∈ range t, nesterovWeight k * ⟪δ k ω, z (k + 1) ω - z k ω⟫ +
        ∑ k ∈ range t, nesterovWeight k * ⟪δ k ω, z k ω - xStar⟫) ∂μ :=
    integral_mono hLHS2_int (hR2_int.add hip2_int)
      fun ω ↦ by rw [hopt]; exact (hpt_all ω).2
  have hgap_nn : 0 ≤ ∫ ω, (compositeObj f h (y t ω) - optVal f h) ∂μ :=
    integral_nonneg fun ω ↦ sub_optVal_nonneg hbdd
      ((apply_accAdaProx_ne_top_and_convex_le hh hlsc hh_conv hγ hη hz₀).2.1 t)
  have hgap_alpha_nn : 0 ≤ (nesterovWeight (t - 1)) ^ 2 *
      ∫ ω, (compositeObj f h (y t ω) - optVal f h) ∂μ := mul_nonneg (sq_nonneg _) hgap_nn
  rw [integral_add (hS_int.const_mul _) (hgap_int.const_mul _), integral_const_mul,
    integral_const_mul, integral_add hR2_int hip2_int, hip2_zero, add_zero,
    integral_add hLogB_int hip1_int, integral_add (integrable_const _) (hlog_int.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hint2
  have hES_eq : ∫ ω, S t ω ∂μ = γ * E := by
    have : E = (∫ ω, S t ω ∂μ) / γ := integral_div γ (S t)
    rw [this]; field_simp [hγ.ne']
  have hS_lhs_eq : (η - D ^ 2 / (2 * η)) * ∫ ω, S t ω ∂μ = (γ * η * ρ) * E := by
    rw [hES_eq]; simp only [ρ]; field_simp [hη.ne']
  have hE_in : (γ * η * (1 - D ^ 2 / (2 * η ^ 2))) * E ≤
      γ * η + L * (η ^ 2 + D ^ 2) * Real.log E + rad * R * Real.sqrt (Real.log E) := by
    have hm1 := mul_le_mul_of_nonneg_left hjensen_log (by positivity : 0 ≤ L * (η ^ 2 + D ^ 2))
    linarith [hS_lhs_eq, hgap_alpha_nn]
  have hS_scale : γ * E ≤ CS * (1 + (1 + R) * Real.log (1 + R)) :=
    acc_smooth_scale_integral_le hL hγ hD hηD hE_ge hR_nn hE_in
  have hlog_E_le : Real.sqrt (Real.log E) ≤ Real.sqrt (Real.log (CS / γ)) + Real.log (1 + R) + 1 :=
    acc_smooth_sqrt_log_E_le hγ hCS_pos hCS_ge (lt_of_lt_of_le zero_lt_one hE_ge) hR_nn hS_scale
  have hint1 : (nesterovWeight (t - 1)) ^ 2 * ∫ ω, (compositeObj f h (y t ω) - optVal f h) ∂μ ≤
      (CL + D ^ 2 / (2 * η) * (γ * E)) +
        ∫ ω, (∑ k ∈ range t, nesterovWeight k * ⟪δ k ω, z (k + 1) ω - z k ω⟫) ∂μ := by
    have hB1_int : Integrable (fun ω ↦ (CL + D ^ 2 / (2 * η) * S t ω) +
        ∑ k ∈ range t, nesterovWeight k * ⟪δ k ω, z (k + 1) ω - z k ω⟫) μ :=
      hB_int.add hip1_int
    have hm := integral_mono (hgap_int.const_mul _) (hB1_int.add hip2_int) hpt1
    simp only [Pi.add_apply] at hm
    rw [integral_const_mul, integral_add hB1_int hip2_int, hip2_zero, add_zero,
      integral_add hB_int hip1_int, integral_add (integrable_const _) (hS_int.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hES_eq] at hm
    exact hm
  have hlogR_nn : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  have hCL_nn : 0 ≤ CL := le_max_right _ _
  have hterm1 : D ^ 2 / (2 * η) * (γ * E) + CL ≤
      (D ^ 2 / (2 * η) * CS + CL) * (1 + Real.log (1 + R)) +
        (D ^ 2 / (2 * η) * CS) * (R * Real.log (1 + R)) := by
    have hS1 := mul_le_mul_of_nonneg_left hS_scale (by positivity : 0 ≤ D ^ 2 / (2 * η))
    have hCL_pos := mul_nonneg hCL_nn hlogR_nn
    linarith [show D ^ 2 / (2 * η) * (CS * (1 + (1 + R) * Real.log (1 + R))) =
        (D ^ 2 / (2 * η) * CS) * (1 + Real.log (1 + R)) +
          (D ^ 2 / (2 * η) * CS) * (R * Real.log (1 + R)) by ring,
      show (D ^ 2 / (2 * η) * CS + CL) * (1 + Real.log (1 + R)) =
        (D ^ 2 / (2 * η) * CS) * (1 + Real.log (1 + R)) + CL + CL * Real.log (1 + R) by ring]
  have hterm2 : rad * R * Real.sqrt (Real.log E) ≤
      (rad * (Real.sqrt (Real.log (CS / γ)) + 1)) * (1 + Real.log (1 + R)) +
        rad * (2 * Real.sqrt (Real.log (CS / γ)) + 3) * (R * Real.log (1 + R)) :=
    acc_smooth_r_bound (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hR_nn hlog_E_le
  set M_sm := max (D ^ 2 / (2 * η) * CS + CL + rad * (Real.sqrt (Real.log (CS / γ)) + 1))
    (D ^ 2 / (2 * η) * CS + rad * (2 * Real.sqrt (Real.log (CS / γ)) + 3))
  have hM1 : D ^ 2 / (2 * η) * CS + CL + rad * (Real.sqrt (Real.log (CS / γ)) + 1) ≤ M_sm :=
    le_max_left _ _
  have hM2 : D ^ 2 / (2 * η) * CS + rad * (2 * Real.sqrt (Real.log (CS / γ)) + 3) ≤ M_sm :=
    le_max_right _ _
  have hrhs_M : (CL + D ^ 2 / (2 * η) * (γ * E)) +
      ∫ ω, (∑ k ∈ range t, nesterovWeight k * ⟪δ k ω, z (k + 1) ω - z k ω⟫) ∂μ ≤
      M_sm * ((1 + Real.log (1 + R)) + R * Real.log (1 + R)) := by
    have h1 := mul_le_mul_of_nonneg_right hM1 (by positivity : 0 ≤ 1 + Real.log (1 + R))
    have h2 := mul_le_mul_of_nonneg_right hM2 (mul_nonneg hR_nn hlogR_nn)
    linarith [hip1_bd, show M_sm * ((1 + Real.log (1 + R)) + R * Real.log (1 + R)) =
      M_sm * (1 + Real.log (1 + R)) + M_sm * (R * Real.log (1 + R)) by ring]
  have hC_eq : 4 * M_sm = accSmoothConst L γ η D := by rw [accSmoothConst_def]
  have hquad_gap : ((t : ℝ) ^ 2 / 4) * ∫ ω, (compositeObj f h (y t ω) - optVal f h) ∂μ ≤
      (accSmoothConst L γ η D / 4) * ((1 + Real.log (1 + R)) + R * Real.log (1 + R)) := by
    have hα_le := mul_le_mul_of_nonneg_right (nesterovWeight_sq_div_le ht) hgap_nn
    exact hα_le.trans (hint1.trans (hrhs_M.trans_eq (by rw [← hC_eq]; ring)))
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (Nat.succ_le_iff.1 ht)
  have hmul := mul_le_mul_of_nonneg_left hquad_gap (by positivity : 0 ≤ 4 / (t : ℝ) ^ 2)
  have hpow_div : (t : ℝ) ^ ((3 : ℝ) / 2) / (t : ℝ) ^ 2 = (Real.sqrt (t : ℝ))⁻¹ := by
    have h1 : (t : ℝ) ^ ((3 : ℝ) / 2) = (t : ℝ) * Real.sqrt (t : ℝ) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add ht_pos,
        Real.rpow_one, Real.sqrt_eq_rpow]
    have hsq : Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ) = (t : ℝ) := Real.mul_self_sqrt ht_pos.le
    rw [h1]
    calc (t : ℝ) * Real.sqrt (t : ℝ) / (t : ℝ) ^ 2
        = Real.sqrt (t : ℝ) / (t : ℝ) := by field_simp [ht_pos.ne']
      _ = Real.sqrt (t : ℝ) / (Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ)) := by rw [hsq]
      _ = (Real.sqrt (t : ℝ))⁻¹ := by field_simp [(Real.sqrt_pos.2 ht_pos).ne']
  have hlhs_eq : 4 / (t : ℝ) ^ 2 * ((t : ℝ) ^ 2 / 4 *
      ∫ ω, (compositeObj f h (y t ω) - optVal f h) ∂μ) =
      ∫ ω, (compositeObj f h (y t ω) - optVal f h) ∂μ := by field_simp [ht_pos.ne']
  have hrhs_eq : 4 / (t : ℝ) ^ 2 * ((accSmoothConst L γ η D / 4) *
        ((1 + Real.log (1 + R)) + R * Real.log (1 + R))) =
      accSmoothConst L γ η D *
        ((1 + Real.log (1 + σ * (t : ℝ) ^ ((3 : ℝ) / 2))) / (t : ℝ) ^ 2 +
          σ * Real.log (1 + σ * (t : ℝ) ^ ((3 : ℝ) / 2)) / Real.sqrt (t : ℝ)) := by
    change 4 / (t : ℝ) ^ 2 * ((accSmoothConst L γ η D / 4) *
        ((1 + Real.log (1 + σ * (t : ℝ) ^ ((3 : ℝ) / 2))) +
          σ * (t : ℝ) ^ ((3 : ℝ) / 2) * Real.log (1 + σ * (t : ℝ) ^ ((3 : ℝ) / 2)))) = _
    calc 4 / (t : ℝ) ^ 2 * ((accSmoothConst L γ η D / 4) *
          ((1 + Real.log (1 + σ * (t : ℝ) ^ ((3 : ℝ) / 2))) +
            σ * (t : ℝ) ^ ((3 : ℝ) / 2) * Real.log (1 + σ * (t : ℝ) ^ ((3 : ℝ) / 2))))
        = accSmoothConst L γ η D *
            ((1 + Real.log (1 + σ * (t : ℝ) ^ ((3 : ℝ) / 2))) / (t : ℝ) ^ 2 +
              σ * Real.log (1 + σ * (t : ℝ) ^ ((3 : ℝ) / 2)) *
                ((t : ℝ) ^ ((3 : ℝ) / 2) / (t : ℝ) ^ 2)) := by ring
      _ = accSmoothConst L γ η D *
            ((1 + Real.log (1 + σ * (t : ℝ) ^ ((3 : ℝ) / 2))) / (t : ℝ) ^ 2 +
              σ * Real.log (1 + σ * (t : ℝ) ^ ((3 : ℝ) / 2)) / Real.sqrt (t : ℝ)) := by
          rw [hpow_div]; ring
  exact hlhs_eq.symm.trans_le (hmul.trans_eq hrhs_eq)

/-- Deterministic `O(1 / t^2)` convergence rate of the accelerated iterate `y_t` for convex
`L`-smooth `f` valid for all `t ≥ 1` (no probability-space hypotheses). -/
theorem accAdaProx_det_convex_smooth_rate {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    {L : ℝ} (hL : 0 < L) {gradF : H → H} (hsmooth : HasLipschitzGrad L f gradF)
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f h) univ xStar)
    {γ η D : ℝ} (hγ : 0 < γ) (hD : 0 < D) (hηD : Real.sqrt 2 * D / 2 < η)
    {z₀ : H} (hz₀ : h z₀ ≠ ⊤)
    (hz_step_bd : ∀ k,
      ‖accAdaProxZ (fun _ ↦ gradF) h γ η z₀ (k + 1) -
        accAdaProxZ (fun _ ↦ gradF) h γ η z₀ k‖ ≤ D)
    (hz_dist_bd : ∀ k, ‖accAdaProxZ (fun _ ↦ gradF) h γ η z₀ k - xStar‖ ≤ D)
    {t : ℕ} (ht : 1 ≤ t) :
    compositeObj f h (accAdaProxY (fun _ ↦ gradF) h γ η z₀ t) - optVal f h ≤
      accSmoothConst L γ η D / (t : ℝ) ^ 2 := by
  have hrate := accAdaProx_stoch_convex_smooth_rate (μ := Measure.dirac ())
    (Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl) hf_conv hL hsmooth hh hlsc hh_conv
    hmin (g := fun k _ ↦ gradF (accAdaProxX (fun _ ↦ gradF) h γ η z₀ k))
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ memLp_const _) hγ hD hηD hz₀
    (fun k ↦ by
      rw [condExp_const ((Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl).le k) _]
      exact Filter.Eventually.of_forall fun _ ↦ by
        simp [(accAdaProx_const_seq gradF h γ η z₀ k).2.2.2])
    le_rfl
    (fun k ↦ by
      have hzero : (fun _ : Unit ↦
          ‖gradF (accAdaProxX (fun _ ↦ gradF) h γ η z₀ k) -
            gradF (accAdaProxX (fun j _ ↦ gradF (accAdaProxX (fun _ ↦ gradF)
              h γ η z₀ j)) h γ η z₀ k)‖ ^ 2) =ᵐ[Measure.dirac ()] 0 :=
        Filter.Eventually.of_forall fun _ ↦ by
          simp [(accAdaProx_const_seq gradF h γ η z₀ k).2.2.2]
      filter_upwards [condExp_congr_ae hzero] with ω hω
      rw [hω, condExp_zero]
      norm_num)
    (fun _ k ↦ by
      rw [(accAdaProx_const_seq gradF h γ η z₀ (k + 1)).2.1,
        (accAdaProx_const_seq gradF h γ η z₀ k).2.1]
      exact hz_step_bd k)
    (fun _ k ↦ by
      rw [(accAdaProx_const_seq gradF h γ η z₀ k).2.1]
      exact hz_dist_bd k)
    ht
  simpa [(accAdaProx_const_seq gradF h γ η z₀ t).1, div_eq_mul_inv] using hrate

end AcceleratedSmooth

/-! ### Unconstrained Reduction (`h = 0`, Remark `rmk:nc-alg2`) -/

section UnconstrainedReduction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In the unconstrained case `h = 0`, the mirror update reduces to
`z_{k+1} = z_k - (α_k * η_k) • g_k(x_k)`. -/
theorem accAdaProxZ_succ_zero_reg (stepGrad : ℕ → H → H) {γ η : ℝ} (hγ : 0 < γ) (hη : 0 ≤ η)
    (z₀ : H) (k : ℕ) :
    accAdaProxZ stepGrad 0 γ η z₀ (k + 1) =
      accAdaProxZ stepGrad 0 γ η z₀ k -
        (nesterovWeight k * accAdaProxStepSize stepGrad 0 γ η z₀ k) •
          stepGrad k (accAdaProxX stepGrad 0 γ η z₀ k) := by
  rw [accAdaProxZ_succ, proxGradStep_zero_regularizer, coe_accAdaProxMirrorStep _ 0 hγ hη,
    accAdaProxStepSize_apply, mul_div_assoc]

/-- In the unconstrained case `h = 0`, the mirror gradient mapping reduces to
`G̃_{z,k} = α_k • g_k(x_k)`. -/
theorem accAdaProxGradMap_zero_reg (stepGrad : ℕ → H → H) {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (z₀ : H) (k : ℕ) :
    accAdaProxGradMap stepGrad 0 γ η z₀ k =
      nesterovWeight k • stepGrad k (accAdaProxX stepGrad 0 γ η z₀ k) := by
  have hS : accAdaProxScale stepGrad 0 γ η z₀ k ≠ 0 :=
    (accAdaProxScale_pos _ 0 hγ η z₀ k).ne'
  rw [accAdaProxGradMap_apply, accAdaProxZ_succ_zero_reg stepGrad hγ hη.le,
    accAdaProxStepSize_apply, sub_sub_cancel, smul_smul]
  have hcoef : (accAdaProxScale stepGrad 0 γ η z₀ k / η) *
      (nesterovWeight k * (η / accAdaProxScale stepGrad 0 γ η z₀ k)) = nesterovWeight k := by
    field_simp [hη.ne', hS]
  rw [hcoef]

/-- In the unconstrained case `h = 0`, `S_t^2 = γ^2 + ∑ k < t, α_k^2 * ‖g_k(x_k)‖^2`. -/
theorem accAdaProxScale_sq_zero_reg (stepGrad : ℕ → H → H) {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (z₀ : H) (t : ℕ) :
    (accAdaProxScale stepGrad 0 γ η z₀ t) ^ 2 =
      γ ^ 2 + ∑ k ∈ range t,
        (nesterovWeight k) ^ 2 * ‖stepGrad k (accAdaProxX stepGrad 0 γ η z₀ k)‖ ^ 2 := by
  rw [accAdaProxScale_sq_eq_add_sum _ 0 hγ hη z₀ t]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  rw [accAdaProxGradMap_zero_reg stepGrad hγ hη z₀ k, norm_smul, Real.norm_eq_abs,
    abs_of_pos (nesterovWeight_pos k), mul_pow]

/-- In the unconstrained case `h = 0`, if `∑ k < t, ‖g_k(x_k)‖^2 ≤ M`, then
`S_t^2 ≤ γ^2 + (t + 1)^2 * M` (`O(t^2)` growth when gradient norms are square-summable). -/
theorem accAdaProxScale_sq_le_of_sum_grad_sq_le (stepGrad : ℕ → H → H) {γ η M : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (z₀ : H) (t : ℕ)
    (hsum : ∑ k ∈ range t, ‖stepGrad k (accAdaProxX stepGrad 0 γ η z₀ k)‖ ^ 2 ≤ M) :
    (accAdaProxScale stepGrad 0 γ η z₀ t) ^ 2 ≤ γ ^ 2 + ((t : ℝ) + 1) ^ 2 * M := by
  rw [accAdaProxScale_sq_zero_reg stepGrad hγ hη z₀ t]
  have hsum_le : ∑ k ∈ range t,
      (nesterovWeight k) ^ 2 * ‖stepGrad k (accAdaProxX stepGrad 0 γ η z₀ k)‖ ^ 2 ≤
      ((t : ℝ) + 1) ^ 2 *
        ∑ k ∈ range t, ‖stepGrad k (accAdaProxX stepGrad 0 γ η z₀ k)‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun k hk ↦ ?_
    have hk_lt : k < t := mem_range.1 hk
    have hk_le : (k : ℝ) + 2 ≤ (t : ℝ) + 1 := by exact_mod_cast (by omega : k + 2 ≤ t + 1)
    have hα_le : (nesterovWeight k) ^ 2 ≤ ((t : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (nesterovWeight_pos k).le ((nesterovWeight_le_add_two k).trans hk_le) 2
    exact mul_le_mul_of_nonneg_right hα_le (sq_nonneg _)
  have hM := mul_le_mul_of_nonneg_left hsum (sq_nonneg ((t : ℝ) + 1))
  linarith

end UnconstrainedReduction

end Papers.arxiv_2605_05944
