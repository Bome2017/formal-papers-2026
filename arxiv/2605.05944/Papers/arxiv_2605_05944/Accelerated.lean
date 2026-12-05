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

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Positivity

/-!
# Accelerated Convex Composite Convergence: Lipschitz Case

This module formalizes the Section 5.1 convergence analysis of the adaptive accelerated proximal
gradient method of Wang and Yurtsever (`arXiv:2605.05944v1`) for convex `G`-Lipschitz composite
optimization `F(x) = f(x) + h(x)` under bounded mirror iterates and `η > √2 * D / 2` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_05944.accLipConstAll`, `Papers.arxiv_2605_05944.accLipConst`,
  `Papers.arxiv_2605_05944.accLipConstAll_pos`, `Papers.arxiv_2605_05944.accLipConst_pos`:
  closed-form constants and positivity for the accelerated convex `G`-Lipschitz bounds.
* `Papers.arxiv_2605_05944.accAdaProx_stoch_convex_lipschitz_rate_all_t`,
  `Papers.arxiv_2605_05944.accAdaProx_stoch_convex_lipschitz_rate`: expected last-iterate
  `Õ((1 + σ) / √t)` convergence rates for convex `G`-Lipschitz `f`.
* `Papers.arxiv_2605_05944.accAdaProx_det_convex_lipschitz_rate_all_t`,
  `Papers.arxiv_2605_05944.accAdaProx_det_convex_lipschitz_rate`: deterministic
  `O(√(log t / t))` convergence rates without probability-space hypotheses.

## Source correspondence

Read against `main.tex` (`arXiv:2605.05944v1`):

* `\label{thm:cvx-lip-acc}` (`main.tex:1152-1263`): `accLipConstAll`, `accLipConst`,
  `accAdaProx_stoch_convex_lipschitz_rate_all_t`, `accAdaProx_stoch_convex_lipschitz_rate`.
* `\label{cor:lip-acc-deter}` (`main.tex:1266-1271`): `accAdaProx_det_convex_lipschitz_rate_all_t`,
  `accAdaProx_det_convex_lipschitz_rate`.

## Formalization Notes

* Edge case `t = 1` in `\label{thm:cvx-lip-acc}` (`main.tex:1152-1156`) and
  `\label{cor:lip-acc-deter}` (`main.tex:1266-1270`): at `t = 1` and `σ = 0`,
  `log((1 + σ^2) t^3) = log 1 = 0` and `log t = log 1 = 0`, so the stated right-hand side
  vanishes even when `F(y_2) - F* > 0`. Both the `2 ≤ t` bound and the `log(1 + (1 + σ^2) t^3)`
  repair valid for all `1 ≤ t` are formalized.
* Non-uniformity in `σ > 0` at `t = 1` in `\label{thm:cvx-lip-acc}` (`main.tex:1152-1156`): no
  constant independent of `(t, σ)` satisfies the bound at `t = 1` as `σ → 0^+` (see
  `Papers.arxiv_2605_05944.Counterexamples`).
* Unused stochastic assumption in `\label{cor:lip-acc-deter}` (`main.tex:1267`): the deterministic
  corollary is proved purely deterministically without probability-space or stochastic-oracle
  hypotheses.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_05944

/-! ### Accelerated Convergence Rates: Convex Lipschitz Case -/

section LipschitzRates

/-- Closed-form problem-dependent constant in the shifted-logarithm accelerated convex Lipschitz
convergence rate valid for all `t ≥ 1` (depending strictly on `(G, γ, η, D)`). -/
def accLipConstAll (G γ η D : ℝ) : ℝ :=
  let ρ := 1 - D ^ 2 / (2 * η ^ 2)
  let C := (4 * (2 * G + 1) / (γ * η * ρ)) ^ 2 * 8 * (η ^ 2 + D ^ 2)
  let M := max (1 / ρ) 1
  let K := 3 * M + C
  4 * (γ * η / Real.sqrt (Real.log 2) + (2 * G + 1) * Real.sqrt (8 * (η ^ 2 + D ^ 2)) *
    (Real.sqrt (Real.log (max K 1 + 1) / Real.log 2) + 1))

theorem accLipConstAll_def (G γ η D : ℝ) :
    accLipConstAll G γ η D =
      let ρ := 1 - D ^ 2 / (2 * η ^ 2)
      let C := (4 * (2 * G + 1) / (γ * η * ρ)) ^ 2 * 8 * (η ^ 2 + D ^ 2)
      let M := max (1 / ρ) 1
      let K := 3 * M + C
      4 * (γ * η / Real.sqrt (Real.log 2) + (2 * G + 1) * Real.sqrt (8 * (η ^ 2 + D ^ 2)) *
        (Real.sqrt (Real.log (max K 1 + 1) / Real.log 2) + 1)) := by rfl

/-- Closed-form problem-dependent constant in the accelerated convex Lipschitz convergence rate for
`t ≥ 2` (depending strictly on `(G, γ, η, D)`). -/
def accLipConst (G γ η D : ℝ) : ℝ :=
  (Real.sqrt (Real.log 2 / Real.log 2) + 1) * accLipConstAll G γ η D

theorem accLipConst_def (G γ η D : ℝ) :
    accLipConst G γ η D =
      (Real.sqrt (Real.log 2 / Real.log 2) + 1) * accLipConstAll G γ η D := by rfl

theorem accLipConstAll_pos {G γ η D : ℝ} (hG : 0 < G) (hγ : 0 < γ) (hD : 0 < D)
    (hηD : Real.sqrt 2 * D / 2 < η) : 0 < accLipConstAll G γ η D := by
  have ⟨hη, hρ⟩ := accAdaProx_mirror_param_pos hD hηD
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [accLipConstAll_def]; positivity

theorem accLipConst_pos {G γ η D : ℝ} (hG : 0 < G) (hγ : 0 < γ) (hD : 0 < D)
    (hηD : Real.sqrt 2 * D / 2 < η) : 0 < accLipConst G γ η D := by
  rw [accLipConst_def]
  exact mul_pos (by positivity) (accLipConstAll_pos hG hγ hD hηD)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma acc_lip_pointwise {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    {G : ℝ} (hG : 0 < G) (hlip : ∀ x y : H, |f y - f x| ≤ G * ‖y - x‖)
    {subgradF : H → H}
    (hsub : ∀ x : H, subgradF x ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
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
    let δ := fun k ↦ subgradF (accAdaProxX stepGrad h γ η z₀ k) -
      stepGrad k (accAdaProxX stepGrad h γ η z₀ k)
    (nesterovWeight (t - 1)) ^ 2 * (compositeObj f h (ySeq t) - compositeObj f h xStar) +
        (η - D ^ 2 / (2 * η)) * SSeq t ≤
      γ * η + 2 * G * Real.sqrt (2 * (η ^ 2 + D ^ 2) * ∑ k ∈ range t, (nesterovWeight k) ^ 2) *
          Real.sqrt (Real.log (SSeq t / γ)) +
        ∑ k ∈ range t, nesterovWeight k * ⟪δ k, zSeq (k + 1) - zSeq k⟫ +
        ∑ k ∈ range t, nesterovWeight k * ⟪δ k, zSeq k - xStar⟫ := by
  intro ySeq zSeq SSeq δ
  let GSeq := accAdaProxGradMap stepGrad h γ η z₀
  let Δ : ℕ → ℝ := fun k ↦ compositeObj f h (ySeq k) - compositeObj f h xStar
  have hstep : ∀ k, (nesterovWeight k) ^ 2 * Δ (k + 1) -
      ((if k = 0 then (0 : ℝ) else (nesterovWeight (k - 1)) ^ 2) * Δ k) ≤
      nesterovWeight k * ⟪δ k, zSeq (k + 1) - zSeq k⟫ + nesterovWeight k * ⟪δ k, zSeq k - xStar⟫ +
        (SSeq k / (2 * η)) * (‖zSeq k - xStar‖ ^ 2 - ‖zSeq (k + 1) - xStar‖ ^ 2) -
        (η / 2) * (‖GSeq k‖ ^ 2 / SSeq k) + 2 * G * η * nesterovWeight k * (‖GSeq k‖ / SSeq k) := by
    intro k
    have hdesc := accAdaProx_convex_lipschitz_descent hf_conv hG hlip hsub hh hlsc hh_conv
      hγ hη hz₀ stepGrad k hxStar
    have hcomb := accAdaProx_weighted_step_combine hγ hη z₀ xStar stepGrad subgradF k
      (rem := -((nesterovWeight k)⁻¹ ^ 2 / (2 * accAdaProxStepSize stepGrad h γ η z₀ k) *
        ‖zSeq (k + 1) - zSeq k‖ ^ 2) + 2 * G * (nesterovWeight k)⁻¹ * ‖zSeq (k + 1) - zSeq k‖)
      (by linarith)
    have hα := (nesterovWeight_pos k).ne'
    have hS := (accAdaProxScale_pos stepGrad h hγ η z₀ k).ne'
    have hηk : accAdaProxStepSize stepGrad h γ η z₀ k = η / SSeq k :=
      accAdaProxStepSize_apply _ _ _ _ _ _
    have hdz : ‖zSeq (k + 1) - zSeq k‖ = η * (‖GSeq k‖ / SSeq k) := by
      rw [norm_accAdaProxZ_succ_sub _ h hγ hη z₀ k]; ring
    have hrem : (nesterovWeight k) ^ 2 *
        (-((nesterovWeight k)⁻¹ ^ 2 / (2 * accAdaProxStepSize stepGrad h γ η z₀ k) *
          ‖zSeq (k + 1) - zSeq k‖ ^ 2) + 2 * G * (nesterovWeight k)⁻¹ * ‖zSeq (k + 1) - zSeq k‖) =
        -(η / 2) * (‖GSeq k‖ ^ 2 / SSeq k) +
          2 * G * η * nesterovWeight k * (‖GSeq k‖ / SSeq k) := by
      rw [hηk, hdz]; field_simp [hα, hη.ne', hS]
    linarith
  have hsum := sum_le_sum fun k (_ : k ∈ range t) ↦ hstep k
  rw [← accAdaProx_weighted_tel z₀ xStar stepGrad ht, sum_add_distrib, sum_sub_distrib,
    sum_add_distrib, sum_add_distrib] at hsum
  have hlog_sum : ∑ k ∈ range t, 2 * G * η * nesterovWeight k * (‖GSeq k‖ / SSeq k) ≤
      2 * G * Real.sqrt (2 * (η ^ 2 + D ^ 2) * ∑ k ∈ range t, (nesterovWeight k) ^ 2) *
        Real.sqrt (Real.log (SSeq t / γ)) := by
    have hcs := (Real.sum_mul_le_sqrt_mul_sqrt (range t) nesterovWeight
      (fun k ↦ ‖GSeq k‖ / SSeq k)).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt <| by
        simpa only [div_pow] using accAdaProx_gradMap_ratio_sq_sum_le hγ hη stepGrad hz_step_bd t)
      (Real.sqrt_nonneg _))
    have hfac : η ^ 2 * (2 * (1 + D ^ 2 / η ^ 2)) = 2 * (η ^ 2 + D ^ 2) := by field_simp [hη.ne']
    have hsq_rhs : η * (Real.sqrt (∑ k ∈ range t, (nesterovWeight k) ^ 2) *
          Real.sqrt (2 * (1 + D ^ 2 / η ^ 2) * Real.log (SSeq t / γ))) =
        Real.sqrt (2 * (η ^ 2 + D ^ 2) * ∑ k ∈ range t, (nesterovWeight k) ^ 2) *
          Real.sqrt (Real.log (SSeq t / γ)) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * (1 + D ^ 2 / η ^ 2)),
        Real.sqrt_mul (by positivity : 0 ≤ 2 * (η ^ 2 + D ^ 2))]
      calc η * (Real.sqrt (∑ k ∈ range t, (nesterovWeight k) ^ 2) *
            (Real.sqrt (2 * (1 + D ^ 2 / η ^ 2)) * Real.sqrt (Real.log (SSeq t / γ))))
          = (Real.sqrt (η ^ 2) * Real.sqrt (2 * (1 + D ^ 2 / η ^ 2))) *
              Real.sqrt (∑ k ∈ range t, (nesterovWeight k) ^ 2) *
              Real.sqrt (Real.log (SSeq t / γ)) := by rw [Real.sqrt_sq hη.le]; ring
        _ = Real.sqrt (2 * (η ^ 2 + D ^ 2)) *
              Real.sqrt (∑ k ∈ range t, (nesterovWeight k) ^ 2) *
              Real.sqrt (Real.log (SSeq t / γ)) := by
            rw [← Real.sqrt_mul (sq_nonneg η), hfac]
    calc ∑ k ∈ range t, 2 * G * η * nesterovWeight k * (‖GSeq k‖ / SSeq k)
        = 2 * G * η * ∑ k ∈ range t, nesterovWeight k * (‖GSeq k‖ / SSeq k) := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 2 * G * η * (Real.sqrt (∑ k ∈ range t, (nesterovWeight k) ^ 2) *
            Real.sqrt (2 * (1 + D ^ 2 / η ^ 2) * Real.log (SSeq t / γ))) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = 2 * G * Real.sqrt (2 * (η ^ 2 + D ^ 2) * ∑ k ∈ range t, (nesterovWeight k) ^ 2) *
            Real.sqrt (Real.log (SSeq t / γ)) := by rw [mul_assoc (2 * G) η _, hsq_rhs]; ring
  linarith [accAdaProx_gradMap_sqrt_sum_lower hγ hη stepGrad hz_step_bd t,
    accAdaProx_abel_z_diff_sum SSeq zSeq xStar hη (fun k ↦ accAdaProxScale_pos _ h hγ η z₀ k)
      (accAdaProxScale_mono _ h hγ η z₀) hz_dist_bd t]

private lemma acc_lip_solve_scale {G γ η D σ W x : ℝ} (hG : 0 < G) (hγ : 0 < γ) (hD : 0 < D)
    (hηD : Real.sqrt 2 * D / 2 < η) (hσ : 0 ≤ σ) (hW_nn : 0 ≤ W) {U : ℝ} (hU : 1 ≤ U)
    (hW2 : W ^ 2 ≤ 8 * (η ^ 2 + D ^ 2) * U) (hx_ge : 1 ≤ x)
    (hx_le : (γ * η * (1 - D ^ 2 / (2 * η ^ 2))) * x ≤
      γ * η + (2 * G + σ) * W * Real.sqrt (Real.log x)) :
    let ρ := 1 - D ^ 2 / (2 * η ^ 2)
    let C := (4 * (2 * G + 1) / (γ * η * ρ)) ^ 2 * 8 * (η ^ 2 + D ^ 2)
    let M := max (1 / ρ) 1
    let K := 3 * M + C
    Real.sqrt (Real.log x) ≤
      (Real.sqrt (Real.log (max K 1 + 1) / Real.log 2) + 1) *
        Real.sqrt (Real.log (1 + (1 + σ ^ 2) * U)) := by
  intro ρ C M K
  have ⟨hη, hρ⟩ := accAdaProx_mirror_param_pos hD hηD
  have hρ_pos : 0 < ρ := hρ
  have hden_pos : 0 < γ * η * ρ := mul_pos (mul_pos hγ hη) hρ_pos
  set a := (2 * G + σ) * W / (γ * η * ρ)
  set b := 1 / ρ
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge
  have ha_nn : 0 ≤ a := by positivity
  have hx_div : x ≤ a * Real.sqrt (Real.log x) + b := by
    change (γ * η * ρ) * x ≤ _ at hx_le
    have h1 := (le_div_iff₀' hden_pos).2 hx_le
    have hR : (γ * η + (2 * G + σ) * W * Real.sqrt (Real.log x)) / (γ * η * ρ) =
        a * Real.sqrt (Real.log x) + b := by
      simp only [a, b]; field_simp [hγ.ne', hη.ne', hρ_pos.ne']; ring
    linarith
  have hlog_x : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
  have hquad_in : (Real.sqrt x) ^ 2 ≤ a * Real.sqrt x + b := by
    rw [Real.sq_sqrt hx_pos.le]
    have hsqrt_le : Real.sqrt (Real.log x) ≤ Real.sqrt x := Real.sqrt_le_sqrt hlog_x
    exact hx_div.trans (by gcongr)
  have hquad := lemma_quadratic hquad_in
  rw [Real.sq_sqrt hx_pos.le] at hquad
  have h2G_sq : (2 * G + σ) ^ 2 ≤ 2 * (2 * G + 1) ^ 2 * (1 + σ ^ 2) := by
    have h1 : (2 * G + σ) ^ 2 ≤ (2 * G + 1) ^ 2 * (1 + σ) ^ 2 :=
      (pow_le_pow_left₀ (by positivity) (by nlinarith) 2).trans_eq (mul_pow _ _ 2)
    have h2 : (1 + σ) ^ 2 ≤ 2 * (1 + σ ^ 2) := by nlinarith [sq_nonneg (1 - σ)]
    nlinarith [sq_nonneg (2 * G + 1)]
  have ha2 : a ^ 2 ≤ C * (1 + σ ^ 2) * U := by
    have ha2_eq : a ^ 2 = (2 * G + σ) ^ 2 * W ^ 2 / (γ * η * ρ) ^ 2 := by
      simp only [a]; ring
    rw [ha2_eq]
    calc (2 * G + σ) ^ 2 * W ^ 2 / (γ * η * ρ) ^ 2
        ≤ (2 * (2 * G + 1) ^ 2 * (1 + σ ^ 2)) * (8 * (η ^ 2 + D ^ 2) * U) /
            (γ * η * ρ) ^ 2 := by gcongr
      _ = ((4 * (2 * G + 1) / (γ * η * ρ)) ^ 2 * (η ^ 2 + D ^ 2)) * (1 + σ ^ 2) * U := by
          field_simp [hγ.ne', hη.ne', hρ_pos.ne']; ring
      _ ≤ C * (1 + σ ^ 2) * U := by
          simp only [C]
          have hpos : 0 ≤ (4 * (2 * G + 1) / (γ * η * ρ)) ^ 2 * (η ^ 2 + D ^ 2) *
              (1 + σ ^ 2) * U := by positivity
          linarith
  set Z := 1 + (1 + σ ^ 2) * U
  have hZ2 : 2 ≤ Z := by nlinarith [sq_nonneg σ]
  have hbM : b ≤ M := le_max_left _ _
  have h1M : 1 ≤ M := le_max_right _ _
  have hC0 : 0 ≤ C := by positivity
  have ha2Z : a ^ 2 ≤ C * Z := ha2.trans (by
    have hle : (1 + σ ^ 2) * U ≤ Z := by simp only [Z]; linarith
    have := mul_le_mul_of_nonneg_left hle hC0
    linarith [show C * ((1 + σ ^ 2) * U) = C * (1 + σ ^ 2) * U by ring])
  have hx_up : x ≤ K * Z + 1 := by
    have h1 : 3 * M + C * Z ≤ (3 * M + C) * Z := by nlinarith
    linarith [show (3 * M + C) * Z = K * Z by rfl]
  exact (Real.sqrt_le_sqrt (Real.log_le_log hx_pos hx_up)).trans
    (sqrt_log_affine_le_const_mul (by positivity : 0 ≤ K) hZ2)

private lemma acc_lip_finish {G γ η D σ W t : ℝ} (hG : 0 < G) (hγ : 0 < γ) (hD : 0 < D)
    (hηD : Real.sqrt 2 * D / 2 < η) (hσ : 0 ≤ σ) (ht1 : 1 ≤ t)
    {x : ℝ} (hW_nn : 0 ≤ W) (hW2 : W ^ 2 ≤ 8 * (η ^ 2 + D ^ 2) * t ^ 3) (hx_ge : 1 ≤ x)
    (hx_le : (γ * η * (1 - D ^ 2 / (2 * η ^ 2))) * x ≤
      γ * η + (2 * G + σ) * W * Real.sqrt (Real.log x))
    {gap α_sq : ℝ} (hgap_nn : 0 ≤ gap) (hα : t ^ 2 / 4 ≤ α_sq)
    (hmain : α_sq * gap ≤ γ * η + (2 * G + σ) * W * Real.sqrt (Real.log x)) :
    gap ≤ accLipConstAll G γ η D *
      ((1 + σ) * Real.sqrt (Real.log (1 + (1 + σ ^ 2) * t ^ 3)) / Real.sqrt t) := by
  have ⟨hη, _⟩ := accAdaProx_mirror_param_pos hD hηD
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have ht3_ge1 : 1 ≤ t ^ 3 := one_le_pow₀ ht1
  have hlogx := acc_lip_solve_scale hG hγ hD hηD hσ hW_nn ht3_ge1 hW2 hx_ge hx_le
  dsimp only at hlogx
  set ρ := 1 - D ^ 2 / (2 * η ^ 2)
  set C := (4 * (2 * G + 1) / (γ * η * ρ)) ^ 2 * 8 * (η ^ 2 + D ^ 2)
  set K := 3 * max (1 / ρ) 1 + C
  set S := Real.sqrt (Real.log (max K 1 + 1) / Real.log 2) + 1
  set Z := 1 + (1 + σ ^ 2) * t ^ 3
  have hZ2 : 2 ≤ Z := by nlinarith [sq_nonneg σ]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hslog2_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.2 hlog2_pos
  have h1_le_sqrtZ : 1 ≤ Real.sqrt (Real.log Z) / Real.sqrt (Real.log 2) :=
    (one_le_div hslog2_pos).2 (Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) hZ2))
  have h1_le_t32 : 1 ≤ t ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow ht1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have h1_le_sig : 1 ≤ (1 + σ) * t ^ ((3 : ℝ) / 2) := by nlinarith
  have hterm1 : γ * η ≤ (γ * η / Real.sqrt (Real.log 2)) *
      ((1 + σ) * t ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log Z)) := by
    have hmul := mul_le_mul h1_le_sig h1_le_sqrtZ zero_le_one (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ γ * η)
    linarith [show γ * η * ((1 + σ) * t ^ ((3 : ℝ) / 2) *
        (Real.sqrt (Real.log Z) / Real.sqrt (Real.log 2))) =
      (γ * η / Real.sqrt (Real.log 2)) *
        ((1 + σ) * t ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log Z)) by ring]
  have hrpow : Real.sqrt (t ^ 3) = t ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast t 3, ← Real.rpow_mul ht_pos.le]
    norm_num
  have hW_le : W ≤ Real.sqrt (8 * (η ^ 2 + D ^ 2)) * t ^ ((3 : ℝ) / 2) := by
    rw [← Real.sqrt_sq hW_nn]
    exact (Real.sqrt_le_sqrt hW2).trans_eq (by rw [Real.sqrt_mul (by positivity), hrpow])
  have h2G_σ : 2 * G + σ ≤ (2 * G + 1) * (1 + σ) := by nlinarith
  have hterm2 : (2 * G + σ) * W * Real.sqrt (Real.log x) ≤
      ((2 * G + 1) * Real.sqrt (8 * (η ^ 2 + D ^ 2)) * S) *
        ((1 + σ) * t ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log Z)) := by
    have h1 : (2 * G + σ) * W ≤ ((2 * G + 1) * (1 + σ)) *
        (Real.sqrt (8 * (η ^ 2 + D ^ 2)) * t ^ ((3 : ℝ) / 2)) :=
      mul_le_mul h2G_σ hW_le hW_nn (by positivity)
    have h2 := mul_le_mul h1 hlogx (Real.sqrt_nonneg _) (by positivity)
    exact h2.trans_eq (by ring)
  have hC_eq : 4 * (γ * η / Real.sqrt (Real.log 2) +
      (2 * G + 1) * Real.sqrt (8 * (η ^ 2 + D ^ 2)) * S) = accLipConstAll G γ η D := by
    rw [accLipConstAll_def]
  have hquad_gap : (t ^ 2 / 4) * gap ≤
      (accLipConstAll G γ η D / 4) * ((1 + σ) * t ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log Z)) := by
    have hα_le := mul_le_mul_of_nonneg_right hα hgap_nn
    have hsum : γ * η + (2 * G + σ) * W * Real.sqrt (Real.log x) ≤
        (accLipConstAll G γ η D / 4) *
          ((1 + σ) * t ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log Z)) := by
      have := add_le_add hterm1 hterm2
      rw [← add_mul] at this
      exact this.trans_eq (by rw [← hC_eq]; ring)
    exact hα_le.trans (hmain.trans hsum)
  have hpow_div : t ^ ((3 : ℝ) / 2) / t ^ 2 = (Real.sqrt t)⁻¹ := by
    have h1 : t ^ ((3 : ℝ) / 2) = t * Real.sqrt t := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add ht_pos,
        Real.rpow_one, Real.sqrt_eq_rpow]
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
    rw [h1]
    calc t * Real.sqrt t / t ^ 2
        = Real.sqrt t / t := by field_simp [ht_pos.ne']
      _ = Real.sqrt t / (Real.sqrt t * Real.sqrt t) := by rw [hsq]
      _ = (Real.sqrt t)⁻¹ := by field_simp [(Real.sqrt_pos.2 ht_pos).ne']
  have hmul := mul_le_mul_of_nonneg_left hquad_gap (by positivity : 0 ≤ 4 / t ^ 2)
  have hlhs_eq : 4 / t ^ 2 * (t ^ 2 / 4 * gap) = gap := by field_simp [ht_pos.ne']
  have hrhs_eq : 4 / t ^ 2 * ((accLipConstAll G γ η D / 4) *
        ((1 + σ) * t ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log Z))) =
      accLipConstAll G γ η D * ((1 + σ) * Real.sqrt (Real.log Z) / Real.sqrt t) := by
    calc 4 / t ^ 2 * ((accLipConstAll G γ η D / 4) *
          ((1 + σ) * t ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log Z)))
        = accLipConstAll G γ η D *
            ((1 + σ) * Real.sqrt (Real.log Z) * (t ^ ((3 : ℝ) / 2) / t ^ 2)) := by ring
      _ = accLipConstAll G γ η D * ((1 + σ) * Real.sqrt (Real.log Z) / Real.sqrt t) := by
          rw [hpow_div]; ring
  exact hlhs_eq.symm.trans_le (hmul.trans_eq hrhs_eq)

private lemma integrable_sum_range_acc {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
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

/-- Expected convergence rate of the accelerated iterate `y_t` for convex `G`-Lipschitz `f` valid
for all `t ≥ 1` with shifted logarithm `log (1 + (1 + σ^2) * t^3)`. -/
theorem accAdaProx_stoch_convex_lipschitz_rate_all_t {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    {G : ℝ} (hG : 0 < G) (hlip : ∀ x y : H, |f y - f x| ≤ G * ‖y - x‖)
    {subgradF : H → H}
    (hsub : ∀ x : H, subgradF x ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f h) univ xStar)
    {g : ℕ → Ω → H} (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    (hg_L2 : ∀ k, MemLp (g k) 2 μ)
    {γ η D : ℝ} (hγ : 0 < γ) (hD : 0 < D) (hηD : Real.sqrt 2 * D / 2 < η)
    {z₀ : H} (hz₀ : h z₀ ≠ ⊤)
    (hunbiased : ∀ k, μ[g k | ℱ k] =ᵐ[μ]
      fun ω ↦ subgradF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k))
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ k, μ[fun ω ↦ ‖g k ω -
      subgradF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hz_step_bd : ∀ ω k,
      ‖accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ (k + 1) -
        accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k‖ ≤ D)
    (hz_dist_bd : ∀ ω k, ‖accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k - xStar‖ ≤ D)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, (compositeObj f h (accAdaProxY (fun j _ ↦ g j ω) h γ η z₀ t) - optVal f h) ∂μ ≤
      accLipConstAll G γ η D *
        ((1 + σ) * Real.sqrt (Real.log (1 + (1 + σ ^ 2) * (t : ℝ) ^ 3)) / Real.sqrt (t : ℝ)) := by
  have ⟨hη, hρ⟩ := accAdaProx_mirror_param_pos hD hηD
  have hbdd := bddBelow_of_isMinOn_erealCompositeObj hh hmin
  have hxStar : h xStar ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hh hmin
  have hopt : optVal f h = compositeObj f h xStar :=
    optVal_eq_of_isMinOn_erealCompositeObj hh hmin
  have hf_cont : Continuous f := Metric.continuous_iff.2 fun x ε hε ↦ ⟨ε / G, div_pos hε hG,
    fun y hy ↦ by
      rw [dist_eq_norm] at hy
      rw [Real.dist_eq]
      exact (hlip x y).trans_lt
        ((mul_lt_mul_of_pos_left hy hG).trans_eq (mul_div_cancel₀ ε hG.ne'))⟩
  let y : ℕ → Ω → H := fun k ω ↦ accAdaProxY (fun j _ ↦ g j ω) h γ η z₀ k
  let z : ℕ → Ω → H := fun k ω ↦ accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k
  let S : ℕ → Ω → ℝ := fun k ω ↦ accAdaProxScale (fun j _ ↦ g j ω) h γ η z₀ k
  let δ : ℕ → Ω → H := fun k ω ↦
    subgradF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k) - g k ω
  let W := Real.sqrt (2 * (η ^ 2 + D ^ 2) * ∑ k ∈ range t, (nesterovWeight k) ^ 2)
  obtain ⟨hratio_ge, hratio_int, hlog_int, hsqrtlog_int⟩ :=
    accAdaProx_integrable_scale_log (μ := μ) ℱ hg_meas hh hlsc hh_conv hγ hη z₀ hz_step_bd t
  have hpt : ∀ ω, (nesterovWeight (t - 1)) ^ 2 * (compositeObj f h (y t ω) - optVal f h) +
      (η - D ^ 2 / (2 * η)) * S t ω ≤
      γ * η + 2 * G * W * Real.sqrt (Real.log (S t ω / γ)) +
        ∑ k ∈ range t, nesterovWeight k * ⟪δ k ω, z (k + 1) ω - z k ω⟫ +
        ∑ k ∈ range t, nesterovWeight k * ⟪δ k ω, z k ω - xStar⟫ := fun ω ↦ by
    rw [hopt]
    exact acc_lip_pointwise hf_conv hG hlip hsub hh hlsc hh_conv hγ hη hz₀ hxStar
      (fun j _ ↦ g j ω) (hz_step_bd ω) (hz_dist_bd ω) t ht
  have hS_nn : ∀ ω, 0 ≤ (η - D ^ 2 / (2 * η)) * S t ω := fun ω ↦ by
    have hηρ : 0 < η - D ^ 2 / (2 * η) := by
      have : η - D ^ 2 / (2 * η) = η * (1 - D ^ 2 / (2 * η ^ 2)) := by field_simp [hη.ne']
      rw [this]; exact mul_pos hη hρ
    exact mul_nonneg hηρ.le (accAdaProxScale_pos _ h hγ η z₀ t).le
  have hgap_pt : ∀ ω, (nesterovWeight (t - 1)) ^ 2 * (compositeObj f h (y t ω) - optVal f h) ≤
      (γ * η + 2 * G * W * Real.sqrt (Real.log (S t ω / γ))) +
        ∑ k ∈ range t, nesterovWeight k * ⟪δ k ω, z (k + 1) ω - z k ω⟫ +
        ∑ k ∈ range t, nesterovWeight k * ⟪δ k ω, z k ω - xStar⟫ := fun ω ↦
    by linarith [hpt ω, hS_nn ω]
  have hB_int : Integrable (fun ω ↦ γ * η + 2 * G * W * Real.sqrt (Real.log (S t ω / γ))) μ :=
    (integrable_const _).add (hsqrtlog_int.const_mul _)
  have hgap_int := accAdaProx_integrable_gap ℱ hf_cont hh hlsc hh_conv hγ hη hz₀ hmin hg_meas
    hg_L2 hunbiased hvar hz_step_bd hz_dist_bd hB_int hgap_pt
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
    (integrable_sum_range_acc hip1_term_int t).1
  have hip2_eq : ∀ k, Integrable (fun ω ↦ nesterovWeight k * ⟪δ k ω, z k ω - xStar⟫) μ ∧
      ∫ ω, nesterovWeight k * ⟪δ k ω, z k ω - xStar⟫ ∂μ = 0 := fun k ↦ by
    have hk := accAdaProx_integrable_noise_z_sub_eq_zero (μ := μ) ℱ hh hlsc hh_conv hγ hη (D := D)
      hg_meas hg_L2 hunbiased hvar hz_dist_bd k
    exact ⟨hk.1.const_mul _, by rw [integral_const_mul, hk.2, mul_zero]⟩
  have hip2_sum := integrable_sum_range_acc (fun k ↦ (hip2_eq k).1) t
  have hip2_int := hip2_sum.1
  have hip2_zero : ∫ ω, (∑ k ∈ range t, nesterovWeight k * ⟪δ k ω, z k ω - xStar⟫) ∂μ = 0 := by
    rw [hip2_sum.2]
    exact sum_eq_zero fun k _ ↦ (hip2_eq k).2
  have hS_int : Integrable (fun ω ↦ (η - D ^ 2 / (2 * η)) * S t ω) μ := by
    have hS_eq' : (fun ω ↦ (η - D ^ 2 / (2 * η)) * S t ω) =
        fun ω ↦ ((η - D ^ 2 / (2 * η)) * γ) * (S t ω / γ) := by
      ext ω; field_simp [hγ.ne']
    rw [hS_eq']; exact hratio_int.const_mul _
  have hlhs_int := (hgap_int.const_mul ((nesterovWeight (t - 1)) ^ 2)).add hS_int
  have hB1_int : Integrable (fun ω ↦ (γ * η + 2 * G * W * Real.sqrt (Real.log (S t ω / γ))) +
      ∑ k ∈ range t, nesterovWeight k * ⟪δ k ω, z (k + 1) ω - z k ω⟫) μ :=
    hB_int.add hip1_int
  have hrhs_int := hB1_int.add hip2_int
  have hint := integral_mono hlhs_int hrhs_int hpt
  simp only [Pi.add_apply] at hint
  rw [integral_add (hgap_int.const_mul _) hS_int, integral_const_mul] at hint
  rw [integral_add hB1_int hip2_int, hip2_zero, add_zero, integral_add hB_int hip1_int] at hint
  have hB_eq : ∫ ω, (γ * η + 2 * G * W * Real.sqrt (Real.log (S t ω / γ))) ∂μ =
      γ * η + 2 * G * W * ∫ ω, Real.sqrt (Real.log (S t ω / γ)) ∂μ := by
    rw [integral_add (integrable_const _) (hsqrtlog_int.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul]
  rw [hB_eq] at hint
  set E := ∫ ω, S t ω / γ ∂μ
  have hE_ge : 1 ≤ E := by
    calc (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂μ := by simp
      _ ≤ E := integral_mono (integrable_const _) hratio_int hratio_ge
  have hjensen : ∫ ω, Real.sqrt (Real.log (S t ω / γ)) ∂μ ≤ Real.sqrt (Real.log E) :=
    integral_sqrt_log_le_sqrt_log_integral (Filter.Eventually.of_forall hratio_ge) hratio_int
      hlog_int hsqrtlog_int
  have hip_bd := accAdaProx_stoch_inner_sum_le ℱ hh hlsc hh_conv hγ hη hD z₀ hg_meas hg_L2
    hunbiased hσ hvar hz_step_bd ht
  have hmain_rhs : γ * η + 2 * G * W * ∫ ω, Real.sqrt (Real.log (S t ω / γ)) ∂μ +
      ∫ ω, (∑ k ∈ range t, nesterovWeight k * ⟪δ k ω, z (k + 1) ω - z k ω⟫) ∂μ ≤
      γ * η + (2 * G + σ) * W * Real.sqrt (Real.log E) := by
    have hmul := mul_le_mul_of_nonneg_left hjensen (by positivity : 0 ≤ 2 * G * W)
    linarith [hip_bd]
  have hS_eq : ∫ ω, (η - D ^ 2 / (2 * η)) * S t ω ∂μ = (γ * η * (1 - D ^ 2 / (2 * η ^ 2))) * E := by
    have : (fun ω ↦ (η - D ^ 2 / (2 * η)) * S t ω) =
        fun ω ↦ (γ * η * (1 - D ^ 2 / (2 * η ^ 2))) * (S t ω / γ) := by
      ext ω; field_simp [hγ.ne', hη.ne']
    rw [this, integral_const_mul]
  have hgap_nn : 0 ≤ ∫ ω, (compositeObj f h (y t ω) - optVal f h) ∂μ :=
    integral_nonneg fun ω ↦ sub_optVal_nonneg hbdd
      ((apply_accAdaProx_ne_top_and_convex_le hh hlsc hh_conv hγ hη hz₀).2.1 t)
  have hgap_alpha_nn : 0 ≤ (nesterovWeight (t - 1)) ^ 2 *
      ∫ ω, (compositeObj f h (y t ω) - optVal f h) ∂μ :=
    mul_nonneg (sq_nonneg _) hgap_nn
  have hS_int_nn : 0 ≤ ∫ ω, (η - D ^ 2 / (2 * η)) * S t ω ∂μ := integral_nonneg hS_nn
  have hx_le : (γ * η * (1 - D ^ 2 / (2 * η ^ 2))) * E ≤
      γ * η + (2 * G + σ) * W * Real.sqrt (Real.log E) := by
    rw [← hS_eq]; linarith
  have hmain : (nesterovWeight (t - 1)) ^ 2 * ∫ ω, (compositeObj f h (y t ω) - optVal f h) ∂μ ≤
      γ * η + (2 * G + σ) * W * Real.sqrt (Real.log E) := by linarith
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (Nat.succ_le_iff.1 ht)
  have hW_le := accAdaProx_sqrt_sum_alpha_sq_le η D ht
  have hW2 : W ^ 2 ≤ 8 * (η ^ 2 + D ^ 2) * (t : ℝ) ^ 3 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hW_le 2
    have hrpow : ((t : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (t : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((t : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (Nat.cast_nonneg t)]
      norm_num
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity), hrpow] at h1
    change (Real.sqrt (2 * (η ^ 2 + D ^ 2) * ∑ k ∈ range t, (nesterovWeight k) ^ 2)) ^ 2 ≤ _
    rw [Real.sq_sqrt (by positivity)]
    exact h1
  exact acc_lip_finish hG hγ hD hηD hσ (by exact_mod_cast ht) (Real.sqrt_nonneg _) hW2 hE_ge
    hx_le hgap_nn (nesterovWeight_sq_div_le ht) hmain

/-- Expected convergence rate of the accelerated iterate `y_t` for convex `G`-Lipschitz `f` with
the exact paper RHS for all `t ≥ 2`. -/
theorem accAdaProx_stoch_convex_lipschitz_rate {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    {G : ℝ} (hG : 0 < G) (hlip : ∀ x y : H, |f y - f x| ≤ G * ‖y - x‖)
    {subgradF : H → H}
    (hsub : ∀ x : H, subgradF x ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f h) univ xStar)
    {g : ℕ → Ω → H} (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    (hg_L2 : ∀ k, MemLp (g k) 2 μ)
    {γ η D : ℝ} (hγ : 0 < γ) (hD : 0 < D) (hηD : Real.sqrt 2 * D / 2 < η)
    {z₀ : H} (hz₀ : h z₀ ≠ ⊤)
    (hunbiased : ∀ k, μ[g k | ℱ k] =ᵐ[μ]
      fun ω ↦ subgradF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k))
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ k, μ[fun ω ↦ ‖g k ω -
      subgradF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hz_step_bd : ∀ ω k,
      ‖accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ (k + 1) -
        accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k‖ ≤ D)
    (hz_dist_bd : ∀ ω k, ‖accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k - xStar‖ ≤ D)
    {t : ℕ} (ht : 2 ≤ t) :
    ∫ ω, (compositeObj f h (accAdaProxY (fun j _ ↦ g j ω) h γ η z₀ t) - optVal f h) ∂μ ≤
      accLipConst G γ η D *
        ((1 + σ) * Real.sqrt (Real.log ((1 + σ ^ 2) * (t : ℝ) ^ 3)) / Real.sqrt (t : ℝ)) := by
  have hall := accAdaProx_stoch_convex_lipschitz_rate_all_t ℱ hf_conv hG hlip hsub hh hlsc hh_conv
    hmin hg_meas hg_L2 hγ hD hηD hz₀ hunbiased hσ hvar hz_step_bd hz_dist_bd (by omega : 1 ≤ t)
  set U := (1 + σ ^ 2) * (t : ℝ) ^ 3
  have hU_ge : 2 ≤ U := by
    have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have h1s : 1 ≤ 1 + σ ^ 2 := le_add_of_nonneg_right (sq_nonneg σ)
    have h23 : (2 : ℝ) ^ 3 ≤ (t : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) ht2 3
    norm_num at h23
    nlinarith
  have hcmp := sqrt_log_affine_le_const_mul (K := (1 : ℝ)) (U := U) zero_le_one hU_ge
  rw [one_mul, add_comm U 1, max_self, show (1 + 1 : ℝ) = 2 by ring] at hcmp
  have hC_nn : 0 ≤ accLipConstAll G γ η D := (accLipConstAll_pos hG hγ hD hηD).le
  have hfac_nn : 0 ≤ accLipConstAll G γ η D * ((1 + σ) / Real.sqrt (t : ℝ)) :=
    mul_nonneg hC_nn (div_nonneg (by positivity) (Real.sqrt_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left hcmp hfac_nn
  have heq1 : accLipConstAll G γ η D * ((1 + σ) / Real.sqrt (t : ℝ)) *
      Real.sqrt (Real.log (1 + U)) =
      accLipConstAll G γ η D *
        ((1 + σ) * Real.sqrt (Real.log (1 + U)) / Real.sqrt (t : ℝ)) := by ring
  have heq2 : accLipConstAll G γ η D * ((1 + σ) / Real.sqrt (t : ℝ)) *
        ((Real.sqrt (Real.log 2 / Real.log 2) + 1) * Real.sqrt (Real.log U)) =
      accLipConst G γ η D * ((1 + σ) * Real.sqrt (Real.log U) / Real.sqrt (t : ℝ)) := by
    rw [accLipConst_def]; ring
  rw [heq1, heq2] at hmul
  exact hall.trans hmul

/-- Deterministic convergence rate of the accelerated iterate `y_t` for convex `G`-Lipschitz `f`
valid for all `t ≥ 1` with shifted logarithm `log (1 + t^3)` (no probability-space hypotheses). -/
theorem accAdaProx_det_convex_lipschitz_rate_all_t {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    {G : ℝ} (hG : 0 < G) (hlip : ∀ x y : H, |f y - f x| ≤ G * ‖y - x‖)
    {subgradF : H → H}
    (hsub : ∀ x : H, subgradF x ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f h) univ xStar)
    {γ η D : ℝ} (hγ : 0 < γ) (hD : 0 < D) (hηD : Real.sqrt 2 * D / 2 < η)
    {z₀ : H} (hz₀ : h z₀ ≠ ⊤)
    (hz_step_bd : ∀ k,
      ‖accAdaProxZ (fun _ ↦ subgradF) h γ η z₀ (k + 1) -
        accAdaProxZ (fun _ ↦ subgradF) h γ η z₀ k‖ ≤ D)
    (hz_dist_bd : ∀ k, ‖accAdaProxZ (fun _ ↦ subgradF) h γ η z₀ k - xStar‖ ≤ D)
    {t : ℕ} (ht : 1 ≤ t) :
    compositeObj f h (accAdaProxY (fun _ ↦ subgradF) h γ η z₀ t) - optVal f h ≤
      accLipConstAll G γ η D *
        (Real.sqrt (Real.log (1 + (t : ℝ) ^ 3)) / Real.sqrt (t : ℝ)) := by
  have hrate := accAdaProx_stoch_convex_lipschitz_rate_all_t (μ := Measure.dirac ())
    (Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl) hf_conv hG hlip hsub hh hlsc hh_conv
    hmin (g := fun k _ ↦ subgradF (accAdaProxX (fun _ ↦ subgradF) h γ η z₀ k))
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ memLp_const _) hγ hD hηD hz₀
    (fun k ↦ by
      rw [condExp_const ((Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl).le k) _]
      exact Filter.Eventually.of_forall fun _ ↦ by
        simp [(accAdaProx_const_seq subgradF h γ η z₀ k).2.2.2])
    le_rfl
    (fun k ↦ by
      have hzero : (fun _ : Unit ↦
          ‖subgradF (accAdaProxX (fun _ ↦ subgradF) h γ η z₀ k) -
            subgradF (accAdaProxX (fun j _ ↦ subgradF (accAdaProxX (fun _ ↦ subgradF)
              h γ η z₀ j)) h γ η z₀ k)‖ ^ 2) =ᵐ[Measure.dirac ()] 0 :=
        Filter.Eventually.of_forall fun _ ↦ by
          simp [(accAdaProx_const_seq subgradF h γ η z₀ k).2.2.2]
      filter_upwards [condExp_congr_ae hzero] with ω hω
      rw [hω, condExp_zero]
      norm_num)
    (fun _ k ↦ by
      rw [(accAdaProx_const_seq subgradF h γ η z₀ (k + 1)).2.1,
        (accAdaProx_const_seq subgradF h γ η z₀ k).2.1]
      exact hz_step_bd k)
    (fun _ k ↦ by
      rw [(accAdaProx_const_seq subgradF h γ η z₀ k).2.1]
      exact hz_dist_bd k)
    ht
  simpa [(accAdaProx_const_seq subgradF h γ η z₀ t).1] using hrate

/-- Deterministic convergence rate of the accelerated iterate `y_t` for convex `G`-Lipschitz `f`
for all `t ≥ 2` (no probability-space hypotheses). -/
theorem accAdaProx_det_convex_lipschitz_rate {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    {G : ℝ} (hG : 0 < G) (hlip : ∀ x y : H, |f y - f x| ≤ G * ‖y - x‖)
    {subgradF : H → H}
    (hsub : ∀ x : H, subgradF x ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f h) univ xStar)
    {γ η D : ℝ} (hγ : 0 < γ) (hD : 0 < D) (hηD : Real.sqrt 2 * D / 2 < η)
    {z₀ : H} (hz₀ : h z₀ ≠ ⊤)
    (hz_step_bd : ∀ k,
      ‖accAdaProxZ (fun _ ↦ subgradF) h γ η z₀ (k + 1) -
        accAdaProxZ (fun _ ↦ subgradF) h γ η z₀ k‖ ≤ D)
    (hz_dist_bd : ∀ k, ‖accAdaProxZ (fun _ ↦ subgradF) h γ η z₀ k - xStar‖ ≤ D)
    {t : ℕ} (ht : 2 ≤ t) :
    compositeObj f h (accAdaProxY (fun _ ↦ subgradF) h γ η z₀ t) - optVal f h ≤
      (Real.sqrt 3 * accLipConst G γ η D) *
        (Real.sqrt (Real.log (t : ℝ)) / Real.sqrt (t : ℝ)) := by
  have hall := accAdaProx_det_convex_lipschitz_rate_all_t hf_conv hG hlip hsub hh hlsc hh_conv hmin
    hγ hD hηD hz₀ hz_step_bd hz_dist_bd (by omega : 1 ≤ t)
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have ht3 : 2 ≤ (t : ℝ) ^ 3 := by
    have h23 : (2 : ℝ) ^ 3 ≤ (t : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) ht2 3
    norm_num at h23
    linarith
  have hcmp := sqrt_log_affine_le_const_mul (K := (1 : ℝ)) (U := (t : ℝ) ^ 3) zero_le_one ht3
  rw [one_mul, add_comm ((t : ℝ) ^ 3) 1, max_self, show (1 + 1 : ℝ) = 2 by ring] at hcmp
  have hlog3 : Real.sqrt (Real.log ((t : ℝ) ^ 3)) =
      Real.sqrt 3 * Real.sqrt (Real.log (t : ℝ)) := by
    rw [Real.log_pow, Real.sqrt_mul (by norm_num)]
    push_cast; rfl
  have hC_nn : 0 ≤ accLipConstAll G γ η D := (accLipConstAll_pos hG hγ hD hηD).le
  have hmul := mul_le_mul_of_nonneg_left hcmp
    (div_nonneg hC_nn (Real.sqrt_nonneg (t : ℝ)))
  have heq1 : accLipConstAll G γ η D / Real.sqrt (t : ℝ) *
      Real.sqrt (Real.log (1 + (t : ℝ) ^ 3)) =
      accLipConstAll G γ η D *
        (Real.sqrt (Real.log (1 + (t : ℝ) ^ 3)) / Real.sqrt (t : ℝ)) := by ring
  have heq2 : accLipConstAll G γ η D / Real.sqrt (t : ℝ) *
      ((Real.sqrt (Real.log 2 / Real.log 2) + 1) * Real.sqrt (Real.log ((t : ℝ) ^ 3))) =
      (Real.sqrt 3 * accLipConst G γ η D) *
        (Real.sqrt (Real.log (t : ℝ)) / Real.sqrt (t : ℝ)) := by
    rw [hlog3, accLipConst_def]; ring
  rw [heq1, heq2] at hmul
  exact hall.trans hmul

end LipschitzRates

end Papers.arxiv_2605_05944
