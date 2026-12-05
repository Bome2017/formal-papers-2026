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
# Convex Lipschitz Convergence Analysis of Adaptive Proximal Gradient

This module formalizes the Section 4.1 convergence analysis of the adaptive proximal gradient method
of Wang and Yurtsever (`arXiv:2605.05944v1`) for convex `G`-Lipschitz composite optimization
`F(x) = f(x) + h(x)` under bounded iterate distances in both stochastic and deterministic regimes
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_05944.cvxLipConstAll`, `Papers.arxiv_2605_05944.cvxLipConst`,
  `Papers.arxiv_2605_05944.cvxLipConstAll_pos`, `Papers.arxiv_2605_05944.cvxLipConst_pos`:
  explicit constants and positivity for the convex `G`-Lipschitz bounds.
* `Papers.arxiv_2605_05944.adaProx_stoch_convex_lipschitz_rate_all_t`,
  `Papers.arxiv_2605_05944.adaProx_stoch_convex_lipschitz_rate`: expected averaged-iterate
  `Õ((1 + σ) / √t)` convergence rates for nonsmooth `G`-Lipschitz convex `f`.
* `Papers.arxiv_2605_05944.adaProx_det_convex_lipschitz_rate_all_t`,
  `Papers.arxiv_2605_05944.adaProx_det_convex_lipschitz_rate`: deterministic `O(√(log t / t))`
  corollaries without probability-space hypotheses.

## Source correspondence

Read against `main.tex` (`arXiv:2605.05944v1`):

* `\label{thm:stoch-convex-nonsmooth}` (`main.tex:776-883`): `cvxLipConstAll`, `cvxLipConst`,
  `adaProx_stoch_convex_lipschitz_rate_all_t`, `adaProx_stoch_convex_lipschitz_rate`.
* `\label{cor:cvx-ns-deter}` (`main.tex:886-891`): `adaProx_det_convex_lipschitz_rate_all_t`,
  `adaProx_det_convex_lipschitz_rate`.

## Formalization Notes

* Edge case `t = 1` in `\label{thm:stoch-convex-nonsmooth}` (`main.tex:778-781`) and
  `\label{cor:cvx-ns-deter}` (`main.tex:887-890`): at `t = 1` and `σ = 0`,
  `log((1 + σ^2) * t) = log 1 = 0` and `log t = log 1 = 0`, so the stated right-hand side vanishes
  even when `F(x̄_1) - F* > 0`. Both the exact asymptotic bound for `2 ≤ t`
  (`adaProx_stoch_convex_lipschitz_rate`, `adaProx_det_convex_lipschitz_rate`) and the shifted
  logarithm repair valid for all `1 ≤ t` (`adaProx_stoch_convex_lipschitz_rate_all_t`,
  `adaProx_det_convex_lipschitz_rate_all_t`) are established.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_05944

section ConvexLipschitz

private lemma sqrt_add_le_add_sqrt_cvx {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
  have hsq : (Real.sqrt (u + v)) ^ 2 ≤ (Real.sqrt u + Real.sqrt v) ^ 2 := by
    rw [Real.sq_sqrt (by linarith), add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
    nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma sum_mul_le_sqrt_mul_sqrt_cvx (u v : ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ range t, u k * v k ≤
      Real.sqrt (∑ k ∈ range t, (u k) ^ 2) * Real.sqrt (∑ k ∈ range t, (v k) ^ 2) := by
  have hsq := sum_mul_sq_le_sq_mul_sq (range t) u v
  rw [← Real.sqrt_mul (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt (by positivity)).symm) (Real.sqrt_nonneg _)

/-- Closed-form constant valid for all `1 ≤ t` in the stochastic and deterministic convex
`G`-Lipschitz convergence bounds with shifted logarithm `log (1 + (1 + σ^2) * t)`, depending only
on `(G, γ, η, D, Δ₀)`. -/
def cvxLipConstAll (G γ η D Δ₀ : ℝ) : ℝ :=
  let a := ((2 * G + 1) * Real.sqrt (2 * (η ^ 2 + D ^ 2))) / (2 * γ * η)
  let b := 1 + Δ₀ / (2 * γ * η)
  let K₀ := Real.sqrt 2 * (2 * a * Real.sqrt (Real.log (a ^ 2 + 1)) + 2 * a + 2 * b + 1)
  let M₁ := (2 * G + 1) * Real.sqrt (2 * (η ^ 2 + D ^ 2))
  D ^ 2 / (2 * η) * (γ * K₀) + M₁ * Real.sqrt 2 * (Real.sqrt (Real.log K₀) + 1)

theorem cvxLipConstAll_def (G γ η D Δ₀ : ℝ) :
    cvxLipConstAll G γ η D Δ₀ =
      let a := ((2 * G + 1) * Real.sqrt (2 * (η ^ 2 + D ^ 2))) / (2 * γ * η)
      let b := 1 + Δ₀ / (2 * γ * η)
      let K₀ := Real.sqrt 2 * (2 * a * Real.sqrt (Real.log (a ^ 2 + 1)) + 2 * a + 2 * b + 1)
      let M₁ := (2 * G + 1) * Real.sqrt (2 * (η ^ 2 + D ^ 2))
      D ^ 2 / (2 * η) * (γ * K₀) +
        M₁ * Real.sqrt 2 * (Real.sqrt (Real.log K₀) + 1) := by rfl

/-- Closed-form constant for `2 ≤ t` in the stochastic and deterministic convex `G`-Lipschitz
convergence bounds, depending only on `(G, γ, η, D, Δ₀)`. -/
def cvxLipConst (G γ η D Δ₀ : ℝ) : ℝ :=
  cvxLipConstAll G γ η D Δ₀ * (Real.sqrt (Real.log 2 / Real.log 2) + 1)

theorem cvxLipConst_def (G γ η D Δ₀ : ℝ) :
    cvxLipConst G γ η D Δ₀ =
      cvxLipConstAll G γ η D Δ₀ * (Real.sqrt (Real.log 2 / Real.log 2) + 1) := by rfl

/-- Positivity of `cvxLipConstAll G γ η D Δ₀` for `G > 0, γ > 0, η > 0, D > 0, Δ₀ ≥ 0`. -/
theorem cvxLipConstAll_pos {G γ η D Δ₀ : ℝ} (hG : 0 < G) (hγ : 0 < γ) (hη : 0 < η) (hD : 0 < D)
    (hΔ₀ : 0 ≤ Δ₀) : 0 < cvxLipConstAll G γ η D Δ₀ := by
  rw [cvxLipConstAll_def]; dsimp only
  set a := ((2 * G + 1) * Real.sqrt (2 * (η ^ 2 + D ^ 2))) / (2 * γ * η)
  set K₀ := Real.sqrt 2 * (2 * a * Real.sqrt (Real.log (a ^ 2 + 1)) + 2 * a +
    2 * (1 + Δ₀ / (2 * γ * η)) + 1)
  have ha : 0 < a := by positivity
  have hlog_a : 0 ≤ Real.log (a ^ 2 + 1) := Real.log_nonneg (by nlinarith)
  have hK0_ge : 1 ≤ K₀ := by
    have hs2 : 1 ≤ Real.sqrt 2 := (Real.le_sqrt zero_le_one (by norm_num)).2 (by norm_num)
    have hlin : 1 ≤ 2 * a * Real.sqrt (Real.log (a ^ 2 + 1)) + 2 * a +
        2 * (1 + Δ₀ / (2 * γ * η)) + 1 := by
      have : 0 ≤ Δ₀ / (2 * γ * η) := by positivity
      nlinarith [mul_nonneg ha.le (Real.sqrt_nonneg (Real.log (a ^ 2 + 1)))]
    nlinarith
  have hlogK : 0 ≤ Real.log K₀ := Real.log_nonneg hK0_ge
  positivity

/-- Positivity of `cvxLipConst G γ η D Δ₀` for `G > 0, γ > 0, η > 0, D > 0, Δ₀ ≥ 0`. -/
theorem cvxLipConst_pos {G γ η D Δ₀ : ℝ} (hG : 0 < G) (hγ : 0 < γ) (hη : 0 < η) (hD : 0 < D)
    (hΔ₀ : 0 ≤ Δ₀) : 0 < cvxLipConst G γ η D Δ₀ := by
  rw [cvxLipConst_def]; exact mul_pos (cvxLipConstAll_pos hG hγ hη hD hΔ₀) (by positivity)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma log_two_ge_half_cvx : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at this; linarith

private lemma cvx_lip_scale_bound {a b B L U E : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hB_ge1 : 1 ≤ B) (hU2 : 2 ≤ U) (hB_sq : B ^ 2 ≤ 2 * U) (hL_sq : L ^ 2 = Real.log U)
    (hL_nn : 0 ≤ L) (hE_pos : 0 < E) (hE_log_in : E ≤ (a * B) * Real.sqrt (Real.log E) + b) :
    1 ≤ Real.sqrt 2 * L ∧
      E ≤ (Real.sqrt 2 * (2 * a * Real.sqrt (Real.log (a ^ 2 + 1)) + 2 * a + 2 * b + 1)) *
        (B * L) := by
  have hlog2_le : Real.log 2 ≤ Real.log U := Real.log_le_log (by norm_num) hU2
  have hL2_ge : (1 / 2 : ℝ) ≤ L ^ 2 := by linarith [log_two_ge_half_cvx]
  have hL_ge : 1 ≤ Real.sqrt 2 * L := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [one_pow, mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  have hsolved := lemma_sqrt_log (mul_pos ha (lt_of_lt_of_le zero_lt_one hB_ge1)) hE_pos hE_log_in
  have h2U : 2 * U ≤ U ^ 2 := by nlinarith
  have hprod : (a * B) ^ 2 + 1 ≤ (a ^ 2 + 1) * U ^ 2 := by
    have hAB : (a * B) ^ 2 = a ^ 2 * B ^ 2 := by ring
    have h1U : 1 ≤ U ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left (hB_sq.trans h2U) (sq_nonneg a)
    linarith
  have hlog_le : Real.log ((a * B) ^ 2 + 1) ≤ Real.log (a ^ 2 + 1) + 2 * L ^ 2 := by
    calc Real.log ((a * B) ^ 2 + 1)
        ≤ Real.log ((a ^ 2 + 1) * U ^ 2) := Real.log_le_log (by positivity) hprod
      _ = Real.log (a ^ 2 + 1) + 2 * L ^ 2 := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, hL_sq]; ring
  have hlog_a : 0 ≤ Real.log (a ^ 2 + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (sq_nonneg a))
  have hsqrt_A : Real.sqrt (Real.log ((a * B) ^ 2 + 1)) ≤
      Real.sqrt (Real.log (a ^ 2 + 1)) + Real.sqrt 2 * L := by
    calc Real.sqrt (Real.log ((a * B) ^ 2 + 1))
        ≤ Real.sqrt (Real.log (a ^ 2 + 1) + 2 * L ^ 2) := Real.sqrt_le_sqrt hlog_le
      _ ≤ Real.sqrt (Real.log (a ^ 2 + 1)) + Real.sqrt (2 * L ^ 2) :=
          sqrt_add_le_add_sqrt_cvx hlog_a (by positivity)
      _ = Real.sqrt (Real.log (a ^ 2 + 1)) + Real.sqrt 2 * L := by
          rw [Real.sqrt_mul two_pos.le, Real.sqrt_sq hL_nn]
  have hmulA : 2 * (a * B) * Real.sqrt (Real.log ((a * B) ^ 2 + 1)) ≤
      2 * a * B * (Real.sqrt (Real.log (a ^ 2 + 1)) + Real.sqrt 2 * L) := by
    have h1 := mul_le_mul_of_nonneg_left hsqrt_A (by positivity : 0 ≤ 2 * a * B)
    linarith [show 2 * (a * B) * Real.sqrt (Real.log ((a * B) ^ 2 + 1)) =
      2 * a * B * Real.sqrt (Real.log ((a * B) ^ 2 + 1)) by ring]
  have h1_le_s2BL : 1 ≤ Real.sqrt 2 * (B * L) := by nlinarith
  have hB_le_s2BL : B ≤ Real.sqrt 2 * (B * L) := by
    nlinarith [mul_le_mul_of_nonneg_left hL_ge (zero_le_one.trans hB_ge1)]
  have ht1 : 2 * a * B * Real.sqrt (Real.log (a ^ 2 + 1)) ≤
      Real.sqrt 2 * (2 * a * Real.sqrt (Real.log (a ^ 2 + 1))) * (B * L) := by
    have := mul_le_mul_of_nonneg_left hB_le_s2BL
      (mul_nonneg (by positivity : 0 ≤ 2 * a) (Real.sqrt_nonneg (Real.log (a ^ 2 + 1))))
    linarith
  have ht3 : 2 * b + 1 ≤ Real.sqrt 2 * (2 * b + 1) * (B * L) := by
    have := mul_le_mul_of_nonneg_left h1_le_s2BL (by positivity : 0 ≤ 2 * b + 1)
    linarith
  exact ⟨hL_ge, by linarith⟩

/-- Expected convergence rate of the averaged iterate `x̄_t` for convex `G`-Lipschitz `f` valid for
all `t ≥ 1` (shifted logarithm `log (1 + (1 + σ^2) * t)` resolving the `t = 1, σ = 0` vanishing
RHS edge case). -/
theorem adaProx_stoch_convex_lipschitz_rate_all_t {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hD : 0 < D) {x₀ : H} (hx₀ : h x₀ ≠ ⊤)
    (hunbiased : ∀ k, μ[g k | ℱ k] =ᵐ[μ]
      fun ω ↦ subgradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k))
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ k, μ[fun ω ↦ ‖g k ω -
      subgradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hstep_bd : ∀ ω k,
      ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
        adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k‖ ≤ D)
    (hx_dist : ∀ ω k, ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k - xStar‖ ≤ D)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, (compositeObj f h (adaProxAvgIter (fun j _ ↦ g j ω) h γ η x₀ t) - optVal f h) ∂μ ≤
      cvxLipConstAll G γ η D (compositeObj f h x₀ - optVal f h) *
        ((1 + σ) * Real.sqrt (Real.log (1 + (1 + σ ^ 2) * (t : ℝ))) / Real.sqrt (t : ℝ)) := by
  have hbdd := bddBelow_of_isMinOn_erealCompositeObj hh hmin
  have hf_cont : Continuous f := Metric.continuous_iff.2 fun x ε hε ↦ ⟨ε / G, div_pos hε hG,
    fun y hy ↦ by
      rw [dist_eq_norm] at hy
      rw [Real.dist_eq]
      exact (hlip x y).trans_lt
        ((mul_lt_mul_of_pos_left hy hG).trans_eq (mul_div_cancel₀ ε hG.ne'))⟩
  let x : ℕ → Ω → H := fun k ω ↦ adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k
  let S : ℕ → Ω → ℝ := fun k ω ↦ adaProxScale (fun j _ ↦ g j ω) h γ η x₀ k
  let Gtilde : ℕ → Ω → H := fun k ω ↦ adaProxModelGradMap (fun j _ ↦ g j ω) h γ η x₀ k
  let δ : ℕ → Ω → H := fun k ω ↦ subgradF (x k ω) - g k ω
  let Q : Ω → ℝ := fun ω ↦ ∑ k ∈ range t, ‖Gtilde k ω‖ ^ 2 / (S k ω) ^ 2
  set Δ₀ := compositeObj f h x₀ - optVal f h
  set a := ((2 * G + 1) * Real.sqrt (2 * (η ^ 2 + D ^ 2))) / (2 * γ * η)
  set b := 1 + Δ₀ / (2 * γ * η)
  set K₀ := Real.sqrt 2 * (2 * a * Real.sqrt (Real.log (a ^ 2 + 1)) + 2 * a + 2 * b + 1)
  set M₁ := (2 * G + 1) * Real.sqrt (2 * (η ^ 2 + D ^ 2))
  obtain ⟨hSt_int, hSdiv_int, hSlog_int, hQ_int, hsqrtQ_int, hδ_L2, _,
      ⟨d', hd'_md, hd'_L2, hd'_ae⟩, hip_int, hip_bd⟩ :=
    adaProx_stoch_setup_cvx ℱ hh hlsc hh_conv hγ hη hD x₀ hg_meas hg_L2 hunbiased hσ hvar
      hstep_bd t
  set E := ∫ ω, S t ω / γ ∂μ
  have hE_ge1 : 1 ≤ E := by
    calc (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂μ := by simp
      _ ≤ E := integral_mono (integrable_const _) hSdiv_int fun ω ↦
          (one_le_div hγ).2 (le_adaProxScale _ h hγ η x₀ t)
  have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one hE_ge1
  have hint_Q : ∫ ω, Q ω ∂μ ≤ 2 * (1 + D ^ 2 / η ^ 2) * Real.log E := by
    have hpt_Q : ∀ ω, Q ω ≤ 2 * (1 + D ^ 2 / η ^ 2) * Real.log (S t ω / γ) := fun ω ↦
      adaProx_sum_div_scale_sq_le_cvx hγ hη (hstep_bd ω) t
    calc ∫ ω, Q ω ∂μ
        ≤ ∫ ω, 2 * (1 + D ^ 2 / η ^ 2) * Real.log (S t ω / γ) ∂μ :=
          integral_mono hQ_int (hSlog_int.const_mul _) hpt_Q
      _ = 2 * (1 + D ^ 2 / η ^ 2) * ∫ ω, Real.log (S t ω / γ) ∂μ := integral_const_mul _ _
      _ ≤ 2 * (1 + D ^ 2 / η ^ 2) * Real.log E :=
          mul_le_mul_of_nonneg_left (integral_log_le_log_integral
            (Filter.Eventually.of_forall fun ω ↦ (one_le_div hγ).2 (le_adaProxScale _ h hγ η x₀ t))
            hSdiv_int hSlog_int) (by positivity)
  have hjensen_Q : ∫ ω, Real.sqrt (Q ω) ∂μ ≤
      Real.sqrt (2 * (1 + D ^ 2 / η ^ 2)) * Real.sqrt (Real.log E) :=
    (integral_sqrt_le_sqrt_integral
      (Filter.Eventually.of_forall fun _ ↦ sum_nonneg fun _ _ ↦ by positivity) hQ_int
      hsqrtQ_int).trans ((Real.sqrt_le_sqrt hint_Q).trans_eq (Real.sqrt_mul (by positivity) _))
  have hη_sq : η * Real.sqrt (2 * (1 + D ^ 2 / η ^ 2)) = Real.sqrt (2 * (η ^ 2 + D ^ 2)) := by
    symm; rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow,
      Real.sq_sqrt (by positivity)]; field_simp [hη.ne']
  have hip_bd' : ∫ ω, (∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫) ∂μ ≤
      σ * Real.sqrt (2 * (η ^ 2 + D ^ 2)) * Real.sqrt (t : ℝ) * Real.sqrt (Real.log E) := by
    refine hip_bd.trans_eq ?_
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * (η ^ 2 + D ^ 2))]; ring
  have hS_pt : ∀ ω, S t ω / γ ≤
      (1 + Δ₀ / (2 * γ * η)) + (G * Real.sqrt (t : ℝ) / γ) * Real.sqrt (Q ω) +
        (1 / (2 * γ * η)) * ∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫ := fun ω ↦ by
    have hstep_k : ∀ k, η * (‖Gtilde k ω‖ ^ 2 / S k ω) ≤
        (compositeObj f h (x k ω) - compositeObj f h (x (k + 1) ω)) +
          2 * G * η * (‖Gtilde k ω‖ / S k ω) + ⟪δ k ω, x (k + 1) ω - x k ω⟫ := fun k ↦ by
      have hf_lip := lipschitz_convex_subgrad_upper hG.le hlip (hsub (x k ω)) (x (k + 1) ω)
      have hpr := adaProx_step_prox_ip_le hh hlsc hh_conv hγ hη hx₀ (fun j _ ↦ g j ω) k
      have hnorm := norm_adaProxIter_succ_sub (fun j _ ↦ g j ω) h hγ hη x₀ k
      have hip_split : ⟪subgradF (x k ω), x (k + 1) ω - x k ω⟫ -
          ⟪g k ω, x (k + 1) ω - x k ω⟫ = ⟪δ k ω, x (k + 1) ω - x k ω⟫ := (inner_sub_left _ _ _).symm
      simp only [compositeObj_def]
      linarith [show 2 * G * ‖x (k + 1) ω - x k ω‖ = 2 * G * η * (‖Gtilde k ω‖ / S k ω) by
        rw [hnorm]; ring]
    have htel : ∑ k ∈ range t,
        (compositeObj f h (x k ω) - compositeObj f h (x (k + 1) ω)) ≤ Δ₀ := by
      have h1 := sum_range_sub' (fun k ↦ compositeObj f h (x k ω)) t
      have hx0 : x 0 ω = x₀ := adaProxIter_zero _ _ _ _ _
      have hxt_ge := optVal_le_compositeObj hbdd
        (apply_adaProxIter_ne_top (stepGrad := fun j _ ↦ g j ω) hh hlsc hh_conv hγ hη hx₀ t)
      rw [h1, hx0]
      exact sub_le_sub_left hxt_ge _
    have hcs : ∑ k ∈ range t, ‖Gtilde k ω‖ / S k ω ≤ Real.sqrt (t : ℝ) * Real.sqrt (Q ω) := by
      simpa only [Q, one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, div_pow] using
        sum_mul_le_sqrt_mul_sqrt_cvx (fun _ ↦ 1) (fun k ↦ ‖Gtilde k ω‖ / S k ω) t
    have hsqrt_low : 2 * η * (S t ω - γ) ≤ η * ∑ k ∈ range t, ‖Gtilde k ω‖ ^ 2 / S k ω := by
      linarith [mul_le_mul_of_nonneg_left (adaProx_sum_div_scale_lower_cvx hγ hη (hstep_bd ω) t)
        hη.le]
    have hsum_all : η * ∑ k ∈ range t, ‖Gtilde k ω‖ ^ 2 / S k ω ≤
        Δ₀ + 2 * G * η * Real.sqrt (t : ℝ) * Real.sqrt (Q ω) +
          ∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫ := by
      have h1 : η * ∑ k ∈ range t, ‖Gtilde k ω‖ ^ 2 / S k ω ≤
          ∑ k ∈ range t, (compositeObj f h (x k ω) - compositeObj f h (x (k + 1) ω)) +
            2 * G * η * ∑ k ∈ range t, ‖Gtilde k ω‖ / S k ω +
            ∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫ := by
        rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_le_sum fun k _ ↦ hstep_k k
      have hmul_cs := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * G * η)
      linarith
    have hdiv := div_le_div_of_nonneg_right (hsqrt_low.trans hsum_all)
      (by positivity : 0 ≤ 2 * γ * η)
    have hlhs : 2 * η * (S t ω - γ) / (2 * γ * η) = S t ω / γ - 1 := by field_simp [hγ.ne', hη.ne']
    have hrhs : (Δ₀ + 2 * G * η * Real.sqrt (t : ℝ) * Real.sqrt (Q ω) +
        ∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫) / (2 * γ * η) =
        Δ₀ / (2 * γ * η) + (G * Real.sqrt (t : ℝ) / γ) * Real.sqrt (Q ω) +
          (1 / (2 * γ * η)) * ∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫ := by
      field_simp [hγ.ne', hη.ne']
    linarith
  have hQ_rad : (G * Real.sqrt (t : ℝ) / γ) * Real.sqrt (2 * (1 + D ^ 2 / η ^ 2)) =
      (2 * G * Real.sqrt (2 * (η ^ 2 + D ^ 2)) * Real.sqrt (t : ℝ)) / (2 * γ * η) := by
    have hη_sq' : Real.sqrt (2 * (1 + D ^ 2 / η ^ 2)) = Real.sqrt (2 * (η ^ 2 + D ^ 2)) / η :=
      (eq_div_iff hη.ne').2 (by linarith [hη_sq])
    rw [hη_sq']; field_simp [hγ.ne', hη.ne']
  have h2G_σ : 2 * G + σ ≤ (2 * G + 1) * (1 + σ) := by nlinarith
  set B := (1 + σ) * Real.sqrt (t : ℝ)
  set L := Real.sqrt (Real.log (1 + (1 + σ ^ 2) * (t : ℝ)))
  set A := a * B
  have hE_log_in : E ≤ A * Real.sqrt (Real.log E) + b := by
    let f1 : Ω → ℝ := fun _ ↦ 1 + Δ₀ / (2 * γ * η)
    let f2 : Ω → ℝ := fun ω ↦ (G * Real.sqrt (t : ℝ) / γ) * Real.sqrt (Q ω)
    let f3 : Ω → ℝ := fun ω ↦ (1 / (2 * γ * η)) * ∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫
    have hf1 : Integrable f1 μ := integrable_const _
    have hf2 : Integrable f2 μ := hsqrtQ_int.const_mul _
    have hf3 : Integrable f3 μ := hip_int.const_mul _
    have h12_int : Integrable (fun ω ↦ f1 ω + f2 ω) μ := hf1.add hf2
    have h1 : E ≤ ∫ ω, ((f1 ω + f2 ω) + f3 ω) ∂μ :=
      integral_mono hSdiv_int (h12_int.add hf3) hS_pt
    have hadd1 : ∫ ω, ((f1 ω + f2 ω) + f3 ω) ∂μ =
        ∫ ω, (f1 ω + f2 ω) ∂μ + ∫ ω, f3 ω ∂μ := integral_add h12_int hf3
    have hadd2 : ∫ ω, (f1 ω + f2 ω) ∂μ = ∫ ω, f1 ω ∂μ + ∫ ω, f2 ω ∂μ := integral_add hf1 hf2
    rw [hadd1, hadd2] at h1
    simp only [f1, f2, f3, integral_const, probReal_univ, one_smul, integral_const_mul] at h1
    have hmul_Q := mul_le_mul_of_nonneg_left hjensen_Q
      (by positivity : 0 ≤ G * Real.sqrt (t : ℝ) / γ)
    have hmul_ip := mul_le_mul_of_nonneg_left hip_bd' (by positivity : 0 ≤ 1 / (2 * γ * η))
    have hcoeff : (2 * G + σ) * Real.sqrt (2 * (η ^ 2 + D ^ 2)) * Real.sqrt (t : ℝ) / (2 * γ * η) ≤
        A := by
      have : (2 * G + σ) * Real.sqrt (2 * (η ^ 2 + D ^ 2)) * Real.sqrt (t : ℝ) / (2 * γ * η) ≤
          ((2 * G + 1) * (1 + σ)) * Real.sqrt (2 * (η ^ 2 + D ^ 2)) * Real.sqrt (t : ℝ) /
            (2 * γ * η) := by gcongr
      exact this.trans_eq (by simp only [A, a, B]; ring)
    have hmulA := mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg (Real.log E))
    linarith [show (G * Real.sqrt (t : ℝ) / γ) * (Real.sqrt (2 * (1 + D ^ 2 / η ^ 2)) *
        Real.sqrt (Real.log E)) + (1 / (2 * γ * η)) * (σ * Real.sqrt (2 * (η ^ 2 + D ^ 2)) *
        Real.sqrt (t : ℝ) * Real.sqrt (Real.log E)) =
        ((2 * G + σ) * Real.sqrt (2 * (η ^ 2 + D ^ 2)) * Real.sqrt (t : ℝ) / (2 * γ * η)) *
          Real.sqrt (Real.log E) by rw [← mul_assoc, hQ_rad]; ring]
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (Nat.succ_le_iff.1 ht)
  have hB_ge1 : 1 ≤ B := by
    have ht1 : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := (Real.le_sqrt zero_le_one (by positivity)).2 (by
      exact_mod_cast ht)
    nlinarith
  have h1_le_tσ : 2 ≤ 1 + (1 + σ ^ 2) * (t : ℝ) := by
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    nlinarith [sq_nonneg σ]
  have hL_sq : L ^ 2 = Real.log (1 + (1 + σ ^ 2) * (t : ℝ)) :=
    Real.sq_sqrt (Real.log_nonneg (by linarith))
  have hB_sq : B ^ 2 ≤ 2 * (1 + σ ^ 2) * (t : ℝ) := by
    simp only [B, mul_pow, Real.sq_sqrt (Nat.cast_nonneg t)]; nlinarith [sq_nonneg (1 - σ)]
  have hB_sq' : B ^ 2 ≤ 2 * (1 + (1 + σ ^ 2) * (t : ℝ)) := by linarith
  have hb_nn : 0 ≤ b := add_nonneg zero_le_one
    (div_nonneg (sub_optVal_nonneg hbdd hx₀) (by positivity))
  obtain ⟨hL_ge, hE_le⟩ := cvx_lip_scale_bound (by positivity : 0 < a) hb_nn hB_ge1 h1_le_tσ
    hB_sq' hL_sq (Real.sqrt_nonneg _) hE_pos hE_log_in
  let rhs : Ω → ℝ := fun ω ↦
    (D ^ 2 / (2 * η)) * S t ω + 2 * G * η * Real.sqrt (t : ℝ) * Real.sqrt (Q ω) +
      (∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫)
  have hrhs_int : Integrable rhs μ :=
    ((hSt_int.const_mul _).add (hsqrtQ_int.const_mul _)).add hip_int
  have hsum_pt : ∀ ω, ∑ k ∈ range t, (compositeObj f h (x (k + 1) ω) - optVal f h) ≤
      rhs ω + ∑ k ∈ range t, ⟪δ k ω, x k ω - xStar⟫ := fun ω ↦ by
    have hstep_k : ∀ k, compositeObj f h (x (k + 1) ω) - optVal f h ≤
        (1 / (2 * (adaProxStepSize (fun j _ ↦ g j ω) h γ η x₀ k : ℝ))) *
          (‖x k ω - xStar‖ ^ 2 - ‖x (k + 1) ω - xStar‖ ^ 2) +
          2 * G * η * (‖Gtilde k ω‖ / S k ω) +
          ⟪δ k ω, x k ω - xStar⟫ + ⟪δ k ω, x (k + 1) ω - x k ω⟫ := fun k ↦ by
      have hd := adaProx_convex_lipschitz_descent hG.le hlip hsub hh hlsc hh_conv hmin hγ hη
        x₀ (fun j _ ↦ g j ω) k
      have hnn : 0 ≤ (1 / (2 * (adaProxStepSize (fun j _ ↦ g j ω) h γ η x₀ k : ℝ))) *
          ‖x (k + 1) ω - x k ω‖ ^ 2 :=
        mul_nonneg (one_div_nonneg.2 (mul_nonneg two_pos.le (NNReal.coe_nonneg _))) (sq_nonneg _)
      have hnorm : ‖x k ω - x (k + 1) ω‖ = (η / S k ω) * ‖Gtilde k ω‖ := by
        rw [norm_sub_rev]; exact norm_adaProxIter_succ_sub _ h hγ hη x₀ k
      have h2G : 2 * G * ‖x k ω - x (k + 1) ω‖ = 2 * G * η * (‖Gtilde k ω‖ / S k ω) := by
        rw [hnorm]; ring
      linarith
    have htel := sum_inv_stepSize_norm_sq_diff_le hγ hη (hx_dist ω) t
    have hcs : ∑ k ∈ range t, ‖Gtilde k ω‖ / S k ω ≤ Real.sqrt (t : ℝ) * Real.sqrt (Q ω) := by
      simpa only [Q, one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, div_pow] using
        sum_mul_le_sqrt_mul_sqrt_cvx (fun _ ↦ 1) (fun k ↦ ‖Gtilde k ω‖ / S k ω) t
    have hsum1 : ∑ k ∈ range t, (compositeObj f h (x (k + 1) ω) - optVal f h) ≤
        (∑ k ∈ range t, (1 / (2 * (adaProxStepSize (fun j _ ↦ g j ω) h γ η x₀ k : ℝ))) *
          (‖x k ω - xStar‖ ^ 2 - ‖x (k + 1) ω - xStar‖ ^ 2)) +
          2 * G * η * ∑ k ∈ range t, ‖Gtilde k ω‖ / S k ω +
          ∑ k ∈ range t, ⟪δ k ω, x k ω - xStar⟫ +
          ∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫ := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun k _ ↦ hstep_k k
    have hmul_cs := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * G * η)
    linarith
  have hrate := adaProx_avg_gap_integral_le ℱ hf_conv hf_cont hh hlsc hh_conv hbdd hγ hη
    hg_meas hδ_L2 d' hd'_md hd'_L2 hd'_ae hx_dist hrhs_int ht hsum_pt
  have hint_rhs : ∫ ω, rhs ω ∂μ ≤
      (D ^ 2 / (2 * η)) * ∫ ω, S t ω ∂μ + M₁ * B * Real.sqrt (Real.log E) := by
    have hadd1 : ∫ ω, rhs ω ∂μ = ∫ ω, ((D ^ 2 / (2 * η)) * S t ω +
        2 * G * η * Real.sqrt (t : ℝ) * Real.sqrt (Q ω)) ∂μ +
        ∫ ω, (∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫) ∂μ :=
      integral_add ((hSt_int.const_mul _).add (hsqrtQ_int.const_mul _)) hip_int
    have hadd2 : ∫ ω, ((D ^ 2 / (2 * η)) * S t ω +
        2 * G * η * Real.sqrt (t : ℝ) * Real.sqrt (Q ω)) ∂μ =
        ∫ ω, (D ^ 2 / (2 * η)) * S t ω ∂μ +
        ∫ ω, 2 * G * η * Real.sqrt (t : ℝ) * Real.sqrt (Q ω) ∂μ :=
      integral_add (hSt_int.const_mul _) (hsqrtQ_int.const_mul _)
    rw [hadd1, hadd2, integral_const_mul, integral_const_mul]
    have hQ_term : 2 * G * η * Real.sqrt (t : ℝ) * ∫ ω, Real.sqrt (Q ω) ∂μ ≤
        2 * G * Real.sqrt (2 * (η ^ 2 + D ^ 2)) * Real.sqrt (t : ℝ) *
          Real.sqrt (Real.log E) := by
      calc 2 * G * η * Real.sqrt (t : ℝ) * ∫ ω, Real.sqrt (Q ω) ∂μ
          ≤ 2 * G * η * Real.sqrt (t : ℝ) *
              (Real.sqrt (2 * (1 + D ^ 2 / η ^ 2)) * Real.sqrt (Real.log E)) :=
            mul_le_mul_of_nonneg_left hjensen_Q (by positivity)
        _ = 2 * G * (η * Real.sqrt (2 * (1 + D ^ 2 / η ^ 2))) * Real.sqrt (t : ℝ) *
              Real.sqrt (Real.log E) := by ring
        _ = 2 * G * Real.sqrt (2 * (η ^ 2 + D ^ 2)) * Real.sqrt (t : ℝ) *
              Real.sqrt (Real.log E) := by rw [hη_sq]
    have hfac : 0 ≤ Real.sqrt (2 * (η ^ 2 + D ^ 2)) * Real.sqrt (t : ℝ) * Real.sqrt (Real.log E) :=
      by positivity
    have hcomb := mul_le_mul_of_nonneg_right h2G_σ hfac
    have hMB_eq : (2 * G + 1) * (1 + σ) *
        (Real.sqrt (2 * (η ^ 2 + D ^ 2)) * Real.sqrt (t : ℝ) * Real.sqrt (Real.log E)) =
        M₁ * B * Real.sqrt (Real.log E) := by simp only [M₁, B]; ring
    linarith only [hQ_term, hip_bd', hcomb, hMB_eq,
      show 2 * G * η * Real.sqrt (t : ℝ) * (∫ ω, Real.sqrt (Q ω) ∂μ) =
        2 * G * η * Real.sqrt (t : ℝ) * ∫ ω, Real.sqrt (Q ω) ∂μ from rfl]
  have hES_eq : ∫ ω, S t ω ∂μ = γ * E := by
    have h1 := integral_div (μ := μ) γ (S t)
    change E = (∫ ω, S t ω ∂μ) / γ at h1
    rw [h1, mul_div_cancel₀ _ hγ.ne']
  have hK₀_ge1 : 1 ≤ K₀ := by
    have ha_pos : 0 < a := by positivity
    have hb_ge1 : 1 ≤ b := le_add_of_nonneg_right (div_nonneg (sub_optVal_nonneg hbdd hx₀)
      (by positivity))
    have hlog_a : 0 ≤ Real.log (a ^ 2 + 1) :=
      Real.log_nonneg (le_add_of_nonneg_left (sq_nonneg a))
    have hs2 : 1 ≤ Real.sqrt 2 := (Real.le_sqrt zero_le_one (by norm_num)).2 (by norm_num)
    have h1 : 1 ≤ 2 * a * Real.sqrt (Real.log (a ^ 2 + 1)) + 2 * a + 2 * b + 1 := by
      have hterm1_nn : 0 ≤ 2 * a * Real.sqrt (Real.log (a ^ 2 + 1)) :=
        mul_nonneg (mul_nonneg two_pos.le ha_pos.le) (Real.sqrt_nonneg _)
      linarith only [hterm1_nn, ha_pos, hb_ge1]
    have hmul := mul_le_mul hs2 h1 zero_le_one (Real.sqrt_nonneg 2)
    simpa only [K₀, one_mul] using hmul
  have hsqrt_log_E : Real.sqrt (Real.log E) ≤ Real.sqrt (Real.log K₀) + Real.sqrt 2 * L := by
    have hUpos : 0 < 1 + (1 + σ ^ 2) * (t : ℝ) := by positivity
    have hL_sq_le : L ^ 2 ≤ 1 + (1 + σ ^ 2) * (t : ℝ) := by
      have hlog_ub := Real.log_le_sub_one_of_pos hUpos
      linarith only [hL_sq, hlog_ub]
    have hBL_le : B * L ≤ (1 + (1 + σ ^ 2) * (t : ℝ)) ^ 2 := by
      have hB_le' : B ^ 2 ≤ 2 * (1 + (1 + σ ^ 2) * (t : ℝ)) := hB_sq'
      have h2le : 2 * (1 + (1 + σ ^ 2) * (t : ℝ)) ≤ (1 + (1 + σ ^ 2) * (t : ℝ)) ^ 2 := by
        have := mul_le_mul_of_nonneg_right h1_le_tσ hUpos.le
        linarith only [this]
      have h3 : B ^ 2 * L ^ 2 ≤ ((1 + (1 + σ ^ 2) * (t : ℝ)) ^ 2) ^ 2 := by
        have h' := mul_le_mul (hB_le'.trans h2le) hL_sq_le (sq_nonneg L) (sq_nonneg _)
        have hle1 : (1 : ℝ) ≤ 1 + (1 + σ ^ 2) * (t : ℝ) := by linarith only [h1_le_tσ]
        have h'2 : (1 + (1 + σ ^ 2) * (t : ℝ)) ^ 2 * (1 + (1 + σ ^ 2) * (t : ℝ)) ≤
            ((1 + (1 + σ ^ 2) * (t : ℝ)) ^ 2) ^ 2 := by
          calc (1 + (1 + σ ^ 2) * (t : ℝ)) ^ 2 * (1 + (1 + σ ^ 2) * (t : ℝ))
              ≤ (1 + (1 + σ ^ 2) * (t : ℝ)) ^ 2 *
                  ((1 + (1 + σ ^ 2) * (t : ℝ)) * (1 + (1 + σ ^ 2) * (t : ℝ))) :=
                mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hUpos.le hle1)
                  (sq_nonneg _)
            _ = ((1 + (1 + σ ^ 2) * (t : ℝ)) ^ 2) ^ 2 := by ring
        exact h'.trans h'2
      exact le_of_sq_le_sq (by simpa only [mul_pow] using h3) (sq_nonneg _)
    have hlog_E_le : Real.log E ≤ Real.log K₀ + 2 * L ^ 2 := by
      have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one hK₀_ge1
      have hlog1 : Real.log E ≤ Real.log (K₀ * (1 + (1 + σ ^ 2) * (t : ℝ)) ^ 2) :=
        Real.log_le_log hE_pos (hE_le.trans (mul_le_mul_of_nonneg_left hBL_le hK₀_pos.le))
      rw [Real.log_mul hK₀_pos.ne' (pow_ne_zero 2 hUpos.ne'), Real.log_pow, ← hL_sq] at hlog1
      push_cast at hlog1
      linarith only [hlog1]
    calc Real.sqrt (Real.log E)
        ≤ Real.sqrt (Real.log K₀ + 2 * L ^ 2) := Real.sqrt_le_sqrt hlog_E_le
      _ ≤ Real.sqrt (Real.log K₀) + Real.sqrt (2 * L ^ 2) :=
          sqrt_add_le_add_sqrt_cvx (Real.log_nonneg hK₀_ge1) (by positivity)
      _ = Real.sqrt (Real.log K₀) + Real.sqrt 2 * L := by
          rw [Real.sqrt_mul two_pos.le, Real.sqrt_sq (Real.sqrt_nonneg _)]
  have hnum_le : (D ^ 2 / (2 * η)) * ∫ ω, S t ω ∂μ + M₁ * B * Real.sqrt (Real.log E) ≤
      cvxLipConstAll G γ η D Δ₀ * (B * L) := by
    rw [hES_eq]
    have hE_le' : E ≤ K₀ * (B * L) := hE_le
    have hterm1 : D ^ 2 / (2 * η) * (γ * E) ≤ D ^ 2 / (2 * η) * (γ * K₀) * (B * L) := by
      have h := mul_le_mul_of_nonneg_left hE_le' (by positivity : 0 ≤ D ^ 2 / (2 * η) * γ)
      calc D ^ 2 / (2 * η) * (γ * E) = (D ^ 2 / (2 * η) * γ) * E := by ring
        _ ≤ (D ^ 2 / (2 * η) * γ) * (K₀ * (B * L)) := h
        _ = D ^ 2 / (2 * η) * (γ * K₀) * (B * L) := by ring
    have hterm2 : M₁ * B * Real.sqrt (Real.log E) ≤
        M₁ * Real.sqrt 2 * (Real.sqrt (Real.log K₀) + 1) * (B * L) := by
      have hsqrt_le : Real.sqrt (Real.log K₀) ≤ Real.sqrt (Real.log K₀) * (Real.sqrt 2 * L) :=
        le_mul_of_one_le_right (Real.sqrt_nonneg _) hL_ge
      have hid1 : Real.sqrt (Real.log K₀) * (Real.sqrt 2 * L) + Real.sqrt 2 * L =
          Real.sqrt 2 * (Real.sqrt (Real.log K₀) + 1) * L := by ring
      have h1 : Real.sqrt (Real.log E) ≤ Real.sqrt 2 * (Real.sqrt (Real.log K₀) + 1) * L :=
        by linarith only [hsqrt_log_E, hsqrt_le, hid1]
      have hid2 : M₁ * B * (Real.sqrt 2 * (Real.sqrt (Real.log K₀) + 1) * L) =
          M₁ * Real.sqrt 2 * (Real.sqrt (Real.log K₀) + 1) * (B * L) := by ring
      exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ M₁ * B)).trans_eq hid2
    rw [cvxLipConstAll_def]; dsimp only
    have hid3 : (D ^ 2 / (2 * η) * (γ * K₀) + M₁ * Real.sqrt 2 * (Real.sqrt (Real.log K₀) + 1)) *
        (B * L) = D ^ 2 / (2 * η) * (γ * K₀) * (B * L) +
          M₁ * Real.sqrt 2 * (Real.sqrt (Real.log K₀) + 1) * (B * L) := by ring
    change D ^ 2 / (2 * η) * (γ * E) + M₁ * B * Real.sqrt (Real.log E) ≤
      (D ^ 2 / (2 * η) * (γ * K₀) + M₁ * Real.sqrt 2 * (Real.sqrt (Real.log K₀) + 1)) * (B * L)
    linarith only [hterm1, hterm2, hid3]
  have hst_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.2 ht_pos
  have hdiv := hrate.trans
    (mul_le_mul_of_nonneg_left (hint_rhs.trans hnum_le) (inv_pos.2 ht_pos).le)
  have hfinal_eq : (t : ℝ)⁻¹ * (cvxLipConstAll G γ η D Δ₀ * (B * L)) =
      cvxLipConstAll G γ η D Δ₀ *
        ((1 + σ) * Real.sqrt (Real.log (1 + (1 + σ ^ 2) * (t : ℝ))) / Real.sqrt (t : ℝ)) := by
    have hrt : Real.sqrt (t : ℝ) / (t : ℝ) = (Real.sqrt (t : ℝ))⁻¹ := by
      calc Real.sqrt (t : ℝ) / (t : ℝ)
          = Real.sqrt (t : ℝ) / (Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ)) := by
            rw [Real.mul_self_sqrt ht_pos.le]
        _ = (Real.sqrt (t : ℝ))⁻¹ := by field_simp [hst_pos.ne']
    dsimp only [B, L]
    calc (t : ℝ)⁻¹ * (cvxLipConstAll G γ η D Δ₀ *
          ((1 + σ) * Real.sqrt (t : ℝ) * Real.sqrt (Real.log (1 + (1 + σ ^ 2) * (t : ℝ)))))
        = cvxLipConstAll G γ η D Δ₀ *
            ((1 + σ) * Real.sqrt (Real.log (1 + (1 + σ ^ 2) * (t : ℝ))) *
              (Real.sqrt (t : ℝ) / (t : ℝ))) := by ring
      _ = cvxLipConstAll G γ η D Δ₀ *
            ((1 + σ) * Real.sqrt (Real.log (1 + (1 + σ ^ 2) * (t : ℝ))) / Real.sqrt (t : ℝ)) := by
          rw [hrt]; ring
  exact hdiv.trans_eq hfinal_eq

/-- Expected convergence rate of the averaged iterate `x̄_t` for convex `G`-Lipschitz `f` with the
exact paper RHS for all `t ≥ 2`. -/
theorem adaProx_stoch_convex_lipschitz_rate {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hD : 0 < D) {x₀ : H} (hx₀ : h x₀ ≠ ⊤)
    (hunbiased : ∀ k, μ[g k | ℱ k] =ᵐ[μ]
      fun ω ↦ subgradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k))
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ k, μ[fun ω ↦ ‖g k ω -
      subgradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hstep_bd : ∀ ω k,
      ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
        adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k‖ ≤ D)
    (hx_dist : ∀ ω k, ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k - xStar‖ ≤ D)
    {t : ℕ} (ht : 2 ≤ t) :
    ∫ ω, (compositeObj f h (adaProxAvgIter (fun j _ ↦ g j ω) h γ η x₀ t) - optVal f h) ∂μ ≤
      cvxLipConst G γ η D (compositeObj f h x₀ - optVal f h) *
        ((1 + σ) * Real.sqrt (Real.log ((1 + σ ^ 2) * (t : ℝ))) / Real.sqrt (t : ℝ)) := by
  have hall := adaProx_stoch_convex_lipschitz_rate_all_t ℱ hf_conv hG hlip hsub hh hlsc hh_conv
    hmin hg_meas hg_L2 hγ hη hD hx₀ hunbiased hσ hvar hstep_bd hx_dist (by omega : 1 ≤ t)
  set U := (1 + σ ^ 2) * (t : ℝ)
  have hU_ge : 2 ≤ U := by
    have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
    nlinarith [sq_nonneg σ]
  have hcmp := sqrt_log_affine_le_const_mul (K := (1 : ℝ)) (U := U) zero_le_one hU_ge
  rw [one_mul, add_comm U 1, max_self, show (1 + 1 : ℝ) = 2 by ring] at hcmp
  have hbdd := bddBelow_of_isMinOn_erealCompositeObj hh hmin
  have hC_nn : 0 ≤ cvxLipConstAll G γ η D (compositeObj f h x₀ - optVal f h) :=
    (cvxLipConstAll_pos hG hγ hη hD (sub_optVal_nonneg hbdd hx₀)).le
  have hfac_nn : 0 ≤ cvxLipConstAll G γ η D (compositeObj f h x₀ - optVal f h) *
      ((1 + σ) / Real.sqrt (t : ℝ)) := mul_nonneg hC_nn (div_nonneg (by positivity)
    (Real.sqrt_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left hcmp hfac_nn
  have heq1 : cvxLipConstAll G γ η D (compositeObj f h x₀ - optVal f h) *
      ((1 + σ) / Real.sqrt (t : ℝ)) * Real.sqrt (Real.log (1 + U)) =
      cvxLipConstAll G γ η D (compositeObj f h x₀ - optVal f h) *
        ((1 + σ) * Real.sqrt (Real.log (1 + U)) / Real.sqrt (t : ℝ)) := by ring
  have heq2 : cvxLipConstAll G γ η D (compositeObj f h x₀ - optVal f h) *
      ((1 + σ) / Real.sqrt (t : ℝ)) *
        ((Real.sqrt (Real.log 2 / Real.log 2) + 1) * Real.sqrt (Real.log U)) =
      cvxLipConst G γ η D (compositeObj f h x₀ - optVal f h) *
        ((1 + σ) * Real.sqrt (Real.log U) / Real.sqrt (t : ℝ)) := by
    rw [cvxLipConst_def]; ring
  rw [heq1, heq2] at hmul
  exact hall.trans hmul

/-- Deterministic convergence rate of the averaged iterate `x̄_t` for convex `G`-Lipschitz `f`
valid for all `t ≥ 1` with shifted logarithm `log (1 + t)` (no probability-space hypotheses). -/
theorem adaProx_det_convex_lipschitz_rate_all_t {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    {G : ℝ} (hG : 0 < G) (hlip : ∀ x y : H, |f y - f x| ≤ G * ‖y - x‖)
    {subgradF : H → H}
    (hsub : ∀ x : H, subgradF x ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f h) univ xStar)
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hD : 0 < D) {x₀ : H} (hx₀ : h x₀ ≠ ⊤)
    (hstep_bd : ∀ k,
      ‖adaProxIter (fun _ ↦ subgradF) h γ η x₀ (k + 1) -
        adaProxIter (fun _ ↦ subgradF) h γ η x₀ k‖ ≤ D)
    (hx_dist : ∀ k, ‖adaProxIter (fun _ ↦ subgradF) h γ η x₀ k - xStar‖ ≤ D)
    {t : ℕ} (ht : 1 ≤ t) :
    compositeObj f h (adaProxAvgIter (fun _ ↦ subgradF) h γ η x₀ t) - optVal f h ≤
      cvxLipConstAll G γ η D (compositeObj f h x₀ - optVal f h) *
        (Real.sqrt (Real.log (1 + (t : ℝ))) / Real.sqrt (t : ℝ)) := by
  have hrate := adaProx_stoch_convex_lipschitz_rate_all_t (μ := Measure.dirac ())
    (Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl) hf_conv hG hlip hsub hh hlsc hh_conv
    hmin (g := fun k _ ↦ subgradF (adaProxIter (fun _ ↦ subgradF) h γ η x₀ k))
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ memLp_const _) hγ hη hD hx₀
    (fun k ↦ by
      rw [condExp_const ((Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl).le k) _]
      exact Filter.Eventually.of_forall fun _ ↦ by
        simp [(adaProxIter_const_seq subgradF h γ η x₀ k).1])
    le_rfl
    (fun k ↦ by
      have hzero : (fun _ : Unit ↦ ‖subgradF (adaProxIter (fun _ ↦ subgradF) h γ η x₀ k) -
          subgradF (adaProxIter (fun j _ ↦ subgradF (adaProxIter (fun _ ↦ subgradF) h γ η x₀ j))
            h γ η x₀ k)‖ ^ 2) =ᵐ[Measure.dirac ()] 0 :=
        Filter.Eventually.of_forall fun _ ↦ by
          simp [(adaProxIter_const_seq subgradF h γ η x₀ k).1]
      filter_upwards [condExp_congr_ae hzero] with ω hω
      rw [hω, condExp_zero]
      norm_num)
    (fun _ k ↦ by
      rw [(adaProxIter_const_seq subgradF h γ η x₀ (k + 1)).1,
        (adaProxIter_const_seq subgradF h γ η x₀ k).1]
      exact hstep_bd k)
    (fun _ k ↦ by
      rw [(adaProxIter_const_seq subgradF h γ η x₀ k).1]
      exact hx_dist k)
    ht
  simpa [adaProxAvgIter_const_seq] using hrate

/-- Deterministic convergence rate of the averaged iterate `x̄_t` for convex `G`-Lipschitz `f` for
all `t ≥ 2` (no probability-space hypotheses). -/
theorem adaProx_det_convex_lipschitz_rate {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    {G : ℝ} (hG : 0 < G) (hlip : ∀ x y : H, |f y - f x| ≤ G * ‖y - x‖)
    {subgradF : H → H}
    (hsub : ∀ x : H, subgradF x ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f h) univ xStar)
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hD : 0 < D) {x₀ : H} (hx₀ : h x₀ ≠ ⊤)
    (hstep_bd : ∀ k,
      ‖adaProxIter (fun _ ↦ subgradF) h γ η x₀ (k + 1) -
        adaProxIter (fun _ ↦ subgradF) h γ η x₀ k‖ ≤ D)
    (hx_dist : ∀ k, ‖adaProxIter (fun _ ↦ subgradF) h γ η x₀ k - xStar‖ ≤ D)
    {t : ℕ} (ht : 2 ≤ t) :
    compositeObj f h (adaProxAvgIter (fun _ ↦ subgradF) h γ η x₀ t) - optVal f h ≤
      cvxLipConst G γ η D (compositeObj f h x₀ - optVal f h) *
        (Real.sqrt (Real.log (t : ℝ)) / Real.sqrt (t : ℝ)) := by
  have hall := adaProx_det_convex_lipschitz_rate_all_t hf_conv hG hlip hsub hh hlsc hh_conv hmin
    hγ hη hD hx₀ hstep_bd hx_dist (by omega : 1 ≤ t)
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hcmp := sqrt_log_affine_le_const_mul (K := (1 : ℝ)) (U := (t : ℝ)) zero_le_one ht2
  rw [one_mul, add_comm (t : ℝ) 1, max_self, show (1 + 1 : ℝ) = 2 by ring] at hcmp
  have hbdd := bddBelow_of_isMinOn_erealCompositeObj hh hmin
  have hC_nn : 0 ≤ cvxLipConstAll G γ η D (compositeObj f h x₀ - optVal f h) :=
    (cvxLipConstAll_pos hG hγ hη hD (sub_optVal_nonneg hbdd hx₀)).le
  have hmul := mul_le_mul_of_nonneg_left hcmp
    (div_nonneg hC_nn (Real.sqrt_nonneg (t : ℝ)))
  have heq1 : cvxLipConstAll G γ η D (compositeObj f h x₀ - optVal f h) / Real.sqrt (t : ℝ) *
      Real.sqrt (Real.log (1 + (t : ℝ))) =
      cvxLipConstAll G γ η D (compositeObj f h x₀ - optVal f h) *
        (Real.sqrt (Real.log (1 + (t : ℝ))) / Real.sqrt (t : ℝ)) := by ring
  have heq2 : cvxLipConstAll G γ η D (compositeObj f h x₀ - optVal f h) / Real.sqrt (t : ℝ) *
      ((Real.sqrt (Real.log 2 / Real.log 2) + 1) * Real.sqrt (Real.log (t : ℝ))) =
      cvxLipConst G γ η D (compositeObj f h x₀ - optVal f h) *
        (Real.sqrt (Real.log (t : ℝ)) / Real.sqrt (t : ℝ)) := by
    rw [cvxLipConst_def]; ring
  rw [heq1, heq2] at hmul
  exact hall.trans hmul

end ConvexLipschitz

end Papers.arxiv_2605_05944
