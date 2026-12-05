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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2605_05944.AdaptiveProxGrad
public import Papers.arxiv_2605_05944.AcceleratedProxGrad
public import Papers.arxiv_2605_05944.SummationBounds

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Positivity

/-!
# Accelerated Convex Composite Descent and Stochastic Inner-Product Bounds

This module formalizes the Section 5 composite descent inequalities, martingale-difference noise
bounds, weighted stochastic inner-product inequality, deterministic open-loop trajectory
equivalence, and shared telescoping and integrability lemmas for the adaptive accelerated proximal
gradient method of Wang and Yurtsever (`arXiv:2605.05944v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_05944.accAdaProx_convex_lipschitz_descent`,
  `Papers.arxiv_2605_05944.accAdaProx_convex_smooth_descent`: one-step composite descent bounds.
* `Papers.arxiv_2605_05944.accAdaProx_stoch_noise_props`,
  `Papers.arxiv_2605_05944.accAdaProx_integrable_noise_z_sub_eq_zero`,
  `Papers.arxiv_2605_05944.accAdaProx_integrable_scale_log`,
  `Papers.arxiv_2605_05944.accAdaProx_stoch_inner_sum_le`: stochastic noise properties and
  weighted stochastic inner-product bound.
* `Papers.arxiv_2605_05944.accAdaProx_const_seq`,
  `Papers.arxiv_2605_05944.accAdaProx_integrable_gap`,
  `Papers.arxiv_2605_05944.accAdaProx_sqrt_sum_alpha_sq_le`,
  `Papers.arxiv_2605_05944.nesterovWeight_sq_div_le`: shared telescoping, trajectory, and
  integrability lemmas.

## Source correspondence

Read against `main.tex` (`arXiv:2605.05944v1`):

* `\label{lem:F-descent-cvx-acc}`, `\label{eq:descent-smooth-acc}`
  (`main.tex:1014-1097`): `accAdaProx_convex_lipschitz_descent`,
  `accAdaProx_convex_smooth_descent`.
* `\label{lem:stoc-ip-sum-acc}` (`main.tex:1102-1130`): `accAdaProx_stoch_inner_sum_le`.
* `\label{eq:alpha-property}` (`main.tex:1132-1135`) and `\label{eq:bound-z-diff}`
  (`main.tex:1181-1187`): `nesterovWeight_sq_div_le`, `accAdaProx_abel_z_diff_sum`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_05944

/-! ### Convex Composite One-Step Descent Lemmas -/

section DescentLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma mirror_inner_stepGrad_le {h : H → EReal} (hh : IsProper h)
    (hlsc : LowerSemicontinuous h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) {z₀ : H} (hz₀ : h z₀ ≠ ⊤)
    (stepGrad : ℕ → H → H) (k : ℕ) {x : H} (hx : h x ≠ ⊤) :
    (nesterovWeight k)⁻¹ *
        ⟪stepGrad k (accAdaProxX stepGrad h γ η z₀ k),
          accAdaProxZ stepGrad h γ η z₀ (k + 1) - x⟫ ≤
      (nesterovWeight k)⁻¹ * (h x).toReal +
        (1 - (nesterovWeight k)⁻¹) * (h (accAdaProxY stepGrad h γ η z₀ k)).toReal -
        (h (accAdaProxY stepGrad h γ η z₀ (k + 1))).toReal +
        (nesterovWeight k)⁻¹ ^ 2 / (2 * accAdaProxStepSize stepGrad h γ η z₀ k) *
          (‖accAdaProxZ stepGrad h γ η z₀ k - x‖ ^ 2 -
            ‖accAdaProxZ stepGrad h γ η z₀ (k + 1) - x‖ ^ 2) -
        (nesterovWeight k)⁻¹ ^ 2 / (2 * accAdaProxStepSize stepGrad h γ η z₀ k) *
          ‖accAdaProxZ stepGrad h γ η z₀ (k + 1) - accAdaProxZ stepGrad h γ η z₀ k‖ ^ 2 := by
  set xk := accAdaProxX stepGrad h γ η z₀ k
  set yk := accAdaProxY stepGrad h γ η z₀ k
  set yNext := accAdaProxY stepGrad h γ η z₀ (k + 1)
  set zk := accAdaProxZ stepGrad h γ η z₀ k
  set zNext := accAdaProxZ stepGrad h γ η z₀ (k + 1)
  set ηk := accAdaProxStepSize stepGrad h γ η z₀ k
  set θk := (nesterovWeight k)⁻¹
  obtain ⟨hz_top, _, hh_comb⟩ :=
    apply_accAdaProx_ne_top_and_convex_le hh hlsc hh_conv hγ hη hz₀
  have hsub := (mem_subdifferential_iff_forall_toReal_add_le (B := innerₗ H)
    hh.ne_bot (hz_top (k + 1))).1
    (neg_add_mem_subdifferential_accAdaProxZ_succ (stepGrad := stepGrad) hh hlsc hh_conv hγ hη z₀ k)
    x hx
  rw [innerₗ_apply_apply, inner_neg_right, inner_add_right, inner_smul_right] at hsub
  have hgk : -⟪x - zNext, stepGrad k xk⟫ = ⟪stepGrad k xk, zNext - x⟫ := by
    rw [← inner_neg_left, neg_sub, real_inner_comm]
  have hzk : -⟪x - zNext, zNext - zk⟫ = ⟪zNext - zk, zNext - x⟫ := by
    rw [← inner_neg_left, neg_sub, real_inner_comm]
  have h1 : (h zNext).toReal + ⟪stepGrad k xk, zNext - x⟫ +
      (θk / ηk) * ⟪zNext - zk, zNext - x⟫ ≤ (h x).toReal := by
    change (h zNext).toReal + -(⟪x - zNext, stepGrad k xk⟫ +
        θk / ηk * ⟪x - zNext, zNext - zk⟫) ≤ (h x).toReal at hsub
    rw [show -(⟪x - zNext, stepGrad k xk⟫ + θk / ηk * ⟪x - zNext, zNext - zk⟫) =
        -⟪x - zNext, stepGrad k xk⟫ + θk / ηk * (-⟪x - zNext, zNext - zk⟫) by ring,
      hgk, hzk] at hsub
    linarith
  have h3pt : 2 * ⟪zNext - zk, zNext - x⟫ =
      ‖zNext - zk‖ ^ 2 + ‖zNext - x‖ ^ 2 - ‖zk - x‖ ^ 2 := by
    have hsplit : zk - x = (zNext - x) - (zNext - zk) := by abel
    rw [hsplit, norm_sub_sq_real (zNext - x) (zNext - zk), real_inner_comm (zNext - x)]
    ring
  have hηk_pos : 0 < ηk := by
    rw [show ηk = accAdaProxStepSize stepGrad h γ η z₀ k from rfl, accAdaProxStepSize_apply]
    exact div_pos hη (accAdaProxScale_pos stepGrad h hγ η z₀ k)
  have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (nesterovWeight_pos k).le)
  have hquad : θk * ((θk / ηk) * ⟪zNext - zk, zNext - x⟫) =
      θk ^ 2 / (2 * ηk) * (‖zNext - zk‖ ^ 2 + ‖zNext - x‖ ^ 2 - ‖zk - x‖ ^ 2) := by
    rw [← h3pt]; field_simp [hηk_pos.ne']
  linarith [hh_comb k]

omit [CompleteSpace H] in
private lemma convex_interp_inner_le {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    {h : H → EReal} (γ η : ℝ) (z₀ : H) (stepGrad : ℕ → H → H) (k : ℕ) (x vf : H)
    (hvf : ∀ u : H, f (accAdaProxX stepGrad h γ η z₀ k) +
      ⟪vf, u - accAdaProxX stepGrad h γ η z₀ k⟫ ≤ f u) :
    f (accAdaProxX stepGrad h γ η z₀ k) +
        ⟪vf, accAdaProxY stepGrad h γ η z₀ (k + 1) - accAdaProxX stepGrad h γ η z₀ k⟫ ≤
      (1 - (nesterovWeight k)⁻¹) * f (accAdaProxY stepGrad h γ η z₀ k) +
        (nesterovWeight k)⁻¹ * f x +
        (nesterovWeight k)⁻¹ *
          ⟪stepGrad k (accAdaProxX stepGrad h γ η z₀ k),
            accAdaProxZ stepGrad h γ η z₀ (k + 1) - x⟫ +
        (nesterovWeight k)⁻¹ *
          ⟪vf - stepGrad k (accAdaProxX stepGrad h γ η z₀ k),
            accAdaProxZ stepGrad h γ η z₀ (k + 1) - accAdaProxZ stepGrad h γ η z₀ k⟫ +
        (nesterovWeight k)⁻¹ *
          ⟪vf - stepGrad k (accAdaProxX stepGrad h γ η z₀ k),
            accAdaProxZ stepGrad h γ η z₀ k - x⟫ := by
  set xk := accAdaProxX stepGrad h γ η z₀ k
  set yk := accAdaProxY stepGrad h γ η z₀ k
  set yNext := accAdaProxY stepGrad h γ η z₀ (k + 1)
  set zk := accAdaProxZ stepGrad h γ η z₀ k
  set zNext := accAdaProxZ stepGrad h γ η z₀ (k + 1)
  set θk := (nesterovWeight k)⁻¹
  set δk := vf - stepGrad k xk
  have hθ_nn : 0 ≤ θk := inv_nonneg.2 (nesterovWeight_pos k).le
  have h1θ_nn : 0 ≤ 1 - θk := sub_nonneg.2 (isNesterovWeightSeq_nesterovWeight.inv_le_one k)
  set w := (1 - θk) • yk + θk • x
  have hfw : f w ≤ (1 - θk) * f yk + θk * f x := by
    simpa [w, smul_eq_mul] using hf_conv.2 (mem_univ yk) (mem_univ x) h1θ_nn hθ_nn (by ring)
  have hy_sub_w : yNext - w = θk • (zNext - x) := by
    rw [show yNext = accAdaProxY stepGrad h γ η z₀ (k + 1) from rfl, accAdaProxY_succ_eq_comb]
    simp only [yk, zNext, θk, w]
    rw [smul_sub]; abel
  have hip_sum : ⟪vf, yNext - xk⟫ - ⟪vf, w - xk⟫ = θk * ⟪vf, zNext - x⟫ := by
    rw [← inner_sub_right, sub_sub_sub_cancel_right, hy_sub_w, inner_smul_right]
  have hdecomp : ⟪vf, zNext - x⟫ =
      ⟪stepGrad k xk, zNext - x⟫ + ⟪δk, zNext - zk⟫ + ⟪δk, zk - x⟫ := by
    rw [show vf = stepGrad k xk + δk by simp [δk], inner_add_left,
      show zNext - x = (zNext - zk) + (zk - x) by abel, inner_add_right, inner_add_right]
    ring
  linarith [hvf w, congrArg (θk * ·) hdecomp]

/-- One-step composite objective descent inequality for the adaptive accelerated proximal gradient
method when `f` is convex and `G`-Lipschitz continuous. -/
theorem accAdaProx_convex_lipschitz_descent {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    {G : ℝ} (hG : 0 < G) (hlip : ∀ x y : H, |f y - f x| ≤ G * ‖y - x‖)
    {subgradF : H → H}
    (hsub : ∀ x : H, subgradF x ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) {z₀ : H} (hz₀ : h z₀ ≠ ⊤)
    (stepGrad : ℕ → H → H) (k : ℕ) {x : H} (hx : h x ≠ ⊤) :
    let xk := accAdaProxX stepGrad h γ η z₀ k
    let yk := accAdaProxY stepGrad h γ η z₀ k
    let yNext := accAdaProxY stepGrad h γ η z₀ (k + 1)
    let zk := accAdaProxZ stepGrad h γ η z₀ k
    let zNext := accAdaProxZ stepGrad h γ η z₀ (k + 1)
    let ηk := accAdaProxStepSize stepGrad h γ η z₀ k
    let θk := (nesterovWeight k)⁻¹
    let δk := subgradF xk - stepGrad k xk
    compositeObj f h yNext ≤
      (1 - θk) * compositeObj f h yk + θk * compositeObj f h x +
        θk * ⟪δk, zNext - zk⟫ + θk * ⟪δk, zk - x⟫ +
        θk ^ 2 / (2 * ηk) * (‖zk - x‖ ^ 2 - ‖zNext - x‖ ^ 2) -
        θk ^ 2 / (2 * ηk) * ‖zNext - zk‖ ^ 2 +
        2 * G * θk * ‖zNext - zk‖ := by
  intro xk yk yNext zk zNext ηk θk δk
  have hy_lip := lipschitz_convex_subgrad_upper hG.le hlip (hsub xk) yNext
  have hy_diff : ‖yNext - xk‖ = θk * ‖zNext - zk‖ := by
    change ‖accAdaProxY stepGrad h γ η z₀ (k + 1) - xk‖ = θk * ‖zNext - zk‖
    rw [accAdaProxY_succ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (nesterovWeight_pos k))]
  have hf_bound := convex_interp_inner_le hf_conv γ η z₀ stepGrad k x (subgradF xk) fun u ↦ by
    have h1 := (mem_subdifferential_coe_iff (innerₗ H) f).1 (hsub xk) u
    rwa [innerₗ_apply_apply, real_inner_comm] at h1
  have hh_bound := mirror_inner_stepGrad_le hh hlsc hh_conv hγ hη hz₀ stepGrad k hx
  simp only [compositeObj_def]
  linarith [congrArg (2 * G * ·) hy_diff]

/-- One-step composite objective descent inequality for the adaptive accelerated proximal gradient
method when `f` is convex and `L`-smooth. -/
theorem accAdaProx_convex_smooth_descent {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    {L : ℝ} (hL : 0 < L) {gradF : H → H} (hsmooth : HasLipschitzGrad L f gradF)
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) {z₀ : H} (hz₀ : h z₀ ≠ ⊤)
    (stepGrad : ℕ → H → H) (k : ℕ) {x : H} (hx : h x ≠ ⊤) :
    compositeObj f h (accAdaProxY stepGrad h γ η z₀ (k + 1)) ≤
      (1 - (nesterovWeight k)⁻¹) * compositeObj f h (accAdaProxY stepGrad h γ η z₀ k) +
        (nesterovWeight k)⁻¹ * compositeObj f h x +
        (nesterovWeight k)⁻¹ *
          ⟪gradF (accAdaProxX stepGrad h γ η z₀ k) -
              stepGrad k (accAdaProxX stepGrad h γ η z₀ k),
            accAdaProxZ stepGrad h γ η z₀ (k + 1) - accAdaProxZ stepGrad h γ η z₀ k⟫ +
        (nesterovWeight k)⁻¹ *
          ⟪gradF (accAdaProxX stepGrad h γ η z₀ k) -
              stepGrad k (accAdaProxX stepGrad h γ η z₀ k),
            accAdaProxZ stepGrad h γ η z₀ k - x⟫ +
        (nesterovWeight k)⁻¹ ^ 2 / (2 * accAdaProxStepSize stepGrad h γ η z₀ k) *
          (‖accAdaProxZ stepGrad h γ η z₀ k - x‖ ^ 2 -
            ‖accAdaProxZ stepGrad h γ η z₀ (k + 1) - x‖ ^ 2) +
        (nesterovWeight k)⁻¹ ^ 2 / 2 *
            (L - 1 / accAdaProxStepSize stepGrad h γ η z₀ k) *
          ‖accAdaProxZ stepGrad h γ η z₀ (k + 1) - accAdaProxZ stepGrad h γ η z₀ k‖ ^ 2 := by
  set xk := accAdaProxX stepGrad h γ η z₀ k
  set yNext := accAdaProxY stepGrad h γ η z₀ (k + 1)
  set zk := accAdaProxZ stepGrad h γ η z₀ k
  set zNext := accAdaProxZ stepGrad h γ η z₀ (k + 1)
  set ηk := accAdaProxStepSize stepGrad h γ η z₀ k
  set θk := (nesterovWeight k)⁻¹
  have _ := hL
  have hy_sm := hsmooth.apply_le_add_inner_add_div_norm_sq xk yNext
  have hy_diff : ‖yNext - xk‖ ^ 2 = θk ^ 2 * ‖zNext - zk‖ ^ 2 := by
    rw [show yNext = accAdaProxY stepGrad h γ η z₀ (k + 1) from rfl,
      accAdaProxY_succ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (nesterovWeight_pos k)), mul_pow]
  have hf_bound := convex_interp_inner_le hf_conv γ η z₀ stepGrad k x (gradF xk) fun u ↦
    hf_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt xk) u
  have hh_bound := mirror_inner_stepGrad_le hh hlsc hh_conv hγ hη hz₀ stepGrad k hx
  rw [hy_diff] at hy_sm
  simp only [compositeObj_def]
  linarith [show L / 2 * (θk ^ 2 * ‖zNext - zk‖ ^ 2) - θk ^ 2 / (2 * ηk) * ‖zNext - zk‖ ^ 2 =
    θk ^ 2 / 2 * (L - 1 / ηk) * ‖zNext - zk‖ ^ 2 by ring]

end DescentLemmas

/-! ### Stochastic Noise Infrastructure and Cumulative Inner-Product Bound -/

section StochasticInnerSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- `L²` bound and martingale-difference decomposition for accelerated stochastic gradient errors
`δ_k = vF(x_k) - g_k`. -/
theorem accAdaProx_stoch_noise_props {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {vF : H → H} {h : H → EReal}
    {γ η : ℝ} {z₀ : H} {g : ℕ → Ω → H}
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) (hg_L2 : ∀ k, MemLp (g k) 2 μ)
    (hunbiased : ∀ k,
      μ[g k | ℱ k] =ᵐ[μ] fun ω ↦ vF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k))
    {σ : ℝ} (hvar : ∀ k,
      μ[fun ω ↦ ‖g k ω - vF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
        fun _ ↦ σ ^ 2) :
    let δ : ℕ → Ω → H := fun k ω ↦ vF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k) - g k ω
    (∀ k, MemLp (δ k) 2 μ) ∧ (∀ k, ∫ ω, ‖δ k ω‖ ^ 2 ∂μ ≤ σ ^ 2) ∧
    (∃ d' : ℕ → Ω → H, IsMartingaleDifference d' ℱ μ ∧
      (∀ k, MemLp (d' k) 2 μ) ∧ ∀ k, d' k =ᵐ[μ] δ k) := by
  intro δ
  let d' : ℕ → Ω → H := fun k ω ↦ μ[g k | ℱ k] ω - g k ω
  have hd'_L2 : ∀ k, MemLp (d' k) 2 μ := fun k ↦ ((hg_L2 k).condExp one_le_two).sub (hg_L2 k)
  have hd'_ae : ∀ k, d' k =ᵐ[μ] δ k := fun k ↦ by
    filter_upwards [hunbiased k] with ω hω; simp [d', δ, hω]
  have hδ_var : ∀ k, ∫ ω, ‖δ k ω‖ ^ 2 ∂μ ≤ σ ^ 2 := fun k ↦ by
    rw [show (fun ω ↦ ‖δ k ω‖ ^ 2) =
        fun ω ↦ ‖g k ω - vF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k)‖ ^ 2
      by ext ω; simp [δ, norm_sub_rev], ← integral_condExp (ℱ.le k)]
    exact (integral_mono_ae integrable_condExp (integrable_const _) (hvar k)).trans_eq (by simp)
  have hd'_md : IsMartingaleDifference d' ℱ μ := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun k ↦ (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k))).sub (hg_meas k),
      fun k ↦ (hd'_L2 k).integrable one_le_two, fun k ↦ ?_⟩
    have hint_c : Integrable (μ[g k | ℱ k]) μ :=
      ((hg_L2 k).condExp one_le_two).integrable one_le_two
    have hce : μ[μ[g k | ℱ k] | ℱ k] = μ[g k | ℱ k] :=
      condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp hint_c
    filter_upwards [condExp_sub hint_c ((hg_L2 k).integrable one_le_two) (ℱ k)] with ω hω
    change μ[μ[g k | ℱ k] - g k | ℱ k] ω = 0
    rw [hω, Pi.sub_apply, hce, sub_self]
  exact ⟨fun k ↦ (hd'_L2 k).ae_eq (hd'_ae k), hδ_var, d', hd'_md, hd'_L2, hd'_ae⟩

/-- Integrability and zero expectation of `⟪δ_k, z_k - x^*⟫` via martingale differences. -/
theorem accAdaProx_integrable_noise_z_sub_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {vF : H → H}
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) {z₀ xStar : H} {g : ℕ → Ω → H}
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) (hg_L2 : ∀ k, MemLp (g k) 2 μ)
    (hunbiased : ∀ k,
      μ[g k | ℱ k] =ᵐ[μ] fun ω ↦ vF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k))
    {σ : ℝ} (hvar : ∀ k,
      μ[fun ω ↦ ‖g k ω - vF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
        fun _ ↦ σ ^ 2)
    (hz_dist_bd : ∀ ω k, ‖accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k - xStar‖ ≤ D) (k : ℕ) :
    let δk : Ω → H := fun ω ↦ vF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k) - g k ω
    let zkSub : Ω → H := fun ω ↦ accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k - xStar
    Integrable (fun ω ↦ ⟪δk ω, zkSub ω⟫) μ ∧ ∫ ω, ⟪δk ω, zkSub ω⟫ ∂μ = 0 := by
  intro δk zkSub
  obtain ⟨hδ_L2, _, d', hd'_md, hd'_L2, hd'_ae⟩ :=
    accAdaProx_stoch_noise_props ℱ hg_meas hg_L2 hunbiased hvar
  obtain ⟨_, _, hz_adapt, _, _⟩ :=
    stronglyAdapted_accAdaProx_of_seq ℱ hg_meas hh hlsc hh_conv hγ hη z₀
  have hzk_sm : StronglyMeasurable[ℱ k] zkSub := (hz_adapt k).sub stronglyMeasurable_const
  have hzk_L2 : MemLp zkSub 2 μ := MemLp.of_bound (hzk_sm.mono (ℱ.le k)).aestronglyMeasurable D
    (Filter.Eventually.of_forall fun ω ↦ hz_dist_bd ω k)
  refine ⟨integrable_inner_of_memLp_two (hδ_L2 k) hzk_L2, ?_⟩
  have hcongr : (fun ω ↦ ⟪δk ω, zkSub ω⟫) =ᵐ[μ] fun ω ↦ ⟪d' k ω, zkSub ω⟫ := by
    filter_upwards [hd'_ae k] with ω hω
    change ⟪vF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k) - g k ω, zkSub ω⟫ =
      ⟪d' k ω, zkSub ω⟫
    rw [← hω]
  rw [integral_congr_ae hcongr]
  exact hd'_md.integral_inner_right_eq_zero hzk_sm (hd'_L2 k) hzk_L2

/-- Integrability and `≥ 1` lower bound for the accelerated scale ratio `S_t / γ`, its logarithm,
and `√(log (S_t / γ))`. -/
theorem accAdaProx_integrable_scale_log {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {g : ℕ → Ω → H}
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) (z₀ : H)
    (hz_step_bd : ∀ ω k,
      ‖accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ (k + 1) -
        accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k‖ ≤ D) (t : ℕ) :
    let ratio : Ω → ℝ := fun ω ↦ accAdaProxScale (fun j _ ↦ g j ω) h γ η z₀ t / γ
    (∀ ω, 1 ≤ ratio ω) ∧ Integrable ratio μ ∧
    Integrable (fun ω ↦ Real.log (ratio ω)) μ ∧
    Integrable (fun ω ↦ Real.sqrt (Real.log (ratio ω))) μ := by
  intro ratio
  obtain ⟨_, _, _, hS_adapt, _⟩ :=
    stronglyAdapted_accAdaProx_of_seq ℱ hg_meas hh hlsc hh_conv hγ hη z₀
  have hratio_sm : StronglyMeasurable[mΩ] ratio :=
    ((hS_adapt t).mono (ℱ.le t)).div stronglyMeasurable_const
  have hratio_ge : ∀ ω, 1 ≤ ratio ω := fun ω ↦ (one_le_div hγ).2 (le_accAdaProxScale _ h hγ η z₀ t)
  set B := (Real.sqrt (1 + D ^ 2 / η ^ 2)) ^ t
  have hratio_le : ∀ ω, ratio ω ≤ B := fun ω ↦
    (div_le_iff₀' hγ).2 (accAdaProxScale_le_geom hγ hη t fun j _ ↦ hz_step_bd ω j)
  have hlog_sm : StronglyMeasurable[mΩ] (fun ω ↦ Real.log (ratio ω)) :=
    (Real.measurable_log.comp hratio_sm.measurable).stronglyMeasurable
  have hlog_le : ∀ ω, Real.log (ratio ω) ≤ Real.log B := fun ω ↦
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (hratio_ge ω)) (hratio_le ω)
  refine ⟨hratio_ge,
    Integrable.of_bound hratio_sm.aestronglyMeasurable B (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (hratio_ge ω))]; exact hratio_le ω),
    Integrable.of_bound hlog_sm.aestronglyMeasurable (Real.log B)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (hratio_ge ω))]; exact hlog_le ω),
    Integrable.of_bound (Real.continuous_sqrt.comp_stronglyMeasurable hlog_sm).aestronglyMeasurable
      (Real.sqrt (Real.log B)) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (hlog_le ω))⟩

private lemma integrable_sum_of_mem {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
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

omit [CompleteSpace H] in
/-- Logarithmic upper bound on `∑ k < m, ‖G̃_{z,k}‖^2 / S_k^2` for the accelerated method under
bounded mirror steps. -/
theorem accAdaProx_gradMap_ratio_sq_sum_le {h : H → EReal} {γ η D : ℝ} (hγ : 0 < γ)
    (hη : 0 < η) {z₀ : H} (stepGrad : ℕ → H → H)
    (hz_step_bd : ∀ k,
      ‖accAdaProxZ stepGrad h γ η z₀ (k + 1) - accAdaProxZ stepGrad h γ η z₀ k‖ ≤ D)
    (m : ℕ) :
    let GSeq := accAdaProxGradMap stepGrad h γ η z₀
    let SSeq := accAdaProxScale stepGrad h γ η z₀
    ∑ k ∈ range m, ‖GSeq k‖ ^ 2 / (SSeq k) ^ 2 ≤
      2 * (1 + D ^ 2 / η ^ 2) * Real.log (SSeq m / γ) := by
  intro GSeq SSeq
  have ha_eq : ∀ j, (SSeq j) ^ 2 = γ ^ 2 + ∑ i ∈ range j, ‖GSeq i‖ ^ 2 :=
    fun j ↦ accAdaProxScale_sq_eq_add_sum _ h hγ hη z₀ j
  have hlog := lemma_summation_log (a := fun k ↦ ‖GSeq k‖ ^ 2) (A₀ := γ ^ 2)
    (C := D ^ 2 / η ^ 2) (sq_pos_of_pos hγ) (fun _ ↦ sq_nonneg _)
    (fun k ↦ by rw [← ha_eq k]; exact norm_accAdaProxGradMap_sq_le hγ hη (hz_step_bd k)) m
  have hsum : ∑ k ∈ range m, ‖GSeq k‖ ^ 2 / (SSeq k) ^ 2 =
      ∑ k ∈ range m, ‖GSeq k‖ ^ 2 / (γ ^ 2 + ∑ i ∈ range k, ‖GSeq i‖ ^ 2) :=
    sum_congr rfl fun k _ ↦ by rw [ha_eq k]
  have hlog_sq : Real.log ((γ ^ 2 + ∑ i ∈ range m, ‖GSeq i‖ ^ 2) / γ ^ 2) =
      2 * Real.log (SSeq m / γ) := by
    rw [← ha_eq m, ← div_pow, Real.log_pow]; ring
  rw [← hsum, hlog_sq] at hlog; linarith

/-- Expected Nesterov-weighted inner product bound between stochastic gradient errors and mirror
step differences:
`E[∑ k < t, α_k ⟪δ_k, z_{k+1} - z_k⟫] ≤ σ √(2(η^2 + D^2) ∑ k < t, α_k^2) √(log E[S_t / γ])`. -/
theorem accAdaProx_stoch_inner_sum_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {vF : H → H}
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hD : 0 < D) (z₀ : H) {g : ℕ → Ω → H}
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) (hg_L2 : ∀ k, MemLp (g k) 2 μ)
    (hunbiased : ∀ k,
      μ[g k | ℱ k] =ᵐ[μ] fun ω ↦ vF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k))
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ k,
      μ[fun ω ↦ ‖g k ω - vF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
        fun _ ↦ σ ^ 2)
    (hz_step_bd : ∀ ω k,
      ‖accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ (k + 1) -
        accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k‖ ≤ D)
    {t : ℕ} (ht : 1 ≤ t) :
    let δ : ℕ → Ω → H := fun k ω ↦ vF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k) - g k ω
    let zSeq : Ω → ℕ → H := fun ω k ↦ accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k
    let SSeq : Ω → ℕ → ℝ := fun ω k ↦ accAdaProxScale (fun j _ ↦ g j ω) h γ η z₀ k
    ∫ ω, (∑ k ∈ range t, nesterovWeight k * ⟪δ k ω, zSeq ω (k + 1) - zSeq ω k⟫) ∂μ ≤
      σ * Real.sqrt (2 * (η ^ 2 + D ^ 2) * ∑ k ∈ range t, (nesterovWeight k) ^ 2) *
        Real.sqrt (Real.log (∫ ω, SSeq ω t / γ ∂μ)) := by
  intro δ zSeq SSeq
  have _ := ht
  obtain ⟨hδ_L2, hδ_var, _⟩ :=
    accAdaProx_stoch_noise_props ℱ hg_meas hg_L2 hunbiased hvar
  obtain ⟨_, _, hz_adapt, hS_adapt, hG_adapt⟩ :=
    stronglyAdapted_accAdaProx_of_seq ℱ hg_meas hh hlsc hh_conv hγ hη z₀
  obtain ⟨hratio_ge, hratio_int, hlog_int, _⟩ :=
    accAdaProx_integrable_scale_log (μ := μ) ℱ hg_meas hh hlsc hh_conv hγ hη z₀ hz_step_bd t
  let GSeq : ℕ → Ω → H := fun k ω ↦ accAdaProxGradMap (fun j _ ↦ g j ω) h γ η z₀ k
  have hterm_int : ∀ k,
      Integrable (fun ω ↦ nesterovWeight k * ⟪δ k ω, zSeq ω (k + 1) - zSeq ω k⟫) μ := fun k ↦ by
    have hdz_L2 : MemLp (fun ω ↦ zSeq ω (k + 1) - zSeq ω k) 2 μ :=
      MemLp.of_bound (((hz_adapt (k + 1)).sub ((hz_adapt k).mono (ℱ.mono (Nat.le_succ k)))).mono
        (ℱ.le (k + 1))).aestronglyMeasurable D (Filter.Eventually.of_forall fun ω ↦ hz_step_bd ω k)
    exact (integrable_inner_of_memLp_two (hδ_L2 k) hdz_L2).const_mul _
  have hG_ratio_L2 : ∀ k, MemLp (fun ω ↦ ‖GSeq k ω‖ / SSeq ω k) 2 μ := fun k ↦ by
    refine MemLp.of_bound ((((hG_adapt k).mono (ℱ.le (k + 1))).norm.div
      ((hS_adapt k).mono (ℱ.le k))).aestronglyMeasurable) (D / η)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hSk_pos : 0 < SSeq ω k := accAdaProxScale_pos _ h hγ η z₀ k
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hSk_pos.le)]
    have hsq : (‖GSeq k ω‖ / SSeq ω k) ^ 2 ≤ (D / η) ^ 2 := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hSk_pos)]
      simpa [div_pow] using norm_accAdaProxGradMap_sq_le hγ hη (hz_step_bd ω k)
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (div_nonneg (norm_nonneg _) hSk_pos.le),
      Real.sqrt_sq (div_nonneg hD.le hη.le)] at hle
  have hrhs_int : ∀ k,
      Integrable (fun ω ↦ nesterovWeight k * ‖δ k ω‖ * (‖GSeq k ω‖ / SSeq ω k)) μ := fun k ↦ by
    simpa [mul_assoc] using (memLp_one_iff_integrable.mp
      ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 (hδ_L2 k).norm
        (hG_ratio_L2 k))).const_mul (nesterovWeight k)
  have hpoint : ∀ ω,
      (∑ k ∈ range t, nesterovWeight k * ⟪δ k ω, zSeq ω (k + 1) - zSeq ω k⟫) ≤
        η * ∑ k ∈ range t, nesterovWeight k * ‖δ k ω‖ * (‖GSeq k ω‖ / SSeq ω k) := fun ω ↦ by
    rw [mul_sum]
    refine sum_le_sum fun k _ ↦ ?_
    have hnorm_eq : ‖zSeq ω (k + 1) - zSeq ω k‖ = η * (‖GSeq k ω‖ / SSeq ω k) := by
      change ‖accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ (k + 1) -
          accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k‖ =
        η * (‖accAdaProxGradMap (fun j _ ↦ g j ω) h γ η z₀ k‖ /
          accAdaProxScale (fun j _ ↦ g j ω) h γ η z₀ k)
      rw [norm_accAdaProxZ_succ_sub _ h hγ hη z₀ k]; ring
    have hmul := mul_le_mul_of_nonneg_left
      (real_inner_le_norm (δ k ω) (zSeq ω (k + 1) - zSeq ω k)) (nesterovWeight_pos k).le
    rw [hnorm_eq] at hmul
    linarith [show η * (nesterovWeight k * ‖δ k ω‖ * (‖GSeq k ω‖ / SSeq ω k)) =
      nesterovWeight k * (‖δ k ω‖ * (η * (‖GSeq k ω‖ / SSeq ω k))) by ring]
  have hcs_term : ∀ k, ∫ ω, ‖δ k ω‖ * (‖GSeq k ω‖ / SSeq ω k) ∂μ ≤
      σ * Real.sqrt (∫ ω, ‖GSeq k ω‖ ^ 2 / (SSeq ω k) ^ 2 ∂μ) := fun k ↦ by
    have hcs := integral_mul_le_sqrt_mul_sqrt (Filter.Eventually.of_forall fun ω ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun ω ↦ div_nonneg (norm_nonneg _)
        (accAdaProxScale_pos _ h hγ η z₀ k).le)
      (hδ_L2 k).norm (hG_ratio_L2 k)
    rw [show (fun ω ↦ (‖GSeq k ω‖ / SSeq ω k) ^ 2) = fun ω ↦ ‖GSeq k ω‖ ^ 2 / (SSeq ω k) ^ 2
      by ext ω; simp [div_pow]] at hcs
    have hmul_le := mul_le_mul_of_nonneg_right (hδ_var k)
      (integral_nonneg fun _ ↦ by positivity : 0 ≤ ∫ ω, ‖GSeq k ω‖ ^ 2 / (SSeq ω k) ^ 2 ∂μ)
    exact (hcs.trans (Real.sqrt_le_sqrt hmul_le)).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ])
  have hsq_int : ∀ k, Integrable (fun ω ↦ ‖GSeq k ω‖ ^ 2 / (SSeq ω k) ^ 2) μ := fun k ↦ by
    refine Integrable.of_bound (((((hG_adapt k).mono (ℱ.le (k + 1))).norm.pow 2).div
      (((hS_adapt k).mono (ℱ.le k)).pow 2)).aestronglyMeasurable) (D ^ 2 / η ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)),
      div_le_iff₀ (sq_pos_of_pos (accAdaProxScale_pos _ h hγ η z₀ k))]
    exact norm_accAdaProxGradMap_sq_le hγ hη (hz_step_bd ω k)
  have hsum_log : ∑ k ∈ range t, ∫ ω, ‖GSeq k ω‖ ^ 2 / (SSeq ω k) ^ 2 ∂μ ≤
      2 * (1 + D ^ 2 / η ^ 2) * Real.log (∫ ω, SSeq ω t / γ ∂μ) := by
    have hsq_sum := integrable_sum_of_mem hsq_int t
    rw [← hsq_sum.2]
    have hmono := integral_mono hsq_sum.1 (hlog_int.const_mul _) fun ω ↦
      accAdaProx_gradMap_ratio_sq_sum_le hγ hη (fun j _ ↦ g j ω) (hz_step_bd ω) t
    rw [integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left
      (integral_log_le_log_integral (Filter.Eventually.of_forall hratio_ge) hratio_int hlog_int)
      (by positivity))
  have hL_sum := integrable_sum_of_mem hterm_int t
  have hR_sum := integrable_sum_of_mem hrhs_int t
  have hstep1 : ∫ ω, (∑ k ∈ range t, nesterovWeight k * ⟪δ k ω, zSeq ω (k + 1) - zSeq ω k⟫) ∂μ ≤
      σ * η * (Real.sqrt (∑ k ∈ range t, (nesterovWeight k) ^ 2) *
        Real.sqrt (2 * (1 + D ^ 2 / η ^ 2) * Real.log (∫ ω, SSeq ω t / γ ∂μ))) := by
    calc ∫ ω, (∑ k ∈ range t, nesterovWeight k * ⟪δ k ω, zSeq ω (k + 1) - zSeq ω k⟫) ∂μ
        ≤ ∫ ω, (η * ∑ k ∈ range t, nesterovWeight k * ‖δ k ω‖ * (‖GSeq k ω‖ / SSeq ω k)) ∂μ :=
          integral_mono hL_sum.1 (hR_sum.1.const_mul η) hpoint
      _ = η * ∑ k ∈ range t, nesterovWeight k * ∫ ω, ‖δ k ω‖ * (‖GSeq k ω‖ / SSeq ω k) ∂μ := by
          rw [integral_const_mul, hR_sum.2]; congr 1
          refine sum_congr rfl fun k _ ↦ ?_
          rw [show (fun ω ↦ nesterovWeight k * ‖δ k ω‖ * (‖GSeq k ω‖ / SSeq ω k)) =
            fun ω ↦ nesterovWeight k * (‖δ k ω‖ * (‖GSeq k ω‖ / SSeq ω k)) by ext; ring,
            integral_const_mul]
      _ ≤ σ * η * ∑ k ∈ range t,
            nesterovWeight k * Real.sqrt (∫ ω, ‖GSeq k ω‖ ^ 2 / (SSeq ω k) ^ 2 ∂μ) := by
          have hsum_le : ∑ k ∈ range t,
              nesterovWeight k * ∫ ω, ‖δ k ω‖ * (‖GSeq k ω‖ / SSeq ω k) ∂μ ≤
              ∑ k ∈ range t, nesterovWeight k *
                (σ * Real.sqrt (∫ ω, ‖GSeq k ω‖ ^ 2 / (SSeq ω k) ^ 2 ∂μ)) :=
            sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hcs_term k) (nesterovWeight_pos k).le
          refine (mul_le_mul_of_nonneg_left hsum_le hη.le).trans_eq ?_
          rw [mul_sum, mul_sum]; exact sum_congr rfl fun k _ ↦ by ring
      _ ≤ σ * η * (Real.sqrt (∑ k ∈ range t, (nesterovWeight k) ^ 2) *
            Real.sqrt (∑ k ∈ range t, ∫ ω, ‖GSeq k ω‖ ^ 2 / (SSeq ω k) ^ 2 ∂μ)) := by
          gcongr
          calc ∑ k ∈ range t, nesterovWeight k *
                  Real.sqrt (∫ ω, ‖GSeq k ω‖ ^ 2 / (SSeq ω k) ^ 2 ∂μ)
              ≤ Real.sqrt (∑ k ∈ range t, (nesterovWeight k) ^ 2) *
                  Real.sqrt (∑ k ∈ range t,
                    (Real.sqrt (∫ ω, ‖GSeq k ω‖ ^ 2 / (SSeq ω k) ^ 2 ∂μ)) ^ 2) :=
                Real.sum_mul_le_sqrt_mul_sqrt (range t) _ _
            _ = Real.sqrt (∑ k ∈ range t, (nesterovWeight k) ^ 2) *
                  Real.sqrt (∑ k ∈ range t, ∫ ω, ‖GSeq k ω‖ ^ 2 / (SSeq ω k) ^ 2 ∂μ) := by
                congr 2; exact sum_congr rfl fun k _ ↦
                  Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)
      _ ≤ σ * η * (Real.sqrt (∑ k ∈ range t, (nesterovWeight k) ^ 2) *
            Real.sqrt (2 * (1 + D ^ 2 / η ^ 2) * Real.log (∫ ω, SSeq ω t / γ ∂μ))) := by gcongr
  have hlog_nn : 0 ≤ Real.log (∫ ω, SSeq ω t / γ ∂μ) := Real.log_nonneg <| by
    calc (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂μ := by simp
      _ ≤ ∫ ω, SSeq ω t / γ ∂μ := integral_mono (integrable_const _) hratio_int hratio_ge
  have hfac : η ^ 2 * (2 * (1 + D ^ 2 / η ^ 2)) = 2 * (η ^ 2 + D ^ 2) := by field_simp [hη.ne']
  have hη_sqrt : η * Real.sqrt (2 * (1 + D ^ 2 / η ^ 2)) = Real.sqrt (2 * (η ^ 2 + D ^ 2)) := by
    symm
    calc Real.sqrt (2 * (η ^ 2 + D ^ 2))
        = Real.sqrt (η ^ 2 * (2 * (1 + D ^ 2 / η ^ 2))) := by rw [hfac]
      _ = Real.sqrt (η ^ 2) * Real.sqrt (2 * (1 + D ^ 2 / η ^ 2)) :=
          Real.sqrt_mul (sq_nonneg η) _
      _ = η * Real.sqrt (2 * (1 + D ^ 2 / η ^ 2)) := by rw [Real.sqrt_sq hη.le]
  refine hstep1.trans_eq ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * (1 + D ^ 2 / η ^ 2)),
    Real.sqrt_mul (by positivity : 0 ≤ 2 * (η ^ 2 + D ^ 2))]
  calc σ * η * (Real.sqrt (∑ k ∈ range t, (nesterovWeight k) ^ 2) *
        (Real.sqrt (2 * (1 + D ^ 2 / η ^ 2)) * Real.sqrt (Real.log (∫ ω, SSeq ω t / γ ∂μ))))
      = σ * (η * Real.sqrt (2 * (1 + D ^ 2 / η ^ 2))) *
          Real.sqrt (∑ k ∈ range t, (nesterovWeight k) ^ 2) *
          Real.sqrt (Real.log (∫ ω, SSeq ω t / γ ∂μ)) := by ring
    _ = σ * (Real.sqrt (2 * (η ^ 2 + D ^ 2)) *
          Real.sqrt (∑ k ∈ range t, (nesterovWeight k) ^ 2)) *
          Real.sqrt (Real.log (∫ ω, SSeq ω t / γ ∂μ)) := by
        rw [hη_sqrt]; ring

end StochasticInnerSum

/-! ### Shared Pointwise Telescoping and Integrability Helpers -/

section SharedHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Positivity of `η` and the mirror contraction ratio `1 - D^2 / (2 η^2)` under
`√2 * D / 2 < η` and `D > 0`. -/
theorem accAdaProx_mirror_param_pos {D η : ℝ} (hD : 0 < D) (hηD : Real.sqrt 2 * D / 2 < η) :
    0 < η ∧ 0 < 1 - D ^ 2 / (2 * η ^ 2) := by
  have hη : 0 < η := lt_of_le_of_lt (by positivity) hηD
  have hD2 : D ^ 2 < 2 * η ^ 2 := by
    have h1 : Real.sqrt 2 * D < 2 * η := by linarith
    have hsq := pow_lt_pow_left₀ h1 (by positivity) (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  exact ⟨hη, sub_pos.2 ((div_lt_one (by positivity)).2 hD2)⟩

/-- Deterministic trajectory equivalence between `accAdaProx* (fun _ ↦ vF)` and the open-loop
sequence driven by `fun j _ ↦ vF (accAdaProxX (fun _ ↦ vF) h γ η z₀ j)`. -/
theorem accAdaProx_const_seq (vF : H → H) (h : H → EReal) (γ η : ℝ) (z₀ : H) (k : ℕ) :
    accAdaProxY (fun j _ ↦ vF (accAdaProxX (fun _ ↦ vF) h γ η z₀ j)) h γ η z₀ k =
      accAdaProxY (fun _ ↦ vF) h γ η z₀ k ∧
    accAdaProxZ (fun j _ ↦ vF (accAdaProxX (fun _ ↦ vF) h γ η z₀ j)) h γ η z₀ k =
      accAdaProxZ (fun _ ↦ vF) h γ η z₀ k ∧
    accAdaProxScale (fun j _ ↦ vF (accAdaProxX (fun _ ↦ vF) h γ η z₀ j)) h γ η z₀ k =
      accAdaProxScale (fun _ ↦ vF) h γ η z₀ k ∧
    accAdaProxX (fun j _ ↦ vF (accAdaProxX (fun _ ↦ vF) h γ η z₀ j)) h γ η z₀ k =
      accAdaProxX (fun _ ↦ vF) h γ η z₀ k := by
  let g : ℕ → H → H := fun j _ ↦ vF (accAdaProxX (fun _ ↦ vF) h γ η z₀ j)
  induction k with
  | zero => simp [accAdaProxX_zero]
  | succ k ih =>
    have hτ : accAdaProxMirrorStep g h γ η z₀ k =
        accAdaProxMirrorStep (fun _ ↦ vF) h γ η z₀ k := by
      rw [accAdaProxMirrorStep_apply, accAdaProxMirrorStep_apply]
      dsimp only [g]
      rw [ih.2.2.1]
    have hzNext : accAdaProxZ g h γ η z₀ (k + 1) =
        accAdaProxZ (fun _ ↦ vF) h γ η z₀ (k + 1) := by
      rw [accAdaProxZ_succ, accAdaProxZ_succ, hτ]
      dsimp only [g]
      rw [ih.2.1]
    have hyNext : accAdaProxY g h γ η z₀ (k + 1) =
        accAdaProxY (fun _ ↦ vF) h γ η z₀ (k + 1) := by
      rw [accAdaProxY_succ, accAdaProxY_succ, hzNext, ih.2.1, ih.2.2.2]
    have hSNext : accAdaProxScale g h γ η z₀ (k + 1) =
        accAdaProxScale (fun _ ↦ vF) h γ η z₀ (k + 1) := by
      rw [accAdaProxScale_succ, accAdaProxScale_succ, hzNext, ih.2.1, ih.2.2.1]
    refine ⟨hyNext, hzNext, hSNext, ?_⟩
    rw [accAdaProxX_apply, accAdaProxX_apply, hyNext, hzNext]

omit [InnerProductSpace ℝ H] in
/-- Abel summation upper bound on `∑ k < t, (S_k / (2 η)) * (‖z_k - x^*‖^2 - ‖z_{k+1} - x^*‖^2)`
for monotone `S_k > 0` and bounded distances `‖z_k - x^*‖ ≤ D`. -/
theorem accAdaProx_abel_z_diff_sum (SSeq : ℕ → ℝ) (zSeq : ℕ → H) (xStar : H)
    {η D : ℝ} (hη : 0 < η) (hS_pos : ∀ k, 0 < SSeq k) (hS_mono : Monotone SSeq)
    (hz_dist : ∀ k, ‖zSeq k - xStar‖ ≤ D) (t : ℕ) :
    ∑ k ∈ range t, (SSeq k / (2 * η)) * (‖zSeq k - xStar‖ ^ 2 - ‖zSeq (k + 1) - xStar‖ ^ 2) ≤
      D ^ 2 / (2 * η) * SSeq t := by
  have habel := sum_mul_sub_le_of_monotone (w := fun k ↦ SSeq k / (2 * η))
    (d := fun k ↦ ‖zSeq k - xStar‖ ^ 2) (M := D ^ 2) (t := t)
    (fun k _ ↦ div_nonneg (hS_pos k).le (by positivity))
    (fun k _ ↦ div_le_div_of_nonneg_right (hS_mono (Nat.le_succ k)) (by positivity))
    (fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hz_dist k) 2) (sq_nonneg _) (sq_nonneg D)
  linarith [show (SSeq t / (2 * η)) * D ^ 2 = D ^ 2 / (2 * η) * SSeq t by ring]

/-- Weighted telescoping identity for Nesterov-squared objective gaps over `k < t`. -/
theorem accAdaProx_weighted_tel {f : H → ℝ} {h : H → EReal} {γ η : ℝ}
    (z₀ xStar : H) (stepGrad : ℕ → H → H) {t : ℕ} (ht : 1 ≤ t) :
    let ySeq := accAdaProxY stepGrad h γ η z₀
    let Δ : ℕ → ℝ := fun k ↦ compositeObj f h (ySeq k) - compositeObj f h xStar
    (nesterovWeight (t - 1)) ^ 2 * Δ t =
      ∑ k ∈ range t, ((nesterovWeight k) ^ 2 * Δ (k + 1) -
        (if k = 0 then (0 : ℝ) else (nesterovWeight (k - 1)) ^ 2) * Δ k) := by
  intro ySeq Δ
  let phi : ℕ → ℝ := fun k ↦ (if k = 0 then (0 : ℝ) else (nesterovWeight (k - 1)) ^ 2) * Δ k
  have ht0 : t ≠ 0 := by omega
  simp_rw [show ∀ k, (nesterovWeight k) ^ 2 * Δ (k + 1) -
    (if k = 0 then (0 : ℝ) else (nesterovWeight (k - 1)) ^ 2) * Δ k =
    phi (k + 1) - phi k from fun k ↦ by simp [phi]]
  rw [sum_range_sub phi t]
  simp [phi, ht0]

private lemma prev_weight_sq_sub (k : ℕ) :
    (nesterovWeight k) ^ 2 * (1 - (nesterovWeight k)⁻¹) =
      if k = 0 then 0 else (nesterovWeight (k - 1)) ^ 2 := by
  cases k with
  | zero => simp [nesterovWeight_zero]
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hsq : (nesterovWeight (m + 1)) ^ 2 * (1 - (nesterovWeight (m + 1))⁻¹) =
        (nesterovWeight (m + 1)) ^ 2 - nesterovWeight (m + 1) := by
      rw [mul_sub, mul_one, sq, mul_assoc, mul_inv_cancel₀ (nesterovWeight_pos (m + 1)).ne',
        mul_one]
    rw [hsq, nesterovWeight_sq_sub m]

/-- Multiplies a one-step composite descent inequality by `(nesterovWeight k)^2` and converts
`(1 - θ_k)` into the previous Nesterov squared weight. -/
theorem accAdaProx_weighted_step_combine {f : H → ℝ} {h : H → EReal} {γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (z₀ xStar : H) (stepGrad : ℕ → H → H)
    (vF : H → H) (k : ℕ) {rem : ℝ}
    (hdesc : compositeObj f h (accAdaProxY stepGrad h γ η z₀ (k + 1)) ≤
      (1 - (nesterovWeight k)⁻¹) * compositeObj f h (accAdaProxY stepGrad h γ η z₀ k) +
        (nesterovWeight k)⁻¹ * compositeObj f h xStar +
        (nesterovWeight k)⁻¹ *
          ⟪vF (accAdaProxX stepGrad h γ η z₀ k) - stepGrad k (accAdaProxX stepGrad h γ η z₀ k),
            accAdaProxZ stepGrad h γ η z₀ (k + 1) - accAdaProxZ stepGrad h γ η z₀ k⟫ +
        (nesterovWeight k)⁻¹ *
          ⟪vF (accAdaProxX stepGrad h γ η z₀ k) - stepGrad k (accAdaProxX stepGrad h γ η z₀ k),
            accAdaProxZ stepGrad h γ η z₀ k - xStar⟫ +
        (nesterovWeight k)⁻¹ ^ 2 / (2 * accAdaProxStepSize stepGrad h γ η z₀ k) *
          (‖accAdaProxZ stepGrad h γ η z₀ k - xStar‖ ^ 2 -
            ‖accAdaProxZ stepGrad h γ η z₀ (k + 1) - xStar‖ ^ 2) + rem) :
    (nesterovWeight k) ^ 2 *
        (compositeObj f h (accAdaProxY stepGrad h γ η z₀ (k + 1)) - compositeObj f h xStar) -
      (if k = 0 then (0 : ℝ) else (nesterovWeight (k - 1)) ^ 2) *
        (compositeObj f h (accAdaProxY stepGrad h γ η z₀ k) - compositeObj f h xStar) ≤
      nesterovWeight k *
          ⟪vF (accAdaProxX stepGrad h γ η z₀ k) - stepGrad k (accAdaProxX stepGrad h γ η z₀ k),
            accAdaProxZ stepGrad h γ η z₀ (k + 1) - accAdaProxZ stepGrad h γ η z₀ k⟫ +
        nesterovWeight k *
          ⟪vF (accAdaProxX stepGrad h γ η z₀ k) - stepGrad k (accAdaProxX stepGrad h γ η z₀ k),
            accAdaProxZ stepGrad h γ η z₀ k - xStar⟫ +
        (accAdaProxScale stepGrad h γ η z₀ k / (2 * η)) *
          (‖accAdaProxZ stepGrad h γ η z₀ k - xStar‖ ^ 2 -
            ‖accAdaProxZ stepGrad h γ η z₀ (k + 1) - xStar‖ ^ 2) +
        (nesterovWeight k) ^ 2 * rem := by
  set ySeq := accAdaProxY stepGrad h γ η z₀
  set zSeq := accAdaProxZ stepGrad h γ η z₀
  set SSeq := accAdaProxScale stepGrad h γ η z₀
  set δk := vF (accAdaProxX stepGrad h γ η z₀ k) - stepGrad k (accAdaProxX stepGrad h γ η z₀ k)
  have hα := (nesterovWeight_pos k).ne'
  have hS : accAdaProxScale stepGrad h γ η z₀ k ≠ 0 :=
    (accAdaProxScale_pos stepGrad h hγ η z₀ k).ne'
  have hηk : accAdaProxStepSize stepGrad h γ η z₀ k = η / SSeq k :=
    accAdaProxStepSize_apply _ _ _ _ _ _
  have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hdesc (compositeObj f h xStar))
    (sq_nonneg (nesterovWeight k))
  have h1 : (nesterovWeight k) ^ 2 * ((1 - (nesterovWeight k)⁻¹) * compositeObj f h (ySeq k) +
      (nesterovWeight k)⁻¹ * compositeObj f h xStar - compositeObj f h xStar) =
      (if k = 0 then (0 : ℝ) else (nesterovWeight (k - 1)) ^ 2) *
        (compositeObj f h (ySeq k) - compositeObj f h xStar) := by
    rw [← prev_weight_sq_sub k]; ring
  have h2 : (nesterovWeight k) ^ 2 * ((nesterovWeight k)⁻¹ * ⟪δk, zSeq (k + 1) - zSeq k⟫) =
      nesterovWeight k * ⟪δk, zSeq (k + 1) - zSeq k⟫ := by field_simp [hα]
  have h3 : (nesterovWeight k) ^ 2 * ((nesterovWeight k)⁻¹ * ⟪δk, zSeq k - xStar⟫) =
      nesterovWeight k * ⟪δk, zSeq k - xStar⟫ := by field_simp [hα]
  have h4 : (nesterovWeight k) ^ 2 *
      ((nesterovWeight k)⁻¹ ^ 2 / (2 * accAdaProxStepSize stepGrad h γ η z₀ k) *
        (‖zSeq k - xStar‖ ^ 2 - ‖zSeq (k + 1) - xStar‖ ^ 2)) =
      (SSeq k / (2 * η)) * (‖zSeq k - xStar‖ ^ 2 - ‖zSeq (k + 1) - xStar‖ ^ 2) := by
    rw [hηk]; field_simp [hα, hη.ne', hS]
  nlinarith

/-- Telescoping lower bound `η * (S_t - γ) ≤ ∑ k < t, (η / 2) * ‖G̃_{z,k}‖^2 / S_k`. -/
theorem accAdaProx_gradMap_sqrt_sum_lower {h : H → EReal} {γ η D : ℝ} (hγ : 0 < γ)
    (hη : 0 < η) {z₀ : H} (stepGrad : ℕ → H → H)
    (hz_step_bd : ∀ k,
      ‖accAdaProxZ stepGrad h γ η z₀ (k + 1) - accAdaProxZ stepGrad h γ η z₀ k‖ ≤ D)
    (t : ℕ) :
    let GSeq := accAdaProxGradMap stepGrad h γ η z₀
    let SSeq := accAdaProxScale stepGrad h γ η z₀
    η * (SSeq t - γ) ≤ ∑ k ∈ range t, (η / 2) * (‖GSeq k‖ ^ 2 / SSeq k) := by
  intro GSeq SSeq
  have ha_eq : ∀ m, SSeq m = Real.sqrt (γ ^ 2 + ∑ i ∈ range m, ‖GSeq i‖ ^ 2) := fun m ↦ by
    rw [← accAdaProxScale_sq_eq_add_sum _ h hγ hη z₀ m,
      Real.sqrt_sq (accAdaProxScale_pos _ h hγ η z₀ m).le]
  have hsqrt_bd := lemma_summation_sqrt (a := fun k ↦ ‖GSeq k‖ ^ 2) (A₀ := γ ^ 2)
    (C := D ^ 2 / η ^ 2) (sq_pos_of_pos hγ) (fun _ ↦ sq_nonneg _)
    (fun k ↦ by rw [← accAdaProxScale_sq_eq_add_sum _ h hγ hη z₀ k]
                exact norm_accAdaProxGradMap_sq_le hγ hη (hz_step_bd k)) t
  have hleft : ∑ k ∈ range t, (η / 2) * (‖GSeq k‖ ^ 2 / SSeq k) =
      (η / 2) * ∑ k ∈ range t, ‖GSeq k‖ ^ 2 / Real.sqrt (γ ^ 2 + ∑ i ∈ range k, ‖GSeq i‖ ^ 2) := by
    rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by rw [← ha_eq k]
  rw [hleft, ← ha_eq t, Real.sqrt_sq hγ.le] at *
  linarith [mul_le_mul_of_nonneg_left hsqrt_bd.1 (by positivity : 0 ≤ η / 2)]

variable [CompleteSpace H]

/-- Integrability of the accelerated objective gap `F(y_t) - F*` dominated by an integrable
right-hand side plus martingale noise terms. -/
theorem accAdaProx_integrable_gap {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {f : H → ℝ} (hf_cont : Continuous f) {h : H → EReal} (hh : IsProper h)
    (hlsc : LowerSemicontinuous h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) {z₀ xStar : H} (hz₀ : h z₀ ≠ ⊤)
    (hmin : IsMinOn (erealCompositeObj f h) univ xStar) {g : ℕ → Ω → H}
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) (hg_L2 : ∀ k, MemLp (g k) 2 μ)
    {vF : H → H}
    (hunbiased : ∀ k,
      μ[g k | ℱ k] =ᵐ[μ] fun ω ↦ vF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k))
    {σ : ℝ}
    (hvar : ∀ k,
      μ[fun ω ↦ ‖g k ω - vF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
        fun _ ↦ σ ^ 2)
    (hz_step_bd : ∀ ω k,
      ‖accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ (k + 1) -
        accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k‖ ≤ D)
    (hz_dist_bd : ∀ ω k, ‖accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k - xStar‖ ≤ D)
    {t : ℕ} {B : Ω → ℝ} (hB_int : Integrable B μ)
    (hpt : ∀ ω, (nesterovWeight (t - 1)) ^ 2 *
      (compositeObj f h (accAdaProxY (fun j _ ↦ g j ω) h γ η z₀ t) - optVal f h) ≤
      B ω +
        ∑ k ∈ range t, nesterovWeight k *
          ⟪vF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k) - g k ω,
            accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ (k + 1) -
              accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k⟫ +
        ∑ k ∈ range t, nesterovWeight k *
          ⟪vF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k) - g k ω,
            accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k - xStar⟫) :
    Integrable (fun ω ↦
      compositeObj f h (accAdaProxY (fun j _ ↦ g j ω) h γ η z₀ t) - optVal f h) μ := by
  have hbdd := bddBelow_of_isMinOn_erealCompositeObj hh hmin
  obtain ⟨_, hy_adapt, _, _, _⟩ :=
    stronglyAdapted_accAdaProx_of_seq ℱ hg_meas hh hlsc hh_conv hγ hη z₀
  have hΔ_sm : StronglyMeasurable[mΩ] (fun ω ↦
      compositeObj f h (accAdaProxY (fun j _ ↦ g j ω) h γ η z₀ t) - optVal f h) :=
    (stronglyMeasurable_compositeObj_comp hf_cont hlsc ((hy_adapt t).mono (ℱ.le t))).sub
      stronglyMeasurable_const
  let δ : ℕ → Ω → H := fun k ω ↦ vF (accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k) - g k ω
  let zSeq : Ω → ℕ → H := fun ω k ↦ accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k
  have hip1 : Integrable (fun ω ↦ ∑ k ∈ range t,
      nesterovWeight k * ⟪δ k ω, zSeq ω (k + 1) - zSeq ω k⟫) μ :=
    (integrable_sum_of_mem (fun k ↦ by
      obtain ⟨hδ_L2, _, _⟩ := accAdaProx_stoch_noise_props ℱ hg_meas hg_L2 hunbiased hvar
      obtain ⟨_, _, hz_adapt, _, _⟩ :=
        stronglyAdapted_accAdaProx_of_seq ℱ hg_meas hh hlsc hh_conv hγ hη z₀
      have hdz_L2 : MemLp (fun ω ↦ zSeq ω (k + 1) - zSeq ω k) 2 μ := MemLp.of_bound
        (((hz_adapt (k + 1)).sub ((hz_adapt k).mono (ℱ.mono (Nat.le_succ k)))).mono
          (ℱ.le (k + 1))).aestronglyMeasurable D
        (Filter.Eventually.of_forall fun ω ↦ hz_step_bd ω k)
      exact (integrable_inner_of_memLp_two (hδ_L2 k) hdz_L2).const_mul _) t).1
  have hip2 : Integrable (fun ω ↦ ∑ k ∈ range t, nesterovWeight k * ⟪δ k ω, zSeq ω k - xStar⟫) μ :=
    (integrable_sum_of_mem (fun k ↦ ((accAdaProx_integrable_noise_z_sub_eq_zero (μ := μ) ℱ hh
      hlsc hh_conv hγ hη (D := D) hg_meas hg_L2 hunbiased hvar hz_dist_bd k).1).const_mul _) t).1
  have hα_pos : 0 < (nesterovWeight (t - 1)) ^ 2 := sq_pos_of_pos (nesterovWeight_pos _)
  refine (((hB_int.add hip1).add hip2).const_mul ((nesterovWeight (t - 1)) ^ 2)⁻¹).mono'
    hΔ_sm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ compositeObj f h (accAdaProxY (fun j _ ↦ g j ω) h γ η z₀ t) - optVal f h :=
    sub_optVal_nonneg hbdd ((apply_accAdaProx_ne_top_and_convex_le hh hlsc hh_conv hγ hη hz₀).2.1 t)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hle := mul_le_mul_of_nonneg_left (hpt ω) (inv_nonneg.2 hα_pos.le)
  rwa [inv_mul_cancel_left₀ hα_pos.ne'] at hle

/-- Upper bound `√(2(η^2 + D^2) ∑ k < t, α_k^2) ≤ √(8(η^2 + D^2)) * t^(3/2)` for `t ≥ 1`. -/
theorem accAdaProx_sqrt_sum_alpha_sq_le (η D : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    Real.sqrt (2 * (η ^ 2 + D ^ 2) * ∑ k ∈ range t, (nesterovWeight k) ^ 2) ≤
      Real.sqrt (8 * (η ^ 2 + D ^ 2)) * (t : ℝ) ^ ((3 : ℝ) / 2) := by
  have hrpow : Real.sqrt ((t : ℝ) ^ 3) = (t : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (t : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg t)]
    norm_num
  have hsum := sum_nesterovWeight_sq_le ht
  have hmul : 2 * (η ^ 2 + D ^ 2) * ∑ k ∈ range t, (nesterovWeight k) ^ 2 ≤
      8 * (η ^ 2 + D ^ 2) * (t : ℝ) ^ 3 := by
    have : 0 ≤ η ^ 2 + D ^ 2 := by positivity
    nlinarith
  exact (Real.sqrt_le_sqrt hmul).trans_eq (by rw [Real.sqrt_mul (by positivity), hrpow])

/-- Lower bound `t^2 / 4 ≤ α_{t-1}^2` on the terminal Nesterov weight for `t ≥ 1`. -/
theorem nesterovWeight_sq_div_le {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ) ^ 2 / 4 ≤ (nesterovWeight (t - 1)) ^ 2 := by
  have h1 := half_add_two_le_nesterovWeight (t - 1)
  have hcast : ((t - 1 : ℕ) : ℝ) + 2 = (t : ℝ) + 1 := by
    have : t - 1 + 1 = t := Nat.sub_add_cancel ht
    exact_mod_cast (by omega : t - 1 + 2 = t + 1)
  have hhalf : (t : ℝ) / 2 ≤ nesterovWeight (t - 1) := by linarith
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (t : ℝ) / 2) hhalf 2
  linarith

end SharedHelpers

end Papers.arxiv_2605_05944
