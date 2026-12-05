module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Taha El Bakkali, El Mahdi Chayti, Qiuyi Zhang,
Imane Rahali, and Omar Saadi, "Stochastic Zeroth-Order Optimization Under Heavy-Tailed Noise",
arXiv:2605.17394 (v1), https://arxiv.org/abs/2605.17394. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_17394.BaseDeviation
public import Papers.arxiv_2605_17394.MomentumFluctuation
public import Papers.arxiv_2605_17394.MomentumPathHelpers

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Momentum RSC-ZO Convergence, Warm Start, Localization, and Query Complexity

This module formalizes the complete high-probability convergence analysis and query-complexity
consequences of Momentum RSC-ZO under weak-$L_p$ gradient noise (`p ∈ (1, 2]`) from El Bakkali,
Chayti, Zhang, Rahali, and Saadi (`arXiv:2605.17394v1`), proven entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Drift recurrence, descent, and Lyapunov step**:
  `Papers.«arxiv-2605.17394».momentum_drift_recurrence_eq`, `momentum_drift_recurrence_sq_le`,
  `momentum_descent_le`, `momentum_descent_localized_le`, `momentum_lyapunov_step_le`.
* **Warm start and initialization**: `momCG`, `momCG_def`, `momCG_pos`, `momCG_nonneg`, `momG`,
  `momG_def`, `momG_nonneg`, `momentum_warm_start_ge`, `momentum_init_subset`,
  `momentum_initialization_ge`.
* **Localized convergence**: `momentum_localized_convergence_ge`.
* **Complexity and main theorem**: `momentum_complexity_convergence`,
  `momentum_canonical_convergence`, `momentum_unit_batch_of_le`, `momentum_unit_batch_of_beta`.

## Source correspondence

`main.tex` (`arXiv:2605.17394v1`):
* `\label{lem:momentum-drift-recurrence}` (`main.tex:3477-3549`): `momentum_drift_recurrence_eq`,
  `momentum_drift_recurrence_sq_le`.
* `\label{lem:momentum-descent}` (`main.tex:3553-3623`): `momentum_descent_le`,
  `momentum_descent_localized_le`.
* `\label{thm:momentum-lyapunov-step}` (`main.tex:3625-3698`): `momentum_lyapunov_step_le`.
* `\label{lem:momentum-warm-start}` (`main.tex:3702-3733`): `momCG`, `momG`,
  `momentum_warm_start_ge`.
* `\label{lem:momentum-initialization}` (`main.tex:3735-3824`): `momentum_init_subset`,
  `momentum_initialization_ge`.
* `\label{thm:momentum-localized-convergence}` (`main.tex:3828-3943`):
  `momentum_localized_convergence_ge`.
* `\label{cor:momentum-complexity}`, `\label{thm:momentum-main}`, `\label{rem:momentum-complexity}`
  (`main.tex:691-846, 3951-4152`): `momentum_complexity_convergence`,
  `momentum_canonical_convergence`, `momentum_unit_batch_of_le`, `momentum_unit_batch_of_beta`
  (inheriting the `p`-dependent constants `C_B(p)`, `C_G(p)` and the `Real.log 2 ≤ η` Freedman
  condition documented in `README.md` Formalization Notes).
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.Probability PaperLib
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2605_17394

/-! ### 1. Drift Recurrence, Descent, and One-Step Lyapunov Inequality -/

section DriftDescentLyapunov

private lemma estScale_nonneg {d : ℕ} {L Δbar₀ σ μ : ℝ} (hL : 0 ≤ L) (hσ : 0 ≤ σ)
    (hμ : 0 ≤ μ) : 0 ≤ estScale d L Δbar₀ σ μ := by
  rw [estScale_def, dirScale_def]
  exact mul_nonneg (Nat.cast_nonneg d)
    (add_nonneg (div_nonneg (add_nonneg (Real.sqrt_nonneg _) hσ) (Real.sqrt_nonneg _))
      (mul_nonneg hL hμ))

private lemma momU_nonneg {d M T : ℕ} {p L Δbar₀ σ μ β δ : ℝ} (hL : 0 ≤ L) (hσ : 0 ≤ σ)
    (hμ : 0 ≤ μ) (hδ0 : 0 < δ) (hδT : δ ≤ 2 * (T : ℝ)) (hβ1 : β ≤ 1) :
    0 ≤ momU d M p L Δbar₀ σ μ β δ T := by
  rw [momU_def]
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have hlam : 0 ≤ Real.log (2 * (T : ℝ) / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδT)
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (estScale_nonneg hL hσ hμ))
    (Real.rpow_nonneg (div_nonneg (mul_nonneg h1β hlam) (Nat.cast_nonneg M)) _))
    (Real.sqrt_nonneg _)

private lemma momB_nonneg {d M T : ℕ} {p L Δbar₀ σ μ β δ : ℝ} (hp : 1 < p) (hL : 0 ≤ L)
    (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hδ0 : 0 < δ) (hδT : δ ≤ 2 * (T : ℝ)) (hβ1 : β ≤ 1) :
    0 ≤ momB d M p L Δbar₀ σ μ β δ T := by
  rw [momB_def]
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have hlam : 0 ≤ Real.log (2 * (T : ℝ) / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδT)
  exact mul_nonneg (mul_nonneg
    (div_nonneg (Real.rpow_nonneg zero_le_two _) (sub_pos.mpr hp).le)
    (estScale_nonneg hL hσ hμ))
    (Real.rpow_nonneg (div_nonneg (mul_nonneg h1β hlam) (Nat.cast_nonneg M)) _)

/-- **Drift recurrence identity (`lem:momentum-drift-recurrence`, part 1):**
`u_{t+1} = β • u_t + (1 - β) • b_{t+1} + β • (∇ f_μ(x_t) - ∇ f_μ(x_{t+1}))`. -/
theorem momentum_drift_recurrence_eq {d M₀ M : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ℙ : Measure Ξ) (α β μ τ₀ τ : ℝ) (F : MomVec d → Ξ → ℝ) (x₀ : MomVec d)
    (b₀ : Fin M₀ → MomSample d Ξ) (b : ℕ → Fin M → MomSample d Ξ) (t : ℕ) :
    let x := momentumRscZoIter α β μ τ₀ τ F x₀ b₀ b
    let m := momentumRscZoBuf α β μ τ₀ τ F x₀ b₀ b
    let fμ := Optimization.sphericalSmooth μ (popObj ℙ F)
    let gf := fun s ↦ gradient fμ (x s)
    let a := momNoiseErr ℙ α β μ τ₀ τ F x₀ b₀ b
    let bias := momBiasErr ℙ α β μ τ₀ τ F x₀ b₀ b
    let u := momDrift β m gf a
    u (t + 1) = β • u t + (1 - β) • bias (t + 1) + β • (gf t - gf (t + 1)) := by
  intro x m fμ gf a bias u
  exact drift_recurrence_eq β m (momentumRscZoGrad α β μ τ₀ τ F x₀ b₀ b) gf a bias t
    (momentumRscZoBuf_succ α β μ τ₀ τ F x₀ b₀ b t)
    (momNoiseErr_add_momBiasErr ℙ α β μ τ₀ τ F x₀ b₀ b (t + 1))

/-- **Localized squared-norm drift bound (`lem:momentum-drift-recurrence`, part 2):**
on `momLocPred ... (t + 1) ω`,
`‖u_{t+1}‖² ≤ (1 + β)/2 ‖u_t‖² + 2(1 - β) B² + (3 β² L² α²)/(1 - β) ‖m_t‖²`. -/
theorem momentum_drift_recurrence_sq_le {d M₀ M T : ℕ} [NeZero d] {Ω Ξ : Type*}
    [MeasurableSpace Ξ] {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ]
    {L p σ μ α β τ₀ τ δ : ℝ} {F : MomVec d → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F)
    (hbdd : BddBelow (Set.range (popObj ℙ F))) (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ)
    (hT : 4 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ1 : 1 / 2 ≤ β) (hβ2 : β < 1)
    (hα : 0 ≤ α) (hM_ge : (1 - β) * Real.log (2 * (T : ℝ) / δ) ≤ (M : ℝ)) (x₀ : MomVec d)
    (hτ : τ = 8 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ *
      ((M : ℝ) / ((1 - β) * Real.log (2 * (T : ℝ) / δ))) ^ (1 / p))
    (b₀ : Ω → Fin M₀ → MomSample d Ξ) (b : ℕ → Ω → Fin M → MomSample d Ξ)
    {t : ℕ} {ω : Ω}
    (hloc : momLocPred ℙ α β μ τ₀ τ (smoothedGap (popObj ℙ F) x₀ L μ) F x₀ b₀ b (t + 1) ω) :
    let Δbar₀ := smoothedGap (popObj ℙ F) x₀ L μ
    let B := momB d M p L Δbar₀ σ μ β δ T
    let x := momentumRscZoIter α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω)
    let m := momentumRscZoBuf α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω)
    let fμ := Optimization.sphericalSmooth μ (popObj ℙ F)
    let gf := fun s ↦ gradient fμ (x s)
    let a := momNoiseErr ℙ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω)
    let u := momDrift β m gf a
    ‖u (t + 1)‖ ^ 2 ≤
      (1 + β) / 2 * ‖u t‖ ^ 2 + 2 * (1 - β) * B ^ 2 +
        (3 * β ^ 2 * L ^ 2 * α ^ 2) / (1 - β) * ‖m t‖ ^ 2 := by
  intro Δbar₀ B x m fμ gf a u
  have hβ0 : 0 ≤ β := by linarith
  have hloc' : ∀ s ≤ t + 1,
      popObj ℙ F (momentumRscZoIter α β μ τ₀
        (8 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ *
          ((M : ℝ) / ((1 - β) * Real.log (2 * (T : ℝ) / δ))) ^ (1 / p))
        F x₀ (b₀ ω) (fun r ↦ b r ω) s) - fStar (popObj ℙ F) ≤
        4 * smoothedGap (popObj ℙ F) x₀ L μ := by
    have hl := (momLocPred_def ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b (t + 1) ω).mp hloc
    rwa [hτ] at hl
  have hb : ‖momBiasErr ℙ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) (t + 1)‖ ≤ B := by
    have hbias := (momentum_onestep_bias_le hF hbdd hN hμ hT hδ0 hδ1 hβ0 hβ2 hM_ge x₀ (b₀ ω)
      (fun r ↦ b r ω) (t + 1) hloc').1
    rwa [← hτ] at hbias
  have hfμ := hF.isGradSmooth_popObj.sphericalSmooth μ
  have heq : u (t + 1) =
      β • u t + (1 - β) • momBiasErr ℙ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) (t + 1) +
        β • (gf t - gf (t + 1)) :=
    momentum_drift_recurrence_eq ℙ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) t
  have hxstep : x (t + 1) = x t - α • m t :=
    momentumRscZoIter_succ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) t
  exact drift_recurrence_sq_le (B := B)
    (b := momBiasErr ℙ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω))
    (u := u) (gf := gf) (m := m) (x := x)
    heq hβ1 hβ2 hα hxstep (hfμ.norm_gradient_sub_le (x t) (x (t + 1))) hb

/-- **Unstopped momentum descent inequality (`lem:momentum-descent`, part 1):**
for `0 < L`, `0 ≤ α ≤ 1 / (2 * L)`,
`f_μ(x_{t+1}) ≤ f_μ(x_t) - (α / 2) ‖∇ f_μ(x_t)‖² - (α / 4) ‖m_t‖² + α ‖u_t‖² + α ‖ẑ_t‖²`. -/
theorem momentum_descent_le {d M₀ M : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L α β μ τ₀ τ : ℝ} {F : MomVec d → Ξ → ℝ}
    (hF : IsSampleSmooth ℙ L F) (hL : 0 < L) (hα0 : 0 ≤ α) (hα : α ≤ 1 / (2 * L))
    (x₀ : MomVec d) (b₀ : Fin M₀ → MomSample d Ξ) (b : ℕ → Fin M → MomSample d Ξ) (t : ℕ) :
    let x := momentumRscZoIter α β μ τ₀ τ F x₀ b₀ b
    let m := momentumRscZoBuf α β μ τ₀ τ F x₀ b₀ b
    let fμ := Optimization.sphericalSmooth μ (popObj ℙ F)
    let gf := fun s ↦ gradient fμ (x s)
    let a := momNoiseErr ℙ α β μ τ₀ τ F x₀ b₀ b
    let u := momDrift β m gf a
    fμ (x (t + 1)) ≤
      fμ (x t) - α / 2 * ‖gf t‖ ^ 2 - α / 4 * ‖m t‖ ^ 2 +
        α * ‖u t‖ ^ 2 + α * ‖zhat β a t‖ ^ 2 := by
  intro x m fμ gf a u
  have hLα : L * α ≤ 1 / 2 := (le_div_iff₀' hL).mp (hα.trans_eq (by ring))
  exact momentum_descent_step_le (hF.isGradSmooth_popObj.sphericalSmooth μ) hα0 hLα
    (momentumRscZoIter_succ α β μ τ₀ τ F x₀ b₀ b t)
    (by dsimp only [u, gf, fμ]; rw [momDrift_def, sub_add_cancel])

/-- **Stopped localized momentum descent inequality (`lem:momentum-descent`, part 2):**
on `momLocPred ... t ω` and `‖z_t ω‖ ≤ U`,
`f_μ(x_{t+1}) ≤ f_μ(x_t) - (α / 2) ‖∇ f_μ(x_t)‖² - (α / 4) ‖m_t‖² + α ‖u_t‖² + α U²`. -/
theorem momentum_descent_localized_le {d M₀ M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L α β μ τ₀ τ Δbar₀ U : ℝ}
    {F : MomVec d → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F) (hL : 0 < L) (hα0 : 0 ≤ α)
    (hα : α ≤ 1 / (2 * L)) (x₀ : MomVec d)
    (b₀ : Ω → Fin M₀ → MomSample d Ξ) (b : ℕ → Ω → Fin M → MomSample d Ξ)
    {t : ℕ} {ω : Ω}
    (hloc : momLocPred ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω)
    (hz : ‖momStoppedFluct ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω‖ ≤ U) :
    let x := momentumRscZoIter α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω)
    let m := momentumRscZoBuf α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω)
    let fμ := Optimization.sphericalSmooth μ (popObj ℙ F)
    let a := momNoiseErr ℙ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω)
    let u := momDrift β m (fun s ↦ gradient fμ (x s)) a
    fμ (x (t + 1)) ≤
      fμ (x t) - α / 2 * ‖gradient fμ (x t)‖ ^ 2 - α / 4 * ‖m t‖ ^ 2 +
        α * ‖u t‖ ^ 2 + α * U ^ 2 := by
  intro x m fμ a u
  have hdesc := momentum_descent_le (β := β) (μ := μ) (τ₀ := τ₀) (τ := τ) hF hL hα0 hα x₀
    (b₀ ω) (fun r ↦ b r ω) t
  have hzeq : zhat β a t = momStoppedFluct ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω := by
    rw [momStoppedFluct_eq_zhat_of_loc ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b hloc, zhat_def]
  have hz_sq : α * ‖zhat β a t‖ ^ 2 ≤ α * U ^ 2 := by
    rw [hzeq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) hα0
  linarith

/-- **One-step Lyapunov inequality (`thm:momentum-lyapunov-step`):**
assuming `β ∈ [1/2, 1)`, `0 ≤ α ≤ min {1 / (2 L), (1 - β) / (4 √3 β L)}`, on
`momLocPred ... (t + 1) ω` and `‖z_t ω‖ ≤ U`,
`Φ_{t+1} ≤ Φ_t - (α / 2) ‖∇ f_μ(x_t)‖² - (α / 8) ‖m_t‖² + α (U² + 4 B²)`. -/
theorem momentum_lyapunov_step_le {d M₀ M T : ℕ} [NeZero d] {Ω Ξ : Type*}
    [MeasurableSpace Ξ] {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ]
    {L p σ μ α β τ₀ τ δ U : ℝ} {F : MomVec d → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F)
    (hbdd : BddBelow (Set.range (popObj ℙ F))) (hN : HasWeakLpGradNoise ℙ F p σ)
    (hμ : 0 < μ) (hL : 0 < L) (hT : 4 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hβ1 : 1 / 2 ≤ β) (hβ2 : β < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (2 * L))
    (hα2 : α ≤ (1 - β) / (4 * Real.sqrt 3 * β * L))
    (hM_ge : (1 - β) * Real.log (2 * (T : ℝ) / δ) ≤ (M : ℝ)) (x₀ : MomVec d)
    (hτ : τ = 8 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ *
      ((M : ℝ) / ((1 - β) * Real.log (2 * (T : ℝ) / δ))) ^ (1 / p))
    (b₀ : Ω → Fin M₀ → MomSample d Ξ) (b : ℕ → Ω → Fin M → MomSample d Ξ)
    {t : ℕ} {ω : Ω}
    (hloc : momLocPred ℙ α β μ τ₀ τ (smoothedGap (popObj ℙ F) x₀ L μ) F x₀ b₀ b (t + 1) ω)
    (hz : ‖momStoppedFluct ℙ α β μ τ₀ τ
      (smoothedGap (popObj ℙ F) x₀ L μ) F x₀ b₀ b t ω‖ ≤ U) :
    let Δbar₀ := smoothedGap (popObj ℙ F) x₀ L μ
    let B := momB d M p L Δbar₀ σ μ β δ T
    let fμ := Optimization.sphericalSmooth μ (popObj ℙ F)
    let x := momentumRscZoIter α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω)
    let m := momentumRscZoBuf α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω)
    let gf := fun s ↦ gradient fμ (x s)
    let a := momNoiseErr ℙ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω)
    let u := momDrift β m gf a
    momLyapunov α β fμ x u (t + 1) ≤
      momLyapunov α β fμ x u t - α / 2 * ‖gf t‖ ^ 2 - α / 8 * ‖m t‖ ^ 2 +
        α * (U ^ 2 + 4 * B ^ 2) := by
  intro Δbar₀ B fμ x m gf a u
  have hLα : L * α ≤ 1 / 2 := (le_div_iff₀' hL).mp (hα1.trans_eq (by ring))
  have hβ_pos : 0 < β := by linarith
  have hα_quad : 6 * β ^ 2 * L ^ 2 * α ^ 2 ≤ (1 - β) ^ 2 / 8 :=
    sq_stepsize_cond_of_le hL hβ_pos hα0 hα2
  have hzeq : zhat β a t = momStoppedFluct ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω := by
    rw [momStoppedFluct_eq_zhat_of_loc ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b
      (hloc.mono (Nat.le_succ t)), zhat_def]
  have hzh : ‖zhat β a t‖ ≤ U := by rw [hzeq]; exact hz
  have hdrift := momentum_drift_recurrence_sq_le hF hbdd hN hμ hT hδ0 hδ1 hβ1 hβ2 hα0 hM_ge
    x₀ hτ b₀ b hloc
  exact lyapunov_step_le (hF.isGradSmooth_popObj.sphericalSmooth μ) hβ2 hα0 hLα hα_quad
    (momentumRscZoIter_succ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) t)
    (by dsimp only [u, gf, fμ]; rw [momDrift_def, sub_add_cancel]) hzh hdrift

end DriftDescentLyapunov

/-! ### 2. Warm Start Deviation and Initialization -/

section WarmStartAndInit

/-- Exponent-dependent warm-start constant `C_G(p) = 130 + 2 ^ (4 - p) / (p - 1)`
(`lem:momentum-warm-start`). -/
def momCG (p : ℝ) : ℝ := 130 + 2 ^ (4 - p) / (p - 1)

/-- Definitional formula for `momCG`. -/
theorem momCG_def (p : ℝ) : momCG p = 130 + 2 ^ (4 - p) / (p - 1) := by rfl

/-- Strict positivity of `momCG p` for `1 < p`. -/
theorem momCG_pos {p : ℝ} (hp : 1 < p) : 0 < momCG p := by
  rw [momCG_def]
  exact add_pos (by norm_num) (div_pos (Real.rpow_pos_of_pos zero_lt_two _) (sub_pos.mpr hp))

/-- Nonnegativity of `momCG p` for `1 < p`. -/
theorem momCG_nonneg {p : ℝ} (hp : 1 < p) : 0 ≤ momCG p := (momCG_pos hp).le

/-- High-probability warm-start deviation bound `G` with `λ₀ = log (2 / δ)` and
`C_G(p) = 130 + 2 ^ (4 - p) / (p - 1)`. -/
def momG (d M₀ : ℕ) (p L Δbar₀ σ μ δ : ℝ) : ℝ :=
  momCG p * estScale d L Δbar₀ σ μ *
    (Real.log (2 / δ) / (M₀ : ℝ)) ^ ((p - 1) / p) *
    Real.sqrt (1 + Real.log ((M₀ : ℝ) / Real.log (2 / δ)))

/-- Definitional formula for `momG`. -/
theorem momG_def (d M₀ : ℕ) (p L Δbar₀ σ μ δ : ℝ) :
    momG d M₀ p L Δbar₀ σ μ δ =
      momCG p * estScale d L Δbar₀ σ μ *
        (Real.log (2 / δ) / (M₀ : ℝ)) ^ ((p - 1) / p) *
        Real.sqrt (1 + Real.log ((M₀ : ℝ) / Real.log (2 / δ))) := by rfl

/-- Nonnegativity of `momG` under `1 < p`, `0 ≤ L`, `0 ≤ σ`, `0 ≤ μ`, `0 < δ`, and `δ ≤ 1`. -/
theorem momG_nonneg {d M₀ : ℕ} {p L Δbar₀ σ μ δ : ℝ} (hp : 1 < p) (hL : 0 ≤ L) (hσ : 0 ≤ σ)
    (hμ : 0 ≤ μ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ momG d M₀ p L Δbar₀ σ μ δ := by
  rw [momG_def]
  have hlam0 : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  exact mul_nonneg (mul_nonneg (mul_nonneg (momCG_nonneg hp) (estScale_nonneg hL hσ hμ))
    (Real.rpow_nonneg (div_nonneg hlam0 (Nat.cast_nonneg M₀)) _)) (Real.sqrt_nonneg _)

/-- **Warm-start deviation bound (`lem:momentum-warm-start`):**
using `localized_deviation_le` at `T = 2` (`δ / 2 < 1` and `1 / √(log (2 / δ)) < 5 / 4` since
`0.64 < log 2`), `1 - δ / 2 ≤ P.real {ω | ‖g₀ ω - ∇ f_μ(x₀)‖ ≤ momG d M₀ p L Δbar₀ σ μ δ}`. -/
theorem momentum_warm_start_ge {d M₀ : ℕ} [NeZero d] {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P] {ℙ : Measure Ξ}
    [IsProbabilityMeasure ℙ] {L p σ μ τ₀ δ : ℝ} {F : MomVec d → Ξ → ℝ}
    (hF : IsSampleSmooth ℙ L F) (hbdd : BddBelow (Set.range (popObj ℙ F)))
    (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hM₀_ge : Real.log (2 / δ) ≤ (M₀ : ℝ)) (x₀ : MomVec d)
    (hτ₀ : τ₀ = 8 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ *
      ((M₀ : ℝ) / Real.log (2 / δ)) ^ (1 / p))
    (b₀ : Ω → Fin M₀ → MomSample d Ξ)
    (hb₀_meas : ∀ ℓ : Fin M₀, AEMeasurable (fun ω ↦ b₀ ω ℓ) P)
    (hb₀_indep : ProbabilityTheory.iIndepFun (fun ℓ ω ↦ b₀ ω ℓ) P)
    (hb₀_law : ∀ ℓ : Fin M₀, P.map (fun ω ↦ b₀ ω ℓ) = momLaw d ℙ) :
    let Δbar₀ := smoothedGap (popObj ℙ F) x₀ L μ
    1 - δ / 2 ≤ P.real {ω | ‖rscZoEstimator μ τ₀ F x₀ (b₀ ω) -
        gradient (Optimization.sphericalSmooth μ (popObj ℙ F)) x₀‖ ≤
      momG d M₀ p L Δbar₀ σ μ δ} := by
  intro Δbar₀
  let S := dirScale d L Δbar₀ σ μ
  let lam0 := Real.log (2 / δ)
  have hp1 : 1 < p := hN.one_lt_p
  have hp2 : p ≤ 2 := hN.p_le_two
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hS_pos : 0 < S := dirScale_pos d _ hN.sigma_pos hF.nonneg hμ.le
  have h2δ : (2 : ℝ) ≤ 2 / δ := (le_div_iff₀ hδ0).mpr (by nlinarith)
  have hlam0_ge_log2 : Real.log 2 ≤ lam0 := Real.log_le_log zero_lt_two h2δ
  have hlam0_gt : (0.64 : ℝ) < lam0 :=
    (lt_trans (by norm_num) Real.log_two_gt_d9).trans_le hlam0_ge_log2
  have hlam0_pos : 0 < lam0 := by linarith
  have hM0_pos_r : 0 < (M₀ : ℝ) := hlam0_pos.trans_le hM₀_ge
  have hM0 : 0 < M₀ := Nat.cast_pos.mp hM0_pos_r
  let u : ℝ := (M₀ : ℝ) / lam0
  have hu_ge : 1 ≤ u := (one_le_div hlam0_pos).mpr hM₀_ge
  have hu_pos : 0 < u := zero_lt_one.trans_le hu_ge
  have hu_rpow_ge : 1 ≤ u ^ (1 / p) := Real.one_le_rpow hu_ge (by positivity)
  have hτ₀_ge : 4 * S ≤ τ₀ := by
    rw [hτ₀]; change 4 * S ≤ 8 * S * u ^ (1 / p); nlinarith
  have hx₀ : popObj ℙ F x₀ - fStar (popObj ℙ F) ≤ 4 * Δbar₀ := by
    have h1 := initGap_le_smoothedGap hF.nonneg (popObj ℙ F) x₀ μ
    have h2 := smoothedGap_nonneg hbdd hF.nonneg x₀ μ
    rw [initGap_def] at h1
    change popObj ℙ F x₀ - fStar (popObj ℙ F) ≤ Δbar₀ at h1
    linarith
  have hδ2 : δ / ((2 : ℕ) : ℝ) < 1 := by norm_num; linarith
  have hloc := localized_deviation_le (T := 2) hF hbdd hN hμ hM0 hδ0 (by norm_num) hδ2
    hx₀ hτ₀_ge hb₀_meas hb₀_indep hb₀_law
  norm_num only at hloc ⊢
  refine hloc.trans (measureReal_mono fun ω hω ↦
    mem_ofPred_eq.mpr ((mem_ofPred_eq.mp hω).trans ?_))
  rw [momG_def, estScale_def]
  change (8 * (d : ℝ) / Real.sqrt M₀ * S ^ (p / 2) * τ₀ ^ (1 - p / 2) *
        Real.sqrt (1 + Real.log (τ₀ / S)) * (1 + Real.sqrt (2 * lam0)) +
      8 * (d : ℝ) * τ₀ / (3 * M₀) * lam0) +
    2 ^ (2 * p + 1) / (p - 1) * (d : ℝ) * S ^ p * τ₀ ^ (1 - p) ≤
    momCG p * ((d : ℝ) * S) * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p) *
      Real.sqrt (1 + Real.log u)
  have hd_nn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hlog_u_nn : 0 ≤ Real.log u := Real.log_nonneg hu_ge
  have hsqrt_log_ge : 1 ≤ Real.sqrt (1 + Real.log u) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + Real.log u) := Real.sqrt_le_sqrt (by linarith)
  have hbase_nn : 0 ≤ (d : ℝ) * S * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p) *
      Real.sqrt (1 + Real.log u) :=
    mul_nonneg (mul_nonneg (mul_nonneg hd_nn hS_pos.le)
      (Real.rpow_nonneg (div_nonneg hlam0_pos.le hM0_pos_r.le) _)) (Real.sqrt_nonneg _)
  have hu_inv : u⁻¹ = lam0 / (M₀ : ℝ) := by dsimp [u]; rw [inv_div]
  have hτ₀' : τ₀ = 8 * S * u ^ (1 / p) := hτ₀
  have hterm1 : 8 * (d : ℝ) / Real.sqrt M₀ * S ^ (p / 2) * τ₀ ^ (1 - p / 2) *
      Real.sqrt (1 + Real.log (τ₀ / S)) * (1 + Real.sqrt (2 * lam0)) ≤
      107 * ((d : ℝ) * S * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p) * Real.sqrt (1 + Real.log u)) := by
    have hτ_pow : τ₀ ^ (1 - p / 2) =
        8 ^ (1 - p / 2) * S ^ (1 - p / 2) * u ^ (1 / p - 1 / 2) := by
      rw [hτ₀', Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) hS_pos.le, ← Real.rpow_mul hu_pos.le]
      congr 2; field_simp [hp0.ne']
    have hS_pow : S ^ (p / 2) * S ^ (1 - p / 2) = S := by
      rw [← Real.rpow_add hS_pos, show p / 2 + (1 - p / 2) = 1 by ring, Real.rpow_one]
    have h8_pow : (8 : ℝ) * 8 ^ (1 - p / 2) = 8 ^ (2 - p / 2) := by
      calc (8 : ℝ) * 8 ^ (1 - p / 2) = 8 ^ (1 : ℝ) * 8 ^ (1 - p / 2) := by rw [Real.rpow_one]
        _ = 8 ^ (1 + (1 - p / 2)) := (Real.rpow_add (by norm_num : (0 : ℝ) < 8) _ _).symm
        _ = 8 ^ (2 - p / 2) := by ring_nf
    have hMlam_pow : (Real.sqrt M₀)⁻¹ * u ^ (1 / p - 1 / 2) * Real.sqrt lam0 =
        (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p) := by
      have hsqrt_u : (Real.sqrt M₀)⁻¹ * Real.sqrt lam0 = u ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hu_pos.le, ← Real.sqrt_eq_rpow,
          show u = (M₀ : ℝ) / lam0 from rfl, Real.sqrt_div (Nat.cast_nonneg M₀), inv_div,
          div_eq_inv_mul]
      calc (Real.sqrt M₀)⁻¹ * u ^ (1 / p - 1 / 2) * Real.sqrt lam0
          = ((Real.sqrt M₀)⁻¹ * Real.sqrt lam0) * u ^ (1 / p - 1 / 2) := by ring
        _ = u ^ (-(1 / 2 : ℝ)) * u ^ (1 / p - 1 / 2) := by rw [hsqrt_u]
        _ = u ^ (-((p - 1) / p)) := by
            rw [← Real.rpow_add hu_pos]; congr 1; field_simp [hp0.ne']; ring
        _ = (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p) := by
            rw [Real.rpow_neg hu_pos.le, ← Real.inv_rpow hu_pos.le, hu_inv]
    have hlam_factor : 1 + Real.sqrt (2 * lam0) ≤ (5 / 4 + Real.sqrt 2) * Real.sqrt lam0 := by
      have hsqrt_lam0 : (0.8 : ℝ) < Real.sqrt lam0 := by
        calc (0.8 : ℝ) = Real.sqrt (0.8 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ < Real.sqrt lam0 := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      rw [add_mul, Real.sqrt_mul zero_le_two]
      linarith
    have hlog_factor : Real.sqrt (1 + Real.log (τ₀ / S)) ≤
        Real.sqrt (1 + Real.log 8) * Real.sqrt (1 + Real.log u) := by
      rw [← Real.sqrt_mul (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8)])]
      refine Real.sqrt_le_sqrt ?_
      have hτS_eq : τ₀ / S = 8 * u ^ (1 / p) := by rw [hτ₀']; field_simp [hS_pos.ne']
      have hu_rpow_le : u ^ (1 / p) ≤ u :=
        (Real.rpow_le_rpow_of_exponent_le hu_ge ((div_le_one hp0).mpr hp1.le)).trans_eq
          (Real.rpow_one u)
      have hlog_le : Real.log (τ₀ / S) ≤ Real.log 8 + Real.log u := by
        rw [hτS_eq]
        exact (Real.log_le_log (by positivity) (by gcongr)).trans_eq
          (Real.log_mul (by norm_num) hu_pos.ne')
      have hlog8_nn : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
      nlinarith [mul_nonneg hlog8_nn hlog_u_nn]
    have hconst_le :
        8 ^ (2 - p / 2) * (5 / 4 + Real.sqrt 2) * Real.sqrt (1 + Real.log 8) ≤ 107 := by
      have h8_le : (8 : ℝ) ^ (2 - p / 2) ≤ 8 ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h8_val : (8 : ℝ) ^ (3 / 2 : ℝ) = 16 * Real.sqrt 2 := by
        calc (8 : ℝ) ^ (3 / 2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) + 1 / 2) := by norm_num
          _ = 8 ^ (1 : ℝ) * 8 ^ (1 / 2 : ℝ) := Real.rpow_add (by norm_num) _ _
          _ = 8 * Real.sqrt (2 ^ 2 * 2) := by rw [Real.rpow_one, ← Real.sqrt_eq_rpow]; norm_num
          _ = 8 * (2 * Real.sqrt 2) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
          _ = 16 * Real.sqrt 2 := by ring
      have hsqrt2_lt : Real.sqrt 2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hlog8_lt : 1 + Real.log 8 < 3.08 := by
        have h8eq : Real.log 8 = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith [Real.log_two_lt_d9]
      have h1log8_nn : 0 ≤ 1 + Real.log 8 := by
        linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8)]
      have hsqrt_log8_lt : Real.sqrt (1 + Real.log 8) < 1.76 := by
        calc Real.sqrt (1 + Real.log 8) < Real.sqrt 3.08 := Real.sqrt_lt_sqrt h1log8_nn hlog8_lt
          _ < 1.76 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hprod1 : 8 ^ (2 - p / 2) * (5 / 4 + Real.sqrt 2) ≤ 60.3 := by
        calc 8 ^ (2 - p / 2) * (5 / 4 + Real.sqrt 2)
            ≤ 16 * Real.sqrt 2 * (5 / 4 + Real.sqrt 2) := by
              rw [← h8_val]; exact mul_le_mul_of_nonneg_right h8_le (by positivity)
          _ = 20 * Real.sqrt 2 + 16 * (Real.sqrt 2) ^ 2 := by ring
          _ = 20 * Real.sqrt 2 + 32 := by rw [Real.sq_sqrt (by norm_num)]; ring
          _ ≤ 20 * 1.415 + 32 := by linarith
          _ = 60.3 := by norm_num
      calc 8 ^ (2 - p / 2) * (5 / 4 + Real.sqrt 2) * Real.sqrt (1 + Real.log 8)
          ≤ 60.3 * 1.76 := mul_le_mul hprod1 hsqrt_log8_lt.le (Real.sqrt_nonneg _) (by norm_num)
        _ ≤ 107 := by norm_num
    have hfront : 8 * (d : ℝ) / Real.sqrt M₀ * S ^ (p / 2) * τ₀ ^ (1 - p / 2) *
          ((5 / 4 + Real.sqrt 2) * Real.sqrt lam0) =
        8 ^ (2 - p / 2) * (5 / 4 + Real.sqrt 2) *
          ((d : ℝ) * S * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p)) := by
      calc 8 * (d : ℝ) / Real.sqrt M₀ * S ^ (p / 2) * τ₀ ^ (1 - p / 2) *
            ((5 / 4 + Real.sqrt 2) * Real.sqrt lam0)
          = (8 * 8 ^ (1 - p / 2)) * (5 / 4 + Real.sqrt 2) * (d : ℝ) *
              (S ^ (p / 2) * S ^ (1 - p / 2)) *
              ((Real.sqrt M₀)⁻¹ * u ^ (1 / p - 1 / 2) * Real.sqrt lam0) := by
            rw [hτ_pow, div_eq_mul_inv]; ring
        _ = 8 ^ (2 - p / 2) * (5 / 4 + Real.sqrt 2) *
              ((d : ℝ) * S * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p)) := by
            rw [h8_pow, hS_pow, hMlam_pow]; ring
    have hτ_nn : 0 ≤ τ₀ := ((mul_pos (by norm_num : (0 : ℝ) < 4) hS_pos).trans_le hτ₀_ge).le
    calc 8 * (d : ℝ) / Real.sqrt M₀ * S ^ (p / 2) * τ₀ ^ (1 - p / 2) *
          Real.sqrt (1 + Real.log (τ₀ / S)) * (1 + Real.sqrt (2 * lam0))
        ≤ 8 * (d : ℝ) / Real.sqrt M₀ * S ^ (p / 2) * τ₀ ^ (1 - p / 2) *
            (Real.sqrt (1 + Real.log 8) * Real.sqrt (1 + Real.log u)) *
            ((5 / 4 + Real.sqrt 2) * Real.sqrt lam0) := by gcongr
      _ = (8 ^ (2 - p / 2) * (5 / 4 + Real.sqrt 2) * Real.sqrt (1 + Real.log 8)) *
            ((d : ℝ) * S * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p) * Real.sqrt (1 + Real.log u)) := by
          have := congrArg (· * Real.sqrt (1 + Real.log 8) * Real.sqrt (1 + Real.log u)) hfront
          linarith
      _ ≤ 107 * ((d : ℝ) * S * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p) *
            Real.sqrt (1 + Real.log u)) := mul_le_mul_of_nonneg_right hconst_le hbase_nn
  have hterm2 : 8 * (d : ℝ) * τ₀ / (3 * M₀) * lam0 ≤
      22 * ((d : ℝ) * S * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p) * Real.sqrt (1 + Real.log u)) := by
    have hu_pow2 : u ^ (1 / p) * (lam0 / (M₀ : ℝ)) = (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p) := by
      rw [← hu_inv, Real.inv_rpow hu_pos.le, ← Real.rpow_neg hu_pos.le,
        ← Real.rpow_neg_one u, ← Real.rpow_add hu_pos]
      congr 1; field_simp [hp0.ne']; ring
    have heq2 : 8 * (d : ℝ) * τ₀ / (3 * M₀) * lam0 =
        (64 / 3) * ((d : ℝ) * S * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p)) := by
      calc 8 * (d : ℝ) * τ₀ / (3 * M₀) * lam0
          = (64 / 3) * ((d : ℝ) * S * (u ^ (1 / p) * (lam0 / (M₀ : ℝ)))) := by
            rw [hτ₀']; ring
        _ = (64 / 3) * ((d : ℝ) * S * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p)) := by rw [hu_pow2]
    rw [heq2]
    have hnn2 : 0 ≤ (d : ℝ) * S * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p) :=
      mul_nonneg (mul_nonneg hd_nn hS_pos.le)
        (Real.rpow_nonneg (div_nonneg hlam0_pos.le hM0_pos_r.le) _)
    calc (64 / 3 : ℝ) * ((d : ℝ) * S * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p))
        ≤ 22 * ((d : ℝ) * S * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p)) := by gcongr; norm_num
      _ ≤ 22 * ((d : ℝ) * S * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p) * Real.sqrt (1 + Real.log u)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hnn2 hsqrt_log_ge) (by norm_num)
  have hterm3 : 2 ^ (2 * p + 1) / (p - 1) * (d : ℝ) * S ^ p * τ₀ ^ (1 - p) ≤
      2 ^ (4 - p) / (p - 1) *
        ((d : ℝ) * S * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p) * Real.sqrt (1 + Real.log u)) := by
    have hτ_pow3 : τ₀ ^ (1 - p) =
        8 ^ (1 - p) * S ^ (1 - p) * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p) := by
      rw [hτ₀', Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) hS_pos.le, ← Real.rpow_mul hu_pos.le, ← hu_inv,
        Real.inv_rpow hu_pos.le, ← Real.rpow_neg hu_pos.le]
      congr 2; ring_nf
    have hS_pow3 : S ^ p * S ^ (1 - p) = S := by
      rw [← Real.rpow_add hS_pos, show p + (1 - p) = 1 by ring, Real.rpow_one]
    have h2_pow3 : (2 : ℝ) ^ (2 * p + 1) * 8 ^ (1 - p) = 2 ^ (4 - p) := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_add zero_lt_two]
      congr 1; ring
    have heq3 : 2 ^ (2 * p + 1) / (p - 1) * (d : ℝ) * S ^ p * τ₀ ^ (1 - p) =
        2 ^ (4 - p) / (p - 1) * ((d : ℝ) * S * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p)) := by
      calc 2 ^ (2 * p + 1) / (p - 1) * (d : ℝ) * S ^ p * τ₀ ^ (1 - p)
          = (2 ^ (2 * p + 1) * 8 ^ (1 - p)) / (p - 1) * (d : ℝ) * (S ^ p * S ^ (1 - p)) *
              (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p) := by rw [hτ_pow3]; ring
        _ = 2 ^ (4 - p) / (p - 1) * ((d : ℝ) * S * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p)) := by
            rw [h2_pow3, hS_pow3]; ring
    rw [heq3]
    have hnn3 : 0 ≤ 2 ^ (4 - p) / (p - 1) * ((d : ℝ) * S * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p)) :=
      mul_nonneg (div_nonneg (Real.rpow_nonneg zero_le_two _) (sub_pos.mpr hp1).le)
        (mul_nonneg (mul_nonneg hd_nn hS_pos.le)
          (Real.rpow_nonneg (div_nonneg hlam0_pos.le hM0_pos_r.le) _))
    calc 2 ^ (4 - p) / (p - 1) * ((d : ℝ) * S * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p))
        ≤ 2 ^ (4 - p) / (p - 1) * ((d : ℝ) * S * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p)) *
            Real.sqrt (1 + Real.log u) := le_mul_of_one_le_right hnn3 hsqrt_log_ge
      _ = 2 ^ (4 - p) / (p - 1) * ((d : ℝ) * S * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p) *
            Real.sqrt (1 + Real.log u)) := by ring
  calc (8 * (d : ℝ) / Real.sqrt M₀ * S ^ (p / 2) * τ₀ ^ (1 - p / 2) *
          Real.sqrt (1 + Real.log (τ₀ / S)) * (1 + Real.sqrt (2 * lam0)) +
        8 * (d : ℝ) * τ₀ / (3 * M₀) * lam0) +
      2 ^ (2 * p + 1) / (p - 1) * (d : ℝ) * S ^ p * τ₀ ^ (1 - p)
      ≤ (107 + 22 + 2 ^ (4 - p) / (p - 1)) *
          ((d : ℝ) * S * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p) * Real.sqrt (1 + Real.log u)) := by
        linarith
    _ ≤ momCG p * ((d : ℝ) * S) * (lam0 / (M₀ : ℝ)) ^ ((p - 1) / p) *
          Real.sqrt (1 + Real.log u) := by
        rw [momCG_def]
        have hcle : 107 + 22 + 2 ^ (4 - p) / (p - 1) ≤ 130 + 2 ^ (4 - p) / (p - 1) := by
          linarith
        exact (mul_le_mul_of_nonneg_right hcle hbase_nn).trans_eq (by ring)

/-- **Pointwise initialization inclusion (`lem:momentum-initialization`, part 1):**
assuming `α ≤ 1 / (4 * L)` and `(Init)`, the warm-start event `ℰ₀` is contained in
`ℐ := {ω | Φ₁ ω - f_* ≤ 2 * Δbar₀}`. -/
theorem momentum_init_subset {d M₀ M T : ℕ} [NeZero d] {Ω Ξ : Type*} [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L p σ μ α β τ₀ τ δ : ℝ}
    {F : MomVec d → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F)
    (hbdd : BddBelow (Set.range (popObj ℙ F))) (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ)
    (hL : 0 < L) (hT : 4 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 ≤ β) (hβ2 : β < 1)
    (hα0 : 0 ≤ α) (hα : α ≤ 1 / (4 * L))
    (hM_ge : (1 - β) * Real.log (2 * (T : ℝ) / δ) ≤ (M : ℝ)) (x₀ : MomVec d)
    (hτ : τ = 8 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ *
      ((M : ℝ) / ((1 - β) * Real.log (2 * (T : ℝ) / δ))) ^ (1 / p))
    (b₀ : Ω → Fin M₀ → MomSample d Ξ) (b : ℕ → Ω → Fin M → MomSample d Ξ)
    (hinit :
      let Δ₀ := initGap (popObj ℙ F) x₀
      let Δbar₀ := smoothedGap (popObj ℙ F) x₀ L μ
      let G := momG d M₀ p L Δbar₀ σ μ δ
      let B := momB d M p L Δbar₀ σ μ β δ T
      5 * α / 4 * G ^ 2 + 2 * α / (1 - β) *
        (β * ((1 + L * α) * G + L * α * (Real.sqrt (2 * L * Δ₀) + L * μ)) +
          (1 - β) * B) ^ 2 ≤ Δbar₀) :
    let Δbar₀ := smoothedGap (popObj ℙ F) x₀ L μ
    let G := momG d M₀ p L Δbar₀ σ μ δ
    let fμ := Optimization.sphericalSmooth μ (popObj ℙ F)
    {ω | ‖rscZoEstimator μ τ₀ F x₀ (b₀ ω) - gradient fμ x₀‖ ≤ G} ⊆
      {ω | momLyapunov α β fμ
          (momentumRscZoIter α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω))
          (momDrift β (momentumRscZoBuf α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω))
            (fun s ↦ gradient fμ
              (momentumRscZoIter α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) s))
            (momNoiseErr ℙ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω))) 1 -
          fStar (popObj ℙ F) ≤ 2 * Δbar₀} := by
  intro Δbar₀ G fμ ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  let x := momentumRscZoIter α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω)
  let m := momentumRscZoBuf α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω)
  let gf := fun s ↦ gradient fμ (x s)
  let a := momNoiseErr ℙ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω)
  let bias := momBiasErr ℙ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω)
  let u := momDrift β m gf a
  have hb1 : popObj ℙ F (x 1) - fStar (popObj ℙ F) ≤ 4 * Δbar₀ →
      ‖bias 1‖ ≤ momB d M p L Δbar₀ σ μ β δ T := by
    intro hx1
    have hloc1 : ∀ s ≤ 1,
        popObj ℙ F (momentumRscZoIter α β μ τ₀
          (8 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ *
            ((M : ℝ) / ((1 - β) * Real.log (2 * (T : ℝ) / δ))) ^ (1 / p))
          F x₀ (b₀ ω) (fun r ↦ b r ω) s) - fStar (popObj ℙ F) ≤
          4 * smoothedGap (popObj ℙ F) x₀ L μ := by
      rw [← hτ]
      intro s hs
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
      · have h0 := initGap_le_smoothedGap hF.nonneg (popObj ℙ F) x₀ μ
        have hΔnn : 0 ≤ Δbar₀ := smoothedGap_nonneg hbdd hF.nonneg x₀ μ
        change popObj ℙ F (x 0) - fStar (popObj ℙ F) ≤ 4 * Δbar₀
        rw [show x 0 = x₀ from momentumRscZoIter_zero _ _ _ _ _ _ _ _ _]
        rw [initGap_def] at h0; linarith
      · exact hx1
    have hbias := (momentum_onestep_bias_le hF hbdd hN hμ hT hδ0 hδ1 hβ0 hβ2 hM_ge x₀ (b₀ ω)
      (fun r ↦ b r ω) 1 hloc1).1
    rwa [← hτ] at hbias
  have hpt := momentum_init_pointwise
    (x₁ := x 1)
    (g₀ := momentumRscZoGrad α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) 0)
    (g₁ := momentumRscZoGrad α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) 1)
    (m₁ := m 1) (a₁ := a 1) (b₁ := bias 1) (u₁ := u 1)
    hF.isGradSmooth_popObj
    (hF.isGradSmooth_popObj.sphericalSmooth μ)
    (fStar_le hbdd) (abs_sphericalSmooth_popObj_sub_le hF hμ.le)
    (norm_gradient_sphericalSmooth_popObj_sub_le hF hμ.le x₀)
    (initGap_def (popObj ℙ F) x₀) (smoothedGap_def (popObj ℙ F) x₀ L μ) hL hα0 hα hβ0 hβ2
    ((momentumRscZoIter_succ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) 0).trans (by
      rw [momentumRscZoIter_zero, momentumRscZoBuf_zero, momentumRscZoGrad_zero]))
    ((momentumRscZoBuf_succ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) 0).trans (by
      rw [momentumRscZoBuf_zero, momentumRscZoGrad_zero]))
    (momNoiseErr_add_momBiasErr ℙ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) 1)
    (by dsimp only [u, gf, fμ]; rw [momDrift_def, zhat_one])
    (by simpa only [momentumRscZoGrad_zero] using hω) hb1 hinit
  rw [momLyapunov_def]
  exact hpt.2.2

/-- **High-probability initialization bound (`lem:momentum-initialization`, part 2):**
under the hypotheses of `momentum_init_subset` and warm start `M₀ ≥ log (2 / δ)`,
`1 - δ / 2 ≤ P.real ℐ`. -/
theorem momentum_initialization_ge {d M₀ M T : ℕ} [NeZero d] {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L p σ μ α β τ₀ τ δ : ℝ}
    {F : MomVec d → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F)
    (hbdd : BddBelow (Set.range (popObj ℙ F))) (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ)
    (hL : 0 < L) (hT : 4 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 ≤ β) (hβ2 : β < 1)
    (hα0 : 0 ≤ α) (hα : α ≤ 1 / (4 * L))
    (hM₀_ge : Real.log (2 / δ) ≤ (M₀ : ℝ))
    (hM_ge : (1 - β) * Real.log (2 * (T : ℝ) / δ) ≤ (M : ℝ)) (x₀ : MomVec d)
    (hτ₀ : τ₀ = 8 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ *
      ((M₀ : ℝ) / Real.log (2 / δ)) ^ (1 / p))
    (hτ : τ = 8 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ *
      ((M : ℝ) / ((1 - β) * Real.log (2 * (T : ℝ) / δ))) ^ (1 / p))
    (b₀ : Ω → Fin M₀ → MomSample d Ξ) (b : ℕ → Ω → Fin M → MomSample d Ξ)
    (hb₀_meas : ∀ ℓ : Fin M₀, AEMeasurable (fun ω ↦ b₀ ω ℓ) P)
    (hb₀_indep : ProbabilityTheory.iIndepFun (fun ℓ ω ↦ b₀ ω ℓ) P)
    (hb₀_law : ∀ ℓ : Fin M₀, P.map (fun ω ↦ b₀ ω ℓ) = momLaw d ℙ)
    (hinit :
      let Δ₀ := initGap (popObj ℙ F) x₀
      let Δbar₀ := smoothedGap (popObj ℙ F) x₀ L μ
      let G := momG d M₀ p L Δbar₀ σ μ δ
      let B := momB d M p L Δbar₀ σ μ β δ T
      5 * α / 4 * G ^ 2 + 2 * α / (1 - β) *
        (β * ((1 + L * α) * G + L * α * (Real.sqrt (2 * L * Δ₀) + L * μ)) +
          (1 - β) * B) ^ 2 ≤ Δbar₀) :
    let Δbar₀ := smoothedGap (popObj ℙ F) x₀ L μ
    let fμ := Optimization.sphericalSmooth μ (popObj ℙ F)
    1 - δ / 2 ≤ P.real {ω | momLyapunov α β fμ
          (momentumRscZoIter α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω))
          (momDrift β (momentumRscZoBuf α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω))
            (fun s ↦ gradient fμ
              (momentumRscZoIter α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) s))
            (momNoiseErr ℙ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω))) 1 -
          fStar (popObj ℙ F) ≤ 2 * Δbar₀} := by
  exact (momentum_warm_start_ge hF hbdd hN hμ hδ0 hδ1 hM₀_ge x₀ hτ₀ b₀ hb₀_meas hb₀_indep
    hb₀_law).trans (measureReal_mono (momentum_init_subset hF hbdd hN hμ hL hT hδ0 hδ1 hβ0 hβ2
    hα0 hα hM_ge x₀ hτ b₀ b hinit))

end WarmStartAndInit

/-! ### 3. Localized High-Probability Convergence -/

section LocalizedConvergence

/-- **Localized high-probability convergence (`thm:momentum-localized-convergence`):**
under the hypotheses of `lem:momentum-initialization`, `thm:momentum-lyapunov-step`, and the
localization condition `(T - 1) * α * (U² + 4 B²) ≤ Δbar₀`, with probability at least `1 - δ`,
all iterates `1 ≤ t ≤ T - 1` stay in `{x | f(x) - f_* ≤ 4 Δbar₀}` and
`(1 / (T - 2)) * ∑ t ∈ [1, T - 2], ‖∇ f(x_t)‖² ≤ 8 Δbar₀ / (α (T - 2)) + 4 U² + 16 B² + 2 L² μ²`.
-/
theorem momentum_localized_convergence_ge {d M₀ M T : ℕ} [NeZero d] {Ω Ξ : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L p σ μ α β τ₀ τ δ : ℝ}
    {F : MomVec d → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F)
    (hbdd : BddBelow (Set.range (popObj ℙ F))) (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ)
    (hL : 0 < L) (hT : 4 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ1 : 1 / 2 ≤ β) (hβ2 : β < 1)
    (hα0 : 0 < α) (hα14 : α ≤ 1 / (4 * L))
    (hα_quad : α ≤ (1 - β) / (4 * Real.sqrt 3 * β * L))
    (hM₀_ge : Real.log (2 / δ) ≤ (M₀ : ℝ))
    (hM_ge : (1 - β) * Real.log (2 * (T : ℝ) / δ) ≤ (M : ℝ)) (x₀ : MomVec d)
    (hτ₀ : τ₀ = 8 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ *
      ((M₀ : ℝ) / Real.log (2 / δ)) ^ (1 / p))
    (hτ : τ = 8 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ *
      ((M : ℝ) / ((1 - β) * Real.log (2 * (T : ℝ) / δ))) ^ (1 / p))
    (b₀ : Ω → Fin M₀ → MomSample d Ξ) (b : ℕ → Ω → Fin M → MomSample d Ξ)
    (hb₀ : ∀ ℓ, Measurable (fun ω ↦ b₀ ω ℓ)) (hb : ∀ s ℓ, Measurable (fun ω ↦ b s ω ℓ))
    (hindep : ProbabilityTheory.iIndepFun (momSampleCoord b₀ b) P)
    (hlaw₀ : ∀ ℓ, P.map (fun ω ↦ b₀ ω ℓ) = momLaw d ℙ)
    (hlaw : ∀ s ℓ, P.map (fun ω ↦ b s ω ℓ) = momLaw d ℙ)
    (hinit :
      let Δ₀ := initGap (popObj ℙ F) x₀
      let Δbar₀ := smoothedGap (popObj ℙ F) x₀ L μ
      let G := momG d M₀ p L Δbar₀ σ μ δ
      let B := momB d M p L Δbar₀ σ μ β δ T
      5 * α / 4 * G ^ 2 + 2 * α / (1 - β) *
        (β * ((1 + L * α) * G + L * α * (Real.sqrt (2 * L * Δ₀) + L * μ)) +
          (1 - β) * B) ^ 2 ≤ Δbar₀)
    (hloc_cond :
      let Δbar₀ := smoothedGap (popObj ℙ F) x₀ L μ
      let U := momU d M p L Δbar₀ σ μ β δ T
      let B := momB d M p L Δbar₀ σ μ β δ T
      (T - 1 : ℝ) * α * (U ^ 2 + 4 * B ^ 2) ≤ Δbar₀) :
    let Δbar₀ := smoothedGap (popObj ℙ F) x₀ L μ
    let U := momU d M p L Δbar₀ σ μ β δ T
    let B := momB d M p L Δbar₀ σ μ β δ T
    let iter := fun ω ↦ momentumRscZoIter α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω)
    1 - δ ≤ P.real {ω |
      (∀ t ∈ Finset.Icc 1 (T - 1), popObj ℙ F (iter ω t) - fStar (popObj ℙ F) ≤ 4 * Δbar₀) ∧
      (1 / (T - 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 (T - 2), ‖gradient (popObj ℙ F) (iter ω t)‖ ^ 2 ≤
        8 * Δbar₀ / (α * (T - 2 : ℝ)) + 4 * U ^ 2 + 16 * B ^ 2 + 2 * L ^ 2 * μ ^ 2} := by
  intro Δbar₀ U B iter
  have hβ0 : 0 ≤ β := by linarith
  have h1β : 0 < 1 - β := sub_pos.mpr hβ2
  have hlam_pos : 0 < Real.log (2 * (T : ℝ) / δ) :=
    Real.log_pos (by
      have hT4 : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      exact (lt_div_iff₀ hδ0).mpr (by nlinarith))
  have hM : 0 < M := Nat.cast_pos.mp ((mul_pos h1β hlam_pos).trans_le hM_ge)
  have hα12 : α ≤ 1 / (2 * L) :=
    hα14.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
  let f := popObj ℙ F
  let fμ := Optimization.sphericalSmooth μ f
  let ℰ₀ : Set Ω := {ω | ‖rscZoEstimator μ τ₀ F x₀ (b₀ ω) - gradient fμ x₀‖ ≤
    momG d M₀ p L Δbar₀ σ μ δ}
  let ℰ : Set Ω := {ω | ∀ t ∈ Finset.Icc 1 (T - 1),
    ‖momStoppedFluct ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω‖ ≤ U}
  have hℰ₀_meas : MeasurableSet ℰ₀ := by
    have hg₀_m : Measurable (fun ω ↦ rscZoEstimator μ τ₀ F x₀ (b₀ ω)) :=
      (hF.stronglyMeasurable_rscZoEstimator μ τ₀).measurable.comp
        (measurable_const.prodMk (measurable_pi_iff.mpr hb₀))
    exact ((hg₀_m.sub measurable_const).norm) measurableSet_Iic
  have hℰ₀_ge : 1 - δ / 2 ≤ P.real ℰ₀ := by
    have hb₀_ind : ProbabilityTheory.iIndepFun (fun ℓ ω ↦ b₀ ω ℓ) P := by
      have heq : (fun ℓ ω ↦ b₀ ω ℓ) = fun ℓ ↦ momSampleCoord b₀ b (Sum.inl ℓ) :=
        funext fun ℓ ↦ funext fun ω ↦ (momSampleCoord_inl b₀ b ℓ ω).symm
      rw [heq]
      exact hindep.precomp Sum.inl_injective
    exact momentum_warm_start_ge hF hbdd hN hμ hδ0 hδ1 hM₀_ge x₀ hτ₀ b₀
      (fun ℓ ↦ (hb₀ ℓ).aemeasurable) hb₀_ind hlaw₀
  have hℰ_ge : 1 - δ / 2 ≤ P.real ℰ := by
    have hfl :
        1 - δ / 2 ≤ P.real {ω | ∀ t ∈ Finset.Icc 1 (T - 1),
          ‖momStoppedFluct ℙ α β μ τ₀
            (8 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ *
              ((M : ℝ) / ((1 - β) * Real.log (2 * (T : ℝ) / δ))) ^ (1 / p))
            Δbar₀ F x₀ b₀ b t ω‖ ≤ U} :=
      momentum_stopped_fluctuation_all_ge (α := α) (τ₀ := τ₀) hF hbdd hN hμ hM hT hδ0
        hδ1 hβ0 hβ2 hM_ge x₀ b₀ b hb₀ hb hindep hlaw
    rwa [← hτ] at hfl
  have hinter_ge : 1 - δ ≤ P.real (ℰ₀ ∩ ℰ) := by
    have hsplit := measureReal_inter_add_sdiff (μ := P) (s := ℰ) hℰ₀_meas
    have hdiff : P.real (ℰ \ ℰ₀) ≤ 1 - P.real ℰ₀ :=
      (measureReal_mono (show ℰ \ ℰ₀ ⊆ ℰ₀ᶜ from fun _ h ↦ h.2)
        (measure_ne_top P _)).trans_eq (probReal_compl_eq_one_sub hℰ₀_meas)
    rw [Set.inter_comm]
    linarith
  refine hinter_ge.trans (measureReal_mono fun ω hω ↦ ?_)
  obtain ⟨hω0, hωE⟩ := hω
  have hinit_ω := momentum_init_subset hF hbdd hN hμ hL hT hδ0 hδ1 hβ0 hβ2 hα0.le hα14 hM_ge
    x₀ hτ b₀ b hinit hω0
  simp only [mem_ofPred_eq] at hinit_ω hωE ⊢
  let x := momentumRscZoIter α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω)
  let m := momentumRscZoBuf α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω)
  let gf := fun s ↦ gradient fμ (x s)
  let a := momNoiseErr ℙ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω)
  let u := momDrift β m gf a
  have hlow_fμ : ∀ y, fStar f ≤ fμ y := fStar_le_sphericalSmooth hF.isGradSmooth_popObj hbdd μ
  have hΔ₀ : f (x 0) - fStar f ≤ Δbar₀ := by
    have h0 := initGap_le_smoothedGap hF.nonneg f x₀ μ
    change popObj ℙ F (x 0) - fStar (popObj ℙ F) ≤ Δbar₀
    rw [show x 0 = x₀ from momentumRscZoIter_zero _ _ _ _ _ _ _ _ _]
    rw [initGap_def] at h0; exact h0
  have hμΔ : L * μ ^ 2 / 2 ≤ Δbar₀ := half_mul_sq_le_smoothedGap hbdd x₀ L μ
  have hbias_grad : ∀ y, ‖gradient f y - gradient fμ y‖ ≤ L * μ := fun y ↦ by
    rw [norm_sub_rev]; exact norm_gradient_sphericalSmooth_popObj_sub_le hF hμ.le y
  have hdesc : ∀ t ∈ Finset.Icc 1 (T - 2), (∀ s ≤ t, f (x s) - fStar f ≤ 4 * Δbar₀) →
      fμ (x (t + 1)) ≤ fμ (x t) - α / 2 * ‖gradient fμ (x t)‖ ^ 2 - α / 4 * ‖m t‖ ^ 2 +
        α * ‖u t‖ ^ 2 + α * U ^ 2 := fun t ht hloc_t ↦ by
    have ht_mem : t ∈ Finset.Icc 1 (T - 1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2.trans (by omega)⟩
    exact momentum_descent_localized_le hF hL hα0.le hα12 x₀ b₀ b
      ((momLocPred_def ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω).mpr hloc_t) (hωE t ht_mem)
  have hlyap : ∀ t ∈ Finset.Icc 1 (T - 2), (∀ s ≤ t + 1, f (x s) - fStar f ≤ 4 * Δbar₀) →
      momLyapunov α β fμ x u (t + 1) ≤ momLyapunov α β fμ x u t -
        α / 2 * ‖gradient fμ (x t)‖ ^ 2 - α / 8 * ‖m t‖ ^ 2 + α * (U ^ 2 + 4 * B ^ 2) :=
    fun t ht hloc_t1 ↦ by
      have ht_mem : t ∈ Finset.Icc 1 (T - 1) :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2.trans (by omega)⟩
      exact momentum_lyapunov_step_le hF hbdd hN hμ hL hT hδ0 hδ1 hβ1 hβ2 hα0.le hα12 hα_quad
        hM_ge x₀ hτ b₀ b ((momLocPred_def ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b (t + 1) ω).mpr hloc_t1)
        (hωE t ht_mem)
  exact momentum_localized_pointwise hT hα0 hβ1 hβ2 hlow_fμ
    (abs_sphericalSmooth_popObj_sub_le hF hμ.le) hbias_grad hΔ₀ hμΔ hinit_ω hloc_cond
    hdesc hlyap

end LocalizedConvergence

/-! ### 4. Explicit Complexity Consequence, Canonical Theorem, and Unit-Batch Regime -/

section ComplexityAndMain

private lemma logInvThreshold_ge_sixteen {r K : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    16 ≤ logInvThreshold r K := by
  rw [logInvThreshold_def]
  set A := max 4 (K ^ 2 * (1 + 1 / r))
  have hA4 : 4 ≤ A := le_max_left _ _
  have he4 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog4 : 1 < Real.log 4 := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 4 := Real.log_lt_log (Real.exp_pos 1) he4
  have hlogA : 1 ≤ Real.log A := hlog4.le.trans (Real.log_le_log (by norm_num) hA4)
  have hbase : 16 ≤ 4 * A * Real.log A := by nlinarith
  have hinvr : 1 ≤ 1 / r := (one_le_div hr0).mpr hr1
  calc (16 : ℝ) = (16 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 16).symm
    _ ≤ (4 * A * Real.log A) ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hbase zero_le_one
    _ ≤ (4 * A * Real.log A) ^ (1 / r) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hinvr

private lemma logInvThreshold_mono_right {r K K' : ℝ} (hr0 : 0 < r) (hK0 : 0 ≤ K)
    (hKK' : K ≤ K') : logInvThreshold r K ≤ logInvThreshold r K' := by
  rw [logInvThreshold_def, logInvThreshold_def]
  have hinvr : 0 < 1 / r := one_div_pos.mpr hr0
  have hA4 : 4 ≤ max 4 (K ^ 2 * (1 + 1 / r)) := le_max_left _ _
  have hlog_nn : 0 ≤ Real.log (max 4 (K ^ 2 * (1 + 1 / r))) := Real.log_nonneg (by linarith)
  have hsq : K ^ 2 ≤ K' ^ 2 := pow_le_pow_left₀ hK0 hKK' 2
  have hA_le : max 4 (K ^ 2 * (1 + 1 / r)) ≤ max 4 (K' ^ 2 * (1 + 1 / r)) :=
    max_le_max_left 4 (mul_le_mul_of_nonneg_right hsq (by positivity))
  have hlog_le := Real.log_le_log (by linarith) hA_le
  exact Real.rpow_le_rpow (by positivity)
    (mul_le_mul (mul_le_mul_of_nonneg_left hA_le (by norm_num)) hlog_le hlog_nn (by positivity))
    hinvr.le

/-- **Explicit parameter and complexity theorem (`cor:momentum-complexity`, `thm:momentum-main`,
`rem:momentum-complexity`):** choosing `α = (1 - β) / (16 √3 L)`,
`T = ⌈512 √3 L Δbar₀ / ((1 - β) ε²)⌉ + 2`, `M₀ = ⌈λ₀ logInvThreshold (2(p-1)/p) K₀⌉`, and
`M = ⌈(1 - β) λ logInvThreshold (2(p-1)/p) K₁⌉` guarantees with probability at least `1 - δ` both
`4 Δbar₀`-localization and `(1 / (T - 2)) ∑ t ∈ [1, T - 2], ‖∇ f(x_t)‖² ≤ ε²`, together with the
explicit `Q_MOM = 2 M₀ + 2 M (T - 1)` complexity bounds. -/
theorem momentum_complexity_convergence {d M₀ M T : ℕ} [NeZero d] {Ω Ξ : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L p σ μ ε δ β α τ₀ τ : ℝ}
    {F : MomVec d → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F)
    (hbdd : BddBelow (Set.range (popObj ℙ F))) (hN : HasWeakLpGradNoise ℙ F p σ)
    (hL : 0 < L) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hβ1 : 1 / 2 ≤ β) (hβ2 : β < 1) (hμ0 : 0 < μ) (hμ_le : μ ≤ ε / (4 * L * d))
    (x₀ : MomVec d)
    (hεΔ : ε ^ 2 ≤ 32 * L * smoothedGap (popObj ℙ F) x₀ L μ)
    (hα : α = (1 - β) / (16 * Real.sqrt 3 * L))
    (hT : T = Nat.ceil (512 * Real.sqrt 3 * L * smoothedGap (popObj ℙ F) x₀ L μ /
      ((1 - β) * ε ^ 2)) + 2)
    (hM₀ : M₀ = Nat.ceil (Real.log (2 / δ) *
      logInvThreshold (2 * (p - 1) / p)
        (max 1 (32 * momCG p * estScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ / ε))))
    (hM : M = Nat.ceil ((1 - β) * Real.log (2 * (T : ℝ) / δ) *
      logInvThreshold (2 * (p - 1) / p)
        (max 1 (32 * max 112 (2 ^ (4 - p) / (p - 1)) *
          estScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ / ε))))
    (hτ₀ : τ₀ = 8 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ *
      ((M₀ : ℝ) / Real.log (2 / δ)) ^ (1 / p))
    (hτ : τ = 8 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ *
      ((M : ℝ) / ((1 - β) * Real.log (2 * (T : ℝ) / δ))) ^ (1 / p))
    (b₀ : Ω → Fin M₀ → MomSample d Ξ) (b : ℕ → Ω → Fin M → MomSample d Ξ)
    (hb₀ : ∀ ℓ, Measurable (fun ω ↦ b₀ ω ℓ)) (hb : ∀ s ℓ, Measurable (fun ω ↦ b s ω ℓ))
    (hindep : ProbabilityTheory.iIndepFun (momSampleCoord b₀ b) P)
    (hlaw₀ : ∀ ℓ, P.map (fun ω ↦ b₀ ω ℓ) = momLaw d ℙ)
    (hlaw : ∀ s ℓ, P.map (fun ω ↦ b s ω ℓ) = momLaw d ℙ) :
    let Δ₀ := initGap (popObj ℙ F) x₀
    let Δbar₀ := smoothedGap (popObj ℙ F) x₀ L μ
    let Rμ := estScale d L Δbar₀ σ μ
    let lam0 := Real.log (2 / δ)
    let lam := Real.log (2 * (T : ℝ) / δ)
    let r := 2 * (p - 1) / p
    let K₀ := max 1 (32 * momCG p * Rμ / ε)
    let K₁ := max 1 (32 * max 112 (2 ^ (4 - p) / (p - 1)) * Rμ / ε)
    let X₀ := logInvThreshold r K₀
    let X₁ := logInvThreshold r K₁
    let iter := fun ω ↦ momentumRscZoIter α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω)
    (1 - δ ≤ P.real {ω |
      (∀ t ∈ Finset.Icc 1 (T - 1), popObj ℙ F (iter ω t) - fStar (popObj ℙ F) ≤ 4 * Δbar₀) ∧
      (1 / (T - 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 (T - 2), ‖gradient (popObj ℙ F) (iter ω t)‖ ^ 2 ≤
        ε ^ 2}) ∧
    ((2 * M₀ + 2 * M * (T - 1) : ℝ) ≤ 2 * lam0 * X₀ + 2 +
      2048 * Real.sqrt 3 * lam * (L * Δbar₀ / ε ^ 2) * X₁ +
      2048 * Real.sqrt 3 * L * Δbar₀ / ((1 - β) * ε ^ 2)) ∧
    (1 ≤ (1 - β) * lam * X₁ → (2 * M₀ + 2 * M * (T - 1) : ℝ) ≤
      2 * lam0 * X₀ + 2 + 4096 * Real.sqrt 3 * lam * (L * Δbar₀ / ε ^ 2) * X₁) ∧
    (X₀ ≤ K₀ ^ (p / (p - 1)) * (4 * (5 + 1 / r) * Real.log (K₀ ^ 2 * (5 + 1 / r))) ^ (1 / r)) ∧
    (X₁ ≤ K₁ ^ (p / (p - 1)) * (4 * (5 + 1 / r) * Real.log (K₁ ^ 2 * (5 + 1 / r))) ^ (1 / r)) ∧
    (Rμ ≤ Real.sqrt d * (Real.sqrt (L * Δ₀) + σ) + ε / 2) ∧
    (Δbar₀ ≤ Δ₀ + ε ^ 2 / (32 * L * (d : ℝ) ^ 2)) := by
  intro Δ₀ Δbar₀ Rμ lam0 lam r K₀ K₁ X₀ X₁ iter
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hp1 : 1 < p := hN.one_lt_p
  have hp2 : p ≤ 2 := hN.p_le_two
  have h1β : 0 < 1 - β := sub_pos.mpr hβ2
  have hβ0 : 0 ≤ β := by linarith
  have hΔ₀ : 0 ≤ Δ₀ := initGap_nonneg hbdd x₀
  have hRμ_nn : 0 ≤ Rμ := estScale_nonneg hL.le hN.sigma_pos.le hμ0.le
  have hlam0_pos : 0 < lam0 :=
    (lt_trans (by norm_num) Real.log_two_gt_d9).trans_le
      (Real.log_le_log zero_lt_two ((le_div_iff₀ hδ0).mpr (by nlinarith)))
  have hT_ge2 : 2 ≤ T := by rw [hT]; omega
  have hlam_pos : 0 < lam := by
    have h2T : (4 : ℝ) ≤ 2 * (T : ℝ) / δ := by
      have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge2
      exact (le_div_iff₀ hδ0).mpr (by nlinarith)
    exact (Real.log_pos (by norm_num)).trans_le (Real.log_le_log (by norm_num) h2T)
  have hM₀_bnds := ceil_batch_rpow_bounds hp1 (momCG_nonneg hp1) hRμ_nn hε0 hlam0_pos
  have hM₀_ge : lam0 ≤ (M₀ : ℝ) := by rw [hM₀]; exact hM₀_bnds.1
  have hM₀_ub : (M₀ : ℝ) ≤ lam0 * X₀ + 1 := by rw [hM₀]; exact hM₀_bnds.2.2.1
  have hG_le : momG d M₀ p L Δbar₀ σ μ δ ≤ (1 / 32) * ε := by
    rw [momG_def]; dsimp only [Δbar₀, lam0] at hM₀_bnds ⊢; rw [hM₀]; exact hM₀_bnds.2.2.2.2
  let C₁ : ℝ := max 112 (2 ^ (4 - p) / (p - 1))
  have hC₁_nn : 0 ≤ C₁ := le_trans (by norm_num) (le_max_left _ _)
  have hM_bnds := ceil_batch_rpow_bounds hp1 hC₁_nn hRμ_nn hε0 (mul_pos h1β hlam_pos)
  have hM_ge : (1 - β) * lam ≤ (M : ℝ) := by rw [hM]; exact hM_bnds.1
  have hM_ub : (M : ℝ) ≤ (1 - β) * lam * X₁ + 1 := by rw [hM]; exact hM_bnds.2.2.1
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := (mul_pos h1β hlam_pos).trans_le hM_ge
  have hU_le : momU d M p L Δbar₀ σ μ β δ T ≤ (1 / 32) * ε := by
    rw [momU_def]; change 112 * Rμ * (((1 - β) * lam) / (M : ℝ)) ^ ((p - 1) / p) *
      Real.sqrt (1 + Real.log ((M : ℝ) / ((1 - β) * lam))) ≤ (1 / 32) * ε
    have hfac_nn : 0 ≤ Rμ * (((1 - β) * lam) / (M : ℝ)) ^ ((p - 1) / p) *
        Real.sqrt (1 + Real.log ((M : ℝ) / ((1 - β) * lam))) :=
      mul_nonneg (mul_nonneg hRμ_nn (Real.rpow_nonneg
        (div_nonneg (mul_nonneg h1β.le hlam_pos.le) hM_pos_r.le) _)) (Real.sqrt_nonneg _)
    have h112 : 112 ≤ C₁ := le_max_left _ _
    have hle := mul_le_mul_of_nonneg_right h112 hfac_nn
    have hmain := hM_bnds.2.2.2.2; rw [← hM] at hmain; linarith
  have hB_le : momB d M p L Δbar₀ σ μ β δ T ≤ (1 / 32) * ε := by
    rw [momB_def]; change 2 ^ (4 - p) / (p - 1) * Rμ *
      (((1 - β) * lam) / (M : ℝ)) ^ ((p - 1) / p) ≤ (1 / 32) * ε
    have hfac_nn : 0 ≤ Rμ * (((1 - β) * lam) / (M : ℝ)) ^ ((p - 1) / p) :=
      mul_nonneg hRμ_nn (Real.rpow_nonneg
        (div_nonneg (mul_nonneg h1β.le hlam_pos.le) hM_pos_r.le) _)
    have hcb : 2 ^ (4 - p) / (p - 1) ≤ C₁ := le_max_right _ _
    have hle := mul_le_mul_of_nonneg_right hcb hfac_nn
    have hmain := hM_bnds.2.2.2.1; rw [← hM] at hmain; linarith
  have hG0 := momG_nonneg (d := d) (M₀ := M₀) (Δbar₀ := Δbar₀)
    hp1 hL.le hN.sigma_pos.le hμ0.le hδ0 hδ1
  have hU0 := momU_nonneg (d := d) (M := M) (T := T) (p := p) (Δbar₀ := Δbar₀)
    hL.le hN.sigma_pos.le hμ0.le hδ0
    (by have : (2 : ℝ) ≤ (T : ℝ) := by { exact_mod_cast hT_ge2 }; linarith) hβ2.le
  have hB0 := momB_nonneg (d := d) (M := M) (T := T) (Δbar₀ := Δbar₀)
    hp1 hL.le hN.sigma_pos.le hμ0.le hδ0
    (by have : (2 : ℝ) ≤ (T : ℝ) := by { exact_mod_cast hT_ge2 }; linarith) hβ2.le
  obtain ⟨⟨hT_ge4, hα14, hα_quad⟩, hinit_cond, hloc_cond, havg_le⟩ :=
    momentum_params_sufficient_of_c0_c1 hd hL hε0 hΔ₀ hμ0 hμ_le
      (smoothedGap_def (popObj ℙ F) x₀ L μ) hεΔ hβ1 hβ2 hα hT
      hG0 hG_le hU0 hU_le hB0 hB_le
  have hα_pos : 0 < α := by rw [hα]; positivity
  have hconv := momentum_localized_convergence_ge hF hbdd hN hμ0 hL hT_ge4 hδ0 hδ1 hβ1 hβ2
    hα_pos hα14 hα_quad hM₀_ge hM_ge x₀ hτ₀ hτ b₀ b hb₀ hb hindep hlaw₀ hlaw hinit_cond hloc_cond
  have hconv_ε : 1 - δ ≤ P.real {ω |
      (∀ t ∈ Finset.Icc 1 (T - 1), popObj ℙ F (iter ω t) - fStar (popObj ℙ F) ≤ 4 * Δbar₀) ∧
      (1 / (T - 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 (T - 2),
        ‖gradient (popObj ℙ F) (iter ω t)‖ ^ 2 ≤ ε ^ 2} :=
    hconv.trans (measureReal_mono (fun ω hω ↦ ⟨hω.1, hω.2.trans havg_le⟩) (measure_ne_top P _))
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_eq : 2 / r = p / (p - 1) := by dsimp [r]; field_simp [(sub_pos.mpr hp1).ne']
  have hX₀_nn : 0 ≤ X₀ := (le_trans (by norm_num) (logInvThreshold_ge_sixteen hr_pos
    ((div_le_one (zero_lt_one.trans hp1)).mpr (by linarith))))
  have hX₁_nn : 0 ≤ X₁ := (le_trans (by norm_num) (logInvThreshold_ge_sixteen hr_pos
    ((div_le_one (zero_lt_one.trans hp1)).mpr (by linarith))))
  have hq := qMom_upper_bound hε0 hβ1 hβ2 hεΔ hlam_pos.le hX₁_nn hM₀_ub hM_ub hT
  have hsplit₀ : X₀ ≤ K₀ ^ (p / (p - 1)) *
      (4 * (5 + 1 / r) * Real.log (K₀ ^ 2 * (5 + 1 / r))) ^ (1 / r) := by
    rw [← hr_eq]; exact logInvThreshold_rpow_split hr_pos (le_max_left _ _)
  have hsplit₁ : X₁ ≤ K₁ ^ (p / (p - 1)) *
      (4 * (5 + 1 / r) * Real.log (K₁ ^ 2 * (5 + 1 / r))) ^ (1 / r) := by
    rw [← hr_eq]; exact logInvThreshold_rpow_split hr_pos (le_max_left _ _)
  have hRμ_le : Rμ ≤ Real.sqrt d * (Real.sqrt (L * Δ₀) + σ) + ε / 2 := by
    dsimp [Rμ, Δbar₀]; rw [smoothedGap_def]
    exact estScale_le_of_mu_le (σ := σ) hd hL hΔ₀ hμ0.le hμ_le
  have hΔbar_le : Δbar₀ ≤ Δ₀ + ε ^ 2 / (32 * L * (d : ℝ) ^ 2) := by
    dsimp [Δbar₀]; rw [smoothedGap_def]
    exact smoothedGap_le_of_mu_le hd hL hμ0.le hμ_le
  exact ⟨hconv_ε, hq.1, hq.2, hsplit₀, hsplit₁, hRμ_le, hΔbar_le⟩

/-- **Canonical product-space main theorem (`thm:momentum-main`, `cor:momentum-complexity`):**
instantiates `momentum_complexity_convergence` on the canonical infinite-product probability space
`momCanonicalMeasure d ℙ M₀ M`. -/
theorem momentum_canonical_convergence {d : ℕ} [NeZero d] {Ξ : Type*} [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L p σ μ ε δ β : ℝ} {F : MomVec d → Ξ → ℝ}
    (hF : IsSampleSmooth ℙ L F) (hbdd : BddBelow (Set.range (popObj ℙ F)))
    (hN : HasWeakLpGradNoise ℙ F p σ) (hL : 0 < L) (hε0 : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ1 : 1 / 2 ≤ β) (hβ2 : β < 1) (hμ0 : 0 < μ)
    (hμ_le : μ ≤ ε / (4 * L * d)) (x₀ : MomVec d)
    (hεΔ : ε ^ 2 ≤ 32 * L * smoothedGap (popObj ℙ F) x₀ L μ) :
    let Δ₀ := initGap (popObj ℙ F) x₀
    let Δbar₀ := smoothedGap (popObj ℙ F) x₀ L μ
    let Rμ := estScale d L Δbar₀ σ μ
    let α := (1 - β) / (16 * Real.sqrt 3 * L)
    let T := Nat.ceil (512 * Real.sqrt 3 * L * Δbar₀ / ((1 - β) * ε ^ 2)) + 2
    let r := 2 * (p - 1) / p
    let lam0 := Real.log (2 / δ)
    let K₀ := max 1 (32 * momCG p * Rμ / ε)
    let X₀ := logInvThreshold r K₀
    let M₀ := Nat.ceil (lam0 * X₀)
    let τ₀ := 8 * dirScale d L Δbar₀ σ μ * ((M₀ : ℝ) / lam0) ^ (1 / p)
    let lam := Real.log (2 * (T : ℝ) / δ)
    let K₁ := max 1 (32 * max 112 (2 ^ (4 - p) / (p - 1)) * Rμ / ε)
    let X₁ := logInvThreshold r K₁
    let M := Nat.ceil ((1 - β) * lam * X₁)
    let τ := 8 * dirScale d L Δbar₀ σ μ * ((M : ℝ) / ((1 - β) * lam)) ^ (1 / p)
    let P := momCanonicalMeasure d ℙ M₀ M
    let b₀ : (MomSampleIdx M₀ M → MomSample d Ξ) → Fin M₀ → MomSample d Ξ :=
      fun ω ℓ ↦ ω (Sum.inl ℓ)
    let b : ℕ → (MomSampleIdx M₀ M → MomSample d Ξ) → Fin M → MomSample d Ξ :=
      fun s ω ℓ ↦ ω (Sum.inr (s, ℓ))
    let iter := fun ω ↦ momentumRscZoIter α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω)
    (1 - δ ≤ P.real {ω |
      (∀ t ∈ Finset.Icc 1 (T - 1), popObj ℙ F (iter ω t) - fStar (popObj ℙ F) ≤ 4 * Δbar₀) ∧
      (1 / (T - 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 (T - 2), ‖gradient (popObj ℙ F) (iter ω t)‖ ^ 2 ≤
        ε ^ 2}) ∧
    ((2 * M₀ + 2 * M * (T - 1) : ℝ) ≤ 2 * lam0 * X₀ + 2 +
      2048 * Real.sqrt 3 * lam * (L * Δbar₀ / ε ^ 2) * X₁ +
      2048 * Real.sqrt 3 * L * Δbar₀ / ((1 - β) * ε ^ 2)) ∧
    (1 ≤ (1 - β) * lam * X₁ → (2 * M₀ + 2 * M * (T - 1) : ℝ) ≤
      2 * lam0 * X₀ + 2 + 4096 * Real.sqrt 3 * lam * (L * Δbar₀ / ε ^ 2) * X₁) ∧
    (X₀ ≤ K₀ ^ (p / (p - 1)) * (4 * (5 + 1 / r) * Real.log (K₀ ^ 2 * (5 + 1 / r))) ^ (1 / r)) ∧
    (X₁ ≤ K₁ ^ (p / (p - 1)) * (4 * (5 + 1 / r) * Real.log (K₁ ^ 2 * (5 + 1 / r))) ^ (1 / r)) ∧
    (Rμ ≤ Real.sqrt d * (Real.sqrt (L * Δ₀) + σ) + ε / 2) ∧
    (Δbar₀ ≤ Δ₀ + ε ^ 2 / (32 * L * (d : ℝ) ^ 2)) := by
  intro Δ₀ Δbar₀ Rμ α T r lam0 K₀ X₀ M₀ τ₀ lam K₁ X₁ M τ P b₀ b iter
  obtain ⟨hmeas, hindep, hlaw⟩ := momCanonicalMeasure_props d ℙ M₀ M
  have hcoord : momSampleCoord b₀ b = fun i (ω : MomSampleIdx M₀ M → MomSample d Ξ) ↦ ω i := by
    funext i ω; rcases i with ℓ | ⟨s, ℓ⟩ <;> simp [b₀, b]
  exact momentum_complexity_convergence hF hbdd hN hL hε0 hδ0 hδ1 hβ1 hβ2 hμ0 hμ_le x₀ hεΔ
    rfl rfl rfl rfl rfl rfl b₀ b (fun ℓ ↦ hmeas (Sum.inl ℓ))
    (fun s ℓ ↦ hmeas (Sum.inr (s, ℓ))) (by rw [hcoord]; exact hindep)
    (fun ℓ ↦ hlaw (Sum.inl ℓ)) (fun s ℓ ↦ hlaw (Sum.inr (s, ℓ)))

/-- **Unit-batch (`M = 1`) convergence under small `1 - β` (`main.tex:833-846`):**
for any `β ∈ [1/2, 1)` with `(1 - β) * lam * X₁ ≤ 1`, unit running batch size `M = 1`
(keeping `M₀` unchanged) achieves `1 - δ` localized convergence and `⌈(1 - β) * lam * X₁⌉ = 1`.
-/
theorem momentum_unit_batch_of_le {d M₀ T : ℕ} [NeZero d] {Ω Ξ : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L p σ μ ε δ β α τ₀ τ : ℝ}
    {F : MomVec d → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F)
    (hbdd : BddBelow (Set.range (popObj ℙ F))) (hN : HasWeakLpGradNoise ℙ F p σ)
    (hL : 0 < L) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hβ1 : 1 / 2 ≤ β) (hβ2 : β < 1) (hμ0 : 0 < μ) (hμ_le : μ ≤ ε / (4 * L * d))
    (x₀ : MomVec d)
    (hεΔ : ε ^ 2 ≤ 32 * L * smoothedGap (popObj ℙ F) x₀ L μ)
    (hα : α = (1 - β) / (16 * Real.sqrt 3 * L))
    (hT : T = Nat.ceil (512 * Real.sqrt 3 * L * smoothedGap (popObj ℙ F) x₀ L μ /
      ((1 - β) * ε ^ 2)) + 2)
    (hM₀ : M₀ = Nat.ceil (Real.log (2 / δ) *
      logInvThreshold (2 * (p - 1) / p)
        (max 1 (32 * momCG p * estScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ / ε))))
    (hβ_small : (1 - β) * Real.log (2 * (T : ℝ) / δ) *
      logInvThreshold (2 * (p - 1) / p)
        (max 1 (32 * max 112 (2 ^ (4 - p) / (p - 1)) *
          estScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ / ε)) ≤ 1)
    (hτ₀ : τ₀ = 8 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ *
      ((M₀ : ℝ) / Real.log (2 / δ)) ^ (1 / p))
    (hτ : τ = 8 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ *
      ((1 : ℝ) / ((1 - β) * Real.log (2 * (T : ℝ) / δ))) ^ (1 / p))
    (b₀ : Ω → Fin M₀ → MomSample d Ξ) (b : ℕ → Ω → Fin 1 → MomSample d Ξ)
    (hb₀ : ∀ ℓ, Measurable (fun ω ↦ b₀ ω ℓ)) (hb : ∀ s ℓ, Measurable (fun ω ↦ b s ω ℓ))
    (hindep : ProbabilityTheory.iIndepFun (momSampleCoord b₀ b) P)
    (hlaw₀ : ∀ ℓ, P.map (fun ω ↦ b₀ ω ℓ) = momLaw d ℙ)
    (hlaw : ∀ s ℓ, P.map (fun ω ↦ b s ω ℓ) = momLaw d ℙ) :
    let Δbar₀ := smoothedGap (popObj ℙ F) x₀ L μ
    let Rμ := estScale d L Δbar₀ σ μ
    let lam := Real.log (2 * (T : ℝ) / δ)
    let K₁ := max 1 (32 * max 112 (2 ^ (4 - p) / (p - 1)) * Rμ / ε)
    let X₁ := logInvThreshold (2 * (p - 1) / p) K₁
    let iter := fun ω ↦ momentumRscZoIter α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω)
    Nat.ceil ((1 - β) * lam * X₁) = 1 ∧
      1 - δ ≤ P.real {ω |
        (∀ t ∈ Finset.Icc 1 (T - 1), popObj ℙ F (iter ω t) - fStar (popObj ℙ F) ≤ 4 * Δbar₀) ∧
        (1 / (T - 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 (T - 2), ‖gradient (popObj ℙ F) (iter ω t)‖ ^ 2 ≤
          ε ^ 2} := by
  intro Δbar₀ Rμ lam K₁ X₁ iter
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hp1 : 1 < p := hN.one_lt_p
  have hp2 : p ≤ 2 := hN.p_le_two
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ2
  have hΔ₀ : 0 ≤ initGap (popObj ℙ F) x₀ := initGap_nonneg hbdd x₀
  have hRμ_nn : 0 ≤ Rμ := estScale_nonneg hL.le hN.sigma_pos.le hμ0.le
  let lam0 := Real.log (2 / δ)
  have hlam0_pos : 0 < lam0 :=
    (lt_trans (by norm_num) Real.log_two_gt_d9).trans_le
      (Real.log_le_log zero_lt_two ((le_div_iff₀ hδ0).mpr (by nlinarith)))
  have hT_ge2 : 2 ≤ T := by rw [hT]; omega
  have hlam_pos : 0 < lam := by
    have h2T : (4 : ℝ) ≤ 2 * (T : ℝ) / δ := by
      have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge2
      exact (le_div_iff₀ hδ0).mpr (by nlinarith)
    exact (Real.log_pos (by norm_num)).trans_le (Real.log_le_log (by norm_num) h2T)
  have hr0 : 0 < 2 * (p - 1) / p := by positivity
  have hr1 : 2 * (p - 1) / p ≤ 1 := (div_le_one hp0).mpr (by linarith)
  have hX₁_ge : 16 ≤ X₁ := logInvThreshold_ge_sixteen hr0 hr1
  have hprod_pos : 0 < (1 - β) * lam * X₁ := by positivity
  have hceil1 : Nat.ceil ((1 - β) * lam * X₁) = 1 := by
    refine (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by simpa using hprod_pos, ?_⟩
    dsimp only [X₁, K₁, Rμ, Δbar₀, lam]
    exact hβ_small.trans_eq Nat.cast_one.symm
  have hM_ge : (1 - β) * lam ≤ ((1 : ℕ) : ℝ) := by
    norm_num; nlinarith [mul_pos h1β hlam_pos]
  let C₁ : ℝ := max 112 (2 ^ (4 - p) / (p - 1))
  have hC₁_nn : 0 ≤ C₁ := le_trans (by norm_num) (le_max_left _ _)
  have hK₁_ge1 : 1 ≤ K₁ := le_max_left _ _
  have hK₁_pos : 0 < K₁ := zero_lt_one.trans_le hK₁_ge1
  have hx_le : X₁ ≤ (1 : ℝ) / ((1 - β) * lam) :=
    (le_div_iff₀ (mul_pos h1β hlam_pos)).mpr (by linarith [hβ_small])
  obtain ⟨hx1, hx_bnd⟩ := log_inversion_rpow_bound hr0 hK₁_ge1 hx_le
  have hpow_eq : (((1 - β) * lam) / (1 : ℝ)) ^ ((p - 1) / p) =
      ((1 : ℝ) / ((1 - β) * lam)) ^ (-(2 * (p - 1) / p / 2)) := by
    rw [show -(2 * (p - 1) / p / 2) = -((p - 1) / p) by ring,
      Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  have hC₁_bnd : C₁ * Rμ * (((1 - β) * lam) / (1 : ℝ)) ^ ((p - 1) / p) *
      Real.sqrt (1 + Real.log ((1 : ℝ) / ((1 - β) * lam))) ≤ (1 / 32) * ε := by
    rw [hpow_eq, mul_assoc]
    have h1 := mul_le_mul_of_nonneg_left hx_bnd (mul_nonneg hC₁_nn hRμ_nn)
    have hmul : 32 * C₁ * Rμ ≤ K₁ * ε := (div_le_iff₀ hε0).mp (le_max_right _ _)
    have h2 : C₁ * Rμ * (1 / K₁) ≤ (1 / 32) * ε := by
      rw [← mul_le_mul_iff_left₀ hK₁_pos]
      calc C₁ * Rμ * (1 / K₁) * K₁ = C₁ * Rμ := by field_simp [hK₁_pos.ne']
        _ ≤ (1 / 32) * ε * K₁ := by linarith
    exact h1.trans h2
  have hU_le : momU d 1 p L Δbar₀ σ μ β δ T ≤ (1 / 32) * ε := by
    rw [momU_def]; push_cast
    have hfac_nn : 0 ≤ Rμ * (((1 - β) * lam) / (1 : ℝ)) ^ ((p - 1) / p) *
        Real.sqrt (1 + Real.log ((1 : ℝ) / ((1 - β) * lam))) :=
      mul_nonneg (mul_nonneg hRμ_nn (Real.rpow_nonneg (by positivity) _)) (Real.sqrt_nonneg _)
    have hle := mul_le_mul_of_nonneg_right (le_max_left 112 (2 ^ (4 - p) / (p - 1))) hfac_nn
    linarith
  have hB_le : momB d 1 p L Δbar₀ σ μ β δ T ≤ (1 / 32) * ε := by
    rw [momB_def]; push_cast
    have hsqrt1 : 1 ≤ Real.sqrt (1 + Real.log ((1 : ℝ) / ((1 - β) * lam))) :=
      Real.one_le_sqrt.mpr (by linarith [Real.log_nonneg hx1])
    have hle1 : 2 ^ (4 - p) / (p - 1) * Rμ * (((1 - β) * lam) / (1 : ℝ)) ^ ((p - 1) / p) ≤
        C₁ * Rμ * (((1 - β) * lam) / (1 : ℝ)) ^ ((p - 1) / p) := by
      gcongr; exact le_max_right _ _
    have hle2 : C₁ * Rμ * (((1 - β) * lam) / (1 : ℝ)) ^ ((p - 1) / p) ≤
        C₁ * Rμ * (((1 - β) * lam) / (1 : ℝ)) ^ ((p - 1) / p) *
          Real.sqrt (1 + Real.log ((1 : ℝ) / ((1 - β) * lam))) :=
      le_mul_of_one_le_right (by positivity) hsqrt1
    linarith
  have hM₀_bnds := ceil_batch_rpow_bounds hp1 (momCG_nonneg hp1) hRμ_nn hε0 hlam0_pos
  have hM₀_ge : lam0 ≤ (M₀ : ℝ) := by rw [hM₀]; exact hM₀_bnds.1
  have hG_le : momG d M₀ p L Δbar₀ σ μ δ ≤ (1 / 32) * ε := by
    rw [momG_def]; dsimp only [Δbar₀, lam0] at hM₀_bnds ⊢; rw [hM₀]; exact hM₀_bnds.2.2.2.2
  have hG0 := momG_nonneg (d := d) (M₀ := M₀) (Δbar₀ := Δbar₀)
    hp1 hL.le hN.sigma_pos.le hμ0.le hδ0 hδ1
  have hU0 := momU_nonneg (d := d) (M := 1) (T := T) (p := p) (Δbar₀ := Δbar₀)
    hL.le hN.sigma_pos.le hμ0.le hδ0
    (by have : (2 : ℝ) ≤ (T : ℝ) := by { exact_mod_cast hT_ge2 }; linarith) hβ2.le
  have hB0 := momB_nonneg (d := d) (M := 1) (T := T) (Δbar₀ := Δbar₀)
    hp1 hL.le hN.sigma_pos.le hμ0.le hδ0
    (by have : (2 : ℝ) ≤ (T : ℝ) := by { exact_mod_cast hT_ge2 }; linarith) hβ2.le
  obtain ⟨⟨hT_ge4, hα14, hα_quad⟩, hinit_cond, hloc_cond, havg_le⟩ :=
    momentum_params_sufficient_of_c0_c1 hd hL hε0 hΔ₀ hμ0 hμ_le
      (smoothedGap_def (popObj ℙ F) x₀ L μ) hεΔ hβ1 hβ2 hα hT
      hG0 hG_le hU0 hU_le hB0 hB_le
  have hα_pos : 0 < α := by rw [hα]; positivity
  have hconv := momentum_localized_convergence_ge hF hbdd hN hμ0 hL hT_ge4 hδ0 hδ1 hβ1 hβ2
    hα_pos hα14 hα_quad hM₀_ge hM_ge x₀ hτ₀ (by simpa only [Nat.cast_one] using hτ)
    b₀ b hb₀ hb hindep hlaw₀ hlaw hinit_cond hloc_cond
  refine ⟨hceil1, hconv.trans ?_⟩
  exact measureReal_mono (fun ω hω ↦ ⟨hω.1, hω.2.trans havg_le⟩) (measure_ne_top P _)

/-- **Explicit `β = 1 - Θ̃((ε / R_μ)^(p / (p - 1)))` unit-batch theorem (`main.tex:833-846`):**
choosing `1 - β = (2 X₁ log (8 A X₁ / δ))⁻¹` with `A = 512 √3 L Δbar₀ / ε²` (while keeping `M₀`
unchanged) yields `β ∈ [1/2, 1)`, `M = 1`, `T = Õ((L Δbar₀ / ε²) (R_μ / ε)^(p/(p-1)))`,
and `1 - δ` convergence on `momCanonicalMeasure d ℙ M₀ 1`. -/
theorem momentum_unit_batch_of_beta {d : ℕ} [NeZero d] {Ξ : Type*} [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L p σ μ ε δ : ℝ} {F : MomVec d → Ξ → ℝ}
    (hF : IsSampleSmooth ℙ L F) (hbdd : BddBelow (Set.range (popObj ℙ F)))
    (hN : HasWeakLpGradNoise ℙ F p σ) (hL : 0 < L) (hε0 : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hμ0 : 0 < μ) (hμ_le : μ ≤ ε / (4 * L * d))
    (x₀ : MomVec d) (hεΔ : ε ^ 2 ≤ 32 * L * smoothedGap (popObj ℙ F) x₀ L μ) :
    let Δbar₀ := smoothedGap (popObj ℙ F) x₀ L μ
    let Rμ := estScale d L Δbar₀ σ μ
    let r := 2 * (p - 1) / p
    let X₀ := logInvThreshold r (max 1 (32 * momCG p * Rμ / ε))
    let K₁ := max 1 (32 * max 112 (2 ^ (4 - p) / (p - 1)) * Rμ / ε)
    let X₁ := logInvThreshold r K₁
    let lam0 := Real.log (2 / δ)
    let M₀ := Nat.ceil (lam0 * X₀)
    let A := 512 * Real.sqrt 3 * L * Δbar₀ / ε ^ 2
    let W := 2 * X₁ * Real.log (8 * A / δ * X₁)
    let β := 1 - 1 / W
    let α := (1 - β) / (16 * Real.sqrt 3 * L)
    let T := Nat.ceil (512 * Real.sqrt 3 * L * Δbar₀ / ((1 - β) * ε ^ 2)) + 2
    let lam := Real.log (2 * (T : ℝ) / δ)
    let τ₀ := 8 * dirScale d L Δbar₀ σ μ * ((M₀ : ℝ) / lam0) ^ (1 / p)
    let τ := 8 * dirScale d L Δbar₀ σ μ * ((1 : ℝ) / ((1 - β) * lam)) ^ (1 / p)
    let P := momCanonicalMeasure d ℙ M₀ 1
    let b₀ : (MomSampleIdx M₀ 1 → MomSample d Ξ) → Fin M₀ → MomSample d Ξ :=
      fun ω ℓ ↦ ω (Sum.inl ℓ)
    let b : ℕ → (MomSampleIdx M₀ 1 → MomSample d Ξ) → Fin 1 → MomSample d Ξ :=
      fun s ω ℓ ↦ ω (Sum.inr (s, ℓ))
    let iter := fun ω ↦ momentumRscZoIter α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω)
    (1 / 2 ≤ β ∧ β < 1) ∧
    Nat.ceil ((1 - β) * lam * X₁) = 1 ∧
    ((T : ℝ) ≤ 4 * A * X₁ * Real.log (8 * A / δ * X₁)) ∧
    ((2 * M₀ + 2 * 1 * (T - 1) : ℝ) ≤
      2 * lam0 * X₀ + 2 + 8 * A * X₁ * Real.log (8 * A / δ * X₁)) ∧
    (1 - δ ≤ P.real {ω |
      (∀ t ∈ Finset.Icc 1 (T - 1), popObj ℙ F (iter ω t) - fStar (popObj ℙ F) ≤ 4 * Δbar₀) ∧
      (1 / (T - 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 (T - 2), ‖gradient (popObj ℙ F) (iter ω t)‖ ^ 2 ≤
        ε ^ 2}) := by
  intro Δbar₀ Rμ r X₀ K₁ X₁ lam0 M₀ A W β α T lam τ₀ τ P b₀ b iter
  have hp1 : 1 < p := hN.one_lt_p
  have hp2 : p ≤ 2 := hN.p_le_two
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by dsimp [r]; exact (div_le_one hp0).mpr (by linarith)
  have hX₁_ge : 16 ≤ X₁ := logInvThreshold_ge_sixteen hr0 hr1
  have hX₀_ge : 16 ≤ X₀ := logInvThreshold_ge_sixteen hr0 hr1
  have hsqrt3_gt1 : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hA_ge : 16 ≤ A := by
    have h1 : 1 / 32 ≤ L * Δbar₀ / ε ^ 2 := (le_div_iff₀ (sq_pos_of_pos hε0)).mpr (by linarith)
    dsimp [A]; rw [show 512 * Real.sqrt 3 * L * Δbar₀ / ε ^ 2 =
      512 * Real.sqrt 3 * (L * Δbar₀ / ε ^ 2) by ring]
    nlinarith
  have harg_ge : 4 ≤ 8 * A / δ * X₁ := by
    have h1 : 8 * A ≤ 8 * A / δ := le_div_self (by linarith) hδ0 hδ1
    nlinarith
  have he4 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog4 : 1 < Real.log 4 := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 4 := Real.log_lt_log (Real.exp_pos 1) he4
  have hlog_arg : 1 < Real.log (8 * A / δ * X₁) :=
    hlog4.trans_le (Real.log_le_log (by norm_num) harg_ge)
  have hW_gt : 32 < W := by dsimp [W]; nlinarith
  have hW_pos : 0 < W := by linarith
  have h1β_eq : 1 - β = 1 / W := by dsimp [β]; ring
  have h1W : 1 / W ≤ 1 / 2 := by rw [div_le_div_iff₀ hW_pos zero_lt_two]; linarith
  have hβ1 : 1 / 2 ≤ β := by dsimp [β]; linarith
  have hβ2 : β < 1 := by dsimp [β]; linarith [one_div_pos.mpr hW_pos]
  have hAW_gt : 512 < A * W := by nlinarith
  have hT_eq : (T : ℝ) = (Nat.ceil (A * W) : ℝ) + 2 := by
    dsimp [T, A]
    rw [h1β_eq, show 512 * Real.sqrt 3 * L * Δbar₀ / (1 / W * ε ^ 2) =
      512 * Real.sqrt 3 * L * Δbar₀ / ε ^ 2 * W by field_simp [hW_pos.ne', hε0.ne']]
    push_cast; rfl
  have hT_le : (T : ℝ) ≤ 2 * (A * W) := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ A * W)]
  have hT_bound : (T : ℝ) ≤ 4 * A * X₁ * Real.log (8 * A / δ * X₁) := by
    calc (T : ℝ) ≤ 2 * (A * W) := hT_le
      _ = 4 * A * X₁ * Real.log (8 * A / δ * X₁) := by dsimp [W]; ring
  have hprod_arg : 2 * (T : ℝ) / δ ≤ (8 * A / δ * X₁) * Real.log (8 * A / δ * X₁) := by
    calc 2 * (T : ℝ) / δ ≤ 2 * (2 * (A * W)) / δ :=
          div_le_div_of_nonneg_right (by linarith) hδ0.le
      _ = (8 * A / δ * X₁) * Real.log (8 * A / δ * X₁) := by dsimp [W]; ring
  have hT_pos : 0 < (T : ℝ) := by rw [← Nat.cast_zero]; exact_mod_cast (by dsimp [T]; omega : 0 < T)
  have hlam_le : lam ≤ 2 * Real.log (8 * A / δ * X₁) := by
    have hlog_prod := Real.log_le_log (by positivity) hprod_arg
    rw [Real.log_mul (by positivity) (zero_lt_one.trans hlog_arg).ne'] at hlog_prod
    have hlog2 := Real.log_le_sub_one_of_pos (zero_lt_one.trans hlog_arg)
    dsimp [lam]; linarith
  have hβ_small : (1 - β) * lam * X₁ ≤ 1 := by
    rw [h1β_eq]
    have h1 := mul_le_mul_of_nonneg_left hlam_le (div_nonneg zero_le_one hW_pos.le)
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ X₁)
    have heq : 1 / W * (2 * Real.log (8 * A / δ * X₁)) * X₁ = 1 := by
      dsimp [W]
      rw [one_div, mul_assoc, inv_mul_eq_iff_eq_mul₀ hW_pos.ne', mul_one]
      ring
    linarith
  obtain ⟨hmeas, hindep, hlaw⟩ := momCanonicalMeasure_props d ℙ M₀ 1
  have hcoord : momSampleCoord b₀ b = fun i (ω : MomSampleIdx M₀ 1 → MomSample d Ξ) ↦ ω i := by
    funext i ω; rcases i with ℓ | ⟨s, ℓ⟩ <;> simp [b₀, b]
  obtain ⟨hceil1, hconv⟩ := momentum_unit_batch_of_le hF hbdd hN hL hε0 hδ0 hδ1 hβ1 hβ2
    hμ0 hμ_le x₀ hεΔ rfl rfl rfl hβ_small rfl rfl b₀ b (fun ℓ ↦ hmeas (Sum.inl ℓ))
    (fun s ℓ ↦ hmeas (Sum.inr (s, ℓ))) (by rw [hcoord]; exact hindep)
    (fun ℓ ↦ hlaw (Sum.inl ℓ)) (fun s ℓ ↦ hlaw (Sum.inr (s, ℓ)))
  have hRμ_nn : 0 ≤ Rμ := estScale_nonneg hL.le hN.sigma_pos.le hμ0.le
  have hlam0_pos : 0 < lam0 :=
    (lt_trans (by norm_num) Real.log_two_gt_d9).trans_le
      (Real.log_le_log zero_lt_two ((le_div_iff₀ hδ0).mpr (by nlinarith)))
  have hM₀_ub : (M₀ : ℝ) ≤ lam0 * X₀ + 1 :=
    (ceil_batch_rpow_bounds hp1 (momCG_nonneg hp1) hRμ_nn hε0 hlam0_pos).2.2.1
  have hT1_cast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
    rw [Nat.cast_sub (by dsimp [T]; omega), Nat.cast_one]
  have hQ_le : (2 * M₀ + 2 * 1 * (T - 1) : ℝ) ≤
      2 * lam0 * X₀ + 2 + 8 * A * X₁ * Real.log (8 * A / δ * X₁) := by
    have hT_sub_eq : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by rw [hT1_cast]; linarith
    calc (2 * M₀ + 2 * 1 * (T - 1) : ℝ)
        ≤ 2 * (lam0 * X₀ + 1) + 2 * (4 * A * X₁ * Real.log (8 * A / δ * X₁)) := by
          linarith only [hM₀_ub, hT_sub_eq, hT_bound]
      _ = 2 * lam0 * X₀ + 2 + 8 * A * X₁ * Real.log (8 * A / δ * X₁) := by ring
  exact ⟨⟨hβ1, hβ2⟩, hceil1, hT_bound, hQ_le, hconv⟩

end ComplexityAndMain

end Papers.arxiv_2605_17394
