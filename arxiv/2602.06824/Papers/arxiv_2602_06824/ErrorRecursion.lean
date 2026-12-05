/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Mohamad Fakhouri, "RanSOM:
   Second-Order Momentum with Randomized Scaling for Constrained and Unconstrained
   Optimization", arXiv:2602.06824 (v3), https://arxiv.org/abs/2602.06824v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06824.MartingaleBounds

import Mathlib.Probability.Independence.Integration

/-!
# Generalized Descent Inequality and Momentum Error Recursion

Formalizes the algebraic error recursion, unrolling, mini-batch martingale bounds, and
stepwise-quadratic descent / Cesàro error bounds supporting Section 4 and Appendix C of
`preprint.tex` and `appendix_body.tex` (`arXiv:2602.06824v3`):
- `ransome_descent_inequality` & `ransome_trajectory_descent`: stepwise and trajectory-level
  expected descent bounds under `HasStepQuadraticBound`.
- `error_recursion_step` & `error_recursion_unroll`: exact algebraic recursion and unrolling of
  `e_t = m_t - ∇f(x_t)` into initialization, gradient noise `M_{t,grad}`, and Hessian correction
  noise `M_{t,corr}`.
- `batched_mean_martingale_rpow_le`, `batched_mean_martingale_norm_le`,
  `batched_init_momentum_error_le`, & `init_batch_size_suffices`: `B`-sample martingale-difference
  moment/first-moment bounds, initial mini-batch momentum error bound, and initial batch-size
  suppression corollary via `vonBahrEsseen_hilbert` and `integral_norm_martingaleSum_le`.
- `momentum_error_bound`, `momentum_error_bound_of_moment_le`, `momentum_error_bound_split`, and
  `momentum_error_bound_split_of_moment_le`: `t`-step first-moment bounds on `‖e_{t+1}‖`.
- `average_error_bound_of_coeff`, `average_error_bound`, `average_error_bound_split_of_coeff`,
  & `average_error_bound_split`: `T`-step Cesàro average error bounds.

Pointwise `(L_0, L_1)` versions matching `\label{lem:app:descent}`, and
`\label{lem:app:avg-error}` directly under `HasPointwiseL0L1HessianBound` live in
`PointwiseDescent.lean` and `PointwiseErrorRecursion.lean`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_06824

open Filter MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

/-! ### Generalized one-step descent inequality (Lemma 4.5 / C.1) -/

section DescentInequality

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Generalized Descent Inequality (stepwise form, Lemma 4.5 / C.1)**:
for `x_{t+1} = x_t + s_t d_t` where `d_t` is a ball-LMO direction for `m_t` (`N d_t ≤ ρ`),
`HasNormCompatibility N κ`, `∫ s_t = η_t`, `∫ s_t^2 ≤ C_s η_t^2`, and `C_s ρ L_1 η_t ≤ 1/2`,
`∫ ω, f (x_t + s_t ω • d_t) ∂P - f x_t ≤`
`  -(ρ η_t / 2) ‖∇f(x_t)‖_* + 2 ρ κ η_t ‖e_t‖ + (C_s ρ^2 L_0 / 2) η_t^2`. -/
theorem ransome_descent_inequality {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → ℝ} {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ ρ L₀ L₁ C_s η : ℝ}
    (hN : HasNormCompatibility N κ) (hρ : 0 ≤ ρ) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hCs : 0 ≤ C_s) (hη : 0 < η) (hη_small : C_s * ρ * L₁ * η ≤ 1 / 2)
    {x m d : E} (hd : IsBallLmo N ρ m d)
    {s : Ω → ℝ} (hquad : HasStepQuadraticBound N L₀ L₁ f)
    (hs_int : Integrable s P) (hs2_int : Integrable (fun ω ↦ s ω ^ 2) P)
    (hf_int : Integrable (fun ω ↦ f (x + s ω • d)) P)
    (hs_mean : ∫ ω, s ω ∂P = η)
    (hs_sec : ∫ ω, s ω ^ 2 ∂P ≤ C_s * η ^ 2) :
    ∫ ω, f (x + s ω • d) ∂P - f x ≤
      -(ρ * η / 2) * dualNorm N (gradient f x) +
        2 * ρ * κ * η * ‖m - gradient f x‖ +
        (C_s * ρ ^ 2 * L₀ / 2) * η ^ 2 := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.1
  have hL : 0 ≤ L₀ + L₁ * dualNorm N (gradient f x) :=
    add_nonneg hL₀ (mul_nonneg hL₁ (dualNorm_nonneg (hN.bddAbove _)))
  have hNd : N d ≤ ρ := hd.1
  have hNd2 : N d ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (apply_nonneg N d) hNd 2
  have hrhs_int : Integrable
      (fun ω ↦ f x + s ω * inner ℝ (gradient f x) d +
        ((L₀ + L₁ * dualNorm N (gradient f x)) / 2 * N d ^ 2) * s ω ^ 2) P :=
    ((integrable_const (f x)).add (hs_int.mul_const _)).add (hs2_int.const_mul _)
  have hmono : ∫ ω, f (x + s ω • d) ∂P ≤
      ∫ ω, (f x + s ω * inner ℝ (gradient f x) d +
        ((L₀ + L₁ * dualNorm N (gradient f x)) / 2 * N d ^ 2) * s ω ^ 2) ∂P := by
    refine integral_mono hf_int hrhs_int fun ω ↦ ?_
    have hq := hquad.2.2 x (x + s ω • d)
    have hdiff : (x + s ω • d) - x = s ω • d := add_sub_cancel_left x (s ω • d)
    rw [hdiff, inner_smul_right, map_smul_eq_mul, Real.norm_eq_abs, mul_pow, sq_abs] at hq
    nlinarith [sq_nonneg (s ω)]
  rw [integral_add
      (f := fun ω ↦ f x + s ω * inner ℝ (gradient f x) d)
      (g := fun ω ↦ ((L₀ + L₁ * dualNorm N (gradient f x)) / 2 * N d ^ 2) * s ω ^ 2)
      ((integrable_const (f x)).add (hs_int.mul_const _)) (hs2_int.const_mul _),
    integral_add (f := fun _ ↦ f x) (g := fun ω ↦ s ω * inner ℝ (gradient f x) d)
      (integrable_const (f x)) (hs_int.mul_const _),
    integral_const, probReal_univ, one_smul, integral_mul_const, integral_const_mul,
    hs_mean] at hmono
  have hlmo0 := hd.inner_true_grad_le hN_zero hN hρ
    (show m = gradient f x + (m - gradient f x) by abel)
  have hdual_e : dualNorm N (m - gradient f x) ≤ κ * ‖m - gradient f x‖ :=
    hN.dualNorm_le (m - gradient f x)
  have hlmo : inner ℝ (gradient f x) d ≤
      -ρ * dualNorm N (gradient f x) + 2 * ρ * κ * ‖m - gradient f x‖ := by
    nlinarith
  have hinner_mul : η * inner ℝ (gradient f x) d ≤
      η * (-ρ * dualNorm N (gradient f x) + 2 * ρ * κ * ‖m - gradient f x‖) :=
    mul_le_mul_of_nonneg_left hlmo hη.le
  have hquad_coeff_nn : 0 ≤ (L₀ + L₁ * dualNorm N (gradient f x)) / 2 * N d ^ 2 := by
    positivity
  have hsec_mul : ((L₀ + L₁ * dualNorm N (gradient f x)) / 2 * N d ^ 2) * ∫ ω, s ω ^ 2 ∂P ≤
      ((L₀ + L₁ * dualNorm N (gradient f x)) / 2 * ρ ^ 2) * (C_s * η ^ 2) := by
    calc
      ((L₀ + L₁ * dualNorm N (gradient f x)) / 2 * N d ^ 2) * ∫ ω, s ω ^ 2 ∂P ≤
          ((L₀ + L₁ * dualNorm N (gradient f x)) / 2 * N d ^ 2) * (C_s * η ^ 2) :=
        mul_le_mul_of_nonneg_left hs_sec hquad_coeff_nn
      _ ≤ ((L₀ + L₁ * dualNorm N (gradient f x)) / 2 * ρ ^ 2) * (C_s * η ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hNd2 (div_nonneg hL zero_le_two)) (by positivity)
  have habsorb : (L₁ * dualNorm N (gradient f x)) / 2 * ρ ^ 2 * (C_s * η ^ 2) ≤
      (ρ * η / 2) * dualNorm N (gradient f x) := by
    have hrew : (L₁ * dualNorm N (gradient f x)) / 2 * ρ ^ 2 * (C_s * η ^ 2) =
        (C_s * ρ * L₁ * η) * (ρ * η * dualNorm N (gradient f x) / 2) := by ring
    rw [hrew]
    have hnn : 0 ≤ ρ * η * dualNorm N (gradient f x) / 2 := by
      have := dualNorm_nonneg (hN.bddAbove (gradient f x))
      positivity
    nlinarith
  linarith [hmono, hinner_mul, hsec_mul, habsorb]

end DescentInequality

section TrajectoryDescent

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Trajectory-level Generalized Descent Inequality (Lemma 4.5 / C.1)**:
for a `RanSomeTrajectory` with step size `s_t ~ Exp(1 / η_t)` independent of `ℱ_t`,
`E[f(x_{t+1})] - E[f(x_t)] ≤ -(ρ η_t / 2) E[‖∇f(x_t)‖_*] + 2 ρ κ η_t E[‖e_t‖] + ρ^2 L_0 η_t^2`. -/
theorem ransome_trajectory_descent {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {f : E → ℝ} {N : Seminorm ℝ E}
    (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ ρ L₀ L₁ β : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (hρ : 0 ≤ ρ) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (traj : RanSomeTrajectory P ℱ N ρ η β) (t : ℕ)
    (hη : 0 < η t) (hη_small : 2 * ρ * L₁ * η t ≤ 1 / 2)
    (hquad : HasStepQuadraticBound N L₀ L₁ f)
    (hgrad_meas : Measurable[ℱ t] (fun ω ↦ inner ℝ (gradient f (traj.x t ω)) (traj.d t ω)))
    (hgnorm_meas : Measurable[ℱ t] (fun ω ↦ dualNorm N (gradient f (traj.x t ω))))
    (hfx_int : Integrable (fun ω ↦ f (traj.x t ω)) P)
    (hfxn_int : Integrable (fun ω ↦ f (traj.x (t + 1) ω)) P)
    (hinner_int : Integrable (fun ω ↦ inner ℝ (gradient f (traj.x t ω)) (traj.d t ω)) P)
    (hg_int : Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω))) P)
    (he_int : Integrable (fun ω ↦ ‖traj.m t ω - gradient f (traj.x t ω)‖) P) :
    ∫ ω, f (traj.x (t + 1) ω) ∂P - ∫ ω, f (traj.x t ω) ∂P ≤
      -(ρ * η t / 2) * ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P +
        2 * ρ * κ * η t * ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P +
        (2 * ρ ^ 2 * L₀ / 2) * η t ^ 2 := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.1
  have hr : 0 < 1 / η t := one_div_pos.2 hη
  have hlaw := traj.step_law t
  have hs_int : Integrable (traj.s t) P := hlaw.integrable_comp (f := fun x : ℝ ↦ x)
    (by simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure hr 1)
  have hs2_int : Integrable (fun ω ↦ traj.s t ω ^ 2) P :=
    hlaw.integrable_comp (TauCeti.Probability.integrable_pow_expMeasure hr 2)
  have hs_mean : ∫ ω, traj.s t ω ∂P = η t := by
    rw [show (∫ ω, traj.s t ω ∂P) = ∫ s, s ∂(ProbabilityTheory.expMeasure (1 / η t)) from
      hlaw.integral_comp aestronglyMeasurable_id,
      TauCeti.Probability.integral_id_expMeasure hr, one_div, inv_inv]
  have hs_sec : ∫ ω, traj.s t ω ^ 2 ∂P = 2 * η t ^ 2 := by
    rw [show (∫ ω, traj.s t ω ^ 2 ∂P) =
        ∫ s, s ^ 2 ∂(ProbabilityTheory.expMeasure (1 / η t)) from
      hlaw.integral_comp (continuous_pow 2).aestronglyMeasurable,
      TauCeti.Probability.integral_sq_expMeasure hr]
    field_simp [hη.ne']
  let Y₁ : Ω → ℝ := fun ω ↦ inner ℝ (gradient f (traj.x t ω)) (traj.d t ω)
  let Y₂ : Ω → ℝ := fun ω ↦ (L₀ + L₁ * dualNorm N (gradient f (traj.x t ω))) / 2 * ρ ^ 2
  have hY₂_int : Integrable Y₂ P :=
    (((integrable_const L₀).add (hg_int.const_mul L₁)).div_const 2).mul_const (ρ ^ 2)
  have hind₁ : IndepFun (traj.s t) Y₁ P := traj.step_indepFun_of_measurable hgrad_meas
  have hind₂ : IndepFun (fun ω ↦ traj.s t ω ^ 2) Y₂ P :=
    (traj.step_indepFun_of_measurable hgnorm_meas).comp (continuous_pow 2).measurable
      (((continuous_const.add (continuous_const.mul continuous_id)).div_const 2).mul_const
        (ρ ^ 2)).measurable
  have hsY₁_int : Integrable (fun ω ↦ traj.s t ω * Y₁ ω) P :=
    hind₁.integrable_mul hs_int hinner_int
  have hsY₂_int : Integrable (fun ω ↦ traj.s t ω ^ 2 * Y₂ ω) P :=
    hind₂.integrable_mul hs2_int hY₂_int
  have hsY₁_mean : ∫ ω, traj.s t ω * Y₁ ω ∂P = η t * ∫ ω, Y₁ ω ∂P := by
    rw [hind₁.integral_fun_mul_eq_mul_integral
      hs_int.aestronglyMeasurable hinner_int.aestronglyMeasurable, hs_mean]
  have hsY₂_mean : ∫ ω, traj.s t ω ^ 2 * Y₂ ω ∂P = (2 * η t ^ 2) * ∫ ω, Y₂ ω ∂P := by
    rw [hind₂.integral_fun_mul_eq_mul_integral
      hs2_int.aestronglyMeasurable hY₂_int.aestronglyMeasurable, hs_sec]
  have hrhs_int : Integrable (fun ω ↦ f (traj.x t ω) + traj.s t ω * Y₁ ω +
      traj.s t ω ^ 2 * Y₂ ω) P :=
    (hfx_int.add hsY₁_int).add hsY₂_int
  have hmono : ∫ ω, f (traj.x (t + 1) ω) ∂P ≤
      ∫ ω, (f (traj.x t ω) + traj.s t ω * Y₁ ω + traj.s t ω ^ 2 * Y₂ ω) ∂P := by
    refine integral_mono hfxn_int hrhs_int fun ω ↦ ?_
    have hq := hquad.2.2 (traj.x t ω) (traj.x (t + 1) ω)
    have hdiff : traj.x (t + 1) ω - traj.x t ω = traj.s t ω • traj.d t ω := by
      rw [traj.x_step t ω, add_sub_cancel_left]
    rw [hdiff, inner_smul_right, map_smul_eq_mul, Real.norm_eq_abs, mul_pow, sq_abs] at hq
    have hNd2 : N (traj.d t ω) ^ 2 ≤ ρ ^ 2 :=
      pow_le_pow_left₀ (apply_nonneg N _) (traj.lmo_spec t ω).1 2
    have hL : 0 ≤ (L₀ + L₁ * dualNorm N (gradient f (traj.x t ω))) / 2 :=
      div_nonneg (add_nonneg hL₀ (mul_nonneg hL₁ (dualNorm_nonneg (hN.bddAbove _)))) zero_le_two
    have hquad_le : (L₀ + L₁ * dualNorm N (gradient f (traj.x t ω))) / 2 *
          (traj.s t ω ^ 2 * N (traj.d t ω) ^ 2) ≤ traj.s t ω ^ 2 * Y₂ ω := by
      dsimp [Y₂]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNd2 hL) (sq_nonneg _)
    change f (traj.x (t + 1) ω) ≤ f (traj.x t ω) + traj.s t ω * Y₁ ω + traj.s t ω ^ 2 * Y₂ ω
    dsimp [Y₁]
    linarith
  rw [integral_add (f := fun ω ↦ f (traj.x t ω) + traj.s t ω * Y₁ ω)
      (g := fun ω ↦ traj.s t ω ^ 2 * Y₂ ω) (hfx_int.add hsY₁_int) hsY₂_int,
    integral_add (f := fun ω ↦ f (traj.x t ω)) (g := fun ω ↦ traj.s t ω * Y₁ ω)
      hfx_int hsY₁_int, hsY₁_mean, hsY₂_mean] at hmono
  have hY₁_pt : ∀ ω, Y₁ ω ≤ -ρ * dualNorm N (gradient f (traj.x t ω)) +
      2 * ρ * κ * ‖traj.m t ω - gradient f (traj.x t ω)‖ := by
    intro ω
    have hlmo := (traj.lmo_spec t ω).inner_true_grad_le hN_zero hN hρ
      (show traj.m t ω = gradient f (traj.x t ω) + (traj.m t ω - gradient f (traj.x t ω)) by abel)
    have hdual_e := hN.dualNorm_le (traj.m t ω - gradient f (traj.x t ω))
    dsimp [Y₁]
    nlinarith
  have hY₁_int_le : ∫ ω, Y₁ ω ∂P ≤
      -ρ * ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P +
        2 * ρ * κ * ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P := by
    have h1 := integral_mono hinner_int
      ((hg_int.const_mul (-ρ)).add (he_int.const_mul (2 * ρ * κ))) hY₁_pt
    dsimp only [Pi.add_apply] at h1
    rwa [integral_add (f := fun ω ↦ -ρ * dualNorm N (gradient f (traj.x t ω)))
        (g := fun ω ↦ 2 * ρ * κ * ‖traj.m t ω - gradient f (traj.x t ω)‖)
        (hg_int.const_mul _) (he_int.const_mul _),
      integral_const_mul, integral_const_mul] at h1
  have hY₂_eq : ∫ ω, Y₂ ω ∂P =
      L₀ / 2 * ρ ^ 2 + (L₁ / 2 * ρ ^ 2) * ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P := by
    have hrew : Y₂ = fun ω ↦ L₀ / 2 * ρ ^ 2 +
        (L₁ / 2 * ρ ^ 2) * dualNorm N (gradient f (traj.x t ω)) := by ext ω; dsimp [Y₂]; ring
    rw [hrew, integral_add (integrable_const _) (hg_int.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  have hinner_mul : η t * ∫ ω, Y₁ ω ∂P ≤
      -(ρ * η t) * ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P +
        2 * ρ * κ * η t * ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P := by
    have h1 := mul_le_mul_of_nonneg_left hY₁_int_le hη.le
    linarith
  have habsorb : 2 * η t ^ 2 * (L₁ / 2 * ρ ^ 2) ≤ ρ * η t / 2 := by
    rw [show 2 * η t ^ 2 * (L₁ / 2 * ρ ^ 2) = (2 * ρ * L₁ * η t) * (ρ * η t / 2) by ring]
    have hnn : 0 ≤ ρ * η t / 2 := by positivity
    nlinarith
  have hg_nn : 0 ≤ ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P :=
    integral_nonneg fun ω ↦ dualNorm_nonneg (hN.bddAbove _)
  have hsec_mul : (2 * η t ^ 2) * ∫ ω, Y₂ ω ∂P ≤ (2 * ρ ^ 2 * L₀ / 2) * η t ^ 2 +
      (ρ * η t / 2) * ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P := by
    rw [hY₂_eq]
    linarith [mul_le_mul_of_nonneg_right habsorb hg_nn]
  linarith [hmono, hinner_mul, hsec_mul]

end TrajectoryDescent

/-! ### Momentum error algebraic recursion & unrolling (Eqs. 804 & 810) -/

section ErrorUnrolling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **One-step error recursion (Eq. 804)**:
given `m_{t+1} = (1 - β) • (m_t + δ_{t+1}) + β • g_{t+1}`, `e_t = m_t - ∇f(x_t)`,
`ξ̄_{t+1} = g_{t+1} - ∇f(x_{t+1})`, and `Ψ̄_{t+1} = δ_{t+1} - (∇f(x_{t+1}) - ∇f(x_t))`,
we have `e_{t+1} = (1 - β) • e_t + β • ξ̄_{t+1} + (1 - β) • Ψ̄_{t+1}`. -/
theorem error_recursion_step (β : ℝ) (m_t m_next g_next δ_next grad_t grad_next : E) :
    m_next - grad_next =
      (1 - β) • (m_t - grad_t) + β • (g_next - grad_next) +
        (1 - β) • (δ_next - (grad_next - grad_t)) +
        (m_next - ((1 - β) • (m_t + δ_next) + β • g_next)) := by
  module

/-- **Exact unrolling of the momentum error recursion (Eq. 810)**:
if `e (k + 1) = (1 - β) • e k + β • ξ (k + 1) + (1 - β) • Ψ (k + 1)` for all `k`, then
`e t` decomposes into initialization, gradient noise, and correction noise sums. -/
theorem error_recursion_unroll {β : ℝ} {e ξ Ψ : ℕ → E}
    (hstep : ∀ k : ℕ, e (k + 1) = (1 - β) • e k + β • ξ (k + 1) + (1 - β) • Ψ (k + 1))
    (t : ℕ) :
    e t = ((1 - β) ^ t) • e 0 +
      ∑ j ∈ Finset.range t, (β * (1 - β) ^ (t - 1 - j)) • ξ (j + 1) +
      ∑ j ∈ Finset.range t, ((1 - β) ^ (t - j)) • Ψ (j + 1) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [hstep k, ih]
    have hinit : (1 - β) • ((1 - β) ^ k • e 0) = (1 - β) ^ (k + 1) • e 0 := by
      rw [smul_smul, pow_succ']
    have hgrad : (1 - β) • ∑ j ∈ Finset.range k, (β * (1 - β) ^ (k - 1 - j)) • ξ (j + 1) +
        β • ξ (k + 1) =
        ∑ j ∈ Finset.range (k + 1), (β * (1 - β) ^ (k - j)) • ξ (j + 1) := by
      rw [Finset.sum_range_succ, Finset.smul_sum, Nat.sub_self, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.1 hj
      rw [smul_smul, show k - j = (k - 1 - j) + 1 by omega, pow_succ']
      congr 1; ring
    have hcorr : (1 - β) • ∑ j ∈ Finset.range k, ((1 - β) ^ (k - j)) • Ψ (j + 1) +
        (1 - β) • Ψ (k + 1) =
        ∑ j ∈ Finset.range (k + 1), ((1 - β) ^ (k + 1 - j)) • Ψ (j + 1) := by
      rw [Finset.sum_range_succ, Finset.smul_sum, Nat.add_sub_cancel_left, pow_one]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.1 hj
      rw [smul_smul, show k + 1 - j = (k - j) + 1 by omega, pow_succ']
    simp only [Nat.add_sub_cancel]
    calc
      (1 - β) • ((1 - β) ^ k • e 0 +
          ∑ j ∈ Finset.range k, (β * (1 - β) ^ (k - 1 - j)) • ξ (j + 1) +
          ∑ j ∈ Finset.range k, ((1 - β) ^ (k - j)) • Ψ (j + 1)) +
          β • ξ (k + 1) + (1 - β) • Ψ (k + 1) =
          (1 - β) • ((1 - β) ^ k • e 0) +
            ((1 - β) • ∑ j ∈ Finset.range k, (β * (1 - β) ^ (k - 1 - j)) • ξ (j + 1) +
              β • ξ (k + 1)) +
            ((1 - β) • ∑ j ∈ Finset.range k, ((1 - β) ^ (k - j)) • Ψ (j + 1) +
              (1 - β) • Ψ (k + 1)) := by
        simp only [smul_add]; abel
      _ = (1 - β) ^ (k + 1) • e 0 +
            ∑ j ∈ Finset.range (k + 1), (β * (1 - β) ^ (k - j)) • ξ (j + 1) +
            ∑ j ∈ Finset.range (k + 1), ((1 - β) ^ (k + 1 - j)) • Ψ (j + 1) := by
        rw [hinit, hgrad, hcorr]

end ErrorUnrolling

/-! ### Geometric series, discrete convolution & batched martingale bounds -/

section GeometricAndBatchBounds

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Geometric series bound `∑ k ∈ range n, a ^ k ≤ 1 / (1 - a)` for `0 ≤ a < 1`. -/
theorem geom_sum_le_inv_one_sub {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, a ^ k ≤ 1 / (1 - a) := by
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  rw [geom_sum_eq ha1.ne]
  have hnum : a ^ n - 1 ≤ 0 := sub_nonpos.2 (pow_le_one₀ ha0 ha1.le)
  have hrew : (a ^ n - 1) / (a - 1) = (1 - a ^ n) / (1 - a) := by
    have : a - 1 = -(1 - a) := by ring
    rw [this, div_neg, ← neg_div, neg_sub]
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg ha0 n]) h1a.le

/-- Bernoulli-powered geometric sum bound `∑ j ∈ range n, ((1 - β) ^ (n - 1 - j)) ^ r ≤ 1 / β`
and `∑ j ∈ range n, ((1 - β) ^ (n - j)) ^ r ≤ 1 / β` for `0 < β ≤ 1` and `1 ≤ r`. -/
theorem geom_sum_rpow_le_inv_beta {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hr : 1 ≤ r) (n : ℕ) :
    (∑ j ∈ Finset.range n, ((1 - β) ^ (n - 1 - j)) ^ r ≤ 1 / β) ∧
      (∑ j ∈ Finset.range n, ((1 - β) ^ (n - j)) ^ r ≤ 1 / β) := by
  have h1β0 : 0 ≤ 1 - β := sub_nonneg.2 hβ1
  have h1β1 : 1 - β < 1 := by linarith
  set a : ℝ := (1 - β) ^ r
  have ha0 : 0 ≤ a := Real.rpow_nonneg h1β0 r
  have ha_le : a ≤ 1 - β := Real.rpow_le_self_of_le_one h1β0 h1β1.le hr
  have ha1 : a < 1 := lt_of_le_of_lt ha_le h1β1
  have hinv : 1 / (1 - a) ≤ 1 / β :=
    one_div_le_one_div_of_le hβ0 (by linarith)
  have hpow_comm : ∀ m : ℕ, ((1 - β) ^ m) ^ r = a ^ m := fun m ↦ by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1β0, mul_comm, Real.rpow_mul h1β0, Real.rpow_natCast]
  have hsum_ak : ∑ k ∈ Finset.range n, a ^ k ≤ 1 / β :=
    (geom_sum_le_inv_one_sub ha0 ha1 n).trans hinv
  refine ⟨?_, ?_⟩
  · have hrew : ∑ j ∈ Finset.range n, ((1 - β) ^ (n - 1 - j)) ^ r =
        ∑ k ∈ Finset.range n, a ^ k := by
      simp_rw [hpow_comm]
      exact Finset.sum_range_reflect (fun k ↦ a ^ k) n
    rw [hrew]; exact hsum_ak
  · have hle_each : ∀ j ∈ Finset.range n,
        ((1 - β) ^ (n - j)) ^ r ≤ ((1 - β) ^ (n - 1 - j)) ^ r := by
      intro j hj
      rw [hpow_comm, hpow_comm]
      have hjn : j < n := Finset.mem_range.1 hj
      exact pow_le_pow_of_le_one ha0 ha1.le (by omega)
    have hrew : ∑ j ∈ Finset.range n, ((1 - β) ^ (n - 1 - j)) ^ r =
        ∑ k ∈ Finset.range n, a ^ k := by
      simp_rw [hpow_comm]
      exact Finset.sum_range_reflect (fun k ↦ a ^ k) n
    exact (Finset.sum_le_sum hle_each).trans (hrew ▸ hsum_ak)

/-- **Discrete convolution bound (Eq. 866)**:
for `0 < β ≤ 1` and nonnegative `G : ℕ → ℝ`,
`∑ t ∈ range T, ∑ j ∈ range (t + 1), (1 - β) ^ (t - j) * G (j + 1) ≤`
`  (1 / β) * ∑ j ∈ range T, G (j + 1)`. -/
theorem double_geom_sum_le_inv_mul {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {G : ℕ → ℝ} (hG : ∀ j, 0 ≤ G j) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * G (j + 1) ≤
      (1 / β) * ∑ j ∈ Finset.range T, G (j + 1) := by
  have h1β0 : 0 ≤ 1 - β := sub_nonneg.2 hβ1
  have h1β1 : 1 - β < 1 := by linarith
  have hswap : ∀ N : ℕ,
      ∑ t ∈ Finset.range N, ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * G (j + 1) =
      ∑ j ∈ Finset.range N, (∑ t ∈ Finset.Ico j N, (1 - β) ^ (t - j)) * G (j + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Nat.Ico_succ_singleton, Finset.sum_singleton, ih, ← add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ n := Nat.le_of_lt (Finset.mem_range.1 hj)
      rw [Nat.Ico_succ_right_eq_insert_Ico hj_le,
        Finset.sum_insert (by simp : n ∉ Finset.Ico j n)]
      ring
  rw [hswap T, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjT : j < T := Finset.mem_range.1 hj
  refine mul_le_mul_of_nonneg_right ?_ (hG (j + 1))
  have hshift : ∑ t ∈ Finset.Ico j T, (1 - β) ^ (t - j) =
      ∑ k ∈ Finset.range (T - j), (1 - β) ^ k := by
    refine Finset.sum_nbij' (fun t ↦ t - j) (fun k ↦ j + k) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro t ht; simp only [Finset.mem_Ico] at ht; simp only [Finset.mem_range]; omega
    · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico]; omega
    · intro t ht; simp only [Finset.mem_Ico] at ht; omega
    · intro k _; omega
  rw [hshift]
  simpa using geom_sum_le_inv_one_sub h1β0 h1β1 (T - j)

omit [CompleteSpace E] in
/-- Scaled batch martingale sum identity, `r`-th power integrability, and sum-of-moments bound. -/
private lemma batched_mean_martingale_prep {P : Measure Ω}
    {r V : ℝ} {B : ℕ} (hB : 1 ≤ B) {ζ : ℕ → Ω → E}
    (hζ_int : ∀ i < B, Integrable (fun ω ↦ ‖ζ i ω‖ ^ r) P)
    (hζ_bound : ∀ i < B, ∫ ω, ‖ζ i ω‖ ^ r ∂P ≤ V) :
    let Y : ℕ → Ω → E := fun i ω ↦ if i < B then (1 / (B : ℝ)) • ζ i ω else 0
    (∀ ω, MeasureTheory.martingaleSum Y B ω = (1 / (B : ℝ)) • ∑ i ∈ Finset.range B, ζ i ω) ∧
      (∀ i < B, Integrable (fun ω ↦ ‖Y i ω‖ ^ r) P) ∧
      ∑ i ∈ Finset.range B, ∫ ω, ‖Y i ω‖ ^ r ∂P ≤ (B : ℝ) ^ (1 - r) * V := by
  intro Y; have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (by omega)
  have hrew : ∀ i < B, (fun ω ↦ ‖Y i ω‖ ^ r) = fun ω ↦ (1 / (B : ℝ)) ^ r * ‖ζ i ω‖ ^ r := fun i hi ↦
    funext fun ω ↦ by
      simp only [Y, hi, ↓reduceIte, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hBpos.le)]
      exact Real.mul_rpow (one_div_nonneg.2 hBpos.le) (norm_nonneg _)
  refine ⟨fun ω ↦ by
      rw [MeasureTheory.martingaleSum_def, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [Y, Finset.mem_range.1 hi],
    fun i hi ↦ (hrew i hi) ▸ (hζ_int i hi).const_mul _,
    (Finset.sum_le_sum (g := fun _ ↦ (1 / (B : ℝ)) ^ r * V) fun i hi ↦ by
      rw [hrew i (Finset.mem_range.1 hi), integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hζ_bound i (Finset.mem_range.1 hi)) (by positivity)).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div, Real.inv_rpow hBpos.le,
        sub_eq_add_neg, Real.rpow_add hBpos, Real.rpow_one, Real.rpow_neg hBpos.le]; ring)⟩

/-- **Batched martingale-difference moment bound (Eq. 817)**:
for `B ≥ 1` and a martingale-difference batch `ζ_0, …, ζ_{B-1}` with `∫ ‖ζ_i‖^r ≤ V`,
`∫ ω, ‖(1 / (B : ℝ)) • ∑ i ∈ range B, ζ i ω‖ ^ r ∂P ≤ 2 ^ (2 - r) * (B : ℝ) ^ (1 - r) * V`. -/
theorem batched_mean_martingale_rpow_le {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ mΩ} {r V : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) {B : ℕ} (hB : 1 ≤ B) {ζ : ℕ → Ω → E}
    (hζ_md : MeasureTheory.IsMartingaleDifference
      (fun i ω ↦ if i < B then (1 / (B : ℝ)) • ζ i ω else 0) 𝒢 P)
    (hζ_int : ∀ i < B, Integrable (fun ω ↦ ‖ζ i ω‖ ^ r) P)
    (hζ_bound : ∀ i < B, ∫ ω, ‖ζ i ω‖ ^ r ∂P ≤ V) :
    ∫ ω, ‖(1 / (B : ℝ)) • ∑ i ∈ Finset.range B, ζ i ω‖ ^ r ∂P ≤
      (2 : ℝ) ^ (2 - r) * (B : ℝ) ^ (1 - r) * V := by
  obtain ⟨hsum_eq, hY_int, hsum_bound⟩ := batched_mean_martingale_prep hB hζ_int hζ_bound
  have hvbe := vonBahrEsseen_hilbert hζ_md hr1 hr2 hY_int
  simp_rw [hsum_eq] at hvbe
  exact hvbe.trans ((mul_le_mul_of_nonneg_left hsum_bound (by positivity)).trans_eq (by ring))

/-- **Batched martingale-difference first-moment bound**:
for `1 < r ≤ 2`, `B ≥ 1`, and a martingale-difference batch `ζ_0, …, ζ_{B-1}` with `∫ ‖ζ_i‖^r ≤ V`,
`∫ ω, ‖(1 / B) • ∑ i ∈ range B, ζ i ω‖ ∂P ≤ 2 ^ (2 / r - 1) / B ^ (1 - 1 / r) * V ^ (1 / r)`. -/
theorem batched_mean_martingale_norm_le {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ mΩ} {r V : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) {B : ℕ} (hB : 1 ≤ B) {ζ : ℕ → Ω → E}
    (hζ_md : MeasureTheory.IsMartingaleDifference
      (fun i ω ↦ if i < B then (1 / (B : ℝ)) • ζ i ω else 0) 𝒢 P)
    (hζ_int : ∀ i < B, Integrable (fun ω ↦ ‖ζ i ω‖ ^ r) P)
    (hζ_bound : ∀ i < B, ∫ ω, ‖ζ i ω‖ ^ r ∂P ≤ V) :
    ∫ ω, ‖(1 / (B : ℝ)) • ∑ i ∈ Finset.range B, ζ i ω‖ ∂P ≤
      (2 : ℝ) ^ (2 / r - 1) / (B : ℝ) ^ (1 - 1 / r) * V ^ (1 / r) := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (by omega)
  have hV : 0 ≤ V :=
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r).trans (hζ_bound 0 (by omega))
  obtain ⟨hsum_eq, hY_int, hsum_bound⟩ := batched_mean_martingale_prep hB hζ_int hζ_bound
  have hvbe := integral_norm_martingaleSum_le hζ_md hr1 hr2 hY_int
  simp_rw [hsum_eq] at hvbe
  refine (hvbe.trans (Real.rpow_le_rpow (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r))
    (mul_le_mul_of_nonneg_left hsum_bound (by positivity)) (one_div_nonneg.2 hr0.le))).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hV,
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hBpos.le,
    show (2 - r) * (1 / r) = 2 / r - 1 by field_simp [hr0.ne'],
    show (1 - r) * (1 / r) = -(1 - 1 / r) by field_simp [hr0.ne']; ring,
    Real.rpow_neg hBpos.le, div_eq_mul_inv]; ring

/-- **Mini-batch initial momentum error bound**: for `m₀ - g₀ = (1 / B_init) ∑_{i < B_init} ζ_i`
with centered martingale-difference noise satisfying `∫ ‖ζ_i‖^p ≤ σ_g^p + α_g^p G₀^p`
(`1 < p ≤ 2`), `∫ ‖m₀ - g₀‖ ≤ (2 ^ (2 / p - 1) / B_init ^ (1 - 1 / p)) * (σ_g + α_g * G₀)`. -/
theorem batched_init_momentum_error_le {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ mΩ} {p σ_g α_g G₀ : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hσg : 0 ≤ σ_g) (hαg : 0 ≤ α_g) (hG₀ : 0 ≤ G₀)
    {B_init : ℕ} (hB : 1 ≤ B_init) {m₀ g₀ : Ω → E} {ζ : ℕ → Ω → E}
    (hm0 : ∀ ω, m₀ ω - g₀ ω = (1 / (B_init : ℝ)) • ∑ i ∈ Finset.range B_init, ζ i ω)
    (hζ_md : MeasureTheory.IsMartingaleDifference
      (fun i ω ↦ if i < B_init then (1 / (B_init : ℝ)) • ζ i ω else 0) 𝒢 P)
    (hζ_int : ∀ i < B_init, Integrable (fun ω ↦ ‖ζ i ω‖ ^ p) P)
    (hζ_mom : ∀ i < B_init, ∫ ω, ‖ζ i ω‖ ^ p ∂P ≤ σ_g ^ p + α_g ^ p * G₀ ^ p) :
    ∫ ω, ‖m₀ ω - g₀ ω‖ ∂P ≤
      (2 : ℝ) ^ (2 / p - 1) / (B_init : ℝ) ^ (1 - 1 / p) * (σ_g + α_g * G₀) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  simp_rw [hm0]
  have hsub : (σ_g ^ p + α_g ^ p * G₀ ^ p) ^ (1 / p) ≤ σ_g + α_g * G₀ := by
    rw [← Real.mul_rpow hαg hG₀]
    simpa only [← Real.rpow_mul hσg, ← Real.rpow_mul (mul_nonneg hαg hG₀),
      mul_one_div_cancel hp0.ne', Real.rpow_one] using add_rpow_le_rpow_add_of_le_one
      (Real.rpow_nonneg hσg p) (Real.rpow_nonneg (mul_nonneg hαg hG₀) p) (one_div_pos.2 hp0)
      (by rw [one_div]; exact inv_le_one_of_one_le₀ hp1.le)
  exact (batched_mean_martingale_norm_le hp1 hp2 hB hζ_md hζ_int hζ_mom).trans
    (mul_le_mul_of_nonneg_left hsub (by positivity))

/-- **Initial batch-size suppression corollary**: when
`e₀ ≤ (2 ^ (2 / p - 1) / B_init ^ (1 - 1 / p)) * (σ_g + α_g * G₀)` and
`B_init ≥ (8 * κ * 2 ^ (2 / p - 1) * (σ_g + α_g * G₀) * η / (C_init_gap * β)) ^ (p / (p - 1))`,
the initialization term satisfies `(8 * κ * e₀) / (T * β) ≤ C_init_gap / (T * η)`. -/
theorem init_batch_size_suffices (C_init_gap : ℝ) {p κ σ_g α_g G₀ η β e₀ : ℝ}
    {B_init T : ℕ} (hp1 : 1 < p) (hκ : 0 ≤ κ) (hσg : 0 ≤ σ_g) (hαg : 0 ≤ α_g) (hG₀ : 0 ≤ G₀)
    (hη : 0 < η) (hβ : 0 < β) (hgap : 0 < C_init_gap) (hB : 1 ≤ B_init) (hT : 1 ≤ T)
    (he0 : e₀ ≤ (2 : ℝ) ^ (2 / p - 1) / (B_init : ℝ) ^ (1 - 1 / p) * (σ_g + α_g * G₀))
    (hB_large : (8 * κ * (2 : ℝ) ^ (2 / p - 1) * (σ_g + α_g * G₀) * η /
      (C_init_gap * β)) ^ (p / (p - 1)) ≤ (B_init : ℝ)) :
    (8 * κ * e₀) / ((T : ℝ) * β) ≤ C_init_gap / ((T : ℝ) * η) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hBp_pos : 0 < (B_init : ℝ) ^ (1 - 1 / p) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.2 (by omega)) _
  set R : ℝ := 8 * κ * (2 : ℝ) ^ (2 / p - 1) * (σ_g + α_g * G₀) * η / (C_init_gap * β)
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have hR_le : R ≤ (B_init : ℝ) ^ (1 - 1 / p) := by
    simpa only [← Real.rpow_mul hR_nn,
      show p / (p - 1) * (1 - 1 / p) = 1 by field_simp [hp0.ne', (sub_pos.2 hp1).ne'],
      Real.rpow_one] using Real.rpow_le_rpow (Real.rpow_nonneg hR_nn _) hB_large
      (sub_nonneg.2 ((div_le_one hp0).2 hp1.le))
  have hnum : 8 * κ * e₀ ≤ C_init_gap * β / η :=
    ((mul_le_mul_of_nonneg_left he0 (by positivity)).trans_eq
      (by dsimp [R]; field_simp [hgap.ne', hβ.ne', hη.ne', hBp_pos.ne'])).trans
      ((div_le_iff₀ hBp_pos).2
        ((mul_le_mul_of_nonneg_right hR_le (by positivity)).trans_eq (mul_comm _ _)))
  exact (div_le_div_of_nonneg_right hnum (mul_pos hTpos hβ).le).trans_eq
    (by field_simp [hTpos.ne', hβ.ne', hη.ne'])

end GeometricAndBatchBounds

/-! ### Momentum error and average error bounds (Lemma 4.6 / Lemmas C.2–C.3) -/

section MomentumErrorBounds

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Momentum Error Bound from Unconditional Moments (Lemma 4.6 / C.2)**:
combines the unrolled recursion (`error_recursion_unroll`), Hilbert-space von Bahr–Esseen
(`integral_norm_martingaleSum_le`), pointwise affine noise peeling
(`affine_noise_peeling_pointwise`), and geometric series bounds (`geom_sum_rpow_le_inv_beta`) to
bound `E[‖e_{t+1}‖_2]` from unconditional `(p, q)`-th moment bounds on `ξ_{j+1}` and `Ψ_{j+1}`. -/
theorem momentum_error_bound_of_moment_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β η σ_g α_g sigmaBarH alphaBarH C_δ p q : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η)
    (hσg : 0 ≤ σ_g) (hαg : 0 ≤ α_g) (hσh : 0 ≤ sigmaBarH) (hαh : 0 ≤ alphaBarH) (hCδ : 0 ≤ C_δ)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hq2 : q ≤ 2)
    {B : ℕ} (hB : 1 ≤ B) {t : ℕ}
    {e ξ Ψ : ℕ → Ω → E} {gNorm : ℕ → Ω → ℝ}
    (hstep : ∀ k ≤ t, ∀ ω,
      e (k + 1) ω = (1 - β) • e k ω + β • ξ (k + 1) ω + (1 - β) • Ψ (k + 1) ω)
    (he0_int : Integrable (fun ω ↦ ‖e 0 ω‖) P)
    (het1_int : Integrable (fun ω ↦ ‖e (t + 1) ω‖) P)
    (hξ_md : MeasureTheory.IsMartingaleDifference
      (fun j ω ↦ if j < t + 1 then (β * (1 - β) ^ (t - j)) • ξ (j + 1) ω else 0) ℱ P)
    (hΨ_md : MeasureTheory.IsMartingaleDifference
      (fun j ω ↦ if j < t + 1 then ((1 - β) ^ (t + 1 - j)) • Ψ (j + 1) ω else 0) ℱ P)
    (hξ_int : ∀ j < t + 1, Integrable (fun ω ↦ ‖ξ (j + 1) ω‖ ^ p) P)
    (hΨ_int : ∀ j < t + 1, Integrable (fun ω ↦ ‖Ψ (j + 1) ω‖ ^ q) P)
    (hg_nn : ∀ j < t + 1, ∀ ω, 0 ≤ gNorm (j + 1) ω)
    (hξ_mom : ∀ j < t + 1,
      ∫ ω, ‖ξ (j + 1) ω‖ ^ p ∂P ≤
        (2 : ℝ) ^ (2 - p) * (B : ℝ) ^ (1 - p) * (σ_g ^ p + α_g ^ p * ∫ ω, gNorm (j + 1) ω ^ p ∂P))
    (hΨ_mom : ∀ j < t + 1,
      ∫ ω, ‖Ψ (j + 1) ω‖ ^ q ∂P ≤
        (2 : ℝ) ^ (2 - q) * (B : ℝ) ^ (1 - q) *
          (C_δ ^ q * η ^ q * (sigmaBarH ^ q + alphaBarH ^ q * ∫ ω, gNorm (j + 1) ω ^ q ∂P))) :
    ∫ ω, ‖e (t + 1) ω‖ ∂P ≤
      (1 - β) ^ (t + 1) * ∫ ω, ‖e 0 ω‖ ∂P +
        4 * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
        4 * β * α_g / (B : ℝ) ^ ((p - 1) / p) *
          ∑ j ∈ Finset.range (t + 1),
            (1 - β) ^ (t - j) * (∫ ω, gNorm (j + 1) ω ^ p ∂P) ^ (1 / p) +
        4 * (1 - β) * η * β ^ (-(1 / q)) * C_δ / (B : ℝ) ^ ((q - 1) / q) * sigmaBarH +
        4 * (1 - β) * η * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q) *
          ∑ j ∈ Finset.range (t + 1),
            (1 - β) ^ (t - j) * (∫ ω, gNorm (j + 1) ω ^ q ∂P) ^ (1 / q) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have h1β0 : 0 ≤ 1 - β := sub_nonneg.2 hβ1
  have h1β1 : 1 - β < 1 := by linarith
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  -- Local sequence extending `hstep` beyond `t` for `error_recursion_unroll`
  let e' : ℕ → Ω → E := Nat.rec (e 0) fun k prev ω ↦
    if k ≤ t then e (k + 1) ω else (1 - β) • prev ω + β • ξ (k + 1) ω + (1 - β) • Ψ (k + 1) ω
  have he'_eq : ∀ k ≤ t + 1, e' k = e k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ j _ =>
      ext ω
      dsimp [e']
      simp [Nat.le_of_succ_le_succ hk]
  have he'_step : ∀ k ω,
      e' (k + 1) ω = (1 - β) • e' k ω + β • ξ (k + 1) ω + (1 - β) • Ψ (k + 1) ω := by
    intro k ω
    have hrec : e' (k + 1) ω =
        if k ≤ t then e (k + 1) ω else (1 - β) • e' k ω + β • ξ (k + 1) ω + (1 - β) • Ψ (k + 1) ω :=
      rfl
    rw [hrec]
    split_ifs with hkt
    · rw [he'_eq k (Nat.le_succ_of_le hkt)]
      exact hstep k hkt ω
    · rfl
  let Xgrad : ℕ → Ω → E := fun j ω ↦
    if j < t + 1 then (β * (1 - β) ^ (t - j)) • ξ (j + 1) ω else 0
  let Xcorr : ℕ → Ω → E := fun j ω ↦
    if j < t + 1 then ((1 - β) ^ (t + 1 - j)) • Ψ (j + 1) ω else 0
  have hunroll : ∀ ω, e (t + 1) ω =
      ((1 - β) ^ (t + 1)) • e 0 ω +
        MeasureTheory.martingaleSum Xgrad (t + 1) ω +
        MeasureTheory.martingaleSum Xcorr (t + 1) ω := by
    intro ω
    have hunroll' := error_recursion_unroll
      (e := fun k ↦ e' k ω) (ξ := fun k ↦ ξ k ω) (Ψ := fun k ↦ Ψ k ω)
      (fun k ↦ he'_step k ω) (t + 1)
    have he'0 : e' 0 ω = e 0 ω := rfl
    have he't1 : e' (t + 1) ω = e (t + 1) ω := by rw [he'_eq (t + 1) le_rfl]
    rw [he't1, he'0] at hunroll'
    rw [hunroll']
    simp only [Nat.add_sub_cancel, MeasureTheory.martingaleSum_def]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : j < t + 1 := Finset.mem_range.1 hj
      simp only [Xgrad, hj1, ↓reduceIte]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : j < t + 1 := Finset.mem_range.1 hj
      simp only [Xcorr, hj1, ↓reduceIte]
  -- Integrability of the two martingale sums
  have hXgrad_rpow_int : ∀ j < t + 1, Integrable (fun ω ↦ ‖Xgrad j ω‖ ^ p) P := by
    intro j hj
    have hrew : (fun ω ↦ ‖Xgrad j ω‖ ^ p) =
        fun ω ↦ (β * (1 - β) ^ (t - j)) ^ p * ‖ξ (j + 1) ω‖ ^ p := by
      ext ω
      have hc : 0 ≤ β * (1 - β) ^ (t - j) := mul_nonneg hβ0.le (pow_nonneg h1β0 _)
      simp only [Xgrad, hj, ↓reduceIte, norm_smul, Real.norm_of_nonneg hc]
      exact Real.mul_rpow hc (norm_nonneg _)
    rw [hrew]
    exact (hξ_int j hj).const_mul _
  have hXcorr_rpow_int : ∀ j < t + 1, Integrable (fun ω ↦ ‖Xcorr j ω‖ ^ q) P := by
    intro j hj
    have hrew : (fun ω ↦ ‖Xcorr j ω‖ ^ q) =
        fun ω ↦ ((1 - β) ^ (t + 1 - j)) ^ q * ‖Ψ (j + 1) ω‖ ^ q := by
      ext ω
      have hc : 0 ≤ (1 - β) ^ (t + 1 - j) := pow_nonneg h1β0 _
      simp only [Xcorr, hj, ↓reduceIte, norm_smul, Real.norm_of_nonneg hc]
      exact Real.mul_rpow hc (norm_nonneg _)
    rw [hrew]
    exact (hΨ_int j hj).const_mul _
  have hint_msum_rpow : ∀ {X : ℕ → Ω → E} {r : ℝ}, 1 < r →
      (∀ n, StronglyMeasurable (MeasureTheory.martingaleSum X n)) →
      (∀ k < t + 1, Integrable (fun ω ↦ ‖X k ω‖ ^ r) P) →
      Integrable (fun ω ↦ ‖MeasureTheory.martingaleSum X (t + 1) ω‖ ^ r) P := by
    intro X r hr1 hsm_msum hintX
    have hr0 : 0 < r := zero_lt_one.trans hr1
    suffices haux : ∀ n ≤ t + 1,
        Integrable (fun ω ↦ ‖MeasureTheory.martingaleSum X n ω‖ ^ r) P from haux (t + 1) le_rfl
    intro n hn
    induction n with
    | zero =>
      simp [MeasureTheory.martingaleSum_zero, Real.zero_rpow hr0.ne']
    | succ k ih =>
      have ih' := ih (Nat.le_of_succ_le hn)
      have hXk := hintX k (Nat.lt_of_succ_le hn)
      have hsm : StronglyMeasurable (fun ω ↦ ‖MeasureTheory.martingaleSum X (k + 1) ω‖ ^ r) :=
        (Real.continuous_rpow_const hr0.le).comp_stronglyMeasurable (hsm_msum (k + 1)).norm
      refine ((ih'.add hXk).const_mul ((2 : ℝ) ^ (r - 1))).mono' hsm.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r),
        MeasureTheory.martingaleSum_succ]
      calc
        ‖MeasureTheory.martingaleSum X k ω + X k ω‖ ^ r ≤
            (‖MeasureTheory.martingaleSum X k ω‖ + ‖X k ω‖) ^ r :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hr0.le
        _ ≤ (2 : ℝ) ^ (r - 1) * (‖MeasureTheory.martingaleSum X k ω‖ ^ r + ‖X k ω‖ ^ r) :=
          add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hr1.le
  have hMgrad_int : Integrable (fun ω ↦ ‖MeasureTheory.martingaleSum Xgrad (t + 1) ω‖) P := by
    have hSr := hint_msum_rpow hp1
      (fun n ↦ (hξ_md.martingale_martingaleSum.1 n).mono (ℱ.le n))
      hXgrad_rpow_int
    have hsm : StronglyMeasurable (fun ω ↦ ‖MeasureTheory.martingaleSum Xgrad (t + 1) ω‖) :=
      ((hξ_md.martingale_martingaleSum.1 (t + 1)).mono (ℱ.le (t + 1))).norm
    refine ((integrable_const (1 : ℝ)).add hSr).mono' hsm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _)]
    by_cases h1 : ‖MeasureTheory.martingaleSum Xgrad (t + 1) ω‖ ≤ 1
    · linarith [Real.rpow_nonneg (norm_nonneg (MeasureTheory.martingaleSum Xgrad (t + 1) ω)) p]
    · push Not at h1
      have hle := Real.rpow_le_rpow_of_exponent_le h1.le hp1.le
      rw [Real.rpow_one] at hle; linarith
  have hMcorr_int : Integrable (fun ω ↦ ‖MeasureTheory.martingaleSum Xcorr (t + 1) ω‖) P := by
    have hSr := hint_msum_rpow hq1
      (fun n ↦ (hΨ_md.martingale_martingaleSum.1 n).mono (ℱ.le n))
      hXcorr_rpow_int
    have hsm : StronglyMeasurable (fun ω ↦ ‖MeasureTheory.martingaleSum Xcorr (t + 1) ω‖) :=
      ((hΨ_md.martingale_martingaleSum.1 (t + 1)).mono (ℱ.le (t + 1))).norm
    refine ((integrable_const (1 : ℝ)).add hSr).mono' hsm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _)]
    by_cases h1 : ‖MeasureTheory.martingaleSum Xcorr (t + 1) ω‖ ≤ 1
    · linarith [Real.rpow_nonneg (norm_nonneg (MeasureTheory.martingaleSum Xcorr (t + 1) ω)) q]
    · push Not at h1
      have hle := Real.rpow_le_rpow_of_exponent_le h1.le hq1.le
      rw [Real.rpow_one] at hle; linarith
  -- Triangle inequality + integration
  have htri_int : ∫ ω, ‖e (t + 1) ω‖ ∂P ≤
      (1 - β) ^ (t + 1) * ∫ ω, ‖e 0 ω‖ ∂P +
        ∫ ω, ‖MeasureTheory.martingaleSum Xgrad (t + 1) ω‖ ∂P +
        ∫ ω, ‖MeasureTheory.martingaleSum Xcorr (t + 1) ω‖ ∂P := by
    have hpt : ∀ ω, ‖e (t + 1) ω‖ ≤
        (1 - β) ^ (t + 1) * ‖e 0 ω‖ +
          ‖MeasureTheory.martingaleSum Xgrad (t + 1) ω‖ +
          ‖MeasureTheory.martingaleSum Xcorr (t + 1) ω‖ := by
      intro ω
      rw [hunroll ω]
      have h1 := norm_add_le
        (((1 - β) ^ (t + 1)) • e 0 ω + MeasureTheory.martingaleSum Xgrad (t + 1) ω)
        (MeasureTheory.martingaleSum Xcorr (t + 1) ω)
      have h2 := norm_add_le (((1 - β) ^ (t + 1)) • e 0 ω)
        (MeasureTheory.martingaleSum Xgrad (t + 1) ω)
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg h1β0 _)] at h2
      linarith
    have h12_int : Integrable (fun ω ↦
        (1 - β) ^ (t + 1) * ‖e 0 ω‖ + ‖MeasureTheory.martingaleSum Xgrad (t + 1) ω‖) P :=
      (he0_int.const_mul ((1 - β) ^ (t + 1))).add hMgrad_int
    have hmono := integral_mono het1_int (h12_int.add hMcorr_int) hpt
    simp only [Pi.add_apply] at hmono
    rwa [integral_add h12_int hMcorr_int,
      integral_add (he0_int.const_mul _) hMgrad_int, integral_const_mul] at hmono
  -- Bound `∫ ‖M_{t,grad}‖` via `integral_norm_martingaleSum_le` + `affine_noise_peeling_pointwise`
  have hgrad_bound : ∫ ω, ‖MeasureTheory.martingaleSum Xgrad (t + 1) ω‖ ∂P ≤
      4 * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
        4 * β * α_g / (B : ℝ) ^ ((p - 1) / p) *
          ∑ j ∈ Finset.range (t + 1),
            (1 - β) ^ (t - j) * (∫ ω, gNorm (j + 1) ω ^ p ∂P) ^ (1 / p) := by
    have hvbe := integral_norm_martingaleSum_le hξ_md hp1 hp2 hXgrad_rpow_int
    let cg : ℕ → ℝ := fun j ↦ β * (1 - β) ^ (t - j)
    have hcg_nn : ∀ j < t + 1, 0 ≤ cg j := fun j _ ↦ mul_nonneg hβ0.le (pow_nonneg h1β0 _)
    let c' : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ ((2 - p) / p) * cg j
    have hc'_nn : ∀ j < t + 1, 0 ≤ c' j := fun j hj ↦ by dsimp [c']; positivity
    have hsum_rew : (2 : ℝ) ^ (2 - p) * ∑ j ∈ Finset.range (t + 1), ∫ ω, ‖Xgrad j ω‖ ^ p ∂P =
        ∑ j ∈ Finset.range (t + 1), c' j ^ p * ∫ ω, ‖ξ (j + 1) ω‖ ^ p ∂P := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : j < t + 1 := Finset.mem_range.1 hj
      have hrew : (fun ω ↦ ‖Xgrad j ω‖ ^ p) = fun ω ↦ cg j ^ p * ‖ξ (j + 1) ω‖ ^ p := by
        ext ω
        simp only [Xgrad, hj1, ↓reduceIte, norm_smul]
        rw [Real.norm_of_nonneg (hcg_nn j hj1)]
        exact Real.mul_rpow (hcg_nn j hj1) (norm_nonneg _)
      dsimp [c']
      rw [hrew, integral_const_mul,
        Real.mul_rpow (by positivity) (hcg_nn j hj1),
        ← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hp0.ne']
      ring
    rw [hsum_rew] at hvbe
    let σ' : ℝ := (2 : ℝ) ^ ((2 - p) / p) * (B : ℝ) ^ ((1 - p) / p) * σ_g
    let α' : ℝ := (2 : ℝ) ^ ((2 - p) / p) * (B : ℝ) ^ ((1 - p) / p) * α_g
    have hσ' : 0 ≤ σ' := by dsimp [σ']; positivity
    have hα' : 0 ≤ α' := by dsimp [α']; positivity
    let gp : ℕ → ℝ := fun j ↦ (∫ ω, gNorm (j + 1) ω ^ p ∂P) ^ (1 / p)
    have hgp_nn : ∀ j < t + 1, 0 ≤ gp j := fun j hj ↦
      Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (hg_nn j hj ω) p) _
    have hmom_le : ∀ j < t + 1,
        ∫ ω, ‖ξ (j + 1) ω‖ ^ p ∂P ≤ σ' ^ p + α' ^ p * gp j ^ p := by
      intro j hj
      have hgp_pow : gp j ^ p = ∫ ω, gNorm (j + 1) ω ^ p ∂P := by
        dsimp [gp]
        rw [← Real.rpow_mul (integral_nonneg fun ω ↦ Real.rpow_nonneg (hg_nn j hj ω) p),
          one_div_mul_cancel hp0.ne', Real.rpow_one]
      have hrew_rhs : (2 : ℝ) ^ (2 - p) * (B : ℝ) ^ (1 - p) *
            (σ_g ^ p + α_g ^ p * ∫ ω, gNorm (j + 1) ω ^ p ∂P) =
          σ' ^ p + α' ^ p * gp j ^ p := by
        rw [hgp_pow]
        dsimp [σ', α']
        rw [Real.mul_rpow (by positivity) hσg, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) hαg, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hp0.ne',
          ← Real.rpow_mul hBpos.le, div_mul_cancel₀ _ hp0.ne']
        ring
      exact (hξ_mom j hj).trans_eq hrew_rhs
    have hsum_dom : (∑ j ∈ Finset.range (t + 1), c' j ^ p * ∫ ω, ‖ξ (j + 1) ω‖ ^ p ∂P) ^ (1 / p) ≤
        (∑ j ∈ Finset.range (t + 1), c' j ^ p * (σ' ^ p + α' ^ p * gp j ^ p)) ^ (1 / p) := by
      refine Real.rpow_le_rpow
        (Finset.sum_nonneg fun j hj ↦ mul_nonneg
          (Real.rpow_nonneg (hc'_nn j (Finset.mem_range.1 hj)) p)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
        (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          (hmom_le j (Finset.mem_range.1 hj))
          (Real.rpow_nonneg (hc'_nn j (Finset.mem_range.1 hj)) p))
        (one_div_nonneg.2 hp0.le)
    have hpeel := affine_noise_peeling_pointwise hp1.le hσ' hα' hc'_nn hgp_nn
    have h2pow : (2 : ℝ) ^ ((2 - p) / p) * (2 : ℝ) ^ ((2 - p) / p) ≤ 4 := by
      rw [← Real.rpow_add zero_lt_two]
      have hexp : (2 - p) / p + (2 - p) / p ≤ 2 := by
        rw [← add_div, div_le_iff₀ hp0]
        linarith
      calc
        (2 : ℝ) ^ ((2 - p) / p + (2 - p) / p) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp
        _ = 4 := by norm_num
    have hB_inv : (B : ℝ) ^ ((1 - p) / p) = ((B : ℝ) ^ ((p - 1) / p))⁻¹ := by
      rw [← Real.rpow_neg hBpos.le]
      congr 1; ring
    have hgeom := (geom_sum_rpow_le_inv_beta hβ0 hβ1 hp1.le (t + 1)).1
    simp only [Nat.add_sub_cancel] at hgeom
    have hsum_c' : ∑ j ∈ Finset.range (t + 1), c' j ^ p ≤
        ((2 : ℝ) ^ ((2 - p) / p)) ^ p * β ^ (p - 1) := by
      calc
        ∑ j ∈ Finset.range (t + 1), c' j ^ p =
            ((2 : ℝ) ^ ((2 - p) / p)) ^ p * β ^ p *
              ∑ j ∈ Finset.range (t + 1), ((1 - β) ^ (t - j)) ^ p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj1 := Finset.mem_range.1 hj
          dsimp [c', cg]
          rw [Real.mul_rpow (by positivity) (hcg_nn j hj1),
            Real.mul_rpow hβ0.le (pow_nonneg h1β0 _)]
          ring
        _ ≤ ((2 : ℝ) ^ ((2 - p) / p)) ^ p * β ^ p * (1 / β) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = ((2 : ℝ) ^ ((2 - p) / p)) ^ p * β ^ (p - 1) := by
          rw [mul_assoc, one_div, show p - 1 = p + (-1 : ℝ) by ring,
            Real.rpow_add hβ0, Real.rpow_neg_one]
    have hfirst_peel : σ' * (∑ j ∈ Finset.range (t + 1), c' j ^ p) ^ (1 / p) ≤
        4 * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g := by
      have hrpow := Real.rpow_le_rpow
        (Finset.sum_nonneg fun j hj ↦ Real.rpow_nonneg (hc'_nn j (Finset.mem_range.1 hj)) p)
        hsum_c' (one_div_nonneg.2 hp0.le)
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one,
        ← Real.rpow_mul hβ0.le, show (p - 1) * (1 / p) = 1 - 1 / p by field_simp [hp0.ne']] at hrpow
      have hmul := mul_le_mul_of_nonneg_left hrpow hσ'
      have hcoeff : σ' * ((2 : ℝ) ^ ((2 - p) / p) * β ^ (1 - 1 / p)) =
          ((2 : ℝ) ^ ((2 - p) / p) * (2 : ℝ) ^ ((2 - p) / p)) *
            (β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g) := by
        dsimp [σ']; rw [hB_inv, div_eq_mul_inv]; ring
      rw [hcoeff] at hmul
      have h4 := mul_le_mul_of_nonneg_right h2pow (by positivity :
        0 ≤ β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g)
      exact hmul.trans (h4.trans_eq (by ring))
    have hsecond_peel : α' * ∑ j ∈ Finset.range (t + 1), c' j * gp j ≤
        4 * β * α_g / (B : ℝ) ^ ((p - 1) / p) *
          ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * gp j := by
      have hrew : α' * ∑ j ∈ Finset.range (t + 1), c' j * gp j =
          ((2 : ℝ) ^ ((2 - p) / p) * (2 : ℝ) ^ ((2 - p) / p)) *
            (β * α_g / (B : ℝ) ^ ((p - 1) / p) *
              ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * gp j) := by
        dsimp [α', c', cg]
        rw [hB_inv, div_eq_mul_inv, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hrew]
      have hsum_nn : 0 ≤ β * α_g / (B : ℝ) ^ ((p - 1) / p) *
          ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * gp j := by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj ↦ ?_)
        exact mul_nonneg (pow_nonneg h1β0 _) (hgp_nn j (Finset.mem_range.1 hj))
      have h4 := mul_le_mul_of_nonneg_right h2pow hsum_nn
      exact h4.trans_eq (by ring)
    change ∫ ω, ‖MeasureTheory.martingaleSum Xgrad (t + 1) ω‖ ∂P ≤ _ at hvbe
    dsimp only [gp] at hsecond_peel
    linarith [hvbe, hsum_dom, hpeel, hfirst_peel, hsecond_peel]
  -- Bound `∫ ‖M_{t,corr}‖` identically with exponent `q` and weights `d_j = (1 - β)^(t + 1 - j)`
  have hcorr_bound : ∫ ω, ‖MeasureTheory.martingaleSum Xcorr (t + 1) ω‖ ∂P ≤
      4 * (1 - β) * η * β ^ (-(1 / q)) * C_δ / (B : ℝ) ^ ((q - 1) / q) * sigmaBarH +
        4 * (1 - β) * η * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q) *
          ∑ j ∈ Finset.range (t + 1),
            (1 - β) ^ (t - j) * (∫ ω, gNorm (j + 1) ω ^ q ∂P) ^ (1 / q) := by
    have hvbe := integral_norm_martingaleSum_le hΨ_md hq1 hq2 hXcorr_rpow_int
    let ch : ℕ → ℝ := fun j ↦ (1 - β) ^ (t + 1 - j)
    have hch_nn : ∀ j < t + 1, 0 ≤ ch j := fun j _ ↦ pow_nonneg h1β0 _
    let c' : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ ((2 - q) / q) * ch j
    have hc'_nn : ∀ j < t + 1, 0 ≤ c' j := fun j hj ↦ by dsimp [c']; positivity
    have hsum_rew : (2 : ℝ) ^ (2 - q) * ∑ j ∈ Finset.range (t + 1), ∫ ω, ‖Xcorr j ω‖ ^ q ∂P =
        ∑ j ∈ Finset.range (t + 1), c' j ^ q * ∫ ω, ‖Ψ (j + 1) ω‖ ^ q ∂P := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : j < t + 1 := Finset.mem_range.1 hj
      have hrew : (fun ω ↦ ‖Xcorr j ω‖ ^ q) = fun ω ↦ ch j ^ q * ‖Ψ (j + 1) ω‖ ^ q := by
        ext ω
        simp only [Xcorr, hj1, ↓reduceIte, norm_smul]
        rw [Real.norm_of_nonneg (hch_nn j hj1)]
        exact Real.mul_rpow (hch_nn j hj1) (norm_nonneg _)
      dsimp [c']
      rw [hrew, integral_const_mul,
        Real.mul_rpow (by positivity) (hch_nn j hj1),
        ← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hq0.ne']
      ring
    rw [hsum_rew] at hvbe
    let σ' : ℝ := (2 : ℝ) ^ ((2 - q) / q) * (B : ℝ) ^ ((1 - q) / q) * (C_δ * η * sigmaBarH)
    let α' : ℝ := (2 : ℝ) ^ ((2 - q) / q) * (B : ℝ) ^ ((1 - q) / q) * (C_δ * η * alphaBarH)
    have hσ' : 0 ≤ σ' := by dsimp [σ']; positivity
    have hα' : 0 ≤ α' := by dsimp [α']; positivity
    let gq : ℕ → ℝ := fun j ↦ (∫ ω, gNorm (j + 1) ω ^ q ∂P) ^ (1 / q)
    have hgq_nn : ∀ j < t + 1, 0 ≤ gq j := fun j hj ↦
      Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (hg_nn j hj ω) q) _
    have hmom_le : ∀ j < t + 1,
        ∫ ω, ‖Ψ (j + 1) ω‖ ^ q ∂P ≤ σ' ^ q + α' ^ q * gq j ^ q := by
      intro j hj
      have hgq_pow : gq j ^ q = ∫ ω, gNorm (j + 1) ω ^ q ∂P := by
        dsimp [gq]
        rw [← Real.rpow_mul (integral_nonneg fun ω ↦ Real.rpow_nonneg (hg_nn j hj ω) q),
          one_div_mul_cancel hq0.ne', Real.rpow_one]
      have hrew_rhs : (2 : ℝ) ^ (2 - q) * (B : ℝ) ^ (1 - q) *
            (C_δ ^ q * η ^ q * (sigmaBarH ^ q + alphaBarH ^ q * ∫ ω, gNorm (j + 1) ω ^ q ∂P)) =
          σ' ^ q + α' ^ q * gq j ^ q := by
        rw [hgq_pow]
        dsimp [σ', α']
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (mul_nonneg hCδ hη.le) hσh,
          Real.mul_rpow hCδ hη.le,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (mul_nonneg hCδ hη.le) hαh,
          Real.mul_rpow hCδ hη.le,
          ← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hq0.ne',
          ← Real.rpow_mul hBpos.le, div_mul_cancel₀ _ hq0.ne']
        ring
      exact (hΨ_mom j hj).trans_eq hrew_rhs
    have hsum_dom : (∑ j ∈ Finset.range (t + 1), c' j ^ q * ∫ ω, ‖Ψ (j + 1) ω‖ ^ q ∂P) ^ (1 / q) ≤
        (∑ j ∈ Finset.range (t + 1), c' j ^ q * (σ' ^ q + α' ^ q * gq j ^ q)) ^ (1 / q) := by
      refine Real.rpow_le_rpow
        (Finset.sum_nonneg fun j hj ↦ mul_nonneg
          (Real.rpow_nonneg (hc'_nn j (Finset.mem_range.1 hj)) q)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q))
        (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          (hmom_le j (Finset.mem_range.1 hj))
          (Real.rpow_nonneg (hc'_nn j (Finset.mem_range.1 hj)) q))
        (one_div_nonneg.2 hq0.le)
    have hpeel := affine_noise_peeling_pointwise hq1.le hσ' hα' hc'_nn hgq_nn
    have h2pow : (2 : ℝ) ^ ((2 - q) / q) * (2 : ℝ) ^ ((2 - q) / q) ≤ 4 := by
      rw [← Real.rpow_add zero_lt_two]
      have hexp : (2 - q) / q + (2 - q) / q ≤ 2 := by
        rw [← add_div, div_le_iff₀ hq0]; linarith
      calc
        (2 : ℝ) ^ ((2 - q) / q + (2 - q) / q) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp
        _ = 4 := by norm_num
    have hB_inv : (B : ℝ) ^ ((1 - q) / q) = ((B : ℝ) ^ ((q - 1) / q))⁻¹ := by
      rw [← Real.rpow_neg hBpos.le]; congr 1; ring
    have hgeom := (geom_sum_rpow_le_inv_beta hβ0 hβ1 hq1.le (t + 1)).1
    simp only [Nat.add_sub_cancel] at hgeom
    have hch_eq : ∀ j < t + 1, ch j = (1 - β) * (1 - β) ^ (t - j) := fun j hj ↦ by
      dsimp [ch]
      rw [show t + 1 - j = (t - j) + 1 by omega, pow_succ']
    have hsum_c' : ∑ j ∈ Finset.range (t + 1), c' j ^ q ≤
        ((2 : ℝ) ^ ((2 - q) / q) * (1 - β)) ^ q * β ^ (-1 : ℝ) := by
      calc
        ∑ j ∈ Finset.range (t + 1), c' j ^ q =
            ((2 : ℝ) ^ ((2 - q) / q) * (1 - β)) ^ q *
              ∑ j ∈ Finset.range (t + 1), ((1 - β) ^ (t - j)) ^ q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj1 := Finset.mem_range.1 hj
          dsimp [c']
          rw [hch_eq j hj1, ← mul_assoc,
            Real.mul_rpow (mul_nonneg (by positivity) h1β0) (pow_nonneg h1β0 _)]
        _ ≤ ((2 : ℝ) ^ ((2 - q) / q) * (1 - β)) ^ q * (1 / β) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = ((2 : ℝ) ^ ((2 - q) / q) * (1 - β)) ^ q * β ^ (-1 : ℝ) := by
          rw [one_div, Real.rpow_neg_one]
    have hfirst_peel : σ' * (∑ j ∈ Finset.range (t + 1), c' j ^ q) ^ (1 / q) ≤
        4 * (1 - β) * η * β ^ (-(1 / q)) * C_δ / (B : ℝ) ^ ((q - 1) / q) * sigmaBarH := by
      have hrpow := Real.rpow_le_rpow
        (Finset.sum_nonneg fun j hj ↦ Real.rpow_nonneg (hc'_nn j (Finset.mem_range.1 hj)) q)
        hsum_c' (one_div_nonneg.2 hq0.le)
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one,
        ← Real.rpow_mul hβ0.le, show (-1 : ℝ) * (1 / q) = -(1 / q) by ring] at hrpow
      have hmul := mul_le_mul_of_nonneg_left hrpow hσ'
      have hcoeff : σ' * ((2 : ℝ) ^ ((2 - q) / q) * (1 - β) * β ^ (-(1 / q))) =
          ((2 : ℝ) ^ ((2 - q) / q) * (2 : ℝ) ^ ((2 - q) / q)) *
            ((1 - β) * η * β ^ (-(1 / q)) * C_δ / (B : ℝ) ^ ((q - 1) / q) * sigmaBarH) := by
        dsimp [σ']; rw [hB_inv, div_eq_mul_inv]; ring
      rw [hcoeff] at hmul
      have h4 := mul_le_mul_of_nonneg_right h2pow (by positivity :
        0 ≤ (1 - β) * η * β ^ (-(1 / q)) * C_δ / (B : ℝ) ^ ((q - 1) / q) * sigmaBarH)
      exact hmul.trans (h4.trans_eq (by ring))
    have hsecond_peel : α' * ∑ j ∈ Finset.range (t + 1), c' j * gq j ≤
        4 * (1 - β) * η * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q) *
          ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * gq j := by
      have hrew : α' * ∑ j ∈ Finset.range (t + 1), c' j * gq j =
          ((2 : ℝ) ^ ((2 - q) / q) * (2 : ℝ) ^ ((2 - q) / q)) *
            ((1 - β) * η * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q) *
              ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * gq j) := by
        dsimp [α', c']
        rw [hB_inv, div_eq_mul_inv, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hch_eq j (Finset.mem_range.1 hj)]
        ring
      rw [hrew]
      have hsum_nn : 0 ≤ (1 - β) * η * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q) *
          ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * gq j := by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj ↦ ?_)
        exact mul_nonneg (pow_nonneg h1β0 _) (hgq_nn j (Finset.mem_range.1 hj))
      have h4 := mul_le_mul_of_nonneg_right h2pow hsum_nn
      exact h4.trans_eq (by ring)
    change ∫ ω, ‖MeasureTheory.martingaleSum Xcorr (t + 1) ω‖ ∂P ≤ _ at hvbe
    dsimp only [gq] at hsecond_peel
    linarith [hvbe, hsum_dom, hpeel, hfirst_peel, hsecond_peel]
  linarith [htri_int, hgrad_bound, hcorr_bound]

private lemma condExp_affine_integral_le {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {X g : Ω → ℝ} {c a b : ℝ}
    (hg_int : Integrable g P)
    (hcond : P[X | m] ≤ᵐ[P] fun ω ↦ c * (a + b * g ω)) :
    ∫ ω, X ω ∂P ≤ c * (a + b * ∫ ω, g ω ∂P) := by
  rw [← integral_condExp hm]
  have hrhs_int : Integrable (fun ω ↦ c * (a + b * g ω)) P :=
    ((integrable_const a).add (hg_int.const_mul b)).const_mul c
  have hmono := integral_mono_ae integrable_condExp hrhs_int hcond
  have hrew : ∫ ω, c * (a + b * g ω) ∂P = c * (a + b * ∫ ω, g ω ∂P) := by
    rw [integral_const_mul, integral_add (integrable_const a) (hg_int.const_mul b),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  exact hmono.trans_eq hrew

/-- **Momentum Error Bound (Lemma 4.6 / C.2)**:
combines the unrolled recursion (`error_recursion_unroll`), Hilbert-space von Bahr–Esseen
(`integral_norm_martingaleSum_le`), pointwise affine noise peeling
(`affine_noise_peeling_pointwise`), and geometric series bounds (`geom_sum_rpow_le_inv_beta`) to
bound `E[‖e_{t+1}‖_2]` in terms of the `L^p` and `L^q` gradient norms
`(E[‖∇f(x_{j+1})‖_*^p])^(1/p)` and `(E[‖∇f(x_{j+1})‖_*^q])^(1/q)`. -/
theorem momentum_error_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β η σ_g α_g sigmaBarH alphaBarH C_δ p q : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η)
    (hσg : 0 ≤ σ_g) (hαg : 0 ≤ α_g) (hσh : 0 ≤ sigmaBarH) (hαh : 0 ≤ alphaBarH) (hCδ : 0 ≤ C_δ)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hq2 : q ≤ 2)
    {B : ℕ} (hB : 1 ≤ B) {t : ℕ}
    {e ξ Ψ : ℕ → Ω → E} {gNorm : ℕ → Ω → ℝ}
    (hstep : ∀ k ≤ t, ∀ ω,
      e (k + 1) ω = (1 - β) • e k ω + β • ξ (k + 1) ω + (1 - β) • Ψ (k + 1) ω)
    (he0_int : Integrable (fun ω ↦ ‖e 0 ω‖) P)
    (het1_int : Integrable (fun ω ↦ ‖e (t + 1) ω‖) P)
    (hξ_md : MeasureTheory.IsMartingaleDifference
      (fun j ω ↦ if j < t + 1 then (β * (1 - β) ^ (t - j)) • ξ (j + 1) ω else 0) ℱ P)
    (hΨ_md : MeasureTheory.IsMartingaleDifference
      (fun j ω ↦ if j < t + 1 then ((1 - β) ^ (t + 1 - j)) • Ψ (j + 1) ω else 0) ℱ P)
    (hξ_int : ∀ j < t + 1, Integrable (fun ω ↦ ‖ξ (j + 1) ω‖ ^ p) P)
    (hΨ_int : ∀ j < t + 1, Integrable (fun ω ↦ ‖Ψ (j + 1) ω‖ ^ q) P)
    (hg_nn : ∀ j < t + 1, ∀ ω, 0 ≤ gNorm (j + 1) ω)
    (hg_p_int : ∀ j < t + 1, Integrable (fun ω ↦ gNorm (j + 1) ω ^ p) P)
    (hg_q_int : ∀ j < t + 1, Integrable (fun ω ↦ gNorm (j + 1) ω ^ q) P)
    (hξ_cond : ∀ j < t + 1,
      P[(fun ω ↦ ‖ξ (j + 1) ω‖ ^ p) | ℱ j] ≤ᵐ[P]
        fun ω ↦ (2 : ℝ) ^ (2 - p) * (B : ℝ) ^ (1 - p) * (σ_g ^ p + α_g ^ p * gNorm (j + 1) ω ^ p))
    (hΨ_cond : ∀ j < t + 1,
      P[(fun ω ↦ ‖Ψ (j + 1) ω‖ ^ q) | ℱ j] ≤ᵐ[P]
        fun ω ↦ (2 : ℝ) ^ (2 - q) * (B : ℝ) ^ (1 - q) *
          (C_δ ^ q * η ^ q * (sigmaBarH ^ q + alphaBarH ^ q * gNorm (j + 1) ω ^ q))) :
    ∫ ω, ‖e (t + 1) ω‖ ∂P ≤
      (1 - β) ^ (t + 1) * ∫ ω, ‖e 0 ω‖ ∂P +
        4 * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
        4 * β * α_g / (B : ℝ) ^ ((p - 1) / p) *
          ∑ j ∈ Finset.range (t + 1),
            (1 - β) ^ (t - j) * (∫ ω, gNorm (j + 1) ω ^ p ∂P) ^ (1 / p) +
        4 * (1 - β) * η * β ^ (-(1 / q)) * C_δ / (B : ℝ) ^ ((q - 1) / q) * sigmaBarH +
        4 * (1 - β) * η * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q) *
          ∑ j ∈ Finset.range (t + 1),
            (1 - β) ^ (t - j) * (∫ ω, gNorm (j + 1) ω ^ q ∂P) ^ (1 / q) := by
  have hξ_mom : ∀ j < t + 1,
      ∫ ω, ‖ξ (j + 1) ω‖ ^ p ∂P ≤
        (2 : ℝ) ^ (2 - p) * (B : ℝ) ^ (1 - p) *
          (σ_g ^ p + α_g ^ p * ∫ ω, gNorm (j + 1) ω ^ p ∂P) :=
    fun j hj ↦ condExp_affine_integral_le (ℱ.le j) (hg_p_int j hj) (hξ_cond j hj)
  have hΨ_mom : ∀ j < t + 1,
      ∫ ω, ‖Ψ (j + 1) ω‖ ^ q ∂P ≤
        (2 : ℝ) ^ (2 - q) * (B : ℝ) ^ (1 - q) *
          (C_δ ^ q * η ^ q * (sigmaBarH ^ q + alphaBarH ^ q * ∫ ω, gNorm (j + 1) ω ^ q ∂P)) := by
    intro j hj
    have h := condExp_affine_integral_le (ℱ.le j) (hg_q_int j hj)
      ((hΨ_cond j hj).trans_eq (ae_of_all _ fun _ ↦ (mul_assoc _ _ _).symm))
    rwa [mul_assoc] at h
  exact momentum_error_bound_of_moment_le hβ0 hβ1 hη hσg hαg hσh hαh hCδ hp1 hp2 hq1 hq2 hB
    hstep he0_int het1_int hξ_md hΨ_md hξ_int hΨ_int hg_nn hξ_mom hΨ_mom

/-- **Average Error Bound (Coefficient-Generalized Form, Lemma C.3)**:
summing a stepwise error recursion with arbitrary non-negative noise prefactor `K_err` over
`t = 0, …, T - 1` (`1 ≤ T`) and applying `double_geom_sum_le_inv_mul` bounds
`(1 / T) ∑_{t < T} E[‖e_t‖_2]`. -/
theorem average_error_bound_of_coeff {K_err β η σ_g α_g sigmaBarH alphaBarH C_δ p q : ℝ}
    (hK_err : 0 ≤ K_err) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η)
    (hσg : 0 ≤ σ_g) (hαg : 0 ≤ α_g) (hσh : 0 ≤ sigmaBarH) (hαh : 0 ≤ alphaBarH)
    (hCδ : 0 ≤ C_δ) (hp1 : 1 < p) (hq1 : 1 < q)
    {B T : ℕ} (hB : 1 ≤ B) (hT : 1 ≤ T)
    {eNorm gNormExp : ℕ → ℝ}
    (he0 : 0 ≤ eNorm 0) (hg_nn : ∀ j, 0 ≤ gNormExp j)
    (hstep_bound : ∀ t < T - 1,
      eNorm (t + 1) ≤
        (1 - β) ^ (t + 1) * eNorm 0 +
          K_err * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
          K_err * β * α_g / (B : ℝ) ^ ((p - 1) / p) *
            ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * gNormExp (j + 1) +
          (1 - β) * (K_err * η * β ^ (-(1 / q)) * C_δ / (B : ℝ) ^ ((q - 1) / q) * sigmaBarH) +
          (1 - β) * (K_err * η * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q) *
            ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * gNormExp (j + 1))) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, eNorm t ≤
      eNorm 0 / (β * (T : ℝ)) +
        K_err * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
        K_err * α_g / (B : ℝ) ^ ((p - 1) / p) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, gNormExp t) +
        (1 - β) * (K_err * η * β ^ (-(1 / q)) * C_δ / (B : ℝ) ^ ((q - 1) / q) * sigmaBarH) +
        (1 - β) * (K_err * η * β⁻¹ * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, gNormExp t)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have h1β0 : 0 ≤ 1 - β := sub_nonneg.2 hβ1
  have h1β1 : 1 - β < 1 := by linarith
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  have hT_eq : T = (T - 1) + 1 := (Nat.sub_add_cancel hT).symm
  have hsplit_e : ∑ t ∈ Finset.range T, eNorm t =
      eNorm 0 + ∑ t ∈ Finset.range (T - 1), eNorm (t + 1) := by
    conv_lhs => rw [hT_eq, Finset.sum_range_succ']
    ring
  have hsum_step : ∑ t ∈ Finset.range (T - 1), eNorm (t + 1) ≤
      (∑ t ∈ Finset.range (T - 1), (1 - β) ^ (t + 1)) * eNorm 0 +
        ((T - 1 : ℕ) : ℝ) * (K_err * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
          (1 - β) * (K_err * η * β ^ (-(1 / q)) * C_δ / (B : ℝ) ^ ((q - 1) / q) * sigmaBarH)) +
        (K_err * β * α_g / (B : ℝ) ^ ((p - 1) / p) +
          (1 - β) * (K_err * η * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q))) *
          ∑ t ∈ Finset.range (T - 1),
            ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * gNormExp (j + 1) := by
    calc
      ∑ t ∈ Finset.range (T - 1), eNorm (t + 1) ≤
          ∑ t ∈ Finset.range (T - 1),
            ((1 - β) ^ (t + 1) * eNorm 0 +
              (K_err * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
                (1 - β) * (K_err * η * β ^ (-(1 / q)) * C_δ /
                  (B : ℝ) ^ ((q - 1) / q) * sigmaBarH)) +
              (K_err * β * α_g / (B : ℝ) ^ ((p - 1) / p) +
                (1 - β) * (K_err * η * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q))) *
                ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * gNormExp (j + 1)) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        linarith [hstep_bound t (Finset.mem_range.1 ht)]
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
  have hinit_sum : eNorm 0 + (∑ t ∈ Finset.range (T - 1), (1 - β) ^ (t + 1)) * eNorm 0 ≤
      eNorm 0 / β := by
    have hgeom : 1 + ∑ t ∈ Finset.range (T - 1), (1 - β) ^ (t + 1) =
        ∑ t ∈ Finset.range T, (1 - β) ^ t := by
      conv_rhs => rw [hT_eq, Finset.sum_range_succ']
      ring
    have h1 := geom_sum_le_inv_one_sub h1β0 h1β1 T
    rw [sub_sub_cancel] at h1
    calc
      eNorm 0 + (∑ t ∈ Finset.range (T - 1), (1 - β) ^ (t + 1)) * eNorm 0 =
          (1 + ∑ t ∈ Finset.range (T - 1), (1 - β) ^ (t + 1)) * eNorm 0 := by ring
      _ = (∑ t ∈ Finset.range T, (1 - β) ^ t) * eNorm 0 := by rw [hgeom]
      _ ≤ (1 / β) * eNorm 0 := mul_le_mul_of_nonneg_right h1 he0
      _ = eNorm 0 / β := by ring
  have hconst_sum : ((T - 1 : ℕ) : ℝ) *
      (K_err * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
        (1 - β) * (K_err * η * β ^ (-(1 / q)) * C_δ / (B : ℝ) ^ ((q - 1) / q) * sigmaBarH)) ≤
      (T : ℝ) * (K_err * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
        (1 - β) * (K_err * η * β ^ (-(1 / q)) * C_δ / (B : ℝ) ^ ((q - 1) / q) * sigmaBarH)) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact Nat.cast_le.2 (Nat.sub_le T 1)
  have hconv := double_geom_sum_le_inv_mul hβ0 hβ1 hg_nn (T - 1)
  have hsumG_le : ∑ j ∈ Finset.range (T - 1), gNormExp (j + 1) ≤
      ∑ t ∈ Finset.range T, gNormExp t := by
    have hrew : ∑ t ∈ Finset.range T, gNormExp t =
        gNormExp 0 + ∑ j ∈ Finset.range (T - 1), gNormExp (j + 1) := by
      conv_lhs => rw [hT_eq, Finset.sum_range_succ']
      ring
    linarith [hg_nn 0]
  have haff_sum :
      (K_err * β * α_g / (B : ℝ) ^ ((p - 1) / p) +
        (1 - β) * (K_err * η * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q))) *
        ∑ t ∈ Finset.range (T - 1),
          ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * gNormExp (j + 1) ≤
      (K_err * α_g / (B : ℝ) ^ ((p - 1) / p) +
        (1 - β) * (K_err * η * β⁻¹ * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q))) *
        ∑ t ∈ Finset.range T, gNormExp t := by
    have hconv' : ∑ t ∈ Finset.range (T - 1),
          ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * gNormExp (j + 1) ≤
        (1 / β) * ∑ t ∈ Finset.range T, gNormExp t :=
      hconv.trans (mul_le_mul_of_nonneg_left hsumG_le (one_div_nonneg.2 hβ0.le))
    have h1 := mul_le_mul_of_nonneg_left hconv'
      (by positivity : 0 ≤ K_err * β * α_g / (B : ℝ) ^ ((p - 1) / p) +
        (1 - β) * (K_err * η * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q)))
    have hcoeff : (K_err * β * α_g / (B : ℝ) ^ ((p - 1) / p) +
          (1 - β) * (K_err * η * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q))) * (1 / β) =
        K_err * α_g / (B : ℝ) ^ ((p - 1) / p) +
          (1 - β) * (K_err * η * β⁻¹ * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q)) := by
      field_simp [hβ0.ne']
    rw [← mul_assoc, hcoeff] at h1
    exact h1
  have htot : ∑ t ∈ Finset.range T, eNorm t ≤
      eNorm 0 / β +
        (T : ℝ) * (K_err * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
          (1 - β) * (K_err * η * β ^ (-(1 / q)) * C_δ / (B : ℝ) ^ ((q - 1) / q) * sigmaBarH)) +
        (K_err * α_g / (B : ℝ) ^ ((p - 1) / p) +
          (1 - β) * (K_err * η * β⁻¹ * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q))) *
          ∑ t ∈ Finset.range T, gNormExp t := by
    linarith [hsplit_e, hsum_step, hinit_sum, hconst_sum, haff_sum]
  have hdiv := mul_le_mul_of_nonneg_left htot (one_div_nonneg.2 hTpos.le)
  have hrew_rhs : (1 / (T : ℝ)) * (eNorm 0 / β +
        (T : ℝ) * (K_err * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
          (1 - β) * (K_err * η * β ^ (-(1 / q)) * C_δ / (B : ℝ) ^ ((q - 1) / q) * sigmaBarH)) +
        (K_err * α_g / (B : ℝ) ^ ((p - 1) / p) +
          (1 - β) * (K_err * η * β⁻¹ * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q))) *
          ∑ t ∈ Finset.range T, gNormExp t) =
      eNorm 0 / (β * (T : ℝ)) +
        K_err * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
        K_err * α_g / (B : ℝ) ^ ((p - 1) / p) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, gNormExp t) +
        (1 - β) * (K_err * η * β ^ (-(1 / q)) * C_δ / (B : ℝ) ^ ((q - 1) / q) * sigmaBarH) +
        (1 - β) * (K_err * η * β⁻¹ * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, gNormExp t)) := by
    field_simp [hβ0.ne', hTpos.ne']
    ring
  linarith [hdiv, hrew_rhs]

/-- **Average Error Bound (Lemma C.3)**:
summing `momentum_error_bound` over `t = 0, …, T - 1` (`1 ≤ T`) and applying
`double_geom_sum_le_inv_mul` bounds `(1 / T) ∑_{t < T} E[‖e_t‖_2]`. -/
theorem average_error_bound {β η σ_g α_g sigmaBarH alphaBarH C_δ p q : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η)
    (hσg : 0 ≤ σ_g) (hαg : 0 ≤ α_g) (hσh : 0 ≤ sigmaBarH) (hαh : 0 ≤ alphaBarH) (hCδ : 0 ≤ C_δ)
    (hp1 : 1 < p) (hq1 : 1 < q)
    {B T : ℕ} (hB : 1 ≤ B) (hT : 1 ≤ T)
    {eNorm gNormExp : ℕ → ℝ}
    (he0 : 0 ≤ eNorm 0) (hg_nn : ∀ j, 0 ≤ gNormExp j)
    (hstep_bound : ∀ t < T - 1,
      eNorm (t + 1) ≤
        (1 - β) ^ (t + 1) * eNorm 0 +
          4 * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
          4 * β * α_g / (B : ℝ) ^ ((p - 1) / p) *
            ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * gNormExp (j + 1) +
          4 * (1 - β) * η * β ^ (-(1 / q)) * C_δ / (B : ℝ) ^ ((q - 1) / q) * sigmaBarH +
          4 * (1 - β) * η * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q) *
            ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * gNormExp (j + 1)) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, eNorm t ≤
      eNorm 0 / (β * (T : ℝ)) +
        4 * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
        4 * α_g / (B : ℝ) ^ ((p - 1) / p) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, gNormExp t) +
        4 * (1 - β) * η * β ^ (-(1 / q)) * C_δ / (B : ℝ) ^ ((q - 1) / q) * sigmaBarH +
        4 * (1 - β) * η * β⁻¹ * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, gNormExp t) := by
  have ha := average_error_bound_of_coeff (by norm_num : (0 : ℝ) ≤ 4)
    hβ0 hβ1 hη hσg hαg hσh hαh hCδ hp1 hq1 hB hT he0 hg_nn
    (fun t ht ↦ (hstep_bound t ht).trans_eq (by ring))
  exact ha.trans_eq (by ring)

/-- **Batch-Resolved Momentum Error Bound from Unconditional Moments (Lemma 4.6 / C.2)**: sharp
form of `momentum_error_bound_of_moment_le` separating the
`B`-averaged HVP oracle variance from the single-step Stein discretization error (without pulling
an invalid `B^(1 - q)` factor outside the deterministic Hessian approximation error). -/
theorem momentum_error_bound_split_of_moment_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β η σ_g α_g sigmaEff alphaEff C_δ p q : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η)
    (hσg : 0 ≤ σ_g) (hαg : 0 ≤ α_g) (hσe : 0 ≤ sigmaEff) (hαe : 0 ≤ alphaEff) (hCδ : 0 ≤ C_δ)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hq2 : q ≤ 2)
    {B : ℕ} (hB : 1 ≤ B) {t : ℕ}
    {e ξ Ψ : ℕ → Ω → E} {gNorm : ℕ → Ω → ℝ}
    (hstep : ∀ k ≤ t, ∀ ω,
      e (k + 1) ω = (1 - β) • e k ω + β • ξ (k + 1) ω + (1 - β) • Ψ (k + 1) ω)
    (he0_int : Integrable (fun ω ↦ ‖e 0 ω‖) P)
    (het1_int : Integrable (fun ω ↦ ‖e (t + 1) ω‖) P)
    (hξ_md : MeasureTheory.IsMartingaleDifference
      (fun j ω ↦ if j < t + 1 then (β * (1 - β) ^ (t - j)) • ξ (j + 1) ω else 0) ℱ P)
    (hΨ_md : MeasureTheory.IsMartingaleDifference
      (fun j ω ↦ if j < t + 1 then ((1 - β) ^ (t + 1 - j)) • Ψ (j + 1) ω else 0) ℱ P)
    (hξ_int : ∀ j < t + 1, Integrable (fun ω ↦ ‖ξ (j + 1) ω‖ ^ p) P)
    (hΨ_int : ∀ j < t + 1, Integrable (fun ω ↦ ‖Ψ (j + 1) ω‖ ^ q) P)
    (hg_nn : ∀ j < t + 1, ∀ ω, 0 ≤ gNorm (j + 1) ω)
    (hξ_mom : ∀ j < t + 1,
      ∫ ω, ‖ξ (j + 1) ω‖ ^ p ∂P ≤
        (2 : ℝ) ^ (2 - p) * (B : ℝ) ^ (1 - p) *
          (σ_g ^ p + α_g ^ p * ∫ ω, gNorm (j + 1) ω ^ p ∂P))
    (hΨ_mom : ∀ j < t + 1,
      ∫ ω, ‖Ψ (j + 1) ω‖ ^ q ∂P ≤
        (2 : ℝ) ^ (2 - q) *
          (C_δ ^ q * η ^ q * (sigmaEff ^ q + alphaEff ^ q * ∫ ω, gNorm (j + 1) ω ^ q ∂P))) :
    ∫ ω, ‖e (t + 1) ω‖ ∂P ≤
      (1 - β) ^ (t + 1) * ∫ ω, ‖e 0 ω‖ ∂P +
        4 * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
        4 * β * α_g / (B : ℝ) ^ ((p - 1) / p) *
          ∑ j ∈ Finset.range (t + 1),
            (1 - β) ^ (t - j) * (∫ ω, gNorm (j + 1) ω ^ p ∂P) ^ (1 / p) +
        4 * (1 - β) * η * β ^ (-(1 / q)) * C_δ * sigmaEff +
        4 * (1 - β) * η * C_δ * alphaEff *
          ∑ j ∈ Finset.range (t + 1),
            (1 - β) ^ (t - j) * (∫ ω, gNorm (j + 1) ω ^ q ∂P) ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  let Bq : ℝ := (B : ℝ) ^ ((q - 1) / q)
  have hBq_pos : 0 < Bq := Real.rpow_pos_of_pos hBpos _
  have hB_cancel : (B : ℝ) ^ (1 - q) * Bq ^ q = 1 := by
    dsimp [Bq]
    rw [← Real.rpow_mul hBpos.le, div_mul_cancel₀ _ hq0.ne', ← Real.rpow_add hBpos,
      show (1 - q) + (q - 1) = 0 by ring, Real.rpow_zero]
  have hΨ' : ∀ j < t + 1,
      ∫ ω, ‖Ψ (j + 1) ω‖ ^ q ∂P ≤
        (2 : ℝ) ^ (2 - q) * (B : ℝ) ^ (1 - q) *
          (C_δ ^ q * η ^ q *
            ((sigmaEff * Bq) ^ q + (alphaEff * Bq) ^ q * ∫ ω, gNorm (j + 1) ω ^ q ∂P)) := by
    intro j hj
    refine (hΨ_mom j hj).trans_eq ?_
    rw [Real.mul_rpow hσe hBq_pos.le, Real.mul_rpow hαe hBq_pos.le]
    linear_combination (2 : ℝ) ^ (2 - q) * (C_δ ^ q * η ^ q) *
      (sigmaEff ^ q + alphaEff ^ q * ∫ ω, gNorm (j + 1) ω ^ q ∂P) * hB_cancel.symm
  have hm := momentum_error_bound_of_moment_le hβ0 hβ1 hη hσg hαg (mul_nonneg hσe hBq_pos.le)
    (mul_nonneg hαe hBq_pos.le) hCδ hp1 hp2 hq1 hq2 hB hstep he0_int het1_int hξ_md hΨ_md
    hξ_int hΨ_int hg_nn hξ_mom hΨ'
  have hrew1 : 4 * (1 - β) * η * β ^ (-(1 / q)) * C_δ / Bq * (sigmaEff * Bq) =
      4 * (1 - β) * η * β ^ (-(1 / q)) * C_δ * sigmaEff := by field_simp [hBq_pos.ne']
  have hrew2 : 4 * (1 - β) * η * C_δ * (alphaEff * Bq) / Bq =
      4 * (1 - β) * η * C_δ * alphaEff := by
    field_simp [hBq_pos.ne']
  dsimp only [Bq] at hm
  rwa [hrew1, hrew2] at hm

/-- **Batch-Resolved Momentum Error Bound (Lemma 4.6 / C.2)**:
sharp form of `momentum_error_bound` separating the `B`-averaged HVP oracle variance from the
single-step Stein discretization error (without pulling an invalid `B^(1 - q)` factor outside
the deterministic Hessian approximation error). -/
theorem momentum_error_bound_split {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β η σ_g α_g sigmaEff alphaEff C_δ p q : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η)
    (hσg : 0 ≤ σ_g) (hαg : 0 ≤ α_g) (hσe : 0 ≤ sigmaEff) (hαe : 0 ≤ alphaEff) (hCδ : 0 ≤ C_δ)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hq2 : q ≤ 2)
    {B : ℕ} (hB : 1 ≤ B) {t : ℕ}
    {e ξ Ψ : ℕ → Ω → E} {gNorm : ℕ → Ω → ℝ}
    (hstep : ∀ k ≤ t, ∀ ω,
      e (k + 1) ω = (1 - β) • e k ω + β • ξ (k + 1) ω + (1 - β) • Ψ (k + 1) ω)
    (he0_int : Integrable (fun ω ↦ ‖e 0 ω‖) P)
    (het1_int : Integrable (fun ω ↦ ‖e (t + 1) ω‖) P)
    (hξ_md : MeasureTheory.IsMartingaleDifference
      (fun j ω ↦ if j < t + 1 then (β * (1 - β) ^ (t - j)) • ξ (j + 1) ω else 0) ℱ P)
    (hΨ_md : MeasureTheory.IsMartingaleDifference
      (fun j ω ↦ if j < t + 1 then ((1 - β) ^ (t + 1 - j)) • Ψ (j + 1) ω else 0) ℱ P)
    (hξ_int : ∀ j < t + 1, Integrable (fun ω ↦ ‖ξ (j + 1) ω‖ ^ p) P)
    (hΨ_int : ∀ j < t + 1, Integrable (fun ω ↦ ‖Ψ (j + 1) ω‖ ^ q) P)
    (hg_nn : ∀ j < t + 1, ∀ ω, 0 ≤ gNorm (j + 1) ω)
    (hg_p_int : ∀ j < t + 1, Integrable (fun ω ↦ gNorm (j + 1) ω ^ p) P)
    (hg_q_int : ∀ j < t + 1, Integrable (fun ω ↦ gNorm (j + 1) ω ^ q) P)
    (hξ_cond : ∀ j < t + 1,
      P[(fun ω ↦ ‖ξ (j + 1) ω‖ ^ p) | ℱ j] ≤ᵐ[P]
        fun ω ↦ (2 : ℝ) ^ (2 - p) * (B : ℝ) ^ (1 - p) *
          (σ_g ^ p + α_g ^ p * gNorm (j + 1) ω ^ p))
    (hΨ_cond : ∀ j < t + 1,
      P[(fun ω ↦ ‖Ψ (j + 1) ω‖ ^ q) | ℱ j] ≤ᵐ[P]
        fun ω ↦ (2 : ℝ) ^ (2 - q) *
          (C_δ ^ q * η ^ q * (sigmaEff ^ q + alphaEff ^ q * gNorm (j + 1) ω ^ q))) :
    ∫ ω, ‖e (t + 1) ω‖ ∂P ≤
      (1 - β) ^ (t + 1) * ∫ ω, ‖e 0 ω‖ ∂P +
        4 * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
        4 * β * α_g / (B : ℝ) ^ ((p - 1) / p) *
          ∑ j ∈ Finset.range (t + 1),
            (1 - β) ^ (t - j) * (∫ ω, gNorm (j + 1) ω ^ p ∂P) ^ (1 / p) +
        4 * (1 - β) * η * β ^ (-(1 / q)) * C_δ * sigmaEff +
        4 * (1 - β) * η * C_δ * alphaEff *
          ∑ j ∈ Finset.range (t + 1),
            (1 - β) ^ (t - j) * (∫ ω, gNorm (j + 1) ω ^ q ∂P) ^ (1 / q) := by
  have hξ_mom : ∀ j < t + 1,
      ∫ ω, ‖ξ (j + 1) ω‖ ^ p ∂P ≤
        (2 : ℝ) ^ (2 - p) * (B : ℝ) ^ (1 - p) *
          (σ_g ^ p + α_g ^ p * ∫ ω, gNorm (j + 1) ω ^ p ∂P) :=
    fun j hj ↦ condExp_affine_integral_le (ℱ.le j) (hg_p_int j hj) (hξ_cond j hj)
  have hΨ_mom : ∀ j < t + 1,
      ∫ ω, ‖Ψ (j + 1) ω‖ ^ q ∂P ≤
        (2 : ℝ) ^ (2 - q) *
          (C_δ ^ q * η ^ q * (sigmaEff ^ q + alphaEff ^ q * ∫ ω, gNorm (j + 1) ω ^ q ∂P)) := by
    intro j hj
    have h := condExp_affine_integral_le (ℱ.le j) (hg_q_int j hj)
      ((hΨ_cond j hj).trans_eq (ae_of_all _ fun _ ↦ (mul_assoc _ _ _).symm))
    rwa [mul_assoc] at h
  exact momentum_error_bound_split_of_moment_le hβ0 hβ1 hη hσg hαg hσe hαe hCδ hp1 hp2 hq1 hq2
    hB hstep he0_int het1_int hξ_md hΨ_md hξ_int hΨ_int hg_nn hξ_mom hΨ_mom

/-- **Batch-Resolved Average Error Bound (Coefficient-Generalized Form, Lemma C.3)**: Cesàro
average error bound with arbitrary non-negative noise
prefactor `K_err`, separating the `B`-averaged HVP oracle variance from the single-step Stein
discretization error. -/
theorem average_error_bound_split_of_coeff {K_err β η σ_g α_g sigmaEff alphaEff C_δ p q : ℝ}
    (hK_err : 0 ≤ K_err) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η)
    (hσg : 0 ≤ σ_g) (hαg : 0 ≤ α_g) (hσe : 0 ≤ sigmaEff) (hαe : 0 ≤ alphaEff) (hCδ : 0 ≤ C_δ)
    (hp1 : 1 < p) (hq1 : 1 < q)
    {B T : ℕ} (hB : 1 ≤ B) (hT : 1 ≤ T)
    {eNorm gNormExp : ℕ → ℝ}
    (he0 : 0 ≤ eNorm 0) (hg_nn : ∀ j, 0 ≤ gNormExp j)
    (hstep_bound : ∀ t < T - 1,
      eNorm (t + 1) ≤
        (1 - β) ^ (t + 1) * eNorm 0 +
          K_err * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
          K_err * β * α_g / (B : ℝ) ^ ((p - 1) / p) *
            ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * gNormExp (j + 1) +
          (1 - β) * (K_err * η * β ^ (-(1 / q)) * C_δ * sigmaEff) +
          (1 - β) * (K_err * η * C_δ * alphaEff *
            ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * gNormExp (j + 1))) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, eNorm t ≤
      eNorm 0 / (β * (T : ℝ)) +
        K_err * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
        K_err * α_g / (B : ℝ) ^ ((p - 1) / p) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, gNormExp t) +
        (1 - β) * (K_err * η * β ^ (-(1 / q)) * C_δ * sigmaEff) +
        (1 - β) * (K_err * η * β⁻¹ * C_δ * alphaEff *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, gNormExp t)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  let Bq : ℝ := (B : ℝ) ^ ((q - 1) / q)
  have hBq_pos : 0 < Bq := Real.rpow_pos_of_pos hBpos _
  have hrew1 : K_err * η * β ^ (-(1 / q)) * C_δ / Bq * (sigmaEff * Bq) =
      K_err * η * β ^ (-(1 / q)) * C_δ * sigmaEff := by field_simp [hBq_pos.ne']
  have hrew2 : K_err * η * C_δ * (alphaEff * Bq) / Bq =
      K_err * η * C_δ * alphaEff := by
    field_simp [hBq_pos.ne']
  have hrew3 : K_err * η * β⁻¹ * C_δ * (alphaEff * Bq) / Bq =
      K_err * η * β⁻¹ * C_δ * alphaEff := by
    field_simp [hBq_pos.ne']
  have hstep' : ∀ t < T - 1, eNorm (t + 1) ≤ (1 - β) ^ (t + 1) * eNorm 0 +
      K_err * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
      K_err * β * α_g / (B : ℝ) ^ ((p - 1) / p) *
        ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * gNormExp (j + 1) +
      (1 - β) * (K_err * η * β ^ (-(1 / q)) * C_δ / Bq * (sigmaEff * Bq)) +
      (1 - β) * (K_err * η * C_δ * (alphaEff * Bq) / Bq *
        ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * gNormExp (j + 1)) :=
    fun t ht ↦ by rw [hrew1, hrew2]; exact hstep_bound t ht
  have ha := average_error_bound_of_coeff hK_err hβ0 hβ1 hη hσg hαg
    (mul_nonneg hσe hBq_pos.le) (mul_nonneg hαe hBq_pos.le) hCδ hp1 hq1 hB hT he0 hg_nn hstep'
  dsimp only [Bq] at ha
  rwa [hrew1, hrew3] at ha

/-- **Batch-Resolved Average Error Bound (Lemma C.3)**:
Cesàro average error bound corresponding to `momentum_error_bound_split`. -/
theorem average_error_bound_split {β η σ_g α_g sigmaEff alphaEff C_δ p q : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η)
    (hσg : 0 ≤ σ_g) (hαg : 0 ≤ α_g) (hσe : 0 ≤ sigmaEff) (hαe : 0 ≤ alphaEff) (hCδ : 0 ≤ C_δ)
    (hp1 : 1 < p) (hq1 : 1 < q)
    {B T : ℕ} (hB : 1 ≤ B) (hT : 1 ≤ T)
    {eNorm gNormExp : ℕ → ℝ}
    (he0 : 0 ≤ eNorm 0) (hg_nn : ∀ j, 0 ≤ gNormExp j)
    (hstep_bound : ∀ t < T - 1,
      eNorm (t + 1) ≤
        (1 - β) ^ (t + 1) * eNorm 0 +
          4 * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
          4 * β * α_g / (B : ℝ) ^ ((p - 1) / p) *
            ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * gNormExp (j + 1) +
          4 * (1 - β) * η * β ^ (-(1 / q)) * C_δ * sigmaEff +
          4 * (1 - β) * η * C_δ * alphaEff *
            ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * gNormExp (j + 1)) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, eNorm t ≤
      eNorm 0 / (β * (T : ℝ)) +
        4 * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
        4 * α_g / (B : ℝ) ^ ((p - 1) / p) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, gNormExp t) +
        4 * (1 - β) * η * β ^ (-(1 / q)) * C_δ * sigmaEff +
        4 * (1 - β) * η * β⁻¹ * C_δ * alphaEff *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, gNormExp t) := by
  have ha := average_error_bound_split_of_coeff (by norm_num : (0 : ℝ) ≤ 4)
    hβ0 hβ1 hη hσg hαg hσe hαe hCδ hp1 hq1 hB hT he0 hg_nn
    (fun t ht ↦ (hstep_bound t ht).trans_eq (by ring))
  exact ha.trans_eq (by ring)

end MomentumErrorBounds

end Papers.arxiv_2602_06824
