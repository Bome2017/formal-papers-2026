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

public import Papers.arxiv_2602_06824.Convergence
public import Papers.arxiv_2602_06824.TrajectoryAnalysis

import Mathlib.Probability.ConditionalExpectation

/-!
# End-to-End Trajectory Convergence for Unconstrained RanSOM-E (`HasGlobalHessianBound`)

Wires `RanSomeTrajectory` (Algorithm 1), conditional Stein identities (`SteinIdentities.lean`),
martingale bounds (`MartingaleBounds.lean`), error recursion (`ErrorRecursion.lean`), master
rate algebraic bounds (`Convergence.lean`), and trajectory integrability (`TrajectoryAnalysis.lean`)
into end-to-end expected dual gradient norm convergence theorems under global Hessian bounds:

- `stepQuadraticBound_of_localL0L1_on_ball`: shows that `HasLocalL0L1HessianBound N L₀ L₁ f`
  gives the local quadratic descent upper bound on any step satisfying `L₁ * N (y - x) ≤ 1`.
- `ransome_trajectory_explicit_bound_split`: end-to-end 5-term explicit master bound on a
  `RanSomeTrajectory` under `HasStepQuadraticBound N L₀ L₁ f`, Hessian operator norm bound
  `M_H`, and affine noise absorption.
- `ransome_trajectory_convergence`: end-to-end 5-rate convergence theorem with endogenous `C_cond`
  and batch absorption.
- `ransome_trajectory_convergence_of_globalHessian`: end-to-end 5-rate convergence under global
  `L₀`-smoothness `HasGlobalHessianBound N L₀ f` (`L₁ = 0`).
- `ransome_trajectory_convergence_of_alpha_hess_zero`: end-to-end 3-rate convergence under affine
  gradient noise (`0 ≤ αg`) and bounded Hessian moments (`αh = 0`).
- `ransome_trajectory_convergence_bounded_moments`: end-to-end 3-rate convergence under bounded
  `(p, q)`-moments (`αg = αh = 0`).
- `ransome_trajectory_convergence_finite_variance`: end-to-end `O(T^{-1/3})` convergence under
  bounded variance (`p = q = 2`, `αg = αh = 0`).

End-to-end pointwise `(L_0, L_1)` convergence, explicit tuning,
oracle complexity, and unknown-horizon restarts matching `arXiv:2602.06824v3` live in
`PointwiseConvergence.lean`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_06824

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal RealInnerProductSpace Topology

section TrajectoryHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Local `(L₀, L₁)` Quadratic Bound on a Trust-Region Ball**:
if `HasLocalL0L1HessianBound N L₀ L₁ f` holds and `L₁ * N (y - x) ≤ 1`, then along the line
segment `[x, y]` we have `f y ≤ f x + ⟪∇f(x), y - x⟫ + ((L₀ + L₁ ‖∇f(x)‖_*) / 2) N(y - x)^2`.
This explains why constrained RanSOM-B (`s_t ∈ [0, 1]`) or truncated steps satisfy
quadratic dominance, whereas unbounded exponential steps require `HasStepQuadraticBound`. -/
theorem stepQuadraticBound_of_localL0L1_on_ball {N : Seminorm ℝ E}
    (hN_zero : ∀ x : E, N x = 0 → x = 0) {κ L₀ L₁ : ℝ} (hN : HasNormCompatibility N κ)
    {f : E → ℝ} (hf : HasLocalL0L1HessianBound N L₀ L₁ f)
    {x y : E} (hball : L₁ * N (y - x) ≤ 1) :
    f y ≤ f x + inner ℝ (gradient f x) (y - x) +
      (L₀ + L₁ * dualNorm N (gradient f x)) / 2 * N (y - x) ^ 2 := by
  let S : Set E := {z : E | N (x - z) ≤ N (y - x)}
  have hS_conv : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    change N (x - (a • u + b • v)) ≤ N (y - x)
    have hsplit : x - (a • u + b • v) = a • (x - u) + b • (x - v) := by
      calc x - (a • u + b • v) = (a + b) • x - (a • u + b • v) := by rw [hab, one_smul]
        _ = a • (x - u) + b • (x - v) := by module
    rw [hsplit]
    calc N (a • (x - u) + b • (x - v))
        ≤ N (a • (x - u)) + N (b • (x - v)) := map_add_le_add N _ _
      _ = a * N (x - u) + b * N (x - v) := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * N (y - x) + b * N (y - x) :=
          add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
      _ = N (y - x) := by rw [← add_mul, hab, one_mul]
  have hxS : x ∈ S := by
    change N (x - x) ≤ N (y - x)
    rw [sub_self, map_zero]
    exact apply_nonneg N (y - x)
  have hyS : y ∈ S := by
    change N (x - y) ≤ N (y - x)
    rw [← neg_sub y x, map_neg_eq_map]
  have hL : 0 ≤ L₀ + L₁ * dualNorm N (gradient f x) :=
    add_nonneg hf.1 (mul_nonneg hf.2.1 (dualNorm_nonneg (hN.bddAbove _)))
  refine quad_bound_of_hessian_bound_on_convex hN_zero hN hL hS_conv hf.2.2.1 (fun z hz ↦ ?_)
    hxS hyS
  exact hf.2.2.2 x z ((mul_le_mul_of_nonneg_left hz hf.2.1).trans hball)

end TrajectoryHelpers

section EndToEndRanSomeConvergence

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma ransome_desc_sum_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ fStar L₀ L₁ M_H ρ η β Δ₀ p q : ℝ} (T : ℕ)
    (hN : HasNormCompatibility N κ) (hρ : 0 < ρ) (hη : 0 < η)
    (hp1 : 1 < p) (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hη_desc : 2 * ρ * L₁ * η ≤ 1 / 2)
    {f : E → ℝ} (hf_obj : IsWellDefinedObjective f fStar)
    (hf_quad : HasStepQuadraticBound N L₀ L₁ f)
    (hf_hess : HasGlobalHessianBound N M_H f)
    (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β)
    (hΔ_le : ∫ ω, f (traj.x 0 ω) ∂P - fStar ≤ Δ₀)
    (hint : RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q) :
    (ρ * η / 2) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
      Δ₀ + 2 * ρ * κ * η *
        ∑ t ∈ Finset.range T, ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P +
        (T : ℝ) * (2 * ρ ^ 2 * L₀ / 2) * η ^ 2 := by
  have hint_all := hint.trajectory_integrable hN_zero hN hρ.le hη hp1 hq1 hq2 hf_hess
  have hsum := Finset.sum_le_sum (s := Finset.range T) fun t _ ↦
    ransome_trajectory_descent hN_zero hN hρ.le hf_quad.1 hf_quad.2.1 traj t hη hη_desc
      hf_quad
      (((continuous_grad_two hf_hess.2.1).comp_stronglyMeasurable (traj.x_adapted t)).inner
        (traj.d_adapted t)).measurable
      (((continuous_dualNorm hN).comp (continuous_grad_two hf_hess.2.1)).comp_stronglyMeasurable
        (traj.x_adapted t)).measurable
      (hint_all t).1 (hint_all (t + 1)).1 (hint_all t).2.2.1 (hint_all t).2.1
      (hint_all t).2.2.2.1
  rw [Finset.sum_range_sub (fun t ↦ ∫ ω, f (traj.x t ω) ∂P) T] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hfT : fStar ≤ ∫ ω, f (traj.x T ω) ∂P := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const fStar) (hint_all T).1 (fun ω ↦ hf_obj (traj.x T ω))
  linarith [hsum, hfT, hΔ_le]

/-- **End-to-End Explicit Five-Term Master Bound on `RanSomeTrajectory`
(`\label{thm:expsom}`, Eq. 925)**: wires `ransome_trajectory_descent` (with
`HasStepQuadraticBound N L₀ L₁ f`), `ransome_trajectory_momentum_error_bound` (under global
Hessian bound `M_H` for the Stein identity and affine noise peeling), and
`ransome_explicit_bound_split_of_coeff` (`K_err = 6`) into an end-to-end bound on
`(1 / T) ∑_{t < T} E[‖∇f(x_t)‖_*]` along any `RanSomeTrajectory` satisfying gradient batch-size
and Hessian step-size noise absorption. -/
theorem ransome_trajectory_explicit_bound_split
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ fStar L₀ L₁ M_H ρ η β Δ₀ p q σg αg σh αh : ℝ} {B T : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 < ρ) (hη : 0 < η) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hq2 : q ≤ 2) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (hη_desc : 2 * ρ * L₁ * η ≤ 1 / 2)
    (habs_grad : 24 * κ * αg / (B : ℝ) ^ ((p - 1) / p) ≤ 1 / 4)
    (habs_hess : 24 * κ * correctionConst q 1 5 * (ρ * αh / (B : ℝ) ^ ((q - 1) / q)) * η ≤
      (1 / 4) * β)
    {f : E → ℝ} (hf_obj : IsWellDefinedObjective f fStar)
    (hf_quad : HasStepQuadraticBound N L₀ L₁ f)
    (hf_hess : HasGlobalHessianBound N M_H f)
    (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x traj.d traj.gBar traj.hBar)
    (hΔ_le : ∫ ω, f (traj.x 0 ω) ∂P - fStar ≤ Δ₀)
    (hint : RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q) :
    let C_δ := correctionConst q 1 5
    let sigmaEff := effectiveHessSigmaSplit κ ρ σh M_H q B
    let e₀ := ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
      (4 * Δ₀ / ρ) / ((T : ℝ) * η) +
        (8 * κ * e₀) / ((T : ℝ) * β) +
        (48 * κ * σg / (B : ℝ) ^ ((p - 1) / p)) * β ^ ((p - 1) / p) +
        (48 * κ * C_δ * sigmaEff) * η * β ^ (-(1 / q)) +
        (4 * ρ * L₀) * η := by
  intro C_δ sigmaEff e₀
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.1
  have hCδ : 0 ≤ C_δ := by dsimp [C_δ]; rw [correctionConst_def]; positivity
  have hsig : 0 ≤ sigmaEff := by
    dsimp [sigmaEff]; rw [effectiveHessSigmaSplit_def]
    exact mul_nonneg hρ.le (add_nonneg (div_nonneg hnoise.σh_nonneg (by positivity))
      (mul_nonneg hκ0 hf_hess.1))
  have half : 0 ≤ ρ * αh / (B : ℝ) ^ ((q - 1) / q) :=
    div_nonneg (mul_nonneg hρ.le hnoise.αh_nonneg) (by positivity)
  have hdesc_sum :=
    ransome_desc_sum_le hN_zero T hN hρ hη hp1 hq1 hq2 hη_desc hf_obj hf_quad hf_hess
    traj hΔ_le hint
  have hm_err : ∀ t < T - 1, ∫ ω, ‖traj.m (t + 1) ω - gradient f (traj.x (t + 1) ω)‖ ∂P ≤
      (1 - β) ^ (t + 1) * e₀ +
        6 * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σg +
        6 * β * αg / (B : ℝ) ^ ((p - 1) / p) *
          ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) *
            ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ∂P +
        6 * (1 - β) * η * β ^ (-(1 / q)) * C_δ * sigmaEff +
        6 * (1 - β) * η * C_δ * (ρ * αh / (B : ℝ) ^ ((q - 1) / q)) *
          ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) *
            ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ∂P := fun t _ ↦
    ransome_trajectory_momentum_error_bound hN_zero hN hρ.le hη hβ0 hβ1 hp1 hp2 hq1 hq2 hB
      traj hf_hess hnoise hint t
  have hexp := ransome_explicit_bound_split_of_coeff 6 (by norm_num)
    (G := fun t ↦ ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P)
    (E := fun t ↦ ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P)
    hB hT hρ hη hβ0 hβ1 hN.1 hnoise.σg_nonneg hnoise.αg_nonneg hsig half hCδ hp1 hq1
    (integral_nonneg fun _ ↦ norm_nonneg _)
    (fun _ ↦ integral_nonneg fun _ ↦ dualNorm_nonneg (hN.bddAbove _)) rfl
    hdesc_sum hm_err
    (le_of_eq_of_le (by ring) habs_grad)
    (le_of_eq_of_le (by ring) habs_hess)
  exact hexp.trans_eq (by ring)

private lemma ransome_schedule_params_pos
    {c_fac κ L₀ M_H ρ Δ₀ p q σg σh η_bar : ℝ} {B : ℕ}
    (hc_fac : 0 < c_fac)
    (hN : 1 ≤ κ) (hρ : 0 < ρ) (hΔ₀ : 0 < Δ₀) (hL₀ : 0 < L₀)
    (hMH0 : 0 ≤ M_H) (hMH_pos : 0 < M_H ∨ 0 < σh) (hσg : 0 < σg) (hσh : 0 ≤ σh)
    (hη_bar : 0 < η_bar) (hp1 : 1 < p) (hq1 : 1 < q) (hB : 1 ≤ B) :
    0 < (p - 1) / p ∧
    0 < 1 / q ∧
    0 < correctionConst q 1 5 ∧
    0 < effectiveHessSigmaSplit κ ρ σh M_H q B ∧
    0 < c_fac * κ * σg / (B : ℝ) ^ ((p - 1) / p) ∧
    0 < c_fac * κ * correctionConst q 1 5 * effectiveHessSigmaSplit κ ρ σh M_H q B ∧
    0 < 4 * ρ * L₀ ∧
    0 < 4 * Δ₀ / ρ ∧
    0 < min η_bar ((c_fac * κ * σg / (B : ℝ) ^ ((p - 1) / p)) /
      (c_fac * κ * correctionConst q 1 5 * effectiveHessSigmaSplit κ ρ σh M_H q B)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  have hκpos : 0 < κ := zero_lt_one.trans_le hN
  have hA : 0 < (p - 1) / p := div_pos (sub_pos.2 hp1) hp0
  have hK : 0 < 1 / q := one_div_pos.2 hq0
  have hCδ : 0 < correctionConst q 1 5 := by rw [correctionConst_def]; positivity
  have hsig : 0 < effectiveHessSigmaSplit κ ρ σh M_H q B := by
    rw [effectiveHessSigmaSplit_def]
    rcases hMH_pos with hMH | hσh_pos
    · exact mul_pos hρ (add_pos_of_nonneg_of_pos (div_nonneg hσh (by positivity))
        (mul_pos hκpos hMH))
    · exact mul_pos hρ (add_pos_of_pos_of_nonneg (div_pos hσh_pos (by positivity))
        (mul_nonneg hκpos.le hMH0))
  have hc₁ : 0 < c_fac * κ * σg / (B : ℝ) ^ ((p - 1) / p) := by positivity
  have hc₂ : 0 < c_fac * κ * correctionConst q 1 5 *
      effectiveHessSigmaSplit κ ρ σh M_H q B := by positivity
  exact ⟨hA, hK, hCδ, hsig, hc₁, hc₂, by positivity, by positivity, lt_min hη_bar (div_pos hc₁ hc₂)⟩

private lemma batch_size_absorption_96 {p κ αg : ℝ} (hκ : 1 ≤ κ) (hα : 0 ≤ αg) (hp1 : 1 < p)
    {B : ℕ} (hB1 : 1 ≤ B) (hB : (96 * κ * αg) ^ (p / (p - 1)) ≤ (B : ℝ)) :
    24 * κ * αg / (B : ℝ) ^ ((p - 1) / p) ≤ 1 / 4 := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp1
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hB1)
  have h1 : ((96 * κ * αg) ^ (p / (p - 1))) ^ ((p - 1) / p) ≤ (B : ℝ) ^ ((p - 1) / p) :=
    Real.rpow_le_rpow (by positivity) hB (div_nonneg hp1_pos.le hp0.le)
  rw [← Real.rpow_mul (by positivity),
    show p / (p - 1) * ((p - 1) / p) = 1 by field_simp [hp0.ne', hp1_pos.ne'],
    Real.rpow_one] at h1
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hBpos _) zero_lt_four]
  linarith

private lemma ransome_master_of_trajectory
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ fStar L₀ L₁ M_H ρ η β Δ₀ p q σg σh : ℝ} {B T : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 < ρ) (hη : 0 < η) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hq2 : q ≤ 2) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (hη_desc : 2 * ρ * L₁ * η ≤ 1 / 2)
    {f : E → ℝ} (hf_obj : IsWellDefinedObjective f fStar)
    (hf_quad : HasStepQuadraticBound N L₀ L₁ f)
    (hf_hess : HasGlobalHessianBound N M_H f)
    (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg 0 σh 0 B
      traj.s traj.x traj.d traj.gBar traj.hBar)
    (hΔ_le : ∫ ω, f (traj.x 0 ω) ∂P - fStar ≤ Δ₀)
    (hint : RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
      (4 * Δ₀ / ρ) / ((T : ℝ) * η) +
        (8 * κ * ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) / ((T : ℝ) * β) +
        (32 * κ * σg / (B : ℝ) ^ ((p - 1) / p)) * β ^ ((p - 1) / p) +
        (32 * κ * correctionConst q 1 5 * effectiveHessSigmaSplit κ ρ σh M_H q B) *
          η * β ^ (-(1 / q)) +
        (4 * ρ * L₀) * η := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.1
  let C_δ := correctionConst q 1 5
  let sigmaEff := effectiveHessSigmaSplit κ ρ σh M_H q B
  have hCδ : 0 ≤ C_δ := by dsimp [C_δ]; rw [correctionConst_def]; positivity
  have hsig : 0 ≤ sigmaEff := by
    dsimp [sigmaEff]; rw [effectiveHessSigmaSplit_def]
    exact mul_nonneg hρ.le (add_nonneg (div_nonneg hnoise.σh_nonneg (by positivity))
      (mul_nonneg hκ0 hf_hess.1))
  have hint_all := hint.trajectory_integrable hN_zero hN hρ.le hη hp1 hq1 hq2 hf_hess
  have hdesc_sum :=
    ransome_desc_sum_le hN_zero T hN hρ hη hp1 hq1 hq2 hη_desc hf_obj hf_quad hf_hess
    traj hΔ_le hint
  let e : ℕ → Ω → E := fun k ω ↦ traj.m k ω - gradient f (traj.x k ω)
  let ξ : ℕ → Ω → E := fun k ω ↦ traj.gBar k ω - gradient f (traj.x k ω)
  let Ψ : ℕ → Ω → E := fun k ω ↦ η • traj.hBar k ω -
    (gradient f (traj.x k ω) - gradient f (traj.x (k - 1) ω))
  have hξ_int_single : ∀ j, Integrable (fun ω ↦ ξ (j + 1) ω) P :=
    fun j ↦ ransome_grad_diff_integrable hp1.le traj hf_hess.2.1 (hint.gBar_int j)
  have hstep_bound : ∀ t < T - 1, ∫ ω, ‖e (t + 1) ω‖ ∂P ≤
      (1 - β) ^ (t + 1) * ∫ ω, ‖e 0 ω‖ ∂P +
        4 * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σg +
        4 * (1 - β) * η * β ^ (-(1 / q)) * C_δ * sigmaEff := by
    intro t _
    have hstep_rec : ∀ k ≤ t, ∀ ω, e (k + 1) ω =
        (1 - β) • e k ω + β • ξ (k + 1) ω + (1 - β) • Ψ (k + 1) ω := fun k _ ω ↦ by
      have hr := error_recursion_step β (traj.m k ω) (traj.m (k + 1) ω) (traj.gBar (k + 1) ω)
        (η • traj.hBar (k + 1) ω) (gradient f (traj.x k ω)) (gradient f (traj.x (k + 1) ω))
      have hzero : traj.m (k + 1) ω -
          ((1 - β) • (traj.m k ω + η • traj.hBar (k + 1) ω) + β • traj.gBar (k + 1) ω) = 0 :=
        sub_eq_zero.2 (traj.m_step k ω)
      rw [hzero, add_zero] at hr
      simpa only [e, ξ, Ψ, Nat.add_sub_cancel] using hr
    have hξ_mom : ∀ j < t + 1, ∫ ω, ‖ξ (j + 1) ω‖ ^ p ∂P ≤ (2 : ℝ) ^ (2 - p) * (B : ℝ) ^ (1 - p) *
        (σg ^ p + (0 : ℝ) ^ p * ∫ ω, (0 : ℝ) ^ p ∂P) := fun j _ ↦ by
      rw [Real.zero_rpow hp0.ne', zero_mul, add_zero,
        ← show (2 : ℝ) ^ (2 - p) / (B : ℝ) ^ (p - 1) = (2 : ℝ) ^ (2 - p) * (B : ℝ) ^ (1 - p) by
            rw [div_eq_mul_inv, ← Real.rpow_neg hBpos.le, neg_sub],
        ← integral_condExp (postStepFiltration_le ℱ traj.s j (traj.s_adapted j))]
      have hae : P[fun ω ↦ ‖ξ (j + 1) ω‖ ^ p | postStepFiltration ℱ traj.s j] ≤ᵐ[P]
          fun _ ↦ (2 : ℝ) ^ (2 - p) / (B : ℝ) ^ (p - 1) * σg ^ p := by
        filter_upwards [hnoise.grad_moment j] with ω hω
        simpa [ξ, Real.zero_rpow hp0.ne'] using hω
      simpa using integral_mono_ae integrable_condExp (integrable_const _) hae
    have hΨ_mom : ∀ j < t + 1, ∫ ω, ‖Ψ (j + 1) ω‖ ^ q ∂P ≤ (2 : ℝ) ^ (2 - q) * (C_δ ^ q * η ^ q *
        (sigmaEff ^ q + (0 : ℝ) ^ q * ∫ ω, (0 : ℝ) ^ q ∂P)) := fun j _ ↦ by
      rw [Real.zero_rpow hq0.ne', zero_mul, add_zero]
      have hmom := ransome_hessian_error_moment_split_le hN_zero hN hρ.le hη traj hf_hess hnoise j
        (hint.hBar_int j) (Or.inl rfl)
      simpa [Ψ, Real.zero_rpow hq0.ne', C_δ, sigmaEff] using hmom
    have hm := momentum_error_bound_split_of_moment_le (gNorm := fun _ _ ↦ (0 : ℝ))
      hβ0 hβ1 hη hnoise.σg_nonneg le_rfl hsig le_rfl
      hCδ hp1 hp2 hq1 hq2 hB hstep_rec (hint_all 0).2.2.2.1 (hint_all (t + 1)).2.2.2.1
      (ransome_grad_noise_isMartingaleDifference traj hf_hess.2.1 hnoise hξ_int_single (t + 1)
        (fun j ↦ β * (1 - β) ^ (t - j)))
      (ransome_hess_corr_isMartingaleDifference hN_zero hN hη traj hf_hess hnoise
        (fun j ↦ ransome_hBar_integrable hN_zero hN hq1.le traj hf_hess (hint.hBar_int j))
        (t + 1) (fun j ↦ (1 - β) ^ (t + 1 - j)))
      (fun j _ ↦ hint.gBar_int j) (fun j _ ↦ (hint_all j).2.2.2.2)
      (fun _ _ _ ↦ le_rfl) hξ_mom hΨ_mom
    simpa [Real.zero_rpow hq0.ne', mul_zero, zero_mul, zero_div, add_zero] using hm
  have hexp := ransome_explicit_bound_split (C_s := 2)
    (G := fun t ↦ ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P)
    (E := fun t ↦ ∫ ω, ‖e t ω‖ ∂P)
    hB hT hρ hη hβ0 hβ1 hN.1 hnoise.σg_nonneg le_rfl hsig
    le_rfl hCδ hp1 hq1 (integral_nonneg fun _ ↦ norm_nonneg _)
    (fun _ ↦ integral_nonneg fun _ ↦ dualNorm_nonneg (hN.bddAbove _)) rfl
    hdesc_sum (fun t ht ↦ (hstep_bound t ht).trans_eq (by ring))
    (by norm_num) (by rw [mul_zero, zero_mul]; positivity)
  exact hexp.trans_eq (by ring)

/-- **End-to-End 5-Rate Convergence Theorem for Unconstrained RanSOM-E
(`\label{thm:expsom}`, Theorem 4.7 / Theorem D.1, Eq. 912)**:
under `HasStepQuadraticBound N L₀ L₁ f`, Hessian bound `M_H` for the Stein identity, affine
heavy-tailed `(p, q)` noise with batch-size absorption `B ≥ (96 κ αg)^(p / (p - 1))`, endogenous
step-momentum coupling `C_cond = B^((q - 1) / q) / (96 κ C_δ ρ αh)`, optimal 5-candidate step size
`η = min(η₁, η₂, η₃, η₄, C_cond β_init)`, and momentum
`β = max((c₂ η / c₁)^(1 / (A + K)), η / C_cond)`,
the average expected dual gradient norm achieves the 5-term rate Eq. (912). -/
theorem ransome_trajectory_convergence
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ fStar L₀ L₁ M_H ρ Δ₀ p q σg αg σh αh η_bar β_init : ℝ} {B T : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 < ρ) (hΔ₀ : 0 < Δ₀) (hL₀ : 0 < L₀)
    (hMH_pos : 0 < M_H ∨ 0 < σh)
    (hσg : 0 < σg) (hαg : 0 ≤ αg) (hσh : 0 ≤ σh) (hαh : 0 < αh)
    (hη_bar : 0 < η_bar) (hL₁_bar : 4 * ρ * L₁ * η_bar ≤ 1)
    (hβi : 0 < β_init) (hβi_le : β_init ≤ 1)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hq2 : q ≤ 2) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (hB_abs : (96 * κ * αg) ^ (p / (p - 1)) ≤ (B : ℝ))
    {f : E → ℝ} (hf_obj : IsWellDefinedObjective f fStar)
    (hf_quad : HasStepQuadraticBound N L₀ L₁ f)
    (hf_hess : HasGlobalHessianBound N M_H f) :
    let A := (p - 1) / p
    let K := 1 / q
    let C_δ := correctionConst q 1 5
    let sigmaEff := effectiveHessSigmaSplit κ ρ σh M_H q B
    let C_cond := (B : ℝ) ^ ((q - 1) / q) / (96 * κ * C_δ * ρ * αh)
    let C_init_gap := 4 * Δ₀ / ρ
    let c₁ := 48 * κ * σg / (B : ℝ) ^ A
    let c₂ := 48 * κ * C_δ * sigmaEff
    let C_mom := (c₁ ^ K * c₂ ^ A) ^ (1 / (A + K))
    let η₁ := (C_init_gap / (2 * C_mom * (T : ℝ))) ^ ((A + K) / (2 * A + K))
    let η₂ := (C_init_gap * C_cond ^ A / (c₁ * (T : ℝ))) ^ (1 / (1 + A))
    let η₃ := Real.sqrt (C_init_gap / (4 * ρ * L₀ * (T : ℝ)))
    let η₄ := min η_bar (c₁ / c₂)
    let η := min η₁ (min η₂ (min η₃ (min η₄ (C_cond * β_init))))
    let β := max ((c₂ * η / c₁) ^ (1 / (A + K))) (η / C_cond)
    ∀ (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β),
      HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
        traj.s traj.x traj.d traj.gBar traj.hBar →
      ∫ ω, f (traj.x 0 ω) ∂P - fStar ≤ Δ₀ →
      (8 * κ * ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) / ((T : ℝ) * β) ≤
        C_init_gap / ((T : ℝ) * η) →
      RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
        3 * C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
          (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) +
        3 * (C_init_gap * c₁ ^ (1 / A) * C_cond⁻¹) ^ (A / (1 + A)) *
          (T : ℝ) ^ (-((p - 1) / (2 * p - 1))) +
        3 * Real.sqrt (C_init_gap * (4 * ρ * L₀)) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
        2 * (C_init_gap / η₄) * (T : ℝ) ^ (-1 : ℝ) +
        2 * (C_init_gap / (β_init * C_cond)) * (T : ℝ) ^ (-1 : ℝ) := by
  intro A K C_δ sigmaEff C_cond C_init_gap c₁ c₂ C_mom η₁ η₂ η₃ η₄ η β
    traj hnoise hΔ_le he0_supp hint
  obtain ⟨hA, hK, hCδ, hsig, hc₁, hc₂, hsm, hgap, hη₄⟩ :=
    ransome_schedule_params_pos (by norm_num : (0 : ℝ) < 48) hN.1 hρ hΔ₀ hL₀ hf_hess.1 hMH_pos
      hσg hσh hη_bar hp1 hq1 hB
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  have hκpos : 0 < κ := zero_lt_one.trans_le hN.1
  have hCc : 0 < C_cond := by dsimp [C_cond]; positivity
  change 0 < A at hA; change 0 < K at hK; change 0 < C_δ at hCδ
  change 0 < c₁ at hc₁; change 0 < c₂ at hc₂; change 0 < C_init_gap at hgap; change 0 < η₄ at hη₄
  have hAK : 0 < A + K := add_pos hA hK
  have hCmom : 0 < C_mom := Real.rpow_pos_of_pos (by positivity) _
  have hη₁ : 0 < η₁ := Real.rpow_pos_of_pos (by positivity) _
  have hη₂ : 0 < η₂ := Real.rpow_pos_of_pos (by positivity) _
  have hη₃ : 0 < η₃ := Real.sqrt_pos.2 (by positivity)
  have hη : 0 < η := lt_min hη₁ (lt_min hη₂ (lt_min hη₃ (lt_min hη₄ (mul_pos hCc hβi))))
  have hη_le_η₄ : η ≤ η₄ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη_le_η₅ : η ≤ C_cond * β_init := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hη_desc : 2 * ρ * L₁ * η ≤ 1 / 2 := by
    have h1 : 4 * ρ * L₁ * η ≤ 1 := (mul_le_mul_of_nonneg_left (hη_le_η₄.trans (min_le_left _ _))
      (mul_nonneg (mul_nonneg (by norm_num) hρ.le) hf_quad.2.1)).trans hL₁_bar
    linarith
  have hβ0 : 0 < β := lt_max_of_lt_left (Real.rpow_pos_of_pos (div_pos (mul_pos hc₂ hη) hc₁) _)
  have hβ1 : β ≤ 1 := by
    refine max_le ?_ ?_
    · refine Real.rpow_le_one (div_nonneg (mul_nonneg hc₂.le hη.le) hc₁.le) ?_
        (one_div_nonneg.2 hAK.le)
      rw [div_le_one hc₁]
      exact (mul_le_mul_of_nonneg_left (hη_le_η₄.trans (min_le_right _ _)) hc₂.le).trans_eq
        (mul_div_cancel₀ c₁ hc₂.ne')
    · rw [div_le_one hCc]
      exact hη_le_η₅.trans (mul_le_of_le_one_right hCc.le hβi_le)
  have habs_grad : 24 * κ * αg / (B : ℝ) ^ A ≤ 1 / 4 :=
    batch_size_absorption_96 hN.1 hαg hp1 hB hB_abs
  have habs_hess : 24 * κ * C_δ * (ρ * αh / (B : ℝ) ^ ((q - 1) / q)) * η ≤ (1 / 4) * β := by
    have hBq : 0 < (B : ℝ) ^ ((q - 1) / q) := Real.rpow_pos_of_pos hBpos _
    have hη_le_βCc : η ≤ β * C_cond := (div_le_iff₀ hCc).1 (le_max_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hη_le_βCc
      (by positivity : 0 ≤ 24 * κ * C_δ * (ρ * αh / (B : ℝ) ^ ((q - 1) / q)))
    refine hmul.trans_eq ?_
    dsimp [C_cond]; field_simp [hBq.ne', hκpos.ne', hCδ.ne', hρ.ne', hαh.ne']; ring
  have hmaster := ransome_trajectory_explicit_bound_split hN_zero hN hρ hη hβ0 hβ1 hp1 hp2 hq1 hq2
    hB hT hη_desc habs_grad habs_hess hf_obj hf_quad hf_hess traj hnoise hΔ_le hint
  have hgen := ransome_convergence_general hT hp1 hq1 hgap hc₁ hc₂ hsm hCc hη₄ hβi
    hmaster he0_supp
  simpa [A, K, C_δ, sigmaEff, C_cond, C_init_gap, c₁, c₂, C_mom, η₁, η₂, η₃, η₄, η, β] using hgen

/-- **End-to-End 5-Rate Convergence under Global `L₀`-Smoothness
(main-paper Section 4.3, `L₁ = 0`)**:
specializes `ransome_trajectory_convergence` to `HasGlobalHessianBound N L₀ f` using
`HasGlobalHessianBound.hasStepQuadraticBound`. -/
theorem ransome_trajectory_convergence_of_globalHessian
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ fStar L₀ ρ Δ₀ p q σg αg σh αh η_bar β_init : ℝ} {B T : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 < ρ) (hΔ₀ : 0 < Δ₀) (hL₀ : 0 < L₀)
    (hσg : 0 < σg) (hαg : 0 ≤ αg) (hσh : 0 ≤ σh) (hαh : 0 < αh) (hη_bar : 0 < η_bar)
    (hβi : 0 < β_init) (hβi_le : β_init ≤ 1)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hq2 : q ≤ 2) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (hB_abs : (96 * κ * αg) ^ (p / (p - 1)) ≤ (B : ℝ))
    {f : E → ℝ} (hf_obj : IsWellDefinedObjective f fStar)
    (hf_hess : HasGlobalHessianBound N L₀ f) :
    let A := (p - 1) / p
    let K := 1 / q
    let C_δ := correctionConst q 1 5
    let sigmaEff := effectiveHessSigmaSplit κ ρ σh L₀ q B
    let C_cond := (B : ℝ) ^ ((q - 1) / q) / (96 * κ * C_δ * ρ * αh)
    let C_init_gap := 4 * Δ₀ / ρ
    let c₁ := 48 * κ * σg / (B : ℝ) ^ A
    let c₂ := 48 * κ * C_δ * sigmaEff
    let C_mom := (c₁ ^ K * c₂ ^ A) ^ (1 / (A + K))
    let η₁ := (C_init_gap / (2 * C_mom * (T : ℝ))) ^ ((A + K) / (2 * A + K))
    let η₂ := (C_init_gap * C_cond ^ A / (c₁ * (T : ℝ))) ^ (1 / (1 + A))
    let η₃ := Real.sqrt (C_init_gap / (4 * ρ * L₀ * (T : ℝ)))
    let η₄ := min η_bar (c₁ / c₂)
    let η := min η₁ (min η₂ (min η₃ (min η₄ (C_cond * β_init))))
    let β := max ((c₂ * η / c₁) ^ (1 / (A + K))) (η / C_cond)
    ∀ (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β),
      HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B traj.s traj.x
        traj.d traj.gBar traj.hBar →
      ∫ ω, f (traj.x 0 ω) ∂P - fStar ≤ Δ₀ →
      (8 * κ * ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) /
        ((T : ℝ) * β) ≤ C_init_gap / ((T : ℝ) * η) →
      RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
        3 * C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
          (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) +
        3 * (C_init_gap * c₁ ^ (1 / A) * C_cond⁻¹) ^ (A / (1 + A)) *
          (T : ℝ) ^ (-((p - 1) / (2 * p - 1))) +
        3 * Real.sqrt (C_init_gap * (4 * ρ * L₀)) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
        2 * (C_init_gap / η₄) * (T : ℝ) ^ (-1 : ℝ) +
        2 * (C_init_gap / (β_init * C_cond)) * (T : ℝ) ^ (-1 : ℝ) :=
  ransome_trajectory_convergence (L₁ := 0) (M_H := L₀) hN_zero hN hρ hΔ₀ hL₀ (Or.inl hL₀)
    hσg hαg hσh hαh hη_bar (by simp) hβi hβi_le hp1 hp2 hq1 hq2 hB hT hB_abs hf_obj
    (hf_hess.hasStepQuadraticBound hN_zero hN) hf_hess

private lemma ransome_convergence_bounded_moments_init
    {p q C_init_gap C_init_mom c₁ c₂ C_smooth η_bar : ℝ}
    {T : ℕ} (hT : 1 ≤ T) (hp1 : 1 < p) (hq1 : 1 < q)
    (hgap : 0 < C_init_gap) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hsm : 0 < C_smooth) (hηb : 0 < η_bar) :
    let A := (p - 1) / p
    let K := 1 / q
    let C_mom := (c₁ ^ K * c₂ ^ A) ^ (1 / (A + K))
    let η₁ := (C_init_gap / (2 * C_mom * (T : ℝ))) ^ ((A + K) / (2 * A + K))
    let η₃ := Real.sqrt (C_init_gap / (C_smooth * (T : ℝ)))
    let η := min η₁ (min η₃ η_bar)
    let β := (c₂ * η / c₁) ^ (1 / (A + K))
    ∀ {G_avg : ℝ},
      G_avg ≤ C_init_gap / ((T : ℝ) * η) + C_init_mom / ((T : ℝ) * β) +
        c₁ * β ^ A + c₂ * η * β ^ (-K) + C_smooth * η →
      C_init_mom / ((T : ℝ) * β) ≤ C_init_gap / ((T : ℝ) * η) →
      G_avg ≤
        3 * C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
          (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) +
        3 * Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
        2 * (C_init_gap / η_bar) * (T : ℝ) ^ (-1 : ℝ) := by
  intro A K C_mom η₁ η₃ η β G_avg hmaster hinit
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hA : 0 < A := div_pos (sub_pos.2 hp1) hp0
  have hK : 0 < K := one_div_pos.2 hq0
  have h2AK : 0 < 2 * A + K := by linarith
  have hCmom : 0 < C_mom := Real.rpow_pos_of_pos (by positivity) _
  have hη₁ : 0 < η₁ := Real.rpow_pos_of_pos (by positivity) _
  have hη₃ : 0 < η₃ := Real.sqrt_pos.2 (by positivity)
  have hcor := ransome_convergence_bounded_moments (η_bar := η_bar) hT hp1 hq1 hgap hc₁ hc₂ hsm hηb
    (G_avg := G_avg - C_init_gap / ((T : ℝ) * η)) (by linarith)
  have hmin_split : 1 / η ≤ 1 / η₁ + 1 / η₃ + 1 / η_bar := by
    have s1 := one_div_min_le_add hη₁ (lt_min hη₃ hηb)
    have s2 := one_div_min_le_add hη₃ hηb
    dsimp [η]; linarith
  have hdrift_split : C_init_gap / ((T : ℝ) * η) ≤
      C_init_gap / ((T : ℝ) * η₁) + C_init_gap / ((T : ℝ) * η₃) +
        C_init_gap / ((T : ℝ) * η_bar) := by
    have hmul := mul_le_mul_of_nonneg_left hmin_split (by positivity : 0 ≤ C_init_gap / (T : ℝ))
    have hrew : ∀ x : ℝ, C_init_gap / (T : ℝ) * (1 / x) = C_init_gap / ((T : ℝ) * x) := fun x ↦ by
      field_simp
    simpa only [mul_add, hrew] using hmul
  have hrate1 : C_init_gap / ((T : ℝ) * η₁) =
      C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
        (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) := by
    dsimp [η₁]
    rw [div_mul_eq_div_div, ← div_div, Real.div_rpow (by positivity) hTpos.le, div_eq_mul_inv,
      div_eq_mul_inv, inv_div, div_eq_mul_inv, ← Real.rpow_neg (by positivity),
      show -((A + K) / (2 * A + K)) = -(A + K) / (2 * A + K) by ring]
    have hTexp : (T : ℝ)⁻¹ * (T : ℝ) ^ ((A + K) / (2 * A + K)) =
        (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) := by
      conv_lhs => rw [← Real.rpow_neg_one (T : ℝ), ← Real.rpow_add hTpos]
      congr 1; dsimp [A, K]; field_simp [hp0.ne', hq0.ne', h2AK.ne']; ring
    rw [← hTexp]; ring
  have hrate3 : C_init_gap / ((T : ℝ) * η₃) =
      Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp [η₃]
    rw [Real.sqrt_div hgap.le, Real.sqrt_mul hsm.le]
    have hgap_half : C_init_gap / Real.sqrt C_init_gap = Real.sqrt C_init_gap := by
      rw [div_eq_iff (Real.sqrt_ne_zero'.2 hgap), Real.mul_self_sqrt hgap.le]
    rw [show C_init_gap / ((T : ℝ) * (Real.sqrt C_init_gap /
          (Real.sqrt C_smooth * Real.sqrt (T : ℝ)))) =
        (C_init_gap / Real.sqrt C_init_gap) * Real.sqrt C_smooth *
          ((T : ℝ)⁻¹ * Real.sqrt (T : ℝ)) by simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring,
      hgap_half, ← Real.sqrt_mul hgap.le, ← Real.rpow_neg_one, Real.sqrt_eq_rpow (T : ℝ),
      ← Real.rpow_add hTpos]
    congr 2; norm_num
  have hrate4 : C_init_gap / ((T : ℝ) * η_bar) = (C_init_gap / η_bar) * (T : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]; ring
  linarith [hcor, hdrift_split, hrate1, hrate3, hrate4]

/-- **End-to-End 3-Rate Convergence with Affine Gradient Noise (`0 ≤ αg`, `αh = 0`)**:
when Hessian HVP noise has bounded `q`-th moments (`αh = 0`) while gradient noise may satisfy
affine heavy-tailed growth (`0 ≤ αg`) with batch-size absorption `B ≥ (96 κ αg)^(p / (p - 1))`,
the coupled step-momentum constraint `C_cond` becomes vacuous (`C_cond → ∞`) and optimal
`η = min(η₁, η₃, η₄)`, `β = (c₂ η / c₁)^(1 / (A + K))` yield the 3-rate bound with prefactors
`(3, 3, 2)`. -/
theorem ransome_trajectory_convergence_of_alpha_hess_zero
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ fStar L₀ L₁ M_H ρ Δ₀ p q σg αg σh η_bar : ℝ} {B T : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 < ρ) (hΔ₀ : 0 < Δ₀) (hL₀ : 0 < L₀)
    (hMH_pos : 0 < M_H ∨ 0 < σh)
    (hσg : 0 < σg) (hαg : 0 ≤ αg) (hσh : 0 ≤ σh)
    (hη_bar : 0 < η_bar) (hL₁_bar : 4 * ρ * L₁ * η_bar ≤ 1)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hq2 : q ≤ 2) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (hB_abs : (96 * κ * αg) ^ (p / (p - 1)) ≤ (B : ℝ))
    {f : E → ℝ} (hf_obj : IsWellDefinedObjective f fStar)
    (hf_quad : HasStepQuadraticBound N L₀ L₁ f)
    (hf_hess : HasGlobalHessianBound N M_H f) :
    let A := (p - 1) / p
    let K := 1 / q
    let C_δ := correctionConst q 1 5
    let sigmaEff := effectiveHessSigmaSplit κ ρ σh M_H q B
    let C_init_gap := 4 * Δ₀ / ρ
    let c₁ := 48 * κ * σg / (B : ℝ) ^ A
    let c₂ := 48 * κ * C_δ * sigmaEff
    let C_smooth := 4 * ρ * L₀
    let C_mom := (c₁ ^ K * c₂ ^ A) ^ (1 / (A + K))
    let η₁ := (C_init_gap / (2 * C_mom * (T : ℝ))) ^ ((A + K) / (2 * A + K))
    let η₃ := Real.sqrt (C_init_gap / (C_smooth * (T : ℝ)))
    let η₄ := min η_bar (c₁ / c₂)
    let η := min η₁ (min η₃ η₄)
    let β := (c₂ * η / c₁) ^ (1 / (A + K))
    ∀ (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β),
      HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh 0 B traj.s traj.x
        traj.d traj.gBar traj.hBar →
      ∫ ω, f (traj.x 0 ω) ∂P - fStar ≤ Δ₀ →
      (8 * κ * ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) / ((T : ℝ) * β) ≤
        C_init_gap / ((T : ℝ) * η) →
      RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
        3 * C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
          (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) +
        3 * Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
        2 * (C_init_gap / η₄) * (T : ℝ) ^ (-1 : ℝ) := by
  intro A K C_δ sigmaEff C_init_gap c₁ c₂ C_smooth C_mom η₁ η₃ η₄ η β
    traj hnoise hΔ_le he0_supp hint
  obtain ⟨hA, hK, _, _, hc₁, hc₂, hsm, hgap, hη₄⟩ :=
    ransome_schedule_params_pos (by norm_num : (0 : ℝ) < 48) hN.1 hρ hΔ₀ hL₀ hf_hess.1 hMH_pos
      hσg hσh hη_bar hp1 hq1 hB
  change 0 < A at hA; change 0 < K at hK
  change 0 < c₁ at hc₁; change 0 < c₂ at hc₂; change 0 < C_smooth at hsm
  change 0 < C_init_gap at hgap; change 0 < η₄ at hη₄
  have hAK : 0 < A + K := add_pos hA hK
  have hCmom : 0 < C_mom := Real.rpow_pos_of_pos (by positivity) _
  have hη₁ : 0 < η₁ := Real.rpow_pos_of_pos (by positivity) _
  have hη₃ : 0 < η₃ := Real.sqrt_pos.2 (by positivity)
  have hη : 0 < η := lt_min hη₁ (lt_min hη₃ hη₄)
  have hη_le_η₄ : η ≤ η₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hη_desc : 2 * ρ * L₁ * η ≤ 1 / 2 := by
    have h1 : 4 * ρ * L₁ * η ≤ 1 := (mul_le_mul_of_nonneg_left (hη_le_η₄.trans (min_le_left _ _))
      (mul_nonneg (mul_nonneg (by norm_num) hρ.le) hf_quad.2.1)).trans hL₁_bar
    linarith
  have hβ0 : 0 < β := Real.rpow_pos_of_pos (by positivity) _
  have hβ1 : β ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ (one_div_nonneg.2 hAK.le)
    rw [div_le_one hc₁]
    exact (mul_le_mul_of_nonneg_left (hη_le_η₄.trans (min_le_right _ _)) hc₂.le).trans_eq
      (mul_div_cancel₀ c₁ hc₂.ne')
  have habs_grad : 24 * κ * αg / (B : ℝ) ^ A ≤ 1 / 4 :=
    batch_size_absorption_96 hN.1 hαg hp1 hB hB_abs
  have habs_hess : 24 * κ * C_δ * (ρ * 0 / (B : ℝ) ^ ((q - 1) / q)) * η ≤ (1 / 4) * β := by
    have hnn : 0 ≤ (1 / 4 : ℝ) * β := by positivity
    simpa using hnn
  have hmaster := ransome_trajectory_explicit_bound_split hN_zero hN hρ hη hβ0 hβ1 hp1 hp2 hq1 hq2
    hB hT hη_desc habs_grad habs_hess hf_obj hf_quad hf_hess traj hnoise hΔ_le hint
  have hcor := ransome_convergence_bounded_moments_init hT hp1 hq1 hgap hc₁ hc₂ hsm hη₄
    hmaster he0_supp
  simpa [A, K, C_δ, sigmaEff, C_init_gap, c₁, c₂, C_smooth, C_mom, η₁, η₃, η₄, η, β] using hcor

/-- **End-to-End Bounded-Moments 3-Rate Convergence (Corollary D.2, Eq. 969)**:
for global `L₀`-smoothness (`L₁ = 0`) and bounded `(p, q)` moments (`αg = αh = 0`) with
`e₀ = 0` (exact initialization `m₀ = ∇f(x₀)`), optimal `η = min(η₁, η₃, η_bar, c₁ / c₂)` and
`β = (c₂ η / c₁)^(1 / (A + K))` yield the 3-rate bound. -/
theorem ransome_trajectory_convergence_bounded_moments
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ fStar L₀ ρ Δ₀ p q σg σh η_bar : ℝ} {B T : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 < ρ) (hΔ₀ : 0 < Δ₀) (hL₀ : 0 < L₀)
    (hσg : 0 < σg) (hσh : 0 ≤ σh) (hη_bar : 0 < η_bar)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hq2 : q ≤ 2) (hB : 1 ≤ B) (hT : 1 ≤ T)
    {f : E → ℝ} (hf_obj : IsWellDefinedObjective f fStar)
    (hf_hess : HasGlobalHessianBound N L₀ f) :
    let A := (p - 1) / p
    let K := 1 / q
    let sigmaEff := effectiveHessSigmaSplit κ ρ σh L₀ q B
    let C_init_gap := 4 * Δ₀ / ρ
    let c₁ := 32 * κ * σg / (B : ℝ) ^ A
    let c₂ := 32 * κ * correctionConst q 1 5 * sigmaEff
    let C_smooth := 4 * ρ * L₀
    let C_mom := (c₁ ^ K * c₂ ^ A) ^ (1 / (A + K))
    let η₁ := (C_init_gap / (2 * C_mom * (T : ℝ))) ^ ((A + K) / (2 * A + K))
    let η₃ := Real.sqrt (C_init_gap / (C_smooth * (T : ℝ)))
    let η₄ := min η_bar (c₁ / c₂)
    let η := min η₁ (min η₃ η₄)
    let β := (c₂ * η / c₁) ^ (1 / (A + K))
    ∀ (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β),
      HasAffineHeavyTailedNoise P ℱ N f p q σg 0 σh 0 B
        traj.s traj.x traj.d traj.gBar traj.hBar →
      ∫ ω, f (traj.x 0 ω) ∂P - fStar ≤ Δ₀ →
      (∀ ω, traj.m 0 ω = gradient f (traj.x 0 ω)) →
      RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
        2 * C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
          (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) +
        2 * Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
        (C_init_gap / η₄) * (T : ℝ) ^ (-1 : ℝ) := by
  intro A K sigmaEff C_init_gap c₁ c₂ C_smooth C_mom η₁ η₃ η₄ η β
    traj hnoise hΔ_le he0 hint
  obtain ⟨hA, hK, _, _, hc₁, hc₂, hsm, hgap, hη₄⟩ :=
    ransome_schedule_params_pos (by norm_num : (0 : ℝ) < 32) hN.1 hρ hΔ₀ hL₀ hL₀.le (Or.inl hL₀)
      hσg hσh hη_bar hp1 hq1 hB
  change 0 < A at hA; change 0 < K at hK
  have hc₁' : 0 < c₁ := by dsimp [c₁]; exact hc₁
  have hc₂' : 0 < c₂ := by dsimp [c₂, sigmaEff]; exact hc₂
  have hsm' : 0 < C_smooth := by dsimp [C_smooth]; exact hsm
  have hgap' : 0 < C_init_gap := by dsimp [C_init_gap]; exact hgap
  have hη₄' : 0 < η₄ := by dsimp [η₄, c₁, c₂, sigmaEff]; exact hη₄
  have hAK : 0 < A + K := add_pos hA hK
  have hCmom : 0 < C_mom := Real.rpow_pos_of_pos (by positivity) _
  have hη₁ : 0 < η₁ := Real.rpow_pos_of_pos (by positivity) _
  have hη₃ : 0 < η₃ := Real.sqrt_pos.2 (by positivity)
  have hη : 0 < η := lt_min hη₁ (lt_min hη₃ hη₄')
  have hη_le_c : η ≤ c₁ / c₂ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hβ0 : 0 < β := Real.rpow_pos_of_pos (by positivity) _
  have hβ1 : β ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ (one_div_nonneg.2 hAK.le)
    rw [div_le_one hc₁']
    exact (mul_le_mul_of_nonneg_left hη_le_c hc₂'.le).trans_eq (mul_div_cancel₀ c₁ hc₂'.ne')
  have he0_eq : ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P = 0 := by
    simp only [fun ω ↦ sub_eq_zero.2 (he0 ω), norm_zero, integral_zero]
  have hmaster := ransome_master_of_trajectory hN_zero hN hρ hη hβ0 hβ1 hp1 hp2 hq1 hq2 hB hT
    (by simp) hf_obj (hf_hess.hasStepQuadraticBound hN_zero hN) hf_hess traj hnoise hΔ_le hint
  rw [he0_eq, mul_zero, zero_div, add_zero] at hmaster
  have hcor := ransome_convergence_bounded_moments hT hp1 hq1 hgap' hc₁' hc₂' hsm' hη₄' hmaster
  simpa [A, K, sigmaEff, C_init_gap, c₁, c₂, C_smooth, C_mom, η₁, η₃, η₄, η, β] using hcor

/-- **End-to-End Finite-Variance `O(T^{-1/3})` Convergence (`p = q = 2`, Eq. 977)**:
specializes `ransome_trajectory_convergence_bounded_moments` to `p = q = 2`. -/
theorem ransome_trajectory_convergence_finite_variance
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ fStar L₀ ρ Δ₀ σg σh η_bar : ℝ} {B T : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 < ρ) (hΔ₀ : 0 < Δ₀) (hL₀ : 0 < L₀)
    (hσg : 0 < σg) (hσh : 0 ≤ σh) (hη_bar : 0 < η_bar) (hB : 1 ≤ B) (hT : 1 ≤ T)
    {f : E → ℝ} (hf_obj : IsWellDefinedObjective f fStar)
    (hf_hess : HasGlobalHessianBound N L₀ f) :
    let C_δ := correctionConst 2 1 5
    let sigmaEff := effectiveHessSigmaSplit κ ρ σh L₀ 2 B
    let C_init_gap := 4 * Δ₀ / ρ
    let c₁ := 32 * κ * σg / (B : ℝ) ^ (1 / 2 : ℝ)
    let c₂ := 32 * κ * C_δ * sigmaEff
    let C_smooth := 4 * ρ * L₀
    let C_mom := Real.sqrt (c₁ * c₂)
    let η₁ := (C_init_gap / (2 * C_mom * (T : ℝ))) ^ (2 / 3 : ℝ)
    let η₃ := Real.sqrt (C_init_gap / (C_smooth * (T : ℝ)))
    let η₄ := min η_bar (c₁ / c₂)
    let η := min η₁ (min η₃ η₄)
    let β := c₂ * η / c₁
    ∀ (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β),
      HasAffineHeavyTailedNoise P ℱ N f 2 2 σg 0 σh 0 B
        traj.s traj.x traj.d traj.gBar traj.hBar →
      ∫ ω, f (traj.x 0 ω) ∂P - fStar ≤ Δ₀ →
      (∀ ω, traj.m 0 ω = gradient f (traj.x 0 ω)) →
      RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f 2 2 →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
        2 * C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(2 / 3 : ℝ)) *
          (T : ℝ) ^ (-(1 / 3 : ℝ)) +
        2 * Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
        (C_init_gap / η₄) * (T : ℝ) ^ (-1 : ℝ) := by
  intro C_δ sigmaEff C_init_gap c₁ c₂ C_smooth C_mom η₁ η₃ η₄ η β
  have hcor := ransome_trajectory_convergence_bounded_moments (P := P) (ℱ := ℱ) hN_zero hN
    hρ hΔ₀ hL₀ hσg hσh hη_bar one_lt_two le_rfl one_lt_two le_rfl hB hT hf_obj hf_hess
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.1
  have hc₁_nn : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂_nn : 0 ≤ c₂ := by
    dsimp [c₂, C_δ, sigmaEff]; rw [correctionConst_def, effectiveHessSigmaSplit_def]
    have := hf_hess.1; positivity
  have hCmom_raw :
      (32 * κ * σg / (B : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) *
        (32 * κ * correctionConst 2 1 5 * effectiveHessSigmaSplit κ ρ σh L₀ 2 B) ^
          (1 / 2 : ℝ) = C_mom := by
    dsimp [C_mom, c₁, c₂, C_δ, sigmaEff]; rw [← Real.mul_rpow hc₁_nn hc₂_nn, Real.sqrt_eq_rpow]
  dsimp only [C_δ, sigmaEff, C_init_gap, c₁, c₂, C_smooth, η₁, η₃, η₄, η, β] at hcor ⊢
  rw [show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, div_one, Real.rpow_one, Real.rpow_one, hCmom_raw,
    show (1 : ℝ) / (2 * (1 / 2) + 1 / 2) = 2 / 3 by norm_num,
    show -(1 : ℝ) / (2 * (1 / 2) + 1 / 2) = -(2 / 3 : ℝ) by norm_num,
    show -((2 : ℝ) * (2 - 1) / (2 * 2 * (2 - 1) + 2)) = -(1 / 3 : ℝ) by norm_num] at hcor
  exact hcor

end EndToEndRanSomeConvergence

end Papers.arxiv_2602_06824
