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

public import Papers.arxiv_2602_06824.ErrorRecursion
public import Papers.arxiv_2602_06824.SteinIdentities

/-!
# Algebraic Convergence Rate Bounds for RanSOM-E and RanSOM-B

Formalizes algebraic step-size tuning, batch-size absorption, and constrained/unconstrained master
rate bounds supporting Section 4 and Appendix C.10–C.11 of
`preprint.tex` and `appendix_body.tex` (`arXiv:2602.06824v3`):
- `ransome_explicit_bound_of_coeff`, `ransome_explicit_bound`,
  `ransome_explicit_bound_split_of_coeff`, & `ransome_explicit_bound_split`: five-term upper bounds
  on the average dual gradient norm `G_avg = (1/T) ∑_{t < T} E[‖∇f(x_t)‖_*]` under batch-size and
  step-size noise absorption.
- `ransome_convergence_general`: five-rate convergence theorem for unconstrained RanSOM-E under
  heavy-tailed `(p, q)` noise and affine variance growth.
- `ransome_convergence_bounded_moments` & `ransome_convergence_finite_variance`: three-rate
  bounded-moment corollary and `O(T^{-1/3})` specialization at `p = q = 2`.
- `ransomb_convex_feasibility` & `ransomb_descent_inequality`: iterate feasibility and one-step
  `frankWolfeGapGrad` descent inequality for constrained RanSOM-B.
- `ransomb_convergence_general` & `ransomb_convergence_finite_variance`: three-rate Frank–Wolfe gap
  convergence for constrained RanSOM-B and its `O(T^{-1/3})` specialization at `p = q = 2`.

Direct pointwise `(L_0, L_1)` convergence bounds matching `\label{thm:app:conv-e}`, and
`\label{prop:app:restart}` live in `TuningAndRestarts.lean`
and `PointwiseConvergence.lean`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_06824

open Filter MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

/-! ### Unconstrained RanSOM-E explicit bound and 5-rate convergence -/

section UnconstrainedConvergence

/-- Batch-size absorption bound (Eq. 898): if `B ≥ (64 * κ * α_g) ^ (p / (p - 1))` with `1 < p`,
`κ ≥ 1`, `α_g ≥ 0`, and `1 ≤ B`, then `16 * κ * α_g / B ^ ((p - 1) / p) ≤ 1 / 4`. -/
theorem batch_size_absorption (p : ℝ) {κ α_g : ℝ} (hκ : 1 ≤ κ) (hα : 0 ≤ α_g) (hp1 : 1 < p)
    (B : ℕ) (hB1 : 1 ≤ B) (hB : (64 * κ * α_g) ^ (p / (p - 1)) ≤ (B : ℝ)) :
    16 * κ * α_g / (B : ℝ) ^ ((p - 1) / p) ≤ 1 / 4 := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp1
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hB1)
  have h1 : ((64 * κ * α_g) ^ (p / (p - 1))) ^ ((p - 1) / p) ≤ (B : ℝ) ^ ((p - 1) / p) :=
    Real.rpow_le_rpow (by positivity) hB (div_nonneg hp1_pos.le hp0.le)
  rw [← Real.rpow_mul (by positivity),
    show p / (p - 1) * ((p - 1) / p) = 1 by field_simp [hp0.ne', hp1_pos.ne'],
    Real.rpow_one] at h1
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hBpos _) zero_lt_four]
  linarith

/-- **Coefficient-Parameterized Five-Term Master Bound for RanSOM-E (Eq. 925)**:
combines the telescoped one-step descent inequality with `average_error_bound_of_coeff` for an
arbitrary non-negative noise prefactor `K_err` and absorbs the affine gradient and Hessian noise
terms under `4 * κ * K_err * α_g / B^((p-1)/p) ≤ 1/4` and
`4 * κ * K_err * C_δ * alphaBarH * η ≤ (1/4) * β * B^((q-1)/q)`. -/
theorem ransome_explicit_bound_of_coeff (K_err : ℝ) (hK_err : 0 ≤ K_err)
    {ρ η β κ C_s L₀ σ_g α_g sigmaBarH alphaBarH C_δ p q Δ₀ e₀ : ℝ}
    {B T : ℕ} (hB : 1 ≤ B) (hT : 1 ≤ T)
    (hρ : 0 < ρ) (hη : 0 < η) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hκ : 1 ≤ κ)
    (hσg : 0 ≤ σ_g) (hαg : 0 ≤ α_g) (hσh : 0 ≤ sigmaBarH) (hαh : 0 ≤ alphaBarH) (hCδ : 0 ≤ C_δ)
    (hp1 : 1 < p) (hq1 : 1 < q) (he₀ : 0 ≤ e₀)
    {G E : ℕ → ℝ} (hG_nn : ∀ t, 0 ≤ G t) (hE0 : E 0 = e₀)
    (hdesc_sum : (ρ * η / 2) * ∑ t ∈ Finset.range T, G t ≤
      Δ₀ + 2 * ρ * κ * η * ∑ t ∈ Finset.range T, E t +
        (T : ℝ) * (C_s * ρ ^ 2 * L₀ / 2) * η ^ 2)
    (herr_step : ∀ t < T - 1,
      E (t + 1) ≤
        (1 - β) ^ (t + 1) * E 0 +
          K_err * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
          K_err * β * α_g / (B : ℝ) ^ ((p - 1) / p) *
            ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * G (j + 1) +
          K_err * (1 - β) * η * β ^ (-(1 / q)) * C_δ / (B : ℝ) ^ ((q - 1) / q) * sigmaBarH +
          K_err * (1 - β) * η * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q) *
            ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * G (j + 1))
    (habs_grad : 4 * κ * K_err * α_g / (B : ℝ) ^ ((p - 1) / p) ≤ 1 / 4)
    (habs_hess : 4 * κ * K_err * C_δ * alphaBarH * η ≤ (1 / 4) * β * (B : ℝ) ^ ((q - 1) / q)) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, G t ≤
      (4 * Δ₀ / ρ) / ((T : ℝ) * η) +
        (8 * κ * e₀) / ((T : ℝ) * β) +
        (8 * κ * K_err * σ_g / (B : ℝ) ^ ((p - 1) / p)) * β ^ ((p - 1) / p) +
        (8 * κ * K_err * C_δ * sigmaBarH / (B : ℝ) ^ ((q - 1) / q)) * η * β ^ (-(1 / q)) +
        (2 * C_s * ρ * L₀) * η := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  set G_avg : ℝ := (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, G t
  set E_avg : ℝ := (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, E t
  have hG_avg_nn : 0 ≤ G_avg :=
    mul_nonneg (one_div_nonneg.2 hTpos.le) (Finset.sum_nonneg fun t _ ↦ hG_nn t)
  have h1β : 1 - β ≤ 1 := by linarith
  have havg := average_error_bound_of_coeff hK_err hβ0 hβ1 hη hσg hαg hσh hαh hCδ hp1 hq1 hB hT
    (by linarith [hE0]) hG_nn (fun t ht ↦ (herr_step t ht).trans_eq (by ring))
  rw [hE0] at havg
  have hden_pos : 0 < (T : ℝ) * (ρ * η / 2) := by positivity
  have hG_step1 : G_avg ≤ 2 * Δ₀ / (ρ * (T : ℝ) * η) + 4 * κ * E_avg + C_s * ρ * L₀ * η := by
    have hdiv := div_le_div_of_nonneg_right hdesc_sum hden_pos.le
    have h1 : ((ρ * η / 2) * ∑ t ∈ Finset.range T, G t) / ((T : ℝ) * (ρ * η / 2)) = G_avg := by
      dsimp [G_avg]
      rw [div_eq_iff (mul_ne_zero hTpos.ne' (by positivity))]
      field_simp [hTpos.ne']
    have h2 : (Δ₀ + 2 * ρ * κ * η * ∑ t ∈ Finset.range T, E t +
          (T : ℝ) * (C_s * ρ ^ 2 * L₀ / 2) * η ^ 2) / ((T : ℝ) * (ρ * η / 2)) =
        2 * Δ₀ / (ρ * (T : ℝ) * η) + 4 * κ * E_avg + C_s * ρ * L₀ * η := by
      dsimp [E_avg]; field_simp [hTpos.ne', hρ.ne', hη.ne']; ring
    rw [h1, h2] at hdiv
    exact hdiv
  have h4κE : 4 * κ * E_avg ≤
      (4 * κ * e₀) / ((T : ℝ) * β) +
        (4 * κ * K_err * σ_g / (B : ℝ) ^ ((p - 1) / p)) * β ^ ((p - 1) / p) +
        (4 * κ * K_err * α_g / (B : ℝ) ^ ((p - 1) / p)) * G_avg +
        (4 * κ * K_err * C_δ * sigmaBarH / (B : ℝ) ^ ((q - 1) / q)) * η * β ^ (-(1 / q)) +
        (4 * κ * K_err * η * β⁻¹ * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q)) * G_avg := by
    have hmul := mul_le_mul_of_nonneg_left havg (by positivity : 0 ≤ 4 * κ)
    have hexp_p : 1 - 1 / p = (p - 1) / p := by field_simp [hp0.ne']
    rw [hexp_p] at hmul
    have hnn1 : 0 ≤ (4 * κ * K_err * C_δ * sigmaBarH / (B : ℝ) ^ ((q - 1) / q)) * η *
        β ^ (-(1 / q)) := by positivity
    have hnn2 : 0 ≤ (4 * κ * K_err * η * β⁻¹ * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q)) *
        G_avg := by positivity
    have hle1 := mul_le_of_le_one_left hnn1 h1β
    have hle2 := mul_le_of_le_one_left hnn2 h1β
    have hrew : 4 * κ * (e₀ / (β * (T : ℝ)) +
          K_err * β ^ ((p - 1) / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
          K_err * α_g / (B : ℝ) ^ ((p - 1) / p) * G_avg +
          (1 - β) * (K_err * η * β ^ (-(1 / q)) * C_δ / (B : ℝ) ^ ((q - 1) / q) * sigmaBarH) +
          (1 - β) * (K_err * η * β⁻¹ * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q) * G_avg)) =
        (4 * κ * e₀) / ((T : ℝ) * β) +
          (4 * κ * K_err * σ_g / (B : ℝ) ^ ((p - 1) / p)) * β ^ ((p - 1) / p) +
          (4 * κ * K_err * α_g / (B : ℝ) ^ ((p - 1) / p)) * G_avg +
          (1 - β) * ((4 * κ * K_err * C_δ * sigmaBarH / (B : ℝ) ^ ((q - 1) / q)) * η *
            β ^ (-(1 / q))) +
          (1 - β) * ((4 * κ * K_err * η * β⁻¹ * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q)) *
            G_avg) := by
      ring
    rw [hrew] at hmul
    linarith
  have habs_hess' :
      4 * κ * K_err * η * β⁻¹ * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hBpos _) zero_lt_four]
    have hmul := mul_le_mul_of_nonneg_right habs_hess (inv_nonneg.2 hβ0.le)
    have hrew : 4 * κ * K_err * C_δ * alphaBarH * η * β⁻¹ =
        4 * κ * K_err * η * β⁻¹ * C_δ * alphaBarH := by ring
    have hrew2 : 1 / 4 * β * (B : ℝ) ^ ((q - 1) / q) * β⁻¹ =
        (1 / 4 * (B : ℝ) ^ ((q - 1) / q)) * (β * β⁻¹) := by ring
    rw [hrew, hrew2, mul_inv_cancel₀ hβ0.ne', mul_one] at hmul
    linarith
  have hhalf : (1 / 2 : ℝ) * G_avg ≤
      2 * Δ₀ / (ρ * (T : ℝ) * η) +
        (4 * κ * e₀) / ((T : ℝ) * β) +
        (4 * κ * K_err * σ_g / (B : ℝ) ^ ((p - 1) / p)) * β ^ ((p - 1) / p) +
        (4 * κ * K_err * C_δ * sigmaBarH / (B : ℝ) ^ ((q - 1) / q)) * η * β ^ (-(1 / q)) +
        C_s * ρ * L₀ * η := by
    have h1 := mul_le_mul_of_nonneg_right habs_grad hG_avg_nn
    have h2 := mul_le_mul_of_nonneg_right habs_hess' hG_avg_nn
    linarith [hG_step1, h4κE]
  have h2mul := mul_le_mul_of_nonneg_left hhalf zero_le_two
  have hlhs : 2 * ((1 / 2 : ℝ) * G_avg) = G_avg := by ring
  have hrhs : 2 * (2 * Δ₀ / (ρ * (T : ℝ) * η) +
        (4 * κ * e₀) / ((T : ℝ) * β) +
        (4 * κ * K_err * σ_g / (B : ℝ) ^ ((p - 1) / p)) * β ^ ((p - 1) / p) +
        (4 * κ * K_err * C_δ * sigmaBarH / (B : ℝ) ^ ((q - 1) / q)) * η * β ^ (-(1 / q)) +
        C_s * ρ * L₀ * η) =
      (4 * Δ₀ / ρ) / ((T : ℝ) * η) +
        (8 * κ * e₀) / ((T : ℝ) * β) +
        (8 * κ * K_err * σ_g / (B : ℝ) ^ ((p - 1) / p)) * β ^ ((p - 1) / p) +
        (8 * κ * K_err * C_δ * sigmaBarH / (B : ℝ) ^ ((q - 1) / q)) * η * β ^ (-(1 / q)) +
        (2 * C_s * ρ * L₀) * η := by ring
  rw [hlhs, hrhs] at h2mul
  exact h2mul

/-- **Explicit five-term master bound for RanSOM-E (Eq. 925)**:
combines the telescoped one-step descent inequality with `average_error_bound` and absorbs the
affine gradient and Hessian noise terms under `16 κ α_g / B^((p-1)/p) ≤ 1/4` and
`16 κ C_δ alphaBarH η ≤ (1/4) β B^((q-1)/q)`. -/
theorem ransome_explicit_bound {ρ η β κ C_s L₀ σ_g α_g sigmaBarH alphaBarH C_δ p q Δ₀ e₀ : ℝ}
    {B T : ℕ} (hB : 1 ≤ B) (hT : 1 ≤ T)
    (hρ : 0 < ρ) (hη : 0 < η) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hκ : 1 ≤ κ)
    (hσg : 0 ≤ σ_g) (hαg : 0 ≤ α_g) (hσh : 0 ≤ sigmaBarH) (hαh : 0 ≤ alphaBarH) (hCδ : 0 ≤ C_δ)
    (hp1 : 1 < p) (hq1 : 1 < q) (he₀ : 0 ≤ e₀)
    {G E : ℕ → ℝ} (hG_nn : ∀ t, 0 ≤ G t) (hE0 : E 0 = e₀)
    (hdesc_sum : (ρ * η / 2) * ∑ t ∈ Finset.range T, G t ≤
      Δ₀ + 2 * ρ * κ * η * ∑ t ∈ Finset.range T, E t +
        (T : ℝ) * (C_s * ρ ^ 2 * L₀ / 2) * η ^ 2)
    (herr_step : ∀ t < T - 1,
      E (t + 1) ≤
        (1 - β) ^ (t + 1) * E 0 +
          4 * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
          4 * β * α_g / (B : ℝ) ^ ((p - 1) / p) *
            ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * G (j + 1) +
          4 * (1 - β) * η * β ^ (-(1 / q)) * C_δ / (B : ℝ) ^ ((q - 1) / q) * sigmaBarH +
          4 * (1 - β) * η * C_δ * alphaBarH / (B : ℝ) ^ ((q - 1) / q) *
            ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * G (j + 1))
    (habs_grad : 16 * κ * α_g / (B : ℝ) ^ ((p - 1) / p) ≤ 1 / 4)
    (habs_hess : 16 * κ * C_δ * alphaBarH * η ≤ (1 / 4) * β * (B : ℝ) ^ ((q - 1) / q)) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, G t ≤
      (4 * Δ₀ / ρ) / ((T : ℝ) * η) +
        (8 * κ * e₀) / ((T : ℝ) * β) +
        (32 * κ * σ_g / (B : ℝ) ^ ((p - 1) / p)) * β ^ ((p - 1) / p) +
        (32 * κ * C_δ * sigmaBarH / (B : ℝ) ^ ((q - 1) / q)) * η * β ^ (-(1 / q)) +
        (2 * C_s * ρ * L₀) * η :=
  (ransome_explicit_bound_of_coeff 4 (by norm_num) hB hT hρ hη hβ0 hβ1 hκ hσg hαg hσh hαh hCδ
    hp1 hq1 he₀ hG_nn hE0 hdesc_sum herr_step
    (le_of_eq_of_le (by ring) habs_grad) (le_of_eq_of_le (by ring) habs_hess)).trans_eq (by ring)

/-- **Coefficient-Parameterized Batch-Resolved Five-Term Master Bound for RanSOM-E (Eq. 925)**:
sharp version of `ransome_explicit_bound_of_coeff` matching `average_error_bound_split_of_coeff`,
keeping the single-step Stein discretization error unscaled by `B^(-(q-1)/q)` inside `sigmaEff`
and `alphaEff` while absorbing `4 * κ * K_err * C_δ * alphaEff * η ≤ (1/4) * β`. -/
theorem ransome_explicit_bound_split_of_coeff (K_err : ℝ) (hK_err : 0 ≤ K_err)
    {ρ η β κ C_s L₀ σ_g α_g sigmaEff alphaEff C_δ p q Δ₀ e₀ : ℝ}
    {B T : ℕ} (hB : 1 ≤ B) (hT : 1 ≤ T)
    (hρ : 0 < ρ) (hη : 0 < η) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hκ : 1 ≤ κ)
    (hσg : 0 ≤ σ_g) (hαg : 0 ≤ α_g) (hσe : 0 ≤ sigmaEff) (hαe : 0 ≤ alphaEff) (hCδ : 0 ≤ C_δ)
    (hp1 : 1 < p) (hq1 : 1 < q) (he₀ : 0 ≤ e₀)
    {G E : ℕ → ℝ} (hG_nn : ∀ t, 0 ≤ G t) (hE0 : E 0 = e₀)
    (hdesc_sum : (ρ * η / 2) * ∑ t ∈ Finset.range T, G t ≤
      Δ₀ + 2 * ρ * κ * η * ∑ t ∈ Finset.range T, E t +
        (T : ℝ) * (C_s * ρ ^ 2 * L₀ / 2) * η ^ 2)
    (herr_step : ∀ t < T - 1,
      E (t + 1) ≤
        (1 - β) ^ (t + 1) * E 0 +
          K_err * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
          K_err * β * α_g / (B : ℝ) ^ ((p - 1) / p) *
            ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * G (j + 1) +
          K_err * (1 - β) * η * β ^ (-(1 / q)) * C_δ * sigmaEff +
          K_err * (1 - β) * η * C_δ * alphaEff *
            ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * G (j + 1))
    (habs_grad : 4 * κ * K_err * α_g / (B : ℝ) ^ ((p - 1) / p) ≤ 1 / 4)
    (habs_hess : 4 * κ * K_err * C_δ * alphaEff * η ≤ (1 / 4) * β) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, G t ≤
      (4 * Δ₀ / ρ) / ((T : ℝ) * η) +
        (8 * κ * e₀) / ((T : ℝ) * β) +
        (8 * κ * K_err * σ_g / (B : ℝ) ^ ((p - 1) / p)) * β ^ ((p - 1) / p) +
        (8 * κ * K_err * C_δ * sigmaEff) * η * β ^ (-(1 / q)) +
        (2 * C_s * ρ * L₀) * η := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  let Bq : ℝ := (B : ℝ) ^ ((q - 1) / q)
  have hBq_pos : 0 < Bq := Real.rpow_pos_of_pos hBpos _
  have hrew1 : K_err * (1 - β) * η * β ^ (-(1 / q)) * C_δ / Bq * (sigmaEff * Bq) =
      K_err * (1 - β) * η * β ^ (-(1 / q)) * C_δ * sigmaEff := by field_simp [hBq_pos.ne']
  have hrew2 : K_err * (1 - β) * η * C_δ * (alphaEff * Bq) / Bq =
      K_err * (1 - β) * η * C_δ * alphaEff := by field_simp [hBq_pos.ne']
  have hrew3 : (8 * κ * K_err * C_δ * (sigmaEff * Bq) / Bq) * η * β ^ (-(1 / q)) =
      (8 * κ * K_err * C_δ * sigmaEff) * η * β ^ (-(1 / q)) := by field_simp [hBq_pos.ne']
  have habs_hess' : 4 * κ * K_err * C_δ * (alphaEff * Bq) * η ≤ (1 / 4) * β * Bq := by
    have hmul := mul_le_mul_of_nonneg_right habs_hess hBq_pos.le
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hmul
  have hbound := ransome_explicit_bound_of_coeff K_err hK_err hB hT hρ hη hβ0 hβ1 hκ hσg hαg
    (mul_nonneg hσe hBq_pos.le) (mul_nonneg hαe hBq_pos.le) hCδ hp1 hq1 he₀
    hG_nn hE0 hdesc_sum
    (fun t ht ↦ by dsimp only [Bq]; rw [hrew1, hrew2]; exact herr_step t ht)
    habs_grad habs_hess'
  dsimp only [Bq] at hbound
  rwa [hrew3] at hbound

/-- **Batch-Resolved Explicit Five-Term Master Bound for RanSOM-E (Eq. 925)**:
sharp version of `ransome_explicit_bound` matching `average_error_bound_split`, keeping the
single-step Stein discretization error unscaled by `B^(-(q-1)/q)` inside `sigmaEff` and `alphaEff`
while absorbing `16 κ C_δ alphaEff η ≤ (1/4) β`. -/
theorem ransome_explicit_bound_split
    {ρ η β κ C_s L₀ σ_g α_g sigmaEff alphaEff C_δ p q Δ₀ e₀ : ℝ}
    {B T : ℕ} (hB : 1 ≤ B) (hT : 1 ≤ T)
    (hρ : 0 < ρ) (hη : 0 < η) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hκ : 1 ≤ κ)
    (hσg : 0 ≤ σ_g) (hαg : 0 ≤ α_g) (hσe : 0 ≤ sigmaEff) (hαe : 0 ≤ alphaEff) (hCδ : 0 ≤ C_δ)
    (hp1 : 1 < p) (hq1 : 1 < q) (he₀ : 0 ≤ e₀)
    {G E : ℕ → ℝ} (hG_nn : ∀ t, 0 ≤ G t) (hE0 : E 0 = e₀)
    (hdesc_sum : (ρ * η / 2) * ∑ t ∈ Finset.range T, G t ≤
      Δ₀ + 2 * ρ * κ * η * ∑ t ∈ Finset.range T, E t +
        (T : ℝ) * (C_s * ρ ^ 2 * L₀ / 2) * η ^ 2)
    (herr_step : ∀ t < T - 1,
      E (t + 1) ≤
        (1 - β) ^ (t + 1) * E 0 +
          4 * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σ_g +
          4 * β * α_g / (B : ℝ) ^ ((p - 1) / p) *
            ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * G (j + 1) +
          4 * (1 - β) * η * β ^ (-(1 / q)) * C_δ * sigmaEff +
          4 * (1 - β) * η * C_δ * alphaEff *
            ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * G (j + 1))
    (habs_grad : 16 * κ * α_g / (B : ℝ) ^ ((p - 1) / p) ≤ 1 / 4)
    (habs_hess : 16 * κ * C_δ * alphaEff * η ≤ (1 / 4) * β) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, G t ≤
      (4 * Δ₀ / ρ) / ((T : ℝ) * η) +
        (8 * κ * e₀) / ((T : ℝ) * β) +
        (32 * κ * σ_g / (B : ℝ) ^ ((p - 1) / p)) * β ^ ((p - 1) / p) +
        (32 * κ * C_δ * sigmaEff) * η * β ^ (-(1 / q)) +
        (2 * C_s * ρ * L₀) * η :=
  (ransome_explicit_bound_split_of_coeff 4 (by norm_num) hB hT hρ hη hβ0 hβ1 hκ hσg hαg hσe hαe
    hCδ hp1 hq1 he₀ hG_nn hE0 hdesc_sum herr_step
    (le_of_eq_of_le (by ring) habs_grad) (le_of_eq_of_le (by ring) habs_hess)).trans_eq (by ring)

/-- Helper: `1 / min a b ≤ 1 / a + 1 / b` for `0 < a, b`. -/
theorem one_div_min_le_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / min a b ≤ 1 / a + 1 / b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; linarith [one_div_pos.2 hb]
  · rw [min_eq_right h]; linarith [one_div_pos.2 ha]

/-- Helper: optimal momentum balancing `β = max (c₂ η / c₁)^(1/(A+K)) (η / C_cond)` yields
`c₁ β^A + c₂ η β^(-K) ≤ 2 C_mom η^(A/(A+K)) + c₁ C_cond^(-A) η^A` (Eq. 932). -/
theorem momentum_schedule_bound {A K c₁ c₂ C_cond η : ℝ}
    (hA : 0 < A) (hK : 0 < K) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hCc : 0 < C_cond) (hη : 0 < η) :
    let C_mom := (c₁ ^ K * c₂ ^ A) ^ (1 / (A + K))
    let β_star := (c₂ * η / c₁) ^ (1 / (A + K))
    let β := max β_star (η / C_cond)
    c₁ * β ^ A + c₂ * η * β ^ (-K) ≤
      2 * C_mom * η ^ (A / (A + K)) + c₁ * C_cond ^ (-A) * η ^ A := by
  intro C_mom β_star β
  have hAK : 0 < A + K := add_pos hA hK
  have hβstar_pos : 0 < β_star := Real.rpow_pos_of_pos (by positivity) _
  have hstar_term1 : c₁ * β_star ^ A = C_mom * η ^ (A / (A + K)) := by
    dsimp [β_star, C_mom]
    rw [← Real.rpow_mul (by positivity),
      Real.div_rpow (mul_nonneg hc₂.le hη.le) hc₁.le,
      Real.mul_rpow hc₂.le hη.le,
      Real.mul_rpow (Real.rpow_nonneg hc₁.le K) (Real.rpow_nonneg hc₂.le A)]
    simp only [← Real.rpow_mul hc₁.le, ← Real.rpow_mul hc₂.le]
    conv_lhs =>
      arg 1
      rw [show c₁ = c₁ ^ ((A + K) / (A + K)) by rw [div_self hAK.ne', Real.rpow_one]]
    rw [show 1 / (A + K) * A = A * (1 / (A + K)) by ring]
    have hdiv_c1 : c₁ ^ ((A + K) / (A + K)) / c₁ ^ (A * (1 / (A + K))) =
        c₁ ^ (K * (1 / (A + K))) := by
      rw [← Real.rpow_sub hc₁]; congr 1; field_simp [hAK.ne']; ring
    rw [← mul_div_assoc, mul_comm (c₁ ^ _), mul_div_assoc, hdiv_c1,
      show A * (1 / (A + K)) = A / (A + K) by ring]
    ring
  have hstar_term2 : c₂ * η * β_star ^ (-K) = C_mom * η ^ (A / (A + K)) := by
    dsimp [β_star, C_mom]
    rw [← Real.rpow_mul (by positivity),
      Real.div_rpow (mul_nonneg hc₂.le hη.le) hc₁.le,
      Real.mul_rpow hc₂.le hη.le,
      Real.mul_rpow (Real.rpow_nonneg hc₁.le K) (Real.rpow_nonneg hc₂.le A)]
    simp only [← Real.rpow_mul hc₁.le, ← Real.rpow_mul hc₂.le]
    have hneg_c1 : (c₁ ^ (1 / (A + K) * -K))⁻¹ = c₁ ^ (K * (1 / (A + K))) := by
      rw [← Real.rpow_neg hc₁.le]; congr 1; ring
    have hexp_c2 : c₂ * c₂ ^ (1 / (A + K) * -K) = c₂ ^ (A * (1 / (A + K))) := by
      conv_lhs => arg 1; rw [← Real.rpow_one c₂]
      rw [← Real.rpow_add hc₂]; congr 1; field_simp [hAK.ne']; ring
    have hexp_η : η * η ^ (1 / (A + K) * -K) = η ^ (A / (A + K)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one η]
      rw [← Real.rpow_add hη]; congr 1; field_simp [hAK.ne']; ring
    calc
      c₂ * η * (c₂ ^ (1 / (A + K) * -K) * η ^ (1 / (A + K) * -K) / c₁ ^ (1 / (A + K) * -K)) =
          (c₁ ^ (1 / (A + K) * -K))⁻¹ * (c₂ * c₂ ^ (1 / (A + K) * -K)) *
            (η * η ^ (1 / (A + K) * -K)) := by ring
      _ = c₁ ^ (K * (1 / (A + K))) * c₂ ^ (A * (1 / (A + K))) * η ^ (A / (A + K)) := by
          rw [hneg_c1, hexp_c2, hexp_η]
  have hterm2_le : c₂ * η * β ^ (-K) ≤ C_mom * η ^ (A / (A + K)) := by
    rw [← hstar_term2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos hβstar_pos (le_max_left _ _) (neg_nonpos.2 hK.le)
  rcases le_total β_star (η / C_cond) with hcase | hcase
  · have hβ_eq : β = η / C_cond := max_eq_right hcase
    have hterm1_eq : c₁ * β ^ A = c₁ * C_cond ^ (-A) * η ^ A := by
      rw [hβ_eq, Real.div_rpow hη.le hCc.le, div_eq_mul_inv, ← Real.rpow_neg hCc.le]
      ring
    rw [hterm1_eq]
    have hcmom_nn : 0 ≤ C_mom * η ^ (A / (A + K)) := by dsimp [C_mom]; positivity
    linarith
  · have hβ_eq : β = β_star := max_eq_left hcase
    rw [hβ_eq, hstar_term1, hstar_term2]
    have hcons_nn : 0 ≤ c₁ * C_cond ^ (-A) * η ^ A := by positivity
    linarith

private lemma exponent_pos_facts {p q : ℝ} {T : ℕ} (hT : 1 ≤ T) (hp1 : 1 < p) (hq1 : 1 < q) :
    0 < p ∧ 0 < q ∧ (0 : ℝ) < (T : ℝ) ∧ 0 < (p - 1) / p ∧ 0 < 1 / q ∧
      0 < (p - 1) / p + 1 / q ∧ 0 < 2 * ((p - 1) / p) + 1 / q := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hA : 0 < (p - 1) / p := div_pos (sub_pos.2 hp1) hp0
  have hK : 0 < 1 / q := one_div_pos.2 hq0
  have hAK : 0 < (p - 1) / p + 1 / q := add_pos hA hK
  exact ⟨hp0, hq0, hTpos, hA, hK, hAK, by linarith⟩

private lemma first_rate_term_eq {p q C_init_gap C_mom : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hp1 : 1 < p) (hq1 : 1 < q) (hgap : 0 < C_init_gap) (hCmom : 0 < C_mom) :
    let A := (p - 1) / p
    let K := 1 / q
    let η₁ := (C_init_gap / (2 * C_mom * (T : ℝ))) ^ ((A + K) / (2 * A + K))
    C_init_gap / ((T : ℝ) * η₁) =
      C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
        (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) := by
  intro A K η₁
  obtain ⟨hp0, hq0, hTpos, _, _, _, h2AK⟩ := exponent_pos_facts hT hp1 hq1
  rw [div_mul_eq_div_div]
  dsimp [η₁]
  rw [← div_div, Real.div_rpow (by positivity) hTpos.le,
    div_eq_mul_inv, div_eq_mul_inv, inv_div, div_eq_mul_inv,
    ← Real.rpow_neg (by positivity)]
  have hTexp : (T : ℝ)⁻¹ * (T : ℝ) ^ ((A + K) / (2 * A + K)) =
      (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) := by
    conv_lhs => rw [← Real.rpow_neg_one (T : ℝ), ← Real.rpow_add hTpos]
    congr 1; dsimp [A, K]; field_simp [hp0.ne', hq0.ne', h2AK.ne']; ring
  have hCexp : -((A + K) / (2 * A + K)) = -(A + K) / (2 * A + K) := by ring
  rw [hCexp]
  calc
    C_init_gap * (T : ℝ)⁻¹ * ((T : ℝ) ^ ((A + K) / (2 * A + K)) *
          (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K))) =
        C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
          ((T : ℝ)⁻¹ * (T : ℝ) ^ ((A + K) / (2 * A + K))) := by ring
    _ = C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
          (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) := by rw [hTexp]

/-- **Convergence of Unconstrained RanSOM-E (Theorem 4.7 / Theorem D.1)**:
under the optimal step-size and momentum schedule `η = min(η₁, η₂, η₃, η₄, η₅)` and
`β = max(β*, η / C_cond)` with initial batch suppression `C_init_mom / (T β) ≤ C_init_gap / (T η)`,
the average dual gradient norm is bounded by the five-rate sum Eq. (912). -/
theorem ransome_convergence_general
    {p q C_init_gap C_init_mom c₁ c₂ C_smooth C_cond η_bar β_init : ℝ}
    {T : ℕ} (hT : 1 ≤ T)
    (hp1 : 1 < p) (hq1 : 1 < q)
    (hgap : 0 < C_init_gap) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hsm : 0 < C_smooth) (hCc : 0 < C_cond) (hηb : 0 < η_bar) (hβi : 0 < β_init) :
    let A := (p - 1) / p
    let K := 1 / q
    let C_mom := (c₁ ^ K * c₂ ^ A) ^ (1 / (A + K))
    let η₁ := (C_init_gap / (2 * C_mom * (T : ℝ))) ^ ((A + K) / (2 * A + K))
    let η₂ := (C_init_gap * C_cond ^ A / (c₁ * (T : ℝ))) ^ (1 / (1 + A))
    let η₃ := Real.sqrt (C_init_gap / (C_smooth * (T : ℝ)))
    let η₄ := η_bar
    let η₅ := C_cond * β_init
    let η := min η₁ (min η₂ (min η₃ (min η₄ η₅)))
    let β := max ((c₂ * η / c₁) ^ (1 / (A + K))) (η / C_cond)
    ∀ {G_avg : ℝ},
      G_avg ≤ C_init_gap / ((T : ℝ) * η) + C_init_mom / ((T : ℝ) * β) +
        c₁ * β ^ A + c₂ * η * β ^ (-K) + C_smooth * η →
      C_init_mom / ((T : ℝ) * β) ≤ C_init_gap / ((T : ℝ) * η) →
      G_avg ≤
        3 * C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
          (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) +
        3 * (C_init_gap * c₁ ^ (1 / A) * C_cond⁻¹) ^ (A / (1 + A)) *
          (T : ℝ) ^ (-((p - 1) / (2 * p - 1))) +
        3 * Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
        2 * (C_init_gap / η_bar) * (T : ℝ) ^ (-1 : ℝ) +
        2 * (C_init_gap / (β_init * C_cond)) * (T : ℝ) ^ (-1 : ℝ) := by
  intro A K C_mom η₁ η₂ η₃ η₄ η₅ η β G_avg hmaster hinit
  obtain ⟨hp0, hq0, hTpos, hA, hK, hAK, h2AK⟩ := exponent_pos_facts hT hp1 hq1
  change 0 < A at hA; change 0 < K at hK; change 0 < A + K at hAK; change 0 < 2 * A + K at h2AK
  have h1A : 0 < 1 + A := by linarith
  have hCmom : 0 < C_mom := Real.rpow_pos_of_pos (by positivity) _
  have hη₁ : 0 < η₁ := Real.rpow_pos_of_pos (by positivity) _
  have hη₂ : 0 < η₂ := Real.rpow_pos_of_pos (by positivity) _
  have hη₃ : 0 < η₃ := Real.sqrt_pos.2 (by positivity)
  have hη₄ : 0 < η₄ := hηb
  have hη₅ : 0 < η₅ := mul_pos hCc hβi
  have hη : 0 < η := lt_min hη₁ (lt_min hη₂ (lt_min hη₃ (lt_min hη₄ hη₅)))
  have hle1 : η ≤ η₁ := min_le_left _ _
  have hle2 : η ≤ η₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hle3 : η ≤ η₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmom := momentum_schedule_bound hA hK hc₁ hc₂ hCc hη
  dsimp only at hmom
  have herr1 : 2 * C_mom * η ^ (A / (A + K)) ≤ C_init_gap / ((T : ℝ) * η₁) := by
    have hmono := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hη.le hle1 (div_nonneg hA.le hAK.le)) (by positivity : 0 ≤ 2 * C_mom)
    have hid : 2 * C_mom * η₁ ^ (A / (A + K)) = C_init_gap / ((T : ℝ) * η₁) := by
      rw [eq_div_iff (mul_ne_zero hTpos.ne' hη₁.ne')]
      calc
        2 * C_mom * η₁ ^ (A / (A + K)) * ((T : ℝ) * η₁) =
            (2 * C_mom * (T : ℝ)) * (η₁ ^ (A / (A + K)) * η₁ ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
        _ = (2 * C_mom * (T : ℝ)) * η₁ ^ ((2 * A + K) / (A + K)) := by
          rw [← Real.rpow_add hη₁]
          congr 2; field_simp [hAK.ne']; ring
        _ = (2 * C_mom * (T : ℝ)) * (C_init_gap / (2 * C_mom * (T : ℝ))) := by
          dsimp [η₁]
          rw [← Real.rpow_mul (by positivity),
            div_mul_div_cancel₀ h2AK.ne', div_self hAK.ne', Real.rpow_one]
        _ = C_init_gap := by field_simp [hCmom.ne', hTpos.ne']
    linarith [hmono, hid]
  have herr2 : c₁ * C_cond ^ (-A) * η ^ A ≤ C_init_gap / ((T : ℝ) * η₂) := by
    have hmono := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hη.le hle2 hA.le) (by positivity : 0 ≤ c₁ * C_cond ^ (-A))
    have hid : c₁ * C_cond ^ (-A) * η₂ ^ A = C_init_gap / ((T : ℝ) * η₂) := by
      rw [eq_div_iff (mul_ne_zero hTpos.ne' hη₂.ne')]
      calc
        c₁ * C_cond ^ (-A) * η₂ ^ A * ((T : ℝ) * η₂) =
            c₁ * C_cond ^ (-A) * (T : ℝ) * (η₂ ^ A * η₂ ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
        _ = c₁ * C_cond ^ (-A) * (T : ℝ) * η₂ ^ (1 + A) := by
          rw [← Real.rpow_add hη₂]
          congr 2; ring
        _ = c₁ * C_cond ^ (-A) * (T : ℝ) * (C_init_gap * C_cond ^ A / (c₁ * (T : ℝ))) := by
          dsimp [η₂]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1A.ne', Real.rpow_one]
        _ = C_init_gap := by
          rw [Real.rpow_neg hCc.le]
          field_simp [hc₁.ne', hTpos.ne', (Real.rpow_pos_of_pos hCc A).ne']
    linarith [hmono, hid]
  have herr3 : C_smooth * η ≤ C_init_gap / ((T : ℝ) * η₃) := by
    have hmono := mul_le_mul_of_nonneg_left hle3 hsm.le
    have hid : C_smooth * η₃ = C_init_gap / ((T : ℝ) * η₃) := by
      dsimp [η₃]
      rw [eq_div_iff (mul_ne_zero hTpos.ne' hη₃.ne')]
      calc
        C_smooth * Real.sqrt (C_init_gap / (C_smooth * (T : ℝ))) *
            ((T : ℝ) * Real.sqrt (C_init_gap / (C_smooth * (T : ℝ)))) =
          C_smooth * (T : ℝ) * (Real.sqrt (C_init_gap / (C_smooth * (T : ℝ))) *
            Real.sqrt (C_init_gap / (C_smooth * (T : ℝ)))) := by ring
        _ = C_smooth * (T : ℝ) * (C_init_gap / (C_smooth * (T : ℝ))) := by
          rw [Real.mul_self_sqrt (by positivity)]
        _ = C_init_gap := by field_simp [hsm.ne', hTpos.ne']
    linarith [hmono, hid]
  have hmin_split : 1 / η ≤ 1 / η₁ + 1 / η₂ + 1 / η₃ + 1 / η₄ + 1 / η₅ := by
    dsimp [η]
    have s1 := one_div_min_le_add hη₁ (lt_min hη₂ (lt_min hη₃ (lt_min hη₄ hη₅)))
    have s2 := one_div_min_le_add hη₂ (lt_min hη₃ (lt_min hη₄ hη₅))
    have s3 := one_div_min_le_add hη₃ (lt_min hη₄ hη₅)
    have s4 := one_div_min_le_add hη₄ hη₅
    linarith
  have hdrift_split : C_init_gap / ((T : ℝ) * η) ≤
      C_init_gap / ((T : ℝ) * η₁) + C_init_gap / ((T : ℝ) * η₂) +
        C_init_gap / ((T : ℝ) * η₃) + C_init_gap / ((T : ℝ) * η₄) +
        C_init_gap / ((T : ℝ) * η₅) := by
    have hmul := mul_le_mul_of_nonneg_left hmin_split (by positivity : 0 ≤ C_init_gap / (T : ℝ))
    have hrew : ∀ x : ℝ, C_init_gap / (T : ℝ) * (1 / x) = C_init_gap / ((T : ℝ) * x) := fun x ↦ by
      field_simp
    simpa only [mul_add, hrew] using hmul
  have hrate1 := first_rate_term_eq hT hp1 hq1 hgap hCmom
  have hrate2 : C_init_gap / ((T : ℝ) * η₂) =
      (C_init_gap * c₁ ^ (1 / A) * C_cond⁻¹) ^ (A / (1 + A)) *
        (T : ℝ) ^ (-((p - 1) / (2 * p - 1))) := by
    have hlhs_pos : 0 < C_init_gap / ((T : ℝ) * η₂) := by positivity
    have hrhs_pos : 0 < (C_init_gap * c₁ ^ (1 / A) * C_cond⁻¹) ^ (A / (1 + A)) *
        (T : ℝ) ^ (-((p - 1) / (2 * p - 1))) := by positivity
    refine Real.rpow_left_injOn h1A.ne' hlhs_pos.le hrhs_pos.le ?_
    dsimp only
    rw [Real.div_rpow hgap.le (mul_nonneg hTpos.le hη₂.le),
      Real.mul_rpow hTpos.le hη₂.le]
    have hη₂_pow : η₂ ^ (1 + A) = C_init_gap * C_cond ^ A / (c₁ * (T : ℝ)) := by
      dsimp [η₂]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1A.ne', Real.rpow_one]
    rw [hη₂_pow, Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hTpos.le _),
      ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ h1A.ne',
      ← Real.rpow_mul hTpos.le,
      Real.mul_rpow (by positivity) (inv_nonneg.2 hCc.le),
      Real.mul_rpow hgap.le (Real.rpow_nonneg hc₁.le _),
      ← Real.rpow_mul hc₁.le, one_div_mul_cancel hA.ne', Real.rpow_one,
      Real.inv_rpow hCc.le]
    have hp21 : 2 * p - 1 ≠ 0 := by linarith
    have h1A_eq : 1 + A = (2 * p - 1) / p := by dsimp [A]; field_simp [hp0.ne']; ring
    have hTexp2 : -((p - 1) / (2 * p - 1)) * (1 + A) = -A := by
      rw [h1A_eq]; dsimp [A]
      rw [neg_mul, div_mul_div_cancel₀ hp21]
    rw [hTexp2, Real.rpow_neg hTpos.le]
    have hgap_pow : C_init_gap ^ (1 + A) = C_init_gap ^ A * C_init_gap := by
      rw [Real.rpow_add hgap, Real.rpow_one]; ring
    have hT_pow : (T : ℝ) * (T : ℝ) ^ A = (T : ℝ) ^ (1 + A) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hTpos]
    rw [hgap_pow]
    field_simp [hgap.ne', hc₁.ne', hTpos.ne', (Real.rpow_pos_of_pos hCc A).ne',
      (Real.rpow_pos_of_pos hTpos A).ne']
    rw [hT_pow]
  have hrate3 : C_init_gap / ((T : ℝ) * η₃) =
      Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp [η₃]
    rw [Real.sqrt_div hgap.le, Real.sqrt_mul hsm.le]
    have hT_half : (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => arg 1; rw [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hTpos]
      congr 1; norm_num
    have hgap_half : C_init_gap / Real.sqrt C_init_gap = Real.sqrt C_init_gap := by
      rw [div_eq_iff (Real.sqrt_ne_zero'.2 hgap), Real.mul_self_sqrt hgap.le]
    calc
      C_init_gap / ((T : ℝ) * (Real.sqrt C_init_gap / (Real.sqrt C_smooth * Real.sqrt (T : ℝ)))) =
          (C_init_gap / Real.sqrt C_init_gap) * Real.sqrt C_smooth *
            ((T : ℝ)⁻¹ * Real.sqrt (T : ℝ)) := by
          simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
      _ = Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [hgap_half, ← Real.sqrt_mul hgap.le, ← Real.rpow_neg_one, Real.sqrt_eq_rpow (T : ℝ),
            ← Real.rpow_add hTpos]
          congr 2; norm_num
  have hrate4 : C_init_gap / ((T : ℝ) * η₄) = (C_init_gap / η_bar) * (T : ℝ) ^ (-1 : ℝ) := by
    dsimp [η₄]; rw [Real.rpow_neg_one]; ring
  have hrate5 : C_init_gap / ((T : ℝ) * η₅) =
      (C_init_gap / (β_init * C_cond)) * (T : ℝ) ^ (-1 : ℝ) := by
    dsimp [η₅]; rw [Real.rpow_neg_one]; ring
  linarith [hmaster, hinit, hmom, herr1, herr2, herr3, hdrift_split,
    hrate1, hrate2, hrate3, hrate4, hrate5]

/-- **Bounded Moments Corollary (Corollary D.2, Eq. 969)**:
when `α_g = 0`, `alphaBarH = 0`, `L_1 = 0`, and `e_0 = 0`, the constraint and beta-limit rates
drop out (`η = min(η₁, η₃, η_bar)`), leaving the three-term rate
`C_main T^(-q(p-1)/(2q(p-1)+p)) + C_smooth T^(-1/2) + C_geom T^(-1)`. -/
theorem ransome_convergence_bounded_moments {p q C_init_gap c₁ c₂ C_smooth η_bar : ℝ}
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
      G_avg ≤ C_init_gap / ((T : ℝ) * η) + c₁ * β ^ A + c₂ * η * β ^ (-K) + C_smooth * η →
      G_avg ≤
        2 * C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
          (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) +
        2 * Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
        (C_init_gap / η_bar) * (T : ℝ) ^ (-1 : ℝ) := by
  intro A K C_mom η₁ η₃ η β G_avg hmaster
  obtain ⟨hp0, hq0, hTpos, hA, hK, hAK, h2AK⟩ := exponent_pos_facts hT hp1 hq1
  change 0 < A at hA; change 0 < K at hK; change 0 < A + K at hAK; change 0 < 2 * A + K at h2AK
  have hCmom : 0 < C_mom := Real.rpow_pos_of_pos (by positivity) _
  have hη₁ : 0 < η₁ := Real.rpow_pos_of_pos (by positivity) _
  have hη₃ : 0 < η₃ := Real.sqrt_pos.2 (by positivity)
  have hη : 0 < η := lt_min hη₁ (lt_min hη₃ hηb)
  have hle1 : η ≤ η₁ := min_le_left _ _
  have hle3 : η ≤ η₃ := (min_le_right _ _).trans (min_le_left _ _)
  -- Exact evaluation at `β = (c₂ * η / c₁) ^ (1 / (A + K))`
  have hmom_exact : c₁ * β ^ A + c₂ * η * β ^ (-K) = 2 * C_mom * η ^ (A / (A + K)) := by
    have hms := momentum_schedule_bound hA hK hc₁ hc₂ (by positivity : (0 : ℝ) < 1) hη
    -- Extract the two exact `β_star` identities directly
    have h1 : c₁ * β ^ A = C_mom * η ^ (A / (A + K)) := by
      dsimp [β, C_mom]
      rw [← Real.rpow_mul (by positivity),
        Real.div_rpow (mul_nonneg hc₂.le hη.le) hc₁.le,
        Real.mul_rpow hc₂.le hη.le,
        Real.mul_rpow (Real.rpow_nonneg hc₁.le K) (Real.rpow_nonneg hc₂.le A)]
      simp only [← Real.rpow_mul hc₁.le, ← Real.rpow_mul hc₂.le]
      conv_lhs =>
        arg 1
        rw [show c₁ = c₁ ^ ((A + K) / (A + K)) by rw [div_self hAK.ne', Real.rpow_one]]
      rw [show 1 / (A + K) * A = A * (1 / (A + K)) by ring]
      have hdiv_c1 : c₁ ^ ((A + K) / (A + K)) / c₁ ^ (A * (1 / (A + K))) =
          c₁ ^ (K * (1 / (A + K))) := by
        rw [← Real.rpow_sub hc₁]; congr 1; field_simp [hAK.ne']; ring
      rw [← mul_div_assoc, mul_comm (c₁ ^ _), mul_div_assoc, hdiv_c1,
        show A * (1 / (A + K)) = A / (A + K) by ring]
      ring
    have h2 : c₂ * η * β ^ (-K) = C_mom * η ^ (A / (A + K)) := by
      dsimp [β, C_mom]
      rw [← Real.rpow_mul (by positivity),
        Real.div_rpow (mul_nonneg hc₂.le hη.le) hc₁.le,
        Real.mul_rpow hc₂.le hη.le,
        Real.mul_rpow (Real.rpow_nonneg hc₁.le K) (Real.rpow_nonneg hc₂.le A)]
      simp only [← Real.rpow_mul hc₁.le, ← Real.rpow_mul hc₂.le]
      have hneg_c1 : (c₁ ^ (1 / (A + K) * -K))⁻¹ = c₁ ^ (K * (1 / (A + K))) := by
        rw [← Real.rpow_neg hc₁.le]; congr 1; ring
      have hexp_c2 : c₂ * c₂ ^ (1 / (A + K) * -K) = c₂ ^ (A * (1 / (A + K))) := by
        conv_lhs => arg 1; rw [← Real.rpow_one c₂]
        rw [← Real.rpow_add hc₂]; congr 1; field_simp [hAK.ne']; ring
      have hexp_η : η * η ^ (1 / (A + K) * -K) = η ^ (A / (A + K)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one η]
        rw [← Real.rpow_add hη]; congr 1; field_simp [hAK.ne']; ring
      calc
        c₂ * η * (c₂ ^ (1 / (A + K) * -K) * η ^ (1 / (A + K) * -K) / c₁ ^ (1 / (A + K) * -K)) =
            (c₁ ^ (1 / (A + K) * -K))⁻¹ * (c₂ * c₂ ^ (1 / (A + K) * -K)) *
              (η * η ^ (1 / (A + K) * -K)) := by ring
        _ = c₁ ^ (K * (1 / (A + K))) * c₂ ^ (A * (1 / (A + K))) * η ^ (A / (A + K)) := by
            rw [hneg_c1, hexp_c2, hexp_η]
    linarith [hms]
  have herr1 : 2 * C_mom * η ^ (A / (A + K)) ≤ C_init_gap / ((T : ℝ) * η₁) := by
    have hmono := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hη.le hle1 (div_nonneg hA.le hAK.le)) (by positivity : 0 ≤ 2 * C_mom)
    have hid : 2 * C_mom * η₁ ^ (A / (A + K)) = C_init_gap / ((T : ℝ) * η₁) := by
      rw [eq_div_iff (mul_ne_zero hTpos.ne' hη₁.ne')]
      calc
        2 * C_mom * η₁ ^ (A / (A + K)) * ((T : ℝ) * η₁) =
            (2 * C_mom * (T : ℝ)) * (η₁ ^ (A / (A + K)) * η₁ ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
        _ = (2 * C_mom * (T : ℝ)) * η₁ ^ ((2 * A + K) / (A + K)) := by
          rw [← Real.rpow_add hη₁]
          congr 2; field_simp [hAK.ne']; ring
        _ = (2 * C_mom * (T : ℝ)) * (C_init_gap / (2 * C_mom * (T : ℝ))) := by
          dsimp [η₁]
          rw [← Real.rpow_mul (by positivity),
            div_mul_div_cancel₀ h2AK.ne', div_self hAK.ne', Real.rpow_one]
        _ = C_init_gap := by field_simp [hCmom.ne', hTpos.ne']
    linarith [hmono, hid]
  have herr3 : C_smooth * η ≤ C_init_gap / ((T : ℝ) * η₃) := by
    have hmono := mul_le_mul_of_nonneg_left hle3 hsm.le
    have hid : C_smooth * η₃ = C_init_gap / ((T : ℝ) * η₃) := by
      dsimp [η₃]
      rw [eq_div_iff (mul_ne_zero hTpos.ne' (Real.sqrt_ne_zero'.2 (by positivity)))]
      calc
        C_smooth * Real.sqrt (C_init_gap / (C_smooth * (T : ℝ))) *
            ((T : ℝ) * Real.sqrt (C_init_gap / (C_smooth * (T : ℝ)))) =
          C_smooth * (T : ℝ) * (Real.sqrt (C_init_gap / (C_smooth * (T : ℝ))) *
            Real.sqrt (C_init_gap / (C_smooth * (T : ℝ)))) := by ring
        _ = C_smooth * (T : ℝ) * (C_init_gap / (C_smooth * (T : ℝ))) := by
          rw [Real.mul_self_sqrt (by positivity)]
        _ = C_init_gap := by field_simp [hsm.ne', hTpos.ne']
    linarith [hmono, hid]
  have hmin_split : 1 / η ≤ 1 / η₁ + 1 / η₃ + 1 / η_bar := by
    dsimp [η]
    have s1 := one_div_min_le_add hη₁ (lt_min hη₃ hηb)
    have s2 := one_div_min_le_add hη₃ hηb
    linarith
  have hdrift_split : C_init_gap / ((T : ℝ) * η) ≤
      C_init_gap / ((T : ℝ) * η₁) + C_init_gap / ((T : ℝ) * η₃) +
        C_init_gap / ((T : ℝ) * η_bar) := by
    have hmul := mul_le_mul_of_nonneg_left hmin_split (by positivity : 0 ≤ C_init_gap / (T : ℝ))
    have hrew : ∀ x : ℝ, C_init_gap / (T : ℝ) * (1 / x) = C_init_gap / ((T : ℝ) * x) := fun x ↦ by
      field_simp
    simpa only [mul_add, hrew] using hmul
  have hrate1 : 2 * (C_init_gap / ((T : ℝ) * η₁)) =
      2 * C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
        (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) := by
    rw [first_rate_term_eq hT hp1 hq1 hgap hCmom]; ring
  have hrate3 : 2 * (C_init_gap / ((T : ℝ) * η₃)) =
      2 * Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp [η₃]
    rw [Real.sqrt_div hgap.le, Real.sqrt_mul hsm.le]
    have hgap_half : C_init_gap / Real.sqrt C_init_gap = Real.sqrt C_init_gap := by
      rw [div_eq_iff (Real.sqrt_ne_zero'.2 hgap), Real.mul_self_sqrt hgap.le]
    calc
      2 * (C_init_gap / ((T : ℝ) * (Real.sqrt C_init_gap /
            (Real.sqrt C_smooth * Real.sqrt (T : ℝ))))) =
          2 * ((C_init_gap / Real.sqrt C_init_gap) * Real.sqrt C_smooth *
            ((T : ℝ)⁻¹ * Real.sqrt (T : ℝ))) := by
          simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
      _ = 2 * Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [hgap_half, ← Real.sqrt_mul hgap.le, ← Real.rpow_neg_one, Real.sqrt_eq_rpow (T : ℝ),
            ← Real.rpow_add hTpos, show (-1 : ℝ) + 1 / 2 = -(1 / 2 : ℝ) by norm_num]
          ring
  have hrate4 : C_init_gap / ((T : ℝ) * η_bar) = (C_init_gap / η_bar) * (T : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]; ring
  linarith [hmaster, hmom_exact, herr1, herr3, hdrift_split, hrate1, hrate3, hrate4]

/-- **Finite-Variance Specialization `p = q = 2` (Eq. 977)**:
at `p = q = 2` (`A = K = 1/2`, `β = c₂ η / c₁`), RanSOM-E achieves the `O(T^(-1/3))` main rate. -/
theorem ransome_convergence_finite_variance {C_init_gap c₁ c₂ C_smooth η_bar : ℝ}
    {T : ℕ} (hT : 1 ≤ T) (hgap : 0 < C_init_gap) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hsm : 0 < C_smooth) (hηb : 0 < η_bar) :
    let C_mom := Real.sqrt (c₁ * c₂)
    let η₁ := (C_init_gap / (2 * C_mom * (T : ℝ))) ^ (2 / 3 : ℝ)
    let η₃ := Real.sqrt (C_init_gap / (C_smooth * (T : ℝ)))
    let η := min η₁ (min η₃ η_bar)
    let β := c₂ * η / c₁
    ∀ {G_avg : ℝ},
      G_avg ≤ C_init_gap / ((T : ℝ) * η) + c₁ * Real.sqrt β +
        c₂ * η * β ^ (-(1 / 2 : ℝ)) + C_smooth * η →
      G_avg ≤
        2 * C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(2 / 3 : ℝ)) *
          (T : ℝ) ^ (-(1 / 3 : ℝ)) +
        2 * Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
        (C_init_gap / η_bar) * (T : ℝ) ^ (-1 : ℝ) := by
  intro C_mom η₁ η₃ η β G_avg hmaster
  dsimp only [C_mom, η₁, η₃, η, β] at hmaster ⊢
  have hcor := ransome_convergence_bounded_moments (p := 2) (q := 2) hT one_lt_two one_lt_two
    hgap hc₁ hc₂ hsm hηb (G_avg := G_avg)
  norm_num at hcor
  have hCmom_eq : c₁ ^ (1 / 2 : ℝ) * c₂ ^ (1 / 2 : ℝ) = Real.sqrt (c₁ * c₂) := by
    rw [← Real.mul_rpow hc₁.le hc₂.le, Real.sqrt_eq_rpow]
  rw [hCmom_eq, ← Real.sqrt_eq_rpow] at hcor
  exact hcor hmaster

end UnconstrainedConvergence

/-! ### Constrained RanSOM-B feasibility, descent lemma, and 3-rate convergence -/

section ConstrainedConvergence

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [MeasurableSpace Ω] [CompleteSpace E] in
/-- **Convex Set Feasibility of RanSOM-B (Appendix D.2, Eq. 1055)**:
if `C ⊆ E` is convex, `x 0 ω ∈ C`, `v t ω ∈ C`, and `s t ω ∈ [0, 1]` for all `t`, then
every RanSOM-B iterate `x t ω` remains in `C`. -/
theorem ransomb_convex_feasibility {C : Set E} (hC : Convex ℝ C)
    {x v : ℕ → Ω → E} {s : ℕ → Ω → ℝ}
    (hx0 : ∀ ω, x 0 ω ∈ C) (hv : ∀ t ω, v t ω ∈ C)
    (hs : ∀ t ω, s t ω ∈ Set.Icc (0 : ℝ) 1)
    (hx_step : ∀ t ω, x (t + 1) ω = x t ω + s t ω • (v t ω - x t ω)) :
    ∀ t ω, x t ω ∈ C := by
  intro t
  induction t with
  | zero => exact hx0
  | succ k ih =>
    intro ω
    rw [hx_step k ω]
    have hsk := hs k ω
    have hcombo : x k ω + s k ω • (v k ω - x k ω) =
        (1 - s k ω) • x k ω + s k ω • v k ω := by module
    rw [hcombo]
    exact hC (ih ω) (hv k ω) (sub_nonneg.2 hsk.2) hsk.1 (sub_add_cancel 1 (s k ω))

/-- **Constrained Descent Inequality for RanSOM-B
(Lemma 4.8 / D.3)**:
for a convex set `C` of `N`-diameter `≤ D`, `L`-smooth `f` on `C`, `v` solving the LMO on `C`
for `m`, and `s ∈ [0, 1]` a.s. with mean `η > 0` and second moment `≤ C_s η^2`,
`∫ ω, f (x + s ω • (v - x)) ∂P - f x ≤`
`  -η * frankWolfeGapGrad C f x + 2 * κ * D * η * ‖m - ∇f(x)‖ + (C_s * D^2 * L / 2) * η^2`. -/
theorem ransomb_descent_inequality {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Set E} (hC : Convex ℝ C)
    {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ L C_s η D : ℝ} (hN : HasNormCompatibility N κ)
    (hL : 0 ≤ L) (hη0 : 0 < η) (hD : 0 ≤ D)
    (hdiam : ∀ y ∈ C, ∀ z ∈ C, N (y - z) ≤ D)
    {f : E → ℝ} (hquad : ∀ y ∈ C, ∀ z ∈ C,
      f z ≤ f y + inner ℝ (gradient f y) (z - y) + (L / 2) * N (z - y) ^ 2)
    {x m v : E} (hx : x ∈ C) (hlmo : IsSetLmo C m v)
    {s : Ω → ℝ} (hs_ae : ∀ᵐ ω ∂P, s ω ∈ Set.Icc (0 : ℝ) 1)
    (hs_int : Integrable s P) (hs2_int : Integrable (fun ω ↦ s ω ^ 2) P)
    (hf_int : Integrable (fun ω ↦ f (x + s ω • (v - x))) P)
    (hs_mean : ∫ ω, s ω ∂P = η)
    (hs_sec : ∫ ω, s ω ^ 2 ∂P ≤ C_s * η ^ 2) :
    ∫ ω, f (x + s ω • (v - x)) ∂P - f x ≤
      -η * frankWolfeGapGrad C f x + 2 * κ * D * η * ‖m - gradient f x‖ +
        (C_s * D ^ 2 * L / 2) * η ^ 2 := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.1
  have hNvx : N (v - x) ≤ D := hdiam v hlmo.1 x hx
  have hNvx2 : N (v - x) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (apply_nonneg N _) hNvx 2
  have hlmo0 := hlmo.inner_true_grad_sub_le_frankWolfeGapGrad hN_zero hN hdiam (f := f) hx
  have hdual_e : dualNorm N (m - gradient f x) ≤ κ * ‖m - gradient f x‖ :=
    hN.dualNorm_le (m - gradient f x)
  have hlmo_bound : inner ℝ (gradient f x) (v - x) ≤
      -frankWolfeGapGrad C f x + κ * D * ‖m - gradient f x‖ := by
    nlinarith
  have hrhs_int : Integrable
      (fun ω ↦ f x + s ω * inner ℝ (gradient f x) (v - x) + ((L / 2) * D ^ 2) * s ω ^ 2) P :=
    ((integrable_const (f x)).add (hs_int.mul_const _)).add (hs2_int.const_mul _)
  have hmono : ∫ ω, f (x + s ω • (v - x)) ∂P ≤
      ∫ ω, (f x + s ω * inner ℝ (gradient f x) (v - x) + ((L / 2) * D ^ 2) * s ω ^ 2) ∂P := by
    refine integral_mono_ae hf_int hrhs_int ?_
    filter_upwards [hs_ae] with ω hsω
    have hmem : x + s ω • (v - x) ∈ C := by
      have hcombo : x + s ω • (v - x) = (1 - s ω) • x + s ω • v := by module
      rw [hcombo]
      exact hC hx hlmo.1 (sub_nonneg.2 hsω.2) hsω.1 (sub_add_cancel 1 (s ω))
    have hq := hquad x hx (x + s ω • (v - x)) hmem
    have hdiff : (x + s ω • (v - x)) - x = s ω • (v - x) := add_sub_cancel_left x _
    rw [hdiff, inner_smul_right, map_smul_eq_mul, Real.norm_eq_abs, mul_pow, sq_abs] at hq
    have hs2_nn : 0 ≤ s ω ^ 2 := sq_nonneg (s ω)
    have hquad_step : (L / 2) * (N (v - x) ^ 2 * s ω ^ 2) ≤ ((L / 2) * D ^ 2) * s ω ^ 2 := by
      have h1 : (L / 2) * N (v - x) ^ 2 ≤ (L / 2) * D ^ 2 :=
        mul_le_mul_of_nonneg_left hNvx2 (div_nonneg hL zero_le_two)
      nlinarith
    linarith
  rw [integral_add
      (f := fun ω ↦ f x + s ω * inner ℝ (gradient f x) (v - x))
      (g := fun ω ↦ ((L / 2) * D ^ 2) * s ω ^ 2)
      ((integrable_const (f x)).add (hs_int.mul_const _)) (hs2_int.const_mul _),
    integral_add (f := fun _ ↦ f x) (g := fun ω ↦ s ω * inner ℝ (gradient f x) (v - x))
      (integrable_const (f x)) (hs_int.mul_const _),
    integral_const, probReal_univ, one_smul, integral_mul_const, integral_const_mul,
    hs_mean] at hmono
  have hinner_mul : η * inner ℝ (gradient f x) (v - x) ≤
      η * (-frankWolfeGapGrad C f x + κ * D * ‖m - gradient f x‖) :=
    mul_le_mul_of_nonneg_left hlmo_bound hη0.le
  have hsec_mul : ((L / 2) * D ^ 2) * ∫ ω, s ω ^ 2 ∂P ≤ ((L / 2) * D ^ 2) * (C_s * η ^ 2) :=
    mul_le_mul_of_nonneg_left hs_sec (by positivity)
  have h2_extra : 0 ≤ κ * D * η * ‖m - gradient f x‖ := by positivity
  linarith [hmono, hinner_mul, hsec_mul, h2_extra]

/-- **Convergence of Constrained RanSOM-B (Theorem 4.9 / Theorem D.4)**:
under the three-candidate step size `η = min(η₁, η₂, 1)`, optimal momentum
`β = (c₂ η / c₁)^(1/(A+K))`, and initialization suppression `C_init_mom ≤ C_init_gap * β`,
the average Frank–Wolfe gap achieves the three-term rate Eq. (1029). -/
theorem ransomb_convergence_general {p q C_init_gap C_init_mom c₁ c₂ C_smooth : ℝ}
    {T : ℕ} (hT : 1 ≤ T) (hp1 : 1 < p) (hq1 : 1 < q)
    (hgap : 0 < C_init_gap) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hsm : 0 < C_smooth) :
    let A := (p - 1) / p
    let K := 1 / q
    let C_mom := (c₁ ^ K * c₂ ^ A) ^ (1 / (A + K))
    let η₁ := (C_init_gap / (2 * C_mom * (T : ℝ))) ^ ((A + K) / (2 * A + K))
    let η₂ := Real.sqrt (C_init_gap / (C_smooth * (T : ℝ)))
    let η := min η₁ (min η₂ 1)
    let β := (c₂ * η / c₁) ^ (1 / (A + K))
    ∀ {Gap_avg : ℝ},
      Gap_avg ≤ C_init_gap / ((T : ℝ) * η) + C_init_mom / ((T : ℝ) * η * β) +
        c₁ * β ^ A + c₂ * η * β ^ (-K) + C_smooth * η →
      C_init_mom ≤ C_init_gap * β →
      Gap_avg ≤
        3 * C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
          (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) +
        3 * Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
        (2 * C_init_gap) / (T : ℝ) := by
  intro A K C_mom η₁ η₂ η β Gap_avg hmaster hinit
  obtain ⟨hp0, hq0, hTpos, hA, hK, hAK, h2AK⟩ := exponent_pos_facts hT hp1 hq1
  have hCmom : 0 < C_mom := Real.rpow_pos_of_pos (by positivity) _
  have hη₁ : 0 < η₁ := Real.rpow_pos_of_pos (by positivity) _
  have hη₂ : 0 < η₂ := Real.sqrt_pos.2 (by positivity)
  have hη : 0 < η := lt_min hη₁ (lt_min hη₂ zero_lt_one)
  have hβ : 0 < β := Real.rpow_pos_of_pos (by positivity) _
  have hinit_div : C_init_mom / ((T : ℝ) * η * β) ≤ C_init_gap / ((T : ℝ) * η) := by
    have h1 := div_le_div_of_nonneg_right hinit (by positivity : 0 ≤ (T : ℝ) * η * β)
    have h2 : C_init_gap * β / ((T : ℝ) * η * β) = C_init_gap / ((T : ℝ) * η) := by
      field_simp [hTpos.ne', hη.ne', hβ.ne']
    rwa [h2] at h1
  have hcor := ransome_convergence_bounded_moments (η_bar := 1) hT hp1 hq1 hgap hc₁ hc₂ hsm
    zero_lt_one (G_avg := Gap_avg - C_init_gap / ((T : ℝ) * η)) (by linarith)
  have hmin_split : 1 / η ≤ 1 / η₁ + 1 / η₂ + 1 := by
    dsimp [η]
    have s1 := one_div_min_le_add hη₁ (lt_min hη₂ zero_lt_one)
    have s2 := one_div_min_le_add hη₂ zero_lt_one
    linarith
  have hdrift_split : C_init_gap / ((T : ℝ) * η) ≤
      C_init_gap / ((T : ℝ) * η₁) + C_init_gap / ((T : ℝ) * η₂) + C_init_gap / (T : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hmin_split (by positivity : 0 ≤ C_init_gap / (T : ℝ))
    have hrew : ∀ x : ℝ, C_init_gap / (T : ℝ) * (1 / x) = C_init_gap / ((T : ℝ) * x) := fun x ↦ by
      field_simp
    simpa only [mul_add, hrew, mul_one] using hmul
  have hrate1 := first_rate_term_eq hT hp1 hq1 hgap hCmom
  have hrate2 : C_init_gap / ((T : ℝ) * η₂) =
      Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp [η₂]
    rw [Real.sqrt_div hgap.le, Real.sqrt_mul hsm.le]
    have hgap_half : C_init_gap / Real.sqrt C_init_gap = Real.sqrt C_init_gap := by
      rw [div_eq_iff (Real.sqrt_ne_zero'.2 hgap), Real.mul_self_sqrt hgap.le]
    calc
      C_init_gap / ((T : ℝ) * (Real.sqrt C_init_gap / (Real.sqrt C_smooth * Real.sqrt (T : ℝ)))) =
          (C_init_gap / Real.sqrt C_init_gap) * Real.sqrt C_smooth *
            ((T : ℝ)⁻¹ * Real.sqrt (T : ℝ)) := by
          simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
      _ = Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [hgap_half, ← Real.sqrt_mul hgap.le, ← Real.rpow_neg_one, Real.sqrt_eq_rpow (T : ℝ),
            ← Real.rpow_add hTpos]
          congr 2; norm_num
  have hrate3 : (C_init_gap / 1) * (T : ℝ) ^ (-1 : ℝ) = C_init_gap / (T : ℝ) := by
    rw [div_one, Real.rpow_neg_one, div_eq_mul_inv]
  have htot : Gap_avg ≤
      (2 * C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
          (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) +
        2 * Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
        (C_init_gap / 1) * (T : ℝ) ^ (-1 : ℝ)) +
      C_init_gap / ((T : ℝ) * η) := by
    linarith [hcor]
  have h2div : (2 * C_init_gap) / (T : ℝ) = C_init_gap / (T : ℝ) + C_init_gap / (T : ℝ) := by ring
  linarith [htot, hdrift_split, hrate1, hrate2, hrate3, h2div]

/-- **Finite-Variance Specialization for RanSOM-B (`p = q = 2`, Corollary D.5, line 1078)**:
at `p = q = 2` (`A = K = 1/2`, `β = c₂ η / c₁`), RanSOM-B achieves the `O(T^(-1/3))` main rate. -/
theorem ransomb_convergence_finite_variance {C_init_gap C_init_mom c₁ c₂ C_smooth : ℝ}
    {T : ℕ} (hT : 1 ≤ T) (hgap : 0 < C_init_gap) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hsm : 0 < C_smooth) :
    let C_mom := Real.sqrt (c₁ * c₂)
    let η₁ := (C_init_gap / (2 * C_mom * (T : ℝ))) ^ (2 / 3 : ℝ)
    let η₂ := Real.sqrt (C_init_gap / (C_smooth * (T : ℝ)))
    let η := min η₁ (min η₂ 1)
    let β := c₂ * η / c₁
    ∀ {Gap_avg : ℝ},
      Gap_avg ≤ C_init_gap / ((T : ℝ) * η) + C_init_mom / ((T : ℝ) * η * β) +
        c₁ * Real.sqrt β + c₂ * η * β ^ (-(1 / 2 : ℝ)) + C_smooth * η →
      C_init_mom ≤ C_init_gap * β →
      Gap_avg ≤
        3 * C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(2 / 3 : ℝ)) *
          (T : ℝ) ^ (-(1 / 3 : ℝ)) +
        3 * Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
        (2 * C_init_gap) / (T : ℝ) := by
  intro C_mom η₁ η₂ η β Gap_avg hmaster hinit
  dsimp only [C_mom, η₁, η₂, η, β] at hmaster hinit ⊢
  have hcor := ransomb_convergence_general (p := 2) (q := 2) hT one_lt_two one_lt_two
    hgap hc₁ hc₂ hsm (C_init_mom := C_init_mom) (Gap_avg := Gap_avg)
  norm_num at hcor
  have hCmom_eq : c₁ ^ (1 / 2 : ℝ) * c₂ ^ (1 / 2 : ℝ) = Real.sqrt (c₁ * c₂) := by
    rw [← Real.mul_rpow hc₁.le hc₂.le, Real.sqrt_eq_rpow]
  rw [hCmom_eq, ← Real.sqrt_eq_rpow] at hcor
  exact hcor hmaster hinit

end ConstrainedConvergence

end Papers.arxiv_2602_06824
