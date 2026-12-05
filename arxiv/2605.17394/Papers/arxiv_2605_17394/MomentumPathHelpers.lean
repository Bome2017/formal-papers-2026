module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Taha El Bakkali, El Mahdi Chayti, Qiuyi Zhang,
Imane Rahali, and Omar Saadi, "Stochastic Zeroth-Order Optimization Under Heavy-Tailed Noise",
arXiv:2605.17394 (v1), https://arxiv.org/abs/2605.17394. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_17394.Defs

/-!
# Deterministic Momentum Trajectory and Complexity Helpers

Deterministic pathwise inequalities, Lyapunov descent, initialization, finite-horizon
localization, explicit complexity parameter sufficiency (`c₀ = c₁ = 1 / 32`), and logarithmic
inversion bounds supporting the high-probability convergence analysis of Momentum RSC-ZO in
El Bakkali, Chayti, Zhang, Rahali, and Saadi (`arXiv:2605.17394v1`).

## Main declarations

* **Error decomposition and Lyapunov function**: `Papers.«arxiv-2605.17394».zhat`, `zhat_def`,
  `zhat_zero`, `zhat_one`, `zhat_succ`, `norm_zhat_le`, `momDrift`, `momDrift_def`,
  `momDrift_zero`, `momLyapunov`, `momLyapunov_def`.
* **Drift recurrence and Lyapunov step**: `drift_recurrence_eq_of_eq`, `drift_recurrence_eq`,
  `drift_recurrence_sq_le`, `momentum_descent_step_le`, `isGradSmooth_oneStep_descent`,
  `sq_stepsize_cond_of_le`, `lyapunov_step_le`.
* **Initialization and localization**: `momentum_init_subopt_le`, `momentum_init_pointwise`,
  `momentum_localized_subopt_le`, `momentum_localized_pointwise`.
* **Complexity constants and log inversion**: `momentum_params_sufficient_of_c0_c1`,
  `logInvThreshold`, `logInvThreshold_def`, `log_inversion_rpow_bound`, `logInvThreshold_le`,
  `logInvThreshold_rpow_split`, `ceil_batch_rpow_bounds`, `smoothedGap_le_of_mu_le`,
  `estScale_le_of_mu_le`, `qMom_upper_bound`.

## Source correspondence

`main.tex` (`arXiv:2605.17394v1`):
* `\label{app:momentum}` Setup, `\label{lem:momentum-onestep-bias}`: `zhat`, `zhat_succ`,
  `norm_zhat_le`, `momDrift`, `momLyapunov`.
* `\label{lem:momentum-drift-recurrence}`: `drift_recurrence_eq_of_eq`, `drift_recurrence_eq`,
  `drift_recurrence_sq_le`.
* `\label{lem:momentum-descent}`: `momentum_descent_step_le`.
* `\label{thm:momentum-lyapunov-step}`: `sq_stepsize_cond_of_le`, `lyapunov_step_le`.
* `\label{lem:momentum-initialization}`: `momentum_init_subopt_le`, `momentum_init_pointwise`.
* `\label{thm:momentum-localized-convergence}`: `momentum_localized_subopt_le`,
  `momentum_localized_pointwise`.
* `\label{thm:momentum-main}`, `\label{rem:momentum-complexity}`,
  `\label{cor:momentum-complexity}`: `momentum_params_sufficient_of_c0_c1`, `logInvThreshold`,
  `log_inversion_rpow_bound`, `logInvThreshold_le`, `logInvThreshold_rpow_split`,
  `ceil_batch_rpow_bounds`, `smoothedGap_le_of_mu_le`, `estScale_le_of_mu_le`,
  `qMom_upper_bound`.
-/

public section
noncomputable section

open Filter Finset InnerProductSpace Metric Set PaperLib
open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_17394

/-! ### 1. Weighted Fluctuations, Drift Error, and Lyapunov Function -/

section Definitions

/-- Geometrically weighted momentum sum `∑ s ∈ [1, t], β^(t - s) * (1 - β) • a s`. -/
def zhat {E : Type*} [AddCommMonoid E] [Module ℝ E] (β : ℝ) (a : ℕ → E) (t : ℕ) : E :=
  ∑ s ∈ Finset.Icc 1 t, (β ^ (t - s) * (1 - β)) • a s

/-- Definitional sum formula for `zhat`. -/
theorem zhat_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (β : ℝ) (a : ℕ → E) (t : ℕ) :
    zhat β a t = ∑ s ∈ Finset.Icc 1 t, (β ^ (t - s) * (1 - β)) • a s := by rfl

/-- At `t = 0`, the empty sum `zhat β a 0` vanishes. -/
@[simp, grind =]
theorem zhat_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] (β : ℝ) (a : ℕ → E) :
    zhat β a 0 = 0 := by simp [zhat_def]

/-- At `t = 1`, `zhat β a 1 = (1 - β) • a 1`. -/
@[simp, grind =]
theorem zhat_one {E : Type*} [AddCommMonoid E] [Module ℝ E] (β : ℝ) (a : ℕ → E) :
    zhat β a 1 = (1 - β) • a 1 := by simp [zhat_def]

/-- One-step recursion `zhat β a (t + 1) = β • zhat β a t + (1 - β) • a (t + 1)`. -/
theorem zhat_succ {E : Type*} [AddCommMonoid E] [Module ℝ E] (β : ℝ) (a : ℕ → E) (t : ℕ) :
    zhat β a (t + 1) = β • zhat β a t + (1 - β) • a (t + 1) := by
  rw [zhat_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1), zhat_def, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hst : s ≤ t := (Finset.mem_Icc.mp hs).2
    rw [show t + 1 - s = (t - s) + 1 by omega, pow_succ', mul_assoc, smul_smul]
  · simp

/-- Uniform norm bound `‖zhat β a t‖ ≤ B` when `0 ≤ β ≤ 1` and `∀ s ∈ [1, t], ‖a s‖ ≤ B`. -/
theorem norm_zhat_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {β B : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hB : 0 ≤ B) {a : ℕ → E} {t : ℕ}
    (ha : ∀ s ∈ Finset.Icc 1 t, ‖a s‖ ≤ B) : ‖zhat β a t‖ ≤ B := by
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have hwsum : ∀ n : ℕ, ∑ s ∈ Finset.Icc 1 n, β ^ (n - s) * (1 - β) ≤ 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have hterm : ∑ s ∈ Finset.Icc 1 n, β ^ (n + 1 - s) * (1 - β) =
          β * ∑ s ∈ Finset.Icc 1 n, β ^ (n - s) * (1 - β) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
        have := (Finset.mem_Icc.mp hs).2
        rw [show n + 1 - s = (n - s) + 1 by omega, pow_succ']; ring
      rw [hterm, Nat.sub_self, pow_zero, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left ih hβ0]
  rw [zhat_def]
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (g := fun s ↦ (β ^ (t - s) * (1 - β)) * B) fun s hs ↦ ?_).trans ?_)
  · have hw : 0 ≤ β ^ (t - s) * (1 - β) := mul_nonneg (pow_nonneg hβ0 _) h1β
    rw [norm_smul, Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (ha s hs) hw
  · rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hB (hwsum t)

/-- Deterministic residual tracking error `u_t = (m_t - gf_t) - zhat β a t`. -/
def momDrift {E : Type*} [AddCommGroup E] [Module ℝ E] (β : ℝ) (m gf a : ℕ → E) (t : ℕ) :
    E := (m t - gf t) - zhat β a t

/-- Definitional formula for `momDrift`. -/
theorem momDrift_def {E : Type*} [AddCommGroup E] [Module ℝ E] (β : ℝ) (m gf a : ℕ → E)
    (t : ℕ) : momDrift β m gf a t = (m t - gf t) - zhat β a t := by rfl

/-- At `t = 0`, `momDrift β m gf a 0 = m 0 - gf 0`. -/
@[simp, grind =]
theorem momDrift_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (β : ℝ) (m gf a : ℕ → E) :
    momDrift β m gf a 0 = m 0 - gf 0 := by simp [momDrift_def]

/-- Lyapunov potential `Φ_t = fμ(x_t) + (2 * α / (1 - β)) * ‖u_t‖ ^ 2`. -/
def momLyapunov {E : Type*} [NormedAddCommGroup E] (α β : ℝ) (fμ : E → ℝ) (x u : ℕ → E)
    (t : ℕ) : ℝ := fμ (x t) + 2 * α / (1 - β) * ‖u t‖ ^ 2

/-- Definitional formula for `momLyapunov`. -/
theorem momLyapunov_def {E : Type*} [NormedAddCommGroup E] (α β : ℝ) (fμ : E → ℝ)
    (x u : ℕ → E) (t : ℕ) :
    momLyapunov α β fμ x u t = fμ (x t) + 2 * α / (1 - β) * ‖u t‖ ^ 2 := by rfl

end Definitions

/-! ### 2. Deterministic Drift Recurrence, Descent, and Lyapunov Step -/

section TrajectoryLemmas

/-- Abstract one-step algebraic drift recurrence for `u = m - gf - z`. -/
theorem drift_recurrence_eq_of_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (β : ℝ)
    {u0 u1 m0 m1 g1 gf0 gf1 z0 z1 a1 b1 : E} (hu0 : u0 = m0 - gf0 - z0)
    (hu1 : u1 = m1 - gf1 - z1) (hz1 : z1 = β • z0 + (1 - β) • a1)
    (hm1 : m1 = β • m0 + (1 - β) • g1) (hg1 : g1 = gf1 + a1 + b1) :
    u1 = β • u0 + (1 - β) • b1 + β • (gf0 - gf1) := by
  rw [hu1, hu0, hm1, hg1, hz1]; module

/-- Deterministic drift recurrence
`momDrift (t + 1) = β • momDrift t + (1 - β) • b (t + 1) + β • (gf t - gf (t + 1))`. -/
theorem drift_recurrence_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (β : ℝ)
    (m g gf a b : ℕ → E) (t : ℕ) (hm : m (t + 1) = β • m t + (1 - β) • g (t + 1))
    (hg : g (t + 1) = gf (t + 1) + a (t + 1) + b (t + 1)) :
    momDrift β m gf a (t + 1) =
      β • momDrift β m gf a t + (1 - β) • b (t + 1) + β • (gf t - gf (t + 1)) :=
  drift_recurrence_eq_of_eq β (momDrift_def β m gf a t) (momDrift_def β m gf a (t + 1))
    (zhat_succ β a t) hm hg

/-- Squared-norm one-step drift bound along the momentum update (`main.tex` L3522–3548). -/
theorem drift_recurrence_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α β L B : ℝ} {u b gf m x : ℕ → E} {t : ℕ}
    (hu : u (t + 1) = β • u t + (1 - β) • b (t + 1) + β • (gf t - gf (t + 1)))
    (hβ1 : 1 / 2 ≤ β) (hβ2 : β < 1) (hα : 0 ≤ α) (hx : x (t + 1) = x t - α • m t)
    (hgf : ‖gf t - gf (t + 1)‖ ≤ L * ‖x t - x (t + 1)‖) (hb : ‖b (t + 1)‖ ≤ B) :
    ‖u (t + 1)‖ ^ 2 ≤
      (1 + β) / 2 * ‖u t‖ ^ 2 + 2 * (1 - β) * B ^ 2 +
        (3 * β ^ 2 * L ^ 2 * α ^ 2) / (1 - β) * ‖m t‖ ^ 2 := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) hβ1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ2
  let q : E := β • u t + (1 - β) • b (t + 1)
  let r : E := β • (gf t - gf (t + 1))
  let ρ : ℝ := (1 - β) / (2 * β)
  have hρ : 0 < ρ := div_pos h1β (by positivity)
  have hq_sq : ‖q‖ ^ 2 ≤ β * ‖u t‖ ^ 2 + (1 - β) * B ^ 2 := by
    have hq_id : ‖q‖ ^ 2 + β * (1 - β) * ‖u t - b (t + 1)‖ ^ 2 =
        β * ‖u t‖ ^ 2 + (1 - β) * ‖b (t + 1)‖ ^ 2 := by
      dsimp only [q]
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg hβ0.le, Real.norm_of_nonneg h1β.le,
        real_inner_smul_left, real_inner_smul_right]; ring
    have hrem : 0 ≤ β * (1 - β) * ‖u t - b (t + 1)‖ ^ 2 := by positivity
    have hb_sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) h1β.le
    linarith
  have hyoung : ‖q + r‖ ^ 2 ≤ (1 + ρ) * ‖q‖ ^ 2 + (1 + 1 / ρ) * ‖r‖ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hρ
    rw [norm_add_sq_real]
    have hsub : ρ * ((1 + ρ) * ‖q‖ ^ 2 + (1 + 1 / ρ) * ‖r‖ ^ 2) -
        ρ * (‖q‖ ^ 2 + 2 * ⟪q, r⟫_ℝ + ‖r‖ ^ 2) =
        (ρ * ‖q‖ - ‖r‖) ^ 2 + 2 * ρ * (‖q‖ * ‖r‖ - ⟪q, r⟫_ℝ) := by
      field_simp [hρ.ne']; ring
    nlinarith [sq_nonneg (ρ * ‖q‖ - ‖r‖),
      mul_nonneg hρ.le (sub_nonneg.mpr (real_inner_le_norm q r))]
  have h1ρ : 1 + ρ = (1 + β) / (2 * β) := by dsimp [ρ]; field_simp [hβ0.ne']; ring
  have h1ρ_le : 1 + ρ ≤ 2 := by rw [h1ρ, div_le_iff₀ (by positivity)]; linarith
  have hq_scaled : (1 + ρ) * ‖q‖ ^ 2 ≤ (1 + β) / 2 * ‖u t‖ ^ 2 + 2 * (1 - β) * B ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hq_sq (by positivity : 0 ≤ 1 + ρ)
    have h2 : (1 + ρ) * β = (1 + β) / 2 := by rw [h1ρ]; field_simp [hβ0.ne']
    have h3 : (1 + ρ) * (1 - β) * B ^ 2 ≤ 2 * (1 - β) * B ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1ρ_le h1β.le) (sq_nonneg B)
    rw [mul_add, ← mul_assoc, h2, ← mul_assoc] at h1
    linarith
  have hinvρ_le : 1 + 1 / ρ ≤ 3 * β / (1 - β) := by
    rw [show 1 + 1 / ρ = (1 + β) / (1 - β) by dsimp [ρ]; field_simp [hβ0.ne', h1β.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith) h1β.le
  have hr_sq : ‖r‖ ^ 2 ≤ β ^ 2 * L ^ 2 * α ^ 2 * ‖m t‖ ^ 2 := by
    have hxdiff : ‖x t - x (t + 1)‖ = α * ‖m t‖ := by
      rw [hx, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hα]
    have hr_norm : ‖r‖ ≤ β * L * α * ‖m t‖ := by
      dsimp only [r]; rw [norm_smul, Real.norm_of_nonneg hβ0.le]
      exact (mul_le_mul_of_nonneg_left (hgf.trans_eq (by rw [hxdiff])) hβ0.le).trans_eq (by ring)
    exact (pow_le_pow_left₀ (norm_nonneg _) hr_norm 2).trans_eq (by ring)
  have hr_scaled : (1 + 1 / ρ) * ‖r‖ ^ 2 ≤
      (3 * β ^ 2 * L ^ 2 * α ^ 2) / (1 - β) * ‖m t‖ ^ 2 := by
    have h1 := mul_le_mul hinvρ_le hr_sq (sq_nonneg _) (by positivity)
    have hβ3 : β ^ 3 ≤ β ^ 2 := by nlinarith [sq_nonneg β]
    have hLα_sq : 0 ≤ L ^ 2 * α ^ 2 := by positivity
    have h2 : (3 * β / (1 - β)) * (β ^ 2 * L ^ 2 * α ^ 2 * ‖m t‖ ^ 2) ≤
        (3 * β ^ 2 * L ^ 2 * α ^ 2) / (1 - β) * ‖m t‖ ^ 2 := by
      rw [show (3 * β / (1 - β)) * (β ^ 2 * L ^ 2 * α ^ 2 * ‖m t‖ ^ 2) =
          (3 * β ^ 3 * L ^ 2 * α ^ 2) / (1 - β) * ‖m t‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by nlinarith) h1β.le) (sq_nonneg _)
    exact h1.trans h2
  rw [hu]; change ‖q + r‖ ^ 2 ≤ _; linarith

/-- One-step descent inequality along `x_{t+1} = x_t - α m_t` (`lem:momentum-descent`). -/
theorem momentum_descent_step_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L α : ℝ} {fμ : E → ℝ} (hfμ : Optimization.IsGradSmooth L fμ)
    (hα : 0 ≤ α) (hLα : L * α ≤ 1 / 2) {x m u zh : ℕ → E} {t : ℕ}
    (hx : x (t + 1) = x t - α • m t) (hdec : m t - gradient fμ (x t) = u t + zh t) :
    fμ (x (t + 1)) ≤
      fμ (x t) - α / 2 * ‖gradient fμ (x t)‖ ^ 2 - α / 4 * ‖m t‖ ^ 2 +
        α * ‖u t‖ ^ 2 + α * ‖zh t‖ ^ 2 := by
  have hstep := hfμ.le_add_inner_gradient_add_half_norm_sq (x t) (x (t + 1))
  have hxdiff : x (t + 1) - x t = -(α • m t) := by rw [hx, sub_sub_cancel_left]
  have hinner : ⟪gradient fμ (x t), x (t + 1) - x t⟫_ℝ = -α * ⟪gradient fμ (x t), m t⟫_ℝ := by
    rw [hxdiff, inner_neg_right, real_inner_smul_right]; ring
  have hnorm : ‖x (t + 1) - x t‖ ^ 2 = α ^ 2 * ‖m t‖ ^ 2 := by
    rw [hxdiff, norm_neg, norm_smul, Real.norm_of_nonneg hα, mul_pow]
  have hpol : -⟪gradient fμ (x t), m t⟫_ℝ =
      1 / 2 * ‖u t + zh t‖ ^ 2 - 1 / 2 * ‖gradient fμ (x t)‖ ^ 2 - 1 / 2 * ‖m t‖ ^ 2 := by
    have hrev : ‖gradient fμ (x t) - m t‖ ^ 2 = ‖u t + zh t‖ ^ 2 := by rw [norm_sub_rev, hdec]
    linarith [norm_sub_sq_real (gradient fμ (x t)) (m t)]
  have hsum_sq : ‖u t + zh t‖ ^ 2 ≤ 2 * ‖u t‖ ^ 2 + 2 * ‖zh t‖ ^ 2 := by
    linarith [norm_add_sq_real (u t) (zh t), norm_sub_sq_real (u t) (zh t),
      sq_nonneg ‖u t - zh t‖]
  have hα_sub : α / 4 * ‖m t‖ ^ 2 ≤ α / 2 * (1 - L * α) * ‖m t‖ ^ 2 := by
    have h12 : (1 : ℝ) / 2 ≤ 1 - L * α := by linarith
    nlinarith [mul_nonneg hα (sq_nonneg ‖m t‖)]
  have hsum_scaled := mul_le_mul_of_nonneg_left hsum_sq (by positivity : 0 ≤ α / 2)
  rw [hinner, hnorm,
    show -α * ⟪gradient fμ (x t), m t⟫_ℝ = α * (-⟪gradient fμ (x t), m t⟫_ℝ) by ring,
    hpol] at hstep
  linarith

/-- General one-step inexact descent inequality for any `L`-gradient-smooth function. -/
theorem isGradSmooth_oneStep_descent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L α : ℝ} {f : E → ℝ} (hf : Optimization.IsGradSmooth L f)
    (hL : 0 < L) (hα0 : 0 ≤ α) (hα : α ≤ 1 / (4 * L)) (x g : E) :
    f (x - α • g) ≤
      f x - α / 2 * ‖gradient f x‖ ^ 2 + 5 * α / 4 * ‖g - gradient f x‖ ^ 2 := by
  have hLα : L * α ≤ 1 / 2 := by
    have h := (mul_le_mul_of_nonneg_left hα hL.le).trans_eq
      (show L * (1 / (4 * L)) = 1 / 4 by field_simp [hL.ne'])
    linarith
  have hdesc := momentum_descent_step_le hf hα0 hLα (x := fun n ↦ if n = 0 then x else x - α • g)
    (m := fun _ ↦ g) (u := fun _ ↦ g - gradient f x) (zh := fun _ ↦ 0) (t := 0) rfl (by simp)
  have hm_nn : 0 ≤ α / 4 * ‖g‖ ^ 2 := by positivity
  have he_nn : 0 ≤ α * ‖g - gradient f x‖ ^ 2 := by positivity
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hdesc
  linarith

/-- Algebraic sufficiency for the quadratic stepsize condition in `thm:momentum-lyapunov-step`.
-/
theorem sq_stepsize_cond_of_le {α β L : ℝ} (hL : 0 < L) (hβ : 0 < β) (hα0 : 0 ≤ α)
    (hα : α ≤ (1 - β) / (4 * Real.sqrt 3 * β * L)) :
    6 * β ^ 2 * L ^ 2 * α ^ 2 ≤ (1 - β) ^ 2 / 8 := by
  have hsq := pow_le_pow_left₀ (by positivity)
    ((le_div_iff₀' (by positivity : 0 < 4 * Real.sqrt 3 * β * L)).mp hα) 2
  rw [show (4 * Real.sqrt 3 * β * L * α) ^ 2 = 48 * β ^ 2 * L ^ 2 * α ^ 2 by
    calc (4 * Real.sqrt 3 * β * L * α) ^ 2 = 16 * Real.sqrt 3 ^ 2 * β ^ 2 * L ^ 2 * α ^ 2 := by
          ring
      _ = 48 * β ^ 2 * L ^ 2 * α ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring] at hsq
  linarith

/-- One-step Lyapunov inequality (`thm:momentum-lyapunov-step`). -/
theorem lyapunov_step_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L α β U B : ℝ} {fμ : E → ℝ} (hfμ : Optimization.IsGradSmooth L fμ)
    (hβ2 : β < 1) (hα : 0 ≤ α) (hLα : L * α ≤ 1 / 2)
    (hα_quad : 6 * β ^ 2 * L ^ 2 * α ^ 2 ≤ (1 - β) ^ 2 / 8)
    {x m u zh : ℕ → E} {t : ℕ} (hx : x (t + 1) = x t - α • m t)
    (hdec : m t - gradient fμ (x t) = u t + zh t) (hzh : ‖zh t‖ ≤ U)
    (hdrift : ‖u (t + 1)‖ ^ 2 ≤ (1 + β) / 2 * ‖u t‖ ^ 2 + 2 * (1 - β) * B ^ 2 +
      (3 * β ^ 2 * L ^ 2 * α ^ 2) / (1 - β) * ‖m t‖ ^ 2) :
    momLyapunov α β fμ x u (t + 1) ≤
      momLyapunov α β fμ x u t - α / 2 * ‖gradient fμ (x t)‖ ^ 2 - α / 8 * ‖m t‖ ^ 2 +
        α * (U ^ 2 + 4 * B ^ 2) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ2
  have hdesc := momentum_descent_step_le hfμ hα hLα hx hdec
  have hzh_sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzh 2) hα
  have hu_scaled := mul_le_mul_of_nonneg_left (by linarith : ‖u (t + 1)‖ ^ 2 - ‖u t‖ ^ 2 ≤
      -(1 - β) / 2 * ‖u t‖ ^ 2 + 2 * (1 - β) * B ^ 2 +
        (3 * β ^ 2 * L ^ 2 * α ^ 2) / (1 - β) * ‖m t‖ ^ 2)
    (div_nonneg (mul_nonneg zero_le_two hα) h1β.le)
  have hquad_div : 6 * β ^ 2 * L ^ 2 * α ^ 2 / (1 - β) ^ 2 ≤ 1 / 8 :=
    (div_le_iff₀ (sq_pos_of_pos h1β)).mpr (by linarith)
  have hm_term : 2 * α / (1 - β) * ((3 * β ^ 2 * L ^ 2 * α ^ 2) / (1 - β) * ‖m t‖ ^ 2) ≤
      α / 8 * ‖m t‖ ^ 2 := by
    rw [show 2 * α / (1 - β) * ((3 * β ^ 2 * L ^ 2 * α ^ 2) / (1 - β) * ‖m t‖ ^ 2) =
      (6 * β ^ 2 * L ^ 2 * α ^ 2 / (1 - β) ^ 2) * (α * ‖m t‖ ^ 2) by
      field_simp [h1β.ne']; ring]
    nlinarith [mul_le_mul_of_nonneg_right hquad_div (mul_nonneg hα (sq_nonneg ‖m t‖))]
  have hlin : 2 * α / (1 - β) * (-(1 - β) / 2 * ‖u t‖ ^ 2 + 2 * (1 - β) * B ^ 2 +
      (3 * β ^ 2 * L ^ 2 * α ^ 2) / (1 - β) * ‖m t‖ ^ 2) =
      -α * ‖u t‖ ^ 2 + 4 * α * B ^ 2 +
        2 * α / (1 - β) * ((3 * β ^ 2 * L ^ 2 * α ^ 2) / (1 - β) * ‖m t‖ ^ 2) := by
    field_simp [h1β.ne']; ring
  rw [mul_sub, hlin] at hu_scaled
  rw [momLyapunov_def, momLyapunov_def]; linarith

end TrajectoryLemmas

/-! ### 3. Initialization and Finite-Horizon Localization -/

section InitAndLocalization

/-- First-iterate suboptimality localization `f(x_1) - f_* ≤ 3 Δ̄_0 ≤ 4 Δ̄_0` without `b_1`. -/
theorem momentum_init_subopt_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L μ α f_star Δ₀ Δbar₀ G : ℝ} {f fμ : E → ℝ} {x₀ x₁ g₀ : E}
    (hfμ : Optimization.IsGradSmooth L fμ) (hlow : f_star ≤ f x₀)
    (hbias₀ : |fμ x₀ - f x₀| ≤ L * μ ^ 2 / 2) (hbias₁ : |fμ x₁ - f x₁| ≤ L * μ ^ 2 / 2)
    (hΔ₀ : Δ₀ = f x₀ - f_star) (hΔbar₀ : Δbar₀ = Δ₀ + L * μ ^ 2 / 2)
    (hL : 0 < L) (hα0 : 0 ≤ α) (hα : α ≤ 1 / (4 * L)) (hx₁ : x₁ = x₀ - α • g₀)
    (hG : ‖g₀ - gradient fμ x₀‖ ≤ G) (hinit_sub : 5 * α / 4 * G ^ 2 ≤ Δbar₀) :
    fμ x₁ - f_star ≤ 2 * Δbar₀ ∧ f x₁ - f_star ≤ 3 * Δbar₀ ∧ 3 * Δbar₀ ≤ 4 * Δbar₀ := by
  have hdesc := isGradSmooth_oneStep_descent hfμ hL hα0 hα x₀ g₀
  rw [← hx₁] at hdesc
  have hG_sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hG 2)
    (by positivity : 0 ≤ 5 * α / 4)
  have hgrad : 0 ≤ α / 2 * ‖gradient fμ x₀‖ ^ 2 := by positivity
  have hhalf_nn : 0 ≤ L * μ ^ 2 / 2 := (abs_nonneg _).trans hbias₀
  have hfμ1 : fμ x₁ - f_star ≤ 2 * Δbar₀ := by linarith [(abs_le.mp hbias₀).2]
  have hfx1 : f x₁ - f_star ≤ 3 * Δbar₀ := by linarith [(abs_le.mp hbias₁).1]
  exact ⟨hfμ1, hfx1, by linarith⟩

/-- Deterministic initialization lemma (`lem:momentum-initialization`, `main.tex` L3754–3821).
-/
theorem momentum_init_pointwise {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L μ α β f_star Δ₀ Δbar₀ G B : ℝ} {f fμ : E → ℝ}
    {x₀ x₁ g₀ g₁ m₁ a₁ b₁ u₁ : E} (hf : Optimization.IsGradSmooth L f)
    (hfμ : Optimization.IsGradSmooth L fμ) (hlow : ∀ y, f_star ≤ f y)
    (hbias_val : ∀ y, |fμ y - f y| ≤ L * μ ^ 2 / 2)
    (hbias_grad : ‖gradient fμ x₀ - gradient f x₀‖ ≤ L * μ)
    (hΔ₀ : Δ₀ = f x₀ - f_star) (hΔbar₀ : Δbar₀ = Δ₀ + L * μ ^ 2 / 2)
    (hL : 0 < L) (hα0 : 0 ≤ α) (hα : α ≤ 1 / (4 * L)) (hβ0 : 0 ≤ β) (hβ2 : β < 1)
    (hx₁ : x₁ = x₀ - α • g₀) (hm₁ : m₁ = β • g₀ + (1 - β) • g₁)
    (hg₁ : g₁ = gradient fμ x₁ + a₁ + b₁) (hu₁ : u₁ = m₁ - gradient fμ x₁ - (1 - β) • a₁)
    (hG : ‖g₀ - gradient fμ x₀‖ ≤ G) (hb₁ : f x₁ - f_star ≤ 4 * Δbar₀ → ‖b₁‖ ≤ B)
    (hinit : 5 * α / 4 * G ^ 2 + 2 * α / (1 - β) *
      (β * ((1 + L * α) * G + L * α * (Real.sqrt (2 * L * Δ₀) + L * μ)) +
        (1 - β) * B) ^ 2 ≤ Δbar₀) :
    f x₁ - f_star ≤ 3 * Δbar₀ ∧ 3 * Δbar₀ ≤ 4 * Δbar₀ ∧
      (fμ x₁ + 2 * α / (1 - β) * ‖u₁‖ ^ 2) - f_star ≤ 2 * Δbar₀ := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ2
  have hinit_sub : 5 * α / 4 * G ^ 2 ≤ Δbar₀ := by
    have hnn : 0 ≤ 2 * α / (1 - β) * (β * ((1 + L * α) * G +
        L * α * (Real.sqrt (2 * L * Δ₀) + L * μ)) + (1 - β) * B) ^ 2 := by positivity
    linarith
  have ⟨_, hfx1_3, h34⟩ := momentum_init_subopt_le hfμ (hlow x₀) (hbias_val x₀)
    (hbias_val x₁) hΔ₀ hΔbar₀ hL hα0 hα hx₁ hG hinit_sub
  have hb₁_norm : ‖b₁‖ ≤ B := hb₁ (hfx1_3.trans h34)
  have hgrad0 : ‖gradient f x₀‖ ≤ Real.sqrt (2 * L * Δ₀) :=
    Real.le_sqrt_of_sq_le (by rw [hΔ₀]; exact hf.norm_gradient_sq_le_two_mul_sub hlow x₀)
  have hgradμ0 : ‖gradient fμ x₀‖ ≤ Real.sqrt (2 * L * Δ₀) + L * μ := by
    have h := norm_add_le (gradient fμ x₀ - gradient f x₀) (gradient f x₀)
    rw [sub_add_cancel] at h; linarith
  have hg0 : ‖g₀‖ ≤ Real.sqrt (2 * L * Δ₀) + L * μ + G := by
    have h := norm_add_le (g₀ - gradient fμ x₀) (gradient fμ x₀)
    rw [sub_add_cancel] at h; linarith
  have hg0_diff1 : ‖g₀ - gradient fμ x₁‖ ≤
      (1 + L * α) * G + L * α * (Real.sqrt (2 * L * Δ₀) + L * μ) := by
    have hxdiff : ‖x₀ - x₁‖ = α * ‖g₀‖ := by
      rw [hx₁, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hα0]
    have hgd := (hfμ.norm_gradient_sub_le x₀ x₁).trans_eq (by rw [hxdiff, ← mul_assoc])
    have htri := norm_add_le (g₀ - gradient fμ x₀) (gradient fμ x₀ - gradient fμ x₁)
    rw [sub_add_sub_cancel] at htri
    have h2 := hgd.trans (mul_le_mul_of_nonneg_left hg0 (mul_nonneg hL.le hα0))
    linarith [show G + L * α * (Real.sqrt (2 * L * Δ₀) + L * μ + G) =
      (1 + L * α) * G + L * α * (Real.sqrt (2 * L * Δ₀) + L * μ) by ring]
  have hu1_norm : ‖u₁‖ ≤
      β * ((1 + L * α) * G + L * α * (Real.sqrt (2 * L * Δ₀) + L * μ)) + (1 - β) * B := by
    rw [show u₁ = β • (g₀ - gradient fμ x₁) + (1 - β) • b₁ by rw [hu₁, hm₁, hg₁]; module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ0, Real.norm_of_nonneg h1β.le]
    exact add_le_add (mul_le_mul_of_nonneg_left hg0_diff1 hβ0)
      (mul_le_mul_of_nonneg_left hb₁_norm h1β.le)
  have hdesc := isGradSmooth_oneStep_descent hfμ hL hα0 hα x₀ g₀
  rw [← hx₁] at hdesc
  have hG_sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hG 2)
    (by positivity : 0 ≤ 5 * α / 4)
  have hgrad_nn : 0 ≤ α / 2 * ‖gradient fμ x₀‖ ^ 2 := by positivity
  have hscale_le := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu1_norm 2)
    (div_nonneg (mul_nonneg zero_le_two hα0) h1β.le)
  exact ⟨hfx1_3, h34, by linarith [(abs_le.mp (hbias_val x₀)).2]⟩

/-- Finite-horizon localization induction (`thm:momentum-localized-convergence`, Part 1). -/
theorem momentum_localized_subopt_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : ℕ} {α β L μ f_star Δbar₀ U B : ℝ} {f fμ : E → ℝ} {x m u : ℕ → E}
    (hT : 4 ≤ T) (hα : 0 ≤ α) (hβ1 : 1 / 2 ≤ β) (hβ2 : β < 1)
    (hbias_val : ∀ y, |fμ y - f y| ≤ L * μ ^ 2 / 2) (hΔ₀ : f (x 0) - f_star ≤ Δbar₀)
    (hμΔ : L * μ ^ 2 / 2 ≤ Δbar₀)
    (hinit : momLyapunov α β fμ x u 1 - f_star ≤ 2 * Δbar₀)
    (hloc : (T - 1 : ℝ) * α * (U ^ 2 + 4 * B ^ 2) ≤ Δbar₀)
    (hdesc : ∀ t ∈ Finset.Icc 1 (T - 2), (∀ s ≤ t, f (x s) - f_star ≤ 4 * Δbar₀) →
      fμ (x (t + 1)) ≤ fμ (x t) - α / 2 * ‖gradient fμ (x t)‖ ^ 2 - α / 4 * ‖m t‖ ^ 2 +
        α * ‖u t‖ ^ 2 + α * U ^ 2)
    (hlyap : ∀ t ∈ Finset.Icc 1 (T - 2), (∀ s ≤ t + 1, f (x s) - f_star ≤ 4 * Δbar₀) →
      momLyapunov α β fμ x u (t + 1) ≤ momLyapunov α β fμ x u t -
        α / 2 * ‖gradient fμ (x t)‖ ^ 2 - α / 8 * ‖m t‖ ^ 2 + α * (U ^ 2 + 4 * B ^ 2)) :
    (∀ t ∈ Finset.Icc 0 (T - 1), f (x t) - f_star ≤ 4 * Δbar₀) ∧
      (∀ t ∈ Finset.Icc 1 (T - 1),
        momLyapunov α β fμ x u t - f_star ≤
          2 * Δbar₀ + ((t - 1 : ℕ) : ℝ) * α * (U ^ 2 + 4 * B ^ 2)) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ2
  have hΔbar_nn : 0 ≤ Δbar₀ := ((abs_nonneg _).trans (hbias_val (x 0))).trans hμΔ
  have h0_loc : f (x 0) - f_star ≤ 4 * Δbar₀ := by linarith
  have h1_loc : f (x 1) - f_star ≤ 4 * Δbar₀ := by
    have hnn : 0 ≤ 2 * α / (1 - β) * ‖u 1‖ ^ 2 := by positivity
    rw [momLyapunov_def] at hinit; linarith [(abs_le.mp (hbias_val (x 1))).1]
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ T - 1 →
      (∀ s ≤ k, f (x s) - f_star ≤ 4 * Δbar₀) ∧
        momLyapunov α β fμ x u k - f_star ≤
          2 * Δbar₀ + ((k - 1 : ℕ) : ℝ) * α * (U ^ 2 + 4 * B ^ 2) := fun k hk1 hkT ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk1 with hkeq | hkgt
      · obtain rfl : k = 0 := by omega
        refine ⟨fun s hs ↦ ?_, by simpa using hinit⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl <;> assumption
      · have hk1 : 1 ≤ k := by omega
        have hk_mem : k ∈ Finset.Icc 1 (T - 2) := Finset.mem_Icc.mpr ⟨hk1, by omega⟩
        obtain ⟨ih_loc, ih_lyap⟩ := ih hk1 (by omega)
        have hdesc_k := hdesc k hk_mem ih_loc
        have hα_le : α * ‖u k‖ ^ 2 ≤ 2 * α / (1 - β) * ‖u k‖ ^ 2 := by
          have h12 : (1 : ℝ) ≤ 2 / (1 - β) := (one_le_div h1β).mpr (by linarith)
          linarith [le_mul_of_one_le_left (by positivity : 0 ≤ α * ‖u k‖ ^ 2) h12,
            show 2 / (1 - β) * (α * ‖u k‖ ^ 2) = 2 * α / (1 - β) * ‖u k‖ ^ 2 by ring]
        have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk1
        have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 ≤ (T - 1 : ℝ) := by
          have hkT' : (k : ℝ) ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ T - 1)
          rw [Nat.cast_sub (by omega), Nat.cast_one] at hkT'; linarith
        have hB4 : 0 ≤ 4 * α * B ^ 2 := by positivity
        have hstep_loc := mul_le_mul_of_nonneg_right hk_cast
          (by positivity : 0 ≤ α * (U ^ 2 + 4 * B ^ 2))
        have hg1 : 0 ≤ α / 2 * ‖gradient fμ (x k)‖ ^ 2 := by positivity
        have hm1 : 0 ≤ α / 4 * ‖m k‖ ^ 2 := by positivity
        have hfμ_bound : fμ (x (k + 1)) - f_star ≤ 3 * Δbar₀ := by
          rw [momLyapunov_def] at ih_lyap; linarith
        have hloc_next : ∀ s ≤ k + 1, f (x s) - f_star ≤ 4 * Δbar₀ := fun s hs ↦ by
          rcases Nat.le_succ_iff.mp hs with hle | rfl
          · exact ih_loc s hle
          · linarith [(abs_le.mp (hbias_val (x (k + 1)))).1]
        have hlyap_k := hlyap k hk_mem hloc_next
        have hm2 : 0 ≤ α / 8 * ‖m k‖ ^ 2 := by positivity
        have hm_sum : ((k - 1 : ℕ) : ℝ) * α * (U ^ 2 + 4 * B ^ 2) + α * (U ^ 2 + 4 * B ^ 2) =
            (k : ℝ) * α * (U ^ 2 + 4 * B ^ 2) := by
          calc ((k - 1 : ℕ) : ℝ) * α * (U ^ 2 + 4 * B ^ 2) + α * (U ^ 2 + 4 * B ^ 2)
              = (((k - 1 : ℕ) : ℝ) + 1) * (α * (U ^ 2 + 4 * B ^ 2)) := by ring
            _ = (k : ℝ) * α * (U ^ 2 + 4 * B ^ 2) := by rw [hcast]; ring
        refine ⟨hloc_next, ?_⟩; rw [Nat.add_sub_cancel]; linarith
  exact ⟨fun t ht ↦ by
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · exact h0_loc
    · exact (hind t ht0 (Finset.mem_Icc.mp ht).2).1 t le_rfl,
    fun t ht ↦ (hind t (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2).2⟩

/-- Deterministic localized convergence bound (`thm:momentum-localized-convergence`). -/
theorem momentum_localized_pointwise {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : ℕ} {α β L μ f_star Δbar₀ U B : ℝ} {f fμ : E → ℝ} {x m u : ℕ → E}
    (hT : 4 ≤ T) (hα : 0 < α) (hβ1 : 1 / 2 ≤ β) (hβ2 : β < 1)
    (hlow_fμ : ∀ y, f_star ≤ fμ y) (hbias_val : ∀ y, |fμ y - f y| ≤ L * μ ^ 2 / 2)
    (hbias_grad : ∀ y, ‖gradient f y - gradient fμ y‖ ≤ L * μ)
    (hΔ₀ : f (x 0) - f_star ≤ Δbar₀) (hμΔ : L * μ ^ 2 / 2 ≤ Δbar₀)
    (hinit : momLyapunov α β fμ x u 1 - f_star ≤ 2 * Δbar₀)
    (hloc : (T - 1 : ℝ) * α * (U ^ 2 + 4 * B ^ 2) ≤ Δbar₀)
    (hdesc : ∀ t ∈ Finset.Icc 1 (T - 2), (∀ s ≤ t, f (x s) - f_star ≤ 4 * Δbar₀) →
      fμ (x (t + 1)) ≤ fμ (x t) - α / 2 * ‖gradient fμ (x t)‖ ^ 2 - α / 4 * ‖m t‖ ^ 2 +
        α * ‖u t‖ ^ 2 + α * U ^ 2)
    (hlyap : ∀ t ∈ Finset.Icc 1 (T - 2), (∀ s ≤ t + 1, f (x s) - f_star ≤ 4 * Δbar₀) →
      momLyapunov α β fμ x u (t + 1) ≤ momLyapunov α β fμ x u t -
        α / 2 * ‖gradient fμ (x t)‖ ^ 2 - α / 8 * ‖m t‖ ^ 2 + α * (U ^ 2 + 4 * B ^ 2)) :
    (∀ t ∈ Finset.Icc 1 (T - 1), f (x t) - f_star ≤ 4 * Δbar₀) ∧
      (1 / (T - 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 (T - 2), ‖gradient f (x t)‖ ^ 2 ≤
        8 * Δbar₀ / (α * (T - 2 : ℝ)) + 4 * U ^ 2 + 16 * B ^ 2 + 2 * L ^ 2 * μ ^ 2 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ2
  obtain ⟨hloc_all, _⟩ := momentum_localized_subopt_le hT hα.le hβ1 hβ2 hbias_val hΔ₀ hμΔ
    hinit hloc hdesc hlyap
  have hstep_sum : α / 2 * ∑ t ∈ Finset.Icc 1 (T - 2), ‖gradient fμ (x t)‖ ^ 2 ≤
      ∑ t ∈ Finset.Icc 1 (T - 2),
        (momLyapunov α β fμ x u t - momLyapunov α β fμ x u (t + 1) +
          α * (U ^ 2 + 4 * B ^ 2)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht_le := (Finset.mem_Icc.mp ht).2
    have hlyap_t := hlyap t ht fun s hs ↦
      hloc_all s (Finset.mem_Icc.mpr ⟨Nat.zero_le s, by omega⟩)
    have hm_nn : 0 ≤ α / 8 * ‖m t‖ ^ 2 := by positivity
    linarith
  have htele : ∀ n : ℕ, ∑ t ∈ Finset.Icc 1 n,
      (momLyapunov α β fμ x u t - momLyapunov α β fμ x u (t + 1)) =
      momLyapunov α β fμ x u 1 - momLyapunov α β fμ x u (n + 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]; ring
  have hT2_pos : 0 < (T : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hcard : (Finset.Icc 1 (T - 2)).card = T - 2 := by simp
  have hcast_T2 : ((T - 2 : ℕ) : ℝ) = (T : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hΦ_low : f_star ≤ momLyapunov α β fμ x u (T - 1) := by
    rw [momLyapunov_def]; have hnn : 0 ≤ 2 * α / (1 - β) * ‖u (T - 1)‖ ^ 2 := by positivity
    linarith [hlow_fμ (x (T - 1))]
  have hsum_bound : α / 2 * ∑ t ∈ Finset.Icc 1 (T - 2), ‖gradient fμ (x t)‖ ^ 2 ≤
      2 * Δbar₀ + ((T : ℝ) - 2) * (α * (U ^ 2 + 4 * B ^ 2)) := by
    rw [Finset.sum_add_distrib, htele, show (T - 2 : ℕ) + 1 = T - 1 by omega, Finset.sum_const,
      hcard, nsmul_eq_mul, hcast_T2] at hstep_sum
    linarith
  have havg_fμ : (1 / ((T : ℝ) - 2)) * ∑ t ∈ Finset.Icc 1 (T - 2), ‖gradient fμ (x t)‖ ^ 2 ≤
      4 * Δbar₀ / (α * ((T : ℝ) - 2)) + 2 * U ^ 2 + 8 * B ^ 2 := by
    rw [← mul_le_mul_iff_right₀ (by positivity : 0 < α / 2 * ((T : ℝ) - 2)),
      show (α / 2 * ((T : ℝ) - 2)) *
        (1 / ((T : ℝ) - 2) * ∑ t ∈ Finset.Icc 1 (T - 2), ‖gradient fμ (x t)‖ ^ 2) =
        α / 2 * ∑ t ∈ Finset.Icc 1 (T - 2), ‖gradient fμ (x t)‖ ^ 2 by field_simp [hT2_pos.ne'],
      show (α / 2 * ((T : ℝ) - 2)) *
        (4 * Δbar₀ / (α * ((T : ℝ) - 2)) + 2 * U ^ 2 + 8 * B ^ 2) =
        2 * Δbar₀ + ((T : ℝ) - 2) * (α * (U ^ 2 + 4 * B ^ 2)) by
        field_simp [hα.ne', hT2_pos.ne']; ring]
    exact hsum_bound
  have hgrad_pt : ∀ y,
      ‖gradient f y‖ ^ 2 ≤ 2 * ‖gradient fμ y‖ ^ 2 + 2 * L ^ 2 * μ ^ 2 := fun y ↦ by
    have htri : ‖gradient f y‖ ≤ ‖gradient fμ y‖ + L * μ := by
      have h := norm_add_le (gradient f y - gradient fμ y) (gradient fμ y)
      rw [sub_add_cancel] at h; linarith [hbias_grad y]
    linarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖gradient fμ y‖ - L * μ)]
  have hsum_f : ∑ t ∈ Finset.Icc 1 (T - 2), ‖gradient f (x t)‖ ^ 2 ≤
      2 * ∑ t ∈ Finset.Icc 1 (T - 2), ‖gradient fμ (x t)‖ ^ 2 +
        ((T : ℝ) - 2) * (2 * L ^ 2 * μ ^ 2) := by
    refine (Finset.sum_le_sum fun t _ ↦ hgrad_pt (x t)).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard, nsmul_eq_mul, hcast_T2]
  have havg_f := mul_le_mul_of_nonneg_left hsum_f (by positivity : 0 ≤ 1 / ((T : ℝ) - 2))
  rw [show 1 / ((T : ℝ) - 2) * (2 * ∑ t ∈ Finset.Icc 1 (T - 2), ‖gradient fμ (x t)‖ ^ 2 +
      ((T : ℝ) - 2) * (2 * L ^ 2 * μ ^ 2)) =
    2 * (1 / ((T : ℝ) - 2) * ∑ t ∈ Finset.Icc 1 (T - 2), ‖gradient fμ (x t)‖ ^ 2) +
      2 * L ^ 2 * μ ^ 2 by field_simp [hT2_pos.ne']] at havg_f
  have hmul2 : 2 * (4 * Δbar₀ / (α * ((T : ℝ) - 2)) + 2 * U ^ 2 + 8 * B ^ 2) +
      2 * L ^ 2 * μ ^ 2 =
      8 * Δbar₀ / (α * ((T : ℝ) - 2)) + 4 * U ^ 2 + 16 * B ^ 2 + 2 * L ^ 2 * μ ^ 2 := by ring
  exact ⟨fun t ht ↦ hloc_all t (Finset.mem_Icc.mpr ⟨Nat.zero_le t, (Finset.mem_Icc.mp ht).2⟩),
    by linarith⟩

end InitAndLocalization

/-! ### 4. Complexity Parameters and Logarithmic-Inversion Bounds -/

section ComplexityAndLogInversion

private lemma xt_lower_bound {L ε Δbar₀ β : ℝ} (hε0 : 0 < ε) (hβ1 : 1 / 2 ≤ β) (hβ2 : β < 1)
    (hεΔ : ε ^ 2 ≤ 32 * L * Δbar₀) :
    32 * Real.sqrt 3 ≤ 512 * Real.sqrt 3 * L * Δbar₀ / ((1 - β) * ε ^ 2) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ2
  have h1 : 1 / 32 ≤ L * Δbar₀ / ε ^ 2 := (le_div_iff₀ (sq_pos_of_pos hε0)).mpr (by linarith)
  have h2 : 2 ≤ 1 / (1 - β) := (le_div_iff₀ h1β).mpr (by linarith)
  rw [show 512 * Real.sqrt 3 * L * Δbar₀ / ((1 - β) * ε ^ 2) =
      512 * Real.sqrt 3 * (L * Δbar₀ / ε ^ 2) * (1 / (1 - β)) by field_simp [h1β.ne', hε0.ne'],
    show (32 * Real.sqrt 3 : ℝ) = 512 * Real.sqrt 3 * (1 / 32) * 2 by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by norm_num) (by positivity)

private lemma momentum_init_cond_of_c0_c1 {L ε Δ₀ μ Δbar₀ β α G B : ℝ} (hL : 0 < L)
    (hΔ₀ : 0 ≤ Δ₀) (hμ0 : 0 ≤ μ) (hΔbar₀ : Δbar₀ = Δ₀ + L * μ ^ 2 / 2)
    (hεΔ : ε ^ 2 ≤ 32 * L * Δbar₀) (hβ0 : 0 < β) (hβ2 : β < 1)
    (hα : α = (1 - β) / (16 * Real.sqrt 3 * L)) (hG0 : 0 ≤ G) (hG : G ≤ (1 / 32) * ε)
    (hB0 : 0 ≤ B) (hB : B ≤ (1 / 32) * ε) :
    5 * α / 4 * G ^ 2 + 2 * α / (1 - β) *
      (β * ((1 + L * α) * G + L * α * (Real.sqrt (2 * L * Δ₀) + L * μ)) +
        (1 - β) * B) ^ 2 ≤ Δbar₀ := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ2
  have hsqrt3_gt1 : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := zero_lt_one.trans hsqrt3_gt1
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hα_16 : α ≤ 1 / (16 * L) := by
    rw [hα]; exact div_le_div₀ (by norm_num) (by linarith) (by positivity) (by nlinarith)
  have hLα_le : L * α ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_left hα_16 hL.le).trans_eq (by field_simp [hL.ne'])
  have h2α_le : 2 * α / (1 - β) ≤ 1 / (8 * L) := by
    rw [hα, show 2 * ((1 - β) / (16 * Real.sqrt 3 * L)) / (1 - β) = 1 / (8 * Real.sqrt 3 * L) by
      field_simp [h1β.ne', hsqrt3_pos.ne', hL.ne']; ring]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  have hG_sq : G ^ 2 ≤ L * Δbar₀ / 32 := by
    linarith [pow_le_pow_left₀ hG0 (by linarith : G ≤ ε / 32) 2]
  have hB_sq : B ^ 2 ≤ L * Δbar₀ / 32 := by
    linarith [pow_le_pow_left₀ hB0 (by linarith : B ≤ ε / 32) 2]
  have hH_sq : (Real.sqrt (2 * L * Δ₀) + L * μ) ^ 2 ≤ 4 * L * Δbar₀ := by
    have h1 : (Real.sqrt (2 * L * Δ₀) + L * μ) ^ 2 ≤
        2 * Real.sqrt (2 * L * Δ₀) ^ 2 + 2 * (L * μ) ^ 2 := by
      linarith [sq_nonneg (Real.sqrt (2 * L * Δ₀) - L * μ)]
    rw [Real.sq_sqrt (by positivity)] at h1; rw [hΔbar₀]; linarith
  have hterm1 : 5 * α / 4 * G ^ 2 ≤ 5 / 2048 * Δbar₀ :=
    (mul_le_mul (by linarith : 5 * α / 4 ≤ 5 * (1 / (16 * L)) / 4) hG_sq (sq_nonneg G)
      (by positivity)).trans_eq (by field_simp [hL.ne']; ring)
  let Hμ : ℝ := Real.sqrt (2 * L * Δ₀) + L * μ
  have hHμ_nn : 0 ≤ Hμ := by dsimp [Hμ]; positivity
  have hinner_le : β * ((1 + L * α) * G + L * α * Hμ) + (1 - β) * B ≤
      (17 / 16) * G + (1 / 16) * Hμ + B := by
    have h1 : β * ((1 + L * α) * G) ≤ (17 / 16) * G :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hG0) hβ0.le).trans
        (mul_le_of_le_one_left (by positivity) hβ2.le)
    have h2 : β * (L * α * Hμ) ≤ (1 / 16) * Hμ :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLα_le hHμ_nn) hβ0.le).trans
        (mul_le_of_le_one_left (by positivity) hβ2.le)
    have h3 : (1 - β) * B ≤ B := mul_le_of_le_one_left hB0 (by linarith)
    linarith [show β * ((1 + L * α) * G + L * α * Hμ) =
      β * ((1 + L * α) * G) + β * (L * α * Hμ) by ring]
  have hinner_sq : (β * ((1 + L * α) * G + L * α * Hμ) + (1 - β) * B) ^ 2 ≤
      3 * ((17 / 16 * G) ^ 2 + (1 / 16 * Hμ) ^ 2 + B ^ 2) := by
    have hsq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c ↦ by
      linarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    exact (pow_le_pow_left₀ (by positivity) hinner_le 2).trans (hsq3 _ _ _)
  have hLΔ : 3 * ((17 / 16 * G) ^ 2 + (1 / 16 * Hμ) ^ 2 + B ^ 2) ≤
      3 * (673 / 8192) * (L * Δbar₀) := by
    have hG_c : (17 / 16 * G) ^ 2 ≤ (289 / 8192) * (L * Δbar₀) := by rw [mul_pow]; linarith
    have hH_c : (1 / 16 * Hμ) ^ 2 ≤ (1 / 64) * (L * Δbar₀) := by rw [mul_pow]; linarith
    linarith
  have hterm2 : 2 * α / (1 - β) * (β * ((1 + L * α) * G + L * α * Hμ) + (1 - β) * B) ^ 2 ≤
      2019 / 65536 * Δbar₀ :=
    (mul_le_mul h2α_le (hinner_sq.trans hLΔ) (sq_nonneg _) (by positivity)).trans_eq
      (by field_simp [hL.ne']; ring)
  have hΔbar_nn : 0 ≤ Δbar₀ := by rw [hΔbar₀]; positivity
  linarith

/-- Explicit sufficient constants `c₀ = c₁ = 1 / 32` for `cor:momentum-complexity` and
`thm:momentum-main` (`main.tex` L691–770, L3951–4134). -/
theorem momentum_params_sufficient_of_c0_c1 {d : ℕ} (hd : 1 ≤ d)
    {L ε Δ₀ μ Δbar₀ β α G U B : ℝ} {T : ℕ} (hL : 0 < L) (hε0 : 0 < ε)
    (hΔ₀ : 0 ≤ Δ₀) (hμ0 : 0 < μ) (hμ : μ ≤ ε / (4 * L * d))
    (hΔbar₀ : Δbar₀ = Δ₀ + L * μ ^ 2 / 2) (hεΔ : ε ^ 2 ≤ 32 * L * Δbar₀)
    (hβ1 : 1 / 2 ≤ β) (hβ2 : β < 1) (hα : α = (1 - β) / (16 * Real.sqrt 3 * L))
    (hT : T = Nat.ceil (512 * Real.sqrt 3 * L * Δbar₀ / ((1 - β) * ε ^ 2)) + 2)
    (hG0 : 0 ≤ G) (hG : G ≤ (1 / 32) * ε) (hU0 : 0 ≤ U) (hU : U ≤ (1 / 32) * ε)
    (hB0 : 0 ≤ B) (hB : B ≤ (1 / 32) * ε) :
    (4 ≤ T ∧ α ≤ 1 / (4 * L) ∧ α ≤ (1 - β) / (4 * Real.sqrt 3 * β * L)) ∧
      (5 * α / 4 * G ^ 2 +
        2 * α / (1 - β) *
          (β * ((1 + L * α) * G + L * α * (Real.sqrt (2 * L * Δ₀) + L * μ)) +
            (1 - β) * B) ^ 2 ≤ Δbar₀) ∧
      ((T - 1 : ℝ) * α * (U ^ 2 + 4 * B ^ 2) ≤ Δbar₀) ∧
      (8 * Δbar₀ / (α * (T - 2 : ℝ)) + 4 * U ^ 2 + 16 * B ^ 2 + 2 * L ^ 2 * μ ^ 2 ≤ ε ^ 2) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ2
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) hβ1
  have hsqrt3_gt1 : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := zero_lt_one.trans hsqrt3_gt1
  have hΔbar_pos : 0 < Δbar₀ := by nlinarith [sq_pos_of_pos hε0]
  have hα_pos : 0 < α := by rw [hα]; positivity
  let X_T : ℝ := 512 * Real.sqrt 3 * L * Δbar₀ / ((1 - β) * ε ^ 2)
  have hXT_ge : 32 * Real.sqrt 3 ≤ X_T := xt_lower_bound hε0 hβ1 hβ2 hεΔ
  have hceil_ge2 : 2 ≤ Nat.ceil X_T := by
    by_contra hlt
    have hle1 : (Nat.ceil X_T : ℝ) ≤ 1 := by exact_mod_cast (by omega : Nat.ceil X_T ≤ 1)
    linarith [Nat.le_ceil X_T]
  have hT_ge4 : 4 ≤ T := by rw [hT]; exact Nat.add_le_add_right hceil_ge2 2
  have hα_14 : α ≤ 1 / (4 * L) := by
    rw [hα]; exact div_le_div₀ (by norm_num) (by linarith) (by positivity) (by nlinarith)
  have hα_β : α ≤ (1 - β) / (4 * Real.sqrt 3 * β * L) := by
    rw [hα]
    exact div_le_div_of_nonneg_left h1β.le (by positivity) (by nlinarith [mul_pos hsqrt3_pos hL])
  have hinit_cond :=
    momentum_init_cond_of_c0_c1 hL hΔ₀ hμ0.le hΔbar₀ hεΔ hβ0 hβ2 hα hG0 hG hB0 hB
  have hT_cast : (T : ℝ) = (Nat.ceil X_T : ℝ) + 2 := by rw [hT]; push_cast; ring
  have hT1_le : (T - 1 : ℝ) ≤ 2 * X_T := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ X_T)]
  have hT1α : (T - 1 : ℝ) * α ≤ 64 * Δbar₀ / ε ^ 2 := by
    have heq : 2 * X_T * α = 64 * Δbar₀ / ε ^ 2 := by
      dsimp [X_T]; rw [hα]; field_simp [h1β.ne', hsqrt3_pos.ne', hL.ne', hε0.ne']; ring
    linarith [mul_le_mul_of_nonneg_right hT1_le hα_pos.le]
  have hU_sq : U ^ 2 ≤ 1 / 1024 * ε ^ 2 :=
    (pow_le_pow_left₀ hU0 (by linarith : U ≤ ε / 32) 2).trans_eq (by ring)
  have hB_sq : B ^ 2 ≤ 1 / 1024 * ε ^ 2 :=
    (pow_le_pow_left₀ hB0 (by linarith : B ≤ ε / 32) 2).trans_eq (by ring)
  have hloc_cond : (T - 1 : ℝ) * α * (U ^ 2 + 4 * B ^ 2) ≤ Δbar₀ :=
    calc (T - 1 : ℝ) * α * (U ^ 2 + 4 * B ^ 2)
        ≤ (64 * Δbar₀ / ε ^ 2) * (5 / 1024 * ε ^ 2) :=
          mul_le_mul hT1α (by linarith) (by positivity) (by positivity)
      _ = 5 / 16 * Δbar₀ := by field_simp [hε0.ne']; ring
      _ ≤ Δbar₀ := by linarith
  have hT2α : 32 * Δbar₀ / ε ^ 2 ≤ α * (T - 2 : ℝ) := by
    have heq : α * X_T = 32 * Δbar₀ / ε ^ 2 := by
      dsimp [X_T]; rw [hα]; field_simp [h1β.ne', hsqrt3_pos.ne', hL.ne', hε0.ne']; ring
    linarith [mul_le_mul_of_nonneg_left (by linarith [Nat.le_ceil X_T] : X_T ≤ (T - 2 : ℝ))
      hα_pos.le]
  have havg1 : 8 * Δbar₀ / (α * (T - 2 : ℝ)) ≤ 1 / 4 * ε ^ 2 := by
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 8 * Δbar₀)
      (by positivity : 0 < 32 * Δbar₀ / ε ^ 2) hT2α
    have heq : 8 * Δbar₀ / (32 * Δbar₀ / ε ^ 2) = 1 / 4 * ε ^ 2 := by
      field_simp [hΔbar_pos.ne', hε0.ne']; ring
    linarith
  have havg3 : 2 * L ^ 2 * μ ^ 2 ≤ 1 / 8 * ε ^ 2 := by
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hLμ : L * μ ≤ ε / 4 := by
      have h1 := (mul_le_mul_of_nonneg_left hμ hL.le).trans_eq
        (show L * (ε / (4 * L * d)) = ε / (4 * d) by
          field_simp [hL.ne', (zero_lt_one.trans_le hd_ge1).ne'])
      exact h1.trans (div_le_div_of_nonneg_left hε0.le zero_lt_four (by linarith))
    have hsq := pow_le_pow_left₀ (by positivity) hLμ 2
    linarith [show 2 * L ^ 2 * μ ^ 2 = 2 * (L * μ) ^ 2 by ring]
  exact ⟨⟨hT_ge4, hα_14, hα_β⟩, hinit_cond, hloc_cond, by linarith [sq_nonneg ε]⟩

/-- Threshold `X = (4 * A * log A) ^ (1 / r)` where `A = max 4 (K ^ 2 * (1 + 1 / r))`. -/
def logInvThreshold (r K : ℝ) : ℝ :=
  (4 * max 4 (K ^ 2 * (1 + 1 / r)) * Real.log (max 4 (K ^ 2 * (1 + 1 / r)))) ^ (1 / r)

/-- Definitional formula for `logInvThreshold`. -/
theorem logInvThreshold_def (r K : ℝ) :
    logInvThreshold r K =
      (4 * max 4 (K ^ 2 * (1 + 1 / r)) * Real.log (max 4 (K ^ 2 * (1 + 1 / r)))) ^ (1 / r) := by
  rfl

private lemma one_lt_log_four : 1 < Real.log 4 := by
  have h23 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
  have h34 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
  have h12 : Real.log (1 / 2 : ℝ) ≤ -(7 / 12) := by
    rw [show (1 / 2 : ℝ) = (2 / 3 : ℝ) * (3 / 4 : ℝ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]; linarith
  have h4 : Real.log (4 : ℝ) = -2 * Real.log (1 / 2 : ℝ) := by
    rw [show (4 : ℝ) = (1 / 2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]; ring
  linarith

/-- Logarithmic inversion bound: for `0 < r`, `K ≥ 1`, and `x ≥ logInvThreshold r K`,
`1 ≤ x` and `x ^ (-(r / 2)) * √(1 + log x) ≤ 1 / K`. -/
theorem log_inversion_rpow_bound {r K x : ℝ} (hr0 : 0 < r) (hK : 1 ≤ K)
    (hx : logInvThreshold r K ≤ x) :
    1 ≤ x ∧ x ^ (-(r / 2)) * Real.sqrt (1 + Real.log x) ≤ 1 / K := by
  rw [logInvThreshold_def] at hx
  let A : ℝ := max 4 (K ^ 2 * (1 + 1 / r))
  let y₀ : ℝ := 4 * A * Real.log A
  have hA4 : 4 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith
  have hlogA_gt1 : 1 < Real.log A := one_lt_log_four.trans_le (Real.log_le_log (by norm_num) hA4)
  have hy0_ge16 : 16 ≤ y₀ := by dsimp [y₀]; nlinarith
  have hy0_pos : 0 < y₀ := by linarith
  have hy0_ge4A : 4 * A ≤ y₀ := by dsimp [y₀]; nlinarith
  have hx_ge1 : 1 ≤ x := (Real.one_le_rpow (by linarith) (by positivity)).trans hx
  have hx_pos : 0 < x := zero_lt_one.trans_le hx_ge1
  let y : ℝ := x ^ r
  have hy_ge_y0 : y₀ ≤ y := by
    have hpow := Real.rpow_le_rpow (by positivity) hx hr0.le
    rwa [← Real.rpow_mul hy0_pos.le, one_div_mul_cancel hr0.ne', Real.rpow_one] at hpow
  have hy_pos : 0 < y := hy0_pos.trans_le hy_ge_y0
  have hlog_y_ge1 : 1 ≤ Real.log y := hlogA_gt1.le.trans (Real.log_le_log hA_pos (by linarith))
  have hlog_y0 : A * Real.log y₀ ≤ y₀ := by
    have h1 : Real.log y₀ = Real.log 4 + Real.log A + Real.log (Real.log A) := by
      dsimp [y₀]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hA_pos.ne']
    have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hA4
    have h3 := Real.log_le_sub_one_of_pos (zero_lt_one.trans hlogA_gt1)
    have h4 : Real.log y₀ ≤ 3 * Real.log A := by linarith
    calc A * Real.log y₀ ≤ A * (3 * Real.log A) := mul_le_mul_of_nonneg_left h4 hA_pos.le
      _ ≤ 4 * A * Real.log A := by nlinarith [hlogA_gt1]
      _ = y₀ := rfl
  have hlog_y : A * Real.log y ≤ y := by
    have hdiv : Real.log y - Real.log y₀ ≤ (y - y₀) / y₀ := by
      rw [← Real.log_div hy_pos.ne' hy0_pos.ne']
      exact (Real.log_le_sub_one_of_pos (div_pos hy_pos hy0_pos)).trans_eq
        (by field_simp [hy0_pos.ne'])
    have hmulA := mul_le_mul_of_nonneg_left
      (hdiv.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hy_ge_y0) hA_pos (by linarith)))
      hA_pos.le
    rw [mul_div_cancel₀ _ hA_pos.ne'] at hmulA; linarith
  have hlogx : Real.log x = (1 / r) * Real.log y := by
    dsimp [y]; rw [Real.log_rpow hx_pos]; field_simp [hr0.ne']
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hK_bound : K ^ 2 * (1 + Real.log x) ≤ x ^ r := by
    have h1logx : 1 + Real.log x ≤ (1 + 1 / r) * Real.log y := by rw [hlogx]; nlinarith
    calc K ^ 2 * (1 + Real.log x)
        ≤ K ^ 2 * ((1 + 1 / r) * Real.log y) := mul_le_mul_of_nonneg_left h1logx (sq_nonneg K)
      _ = (K ^ 2 * (1 + 1 / r)) * Real.log y := by ring
      _ ≤ A * Real.log y := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
      _ ≤ y := hlog_y
  have hsq_bound : x ^ (-r) * (1 + Real.log x) ≤ 1 / K ^ 2 := by
    rw [Real.rpow_neg hx_pos.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hx_pos r),
      mul_one_div, le_div_iff₀ (sq_pos_of_pos hK_pos)]
    linarith
  have hsqrt_bound := Real.sqrt_le_sqrt hsq_bound
  rw [Real.sqrt_mul (Real.rpow_nonneg hx_pos.le _), show 1 / K ^ 2 = (1 / K) ^ 2 by ring,
    Real.sqrt_sq (by positivity)] at hsqrt_bound
  have hsqrt_rpow : Real.sqrt (x ^ (-r)) = x ^ (-(r / 2)) := by
    rw [← Real.sqrt_sq (Real.rpow_nonneg hx_pos.le (-(r / 2)))]
    congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; ring_nf
  rw [hsqrt_rpow] at hsqrt_bound; exact ⟨hx_ge1, hsqrt_bound⟩

/-- Monotone polynomial-logarithmic upper bound on `logInvThreshold r K`. -/
theorem logInvThreshold_le {r K : ℝ} (hr0 : 0 < r) (hK : 1 ≤ K) :
    logInvThreshold r K ≤
      (4 * (4 + K ^ 2 * (1 + 1 / r)) * Real.log (4 + K ^ 2 * (1 + 1 / r))) ^ (1 / r) := by
  let A : ℝ := max 4 (K ^ 2 * (1 + 1 / r))
  let B : ℝ := 4 + K ^ 2 * (1 + 1 / r)
  have hA4 : 4 ≤ A := le_max_left _ _
  have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  have hAB : A ≤ B := max_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_left (by norm_num))
  rw [logInvThreshold_def]
  exact Real.rpow_le_rpow (mul_nonneg (by positivity) hlogA_nn)
    (mul_le_mul (mul_le_mul_of_nonneg_left hAB (by norm_num))
      (Real.log_le_log (by linarith) hAB) hlogA_nn (by positivity))
    (by positivity)

/-- Separates `K ^ (2 / r)` from logarithmic and `r`-dependent factors in `logInvThreshold`. -/
theorem logInvThreshold_rpow_split {r K : ℝ} (hr0 : 0 < r) (hK : 1 ≤ K) :
    logInvThreshold r K ≤
      K ^ (2 / r) * (4 * (5 + 1 / r) * Real.log (K ^ 2 * (5 + 1 / r))) ^ (1 / r) := by
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hinvr : 0 < 1 / r := one_div_pos.mpr hr0
  have hA_le : max 4 (K ^ 2 * (1 + 1 / r)) ≤ K ^ 2 * (5 + 1 / r) :=
    max_le (by nlinarith) (by nlinarith)
  have hA4 : 4 ≤ max 4 (K ^ 2 * (1 + 1 / r)) := le_max_left _ _
  have hlog_nn : 0 ≤ Real.log (max 4 (K ^ 2 * (1 + 1 / r))) := Real.log_nonneg (by linarith)
  have hlog_le := Real.log_le_log (by linarith : (0 : ℝ) < max 4 (K ^ 2 * (1 + 1 / r))) hA_le
  have hbase : 4 * max 4 (K ^ 2 * (1 + 1 / r)) * Real.log (max 4 (K ^ 2 * (1 + 1 / r))) ≤
      K ^ 2 * (4 * (5 + 1 / r) * Real.log (K ^ 2 * (5 + 1 / r))) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hA_le (by norm_num)) hlog_le hlog_nn
      (by positivity)).trans_eq (by ring)
  have hlog_big_nn : 0 ≤ Real.log (K ^ 2 * (5 + 1 / r)) := hlog_nn.trans hlog_le
  rw [logInvThreshold_def]
  refine (Real.rpow_le_rpow (by positivity) hbase (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast K 2,
    ← Real.rpow_mul (by linarith), show ((2 : ℕ) : ℝ) * (1 / r) = 2 / r by norm_num; ring]

/-- Batch-size choice `M = ⌈Λ * logInvThreshold (2*(p-1)/p) K⌉₊` with `K = max 1 (32 * C * R / ε)`
simultaneously ensures `Λ ≤ M`, `1 ≤ M`, and `≤ ε / 32` error bounds. -/
theorem ceil_batch_rpow_bounds {p C R ε Λ : ℝ} (hp1 : 1 < p) (hC : 0 ≤ C)
    (hR : 0 ≤ R) (hε : 0 < ε) (hΛ : 0 < Λ) :
    let K : ℝ := max 1 (32 * C * R / ε)
    let X : ℝ := logInvThreshold (2 * (p - 1) / p) K
    let M : ℕ := Nat.ceil (Λ * X)
    Λ ≤ (M : ℝ) ∧ 1 ≤ M ∧ (M : ℝ) ≤ Λ * X + 1 ∧
      C * R * (Λ / (M : ℝ)) ^ ((p - 1) / p) ≤ (1 / 32) * ε ∧
      C * R * (Λ / (M : ℝ)) ^ ((p - 1) / p) * Real.sqrt (1 + Real.log ((M : ℝ) / Λ)) ≤
        (1 / 32) * ε := by
  intro K X M
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hr0 : 0 < 2 * (p - 1) / p := by positivity
  have hK1 : 1 ≤ K := le_max_left _ _
  have hX_le : X ≤ (M : ℝ) / Λ :=
    (le_div_iff₀ hΛ).mpr (by rw [mul_comm]; exact Nat.le_ceil (Λ * X))
  obtain ⟨hx1, hx_bound⟩ := log_inversion_rpow_bound hr0 hK1 hX_le
  have hM_ge : Λ ≤ (M : ℝ) := (one_le_div hΛ).mp hx1
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := hΛ.trans_le hM_ge
  have hM_ge1 : 1 ≤ M := by
    by_contra hlt; have hM0 : M = 0 := by omega
    simp [hM0] at hM_pos_r
  have hX_nn : 0 ≤ X := by
    have hA4 : 4 ≤ max 4 (K ^ 2 * (1 + 1 / (2 * (p - 1) / p))) := le_max_left _ _
    have hlog_nn := Real.log_nonneg
      (by linarith : 1 ≤ max 4 (K ^ 2 * (1 + 1 / (2 * (p - 1) / p))))
    rw [show X = logInvThreshold (2 * (p - 1) / p) K from rfl, logInvThreshold_def]
    exact Real.rpow_nonneg (by positivity) _
  have hM_ub : (M : ℝ) ≤ Λ * X + 1 := (Nat.ceil_lt_add_one (mul_nonneg hΛ.le hX_nn)).le
  have hpow_eq : (Λ / (M : ℝ)) ^ ((p - 1) / p) = ((M : ℝ) / Λ) ^ (-(2 * (p - 1) / p / 2)) := by
    rw [show -(2 * (p - 1) / p / 2) = -((p - 1) / p) by ring,
      Real.rpow_neg (div_nonneg hM_pos_r.le hΛ.le),
      ← Real.inv_rpow (div_nonneg hM_pos_r.le hΛ.le), inv_div]
  have hmain : C * R * (Λ / (M : ℝ)) ^ ((p - 1) / p) * Real.sqrt (1 + Real.log ((M : ℝ) / Λ)) ≤
      (1 / 32) * ε := by
    rw [hpow_eq, mul_assoc]
    have h1 := mul_le_mul_of_nonneg_left hx_bound (mul_nonneg hC hR)
    have h2 : C * R * (1 / K) ≤ (1 / 32) * ε := by
      have hK_pos : 0 < K := zero_lt_one.trans_le hK1
      have hmul : 32 * C * R ≤ K * ε := (div_le_iff₀ hε).mp (le_max_right _ _)
      rw [← mul_le_mul_iff_left₀ hK_pos]
      calc C * R * (1 / K) * K = C * R := by field_simp [hK_pos.ne']
        _ ≤ (1 / 32) * ε * K := by linarith
    exact h1.trans h2
  have hno_log := (le_mul_of_one_le_right
    (mul_nonneg (mul_nonneg hC hR) (Real.rpow_nonneg (div_nonneg hΛ.le hM_pos_r.le) _))
    (Real.one_le_sqrt.mpr (by linarith [Real.log_nonneg hx1]))).trans hmain
  exact ⟨hM_ge, hM_ge1, hM_ub, hno_log, hmain⟩

/-- Bias bound `Δ̄_0 ≤ Δ_0 + ε^2 / (32 L d^2)` under `μ ≤ ε / (4 L d)`. -/
theorem smoothedGap_le_of_mu_le {d : ℕ} (hd : 1 ≤ d) {L ε Δ₀ μ : ℝ} (hL : 0 < L)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ ε / (4 * L * d)) :
    Δ₀ + L * μ ^ 2 / 2 ≤ Δ₀ + ε ^ 2 / (32 * L * (d : ℝ) ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  have hmul := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ0 hμ 2) hL.le) zero_le_two
  rw [show L * (ε / (4 * L * d)) ^ 2 / 2 = ε ^ 2 / (32 * L * (d : ℝ) ^ 2) by
    field_simp [hL.ne', hd_pos.ne']; ring] at hmul
  linarith

/-- Estimator scale bound `d * S_μ ≤ √d (√(L Δ_0) + σ) + ε / 2` under `μ ≤ ε / (4 L d)`. -/
theorem estScale_le_of_mu_le {d : ℕ} (hd : 1 ≤ d) {L ε Δ₀ σ μ : ℝ} (hL : 0 < L)
    (hΔ₀ : 0 ≤ Δ₀) (hμ0 : 0 ≤ μ) (hμ : μ ≤ ε / (4 * L * d)) :
    estScale d L (Δ₀ + L * μ ^ 2 / 2) σ μ ≤
      Real.sqrt d * (Real.sqrt (L * Δ₀) + σ) + ε / 2 := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans_le hd_ge1
  have hsqrt_le : Real.sqrt d ≤ (d : ℝ) := Real.sqrt_le_iff.mpr ⟨hd_pos.le, by nlinarith⟩
  have hLμ : L * μ ≤ ε / (4 * d) :=
    (mul_le_mul_of_nonneg_left hμ hL.le).trans_eq (by field_simp [hL.ne', hd_pos.ne'])
  have hLΔbar : Real.sqrt (L * (Δ₀ + L * μ ^ 2 / 2)) ≤ Real.sqrt (L * Δ₀) + L * μ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : 0 ≤ 2 * Real.sqrt (L * Δ₀) * (L * μ) := by positivity
    rw [add_sq, Real.sq_sqrt (mul_nonneg hL.le hΔ₀)]; nlinarith
  rw [estScale_eq]
  have hmain := mul_le_mul_of_nonneg_left (add_le_add hLΔbar (le_refl σ)) (Real.sqrt_nonneg d)
  have hbias : (Real.sqrt d + (d : ℝ)) * (L * μ) ≤ ε / 2 :=
    (mul_le_mul (by linarith : Real.sqrt d + (d : ℝ) ≤ 2 * (d : ℝ)) hLμ
      (mul_nonneg hL.le hμ0) (by positivity)).trans_eq (by field_simp [hd_pos.ne']; ring)
  linarith

/-- Explicit query-complexity upper bound on `Q_MOM = 2 M_0 + 2 M (T - 1)` for `M_0 = ⌈λ_0 X_0⌉`,
`M = ⌈(1 - β) λ X⌉`, and `T = ⌈512 √3 L Δ̄_0 / ((1 - β) ε^2)⌉ + 2`. -/
theorem qMom_upper_bound {L ε Δbar₀ β lam0 lam X0 X : ℝ} {M0 M T : ℕ}
    (hε0 : 0 < ε) (hβ1 : 1 / 2 ≤ β) (hβ2 : β < 1) (hεΔ : ε ^ 2 ≤ 32 * L * Δbar₀)
    (hlam : 0 ≤ lam) (hX : 0 ≤ X) (hM0 : (M0 : ℝ) ≤ lam0 * X0 + 1)
    (hM : (M : ℝ) ≤ (1 - β) * lam * X + 1)
    (hT : T = Nat.ceil (512 * Real.sqrt 3 * L * Δbar₀ / ((1 - β) * ε ^ 2)) + 2) :
    (2 * M0 + 2 * M * (T - 1) : ℝ) ≤
      2 * lam0 * X0 + 2 +
        2048 * Real.sqrt 3 * lam * (L * Δbar₀ / ε ^ 2) * X +
        2048 * Real.sqrt 3 * L * Δbar₀ / ((1 - β) * ε ^ 2) ∧
      (1 ≤ (1 - β) * lam * X →
        (2 * M0 + 2 * M * (T - 1) : ℝ) ≤
          2 * lam0 * X0 + 2 + 4096 * Real.sqrt 3 * lam * (L * Δbar₀ / ε ^ 2) * X) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ2
  have hsqrt3_gt1 : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  let X_T : ℝ := 512 * Real.sqrt 3 * L * Δbar₀ / ((1 - β) * ε ^ 2)
  have hXT_ge : 32 * Real.sqrt 3 ≤ X_T := xt_lower_bound hε0 hβ1 hβ2 hεΔ
  have hT1_le : ((T - 1 : ℕ) : ℝ) ≤ 2 * X_T := by
    have hT_cast : ((T - 1 : ℕ) : ℝ) = (Nat.ceil X_T : ℝ) + 1 := by rw [hT]; push_cast; ring
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ X_T)]
  have hT_sub : (T : ℝ) - 1 = ((T - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by rw [hT]; omega), Nat.cast_one]
  have hprod_eq : 2 * ((1 - β) * lam * X) * (2 * X_T) =
      2048 * Real.sqrt 3 * lam * (L * Δbar₀ / ε ^ 2) * X := by
    dsimp [X_T]; field_simp [h1β.ne', hε0.ne']; ring
  have hprod_one : 2 * (2 * X_T) = 2048 * Real.sqrt 3 * L * Δbar₀ / ((1 - β) * ε ^ 2) := by
    dsimp [X_T]; ring
  refine ⟨?_, fun hge1 ↦ ?_⟩
  · have hM_mul := mul_le_mul hM hT1_le (by positivity) (by positivity)
    rw [← hT_sub] at hM_mul
    linarith [show 2 * ((1 - β) * lam * X + 1) * (2 * X_T) =
      2 * ((1 - β) * lam * X) * (2 * X_T) + 2 * (2 * X_T) by ring]
  · have hM_mul := mul_le_mul (by linarith : (M : ℝ) ≤ 2 * ((1 - β) * lam * X)) hT1_le
      (by positivity) (by positivity)
    rw [← hT_sub] at hM_mul
    linarith [show 2 * (2 * ((1 - β) * lam * X)) * (2 * X_T) =
      2 * (2 * ((1 - β) * lam * X) * (2 * X_T)) by ring]

end ComplexityAndLogInversion

end Papers.arxiv_2605_17394
