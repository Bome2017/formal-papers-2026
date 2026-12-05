module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saneatsu Kagawa, Nobuo Yamashita,
   "Extension of the safeguarding stepsize interval in Adaptive Gradient Descent",
   arXiv:2607.12478v1, https://arxiv.org/abs/2607.12478. Copyright © 2026 Saneatsu Kagawa,
   Nobuo Yamashita, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12478.StepsizeInterval

import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Extended Stepsize Upper Bound for AdGD-1 and Global Convergence

Formalization of Section 3.2 (Lemmas 1, 2, 3, and Theorem 3 for Extended AdGD-1) and Section 2
Theorem 1 (global convergence of AdGD-0 and AdGD-1) from Saneatsu Kagawa and Nobuo Yamashita,
*Extension of the safeguarding stepsize interval in Adaptive Gradient Descent*
(`arXiv:2607.12478v1`).

## Main declarations

* **Positivity and step-bound properties of `IsExtAdGD1` (Section 3.2)**:
  `IsExtAdGD1.step_pos`, `IsExtAdGD1.theta_nonneg`, `IsExtAdGD1.theta_pos`,
  `IsExtAdGD1.step_le_sqrt_mul`, `IsExtAdGD1.mul_theta_le` (Eq. (17)),
  `IsExtAdGD1.step_sq_mul_norm_grad_sub_sq_le`.
* **Lemma 1 (`\label{neq1}`, Eqs. (12)–(14))**:
  `IsGDStep.norm_succ_sub_sq_eq_localLip` (Eq. (13)),
  `extAdGD1_norm_succ_sub_sq_le` (Eq. (14)),
  `extAdGD1_lyapunov_step_le` (Lemma 1, Eq. (12)).
* **Lemma 2 (`\label{swadgdbounds}`, Eqs. (15)–(18))**:
  `extAdGD1CoeffB`, `extAdGD1CoeffB_nonneg` (Eq. (16)),
  `extAdGD1RadiusSq`, `extAdGD1Radius` (Eq. (18)),
  `extAdGD1_telescoping_le`, `extAdGD1_mem_closedBall`, `extAdGD1_isBounded` (Lemma 2).
* **Lemma 3 (`\label{positive}`, Eqs. (19)–(21))**:
  `extAdGD1_step_cases` (Eqs. (20)–(21)),
  `extAdGD1_step_ge_min` (Lemma 3, Eq. (19)).
* **Theorem 3 & Section 2 Theorem 1**:
  `extAdGD1_norm_sub_sq_le_refined` (Eq. (22)),
  `extAdGD1_sum_step_div_mul_norm_grad_sq_le`, `extAdGD1_tendsto_norm_gradient_zero`,
  `extAdGD1_isBounded_and_isMinOn_of_mapClusterPt`, `extAdGD1_exists_isMinOn_tendsto` (Theorem 3),
  `adgd0_exists_isMinOn_tendsto` (Theorem 1), `adgd1_exists_isMinOn_tendsto`.
-/

public section

noncomputable section

open Filter Metric Set Topology PaperLib.Optimization.FirstOrder
open scoped Gradient RealInnerProductSpace NNReal

namespace Papers.arxiv_2607_12478

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Basic positivity and upper-bound extraction for `IsExtAdGD1` -/

theorem lowerBound1_pos {δ t_prev θ_prev : ℝ} (hδ : 0 < δ) (ht : 0 < t_prev) (hθ : 0 ≤ θ_prev)
    (L_k : ℝ) : 0 < lowerBound1 δ t_prev θ_prev L_k := by
  rw [lowerBound1_def]; have h1 : 0 < Real.sqrt (1 + θ_prev) * t_prev := by positivity
  split_ifs with hL; · exact h1
  · push Not at hL; exact lt_min h1 (by positivity)

theorem upperBound1_le_sqrt_mul (t_prev θ_prev L_k γ_k dx_norm : ℝ) :
    upperBound1 t_prev θ_prev L_k γ_k dx_norm ≤ Real.sqrt (1 + θ_prev) * t_prev := by
  rw [upperBound1_def]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]

namespace IsExtAdGD1

theorem gdStep {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} (h : IsExtAdGD1 f x t θ γ δ) :
    IsGDStep f x t := (isExtAdGD1_iff.mp h).1

theorem stepRatio {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} (h : IsExtAdGD1 f x t θ γ δ) :
    IsStepRatio t θ := (isExtAdGD1_iff.mp h).2.1

theorem mem_Icc {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} (h : IsExtAdGD1 f x t θ γ δ)
    {k : ℕ} (hk : 1 ≤ k) :
    t k ∈ Icc (lowerBound1 δ (t (k - 1)) (θ (k - 1)) (localLip f x k))
      (upperBound1 (t (k - 1)) (θ (k - 1)) (localLip f x k) (γ k) ‖x k - x (k - 1)‖) :=
  (isExtAdGD1_iff.mp h).2.2 k hk

theorem lowerBound_le {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} (h : IsExtAdGD1 f x t θ γ δ)
    {k : ℕ} (hk : 1 ≤ k) :
    lowerBound1 δ (t (k - 1)) (θ (k - 1)) (localLip f x k) ≤ t k := (h.mem_Icc hk).1

theorem le_upperBound {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} (h : IsExtAdGD1 f x t θ γ δ)
    {k : ℕ} (hk : 1 ≤ k) :
    t k ≤ upperBound1 (t (k - 1)) (θ (k - 1)) (localLip f x k) (γ k) ‖x k - x (k - 1)‖ :=
  (h.mem_Icc hk).2

private theorem step_pos_and_theta_nonneg {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD1 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ) :
    ∀ k : ℕ, 0 < t k ∧ 0 ≤ θ k
  | 0 => ⟨ht0, hθ0⟩
  | k + 1 => by
    obtain ⟨htk, hθk⟩ := h.step_pos_and_theta_nonneg ht0 hθ0 hδ k
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hlow := h.lowerBound_le hk1; simp only [Nat.add_sub_cancel] at hlow
    have htk1 : 0 < t (k + 1) := (lowerBound1_pos hδ htk hθk _).trans_le hlow
    rw [h.stepRatio.apply hk1, Nat.add_sub_cancel]; exact ⟨htk1, div_nonneg htk1.le htk.le⟩

/-- Strict positivity $t_k > 0$ along an `IsExtAdGD1` trajectory ($t_0 > 0, \theta_0 \geq 0$). -/
theorem step_pos {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} (h : IsExtAdGD1 f x t θ γ δ)
    (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ) (k : ℕ) : 0 < t k :=
  (h.step_pos_and_theta_nonneg ht0 hθ0 hδ k).1

/-- Nonnegativity $\theta_k \geq 0$ along an `IsExtAdGD1` trajectory. -/
theorem theta_nonneg {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} (h : IsExtAdGD1 f x t θ γ δ)
    (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ) (k : ℕ) : 0 ≤ θ k :=
  (h.step_pos_and_theta_nonneg ht0 hθ0 hδ k).2

/-- For $k \geq 1$, $\theta_k = t_k / t_{k-1} > 0$ along an `IsExtAdGD1` trajectory. -/
theorem theta_pos {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} (h : IsExtAdGD1 f x t θ γ δ)
    (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) : 0 < θ k := by
  rw [h.stepRatio.apply hk]; exact div_pos (h.step_pos ht0 hθ0 hδ k) (h.step_pos ht0 hθ0 hδ (k - 1))

/-- First upper-bound branch extraction $t_k \leq \sqrt{1 + \theta_{k-1}} t_{k-1}$ (line 337). -/
theorem step_le_sqrt_mul {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD1 f x t θ γ δ) {k : ℕ} (hk : 1 ≤ k) :
    t k ≤ Real.sqrt (1 + θ (k - 1)) * t (k - 1) :=
  (h.le_upperBound hk).trans (upperBound1_le_sqrt_mul _ _ _ _ _)

/-- **Equation (17) (`\label{swadgdstep3}`, line 344):**
$t_k \theta_k \leq (1 + \theta_{k-1}) t_{k-1}$ for all $k \geq 1$. -/
theorem mul_theta_le {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} (h : IsExtAdGD1 f x t θ γ δ)
    (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) :
    t k * θ k ≤ (1 + θ (k - 1)) * t (k - 1) := by
  have htk : 0 < t k := h.step_pos ht0 hθ0 hδ k
  have htk_prev : 0 < t (k - 1) := h.step_pos ht0 hθ0 hδ (k - 1)
  have hθ_prev : 0 ≤ θ (k - 1) := h.theta_nonneg ht0 hθ0 hδ (k - 1)
  have hsq : (t k) ^ 2 ≤ (1 + θ (k - 1)) * (t (k - 1)) ^ 2 := by
    calc (t k) ^ 2 ≤ (Real.sqrt (1 + θ (k - 1)) * t (k - 1)) ^ 2 :=
          pow_le_pow_left₀ htk.le (h.step_le_sqrt_mul hk) 2
      _ = (1 + θ (k - 1)) * (t (k - 1)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by linarith)]
  refine le_of_mul_le_mul_right ?_ htk_prev
  rwa [mul_assoc, h.stepRatio.mul_prev hk htk_prev.ne', ← sq, mul_assoc, ← sq]

/-- Second upper-bound branch extraction in product form (Section 3.2, line 288):
$t_k^2 \|\nabla f(x^k) - \nabla f(x^{k-1})\|^2 \leq \frac{1}{2}\|x^k - x^{k-1}\|^2 +
\frac{\gamma_k}{2}$. -/
theorem step_sq_mul_norm_grad_sub_sq_le {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD1 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ)
    {k : ℕ} (hk : 1 ≤ k) (hγ : 0 ≤ γ k) :
    (t k) ^ 2 * ‖gradient f (x k) - gradient f (x (k - 1))‖ ^ 2 ≤
      (1 / 2) * ‖x k - x (k - 1)‖ ^ 2 + γ k / 2 := by
  rw [← localLip_sq_mul_norm_sub_sq f x k]
  rcases (localLip_nonneg f x k).eq_or_lt with hL0 | hLpos
  · rw [← hL0]; have : (0 : ℝ) ≤ (1 / 2) * ‖x k - x (k - 1)‖ ^ 2 + γ k / 2 := by positivity
    linarith
  · have hdx_ne : ‖x k - x (k - 1)‖ ≠ 0 := fun h0 ↦ hLpos.ne' (by rw [localLip_def, h0, div_zero])
    have hdx_sq_pos : 0 < ‖x k - x (k - 1)‖ ^ 2 := sq_pos_of_ne_zero hdx_ne
    have hub := h.le_upperBound hk; rw [upperBound1_of_pos _ _ hLpos] at hub
    have hmul : t k * localLip f x k ≤
        Real.sqrt ((1 / 2) * (1 + γ k / ‖x k - x (k - 1)‖ ^ 2)) := by
      have h1 := mul_le_mul_of_nonneg_right (hub.trans (min_le_right _ _)) hLpos.le
      rwa [one_div_mul_eq_div, div_mul_cancel₀ _ hLpos.ne'] at h1
    have htk : 0 < t k := h.step_pos ht0 hθ0 hδ k
    have hsq : (t k) ^ 2 * (localLip f x k) ^ 2 ≤
        (1 / 2) * (1 + γ k / ‖x k - x (k - 1)‖ ^ 2) := by
      calc (t k) ^ 2 * (localLip f x k) ^ 2 = (t k * localLip f x k) ^ 2 := (mul_pow _ _ 2).symm
        _ ≤ (Real.sqrt ((1 / 2) * (1 + γ k / ‖x k - x (k - 1)‖ ^ 2))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hmul 2
        _ = (1 / 2) * (1 + γ k / ‖x k - x (k - 1)‖ ^ 2) := Real.sq_sqrt (by positivity)
    have hmul_dx := mul_le_mul_of_nonneg_right hsq hdx_sq_pos.le
    have hrhs : (1 / 2) * (1 + γ k / ‖x k - x (k - 1)‖ ^ 2) * ‖x k - x (k - 1)‖ ^ 2 =
        (1 / 2) * ‖x k - x (k - 1)‖ ^ 2 + γ k / 2 := by
      have hne : ‖x k - x (k - 1)‖ ^ 2 ≠ 0 := hdx_sq_pos.ne'; field_simp
    linarith

end IsExtAdGD1

/-! ### Section 3.2 Lemma 1 (`\label{neq1}`, Eqs. (12)–(14)) -/

/-- **Equation (13) (`\label{swadgdneq1}`, lines 278–280):**
Algebraic expansion of $\|x^{k+1} - x^k\|^2$ along a gradient descent trajectory. -/
theorem IsGDStep.norm_succ_sub_sq_eq_localLip {f : E → ℝ} {x : ℕ → E} {t : ℕ → ℝ}
    (hgd : IsGDStep f x t) (k : ℕ) :
    ‖x (k + 1) - x k‖ ^ 2 = (t k) ^ 2 * (localLip f x k) ^ 2 * ‖x k - x (k - 1)‖ ^ 2 -
      (t k) ^ 2 * ‖gradient f (x (k - 1))‖ ^ 2 +
      2 * (t k) ^ 2 * ⟪gradient f (x k), gradient f (x (k - 1))⟫ := by
  rw [hgd.norm_succ_sub_sq k, mul_assoc, localLip_sq_mul_norm_sub_sq, norm_sub_sq_real]; ring

/-- **Equation (14) (`\label{neq5}`, line 300):**
$\|x^{k+1} - x^k\|^2 \leq \|x^k - x^{k-1}\|^2 - \|x^{k+1} - x^k\|^2 +
2 t_k \theta_k (f(x^{k-1}) - f(x^k)) + \gamma_k$. -/
theorem extAdGD1_norm_succ_sub_sq_le {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} (h : IsExtAdGD1 f x t θ γ δ)
    (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) (hγ : 0 ≤ γ k) :
    ‖x (k + 1) - x k‖ ^ 2 ≤ ‖x k - x (k - 1)‖ ^ 2 - ‖x (k + 1) - x k‖ ^ 2 +
      2 * t k * θ k * (f (x (k - 1)) - f (x k)) + γ k := by
  have h1 := h.gdStep.norm_succ_sub_sq_eq_localLip k
  rw [mul_assoc, localLip_sq_mul_norm_sub_sq] at h1
  have h2 := h.step_sq_mul_norm_grad_sub_sq_le ht0 hθ0 hδ hk hγ
  have htk_prev : 0 < t (k - 1) := h.step_pos ht0 hθ0 hδ (k - 1)
  have h3 := inner_gradient_gdStep_le_norm_sq hconv hdiff h.gdStep hk htk_prev.le
  have h3' := mul_nonneg (sq_nonneg (t k)) (sub_nonneg.mpr h3)
  have h4 : (t k) ^ 2 * ⟪gradient f (x k), gradient f (x (k - 1))⟫ =
      t k * θ k * ⟪gradient f (x k), x (k - 1) - x k⟫ := by
    rw [h.gdStep.prev_sub hk, inner_smul_right,
      show t k * θ k * (t (k - 1) * ⟪gradient f (x k), gradient f (x (k - 1))⟫) =
        t k * (θ k * t (k - 1)) * ⟪gradient f (x k), gradient f (x (k - 1))⟫ by ring,
      h.stepRatio.mul_prev hk htk_prev.ne', sq]
  have h5 := inner_gradient_le_sub_of_convexOn hconv hdiff (x k) (x (k - 1))
  have h5' := mul_le_mul_of_nonneg_left h5
    (mul_nonneg (h.step_pos ht0 hθ0 hδ k).le (h.theta_nonneg ht0 hθ0 hδ k))
  linarith

/-- **Lemma 1 (`\label{neq1}`, Eq. (12) `\label{neq3}`, lines 266–274):**
One-step Lyapunov inequality for Extended AdGD-1. -/
theorem extAdGD1_lyapunov_step_le {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} (h : IsExtAdGD1 f x t θ γ δ)
    (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ) (xStar : E) {k : ℕ} (hk : 1 ≤ k) (hγ : 0 ≤ γ k) :
    ‖x (k + 1) - xStar‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2 +
        2 * t k * (1 + θ k) * (f (x k) - f xStar) ≤
      ‖x k - xStar‖ ^ 2 + ‖x k - x (k - 1)‖ ^ 2 +
        2 * t k * θ k * (f (x (k - 1)) - f xStar) + γ k := by
  have hstd := h.gdStep.norm_sub_sq_le hconv hdiff xStar (h.step_pos ht0 hθ0 hδ k).le
  have hneq5 := extAdGD1_norm_succ_sub_sq_le hconv hdiff h ht0 hθ0 hδ hk hγ
  have hnorm := h.gdStep.norm_succ_sub_sq k; linarith

/-! ### Section 3.2 Lemma 2 (`\label{swadgdbounds}`, Eqs. (15)–(18)) -/

/-- Telescoping function-value coefficients $b_i$ for Extended AdGD-1 (Eq. (16)). -/
def extAdGD1CoeffB (t θ : ℕ → ℝ) (k i : ℕ) : ℝ :=
  if i = k then t i * (1 + θ i) else t i * (1 + θ i) - t (i + 1) * θ (i + 1)

theorem extAdGD1CoeffB_def (t θ : ℕ → ℝ) (k i : ℕ) :
    extAdGD1CoeffB t θ k i =
      if i = k then t i * (1 + θ i) else t i * (1 + θ i) - t (i + 1) * θ (i + 1) := by rfl

@[simp]
theorem extAdGD1CoeffB_self (t θ : ℕ → ℝ) (k : ℕ) :
    extAdGD1CoeffB t θ k k = t k * (1 + θ k) := by simp [extAdGD1CoeffB]

theorem extAdGD1CoeffB_of_ne (t θ : ℕ → ℝ) {k i : ℕ} (h : i ≠ k) :
    extAdGD1CoeffB t θ k i = t i * (1 + θ i) - t (i + 1) * θ (i + 1) := by simp [extAdGD1CoeffB, h]

/-- Nonnegativity $b_i \geq 0$ of the telescoping coefficients (lines 365–370). -/
theorem extAdGD1CoeffB_nonneg {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD1 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ) (k i : ℕ) :
    0 ≤ extAdGD1CoeffB t θ k i := by
  dsimp [extAdGD1CoeffB]; split_ifs with hik
  · have := h.step_pos ht0 hθ0 hδ i; have := h.theta_nonneg ht0 hθ0 hδ i; positivity
  · have hstep := h.mul_theta_le ht0 hθ0 hδ (k := i + 1) (Nat.succ_le_succ (Nat.zero_le i))
    simp only [Nat.add_sub_cancel] at hstep; linarith

/-- Squared radius bound $R^2$ (Eq. (18)). -/
def extAdGD1RadiusSq (f : E → ℝ) (x₀ xStar : E) (t₀ θ₀ S : ℝ) : ℝ :=
  ‖x₀ - xStar‖ ^ 2 + 2 * t₀ * θ₀ * (f x₀ - f xStar) + 2 * t₀ ^ 2 * ‖gradient f x₀‖ ^ 2 + S

theorem extAdGD1RadiusSq_def (f : E → ℝ) (x₀ xStar : E) (t₀ θ₀ S : ℝ) :
    extAdGD1RadiusSq f x₀ xStar t₀ θ₀ S = ‖x₀ - xStar‖ ^ 2 + 2 * t₀ * θ₀ * (f x₀ - f xStar) +
      2 * t₀ ^ 2 * ‖gradient f x₀‖ ^ 2 + S := by rfl

/-- Bounding ball radius $R = \sqrt{R^2}$ for Extended AdGD-1 (Lemma 2). -/
def extAdGD1Radius (f : E → ℝ) (x₀ xStar : E) (t₀ θ₀ S : ℝ) : ℝ :=
  Real.sqrt (extAdGD1RadiusSq f x₀ xStar t₀ θ₀ S)

theorem extAdGD1Radius_def (f : E → ℝ) (x₀ xStar : E) (t₀ θ₀ S : ℝ) :
    extAdGD1Radius f x₀ xStar t₀ θ₀ S = Real.sqrt (extAdGD1RadiusSq f x₀ xStar t₀ θ₀ S) := by rfl

@[simp]
theorem extAdGD1Radius_nonneg (f : E → ℝ) (x₀ xStar : E) (t₀ θ₀ S : ℝ) :
    0 ≤ extAdGD1Radius f x₀ xStar t₀ θ₀ S := Real.sqrt_nonneg _

theorem extAdGD1RadiusSq_nonneg {f : E → ℝ} {x₀ xStar : E} {t₀ θ₀ S : ℝ}
    (hf : f xStar ≤ f x₀) (ht0 : 0 ≤ t₀) (hθ0 : 0 ≤ θ₀) (hS : 0 ≤ S) :
    0 ≤ extAdGD1RadiusSq f x₀ xStar t₀ θ₀ S := by
  dsimp [extAdGD1RadiusSq]; have : 0 ≤ f x₀ - f xStar := sub_nonneg.mpr hf; positivity

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem extAdGD1_telescoping_aux (f : E → ℝ) (x : ℕ → E) (t θ c : ℕ → ℝ) (xStar : E)
    {k : ℕ} (hk : 1 ≤ k)
    (hstep : ∀ i ∈ Finset.Icc 1 k,
      ‖x (i + 1) - xStar‖ ^ 2 + ‖x (i + 1) - x i‖ ^ 2 +
          2 * t i * (1 + θ i) * (f (x i) - f xStar) ≤
        ‖x i - xStar‖ ^ 2 + ‖x i - x (i - 1)‖ ^ 2 +
          2 * t i * θ i * (f (x (i - 1)) - f xStar) + c i) :
    ‖x (k + 1) - xStar‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2 +
        2 * ∑ i ∈ Finset.Icc 1 k, extAdGD1CoeffB t θ k i * (f (x i) - f xStar) ≤
      ‖x 1 - xStar‖ ^ 2 + ‖x 1 - x 0‖ ^ 2 +
        2 * t 1 * θ 1 * (f (x 0) - f xStar) + ∑ i ∈ Finset.Icc 1 k, c i := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 := hstep 1 (by simp)
    simp only [Finset.Icc_self, Finset.sum_singleton, extAdGD1CoeffB_self]; linarith
  | succ k hk ih =>
    have ih' := ih (fun i hi ↦ hstep i (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans (Nat.le_succ k)⟩))
    have htop := hstep (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    simp only [Nat.add_sub_cancel] at htop
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), extAdGD1CoeffB_self]
    have hsum_eq :
        ∑ i ∈ Finset.Icc 1 k, extAdGD1CoeffB t θ (k + 1) i * (f (x i) - f xStar) =
          (∑ i ∈ Finset.Icc 1 k, extAdGD1CoeffB t θ k i * (f (x i) - f xStar)) -
            t (k + 1) * θ (k + 1) * (f (x k) - f xStar) := by
      rw [← Finset.sum_Ico_add_eq_sum_Icc hk, ← Finset.sum_Ico_add_eq_sum_Icc hk]
      have hIco : ∑ i ∈ Finset.Ico 1 k, extAdGD1CoeffB t θ (k + 1) i * (f (x i) - f xStar) =
          ∑ i ∈ Finset.Ico 1 k, extAdGD1CoeffB t θ k i * (f (x i) - f xStar) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hik : i < k := (Finset.mem_Ico.mp hi).2
          rw [extAdGD1CoeffB_of_ne t θ (by omega), extAdGD1CoeffB_of_ne t θ hik.ne]
      rw [hIco, extAdGD1CoeffB_self, extAdGD1CoeffB_of_ne t θ (Nat.ne_of_lt (Nat.lt_succ_self k))]
      ring
    rw [hsum_eq]; linarith

/-- Initial-step Lyapunov bound (lines 349–352). -/
theorem extAdGD1_init_lyapunov_le {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} (h : IsExtAdGD1 f x t θ γ δ)
    (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ) {xStar : E} (hf0 : f xStar ≤ f (x 0)) :
    ‖x 1 - xStar‖ ^ 2 + ‖x 1 - x 0‖ ^ 2 + 2 * t 1 * θ 1 * (f (x 0) - f xStar) ≤
      ‖x 0 - xStar‖ ^ 2 + 2 * t 0 * θ 0 * (f (x 0) - f xStar) +
        2 * (t 0) ^ 2 * ‖gradient f (x 0)‖ ^ 2 := by
  have hstd := h.gdStep.norm_sub_sq_le hconv hdiff xStar ht0.le (k := 0)
  have hnorm := h.gdStep.norm_succ_sub_sq 0
  have htheta := h.mul_theta_le ht0 hθ0 hδ (k := 1) le_rfl; simp only [Nat.sub_self] at htheta
  have hmul := mul_le_mul_of_nonneg_right
    (by linarith : 2 * (t 1 * θ 1 - t 0) ≤ 2 * (t 0 * θ 0)) (sub_nonneg.mpr hf0)
  linarith

/-- **Equations (15) and (18) (`\label{swadgdneq2}`, lines 325–362):**
Telescoping sum inequality for Extended AdGD-1 bounded by $R^2$. -/
theorem extAdGD1_telescoping_le {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} (h : IsExtAdGD1 f x t θ γ δ)
    (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ) {xStar : E} (hmin : IsMinOn f univ xStar)
    {S : ℝ} {k : ℕ} (hk : 1 ≤ k) (hγ_nonneg : ∀ i ∈ Finset.Icc 1 k, 0 ≤ γ i)
    (hγ_sum : ∑ i ∈ Finset.Icc 1 k, γ i ≤ S) :
    ‖x (k + 1) - xStar‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2 +
        2 * ∑ i ∈ Finset.Icc 1 k, extAdGD1CoeffB t θ k i * (f (x i) - f xStar) ≤
      extAdGD1RadiusSq f (x 0) xStar (t 0) (θ 0) S := by
  have htele := extAdGD1_telescoping_aux f x t θ γ xStar hk fun i hi ↦
    extAdGD1_lyapunov_step_le hconv hdiff h ht0 hθ0 hδ xStar
      (Finset.mem_Icc.mp hi).1 (hγ_nonneg i hi)
  have hinit := extAdGD1_init_lyapunov_le hconv hdiff h ht0 hθ0 hδ (hmin (mem_univ (x 0)))
  dsimp [extAdGD1RadiusSq]; linarith

/-- Squared distance bound $\|x^k - x^*\|^2 \leq R^2$ for every iterate $k \in \mathbb{N}$. -/
theorem extAdGD1_norm_sub_sq_le_radiusSq {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} (h : IsExtAdGD1 f x t θ γ δ)
    (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ) {xStar : E} (hmin : IsMinOn f univ xStar)
    {S : ℝ} (hS : 0 ≤ S) (hγ_nonneg : ∀ k, 0 ≤ γ k)
    (hγ_sum : ∀ k, ∑ i ∈ Finset.Icc 1 k, γ i ≤ S) (k : ℕ) :
    ‖x k - xStar‖ ^ 2 ≤ extAdGD1RadiusSq f (x 0) xStar (t 0) (θ 0) S := by
  have hf0 : 0 ≤ f (x 0) - f xStar := sub_nonneg.mpr (hmin (mem_univ (x 0)))
  rcases k with _ | _ | k
  · dsimp [extAdGD1RadiusSq]
    have : 0 ≤ 2 * t 0 * θ 0 * (f (x 0) - f xStar) +
        2 * (t 0) ^ 2 * ‖gradient f (x 0)‖ ^ 2 + S := by positivity
    linarith
  · have hinit := extAdGD1_init_lyapunov_le hconv hdiff h ht0 hθ0 hδ (hmin (mem_univ (x 0)))
    have := h.step_pos ht0 hθ0 hδ 1; have := h.theta_nonneg ht0 hθ0 hδ 1
    have : 0 ≤ ‖x 1 - x 0‖ ^ 2 + 2 * t 1 * θ 1 * (f (x 0) - f xStar) := by positivity
    dsimp [extAdGD1RadiusSq]; linarith
  · have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have htele := extAdGD1_telescoping_le hconv hdiff h ht0 hθ0 hδ hmin hk1
      (fun i _ ↦ hγ_nonneg i) (hγ_sum (k + 1))
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 (k + 1),
        extAdGD1CoeffB t θ (k + 1) i * (f (x i) - f xStar) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (extAdGD1CoeffB_nonneg h ht0 hθ0 hδ (k + 1) i)
        (sub_nonneg.mpr (hmin (mem_univ (x i))))
    have : 0 ≤ ‖x (k + 2) - x (k + 1)‖ ^ 2 := sq_nonneg _; linarith

/-- **Lemma 2 (`\label{swadgdbounds}`, closed-ball containment, lines 319–377):**
Every iterate $x^k$ of Extended AdGD-1 lies in $\overline{B}(x^*, R)$. -/
theorem extAdGD1_mem_closedBall {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} (h : IsExtAdGD1 f x t θ γ δ)
    (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ) {xStar : E} (hmin : IsMinOn f univ xStar)
    {S : ℝ} (hS : 0 ≤ S) (hγ_nonneg : ∀ k, 0 ≤ γ k)
    (hγ_sum : ∀ k, ∑ i ∈ Finset.Icc 1 k, γ i ≤ S) (k : ℕ) :
    x k ∈ closedBall xStar (extAdGD1Radius f (x 0) xStar (t 0) (θ 0) S) := by
  rw [mem_closedBall, dist_eq_norm, extAdGD1Radius]
  have hsq := extAdGD1_norm_sub_sq_le_radiusSq hconv hdiff h ht0 hθ0 hδ hmin hS hγ_nonneg hγ_sum k
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

/-- **Lemma 2 (`\label{swadgdbounds}`, boundedness of $\{x^k\}`, lines 319–322):**
The iterate sequence $\{x^k\}$ of Extended AdGD-1 is bounded. -/
theorem extAdGD1_isBounded {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} (h : IsExtAdGD1 f x t θ γ δ)
    (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ) {xStar : E} (hmin : IsMinOn f univ xStar)
    {S : ℝ} (hS : 0 ≤ S) (hγ_nonneg : ∀ k, 0 ≤ γ k)
    (hγ_sum : ∀ k, ∑ i ∈ Finset.Icc 1 k, γ i ≤ S) : Bornology.IsBounded (Set.range x) := by
  refine (Metric.isBounded_closedBall (x := xStar)
    (r := extAdGD1Radius f (x 0) xStar (t 0) (θ 0) S)).subset ?_
  rintro _ ⟨k, rfl⟩
  exact extAdGD1_mem_closedBall hconv hdiff h ht0 hθ0 hδ hmin hS hγ_nonneg hγ_sum k

/-! ### Section 3.2 Lemma 3 (`\label{positive}`, Eqs. (19)–(21)) -/

/-- **Case 1 / Case 2 stepsize dichotomy in Lemma 3 (Eqs. (20)–(21), lines 393–412):**
At each iteration $k \geq 1$ with $\delta < 1$ and $\gamma_k \geq 0$, either
$t_k = \sqrt{1 + \theta_{k-1}} t_{k-1}$ or $L_k > 0$ and
$t_k \in [\delta / (\sqrt{2} L_k), u_k^{(1)}]$. -/
theorem extAdGD1_step_cases {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD1 f x t θ γ δ) (hδ : δ < 1) {k : ℕ} (hk : 1 ≤ k) (hγ : 0 ≤ γ k) :
    t k = Real.sqrt (1 + θ (k - 1)) * t (k - 1) ∨
      (0 < localLip f x k ∧
        t k ∈ Icc (δ / (Real.sqrt 2 * localLip f x k))
          (upperBound1 (t (k - 1)) (θ (k - 1)) (localLip f x k) (γ k) ‖x k - x (k - 1)‖)) := by
  have ⟨hlow, hhigh⟩ := h.mem_Icc hk
  rcases le_or_gt (localLip f x k) 0 with hL | hL
  · left; rw [lowerBound1_of_nonpos _ _ _ hL] at hlow; rw [upperBound1_of_nonpos _ _ hL] at hhigh
    exact le_antisymm hhigh hlow
  · rcases le_total (Real.sqrt (1 + θ (k - 1)) * t (k - 1))
        (δ / (Real.sqrt 2 * localLip f x k)) with hcase | hcase
    · left; rw [lowerBound1_of_pos _ _ _ hL, min_eq_left hcase] at hlow
      have hub2 := (hcase.trans_lt
        (div_sqrt_two_lt_upperBound1_second_branch hδ hL hγ ‖x k - x (k - 1)‖)).le
      rw [upperBound1_of_pos _ _ hL, min_eq_left hub2] at hhigh; exact le_antisymm hhigh hlow
    · right; rw [lowerBound1_of_pos _ _ _ hL, min_eq_right hcase] at hlow; exact ⟨hL, hlow, hhigh⟩

/-- **Lemma 3 (`\label{positive}`, Eq. (19) `\label{minstep-1}`, lines 383–420):**
Uniform stepsize lower bound $t_k \geq \min\{t_0, \delta / (\sqrt{2} L)\}$ when $\nabla f$ is
$L$-Lipschitz ($L > 0$) on a closed ball $\overline{B}(x^*, R)$ containing every iterate $x^k$. -/
theorem extAdGD1_step_ge_min {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD1 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : δ ∈ Ioo 0 1)
    (hγ_nonneg : ∀ k, 0 ≤ γ k) {xStar : E} {R : ℝ} {L : ℝ≥0} (hL_pos : 0 < (L : ℝ))
    (hL : LipschitzOnWith L (gradient f) (closedBall xStar R))
    (hx : ∀ k, x k ∈ closedBall xStar R) (k : ℕ) :
    min (t 0) (δ / (Real.sqrt 2 * (L : ℝ))) ≤ t k := by
  induction k with
  | zero => exact min_le_left _ _
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    rcases extAdGD1_step_cases h hδ.2 hk1 (hγ_nonneg (k + 1)) with hcase1 | ⟨hLip, hcase2, _⟩
    · simp only [Nat.add_sub_cancel] at hcase1
      have htk : 0 < t k := h.step_pos ht0 hθ0 hδ.1 k
      have hθk : 0 ≤ θ k := h.theta_nonneg ht0 hθ0 hδ.1 k
      have h1 : (1 : ℝ) ≤ Real.sqrt (1 + θ k) := Real.one_le_sqrt.mpr (by linarith)
      exact ih.trans ((le_mul_of_one_le_left htk.le h1).trans_eq hcase1.symm)
    · have hLk_le := localLip_le_of_lipschitzOnWith hL (hx (k + 1)) (by simpa using hx k)
      have hdiv_le : δ / (Real.sqrt 2 * (L : ℝ)) ≤ δ / (Real.sqrt 2 * localLip f x (k + 1)) := by
        rw [div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr two_pos) hL_pos)
          (mul_pos (Real.sqrt_pos.mpr two_pos) hLip)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hLk_le (Real.sqrt_nonneg _)) hδ.1.le
      exact ((min_le_right _ _).trans hdiv_le).trans hcase2

/-! ### Section 3.2 Theorem 3 and Section 2 Theorem 1 -/

/-- **Equation (22) (`\label{standard2}`, line 438):**
Refined gradient descent distance inequality using Lemma 6. -/
theorem extAdGD1_norm_sub_sq_le_refined {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) {x : ℕ → E} {t : ℕ → ℝ} (hgd : IsGDStep f x t)
    {xStar : E} (hmin : IsMinOn f univ xStar) {R : ℝ} {L : ℝ≥0} (hL_pos : 0 < (L : ℝ))
    (hlip : LipschitzOnWith L (gradient f) (closedBall xStar R))
    {k : ℕ} (hxk : x k ∈ closedBall xStar R) (htk : 0 ≤ t k) :
    ‖x (k + 1) - xStar‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 - 2 * t k * (f (x k) - f xStar) -
      (t k / (L : ℝ)) * ‖gradient f (x k)‖ ^ 2 + (t k) ^ 2 * ‖gradient f (x k)‖ ^ 2 := by
  have h1 : ‖x (k + 1) - xStar‖ ^ 2 =
      ‖x k - xStar‖ ^ 2 - 2 * t k * ⟪gradient f (x k), x k - xStar⟫ +
        (t k) ^ 2 * ‖gradient f (x k)‖ ^ 2 := by
    simpa [gdStep_def, hgd.step k] using norm_gdStep_sub_sq_eq f (x k) xStar (t k)
  have h2 := sub_sub_inner_gradient_ge_on_closedBall_of_isMinOn hconv hdiff hmin hL_pos hlip hxk
  rw [← neg_sub (x k) xStar, inner_neg_right] at h2
  have h3 : 2 * t k * (f (x k) - f xStar + 1 / (2 * (L : ℝ)) * ‖gradient f (x k)‖ ^ 2) ≤
      2 * t k * ⟪gradient f (x k), x k - xStar⟫ :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have halg : 2 * t k * (1 / (2 * (L : ℝ)) * ‖gradient f (x k)‖ ^ 2) =
      (t k / (L : ℝ)) * ‖gradient f (x k)‖ ^ 2 := by ring
  linarith

/-- Partial-sum gradient-norm bound in the proof of Theorem 3 (lines 449–455):
$\sum_{i=1}^k \frac{t_i}{L} \|\nabla f(x^i)\|^2 \leq R^2$. -/
theorem extAdGD1_sum_step_div_mul_norm_grad_sq_le {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} (h : IsExtAdGD1 f x t θ γ δ)
    (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ) {xStar : E} (hmin : IsMinOn f univ xStar)
    {S R : ℝ} {L : ℝ≥0} (hL_pos : 0 < (L : ℝ))
    (hlip : LipschitzOnWith L (gradient f) (closedBall xStar R))
    (hx : ∀ i, x i ∈ closedBall xStar R) {k : ℕ} (hk : 1 ≤ k)
    (hγ_nonneg : ∀ i ∈ Finset.Icc 1 k, 0 ≤ γ i) (hγ_sum : ∑ i ∈ Finset.Icc 1 k, γ i ≤ S) :
    ∑ i ∈ Finset.Icc 1 k, (t i / (L : ℝ)) * ‖gradient f (x i)‖ ^ 2 ≤
      extAdGD1RadiusSq f (x 0) xStar (t 0) (θ 0) S := by
  let c : ℕ → ℝ := fun i ↦ γ i - (t i / (L : ℝ)) * ‖gradient f (x i)‖ ^ 2
  have htele := extAdGD1_telescoping_aux f x t θ c xStar hk fun i hi ↦ by
    have hstd2 := extAdGD1_norm_sub_sq_le_refined hconv hdiff h.gdStep hmin hL_pos hlip (hx i)
      (h.step_pos ht0 hθ0 hδ i).le
    have hneq5 := extAdGD1_norm_succ_sub_sq_le hconv hdiff h ht0 hθ0 hδ
      (Finset.mem_Icc.mp hi).1 (hγ_nonneg i hi)
    have hnorm := h.gdStep.norm_succ_sub_sq i; dsimp [c]; linarith
  rw [Finset.sum_sub_distrib] at htele
  have hinit := extAdGD1_init_lyapunov_le hconv hdiff h ht0 hθ0 hδ (hmin (mem_univ (x 0)))
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 k, extAdGD1CoeffB t θ k i * (f (x i) - f xStar) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (extAdGD1CoeffB_nonneg h ht0 hθ0 hδ k i)
      (sub_nonneg.mpr (hmin (mem_univ (x i))))
  have : 0 ≤ ‖x (k + 1) - xStar‖ ^ 2 := sq_nonneg _
  have : 0 ≤ ‖x (k + 1) - x k‖ ^ 2 := sq_nonneg _; dsimp [extAdGD1RadiusSq]; linarith

private theorem sum_Icc_one_eq_sum_range_succ (g : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, g i = ∑ i ∈ Finset.range k, g (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)), Finset.sum_range_succ, ih]

private theorem sum_Icc_one_le_tsum_succ {γ : ℕ → ℝ} (hγ_nonneg : ∀ k, 0 ≤ γ k)
    (hγ_sum : Summable γ) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, γ i ≤ ∑' i : ℕ, γ (i + 1) := by
  rw [sum_Icc_one_eq_sum_range_succ]
  exact (hγ_sum.comp_injective Nat.succ_injective).sum_le_tsum (Finset.range k)
    fun i _ ↦ hγ_nonneg (i + 1)

private theorem extAdGD1_mem_closedBall_tsum {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} (h : IsExtAdGD1 f x t θ γ δ)
    (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ0 : 0 < δ) {xStar : E} (hmin : IsMinOn f univ xStar)
    (hγ_nonneg : ∀ k, 0 ≤ γ k) (hγ_sum : Summable γ) (k : ℕ) :
    x k ∈ closedBall xStar
      (extAdGD1Radius f (x 0) xStar (t 0) (θ 0) (∑' i : ℕ, γ (i + 1))) :=
  extAdGD1_mem_closedBall hconv hdiff h ht0 hθ0 hδ0 hmin
    (tsum_nonneg fun i ↦ hγ_nonneg (i + 1)) hγ_nonneg
    (sum_Icc_one_le_tsum_succ hγ_nonneg hγ_sum) k

/-- **Gradient norm convergence $\lim_{k \to \infty} \|\nabla f(x^k)\| = 0$ in Theorem 3
(line 465):**
Under the hypotheses of Theorem 3, $\|\nabla f(x^k)\| \to 0$ as $k \to \infty$. -/
theorem extAdGD1_tendsto_norm_gradient_zero [FiniteDimensional ℝ E]
    {f : E → ℝ} (hconv : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hlip : LocallyLipschitz (gradient f)) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD1 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : δ ∈ Ioo 0 1)
    {xStar : E} (hmin : IsMinOn f univ xStar)
    (hγ_nonneg : ∀ k, 0 ≤ γ k) (hγ_sum : Summable γ) :
    Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  let S : ℝ := ∑' i : ℕ, γ (i + 1)
  have hS0 : 0 ≤ S := tsum_nonneg fun i ↦ hγ_nonneg (i + 1)
  let R : ℝ := extAdGD1Radius f (x 0) xStar (t 0) (θ 0) S
  have hxR : ∀ k, x k ∈ closedBall xStar R :=
    extAdGD1_mem_closedBall_tsum hconv hdiff h ht0 hθ0 hδ.1 hmin hγ_nonneg hγ_sum
  obtain ⟨L, hL_pos, hL_lip⟩ := exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact hlip
    (isCompact_closedBall xStar R)
  have hsum_le : ∀ k : ℕ,
      ∑ i ∈ Finset.range k, (t (i + 1) / (L : ℝ)) * ‖gradient f (x (i + 1))‖ ^ 2 ≤
        extAdGD1RadiusSq f (x 0) xStar (t 0) (θ 0) S := by
    rintro (_ | k)
    · simp only [Finset.range_zero, Finset.sum_empty]
      exact extAdGD1RadiusSq_nonneg (hmin (mem_univ (x 0))) ht0.le hθ0 hS0
    · rw [← sum_Icc_one_eq_sum_range_succ (fun i ↦ (t i / (L : ℝ)) * ‖gradient f (x i)‖ ^ 2)]
      exact extAdGD1_sum_step_div_mul_norm_grad_sq_le hconv hdiff h ht0 hθ0 hδ.1 hmin hL_pos
        hL_lip hxR (Nat.succ_le_succ (Nat.zero_le k)) (fun i _ ↦ hγ_nonneg i)
        (sum_Icc_one_le_tsum_succ hγ_nonneg hγ_sum (k + 1))
  have hterm_nn : ∀ i : ℕ, 0 ≤ (t (i + 1) / (L : ℝ)) * ‖gradient f (x (i + 1))‖ ^ 2 := fun i ↦
    mul_nonneg (div_nonneg (h.step_pos ht0 hθ0 hδ.1 (i + 1)).le hL_pos.le) (sq_nonneg _)
  have htend_term : Tendsto (fun k : ℕ ↦ (t k / (L : ℝ)) * ‖gradient f (x k)‖ ^ 2) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp (summable_of_sum_range_le hterm_nn hsum_le).tendsto_atTop_zero
  let τ : ℝ := min (t 0) (δ / (Real.sqrt 2 * (L : ℝ)))
  have hτ_pos : 0 < τ := lt_min ht0 (by have := hδ.1; positivity)
  have hτ_le : ∀ k, τ ≤ t k := extAdGD1_step_ge_min h ht0 hθ0 hδ hγ_nonneg hL_pos hL_lip hxR
  have hsq_le : ∀ k, ‖gradient f (x k)‖ ^ 2 ≤
      ((L : ℝ) / τ) * ((t k / (L : ℝ)) * ‖gradient f (x k)‖ ^ 2) := fun k ↦ by
    have hLne : (L : ℝ) ≠ 0 := hL_pos.ne'
    have h1 : 1 ≤ ((L : ℝ) / τ) * (t k / (L : ℝ)) := by
      have heq : ((L : ℝ) / τ) * (t k / (L : ℝ)) = t k / τ := by field_simp
      rw [heq, one_le_div hτ_pos]; exact hτ_le k
    calc ‖gradient f (x k)‖ ^ 2 = 1 * ‖gradient f (x k)‖ ^ 2 := (one_mul _).symm
      _ ≤ ((L : ℝ) / τ) * ((t k / (L : ℝ)) * ‖gradient f (x k)‖ ^ 2) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have htend_ub :
      Tendsto (fun k ↦ ((L : ℝ) / τ) * ((t k / (L : ℝ)) * ‖gradient f (x k)‖ ^ 2))
        atTop (𝓝 0) := by simpa using htend_term.const_mul ((L : ℝ) / τ)
  have htend_sq : Tendsto (fun k ↦ ‖gradient f (x k)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_ub
      (fun _ ↦ sq_nonneg _) hsq_le
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp htend_sq

private theorem apply_eq_of_mapClusterPt_of_tendsto {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [T2Space β] {x : ℕ → α} {xBar : α} {φ : α → β} {c : β}
    (hclust : MapClusterPt xBar atTop x) (hφ : ContinuousAt φ xBar)
    (htend : Tendsto (fun k ↦ φ (x k)) atTop (𝓝 c)) : φ xBar = c := by
  have : (𝓝 xBar ⊓ map x atTop).NeBot := hclust
  exact tendsto_nhds_unique (hφ.mono_left inf_le_left)
    ((tendsto_map'_iff.mpr htend).mono_left inf_le_right)

/-- **Theorem 3 (`\label{swadgd}`, lines 423–469):**
For convex differentiable $f$ with locally Lipschitz gradient and global minimizer $x^*$, any
`IsExtAdGD1` trajectory with $t_0 > 0, \theta_0 \geq 0, \delta \in (0, 1), \gamma_k \geq 0$, and
$\sum \gamma_k < \infty$ is bounded, and its accumulation points are optimal solutions. -/
theorem extAdGD1_isBounded_and_isMinOn_of_mapClusterPt [FiniteDimensional ℝ E]
    {f : E → ℝ} (hconv : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hlip : LocallyLipschitz (gradient f)) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD1 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : δ ∈ Ioo 0 1)
    {xStar : E} (hmin : IsMinOn f univ xStar)
    (hγ_nonneg : ∀ k, 0 ≤ γ k) (hγ_sum : Summable γ) :
    Bornology.IsBounded (Set.range x) ∧
      (∀ xBar : E, MapClusterPt xBar atTop x → IsMinOn f univ xBar) ∧
      ∃ xBar : E, MapClusterPt xBar atTop x ∧ IsMinOn f univ xBar := by
  have hbdd := extAdGD1_isBounded hconv hdiff h ht0 hθ0 hδ.1 hmin
    (tsum_nonneg fun i ↦ hγ_nonneg (i + 1)) hγ_nonneg
    (sum_Icc_one_le_tsum_succ hγ_nonneg hγ_sum)
  have hgrad_tendsto := extAdGD1_tendsto_norm_gradient_zero hconv hdiff hlip h ht0 hθ0 hδ
    hmin hγ_nonneg hγ_sum
  have hcluster_min : ∀ xBar : E, MapClusterPt xBar atTop x → IsMinOn f univ xBar :=
    fun xBar hclust ↦ (isMinOn_iff_gradient_eq_zero_of_convexOn hconv
      (fun z ↦ (hdiff z).hasGradientAt) xBar).mpr (norm_eq_zero.mp
        (apply_eq_of_mapClusterPt_of_tendsto (φ := fun z ↦ ‖gradient f z‖)
          hclust hlip.continuous.norm.continuousAt hgrad_tendsto))
  have hxR := extAdGD1_mem_closedBall_tsum hconv hdiff h ht0 hθ0 hδ.1 hmin hγ_nonneg hγ_sum
  obtain ⟨xBar, _, hclust⟩ := (isCompact_closedBall xStar _).exists_mapClusterPt_of_frequently
    (Frequently.of_forall (f := atTop) hxR)
  exact ⟨hbdd, hcluster_min, xBar, hclust, hcluster_min xBar hclust⟩

private theorem exists_tendsto_of_nonneg_of_succ_le_add {v δ : ℕ → ℝ}
    (hv_nonneg : ∀ k, 0 ≤ v k) (hδ_sum : Summable δ) (hstep : ∀ k, v (k + 1) ≤ v k + δ k) :
    ∃ L : ℝ, Tendsto v atTop (𝓝 L) := by
  let w : ℕ → ℝ := fun k ↦ v k - ∑ i ∈ Finset.range k, δ i
  have hw_anti : Antitone w := antitone_nat_of_succ_le fun k ↦ by
    dsimp [w]; rw [Finset.sum_range_succ]; linarith [hstep k]
  obtain ⟨S, hS⟩ := hδ_sum
  have hw_bdd : BddBelow (Set.range w) := by
    obtain ⟨B, hB⟩ := hS.tendsto_sum_nat.bddAbove_range
    refine ⟨-B, ?_⟩; rintro _ ⟨k, rfl⟩; dsimp [w]; linarith [hB ⟨k, rfl⟩, hv_nonneg k]
  have hw_tendsto : Tendsto w atTop (𝓝 (⨅ k, w k)) := tendsto_atTop_ciInf hw_anti hw_bdd
  have hveq : v = fun k ↦ w k + ∑ i ∈ Finset.range k, δ i := by ext k; dsimp [w]; ring
  rw [hveq]; exact ⟨(⨅ k, w k) + S, hw_tendsto.add hS.tendsto_sum_nat⟩

/-- **Full sequence convergence for Extended AdGD-1 (Theorem 3 & quasi-Fejér limit uniqueness):**
Under the hypotheses of Theorem 3, $\{x^k\}$ converges to an optimal solution $\bar{x}$. -/
theorem extAdGD1_exists_isMinOn_tendsto [FiniteDimensional ℝ E]
    {f : E → ℝ} (hconv : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hlip : LocallyLipschitz (gradient f)) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD1 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : δ ∈ Ioo 0 1)
    {xStar : E} (hmin : IsMinOn f univ xStar)
    (hγ_nonneg : ∀ k, 0 ≤ γ k) (hγ_sum : Summable γ) :
    ∃ xBar : E, IsMinOn f univ xBar ∧ Tendsto x atTop (𝓝 xBar) := by
  obtain ⟨_, hcluster_min, xBar, hclust_xBar, hmin_xBar⟩ :=
    extAdGD1_isBounded_and_isMinOn_of_mapClusterPt hconv hdiff hlip h ht0 hθ0 hδ
      hmin hγ_nonneg hγ_sum
  have hV_conv : ∀ z : E, IsMinOn f univ z →
      ∃ L : ℝ, Tendsto (fun k : ℕ ↦
        ‖x (k + 1) - z‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2 +
          2 * t (k + 1) * θ (k + 1) * (f (x k) - f z)) atTop (𝓝 L) := fun z hz ↦ by
    refine exists_tendsto_of_nonneg_of_succ_le_add (δ := fun k ↦ γ (k + 1))
      (fun k ↦ ?_) (hγ_sum.comp_injective Nat.succ_injective) (fun k ↦ ?_)
    · have := h.step_pos ht0 hθ0 hδ.1 (k + 1); have := h.theta_nonneg ht0 hθ0 hδ.1 (k + 1)
      have : 0 ≤ f (x k) - f z := sub_nonneg.mpr (hz (mem_univ (x k))); positivity
    · have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hlyap := extAdGD1_lyapunov_step_le hconv hdiff h ht0 hθ0 hδ.1 z hk1 (hγ_nonneg (k + 1))
      rw [Nat.add_sub_cancel] at hlyap
      have htheta := h.mul_theta_le ht0 hθ0 hδ.1 (k := k + 1 + 1) (by omega)
      rw [Nat.add_sub_cancel] at htheta
      have hmul : 2 * t (k + 1 + 1) * θ (k + 1 + 1) * (f (x (k + 1)) - f z) ≤
          2 * t (k + 1) * (1 + θ (k + 1)) * (f (x (k + 1)) - f z) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (hz (mem_univ (x (k + 1)))))
      linarith
  have hxR := extAdGD1_mem_closedBall_tsum hconv hdiff h ht0 hθ0 hδ.1 hmin hγ_nonneg hγ_sum
  refine ⟨xBar, hmin_xBar,
    (isCompact_closedBall xStar _).tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall hxR) fun y _ hclust_y ↦ ?_⟩
  have hmin_y : IsMinOn f univ y := hcluster_min y hclust_y
  have hfy : f y = f xBar := le_antisymm (hmin_y (mem_univ xBar)) (hmin_xBar (mem_univ y))
  obtain ⟨Ly, hLy⟩ := hV_conv y hmin_y
  obtain ⟨Lx, hLx⟩ := hV_conv xBar hmin_xBar
  have hdiff_tendsto0 :
      Tendsto (fun k : ℕ ↦ ‖x k - y‖ ^ 2 - ‖x k - xBar‖ ^ 2) atTop (𝓝 (Ly - Lx)) :=
    (tendsto_add_atTop_iff_nat 1).mp ((hLy.sub hLx).congr fun k ↦ by rw [hfy]; ring)
  let φ : E → ℝ := fun z ↦ ‖z - y‖ ^ 2 - ‖z - xBar‖ ^ 2
  have hφ_cont : Continuous φ :=
    ((continuous_id.sub continuous_const).norm.pow 2).sub
      ((continuous_id.sub continuous_const).norm.pow 2)
  have hφy_eq : φ y = Ly - Lx :=
    apply_eq_of_mapClusterPt_of_tendsto hclust_y hφ_cont.continuousAt hdiff_tendsto0
  have hφx_eq : φ xBar = Ly - Lx :=
    apply_eq_of_mapClusterPt_of_tendsto hclust_xBar hφ_cont.continuousAt hdiff_tendsto0
  have hnorm_zero : ‖y - xBar‖ ^ 2 = 0 := by
    have h1 : φ y = -‖y - xBar‖ ^ 2 := by simp [φ]
    have h2 : φ xBar = ‖y - xBar‖ ^ 2 := by simp [φ, norm_sub_rev]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero))

/-- **Section 2 Theorem 1 (`\label{adgdconv}`, Malitsky–Mishchenko [6] Theorem 1, lines 158–161):**
For convex differentiable $f$ with locally Lipschitz gradient and global minimizer $x^*$, the
sequence $\{x^k\}$ generated by **AdGD-0** ($t_0 > 0, \theta_0 \geq 0$) converges to a solution. -/
theorem adgd0_exists_isMinOn_tendsto [FiniteDimensional ℝ E]
    {f : E → ℝ} (hconv : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hlip : LocallyLipschitz (gradient f)) {x : ℕ → E} {t θ : ℕ → ℝ}
    (h : IsAdGD0 f x t θ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0)
    {xStar : E} (hmin : IsMinOn f univ xStar) :
    ∃ xBar : E, IsMinOn f univ xBar ∧ Tendsto x atTop (𝓝 xBar) := by
  have h1 : (1 : ℝ) ^ 2 < 2 := by norm_num
  have hδ : 1 / Real.sqrt 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (Real.sqrt_pos.mpr two_pos)).mpr
      (by linarith [Real.lt_sqrt_of_sq_lt h1])⟩
  exact extAdGD1_exists_isMinOn_tendsto hconv hdiff hlip h.isExtAdGD1 ht0 hθ0 hδ hmin
    (fun _ ↦ le_rfl) summable_zero

/-- **Section 2 AdGD-1 Global Convergence (Malitsky–Mishchenko [7], line 176):**
For convex differentiable $f$ with locally Lipschitz gradient and global minimizer $x^*$, the
sequence $\{x^k\}$ generated by **AdGD-1** ($t_0 > 0, \theta_0 \geq 0$) converges to a solution. -/
theorem adgd1_exists_isMinOn_tendsto [FiniteDimensional ℝ E]
    {f : E → ℝ} (hconv : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hlip : LocallyLipschitz (gradient f)) {x : ℕ → E} {t θ : ℕ → ℝ}
    (h : IsAdGD1 f x t θ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0)
    {xStar : E} (hmin : IsMinOn f univ xStar) :
    ∃ xBar : E, IsMinOn f univ xBar ∧ Tendsto x atTop (𝓝 xBar) :=
  extAdGD1_exists_isMinOn_tendsto hconv hdiff hlip (h.isExtAdGD1 (δ := 1 / 2) (by norm_num))
    ht0 hθ0 ⟨by norm_num, by norm_num⟩ hmin (fun _ ↦ le_rfl) summable_zero

end Papers.arxiv_2607_12478
