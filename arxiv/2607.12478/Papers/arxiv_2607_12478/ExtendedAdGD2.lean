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

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Extended AdGD-2 Global Convergence Analysis (Section 3.2 Theorem 4, Appendix B, & Theorem 2)

Lyapunov descent inequality, iterate boundedness, positive stepsize lower bounds, and global
convergence theorems for Extended AdGD-2 (Section 3.2 Theorem 4 `\label{wadgd}` and Appendix B
Lemmas 7, 8, 9, and Theorem 5) and AdGD-2 (Section 2 Theorem 2 `\label{adgd2}`) from Saneatsu
Kagawa and Nobuo Yamashita, *Extension of the safeguarding stepsize interval in Adaptive Gradient
Descent* (`arXiv:2607.12478v1`).
-/

public section
noncomputable section

open Filter Metric Set Topology PaperLib.Optimization.FirstOrder
open scoped Gradient RealInnerProductSpace NNReal

namespace Papers.arxiv_2607_12478

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Basic positivity and upper-bound inequalities for `IsExtAdGD2` -/

private theorem lowerBound2_pos {δ t_prev θ_prev : ℝ} (hδ : 0 < δ) (ht : 0 < t_prev)
    (hθ : 0 ≤ θ_prev) (L_k : ℝ) : 0 < lowerBound2 δ t_prev θ_prev L_k := by
  rw [lowerBound2_def]; have h1 : 0 < Real.sqrt (2 / 3 + θ_prev) * t_prev := by positivity
  split_ifs with hL <;> [exact h1; (push Not at hL; exact lt_min h1 (by positivity))]

private theorem sq_le_of_le_sqrt_mul {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ≤ Real.sqrt b * c) : a ^ 2 ≤ b * c ^ 2 := by
  have hmul := mul_le_mul h h ha (by positivity)
  have hrhs : (Real.sqrt b * c) * (Real.sqrt b * c) = b * c ^ 2 := by
    rw [show (Real.sqrt b * c) * (Real.sqrt b * c) = (Real.sqrt b) ^ 2 * c ^ 2 by ring,
      Real.sq_sqrt hb]
  linarith

theorem upperBound2_le_sqrt_mul (t_prev θ_prev L_k γ_k dx_norm : ℝ) :
    upperBound2 t_prev θ_prev L_k γ_k dx_norm ≤ Real.sqrt (2 / 3 + θ_prev) * t_prev := by
  rw [upperBound2_def]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]

namespace IsExtAdGD2

theorem gdStep {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} (h : IsExtAdGD2 f x t θ γ δ) :
    IsGDStep f x t := (isExtAdGD2_iff.mp h).1
theorem stepRatio {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} (h : IsExtAdGD2 f x t θ γ δ) :
    IsStepRatio t θ := (isExtAdGD2_iff.mp h).2.1

theorem mem_Icc {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} (h : IsExtAdGD2 f x t θ γ δ)
    {k : ℕ} (hk : 1 ≤ k) :
    t k ∈ Icc (lowerBound2 δ (t (k - 1)) (θ (k - 1)) (localLip f x k))
      (upperBound2 (t (k - 1)) (θ (k - 1)) (localLip f x k) (γ k) ‖x k - x (k - 1)‖) :=
  (isExtAdGD2_iff.mp h).2.2 k hk

theorem lowerBound2_le {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) {k : ℕ} (hk : 1 ≤ k) :
    lowerBound2 δ (t (k - 1)) (θ (k - 1)) (localLip f x k) ≤ t k := (h.mem_Icc hk).1
theorem le_upperBound2 {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) {k : ℕ} (hk : 1 ≤ k) :
    t k ≤ upperBound2 (t (k - 1)) (θ (k - 1)) (localLip f x k) (γ k) ‖x k - x (k - 1)‖ :=
  (h.mem_Icc hk).2

private theorem step_pos_and_theta_nonneg {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ) :
    ∀ k : ℕ, 0 < t k ∧ 0 ≤ θ k
  | 0 => ⟨ht0, hθ0⟩
  | k + 1 => by
    obtain ⟨htk, hθk⟩ := h.step_pos_and_theta_nonneg ht0 hθ0 hδ k
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have htk1 := (lowerBound2_pos hδ htk hθk (localLip f x (k + 1))).trans_le (h.lowerBound2_le hk1)
    exact ⟨htk1, by rw [h.stepRatio.apply hk1]; exact div_nonneg htk1.le htk.le⟩

/-- Positivity of $t_k > 0$ along an `IsExtAdGD2` trajectory. -/
theorem step_pos {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ) (k : ℕ) :
    0 < t k := (h.step_pos_and_theta_nonneg ht0 hθ0 hδ k).1
theorem step_nonneg {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ) (k : ℕ) :
    0 ≤ t k := (h.step_pos ht0 hθ0 hδ k).le
/-- Nonnegativity of $\theta_k \geq 0$ along an `IsExtAdGD2` trajectory. -/
theorem theta_nonneg {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ) (k : ℕ) :
    0 ≤ θ k := (h.step_pos_and_theta_nonneg ht0 hθ0 hδ k).2

/-- Upper-bound inequality $t_k \leq \sqrt{\frac{2}{3} + \theta_{k-1}} t_{k-1}$ (line 816). -/
theorem step_le_sqrt_mul {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) {k : ℕ} (hk : 1 ≤ k) :
    t k ≤ Real.sqrt (2 / 3 + θ (k - 1)) * t (k - 1) :=
  (h.le_upperBound2 hk).trans (upperBound2_le_sqrt_mul _ _ _ _ _)

/-- **Equation (33) (`\label{wadgdstep3}`, line 823):**
$t_k \theta_k \leq (\frac{2}{3} + \theta_{k-1}) t_{k-1}$ for $k \geq 1$. -/
theorem mul_theta_le {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ)
    {k : ℕ} (hk : 1 ≤ k) : t k * θ k ≤ (2 / 3 + θ (k - 1)) * t (k - 1) := by
  have htprev : 0 < t (k - 1) := h.step_pos ht0 hθ0 hδ (k - 1)
  have hθprev : 0 ≤ θ (k - 1) := h.theta_nonneg ht0 hθ0 hδ (k - 1)
  have hsq := sq_le_of_le_sqrt_mul (h.step_nonneg ht0 hθ0 hδ k) (by positivity) htprev.le
    (h.step_le_sqrt_mul hk)
  have hprod : (t k * θ k) * t (k - 1) = (t k) ^ 2 := by
    rw [mul_assoc, h.stepRatio.mul_prev hk htprev.ne', sq]
  exact le_of_mul_le_mul_right (by linarith) htprev

/-- Scaled form of Eq. (33):
$3 t_k \theta_k \leq (2 + 3 \theta_{k-1}) t_{k-1}$. -/
theorem three_mul_theta_le {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ)
    {k : ℕ} (hk : 1 ≤ k) : 3 * t k * θ k ≤ (2 + 3 * θ (k - 1)) * t (k - 1) := by
  linarith [h.mul_theta_le ht0 hθ0 hδ hk]
/-- **Gradient difference bound from $u_k^{(2)}$ (Appendix B, lines 761–767):**
$t_k^2 \|\nabla f(x^k) - \nabla f(x^{k-1})\|^2 - \frac{t_k^2}{2} \|\nabla f(x^{k-1})\|^2 \leq
\frac{1}{2} \|x^k - x^{k-1}\|^2 + \frac{\gamma_k}{2}$. -/
theorem step_sq_mul_norm_grad_sub_sq_le {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ)
    {k : ℕ} (hk : 1 ≤ k) (hγ : 0 ≤ γ k) :
    (t k) ^ 2 * ‖gradient f (x k) - gradient f (x (k - 1))‖ ^ 2 -
        (t k) ^ 2 / 2 * ‖gradient f (x (k - 1))‖ ^ 2 ≤
      (1 / 2) * ‖x k - x (k - 1)‖ ^ 2 + γ k / 2 := by
  have htprev : 0 < t (k - 1) := h.step_pos ht0 hθ0 hδ (k - 1)
  have htk : 0 ≤ t k := h.step_nonneg ht0 hθ0 hδ k
  have hgrad_prev : (t k) ^ 2 / 2 * ‖gradient f (x (k - 1))‖ ^ 2 =
      (t k) ^ 2 / (2 * (t (k - 1)) ^ 2) * ‖x k - x (k - 1)‖ ^ 2 := by
    rw [h.gdStep.norm_sub_prev_sq hk]; have := htprev.ne'; field_simp
  rw [← localLip_sq_mul_norm_sub_sq, hgrad_prev]
  have hfactor : (t k) ^ 2 * ((localLip f x k) ^ 2 * ‖x k - x (k - 1)‖ ^ 2) -
      (t k) ^ 2 / (2 * (t (k - 1)) ^ 2) * ‖x k - x (k - 1)‖ ^ 2 =
      (t k) ^ 2 / (2 * (t (k - 1)) ^ 2) *
        (2 * (t (k - 1)) ^ 2 * (localLip f x k) ^ 2 - 1) * ‖x k - x (k - 1)‖ ^ 2 := by
    have := htprev.ne'; field_simp
  rw [hfactor]; by_cases hpos : 2 * (t (k - 1)) ^ 2 * (localLip f x k) ^ 2 - 1 ≤ 0
  · have h1 : 0 ≤ (t k) ^ 2 / (2 * (t (k - 1)) ^ 2) := by positivity
    exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos h1 hpos) (sq_nonneg _)).trans (by positivity)
  · push Not at hpos; have hub := h.le_upperBound2 hk
    rw [upperBound2_of_pos hpos, posPart_of_nonneg hpos.le] at hub
    have hnum : 0 ≤ 1 + γ k / ‖x k - x (k - 1)‖ ^ 2 :=
      add_nonneg zero_le_one (div_nonneg hγ (sq_nonneg _))
    have hsq := sq_le_of_le_sqrt_mul htk (div_nonneg hnum hpos.le) htprev.le
      (hub.trans (min_le_right _ _))
    rw [div_mul_eq_mul_div] at hsq; have hmul_pos := (le_div_iff₀ hpos).mp hsq
    have hcoeff : (t k) ^ 2 / (2 * (t (k - 1)) ^ 2) *
        (2 * (t (k - 1)) ^ 2 * (localLip f x k) ^ 2 - 1) ≤
        (1 / 2) * (1 + γ k / ‖x k - x (k - 1)‖ ^ 2) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * (t (k - 1)) ^ 2)]; linarith
    have hmul_dx := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖x k - x (k - 1)‖)
    have hdiv_mul : (γ k / ‖x k - x (k - 1)‖ ^ 2) * ‖x k - x (k - 1)‖ ^ 2 ≤ γ k := by
      by_cases h0 : ‖x k - x (k - 1)‖ ^ 2 = 0 <;> [simp [h0, hγ]; rw [div_mul_cancel₀ _ h0]]
    linarith
end IsExtAdGD2

/-! ### Appendix B Lemma 7 (`\label{neq4}`, Eqs. (29)–(30)) -/

/-- **Equation (30) (Appendix B, line 779):**
$\|x^{k+1} - x^k\|^2 \leq \|x^k - x^{k-1}\|^2 - \|x^{k+1} - x^k\|^2 +
3 t_k \theta_k (f(x^{k-1}) - f(x^k)) + \gamma_k$. -/
theorem extAdGD2_norm_succ_sub_sq_le {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ)
    {k : ℕ} (hk : 1 ≤ k) (hγ : 0 ≤ γ k) :
    ‖x (k + 1) - x k‖ ^ 2 ≤ ‖x k - x (k - 1)‖ ^ 2 - ‖x (k + 1) - x k‖ ^ 2 +
      3 * t k * θ k * (f (x (k - 1)) - f (x k)) + γ k := by
  have htprev : 0 < t (k - 1) := h.step_pos ht0 hθ0 hδ (k - 1)
  have hexp : ‖x (k + 1) - x k‖ ^ 2 =
      ((t k) ^ 2 * ‖gradient f (x k) - gradient f (x (k - 1))‖ ^ 2 -
        (t k) ^ 2 / 2 * ‖gradient f (x (k - 1))‖ ^ 2) -
      (t k) ^ 2 / 2 * ‖gradient f (x (k - 1))‖ ^ 2 +
      2 * (t k) ^ 2 * ⟪gradient f (x k), gradient f (x (k - 1))⟫ := by
    rw [h.gdStep.norm_succ_sub_sq k, norm_sub_sq_real]; ring
  have hstep_sq := h.step_sq_mul_norm_grad_sub_sq_le ht0 hθ0 hδ hk hγ
  have hinner_scale : (t k) ^ 2 / 2 * ⟪gradient f (x k), gradient f (x (k - 1))⟫ ≤
      (t k) ^ 2 / 2 * ‖gradient f (x (k - 1))‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (inner_gradient_gdStep_le_norm_sq hconv hdiff h.gdStep hk htprev.le)
      (by positivity)
  have hinner_eq : (t k) ^ 2 * ⟪gradient f (x k), gradient f (x (k - 1))⟫ =
      t k * θ k * ⟪gradient f (x k), x (k - 1) - x k⟫ := by
    rw [h.gdStep.prev_sub hk, inner_smul_right, ← mul_assoc, mul_assoc (t k) (θ k) (t (k - 1)),
      h.stepRatio.mul_prev hk htprev.ne', sq]
  have hconv_step : t k * θ k * ⟪gradient f (x k), x (k - 1) - x k⟫ ≤
      t k * θ k * (f (x (k - 1)) - f (x k)) :=
    mul_le_mul_of_nonneg_left (inner_gradient_le_sub_of_convexOn hconv hdiff (x k) (x (k - 1)))
      (mul_nonneg (h.step_nonneg ht0 hθ0 hδ k) (h.theta_nonneg ht0 hθ0 hδ k))
  linarith

/-- **Lemma 7 (`\label{neq4}`, Eq. (29), lines 745–795):**
$\|x^{k+1} - x^*\|^2 + \|x^{k+1} - x^k\|^2 + t_k (2 + 3 \theta_k) (f(x^k) - f(x^*)) \leq
\|x^k - x^*\|^2 + \|x^k - x^{k-1}\|^2 + 3 t_k \theta_k (f(x^{k-1}) - f(x^*)) + \gamma_k$. -/
theorem extAdGD2_lyapunov_step_le {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ)
    (xStar : E) {k : ℕ} (hk : 1 ≤ k) (hγ : 0 ≤ γ k) :
    ‖x (k + 1) - xStar‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2 +
        t k * (2 + 3 * θ k) * (f (x k) - f xStar) ≤
      ‖x k - xStar‖ ^ 2 + ‖x k - x (k - 1)‖ ^ 2 +
        3 * t k * θ k * (f (x (k - 1)) - f xStar) + γ k := by
  have hstd := h.gdStep.norm_sub_sq_le hconv hdiff xStar (h.step_nonneg ht0 hθ0 hδ k)
  have hneq := extAdGD2_norm_succ_sub_sq_le hconv hdiff h ht0 hθ0 hδ hk hγ
  linarith [h.gdStep.norm_succ_sub_sq k]

/-! ### Appendix B Lemma 8 (`\label{wadgdbounds}`, Eqs. (31)–(33)) -/

/-- Telescoping coefficients $c_i$ for Extended AdGD-2 (Eq. (32)). -/
def extAdGD2CoeffC (t θ : ℕ → ℝ) (k i : ℕ) : ℝ :=
  if i = k then t i * (2 + 3 * θ i) else t i * (2 + 3 * θ i) - 3 * t (i + 1) * θ (i + 1)
theorem extAdGD2CoeffC_def (t θ : ℕ → ℝ) (k i : ℕ) :
    extAdGD2CoeffC t θ k i = if i = k then t i * (2 + 3 * θ i)
      else t i * (2 + 3 * θ i) - 3 * t (i + 1) * θ (i + 1) := by rfl
@[simp] theorem extAdGD2CoeffC_self (t θ : ℕ → ℝ) (k : ℕ) :
    extAdGD2CoeffC t θ k k = t k * (2 + 3 * θ k) := by simp [extAdGD2CoeffC]
theorem extAdGD2CoeffC_of_ne (t θ : ℕ → ℝ) {k i : ℕ} (h : i ≠ k) :
    extAdGD2CoeffC t θ k i = t i * (2 + 3 * θ i) - 3 * t (i + 1) * θ (i + 1) := by
  simp [extAdGD2CoeffC, h]

/-- Nonnegativity of the telescoping coefficients $c_i \geq 0$ (Appendix B, lines 846–851). -/
theorem extAdGD2CoeffC_nonneg {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ) (k i : ℕ) :
    0 ≤ extAdGD2CoeffC t θ k i := by
  dsimp [extAdGD2CoeffC]; split_ifs with hik
  · have := h.step_nonneg ht0 hθ0 hδ i; have := h.theta_nonneg ht0 hθ0 hδ i; positivity
  · have hle := h.three_mul_theta_le ht0 hθ0 hδ (k := i + 1) (Nat.succ_le_succ (Nat.zero_le i))
    simp only [Nat.add_sub_cancel] at hle; linarith

/-- Squared radius constant $R^2$ for Extended AdGD-2 (Appendix B, lines 840–841). -/
def extAdGD2RadiusSq (f : E → ℝ) (x₀ xStar : E) (t₀ θ₀ S : ℝ) : ℝ :=
  ‖x₀ - xStar‖ ^ 2 + 3 * t₀ * θ₀ * (f x₀ - f xStar) + 2 * t₀ ^ 2 * ‖gradient f x₀‖ ^ 2 + S
theorem extAdGD2RadiusSq_def (f : E → ℝ) (x₀ xStar : E) (t₀ θ₀ S : ℝ) :
    extAdGD2RadiusSq f x₀ xStar t₀ θ₀ S = ‖x₀ - xStar‖ ^ 2 + 3 * t₀ * θ₀ * (f x₀ - f xStar) +
      2 * t₀ ^ 2 * ‖gradient f x₀‖ ^ 2 + S := by rfl
/-- Bounding ball radius $R = \sqrt{R^2}$ for Extended AdGD-2 (Lemma 8). -/
def extAdGD2Radius (f : E → ℝ) (x₀ xStar : E) (t₀ θ₀ S : ℝ) : ℝ :=
  Real.sqrt (extAdGD2RadiusSq f x₀ xStar t₀ θ₀ S)
theorem extAdGD2Radius_def (f : E → ℝ) (x₀ xStar : E) (t₀ θ₀ S : ℝ) :
    extAdGD2Radius f x₀ xStar t₀ θ₀ S = Real.sqrt (extAdGD2RadiusSq f x₀ xStar t₀ θ₀ S) := by rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem sum_extAdGD2CoeffC_succ (f : E → ℝ) (x : ℕ → E) (t θ : ℕ → ℝ) (xStar : E)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 (k + 1), extAdGD2CoeffC t θ (k + 1) i * (f (x i) - f xStar) =
      (∑ i ∈ Finset.Icc 1 k, extAdGD2CoeffC t θ k i * (f (x i) - f xStar)) -
        3 * t (k + 1) * θ (k + 1) * (f (x k) - f xStar) +
        t (k + 1) * (2 + 3 * θ (k + 1)) * (f (x (k + 1)) - f xStar) := by
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hnot, extAdGD2CoeffC_self]
  have hk_mem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hk, le_rfl⟩
  rw [← Finset.add_sum_erase (Finset.Icc 1 k)
      (fun i ↦ extAdGD2CoeffC t θ (k + 1) i * (f (x i) - f xStar)) hk_mem,
    ← Finset.add_sum_erase (Finset.Icc 1 k)
      (fun i ↦ extAdGD2CoeffC t θ k i * (f (x i) - f xStar)) hk_mem]
  have h_eq : ∑ i ∈ (Finset.Icc 1 k).erase k,
      extAdGD2CoeffC t θ (k + 1) i * (f (x i) - f xStar) =
      ∑ i ∈ (Finset.Icc 1 k).erase k, extAdGD2CoeffC t θ k i * (f (x i) - f xStar) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    have hik1 : i ≠ k + 1 := by have := (Finset.mem_Icc.mp (Finset.mem_erase.mp hi).2).2; omega
    rw [extAdGD2CoeffC_of_ne t θ hik1, extAdGD2CoeffC_of_ne t θ hik]
  rw [h_eq, extAdGD2CoeffC_self, extAdGD2CoeffC_of_ne t θ (Nat.ne_of_lt (Nat.lt_succ_self k))]; ring

private theorem extAdGD2_base_step_le_radiusSq {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ)
    {xStar : E} (hfx0 : f xStar ≤ f (x 0)) :
    ‖x 1 - xStar‖ ^ 2 + ‖x 1 - x 0‖ ^ 2 + 3 * t 1 * θ 1 * (f (x 0) - f xStar) ≤
      ‖x 0 - xStar‖ ^ 2 + 3 * t 0 * θ 0 * (f (x 0) - f xStar) +
        2 * (t 0) ^ 2 * ‖gradient f (x 0)‖ ^ 2 := by
  have hstd0 := h.gdStep.norm_sub_sq_le hconv hdiff xStar ht0.le
  have hmul := mul_le_mul_of_nonneg_right (h.three_mul_theta_le ht0 hθ0 hδ le_rfl)
    (sub_nonneg.mpr hfx0)
  linarith [h.gdStep.norm_succ_sub_sq 0]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem extAdGD2_telescope_aux (f : E → ℝ) (x : ℕ → E) (t θ γ u : ℕ → ℝ) (xStar : E)
    {k : ℕ} (hk : 1 ≤ k) (hstep : ∀ i ∈ Finset.Icc 1 k,
      ‖x (i + 1) - xStar‖ ^ 2 + ‖x (i + 1) - x i‖ ^ 2 +
          t i * (2 + 3 * θ i) * (f (x i) - f xStar) + u i ≤
        ‖x i - xStar‖ ^ 2 + ‖x i - x (i - 1)‖ ^ 2 +
          3 * t i * θ i * (f (x (i - 1)) - f xStar) + γ i) :
    ‖x (k + 1) - xStar‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2 +
        (∑ i ∈ Finset.Icc 1 k, extAdGD2CoeffC t θ k i * (f (x i) - f xStar)) +
        (∑ i ∈ Finset.Icc 1 k, u i) ≤
      ‖x 1 - xStar‖ ^ 2 + ‖x 1 - x 0‖ ^ 2 + 3 * t 1 * θ 1 * (f (x 0) - f xStar) +
        ∑ i ∈ Finset.Icc 1 k, γ i := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, extAdGD2CoeffC_self]
    exact hstep 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
  | succ k hk ih =>
    have hih := ih fun i hi ↦ hstep i (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans (Nat.le_succ k)⟩)
    have hs := hstep (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le k), le_rfl⟩)
    simp only [Nat.add_sub_cancel] at hs
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    rw [sum_extAdGD2CoeffC_succ f x t θ xStar hk, hIcc, Finset.sum_insert hnot,
      Finset.sum_insert hnot]; linarith

/-- **Telescoping inequality of Lemma 8 (Appendix B, lines 805, 839–841):**
$\|x^{k+1} - x^*\|^2 + \|x^{k+1} - x^k\|^2 + \sum_{i=1}^k c_i (f(x^i) - f(x^*)) \leq R^2$. -/
theorem extAdGD2_telescope_le_radiusSq {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ)
    {xStar : E} (hfx0 : f xStar ≤ f (x 0)) {k : ℕ} (hk : 1 ≤ k)
    (hγ : ∀ i ∈ Finset.Icc 1 k, 0 ≤ γ i) {S : ℝ} (hS : ∑ i ∈ Finset.Icc 1 k, γ i ≤ S) :
    ‖x (k + 1) - xStar‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2 +
        ∑ i ∈ Finset.Icc 1 k, extAdGD2CoeffC t θ k i * (f (x i) - f xStar) ≤
      extAdGD2RadiusSq f (x 0) xStar (t 0) (θ 0) S := by
  have htel := extAdGD2_telescope_aux f x t θ γ (fun _ ↦ 0) xStar hk fun i hi ↦ by
    simpa using extAdGD2_lyapunov_step_le hconv hdiff h ht0 hθ0 hδ xStar
      (Finset.mem_Icc.mp hi).1 (hγ i hi)
  simp only [Finset.sum_const_zero, add_zero] at htel; dsimp [extAdGD2RadiusSq]
  linarith [extAdGD2_base_step_le_radiusSq hconv hdiff h ht0 hθ0 hδ hfx0]

/-- **Lemma 8 (`\label{wadgdbounds}`, closed-ball containment, lines 798–858):**
Every iterate $x^k$ lies in $\overline{B}(x^*, R)$ with
$R = \text{extAdGD2Radius } f\ x^0\ x^*\ t_0\ \theta_0\ S$. -/
theorem extAdGD2_mem_closedBall {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ)
    {xStar : E} (hmin : IsMinOn f univ xStar) (hγ_nonneg : ∀ k, 0 ≤ γ k)
    {S : ℝ} (hS0 : 0 ≤ S) (hS : ∀ k, ∑ i ∈ Finset.Icc 1 k, γ i ≤ S) (k : ℕ) :
    x k ∈ closedBall xStar (extAdGD2Radius f (x 0) xStar (t 0) (θ 0) S) := by
  rw [mem_closedBall, dist_eq_norm, extAdGD2Radius]
  have hmin_le : ∀ z : E, f xStar ≤ f z := fun z ↦ hmin (mem_univ z)
  refine Real.le_sqrt_of_sq_le ?_; rcases k with _ | _ | k
  · dsimp [extAdGD2RadiusSq]
    have : 0 ≤ 3 * t 0 * θ 0 * (f (x 0) - f xStar) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (hmin_le (x 0)))
    linarith [show 0 ≤ 2 * (t 0) ^ 2 * ‖gradient f (x 0)‖ ^ 2 by positivity]
  · have hbase := extAdGD2_base_step_le_radiusSq hconv hdiff h ht0 hθ0 hδ (hmin_le (x 0))
    have h2 : 0 ≤ 3 * t 1 * θ 1 * (f (x 0) - f xStar) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (h.step_nonneg ht0 hθ0 hδ 1))
        (h.theta_nonneg ht0 hθ0 hδ 1)) (sub_nonneg.mpr (hmin_le (x 0)))
    dsimp [extAdGD2RadiusSq]; linarith [sq_nonneg ‖x 1 - x 0‖]
  · have htel := extAdGD2_telescope_le_radiusSq hconv hdiff h ht0 hθ0 hδ (hmin_le (x 0))
      (Nat.succ_le_succ (Nat.zero_le k)) (fun i _ ↦ hγ_nonneg i) (hS (k + 1))
    have hsum : 0 ≤ ∑ i ∈ Finset.Icc 1 (k + 1),
        extAdGD2CoeffC t θ (k + 1) i * (f (x i) - f xStar) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (extAdGD2CoeffC_nonneg h ht0 hθ0 hδ (k + 1) i)
        (sub_nonneg.mpr (hmin_le (x i)))
    linarith [sq_nonneg ‖x (k + 2) - x (k + 1)‖]

/-- **Lemma 8 (`\label{wadgdbounds}`, boundedness of $\{x^k\}$, lines 798–800):**
Under the hypotheses of `extAdGD2_mem_closedBall`, $\{x^k\}_{k \in \mathbb{N}}$ is bounded. -/
theorem extAdGD2_isBounded {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ)
    {xStar : E} (hmin : IsMinOn f univ xStar) (hγ_nonneg : ∀ k, 0 ≤ γ k)
    {S : ℝ} (hS0 : 0 ≤ S) (hS : ∀ k, ∑ i ∈ Finset.Icc 1 k, γ i ≤ S) :
    Bornology.IsBounded (Set.range x) := by
  refine (isBounded_closedBall (x := xStar)
    (r := extAdGD2Radius f (x 0) xStar (t 0) (θ 0) S)).subset ?_
  rintro _ ⟨k, rfl⟩; exact extAdGD2_mem_closedBall hconv hdiff h ht0 hθ0 hδ hmin hγ_nonneg hS0 hS k

/-! ### Appendix B Lemma 9 (`\label{positive2}`, Eqs. (34)–(36)) -/

/-- **Case 1 / Case 2 dichotomy of Lemma 9 (Eqs. (35)–(36), lines 874–893):**
For $k \geq 1$, either $t_k = \sqrt{\frac{2}{3} + \theta_{k-1}} t_{k-1}$ (Case 1, Eq. (35))
or $L_k > 0$ and $\frac{\delta}{\sqrt{2} L_k} \leq t_k$ (Case 2, Eq. (36)). -/
theorem IsExtAdGD2.step_eq_or_div_le {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) {k : ℕ} (hk : 1 ≤ k) :
    t k = Real.sqrt (2 / 3 + θ (k - 1)) * t (k - 1) ∨
      (0 < localLip f x k ∧ δ / (Real.sqrt 2 * localLip f x k) ≤ t k) := by
  have hlow := h.lowerBound2_le hk; have hup := h.step_le_sqrt_mul hk
  rw [lowerBound2_def] at hlow; split_ifs at hlow with hL
  · exact Or.inl (le_antisymm hup hlow)
  · push Not at hL
    rcases le_total (Real.sqrt (2 / 3 + θ (k - 1)) * t (k - 1))
        (δ / (Real.sqrt 2 * localLip f x k)) with hle | hle
    · rw [min_eq_left hle] at hlow; exact Or.inl (le_antisymm hup hlow)
    · rw [min_eq_right hle] at hlow; exact Or.inr ⟨hL, hlow⟩

private theorem one_third_le_sqrt_two_thirds_add {θ_prev : ℝ} (hθ : 0 ≤ θ_prev) :
    (1 / 3 : ℝ) ≤ Real.sqrt (2 / 3 + θ_prev) := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]; exact Real.sqrt_le_sqrt (by linarith)
private theorem one_le_sqrt_two_thirds_add {θ_prev : ℝ} (hθ : 1 / 3 ≤ θ_prev) :
    (1 : ℝ) ≤ Real.sqrt (2 / 3 + θ_prev) := Real.one_le_sqrt.mpr (by linarith)
private theorem div_sqrt_three_le_div_sqrt_two {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L) :
    δ / (Real.sqrt 3 * L) ≤ δ / (Real.sqrt 2 * L) :=
  div_le_div_of_nonneg_left hδ.le (by positivity)
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num)) hL.le)

private theorem extAdGD2_step_invariant {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ)
    {L : ℝ} (hL : 0 < L) (hLip : ∀ k, 1 ≤ k → localLip f x k ≤ L) :
    ∀ k : ℕ, 1 ≤ k → min (Real.sqrt (2 / 3 + θ 0) * t 0) (δ / (Real.sqrt 3 * L)) ≤ t k ∧
      (δ / (Real.sqrt 2 * L) ≤ t k ∨ (1 / 3 : ℝ) ≤ θ k) := by
  intro k hk; induction k, hk using Nat.le_induction with
  | base =>
    rcases h.step_eq_or_div_le le_rfl with hcase1 | ⟨_, hcase2⟩
    · refine ⟨(min_le_left _ _).trans_eq hcase1.symm, Or.inr ?_⟩
      rw [h.stepRatio.apply le_rfl, hcase1, mul_div_cancel_right₀ _ ht0.ne']
      exact one_third_le_sqrt_two_thirds_add hθ0
    · have hdiv : δ / (Real.sqrt 2 * L) ≤ t 1 :=
        (div_le_div_of_nonneg_left hδ.le (by positivity)
          (mul_le_mul_of_nonneg_left (hLip 1 le_rfl) (Real.sqrt_nonneg _))).trans hcase2
      exact ⟨(min_le_right _ _).trans ((div_sqrt_three_le_div_sqrt_two hδ hL).trans hdiv),
        Or.inl hdiv⟩
  | succ k hk ih =>
    obtain ⟨hmin_k, hdisj_k⟩ := ih; have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    rcases h.step_eq_or_div_le hk1 with hcase1 | ⟨_, hcase2⟩
    · have htk_pos : 0 < t k := h.step_pos ht0 hθ0 hδ k
      have hθk_nonneg : 0 ≤ θ k := h.theta_nonneg ht0 hθ0 hδ k
      have hθ_succ : (1 / 3 : ℝ) ≤ θ (k + 1) := by
        rw [h.stepRatio.apply hk1, hcase1, Nat.add_sub_cancel, mul_div_cancel_right₀ _ htk_pos.ne']
        exact one_third_le_sqrt_two_thirds_add hθk_nonneg
      refine ⟨?_, Or.inr hθ_succ⟩; rw [Nat.add_sub_cancel] at hcase1
      rcases hdisj_k with hprev_case2 | hprev_case1
      · have hsqrt_ge : Real.sqrt 2 / Real.sqrt 3 ≤ Real.sqrt (2 / 3 + θ k) := by
          rw [← Real.sqrt_div zero_le_two]; exact Real.sqrt_le_sqrt (by linarith)
        have hmul := mul_le_mul hsqrt_ge hprev_case2 (by positivity) (by positivity)
        have hcancel : (Real.sqrt 2 / Real.sqrt 3) * (δ / (Real.sqrt 2 * L)) =
            δ / (Real.sqrt 3 * L) := by
          have : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
          have : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have : L ≠ 0 := hL.ne'; field_simp
        exact (min_le_right _ _).trans ((by linarith : δ / (Real.sqrt 3 * L) ≤ _).trans_eq
          hcase1.symm)
      · exact hmin_k.trans ((le_mul_of_one_le_left htk_pos.le
          (one_le_sqrt_two_thirds_add hprev_case1)).trans_eq hcase1.symm)
    · have hdiv : δ / (Real.sqrt 2 * L) ≤ t (k + 1) :=
        (div_le_div_of_nonneg_left hδ.le (by positivity)
          (mul_le_mul_of_nonneg_left (hLip (k + 1) hk1) (Real.sqrt_nonneg _))).trans hcase2
      exact ⟨(min_le_right _ _).trans ((div_sqrt_three_le_div_sqrt_two hδ hL).trans hdiv),
        Or.inl hdiv⟩

/-- **Lemma 9 (`\label{positive2}`, Eq. (34) `\label{minstep-2}` under $\theta_0 \geq 1/3$):**
When $\theta_0 \geq 1/3$ (matching line 897, `$\because \theta_0 = 1/3$`), every stepsize $t_k$
along an `IsExtAdGD2` trajectory satisfies $t_k \geq \min\{t_0, \frac{\delta}{\sqrt{3} L}\}$. -/
theorem extAdGD2_step_ge_min_of_one_third_le {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 1 / 3 ≤ θ 0) (hδ : 0 < δ)
    {L : ℝ} (hL : 0 < L) (hLip : ∀ k, 1 ≤ k → localLip f x k ≤ L) (k : ℕ) :
    min (t 0) (δ / (Real.sqrt 3 * L)) ≤ t k := by
  rcases k with _ | k
  · exact min_le_left _ _
  · exact (min_le_min_right _ (le_mul_of_one_le_left ht0.le
      (one_le_sqrt_two_thirds_add hθ0))).trans
      (extAdGD2_step_invariant h ht0 (by linarith) hδ hL hLip (k + 1)
        (Nat.succ_le_succ (Nat.zero_le k))).1
/-- **Lemma 9 (`\label{positive2}`, general $\theta_0 \geq 0$ form for Theorems 4 and 5):**
For any initial ratio $\theta_0 \geq 0$, every stepsize $t_k$ along an `IsExtAdGD2` trajectory
satisfies $t_k \geq \min\{\sqrt{\frac{2}{3}} t_0, \frac{\delta}{\sqrt{3} L}\} > 0$. -/
theorem extAdGD2_step_ge_min {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ)
    {L : ℝ} (hL : 0 < L) (hLip : ∀ k, 1 ≤ k → localLip f x k ≤ L) (k : ℕ) :
    min (Real.sqrt (2 / 3) * t 0) (δ / (Real.sqrt 3 * L)) ≤ t k := by
  rcases k with _ | k
  · exact (min_le_left _ _).trans
      (mul_le_of_le_one_left ht0.le (Real.sqrt_le_one.mpr (by norm_num)))
  · exact (min_le_min_right _
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) ht0.le)).trans
      (extAdGD2_step_invariant h ht0 hθ0 hδ hL hLip (k + 1)
        (Nat.succ_le_succ (Nat.zero_le k))).1
/-! ### Section 2 AdGD-2 positivity and 1D counterexample for $0 < \theta_0 < 1/3$ -/
private theorem adgd2Step_pos {t_prev θ_prev : ℝ} (ht : 0 < t_prev) (hθ : 0 ≤ θ_prev) (L_k : ℝ) :
    0 < adgd2Step t_prev θ_prev L_k := by
  rw [adgd2Step_def]; have h1 : 0 < Real.sqrt (2 / 3 + θ_prev) * t_prev := by positivity
  split_ifs with hpos <;>
    [exact h1; (push Not at hpos; rw [posPart_of_nonneg hpos.le]; exact lt_min h1 (by positivity))]
namespace IsAdGD2
private theorem step_pos_and_theta_nonneg {f : E → ℝ} {x : ℕ → E} {t θ : ℕ → ℝ}
    (h : IsAdGD2 f x t θ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) : ∀ k : ℕ, 0 < t k ∧ 0 ≤ θ k
  | 0 => ⟨ht0, hθ0⟩
  | k + 1 => by
    obtain ⟨htk, hθk⟩ := h.step_pos_and_theta_nonneg ht0 hθ0 k
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have htk1 : 0 < t (k + 1) := by
      rw [(isAdGD2_iff.mp h).2.2 (k + 1) hk1]; exact adgd2Step_pos htk hθk (localLip f x (k + 1))
    exact ⟨htk1, by rw [(isAdGD2_iff.mp h).2.1.apply hk1]; exact div_nonneg htk1.le htk.le⟩
/-- Positivity of $t_k > 0$ along an `IsAdGD2` trajectory with $t_0 > 0$ and $\theta_0 \geq 0$. -/
theorem step_pos {f : E → ℝ} {x : ℕ → E} {t θ : ℕ → ℝ}
    (h : IsAdGD2 f x t θ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (k : ℕ) :
    0 < t k := (h.step_pos_and_theta_nonneg ht0 hθ0 k).1
theorem theta_nonneg {f : E → ℝ} {x : ℕ → E} {t θ : ℕ → ℝ}
    (h : IsAdGD2 f x t θ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (k : ℕ) :
    0 ≤ θ k := (h.step_pos_and_theta_nonneg ht0 hθ0 k).2
end IsAdGD2
private def adgd2TrajState (f : ℝ → ℝ) (x₀ t₀ θ₀ : ℝ) : ℕ → ℝ × ℝ × ℝ × ℝ
  | 0 => (x₀, x₀, t₀, θ₀)
  | k + 1 =>
    let s := adgd2TrajState f x₀ t₀ θ₀ k; let xk1 := s.1 - s.2.2.1 • gradient f s.1
    let tk1 := adgd2Step s.2.2.1 s.2.2.2 (‖gradient f xk1 - gradient f s.1‖ / ‖xk1 - s.1‖)
    (xk1, s.1, tk1, tk1 / s.2.2.1)
/-- **Counterexample to unguarded Eq. (34) when $0 < \theta_0 < 1/3$:**
On $E = \mathbb{R}$ with $f(x) = \frac{1}{2} x^2$ ($L = 1$, $x^* = 0$), $\delta = 1/2 \in (0, 1)$,
$\gamma_k = 0$, $x^0 = 1$, $t_0 = 1/10$, and $\theta_0 = 1/6 \in (0, 1/3)$, the AdGD-2 trajectory
satisfies `IsExtAdGD2` and has $t_1 = \sqrt{5/6} \cdot \frac{1}{10} <
\min\{t_0, \frac{\delta}{\sqrt{3} L}\} = \frac{1}{10}$. -/
theorem extAdGD2_minstep_counterexample_of_theta0_lt_one_third :
    ∃ (f : ℝ → ℝ) (x t θ γ : ℕ → ℝ) (δ : ℝ) (xStar : ℝ) (L : ℝ≥0),
      ConvexOn ℝ univ f ∧ Differentiable ℝ f ∧ IsMinOn f univ xStar ∧
      0 < (L : ℝ) ∧ LipschitzWith L (gradient f) ∧
      IsExtAdGD2 f x t θ γ δ ∧ 0 < t 0 ∧ 0 < θ 0 ∧ θ 0 < 1 / 3 ∧ δ ∈ Ioo 0 1 ∧
      (∀ k, γ k = 0) ∧ t 1 < min (t 0) (δ / (Real.sqrt 3 * (L : ℝ))) := by
  let f : ℝ → ℝ := fun z ↦ (1 / 2) * z ^ 2
  have hgrad : ∀ z : ℝ, HasGradientAt f z z := fun z ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have h1 : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * z) z := by simpa using (hasDerivAt_pow 2 z)
    have h2 : HasDerivAt f z z := by convert h1.const_mul (1 / 2 : ℝ) using 1; ring
    refine h2.hasFDerivAt.congr_fderiv ?_
    ext; simp [innerSL_apply_apply]
  have hdiff : Differentiable ℝ f := fun z ↦ (hgrad z).differentiableAt
  have hconv : ConvexOn ℝ univ f := by
    rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ (fun z _ ↦ hgrad z)]
    intro a _ b _; rw [Real.inner_apply, ← sq]; positivity
  have hmin : IsMinOn f univ (0 : ℝ) := fun z _ ↦ by
    change (1 / 2 : ℝ) * 0 ^ 2 ≤ (1 / 2 : ℝ) * z ^ 2
    rw [zero_pow two_ne_zero, mul_zero]; positivity
  have hlip : LipschitzWith 1 (gradient f) := by
    rw [show gradient f = id by ext z; exact (hgrad z).gradient]; exact LipschitzWith.id
  let state := adgd2TrajState f 1 (1 / 10) (1 / 6)
  let x : ℕ → ℝ := fun k ↦ (state k).1; let t : ℕ → ℝ := fun k ↦ (state k).2.2.1
  let θ : ℕ → ℝ := fun k ↦ (state k).2.2.2
  have hadgd2 : IsAdGD2 f x t θ := by
    rw [isAdGD2_iff]
    refine ⟨isGDStep_iff.mpr fun _ ↦ rfl, isStepRatio_iff.mpr fun k _ ↦ ?_, fun k _ ↦ ?_⟩
    · rcases k with _ | k <;> [omega; rfl]
    · rcases k with _ | k <;> [omega; (rw [Nat.add_sub_cancel, localLip_def]; rfl)]
  have ht0 : 0 < t 0 := by change (0 : ℝ) < 1 / 10; norm_num
  have hθ0_pos : 0 < θ 0 := by change (0 : ℝ) < 1 / 6; norm_num
  have hθ0_lt : θ 0 < 1 / 3 := by change (1 / 6 : ℝ) < 1 / 3; norm_num
  have hext : IsExtAdGD2 f x t θ (fun _ ↦ 0) (1 / 2) :=
    hadgd2.isExtAdGD2 (hadgd2.step_pos ht0 hθ0_pos.le) (by norm_num)
  refine ⟨f, x, t, θ, fun _ ↦ 0, 1 / 2, 0, 1, hconv, hdiff, hmin, by norm_num, hlip, hext,
    ht0, hθ0_pos, hθ0_lt, ⟨by norm_num, by norm_num⟩, fun _ ↦ rfl, ?_⟩
  have hL1_le : localLip f x 1 ≤ ((1 : ℝ≥0) : ℝ) :=
    localLip_le_of_lipschitzOnWith hlip.lipschitzOnWith (mem_univ _) (mem_univ _)
  have hbranch : 2 * (t 0) ^ 2 * (localLip f x 1) ^ 2 - 1 ≤ 0 := by
    rw [NNReal.coe_one] at hL1_le; have hsq : (localLip f x 1) ^ 2 ≤ 1 := by
      nlinarith [localLip_nonneg f x 1]
    change 2 * (1 / 10 : ℝ) ^ 2 * (localLip f x 1) ^ 2 - 1 ≤ 0; linarith
  have ht1 : t 1 = Real.sqrt (5 / 6) * (1 / 10) := by
    rw [(isAdGD2_iff.mp hadgd2).2.2 1 le_rfl, adgd2Step_of_nonpos hbranch]
    change Real.sqrt (2 / 3 + 1 / 6) * (1 / 10) = Real.sqrt (5 / 6) * (1 / 10); norm_num
  have ht1_lt_t0 : t 1 < t 0 := by
    rw [ht1]; change Real.sqrt (5 / 6) * (1 / 10) < 1 / 10
    have : Real.sqrt (5 / 6) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hdiv : (1 / 10 : ℝ) < (1 / 2 : ℝ) / (Real.sqrt 3 * ((1 : ℝ≥0) : ℝ)) := by
    rw [NNReal.coe_one, mul_one, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    linarith [(Real.sqrt_lt' (by norm_num : (0 : ℝ) < 5)).mpr (by norm_num : (3 : ℝ) < 5 ^ 2)]
  exact lt_min ht1_lt_t0 (ht1_lt_t0.trans hdiv)

/-! ### Global Convergence of Extended AdGD-2 (Theorems 4 & 5) and AdGD-2 (Theorem 2) -/

private theorem extAdGD2_smooth_lyapunov_step_le {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ)
    {xStar : E} (hmin : IsMinOn f univ xStar) {R : ℝ} {L : ℝ≥0} (hL : 0 < (L : ℝ))
    (hlip : LipschitzOnWith L (gradient f) (closedBall xStar R))
    {k : ℕ} (hk : 1 ≤ k) (hxk : x k ∈ closedBall xStar R) (hγ : 0 ≤ γ k) :
    ‖x (k + 1) - xStar‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2 +
        t k * (2 + 3 * θ k) * (f (x k) - f xStar) + (t k / (L : ℝ)) * ‖gradient f (x k)‖ ^ 2 ≤
      ‖x k - xStar‖ ^ 2 + ‖x k - x (k - 1)‖ ^ 2 +
        3 * t k * θ k * (f (x (k - 1)) - f xStar) + γ k := by
  have htk : 0 ≤ t k := h.step_nonneg ht0 hθ0 hδ k
  have hcoco := sub_sub_inner_gradient_ge_on_closedBall_of_isMinOn hconv hdiff hmin hL hlip hxk
  have hinner : f (x k) - f xStar + 1 / (2 * (L : ℝ)) * ‖gradient f (x k)‖ ^ 2 ≤
      ⟪gradient f (x k), x k - xStar⟫ := by rw [← neg_sub xStar (x k), inner_neg_right]; linarith
  have hexp := norm_gdStep_sub_sq_eq f (x k) xStar (t k); rw [gdStep_def, ← h.gdStep.step k] at hexp
  have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 2 * t k)
  have hhalve : 2 * t k * (1 / (2 * (L : ℝ)) * ‖gradient f (x k)‖ ^ 2) =
      (t k / (L : ℝ)) * ‖gradient f (x k)‖ ^ 2 := by ring
  linarith [extAdGD2_norm_succ_sub_sq_le hconv hdiff h ht0 hθ0 hδ hk hγ,
    h.gdStep.norm_succ_sub_sq k]
private theorem sum_Icc_one_eq_sum_range (u : ℕ → ℝ) :
    ∀ k : ℕ, ∑ i ∈ Finset.Icc 1 k, u i = ∑ i ∈ Finset.range k, u (i + 1)
  | 0 => by simp
  | k + 1 => by
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot, sum_Icc_one_eq_sum_range u k, Finset.sum_range_succ, add_comm]
private theorem sum_Icc_one_le_tsum_succ {γ : ℕ → ℝ} (hγ_nonneg : ∀ k, 0 ≤ γ k)
    (hγ_sum : Summable γ) (k : ℕ) : ∑ i ∈ Finset.Icc 1 k, γ i ≤ ∑' i : ℕ, γ (i + 1) := by
  rw [sum_Icc_one_eq_sum_range γ k]
  exact (hγ_sum.comp_injective (add_left_injective 1)).sum_le_tsum (Finset.range k)
    (fun i _ ↦ hγ_nonneg (i + 1))
private theorem extAdGD2_mem_closedBall_tsum {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ)
    {xStar : E} (hmin : IsMinOn f univ xStar) (hγ_nonneg : ∀ k, 0 ≤ γ k) (hγ_sum : Summable γ)
    (k : ℕ) :
    x k ∈ closedBall xStar (extAdGD2Radius f (x 0) xStar (t 0) (θ 0) (∑' i : ℕ, γ (i + 1))) :=
  extAdGD2_mem_closedBall hconv hdiff h ht0 hθ0 hδ hmin hγ_nonneg
    (tsum_nonneg fun i ↦ hγ_nonneg (i + 1)) (sum_Icc_one_le_tsum_succ hγ_nonneg hγ_sum) k

/-- **Partial-sum gradient bound in Theorem 5 (Appendix B, line 944):**
$\sum_{i=1}^k \frac{t_i}{L} \|\nabla f(x^i)\|^2 \leq R^2$. -/
theorem extAdGD2_sum_step_div_mul_norm_gradient_sq_le {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ)
    {xStar : E} (hmin : IsMinOn f univ xStar) (hγ_nonneg : ∀ k, 0 ≤ γ k) (hγ_sum : Summable γ)
    {L : ℝ≥0} (hL : 0 < (L : ℝ)) (hlip : LipschitzOnWith L (gradient f)
      (closedBall xStar (extAdGD2Radius f (x 0) xStar (t 0) (θ 0) (∑' i : ℕ, γ (i + 1)))))
    (k : ℕ) : ∑ i ∈ Finset.Icc 1 k, (t i / (L : ℝ)) * ‖gradient f (x i)‖ ^ 2 ≤
      extAdGD2RadiusSq f (x 0) xStar (t 0) (θ 0) (∑' i : ℕ, γ (i + 1)) := by
  have hmem := extAdGD2_mem_closedBall_tsum hconv hdiff h ht0 hθ0 hδ hmin hγ_nonneg hγ_sum
  have hmin_le : ∀ z : E, f xStar ≤ f z := fun z ↦ hmin (mem_univ z)
  rcases k with _ | k
  · simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty]
    dsimp [extAdGD2RadiusSq]
    have h1 : 0 ≤ 3 * t 0 * θ 0 * (f (x 0) - f xStar) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (hmin_le (x 0)))
    have h2 : 0 ≤ 2 * (t 0) ^ 2 * ‖gradient f (x 0)‖ ^ 2 := by positivity
    have h3 : 0 ≤ ∑' i : ℕ, γ (i + 1) := tsum_nonneg fun i ↦ hγ_nonneg (i + 1)
    linarith [sq_nonneg ‖x 0 - xStar‖]
  · have hm := extAdGD2_telescope_aux f x t θ γ
      (fun i ↦ (t i / (L : ℝ)) * ‖gradient f (x i)‖ ^ 2) xStar
      (Nat.succ_le_succ (Nat.zero_le k)) fun i hi ↦
        extAdGD2_smooth_lyapunov_step_le hconv hdiff h ht0 hθ0 hδ hmin hL hlip
          (Finset.mem_Icc.mp hi).1 (hmem i) (hγ_nonneg i)
    have hbase := extAdGD2_base_step_le_radiusSq hconv hdiff h ht0 hθ0 hδ (hmin_le (x 0))
    have hsum : 0 ≤ ∑ i ∈ Finset.Icc 1 (k + 1),
        extAdGD2CoeffC t θ (k + 1) i * (f (x i) - f xStar) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (extAdGD2CoeffC_nonneg h ht0 hθ0 hδ (k + 1) i)
        (sub_nonneg.mpr (hmin_le (x i)))
    dsimp [extAdGD2RadiusSq]; linarith [sum_Icc_one_le_tsum_succ hγ_nonneg hγ_sum (k + 1),
      sq_nonneg ‖x (k + 2) - xStar‖, sq_nonneg ‖x (k + 2) - x (k + 1)‖]
/-- **Gradient norm convergence $\lim_{k \to \infty} \|\nabla f(x^k)\| = 0$ (line 953).** -/
theorem extAdGD2_tendsto_norm_gradient_zero [FiniteDimensional ℝ E] {f : E → ℝ}
    (hconv : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hlip : LocallyLipschitz (gradient f)) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : δ ∈ Ioo 0 1)
    {xStar : E} (hmin : IsMinOn f univ xStar) (hγ_nonneg : ∀ k, 0 ≤ γ k) (hγ_sum : Summable γ) :
    Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  let R : ℝ := extAdGD2Radius f (x 0) xStar (t 0) (θ 0) (∑' i : ℕ, γ (i + 1))
  have hmem := extAdGD2_mem_closedBall_tsum hconv hdiff h ht0 hθ0 hδ.1 hmin hγ_nonneg hγ_sum
  obtain ⟨L, hLpos, hLipOn⟩ := exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact hlip
    (isCompact_closedBall xStar R)
  have hLip_k : ∀ k, 1 ≤ k → localLip f x k ≤ (L : ℝ) := fun k _ ↦
    localLip_le_of_lipschitzOnWith hLipOn (hmem k) (hmem (k - 1))
  let g : ℕ → ℝ := fun i ↦ (t (i + 1) / (L : ℝ)) * ‖gradient f (x (i + 1))‖ ^ 2
  have hg_nonneg : ∀ i, 0 ≤ g i := fun i ↦
    mul_nonneg (div_nonneg (h.step_nonneg ht0 hθ0 hδ.1 (i + 1)) hLpos.le) (sq_nonneg _)
  have hg_sum_le : ∀ k, ∑ i ∈ Finset.range k, g i ≤
      extAdGD2RadiusSq f (x 0) xStar (t 0) (θ 0) (∑' i : ℕ, γ (i + 1)) := fun k ↦ by
    rw [← sum_Icc_one_eq_sum_range (fun i ↦ (t i / (L : ℝ)) * ‖gradient f (x i)‖ ^ 2) k]
    exact extAdGD2_sum_step_div_mul_norm_gradient_sq_le hconv hdiff h ht0 hθ0 hδ.1 hmin
      hγ_nonneg hγ_sum hLpos hLipOn k
  have hterm_tendsto : Tendsto (fun k ↦ (t k / (L : ℝ)) * ‖gradient f (x k)‖ ^ 2) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp
      (summable_of_sum_range_le hg_nonneg hg_sum_le).tendsto_atTop_zero
  let τ : ℝ := min (Real.sqrt (2 / 3) * t 0) (δ / (Real.sqrt 3 * (L : ℝ)))
  have hτ_pos : 0 < τ := lt_min (by positivity) (div_pos hδ.1 (by positivity))
  have hτ_le : ∀ k, τ ≤ t k := extAdGD2_step_ge_min h ht0 hθ0 hδ.1 hLpos hLip_k
  have hsq_le : ∀ k, ‖gradient f (x k)‖ ^ 2 ≤
      ((L : ℝ) / τ) * ((t k / (L : ℝ)) * ‖gradient f (x k)‖ ^ 2) := fun k ↦ by
    have h2 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hτ_le k) hLpos.le) (sq_nonneg ‖gradient f (x k)‖)
    have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg hLpos.le hτ_pos.le)
    have hcancel : ((L : ℝ) / τ) * ((τ / (L : ℝ)) * ‖gradient f (x k)‖ ^ 2) =
        ‖gradient f (x k)‖ ^ 2 := by
      have : (L : ℝ) ≠ 0 := hLpos.ne'; have : τ ≠ 0 := hτ_pos.ne'; field_simp
    linarith
  have hsq_tendsto : Tendsto (fun k ↦ ‖gradient f (x k)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hterm_tendsto.const_mul ((L : ℝ) / τ)) (fun k ↦ sq_nonneg _) hsq_le
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem eq_of_mapClusterPt_of_tendsto_comp {x : ℕ → E} {y : E}
    (hy : MapClusterPt y atTop x) {φ : E → ℝ} (hφ : ContinuousAt φ y) {L : ℝ}
    (hL : Tendsto (fun k ↦ φ (x k)) atTop (𝓝 L)) : φ y = L := by
  refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_); rw [zero_add]
  have hfreq : ∃ᶠ k in atTop, dist (φ (x k)) (φ y) < ε / 2 :=
    hy.frequently (hφ (Metric.ball_mem_nhds (φ y) (half_pos hε)))
  have hev : ∀ᶠ k in atTop, dist (φ (x k)) L < ε / 2 :=
    hL.eventually (Metric.ball_mem_nhds L (half_pos hε))
  obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually hev).exists
  exact ((dist_triangle_left (φ y) L (φ (x k))).trans (add_lt_add hk1 hk2).le).trans (by linarith)

/-- **Theorem 4 (`\label{wadgd}`, Section 3.2, lines 484–488) and Theorem 5 (`\label{swadgd}`,
Appendix B, lines 918–958):**
Along any `IsExtAdGD2` trajectory, $\{x^k\}$ is bounded, every accumulation point $\bar{x}$ is a
global minimizer of $f$, and at least one such accumulation point exists. -/
theorem extAdGD2_isBounded_and_isMinOn_of_mapClusterPt [FiniteDimensional ℝ E] {f : E → ℝ}
    (hconv : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hlip : LocallyLipschitz (gradient f)) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : δ ∈ Ioo 0 1)
    {xStar : E} (hmin : IsMinOn f univ xStar) (hγ_nonneg : ∀ k, 0 ≤ γ k) (hγ_sum : Summable γ) :
    Bornology.IsBounded (Set.range x) ∧
      (∀ xBar : E, MapClusterPt xBar atTop x → IsMinOn f univ xBar) ∧
      ∃ xBar : E, MapClusterPt xBar atTop x ∧ IsMinOn f univ xBar := by
  let S : ℝ := ∑' i : ℕ, γ (i + 1); let R : ℝ := extAdGD2Radius f (x 0) xStar (t 0) (θ 0) S
  have hbdd := extAdGD2_isBounded hconv hdiff h ht0 hθ0 hδ.1 hmin hγ_nonneg
    (tsum_nonneg fun i ↦ hγ_nonneg (i + 1)) (sum_Icc_one_le_tsum_succ hγ_nonneg hγ_sum)
  have hgrad_zero := extAdGD2_tendsto_norm_gradient_zero hconv hdiff hlip h ht0 hθ0 hδ
    hmin hγ_nonneg hγ_sum
  have hall : ∀ xBar : E, MapClusterPt xBar atTop x → IsMinOn f univ xBar := fun xBar hclust ↦ by
    have hcont : Continuous (fun z : E ↦ ‖gradient f z‖) := continuous_norm.comp hlip.continuous
    have hnorm_eq := eq_of_mapClusterPt_of_tendsto_comp hclust hcont.continuousAt hgrad_zero
    exact (isMinOn_iff_gradient_eq_zero_of_convexOn hconv
      (fun z ↦ (hdiff z).hasGradientAt) xBar).mpr (norm_eq_zero.mp hnorm_eq)
  have hmem : ∀ᶠ k in atTop, x k ∈ closedBall xStar R :=
    Eventually.of_forall (extAdGD2_mem_closedBall_tsum hconv hdiff h ht0 hθ0 hδ.1 hmin
      hγ_nonneg hγ_sum)
  obtain ⟨xBar, _, hclust⟩ :=
    (isCompact_closedBall xStar R).exists_mapClusterPt (tendsto_principal.mpr hmem)
  exact ⟨hbdd, hall, xBar, hclust, hall xBar hclust⟩
private theorem tendsto_of_quasiFejer {v γ : ℕ → ℝ} (hv : ∀ k, 1 ≤ k → 0 ≤ v k)
    (hstep : ∀ k, 1 ≤ k → v (k + 1) ≤ v k + γ k) (hγ_nonneg : ∀ k, 0 ≤ γ k)
    (hγ_sum : Summable γ) : ∃ L : ℝ, Tendsto v atTop (𝓝 L) := by
  let w : ℕ → ℝ := fun k ↦ v (k + 1) - ∑ i ∈ Finset.range (k + 1), γ i
  have hw_anti : Antitone w := antitone_nat_of_succ_le fun k ↦ by
    dsimp [w]; rw [Finset.sum_range_succ (f := γ) (k + 1)]
    linarith [hstep (k + 1) (Nat.succ_le_succ (Nat.zero_le k))]
  have hw_bdd : BddBelow (Set.range w) := by
    refine ⟨-(∑' i : ℕ, γ i), ?_⟩; rintro _ ⟨k, rfl⟩; dsimp [w]
    linarith [hv (k + 1) (Nat.succ_le_succ (Nat.zero_le k)),
      hγ_sum.sum_le_tsum (Finset.range (k + 1)) (fun i _ ↦ hγ_nonneg i)]
  have hw_tendsto : Tendsto w atTop (𝓝 (⨅ k, w k)) := tendsto_atTop_ciInf hw_anti hw_bdd
  have hsum_tendsto : Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1), γ i) atTop (𝓝 (∑' i, γ i)) :=
    hγ_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hv_succ : Tendsto (fun k ↦ v (k + 1)) atTop (𝓝 ((⨅ k, w k) + ∑' i, γ i)) := by
    simpa [w] using hw_tendsto.add hsum_tendsto
  exact ⟨(⨅ k, w k) + ∑' i, γ i, (tendsto_add_atTop_iff_nat 1).mp hv_succ⟩
/-- **Full iterate convergence for Extended AdGD-2 (`IsExtAdGD2`):**
Under the hypotheses of Theorem 4 / Theorem 5, the entire sequence $\{x^k\}$ converges to a global
minimizer $\bar{x}$ of $f$. -/
theorem extAdGD2_exists_isMinOn_tendsto [FiniteDimensional ℝ E] {f : E → ℝ}
    (hconv : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hlip : LocallyLipschitz (gradient f)) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : δ ∈ Ioo 0 1)
    {xStar : E} (hmin : IsMinOn f univ xStar) (hγ_nonneg : ∀ k, 0 ≤ γ k) (hγ_sum : Summable γ) :
    ∃ xBar : E, IsMinOn f univ xBar ∧ Tendsto x atTop (𝓝 xBar) := by
  obtain ⟨_, hall, xBar, hclust_xBar, hmin_xBar⟩ :=
    extAdGD2_isBounded_and_isMinOn_of_mapClusterPt hconv hdiff hlip h ht0 hθ0 hδ
      hmin hγ_nonneg hγ_sum
  let V : E → ℕ → ℝ := fun z k ↦
    ‖x k - z‖ ^ 2 + ‖x k - x (k - 1)‖ ^ 2 + 3 * t k * θ k * (f (x (k - 1)) - f z)
  have hV_conv : ∀ z : E, IsMinOn f univ z → ∃ L : ℝ, Tendsto (V z) atTop (𝓝 L) := fun z hz ↦ by
    refine tendsto_of_quasiFejer (fun k _ ↦ ?_) (fun k hk ↦ ?_) hγ_nonneg hγ_sum
    · dsimp [V]
      have h3 : 0 ≤ 3 * t k * θ k * (f (x (k - 1)) - f z) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (h.step_nonneg ht0 hθ0 hδ.1 k))
          (h.theta_nonneg ht0 hθ0 hδ.1 k)) (sub_nonneg.mpr (hz (mem_univ _)))
      linarith [sq_nonneg ‖x k - z‖, sq_nonneg ‖x k - x (k - 1)‖]
    · dsimp [V]
      have hlyap := extAdGD2_lyapunov_step_le hconv hdiff h ht0 hθ0 hδ.1 z hk (hγ_nonneg k)
      have hθ_succ := h.three_mul_theta_le ht0 hθ0 hδ.1
        (k := k + 1) (Nat.succ_le_succ (Nat.zero_le k))
      simp only [Nat.add_sub_cancel] at hθ_succ
      linarith [mul_le_mul_of_nonneg_right hθ_succ (sub_nonneg.mpr (hz (mem_univ (x k))))]
  let R : ℝ := extAdGD2Radius f (x 0) xStar (t 0) (θ 0) (∑' i : ℕ, γ (i + 1))
  have hmem : ∀ᶠ k in atTop, x k ∈ closedBall xStar R :=
    Eventually.of_forall (extAdGD2_mem_closedBall_tsum hconv hdiff h ht0 hθ0 hδ.1 hmin
      hγ_nonneg hγ_sum)
  refine ⟨xBar, hmin_xBar,
    (isCompact_closedBall xStar R).tendsto_nhds_of_unique_mapClusterPt hmem fun y _ hclust_y ↦ ?_⟩
  have hmin_y : IsMinOn f univ y := hall y hclust_y
  have hfy : f y = f xBar := le_antisymm (hmin_y (mem_univ xBar)) (hmin_xBar (mem_univ y))
  obtain ⟨L₁, hL₁⟩ := hV_conv y hmin_y; obtain ⟨L₂, hL₂⟩ := hV_conv xBar hmin_xBar
  have hdiff_tendsto :
      Tendsto (fun k ↦ ‖x k - y‖ ^ 2 - ‖x k - xBar‖ ^ 2) atTop (𝓝 (L₁ - L₂)) := by
    have heq : (fun k ↦ ‖x k - y‖ ^ 2 - ‖x k - xBar‖ ^ 2) = fun k ↦ V y k - V xBar k := by
      ext k; dsimp [V]; rw [hfy]; ring
    rw [heq]; exact hL₁.sub hL₂
  let φ : E → ℝ := fun z ↦ ‖z - y‖ ^ 2 - ‖z - xBar‖ ^ 2
  have hφ_cont : Continuous φ :=
    ((continuous_id.sub continuous_const).norm.pow 2).sub
      ((continuous_id.sub continuous_const).norm.pow 2)
  have hL_eq1 := eq_of_mapClusterPt_of_tendsto_comp hclust_y hφ_cont.continuousAt hdiff_tendsto
  have hL_eq2 := eq_of_mapClusterPt_of_tendsto_comp hclust_xBar hφ_cont.continuousAt hdiff_tendsto
  have hnorm_sq_zero : ‖y - xBar‖ ^ 2 = 0 := by
    dsimp [φ] at hL_eq1 hL_eq2; rw [sub_self, norm_zero] at hL_eq1 hL_eq2
    rw [norm_sub_rev xBar y] at hL_eq2; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq_zero))
/-- **Section 2 Theorem 2 (`\label{adgd2}`, Theorem 2 in Malitsky–Mishchenko [7], lines 190–193):**
Any sequence $\{x^k\}$ generated by **AdGD-2** (`IsAdGD2 f x t θ`) with $t_0 > 0$ and
$\theta_0 \geq 0$ converges to a global minimizer $\bar{x}$ of $f$. -/
theorem adgd2_exists_isMinOn_tendsto [FiniteDimensional ℝ E] {f : E → ℝ}
    (hconv : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hlip : LocallyLipschitz (gradient f)) {x : ℕ → E} {t θ : ℕ → ℝ}
    (h : IsAdGD2 f x t θ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0)
    (hsol : ∃ xStar : E, IsMinOn f univ xStar) :
    ∃ xBar : E, IsMinOn f univ xBar ∧ Tendsto x atTop (𝓝 xBar) := by
  obtain ⟨xStar, hmin⟩ := hsol
  have hext : IsExtAdGD2 f x t θ (fun _ ↦ 0) (1 / 2) :=
    h.isExtAdGD2 (h.step_pos ht0 hθ0) (by norm_num)
  exact extAdGD2_exists_isMinOn_tendsto hconv hdiff hlip hext ht0 hθ0
    ⟨by norm_num, by norm_num⟩ hmin (fun _ ↦ le_rfl) summable_zero
end Papers.arxiv_2607_12478
