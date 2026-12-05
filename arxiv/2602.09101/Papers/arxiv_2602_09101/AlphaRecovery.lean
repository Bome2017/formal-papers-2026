module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Heredia, "From Adam to Adam-Like
   Lagrangians: Second-Order Nonlocal Dynamics", arXiv:2602.09101 (v1),
   https://arxiv.org/abs/2602.09101. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09101.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kernel Moments and Small-Step First-Order Recovery (Proposition 2)

Improper/truncated moments of `firstOrderKernel` and `secondOrderKernel`, moment-tail bounds,
causal-convolution Taylor comparisons, ratio perturbation bounds, and Proposition 2.

## Main declarations
- **Moments & tails**: `firstOrderKernel_nonneg`, `integral_firstOrderKernel_Ioi`,
  `integral_mul_firstOrderKernel_Ioi`, `integral_sq_mul_firstOrderKernel_Ioi`,
  `integral_secondOrderKernel_Ioi`, `integral_mul_secondOrderKernel_Ioi`,
  `integral_sq_mul_secondOrderKernel_Ioi`, `integral_firstOrderKernel_interval`,
  `integral_firstOrderKernel_le_one`, `integral_sq_mul_abs_secondOrderKernel_le`,
  `abs_integral_firstOrderKernel_sub_one_le`, `abs_integral_secondOrderKernel_sub_one_le`,
  `abs_integral_mul_firstOrderKernel_sub_inv_le`, `abs_integral_mul_secondOrderKernel_sub_inv_le`.
- **Taylor, convolution & ratio**: `norm_derivWithin_le_of_contDiffOn_two`,
  `norm_firstOrder_sub_secondOrder_conv_le`, `adamEps_ge_of_lr_le`, `adamEta_nonneg_of_lr_le`,
  `adamEta_le_of_lr_le`, `firstOrderMoment2_nonneg`, `norm_firstOrderMoment1_le`,
  `norm_normalized_ratio_sub_le`, `alpha_recovery_uniform`, `prop_alpha_recovery`.

## Source correspondence
`iclr_conference.tex` (`arXiv:2602.09101v1`), lines 410–639.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2602_09101
open Filter MeasureTheory Optimization Real Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Laplace and Oscillatory Improper Integral Infrastructure -/
private def HasMoments3 (H : ℝ → ℝ) (m₀ m₁ m₂ : ℝ) : Prop :=
  (IntegrableOn H (Ioi 0) ∧ ∫ τ in Ioi 0, H τ = m₀) ∧
    (IntegrableOn (fun τ ↦ τ * H τ) (Ioi 0) ∧ ∫ τ in Ioi 0, τ * H τ = m₁) ∧
    (IntegrableOn (fun τ ↦ τ ^ 2 * H τ) (Ioi 0) ∧ ∫ τ in Ioi 0, τ ^ 2 * H τ = m₂)
private lemma HasMoments3.int_abs2 {H : ℝ → ℝ} {m₀ m₁ m₂ : ℝ} (hm : HasMoments3 H m₀ m₁ m₂) :
    IntegrableOn (fun τ ↦ τ ^ 2 * |H τ|) (Ioi 0) :=
  IntegrableOn.congr_fun hm.2.2.1.norm
    (fun _ _ ↦ by rw [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]) measurableSet_Ioi
private lemma HasMoments3.scale {H g : ℝ → ℝ} {c m₀ m₁ m₂ : ℝ} (hH : ∀ τ, H τ = c * g τ)
    (hg : HasMoments3 g m₀ m₁ m₂) : HasMoments3 H (c * m₀) (c * m₁) (c * m₂) := by
  have e0 : H = fun τ ↦ c * g τ := funext hH
  have e1 : (fun τ ↦ τ * H τ) = fun τ ↦ c * (τ * g τ) := by ext τ; rw [hH]; ring
  have e2 : (fun τ ↦ τ ^ 2 * H τ) = fun τ ↦ c * (τ ^ 2 * g τ) := by ext τ; rw [hH]; ring
  exact ⟨⟨e0 ▸ hg.1.1.const_mul c, by rw [e0, MeasureTheory.integral_const_mul, hg.1.2]⟩,
    ⟨e1 ▸ hg.2.1.1.const_mul c, by rw [e1, MeasureTheory.integral_const_mul, hg.2.1.2]⟩,
    ⟨e2 ▸ hg.2.2.1.const_mul c, by rw [e2, MeasureTheory.integral_const_mul, hg.2.2.2]⟩⟩
private lemma HasMoments3.sub {g₁ g₂ : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (h₁ : HasMoments3 g₁ a₀ a₁ a₂) (h₂ : HasMoments3 g₂ b₀ b₁ b₂) :
    HasMoments3 (fun τ ↦ g₁ τ - g₂ τ) (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) := by
  have e1 : (fun τ ↦ τ * (g₁ τ - g₂ τ)) = fun τ ↦ τ * g₁ τ - τ * g₂ τ := by ext; ring
  have e2 : (fun τ ↦ τ ^ 2 * (g₁ τ - g₂ τ)) = fun τ ↦ τ ^ 2 * g₁ τ - τ ^ 2 * g₂ τ := by ext; ring
  exact ⟨⟨h₁.1.1.sub h₂.1.1, by rw [MeasureTheory.integral_sub h₁.1.1 h₂.1.1, h₁.1.2, h₂.1.2]⟩,
    ⟨e1 ▸ h₁.2.1.1.sub h₂.2.1.1, by rw [e1, MeasureTheory.integral_sub h₁.2.1.1 h₂.2.1.1,
      h₁.2.1.2, h₂.2.1.2]⟩, ⟨e2 ▸ h₁.2.2.1.sub h₂.2.2.1,
      by rw [e2, MeasureTheory.integral_sub h₁.2.2.1 h₂.2.2.1, h₁.2.2.2, h₂.2.2.2]⟩⟩
private lemma tendsto_pow_exp {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun τ ↦ τ ^ k * exp (-c * τ)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (Tendsto.const_mul_atTop hc tendsto_id)).const_mul (c⁻¹ ^ k)
  rw [mul_zero] at h; refine h.congr fun τ ↦ ?_; dsimp only [Function.comp_def, id_eq]
  rw [← mul_assoc, ← mul_pow, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, neg_mul]
private def polyExp (c a₀ a₁ a₂ a₃ τ : ℝ) : ℝ :=
  (a₀ + a₁ * τ + a₂ * τ ^ 2 + a₃ * τ ^ 3) * exp (-c * τ)
private lemma polyExp_Ioi {c a₀ a₁ a₂ a₃ : ℝ} {f : ℝ → ℝ} (hc : 0 < c)
    (hf : ∀ τ, polyExp c (a₁ - c * a₀) (2 * a₂ - c * a₁) (3 * a₃ - c * a₂) (-c * a₃) τ = f τ)
    (hnn : ∀ τ ∈ Ioi (0 : ℝ), 0 ≤ f τ) : IntegrableOn f (Ioi 0) ∧ ∫ τ in Ioi 0, f τ = -a₀ := by
  have hd : ∀ τ ∈ Ici (0 : ℝ), HasDerivAt (polyExp c a₀ a₁ a₂ a₃) (f τ) τ := fun τ _ ↦ by
    have hp := (((hasDerivAt_const τ a₀).fun_add ((hasDerivAt_id' τ).const_mul a₁)).fun_add
      (((hasDerivAt_id' τ).fun_pow 2).const_mul a₂)).fun_add
      (((hasDerivAt_id' τ).fun_pow 3).const_mul a₃)
    exact (hp.fun_mul (((hasDerivAt_id' τ).const_mul (-c)).exp)).congr_deriv
      (by rw [← hf τ]; dsimp [polyExp]; ring)
  have hs := ((((tendsto_pow_exp hc 0).const_mul a₀).add ((tendsto_pow_exp hc 1).const_mul a₁)).add
    ((tendsto_pow_exp hc 2).const_mul a₂)).add ((tendsto_pow_exp hc 3).const_mul a₃)
  simp only [mul_zero, add_zero] at hs; have ht : Tendsto (polyExp c a₀ a₁ a₂ a₃) atTop (𝓝 0) :=
    hs.congr fun τ ↦ by simp only [polyExp]; ring
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hnn ht,
    (integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn ht).trans (by simp [polyExp])⟩
private lemma laplace_pow_Ioi {c : ℝ} (hc : 0 < c) :
    HasMoments3 (fun τ ↦ exp (-c * τ)) c⁻¹ (c⁻¹ ^ 2) (2 * c⁻¹ ^ 3) ∧
      (IntegrableOn (fun τ ↦ τ ^ 3 * exp (-c * τ)) (Ioi 0) ∧
        ∫ τ in Ioi 0, τ ^ 3 * exp (-c * τ) = 6 * c⁻¹ ^ 4) := by
  have hne := hc.ne'; refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simpa only [neg_neg] using polyExp_Ioi hc (a₀ := -c⁻¹) (a₁ := 0) (a₂ := 0) (a₃ := 0)
      (fun _ ↦ by simp only [polyExp]; field_simp [hne]; ring) (fun _ _ ↦ (exp_pos _).le)
  · simpa only [neg_neg] using polyExp_Ioi hc (a₀ := -(c⁻¹ ^ 2)) (a₁ := -c⁻¹) (a₂ := 0) (a₃ := 0)
      (fun _ ↦ by simp only [polyExp]; field_simp [hne]; ring)
      (fun _ hτ ↦ mul_nonneg hτ.out.le (exp_pos _).le)
  · simpa only [neg_neg] using polyExp_Ioi hc (a₀ := -(2 * c⁻¹ ^ 3)) (a₁ := -2 * c⁻¹ ^ 2)
      (a₂ := -c⁻¹) (a₃ := 0) (fun _ ↦ by simp only [polyExp]; field_simp [hne]; ring)
      (fun _ _ ↦ mul_nonneg (sq_nonneg _) (exp_pos _).le)
  · simpa only [neg_neg] using polyExp_Ioi hc (a₀ := -(6 * c⁻¹ ^ 4)) (a₁ := -6 * c⁻¹ ^ 3)
      (a₂ := -3 * c⁻¹ ^ 2) (a₃ := -c⁻¹) (fun _ ↦ by simp only [polyExp]; field_simp [hne]; ring)
      (fun _ hτ ↦ mul_nonneg (pow_nonneg hτ.out.le 3) (exp_pos _).le)
private def oscPoly (a b p₀ p₁ p₂ q₀ q₁ q₂ τ : ℝ) : ℝ :=
  ((p₀ + p₁ * τ + p₂ * τ ^ 2) * sin (b * τ) +
    (q₀ + q₁ * τ + q₂ * τ ^ 2) * cos (b * τ)) * exp (-a * τ)
private lemma tendsto_poly2 {a c₀ c₁ c₂ : ℝ} (ha : 0 < a) :
    Tendsto (fun τ ↦ (c₀ + c₁ * τ + c₂ * τ ^ 2) * exp (-a * τ)) atTop (𝓝 0) := by
  have h := (((tendsto_pow_exp ha 0).const_mul c₀).add ((tendsto_pow_exp ha 1).const_mul c₁)).add
    ((tendsto_pow_exp ha 2).const_mul c₂)
  simp only [mul_zero, add_zero] at h; exact h.congr fun τ ↦ by ring
private lemma tendsto_mul_bdd {g : ℝ → ℝ} (h : ℝ → ℝ) (hg : Tendsto g atTop (𝓝 0))
    (hh : ∀ τ, |h τ| ≤ 1) : Tendsto (fun τ ↦ g τ * h τ) atTop (𝓝 0) :=
  squeeze_zero_norm' (a := fun τ ↦ |g τ|) (Eventually.of_forall fun τ ↦ by
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hh τ))
    (by simpa only [Real.norm_eq_abs, norm_zero] using hg.norm)
private lemma oscPoly_Ioi {a p₀ p₁ p₂ q₀ q₁ q₂ : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (b : ℝ)
    (hi : IntegrableOn f (Ioi 0))
    (hf : ∀ τ, oscPoly a b (p₁ - a * p₀ - b * q₀) (2 * p₂ - a * p₁ - b * q₁) (-a * p₂ - b * q₂)
      (q₁ - a * q₀ + b * p₀) (2 * q₂ - a * q₁ + b * p₁) (-a * q₂ + b * p₂) τ = f τ) :
    ∫ τ in Ioi 0, f τ = -q₀ := by
  have hd : ∀ τ ∈ Ici (0 : ℝ), HasDerivAt (oscPoly a b p₀ p₁ p₂ q₀ q₁ q₂) (f τ) τ := fun τ _ ↦ by
    have hp := ((hasDerivAt_const τ p₀).fun_add ((hasDerivAt_id' τ).const_mul p₁)).fun_add
      (((hasDerivAt_id' τ).fun_pow 2).const_mul p₂)
    have hq := ((hasDerivAt_const τ q₀).fun_add ((hasDerivAt_id' τ).const_mul q₁)).fun_add
      (((hasDerivAt_id' τ).fun_pow 2).const_mul q₂)
    exact (((hp.fun_mul (((hasDerivAt_id' τ).const_mul b).sin)).fun_add
      (hq.fun_mul (((hasDerivAt_id' τ).const_mul b).cos))).fun_mul
      (((hasDerivAt_id' τ).const_mul (-a)).exp)).congr_deriv (by rw [← hf τ]; dsimp [oscPoly]; ring)
  have hs := (tendsto_mul_bdd (fun τ ↦ sin (b * τ))
    (tendsto_poly2 ha (c₀ := p₀) (c₁ := p₁) (c₂ := p₂)) fun τ ↦ abs_sin_le_one (b * τ)).add
    (tendsto_mul_bdd (fun τ ↦ cos (b * τ))
      (tendsto_poly2 ha (c₀ := q₀) (c₁ := q₁) (c₂ := q₂)) fun τ ↦ abs_cos_le_one (b * τ))
  rw [add_zero] at hs; exact (integral_Ioi_of_hasDerivAt_of_tendsto' hd hi
    (hs.congr fun τ ↦ by simp only [oscPoly]; ring)).trans (by simp [oscPoly])
private lemma laplace_sin_Ioi {a : ℝ} (ha : 0 < a) (b : ℝ) :
    HasMoments3 (fun τ ↦ exp (-a * τ) * sin (b * τ)) (b / (a ^ 2 + b ^ 2))
      (2 * a * b / (a ^ 2 + b ^ 2) ^ 2) (2 * b * (3 * a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2) ^ 3) := by
  obtain ⟨⟨⟨i0, _⟩, ⟨i1, _⟩, ⟨i2, _⟩⟩, _⟩ := laplace_pow_Ioi ha
  have mk_int : ∀ {k : ℕ}, IntegrableOn (fun τ ↦ τ ^ k * exp (-a * τ)) (Ioi 0) →
      IntegrableOn (fun τ ↦ τ ^ k * (exp (-a * τ) * sin (b * τ))) (Ioi 0) := fun hi ↦ by
    refine hi.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg hτ.out.le, abs_exp]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)) (pow_nonneg hτ.out.le _)
  have hi0 : IntegrableOn (fun τ ↦ exp (-a * τ) * sin (b * τ)) (Ioi 0) := by
    simpa using mk_int (k := 0) (by simpa using i0)
  have hi1 : IntegrableOn (fun τ ↦ τ * (exp (-a * τ) * sin (b * τ))) (Ioi 0) := by
    simpa using mk_int (k := 1) (by simpa using i1)
  set S := a ^ 2 + b ^ 2; have hS : S ≠ 0 := by positivity
  exact ⟨⟨hi0, (oscPoly_Ioi ha b hi0 (p₀ := -a / S) (p₁ := 0) (p₂ := 0) (q₀ := -b / S) (q₁ := 0)
      (q₂ := 0) fun τ ↦ by simp only [oscPoly, S]; field_simp [hS]; ring).trans (by ring)⟩,
    ⟨hi1, (oscPoly_Ioi ha b hi1 (p₀ := -(a ^ 2 - b ^ 2) / S ^ 2) (p₁ := -a / S) (p₂ := 0)
      (q₀ := -(2 * a * b) / S ^ 2) (q₁ := -b / S) (q₂ := 0)
      fun τ ↦ by simp only [oscPoly, S]; field_simp [hS]; ring).trans (by ring)⟩,
    ⟨mk_int i2, (oscPoly_Ioi ha b (mk_int i2) (p₀ := -(2 * a * (a ^ 2 - 3 * b ^ 2)) / S ^ 3)
      (p₁ := -(2 * (a ^ 2 - b ^ 2)) / S ^ 2) (p₂ := -a / S)
      (q₀ := -(2 * b * (3 * a ^ 2 - b ^ 2)) / S ^ 3) (q₁ := -(4 * a * b) / S ^ 2) (q₂ := -b / S)
      fun τ ↦ by simp only [oscPoly, S]; field_simp [hS]; ring).trans (by ring)⟩⟩

/-! ### 2. Kernel Positivity, Continuity, Exact Improper Moments, and Tail Bounds -/
/-- Pointwise nonnegativity of `firstOrderKernel α β τ` for `0 < α` and `β < 1`. -/
theorem firstOrderKernel_nonneg {α β : ℝ} (hα : 0 < α) (hβ : β < 1) (τ : ℝ) :
    0 ≤ firstOrderKernel α β τ := mul_nonneg (momentRate_pos hα hβ).le (exp_pos _).le
private lemma cont_firstOrder (α β : ℝ) : Continuous (firstOrderKernel α β) := by
  rw [funext (firstOrderKernel_def α β)]; fun_prop
private lemma cont_secondOrder (α β : ℝ) : Continuous (secondOrderKernel α β) := by
  rw [funext (secondOrderKernel_def α β)]; refine continuous_const.mul ?_
  rw [funext (adamKernel_def α β)]; split_ifs <;> fun_prop
private lemma secondOrderKernel_nonneg_ge {α β τ : ℝ} (hα : 0 < α) (hβ₀ : 1 / 2 ≤ β)
    (hβ₁ : β < 1) (hτ : 0 ≤ τ) : 0 ≤ secondOrderKernel α β τ := by
  refine mul_nonneg (momentRate_pos hα hβ₁).le ?_; rw [adamKernel_def]; split_ifs with h1 h2
  · exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two hτ) hα.le) (exp_pos _).le
  · have hκ : 0 < overdampedKappa β := sqrt_pos.mpr (by linarith)
    have harg : 0 ≤ overdampedKappa β * τ / α := div_nonneg (mul_nonneg hκ.le hτ) hα.le
    rw [sinh_eq]; exact mul_nonneg (mul_nonneg (div_nonneg zero_le_two hκ.le) (exp_pos _).le)
      (div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) zero_le_two)
  · exact absurd (le_antisymm (not_lt.mp h2) hβ₀) h1
private lemma abs_secondOrderKernel_le_le {α β τ : ℝ} (hα : 0 < α) (hβ : β ≤ 1 / 2)
    (hβ₁ : β < 1) (hτ : 0 ≤ τ) :
    |secondOrderKernel α β τ| ≤ (2 * momentRate α β / α) * (τ * exp (-τ / α)) := by
  have hlam := momentRate_pos hα hβ₁; rcases eq_or_lt_of_le hβ with rfl | hlt
  · rw [secondOrderKernel_def, adamKernel_one_half, abs_mul, abs_of_pos hlam,
      abs_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hτ) hα.le) (exp_pos _).le)]
    exact le_of_eq (by ring)
  · have hρ : 0 < underdampedRho β := sqrt_pos.mpr (by linarith)
    rw [secondOrderKernel_def, adamKernel_of_lt_half hlt, abs_mul, abs_mul, abs_mul,
      abs_of_pos hlam, abs_of_pos (div_pos two_pos hρ), abs_exp]
    have hsin : |sin (underdampedRho β * τ / α)| ≤ underdampedRho β * τ / α :=
      abs_sin_le_abs.trans_eq (abs_of_nonneg (div_nonneg (mul_nonneg hρ.le hτ) hα.le))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsin (by positivity))
      hlam.le).trans_eq (by field_simp [hρ.ne', hα.ne'])
private lemma firstOrder_moments {α β : ℝ} (hα : 0 < α) (hβ : β < 1) :
    HasMoments3 (firstOrderKernel α β) 1 (momentRate α β)⁻¹ (2 * (momentRate α β)⁻¹ ^ 2) := by
  have hlam := momentRate_pos hα hβ; obtain ⟨⟨i0, m0⟩, ⟨i1, m1⟩, ⟨i2, m2⟩⟩ :=
    HasMoments3.scale (H := firstOrderKernel α β) (fun _ ↦ rfl) (laplace_pow_Ioi hlam).1
  exact ⟨⟨i0, m0.trans (mul_inv_cancel₀ hlam.ne')⟩, ⟨i1, m1.trans (by field_simp [hlam.ne'])⟩,
    ⟨i2, m2.trans (by field_simp [hlam.ne'])⟩⟩
/-- Zeroth improper moment `M^{(1)}_{a,0} = 1` of `firstOrderKernel`. -/
theorem integral_firstOrderKernel_Ioi {α β : ℝ} (hα : 0 < α) (hβ : β < 1) :
    ∫ τ in Ioi 0, firstOrderKernel α β τ = 1 := (firstOrder_moments hα hβ).1.2
/-- First improper moment `M^{(1)}_{a,1} = λ⁻¹` of `firstOrderKernel`. -/
theorem integral_mul_firstOrderKernel_Ioi {α β : ℝ} (hα : 0 < α) (hβ : β < 1) :
    ∫ τ in Ioi 0, τ * firstOrderKernel α β τ = (momentRate α β)⁻¹ :=
  (firstOrder_moments hα hβ).2.1.2
/-- Second improper moment `M^{(1)}_{a,2} = 2 λ⁻²` of `firstOrderKernel`. -/
theorem integral_sq_mul_firstOrderKernel_Ioi {α β : ℝ} (hα : 0 < α) (hβ : β < 1) :
    ∫ τ in Ioi 0, τ ^ 2 * firstOrderKernel α β τ = 2 * (momentRate α β)⁻¹ ^ 2 :=
  (firstOrder_moments hα hβ).2.2.2
private lemma secondOrder_moments {α β : ℝ} (hα : 0 < α) (hβ : β < 1) :
    HasMoments3 (secondOrderKernel α β) 1 (momentRate α β)⁻¹
      ((1 + β) * (momentRate α β)⁻¹ ^ 2) := by
  have hβne : 1 - β ≠ 0 := (sub_pos.mpr hβ).ne'; by_cases h1 : β = 1 / 2
  · subst h1; obtain ⟨⟨_, h1', h2'⟩, h3'⟩ := laplace_pow_Ioi (inv_pos.mpr hα)
    have cm {u v : ℝ → ℝ} {m : ℝ} (h : u = v) : IntegrableOn v (Ioi 0) ∧ ∫ τ in Ioi 0, v τ = m →
        IntegrableOn u (Ioi 0) ∧ ∫ τ in Ioi 0, u τ = m := fun hx ↦ h ▸ hx
    obtain ⟨⟨i0, m0⟩, ⟨i1, m1⟩, ⟨i2, m2⟩⟩ := HasMoments3.scale (H := secondOrderKernel α (1 / 2))
      (g := fun τ ↦ τ * exp (-α⁻¹ * τ)) (c := α⁻¹ ^ 2) (fun τ ↦ by
        simp only [secondOrderKernel_def, momentRate_def, adamKernel_one_half]
        field_simp [hα.ne']; ring) ⟨h1', cm (by ext; ring) h2', cm (by ext; ring) h3'⟩
    exact ⟨⟨i0, m0.trans (by rw [inv_inv]; field_simp [hα.ne'])⟩,
      ⟨i1, m1.trans (by rw [inv_inv, momentRate_def, inv_div]; field_simp [hα.ne']; norm_num)⟩,
      ⟨i2, m2.trans (by rw [inv_inv, momentRate_def, inv_div]; field_simp [hα.ne']; norm_num)⟩⟩
  · by_cases h2 : 1 / 2 < β
    · set κ := overdampedKappa β; have hκ0 : 0 < κ := sqrt_pos.mpr (by linarith)
      have hκsq : κ ^ 2 = 2 * β - 1 := sq_sqrt (by linarith); have hκ1 : κ < 1 := by nlinarith
      have h1k : 1 - κ ≠ 0 := sub_ne_zero.mpr hκ1.ne'; have h2k : 1 + κ ≠ 0 := by positivity
      have hprod : (1 - κ) * (1 + κ) = 2 * (1 - β) := by nlinarith [hκsq]
      have hdec : ∀ τ, secondOrderKernel α β τ = (momentRate α β / κ) *
          (exp (-((1 - κ) / α) * τ) - exp (-((1 + κ) / α) * τ)) := fun τ ↦ by
        rw [secondOrderKernel_def, adamKernel_of_gt_half h2, sinh_eq,
          show overdampedKappa β = κ from rfl, show -((1 - κ) / α) * τ = -τ / α + κ * τ / α by ring,
          show -((1 + κ) / α) * τ = -τ / α + -(κ * τ / α) by ring]
        simp only [exp_add]; field_simp [hκ0.ne']
      obtain ⟨⟨i0, m0⟩, ⟨i1, m1⟩, ⟨i2, m2⟩⟩ := HasMoments3.scale (H := secondOrderKernel α β) hdec
        (HasMoments3.sub (laplace_pow_Ioi (div_pos (by linarith) hα)).1
          (laplace_pow_Ioi (div_pos (by linarith) hα)).1)
      simp only [inv_div] at m0 m1 m2
      refine ⟨⟨i0, m0.trans ?_⟩, ⟨i1, m1.trans ?_⟩, ⟨i2, m2.trans ?_⟩⟩
      · rw [momentRate_def, show α / (1 - κ) - α / (1 + κ) = 2 * α * κ / ((1 - κ) * (1 + κ)) by
          field_simp [h1k, h2k]; ring, hprod]; field_simp [hα.ne', hκ0.ne', hβne]
      · rw [momentRate_def, inv_div, show (α / (1 - κ)) ^ 2 - (α / (1 + κ)) ^ 2 =
          4 * α ^ 2 * κ / ((1 - κ) * (1 + κ)) ^ 2 by field_simp [h1k, h2k]; ring, hprod]
        field_simp [hα.ne', hκ0.ne', hβne]; ring
      · have hc3 : (1 + κ) ^ 3 - (1 - κ) ^ 3 = 4 * κ * (1 + β) := by nlinarith [hκsq]
        rw [momentRate_def, inv_div, show 2 * (α / (1 - κ)) ^ 3 - 2 * (α / (1 + κ)) ^ 3 =
          2 * α ^ 3 * ((1 + κ) ^ 3 - (1 - κ) ^ 3) / ((1 - κ) * (1 + κ)) ^ 3 by
            field_simp [h1k, h2k], hc3, hprod]; field_simp [hα.ne', hκ0.ne', hβne]; ring
    · have hlt : β < 1 / 2 := lt_of_le_of_ne (not_lt.mp h2) h1
      set ρ := underdampedRho β; set b := ρ / α; have hρ0 : 0 < ρ := sqrt_pos.mpr (by linarith)
      have hρsq : ρ ^ 2 = 1 - 2 * β := sq_sqrt (by linarith)
      have hS : α⁻¹ ^ 2 + b ^ 2 = 2 * (1 - β) / α ^ 2 := by
        simp only [b]; field_simp [hα.ne']; nlinarith [hρsq]
      obtain ⟨⟨i0, m0⟩, ⟨i1, m1⟩, ⟨i2, m2⟩⟩ := HasMoments3.scale (H := secondOrderKernel α β)
        (c := momentRate α β * (2 / ρ)) (fun τ ↦ by
          simp only [secondOrderKernel_def, adamKernel_of_lt_half hlt, ρ, b]
          rw [show -τ / α = -α⁻¹ * τ by ring, mul_div_right_comm]; ring)
        (laplace_sin_Ioi (inv_pos.mpr hα) b)
      refine ⟨⟨i0, m0.trans (by
          rw [hS, momentRate_def]; simp only [b]; field_simp [hα.ne', hρ0.ne', hβne])⟩,
        ⟨i1, m1.trans (by
          rw [hS, momentRate_def, inv_div]; simp only [b]; field_simp [hα.ne', hρ0.ne', hβne])⟩,
        ⟨i2, m2.trans ?_⟩⟩
      have hnum : 3 * α⁻¹ ^ 2 - b ^ 2 = 2 * (1 + β) / α ^ 2 := by
        simp only [b]; field_simp [hα.ne']; nlinarith [hρsq]
      rw [hS, hnum, momentRate_def, inv_div]; simp only [b]; field_simp [hα.ne', hρ0.ne', hβne]
/-- Zeroth improper moment `M^{(2)}_{a,0} = 1` of `secondOrderKernel`. -/
theorem integral_secondOrderKernel_Ioi {α β : ℝ} (hα : 0 < α) (hβ : β < 1) :
    ∫ τ in Ioi 0, secondOrderKernel α β τ = 1 := (secondOrder_moments hα hβ).1.2
/-- First improper moment `M^{(2)}_{a,1} = λ⁻¹` of `secondOrderKernel`. -/
theorem integral_mul_secondOrderKernel_Ioi {α β : ℝ} (hα : 0 < α) (hβ : β < 1) :
    ∫ τ in Ioi 0, τ * secondOrderKernel α β τ = (momentRate α β)⁻¹ :=
  (secondOrder_moments hα hβ).2.1.2
/-- Second improper moment `M^{(2)}_{a,2} = (1 + β) λ⁻²` of `secondOrderKernel`. -/
theorem integral_sq_mul_secondOrderKernel_Ioi {α β : ℝ} (hα : 0 < α) (hβ : β < 1) :
    ∫ τ in Ioi 0, τ ^ 2 * secondOrderKernel α β τ = (1 + β) * (momentRate α β)⁻¹ ^ 2 :=
  (secondOrder_moments hα hβ).2.2.2
/-- Exact truncated zeroth moment `∫_0^t H^{(1)}(τ) dτ = 1 - exp (-λ t)` of `firstOrderKernel`. -/
theorem integral_firstOrderKernel_interval (α β t : ℝ) :
    ∫ τ in (0 : ℝ)..t, firstOrderKernel α β τ = 1 - exp (-momentRate α β * t) := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ -exp (-momentRate α β * τ)) (firstOrderKernel α β x) x := fun x _ ↦
    (((hasDerivAt_id' x).const_mul (-momentRate α β)).exp).fun_neg.congr_deriv
      (by simp only [firstOrderKernel_def]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((cont_firstOrder α β).intervalIntegrable 0 t)]; simp [mul_zero]; ring
/-- Uniform upper bound `∫_0^t H^{(1)}(τ) dτ ≤ 1` for `t : ℝ`. -/
theorem integral_firstOrderKernel_le_one (α β t : ℝ) :
    ∫ τ in (0 : ℝ)..t, firstOrderKernel α β τ ≤ 1 := by
  rw [integral_firstOrderKernel_interval]; linarith [exp_pos (-momentRate α β * t)]
private lemma integral_sq_abs_secondOrder_Ioi_le {α β : ℝ} (hα : 0 < α) (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) : ∫ τ in Ioi 0, τ ^ 2 * |secondOrderKernel α β τ| ≤ 12 * (α / (1 - β)) ^ 2 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁; rcases le_or_gt (1 / 2 : ℝ) β with hge | hlt
  · rw [setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ by
      rw [abs_of_nonneg (secondOrderKernel_nonneg_ge hα hge hβ₁ hτ.out.le)],
      integral_sq_mul_secondOrderKernel_Ioi hα hβ₁, momentRate_def, inv_div]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · obtain ⟨_, ⟨i3, m3⟩⟩ := laplace_pow_Ioi (inv_pos.mpr hα)
    refine (setIntegral_mono_on (secondOrder_moments hα hβ₁).int_abs2
      (i3.const_mul (2 * momentRate α β / α)) measurableSet_Ioi fun τ hτ ↦
      (mul_le_mul_of_nonneg_left (abs_secondOrderKernel_le_le hα hlt.le hβ₁ hτ.out.le)
        (sq_nonneg τ)).trans_eq (by rw [show -τ / α = -α⁻¹ * τ by ring]; ring)).trans ?_
    rw [MeasureTheory.integral_const_mul, m3, inv_inv, momentRate_def,
      show 2 * ((1 - β) / α) / α * (6 * α ^ 4) = 12 * (1 - β) ^ 3 * (α / (1 - β)) ^ 2 by
        field_simp [hα.ne', h1β.ne']; ring]
    have hp : (1 - β) ^ 3 ≤ 1 := pow_le_one₀ h1β.le (by linarith)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
private lemma integral_sq_abs_firstOrder_le {α β t : ℝ} (hα : 0 < α) (hβ : β < 1) (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, τ ^ 2 * |firstOrderKernel α β τ| ≤ 2 * (α / (1 - β)) ^ 2 := by
  rw [intervalIntegral.integral_of_le ht, setIntegral_congr_fun measurableSet_Ioc
    (fun τ _ ↦ by rw [abs_of_nonneg (firstOrderKernel_nonneg hα hβ τ)])]
  refine (setIntegral_mono_set (firstOrder_moments hα hβ).2.2.1
    (ae_of_all _ fun τ ↦ mul_nonneg (sq_nonneg _) (firstOrderKernel_nonneg hα hβ τ))
    Ioc_subset_Ioi_self.eventuallySubset).trans_eq ?_
  rw [integral_sq_mul_firstOrderKernel_Ioi hα hβ, momentRate_def, inv_div]
/-- Truncated absolute second-moment bound for `secondOrderKernel` on `0..t` (`0 ≤ t`). -/
theorem integral_sq_mul_abs_secondOrderKernel_le {α β t : ℝ} (hα : 0 < α) (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, τ ^ 2 * |secondOrderKernel α β τ| ≤ 12 * (α / (1 - β)) ^ 2 := by
  rw [intervalIntegral.integral_of_le ht]; exact (setIntegral_mono_set
    (secondOrder_moments hα hβ₁).int_abs2 (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _)
      (abs_nonneg _)) Ioc_subset_Ioi_self.eventuallySubset).trans
    (integral_sq_abs_secondOrder_Ioi_le hα hβ₀ hβ₁)
private lemma markov_tail {H : ℝ → ℝ} {δ t μ₀ μ₁ μ₂ M₂ : ℝ} (hδ : 0 < δ) (ht : δ ≤ t)
    (hm : HasMoments3 H μ₀ μ₁ μ₂) (hm2 : ∫ τ in Ioi 0, τ ^ 2 * |H τ| ≤ M₂) :
    |(∫ τ in (0 : ℝ)..t, H τ) - μ₀| ≤ (1 / δ ^ 2) * M₂ ∧
      |(∫ τ in (0 : ℝ)..t, τ * H τ) - μ₁| ≤ (1 / δ) * M₂ := by
  have ht0 : 0 ≤ t := hδ.le.trans ht; have hmono : ∫ τ in Ioi t, τ ^ 2 * |H τ| ≤ M₂ :=
    (setIntegral_mono_set hm.int_abs2 (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _))
      (Ioi_subset_Ioi ht0).eventuallySubset).trans hm2
  have bd : ∀ {w : ℝ → ℝ} {μ c : ℝ}, 0 ≤ c → IntegrableOn w (Ioi 0) → ∫ τ in Ioi 0, w τ = μ →
      (∀ τ ∈ Ioi t, ‖w τ‖ ≤ c * (τ ^ 2 * |H τ|)) → |(∫ τ in (0 : ℝ)..t, w τ) - μ| ≤ c * M₂ :=
    fun {w μ c} hc hi hμ hpt ↦ by
    have hit := hi.mono_set (Ioi_subset_Ioi ht0)
    rw [show (∫ τ in (0 : ℝ)..t, w τ) - μ = -∫ τ in Ioi t, w τ by
      linarith [intervalIntegral.integral_interval_add_Ioi hi hit], abs_neg, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm w).trans ((setIntegral_mono_on hit.norm
      ((hm.int_abs2.mono_set (Ioi_subset_Ioi ht0)).const_mul c) measurableSet_Ioi hpt).trans
      (by rw [MeasureTheory.integral_const_mul]; exact mul_le_mul_of_nonneg_left hmono hc))
  refine ⟨bd (by positivity) hm.1.1 hm.1.2 fun τ hτ ↦ ?_,
    bd (by positivity) hm.2.1.1 hm.2.1.2 fun τ hτ ↦ ?_⟩
  · rw [Real.norm_eq_abs]; exact (le_mul_of_one_le_left (abs_nonneg (H τ)) ((one_le_div
      (sq_pos_of_pos hδ)).mpr (pow_le_pow_left₀ hδ.le (ht.trans hτ.out.le) 2))).trans_eq (by ring)
  · have hδτ : δ ≤ τ := ht.trans hτ.out.le; have hτ0 : 0 ≤ τ := hδ.le.trans hδτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hτ0]; exact (le_mul_of_one_le_left
      (mul_nonneg hτ0 (abs_nonneg _)) ((one_le_div hδ).mpr hδτ)).trans_eq (by ring)
private lemma firstOrder_tail {α β δ t : ℝ} (hα : 0 < α) (hβ : β < 1) (hδ : 0 < δ) (ht : δ ≤ t) :
    |(∫ τ in (0 : ℝ)..t, firstOrderKernel α β τ) - 1| ≤ (2 / δ ^ 2) * (α / (1 - β)) ^ 2 ∧
      |(∫ τ in (0 : ℝ)..t, τ * firstOrderKernel α β τ) - (momentRate α β)⁻¹| ≤
        (2 / δ) * (α / (1 - β)) ^ 2 := by
  have hm := firstOrder_moments hα hβ; obtain ⟨h0, h1⟩ := markov_tail hδ ht hm (by
    rw [setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
      rw [abs_of_nonneg (firstOrderKernel_nonneg hα hβ τ)], hm.2.2.2, momentRate_def, inv_div])
  exact ⟨h0.trans_eq (by ring), h1.trans_eq (by ring)⟩
private lemma secondOrder_tail {α β δ t : ℝ} (hα : 0 < α) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hδ : 0 < δ) (ht : δ ≤ t) :
    |(∫ τ in (0 : ℝ)..t, secondOrderKernel α β τ) - 1| ≤ (12 / δ ^ 2) * (α / (1 - β)) ^ 2 ∧
      |(∫ τ in (0 : ℝ)..t, τ * secondOrderKernel α β τ) - (momentRate α β)⁻¹| ≤
        (12 / δ) * (α / (1 - β)) ^ 2 := by
  obtain ⟨h0, h1⟩ := markov_tail hδ ht (secondOrder_moments hα hβ₁)
    (integral_sq_abs_secondOrder_Ioi_le hα hβ₀ hβ₁)
  exact ⟨h0.trans_eq (by ring), h1.trans_eq (by ring)⟩
/-- Quantitative zeroth-moment tail bound for `firstOrderKernel` on `t ≥ δ > 0`. -/
theorem abs_integral_firstOrderKernel_sub_one_le {α β δ t : ℝ} (hα : 0 < α) (hβ : β < 1)
    (hδ : 0 < δ) (ht : δ ≤ t) :
    |(∫ τ in (0 : ℝ)..t, firstOrderKernel α β τ) - 1| ≤ (2 / δ ^ 2) * (α / (1 - β)) ^ 2 :=
  (firstOrder_tail hα hβ hδ ht).1
/-- Quantitative zeroth-moment tail bound for `secondOrderKernel` on `t ≥ δ > 0`. -/
theorem abs_integral_secondOrderKernel_sub_one_le {α β δ t : ℝ} (hα : 0 < α) (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (hδ : 0 < δ) (ht : δ ≤ t) :
    |(∫ τ in (0 : ℝ)..t, secondOrderKernel α β τ) - 1| ≤ (12 / δ ^ 2) * (α / (1 - β)) ^ 2 :=
  (secondOrder_tail hα hβ₀ hβ₁ hδ ht).1
/-- Quantitative first-moment tail bound for `firstOrderKernel` on `t ≥ δ > 0`. -/
theorem abs_integral_mul_firstOrderKernel_sub_inv_le {α β δ t : ℝ} (hα : 0 < α) (hβ : β < 1)
    (hδ : 0 < δ) (ht : δ ≤ t) :
    |(∫ τ in (0 : ℝ)..t, τ * firstOrderKernel α β τ) - (momentRate α β)⁻¹| ≤
      (2 / δ) * (α / (1 - β)) ^ 2 := (firstOrder_tail hα hβ hδ ht).2
/-- Quantitative first-moment tail bound for `secondOrderKernel` on `t ≥ δ > 0`. -/
theorem abs_integral_mul_secondOrderKernel_sub_inv_le {α β δ t : ℝ} (hα : 0 < α) (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (hδ : 0 < δ) (ht : δ ≤ t) :
    |(∫ τ in (0 : ℝ)..t, τ * secondOrderKernel α β τ) - (momentRate α β)⁻¹| ≤
      (12 / δ) * (α / (1 - β)) ^ 2 := (secondOrder_tail hα hβ₀ hβ₁ hδ ht).2

/-! ### 3. Second-Order Taylor Remainder and Causal-Convolution Comparison -/
private lemma taylor_two_seg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E} {T B₂ a b : ℝ} (hT : 0 < T) (hab : a ≤ b) (ha0 : 0 ≤ a) (hbT : b ≤ T)
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 T))
    (hB₂ : ∀ s ∈ Icc 0 T, ‖iteratedDerivWithin 2 φ (Icc 0 T) s‖ ≤ B₂) :
    ‖φ b - φ a - (b - a) • derivWithin φ (Icc 0 T) a‖ ≤ (B₂ / 2) * (b - a) ^ 2 ∧
      ‖φ a - φ b + (b - a) • derivWithin φ (Icc 0 T) b‖ ≤ (B₂ / 2) * (b - a) ^ 2 := by
  have huI := uniqueDiffOn_Icc hT; have hsub := Icc_subset_Icc ha0 hbT
  have hc1 : ContinuousOn (derivWithin φ (Icc 0 T)) (Icc a b) := by
    simpa [iteratedDerivWithin_one] using
      (hφ.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) huI).mono hsub
  let g (c x : ℝ) := (φ x + (c - x) • derivWithin φ (Icc 0 T) x) -
    (φ a + (c - a) • derivWithin φ (Icc 0 T) a)
  have hgc (c : ℝ) : ContinuousOn (g c) (Icc a b) := ((hφ.continuousOn.mono hsub).add
    ((continuousOn_const.sub continuousOn_id).smul hc1)).sub continuousOn_const
  have hgd (c x : ℝ) (hx : x ∈ Ico a b) :
      HasDerivWithinAt (g c) ((c - x) • iteratedDerivWithin 2 φ (Icc 0 T) x) (Ici x) x := by
    have hxI := hsub (Ico_subset_Icc_self hx)
    have h0 := (((hφ.differentiableOn (by norm_num) x hxI).hasDerivWithinAt).mono
      hsub).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)
    have hdiff := hφ.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) huI x hxI
    have h1 : HasDerivWithinAt (derivWithin φ (Icc 0 T))
        (iteratedDerivWithin 2 φ (Icc 0 T) x) (Ici x) x := by
      rw [iteratedDerivWithin_one] at hdiff; rw [show (2 : ℕ) = 1 + 1 from rfl,
        iteratedDerivWithin_succ, iteratedDerivWithin_one]
      exact (hdiff.hasDerivWithinAt.mono hsub).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)
    have hlin := (((hasDerivAt_const x c).fun_sub (hasDerivAt_id' x)).congr_deriv
      (zero_sub 1)).hasDerivWithinAt (s := Ici x)
    exact ((h0.fun_add (hlin.fun_smul h1)).congr_deriv (by simp)).sub_const _
  have bd (c : ℝ) (B B' : ℝ → ℝ) (hB0 : B a = 0) (hBd : ∀ x, HasDerivAt B (B' x) x)
      (hB' : ∀ x ∈ Ico a b, B₂ * |c - x| ≤ B' x) : ‖g c b‖ ≤ B b :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := g c) (B := B) (B' := B')
      (hgc c) (hgd c) (by simp [g, hB0]) hBd (fun x hx ↦ by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact (mul_le_mul_of_nonneg_right (hB₂ x (hsub (Ico_subset_Icc_self hx)))
          (abs_nonneg _)).trans (hB' x hx)) (right_mem_Icc.mpr hab)
  have h1 := bd b (fun x ↦ (B₂ / 2) * ((b - a) ^ 2 - (b - x) ^ 2)) (fun x ↦ B₂ * (b - x))
    (by ring) (fun x ↦ (((hasDerivAt_const x ((b - a) ^ 2)).fun_sub
      (((hasDerivAt_const x b).fun_sub (hasDerivAt_id' x)).fun_pow 2)).const_mul
        (B₂ / 2)).congr_deriv (by dsimp; ring))
    (fun _ hx ↦ by rw [abs_of_nonneg (sub_nonneg.mpr hx.2.le)])
  have h2 := bd a (fun x ↦ (B₂ / 2) * (x - a) ^ 2) (fun x ↦ B₂ * (x - a)) (by ring)
    (fun x ↦ ((((hasDerivAt_id' x).fun_sub (hasDerivAt_const x a)).fun_pow 2).const_mul
      (B₂ / 2)).congr_deriv (by dsimp; ring))
    (fun _ hx ↦ by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.1)])
  refine ⟨by simpa [g, sub_sub] using h1, ?_⟩
  rw [show φ a - φ b + (b - a) • derivWithin φ (Icc 0 T) b = -(g a b) by
    simp only [g, sub_self, zero_smul, add_zero, show a - b = -(b - a) by ring, neg_smul]; abel,
    norm_neg]; exact h2
/-- Landau–Kolmogorov first-derivative interpolation on `[0, T]` (`0 < T`). -/
theorem norm_derivWithin_le_of_contDiffOn_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E} {T B₀ B₂ : ℝ} (hT : 0 < T) (hφ : ContDiffOn ℝ 2 φ (Icc 0 T))
    (hB₀ : ∀ s ∈ Icc 0 T, ‖φ s‖ ≤ B₀)
    (hB₂ : ∀ s ∈ Icc 0 T, ‖iteratedDerivWithin 2 φ (Icc 0 T) s‖ ≤ B₂) :
    ∀ s ∈ Icc 0 T, ‖derivWithin φ (Icc 0 T) s‖ ≤ 4 * B₀ / T + B₂ * T / 4 := by
  intro s hs; have hh : 0 < T / 2 := half_pos hT
  suffices htri : ‖(T / 2) • derivWithin φ (Icc 0 T) s‖ ≤ 2 * B₀ + (B₂ / 2) * (T / 2) ^ 2 by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh] at htri
    exact ((le_div_iff₀' hh).mpr htri).trans_eq (by field_simp [hT.ne']; ring)
  rcases le_or_gt s (T / 2) with hle | hgt
  · have hrem := (taylor_two_seg hT (by linarith : s ≤ s + T / 2) hs.1 (by linarith) hφ hB₂).1
    rw [show (T / 2) • derivWithin φ (Icc 0 T) s = (φ (s + T / 2) - φ s) -
      (φ (s + T / 2) - φ s - (s + T / 2 - s) • derivWithin φ (Icc 0 T) s) by
      rw [add_sub_cancel_left]; abel]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by
      linarith [hB₀ (s + T / 2) ⟨by linarith [hs.1], by linarith⟩, hB₀ s hs]))
      (by simpa [add_sub_cancel_left] using hrem))
  · have hrem := (taylor_two_seg hT (by linarith : s - T / 2 ≤ s) (by linarith) hs.2 hφ hB₂).2
    rw [show (T / 2) • derivWithin φ (Icc 0 T) s = (φ s - φ (s - T / 2)) +
      (φ (s - T / 2) - φ s + (s - (s - T / 2)) • derivWithin φ (Icc 0 T) s) by
      rw [sub_sub_cancel]; abel]
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by
      linarith [hB₀ s hs, hB₀ (s - T / 2) ⟨by linarith, by linarith [hs.2]⟩]))
      (by simpa [sub_sub_cancel] using hrem))
private lemma iteratedDerivWithin_two_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → E) {T t : ℝ} (ht : t ∈ Ioo 0 T) :
    iteratedDerivWithin 2 φ (Icc 0 T) t = deriv (deriv φ) t := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  refine Filter.EventuallyEq.deriv_eq ?_; filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
/-- Causal-convolution second-order Taylor comparison on `t ∈ [δ, T]`. -/
theorem norm_firstOrder_sub_secondOrder_conv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → E} {δ T α β B₀ B₁ B₂ : ℝ} (hδ : 0 < δ) (hδT : δ ≤ T) (hα : 0 < α)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hφ : ContDiffOn ℝ 2 φ (Icc 0 T)) (hB₀ : ∀ s ∈ Icc 0 T, ‖φ s‖ ≤ B₀)
    (hB₁ : ∀ s ∈ Icc 0 T, ‖derivWithin φ (Icc 0 T) s‖ ≤ B₁)
    (hB₂ : ∀ s ∈ Icc 0 T, ‖iteratedDerivWithin 2 φ (Icc 0 T) s‖ ≤ B₂) :
    ∀ t ∈ Icc δ T, ‖(∫ τ in (0 : ℝ)..t, firstOrderKernel α β τ • φ (t - τ)) -
        (∫ τ in (0 : ℝ)..t, secondOrderKernel α β τ • φ (t - τ))‖ ≤
      ((14 / δ ^ 2) * B₀ + (14 / δ) * B₁ + 7 * B₂) * (α / (1 - β)) ^ 2 := by
  have hT : 0 < T := hδ.trans_le hδT; intro t ht
  have ht0 : 0 ≤ t := hδ.le.trans ht.1; have htI : t ∈ Icc 0 T := ⟨ht0, ht.2⟩
  have hB₂_nn : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ t htI)
  let φ' := derivWithin φ (Icc 0 T) t; let R : ℝ → E := fun τ ↦ φ (t - τ) - φ t + τ • φ'
  have hRc : ContinuousOn R (uIcc 0 t) := by
    rw [uIcc_of_le ht0]; exact ((hφ.continuousOn.comp
      (by fun_prop : Continuous fun τ : ℝ ↦ t - τ).continuousOn fun τ hτ ↦
        ⟨by linarith [hτ.2], by linarith [hτ.1, ht.2]⟩).sub continuousOn_const).add
          (continuousOn_id.smul continuousOn_const)
  have hR_bd : ∀ τ ∈ Ioc 0 t, ‖R τ‖ ≤ (B₂ / 2) * τ ^ 2 := fun τ hτ ↦ by
    simpa [R, φ', sub_sub_cancel] using
      (taylor_two_seg hT (by linarith [hτ.1] : t - τ ≤ t) (by linarith [hτ.2]) ht.2 hφ hB₂).2
  have expand : ∀ {H : ℝ → ℝ}, Continuous H →
      ∫ τ in (0 : ℝ)..t, H τ • φ (t - τ) = (∫ τ in (0 : ℝ)..t, H τ) • φ t -
        (∫ τ in (0 : ℝ)..t, τ * H τ) • φ' + ∫ τ in (0 : ℝ)..t, H τ • R τ := fun {H} hHc ↦ by
    have hi_c : IntervalIntegrable (fun τ ↦ H τ • φ t) volume 0 t :=
      (hHc.smul continuous_const).intervalIntegrable 0 t
    have hi_l : IntervalIntegrable (fun τ ↦ (τ * H τ) • φ') volume 0 t :=
      ((continuous_id.mul hHc).smul continuous_const).intervalIntegrable 0 t
    have hi_r : IntervalIntegrable (fun τ ↦ H τ • R τ) volume 0 t :=
      (hHc.continuousOn.smul hRc).intervalIntegrable
    rw [show (fun τ ↦ H τ • φ (t - τ)) = fun τ ↦ (H τ • φ t - (τ * H τ) • φ') + H τ • R τ by
      ext τ; simp only [R, smul_add, smul_sub, mul_comm τ (H τ), mul_smul]; abel,
      intervalIntegral.integral_add (hi_c.sub hi_l) hi_r, intervalIntegral.integral_sub hi_c hi_l,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
  have rem_bd {H : ℝ → ℝ} {K : ℝ} (hHc : Continuous H) (hK : ∫ τ in (0 : ℝ)..t, τ ^ 2 * |H τ| ≤ K) :
      ‖∫ τ in (0 : ℝ)..t, H τ • R τ‖ ≤ (B₂ / 2) * K := by
    have hmaj : IntervalIntegrable (fun τ ↦ (B₂ / 2) * (τ ^ 2 * |H τ|)) volume 0 t :=
      (continuous_const.mul ((continuous_id.pow 2).mul hHc.abs)).intervalIntegrable 0 t
    refine (intervalIntegral.norm_integral_le_of_norm_le ht0 (ae_of_all _ fun τ hτ ↦ ?_)
      hmaj).trans ?_
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hR_bd τ hτ) (abs_nonneg _)).trans_eq (by ring)
    · rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left hK (by linarith)
  rw [expand (cont_firstOrder α β), expand (cont_secondOrder α β)]
  set K₁ := firstOrderKernel α β; set K₂ := secondOrderKernel α β
  set M10 := ∫ τ in (0 : ℝ)..t, K₁ τ; set M20 := ∫ τ in (0 : ℝ)..t, K₂ τ
  set M11 := ∫ τ in (0 : ℝ)..t, τ * K₁ τ; set M21 := ∫ τ in (0 : ℝ)..t, τ * K₂ τ
  set I1 := ∫ τ in (0 : ℝ)..t, K₁ τ • R τ; set I2 := ∫ τ in (0 : ℝ)..t, K₂ τ • R τ
  rw [show (M10 • φ t - M11 • φ' + I1) - (M20 • φ t - M21 • φ' + I2) =
    ((M10 - M20) • φ t - (M11 - M21) • φ') + (I1 - I2) by simp only [sub_smul]; abel]
  have term_bd {a b μ c B : ℝ} {v : E} (ha : |a - μ| ≤ (2 / c) * (α / (1 - β)) ^ 2)
      (hb : |b - μ| ≤ (12 / c) * (α / (1 - β)) ^ 2) (hc : 0 < c) (hv : ‖v‖ ≤ B) :
      ‖(a - b) • v‖ ≤ (14 / c) * B * (α / (1 - β)) ^ 2 := by
    have hd : |a - b| ≤ (14 / c) * (α / (1 - β)) ^ 2 := by
      rw [show a - b = (a - μ) - (b - μ) by ring]
      exact ((abs_sub _ _).trans (add_le_add ha hb)).trans_eq (by ring)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hd hv (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have ht1 := term_bd (abs_integral_firstOrderKernel_sub_one_le hα hβ₁ hδ ht.1)
    (abs_integral_secondOrderKernel_sub_one_le hα hβ₀ hβ₁ hδ ht.1) (sq_pos_of_pos hδ) (hB₀ t htI)
  have ht2 := term_bd (abs_integral_mul_firstOrderKernel_sub_inv_le hα hβ₁ hδ ht.1)
    (abs_integral_mul_secondOrderKernel_sub_inv_le hα hβ₀ hβ₁ hδ ht.1) hδ (hB₁ t htI)
  exact (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans
    ((add_le_add (add_le_add ht1 ht2) (add_le_add (rem_bd (cont_firstOrder α β)
      (integral_sq_abs_firstOrder_le hα hβ₁ ht0)) (rem_bd (cont_secondOrder α β)
        (integral_sq_mul_abs_secondOrderKernel_le hα hβ₀ hβ₁ ht0)))).trans_eq (by ring)))

/-! ### 4. Stabilizer, Bias-Correction, Moment Envelope, and Ratio Perturbation Bounds -/
private lemma rpow_le_self {β x : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hx : 1 ≤ x) : β ^ x ≤ β := by
  rcases eq_or_lt_of_le hβ₀ with rfl | hβpos
  · rw [Real.zero_rpow (by linarith)]
  · exact (Real.rpow_le_rpow_of_exponent_ge hβpos hβ₁.le hx).trans_eq (Real.rpow_one β)
/-- Uniform stabilizer lower bound `ε * √(1 - β₂) ≤ adamEps cfg t` for `0 < α ≤ α₀ ≤ δ ≤ t`. -/
theorem adamEps_ge_of_lr_le {cfg : AdamParams} {α₀ δ t : ℝ} (hε : 0 < cfg.eps)
    (hβ₂₀ : 0 ≤ cfg.beta2) (hβ₂₁ : cfg.beta2 < 1) (hα : 0 < cfg.lr) (hα₀ : cfg.lr ≤ α₀)
    (hδ : α₀ ≤ δ) (ht : δ ≤ t) : cfg.eps * sqrt (1 - cfg.beta2) ≤ adamEps cfg t := by
  rw [adamEps_def]
  have hpow := rpow_le_self hβ₂₀ hβ₂₁ ((one_le_div hα).mpr (hα₀.trans (hδ.trans ht)))
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) hε.le
/-- Nonnegativity of `adamEta cfg t` for `0 ≤ β₁ < 1`, `0 < α ≤ δ ≤ t`. -/
theorem adamEta_nonneg_of_lr_le {cfg : AdamParams} {δ t : ℝ} (hβ₁₀ : 0 ≤ cfg.beta1)
    (hβ₁₁ : cfg.beta1 < 1) (hα : 0 < cfg.lr) (hαδ : cfg.lr ≤ δ) (ht : δ ≤ t) :
    0 ≤ adamEta cfg t := by
  rw [adamEta_def]; have hpow := rpow_le_self hβ₁₀ hβ₁₁ ((one_le_div hα).mpr (hαδ.trans ht))
  exact div_nonneg (sqrt_nonneg _) (by linarith)
/-- Uniform upper bound `adamEta cfg t ≤ (1 - β₁)⁻¹` for `0 ≤ β₁ < 1`, `0 ≤ β₂`, `0 < α ≤ δ ≤ t`. -/
theorem adamEta_le_of_lr_le {cfg : AdamParams} {δ t : ℝ} (hβ₁₀ : 0 ≤ cfg.beta1)
    (hβ₁₁ : cfg.beta1 < 1) (hβ₂₀ : 0 ≤ cfg.beta2) (hα : 0 < cfg.lr) (hαδ : cfg.lr ≤ δ)
    (ht : δ ≤ t) : adamEta cfg t ≤ (1 - cfg.beta1)⁻¹ := by
  rw [adamEta_def]; have hpow1 := rpow_le_self hβ₁₀ hβ₁₁ ((one_le_div hα).mpr (hαδ.trans ht))
  have hpow2 : 0 ≤ cfg.beta2 ^ (t / cfg.lr) := Real.rpow_nonneg hβ₂₀ _
  have hnum := (sqrt_le_sqrt (by linarith : 1 - cfg.beta2 ^ (t / cfg.lr) ≤ 1)).trans_eq sqrt_one
  exact (div_le_div_of_nonneg_right hnum (by linarith)).trans
    ((div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)).trans_eq (one_div _))
/-- Nonnegativity of `firstOrderMoment2 cfg f θ t` for `0 < α`, `β₂ < 1`, and `0 ≤ t`. -/
theorem firstOrderMoment2_nonneg {d : ℕ} {cfg : AdamParams} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin d)) {t : ℝ} (hα : 0 < cfg.lr) (hβ₂ : cfg.beta2 < 1)
    (ht : 0 ≤ t) : 0 ≤ firstOrderMoment2 cfg f θ t := by
  rw [firstOrderMoment2_def]
  exact intervalIntegral.integral_nonneg ht fun τ _ ↦
    mul_nonneg (firstOrderKernel_nonneg hα hβ₂ (t - τ)) (sq_nonneg _)
/-- Envelope `‖firstOrderMoment1 cfg f θ t‖ ≤ G₀` when `‖∇f(θ(s))‖ ≤ G₀` on `[0, t]`. -/
theorem norm_firstOrderMoment1_le {d : ℕ} {cfg : AdamParams} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin d)} {t G₀ : ℝ} (hα : 0 < cfg.lr) (hβ₁ : cfg.beta1 < 1)
    (ht : 0 ≤ t) (hG₀ : 0 ≤ G₀) (hG : ∀ s ∈ Icc 0 t, ‖gradient f (θ s)‖ ≤ G₀) :
    ‖firstOrderMoment1 cfg f θ t‖ ≤ G₀ := by
  rw [firstOrderMoment1_eq_sub_conv]
  have hmaj : IntervalIntegrable (fun τ ↦ firstOrderKernel cfg.lr cfg.beta1 τ * G₀) volume 0 t :=
    ((cont_firstOrder cfg.lr cfg.beta1).mul continuous_const).intervalIntegrable 0 t
  refine (intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun τ hτ ↦ ?_) hmaj).trans ?_
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (firstOrderKernel_nonneg hα hβ₁ τ)]
    exact mul_le_mul_of_nonneg_left (hG (t - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
      (firstOrderKernel_nonneg hα hβ₁ τ)
  · rw [intervalIntegral.integral_mul_const]
    exact (mul_le_mul_of_nonneg_right (integral_firstOrderKernel_le_one cfg.lr cfg.beta1 t)
      hG₀).trans_eq (one_mul G₀)
private lemma abs_sqrt_sub_sqrt_le {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') :
    |sqrt y' - sqrt y| ≤ sqrt |y' - y| := by
  wlog hle : y ≤ y' generalizing y y'
  · rw [abs_sub_comm, abs_sub_comm y' y]; exact this hy' hy (le_of_not_ge hle)
  rw [← sqrt_sq_eq_abs]; refine sqrt_le_sqrt ?_
  have hs : 0 ≤ sqrt y' - sqrt y := sub_nonneg.mpr (sqrt_le_sqrt hle)
  calc (sqrt y' - sqrt y) ^ 2 ≤ (sqrt y' - sqrt y) * (sqrt y' + sqrt y) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith [sqrt_nonneg y]) hs
    _ = sqrt y' ^ 2 - sqrt y ^ 2 := by ring
    _ = |y' - y| := by rw [sq_sqrt hy', sq_sqrt hy, abs_of_nonneg (sub_nonneg.mpr hle)]
/-- Normalized ratio perturbation estimate under `0 ≤ y`, `0 ≤ y'`, and `0 < ε₀ ≤ ε`. -/
theorem norm_normalized_ratio_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x x' : E) {y y' ε₀ ε : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (hε₀ : 0 < ε₀) (hε : ε₀ ≤ ε) :
    ‖(sqrt y' + ε)⁻¹ • x' - (sqrt y + ε)⁻¹ • x‖ ≤
      ‖x' - x‖ / ε₀ + (‖x‖ / ε₀ ^ 2) * sqrt |y' - y| := by
  set d := sqrt y + ε; set d' := sqrt y' + ε
  have hd : ε₀ ≤ d := le_add_of_nonneg_of_le (sqrt_nonneg y) hε
  have hd' : ε₀ ≤ d' := le_add_of_nonneg_of_le (sqrt_nonneg y') hε
  have hd_pos : 0 < d := hε₀.trans_le hd; have hd'_pos : 0 < d' := hε₀.trans_le hd'
  rw [show d'⁻¹ • x' - d⁻¹ • x = d'⁻¹ • (x' - x) + (d'⁻¹ - d⁻¹) • x by
    rw [smul_sub, sub_smul]; abel]
  have h1 : ‖d'⁻¹ • (x' - x)‖ ≤ ‖x' - x‖ / ε₀ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd'_pos, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hε₀ hd'
  have h2 : ‖(d'⁻¹ - d⁻¹) • x‖ ≤ (‖x‖ / ε₀ ^ 2) * sqrt |y' - y| := by
    rw [show d'⁻¹ - d⁻¹ = (sqrt y - sqrt y') / (d' * d) by
      rw [inv_sub_inv hd'_pos.ne' hd_pos.ne']; congr 1; simp only [d, d']; ring,
      norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hd'_pos hd_pos),
      abs_sub_comm, div_mul_eq_mul_div]
    have hprod : ε₀ ^ 2 ≤ d' * d := by rw [sq]; exact mul_le_mul hd' hd hε₀.le hd'_pos.le
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_sqrt_sub_sqrt_le hy hy')
      (norm_nonneg _)) (mul_pos hd'_pos hd_pos).le).trans ((div_le_div_of_nonneg_left
      (mul_nonneg (sqrt_nonneg _) (norm_nonneg _)) (sq_pos_of_pos hε₀) hprod).trans_eq (by ring))
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-! ### 5. Proposition 2: Small-Step First-Order Recovery -/
/-- Uniform-in-family small-step first-order recovery for the second-order nonlocal Adam moments,
normalized force, and inertial drift, with `ε₀, C > 0` quantified outside `∀ α ∈ Ioc 0 α₀`, `∀ f`,
and `∀ θ`. -/
theorem alpha_recovery_uniform {d : ℕ} {β₁ β₂ ε δ T α₀ G₀ G₂ R₂ C_T : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1) (hε : 0 < ε)
    (hδ : 0 < δ) (hδT : δ < T) (hα₀ : α₀ ∈ Ioo 0 δ) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ α ∈ Ioc 0 α₀, let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin d)),
        ContDiffOn ℝ 2 (fun t ↦ gradient f (θ t)) (Icc 0 T) →
        ContDiffOn ℝ 2 (fun t ↦ ‖gradient f (θ t)‖ ^ 2) (Icc 0 T) →
        (∀ t ∈ Icc 0 T, ‖gradient f (θ t)‖ ≤ G₀) →
        (∀ t ∈ Icc 0 T, ‖iteratedDerivWithin 2 (fun s ↦ gradient f (θ s)) (Icc 0 T) t‖ ≤ G₂) →
        (∀ t ∈ Icc 0 T, ‖iteratedDerivWithin 2 (fun s ↦ ‖gradient f (θ s)‖ ^ 2) (Icc 0 T) t‖ ≤ R₂) →
        (∀ t ∈ Icc δ T, 0 ≤ adamMoment2 cfg f θ t) →
        (∀ t ∈ Icc δ T, ε₀ ≤ adamEps cfg t) ∧
        (∀ t ∈ Icc δ T, ‖adamMoment1 cfg f θ t - firstOrderMoment1 cfg f θ t‖ ≤
          C * (cfg.lr / (1 - cfg.beta1)) ^ 2) ∧
        (∀ t ∈ Icc δ T, |adamMoment2 cfg f θ t - firstOrderMoment2 cfg f θ t| ≤
          C * (cfg.lr / (1 - cfg.beta2)) ^ 2) ∧
        (∀ t ∈ Icc δ T, ‖adamNormalizedForce cfg f θ t - firstOrderNormalizedForce cfg f θ t‖ ≤
          C * max ((cfg.lr / (1 - cfg.beta1)) ^ 2) (cfg.lr / (1 - cfg.beta2))) ∧
        ((∀ t ∈ Icc (δ - cfg.lr) (T - cfg.lr), ‖deriv (deriv θ) t‖ ≤ C_T) →
          SolvesInertialAdamOn cfg f θ (Icc (δ - cfg.lr) (T - cfg.lr)) →
          ∀ t ∈ Icc (δ - cfg.lr) (T - cfg.lr),
            ‖deriv θ t - firstOrderDrift cfg f θ (t + cfg.lr)‖ ≤ C * adamRho cfg) := by
  have hT : 0 < T := hδ.trans hδT; have h1β₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  let ε₀ : ℝ := ε * sqrt (1 - β₂); have hε₀ : 0 < ε₀ := mul_pos hε (sqrt_pos.mpr (sub_pos.mpr hβ₂₁))
  let G₀' := max G₀ 0; let G₂' := max G₂ 0; let R₂' := max R₂ 0; let CT' := max C_T 0
  have hG₀' : 0 ≤ G₀' := le_max_right _ _
  let K₁ := (14 / δ ^ 2) * G₀' + (14 / δ) * (4 * G₀' / T + G₂' * T / 4) + 7 * G₂'
  let K₂ := (14 / δ ^ 2) * G₀' ^ 2 + (14 / δ) * (4 * G₀' ^ 2 / T + R₂' * T / 4) + 7 * R₂'
  have hK₁ : 0 ≤ K₁ := (by positivity); have hK₂ : 0 ≤ K₂ := by positivity
  let K₃ := K₁ / ε₀ + (G₀' * sqrt K₂) / ε₀ ^ 2; have hK₃ : 0 ≤ K₃ := by positivity
  let K₄ := (1 - β₁)⁻¹ * K₃ + CT' / 2; have hK₄ : 0 ≤ K₄ := by positivity
  let C := 1 + K₁ + K₂ + K₃ + K₄; refine ⟨ε₀, hε₀, C, by linarith, ?_⟩
  intro α hα cfg f θ hg hgn hG₀ hG₂ hR₂ hv2
  have hα_pos : 0 < cfg.lr := hα.1; have hα_le : cfg.lr ≤ α₀ := hα.2
  set r₁ := cfg.lr / (1 - cfg.beta1); set r₂ := cfg.lr / (1 - cfg.beta2)
  have up {E : Type} [SeminormedAddCommGroup E] {ψ : ℝ → E} {B : ℝ}
      (h : ∀ t ∈ Icc 0 T, ‖ψ t‖ ≤ B) : ∀ t ∈ Icc 0 T, ‖ψ t‖ ≤ max B 0 :=
    fun t ht ↦ (h t ht).trans (le_max_left _ _)
  have hG₀_le := up hG₀; have hG₂_le := up hG₂; have hR₂_le := up hR₂
  have hR₀_le : ∀ t ∈ Icc 0 T, ‖‖gradient f (θ t)‖ ^ 2‖ ≤ G₀' ^ 2 := fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hG₀_le t ht) 2
  have heps_bd : ∀ t ∈ Icc δ T, ε₀ ≤ adamEps cfg t :=
    fun t ht ↦ adamEps_ge_of_lr_le hε hβ₂₀ hβ₂₁ hα_pos hα_le hα₀.2.le ht.1
  have hm1_K : ∀ t ∈ Icc δ T, ‖adamMoment1 cfg f θ t - firstOrderMoment1 cfg f θ t‖ ≤ K₁ * r₁ ^ 2 :=
    fun t ht ↦ by
    rw [norm_sub_rev, firstOrderMoment1_eq_sub_conv, adamMoment1_eq_sub_conv]
    exact norm_firstOrder_sub_secondOrder_conv_le hδ hδT.le hα_pos hβ₁₀ hβ₁₁ hg hG₀_le
      (norm_derivWithin_le_of_contDiffOn_two hT hg hG₀_le hG₂_le) hG₂_le t ht
  have hm2_K : ∀ t ∈ Icc δ T, |adamMoment2 cfg f θ t - firstOrderMoment2 cfg f θ t| ≤ K₂ * r₂ ^ 2 :=
    fun t ht ↦ by
    rw [abs_sub_comm, firstOrderMoment2_eq_sub_conv, adamMoment2_eq_sub_conv]
    simpa [Real.norm_eq_abs, smul_eq_mul] using
      norm_firstOrder_sub_secondOrder_conv_le hδ hδT.le hα_pos hβ₂₀ hβ₂₁ hgn hR₀_le
        (norm_derivWithin_le_of_contDiffOn_two hT hgn hR₀_le hR₂_le) hR₂_le t ht
  have hforce_K : ∀ t ∈ Icc δ T,
      ‖adamNormalizedForce cfg f θ t - firstOrderNormalizedForce cfg f θ t‖ ≤
        K₃ * max (r₁ ^ 2) r₂ := fun t ht ↦ by
    rw [adamNormalizedForce_def, firstOrderNormalizedForce_def]
    have hrat := norm_normalized_ratio_sub_le (firstOrderMoment1 cfg f θ t)
      (adamMoment1 cfg f θ t) (firstOrderMoment2_nonneg f θ hα_pos hβ₂₁ (hδ.le.trans ht.1))
      (hv2 t ht) hε₀ (heps_bd t ht)
    have hM1 := norm_firstOrderMoment1_le hα_pos hβ₁₁ (hδ.le.trans ht.1) hG₀'
      (fun s hs ↦ hG₀_le s ⟨hs.1, hs.2.trans ht.2⟩)
    have hsqrt : sqrt |adamMoment2 cfg f θ t - firstOrderMoment2 cfg f θ t| ≤ sqrt K₂ * r₂ :=
      (sqrt_le_sqrt (hm2_K t ht)).trans_eq
        (by rw [sqrt_mul hK₂, sqrt_sq (div_nonneg hα_pos.le (sub_pos.mpr hβ₂₁).le)])
    set M := max (r₁ ^ 2) r₂
    have h1 : ‖adamMoment1 cfg f θ t - firstOrderMoment1 cfg f θ t‖ / ε₀ ≤ (K₁ / ε₀) * M :=
      ((div_le_div_of_nonneg_right (hm1_K t ht) hε₀.le).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    have h2 : (‖firstOrderMoment1 cfg f θ t‖ / ε₀ ^ 2) *
        sqrt |adamMoment2 cfg f θ t - firstOrderMoment2 cfg f θ t| ≤ (G₀' * sqrt K₂ / ε₀ ^ 2) * M :=
      ((mul_le_mul (div_le_div_of_nonneg_right hM1 (sq_pos_of_pos hε₀).le) hsqrt (sqrt_nonneg _)
        (by positivity)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    exact hrat.trans ((add_le_add h1 h2).trans_eq (by dsimp only [K₃]; ring))
  refine ⟨heps_bd,
    fun t ht ↦ (hm1_K t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)),
    fun t ht ↦ (hm2_K t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)),
    fun t ht ↦ (hforce_K t ht).trans (mul_le_mul_of_nonneg_right (by linarith)
      ((sq_nonneg _).trans (le_max_left _ _))), fun hddθ hsol t ht ↦ ?_⟩
  set s := t + cfg.lr; have hs : s ∈ Icc δ T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [show deriv θ t - firstOrderDrift cfg f θ s =
    -(adamEta cfg s • (adamNormalizedForce cfg f θ s - firstOrderNormalizedForce cfg f θ s)) -
      (cfg.lr / 2) • deriv (deriv θ) t by
    rw [firstOrderDrift_eq_neg_eta_smul, smul_sub, eq_sub_of_add_eq' (hsol t ht)]; abel]
  have heta0 := adamEta_nonneg_of_lr_le hβ₁₀ hβ₁₁ hα_pos (hα_le.trans hα₀.2.le) hs.1
  have heta1 := adamEta_le_of_lr_le hβ₁₀ hβ₁₁ hβ₂₀ hα_pos (hα_le.trans hα₀.2.le) hs.1
  have hρ_nn : 0 ≤ adamRho cfg := hα_pos.le.trans (lr_le_adamRho cfg)
  refine (norm_sub_le _ _).trans ?_; rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg heta0, abs_of_pos (half_pos hα_pos)]
  have hb1 : adamEta cfg s * ‖adamNormalizedForce cfg f θ s - firstOrderNormalizedForce cfg f θ s‖ ≤
      (1 - β₁)⁻¹ * (K₃ * adamRho cfg) :=
    (mul_le_mul heta1 (hforce_K s hs) (norm_nonneg _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_right _ _) hK₃) (by positivity))
  have hb2 : (cfg.lr / 2) * ‖deriv (deriv θ) t‖ ≤ (CT' / 2) * adamRho cfg :=
    (mul_le_mul (div_le_div_of_nonneg_right (lr_le_adamRho cfg) zero_le_two)
      ((hddθ t ht).trans (le_max_left C_T 0)) (norm_nonneg _)
      (div_nonneg hρ_nn zero_le_two)).trans_eq (by ring)
  exact ((add_le_add hb1 hb2).trans_eq (show _ = K₄ * adamRho cfg by dsimp only [K₄]; ring)).trans
    (mul_le_mul_of_nonneg_right (by linarith) hρ_nn)

/-- Fixed-trajectory small-step first-order recovery for a `C^3` trajectory `θ` on `[0, T]`. -/
theorem prop_alpha_recovery {d : ℕ} {β₁ β₂ ε δ T α₀ : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1) (hε : 0 < ε)
    (hδ : 0 < δ) (hδT : δ < T) (hα₀ : α₀ ∈ Ioo 0 δ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin d))
    (hθ : ContDiffOn ℝ 3 θ (Icc 0 T)) (hg : ContDiffOn ℝ 2 (fun t ↦ gradient f (θ t)) (Icc 0 T))
    (hgn : ContDiffOn ℝ 2 (fun t ↦ ‖gradient f (θ t)‖ ^ 2) (Icc 0 T)) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ α ∈ Ioo 0 α₀, let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
      (∀ t ∈ Icc δ T, 0 ≤ adamMoment2 cfg f θ t) →
      (∀ t ∈ Icc δ T, ε₀ ≤ adamEps cfg t) ∧
      (∀ t ∈ Icc δ T, ‖adamMoment1 cfg f θ t - firstOrderMoment1 cfg f θ t‖ ≤
        C * (cfg.lr / (1 - cfg.beta1)) ^ 2) ∧
      (∀ t ∈ Icc δ T, |adamMoment2 cfg f θ t - firstOrderMoment2 cfg f θ t| ≤
        C * (cfg.lr / (1 - cfg.beta2)) ^ 2) ∧
      (∀ t ∈ Icc δ T, ‖adamNormalizedForce cfg f θ t - firstOrderNormalizedForce cfg f θ t‖ ≤
        C * max ((cfg.lr / (1 - cfg.beta1)) ^ 2) (cfg.lr / (1 - cfg.beta2))) ∧
      (SolvesInertialAdamOn cfg f θ (Icc (δ - cfg.lr) (T - cfg.lr)) →
        ∀ t ∈ Icc (δ - cfg.lr) (T - cfg.lr),
          ‖deriv θ t - firstOrderDrift cfg f θ (t + cfg.lr)‖ ≤ C * adamRho cfg) := by
  have huI : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc (hδ.trans hδT)
  let bdd {E : Type} [SeminormedAddCommGroup E] {ψ : ℝ → E} (h : ContinuousOn ψ (Icc 0 T)) :=
    isCompact_Icc.exists_bound_of_continuousOn h
  obtain ⟨G₀, hG₀⟩ := bdd hg.continuousOn
  obtain ⟨G₂, hG₂⟩ := bdd (hg.continuousOn_iteratedDerivWithin le_rfl huI)
  obtain ⟨R₂, hR₂⟩ := bdd (hgn.continuousOn_iteratedDerivWithin le_rfl huI)
  obtain ⟨C_T, hCT⟩ := bdd (hθ.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) huI)
  obtain ⟨ε₀, hε₀, C, hC, H⟩ := alpha_recovery_uniform (d := d)
    (G₀ := G₀) (G₂ := G₂) (R₂ := R₂) (C_T := C_T) hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε hδ hδT hα₀
  refine ⟨ε₀, hε₀, C, hC, fun α hα hv2 ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := H α (Ioo_subset_Ioc_self hα) f θ hg hgn hG₀ hG₂ hR₂ hv2
  refine ⟨h1, h2, h3, h4, fun hsol ↦ h5 (fun t ht ↦ ?_) hsol⟩
  have ht_Ioo : t ∈ Ioo 0 T := ⟨by linarith [ht.1, hα.2, hα₀.2], by linarith [ht.2, hα.1]⟩
  rw [← iteratedDerivWithin_two_eq θ ht_Ioo]; exact hCT t (Ioo_subset_Icc_self ht_Ioo)
end Papers.arxiv_2602_09101
