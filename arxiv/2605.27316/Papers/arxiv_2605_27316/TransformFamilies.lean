module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kukyoung Jang, Taehyun Cho, Junrui Zhang,
   Ping Xu, Kyungjae Lee, "Probabilistic Smoothing with Ratio-Monotone Transforms for Global
   Optimization", arXiv:2605.27316 (v1), https://arxiv.org/abs/2605.27316. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27316.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Ratio-Monotone Transformation Families

This module defines and verifies monotonicity, nonnegativity, ratio-monotonicity, boundedness,
and unbounded ratio amplification (or its failure for softplus) across all seven transformation
families of Table 2 and Appendix A in `arXiv:2605.27316v1`:
`powerTransform`, `expTransform`, `softplusTransform`, `sigmoidPowerTransform`, `fracExpTransform`,
`powerExpHybrid`, and `hyperbolicTransform`. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.27316».powerTransform`: `(y + c)^θ`, with `isRatioMonotoneTransform_*` and
  `isAmplifyingOn_*`.
- `Papers.«arxiv-2605.27316».expTransform`: `exp(θ y)`.
- `Papers.«arxiv-2605.27316».softplusTransform`: `log(1 + exp(θ y))`, satisfying
  `isRatioMonotoneTransform_softplusTransform`, `tendsto_softplusTransform_ratio`, and
  `not_isAmplifyingOn_softplusTransform`.
- `Papers.«arxiv-2605.27316».sigmoidPowerTransform`: `sigmoid(α y)^θ` with uniform bound
  `sigmoidPowerTransform_le_one`.
- `Papers.«arxiv-2605.27316».fracExpTransform`,
  `Papers.«arxiv-2605.27316».powerExpHybrid`,
  `Papers.«arxiv-2605.27316».hyperbolicTransform`: fractional exponential, power-exponential hybrid,
  and hyperbolic sine transformations.

## Source correspondence

- `arXiv:2605.27316v1`, Section 4 (Table 2 `\label{tab:transforms}`, `\label{asm:g-essential}`,
  `\label{asm:g-ratio}`) and Appendix A (`\label{sec:transform-check}`).
-/

public section

namespace Papers.arxiv_2605_27316

open Set Filter
open scoped Topology

section TransformationFamilies

private lemma isRatioMonotoneTransform_of_subset {g : ℝ → ℝ → ℝ} {D : Set ℝ}
    (h : IsRatioMonotoneOn g D) (hsub : Ioi 0 ⊆ D) : IsRatioMonotoneTransform g := by
  rw [isRatioMonotoneTransform_iff, isRatioMonotoneOn_iff]
  exact fun a ha b hb hba ↦ (isRatioMonotoneOn_iff.mp h) a (hsub ha) b (hsub hb) hba

private lemma strictMonoOn_div_of_log_deriv {u v h : ℝ → ℝ} {A B : ℝ}
    (hB : 0 < B) (hBA : B < A) (hh : StrictMonoOn h (Ioi 0))
    (hu : ∀ θ ∈ Ioi (0 : ℝ), 0 < u θ) (hv : ∀ θ ∈ Ioi (0 : ℝ), 0 < v θ)
    (hderiv : ∀ θ ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t ↦ Real.log (u t) - Real.log (v t))
        (θ⁻¹ * (h (θ * A) - h (θ * B))) θ) :
    StrictMonoOn (fun θ ↦ u θ / v θ) (Ioi 0) := by
  have hmono : StrictMonoOn (fun θ ↦ Real.log (u θ) - Real.log (v θ)) (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun θ hθ ↦ (hderiv θ hθ).continuousAt.continuousWithinAt) fun θ hθ ↦ by
        rw [interior_Ioi] at hθ; rw [(hderiv θ hθ).deriv]
        exact mul_pos (inv_pos.mpr hθ.out) (sub_pos.mpr (hh (mul_pos hθ.out hB)
          (mul_pos hθ.out (lt_trans hB hBA)) (mul_lt_mul_of_pos_left hBA hθ.out)))
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  rw [← Real.log_lt_log_iff (div_pos (hu θ₁ hθ₁) (hv θ₁ hθ₁)) (div_pos (hu θ₂ hθ₂) (hv θ₂ hθ₂)),
    Real.log_div (hu θ₁ hθ₁).ne' (hv θ₁ hθ₁).ne', Real.log_div (hu θ₂ hθ₂).ne' (hv θ₂ hθ₂).ne']
  exact hmono hθ₁ hθ₂ hlt

/-- Power transformation `g(θ, y) = (y + c)^θ` for `y > -c`. -/
noncomputable def powerTransform (c θ y : ℝ) : ℝ := (y + c) ^ θ

lemma powerTransform_def (c θ : ℝ) : powerTransform c θ = fun y ↦ (y + c) ^ θ := by rfl

@[simp]
lemma powerTransform_apply (c θ y : ℝ) : powerTransform c θ y = (y + c) ^ θ := by rfl

lemma powerTransform_nonneg {c θ y : ℝ} (hy : y ∈ Ici (-c)) : 0 ≤ powerTransform c θ y :=
  Real.rpow_nonneg (by linarith [hy.out]) θ

lemma powerTransform_pos {c θ y : ℝ} (hy : y ∈ Ioi (-c)) : 0 < powerTransform c θ y :=
  Real.rpow_pos_of_pos (by linarith [hy.out]) θ

lemma strictMonoOn_powerTransform (c : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    StrictMonoOn (powerTransform c θ) (Ici (-c)) := fun _ hy₁ _ _ hlt ↦
  Real.rpow_lt_rpow (by linarith [hy₁.out]) (by linarith) hθ

theorem isRatioMonotoneOn_powerTransform (c : ℝ) :
    IsRatioMonotoneOn (powerTransform c) (Ioi (-c)) := by
  rw [isRatioMonotoneOn_iff]; intro a ha b hb hba θ₁ _ θ₂ _ hlt
  have ha' : 0 < a + c := by linarith [ha.out]
  have hb' : 0 < b + c := by linarith [hb.out]
  simp only [powerTransform_apply, ← Real.div_rpow ha'.le hb'.le]
  exact Real.rpow_lt_rpow_of_exponent_lt ((one_lt_div hb').mpr (by linarith)) hlt

theorem isRatioMonotoneTransform_powerTransform {c : ℝ} (hc : 0 ≤ c) :
    IsRatioMonotoneTransform (powerTransform c) :=
  isRatioMonotoneTransform_of_subset (isRatioMonotoneOn_powerTransform c)
    (Ioi_subset_Ioi (by linarith))

theorem isAmplifyingOn_powerTransform (c : ℝ) :
    IsAmplifyingOn (powerTransform c) (Ioi (-c)) := by
  rw [isAmplifyingOn_iff]; intro a ha b hb hba
  have ha' : 0 < a + c := by linarith [ha.out]
  have hb' : 0 < b + c := by linarith [hb.out]
  have hfun : (fun θ : ℝ ↦ powerTransform c θ a / powerTransform c θ b) =
      fun θ : ℝ ↦ ((a + c) / (b + c)) ^ θ :=
    funext fun θ ↦ by simp [Real.div_rpow ha'.le hb'.le]
  rw [hfun]
  exact tendsto_rpow_atTop_of_base_gt_one _ ((one_lt_div hb').mpr (by linarith))

/-- Exponential transformation `g(θ, y) = exp(θ y)`. -/
noncomputable def expTransform (θ y : ℝ) : ℝ := Real.exp (θ * y)

lemma expTransform_def (θ : ℝ) : expTransform θ = fun y ↦ Real.exp (θ * y) := by rfl

@[simp]
lemma expTransform_apply (θ y : ℝ) : expTransform θ y = Real.exp (θ * y) := by rfl

theorem isMonotoneTransform_expTransform : IsMonotoneTransform expTransform := by
  rw [isMonotoneTransform_iff]
  exact fun _ hθ _ _ hlt ↦ Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hθ)

theorem isNonnegTransform_expTransform : IsNonnegTransform expTransform := by
  rw [isNonnegTransform_iff]; exact fun _ _ _ ↦ (Real.exp_pos _).le

theorem isRatioMonotoneOn_expTransform : IsRatioMonotoneOn expTransform univ := by
  rw [isRatioMonotoneOn_iff]; intro a _ b _ hba θ₁ _ θ₂ _ hlt
  simp only [expTransform_apply, ← Real.exp_sub]; exact Real.exp_lt_exp.mpr (by nlinarith)

theorem isRatioMonotoneTransform_expTransform : IsRatioMonotoneTransform expTransform :=
  isRatioMonotoneTransform_of_subset isRatioMonotoneOn_expTransform (subset_univ _)

theorem isAmplifyingOn_expTransform : IsAmplifyingOn expTransform univ := by
  rw [isAmplifyingOn_iff]; intro a _ b _ hba
  rw [show (fun θ : ℝ ↦ expTransform θ a / expTransform θ b) =
      fun θ : ℝ ↦ Real.exp (θ * (a - b)) from funext fun θ ↦ by simp [← Real.exp_sub, mul_sub]]
  exact Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.mpr hba))

/-- Softplus (log-exp) transformation `g(θ, y) = log(1 + exp(θ y))`. -/
noncomputable def softplusTransform (θ y : ℝ) : ℝ := Real.log (1 + Real.exp (θ * y))

lemma softplusTransform_def (θ : ℝ) :
    softplusTransform θ = fun y ↦ Real.log (1 + Real.exp (θ * y)) := by rfl

@[simp]
lemma softplusTransform_apply (θ y : ℝ) :
    softplusTransform θ y = Real.log (1 + Real.exp (θ * y)) := by rfl

lemma softplusTransform_pos (θ y : ℝ) : 0 < softplusTransform θ y :=
  Real.log_pos (by linarith [Real.exp_pos (θ * y)])

theorem isMonotoneTransform_softplusTransform : IsMonotoneTransform softplusTransform := by
  rw [isMonotoneTransform_iff]; intro θ hθ y₁ y₂ hlt
  exact Real.log_lt_log (by positivity)
    (by linarith [Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hθ)])

theorem isNonnegTransform_softplusTransform : IsNonnegTransform softplusTransform := by
  rw [isNonnegTransform_iff]; exact fun θ _ y ↦ (softplusTransform_pos θ y).le

private lemma strictMonoOn_softplusAux :
    StrictMonoOn (fun t : ℝ ↦ t * Real.sigmoid t / Real.log (1 + Real.exp t)) (Ioi 0) := by
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt
      (fun u : ℝ ↦ u * Real.sigmoid u / Real.log (1 + Real.exp u))
      (((Real.sigmoid t + t * (Real.sigmoid t * (1 - Real.sigmoid t))) *
          Real.log (1 + Real.exp t) - t * Real.sigmoid t * Real.sigmoid t) /
        Real.log (1 + Real.exp t) ^ 2) t := fun t _ ↦ by
    have hLpos : 0 < Real.log (1 + Real.exp t) := Real.log_pos (by linarith [Real.exp_pos t])
    exact (((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_sigmoid t)).fun_div
      (Real.hasDerivAt_log_one_add_exp t) hLpos.ne').congr_deriv (by ring)
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Ioi] at ht; rw [(hderiv t ht).deriv]
  set L := Real.log (1 + Real.exp t)
  have hLpos : 0 < L := Real.log_pos (by linarith [Real.exp_pos t])
  have hL_gt : t < L := by
    have h := Real.log_lt_log (Real.exp_pos t) (by linarith : Real.exp t < 1 + Real.exp t)
    rwa [Real.log_exp] at h
  have hden_ne : 1 + Real.exp t ≠ 0 := by positivity
  have hsig_eq : Real.sigmoid t = Real.exp t / (1 + Real.exp t) := by
    rw [Real.sigmoid_def, Real.exp_neg]; field_simp [(Real.exp_pos t).ne']; ring
  have hmul : Real.sigmoid t * (1 + Real.exp t) = Real.exp t := by
    rw [hsig_eq]; field_simp [hden_ne]
  have h1sub : 1 - Real.sigmoid t = (1 + Real.exp t)⁻¹ := by
    rw [hsig_eq]; field_simp [hden_ne]; ring
  have hfac : (Real.sigmoid t + t * (Real.sigmoid t * (1 - Real.sigmoid t))) * L -
      t * Real.sigmoid t * Real.sigmoid t =
      Real.sigmoid t / (1 + Real.exp t) * ((1 + Real.exp t + t) * L - t * Real.exp t) := by
    rw [h1sub]; field_simp [hden_ne]; linear_combination -t * Real.sigmoid t * hmul
  refine div_pos ?_ (sq_pos_of_pos hLpos); rw [hfac]
  refine mul_pos (div_pos (Real.sigmoid_pos t) (by positivity)) ?_
  have hgt1 := mul_lt_mul_of_pos_left hL_gt
    (by linarith [ht.out, Real.exp_pos t] : 0 < 1 + Real.exp t + t)
  nlinarith [ht.out]

theorem isRatioMonotoneTransform_softplusTransform :
    IsRatioMonotoneTransform softplusTransform := by
  rw [isRatioMonotoneTransform_iff, isRatioMonotoneOn_iff]; intro a ha b hb hba
  refine strictMonoOn_div_of_log_deriv hb.out hba strictMonoOn_softplusAux
    (fun θ _ ↦ softplusTransform_pos θ a) (fun θ _ ↦ softplusTransform_pos θ b) fun θ hθ ↦ ?_
  have hda : HasDerivAt (fun t ↦ softplusTransform t a) (Real.sigmoid (θ * a) * a) θ := by
    simpa [softplusTransform_apply, Function.comp_def, one_mul] using
      (Real.hasDerivAt_log_one_add_exp (θ * a)).comp θ ((hasDerivAt_id' θ).mul_const a)
  have hdb : HasDerivAt (fun t ↦ softplusTransform t b) (Real.sigmoid (θ * b) * b) θ := by
    simpa [softplusTransform_apply, Function.comp_def, one_mul] using
      (Real.hasDerivAt_log_one_add_exp (θ * b)).comp θ ((hasDerivAt_id' θ).mul_const b)
  exact ((hda.log (softplusTransform_pos θ a).ne').fun_sub
    (hdb.log (softplusTransform_pos θ b).ne')).congr_deriv (by
      simp only [softplusTransform_apply]; field_simp [hθ.out.ne'])

/-- For `a, b > 0`, the softplus ratio converges to `a / b` (finite) as `θ → +∞`. -/
theorem tendsto_softplusTransform_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun θ : ℝ ↦ softplusTransform θ a / softplusTransform θ b) atTop (𝓝 (a / b)) := by
  have hdiv : ∀ y : ℝ, 0 < y → Tendsto (fun θ : ℝ ↦ softplusTransform θ y / θ) atTop (𝓝 y) := by
    intro y hy
    have hev : (fun θ : ℝ ↦ softplusTransform θ y / θ) =ᶠ[atTop]
        fun θ : ℝ ↦ y + Real.log (1 + Real.exp (-(θ * y))) / θ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
      have hfact : 1 + Real.exp (θ * y) = Real.exp (θ * y) * (1 + Real.exp (-(θ * y))) := by
        rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
      rw [softplusTransform_apply, hfact, Real.log_mul (Real.exp_pos _).ne' (by positivity),
        Real.log_exp]; field_simp [hθ.ne']
    have h1 : Tendsto (fun θ : ℝ ↦ 1 + Real.exp (-(θ * y))) atTop (𝓝 1) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hy))).const_add 1
    have hlog : Tendsto (fun θ : ℝ ↦ Real.log (1 + Real.exp (-(θ * y)))) atTop (𝓝 0) := by
      simpa [Real.log_one] using h1.log one_ne_zero
    have hlim : Tendsto (fun θ : ℝ ↦ y + Real.log (1 + Real.exp (-(θ * y))) / θ) atTop (𝓝 y) := by
      simpa using (hlog.div_atTop tendsto_id).const_add y
    exact hlim.congr' hev.symm
  refine ((hdiv a ha).div (hdiv b hb) hb.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
  dsimp only [Pi.div_apply]; field_simp [hθ.ne']

/-- Softplus is ratio-monotone on `(0, ∞)` but does not satisfy unbounded ratio amplification. -/
theorem not_isAmplifyingOn_softplusTransform :
    ¬ IsAmplifyingOn softplusTransform (Ioi 0) := fun h ↦
  not_tendsto_nhds_of_tendsto_atTop
    ((isAmplifyingOn_iff.mp h) 2 (by norm_num) 1 (by norm_num) (by norm_num)) (2 / 1)
    (tendsto_softplusTransform_ratio (a := 2) (b := 1) (by norm_num) (by norm_num))

/-- Sigmoid--power transformation `g(θ, y) = σ(α y)^θ` (`0 < α`), uniformly bounded by `1`. -/
noncomputable def sigmoidPowerTransform (α θ y : ℝ) : ℝ := (Real.sigmoid (α * y)) ^ θ

lemma sigmoidPowerTransform_def (α θ : ℝ) :
    sigmoidPowerTransform α θ = fun y ↦ (Real.sigmoid (α * y)) ^ θ := by rfl

@[simp]
lemma sigmoidPowerTransform_apply (α θ y : ℝ) :
    sigmoidPowerTransform α θ y = (Real.sigmoid (α * y)) ^ θ := by rfl

theorem isMonotoneTransform_sigmoidPowerTransform {α : ℝ} (hα : 0 < α) :
    IsMonotoneTransform (sigmoidPowerTransform α) := by
  rw [isMonotoneTransform_iff]
  exact fun _ hθ _ _ hlt ↦ Real.rpow_lt_rpow (Real.sigmoid_nonneg _)
    (Real.sigmoid_lt (mul_lt_mul_of_pos_left hlt hα)) hθ

theorem isNonnegTransform_sigmoidPowerTransform (α : ℝ) :
    IsNonnegTransform (sigmoidPowerTransform α) := by
  rw [isNonnegTransform_iff]; exact fun θ _ _ ↦ Real.rpow_nonneg (Real.sigmoid_nonneg _) θ

lemma sigmoidPowerTransform_pos (α θ y : ℝ) : 0 < sigmoidPowerTransform α θ y :=
  Real.rpow_pos_of_pos (Real.sigmoid_pos _) θ

/-- Boundedness constant `G_θ = 1` for the sigmoid--power transformation. -/
theorem sigmoidPowerTransform_le_one (α : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (y : ℝ) :
    sigmoidPowerTransform α θ y ≤ 1 :=
  Real.rpow_le_one (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _) hθ

theorem isRatioMonotoneOn_sigmoidPowerTransform {α : ℝ} (hα : 0 < α) :
    IsRatioMonotoneOn (sigmoidPowerTransform α) univ := by
  rw [isRatioMonotoneOn_iff]; intro a _ b _ hba θ₁ _ θ₂ _ hlt
  simp only [sigmoidPowerTransform_apply,
    ← Real.div_rpow (Real.sigmoid_pos _).le (Real.sigmoid_pos _).le]
  exact Real.rpow_lt_rpow_of_exponent_lt
    ((one_lt_div (Real.sigmoid_pos _)).mpr (Real.sigmoid_lt (mul_lt_mul_of_pos_left hba hα))) hlt

theorem isRatioMonotoneTransform_sigmoidPowerTransform {α : ℝ} (hα : 0 < α) :
    IsRatioMonotoneTransform (sigmoidPowerTransform α) :=
  isRatioMonotoneTransform_of_subset (isRatioMonotoneOn_sigmoidPowerTransform hα) (subset_univ _)

theorem isAmplifyingOn_sigmoidPowerTransform {α : ℝ} (hα : 0 < α) :
    IsAmplifyingOn (sigmoidPowerTransform α) univ := by
  rw [isAmplifyingOn_iff]; intro a _ b _ hba
  rw [show (fun θ : ℝ ↦ sigmoidPowerTransform α θ a / sigmoidPowerTransform α θ b) =
      fun θ : ℝ ↦ (Real.sigmoid (α * a) / Real.sigmoid (α * b)) ^ θ from
    funext fun θ ↦ by simp [Real.div_rpow (Real.sigmoid_pos _).le (Real.sigmoid_pos _).le]]
  exact tendsto_rpow_atTop_of_base_gt_one _
    ((one_lt_div (Real.sigmoid_pos _)).mpr (Real.sigmoid_lt (mul_lt_mul_of_pos_left hba hα)))

/-- Fractional exponential transformation `g(θ, y) = exp(θ * max(y, 0)^α)` (`0 < α`). -/
noncomputable def fracExpTransform (α θ y : ℝ) : ℝ := Real.exp (θ * (max y 0) ^ α)

lemma fracExpTransform_def (α θ : ℝ) :
    fracExpTransform α θ = fun y ↦ Real.exp (θ * (max y 0) ^ α) := by rfl

@[simp]
lemma fracExpTransform_apply (α θ y : ℝ) :
    fracExpTransform α θ y = Real.exp (θ * (max y 0) ^ α) := by rfl

theorem isNonnegTransform_fracExpTransform (α : ℝ) :
    IsNonnegTransform (fracExpTransform α) := by
  rw [isNonnegTransform_iff]; exact fun _ _ _ ↦ (Real.exp_pos _).le

lemma monotone_fracExpTransform {α θ : ℝ} (hα : 0 ≤ α) (hθ : 0 ≤ θ) :
    Monotone (fracExpTransform α θ) := fun _ _ hle ↦
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 hle) hα) hθ)

lemma strictMonoOn_fracExpTransform {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    StrictMonoOn (fracExpTransform α θ) (Ici 0) := fun _ hy₁ _ hy₂ hlt ↦ by
  simp only [fracExpTransform_apply, max_eq_left hy₁.out, max_eq_left hy₂.out]
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hy₁.out hlt hα) hθ)

theorem isRatioMonotoneTransform_fracExpTransform {α : ℝ} (hα : 0 < α) :
    IsRatioMonotoneTransform (fracExpTransform α) := by
  rw [isRatioMonotoneTransform_iff, isRatioMonotoneOn_iff]; intro a ha b hb hba θ₁ _ θ₂ _ hlt
  simp only [fracExpTransform_apply, max_eq_left ha.out.le, max_eq_left hb.out.le, ← Real.exp_sub]
  have hpow : b ^ α < a ^ α := Real.rpow_lt_rpow hb.out.le hba hα
  exact Real.exp_lt_exp.mpr (by nlinarith)

theorem isAmplifyingOn_fracExpTransform {α : ℝ} (hα : 0 < α) :
    IsAmplifyingOn (fracExpTransform α) (Ioi 0) := by
  rw [isAmplifyingOn_iff]; intro a ha b hb hba
  rw [show (fun θ : ℝ ↦ fracExpTransform α θ a / fracExpTransform α θ b) =
      fun θ : ℝ ↦ Real.exp (θ * (a ^ α - b ^ α)) from funext fun θ ↦ by
        simp [max_eq_left ha.out.le, max_eq_left hb.out.le, ← Real.exp_sub, mul_sub]]
  exact Real.tendsto_exp_atTop.comp
    (tendsto_id.atTop_mul_const (sub_pos.mpr (Real.rpow_lt_rpow hb.out.le hba hα)))

/-- Power--exponential hybrid transformation `g(θ, y) = (y + c)^β * exp(θ y)` (`0 ≤ β`,
`y > -c`). -/
noncomputable def powerExpHybrid (c β θ y : ℝ) : ℝ := (y + c) ^ β * Real.exp (θ * y)

lemma powerExpHybrid_def (c β θ : ℝ) :
    powerExpHybrid c β θ = fun y ↦ (y + c) ^ β * Real.exp (θ * y) := by rfl

@[simp]
lemma powerExpHybrid_apply (c β θ y : ℝ) :
    powerExpHybrid c β θ y = (y + c) ^ β * Real.exp (θ * y) := by rfl

lemma powerExpHybrid_nonneg {c β θ y : ℝ} (hy : y ∈ Ici (-c)) : 0 ≤ powerExpHybrid c β θ y :=
  mul_nonneg (Real.rpow_nonneg (by linarith [hy.out]) β) (Real.exp_pos _).le

lemma powerExpHybrid_pos {c β θ y : ℝ} (hy : y ∈ Ioi (-c)) : 0 < powerExpHybrid c β θ y :=
  mul_pos (Real.rpow_pos_of_pos (by linarith [hy.out]) β) (Real.exp_pos _)

lemma strictMonoOn_powerExpHybrid (c : ℝ) {β θ : ℝ} (hβ : 0 ≤ β) (hθ : 0 < θ) :
    StrictMonoOn (powerExpHybrid c β θ) (Ici (-c)) := by
  intro y₁ hy₁ y₂ _ hlt; simp only [powerExpHybrid_apply]
  have hy2 : 0 < y₂ + c := by linarith [hy₁.out]
  rcases eq_or_lt_of_le (show 0 ≤ y₁ + c by linarith [hy₁.out]) with hy1_eq | hy1_pos
  · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · simp only [Real.rpow_zero, one_mul]
      exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hθ)
    · rw [← hy1_eq, Real.zero_rpow hβ_pos.ne', zero_mul]
      exact mul_pos (Real.rpow_pos_of_pos hy2 β) (Real.exp_pos _)
  · exact mul_lt_mul' (Real.rpow_le_rpow hy1_pos.le (by linarith) hβ)
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hθ))
      (Real.exp_pos _).le (Real.rpow_pos_of_pos hy2 β)

theorem isRatioMonotoneOn_powerExpHybrid (c β : ℝ) :
    IsRatioMonotoneOn (powerExpHybrid c β) (Ioi (-c)) := by
  rw [isRatioMonotoneOn_iff]; intro a ha b hb hba θ₁ _ θ₂ _ hlt
  have hfac : 0 < (a + c) ^ β / (b + c) ^ β :=
    div_pos (Real.rpow_pos_of_pos (by linarith [ha.out]) β)
      (Real.rpow_pos_of_pos (by linarith [hb.out]) β)
  simp only [powerExpHybrid_apply, mul_div_mul_comm, ← Real.exp_sub]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hfac

theorem isRatioMonotoneTransform_powerExpHybrid {c : ℝ} (hc : 0 ≤ c) (β : ℝ) :
    IsRatioMonotoneTransform (powerExpHybrid c β) :=
  isRatioMonotoneTransform_of_subset (isRatioMonotoneOn_powerExpHybrid c β)
    (Ioi_subset_Ioi (by linarith))

theorem isAmplifyingOn_powerExpHybrid (c β : ℝ) :
    IsAmplifyingOn (powerExpHybrid c β) (Ioi (-c)) := by
  rw [isAmplifyingOn_iff]; intro a ha b hb hba
  rw [show (fun θ : ℝ ↦ powerExpHybrid c β θ a / powerExpHybrid c β θ b) =
      fun θ : ℝ ↦ ((a + c) ^ β / (b + c) ^ β) * Real.exp (θ * (a - b)) from
    funext fun θ ↦ by simp [mul_div_mul_comm, ← Real.exp_sub, mul_sub]]
  exact (Real.tendsto_exp_atTop.comp
    (tendsto_id.atTop_mul_const (sub_pos.mpr hba))).const_mul_atTop
    (div_pos (Real.rpow_pos_of_pos (by linarith [ha.out]) β)
      (Real.rpow_pos_of_pos (by linarith [hb.out]) β))

/-- Hyperbolic variant transformation `g(θ, y) = max(0, sinh(θ(y + c)))`. -/
noncomputable def hyperbolicTransform (c θ y : ℝ) : ℝ := max 0 (Real.sinh (θ * (y + c)))

lemma hyperbolicTransform_def (c θ : ℝ) :
    hyperbolicTransform c θ = fun y ↦ max 0 (Real.sinh (θ * (y + c))) := by rfl

@[simp]
lemma hyperbolicTransform_apply (c θ y : ℝ) :
    hyperbolicTransform c θ y = max 0 (Real.sinh (θ * (y + c))) := by rfl

theorem isNonnegTransform_hyperbolicTransform (c : ℝ) :
    IsNonnegTransform (hyperbolicTransform c) := by
  rw [isNonnegTransform_iff]; exact fun _ _ _ ↦ le_max_left _ _

lemma monotone_hyperbolicTransform (c : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    Monotone (hyperbolicTransform c θ) := fun _ _ hle ↦
  max_le_max_left 0
    (Real.sinh_strictMono.monotone (mul_le_mul_of_nonneg_left (by linarith) hθ))

lemma strictMonoOn_hyperbolicTransform (c : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    StrictMonoOn (hyperbolicTransform c θ) (Ici (-c)) := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
  have h1 : 0 ≤ Real.sinh (θ * (y₁ + c)) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg hθ.le (by linarith [hy₁.out]))
  have h2 : 0 ≤ Real.sinh (θ * (y₂ + c)) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg hθ.le (by linarith [hy₂.out]))
  simp only [hyperbolicTransform_apply, max_eq_right h1, max_eq_right h2]
  exact Real.sinh_strictMono (mul_lt_mul_of_pos_left (by linarith) hθ)

private lemma strictMonoOn_mul_coth :
    StrictMonoOn (fun t : ℝ ↦ t * Real.cosh t / Real.sinh t) (Ioi 0) := by
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun u : ℝ ↦ u * Real.cosh u / Real.sinh u)
      ((Real.sinh t * Real.cosh t - t) / Real.sinh t ^ 2) t := fun t ht ↦ by
    have hsh : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.mpr ht.out).ne'
    exact (((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t)).fun_div
      (Real.hasDerivAt_sinh t) hsh).congr_deriv (by
        field_simp [hsh]; linear_combination -t * Real.cosh_sq_sub_sinh_sq t)
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Ioi] at ht; rw [(hderiv t ht).deriv]
  have hψ : ∀ u : ℝ, HasDerivAt (fun s ↦ Real.sinh s * Real.cosh s - s)
      (2 * Real.sinh u ^ 2) u := fun u ↦
    (((Real.hasDerivAt_sinh u).fun_mul (Real.hasDerivAt_cosh u)).fun_sub
      (hasDerivAt_id' u)).congr_deriv (by nlinarith [Real.cosh_sq_sub_sinh_sq u])
  have hlt := strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun u _ ↦ (hψ u).continuousAt.continuousWithinAt)
    (fun u hu ↦ by
      rw [interior_Ici] at hu; rw [(hψ u).deriv]
      exact mul_pos zero_lt_two (sq_pos_of_pos (Real.sinh_pos_iff.mpr hu)))
    (le_refl 0) ht.out.le ht.out
  simp only [Real.sinh_zero, zero_mul, sub_zero] at hlt
  exact div_pos hlt (sq_pos_of_pos (Real.sinh_pos_iff.mpr ht.out))

theorem isRatioMonotoneOn_hyperbolicTransform (c : ℝ) :
    IsRatioMonotoneOn (hyperbolicTransform c) (Ioi (-c)) := by
  rw [isRatioMonotoneOn_iff]; intro a ha b hb hba
  have ha' : 0 < a + c := by linarith [ha.out]
  have hb' : 0 < b + c := by linarith [hb.out]
  have hmono := strictMonoOn_div_of_log_deriv hb' (by linarith : b + c < a + c)
    strictMonoOn_mul_coth
    (fun θ hθ ↦ Real.sinh_pos_iff.mpr (mul_pos hθ.out ha'))
    (fun θ hθ ↦ Real.sinh_pos_iff.mpr (mul_pos hθ.out hb')) fun θ hθ ↦ by
      have hsa := Real.sinh_pos_iff.mpr (mul_pos hθ.out ha')
      have hsb := Real.sinh_pos_iff.mpr (mul_pos hθ.out hb')
      exact ((((hasDerivAt_id' θ).mul_const (a + c)).sinh.log hsa.ne').fun_sub
        (((hasDerivAt_id' θ).mul_const (b + c)).sinh.log hsb.ne')).congr_deriv
        (by field_simp [hθ.out.ne', hsa.ne', hsb.ne'])
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have hsa1 := Real.sinh_pos_iff.mpr (mul_pos hθ₁.out ha')
  have hsb1 := Real.sinh_pos_iff.mpr (mul_pos hθ₁.out hb')
  have hsa2 := Real.sinh_pos_iff.mpr (mul_pos hθ₂.out ha')
  have hsb2 := Real.sinh_pos_iff.mpr (mul_pos hθ₂.out hb')
  simp only [hyperbolicTransform_apply, max_eq_right hsa1.le, max_eq_right hsb1.le,
    max_eq_right hsa2.le, max_eq_right hsb2.le]
  exact hmono hθ₁ hθ₂ hlt

theorem isRatioMonotoneTransform_hyperbolicTransform {c : ℝ} (hc : 0 ≤ c) :
    IsRatioMonotoneTransform (hyperbolicTransform c) :=
  isRatioMonotoneTransform_of_subset (isRatioMonotoneOn_hyperbolicTransform c)
    (Ioi_subset_Ioi (by linarith))

theorem isAmplifyingOn_hyperbolicTransform (c : ℝ) :
    IsAmplifyingOn (hyperbolicTransform c) (Ioi (-c)) := by
  rw [isAmplifyingOn_iff]; intro a ha b hb hba
  have ha' : 0 < a + c := by linarith [ha.out]
  have hb' : 0 < b + c := by linarith [hb.out]
  refine tendsto_atTop_mono' atTop ?_
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.mpr hba)))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
  have hsa : 0 < Real.sinh (θ * (a + c)) := Real.sinh_pos_iff.mpr (mul_pos hθ ha')
  have hsb : 0 < Real.sinh (θ * (b + c)) := Real.sinh_pos_iff.mpr (mul_pos hθ hb')
  simp only [hyperbolicTransform_apply, max_eq_right hsa.le, max_eq_right hsb.le,
    Function.comp_apply, id_eq]
  rw [le_div_iff₀ hsb, Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp (θ * (a - b)) * Real.exp (θ * (b + c)) = Real.exp (θ * (a + c)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(θ * (a + c))) ≤ Real.exp (θ * (a - b)) * Real.exp (-(θ * (b + c))) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  linarith [h1, h2]

end TransformationFamilies

end Papers.arxiv_2605_27316
