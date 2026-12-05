module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibin Ye, Hao Ge, Gong Cheng, "A Note on
   the Point-Clothoid Distance Algorithm", arXiv:2609.10179, https://arxiv.org/abs/2609.10179.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10179.Normalization

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Evolute Angle Parametrization and Change-of-Variable Integrals

Formalizes the tangent-angle parametrization `sAlpha`, the five division points `s₀..s₄`
(`0, π/2, π, 3π/2, 2π`), the `θ`-integral formulas for `evolute` coordinates, the limiting
behavior as `s → 0⁺` when `k₀ = 0`, and positivity of `x(s_{2π})` and `x_e(s_α)`.

## Main declarations

- **Angle parametrization**: `sAlpha`, `divAngle`, `divParam`, `curvature_sAlpha`, `angle_sAlpha`,
  `sAlpha_angle`, `strictMonoOn_sAlpha`, `hasDerivAt_sAlpha`.
- **Evolute `θ`-integrals & limits**: `evoluteWeight`, `evolute_zero_sub_eq_integral`,
  `evolute_one_sub_eq_integral`, `evolute_zero_tendsto_zero`, `evolute_one_tendsto_atTop`.
- **Positivity**: `evolute_apply_zero_pos_of_pos`, `point_sTwoPi_zero_eq_evolute`,
  `point_sTwoPi_zero_pos`, `divX_pos`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2609.10179):
- Section 3.1 (`L202-L206`, `L427-L435`): `sAlpha`, `divParam`, `k₀ = 0` limits.
- Section 3.2 (`\label{eq:positive-x-displacements}`, `L487-L498`): `point_sTwoPi_zero_pos`,
  `evolute_apply_zero_pos_of_pos`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2609_10179

/-! ### 1. Tangent-Angle Parametrization and Division Parameters -/

/-- Normalized arc-length parameter `s_α = (-k₀ + √(k₀^2 + 2 k α)) / k` achieving tangent
angle `α ≥ 0` when `k > 0` and `k₀ ≥ 0`. -/
noncomputable def sAlpha (k₀ k α : ℝ) : ℝ :=
  (-k₀ + √(k₀ ^ 2 + 2 * k * α)) / k

/-- Definitional unfolding of `sAlpha`. -/
theorem sAlpha_def (k₀ k α : ℝ) : sAlpha k₀ k α = (-k₀ + √(k₀ ^ 2 + 2 * k * α)) / k := by rfl

@[simp]
theorem sAlpha_zero {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) : sAlpha k₀ k 0 = 0 := by
  simp [sAlpha_def, Real.sqrt_sq hk₀]

/-- At `α = 2 * π`, `sAlpha k₀ k (2 * π)` coincides with `sTwoPi k₀ k`. -/
theorem sAlpha_two_pi (k₀ k : ℝ) : sAlpha k₀ k (2 * Real.pi) = sTwoPi k₀ k := by
  rw [sAlpha_def, sTwoPi_def]; ring_nf

/-- Nonnegativity of `sAlpha k₀ k α` when `0 ≤ k₀`, `0 < k`, and `0 ≤ α`. -/
theorem sAlpha_nonneg {k₀ k α : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k) (hα : 0 ≤ α) :
    0 ≤ sAlpha k₀ k α := by
  rw [sAlpha_def]
  have hle : k₀ ≤ √(k₀ ^ 2 + 2 * k * α) := by
    conv_lhs => rw [← Real.sqrt_sq hk₀]
    exact Real.sqrt_le_sqrt (by nlinarith)
  exact div_nonneg (by linarith) hk.le

/-- Positivity of `sAlpha k₀ k α` when `0 ≤ k₀`, `0 < k`, and `0 < α`. -/
theorem sAlpha_pos {k₀ k α : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k) (hα : 0 < α) :
    0 < sAlpha k₀ k α := by
  rw [sAlpha_def]
  have hlt : k₀ < √(k₀ ^ 2 + 2 * k * α) := by
    conv_lhs => rw [← Real.sqrt_sq hk₀]
    exact Real.sqrt_lt_sqrt (sq_nonneg k₀) (by nlinarith)
  exact div_pos (by linarith) hk

/-- Curvature at `sAlpha k₀ k α` equals `√(k₀^2 + 2 * k * α)`. -/
theorem curvature_sAlpha {k₀ k α : ℝ} (hk : 0 < k) :
    curvature k₀ k (sAlpha k₀ k α) = √(k₀ ^ 2 + 2 * k * α) := by
  rw [curvature_def, sAlpha_def]
  field_simp [hk.ne']
  ring

/-- Positivity of `curvature k₀ k (sAlpha k₀ k α)` when `0 < k₀^2 + 2 * k * α`. -/
theorem curvature_sAlpha_pos {k₀ k α : ℝ} (hk : 0 < k) (hα : 0 < k₀ ^ 2 + 2 * k * α) :
    0 < curvature k₀ k (sAlpha k₀ k α) := by
  rw [curvature_sAlpha hk]; exact Real.sqrt_pos.mpr hα

/-- Normalized tangent angle at `sAlpha k₀ k α` equals `α`. -/
theorem angle_sAlpha {k₀ k α : ℝ} (hk : 0 < k) (hα : 0 ≤ k₀ ^ 2 + 2 * k * α) :
    angle 0 k₀ k (sAlpha k₀ k α) = α := by
  rw [angle_def, sAlpha_def]
  have hsq : √(k₀ ^ 2 + 2 * k * α) ^ 2 = k₀ ^ 2 + 2 * k * α := Real.sq_sqrt hα
  field_simp [hk.ne']
  rw [show k * 2 * α = 2 * k * α by ring]
  linear_combination hsq

/-- Inverse identity `sAlpha k₀ k (angle 0 k₀ k s) = s` for `0 ≤ s`, `0 ≤ k₀`, `0 < k`. -/
theorem sAlpha_angle {k₀ k s : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k) (hs : 0 ≤ s) :
    sAlpha k₀ k (angle 0 k₀ k s) = s := by
  rw [sAlpha_def, angle_def]
  have hrad : k₀ ^ 2 + 2 * k * (k * s ^ 2 / 2 + k₀ * s + 0) = (k * s + k₀) ^ 2 := by ring
  rw [hrad, Real.sqrt_sq (by nlinarith)]
  field_simp [hk.ne']
  ring

/-- `sAlpha k₀ k` is strictly monotone on `Set.Ici 0` when `0 < k`. -/
theorem strictMonoOn_sAlpha {k₀ k : ℝ} (hk : 0 < k) :
    StrictMonoOn (sAlpha k₀ k) (Set.Ici 0) := by
  intro α₁ hα₁ α₂ _ hlt
  rw [sAlpha_def, sAlpha_def]
  have hsq := Real.sqrt_lt_sqrt (by nlinarith [Set.mem_Ici.mp hα₁])
    (by nlinarith : k₀ ^ 2 + 2 * k * α₁ < k₀ ^ 2 + 2 * k * α₂)
  exact div_lt_div_of_pos_right (by linarith) hk

/-- Derivative of `sAlpha k₀ k` at `α` when `0 < k` and `0 < k₀^2 + 2 * k * α`. -/
theorem hasDerivAt_sAlpha {k₀ k α : ℝ} (hk : 0 < k) (hα : 0 < k₀ ^ 2 + 2 * k * α) :
    HasDerivAt (sAlpha k₀ k) (1 / √(k₀ ^ 2 + 2 * k * α)) α := by
  have hlin : HasDerivAt (fun t ↦ k₀ ^ 2 + 2 * k * t) (2 * k) α := by
    convert ((hasDerivAt_id α).const_mul (2 * k)).const_add (k₀ ^ 2) using 1
    · funext t; rfl
    · ring
  have hsqrt := HasDerivAt.sqrt hlin hα.ne'
  convert ((hsqrt.const_add (-k₀)).div_const k) using 1
  · funext t; rfl
  · field_simp [hk.ne', (Real.sqrt_pos.mpr hα).ne']

/-- Continuity of `sAlpha k₀ k` on `Set.Ici 0`. -/
theorem continuousOn_sAlpha (k₀ k : ℝ) : ContinuousOn (sAlpha k₀ k) (Set.Ici 0) := by
  refine ContinuousOn.div_const (ContinuousOn.add continuousOn_const ?_) k
  refine ContinuousOn.sqrt ?_
  exact continuous_const.continuousOn.add ((continuous_const.mul continuous_id).continuousOn)

/-- Five division angles `i * (π / 2)` for `i : Fin 5`. -/
noncomputable def divAngle (i : Fin 5) : ℝ := (i : ℝ) * (Real.pi / 2)

/-- Definitional unfolding of `divAngle`. -/
theorem divAngle_def (i : Fin 5) : divAngle i = (i : ℝ) * (Real.pi / 2) := by rfl

@[simp] theorem divAngle_zero : divAngle 0 = 0 := by simp [divAngle_def]
@[simp] theorem divAngle_one : divAngle 1 = Real.pi / 2 := by simp [divAngle_def]
@[simp] theorem divAngle_two : divAngle 2 = Real.pi := by simp [divAngle_def]; ring
@[simp] theorem divAngle_three : divAngle 3 = 3 * Real.pi / 2 := by simp [divAngle_def]; ring
@[simp] theorem divAngle_four : divAngle 4 = 2 * Real.pi := by simp [divAngle_def]; ring

/-- Five division parameters `s_{iπ/2}` (`i : Fin 5`) along the normalized clothoid. -/
noncomputable def divParam (k₀ k : ℝ) (i : Fin 5) : ℝ := sAlpha k₀ k (divAngle i)

/-- Definitional unfolding of `divParam`. -/
theorem divParam_def (k₀ k : ℝ) (i : Fin 5) : divParam k₀ k i = sAlpha k₀ k (divAngle i) := by rfl

@[simp]
theorem divParam_zero {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) : divParam k₀ k 0 = 0 := by
  rw [divParam_def, divAngle_zero, sAlpha_zero hk₀]

@[simp]
theorem divParam_four (k₀ k : ℝ) : divParam k₀ k 4 = sTwoPi k₀ k := by
  rw [divParam_def, divAngle_four, sAlpha_two_pi]

/-- Strict monotonicity of the division parameters `divParam k₀ k`. -/
theorem strictMono_divParam {k₀ k : ℝ} (hk : 0 < k) : StrictMono (divParam k₀ k) := by
  intro i j hij
  refine strictMonoOn_sAlpha hk (Set.mem_Ici.mpr (by rw [divAngle_def]; positivity))
    (Set.mem_Ici.mpr (by rw [divAngle_def]; positivity)) ?_
  rw [divAngle_def, divAngle_def]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) Real.pi_div_two_pos

/-! ### 2. Weight Function, θ-Integral Evolute Formulas, and `k₀ = 0` Limits -/

/-- Positive decreasing weight `w(α) = k * (k₀^2 + 2 k α)^(-3/2)` in the `θ`-parametrization
of the clothoid evolute. -/
noncomputable def evoluteWeight (k₀ k α : ℝ) : ℝ :=
  k * (k₀ ^ 2 + 2 * k * α) ^ (-(3 : ℝ) / 2)

/-- Definitional unfolding of `evoluteWeight`. -/
theorem evoluteWeight_def (k₀ k α : ℝ) :
    evoluteWeight k₀ k α = k * (k₀ ^ 2 + 2 * k * α) ^ (-(3 : ℝ) / 2) := by rfl

/-- Positivity of `evoluteWeight k₀ k α` when `0 < k` and `0 < k₀^2 + 2 * k * α`. -/
theorem evoluteWeight_pos {k₀ k α : ℝ} (hk : 0 < k) (hα : 0 < k₀ ^ 2 + 2 * k * α) :
    0 < evoluteWeight k₀ k α := by
  rw [evoluteWeight_def]; exact mul_pos hk (Real.rpow_pos_of_pos hα _)

/-- `evoluteWeight k₀ k` is strictly antitone on `{α | 0 < k₀^2 + 2 * k * α}` when `0 < k`. -/
theorem strictAntiOn_evoluteWeight {k₀ k : ℝ} (hk : 0 < k) :
    StrictAntiOn (evoluteWeight k₀ k) {α : ℝ | 0 < k₀ ^ 2 + 2 * k * α} := by
  intro α₁ hα₁ α₂ hα₂ hlt
  rw [evoluteWeight_def, evoluteWeight_def]
  refine mul_lt_mul_of_pos_left ?_ hk
  rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hα₁.le, Real.rpow_neg hα₂.le,
    inv_lt_inv₀ (Real.rpow_pos_of_pos hα₂ _) (Real.rpow_pos_of_pos hα₁ _)]
  exact Real.rpow_lt_rpow hα₁.le
    (add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hlt (mul_pos two_pos hk))) (by norm_num)

/-- Continuity of `evoluteWeight k₀ k` on `{α | 0 < k₀^2 + 2 * k * α}`. -/
theorem continuousOn_evoluteWeight {k₀ k : ℝ} :
    ContinuousOn (evoluteWeight k₀ k) {α : ℝ | 0 < k₀ ^ 2 + 2 * k * α} := by
  intro α hα
  have hrad : ContinuousAt (fun t ↦ k₀ ^ 2 + 2 * k * t) α :=
    continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  have hpow : ContinuousAt (fun t ↦ (k₀ ^ 2 + 2 * k * t) ^ (-(3 : ℝ) / 2)) α :=
    hrad.rpow continuousAt_const (Or.inl hα.ne')
  exact (continuousAt_const.mul hpow).continuousWithinAt

private lemma rpow_neg_three_halves_eq_inv_sqrt_cube {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 : ℝ) / 2) = 1 / (√x) ^ 3 := by
  rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hx.le,
    show (3 : ℝ) / 2 = (1 / 2 : ℝ) * ((3 : ℕ) : ℝ) by norm_num, Real.rpow_mul hx.le,
    Real.sqrt_eq_rpow, Real.rpow_natCast, inv_eq_one_div]

private lemma hasDerivAt_evolute_sAlpha {k₀ k α : ℝ} (hk : 0 < k)
    (hα : 0 < k₀ ^ 2 + 2 * k * α) :
    HasDerivAt (fun t ↦ evolute 0 0 k₀ k (sAlpha k₀ k t))
      (-(evoluteWeight k₀ k α) • unitNorm α) α := by
  have hκ_pos : 0 < curvature k₀ k (sAlpha k₀ k α) := curvature_sAlpha_pos hk hα
  have he := (hasDerivAt_evolute 0 0 k₀ k (sAlpha k₀ k α) hκ_pos.ne').scomp α
    (hasDerivAt_sAlpha hk hα)
  rw [Function.comp_def, angle_sAlpha hk hα.le, curvature_sAlpha hk] at he
  convert he using 1
  rw [evoluteWeight_def, rpow_neg_three_halves_eq_inv_sqrt_cube hα, smul_smul, neg_smul]
  field_simp [(Real.sqrt_pos.mpr hα).ne']
  ring_nf
  rw [neg_smul]

private lemma hasDerivAt_evolute_zero_sAlpha {k₀ k α : ℝ} (hk : 0 < k)
    (hα : 0 < k₀ ^ 2 + 2 * k * α) :
    HasDerivAt (fun t ↦ evolute 0 0 k₀ k (sAlpha k₀ k t) 0)
      (evoluteWeight k₀ k α * Real.sin α) α := by
  have h := (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt α
    (hasDerivAt_evolute_sAlpha hk hα)
  convert h using 1
  · rfl
  · simp

private lemma hasDerivAt_evolute_one_sAlpha {k₀ k α : ℝ} (hk : 0 < k)
    (hα : 0 < k₀ ^ 2 + 2 * k * α) :
    HasDerivAt (fun t ↦ evolute 0 0 k₀ k (sAlpha k₀ k t) 1)
      (-(evoluteWeight k₀ k α * Real.cos α)) α := by
  have h := (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt α
    (hasDerivAt_evolute_sAlpha hk hα)
  convert h using 1
  · rfl
  · simp

/-- Integral representation of `x_e(s_{α₂}) - x_e(s_{α₁})` in the tangent-angle variable `θ`. -/
theorem evolute_zero_sub_eq_integral {k₀ k α₁ α₂ : ℝ} (hk : 0 < k)
    (hα₂ : α₁ ≤ α₂) (hpos : 0 < k₀ ^ 2 + 2 * k * α₁) :
    evolute 0 0 k₀ k (sAlpha k₀ k α₂) 0 - evolute 0 0 k₀ k (sAlpha k₀ k α₁) 0 =
      ∫ t in α₁..α₂, evoluteWeight k₀ k t * Real.sin t := by
  have hmem : ∀ t ∈ Set.uIcc α₁ α₂, 0 < k₀ ^ 2 + 2 * k * t := fun t ht ↦ by
    rw [Set.uIcc_of_le hα₂] at ht; nlinarith [ht.1]
  have hcont : ContinuousOn (fun t ↦ evoluteWeight k₀ k t * Real.sin t) (Set.uIcc α₁ α₂) :=
    (continuousOn_evoluteWeight.mono hmem).mul Real.continuous_sin.continuousOn
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_evolute_zero_sAlpha hk (hmem t ht)) hcont.intervalIntegrable

/-- Integral representation of `y_e(s_{α₂}) - y_e(s_{α₁})` in the tangent-angle variable `θ`. -/
theorem evolute_one_sub_eq_integral {k₀ k α₁ α₂ : ℝ} (hk : 0 < k)
    (hα₂ : α₁ ≤ α₂) (hpos : 0 < k₀ ^ 2 + 2 * k * α₁) :
    evolute 0 0 k₀ k (sAlpha k₀ k α₂) 1 - evolute 0 0 k₀ k (sAlpha k₀ k α₁) 1 =
      -(∫ t in α₁..α₂, evoluteWeight k₀ k t * Real.cos t) := by
  have hmem : ∀ t ∈ Set.uIcc α₁ α₂, 0 < k₀ ^ 2 + 2 * k * t := fun t ht ↦ by
    rw [Set.uIcc_of_le hα₂] at ht; nlinarith [ht.1]
  have hcont : ContinuousOn (fun t ↦ -(evoluteWeight k₀ k t * Real.cos t)) (Set.uIcc α₁ α₂) :=
    ((continuousOn_evoluteWeight.mono hmem).mul Real.continuous_cos.continuousOn).neg
  rw [← intervalIntegral.integral_neg]
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_evolute_one_sAlpha hk (hmem t ht)) hcont.intervalIntegrable

private lemma tendsto_sin_div_self_zero :
    Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (slope Real.sin 0) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Real.cos_zero] using (Real.hasDerivAt_sin 0).tendsto_slope
  have hgt : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≠ 0 :=
    eventually_nhdsWithin_of_forall fun _ (hu : 0 < _) ↦ ne_of_gt hu
  refine Tendsto.congr' ?_ (h.mono_left (nhdsWithin_mono _ fun _ (h : 0 < _) ↦ ne_of_gt h))
  filter_upwards [hgt] with _ _
  simp [slope_def_field, Real.sin_zero, sub_zero]

/-- When `k₀ = 0`, `x_e(s) → 0` as `s → 0⁺`. -/
theorem evolute_zero_tendsto_zero {k : ℝ} (hk : 0 < k) :
    Tendsto (fun s ↦ evolute 0 0 0 k s 0) (𝓝[>] 0) (𝓝 0) := by
  have h_eq : (fun s ↦ evolute 0 0 0 k s 0) =ᶠ[𝓝[>] 0]
      fun s ↦ (∫ τ in (0 : ℝ)..s, Real.cos (angle 0 0 k τ)) -
        (s / 2) * (Real.sin (k * s ^ 2 / 2) / (k * s ^ 2 / 2)) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp only [evolute_apply_zero, PiLp.zero_apply, zero_add, angle_def, curvature_def, add_zero]
    congr 1
    field_simp [hk.ne', hs.ne']
    ring_nf
  refine Tendsto.congr' h_eq.symm ?_
  have h1 : Tendsto (fun s ↦ ∫ τ in (0 : ℝ)..s, Real.cos (angle 0 0 k τ)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun t ↦ ∫ τ in (0 : ℝ)..t, Real.cos (angle 0 0 k τ)) :=
      continuous_iff_continuousAt.mpr fun t ↦ by
        have hcos : Continuous (fun τ ↦ Real.cos (angle 0 0 k τ)) :=
          Real.continuous_cos.comp (continuous_angle 0 0 k)
        exact (intervalIntegral.integral_hasDerivAt_right (hcos.intervalIntegrable 0 t)
          hcos.aestronglyMeasurable.stronglyMeasurableAtFilter hcos.continuousAt).continuousAt
    simpa [intervalIntegral.integral_same] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2_arg : Tendsto (fun s : ℝ ↦ k * s ^ 2 / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun s : ℝ ↦ k * s ^ 2 / 2) :=
        (continuous_const.mul (continuous_pow 2)).div_const 2
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [mem_Ioi]; positivity
  have h2 : Tendsto (fun s ↦ (s / 2) * (Real.sin (k * s ^ 2 / 2) / (k * s ^ 2 / 2)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using
      ((continuous_id.div_const 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
        (tendsto_sin_div_self_zero.comp h2_arg)
  simpa using h1.sub h2

/-- When `k₀ = 0`, `y_e(s) → +∞` as `s → 0⁺`. -/
theorem evolute_one_tendsto_atTop {k : ℝ} (hk : 0 < k) :
    Tendsto (fun s ↦ evolute 0 0 0 k s 1) (𝓝[>] 0) atTop := by
  have h_eq : (fun s ↦ evolute 0 0 0 k s 1) =ᶠ[𝓝[>] 0]
      fun s ↦ (∫ τ in (0 : ℝ)..s, Real.sin (angle 0 0 k τ)) +
        Real.cos (k * s ^ 2 / 2) / (k * s) := by
    filter_upwards [self_mem_nhdsWithin] with s _
    simp [evolute_apply_one, angle_def, curvature_def]
  refine Tendsto.congr' h_eq.symm ?_
  have h1 : Tendsto (fun s ↦ ∫ τ in (0 : ℝ)..s, Real.sin (angle 0 0 k τ)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun t ↦ ∫ τ in (0 : ℝ)..t, Real.sin (angle 0 0 k τ)) :=
      continuous_iff_continuousAt.mpr fun t ↦ by
        have hsin : Continuous (fun τ ↦ Real.sin (angle 0 0 k τ)) :=
          Real.continuous_sin.comp (continuous_angle 0 0 k)
        exact (intervalIntegral.integral_hasDerivAt_right (hsin.intervalIntegrable 0 t)
          hsin.aestronglyMeasurable.stronglyMeasurableAtFilter hsin.continuousAt).continuousAt
    simpa [intervalIntegral.integral_same] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcos : Tendsto (fun s ↦ Real.cos (k * s ^ 2 / 2)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun s ↦ Real.cos (k * s ^ 2 / 2)) :=
      Real.continuous_cos.comp ((continuous_const.mul (continuous_pow 2)).div_const 2)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun s : ℝ ↦ (k * s)⁻¹) (𝓝[>] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun s : ℝ ↦ k * s) := continuous_const.mul continuous_id
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      exact mul_pos hk hs
  have hdiv : Tendsto (fun s : ℝ ↦ Real.cos (k * s ^ 2 / 2) / (k * s)) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using Tendsto.pos_mul_atTop one_pos hcos hinv
  exact Filter.Tendsto.add_atTop h1 hdiv

private lemma evolute_zero_sAlpha_tendsto_zero {k : ℝ} (hk : 0 < k) :
    Tendsto (fun α ↦ evolute 0 0 0 k (sAlpha 0 k α) 0) (𝓝[>] 0) (𝓝 0) := by
  refine (evolute_zero_tendsto_zero hk).comp ?_
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hcont := continuousOn_sAlpha 0 k 0 Set.self_mem_Ici
    rw [ContinuousWithinAt, sAlpha_zero le_rfl] at hcont
    exact hcont.mono_left (nhdsWithin_mono _ fun _ (h : 0 < _) ↦ le_of_lt h)
  · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    exact sAlpha_pos le_rfl hk hα

/-! ### 3. Positivity of `x_e(s_α)` and `x(s_{2π})` (`eq:positive-x-displacements`) -/

private lemma rad_pos {k₀ k t : ℝ} (hk : 0 < k) (ht : 0 < t) : 0 < k₀ ^ 2 + 2 * k * t :=
  add_pos_of_nonneg_of_pos (sq_nonneg k₀) (mul_pos (mul_pos two_pos hk) ht)

private lemma rad_pos_of_pos_left {k₀ k t : ℝ} (hk₀ : 0 < k₀) (hk : 0 < k) (ht : 0 ≤ t) :
    0 < k₀ ^ 2 + 2 * k * t :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos hk₀) (mul_nonneg (mul_nonneg two_pos.le hk.le) ht)

private lemma integral_sin_pair_lower_bound {k₀ k ε : ℝ} (hk : 0 < k)
    (hε_pos : 0 < ε) (hε_le : ε ≤ Real.pi / 4) :
    (∫ t in Real.pi / 4..(3 * Real.pi / 4),
      (evoluteWeight k₀ k t - evoluteWeight k₀ k (2 * Real.pi - t)) * Real.sin t) ≤
    ∫ t in ε..(2 * Real.pi - ε), evoluteWeight k₀ k t * Real.sin t := by
  have hpi := Real.pi_pos
  have hrad_e : ∀ t ∈ Set.uIcc ε Real.pi, 0 < k₀ ^ 2 + 2 * k * t := fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht; exact rad_pos hk (hε_pos.trans_le ht.1)
  have hrad_2e : ∀ t ∈ Set.uIcc ε Real.pi, 0 < k₀ ^ 2 + 2 * k * (2 * Real.pi - t) := fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht; exact rad_pos hk (by linarith [ht.2])
  have hrad_pi : ∀ t ∈ Set.uIcc Real.pi (2 * Real.pi - ε), 0 < k₀ ^ 2 + 2 * k * t := fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht; exact rad_pos hk (by linarith [ht.1])
  have hi_l : IntervalIntegrable (fun t ↦ evoluteWeight k₀ k t * Real.sin t) volume ε Real.pi :=
    ((continuousOn_evoluteWeight.mono hrad_e).mul
      Real.continuous_sin.continuousOn).intervalIntegrable
  have hi_r : IntervalIntegrable (fun t ↦ evoluteWeight k₀ k t * Real.sin t)
      volume Real.pi (2 * Real.pi - ε) :=
    ((continuousOn_evoluteWeight.mono hrad_pi).mul
      Real.continuous_sin.continuousOn).intervalIntegrable
  have hi_ref : IntervalIntegrable (fun t ↦ evoluteWeight k₀ k (2 * Real.pi - t) * Real.sin t)
      volume ε Real.pi :=
    (((continuousOn_evoluteWeight.comp (continuous_const.sub continuous_id).continuousOn
      fun t ht ↦ hrad_2e t ht).mono Subset.rfl).mul
      Real.continuous_sin.continuousOn).intervalIntegrable
  have hcomp : (∫ t in Real.pi..(2 * Real.pi - ε), evoluteWeight k₀ k t * Real.sin t) =
      -(∫ t in ε..Real.pi, evoluteWeight k₀ k (2 * Real.pi - t) * Real.sin t) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun t ↦ evoluteWeight k₀ k t * Real.sin t) (2 * Real.pi) (a := ε) (b := Real.pi)
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring] at hsub
    rw [← hsub, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [Real.sin_two_pi_sub]
  have hcombine : (∫ t in ε..(2 * Real.pi - ε), evoluteWeight k₀ k t * Real.sin t) =
      ∫ t in ε..Real.pi,
        (evoluteWeight k₀ k t - evoluteWeight k₀ k (2 * Real.pi - t)) * Real.sin t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_l hi_r, hcomp, ← sub_eq_add_neg,
      ← intervalIntegral.integral_sub hi_l hi_ref]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring
  rw [hcombine]
  have hnonneg : ∀ t ∈ Set.Icc ε Real.pi,
      0 ≤ (evoluteWeight k₀ k t - evoluteWeight k₀ k (2 * Real.pi - t)) * Real.sin t := by
    intro t ht
    have hsin : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi (hε_pos.le.trans ht.1) ht.2
    have hw : evoluteWeight k₀ k (2 * Real.pi - t) ≤ evoluteWeight k₀ k t := by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · rw [show 2 * Real.pi - Real.pi = Real.pi by ring]
      · exact (strictAntiOn_evoluteWeight hk (rad_pos hk (hε_pos.trans_le ht.1))
          (rad_pos hk (by linarith [ht.2])) (by linarith)).le
    exact mul_nonneg (sub_nonneg.mpr hw) hsin
  have hi_diff : IntervalIntegrable
      (fun t ↦ (evoluteWeight k₀ k t - evoluteWeight k₀ k (2 * Real.pi - t)) * Real.sin t)
      volume ε Real.pi := by
    have hfn :
        (fun t ↦ (evoluteWeight k₀ k t - evoluteWeight k₀ k (2 * Real.pi - t)) * Real.sin t) =
        fun t ↦ evoluteWeight k₀ k t * Real.sin t -
          evoluteWeight k₀ k (2 * Real.pi - t) * Real.sin t := funext fun t ↦ sub_mul _ _ _
    rw [hfn]; exact hi_l.sub hi_ref
  exact intervalIntegral.integral_mono_interval hε_le (by linarith) (by linarith)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hnonneg t ⟨ht.1.le, ht.2⟩)
    hi_diff

private lemma integral_sin_pair_core_pos {k₀ k : ℝ} (hk : 0 < k) :
    0 < ∫ t in Real.pi / 4..(3 * Real.pi / 4),
      (evoluteWeight k₀ k t - evoluteWeight k₀ k (2 * Real.pi - t)) * Real.sin t := by
  have hpi := Real.pi_pos
  refine intervalIntegral.integral_pos (by linarith) ?_ (fun t ht ↦ ?_) ?_
  · refine (((continuousOn_evoluteWeight.mono fun t ht ↦
      rad_pos hk (by linarith [ht.1])).sub
      ((continuousOn_evoluteWeight.comp (continuous_const.sub continuous_id).continuousOn
        fun t ht ↦ by dsimp; exact rad_pos hk (by linarith [ht.2])).mono Subset.rfl)).mul
      Real.continuous_sin.continuousOn)
  · have hsin : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
    have hw : evoluteWeight k₀ k (2 * Real.pi - t) ≤ evoluteWeight k₀ k t :=
      (strictAntiOn_evoluteWeight hk (rad_pos hk (by linarith [ht.1]))
        (rad_pos hk (by linarith [ht.2])) (by linarith [ht.2])).le
    exact mul_nonneg (sub_nonneg.mpr hw) hsin
  · refine ⟨Real.pi / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [show 2 * Real.pi - Real.pi / 2 = 3 * Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
    exact sub_pos.mpr (strictAntiOn_evoluteWeight hk (rad_pos hk (by positivity))
      (rad_pos hk (by positivity)) (by linarith))

/-- For all `0 ≤ k₀`, `0 < k`, and `0 < α ≤ 2 * π`, `x_e(s_α) > 0`
(`eq:positive-x-displacements`). -/
theorem evolute_apply_zero_pos_of_pos {k₀ k α : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    (hα_pos : 0 < α) (hα_le : α ≤ 2 * Real.pi) :
    0 < evolute 0 0 k₀ k (sAlpha k₀ k α) 0 := by
  have hpi := Real.pi_pos
  have hge_twopi : ∀ β : ℝ, Real.pi ≤ β → β ≤ 2 * Real.pi →
      evolute 0 0 k₀ k (sAlpha k₀ k (2 * Real.pi)) 0 ≤
        evolute 0 0 k₀ k (sAlpha k₀ k β) 0 := by
    intro β hβ_lo hβ_hi
    have hint := @evolute_zero_sub_eq_integral k₀ k β (2 * Real.pi) hk hβ_hi
      (rad_pos hk (by linarith))
    have hnonpos : (∫ t in β..(2 * Real.pi), evoluteWeight k₀ k t * Real.sin t) ≤ 0 := by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hβ_hi fun t ht ↦ ?_
      have hsin : Real.sin t ≤ 0 := by
        have hsin_nn : 0 ≤ Real.sin (t - Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
        rw [Real.sin_sub_pi] at hsin_nn
        linarith
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (evoluteWeight_pos hk (rad_pos hk (by linarith [ht.1]))).le hsin)
    linarith
  rcases le_or_gt α Real.pi with hα_pi | hα_pi
  · have hpos_half : 0 < ∫ t in (α / 2)..α, evoluteWeight k₀ k t * Real.sin t := by
      refine intervalIntegral.integral_pos (half_lt_self hα_pos) ?_ (fun t ht ↦ ?_) ?_
      · exact (continuousOn_evoluteWeight.mono fun t ht ↦
          rad_pos hk (by linarith [ht.1])).mul Real.continuous_sin.continuousOn
      · exact mul_nonneg (evoluteWeight_pos hk (rad_pos hk (by linarith [ht.1]))).le
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (ht.2.trans hα_pi))
      · refine ⟨3 * α / 4, ⟨by linarith, by linarith⟩, mul_pos
          (evoluteWeight_pos hk (rad_pos hk (by linarith)))
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))⟩
    by_cases hk₀_pos : 0 < k₀
    · have he0 : evolute 0 0 k₀ k (sAlpha k₀ k 0) 0 = 0 := by
        rw [sAlpha_zero hk₀, evolute_apply_zero]; simp
      have hint := @evolute_zero_sub_eq_integral k₀ k 0 α hk hα_pos.le
        (rad_pos_of_pos_left hk₀_pos hk le_rfl)
      rw [he0, sub_zero] at hint
      have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..(α / 2), evoluteWeight k₀ k t * Real.sin t :=
        intervalIntegral.integral_nonneg (half_pos hα_pos).le fun t ht ↦
          mul_nonneg (evoluteWeight_pos hk (rad_pos_of_pos_left hk₀_pos hk ht.1)).le
            (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2]))
      have hi1 : IntervalIntegrable (fun t ↦ evoluteWeight k₀ k t * Real.sin t)
          volume 0 (α / 2) :=
        ((continuousOn_evoluteWeight.mono fun t ht ↦ by
          rw [Set.uIcc_of_le (half_pos hα_pos).le] at ht
          exact rad_pos_of_pos_left hk₀_pos hk ht.1).mul
          Real.continuous_sin.continuousOn).intervalIntegrable
      have hi2 : IntervalIntegrable (fun t ↦ evoluteWeight k₀ k t * Real.sin t)
          volume (α / 2) α :=
        ((continuousOn_evoluteWeight.mono fun t ht ↦ by
          rw [Set.uIcc_of_le (half_lt_self hα_pos).le] at ht
          exact rad_pos hk (by linarith [ht.1])).mul
          Real.continuous_sin.continuousOn).intervalIntegrable
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    · have hk0 : k₀ = 0 := le_antisymm (not_lt.mp hk₀_pos) hk₀
      subst hk0
      set C := ∫ t in (α / 2)..α, evoluteWeight 0 k t * Real.sin t
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp
          ((evolute_zero_sAlpha_tendsto_zero hk).eventually (Metric.ball_mem_nhds 0 hpos_half)))
      set ε := min (δ / 2) (α / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hδ) (half_pos hα_pos)
      have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hε_le_half : ε ≤ α / 2 := min_le_right _ _
      have he_small : |evolute 0 0 0 k (sAlpha 0 k ε) 0| < C := by
        simpa [Real.dist_eq, sub_zero] using
          hδ_prop (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt_δ) hε_pos
      have hint := @evolute_zero_sub_eq_integral 0 k ε α hk
        (hε_le_half.trans (by linarith)) (rad_pos hk hε_pos)
      have hi1 : IntervalIntegrable (fun t ↦ evoluteWeight 0 k t * Real.sin t) volume ε (α / 2) :=
        ((continuousOn_evoluteWeight.mono fun t ht ↦ by
          rw [Set.uIcc_of_le hε_le_half] at ht
          exact rad_pos hk (hε_pos.trans_le ht.1)).mul
          Real.continuous_sin.continuousOn).intervalIntegrable
      have hi2 : IntervalIntegrable (fun t ↦ evoluteWeight 0 k t * Real.sin t) volume (α / 2) α :=
        ((continuousOn_evoluteWeight.mono fun t ht ↦ by
          rw [Set.uIcc_of_le (half_lt_self hα_pos).le] at ht
          exact rad_pos hk (by linarith [ht.1])).mul
          Real.continuous_sin.continuousOn).intervalIntegrable
      have hnonneg : 0 ≤ ∫ t in ε..(α / 2), evoluteWeight 0 k t * Real.sin t :=
        intervalIntegral.integral_nonneg hε_le_half fun t ht ↦
          mul_nonneg (evoluteWeight_pos hk (rad_pos hk (hε_pos.trans_le ht.1))).le
            (Real.sin_nonneg_of_nonneg_of_le_pi (hε_pos.le.trans ht.1) (by linarith [ht.2]))
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2, (abs_lt.mp he_small).1]
  · refine lt_of_lt_of_le ?_ (hge_twopi α hα_pi.le hα_le)
    set C := ∫ t in Real.pi / 4..(3 * Real.pi / 4),
      (evoluteWeight k₀ k t - evoluteWeight k₀ k (2 * Real.pi - t)) * Real.sin t
    have hC_pos : 0 < C := integral_sin_pair_core_pos hk
    have hwpi_pos : 0 < evoluteWeight k₀ k Real.pi := evoluteWeight_pos hk (rad_pos hk hpi)
    have htail_ge : ∀ ε : ℝ, 0 < ε → ε ≤ Real.pi / 4 →
        -(evoluteWeight k₀ k Real.pi * ε) ≤
          ∫ t in (2 * Real.pi - ε)..(2 * Real.pi), evoluteWeight k₀ k t * Real.sin t := by
      intro ε hε_pos hε_le
      have hle : 2 * Real.pi - ε ≤ 2 * Real.pi := by linarith
      have hint_w : IntervalIntegrable (fun t ↦ evoluteWeight k₀ k t * Real.sin t) volume
          (2 * Real.pi - ε) (2 * Real.pi) :=
        ((continuousOn_evoluteWeight.mono fun t ht ↦ by
          rw [Set.uIcc_of_le hle] at ht; exact rad_pos hk (by linarith [ht.1])).mul
          Real.continuous_sin.continuousOn).intervalIntegrable
      have hmono := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint_w
        fun t ht ↦ by
          have hwt_pos : 0 < evoluteWeight k₀ k t :=
            evoluteWeight_pos hk (rad_pos hk (by linarith [ht.1]))
          have hw_le : evoluteWeight k₀ k t ≤ evoluteWeight k₀ k Real.pi :=
            (strictAntiOn_evoluteWeight hk (rad_pos hk hpi)
              (rad_pos hk (by linarith [ht.1])) (by linarith [ht.1])).le
          have hsin_ge : -1 ≤ Real.sin t := Real.neg_one_le_sin t
          calc -evoluteWeight k₀ k Real.pi
              = evoluteWeight k₀ k Real.pi * (-1) := by ring
            _ ≤ evoluteWeight k₀ k t * (-1) := mul_le_mul_of_nonpos_right hw_le (by norm_num)
            _ ≤ evoluteWeight k₀ k t * Real.sin t := mul_le_mul_of_nonneg_left hsin_ge hwt_pos.le
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
    by_cases hk₀_pos : 0 < k₀
    · set ε := min (Real.pi / 4) (C / (2 * evoluteWeight k₀ k Real.pi))
      have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
      have hε_le : ε ≤ Real.pi / 4 := min_le_left _ _
      have hε_bound : evoluteWeight k₀ k Real.pi * ε ≤ C / 2 := by
        have := min_le_right (Real.pi / 4) (C / (2 * evoluteWeight k₀ k Real.pi))
        calc evoluteWeight k₀ k Real.pi * ε
            ≤ evoluteWeight k₀ k Real.pi * (C / (2 * evoluteWeight k₀ k Real.pi)) :=
              mul_le_mul_of_nonneg_left this hwpi_pos.le
          _ = C / 2 := by field_simp [hwpi_pos.ne']
      have he0 : evolute 0 0 k₀ k (sAlpha k₀ k 0) 0 = 0 := by
        rw [sAlpha_zero hk₀, evolute_apply_zero]; simp
      have hint := @evolute_zero_sub_eq_integral k₀ k 0 (2 * Real.pi) hk
        (by positivity : 0 ≤ 2 * Real.pi) (rad_pos_of_pos_left hk₀_pos hk le_rfl)
      rw [he0, sub_zero] at hint
      have hi1 : IntervalIntegrable (fun t ↦ evoluteWeight k₀ k t * Real.sin t) volume 0 ε :=
        ((continuousOn_evoluteWeight.mono fun t ht ↦ by
          rw [Set.uIcc_of_le hε_pos.le] at ht
          exact rad_pos_of_pos_left hk₀_pos hk ht.1).mul
          Real.continuous_sin.continuousOn).intervalIntegrable
      have hi2 : IntervalIntegrable (fun t ↦ evoluteWeight k₀ k t * Real.sin t)
          volume ε (2 * Real.pi - ε) :=
        ((continuousOn_evoluteWeight.mono fun t ht ↦ by
          rw [Set.uIcc_of_le (by linarith)] at ht
          exact rad_pos hk (hε_pos.trans_le ht.1)).mul
          Real.continuous_sin.continuousOn).intervalIntegrable
      have hi3 : IntervalIntegrable (fun t ↦ evoluteWeight k₀ k t * Real.sin t)
          volume (2 * Real.pi - ε) (2 * Real.pi) :=
        ((continuousOn_evoluteWeight.mono fun t ht ↦ by
          rw [Set.uIcc_of_le (by linarith)] at ht
          exact rad_pos hk (by linarith [ht.1])).mul
          Real.continuous_sin.continuousOn).intervalIntegrable
      have hsplit1 : (∫ t in (0 : ℝ)..(2 * Real.pi - ε), evoluteWeight k₀ k t * Real.sin t) =
          (∫ t in (0 : ℝ)..ε, evoluteWeight k₀ k t * Real.sin t) +
            (∫ t in ε..(2 * Real.pi - ε), evoluteWeight k₀ k t * Real.sin t) :=
        (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      have hsplit2 : (∫ t in (0 : ℝ)..(2 * Real.pi), evoluteWeight k₀ k t * Real.sin t) =
          (∫ t in (0 : ℝ)..(2 * Real.pi - ε), evoluteWeight k₀ k t * Real.sin t) +
            (∫ t in (2 * Real.pi - ε)..(2 * Real.pi), evoluteWeight k₀ k t * Real.sin t) :=
        (intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3).symm
      have hhead : 0 ≤ ∫ t in (0 : ℝ)..ε, evoluteWeight k₀ k t * Real.sin t :=
        intervalIntegral.integral_nonneg hε_pos.le fun t ht ↦
          mul_nonneg (evoluteWeight_pos hk (rad_pos_of_pos_left hk₀_pos hk ht.1)).le
            (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2]))
      have hmid := integral_sin_pair_lower_bound (k₀ := k₀) hk hε_pos hε_le
      have htail := htail_ge ε hε_pos hε_le
      linarith
    · have hk0 : k₀ = 0 := le_antisymm (not_lt.mp hk₀_pos) hk₀
      subst hk0
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp
          ((evolute_zero_sAlpha_tendsto_zero hk).eventually
            (Metric.ball_mem_nhds 0 (by positivity : 0 < C / 3))))
      set ε := min (δ / 2) (min (Real.pi / 4) (C / (3 * evoluteWeight 0 k Real.pi)))
      have hε_pos : 0 < ε := lt_min (half_pos hδ) (lt_min (by positivity) (by positivity))
      have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hε_le : ε ≤ Real.pi / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have hε_bound : evoluteWeight 0 k Real.pi * ε ≤ C / 3 := by
        have hmin : ε ≤ C / (3 * evoluteWeight 0 k Real.pi) :=
          (min_le_right _ _).trans (min_le_right _ _)
        calc evoluteWeight 0 k Real.pi * ε
            ≤ evoluteWeight 0 k Real.pi * (C / (3 * evoluteWeight 0 k Real.pi)) :=
              mul_le_mul_of_nonneg_left hmin hwpi_pos.le
          _ = C / 3 := by field_simp [hwpi_pos.ne']
      have he_small : |evolute 0 0 0 k (sAlpha 0 k ε) 0| < C / 3 := by
        simpa [Real.dist_eq, sub_zero] using
          hδ_prop (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt_δ) hε_pos
      have hint := @evolute_zero_sub_eq_integral 0 k ε (2 * Real.pi) hk
        (by linarith : ε ≤ 2 * Real.pi) (rad_pos hk hε_pos)
      have hi2 : IntervalIntegrable (fun t ↦ evoluteWeight 0 k t * Real.sin t)
          volume ε (2 * Real.pi - ε) :=
        ((continuousOn_evoluteWeight.mono fun t ht ↦ by
          rw [Set.uIcc_of_le (by linarith)] at ht
          exact rad_pos hk (hε_pos.trans_le ht.1)).mul
          Real.continuous_sin.continuousOn).intervalIntegrable
      have hi3 : IntervalIntegrable (fun t ↦ evoluteWeight 0 k t * Real.sin t)
          volume (2 * Real.pi - ε) (2 * Real.pi) :=
        ((continuousOn_evoluteWeight.mono fun t ht ↦ by
          rw [Set.uIcc_of_le (by linarith)] at ht
          exact rad_pos hk (by linarith [ht.1])).mul
          Real.continuous_sin.continuousOn).intervalIntegrable
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals hi2 hi3).symm
      have hmid := integral_sin_pair_lower_bound (k₀ := 0) hk hε_pos hε_le
      have htail := htail_ge ε hε_pos hε_le
      linarith [(abs_lt.mp he_small).1]

/-- At `sTwoPi k₀ k`, the clothoid point and evolute point have equal first coordinates. -/
theorem point_sTwoPi_zero_eq_evolute {k₀ k : ℝ} (hk : 0 < k) :
    point 0 0 k₀ k (sTwoPi k₀ k) 0 = evolute 0 0 k₀ k (sTwoPi k₀ k) 0 := by
  rw [evolute_apply_zero, point_apply_zero, angle_sTwoPi hk, Real.sin_two_pi, zero_div, sub_zero]

/-- Positivity of `x(s_{2π})` (`eq:positive-x-displacements`). -/
theorem point_sTwoPi_zero_pos {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k) :
    0 < point 0 0 k₀ k (sTwoPi k₀ k) 0 := by
  rw [point_sTwoPi_zero_eq_evolute hk, ← sAlpha_two_pi]
  exact evolute_apply_zero_pos_of_pos hk₀ hk (by positivity) le_rfl

/-- For every nonzero division index `i : Fin 5`, `x_e(s_i) > 0`. -/
theorem divX_pos {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k) {i : Fin 5} (hi : i ≠ 0) :
    0 < evolute 0 0 k₀ k (divParam k₀ k i) 0 := by
  rw [divParam_def]
  have hi_pos : 0 < (i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h))
  have hi_le : (i : ℝ) ≤ 4 := by
    have : (i : ℕ) ≤ 4 := Nat.le_of_lt_succ i.isLt
    exact_mod_cast this
  refine evolute_apply_zero_pos_of_pos hk₀ hk ?_ ?_
  · rw [divAngle_def]; positivity
  · rw [divAngle_def]; nlinarith [Real.pi_pos]

end Papers.arxiv_2609_10179
