/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Pedro Pérez-Aros, Emilio
   Vilches, "Sharp bounds for stochastic proximal and projection estimators via radial
   dominance", arXiv:2607.08670v2, https://arxiv.org/abs/2607.08670. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.StrongLogConcave.ExtendedCovariance
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.Convex.Continuous

/-!
# Admissible Radial Majorants and Comparison Radial Measures

Formalization of the admissible radial majorants, comparison radial measure, and power-law
comparison mean from Section 3 (and Section 4 power-law specialization) of Gonzalo Contador,
Pedro Pérez-Aros, and Emilio Vilches, *Sharp bounds for stochastic proximal and projection
estimators via radial dominance* (`arXiv:2607.08670v2`, `Rate.tex`).

## Main declarations

- `Papers.arxiv_2607_08670.IsAdmissibleRadial`, `isAdmissibleRadial_def`,
  `isAdmissibleRadial_iff`, `IsAdmissibleRadial.nonneg`,
  `IsAdmissibleRadial.div_id_monotoneOn`, `IsAdmissibleRadial.lipschitzOnWith_Icc`,
  `IsAdmissibleRadial.continuousOn`, `IsAdmissibleRadial.delta_pos`,
  `exists_pos_apply_pos_of_isAdmissibleRadial`, `IsAdmissibleRadial.integrableOn_pow_exp_neg`.
- `Papers.arxiv_2607_08670.comparisonMass`, `comparisonMass_def`,
  `comparisonMass_nonneg`, `comparisonMass_pos`, `comparisonRadialMeasure`,
  `comparisonRadialMeasure_def`, `isProbabilityMeasure_comparisonRadialMeasure`,
  `comparisonRadialMeasure_Iio_zero`, `comparisonRadialMeasure_Iic_zero`,
  `integrable_id_comparisonRadialMeasure`, `integral_id_comparisonRadialMeasure`,
  `integral_id_comparisonRadialMeasure_nonneg`.
- `Papers.arxiv_2607_08670.isAdmissibleRadial_rpow`,
  `isAdmissibleRadial_half_mul_sq`, `integral_id_comparisonRadialMeasure_rpow`,
  `isAdmissibleRadial_sq_two_one`, `integral_id_comparisonRadialMeasure_sq_two_one`.

## Source correspondence

Anchored to `Rate.tex` (`arXiv:2607.08670v2`,
`\label{radial-dominance-section}` lines 489–507 and `\label{general-theorem}` lines 780–787):

- `\label{Admissible}`: `IsAdmissibleRadial`, `comparisonMass`, `comparisonRadialMeasure`,
  `isProbabilityMeasure_comparisonRadialMeasure`, `integrable_id_comparisonRadialMeasure`,
  `integral_id_comparisonRadialMeasure`.
- `\label{general-theorem}` (power-law comparison mean): `isAdmissibleRadial_rpow`,
  `isAdmissibleRadial_half_mul_sq`, `integral_id_comparisonRadialMeasure_rpow`.

## Formalization notes

Note that `0 < δ` in `IsAdmissibleRadial.delta_pos`, `comparisonMass_pos`, and
`isProbabilityMeasure_comparisonRadialMeasure` follows automatically from `IsAdmissibleRadial`, and
local absolute continuity follows automatically from convexity and monotonicity on `[0, ∞)` via
`IsAdmissibleRadial.lipschitzOnWith_Icc`.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_08670

/-! ### Admissible Radial Majorants and Comparison Radial Measure -/

section AdmissibleRadial

/-- A function `ψ : ℝ → ℝ` is an admissible radial majorant at dimension `n` and scale `δ` if it
is convex and nondecreasing on `[0, ∞)`, satisfies `ψ 0 = 0`, and makes
`r ↦ r ^ (n - 1) * Real.exp (-ψ r / δ)` integrable on `(0, ∞)`. -/
@[expose] def IsAdmissibleRadial (n : ℕ) (δ : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Ici 0) ψ ∧ MonotoneOn ψ (Ici 0) ∧ ψ 0 = 0 ∧
    IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * Real.exp (-ψ r / δ)) (Ioi 0)

/-- Definitional unfolding of `IsAdmissibleRadial`. -/
theorem isAdmissibleRadial_def (n : ℕ) (δ : ℝ) (ψ : ℝ → ℝ) :
    IsAdmissibleRadial n δ ψ =
      (ConvexOn ℝ (Ici 0) ψ ∧ MonotoneOn ψ (Ici 0) ∧ ψ 0 = 0 ∧
        IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * Real.exp (-ψ r / δ)) (Ioi 0)) :=
  rfl

/-- Logical equivalence characterizing `IsAdmissibleRadial`. -/
@[simp, grind =]
theorem isAdmissibleRadial_iff {n : ℕ} {δ : ℝ} {ψ : ℝ → ℝ} :
    IsAdmissibleRadial n δ ψ ↔
      ConvexOn ℝ (Ici 0) ψ ∧ MonotoneOn ψ (Ici 0) ∧ ψ 0 = 0 ∧
        IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * Real.exp (-ψ r / δ)) (Ioi 0) :=
  Iff.rfl

/-- Every admissible radial majorant is nonnegative on `[0, ∞)`. -/
theorem IsAdmissibleRadial.nonneg {n : ℕ} {δ : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsAdmissibleRadial n δ ψ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ ψ r := by
  simpa only [hψ.2.2.1] using hψ.2.1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr) hr

/-- For an admissible radial majorant `ψ`, the secant slope `r ↦ ψ r / r` is nondecreasing on
`(0, ∞)`. -/
theorem IsAdmissibleRadial.div_id_monotoneOn {n : ℕ} {δ : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsAdmissibleRadial n δ ψ) : MonotoneOn (fun r : ℝ ↦ ψ r / r) (Ioi 0) := by
  intro x hx y hy hxy
  have hsec := hψ.1.secant_mono (mem_Ici.mpr le_rfl) (le_of_lt hx) (le_of_lt hy)
    (ne_of_gt hx) (ne_of_gt hy) hxy
  simpa only [hψ.2.2.1, sub_zero] using hsec

private lemma admissible_linear_le_of_le {n : ℕ} {δ : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsAdmissibleRadial n δ ψ) {r₀ r : ℝ} (hr₀ : 0 < r₀) (hle : r₀ ≤ r) :
    (ψ r₀ / r₀) * r ≤ ψ r :=
  (le_div_iff₀ (hr₀.trans_le hle)).mp (hψ.div_id_monotoneOn hr₀ (hr₀.trans_le hle) hle)

/-- Convexity and monotonicity on `[0, ∞)` automatically imply Lipschitz continuity on every
compact interval `[a, b] ⊆ [0, ∞)` (hence local absolute continuity on `[0, ∞)`). -/
theorem IsAdmissibleRadial.lipschitzOnWith_Icc {n : ℕ} {δ : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsAdmissibleRadial n δ ψ) {a b : ℝ} (ha : 0 ≤ a) :
    ∃ K : ℝ≥0, LipschitzOnWith K ψ (Icc a b) := by
  set c : ℝ := max b 0
  refine ⟨Real.toNNReal (ψ (c + 1) - ψ c),
    LipschitzOnWith.of_le_add_mul' (ψ (c + 1) - ψ c) fun x hx y hy ↦ ?_⟩
  have hc0 : 0 ≤ c := le_max_right b 0
  have hx0 : 0 ≤ x := ha.trans hx.1
  have hy0 : 0 ≤ y := ha.trans hy.1
  have hxc : x ≤ c := hx.2.trans (le_max_left b 0)
  have hc1 : c < c + 1 := lt_add_one c
  have hc1_mem : c + 1 ∈ Ici (0 : ℝ) := mem_Ici.mpr (by linarith)
  have hK_nn : 0 ≤ ψ (c + 1) - ψ c := sub_nonneg.mpr (hψ.2.1 hc0 hc1_mem hc1.le)
  rcases le_or_gt x y with hxy | hyx
  · have hle : ψ x ≤ ψ y := hψ.2.1 hx0 hy0 hxy
    have hdist : 0 ≤ (ψ (c + 1) - ψ c) * dist x y := mul_nonneg hK_nn dist_nonneg
    linarith
  · have hslope : (ψ x - ψ y) / (x - y) ≤ ψ (c + 1) - ψ c := by
      have h1 : (ψ x - ψ y) / (x - y) ≤ (ψ (c + 1) - ψ x) / (c + 1 - x) :=
        hψ.1.slope_mono_adjacent hy0 hc1_mem hyx (hxc.trans_lt hc1)
      rcases eq_or_lt_of_le hxc with rfl | hx_lt
      · simpa using h1
      · have h2 : (ψ (c + 1) - ψ x) / (c + 1 - x) ≤ (ψ (c + 1) - ψ c) / (c + 1 - c) :=
          hψ.1.secant_mono_aux3 hx0 hc1_mem hx_lt hc1
        simpa using h1.trans h2
    have hxy_pos : 0 < x - y := sub_pos.mpr hyx
    have hmul : ψ x - ψ y ≤ (ψ (c + 1) - ψ c) * (x - y) := (div_le_iff₀ hxy_pos).mp hslope
    have hdist : dist x y = x - y := by rw [Real.dist_eq, abs_of_pos hxy_pos]
    rw [← hdist] at hmul
    linarith

/-- Every admissible radial majorant is continuous on `[0, ∞)`. -/
theorem IsAdmissibleRadial.continuousOn {n : ℕ} {δ : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsAdmissibleRadial n δ ψ) : ContinuousOn ψ (Ici 0) :=
  hψ.1.continuousOn_Ici_of_monotoneOn hψ.2.1

private lemma not_integrableOn_Ioi_of_one_le_Ici {f : ℝ → ℝ}
    (hf : ∀ r ∈ Ici (1 : ℝ), 1 ≤ f r) (hint : IntegrableOn f (Ioi 0)) : False := by
  have hint1 : IntegrableOn f (Ici 1) := hint.mono_set (Ici_subset_Ioi.mpr zero_lt_one)
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici 1) := by
    refine hint1.mono' measurable_const.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    rw [Real.norm_of_nonneg zero_le_one]
    exact hf r hr
  simp at h1

/-- Admissibility of `ψ` at scale `δ` forces `0 < δ`, since for `δ ≤ 0` the radial density
weight is bounded below by `1` on `[1, ∞)`. -/
theorem IsAdmissibleRadial.delta_pos {n : ℕ} {δ : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsAdmissibleRadial n δ ψ) : 0 < δ := by
  by_contra hle
  push Not at hle
  refine not_integrableOn_Ioi_of_one_le_Ici (fun r hr ↦ ?_) hψ.2.2.2
  have hr1 : 1 ≤ r := mem_Ici.mp hr
  have hpow : 1 ≤ r ^ (n - 1) := one_le_pow₀ hr1
  have harg : 0 ≤ -ψ r / δ := by
    rw [neg_div, neg_nonneg]
    exact div_nonpos_of_nonneg_of_nonpos (hψ.nonneg (zero_le_one.trans hr1)) hle
  exact one_le_mul_of_one_le_of_one_le hpow (Real.one_le_exp harg)

/-- Every admissible radial majorant attains a strictly positive value at some `r₀ > 0`. -/
theorem exists_pos_apply_pos_of_isAdmissibleRadial {n : ℕ} {δ : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsAdmissibleRadial n δ ψ) : ∃ r₀ > 0, 0 < ψ r₀ := by
  by_contra h
  push Not at h
  refine not_integrableOn_Ioi_of_one_le_Ici (fun r hr ↦ ?_) hψ.2.2.2
  have hr1 : 1 ≤ r := mem_Ici.mp hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hzero : ψ r = 0 := le_antisymm (h r hr_pos) (hψ.nonneg hr_pos.le)
  have hpow : 1 ≤ r ^ (n - 1) := one_le_pow₀ hr1
  simpa [hzero] using hpow

/-- Every admissible radial majorant also makes the first-moment integrand
`r ↦ r ^ n * Real.exp (-ψ r / δ)` integrable on `(0, ∞)`. -/
theorem IsAdmissibleRadial.integrableOn_pow_exp_neg {n : ℕ} {δ : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsAdmissibleRadial n δ ψ) :
    IntegrableOn (fun r : ℝ ↦ r ^ n * Real.exp (-ψ r / δ)) (Ioi 0) := by
  obtain ⟨r₀, hr₀, hψr₀⟩ := exists_pos_apply_pos_of_isAdmissibleRadial hψ
  have hδ : 0 < δ := hψ.delta_pos
  rw [← Ioc_union_Ioi_eq_Ioi hr₀.le, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousOn (fun r : ℝ ↦ r ^ n * Real.exp (-ψ r / δ)) (Icc 0 r₀) := by
      refine (continuous_id.pow n).continuousOn.mul ?_
      exact Real.continuous_exp.comp_continuousOn
        (((hψ.continuousOn.mono Icc_subset_Ici_self).neg).div_const δ)
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · set b : ℝ := (ψ r₀ / r₀) / δ
    have hb : 0 < b := div_pos (div_pos hψr₀ hr₀) hδ
    have hn1 : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hint_env : IntegrableOn (fun r : ℝ ↦ r ^ (n : ℝ) * Real.exp (-b * r ^ (1 : ℝ)))
        (Ioi r₀) := by
      have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ)) (b := b)
        hn1 one_pos hb
      exact h0.mono_set (Ioi_subset_Ioi hr₀.le)
    have hcont_gt : ContinuousOn (fun r : ℝ ↦ r ^ n * Real.exp (-ψ r / δ)) (Ioi r₀) := by
      refine (continuous_id.pow n).continuousOn.mul ?_
      exact Real.continuous_exp.comp_continuousOn
        (((hψ.continuousOn.mono (Ioi_subset_Ici hr₀.le)).neg).div_const δ)
    refine hint_env.mono' (hcont_gt.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_gt : r₀ < r := mem_Ioi.mp hr
    have hr_pos : 0 < r := hr₀.trans hr_gt
    have hnn : 0 ≤ r ^ n * Real.exp (-ψ r / δ) :=
      mul_nonneg (pow_nonneg hr_pos.le n) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnn, Real.rpow_natCast, Real.rpow_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hr_pos.le n)
    have hlin : (ψ r₀ / r₀) * r ≤ ψ r := admissible_linear_le_of_le hψ hr₀ hr_gt.le
    have hdiv : b * r ≤ ψ r / δ := by
      rw [show b * r = ((ψ r₀ / r₀) * r) / δ by simp only [b]; ring]
      exact div_le_div_of_nonneg_right hlin hδ.le
    rw [neg_div, neg_mul]
    exact neg_le_neg hdiv

/-- The normalization mass `M_ψ := ∫ r in Ioi 0, r ^ (n - 1) * Real.exp (-ψ r / δ)` of an
admissible radial majorant. -/
@[expose] def comparisonMass (n : ℕ) (δ : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-ψ r / δ)

/-- Definitional unfolding of `comparisonMass`. -/
theorem comparisonMass_def (n : ℕ) (δ : ℝ) (ψ : ℝ → ℝ) :
    comparisonMass n δ ψ = ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-ψ r / δ) :=
  rfl

/-- The normalization mass `comparisonMass n δ ψ` is always nonnegative. -/
theorem comparisonMass_nonneg (n : ℕ) (δ : ℝ) (ψ : ℝ → ℝ) : 0 ≤ comparisonMass n δ ψ := by
  rw [comparisonMass_def]
  refine setIntegral_nonneg measurableSet_Ioi fun r hr ↦ ?_
  exact mul_nonneg (pow_nonneg (mem_Ioi.mp hr).le _) (Real.exp_pos _).le

/-- The normalization mass `comparisonMass n δ ψ` is strictly positive for any admissible
radial majorant `ψ`. -/
theorem comparisonMass_pos {n : ℕ} {δ : ℝ} {ψ : ℝ → ℝ} (hψ : IsAdmissibleRadial n δ ψ) :
    0 < comparisonMass n δ ψ := by
  rw [comparisonMass_def]
  have hsupp : (Function.support fun r : ℝ ↦ r ^ (n - 1) * Real.exp (-ψ r / δ)) ∩ Ioi 0 =
      Ioi 0 := by
    rw [inter_eq_right]
    intro r hr
    rw [Function.mem_support]
    exact mul_ne_zero (pow_ne_zero _ (mem_Ioi.mp hr).ne') (Real.exp_pos _).ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · rw [hsupp, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg (mem_Ioi.mp hr).le _) (Real.exp_pos _).le
  · exact hψ.2.2.2

/-- The comparison radial measure `ν_{ψ, δ}` on `[0, ∞)` with density
`(comparisonMass n δ ψ)⁻¹ * r ^ (n - 1) * Real.exp (-ψ r / δ)` relative to Lebesgue measure on
`(0, ∞)`. -/
@[expose] def comparisonRadialMeasure (n : ℕ) (δ : ℝ) (ψ : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun r ↦
    ENNReal.ofReal ((comparisonMass n δ ψ)⁻¹ * r ^ (n - 1) * Real.exp (-ψ r / δ))

/-- Definitional unfolding of `comparisonRadialMeasure`. -/
theorem comparisonRadialMeasure_def (n : ℕ) (δ : ℝ) (ψ : ℝ → ℝ) :
    comparisonRadialMeasure n δ ψ =
      (volume.restrict (Ioi (0 : ℝ))).withDensity fun r ↦
        ENNReal.ofReal ((comparisonMass n δ ψ)⁻¹ * r ^ (n - 1) * Real.exp (-ψ r / δ)) :=
  rfl

/-- For every admissible radial majorant `ψ`, `comparisonRadialMeasure n δ ψ` is a probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_comparisonRadialMeasure {n : ℕ} {δ : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsAdmissibleRadial n δ ψ) :
    IsProbabilityMeasure (comparisonRadialMeasure n δ ψ) := by
  refine ⟨?_⟩
  rw [comparisonRadialMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : IntegrableOn
      (fun r : ℝ ↦ (comparisonMass n δ ψ)⁻¹ * r ^ (n - 1) * Real.exp (-ψ r / δ)) (Ioi 0) :=
    (Integrable.const_mul hψ.2.2.2 (comparisonMass n δ ψ)⁻¹).congr
      (ae_of_all _ fun r ↦ (mul_assoc _ _ _).symm)
  have hnn : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ (comparisonMass n δ ψ)⁻¹ * r ^ (n - 1) * Real.exp (-ψ r / δ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (comparisonMass_nonneg n δ ψ))
      (pow_nonneg (mem_Ioi.mp hr).le _)) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hint_eq :
      (∫ r in Ioi (0 : ℝ), (comparisonMass n δ ψ)⁻¹ * r ^ (n - 1) * Real.exp (-ψ r / δ)) = 1 := by
    simp_rw [mul_assoc, integral_const_mul, ← comparisonMass_def]
    exact inv_mul_cancel₀ (comparisonMass_pos hψ).ne'
  rw [hint_eq, ENNReal.ofReal_one]

/-- `comparisonRadialMeasure` assigns zero mass to `(-∞, 0)`. -/
@[simp]
theorem comparisonRadialMeasure_Iio_zero (n : ℕ) (δ : ℝ) (ψ : ℝ → ℝ) :
    comparisonRadialMeasure n δ ψ (Iio 0) = 0 := by
  rw [comparisonRadialMeasure_def]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi]
  simp

/-- `comparisonRadialMeasure` assigns zero mass to `(-∞, 0]`. -/
@[simp]
theorem comparisonRadialMeasure_Iic_zero (n : ℕ) (δ : ℝ) (ψ : ℝ → ℝ) :
    comparisonRadialMeasure n δ ψ (Iic 0) = 0 := by
  rw [comparisonRadialMeasure_def]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi]
  simp

private lemma aemeasurable_comparisonDensity {n : ℕ} {δ : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsAdmissibleRadial n δ ψ) :
    AEMeasurable (fun r : ℝ ↦
      ENNReal.ofReal ((comparisonMass n δ ψ)⁻¹ * r ^ (n - 1) * Real.exp (-ψ r / δ)))
      (volume.restrict (Ioi 0)) := by
  have hcont : ContinuousOn
      (fun r : ℝ ↦ (comparisonMass n δ ψ)⁻¹ * r ^ (n - 1) * Real.exp (-ψ r / δ)) (Ioi 0) := by
    refine (continuousOn_const.mul (continuous_id.pow (n - 1)).continuousOn).mul ?_
    exact Real.continuous_exp.comp_continuousOn
      (((hψ.continuousOn.mono Ioi_subset_Ici_self).neg).div_const δ)
  exact (hcont.aestronglyMeasurable measurableSet_Ioi).aemeasurable.ennreal_ofReal

/-- For `1 ≤ n` and an admissible radial majorant `ψ`, the identity function `id : ℝ → ℝ` is
integrable with respect to `comparisonRadialMeasure n δ ψ`. -/
theorem integrable_id_comparisonRadialMeasure {n : ℕ} {δ : ℝ} {ψ : ℝ → ℝ}
    (hn : 1 ≤ n) (hψ : IsAdmissibleRadial n δ ψ) :
    Integrable (id : ℝ → ℝ) (comparisonRadialMeasure n δ ψ) := by
  rw [comparisonRadialMeasure_def, integrable_withDensity_iff_integrable_smul₀'
    (aemeasurable_comparisonDensity hψ) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hint_mul : IntegrableOn
      (fun r : ℝ ↦ (comparisonMass n δ ψ)⁻¹ * (r ^ n * Real.exp (-ψ r / δ))) (Ioi 0) :=
    hψ.integrableOn_pow_exp_neg.const_mul _
  refine hint_mul.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  have hnn : 0 ≤ (comparisonMass n δ ψ)⁻¹ * r ^ (n - 1) * Real.exp (-ψ r / δ) :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (comparisonMass_nonneg n δ ψ))
      (pow_nonneg (mem_Ioi.mp hr).le _)) (Real.exp_pos _).le
  simp only [smul_eq_mul, id_eq, ENNReal.toReal_ofReal hnn]
  calc (comparisonMass n δ ψ)⁻¹ * (r ^ n * Real.exp (-ψ r / δ))
      = (comparisonMass n δ ψ)⁻¹ * ((r ^ (n - 1) * r) * Real.exp (-ψ r / δ)) := by
          rw [← pow_succ, Nat.sub_add_cancel hn]
    _ = (comparisonMass n δ ψ)⁻¹ * r ^ (n - 1) * Real.exp (-ψ r / δ) * r := by ring

/-- Formula for the first moment `∫ r, r ∂(comparisonRadialMeasure n δ ψ)` as the ratio of
first-moment and zeroth-moment radial integrals on `(0, ∞)`. -/
theorem integral_id_comparisonRadialMeasure {n : ℕ} {δ : ℝ} {ψ : ℝ → ℝ}
    (hn : 1 ≤ n) (hψ : IsAdmissibleRadial n δ ψ) :
    ∫ r, r ∂(comparisonRadialMeasure n δ ψ) =
      (∫ r in Ioi (0 : ℝ), r ^ n * Real.exp (-ψ r / δ)) /
        ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-ψ r / δ) := by
  rw [comparisonRadialMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
    (aemeasurable_comparisonDensity hψ) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (∫ r in Ioi (0 : ℝ),
      (ENNReal.ofReal ((comparisonMass n δ ψ)⁻¹ * r ^ (n - 1) * Real.exp (-ψ r / δ))).toReal •
        r) =
      ∫ r in Ioi (0 : ℝ), (comparisonMass n δ ψ)⁻¹ * (r ^ n * Real.exp (-ψ r / δ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hnn : 0 ≤ (comparisonMass n δ ψ)⁻¹ * r ^ (n - 1) * Real.exp (-ψ r / δ) :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (comparisonMass_nonneg n δ ψ))
        (pow_nonneg (mem_Ioi.mp hr).le _)) (Real.exp_pos _).le
    rw [smul_eq_mul, ENNReal.toReal_ofReal hnn]
    calc (comparisonMass n δ ψ)⁻¹ * r ^ (n - 1) * Real.exp (-ψ r / δ) * r
        = (comparisonMass n δ ψ)⁻¹ * ((r ^ (n - 1) * r) * Real.exp (-ψ r / δ)) := by ring
      _ = (comparisonMass n δ ψ)⁻¹ * (r ^ n * Real.exp (-ψ r / δ)) := by
          rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [heq, integral_const_mul, ← comparisonMass_def, div_eq_inv_mul]

/-- The mean `∫ r, r ∂(comparisonRadialMeasure n δ ψ)` is always nonnegative. -/
theorem integral_id_comparisonRadialMeasure_nonneg (n : ℕ) (δ : ℝ) (ψ : ℝ → ℝ) :
    0 ≤ ∫ r, r ∂(comparisonRadialMeasure n δ ψ) := by
  refine integral_nonneg_of_ae ?_
  have hnull : (comparisonRadialMeasure n δ ψ) (Iio 0) = 0 := comparisonRadialMeasure_Iio_zero n δ ψ
  filter_upwards [compl_mem_ae_iff.mpr hnull] with r hr
  exact not_lt.mp hr

end AdmissibleRadial

/-! ### Power-Law Radial Majorants -/

section PowerMajorants

/-- For `1 ≤ n`, `0 < δ`, `0 < μ`, and `1 < q`, the power-law function `r ↦ (μ / q) * r ^ q`
is an admissible radial majorant. -/
theorem isAdmissibleRadial_rpow {n : ℕ} {δ μ q : ℝ}
    (hn : 1 ≤ n) (hδ : 0 < δ) (hμ : 0 < μ) (hq : 1 < q) :
    IsAdmissibleRadial n δ (fun r ↦ (μ / q) * r ^ q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [smul_eq_mul] using (convexOn_rpow hq.le).smul (div_nonneg hμ.le hq0.le)
  · intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy hq0.le) (div_nonneg hμ.le hq0.le)
  · simp [Real.zero_rpow hq0.ne']
  · set b : ℝ := μ / (q * δ)
    have hb : 0 < b := div_pos hμ (mul_pos hq0 hδ)
    have hn1 : (-1 : ℝ) < (n : ℝ) - 1 := by
      have hn_cast : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      linarith
    have hint := integrableOn_rpow_mul_exp_neg_mul_rpow hn1 hq0 hb
    refine hint.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [← Real.rpow_natCast r (n - 1), Nat.cast_sub hn, Nat.cast_one,
      show -(μ / q * r ^ q) / δ = -b * r ^ q by simp only [b]; ring]

/-- For `1 ≤ n`, `0 < δ`, and `0 < μ`, the quadratic majorant `r ↦ (μ / 2) * r ^ 2` is an
admissible radial majorant. -/
theorem isAdmissibleRadial_half_mul_sq {n : ℕ} {δ μ : ℝ}
    (hn : 1 ≤ n) (hδ : 0 < δ) (hμ : 0 < μ) :
    IsAdmissibleRadial n δ (fun r ↦ (μ / 2) * r ^ 2) := by
  simpa only [Real.rpow_two] using isAdmissibleRadial_rpow hn hδ hμ one_lt_two

/-- Explicit Gamma-function evaluation of the comparison mean for the power-law majorant
`r ↦ (μ / q) * r ^ q` (`1 ≤ n`, `0 < δ`, `0 < μ`, `1 < q`). -/
theorem integral_id_comparisonRadialMeasure_rpow {n : ℕ} {δ μ q : ℝ}
    (hn : 1 ≤ n) (hδ : 0 < δ) (hμ : 0 < μ) (hq : 1 < q) :
    ∫ r, r ∂(comparisonRadialMeasure n δ (fun r ↦ (μ / q) * r ^ q)) =
      (q * δ / μ) ^ (1 / q) * Real.Gamma (((n : ℝ) + 1) / q) / Real.Gamma ((n : ℝ) / q) := by
  have hψ := isAdmissibleRadial_rpow hn hδ hμ hq
  rw [integral_id_comparisonRadialMeasure hn hψ]
  set b : ℝ := μ / (q * δ)
  have hb : 0 < b := div_pos hμ (mul_pos (zero_lt_one.trans hq) hδ)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnum :
      (∫ r in Ioi (0 : ℝ), r ^ n * Real.exp (-((μ / q) * r ^ q) / δ)) =
        b ^ (-((n : ℝ) + 1) / q) * (1 / q) * Real.Gamma (((n : ℝ) + 1) / q) := by
    have heq :
        (∫ r in Ioi (0 : ℝ), r ^ n * Real.exp (-((μ / q) * r ^ q) / δ)) =
          ∫ r in Ioi (0 : ℝ), r ^ (n : ℝ) * Real.exp (-b * r ^ q) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [← Real.rpow_natCast]
      congr 2
      simp only [b]
      ring
    rw [heq]
    exact integral_rpow_mul_exp_neg_mul_rpow hq0 (by linarith) hb
  have hden :
      (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-((μ / q) * r ^ q) / δ)) =
        b ^ (-(n : ℝ) / q) * (1 / q) * Real.Gamma ((n : ℝ) / q) := by
    have heq :
        (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-((μ / q) * r ^ q) / δ)) =
          ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) * Real.exp (-b * r ^ q) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
      congr 2
      simp only [b]
      ring
    rw [heq]
    have hm : (-1 : ℝ) < (n : ℝ) - 1 := by linarith
    have hgamma := integral_rpow_mul_exp_neg_mul_rpow hq0 hm hb
    simpa only [sub_add_cancel] using hgamma
  rw [hnum, hden]
  have hb_pow : b ^ (-((n : ℝ) + 1) / q) / b ^ (-(n : ℝ) / q) = (q * δ / μ) ^ (1 / q) := by
    rw [← Real.rpow_sub hb]
    have hexp : -((n : ℝ) + 1) / q - -(n : ℝ) / q = -(1 / q) := by ring
    rw [hexp, Real.rpow_neg hb.le, ← Real.inv_rpow hb.le]
    congr 1
    simp only [b, inv_div]
  have hgam_ne : Real.Gamma ((n : ℝ) / q) ≠ 0 :=
    (Real.Gamma_pos_of_pos (div_pos hn_pos hq0)).ne'
  have hq_ne : (1 / q : ℝ) ≠ 0 := (div_pos one_pos hq0).ne'
  calc b ^ (-((n : ℝ) + 1) / q) * (1 / q) * Real.Gamma (((n : ℝ) + 1) / q) /
        (b ^ (-(n : ℝ) / q) * (1 / q) * Real.Gamma ((n : ℝ) / q))
      = (b ^ (-((n : ℝ) + 1) / q) / b ^ (-(n : ℝ) / q)) * ((1 / q) / (1 / q)) *
          Real.Gamma (((n : ℝ) + 1) / q) / Real.Gamma ((n : ℝ) / q) := by ring
    _ = (q * δ / μ) ^ (1 / q) * Real.Gamma (((n : ℝ) + 1) / q) / Real.Gamma ((n : ℝ) / q) := by
          rw [hb_pow, div_self hq_ne, mul_one]

/-- Sanity check: at dimension `2`, scale `1`, and curvature `2`, the quadratic majorant
`r ↦ (2 / 2) * r ^ 2` is admissible. -/
theorem isAdmissibleRadial_sq_two_one :
    IsAdmissibleRadial 2 1 (fun r ↦ (2 / 2 : ℝ) * r ^ 2) :=
  isAdmissibleRadial_half_mul_sq (by norm_num) zero_lt_one (by norm_num)

/-- Sanity check: at dimension `2`, scale `1`, and curvature `2`, the comparison radial mean
equals `Real.sqrt Real.pi / 2`. -/
theorem integral_id_comparisonRadialMeasure_sq_two_one :
    ∫ r, r ∂(comparisonRadialMeasure 2 1 (fun r ↦ (2 / 2 : ℝ) * r ^ 2)) =
      Real.sqrt Real.pi / 2 := by
  have h := integral_id_comparisonRadialMeasure_rpow
    (n := 2) (δ := 1) (μ := 2) (q := 2) (by norm_num) zero_lt_one (by norm_num) one_lt_two
  simp only [Real.rpow_two] at h
  rw [h]
  norm_num
  rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

end PowerMajorants

end Papers.arxiv_2607_08670
