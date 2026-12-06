module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Fiedorowicz, Muthu Veerappan
   Ramalingam, "Generalizations of the Squircle-Lemniscate Relation and Keplerian Dynamics",
   arXiv:2601.17358 (v5), https://arxiv.org/abs/2601.17358. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17358.FundamentalIdentity
public import Papers.arxiv_2601_17358.PolarGeometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Sinusoidal Spiral Leaf Lengths, Lamé Areas, and Superellipse Areas

Formalization of Section 1 perimeter/area summary, Section 3, Remark 3 and Corollary 4, and
Section 4, Remark 8 area-fraction identities of Fiedorowicz and Ramalingam (`arXiv:2601.17358v5`):
arc lengths of principal and translated leaves of sinusoidal spirals (both in polar-derivative
form and as Euclidean arc lengths of `sinusoidalSpiralPoint`), 2D Lebesgue areas of Lamé curves
and general superellipses, the spiral-perimeter to Lamé-area ratio, and the first-quadrant /
first-octant area identifications.

## Main declarations

- `Papers.arxiv_2601_17358.sinusoidalSpiral_principalLeaf_arcLength_eq`,
  `Papers.arxiv_2601_17358.sinusoidalSpiral_principalLeaf_arcLength_deriv_eq`,
  `Papers.arxiv_2601_17358.sinusoidalSpiralPoint_principalLeaf_arcLength_eq`,
  `Papers.arxiv_2601_17358.sinusoidalSpiral_leaf_arcLength_deriv_eq`: arc length `ϖ_α` of a
  principal leaf (in angular, polar-derivative, and Euclidean curve form) and of each congruent
  leaf of the `n`-leaf spiral.
- `Papers.arxiv_2601_17358.superellipse_area_eq`,
  `Papers.arxiv_2601_17358.lameRegionSet_volume_eq`,
  `Papers.arxiv_2601_17358.sinusoidalSpiral_perimeter_eq_mul_lame_area`,
  `Papers.arxiv_2601_17358.sinusoidalSpiralPoint_perimeter_eq_mul_lame_area`: 2D Lebesgue areas
  of superellipses (Corollary 4) and Lamé curves, and the spiral-perimeter to Lamé-area ratio in
  both polar-derivative and Euclidean curve-velocity form.
- `Papers.arxiv_2601_17358.lame_quadrant_polarSectorArea_eq`,
  `Papers.arxiv_2601_17358.lame_octant_area_eq_one_eighth`: first-quadrant and first-octant
  sector area identities linking `polarSectorArea (lamePolarRadius n)` to
  `volume (lameRegionSet n)`.

## Source correspondence

- Section 1 (`2^(1/n - 1) n` perimeter-to-area factor) & Section 3, Remark 3:
  `lameRegionSet_volume_eq`, `sinusoidalSpiral_perimeter_eq_mul_lame_area`,
  `sinusoidalSpiralPoint_perimeter_eq_mul_lame_area`.
- Section 3, Corollary 4: `sinusoidalSpiral_principalLeaf_arcLength_eq`,
  `sinusoidalSpiral_principalLeaf_arcLength_deriv_eq`,
  `sinusoidalSpiralPoint_principalLeaf_arcLength_eq`, `superellipse_area_eq`.
- Section 4, Remark 8 (`1/4` and `1/8` area fractions): `lame_quadrant_polarSectorArea_eq`,
  `lame_octant_area_eq_one_eighth`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_17358

open Real Set MeasureTheory

private lemma eventually_ne_endpoints_sa (a b : ℝ) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a ∧ t ≠ b :=
  Filter.Eventually.and (compl_mem_ae_iff.mpr (measure_singleton a))
    (compl_mem_ae_iff.mpr (measure_singleton b))

private lemma intervalIntegrable_sin_rpow_sa {n : ℝ} (hn : 0 < n) :
    IntervalIntegrable (fun u : ℝ ↦ (Real.sin (n * u)) ^ (1 / n - 1))
      volume 0 (Real.pi / (2 * n)) := by
  set b := Real.pi / (2 * n)
  have hb0 : 0 ≤ b := by positivity
  by_cases hexp : 0 ≤ 1 / n - 1
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hb0]
    refine ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr hexp)
    exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  · push Not at hexp
    have hgt : -1 < 1 / n - 1 := by linarith [show (0 : ℝ) < 1 / n by positivity]
    have hdom : IntervalIntegrable
        (fun u : ℝ ↦ (2 * n / Real.pi) ^ (1 / n - 1) * u ^ (1 / n - 1)) volume 0 b :=
      (intervalIntegral.intervalIntegrable_rpow' hgt).const_mul _
    refine hdom.mono_fun' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u _ humem
    rw [uIoc_of_le hb0] at humem
    have hu0' : 0 < u := humem.1
    have hmul0 : 0 ≤ n * u := mul_nonneg hn.le hu0'.le
    have hmul1 : n * u ≤ Real.pi / 2 := by
      calc n * u ≤ n * b := mul_le_mul_of_nonneg_left humem.2 hn.le
        _ = Real.pi / 2 := by dsimp [b]; field_simp [hn.ne']
    have hsin_lb : (2 * n / Real.pi) * u ≤ Real.sin (n * u) := by
      calc (2 * n / Real.pi) * u = (2 / Real.pi) * (n * u) := by ring
        _ ≤ Real.sin (n * u) := Real.mul_le_sin hmul0 hmul1
    have hbase_pos : 0 < (2 * n / Real.pi) * u := by positivity
    have hsin_pos : 0 < Real.sin (n * u) := lt_of_lt_of_le hbase_pos hsin_lb
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hsin_pos.le _),
      ← Real.mul_rpow (by positivity) hu0'.le]
    exact Real.rpow_le_rpow_of_nonpos hbase_pos hsin_lb hexp.le

/-- Arc length of the principal leaf of the sinusoidal spiral `r^(α/2) = cos(α θ / 2)` over
`-π / α ≤ θ ≤ π / α` equals `sinusoidalPeriod α = 2 ∫ r in 0..1, (√(1 - r^α))⁻¹`
(Section 3, Corollary 4 of `arXiv:2601.17358v5`). -/
theorem sinusoidalSpiral_principalLeaf_arcLength_eq {α : ℝ} (hα : 0 < α) :
    (∫ θ in (-Real.pi / α)..(Real.pi / α),
      (Real.cos ((α / 2) * θ)) ^ (1 / (α / 2) - 1)) = sinusoidalPeriod α := by
  set b := Real.pi / α
  have hα2 : 0 < α / 2 := half_pos hα
  have hb_eq : Real.pi / (2 * (α / 2)) = b := by dsimp [b]; ring
  have hpos_half : (∫ θ in (0 : ℝ)..b,
      (Real.cos ((α / 2) * θ)) ^ (1 / (α / 2) - 1)) =
      ∫ r in (0 : ℝ)..1, (Real.sqrt (1 - r ^ α))⁻¹ := by
    have h := sinusoidalSpiral_arcLength_eq (n := α / 2) (R₁ := 0) (R₂ := 1)
      hα2 le_rfl zero_le_one le_rfl
    have h0 : Real.arccos ((0 : ℝ) ^ (α / 2)) / (α / 2) = b := by
      rw [Real.zero_rpow hα2.ne', Real.arccos_zero]
      dsimp [b]
      field_simp [hα.ne']
    have h1 : Real.arccos ((1 : ℝ) ^ (α / 2)) / (α / 2) = 0 := by
      rw [Real.one_rpow, Real.arccos_one, zero_div]
    rw [h0, h1, sinusoidalArcLength_def, show 2 * (α / 2) = α by ring] at h
    exact h
  have hneg_half : (∫ θ in (-b)..(0 : ℝ),
      (Real.cos ((α / 2) * θ)) ^ (1 / (α / 2) - 1)) =
      ∫ θ in (0 : ℝ)..b, (Real.cos ((α / 2) * θ)) ^ (1 / (α / 2) - 1) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun θ : ℝ ↦ (Real.cos ((α / 2) * θ)) ^ (1 / (α / 2) - 1)) (a := -b) (b := 0)
    rw [neg_neg, neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [mul_neg, Real.cos_neg]
  have hint_pos : IntervalIntegrable
      (fun θ : ℝ ↦ (Real.cos ((α / 2) * θ)) ^ (1 / (α / 2) - 1)) volume 0 b := by
    have hbase := intervalIntegrable_sin_rpow_sa hα2
    rw [hb_eq] at hbase
    have hcomp := hbase.comp_sub_left b
    rw [sub_zero, sub_self] at hcomp
    refine hcomp.symm.congr fun θ _ ↦ ?_
    have harg : (α / 2) * (b - θ) = Real.pi / 2 - (α / 2) * θ := by
      dsimp [b]; field_simp [hα.ne']
    rw [harg, Real.sin_pi_div_two_sub]
  have hint_neg : IntervalIntegrable
      (fun θ : ℝ ↦ (Real.cos ((α / 2) * θ)) ^ (1 / (α / 2) - 1)) volume (-b) 0 := by
    have hcomp := hint_pos.comp_mul_left (c := (-1 : ℝ))
    rw [zero_div, div_neg, div_one] at hcomp
    refine hcomp.symm.congr fun θ _ ↦ ?_
    simp [mul_neg, Real.cos_neg]
  have hneg_b : -Real.pi / α = -b := neg_div α Real.pi
  rw [hneg_b, ← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos,
    hneg_half, hpos_half, sinusoidalPeriod_def, two_mul]

/-- Literal `deriv`-form arc length of the principal leaf of `r^(α/2) = cos(α θ / 2)` over
`-π / α ≤ θ ≤ π / α`. -/
theorem sinusoidalSpiral_principalLeaf_arcLength_deriv_eq {α : ℝ} (hα : 0 < α) :
    (∫ θ in (-Real.pi / α)..(Real.pi / α),
      Real.sqrt (sinusoidalSpiralRadius (α / 2) θ ^ 2 +
        deriv (sinusoidalSpiralRadius (α / 2)) θ ^ 2)) = sinusoidalPeriod α := by
  rw [← sinusoidalSpiral_principalLeaf_arcLength_eq hα]
  have hα2 : 0 < α / 2 := half_pos hα
  have hpi : Real.pi / (2 * (α / 2)) = Real.pi / α := by ring
  have hneg_pi : -Real.pi / α = -(Real.pi / α) := neg_div α Real.pi
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ θ ∂(volume : Measure ℝ),
      (θ ≠ -Real.pi / α ∧ θ ≠ Real.pi / α) ∧ θ ≠ 0 :=
    Filter.Eventually.and (eventually_ne_endpoints_sa (-Real.pi / α) (Real.pi / α))
      (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))
  filter_upwards [hne] with θ ⟨⟨_, hθb⟩, hθ0⟩ hθmem
  have hle : -Real.pi / α ≤ Real.pi / α := by
    rw [hneg_pi]; linarith [div_nonneg Real.pi_pos.le hα.le]
  rw [uIoc_of_le hle] at hθmem
  have hθ_gt : -Real.pi / α < θ := hθmem.1
  have hθ_lt : θ < Real.pi / α := lt_of_le_of_ne hθmem.2 hθb
  rcases lt_or_gt_of_ne hθ0 with hneg | hpos
  · have hθ_neg1 : 0 < -θ := neg_pos.mpr hneg
    have hθ_neg2 : -θ < Real.pi / (2 * (α / 2)) := by linarith
    rw [sinusoidalSpiral_deriv_of_neg hα2 (by linarith) hneg]
    have hsp := sinusoidalSpiral_speed_eq hα2 hθ_neg1 hθ_neg2
    rw [sinusoidalSpiralRadius_neg, mul_neg, Real.cos_neg, Real.sin_neg] at hsp
    simpa [neg_sq] using hsp
  · rw [sinusoidalSpiral_deriv_of_pos hα2 hpos (hpi.symm ▸ hθ_lt),
      sinusoidalSpiral_speed_eq hα2 hpos (hpi.symm ▸ hθ_lt)]

private lemma differentiableAt_sinusoidalSpiralRadius_of_ne_zero {n θ : ℝ} (hn : 0 < n)
    (hθ_gt : -(Real.pi / (2 * n)) < θ) (hθ_lt : θ < Real.pi / (2 * n)) (hθ0 : θ ≠ 0) :
    DifferentiableAt ℝ (sinusoidalSpiralRadius n) θ := by
  rcases lt_or_gt_of_ne hθ0 with hneg | hpos
  · have hd := sinusoidalSpiral_hasDerivAt hn (neg_pos.mpr hneg) (neg_lt.mpr hθ_gt)
    have hcomp := hd.differentiableAt.comp θ differentiableAt_id.neg
    have hfun : (fun t : ℝ ↦ sinusoidalSpiralRadius n (-t)) = sinusoidalSpiralRadius n := by
      funext t
      exact sinusoidalSpiralRadius_neg n t
    simpa [Function.comp_def, hfun] using hcomp
  · exact (sinusoidalSpiral_hasDerivAt hn hpos hθ_lt).differentiableAt

/-- Euclidean arc length of the principal leaf of the planar sinusoidal spiral curve
`sinusoidalSpiralPoint (α / 2)` over `-π / α ≤ θ ≤ π / α` equals `sinusoidalPeriod α`. -/
theorem sinusoidalSpiralPoint_principalLeaf_arcLength_eq {α : ℝ} (hα : 0 < α) :
    (∫ θ in (-Real.pi / α)..(Real.pi / α),
      ‖deriv (sinusoidalSpiralPoint (α / 2)) θ‖) = sinusoidalPeriod α := by
  rw [← sinusoidalSpiral_principalLeaf_arcLength_deriv_eq hα]
  have hα2 : 0 < α / 2 := half_pos hα
  have hpi : Real.pi / (2 * (α / 2)) = Real.pi / α := by ring
  have hneg_pi : -Real.pi / α = -(Real.pi / α) := neg_div α Real.pi
  have hfun : sinusoidalSpiralPoint (α / 2) =
      fun t : ℝ ↦ polarPoint (sinusoidalSpiralRadius (α / 2) t) t := by
    funext t
    exact sinusoidalSpiralPoint_def (α / 2) t
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ θ ∂(volume : Measure ℝ),
      (θ ≠ -Real.pi / α ∧ θ ≠ Real.pi / α) ∧ θ ≠ 0 :=
    Filter.Eventually.and (eventually_ne_endpoints_sa (-Real.pi / α) (Real.pi / α))
      (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))
  filter_upwards [hne] with θ ⟨⟨_, hθb⟩, hθ0⟩ hθmem
  have hle : -Real.pi / α ≤ Real.pi / α := by
    rw [hneg_pi]; linarith [div_nonneg Real.pi_pos.le hα.le]
  rw [uIoc_of_le hle] at hθmem
  have hθ_gt : -(Real.pi / (2 * (α / 2))) < θ := by linarith [hθmem.1]
  have hθ_lt : θ < Real.pi / (2 * (α / 2)) := hpi.symm ▸ lt_of_le_of_ne hθmem.2 hθb
  rw [hfun, norm_deriv_polarPoint_curve
    (differentiableAt_sinusoidalSpiralRadius_of_ne_zero hα2 hθ_gt hθ_lt hθ0)]

/-- Literal `deriv`-form arc length of the `k`-th leaf (`k ∈ ℕ`) of the `n`-leaf sinusoidal
spiral `r^n = cos(n θ)` over `[2 π k / n - π / (2 n), 2 π k / n + π / (2 n)]`. -/
theorem sinusoidalSpiral_leaf_arcLength_deriv_eq {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (∫ θ in (2 * Real.pi * (k : ℝ) / (n : ℝ) - Real.pi / (2 * (n : ℝ)))..
        (2 * Real.pi * (k : ℝ) / (n : ℝ) + Real.pi / (2 * (n : ℝ))),
      Real.sqrt (sinusoidalSpiralRadius n θ ^ 2 + deriv (sinusoidalSpiralRadius n) θ ^ 2)) =
      sinusoidalPeriod (2 * n) := by
  set c : ℝ := 2 * Real.pi * (k : ℝ) / (n : ℝ)
  set b : ℝ := Real.pi / (2 * (n : ℝ))
  have hshift := intervalIntegral.integral_comp_add_left
    (fun θ : ℝ ↦ Real.sqrt (sinusoidalSpiralRadius n θ ^ 2 +
      deriv (sinusoidalSpiralRadius n) θ ^ 2)) c (a := -b) (b := b)
  rw [← sub_eq_add_neg c b] at hshift
  have hper_r : ∀ θ : ℝ, sinusoidalSpiralRadius n (c + θ) = sinusoidalSpiralRadius n θ := by
    intro θ
    rw [add_comm]
    exact sinusoidalSpiralRadius_add_two_pi_div hn.ne' (k : ℤ) θ
  have hper_fun : (fun θ : ℝ ↦ sinusoidalSpiralRadius n (c + θ)) = sinusoidalSpiralRadius n :=
    funext hper_r
  have hper_d : ∀ θ : ℝ, deriv (sinusoidalSpiralRadius n) (c + θ) =
      deriv (sinusoidalSpiralRadius n) θ := by
    intro θ
    have hcomp : deriv (fun t : ℝ ↦ sinusoidalSpiralRadius n (c + t)) θ =
        deriv (sinusoidalSpiralRadius n) (c + θ) := by
      have hid := deriv_comp_add_const (f := sinusoidalSpiralRadius n) c θ
      simpa [add_comm] using hid
    rw [← hcomp, hper_fun]
  have heq : (∫ θ in (-b)..b, Real.sqrt (sinusoidalSpiralRadius n (c + θ) ^ 2 +
        deriv (sinusoidalSpiralRadius n) (c + θ) ^ 2)) =
      ∫ θ in (-b)..b, Real.sqrt (sinusoidalSpiralRadius n θ ^ 2 +
        deriv (sinusoidalSpiralRadius n) θ ^ 2) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [hper_r, hper_d]
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hleaf := sinusoidalSpiral_principalLeaf_arcLength_deriv_eq hn_pos
  have hn_half : (2 * (n : ℝ)) / 2 = (n : ℝ) := by ring
  have hneg_b : -Real.pi / (2 * (n : ℝ)) = -b := neg_div _ Real.pi
  rw [hn_half, hneg_b] at hleaf
  rw [← hshift, heq, hleaf]

private lemma superellipse_integral_area_eq {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) (hb : 0 < b) :
    volume (superellipseRegionSet α a b) =
      ENNReal.ofReal (4 * a * b * ∫ u in (0 : ℝ)..1, (1 - u ^ α) ^ (1 / α)) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 / a| ^ α + |p.2 / b| ^ α ≤ 1}
  have hS_meas : MeasurableSet S := by
    have hf : Continuous fun p : ℝ × ℝ ↦ |p.1 / a| ^ α + |p.2 / b| ^ α :=
      ((continuous_abs.comp (continuous_fst.div_const a)).rpow_const (fun _ ↦ Or.inr hα.le)).add
        ((continuous_abs.comp (continuous_snd.div_const b)).rpow_const (fun _ ↦ Or.inr hα.le))
    exact isClosed_le hf continuous_const |>.measurableSet
  have hpre : e ⁻¹' S = superellipseRegionSet α a b := by
    ext p
    rw [mem_preimage, mem_superellipseRegionSet_iff]
    simp [S, e]
  rw [← hpre, he.measure_preimage hS_meas.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply hS_meas]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) =
      if |x| < a then ENNReal.ofReal (2 * b * (1 - |x / a| ^ α) ^ (1 / α)) else 0 := by
    intro x
    have hxa_eq : |x / a| = |x| / a := by rw [abs_div, abs_of_pos ha]
    rcases lt_trichotomy |x| a with hlt | heq | hgt
    · rw [ite_eq_left_iff.mpr fun hle ↦ absurd hlt hle]
      have hxa_lt1 : |x / a| < 1 := by rw [hxa_eq, div_lt_one ha]; exact hlt
      have hx_lt : |x / a| ^ α < 1 := Real.rpow_lt_one (abs_nonneg _) hxa_lt1 hα
      set R : ℝ := b * (1 - |x / a| ^ α) ^ (1 / α)
      have hset : Prod.mk x ⁻¹' S = Icc (-R) R := by
        ext y
        simp only [mem_preimage, S, Set.mem_ofPred_eq, mem_Icc]
        have hyb_eq : |y / b| = |y| / b := by rw [abs_div, abs_of_pos hb]
        constructor
        · intro hy
          have hyα : (|y| / b) ^ α ≤ 1 - |x / a| ^ α := by rw [← hyb_eq]; linarith
          have hy_div : |y| / b ≤ (1 - |x / a| ^ α) ^ (1 / α) := by
            calc |y| / b = ((|y| / b) ^ α) ^ (1 / α) := by
                  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hα.ne', Real.rpow_one]
              _ ≤ (1 - |x / a| ^ α) ^ (1 / α) :=
                  Real.rpow_le_rpow (by positivity) hyα (by positivity)
          have hy_le : |y| ≤ R := by
            dsimp [R]
            linarith [(div_le_iff₀ hb).mp hy_div]
          exact abs_le.mp hy_le
        · intro hy
          have hy_le : |y| ≤ b * (1 - |x / a| ^ α) ^ (1 / α) := abs_le.mpr hy
          have hy_div : |y| / b ≤ (1 - |x / a| ^ α) ^ (1 / α) := by
            rw [div_le_iff₀ hb]
            linarith
          have hyα : |y / b| ^ α ≤ 1 - |x / a| ^ α := by
            rw [hyb_eq]
            calc (|y| / b) ^ α ≤ ((1 - |x / a| ^ α) ^ (1 / α)) ^ α :=
                  Real.rpow_le_rpow (by positivity) hy_div hα.le
              _ = 1 - |x / a| ^ α := by
                  rw [← Real.rpow_mul (sub_nonneg.mpr hx_lt.le), one_div_mul_cancel hα.ne',
                    Real.rpow_one]
          linarith
      rw [hset, Real.volume_Icc]
      congr 1
      dsimp [R]
      ring
    · rw [ite_eq_right_iff.mpr fun hlt ↦ absurd heq hlt.ne]
      have hxa_one : |x / a| = 1 := by rw [hxa_eq, heq, div_self ha.ne']
      have hset : Prod.mk x ⁻¹' S = {0} := by
        ext y
        simp only [mem_preimage, S, Set.mem_ofPred_eq, hxa_one, Real.one_rpow, mem_singleton_iff]
        constructor
        · intro hy
          have hy0 : |y / b| ^ α ≤ 0 := by linarith
          by_contra hne
          have hyb_ne : y / b ≠ 0 := div_ne_zero hne hb.ne'
          exact not_lt.mpr hy0 (Real.rpow_pos_of_pos (abs_pos.mpr hyb_ne) _)
        · rintro rfl
          simp [Real.zero_rpow hα.ne']
      rw [hset, measure_singleton]
    · rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hgt (not_lt.mpr hlt.le)]
      have hxa_gt1 : 1 < |x / a| := by rw [hxa_eq, one_lt_div ha]; exact hgt
      have hx_gt : 1 < |x / a| ^ α := Real.one_lt_rpow hxa_gt1 hα
      have hset : Prod.mk x ⁻¹' S = ∅ := by
        ext y
        simp only [mem_preimage, S, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        linarith [Real.rpow_nonneg (abs_nonneg (y / b)) α]
      rw [hset, measure_empty]
  simp_rw [hslice]
  have hioo : (∫⁻ x : ℝ,
        if |x| < a then ENNReal.ofReal (2 * b * (1 - |x / a| ^ α) ^ (1 / α)) else 0) =
      ∫⁻ x in Ioo (-a) a, ENNReal.ofReal (2 * b * (1 - |x / a| ^ α) ^ (1 / α)) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun x ↦ ?_
    simp [Set.indicator, abs_lt]
  rw [hioo, setLIntegral_congr Ioo_ae_eq_Ioc]
  have hcont : ContinuousOn (fun x : ℝ ↦ 2 * b * (1 - |x / a| ^ α) ^ (1 / α)) (Icc (-a) a) := by
    refine continuousOn_const.mul
      (ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr (by positivity)))
    exact continuousOn_const.sub
      ((continuous_abs.comp (continuous_id.div_const a)).rpow_const
        (fun _ ↦ Or.inr hα.le)).continuousOn
  have hnonneg : ∀ x ∈ Ioc (-a) a, 0 ≤ 2 * b * (1 - |x / a| ^ α) ^ (1 / α) := by
    intro x hx
    have habs : |x| ≤ a := abs_le.mpr ⟨hx.1.le, hx.2⟩
    have hxa_le : |x / a| ≤ 1 := by
      rw [abs_div, abs_of_pos ha, div_le_one ha]
      exact habs
    have hbase : 0 ≤ 1 - |x / a| ^ α :=
      sub_nonneg.mpr (Real.rpow_le_one (abs_nonneg _) hxa_le hα.le)
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hbase _)
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg)]
  congr 1
  have hcont1 : ContinuousOn (fun x : ℝ ↦ 2 * b * (1 - |x / a| ^ α) ^ (1 / α)) (uIcc (-a) 0) := by
    rw [uIcc_of_le (by linarith)]
    exact hcont.mono (Icc_subset_Icc_right ha.le)
  have hcont2 : ContinuousOn (fun x : ℝ ↦ 2 * b * (1 - |x / a| ^ α) ^ (1 / α)) (uIcc 0 a) := by
    rw [uIcc_of_le ha.le]
    exact hcont.mono (Icc_subset_Icc_left (by linarith))
  rw [← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
    ← intervalIntegral.integral_add_adjacent_intervals
      hcont1.intervalIntegrable hcont2.intervalIntegrable]
  have hsymm : (∫ x in (-a)..0, 2 * b * (1 - |x / a| ^ α) ^ (1 / α)) =
      ∫ x in (0 : ℝ)..a, 2 * b * (1 - |x / a| ^ α) ^ (1 / α) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun x : ℝ ↦ 2 * b * (1 - |x / a| ^ α) ^ (1 / α)) (a := -a) (b := 0)
    rw [neg_neg, neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [neg_div, abs_neg]
  rw [hsymm, ← two_mul, intervalIntegral.integral_const_mul]
  have hscale := intervalIntegral.integral_comp_div
    (fun u : ℝ ↦ (1 - |u| ^ α) ^ (1 / α)) ha.ne' (a := 0) (b := a)
  rw [zero_div, div_self ha.ne', smul_eq_mul] at hscale
  rw [hscale]
  have hcongr : (∫ u in (0 : ℝ)..1, (1 - |u| ^ α) ^ (1 / α)) =
      ∫ u in (0 : ℝ)..1, (1 - u ^ α) ^ (1 / α) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    rw [abs_of_nonneg hu.1]
  rw [hcongr]
  ring

/-- Corollary 4 (Section 3 of `arXiv:2601.17358v5`): for `α > 0` and semi-axes `a, b > 0`,
the 2D Lebesgue area enclosed by the superellipse `|x / a|^α + |y / b|^α ≤ 1` is
`2^(1 - 2 / α) * sinusoidalPeriod α * a * b`. -/
theorem superellipse_area_eq {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) (hb : 0 < b) :
    volume (superellipseRegionSet α a b) =
      ENNReal.ofReal ((2 : ℝ) ^ (1 - 2 / α) * sinusoidalPeriod α * a * b) := by
  rw [superellipse_integral_area_eq hα ha hb]
  congr 1
  have hfund := fundamental_integral_theorem (n := α / 2) (half_pos hα)
  rw [show 2 * (α / 2) = α by ring, show 1 / (α / 2) = 2 / α by ring] at hfund
  rw [sinusoidalPeriod_def, hfund]
  have hpow : (2 : ℝ) ^ (1 - 2 / α) * (2 : ℝ) ^ (2 / α) = 2 := by
    rw [← Real.rpow_add zero_lt_two]
    norm_num
  calc 4 * a * b * ∫ u in (0 : ℝ)..1, (1 - u ^ α) ^ (1 / α)
      = (2 * ((2 : ℝ) ^ (1 - 2 / α) * (2 : ℝ) ^ (2 / α))) *
          (∫ u in (0 : ℝ)..1, (1 - u ^ α) ^ (1 / α)) * a * b := by rw [hpow]; ring
    _ = (2 : ℝ) ^ (1 - 2 / α) * (2 * ((2 : ℝ) ^ (2 / α) *
          ∫ u in (0 : ℝ)..1, (1 - u ^ α) ^ (1 / α))) * a * b := by ring

/-- Total 2D Lebesgue area enclosed by the Lamé curve `|x|^(2n) + |y|^(2n) ≤ 1`
(Section 3, Remark 3 of `arXiv:2601.17358v5`):
`volume (lameRegionSet n) = ENNReal.ofReal (2 ^ (1 - 1 / n) * sinusoidalPeriod (2 * n))`. -/
theorem lameRegionSet_volume_eq {n : ℝ} (hn : 0 < n) :
    volume (lameRegionSet n) =
      ENNReal.ofReal ((2 : ℝ) ^ (1 - 1 / n) * sinusoidalPeriod (2 * n)) := by
  have hset : lameRegionSet n = superellipseRegionSet (2 * n) 1 1 := by
    ext p
    rw [mem_lameRegionSet_iff, mem_superellipseRegionSet_iff, div_one, div_one]
  rw [hset, superellipse_area_eq (by positivity) zero_lt_one zero_lt_one]
  congr 1
  have hexp : 2 / (2 * n) = 1 / n := by field_simp [hn.ne']
  rw [hexp]
  ring

/-- Section 1 and Section 3, Remark 3 perimeter-to-area relation: for a positive integer `n`, the
sum of the arc lengths of the `n` congruent leaves of `r^n = cos(n θ)` equals
`2^(1/n - 1) * n` times the 2D Lebesgue area enclosed by `x^(2n) + y^(2n) = 1`. -/
theorem sinusoidalSpiral_perimeter_eq_mul_lame_area {n : ℕ} (hn : 0 < n) :
    (∑ k ∈ Finset.range n,
      ∫ θ in (2 * Real.pi * (k : ℝ) / (n : ℝ) - Real.pi / (2 * (n : ℝ)))..
          (2 * Real.pi * (k : ℝ) / (n : ℝ) + Real.pi / (2 * (n : ℝ))),
        Real.sqrt (sinusoidalSpiralRadius n θ ^ 2 + deriv (sinusoidalSpiralRadius n) θ ^ 2)) =
      (2 : ℝ) ^ (1 / (n : ℝ) - 1) * (n : ℝ) * (volume (lameRegionSet n)).toReal := by
  have hsum : (∑ k ∈ Finset.range n,
      ∫ θ in (2 * Real.pi * (k : ℝ) / (n : ℝ) - Real.pi / (2 * (n : ℝ)))..
          (2 * Real.pi * (k : ℝ) / (n : ℝ) + Real.pi / (2 * (n : ℝ))),
        Real.sqrt (sinusoidalSpiralRadius n θ ^ 2 +
          deriv (sinusoidalSpiralRadius n) θ ^ 2)) =
      (n : ℝ) * sinusoidalPeriod (2 * n) := by
    have hleaf : ∀ k ∈ Finset.range n,
        (∫ θ in (2 * Real.pi * (k : ℝ) / (n : ℝ) - Real.pi / (2 * (n : ℝ)))..
            (2 * Real.pi * (k : ℝ) / (n : ℝ) + Real.pi / (2 * (n : ℝ))),
          Real.sqrt (sinusoidalSpiralRadius n θ ^ 2 +
            deriv (sinusoidalSpiralRadius n) θ ^ 2)) = sinusoidalPeriod (2 * n) :=
      fun k _ ↦ sinusoidalSpiral_leaf_arcLength_deriv_eq hn k
    rw [Finset.sum_congr rfl hleaf, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have harea_nonneg : 0 ≤ (2 : ℝ) ^ (1 - 1 / (n : ℝ)) * sinusoidalPeriod (2 * n) := by
    refine mul_nonneg (Real.rpow_nonneg zero_le_two _) ?_
    rw [sinusoidalPeriod_def]
    exact mul_nonneg zero_le_two (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by
      positivity)
  have hvol := lameRegionSet_volume_eq hn_pos
  have hpow : (2 : ℝ) ^ (1 / (n : ℝ) - 1) * (2 : ℝ) ^ (1 - 1 / (n : ℝ)) = 1 := by
    rw [← Real.rpow_add zero_lt_two]
    norm_num
  rw [hsum, hvol, ENNReal.toReal_ofReal harea_nonneg]
  calc (n : ℝ) * sinusoidalPeriod (2 * n)
      = ((2 : ℝ) ^ (1 / (n : ℝ) - 1) * (2 : ℝ) ^ (1 - 1 / (n : ℝ))) *
          ((n : ℝ) * sinusoidalPeriod (2 * n)) := by rw [hpow, one_mul]
    _ = (2 : ℝ) ^ (1 / (n : ℝ) - 1) * (n : ℝ) *
          ((2 : ℝ) ^ (1 - 1 / (n : ℝ)) * sinusoidalPeriod (2 * n)) := by ring

/-- Euclidean arc-length perimeter-to-area relation: for a positive integer `n`, the sum of the
Euclidean arc lengths of the `n` congruent leaves of `sinusoidalSpiralPoint n` equals
`2^(1/n - 1) * n` times the 2D Lebesgue area enclosed by `|x|^(2n) + |y|^(2n) ≤ 1`. -/
theorem sinusoidalSpiralPoint_perimeter_eq_mul_lame_area {n : ℕ} (hn : 0 < n) :
    (∑ k ∈ Finset.range n,
      ∫ θ in (2 * Real.pi * (k : ℝ) / (n : ℝ) - Real.pi / (2 * (n : ℝ)))..
          (2 * Real.pi * (k : ℝ) / (n : ℝ) + Real.pi / (2 * (n : ℝ))),
        ‖deriv (sinusoidalSpiralPoint n) θ‖) =
      (2 : ℝ) ^ (1 / (n : ℝ) - 1) * (n : ℝ) * (volume (lameRegionSet n)).toReal := by
  rw [← sinusoidalSpiral_perimeter_eq_mul_lame_area hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfun : sinusoidalSpiralPoint n =
      fun t : ℝ ↦ polarPoint (sinusoidalSpiralRadius n t) t := by
    funext t
    exact sinusoidalSpiralPoint_def n t
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set c : ℝ := 2 * Real.pi * (k : ℝ) / (n : ℝ)
  set b : ℝ := Real.pi / (2 * (n : ℝ))
  have hb_nonneg : 0 ≤ b := by positivity
  have hle : c - b ≤ c + b := by linarith
  have hshift_fun : (fun t : ℝ ↦ sinusoidalSpiralRadius n (t - c)) = sinusoidalSpiralRadius n := by
    funext t
    have hsub : t - c = t + 2 * Real.pi * ((-k : ℤ) : ℝ) / (n : ℝ) := by
      dsimp [c]
      push_cast
      ring
    rw [hsub]
    exact sinusoidalSpiralRadius_add_two_pi_div hn.ne' (-k : ℤ) t
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ θ ∂(volume : Measure ℝ), (θ ≠ c - b ∧ θ ≠ c + b) ∧ θ ≠ c :=
    Filter.Eventually.and (eventually_ne_endpoints_sa (c - b) (c + b))
      (compl_mem_ae_iff.mpr (measure_singleton c))
  filter_upwards [hne] with θ ⟨⟨_, hθb⟩, hθc⟩ hθmem
  rw [uIoc_of_le hle] at hθmem
  have hφ_gt : -b < θ - c := by linarith [hθmem.1]
  have hφ_lt : θ - c < b := by linarith [lt_of_le_of_ne hθmem.2 hθb]
  have hφ0 : θ - c ≠ 0 := sub_ne_zero.mpr hθc
  have hdiff_φ : DifferentiableAt ℝ (sinusoidalSpiralRadius n) (θ - c) :=
    differentiableAt_sinusoidalSpiralRadius_of_ne_zero hn_pos hφ_gt hφ_lt hφ0
  have hdiff_θ : DifferentiableAt ℝ (sinusoidalSpiralRadius n) θ := by
    have hcomp := hdiff_φ.comp θ (differentiableAt_id.sub_const c)
    simpa [Function.comp_def, hshift_fun] using hcomp
  rw [hfun, norm_deriv_polarPoint_curve hdiff_θ]

private lemma lameRegionSet_firstQuadrant_eq_polarSector {n : ℝ} (hn : 0 < n) :
    {p ∈ lameRegionSet n | 0 ≤ p 0 ∧ 0 ≤ p 1} =
      polarSectorSet (lamePolarRadius n) 0 (Real.pi / 2) := by
  ext p
  rw [Set.mem_ofPred_eq, mem_lameRegionSet_iff, mem_polarSectorSet_iff]
  constructor
  · rintro ⟨hp_mem, hp0, hp1⟩
    by_cases hzero : p 0 = 0 ∧ p 1 = 0
    · refine ⟨0, ⟨le_rfl, (div_pos Real.pi_pos zero_lt_two).le⟩, 0,
        ⟨le_rfl, (lamePolarRadius_pos hn 0).le⟩, ?_⟩
      ext i
      fin_cases i <;> simp [hzero.1, hzero.2]
    · set ρ : ℝ := ‖p‖
      have hsq : ρ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
      have hρ_pos : 0 < ρ := by
        rw [norm_pos_iff]
        intro hp
        apply hzero
        exact ⟨by simp [hp], by simp [hp]⟩
      have hp0_le : p 0 ≤ ρ := by
        have hp0_sq : p 0 ^ 2 ≤ ρ ^ 2 := by rw [hsq]; linarith [sq_nonneg (p 1)]
        nlinarith [sq_nonneg (p 0)]
      have hdiv_nonneg : 0 ≤ p 0 / ρ := div_nonneg hp0 hρ_pos.le
      have hdiv_le : p 0 / ρ ≤ 1 := (div_le_one hρ_pos).mpr hp0_le
      set θ : ℝ := Real.arccos (p 0 / ρ)
      have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
      have hθ1 : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hdiv_nonneg
      have hcos : Real.cos θ = p 0 / ρ := Real.cos_arccos (by linarith) hdiv_le
      have hsin_sq : Real.sin θ ^ 2 = (p 1 / ρ) ^ 2 := by
        have h1 := Real.cos_sq_add_sin_sq θ
        rw [hcos] at h1
        have hsum : (p 0 / ρ) ^ 2 + (p 1 / ρ) ^ 2 = 1 := by
          field_simp [hρ_pos.ne']
          linarith
        linarith
      have hsin : Real.sin θ = p 1 / ρ := by
        have hsin_nonneg : 0 ≤ Real.sin θ :=
          Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
        have hdiv1_nonneg : 0 ≤ p 1 / ρ := div_nonneg hp1 hρ_pos.le
        nlinarith
      have hp_eq : p = polarPoint ρ θ := by
        ext i
        fin_cases i
        · simp [polarPoint_apply_zero, hcos, mul_div_cancel₀ _ hρ_pos.ne']
        · simp [polarPoint_apply_one, hsin, mul_div_cancel₀ _ hρ_pos.ne']
      have h2n : 0 < 2 * n := by positivity
      have hamp : 0 < |Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n) :=
        cos_rpow_add_sin_rpow_pos hn θ
      have hρ_rpow : ρ ^ (2 * n) * (|Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n)) ≤ 1 := by
        have hx : |p 0| = ρ * |Real.cos θ| := by
          have : p 0 = ρ * Real.cos θ := by rw [hcos, mul_div_cancel₀ _ hρ_pos.ne']
          rw [this, abs_mul, abs_of_pos hρ_pos]
        have hy : |p 1| = ρ * |Real.sin θ| := by
          have : p 1 = ρ * Real.sin θ := by rw [hsin, mul_div_cancel₀ _ hρ_pos.ne']
          rw [this, abs_mul, abs_of_pos hρ_pos]
        rw [hx, hy, Real.mul_rpow hρ_pos.le (abs_nonneg _),
          Real.mul_rpow hρ_pos.le (abs_nonneg _), ← mul_add] at hp_mem
        exact hp_mem
      have hρ_le_rpow : ρ ^ (2 * n) ≤ 1 / (|Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n)) :=
        (le_div_iff₀ hamp).mpr hρ_rpow
      have h_eq : (1 / (|Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n))) ^ (1 / (2 * n)) =
          lamePolarRadius n θ := by
        rw [one_div, lamePolarRadius_def, ← Real.rpow_neg_one, ← Real.rpow_mul hamp.le]
        congr 1
        ring
      have hρ_le : ρ ≤ lamePolarRadius n θ := by
        calc ρ = (ρ ^ (2 * n)) ^ (1 / (2 * n)) := by
              rw [← Real.rpow_mul hρ_pos.le, mul_one_div_cancel h2n.ne', Real.rpow_one]
          _ ≤ (1 / (|Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n))) ^ (1 / (2 * n)) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hρ_pos.le _) hρ_le_rpow (by positivity)
          _ = lamePolarRadius n θ := h_eq
      exact ⟨θ, ⟨hθ0, hθ1⟩, ρ, ⟨hρ_pos.le, hρ_le⟩, hp_eq⟩
  · rintro ⟨θ, hθ, ρ, hρ, rfl⟩
    have hcos_nonneg : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
    have hsin_nonneg : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
    simp only [polarPoint_apply_zero, polarPoint_apply_one]
    refine ⟨?_, mul_nonneg hρ.1 hcos_nonneg, mul_nonneg hρ.1 hsin_nonneg⟩
    have h2n : 0 < 2 * n := by positivity
    have hamp := cos_rpow_add_sin_rpow_pos hn θ
    have hρ_pow : ρ ^ (2 * n) ≤ 1 / (|Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n)) := by
      calc ρ ^ (2 * n) ≤ lamePolarRadius n θ ^ (2 * n) :=
            Real.rpow_le_rpow hρ.1 hρ.2 h2n.le
        _ = 1 / (|Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n)) := by
            rw [lamePolarRadius_def, ← Real.rpow_mul hamp.le]
            have hexp : -(1 / (2 * n)) * (2 * n) = -1 := by field_simp [h2n.ne']
            rw [hexp, Real.rpow_neg_one, one_div]
    rw [abs_mul, abs_mul, abs_of_nonneg hρ.1, Real.mul_rpow hρ.1 (abs_nonneg _),
      Real.mul_rpow hρ.1 (abs_nonneg _), ← mul_add]
    exact (le_div_iff₀ hamp).mp hρ_pow

private lemma lameRegionSet_firstQuadrant_volume_eq {n : ℝ} (hn : 0 < n) :
    volume {p ∈ lameRegionSet n | 0 ≤ p 0 ∧ 0 ≤ p 1} =
      ENNReal.ofReal (∫ x in (0 : ℝ)..1, (1 - x ^ (2 * n)) ^ (1 / (2 * n))) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | |q.1| ^ (2 * n) + |q.2| ^ (2 * n) ≤ 1}
  let S₁ : Set (ℝ × ℝ) := {q ∈ S | 0 ≤ q.1 ∧ 0 ≤ q.2}
  let S₂ : Set (ℝ × ℝ) := {q ∈ S | q.1 ≤ 0 ∧ 0 ≤ q.2}
  let S₃ : Set (ℝ × ℝ) := {q ∈ S | 0 ≤ q.1 ∧ q.2 ≤ 0}
  let S₄ : Set (ℝ × ℝ) := {q ∈ S | q.1 ≤ 0 ∧ q.2 ≤ 0}
  have hS_meas : MeasurableSet S := by
    have hf : Continuous fun q : ℝ × ℝ ↦ |q.1| ^ (2 * n) + |q.2| ^ (2 * n) :=
      (continuous_abs.comp continuous_fst |>.rpow_const (fun _ ↦ Or.inr (by positivity))).add
        (continuous_abs.comp continuous_snd |>.rpow_const (fun _ ↦ Or.inr (by positivity)))
    exact isClosed_le hf continuous_const |>.measurableSet
  have hS₁_meas : MeasurableSet S₁ :=
    hS_meas.inter ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd))
  have hS₂_meas : MeasurableSet S₂ :=
    hS_meas.inter ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_const measurable_snd))
  have hS₃_meas : MeasurableSet S₃ :=
    hS_meas.inter ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_snd measurable_const))
  have hS₄_meas : MeasurableSet S₄ :=
    hS_meas.inter ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_snd measurable_const))
  have hpre_all : e ⁻¹' S = lameRegionSet n := by
    ext p
    rw [mem_preimage, mem_lameRegionSet_iff]
    simp [S, e]
  have hpre1 : e ⁻¹' S₁ = {p ∈ lameRegionSet n | 0 ≤ p 0 ∧ 0 ≤ p 1} := by
    ext p
    simp only [mem_preimage, S₁, S, Set.mem_ofPred_eq, mem_lameRegionSet_iff]
    simp [e]
  have hmp_x : MeasurePreserving (fun q : ℝ × ℝ ↦ (-q.1, q.2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
  have hmp_y : MeasurePreserving (fun q : ℝ × ℝ ↦ (q.1, -q.2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have hv2 : volume S₂ = volume S₁ := by
    have hpre2 : (fun q : ℝ × ℝ ↦ (-q.1, q.2)) ⁻¹' S₁ = S₂ := by
      ext q
      simp only [mem_preimage, S₁, S₂, S, Set.mem_ofPred_eq, abs_neg, neg_nonneg]
    rw [← hpre2, hmp_x.measure_preimage hS₁_meas.nullMeasurableSet]
  have hv3 : volume S₃ = volume S₁ := by
    have hpre3 : (fun q : ℝ × ℝ ↦ (q.1, -q.2)) ⁻¹' S₁ = S₃ := by
      ext q
      simp only [mem_preimage, S₁, S₃, S, Set.mem_ofPred_eq, abs_neg, neg_nonneg]
    rw [← hpre3, hmp_y.measure_preimage hS₁_meas.nullMeasurableSet]
  have hv4 : volume S₄ = volume S₁ := by
    have hpre4 : (fun q : ℝ × ℝ ↦ (q.1, -q.2)) ⁻¹' S₂ = S₄ := by
      ext q
      simp only [mem_preimage, S₂, S₄, S, Set.mem_ofPred_eq, abs_neg, neg_nonneg]
    rw [← hpre4, hmp_y.measure_preimage hS₂_meas.nullMeasurableSet, hv2]
  have hax1 : volume {q : ℝ × ℝ | q.1 = 0} = 0 := by
    rw [Measure.volume_eq_prod, show {q : ℝ × ℝ | q.1 = 0} = ({(0 : ℝ)} ×ˢ Set.univ) by ext; simp,
      Measure.prod_prod, measure_singleton, zero_mul]
  have hax2 : volume {q : ℝ × ℝ | q.2 = 0} = 0 := by
    rw [Measure.volume_eq_prod, show {q : ℝ × ℝ | q.2 = 0} = (Set.univ ×ˢ {(0 : ℝ)}) by ext; simp,
      Measure.prod_prod, measure_singleton, mul_zero]
  have hS_eq : S = (S₁ ∪ S₂) ∪ (S₃ ∪ S₄) := by
    ext q
    simp only [S₁, S₂, S₃, S₄, mem_union, Set.mem_ofPred_eq]
    rcases le_total 0 q.1 with h1 | h1 <;> rcases le_total 0 q.2 with h2 | h2 <;> tauto
  have h12 : volume (S₁ ∩ S₂) = 0 :=
    measure_mono_null (fun q hq ↦ le_antisymm hq.2.2.1 hq.1.2.1) hax1
  have h34 : volume (S₃ ∩ S₄) = 0 :=
    measure_mono_null (fun q hq ↦ le_antisymm hq.2.2.1 hq.1.2.1) hax1
  have htop_bot : volume ((S₁ ∪ S₂) ∩ (S₃ ∪ S₄)) = 0 := measure_mono_null (fun q hq ↦ by
    have hq2_ge : 0 ≤ q.2 := by rcases hq.1 with h | h <;> exact h.2.2
    have hq2_le : q.2 ≤ 0 := by rcases hq.2 with h | h <;> exact h.2.2
    exact le_antisymm hq2_le hq2_ge) hax2
  have hv_all_union : volume S = volume (S₁ ∪ S₂) + volume (S₃ ∪ S₄) := by
    have hu := measure_union_add_inter (S₁ ∪ S₂) (hS₃_meas.union hS₄_meas) (μ := volume)
    rw [← hS_eq, htop_bot, add_zero] at hu
    exact hu
  have hv_top : volume (S₁ ∪ S₂) = volume S₁ + volume S₂ := by
    have hu := measure_union_add_inter S₁ hS₂_meas (μ := volume)
    rw [h12, add_zero] at hu
    exact hu
  have hv_bot : volume (S₃ ∪ S₄) = volume S₃ + volume S₄ := by
    have hu := measure_union_add_inter S₃ hS₄_meas (μ := volume)
    rw [h34, add_zero] at hu
    exact hu
  have hvS : volume S = 4 * volume S₁ := by
    rw [hv_all_union, hv_top, hv_bot, hv2, hv3, hv4]
    ring
  have hv_all : volume S =
      ENNReal.ofReal (4 * ∫ x in (0 : ℝ)..1, (1 - x ^ (2 * n)) ^ (1 / (2 * n))) := by
    have hset : lameRegionSet n = superellipseRegionSet (2 * n) 1 1 := by
      ext p
      rw [mem_lameRegionSet_iff, mem_superellipseRegionSet_iff, div_one, div_one]
    rw [← he.measure_preimage hS_meas.nullMeasurableSet, hpre_all, hset,
      superellipse_integral_area_eq (by positivity) zero_lt_one zero_lt_one]
    simp
  have h4_eq : (4 : ENNReal) * volume S₁ =
      4 * ENNReal.ofReal (∫ x in (0 : ℝ)..1, (1 - x ^ (2 * n)) ^ (1 / (2 * n))) := by
    rw [← hvS, hv_all, ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hne4 : (4 : ENNReal) ≠ 0 := by norm_num
  have htop4 : (4 : ENNReal) ≠ ⊤ := by norm_num
  rw [← hpre1, he.measure_preimage hS₁_meas.nullMeasurableSet]
  exact (ENNReal.mul_right_inj hne4 htop4).mp h4_eq

/-- First-quadrant and first-octant area identities for the Lamé curve `|x|^(2n) + |y|^(2n) = 1`
(Section 4, Remark 8 of `arXiv:2601.17358v5`):
`polarSectorArea (lamePolarRadius n) 0 (π / 2) = ∫ x in 0..1, (1 - x^(2n))^(1/(2n))` and
`2 * polarSectorArea (lamePolarRadius n) 0 (π / 4) = ∫ x in 0..1, (1 - x^(2n))^(1/(2n))`. -/
theorem lame_quadrant_polarSectorArea_eq {n : ℝ} (hn : 0 < n) :
    polarSectorArea (lamePolarRadius n) 0 (Real.pi / 2) =
      ∫ x in (0 : ℝ)..1, (1 - x ^ (2 * n)) ^ (1 / (2 * n)) ∧
    2 * polarSectorArea (lamePolarRadius n) 0 (Real.pi / 4) =
      ∫ x in (0 : ℝ)..1, (1 - x ^ (2 * n)) ^ (1 / (2 * n)) := by
  have hvol1 := lameRegionSet_firstQuadrant_volume_eq hn
  rw [lameRegionSet_firstQuadrant_eq_polarSector hn,
    lame_polarSectorSet_volume_eq hn (by linarith [Real.pi_pos]) (by positivity)
      (by linarith [Real.pi_pos])] at hvol1
  have ha_nonneg : 0 ≤ polarSectorArea (lamePolarRadius n) 0 (Real.pi / 2) := by
    rw [polarSectorArea_def]
    exact intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ by positivity
  have hint_nonneg : 0 ≤ ∫ x in (0 : ℝ)..1, (1 - x ^ (2 * n)) ^ (1 / (2 * n)) :=
    intervalIntegral.integral_nonneg zero_le_one fun x hx ↦ by
      have hle : x ^ (2 * n) ≤ 1 := Real.rpow_le_one hx.1 hx.2 (by positivity)
      exact Real.rpow_nonneg (sub_nonneg.mpr hle) _
  have hquad : polarSectorArea (lamePolarRadius n) 0 (Real.pi / 2) =
      ∫ x in (0 : ℝ)..1, (1 - x ^ (2 * n)) ^ (1 / (2 * n)) := by
    have h := congrArg ENNReal.toReal hvol1
    rwa [ENNReal.toReal_ofReal ha_nonneg, ENNReal.toReal_ofReal hint_nonneg] at h
  have hcont : Continuous (lamePolarRadius n) := by
    have hfun : lamePolarRadius n =
        fun θ : ℝ ↦ (|Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n)) ^ (-(1 / (2 * n))) := by
      ext θ; rw [lamePolarRadius_def]
    rw [hfun]
    refine Continuous.rpow_const ?_ (fun θ ↦ Or.inl (cos_rpow_add_sin_rpow_pos hn θ).ne')
    exact (Real.continuous_cos.abs.rpow_const (fun _ ↦ Or.inr (by positivity))).add
      (Real.continuous_sin.abs.rpow_const (fun _ ↦ Or.inr (by positivity)))
  have hcont_sq : Continuous (fun θ : ℝ ↦ (1 / 2) * lamePolarRadius n θ ^ 2) :=
    continuous_const.mul (hcont.pow 2)
  have hadd : polarSectorArea (lamePolarRadius n) 0 (Real.pi / 4) +
      polarSectorArea (lamePolarRadius n) (Real.pi / 4) (Real.pi / 2) =
      polarSectorArea (lamePolarRadius n) 0 (Real.pi / 2) := by
    rw [polarSectorArea_def, polarSectorArea_def, polarSectorArea_def]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hcont_sq.intervalIntegrable _ _) (hcont_sq.intervalIntegrable _ _)
  have hsymm : polarSectorArea (lamePolarRadius n) (Real.pi / 4) (Real.pi / 2) =
      polarSectorArea (lamePolarRadius n) 0 (Real.pi / 4) := by
    rw [polarSectorArea_def, polarSectorArea_def]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ (1 / 2) * lamePolarRadius n θ ^ 2) (Real.pi / 2)
      (a := Real.pi / 4) (b := Real.pi / 2)
    rw [show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring, sub_self] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [lamePolarRadius_pi_div_two_sub]
  rw [hsymm, ← two_mul] at hadd
  exact ⟨hquad, hadd.trans hquad⟩

/-- Exact `1/8` and `1/4` fractions of the Lamé curve area (Section 4, Remark 8 of
`arXiv:2601.17358v5`):
`polarSectorArea (lamePolarRadius n) 0 (π / 4) = (1 / 8) * (volume (lameRegionSet n)).toReal` and
`∫ x in 0..1, (1 - x^(2n))^(1/(2n)) = (1 / 4) * (volume (lameRegionSet n)).toReal`. -/
theorem lame_octant_area_eq_one_eighth {n : ℝ} (hn : 0 < n) :
    polarSectorArea (lamePolarRadius n) 0 (Real.pi / 4) =
      (1 / 8) * (volume (lameRegionSet n)).toReal ∧
    (∫ x in (0 : ℝ)..1, (1 - x ^ (2 * n)) ^ (1 / (2 * n))) =
      (1 / 4) * (volume (lameRegionSet n)).toReal := by
  have hset : lameRegionSet n = superellipseRegionSet (2 * n) 1 1 := by
    ext p
    rw [mem_lameRegionSet_iff, mem_superellipseRegionSet_iff, div_one, div_one]
  have hvol := superellipse_integral_area_eq (by positivity) zero_lt_one zero_lt_one (α := 2 * n)
  rw [← hset] at hvol
  have hint_nonneg : 0 ≤ ∫ x in (0 : ℝ)..1, (1 - x ^ (2 * n)) ^ (1 / (2 * n)) :=
    intervalIntegral.integral_nonneg zero_le_one fun x hx ↦ by
      have hle : x ^ (2 * n) ≤ 1 := Real.rpow_le_one hx.1 hx.2 (by positivity)
      exact Real.rpow_nonneg (sub_nonneg.mpr hle) _
  have harea : (volume (lameRegionSet n)).toReal =
      4 * ∫ x in (0 : ℝ)..1, (1 - x ^ (2 * n)) ^ (1 / (2 * n)) := by
    have h := congrArg ENNReal.toReal hvol
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    linarith
  have hquad := (lame_quadrant_polarSectorArea_eq hn).2
  constructor <;> linarith

end Papers.arxiv_2601_17358
