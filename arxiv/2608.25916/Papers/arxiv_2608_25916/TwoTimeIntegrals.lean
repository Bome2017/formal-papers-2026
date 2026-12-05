module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Jangid, Aman Kumbhakar, Juliane U.
   Klamser, Tridib Sadhu, "Current fluctuations in a gas of active Ornstein-Uhlenbeck
   particles", arXiv:2608.25916 (v1), https://arxiv.org/abs/2608.25916. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25916.Defs
public import Papers.arxiv_2608_25916.TwoTimePropagators

import PaperLib.Probability.Distributions.BivariateGaussian.Limits
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Bivariate Gaussian Orthant Integrals, Price's Identity, and Velocity Mixtures

This module proves the core Gaussian integral identities needed for the two-time AOUP cumulant
generating functions and mixed second cumulants:

* `integral_Iic_bivariateStdGaussianCDF_div`, `integral_Iic_cdf_gaussianReal_div` — exact
  half-line integrals of `Φ₂(y / s₁, y / s₂; ρ)` and `Φ(y / s)`.
* `hasDerivAt_bivariateStdGaussianCDF_corr` — Price's identity `∂_ρ Φ₂(x, y; ρ) = φ₂(x, y; ρ)`.
* `bivariateStdGaussianCDF_eq_erfc_add_integral`, `bivariateStdGaussianCDF_eq_integral_erf` —
  integral formulas matching `I_{t₁, t₂}` and `f_{t₁, t₂}` in `Supp_Mat.tex` Eqs. (31)–(32).
* `integral_gaussianReal_bivariateStdGaussianCDF`, `integral_gaussianReal_cdf` — exact
  initial-velocity Gaussian mixture formulas.

## Source correspondence

* `Supp_Mat.tex` (`arXiv:2608.25916v1`), Section "Two-time current statistics" (Eqs. (24)–(33)).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_25916

section BivariateOrthantIntegrals

private lemma max_zero_min_add_symm (a b : ℝ) :
    max 0 (min a b) + max 0 (min (-a) (-b)) = (|a| + |b| - |a - b|) / 2 := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, min_eq_right (neg_le_neg hab), abs_of_nonpos (sub_nonpos.mpr hab)]
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb, max_eq_right ha, max_eq_left (by linarith)]; ring
    · have : a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩; simp [this.1, this.2]
    · rw [abs_of_nonpos ha, abs_of_nonneg hb, max_eq_left ha, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonpos ha, abs_of_nonpos hb, max_eq_left ha, max_eq_right (by linarith)]; ring
  · rw [min_eq_right hba, min_eq_left (neg_le_neg hba), abs_of_nonneg (sub_nonneg.mpr hba)]
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb, max_eq_right hb, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg ha, abs_of_nonpos hb, max_eq_left hb, max_eq_left (by linarith)]; ring
    · have : a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩; simp [this.1, this.2]
    · rw [abs_of_nonpos ha, abs_of_nonpos hb, max_eq_left hb, max_eq_right (by linarith)]; ring

private lemma bivariateStdNormal_map_fst {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (bivariateStdNormal ρ).map Prod.fst = gaussianReal 0 1 := by
  rw [bivariateStdGaussian_eq_map_prod_gaussianReal hρ,
    Measure.map_map measurable_fst (by fun_prop)]
  simp [Function.comp_def]

private lemma bivariateStdNormal_map_snd {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (bivariateStdNormal ρ).map Prod.snd = gaussianReal 0 1 := by
  rw [← bivariateStdGaussian_map_swap ρ, Measure.map_map measurable_snd measurable_swap]
  simpa [Function.comp_def] using bivariateStdNormal_map_fst hρ

private lemma bivariateStdNormal_map_linear_comb (s1 s2 : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (bivariateStdNormal ρ).map (fun p : ℝ × ℝ ↦ s1 * p.1 - s2 * p.2) =
      gaussianReal 0 (Real.toNNReal (s1 ^ 2 - 2 * ρ * s1 * s2 + s2 ^ 2)) := by
  have h1 : 0 ≤ 1 - ρ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
  let a : ℝ := s1 - s2 * ρ
  let b : ℝ := -s2 * √(1 - ρ ^ 2)
  let r2 : ℝ := s1 ^ 2 - 2 * ρ * s1 * s2 + s2 ^ 2
  have hr2_eq : a ^ 2 + b ^ 2 = r2 := by
    dsimp [a, b, r2]
    rw [mul_pow, neg_sq, Real.sq_sqrt h1]
    ring
  have hr2_nonneg : 0 ≤ r2 := by rw [← hr2_eq]; positivity
  rw [bivariateStdGaussian_eq_map_prod_gaussianReal hρ,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun p : ℝ × ℝ ↦ s1 * p.1 - s2 * p.2) ∘
      fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2)) =
      fun p : ℝ × ℝ ↦ a * p.1 + b * p.2 := by
    ext p
    simp [a, b]
    ring
  rw [hcomp]
  by_cases hr : r2 = 0
  · have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, hr2_eq]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, hr2_eq]
    have hr' : s1 ^ 2 - 2 * ρ * s1 * s2 + s2 ^ 2 = 0 := hr
    rw [hr', Real.toNNReal_zero, gaussianReal_zero_var]
    simp [ha0, hb0]
  · have hr_pos : 0 < r2 := lt_of_le_of_ne hr2_nonneg (Ne.symm hr)
    let t : ℝ := √r2
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hr_pos
    have hunit : (a / t) ^ 2 + (b / t) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, hr2_eq, Real.sq_sqrt hr2_nonneg, div_self hr_pos.ne']
    have hlin := gaussianReal_map_linear_combination (a / t) (b / t) hunit
    have hscale : (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) =
        (fun x : ℝ ↦ t * x) ∘ (fun p : ℝ × ℝ ↦ (a / t) * p.1 + (b / t) * p.2) := by
      ext p
      simp only [Function.comp_apply]
      field_simp [ht_pos.ne']
    rw [hscale, ← Measure.map_map (by fun_prop) (by fun_prop), hlin, gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    congr 1
    apply NNReal.coe_injective
    dsimp [t, r2]
    have hr2_nn : 0 ≤ s1 ^ 2 - 2 * ρ * s1 * s2 + s2 ^ 2 := hr2_nonneg
    rw [max_eq_left hr2_nn, Real.sq_sqrt hr2_nn]

/-- Exact half-line integral of the bivariate standard Gaussian CDF:
`\int_{-\infty}^{0} \Phi_2(y / s_1, y / s_2; \rho)\,dy =`
`(s_1 + s_2 - \sqrt{s_1^2 - 2\rho s_1 s_2 + s_2^2}) / (2\sqrt{2\pi})`,
together with integrability on `Iic 0`. -/
theorem integral_Iic_bivariateStdGaussianCDF_div {s1 s2 ρ : ℝ}
    (hs1 : 0 < s1) (hs2 : 0 < s2) (hρ : |ρ| ≤ 1) :
    IntegrableOn (fun y : ℝ ↦ bivariateStdGaussianCDF (y / s1) (y / s2) ρ) (Iic 0) ∧
      ∫ y in Iic (0 : ℝ), bivariateStdGaussianCDF (y / s1) (y / s2) ρ =
        (s1 + s2 - √(s1 ^ 2 - 2 * ρ * s1 * s2 + s2 ^ 2)) / (2 * √(2 * π)) := by
  let P : Measure (ℝ × ℝ) := bivariateStdNormal ρ
  let g : ℝ × ℝ → ℝ := fun p ↦ max 0 (min (s1 * p.1) (s2 * p.2))
  have hg_meas : Measurable g := by fun_prop
  have hg_nonneg : ∀ p, 0 ≤ g p := fun p ↦ le_max_left _ _
  have h1_int : Integrable (fun p : ℝ × ℝ ↦ s1 * |p.1|) P := by
    have h := (integrable_abs_gaussianReal 0 1).const_mul s1
    rw [← bivariateStdNormal_map_fst hρ, integrable_map_measure (by fun_prop) (by fun_prop)] at h
    exact h
  have h2_int : Integrable (fun p : ℝ × ℝ ↦ s2 * |p.2|) P := by
    have h := (integrable_abs_gaussianReal 0 1).const_mul s2
    rw [← bivariateStdNormal_map_snd hρ, integrable_map_measure (by fun_prop) (by fun_prop)] at h
    exact h
  have hg_int : Integrable g P := by
    refine h1_int.mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nonneg p)]
    exact max_le (by positivity) ((min_le_left _ _).trans
      ((le_abs_self _).trans_eq (by rw [abs_mul, abs_of_pos hs1])))
  have htonelli : ∫⁻ w in Ioi (0 : ℝ), P {p : ℝ × ℝ | w < g p} =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g p) ∂P := by
    let S : Set (ℝ × (ℝ × ℝ)) := {wp | wp.1 < g wp.2}
    have hS : MeasurableSet S := measurableSet_lt measurable_fst (hg_meas.comp measurable_snd)
    have hleft : ∫⁻ w in Ioi (0 : ℝ), P {p : ℝ × ℝ | w < g p} =
        ∫⁻ w in Ioi (0 : ℝ), ∫⁻ p : ℝ × ℝ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, p) ∂P := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
      have hpre : {p : ℝ × ℝ | w < g p} = (fun p ↦ (w, p)) ⁻¹' S := rfl
      have hpm : Measurable (fun p : ℝ × ℝ ↦ (w, p)) := by fun_prop
      rw [hpre, ← lintegral_indicator_one (hS.preimage hpm)]
      rfl
    have hswap : ∫⁻ w in Ioi (0 : ℝ), ∫⁻ p : ℝ × ℝ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, p) ∂P =
        ∫⁻ p : ℝ × ℝ, (∫⁻ w in Ioi (0 : ℝ), S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, p)) ∂P :=
      lintegral_lintegral_swap (f := fun w p ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, p))
        (measurable_const.indicator hS).aemeasurable
    rw [hleft, hswap]
    refine lintegral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    have hsec : ∫⁻ w in Ioi (0 : ℝ), S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, p) =
        volume (Ioo (0 : ℝ) (g p)) := by
      have hset : (fun w : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, p)) =
          (Iio (g p)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext w
        by_cases hw : w < g p <;> simp [S, hw]
      rw [hset, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        setLIntegral_one, Iio_inter_Ioi]
    rw [hsec, Real.volume_Ioo, sub_zero]
  have hcdf_eq : ∀ w : ℝ, 0 < w →
      ENNReal.ofReal (bivariateStdGaussianCDF (-w / s1) (-w / s2) ρ) = P {p : ℝ × ℝ | w < g p} := by
    intro w hw
    have hpre : {p : ℝ × ℝ | w < g p} = Ioi (w / s1) ×ˢ Ioi (w / s2) := by
      ext p
      simp only [Set.mem_ofPred_eq, g, lt_max_iff, lt_min_iff, mem_prod, mem_Ioi]
      have h0 : ¬ (w < 0) := not_lt.mpr hw.le
      simp only [h0, false_or, div_lt_iff₀' hs1, div_lt_iff₀' hs2]
    rw [hpre, show (-w / s1) = -(w / s1) by ring, show (-w / s2) = -(w / s2) by ring,
      bivariateStdGaussianCDF_eq_measureReal_Ioi _ _ hρ, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top P _)]
  have hIoi_int_lt : ∫⁻ w in Ioi (0 : ℝ),
      ENNReal.ofReal (bivariateStdGaussianCDF (-w / s1) (-w / s2) ρ) < ⊤ := by
    have hcongr : ∫⁻ w in Ioi (0 : ℝ),
        ENNReal.ofReal (bivariateStdGaussianCDF (-w / s1) (-w / s2) ρ) =
        ∫⁻ w in Ioi (0 : ℝ), P {p : ℝ × ℝ | w < g p} :=
      setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦ hcdf_eq w hw
    rw [hcongr, htonelli, ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg)]
    exact ENNReal.ofReal_lt_top
  have hmeas_cdf : Measurable (fun w : ℝ ↦ bivariateStdGaussianCDF (-w / s1) (-w / s2) ρ) := by
    have hrew : (fun w : ℝ ↦ bivariateStdGaussianCDF (-w / s1) (-w / s2) ρ) =
        fun w : ℝ ↦ (P {p : ℝ × ℝ | w ≤ -s1 * p.1 ∧ w ≤ -s2 * p.2}).toReal := by
      ext w
      rw [bivariateStdGaussianCDF_def, measureReal_def]
      congr 2
      ext p
      simp only [mem_prod, mem_Iic, Set.mem_ofPred_eq, le_div_iff₀' hs1, le_div_iff₀' hs2]
      constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
    have hm : Measurable (fun w : ℝ ↦ P {p : ℝ × ℝ | w ≤ -s1 * p.1 ∧ w ≤ -s2 * p.2}) := by
      have hmono : Antitone (fun w : ℝ ↦ P {p : ℝ × ℝ | w ≤ -s1 * p.1 ∧ w ≤ -s2 * p.2}) := by
        intro a b hab
        exact measure_mono fun p hp ↦ ⟨hab.trans hp.1, hab.trans hp.2⟩
      exact hmono.measurable
    rw [hrew]
    exact hm.ennreal_toReal
  have hint_neg : IntegrableOn (fun w : ℝ ↦ bivariateStdGaussianCDF (-w / s1) (-w / s2) ρ)
      (Ioi 0) := by
    refine ⟨hmeas_cdf.aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (bivariateStdGaussianCDF_nonneg _ _ ρ)] using hIoi_int_lt
  have hint_Iic : IntegrableOn (fun y : ℝ ↦ bivariateStdGaussianCDF (y / s1) (y / s2) ρ)
      (Iic 0) := by
    have hmp : MeasurePreserving Neg.neg (volume.restrict (Ioi (0 : ℝ)))
        (volume.restrict (Iic (0 : ℝ))) := by
      refine ⟨measurable_neg, ?_⟩
      conv_rhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
      rw [Measure.restrict_map measurable_neg measurableSet_Iic,
        show (Neg.neg ⁻¹' Iic (0 : ℝ) : Set ℝ) = Ici 0 by ext x; simp,
        Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    have hmeas_y : Measurable (fun y : ℝ ↦ bivariateStdGaussianCDF (y / s1) (y / s2) ρ) := by
      simpa only [Function.comp_def, neg_neg] using hmeas_cdf.comp measurable_neg
    rw [IntegrableOn, ← hmp.map_eq,
      integrable_map_measure hmeas_y.aestronglyMeasurable measurable_neg.aemeasurable]
    simpa only [IntegrableOn, Function.comp_def, neg_div] using hint_neg
  have hIic_eq_Ioi : ∫ y in Iic (0 : ℝ), bivariateStdGaussianCDF (y / s1) (y / s2) ρ =
      ∫ w in Ioi (0 : ℝ), bivariateStdGaussianCDF (-w / s1) (-w / s2) ρ := by
    have h := integral_comp_neg_Ioi (0 : ℝ)
      (fun w : ℝ ↦ bivariateStdGaussianCDF (w / s1) (w / s2) ρ)
    simp only [neg_zero, neg_div] at h
    simpa only [neg_div] using h.symm
  have hIoi_eq_Eg : ∫ w in Ioi (0 : ℝ), bivariateStdGaussianCDF (-w / s1) (-w / s2) ρ =
      ∫ p : ℝ × ℝ, g p ∂P := by
    have hcongr : ∫⁻ w in Ioi (0 : ℝ),
        ENNReal.ofReal (bivariateStdGaussianCDF (-w / s1) (-w / s2) ρ) =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g p) ∂P := by
      rw [← htonelli]
      exact setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦ hcdf_eq w hw
    rw [← ofReal_integral_eq_lintegral_ofReal hint_neg
      (ae_of_all _ fun _ ↦ bivariateStdGaussianCDF_nonneg _ _ _),
      ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg)] at hcongr
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ ↦ bivariateStdGaussianCDF_nonneg _ _ _)
      (integral_nonneg hg_nonneg)).mp hcongr
  have hsymm_Eg : ∫ p : ℝ × ℝ, g p ∂P =
      ∫ p : ℝ × ℝ, max 0 (min (s1 * (-p.1)) (s2 * (-p.2))) ∂P := by
    conv_lhs => rw [show P = (bivariateStdNormal ρ).map (fun p : ℝ × ℝ ↦ (-p.1, -p.2)) from
      (bivariateStdGaussian_map_neg ρ).symm,
      integral_map (by fun_prop) hg_meas.aestronglyMeasurable]
  have hg_neg_int : Integrable (fun p : ℝ × ℝ ↦ max 0 (min (s1 * (-p.1)) (s2 * (-p.2)))) P := by
    have h := hg_int
    change Integrable g (bivariateStdNormal ρ) at h
    rw [← bivariateStdGaussian_map_neg ρ,
      integrable_map_measure hg_meas.aestronglyMeasurable (by fun_prop)] at h
    exact h
  have hcomb_int : Integrable (fun p : ℝ × ℝ ↦ |s1 * p.1 - s2 * p.2|) P := by
    have h := h1_int.add h2_int
    refine h.mono' (by fun_prop :
      Continuous (fun p : ℝ × ℝ ↦ |s1 * p.1 - s2 * p.2|)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    calc
      |s1 * p.1 - s2 * p.2| ≤ |s1 * p.1| + |s2 * p.2| := abs_sub _ _
      _ = s1 * |p.1| + s2 * |p.2| := by rw [abs_mul, abs_mul, abs_of_pos hs1, abs_of_pos hs2]
  have hsum_Eg : 2 * ∫ p : ℝ × ℝ, g p ∂P =
      ((∫ p : ℝ × ℝ, |s1 * p.1| ∂P) + (∫ p : ℝ × ℝ, |s2 * p.2| ∂P) -
        ∫ p : ℝ × ℝ, |s1 * p.1 - s2 * p.2| ∂P) / 2 := by
    calc
      2 * ∫ p : ℝ × ℝ, g p ∂P
          = (∫ p : ℝ × ℝ, g p ∂P) + ∫ p : ℝ × ℝ, max 0 (min (s1 * (-p.1)) (s2 * (-p.2))) ∂P := by
            rw [← hsymm_Eg]; ring
      _ = ∫ p : ℝ × ℝ, (g p + max 0 (min (s1 * (-p.1)) (s2 * (-p.2)))) ∂P :=
            (integral_add hg_int hg_neg_int).symm
      _ = ∫ p : ℝ × ℝ, (|s1 * p.1| + |s2 * p.2| - |s1 * p.1 - s2 * p.2|) / 2 ∂P := by
            refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
            change max 0 (min (s1 * p.1) (s2 * p.2)) +
              max 0 (min (s1 * (-p.1)) (s2 * (-p.2))) = _
            simpa only [mul_neg] using max_zero_min_add_symm (s1 * p.1) (s2 * p.2)
      _ = ((∫ p : ℝ × ℝ, |s1 * p.1| ∂P) + (∫ p : ℝ × ℝ, |s2 * p.2| ∂P) -
            ∫ p : ℝ × ℝ, |s1 * p.1 - s2 * p.2| ∂P) / 2 := by
            rw [integral_div, integral_sub (h1_int.add h2_int |>.congr (ae_of_all _ fun p ↦ by
              simp [abs_mul, abs_of_pos hs1, abs_of_pos hs2])) hcomb_int,
              integral_add (h1_int.congr (ae_of_all _ fun p ↦ by
                simp [abs_mul, abs_of_pos hs1]))
                (h2_int.congr (ae_of_all _ fun p ↦ by simp [abs_mul, abs_of_pos hs2]))]
  have he1 : ∫ p : ℝ × ℝ, |s1 * p.1| ∂P = s1 * √(2 / π) := by
    have hcomp : ∫ p : ℝ × ℝ, |s1 * p.1| ∂P = s1 * ∫ x : ℝ, |x| ∂gaussianReal 0 1 := by
      simp_rw [abs_mul, abs_of_pos hs1, integral_const_mul]
      rw [← bivariateStdNormal_map_fst hρ, integral_map (by fun_prop) (by fun_prop)]
    rw [hcomp, integral_abs_gaussianReal]
    simp
  have he2 : ∫ p : ℝ × ℝ, |s2 * p.2| ∂P = s2 * √(2 / π) := by
    have hcomp : ∫ p : ℝ × ℝ, |s2 * p.2| ∂P = s2 * ∫ x : ℝ, |x| ∂gaussianReal 0 1 := by
      simp_rw [abs_mul, abs_of_pos hs2, integral_const_mul]
      rw [← bivariateStdNormal_map_snd hρ, integral_map (by fun_prop) (by fun_prop)]
    rw [hcomp, integral_abs_gaussianReal]
    simp
  have hr2_nonneg : 0 ≤ s1 ^ 2 - 2 * ρ * s1 * s2 + s2 ^ 2 := by
    have hquad : s1 ^ 2 - 2 * ρ * s1 * s2 + s2 ^ 2 = (s1 - ρ * s2) ^ 2 + (1 - ρ ^ 2) * s2 ^ 2 := by
      ring
    rw [hquad]
    have h1 : 0 ≤ 1 - ρ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
    positivity
  have he12 : ∫ p : ℝ × ℝ, |s1 * p.1 - s2 * p.2| ∂P =
      √(s1 ^ 2 - 2 * ρ * s1 * s2 + s2 ^ 2) * √(2 / π) := by
    have hcomp : ∫ p : ℝ × ℝ, |s1 * p.1 - s2 * p.2| ∂P =
        ∫ x : ℝ, |x| ∂((bivariateStdNormal ρ).map (fun p : ℝ × ℝ ↦ s1 * p.1 - s2 * p.2)) := by
      rw [integral_map (by fun_prop) (by fun_prop)]
    rw [hcomp, bivariateStdNormal_map_linear_comb s1 s2 hρ, integral_abs_gaussianReal,
      Real.coe_toNNReal _ hr2_nonneg,
      show 2 * (s1 ^ 2 - 2 * ρ * s1 * s2 + s2 ^ 2) / π =
        (s1 ^ 2 - 2 * ρ * s1 * s2 + s2 ^ 2) * (2 / π) by ring,
      Real.sqrt_mul hr2_nonneg]
  have hsqrt_alg : √(2 / π) / 4 = 1 / (2 * √(2 * π)) := by
    rw [Real.sqrt_div (by norm_num)]
    have hpi : 0 < √π := Real.sqrt_pos.mpr pi_pos
    have h2pi : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) π
    rw [h2pi]
    field_simp [hpi.ne', (Real.sqrt_pos.mpr (two_pos : (0 : ℝ) < 2)).ne']
    rw [Real.sq_sqrt (by norm_num)]
    ring
  refine ⟨hint_Iic, ?_⟩
  rw [hIic_eq_Ioi, hIoi_eq_Eg]
  rw [he1, he2, he12] at hsum_Eg
  calc
    ∫ p : ℝ × ℝ, g p ∂P
        = (s1 * √(2 / π) + s2 * √(2 / π) -
            √(s1 ^ 2 - 2 * ρ * s1 * s2 + s2 ^ 2) * √(2 / π)) / 4 := by linarith
    _ = (s1 + s2 - √(s1 ^ 2 - 2 * ρ * s1 * s2 + s2 ^ 2)) * (√(2 / π) / 4) := by ring
    _ = (s1 + s2 - √(s1 ^ 2 - 2 * ρ * s1 * s2 + s2 ^ 2)) / (2 * √(2 * π)) := by
          rw [hsqrt_alg]; ring

/-- Half-line integral of the univariate standard Gaussian CDF:
`\int_{-\infty}^{0} \Phi(y / s)\,dy = s / \sqrt{2\pi}` together with integrability on `Iic 0`. -/
theorem integral_Iic_cdf_gaussianReal_div {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun y : ℝ ↦ cdf (gaussianReal 0 1) (y / s)) (Iic 0) ∧
      ∫ y in Iic (0 : ℝ), cdf (gaussianReal 0 1) (y / s) = s / √(2 * π) := by
  have h2 := integral_Iic_bivariateStdGaussianCDF_div hs hs (ρ := 1) (by norm_num)
  have hfun : (fun y : ℝ ↦ bivariateStdGaussianCDF (y / s) (y / s) 1) =
      fun y : ℝ ↦ cdf (gaussianReal 0 1) (y / s) := by
    ext y
    rw [bivariateStdGaussianCDF_one, min_self]
  rw [hfun] at h2
  have h0 : √(s ^ 2 - 2 * 1 * s * s + s ^ 2) = 0 := by
    have : s ^ 2 - 2 * 1 * s * s + s ^ 2 = 0 := by ring
    rw [this, Real.sqrt_zero]
  rw [h0, sub_zero] at h2
  refine ⟨h2.1, ?_⟩
  rw [h2.2]
  ring

end BivariateOrthantIntegrals

section PriceAndRepresentations

private lemma norm_bivariatePDF_deriv_bound {r0 y u r : ℝ} (hr0_nonneg : 0 ≤ r0)
    (hr0_lt : r0 < 1) (hr : |r| ≤ r0) :
    ‖-(u - r * y) / (1 - r ^ 2) * bivariateStdGaussianPDF u y r‖ ≤
      ((√(2 * π))⁻¹ / ((1 - r0 ^ 2) * √(1 - r0 ^ 2))) * gaussianPDFReal 0 1 u * (|u| + |y|) := by
  have hr1 : |r| < 1 := hr.trans_lt hr0_lt
  have hpos_r0 : 0 < 1 - r0 ^ 2 := by nlinarith
  have hr_sq : 1 - r0 ^ 2 ≤ 1 - r ^ 2 := by
    rw [← sq_abs r]
    nlinarith [abs_nonneg r]
  have h1r2_pos : 0 < 1 - r ^ 2 := lt_of_lt_of_le hpos_r0 hr_sq
  have hsqrt_le : √(1 - r0 ^ 2) ≤ √(1 - r ^ 2) := Real.sqrt_le_sqrt hr_sq
  have hpdf_le : bivariateStdGaussianPDF u y r ≤
      gaussianPDFReal 0 1 u * (√(2 * π) * √(1 - r0 ^ 2))⁻¹ := by
    rw [bivariateStdGaussianPDF_eq_std_conditional_mul u y hr1, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg 0 1 u)
    have hg_le : gaussianPDFReal 0 1 ((y - r * u) / √(1 - r ^ 2)) ≤ (√(2 * π))⁻¹ := by
      rw [gaussianPDFReal_zero_one]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) two_pos.le)))
    calc
      gaussianPDFReal 0 1 ((y - r * u) / √(1 - r ^ 2)) * (√(1 - r ^ 2))⁻¹
          ≤ (√(2 * π))⁻¹ * (√(1 - r ^ 2))⁻¹ := mul_le_mul_of_nonneg_right hg_le (by positivity)
      _ ≤ (√(2 * π))⁻¹ * (√(1 - r0 ^ 2))⁻¹ := by gcongr
      _ = (√(2 * π) * √(1 - r0 ^ 2))⁻¹ := by rw [mul_inv]
  have hnum_le : |-(u - r * y)| ≤ |u| + |y| := by
    rw [abs_neg]
    calc
      |u - r * y| ≤ |u| + |r * y| := abs_sub u (r * y)
      _ = |u| + |r| * |y| := by rw [abs_mul]
      _ ≤ |u| + 1 * |y| := by gcongr
      _ = |u| + |y| := by ring
  rw [Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_nonneg (bivariateStdGaussianPDF_nonneg u y r), abs_of_pos h1r2_pos]
  calc
    |-(u - r * y)| / (1 - r ^ 2) * bivariateStdGaussianPDF u y r
        ≤ (|u| + |y|) / (1 - r0 ^ 2) *
            (gaussianPDFReal 0 1 u * (√(2 * π) * √(1 - r0 ^ 2))⁻¹) := by
          have hnonneg : 0 ≤ bivariateStdGaussianPDF u y r := bivariateStdGaussianPDF_nonneg u y r
          gcongr
    _ = ((√(2 * π))⁻¹ / ((1 - r0 ^ 2) * √(1 - r0 ^ 2))) *
          gaussianPDFReal 0 1 u * (|u| + |y|) := by
          have hsq_ne : √(1 - r0 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos_r0).ne'
          have h2pi_ne : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp [hpos_r0.ne', hsq_ne, h2pi_ne]

/-- Price's theorem: for `|ρ| < 1`, the derivative of `bivariateStdGaussianCDF x y ρ` with
respect to the correlation `ρ` equals `bivariateStdGaussianPDF x y ρ`. -/
theorem hasDerivAt_bivariateStdGaussianCDF_corr (x y : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    HasDerivAt (fun r : ℝ ↦ bivariateStdGaussianCDF x y r) (bivariateStdGaussianPDF x y ρ) ρ := by
  obtain ⟨r0, hr0_gt, hr0_lt⟩ := exists_between hρ
  have hr0_nonneg : 0 ≤ r0 := (abs_nonneg ρ).trans hr0_gt.le
  let ε : ℝ := r0 - |ρ|
  have hε_pos : 0 < ε := sub_pos.mpr hr0_gt
  let s : Set ℝ := Metric.ball ρ ε
  let F : ℝ → ℝ → ℝ := fun r u ↦ gaussianPDFReal 0 1 u *
    cdf (gaussianReal 0 1) ((y - r * u) / √(1 - r ^ 2))
  let F' : ℝ → ℝ → ℝ := fun r u ↦ -(u - r * y) / (1 - r ^ 2) * bivariateStdGaussianPDF u y r
  let C : ℝ := (√(2 * π))⁻¹ / ((1 - r0 ^ 2) * √(1 - r0 ^ 2))
  let bound : ℝ → ℝ := fun u ↦ C * gaussianPDFReal 0 1 u * (|u| + |y|)
  have hball_le : ∀ r ∈ s, |r| ≤ r0 := by
    intro r hr
    rw [Metric.mem_ball, Real.dist_eq] at hr
    linarith [abs_sub_abs_le_abs_sub r ρ]
  have hball_abs1 : ∀ r ∈ s, |r| < 1 := fun r hr ↦ (hball_le r hr).trans_lt hr0_lt
  have hF_meas : ∀ᶠ r in 𝓝 ρ, AEStronglyMeasurable (F r) (volume.restrict (Iic x)) :=
    Filter.Eventually.of_forall fun r ↦ ((measurable_gaussianPDFReal 0 1).mul
      ((monotone_cdf _).measurable.comp (by fun_prop))).aestronglyMeasurable
  have hbound_int_all : Integrable bound volume := by
    have h1 : Integrable (fun u : ℝ ↦ |u| * gaussianPDFReal 0 1 u) volume := by
      have h := integrable_abs_gaussianReal 0 1
      rw [integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero] at h
      simpa [smul_eq_mul, mul_comm] using h
    have h2 : Integrable (fun u : ℝ ↦ |y| * gaussianPDFReal 0 1 u) volume :=
      (integrable_gaussianPDFReal 0 1).const_mul |y|
    refine ((h1.add h2).const_mul C).congr (ae_of_all _ fun u ↦ ?_)
    dsimp only [bound, Pi.add_apply]
    ring
  have hF_int : Integrable (F ρ) (volume.restrict (Iic x)) := by
    refine (integrable_gaussianPDFReal 0 1).integrableOn.mono' ?_ (ae_of_all _ fun u ↦ ?_)
    · exact ((measurable_gaussianPDFReal 0 1).mul
        ((monotone_cdf _).measurable.comp (by fun_prop))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 u) (cdf_nonneg _ _))]
      exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 u) (cdf_le_one _ _)
  have hF'_meas : AEStronglyMeasurable (F' ρ) (volume.restrict (Iic x)) :=
    (by fun_prop : Measurable (F' ρ)).aestronglyMeasurable
  have h_bound : ∀ᵐ u ∂(volume.restrict (Iic x)), ∀ r ∈ s, ‖F' r u‖ ≤ bound u :=
    ae_of_all _ fun u r hr ↦ norm_bivariatePDF_deriv_bound hr0_nonneg hr0_lt (hball_le r hr)
  have h_diff : ∀ᵐ u ∂(volume.restrict (Iic x)), ∀ r ∈ s,
      HasDerivAt (fun w : ℝ ↦ F w u) (F' r u) r := by
    refine ae_of_all _ fun u r hr ↦ ?_
    have hr1 : |r| < 1 := hball_abs1 r hr
    have hr2 : 0 < 1 - r ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg r]
    have hsq_pos : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr hr2
    have hinner1 : HasDerivAt (fun w : ℝ ↦ y - w * u) (-u) r := by
      simpa using ((hasDerivAt_id r).mul_const u).const_sub y
    have hinner2 : HasDerivAt (fun w : ℝ ↦ √(1 - w ^ 2)) (-r / √(1 - r ^ 2)) r := by
      have h1w : HasDerivAt (fun w : ℝ ↦ 1 - w ^ 2) (-2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).const_sub (1 : ℝ)
      convert h1w.sqrt hr2.ne' using 1
      ring
    have hquot : HasDerivAt (fun w : ℝ ↦ (y - w * u) / √(1 - w ^ 2))
        ((r * y - u) / ((1 - r ^ 2) * √(1 - r ^ 2))) r := by
      convert hinner1.div hinner2 hsq_pos.ne' using 1
      field_simp [hr2.ne', hsq_pos.ne']
      rw [Real.sq_sqrt hr2.le]
      ring
    have hcdf : HasDerivAt (cdf (gaussianReal 0 1))
        (gaussianPDFReal 0 1 ((y - r * u) / √(1 - r ^ 2))) ((y - r * u) / √(1 - r ^ 2)) :=
      hasDerivAt_cdf_gaussianReal 0 one_ne_zero _
    have hder : HasDerivAt (fun w : ℝ ↦ gaussianPDFReal 0 1 u *
        cdf (gaussianReal 0 1) ((y - w * u) / √(1 - w ^ 2)))
        (gaussianPDFReal 0 1 u * (gaussianPDFReal 0 1 ((y - r * u) / √(1 - r ^ 2)) *
          ((r * y - u) / ((1 - r ^ 2) * √(1 - r ^ 2))))) r :=
      (hcdf.comp r hquot).const_mul (gaussianPDFReal 0 1 u)
    refine hder.congr_deriv ?_
    dsimp only [F']
    rw [bivariateStdGaussianPDF_eq_std_conditional_mul u y hr1]
    field_simp [hr2.ne', hsq_pos.ne']
    ring
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds ρ hε_pos) hF_meas hF_int hF'_meas h_bound
    hbound_int_all.integrableOn h_diff).2
  have hcdf_eq : (fun r : ℝ ↦ bivariateStdGaussianCDF x y r) =ᶠ[𝓝 ρ]
      fun r : ℝ ↦ ∫ u in Iic x, F r u := by
    filter_upwards [Metric.ball_mem_nhds ρ hε_pos] with r hr
    exact bivariateStdGaussianCDF_eq_integral_cdf x y (hball_abs1 r hr)
  have hderiv_cdf : HasDerivAt (fun r : ℝ ↦ bivariateStdGaussianCDF x y r)
      (∫ u in Iic x, F' ρ u) ρ := hderiv_int.congr_of_eventuallyEq hcdf_eq
  have hlim_bot : Tendsto (fun u : ℝ ↦ bivariateStdGaussianPDF u y ρ) atBot (𝓝 0) := by
    have hrew : (fun u : ℝ ↦ bivariateStdGaussianPDF u y ρ) = fun u : ℝ ↦
        gaussianPDFReal 0 1 u *
          (gaussianPDFReal 0 1 ((y - ρ * u) / √(1 - ρ ^ 2)) / √(1 - ρ ^ 2)) := by
      ext u
      exact bivariateStdGaussianPDF_eq_std_conditional_mul u y hρ
    rw [hrew]
    have h1 : Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
      have hfn : gaussianPDFReal 0 1 = fun u : ℝ ↦ (√(2 * π))⁻¹ * Real.exp (-(u ^ 2 / 2)) :=
        funext gaussianPDFReal_zero_one
      rw [hfn]
      have hsq : Tendsto (fun u : ℝ ↦ u ^ 2 / 2) atBot atTop :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop |>.congr
          (fun u ↦ by simp)).atTop_div_const two_pos
      simpa [neg_div] using (tendsto_exp_neg_atTop_nhds_zero.comp hsq).const_mul (√(2 * π))⁻¹
    have h2 : ∀ u : ℝ,
        ‖gaussianPDFReal 0 1 ((y - ρ * u) / √(1 - ρ ^ 2)) / √(1 - ρ ^ 2)‖ ≤
          (√(2 * π) * √(1 - ρ ^ 2))⁻¹ := by
      intro u
      have h2r : 0 < 1 - ρ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
      have hsqrt_pos : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr h2r
      rw [Real.norm_of_nonneg (div_nonneg (gaussianPDFReal_nonneg _ _ _) hsqrt_pos.le),
        gaussianPDFReal_zero_one, div_eq_mul_inv, mul_inv]
      gcongr
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) two_pos.le)))
    have hlim : Tendsto (fun u : ℝ ↦ gaussianPDFReal 0 1 u *
        (√(2 * π) * √(1 - ρ ^ 2))⁻¹) atBot (𝓝 0) := by
      simpa only [zero_mul] using h1.mul_const (√(2 * π) * √(1 - ρ ^ 2))⁻¹
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun u ↦ ?_) hlim)
    rw [norm_mul, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 u)]
    exact mul_le_mul_of_nonneg_left (h2 u) (gaussianPDFReal_nonneg 0 1 u)
  have hF'_int : IntegrableOn (F' ρ) (Iic x) :=
    hbound_int_all.integrableOn.mono' hF'_meas
      (ae_of_all _ fun u ↦ norm_bivariatePDF_deriv_bound hr0_nonneg hr0_lt hr0_gt.le)
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto'
    (fun u _ ↦ hasDerivAt_bivariateStdGaussianPDF_left u y hρ) hF'_int hlim_bot
  rw [sub_zero] at hftc
  rwa [hftc] at hderiv_cdf

/-- Identity relating `4 Φ₂(-√2 h₁, -√2 h₂; R)` to the `I_{t₁, t₂}(h₁, h₂)` integral in
`Supp_Mat.tex` Eq. (31). -/
theorem bivariateStdGaussianCDF_eq_erfc_add_integral (h1 h2 : ℝ) {R : ℝ} (hR : |R| < 1) :
    4 * bivariateStdGaussianCDF (-√2 * h1) (-√2 * h2) R =
      TauCeti.Real.erfc h1 * TauCeti.Real.erfc h2 +
        (2 / π) * ∫ s in (0 : ℝ)..R,
          Real.exp (-(h1 ^ 2 - 2 * s * h1 * h2 + h2 ^ 2) / (1 - s ^ 2)) / √(1 - s ^ 2) := by
  have hderiv : ∀ s ∈ Set.uIcc 0 R,
      HasDerivAt (fun r : ℝ ↦ 4 * bivariateStdGaussianCDF (-√2 * h1) (-√2 * h2) r)
        (4 * bivariateStdGaussianPDF (-√2 * h1) (-√2 * h2) s) s := by
    intro s hs
    have hs1 : |s| < 1 := by
      rcases abs_lt.mp hR with ⟨hR1, hR2⟩
      rw [abs_lt]
      rcases Set.mem_uIcc.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> constructor <;> linarith
    exact (hasDerivAt_bivariateStdGaussianCDF_corr (-√2 * h1) (-√2 * h2) hs1).const_mul 4
  have hcont : ContinuousOn (fun s : ℝ ↦ 4 * bivariateStdGaussianPDF (-√2 * h1) (-√2 * h2) s)
      (Set.uIcc 0 R) := by
    have hsub : Set.uIcc 0 R ⊆ Ioo (-1) 1 := by
      intro s hs
      rcases abs_lt.mp hR with ⟨hR1, hR2⟩
      rcases Set.mem_uIcc.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> constructor <;> linarith
    refine ContinuousOn.mono ?_ hsub
    intro s hs
    have hs2_pos : 0 < 1 - s ^ 2 := by
      rw [← sq_abs]
      have hss := abs_lt.mpr hs
      nlinarith [abs_nonneg s]
    have hcongr : (fun r : ℝ ↦ 4 * bivariateStdGaussianPDF (-√2 * h1) (-√2 * h2) r) =ᶠ[𝓝 s]
        fun r : ℝ ↦ 4 * ((2 * π * √(1 - r ^ 2))⁻¹ *
          Real.exp (-((-√2 * h1) ^ 2 - 2 * r * (-√2 * h1) * (-√2 * h2) + (-√2 * h2) ^ 2) /
            (2 * (1 - r ^ 2)))) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hs] with r hr
      rw [bivariateStdGaussianPDF_of_abs_lt_one (abs_lt.mpr hr)]
    refine (ContinuousAt.congr ?_ hcongr.symm).continuousWithinAt
    fun_prop (disch := positivity)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have h0 : 4 * bivariateStdGaussianCDF (-√2 * h1) (-√2 * h2) 0 =
      TauCeti.Real.erfc h1 * TauCeti.Real.erfc h2 := by
    rw [bivariateStdGaussianCDF_zero, cdf_gaussianReal_zero_one, cdf_gaussianReal_zero_one]
    have hsq2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have harg1 : -√2 * h1 / √2 = -h1 := by field_simp [hsq2]
    have harg2 : -√2 * h2 / √2 = -h2 := by field_simp [hsq2]
    rw [harg1, harg2, TauCeti.Real.erf_neg, TauCeti.Real.erf_neg]
    simp_rw [← sub_eq_add_neg, ← TauCeti.Real.erfc_def]
    ring
  have hint_eq : ∫ s in (0 : ℝ)..R, 4 * bivariateStdGaussianPDF (-√2 * h1) (-√2 * h2) s =
      (2 / π) * ∫ s in (0 : ℝ)..R,
        Real.exp (-(h1 ^ 2 - 2 * s * h1 * h2 + h2 ^ 2) / (1 - s ^ 2)) / √(1 - s ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs1 : |s| < 1 := by
      rcases abs_lt.mp hR with ⟨hR1, hR2⟩
      rw [abs_lt]
      rcases Set.mem_uIcc.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> constructor <;> linarith
    have hs2_pos : 0 < 1 - s ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
    have hsq2 : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt two_pos.le
    rw [bivariateStdGaussianPDF_of_abs_lt_one hs1]
    have hexp : -((-√2 * h1) ^ 2 - 2 * s * (-√2 * h1) * (-√2 * h2) + (-√2 * h2) ^ 2) /
        (2 * (1 - s ^ 2)) = -(h1 ^ 2 - 2 * s * h1 * h2 + h2 ^ 2) / (1 - s ^ 2) := by
      have hid : (-√2 * h1) ^ 2 - 2 * s * (-√2 * h1) * (-√2 * h2) + (-√2 * h2) ^ 2 =
          2 * (h1 ^ 2 - 2 * s * h1 * h2 + h2 ^ 2) := by
        calc
          (-√2 * h1) ^ 2 - 2 * s * (-√2 * h1) * (-√2 * h2) + (-√2 * h2) ^ 2
              = (√2) ^ 2 * h1 ^ 2 - 2 * s * ((√2) ^ 2 * (h1 * h2)) + (√2) ^ 2 * h2 ^ 2 := by ring
          _ = 2 * (h1 ^ 2 - 2 * s * h1 * h2 + h2 ^ 2) := by rw [hsq2]; ring
      rw [hid]
      field_simp [hs2_pos.ne']
    rw [hexp]
    field_simp [pi_pos.ne', (Real.sqrt_pos.mpr hs2_pos).ne']
    ring
  linarith

/-- Integral representation matching `f_{t_1, t_2}(h_1, h_2)` in `Supp_Mat.tex` Eq. (32). -/
theorem bivariateStdGaussianCDF_eq_integral_erf (h1 h2 : ℝ) {R : ℝ} (hR : |R| < 1) :
    4 * bivariateStdGaussianCDF (-√2 * h1) (-√2 * h2) R =
      ∫ x1 in Iic (0 : ℝ), 2 * Real.exp (-(x1 - h1) ^ 2) / √π *
        (1 - TauCeti.Real.erf ((R * x1 + (h2 - h1 * R)) / √(1 - R ^ 2))) := by
  have hsq2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  have h1mR2 : 0 < 1 - R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg R]
  have hsqrtR : 0 < √(1 - R ^ 2) := Real.sqrt_pos.mpr h1mR2
  rw [bivariateStdGaussianCDF_eq_integral_cdf (-√2 * h1) (-√2 * h2) hR]
  let g : ℝ → ℝ := fun u ↦ gaussianPDFReal 0 1 u *
    cdf (gaussianReal 0 1) ((-√2 * h2 - R * u) / √(1 - R ^ 2))
  have hsub := integral_Iic_comp_mul_sub (c := (0 : ℝ)) (s := (√2)⁻¹) (m := h1)
    (inv_pos.mpr hsq2) g
  have hleft : (0 - h1) / (√2)⁻¹ = -√2 * h1 := by
    field_simp [hsq2.ne']
    ring
  have hright : ∀ x1 : ℝ, (x1 - h1) / (√2)⁻¹ = √2 * (x1 - h1) := fun x1 ↦ by
    field_simp [hsq2.ne']
  rw [hleft] at hsub
  simp_rw [hright, inv_inv] at hsub
  rw [← hsub, ← integral_const_mul 4]
  refine setIntegral_congr_fun measurableSet_Iic fun x1 _ ↦ ?_
  dsimp only [g]
  rw [gaussianPDFReal_zero_one, cdf_gaussianReal_zero_one]
  have hexp : -((√2 * (x1 - h1)) ^ 2 / 2) = -(x1 - h1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt two_pos.le]
    ring
  have herf_arg : (-√2 * h2 - R * (√2 * (x1 - h1))) / √(1 - R ^ 2) / √2 =
      -((R * x1 + (h2 - h1 * R)) / √(1 - R ^ 2)) := by
    field_simp [hsq2.ne', hsqrtR.ne']
    ring
  have h2pi : √(2 * π) = √2 * √π := Real.sqrt_mul two_pos.le π
  rw [hexp, herf_arg, TauCeti.Real.erf_neg, h2pi]
  field_simp [hsq2.ne', (Real.sqrt_pos.mpr pi_pos).ne']
  ring

end PriceAndRepresentations

section GaussianMixtures

private lemma measure_pi_fin_three_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measure.pi (fun _ : Fin 3 ↦ μ) =
      (μ.prod (μ.prod μ)).map (fun p : ℝ × (ℝ × ℝ) ↦ ![p.1, p.2.1, p.2.2]) := by
  have hmeas : Measurable (fun p : ℝ × (ℝ × ℝ) ↦ ![p.1, p.2.1, p.2.2]) :=
    Measurable.of_eval fun i ↦ by fin_cases i <;> fun_prop
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : ℝ × (ℝ × ℝ) ↦ ![p.1, p.2.1, p.2.2]) ⁻¹' Set.pi Set.univ s =
      s 0 ×ˢ (s 1 ×ˢ s 2) := by
    ext ⟨a, b, c⟩
    simp [Fin.forall_fin_succ]
  rw [hpre, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_three]
  ring

/-- Exact Gaussian mixture formula for `bivariateStdGaussianCDF`: averaging over a standard
normal drift perturbation `z` maps `(s₁, s₂, R)` to `(t₁, t₂, R')` with
`t_i = √(s_i^2 + a_i^2)` and `R' = (R s₁ s₂ + a₁ a₂) / (t₁ t₂)`. -/
theorem integral_gaussianReal_bivariateStdGaussianCDF
    {s1 s2 R : ℝ} (hs1 : 0 < s1) (hs2 : 0 < s2) (hR : |R| ≤ 1) (a1 a2 x1 x2 : ℝ) :
    ∫ z : ℝ, gaussianPDFReal 0 1 z *
        bivariateStdGaussianCDF ((x1 - a1 * z) / s1) ((x2 - a2 * z) / s2) R =
      bivariateStdGaussianCDF (x1 / √(s1 ^ 2 + a1 ^ 2)) (x2 / √(s2 ^ 2 + a2 ^ 2))
        ((R * s1 * s2 + a1 * a2) / (√(s1 ^ 2 + a1 ^ 2) * √(s2 ^ 2 + a2 ^ 2))) := by
  let g01 : Measure ℝ := gaussianReal 0 1
  let P₃ : Measure (ℝ × (ℝ × ℝ)) := g01.prod (g01.prod g01)
  have h1mR2 : 0 ≤ 1 - R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg R]
  let L : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of ![![a1, s1, 0], ![a2, R * s2, √(1 - R ^ 2) * s2]]
  let S : Matrix (Fin 2) (Fin 2) ℝ := L * (1 : Matrix (Fin 3) (Fin 3) ℝ) * L.transpose
  have hS_psd : S.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosSemidef.one.mul_mul_conjTranspose_same L
  have hS00 : S 0 0 = s1 ^ 2 + a1 ^ 2 := by
    dsimp only [S]
    rw [Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_three]
    simp [L]
    ring
  have hS11 : S 1 1 = s2 ^ 2 + a2 ^ 2 := by
    have hmid : S 1 1 = a2 * a2 + R * s2 * (R * s2) +
        √(1 - R ^ 2) * s2 * (√(1 - R ^ 2) * s2) := by
      dsimp only [S]
      rw [Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_three]
      simp [L]
    rw [hmid, show √(1 - R ^ 2) * s2 * (√(1 - R ^ 2) * s2) =
      s2 ^ 2 * (√(1 - R ^ 2) * √(1 - R ^ 2)) by ring, Real.mul_self_sqrt h1mR2]
    ring
  have hS01 : S 0 1 = R * s1 * s2 + a1 * a2 := by
    dsimp only [S]
    rw [Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_three]
    simp [L]
    ring
  have hS00_pos : 0 < S 0 0 := by rw [hS00]; positivity
  have hS11_pos : 0 < S 1 1 := by rw [hS11]; positivity
  let toEuc : ℝ × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ WithLp.toLp 2 ![p.1, p.2.1, p.2.2]
  have htoEuc_meas : Measurable toEuc :=
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ by fin_cases i <;> fun_prop)
  have hmap_one : P₃.map toEuc = multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [multivariateGaussian_one_eq_map_pi]
    simp only [PiLp.zero_apply]
    rw [measure_pi_fin_three_eq g01, Measure.map_map (WithLp.measurable_toLp 2 _)
      (Measurable.of_eval fun i ↦ by fin_cases i <;> fun_prop)]
    rfl
  let W : ℝ × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) := fun p ↦ L.toEuclideanLin (toEuc p)
  have hW_law : HasLaw W (multivariateGaussian 0 S) P₃ := by
    refine ⟨(Continuous.measurable (by fun_prop)).comp htoEuc_meas |>.aemeasurable, ?_⟩
    have hmap_aff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3))
      Matrix.PosSemidef.one L 0
    simp only [map_zero, add_zero] at hmap_aff
    have hW_eq : W = (fun x ↦ L.toEuclideanLin x + 0) ∘ toEuc := by ext p; simp [W]
    rw [hW_eq, ← Measure.map_map (Continuous.measurable (by fun_prop)) htoEuc_meas, hmap_one]
    simpa [S] using hmap_aff
  have hmeas_prob := measureReal_le_and_le_of_hasLaw_multivariateGaussian hW_law hS_psd 0 1
    hS00_pos hS11_pos x1 x2
  simp only [PiLp.zero_apply, sub_zero, hS00, hS11, hS01] at hmeas_prob
  rw [← hmeas_prob]
  let A : Set (ℝ × (ℝ × ℝ)) := {p | W p 0 ≤ x1 ∧ W p 1 ≤ x2}
  have hA_meas : MeasurableSet A := by
    have hW_meas : Measurable W := (Continuous.measurable (by fun_prop)).comp htoEuc_meas
    have hof_cont : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp) :=
      PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)
    have hof_meas : Measurable (fun p : ℝ × (ℝ × ℝ) ↦ (W p).ofLp) :=
      hof_cont.measurable.comp hW_meas
    exact (measurableSet_le (hof_meas.eval (a := 0)) measurable_const).inter
      (measurableSet_le (hof_meas.eval (a := 1)) measurable_const)
  have hA_int : Integrable (A.indicator (1 : ℝ × (ℝ × ℝ) → ℝ)) P₃ :=
    Integrable.of_bound (measurable_const.indicator hA_meas).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by by_cases hp : p ∈ A <;> simp [hp])
  change _ = P₃.real A
  rw [← MeasureTheory.integral_indicator_one hA_meas]
  dsimp only [P₃]
  rw [integral_prod _ hA_int, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  congr 1
  have hW0 : ∀ q : ℝ × ℝ, W (z, q) 0 = a1 * z + s1 * q.1 := fun q ↦ by
    simp [W, toEuc, L, Matrix.toLpLin_apply]; ring
  have hW1 : ∀ q : ℝ × ℝ, W (z, q) 1 = a2 * z + s2 * (R * q.1 + √(1 - R ^ 2) * q.2) :=
    fun q ↦ by
      simp [W, toEuc, L, Matrix.toLpLin_apply]; ring
  let B : Set (ℝ × ℝ) := Iic ((x1 - a1 * z) / s1) ×ˢ Iic ((x2 - a2 * z) / s2)
  have hB_meas : MeasurableSet B := measurableSet_Iic.prod measurableSet_Iic
  have hsec : ∀ q : ℝ × ℝ, A.indicator (1 : ℝ × (ℝ × ℝ) → ℝ) (z, q) =
      B.indicator (1 : ℝ × ℝ → ℝ) (q.1, R * q.1 + √(1 - R ^ 2) * q.2) := by
    intro q
    have hiff : (z, q) ∈ A ↔ (q.1, R * q.1 + √(1 - R ^ 2) * q.2) ∈ B := by
      simp only [A, B, Set.mem_ofPred_eq, mem_prod, mem_Iic, hW0, hW1, le_div_iff₀' hs1,
        le_div_iff₀' hs2]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hq : (z, q) ∈ A
    · simp [hq, hiff.mp hq]
    · simp [hq, show ¬ ((q.1, R * q.1 + √(1 - R ^ 2) * q.2) ∈ B) from fun h ↦ hq (hiff.mpr h)]
  simp_rw [hsec]
  have hint_map : ∫ y : ℝ × ℝ, B.indicator (1 : ℝ × ℝ → ℝ)
      (y.1, R * y.1 + √(1 - R ^ 2) * y.2) ∂(g01.prod g01) =
      ∫ q : ℝ × ℝ, B.indicator (1 : ℝ × ℝ → ℝ) q ∂((g01.prod g01).map
        (fun q : ℝ × ℝ ↦ (q.1, R * q.1 + √(1 - R ^ 2) * q.2))) :=
    (integral_map (by fun_prop)
      ((measurable_const : Measurable (fun _ : ℝ × ℝ ↦ (1 : ℝ))).indicator
        hB_meas).aestronglyMeasurable).symm
  rw [hint_map, ← bivariateStdGaussian_eq_map_prod_gaussianReal hR,
    MeasureTheory.integral_indicator_one hB_meas, ← bivariateStdGaussianCDF_def]

/-- Exact Gaussian mixture formula for the univariate standard Gaussian CDF:
`\int_{\mathbb{R}} \phi(z) \Phi((x - a z) / s)\,dz = \Phi(x / \sqrt{s^2 + a^2})` for `s > 0`. -/
theorem integral_gaussianReal_cdf {s : ℝ} (hs : 0 < s) (a x : ℝ) :
    ∫ z : ℝ, gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) ((x - a * z) / s) =
      cdf (gaussianReal 0 1) (x / √(s ^ 2 + a ^ 2)) := by
  have h2 := integral_gaussianReal_bivariateStdGaussianCDF hs hs (R := 1) (by norm_num) a a x x
  have hR' : (1 * s * s + a * a) / (√(s ^ 2 + a ^ 2) * √(s ^ 2 + a ^ 2)) = 1 := by
    have hpos : 0 < s ^ 2 + a ^ 2 := by positivity
    rw [Real.mul_self_sqrt hpos.le]
    field_simp [hpos.ne']
  simp_rw [bivariateStdGaussianCDF_one, min_self] at h2
  rwa [hR', bivariateStdGaussianCDF_one, min_self] at h2

end GaussianMixtures

end Papers.arxiv_2608_25916
