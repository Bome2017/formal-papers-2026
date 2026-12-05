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
public import Papers.arxiv_2608_25916.SingleTimeFactors
public import Papers.arxiv_2608_25916.TwoTimePropagators
public import Papers.arxiv_2608_25916.TwoTimeIntegrals

import PaperLib.Probability.Distributions.BivariateGaussian.Limits
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Annealed Two-Time Cumulant Generating Functions and Bounds for AOUPs

This module proves the single-time propagator orthant integrals, uniform factor bounds, shifted
Gaussian CDF integrability, and exact `(\mathrm{an}, \mathrm{an})` and `(\mathrm{an}, \mathrm{qu})`
two-time CGF formulas:

* `integral_Ioi_annealedPropagator_eq_cdf`, `integral_Iic_annealedPropagator_eq_cdf`,
  `integral_Ioi_quenchedPropagator_eq_cdf`, `integral_Iic_quenchedPropagator_eq_cdf` — single-time
  half-line propagator integrals in standard Gaussian CDF form.
* `twoTimeParticleFactor_bounds`, `twoTimeAnnealedFactor_bounds`, `abs_log_le_inv_mul_abs_sub_one`,
  `integrableOn_cdf_shift_Iic` — uniform exponential bounds and integrability estimates.
* `integral_Iic_twoTimeAnnealedPropagator_nested`,
  `integral_Ioi_twoTimeAnnealedPropagator_nested`, `twoTimeCgfAnAn_eq`,
  `twoTimeCgfAnQu_eq_twoTimeCgfAnAn`, `twoTimeCgfAnQu_eq` — explicit annealed two-time CGFs
  (`Main.tex` Eqs. (5), (12a)–(12b), line 186; `Supp_Mat.tex` Eqs. (24)–(29)).

## Source correspondence

* `Main.tex` (`arXiv:2608.25916v1`), Section "Main results" (`eq: result aa`, `eq: 2t_mu_AA`,
  `eq: two-time psi`, line 186).
* `Supp_Mat.tex` (`arXiv:2608.25916v1`), Section "Two-time current statistics" (Eqs. (24)–(29)).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_25916

section SingleTimeAndBounds

/-- Half-line integral of `annealedPropagator` on `(0, ∞)` in standard Gaussian CDF form. -/
theorem integral_Ioi_annealedPropagator_eq_cdf {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ)
    (ht : 0 < t) (y : ℝ) :
    ∫ x in Ioi (0 : ℝ), annealedPropagator D τ pe t y x =
      cdf (gaussianReal 0 1) (y / annealedStd D τ pe t) := by
  have hv_pos : 0 < annealedVar D τ pe t := annealedVar_pos hD hτ pe ht
  have hv_ne : Real.toNNReal (annealedVar D τ pe t) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hv_pos
  simp_rw [annealedPropagator_apply]
  rw [integral_Ioi_gaussianPDFReal_eq_cdf y hv_ne 0, Real.coe_toNNReal _ hv_pos.le,
    sub_zero, annealedStd_apply]

/-- Half-line integral of `annealedPropagator` on `(-∞, 0]` in standard Gaussian CDF form. -/
theorem integral_Iic_annealedPropagator_eq_cdf {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ)
    (ht : 0 < t) (y : ℝ) :
    ∫ x in Iic (0 : ℝ), annealedPropagator D τ pe t y x =
      cdf (gaussianReal 0 1) (-y / annealedStd D τ pe t) := by
  have hv_pos : 0 < annealedVar D τ pe t := annealedVar_pos hD hτ pe ht
  have hv_ne : Real.toNNReal (annealedVar D τ pe t) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hv_pos
  simp_rw [annealedPropagator_apply]
  rw [integral_Iic_gaussianPDFReal y hv_ne 0, ← cdf_gaussianReal_eq y hv_ne 0,
    cdf_gaussianReal_eq_cdf_zero_one y hv_ne 0, Real.coe_toNNReal _ hv_pos.le,
    zero_sub, annealedStd_apply]

/-- Half-line integral of `quenchedPropagator` on `(0, ∞)` in standard Gaussian CDF form. -/
theorem integral_Ioi_quenchedPropagator_eq_cdf {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ)
    (ht : 0 < t) (y u : ℝ) :
    ∫ x in Ioi (0 : ℝ), quenchedPropagator D τ pe t y u x =
      cdf (gaussianReal 0 1) (meanPos τ y u t / quenchedStd D τ pe t) := by
  have hv_pos : 0 < quenchedVar D τ pe t := quenchedVar_pos hD hτ pe ht
  have hv_ne : Real.toNNReal (quenchedVar D τ pe t) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hv_pos
  simp_rw [quenchedPropagator_apply]
  rw [integral_Ioi_gaussianPDFReal_eq_cdf (meanPos τ y u t) hv_ne 0,
    Real.coe_toNNReal _ hv_pos.le, sub_zero, quenchedStd_apply]

/-- Half-line integral of `quenchedPropagator` on `(-∞, 0]` in standard Gaussian CDF form. -/
theorem integral_Iic_quenchedPropagator_eq_cdf {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ)
    (ht : 0 < t) (y u : ℝ) :
    ∫ x in Iic (0 : ℝ), quenchedPropagator D τ pe t y u x =
      cdf (gaussianReal 0 1) (-meanPos τ y u t / quenchedStd D τ pe t) := by
  have hv_pos : 0 < quenchedVar D τ pe t := quenchedVar_pos hD hτ pe ht
  have hv_ne : Real.toNNReal (quenchedVar D τ pe t) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hv_pos
  simp_rw [quenchedPropagator_apply]
  rw [integral_Iic_gaussianPDFReal (meanPos τ y u t) hv_ne 0,
    ← cdf_gaussianReal_eq (meanPos τ y u t) hv_ne 0,
    cdf_gaussianReal_eq_cdf_zero_one (meanPos τ y u t) hv_ne 0,
    Real.coe_toNNReal _ hv_pos.le, zero_sub, quenchedStd_apply]

/-- Measure-preserving sign flip relates `IntegrableOn` on `Ioi 0` and `Iic 0`. -/
lemma integrableOn_Ioi_iff_Iic_neg {f : ℝ → ℝ} (hf : Measurable f) :
    IntegrableOn f (Ioi 0) ↔ IntegrableOn (fun w : ℝ ↦ f (-w)) (Iic 0) := by
  have hmp : MeasurePreserving Neg.neg (volume.restrict (Iic (0 : ℝ)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine ⟨measurable_neg, ?_⟩
    conv_rhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [Measure.restrict_map measurable_neg measurableSet_Ioi,
      show (Neg.neg ⁻¹' Ioi (0 : ℝ) : Set ℝ) = Iio 0 by ext x; simp,
      Measure.restrict_congr_set Iio_ae_eq_Iic]
  rw [IntegrableOn, ← hmp.map_eq,
    integrable_map_measure hf.aestronglyMeasurable measurable_neg.aemeasurable]
  rfl

/-- Joint measurability of `(a, b) ↦ bivariateStdGaussianCDF a b R`. -/
lemma measurable_bivariateStdGaussianCDF (R : ℝ) :
    Measurable (fun ab : ℝ × ℝ ↦ bivariateStdGaussianCDF ab.1 ab.2 R) := by
  let P : Measure (ℝ × ℝ) := bivariateStdNormal R
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | p.2.1 ≤ p.1.1 ∧ p.2.2 ≤ p.1.2}
  have hS : MeasurableSet S :=
    (measurableSet_le (measurable_fst.comp measurable_snd)
      (measurable_fst.comp measurable_fst)).inter
      (measurableSet_le (measurable_snd.comp measurable_snd)
        (measurable_snd.comp measurable_fst))
  have hind : Measurable (Function.uncurry fun ab q : ℝ × ℝ ↦
      S.indicator (1 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ) (ab, q)) :=
    measurable_const.indicator hS
  have hsm : StronglyMeasurable
      (fun ab : ℝ × ℝ ↦ ∫ q : ℝ × ℝ, S.indicator (1 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ) (ab, q) ∂P) :=
    hind.stronglyMeasurable.integral_prod_right
  have heq : (fun ab : ℝ × ℝ ↦ bivariateStdGaussianCDF ab.1 ab.2 R) =
      fun ab : ℝ × ℝ ↦ ∫ q : ℝ × ℝ, S.indicator (1 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ) (ab, q) ∂P := by
    ext ⟨a, b⟩
    have hsec : (fun q : ℝ × ℝ ↦ S.indicator (1 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ) ((a, b), q)) =
        (Iic a ×ˢ Iic b).indicator (1 : (ℝ × ℝ) → ℝ) := by
      ext q
      by_cases hq : q ∈ Iic a ×ˢ Iic b
      · have hmem : ((a, b), q) ∈ S := hq
        rw [indicator_of_mem hmem, indicator_of_mem hq]; rfl
      · have hmem : ¬ (((a, b), q) ∈ S) := hq
        rw [indicator_of_notMem hmem, indicator_of_notMem hq]
    rw [hsec, MeasureTheory.integral_indicator_one (measurableSet_Iic.prod measurableSet_Iic),
      bivariateStdGaussianCDF_def]
  rw [heq]
  exact hsm.measurable

/-- Pointwise bound `|log t| ≤ m⁻¹ * |t - 1|` for `0 < m ≤ 1` and `m ≤ t`. -/
theorem abs_log_le_inv_mul_abs_sub_one {m t : ℝ} (hm_pos : 0 < m) (hm_le : m ≤ 1)
    (ht : m ≤ t) : |Real.log t| ≤ m⁻¹ * |t - 1| := by
  have ht_pos : 0 < t := hm_pos.trans_le ht
  have hm_inv_ge : 1 ≤ m⁻¹ := one_le_inv₀ hm_pos |>.mpr hm_le
  by_cases ht1 : 1 ≤ t
  · rw [abs_of_nonneg (Real.log_nonneg ht1), abs_of_nonneg (sub_nonneg.mpr ht1)]
    calc Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
      _ ≤ m⁻¹ * (t - 1) := le_mul_of_one_le_left (sub_nonneg.mpr ht1) hm_inv_ge
  · have ht_lt : t < 1 := lt_of_not_ge ht1
    rw [abs_of_nonpos (Real.log_nonpos ht_pos.le ht_lt.le),
      abs_of_nonpos (sub_nonpos.mpr ht_lt.le)]
    calc -Real.log t = Real.log t⁻¹ := (Real.log_inv t).symm
      _ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
      _ = t⁻¹ * (1 - t) := by field_simp [ht_pos.ne']
      _ ≤ m⁻¹ * (1 - t) := by gcongr
      _ = m⁻¹ * -(t - 1) := by ring

/-- Marginal upper bound `\Phi_2(x_1, x_2; R) \le \Phi(x_1)`. -/
theorem bivariateStdGaussianCDF_le_fst {x1 x2 R : ℝ} (hR : |R| ≤ 1) :
    bivariateStdGaussianCDF x1 x2 R ≤ cdf (gaussianReal 0 1) x1 := by
  rw [bivariateStdGaussianCDF_def]
  have hfst_map : (bivariateStdNormal R).map Prod.fst = gaussianReal 0 1 := by
    rw [bivariateStdGaussian_eq_map_prod_gaussianReal hR,
      Measure.map_map measurable_fst (by fun_prop)]
    simp [Function.comp_def]
  have hpre : Prod.fst ⁻¹' Iic x1 = Iic x1 ×ˢ (univ : Set ℝ) := by ext p; simp
  have hm := congr_arg (fun m : Measure ℝ ↦ m.real (Iic x1)) hfst_map
  rw [measureReal_def, Measure.map_apply measurable_fst measurableSet_Iic, hpre,
    ← measureReal_def, ← ProbabilityTheory.cdf_eq_real] at hm
  rw [← hm]
  exact measureReal_mono (Set.prod_mono_right (Set.subset_univ _))

/-- Sharp exponential bounds for the bivariate current generating combination. -/
theorem twoTimeCombination_bounds {lam1 lam2 x1 x2 R : ℝ} (hR : |R| ≤ 1) :
    let p1 := cdf (gaussianReal 0 1) x1
    let p2 := cdf (gaussianReal 0 1) x2
    let p11 := bivariateStdGaussianCDF x1 x2 R
    let val := 1 + (Real.exp lam1 - 1) * p1 + (Real.exp lam2 - 1) * p2 +
      (Real.exp lam1 - 1) * (Real.exp lam2 - 1) * p11
    Real.exp (-|lam1| - |lam2|) ≤ val ∧ val ≤ Real.exp (|lam1| + |lam2|) := by
  dsimp only
  let P : Measure (ℝ × ℝ) := bivariateStdNormal R
  have : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (bivariateStdNormal R))
  let E1 : Set (ℝ × ℝ) := Iic x1 ×ˢ univ
  let E2 : Set (ℝ × ℝ) := univ ×ˢ Iic x2
  have hE2_m : MeasurableSet E2 := MeasurableSet.univ.prod measurableSet_Iic
  have hp1_eq : cdf (gaussianReal 0 1) x1 = P.real E1 := by
    have hfst_map : P.map Prod.fst = gaussianReal 0 1 := by
      rw [show P = bivariateStdNormal R from rfl,
        bivariateStdGaussian_eq_map_prod_gaussianReal hR,
        Measure.map_map measurable_fst (by fun_prop)]
      simp [Function.comp_def]
    have hm := congr_arg (fun m : Measure ℝ ↦ m.real (Iic x1)) hfst_map
    rw [measureReal_def, Measure.map_apply measurable_fst measurableSet_Iic] at hm
    have hpre : Prod.fst ⁻¹' Iic x1 = E1 := by ext p; simp [E1]
    rw [hpre] at hm
    simpa [measureReal_def, ProbabilityTheory.cdf_eq_real] using hm.symm
  have hp2_eq : cdf (gaussianReal 0 1) x2 = P.real E2 := by
    have hsnd_map : P.map Prod.snd = gaussianReal 0 1 := by
      rw [show P = bivariateStdNormal R from rfl, ← bivariateStdGaussian_map_swap R,
        Measure.map_map measurable_snd measurable_swap,
        bivariateStdGaussian_eq_map_prod_gaussianReal hR,
        Measure.map_map (measurable_snd.comp measurable_swap) (by fun_prop)]
      simp [Function.comp_def]
    have hm := congr_arg (fun m : Measure ℝ ↦ m.real (Iic x2)) hsnd_map
    rw [measureReal_def, Measure.map_apply measurable_snd measurableSet_Iic] at hm
    have hpre : Prod.snd ⁻¹' Iic x2 = E2 := by ext p; simp [E2]
    rw [hpre] at hm
    simpa [measureReal_def, ProbabilityTheory.cdf_eq_real] using hm.symm
  have hp11_eq : bivariateStdGaussianCDF x1 x2 R = P.real (E1 ∩ E2) := by
    rw [bivariateStdGaussianCDF_def]; congr 1; ext ⟨a, b⟩; simp [E1, E2]
  have hp11_le1 : P.real (E1 ∩ E2) ≤ P.real E1 := measureReal_mono Set.inter_subset_left
  have hp11_le2 : P.real (E1 ∩ E2) ≤ P.real E2 := measureReal_mono Set.inter_subset_right
  have hunion : P.real E1 + P.real E2 - P.real (E1 ∩ E2) ≤ 1 := by
    rw [← measureReal_union_add_inter (μ := P) hE2_m, add_sub_cancel_right]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [P])
  let p1 := P.real E1; let p2 := P.real E2; let p11 := P.real (E1 ∩ E2)
  let p10 := p1 - p11; let p01 := p2 - p11; let p00 := 1 - (p1 + p2 - p11)
  have hp11_nn : 0 ≤ p11 := measureReal_nonneg
  have hp10_nn : 0 ≤ p10 := sub_nonneg.mpr hp11_le1
  have hp01_nn : 0 ≤ p01 := sub_nonneg.mpr hp11_le2
  have hp00_nn : 0 ≤ p00 := sub_nonneg.mpr hunion
  have hsum1 : p00 + p10 + p01 + p11 = 1 := by dsimp [p00, p10, p01]; ring
  let a := Real.exp lam1; let b := Real.exp lam2
  have hval_eq : 1 + (a - 1) * cdf (gaussianReal 0 1) x1 + (b - 1) * cdf (gaussianReal 0 1) x2 +
      (a - 1) * (b - 1) * bivariateStdGaussianCDF x1 x2 R =
      p00 * 1 + p10 * a + p01 * b + p11 * (a * b) := by
    rw [hp1_eq, hp2_eq, hp11_eq]; dsimp [p00, p10, p01, p11, p1, p2]; ring
  rw [hval_eq]
  have hlo : Real.exp (-|lam1| - |lam2|) ≤ 1 ∧ Real.exp (-|lam1| - |lam2|) ≤ a ∧
      Real.exp (-|lam1| - |lam2|) ≤ b ∧ Real.exp (-|lam1| - |lam2|) ≤ a * b := by
    refine ⟨Real.exp_le_one_iff.mpr (by linarith [abs_nonneg lam1, abs_nonneg lam2]),
      Real.exp_le_exp.mpr (by linarith [neg_abs_le lam1, abs_nonneg lam2]),
      Real.exp_le_exp.mpr (by linarith [neg_abs_le lam2, abs_nonneg lam1]), ?_⟩
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [neg_abs_le lam1, neg_abs_le lam2])
  have hhi : 1 ≤ Real.exp (|lam1| + |lam2|) ∧ a ≤ Real.exp (|lam1| + |lam2|) ∧
      b ≤ Real.exp (|lam1| + |lam2|) ∧ a * b ≤ Real.exp (|lam1| + |lam2|) := by
    refine ⟨Real.one_le_exp (by positivity),
      Real.exp_le_exp.mpr (by linarith [le_abs_self lam1, abs_nonneg lam2]),
      Real.exp_le_exp.mpr (by linarith [le_abs_self lam2, abs_nonneg lam1]), ?_⟩
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [le_abs_self lam1, le_abs_self lam2])
  constructor
  · calc Real.exp (-|lam1| - |lam2|)
        = (p00 + p10 + p01 + p11) * Real.exp (-|lam1| - |lam2|) := by rw [hsum1, one_mul]
      _ = p00 * Real.exp (-|lam1| - |lam2|) + p10 * Real.exp (-|lam1| - |lam2|) +
            p01 * Real.exp (-|lam1| - |lam2|) + p11 * Real.exp (-|lam1| - |lam2|) := by ring
      _ ≤ p00 * 1 + p10 * a + p01 * b + p11 * (a * b) := by
            gcongr
            · exact hlo.1
            · exact hlo.2.1
            · exact hlo.2.2.1
            · exact hlo.2.2.2
  · calc p00 * 1 + p10 * a + p01 * b + p11 * (a * b)
        ≤ p00 * Real.exp (|lam1| + |lam2|) + p10 * Real.exp (|lam1| + |lam2|) +
            p01 * Real.exp (|lam1| + |lam2|) + p11 * Real.exp (|lam1| + |lam2|) := by
            gcongr
            · exact hhi.1
            · exact hhi.2.1
            · exact hhi.2.2.1
            · exact hhi.2.2.2
      _ = (p00 + p10 + p01 + p11) * Real.exp (|lam1| + |lam2|) := by ring
      _ = Real.exp (|lam1| + |lam2|) := by rw [hsum1, one_mul]

/-- Uniform exponential bounds on `twoTimeParticleFactor`. -/
theorem twoTimeParticleFactor_bounds {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ)
    (ht1 : 0 < t1) (ht12 : t1 < t2) (lam1 lam2 y u : ℝ) :
    Real.exp (-|lam1| - |lam2|) ≤ twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u ∧
      twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u ≤ Real.exp (|lam1| + |lam2|) := by
  have hR := (abs_quenchedCorrCoeff_lt_one hD hτ pe ht1 ht12).le
  by_cases hy : y ≤ 0
  · rw [twoTimeParticleFactor_of_nonpos hy, singleParticleFactor_of_nonpos hy,
      singleParticleFactor_of_nonpos hy, integral_Ioi_quenchedPropagator_eq_cdf hD hτ pe ht1 y u,
      integral_Ioi_quenchedPropagator_eq_cdf hD hτ pe (ht1.trans ht12) y u,
      integral_Ioi_twoTimeQuenchedPropagator hD hτ pe ht1 ht12 y u]
    have hb := twoTimeCombination_bounds (lam1 := lam1) (lam2 := lam2)
      (x1 := meanPos τ y u t1 / quenchedStd D τ pe t1)
      (x2 := meanPos τ y u t2 / quenchedStd D τ pe t2) hR
    dsimp only at hb
    refine ⟨hb.1.trans_eq (by ring), (le_of_eq (by ring)).trans hb.2⟩
  · have hy' : 0 < y := lt_of_not_ge hy
    rw [twoTimeParticleFactor_of_pos hy', singleParticleFactor_of_pos hy',
      singleParticleFactor_of_pos hy', integral_Iic_quenchedPropagator_eq_cdf hD hτ pe ht1 y u,
      integral_Iic_quenchedPropagator_eq_cdf hD hτ pe (ht1.trans ht12) y u,
      integral_Iic_twoTimeQuenchedPropagator hD hτ pe ht1 ht12 y u]
    have hb := twoTimeCombination_bounds (lam1 := -lam1) (lam2 := -lam2)
      (x1 := -meanPos τ y u t1 / quenchedStd D τ pe t1)
      (x2 := -meanPos τ y u t2 / quenchedStd D τ pe t2) hR
    dsimp only at hb
    rw [abs_neg, abs_neg] at hb
    refine ⟨hb.1.trans_eq (by ring), (le_of_eq (by ring)).trans hb.2⟩

/-- Uniform exponential bounds on `twoTimeAnnealedFactor`. -/
theorem twoTimeAnnealedFactor_bounds {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ)
    (ht1 : 0 < t1) (ht12 : t1 < t2) (lam1 lam2 y : ℝ) :
    Real.exp (-|lam1| - |lam2|) ≤ twoTimeAnnealedFactor D τ pe t1 t2 lam1 lam2 y ∧
      twoTimeAnnealedFactor D τ pe t1 t2 lam1 lam2 y ≤ Real.exp (|lam1| + |lam2|) := by
  have hR := (abs_annealedCorrCoeff_lt_one hD hτ pe ht1 ht12).le
  by_cases hy : y ≤ 0
  · rw [twoTimeAnnealedFactor_of_nonpos hy, annealedParticleFactor_of_nonpos hy,
      annealedParticleFactor_of_nonpos hy, integral_Ioi_annealedPropagator_eq_cdf hD hτ pe ht1 y,
      integral_Ioi_annealedPropagator_eq_cdf hD hτ pe (ht1.trans ht12) y,
      integral_Ioi_twoTimeAnnealedPropagator hD hτ pe ht1 ht12 y]
    have hb := twoTimeCombination_bounds (lam1 := lam1) (lam2 := lam2)
      (x1 := y / annealedStd D τ pe t1) (x2 := y / annealedStd D τ pe t2) hR
    dsimp only at hb
    refine ⟨hb.1.trans_eq (by ring), (le_of_eq (by ring)).trans hb.2⟩
  · have hy' : 0 < y := lt_of_not_ge hy
    rw [twoTimeAnnealedFactor_of_pos hy', annealedParticleFactor_of_pos hy',
      annealedParticleFactor_of_pos hy', integral_Iic_annealedPropagator_eq_cdf hD hτ pe ht1 y,
      integral_Iic_annealedPropagator_eq_cdf hD hτ pe (ht1.trans ht12) y,
      integral_Iic_twoTimeAnnealedPropagator hD hτ pe ht1 ht12 y]
    have hb := twoTimeCombination_bounds (lam1 := -lam1) (lam2 := -lam2)
      (x1 := -y / annealedStd D τ pe t1) (x2 := -y / annealedStd D τ pe t2) hR
    dsimp only at hb
    rw [abs_neg, abs_neg] at hb
    refine ⟨hb.1.trans_eq (by ring), (le_of_eq (by ring)).trans hb.2⟩

/-- Shifted Gaussian CDF integrability and explicit upper bound on `(-∞, 0]`. -/
theorem integrableOn_cdf_shift_Iic {s : ℝ} (hs : 0 < s) (c : ℝ) :
    IntegrableOn (fun y : ℝ ↦ cdf (gaussianReal 0 1) ((y + c) / s)) (Iic 0) ∧
      ∫ y in Iic (0 : ℝ), cdf (gaussianReal 0 1) ((y + c) / s) ≤ s / √(2 * π) + |c| := by
  have h0 := integral_Iic_cdf_gaussianReal_div hs
  let f : ℝ → ℝ := fun y ↦ cdf (gaussianReal 0 1) ((y + c) / s)
  have hf_meas : Measurable f := (monotone_cdf _).measurable.comp (by fun_prop)
  have hshift_eq : (Iic (-c)).indicator f =
      fun y : ℝ ↦ (Iic (0 : ℝ)).indicator
        (fun u : ℝ ↦ cdf (gaussianReal 0 1) (u / s)) (y + c) := by
    ext y
    by_cases hy : y ≤ -c
    · simp [f, hy, show y + c ≤ 0 by linarith]
    · simp [f, hy, show ¬ (y + c ≤ 0) by linarith]
  have hIc_int : IntegrableOn f (Iic (-c)) := by
    refine (integrable_indicator_iff measurableSet_Iic).mp ?_
    rw [hshift_eq]
    exact ((integrable_indicator_iff measurableSet_Iic).mpr h0.1).comp_add_right c
  have hIc_val : ∫ y in Iic (-c), f y = s / √(2 * π) := by
    rw [← integral_indicator measurableSet_Iic, hshift_eq,
      integral_add_right_eq_self (μ := volume) _ c, integral_indicator measurableSet_Iic, h0.2]
  by_cases hc : c ≤ 0
  · have hsub : Iic (0 : ℝ) ⊆ Iic (-c) := fun y hy ↦ le_trans hy (by linarith)
    refine ⟨hIc_int.mono_set hsub, ?_⟩
    calc ∫ y in Iic (0 : ℝ), f y ≤ ∫ y in Iic (-c), f y :=
          setIntegral_mono_set hIc_int (ae_of_all _ fun _ ↦ cdf_nonneg _ _) hsub.eventuallySubset
      _ = s / √(2 * π) := hIc_val
      _ ≤ s / √(2 * π) + |c| := le_add_of_nonneg_right (abs_nonneg c)
  · have hc_pos : 0 < c := lt_of_not_ge hc
    have hIoc_int : IntegrableOn f (Ioc (-c) 0) := by
      refine IntegrableOn.of_bound measure_Ioc_lt_top hf_meas.aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _
    have hunion : Iic (0 : ℝ) = Iic (-c) ∪ Ioc (-c) 0 := by
      ext y; simp only [mem_Iic, mem_union, mem_Ioc]
      constructor
      · intro hy
        by_cases hyc : y ≤ -c
        · exact Or.inl hyc
        · exact Or.inr ⟨lt_of_not_ge hyc, hy⟩
      · rintro (hy | ⟨_, hy⟩)
        · linarith
        · exact hy
    have hdisj : Disjoint (Iic (-c)) (Ioc (-c) 0) := by
      rw [Set.disjoint_left]; intro y hy1 hy2; linarith [mem_Iic.mp hy1, (mem_Ioc.mp hy2).1]
    have hint : IntegrableOn f (Iic 0) := by rw [hunion]; exact hIc_int.union hIoc_int
    refine ⟨hint, ?_⟩
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hIc_int hIoc_int, hIc_val]
    have hIoc_le : ∫ y in Ioc (-c) 0, f y ≤ c := by
      have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc (-c) 0) :=
        integrableOn_const measure_Ioc_lt_top.ne
      calc ∫ y in Ioc (-c) 0, f y
          ≤ ∫ _ in Ioc (-c) 0, (1 : ℝ) :=
            setIntegral_mono_on hIoc_int hconst measurableSet_Ioc fun y _ ↦ cdf_le_one _ _
        _ = c := by
            simp only [setIntegral_const, smul_eq_mul, mul_one,
              Real.volume_real_Ioc_of_le (by linarith : -c ≤ 0)]
            ring
    linarith [abs_of_pos hc_pos]

end SingleTimeAndBounds

section AnnealedTwoTimeCGF

/-- Nested integral of `twoTimeAnnealedPropagator` over `y ≤ 0` and `(x₁, x₂) > 0`
(`Supp_Mat.tex` Eqs. (24)–(29)). -/
theorem integral_Iic_twoTimeAnnealedPropagator_nested {D τ t1 t2 : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) (ht1 : 0 < t1) (ht12 : t1 < t2) :
    ∫ y in Iic (0 : ℝ), ∫ x1 in Ioi (0 : ℝ), ∫ x2 in Ioi (0 : ℝ),
        twoTimeAnnealedPropagator D τ pe t1 t2 y x1 x2 =
      (annealedStd D τ pe t1 + annealedStd D τ pe t2 - annealedStd D τ pe (t2 - t1)) /
        √(8 * π) := by
  have hs1 := annealedStd_pos hD hτ pe ht1
  have hs2 := annealedStd_pos hD hτ pe (ht1.trans ht12)
  have hR := abs_annealedCorrCoeff_lt_one hD hτ pe ht1 ht12
  simp_rw [integral_Ioi_twoTimeAnnealedPropagator hD hτ pe ht1 ht12]
  rw [(integral_Iic_bivariateStdGaussianCDF_div hs1 hs2 hR.le).2]
  have hrad : annealedStd D τ pe t1 ^ 2 -
      2 * annealedCorrCoeff D τ pe t1 t2 * annealedStd D τ pe t1 * annealedStd D τ pe t2 +
      annealedStd D τ pe t2 ^ 2 = annealedVar D τ pe (t2 - t1) := by
    have hne : annealedStd D τ pe t1 * annealedStd D τ pe t2 ≠ 0 := (mul_pos hs1 hs2).ne'
    have hmid : 2 * annealedCorrCoeff D τ pe t1 t2 * annealedStd D τ pe t1 * annealedStd D τ pe t2 =
        2 * annealedCov12 D τ pe t1 t2 := by
      rw [annealedCorrCoeff_apply]
      field_simp [hne]
    rw [hmid, annealedStd_apply, annealedStd_apply,
      Real.sq_sqrt (annealedVar_pos hD hτ pe ht1).le,
      Real.sq_sqrt (annealedVar_pos hD hτ pe (ht1.trans ht12)).le]
    have hcov := annealedVar_sub_two_mul_annealedCov12_add D τ pe t1 t2
    linarith
  have h8 : 2 * √(2 * π) = √(8 * π) := by
    symm
    rw [show (8 : ℝ) * π = 2 ^ 2 * (2 * π) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [hrad, ← annealedStd_apply, h8]

/-- Nested integral of `twoTimeAnnealedPropagator` over `y > 0` and `(x₁, x₂) ≤ 0`. -/
theorem integral_Ioi_twoTimeAnnealedPropagator_nested {D τ t1 t2 : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) (ht1 : 0 < t1) (ht12 : t1 < t2) :
    ∫ y in Ioi (0 : ℝ), ∫ x1 in Iic (0 : ℝ), ∫ x2 in Iic (0 : ℝ),
        twoTimeAnnealedPropagator D τ pe t1 t2 y x1 x2 =
      (annealedStd D τ pe t1 + annealedStd D τ pe t2 - annealedStd D τ pe (t2 - t1)) /
        √(8 * π) := by
  simp_rw [integral_Iic_twoTimeAnnealedPropagator hD hτ pe ht1 ht12]
  have hcomp : ∫ y in Ioi (0 : ℝ), bivariateStdGaussianCDF
        (-y / annealedStd D τ pe t1) (-y / annealedStd D τ pe t2)
        (annealedCorrCoeff D τ pe t1 t2) =
      ∫ y in Iic (0 : ℝ), bivariateStdGaussianCDF
        (y / annealedStd D τ pe t1) (y / annealedStd D τ pe t2)
        (annealedCorrCoeff D τ pe t1 t2) := by
    have hc := integral_comp_neg_Ioi (0 : ℝ) (fun y : ℝ ↦
      bivariateStdGaussianCDF (y / annealedStd D τ pe t1) (y / annealedStd D τ pe t2)
        (annealedCorrCoeff D τ pe t1 t2))
    simpa only [neg_zero, neg_div] using hc
  rw [hcomp, ← (by simp_rw [integral_Ioi_twoTimeAnnealedPropagator hD hτ pe ht1 ht12] :
    (∫ y in Iic (0 : ℝ), ∫ x1 in Ioi (0 : ℝ), ∫ x2 in Ioi (0 : ℝ),
      twoTimeAnnealedPropagator D τ pe t1 t2 y x1 x2) =
    ∫ y in Iic (0 : ℝ), bivariateStdGaussianCDF (y / annealedStd D τ pe t1)
      (y / annealedStd D τ pe t2) (annealedCorrCoeff D τ pe t1 t2))]
  exact integral_Iic_twoTimeAnnealedPropagator_nested hD hτ pe ht1 ht12

/-- Explicit formula for the two-time `(\mathrm{an}, \mathrm{an})` CGF
(`Main.tex` Eqs. (12a)–(12b)). -/
theorem twoTimeCgfAnAn_eq {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe ρa ρb : ℝ)
    (ht1 : 0 < t1) (ht12 : t1 < t2) (lam1 lam2 : ℝ) :
    twoTimeCgfAnAn D τ pe ρa ρb t1 t2 lam1 lam2 =
      cgfAnAn D τ pe ρa ρb t1 lam1 + cgfAnAn D τ pe ρa ρb t2 lam2 +
        (annealedStd D τ pe t1 + annealedStd D τ pe t2 - annealedStd D τ pe (t2 - t1)) /
          √(8 * π) *
          (ρa * (Real.exp lam1 - 1) * (Real.exp lam2 - 1) +
            ρb * (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1)) := by
  have hs1 := annealedStd_pos hD hτ pe ht1
  have hs2 := annealedStd_pos hD hτ pe (ht1.trans ht12)
  have hR := (abs_annealedCorrCoeff_lt_one hD hτ pe ht1 ht12).le
  have h1_Iic := (integral_Iic_cdf_gaussianReal_div hs1).1
  have h2_Iic := (integral_Iic_cdf_gaussianReal_div hs2).1
  have h12_Iic := (integral_Iic_bivariateStdGaussianCDF_div hs1 hs2 hR).1
  have h1_Ioi : IntegrableOn (fun y : ℝ ↦ cdf (gaussianReal 0 1) (-y / annealedStd D τ pe t1))
      (Ioi 0) := by
    refine (integrableOn_Ioi_iff_Iic_neg
      (f := fun y : ℝ ↦ cdf (gaussianReal 0 1) (-y / annealedStd D τ pe t1)) ?_).mpr ?_
    · exact (monotone_cdf _).measurable.comp (measurable_id.neg.div_const _)
    · simpa only [neg_neg] using h1_Iic
  have h2_Ioi : IntegrableOn (fun y : ℝ ↦ cdf (gaussianReal 0 1) (-y / annealedStd D τ pe t2))
      (Ioi 0) := by
    refine (integrableOn_Ioi_iff_Iic_neg
      (f := fun y : ℝ ↦ cdf (gaussianReal 0 1) (-y / annealedStd D τ pe t2)) ?_).mpr ?_
    · exact (monotone_cdf _).measurable.comp (measurable_id.neg.div_const _)
    · simpa only [neg_neg] using h2_Iic
  have h12_Ioi : IntegrableOn (fun y : ℝ ↦ bivariateStdGaussianCDF (-y / annealedStd D τ pe t1)
      (-y / annealedStd D τ pe t2) (annealedCorrCoeff D τ pe t1 t2)) (Ioi 0) := by
    refine (integrableOn_Ioi_iff_Iic_neg (f := fun y : ℝ ↦
      bivariateStdGaussianCDF (-y / annealedStd D τ pe t1) (-y / annealedStd D τ pe t2)
        (annealedCorrCoeff D τ pe t1 t2)) ?_).mpr ?_
    · exact (measurable_bivariateStdGaussianCDF _).comp
        ((measurable_id.neg.div_const _).prodMk (measurable_id.neg.div_const _))
    · simpa only [neg_neg] using h12_Iic
  have hint_t1_Iic : IntegrableOn (fun y : ℝ ↦ domainWallDensity ρa ρb y *
      (annealedParticleFactor D τ pe t1 lam1 y - 1)) (Iic 0) :=
    IntegrableOn.congr_fun (h1_Iic.const_mul (ρa * (Real.exp lam1 - 1))) (fun y hy ↦ by
      rw [domainWallDensity_of_nonpos hy, annealedParticleFactor_of_nonpos hy,
        integral_Ioi_annealedPropagator_eq_cdf hD hτ pe ht1 y]; ring) measurableSet_Iic
  have hint_t2_Iic : IntegrableOn (fun y : ℝ ↦ domainWallDensity ρa ρb y *
      (annealedParticleFactor D τ pe t2 lam2 y - 1)) (Iic 0) :=
    IntegrableOn.congr_fun (h2_Iic.const_mul (ρa * (Real.exp lam2 - 1))) (fun y hy ↦ by
      rw [domainWallDensity_of_nonpos hy, annealedParticleFactor_of_nonpos hy,
        integral_Ioi_annealedPropagator_eq_cdf hD hτ pe (ht1.trans ht12) y]; ring) measurableSet_Iic
  have hint_t1_Ioi : IntegrableOn (fun y : ℝ ↦ domainWallDensity ρa ρb y *
      (annealedParticleFactor D τ pe t1 lam1 y - 1)) (Ioi 0) :=
    IntegrableOn.congr_fun (h1_Ioi.const_mul (ρb * (Real.exp (-lam1) - 1))) (fun y hy ↦ by
      rw [domainWallDensity_of_pos hy, annealedParticleFactor_of_pos hy,
        integral_Iic_annealedPropagator_eq_cdf hD hτ pe ht1 y]; ring) measurableSet_Ioi
  have hint_t2_Ioi : IntegrableOn (fun y : ℝ ↦ domainWallDensity ρa ρb y *
      (annealedParticleFactor D τ pe t2 lam2 y - 1)) (Ioi 0) :=
    IntegrableOn.congr_fun (h2_Ioi.const_mul (ρb * (Real.exp (-lam2) - 1))) (fun y hy ↦ by
      rw [domainWallDensity_of_pos hy, annealedParticleFactor_of_pos hy,
        integral_Iic_annealedPropagator_eq_cdf hD hτ pe (ht1.trans ht12) y]; ring) measurableSet_Ioi
  have hint_12_Iic : IntegrableOn (fun y : ℝ ↦ ρa * ((Real.exp lam1 - 1) * (Real.exp lam2 - 1) *
      ∫ x1 in Ioi (0 : ℝ), ∫ x2 in Ioi (0 : ℝ),
        twoTimeAnnealedPropagator D τ pe t1 t2 y x1 x2)) (Iic 0) :=
    IntegrableOn.congr_fun
      (h12_Iic.const_mul (ρa * ((Real.exp lam1 - 1) * (Real.exp lam2 - 1)))) (fun y _ ↦ by
        rw [integral_Ioi_twoTimeAnnealedPropagator hD hτ pe ht1 ht12 y]; ring) measurableSet_Iic
  have hint_12_Ioi : IntegrableOn (fun y : ℝ ↦ ρb * ((Real.exp (-lam1) - 1) *
      (Real.exp (-lam2) - 1) * ∫ x1 in Iic (0 : ℝ), ∫ x2 in Iic (0 : ℝ),
        twoTimeAnnealedPropagator D τ pe t1 t2 y x1 x2)) (Ioi 0) :=
    IntegrableOn.congr_fun
      (h12_Ioi.const_mul (ρb * ((Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1))))
      (fun y _ ↦ by rw [integral_Iic_twoTimeAnnealedPropagator hD hτ pe ht1 ht12 y]; ring)
      measurableSet_Ioi
  have hdec_Iic : ∀ y ∈ Iic (0 : ℝ), domainWallDensity ρa ρb y *
      (twoTimeAnnealedFactor D τ pe t1 t2 lam1 lam2 y - 1) =
      domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t1 lam1 y - 1) +
      domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t2 lam2 y - 1) +
      ρa * ((Real.exp lam1 - 1) * (Real.exp lam2 - 1) *
        ∫ x1 in Ioi (0 : ℝ), ∫ x2 in Ioi (0 : ℝ),
          twoTimeAnnealedPropagator D τ pe t1 t2 y x1 x2) := by
    intro y hy; rw [twoTimeAnnealedFactor_of_nonpos hy, domainWallDensity_of_nonpos hy]; ring
  have hdec_Ioi : ∀ y ∈ Ioi (0 : ℝ), domainWallDensity ρa ρb y *
      (twoTimeAnnealedFactor D τ pe t1 t2 lam1 lam2 y - 1) =
      domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t1 lam1 y - 1) +
      domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t2 lam2 y - 1) +
      ρb * ((Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) *
        ∫ x1 in Iic (0 : ℝ), ∫ x2 in Iic (0 : ℝ),
          twoTimeAnnealedPropagator D τ pe t1 t2 y x1 x2) := by
    intro y hy; rw [twoTimeAnnealedFactor_of_pos hy, domainWallDensity_of_pos hy]; ring
  have hint_sum_Iic : IntegrableOn (fun y : ℝ ↦
      domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t1 lam1 y - 1) +
      domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t2 lam2 y - 1)) (Iic 0) :=
    hint_t1_Iic.add hint_t2_Iic
  have hint_sum_Ioi : IntegrableOn (fun y : ℝ ↦
      domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t1 lam1 y - 1) +
      domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t2 lam2 y - 1)) (Ioi 0) :=
    hint_t1_Ioi.add hint_t2_Ioi
  have hint_full_Iic : IntegrableOn (fun y : ℝ ↦ domainWallDensity ρa ρb y *
      (twoTimeAnnealedFactor D τ pe t1 t2 lam1 lam2 y - 1)) (Iic 0) :=
    IntegrableOn.congr_fun (hint_sum_Iic.add hint_12_Iic)
      (fun y hy ↦ (hdec_Iic y hy).symm) measurableSet_Iic
  have hint_full_Ioi : IntegrableOn (fun y : ℝ ↦ domainWallDensity ρa ρb y *
      (twoTimeAnnealedFactor D τ pe t1 t2 lam1 lam2 y - 1)) (Ioi 0) :=
    IntegrableOn.congr_fun (hint_sum_Ioi.add hint_12_Ioi)
      (fun y hy ↦ (hdec_Ioi y hy).symm) measurableSet_Ioi
  have hsplit_Iic : ∫ y in Iic (0 : ℝ),
      (domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t1 lam1 y - 1) +
        domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t2 lam2 y - 1) +
        ρa * ((Real.exp lam1 - 1) * (Real.exp lam2 - 1) *
          ∫ x1 in Ioi (0 : ℝ), ∫ x2 in Ioi (0 : ℝ),
            twoTimeAnnealedPropagator D τ pe t1 t2 y x1 x2)) =
      (∫ y in Iic (0 : ℝ),
        domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t1 lam1 y - 1)) +
      (∫ y in Iic (0 : ℝ),
        domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t2 lam2 y - 1)) +
      ∫ y in Iic (0 : ℝ), ρa * ((Real.exp lam1 - 1) * (Real.exp lam2 - 1) *
        ∫ x1 in Ioi (0 : ℝ), ∫ x2 in Ioi (0 : ℝ),
          twoTimeAnnealedPropagator D τ pe t1 t2 y x1 x2) := by
    have ha1 := integral_add hint_sum_Iic hint_12_Iic
    have ha2 := integral_add hint_t1_Iic hint_t2_Iic
    rw [ha1, ha2]
  have hsplit_Ioi : ∫ y in Ioi (0 : ℝ),
      (domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t1 lam1 y - 1) +
        domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t2 lam2 y - 1) +
        ρb * ((Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) *
          ∫ x1 in Iic (0 : ℝ), ∫ x2 in Iic (0 : ℝ),
            twoTimeAnnealedPropagator D τ pe t1 t2 y x1 x2)) =
      (∫ y in Ioi (0 : ℝ),
        domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t1 lam1 y - 1)) +
      (∫ y in Ioi (0 : ℝ),
        domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t2 lam2 y - 1)) +
      ∫ y in Ioi (0 : ℝ), ρb * ((Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) *
        ∫ x1 in Iic (0 : ℝ), ∫ x2 in Iic (0 : ℝ),
          twoTimeAnnealedPropagator D τ pe t1 t2 y x1 x2) := by
    have ha1 := integral_add hint_sum_Ioi hint_12_Ioi
    have ha2 := integral_add hint_t1_Ioi hint_t2_Ioi
    rw [ha1, ha2]
  rw [twoTimeCgfAnAn_apply, ← intervalIntegral.integral_Iic_add_Ioi hint_full_Iic hint_full_Ioi,
    setIntegral_congr_fun measurableSet_Iic hdec_Iic,
    setIntegral_congr_fun measurableSet_Ioi hdec_Ioi,
    hsplit_Iic, hsplit_Ioi, cgfAnAn_apply, cgfAnAn_apply,
    ← intervalIntegral.integral_Iic_add_Ioi hint_t1_Iic hint_t1_Ioi,
    ← intervalIntegral.integral_Iic_add_Ioi hint_t2_Iic hint_t2_Ioi,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_Iic_twoTimeAnnealedPropagator_nested hD hτ pe ht1 ht12,
    integral_Ioi_twoTimeAnnealedPropagator_nested hD hτ pe ht1 ht12]
  ring

private lemma integral_maxwellBoltzmannPDF_mul {D τ pe : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hpe : 0 < pe) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * g u =
      ∫ z : ℝ, gaussianPDFReal 0 1 z * g (√(D * pe ^ 2 / τ) * z) := by
  let s0 : ℝ := √(D * pe ^ 2 / τ)
  have hv_ne : Real.toNNReal (D * pe ^ 2 / τ) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  have hmap : gaussianReal 0 (Real.toNNReal (D * pe ^ 2 / τ)) =
      (gaussianReal 0 1).map (fun z : ℝ ↦ s0 * z) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_mk]
    exact (Real.sq_sqrt (by positivity)).symm
  have hlhs : (∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * g u) =
      ∫ u : ℝ, g u ∂gaussianReal 0 (Real.toNNReal (D * pe ^ 2 / τ)) := by
    simp only [maxwellBoltzmannPDF_apply, integral_gaussianReal_eq_integral_smul hv_ne,
      smul_eq_mul]
  have hrhs : (∫ z : ℝ, gaussianPDFReal 0 1 z * g (s0 * z)) =
      ∫ z : ℝ, g (s0 * z) ∂gaussianReal 0 1 := by
    simp only [integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul]
  rw [hlhs, hmap, integral_map (by fun_prop) hg.aestronglyMeasurable, ← hrhs]

private lemma driftCoeff_eq_sqrt_vel_mul {D τ pe : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe)
    (t : ℝ) : √(D * pe ^ 2 / τ) * (τ * (1 - Real.exp (-t / τ))) = driftCoeff D τ pe t := by
  rw [driftCoeff_apply]
  have hs0_sq : √(D * pe ^ 2 / τ) * τ = pe * √(D * τ) := by
    rw [show D * pe ^ 2 / τ = pe ^ 2 * (D / τ) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hpe.le, Real.sqrt_div hD.le, mul_assoc]
    have hsqt : √τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
    rw [show √D / √τ * τ = √D * √τ by field_simp [hsqt]; rw [Real.sq_sqrt hτ.le],
      ← Real.sqrt_mul hD.le τ]
  linear_combination (1 - Real.exp (-t / τ)) * hs0_sq

/-- Joint measurability of `twoTimeParticleFactor` in `(u, y)`. -/
lemma measurable_twoTimeParticleFactor {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe lam1 lam2 : ℝ) (ht1 : 0 < t1) (ht12 : t1 < t2) :
    Measurable (fun uy : ℝ × ℝ ↦ twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 uy.2 uy.1) := by
  have heq : (fun uy : ℝ × ℝ ↦ twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 uy.2 uy.1) =
      fun uy : ℝ × ℝ ↦
        if uy.2 ≤ 0 then
          1 + (Real.exp lam1 - 1) *
              cdf (gaussianReal 0 1) (meanPos τ uy.2 uy.1 t1 / quenchedStd D τ pe t1) +
            (Real.exp lam2 - 1) *
              cdf (gaussianReal 0 1) (meanPos τ uy.2 uy.1 t2 / quenchedStd D τ pe t2) +
            (Real.exp lam1 - 1) * (Real.exp lam2 - 1) *
              bivariateStdGaussianCDF (meanPos τ uy.2 uy.1 t1 / quenchedStd D τ pe t1)
                (meanPos τ uy.2 uy.1 t2 / quenchedStd D τ pe t2)
                (quenchedCorrCoeff D τ pe t1 t2)
        else
          1 + (Real.exp (-lam1) - 1) *
              cdf (gaussianReal 0 1) (-meanPos τ uy.2 uy.1 t1 / quenchedStd D τ pe t1) +
            (Real.exp (-lam2) - 1) *
              cdf (gaussianReal 0 1) (-meanPos τ uy.2 uy.1 t2 / quenchedStd D τ pe t2) +
            (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) *
              bivariateStdGaussianCDF (-meanPos τ uy.2 uy.1 t1 / quenchedStd D τ pe t1)
                (-meanPos τ uy.2 uy.1 t2 / quenchedStd D τ pe t2)
                (quenchedCorrCoeff D τ pe t1 t2) := by
    ext ⟨u, y⟩
    by_cases hy : y ≤ 0
    · rw [twoTimeParticleFactor_of_nonpos hy, singleParticleFactor_of_nonpos hy,
        singleParticleFactor_of_nonpos hy, integral_Ioi_quenchedPropagator_eq_cdf hD hτ pe ht1 y u,
        integral_Ioi_quenchedPropagator_eq_cdf hD hτ pe (ht1.trans ht12) y u,
        integral_Ioi_twoTimeQuenchedPropagator hD hτ pe ht1 ht12 y u, ite_eq_left hy]; ring
    · have hy' : 0 < y := lt_of_not_ge hy
      rw [twoTimeParticleFactor_of_pos hy', singleParticleFactor_of_pos hy',
        singleParticleFactor_of_pos hy', integral_Iic_quenchedPropagator_eq_cdf hD hτ pe ht1 y u,
        integral_Iic_quenchedPropagator_eq_cdf hD hτ pe (ht1.trans ht12) y u,
        integral_Iic_twoTimeQuenchedPropagator hD hτ pe ht1 ht12 y u, ite_eq_right hy]; ring
  rw [heq]
  have hm_mean : ∀ t : ℝ, Measurable (fun uy : ℝ × ℝ ↦ meanPos τ uy.2 uy.1 t) := fun t ↦ by
    simp only [meanPos_apply]; fun_prop
  refine Measurable.ite (measurableSet_le measurable_snd measurable_const) ?_ ?_
  · exact (((measurable_const.add (measurable_const.mul ((monotone_cdf _).measurable.comp
        ((hm_mean t1).div_const _)))).add (measurable_const.mul ((monotone_cdf _).measurable.comp
        ((hm_mean t2).div_const _)))).add (measurable_const.mul
      ((measurable_bivariateStdGaussianCDF _).comp
        (((hm_mean t1).div_const _).prodMk ((hm_mean t2).div_const _)))))
  · exact (((measurable_const.add (measurable_const.mul ((monotone_cdf _).measurable.comp
        (((hm_mean t1).neg).div_const _)))).add (measurable_const.mul
      ((monotone_cdf _).measurable.comp (((hm_mean t2).neg).div_const _)))).add
      (measurable_const.mul ((measurable_bivariateStdGaussianCDF _).comp
        ((((hm_mean t1).neg).div_const _).prodMk (((hm_mean t2).neg).div_const _)))))

/-- Joint integrability of `maxwellBoltzmannPDF * domainWallDensity * (twoTimeParticleFactor - 1)`
on `ℝ × ℝ`. -/
theorem integrable_prod_twoTimeQuenched_sub_one {D τ pe ρa ρb t1 t2 : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (ht1 : 0 < t1) (ht12 : t1 < t2) (lam1 lam2 : ℝ) :
    Integrable (fun uy : ℝ × ℝ ↦ maxwellBoltzmannPDF D τ pe uy.1 *
      (domainWallDensity ρa ρb uy.2 *
        (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 uy.2 uy.1 - 1)))
      ((volume : Measure ℝ).prod volume) := by
  have hs1 := quenchedStd_pos hD hτ pe ht1
  have hs2 := quenchedStd_pos hD hτ pe (ht1.trans ht12)
  have hR := (abs_quenchedCorrCoeff_lt_one hD hτ pe ht1 ht12).le
  have ht2 := ht1.trans ht12
  let H : ℝ × ℝ → ℝ := fun uy ↦ maxwellBoltzmannPDF D τ pe uy.1 *
    (domainWallDensity ρa ρb uy.2 *
      (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 uy.2 uy.1 - 1))
  have hH_meas : Measurable H := by
    have hm_mb : Measurable (fun u : ℝ ↦ maxwellBoltzmannPDF D τ pe u) := by
      simp only [maxwellBoltzmannPDF_apply]; exact measurable_gaussianPDFReal 0 _
    have hm_dw : Measurable (fun y : ℝ ↦ domainWallDensity ρa ρb y) :=
      measurable_domainWallDensity ρa ρb
    exact (hm_mb.comp measurable_fst).mul ((hm_dw.comp measurable_snd).mul
      ((measurable_twoTimeParticleFactor hD hτ pe lam1 lam2 ht1 ht12).sub measurable_const))
  let M : ℝ := max |ρa| |ρb|
  let C1 : ℝ := |Real.exp lam1 - 1| + |Real.exp (-lam1) - 1|
  let C2 : ℝ := |Real.exp lam2 - 1| + |Real.exp (-lam2) - 1|
  let C12 : ℝ := |Real.exp lam1 - 1| * |Real.exp lam2 - 1| +
    |Real.exp (-lam1) - 1| * |Real.exp (-lam2) - 1|
  let c1 : ℝ := |τ * (1 - Real.exp (-t1 / τ))|
  let c2 : ℝ := |τ * (1 - Real.exp (-t2 / τ))|
  let A : ℝ := 2 * M * ((C1 + C12) * (quenchedStd D τ pe t1 / √(2 * π)) +
    C2 * (quenchedStd D τ pe t2 / √(2 * π)))
  let B : ℝ := 2 * M * ((C1 + C12) * c1 + C2 * c2)
  have hy_bound : ∀ u : ℝ, Integrable (fun y : ℝ ↦ H (u, y)) volume ∧
      ∫ y : ℝ, ‖H (u, y)‖ ≤ maxwellBoltzmannPDF D τ pe u * (A + B * |u|) := by
    intro u
    let d1 : ℝ := u * τ * (1 - Real.exp (-t1 / τ))
    let d2 : ℝ := u * τ * (1 - Real.exp (-t2 / τ))
    let g1_Iic : ℝ → ℝ := fun y ↦ cdf (gaussianReal 0 1) ((y + d1) / quenchedStd D τ pe t1)
    let g2_Iic : ℝ → ℝ := fun y ↦ cdf (gaussianReal 0 1) ((y + d2) / quenchedStd D τ pe t2)
    let g1_Ioi : ℝ → ℝ := fun y ↦ cdf (gaussianReal 0 1) ((-y - d1) / quenchedStd D τ pe t1)
    let g2_Ioi : ℝ → ℝ := fun y ↦ cdf (gaussianReal 0 1) ((-y - d2) / quenchedStd D τ pe t2)
    have h1_Iic := integrableOn_cdf_shift_Iic hs1 d1
    have h2_Iic := integrableOn_cdf_shift_Iic hs2 d2
    have h1_Ioi_base := integrableOn_cdf_shift_Iic hs1 (-d1)
    have h2_Ioi_base := integrableOn_cdf_shift_Iic hs2 (-d2)
    have h1_Ioi : IntegrableOn g1_Ioi (Ioi 0) ∧
        ∫ y in Ioi (0 : ℝ), g1_Ioi y ≤ quenchedStd D τ pe t1 / √(2 * π) + |d1| := by
      have hi : IntegrableOn g1_Ioi (Ioi 0) := by
        refine (integrableOn_Ioi_iff_Iic_neg (f := g1_Ioi) ?_).mpr ?_
        · exact (monotone_cdf _).measurable.comp ((measurable_id.neg.sub_const d1).div_const _)
        · simpa only [g1_Ioi, neg_neg, sub_eq_add_neg] using h1_Ioi_base.1
      have hv : ∫ y in Ioi (0 : ℝ), g1_Ioi y =
          ∫ y in Iic (0 : ℝ), cdf (gaussianReal 0 1) ((y + (-d1)) / quenchedStd D τ pe t1) := by
        have h := integral_comp_neg_Ioi (0 : ℝ)
          (fun y : ℝ ↦ cdf (gaussianReal 0 1) ((y + (-d1)) / quenchedStd D τ pe t1))
        simpa only [g1_Ioi, neg_zero, sub_eq_add_neg] using h
      rw [hv, ← abs_neg d1]; exact ⟨hi, h1_Ioi_base.2⟩
    have h2_Ioi : IntegrableOn g2_Ioi (Ioi 0) ∧
        ∫ y in Ioi (0 : ℝ), g2_Ioi y ≤ quenchedStd D τ pe t2 / √(2 * π) + |d2| := by
      have hi : IntegrableOn g2_Ioi (Ioi 0) := by
        refine (integrableOn_Ioi_iff_Iic_neg (f := g2_Ioi) ?_).mpr ?_
        · exact (monotone_cdf _).measurable.comp ((measurable_id.neg.sub_const d2).div_const _)
        · simpa only [g2_Ioi, neg_neg, sub_eq_add_neg] using h2_Ioi_base.1
      have hv : ∫ y in Ioi (0 : ℝ), g2_Ioi y =
          ∫ y in Iic (0 : ℝ), cdf (gaussianReal 0 1) ((y + (-d2)) / quenchedStd D τ pe t2) := by
        have h := integral_comp_neg_Ioi (0 : ℝ)
          (fun y : ℝ ↦ cdf (gaussianReal 0 1) ((y + (-d2)) / quenchedStd D τ pe t2))
        simpa only [g2_Ioi, neg_zero, sub_eq_add_neg] using h
      rw [hv, ← abs_neg d2]; exact ⟨hi, h2_Ioi_base.2⟩
    have hsub_bound : ∀ (lam1' lam2' sgn x1 x2 : ℝ),
        |Real.exp lam1' - 1| ≤ C1 → |Real.exp lam2' - 1| ≤ C2 →
        |Real.exp lam1' - 1| * |Real.exp lam2' - 1| ≤ C12 →
        |((Real.exp lam1' - 1) * cdf (gaussianReal 0 1) x1 +
          (Real.exp lam2' - 1) * cdf (gaussianReal 0 1) x2 +
          (Real.exp lam1' - 1) * (Real.exp lam2' - 1) *
            bivariateStdGaussianCDF x1 x2 (quenchedCorrCoeff D τ pe t1 t2))| ≤
          (C1 + C12) * cdf (gaussianReal 0 1) x1 + C2 * cdf (gaussianReal 0 1) x2 := by
      intro lam1' lam2' _ x1 x2 hc1 hc2 hc12
      have htri := abs_add_three ((Real.exp lam1' - 1) * cdf (gaussianReal 0 1) x1)
        ((Real.exp lam2' - 1) * cdf (gaussianReal 0 1) x2)
        ((Real.exp lam1' - 1) * (Real.exp lam2' - 1) *
          bivariateStdGaussianCDF x1 x2 (quenchedCorrCoeff D τ pe t1 t2))
      simp only [abs_mul, abs_of_nonneg (cdf_nonneg _ _),
        abs_of_nonneg (bivariateStdGaussianCDF_nonneg _ _ _)] at htri
      have hb1 := bivariateStdGaussianCDF_le_fst (x1 := x1) (x2 := x2) hR
      calc _ ≤ |Real.exp lam1' - 1| * cdf (gaussianReal 0 1) x1 +
              |Real.exp lam2' - 1| * cdf (gaussianReal 0 1) x2 +
              |Real.exp lam1' - 1| * |Real.exp lam2' - 1| * cdf (gaussianReal 0 1) x1 :=
            htri.trans (by gcongr)
        _ ≤ _ := by
            nlinarith [cdf_nonneg (gaussianReal 0 1) x1, cdf_nonneg (gaussianReal 0 1) x2]
    have hnorm_Iic_le : ∀ y ∈ Iic (0 : ℝ),
        ‖H (u, y)‖ ≤ maxwellBoltzmannPDF D τ pe u * M *
          ((C1 + C12) * g1_Iic y + C2 * g2_Iic y) := by
      intro y hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (maxwellBoltzmannPDF_nonneg D τ pe u)]
      have hdw : |domainWallDensity ρa ρb y| ≤ M := by
        rw [domainWallDensity_of_nonpos hy]; exact le_max_left _ _
      have hf : |twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u - 1| ≤
          (C1 + C12) * g1_Iic y + C2 * g2_Iic y := by
        rw [twoTimeParticleFactor_of_nonpos hy, singleParticleFactor_of_nonpos hy,
          singleParticleFactor_of_nonpos hy,
          integral_Ioi_quenchedPropagator_eq_cdf hD hτ pe ht1 y u,
          integral_Ioi_quenchedPropagator_eq_cdf hD hτ pe ht2 y u,
          integral_Ioi_twoTimeQuenchedPropagator hD hτ pe ht1 ht12 y u]
        have hm1 : meanPos τ y u t1 = y + d1 := meanPos_apply τ y u t1
        have hm2 : meanPos τ y u t2 = y + d2 := meanPos_apply τ y u t2
        rw [hm1, hm2]
        have heq : -1 + (1 + (Real.exp lam1 - 1) * cdf (gaussianReal 0 1)
            ((y + d1) / quenchedStd D τ pe t1)) +
            (1 + (Real.exp lam2 - 1) * cdf (gaussianReal 0 1)
              ((y + d2) / quenchedStd D τ pe t2)) +
            (Real.exp lam1 - 1) * (Real.exp lam2 - 1) *
              bivariateStdGaussianCDF ((y + d1) / quenchedStd D τ pe t1)
                ((y + d2) / quenchedStd D τ pe t2)
                (quenchedCorrCoeff D τ pe t1 t2) - 1 =
            (Real.exp lam1 - 1) * g1_Iic y + (Real.exp lam2 - 1) * g2_Iic y +
            (Real.exp lam1 - 1) * (Real.exp lam2 - 1) *
              bivariateStdGaussianCDF ((y + d1) / quenchedStd D τ pe t1)
                ((y + d2) / quenchedStd D τ pe t2)
                (quenchedCorrCoeff D τ pe t1 t2) := by
          dsimp only [g1_Iic, g2_Iic]; ring
        rw [heq]
        exact hsub_bound lam1 lam2 1 ((y + d1) / quenchedStd D τ pe t1)
          ((y + d2) / quenchedStd D τ pe t2) (le_add_of_nonneg_right (abs_nonneg _))
          (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_right (by positivity))
      calc maxwellBoltzmannPDF D τ pe u *
            (|domainWallDensity ρa ρb y| * |twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u - 1|)
          ≤ maxwellBoltzmannPDF D τ pe u * (M * ((C1 + C12) * g1_Iic y + C2 * g2_Iic y)) := by
            have hmb_nn := maxwellBoltzmannPDF_nonneg D τ pe u; gcongr
        _ = _ := by ring
    have hnorm_Ioi_le : ∀ y ∈ Ioi (0 : ℝ),
        ‖H (u, y)‖ ≤ maxwellBoltzmannPDF D τ pe u * M *
          ((C1 + C12) * g1_Ioi y + C2 * g2_Ioi y) := by
      intro y hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (maxwellBoltzmannPDF_nonneg D τ pe u)]
      have hdw : |domainWallDensity ρa ρb y| ≤ M := by
        rw [domainWallDensity_of_pos hy]; exact le_max_right _ _
      have hf : |twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u - 1| ≤
          (C1 + C12) * g1_Ioi y + C2 * g2_Ioi y := by
        rw [twoTimeParticleFactor_of_pos hy, singleParticleFactor_of_pos hy,
          singleParticleFactor_of_pos hy, integral_Iic_quenchedPropagator_eq_cdf hD hτ pe ht1 y u,
          integral_Iic_quenchedPropagator_eq_cdf hD hτ pe ht2 y u,
          integral_Iic_twoTimeQuenchedPropagator hD hτ pe ht1 ht12 y u]
        have hm1 : -meanPos τ y u t1 = -y - d1 := by rw [meanPos_apply]; dsimp only [d1]; ring
        have hm2 : -meanPos τ y u t2 = -y - d2 := by rw [meanPos_apply]; dsimp only [d2]; ring
        rw [hm1, hm2]
        have heq : -1 + (1 + (Real.exp (-lam1) - 1) * cdf (gaussianReal 0 1)
            ((-y - d1) / quenchedStd D τ pe t1)) +
            (1 + (Real.exp (-lam2) - 1) * cdf (gaussianReal 0 1)
              ((-y - d2) / quenchedStd D τ pe t2)) +
            (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) *
              bivariateStdGaussianCDF ((-y - d1) / quenchedStd D τ pe t1)
                ((-y - d2) / quenchedStd D τ pe t2)
                (quenchedCorrCoeff D τ pe t1 t2) - 1 =
            (Real.exp (-lam1) - 1) * g1_Ioi y + (Real.exp (-lam2) - 1) * g2_Ioi y +
            (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) *
              bivariateStdGaussianCDF ((-y - d1) / quenchedStd D τ pe t1)
                ((-y - d2) / quenchedStd D τ pe t2)
                (quenchedCorrCoeff D τ pe t1 t2) := by
          dsimp only [g1_Ioi, g2_Ioi]; ring
        rw [heq]
        exact hsub_bound (-lam1) (-lam2) (-1) ((-y - d1) / quenchedStd D τ pe t1)
          ((-y - d2) / quenchedStd D τ pe t2) (le_add_of_nonneg_left (abs_nonneg _))
          (le_add_of_nonneg_left (abs_nonneg _)) (le_add_of_nonneg_left (by positivity))
      calc maxwellBoltzmannPDF D τ pe u *
            (|domainWallDensity ρa ρb y| * |twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u - 1|)
          ≤ maxwellBoltzmannPDF D τ pe u * (M * ((C1 + C12) * g1_Ioi y + C2 * g2_Ioi y)) := by
            have hmb_nn := maxwellBoltzmannPDF_nonneg D τ pe u; gcongr
        _ = _ := by ring
    have hH_meas_y : Measurable (fun y : ℝ ↦ H (u, y)) :=
      hH_meas.comp (measurable_const.prodMk measurable_id)
    have hIic_dom : IntegrableOn (fun y : ℝ ↦ maxwellBoltzmannPDF D τ pe u * M *
        ((C1 + C12) * g1_Iic y + C2 * g2_Iic y)) (Iic 0) :=
      (((h1_Iic.1.const_mul (C1 + C12)).add (h2_Iic.1.const_mul C2)).const_mul
        (maxwellBoltzmannPDF D τ pe u * M))
    have hIoi_dom : IntegrableOn (fun y : ℝ ↦ maxwellBoltzmannPDF D τ pe u * M *
        ((C1 + C12) * g1_Ioi y + C2 * g2_Ioi y)) (Ioi 0) :=
      (((h1_Ioi.1.const_mul (C1 + C12)).add (h2_Ioi.1.const_mul C2)).const_mul
        (maxwellBoltzmannPDF D τ pe u * M))
    have hIic_H : IntegrableOn (fun y : ℝ ↦ H (u, y)) (Iic 0) :=
      hIic_dom.mono' hH_meas_y.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Iic hnorm_Iic_le)
    have hIoi_H : IntegrableOn (fun y : ℝ ↦ H (u, y)) (Ioi 0) :=
      hIoi_dom.mono' hH_meas_y.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi hnorm_Ioi_le)
    have hfull_H : Integrable (fun y : ℝ ↦ H (u, y)) volume := by
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
      exact hIic_H.union hIoi_H
    refine ⟨hfull_H, ?_⟩
    rw [← intervalIntegral.integral_Iic_add_Ioi hIic_H.norm hIoi_H.norm]
    have hC1_nn : 0 ≤ C1 + C12 := by dsimp [C1, C12]; positivity
    have hC2_nn : 0 ≤ C2 := by dsimp [C2]; positivity
    have hM_nn : 0 ≤ M := le_trans (abs_nonneg ρa) (le_max_left _ _)
    have hmb_nn : 0 ≤ maxwellBoltzmannPDF D τ pe u := maxwellBoltzmannPDF_nonneg D τ pe u
    have hle1 : ∫ y in Iic (0 : ℝ), ‖H (u, y)‖ ≤
        maxwellBoltzmannPDF D τ pe u * M * ((C1 + C12) * (quenchedStd D τ pe t1 / √(2 * π) + |d1|) +
          C2 * (quenchedStd D τ pe t2 / √(2 * π) + |d2|)) := by
      have hadd_Iic := integral_add (h1_Iic.1.const_mul (C1 + C12)) (h2_Iic.1.const_mul C2)
      calc ∫ y in Iic (0 : ℝ), ‖H (u, y)‖
          ≤ ∫ y in Iic (0 : ℝ), maxwellBoltzmannPDF D τ pe u * M *
              ((C1 + C12) * g1_Iic y + C2 * g2_Iic y) :=
            setIntegral_mono_on hIic_H.norm hIic_dom measurableSet_Iic hnorm_Iic_le
        _ = maxwellBoltzmannPDF D τ pe u * M *
              ((C1 + C12) * (∫ y in Iic (0 : ℝ), g1_Iic y) +
                C2 * (∫ y in Iic (0 : ℝ), g2_Iic y)) := by
            rw [integral_const_mul, hadd_Iic, integral_const_mul, integral_const_mul]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (mul_nonneg hmb_nn hM_nn)
            · exact mul_le_mul_of_nonneg_left h1_Iic.2 hC1_nn
            · exact mul_le_mul_of_nonneg_left h2_Iic.2 hC2_nn
    have hle2 : ∫ y in Ioi (0 : ℝ), ‖H (u, y)‖ ≤
        maxwellBoltzmannPDF D τ pe u * M * ((C1 + C12) * (quenchedStd D τ pe t1 / √(2 * π) + |d1|) +
          C2 * (quenchedStd D τ pe t2 / √(2 * π) + |d2|)) := by
      have hadd_Ioi := integral_add (h1_Ioi.1.const_mul (C1 + C12)) (h2_Ioi.1.const_mul C2)
      calc ∫ y in Ioi (0 : ℝ), ‖H (u, y)‖
          ≤ ∫ y in Ioi (0 : ℝ), maxwellBoltzmannPDF D τ pe u * M *
              ((C1 + C12) * g1_Ioi y + C2 * g2_Ioi y) :=
            setIntegral_mono_on hIoi_H.norm hIoi_dom measurableSet_Ioi hnorm_Ioi_le
        _ = maxwellBoltzmannPDF D τ pe u * M *
              ((C1 + C12) * (∫ y in Ioi (0 : ℝ), g1_Ioi y) +
                C2 * (∫ y in Ioi (0 : ℝ), g2_Ioi y)) := by
            rw [integral_const_mul, hadd_Ioi, integral_const_mul, integral_const_mul]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (mul_nonneg hmb_nn hM_nn)
            · exact mul_le_mul_of_nonneg_left h1_Ioi.2 hC1_nn
            · exact mul_le_mul_of_nonneg_left h2_Ioi.2 hC2_nn
    have hd1 : |d1| = c1 * |u| := by dsimp only [d1, c1]; rw [mul_assoc, abs_mul, mul_comm |u|]
    have hd2 : |d2| = c2 * |u| := by dsimp only [d2, c2]; rw [mul_assoc, abs_mul, mul_comm |u|]
    linarith [hle1, hle2, show maxwellBoltzmannPDF D τ pe u * M *
      ((C1 + C12) * (quenchedStd D τ pe t1 / √(2 * π) + |d1|) +
        C2 * (quenchedStd D τ pe t2 / √(2 * π) + |d2|)) * 2 =
      maxwellBoltzmannPDF D τ pe u * (A + B * |u|) by rw [hd1, hd2]; dsimp only [A, B]; ring]
  have hbound_int :
      Integrable (fun u : ℝ ↦ maxwellBoltzmannPDF D τ pe u * (A + B * |u|)) volume := by
    have hv_ne : Real.toNNReal (D * pe ^ 2 / τ) ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
    have h1 : Integrable (fun u : ℝ ↦ maxwellBoltzmannPDF D τ pe u) volume := by
      simp_rw [maxwellBoltzmannPDF_apply]; exact integrable_gaussianPDFReal 0 _
    have h2 : Integrable (fun u : ℝ ↦ |u| * maxwellBoltzmannPDF D τ pe u) volume := by
      have h := integrable_abs_gaussianReal 0 (Real.toNNReal (D * pe ^ 2 / τ))
      rw [integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv_ne] at h
      simpa [maxwellBoltzmannPDF_apply, smul_eq_mul, mul_comm] using h
    refine ((h1.const_mul A).add (h2.const_mul B)).congr (ae_of_all _ fun u ↦ ?_)
    simp [Pi.add_apply]; ring
  rw [integrable_prod_iff hH_meas.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun u ↦ (hy_bound u).1, ?_⟩
  refine hbound_int.mono'
    hH_meas.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact (hy_bound u).2

private lemma integral_maxwellBoltzmannPDF_twoTime_branch {D τ pe t1 t2 : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (ht1 : 0 < t1) (ht12 : t1 < t2)
    {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (lam1' lam2' y : ℝ) :
    ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
      ((Real.exp lam1' - 1) * cdf (gaussianReal 0 1)
          (sgn * meanPos τ y u t1 / quenchedStd D τ pe t1) +
       (Real.exp lam2' - 1) * cdf (gaussianReal 0 1)
          (sgn * meanPos τ y u t2 / quenchedStd D τ pe t2) +
       (Real.exp lam1' - 1) * (Real.exp lam2' - 1) *
          bivariateStdGaussianCDF (sgn * meanPos τ y u t1 / quenchedStd D τ pe t1)
            (sgn * meanPos τ y u t2 / quenchedStd D τ pe t2)
            (quenchedCorrCoeff D τ pe t1 t2)) =
    (Real.exp lam1' - 1) * cdf (gaussianReal 0 1) (sgn * y / annealedStd D τ pe t1) +
    (Real.exp lam2' - 1) * cdf (gaussianReal 0 1) (sgn * y / annealedStd D τ pe t2) +
    (Real.exp lam1' - 1) * (Real.exp lam2' - 1) *
      bivariateStdGaussianCDF (sgn * y / annealedStd D τ pe t1)
        (sgn * y / annealedStd D τ pe t2) (annealedCorrCoeff D τ pe t1 t2) := by
  have ht2 := ht1.trans ht12
  have hs1 := quenchedStd_pos hD hτ pe ht1
  have hs2 := quenchedStd_pos hD hτ pe ht2
  have hR := (abs_quenchedCorrCoeff_lt_one hD hτ pe ht1 ht12).le
  let s0 : ℝ := √(D * pe ^ 2 / τ)
  have hmb : Integrable (fun u : ℝ ↦ maxwellBoltzmannPDF D τ pe u) volume := by
    simp_rw [maxwellBoltzmannPDF_apply]; exact integrable_gaussianPDFReal 0 _
  let f1 : ℝ → ℝ := fun u ↦ cdf (gaussianReal 0 1)
    (sgn * meanPos τ y u t1 / quenchedStd D τ pe t1)
  let f2 : ℝ → ℝ := fun u ↦ cdf (gaussianReal 0 1)
    (sgn * meanPos τ y u t2 / quenchedStd D τ pe t2)
  let f12 : ℝ → ℝ := fun u ↦ bivariateStdGaussianCDF
    (sgn * meanPos τ y u t1 / quenchedStd D τ pe t1)
    (sgn * meanPos τ y u t2 / quenchedStd D τ pe t2) (quenchedCorrCoeff D τ pe t1 t2)
  have hf1_m : Measurable f1 :=
    (monotone_cdf _).measurable.comp (by simp only [meanPos_apply]; fun_prop)
  have hf2_m : Measurable f2 :=
    (monotone_cdf _).measurable.comp (by simp only [meanPos_apply]; fun_prop)
  have hf12_m : Measurable f12 := (measurable_bivariateStdGaussianCDF _).comp
    (Measurable.prodMk (by simp only [meanPos_apply]; fun_prop)
      (by simp only [meanPos_apply]; fun_prop))
  have hmb_m : Measurable (maxwellBoltzmannPDF D τ pe) := by
    rw [funext (maxwellBoltzmannPDF_apply D τ pe)]; exact measurable_gaussianPDFReal 0 _
  have hint1 : Integrable (fun u ↦ maxwellBoltzmannPDF D τ pe u * ((Real.exp lam1' - 1) * f1 u)) :=
    (hmb.const_mul |Real.exp lam1' - 1|).mono'
      (hmb_m.mul (measurable_const.mul hf1_m) |>.aestronglyMeasurable) (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (maxwellBoltzmannPDF_nonneg D τ pe u),
        abs_of_nonneg (cdf_nonneg _ _)]
      calc maxwellBoltzmannPDF D τ pe u * (|Real.exp lam1' - 1| * f1 u)
          ≤ maxwellBoltzmannPDF D τ pe u * (|Real.exp lam1' - 1| * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (cdf_le_one _ _) (abs_nonneg _))
              (maxwellBoltzmannPDF_nonneg D τ pe u)
        _ = |Real.exp lam1' - 1| * maxwellBoltzmannPDF D τ pe u := by ring)
  have hint2 : Integrable (fun u ↦ maxwellBoltzmannPDF D τ pe u * ((Real.exp lam2' - 1) * f2 u)) :=
    (hmb.const_mul |Real.exp lam2' - 1|).mono'
      (hmb_m.mul (measurable_const.mul hf2_m) |>.aestronglyMeasurable) (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (maxwellBoltzmannPDF_nonneg D τ pe u),
        abs_of_nonneg (cdf_nonneg _ _)]
      calc maxwellBoltzmannPDF D τ pe u * (|Real.exp lam2' - 1| * f2 u)
          ≤ maxwellBoltzmannPDF D τ pe u * (|Real.exp lam2' - 1| * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (cdf_le_one _ _) (abs_nonneg _))
              (maxwellBoltzmannPDF_nonneg D τ pe u)
        _ = |Real.exp lam2' - 1| * maxwellBoltzmannPDF D τ pe u := by ring)
  have hint12 : Integrable (fun u ↦ maxwellBoltzmannPDF D τ pe u *
      ((Real.exp lam1' - 1) * (Real.exp lam2' - 1) * f12 u)) :=
    (hmb.const_mul |(Real.exp lam1' - 1) * (Real.exp lam2' - 1)|).mono'
      (hmb_m.mul (measurable_const.mul hf12_m) |>.aestronglyMeasurable) (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (maxwellBoltzmannPDF_nonneg D τ pe u),
        abs_of_nonneg (bivariateStdGaussianCDF_nonneg _ _ _)]
      calc maxwellBoltzmannPDF D τ pe u * (|(Real.exp lam1' - 1) * (Real.exp lam2' - 1)| * f12 u)
          ≤ maxwellBoltzmannPDF D τ pe u * (|(Real.exp lam1' - 1) * (Real.exp lam2' - 1)| * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (bivariateStdGaussianCDF_le_one _ _ _) (abs_nonneg _))
              (maxwellBoltzmannPDF_nonneg D τ pe u)
        _ = |(Real.exp lam1' - 1) * (Real.exp lam2' - 1)| *
              maxwellBoltzmannPDF D τ pe u := by ring)
  have hs_var : ∀ t : ℝ, quenchedVar D τ pe t + (-sgn * driftCoeff D τ pe t) ^ 2 =
      annealedVar D τ pe t := fun t ↦ by
    rw [mul_pow, neg_sq, hsgn, one_mul, quenchedVar_apply]; ring
  have hi1 : ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * f1 u =
      cdf (gaussianReal 0 1) (sgn * y / annealedStd D τ pe t1) := by
    rw [integral_maxwellBoltzmannPDF_mul hD hτ hpe hf1_m]
    have hrew : (fun z : ℝ ↦ gaussianPDFReal 0 1 z * f1 (s0 * z)) = fun z : ℝ ↦
        gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1)
          ((sgn * y - (-sgn * driftCoeff D τ pe t1) * z) / quenchedStd D τ pe t1) := by
      ext z; dsimp only [f1, s0]
      rw [meanPos_apply, ← driftCoeff_eq_sqrt_vel_mul hD hτ hpe t1]; ring_nf
    rw [hrew, integral_gaussianReal_cdf hs1 (-sgn * driftCoeff D τ pe t1) (sgn * y),
      quenchedStd_apply, Real.sq_sqrt (quenchedVar_pos hD hτ pe ht1).le, hs_var t1,
      ← annealedStd_apply]
  have hi2 : ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * f2 u =
      cdf (gaussianReal 0 1) (sgn * y / annealedStd D τ pe t2) := by
    rw [integral_maxwellBoltzmannPDF_mul hD hτ hpe hf2_m]
    have hrew : (fun z : ℝ ↦ gaussianPDFReal 0 1 z * f2 (s0 * z)) = fun z : ℝ ↦
        gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1)
          ((sgn * y - (-sgn * driftCoeff D τ pe t2) * z) / quenchedStd D τ pe t2) := by
      ext z; dsimp only [f2, s0]
      rw [meanPos_apply, ← driftCoeff_eq_sqrt_vel_mul hD hτ hpe t2]; ring_nf
    rw [hrew, integral_gaussianReal_cdf hs2 (-sgn * driftCoeff D τ pe t2) (sgn * y),
      quenchedStd_apply, Real.sq_sqrt (quenchedVar_pos hD hτ pe ht2).le, hs_var t2,
      ← annealedStd_apply]
  have hi12 : ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * f12 u =
      bivariateStdGaussianCDF (sgn * y / annealedStd D τ pe t1)
        (sgn * y / annealedStd D τ pe t2) (annealedCorrCoeff D τ pe t1 t2) := by
    rw [integral_maxwellBoltzmannPDF_mul hD hτ hpe hf12_m]
    have hrew : (fun z : ℝ ↦ gaussianPDFReal 0 1 z * f12 (s0 * z)) = fun z : ℝ ↦
        gaussianPDFReal 0 1 z * bivariateStdGaussianCDF
          ((sgn * y - (-sgn * driftCoeff D τ pe t1) * z) / quenchedStd D τ pe t1)
          ((sgn * y - (-sgn * driftCoeff D τ pe t2) * z) / quenchedStd D τ pe t2)
          (quenchedCorrCoeff D τ pe t1 t2) := by
      ext z; dsimp only [f12, s0]
      rw [meanPos_apply, meanPos_apply, ← driftCoeff_eq_sqrt_vel_mul hD hτ hpe t1,
        ← driftCoeff_eq_sqrt_vel_mul hD hτ hpe t2]; ring_nf
    rw [hrew, integral_gaussianReal_bivariateStdGaussianCDF hs1 hs2 hR
      (-sgn * driftCoeff D τ pe t1) (-sgn * driftCoeff D τ pe t2) (sgn * y) (sgn * y),
      quenchedStd_apply, quenchedStd_apply,
      Real.sq_sqrt (quenchedVar_pos hD hτ pe ht1).le,
      Real.sq_sqrt (quenchedVar_pos hD hτ pe ht2).le, hs_var t1, hs_var t2,
      ← annealedStd_apply, ← annealedStd_apply, ← quenchedStd_apply, ← quenchedStd_apply]
    have hcov : quenchedCorrCoeff D τ pe t1 t2 * quenchedStd D τ pe t1 * quenchedStd D τ pe t2 +
        (-sgn * driftCoeff D τ pe t1) * (-sgn * driftCoeff D τ pe t2) =
        annealedCov12 D τ pe t1 t2 := by
      rw [quenchedCorrCoeff_apply, mul_assoc (quenchedCov12 D τ pe t1 t2 / _),
        div_mul_cancel₀ _ (mul_pos hs1 hs2).ne',
        show (-sgn * driftCoeff D τ pe t1) * (-sgn * driftCoeff D τ pe t2) =
          sgn ^ 2 * (driftCoeff D τ pe t1 * driftCoeff D τ pe t2) by ring, hsgn, one_mul,
        annealedCov12_eq_quenchedCov12_add hD.le hτ pe t1 t2]
    rw [hcov, ← annealedCorrCoeff_apply]
  have hsplit : (fun u : ℝ ↦ maxwellBoltzmannPDF D τ pe u *
      ((Real.exp lam1' - 1) * f1 u + (Real.exp lam2' - 1) * f2 u +
        (Real.exp lam1' - 1) * (Real.exp lam2' - 1) * f12 u)) =
      fun u : ℝ ↦ maxwellBoltzmannPDF D τ pe u * ((Real.exp lam1' - 1) * f1 u) +
        maxwellBoltzmannPDF D τ pe u * ((Real.exp lam2' - 1) * f2 u) +
        maxwellBoltzmannPDF D τ pe u * ((Real.exp lam1' - 1) * (Real.exp lam2' - 1) * f12 u) := by
    ext u; ring
  change ∫ u, maxwellBoltzmannPDF D τ pe u *
    ((Real.exp lam1' - 1) * f1 u + (Real.exp lam2' - 1) * f2 u +
      (Real.exp lam1' - 1) * (Real.exp lam2' - 1) * f12 u) = _
  have ha1 := integral_add (hint1.add hint2) hint12
  have ha2 := integral_add hint1 hint2
  dsimp only [Pi.add_apply] at ha1
  rw [hsplit, ha1, ha2]
  have ht1' : (∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * ((Real.exp lam1' - 1) * f1 u)) =
      (Real.exp lam1' - 1) * ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * f1 u := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; ring)
  have ht2' : (∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * ((Real.exp lam2' - 1) * f2 u)) =
      (Real.exp lam2' - 1) * ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * f2 u := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; ring)
  have ht12' : (∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        ((Real.exp lam1' - 1) * (Real.exp lam2' - 1) * f12 u)) =
      ((Real.exp lam1' - 1) * (Real.exp lam2' - 1)) *
        ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * f12 u := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; ring)
  rw [ht1', ht2', ht12', hi1, hi2, hi12]

/-- Equality `\mu_{\mathrm{an}, \mathrm{qu}}(\lambda_1, \lambda_2) =`
`\mu_{\mathrm{an}, \mathrm{an}}(\lambda_1, \lambda_2)` (`Main.tex` line 186). -/
theorem twoTimeCgfAnQu_eq_twoTimeCgfAnAn {D τ pe ρa ρb t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hpe : 0 < pe) (ht1 : 0 < t1) (ht12 : t1 < t2) (lam1 lam2 : ℝ) :
    twoTimeCgfAnQu D τ pe ρa ρb t1 t2 lam1 lam2 =
      twoTimeCgfAnAn D τ pe ρa ρb t1 t2 lam1 lam2 := by
  have ht2 := ht1.trans ht12
  have hinner_u : ∀ y : ℝ, ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
      (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u - 1) =
      twoTimeAnnealedFactor D τ pe t1 t2 lam1 lam2 y - 1 := by
    intro y
    by_cases hy : y ≤ 0
    · have hbr := integral_maxwellBoltzmannPDF_twoTime_branch hD hτ hpe ht1 ht12
        (by norm_num : (1 : ℝ) ^ 2 = 1) lam1 lam2 y
      simp_rw [one_mul] at hbr
      calc _ = _ := by
            refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
            dsimp only
            rw [twoTimeParticleFactor_of_nonpos hy, singleParticleFactor_of_nonpos hy,
              singleParticleFactor_of_nonpos hy,
              integral_Ioi_quenchedPropagator_eq_cdf hD hτ pe ht1 y u,
              integral_Ioi_quenchedPropagator_eq_cdf hD hτ pe ht2 y u,
              integral_Ioi_twoTimeQuenchedPropagator hD hτ pe ht1 ht12 y u]
            ring
        _ = _ := hbr
        _ = _ := by
            rw [twoTimeAnnealedFactor_of_nonpos hy, annealedParticleFactor_of_nonpos hy,
              annealedParticleFactor_of_nonpos hy,
              integral_Ioi_annealedPropagator_eq_cdf hD hτ pe ht1 y,
              integral_Ioi_annealedPropagator_eq_cdf hD hτ pe ht2 y,
              integral_Ioi_twoTimeAnnealedPropagator hD hτ pe ht1 ht12 y]
            ring
    · have hy' : 0 < y := lt_of_not_ge hy
      have hbr := integral_maxwellBoltzmannPDF_twoTime_branch hD hτ hpe ht1 ht12
        (by norm_num : (-1 : ℝ) ^ 2 = 1) (-lam1) (-lam2) y
      simp_rw [neg_one_mul] at hbr
      calc _ = _ := by
            refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
            dsimp only
            rw [twoTimeParticleFactor_of_pos hy', singleParticleFactor_of_pos hy',
              singleParticleFactor_of_pos hy',
              integral_Iic_quenchedPropagator_eq_cdf hD hτ pe ht1 y u,
              integral_Iic_quenchedPropagator_eq_cdf hD hτ pe ht2 y u,
              integral_Iic_twoTimeQuenchedPropagator hD hτ pe ht1 ht12 y u]
            ring
        _ = _ := hbr
        _ = _ := by
            rw [twoTimeAnnealedFactor_of_pos hy', annealedParticleFactor_of_pos hy',
              annealedParticleFactor_of_pos hy',
              integral_Iic_annealedPropagator_eq_cdf hD hτ pe ht1 y,
              integral_Iic_annealedPropagator_eq_cdf hD hτ pe ht2 y,
              integral_Iic_twoTimeAnnealedPropagator hD hτ pe ht1 ht12 y]
            ring
  have hprod := integrable_prod_twoTimeQuenched_sub_one hD hτ hpe ht1 ht12 (ρa := ρa) (ρb := ρb)
    lam1 lam2
  rw [twoTimeCgfAnQu_apply]
  have hpull : ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * ∫ y : ℝ, domainWallDensity ρa ρb y *
      (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u - 1) =
      ∫ u : ℝ, ∫ y : ℝ, maxwellBoltzmannPDF D τ pe u * (domainWallDensity ρa ρb y *
        (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u - 1)) :=
    integral_congr_ae (ae_of_all _ fun u ↦ (integral_const_mul _ _).symm)
  rw [hpull, integral_integral_swap hprod, twoTimeCgfAnAn_apply]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hswap_mul : ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * (domainWallDensity ρa ρb y *
      (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u - 1)) =
      domainWallDensity ρa ρb y * ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u - 1) := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; ring)
  rw [hswap_mul, hinner_u y]

/-- Explicit formula for `\mu_{\mathrm{an}, \mathrm{qu}}(\lambda_1, \lambda_2)`
(`Main.tex` line 186). -/
theorem twoTimeCgfAnQu_eq {D τ pe ρa ρb t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe)
    (ht1 : 0 < t1) (ht12 : t1 < t2) (lam1 lam2 : ℝ) :
    twoTimeCgfAnQu D τ pe ρa ρb t1 t2 lam1 lam2 =
      cgfAnAn D τ pe ρa ρb t1 lam1 + cgfAnAn D τ pe ρa ρb t2 lam2 +
        (annealedStd D τ pe t1 + annealedStd D τ pe t2 - annealedStd D τ pe (t2 - t1)) /
          √(8 * π) *
          (ρa * (Real.exp lam1 - 1) * (Real.exp lam2 - 1) +
            ρb * (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1)) := by
  rw [twoTimeCgfAnQu_eq_twoTimeCgfAnAn hD hτ hpe ht1 ht12,
    twoTimeCgfAnAn_eq hD hτ pe ρa ρb ht1 ht12]

end AnnealedTwoTimeCGF

end Papers.arxiv_2608_25916
