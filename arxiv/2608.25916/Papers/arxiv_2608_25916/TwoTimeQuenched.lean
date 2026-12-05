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
public import Papers.arxiv_2608_25916.TwoTimeIntegrals
public import Papers.arxiv_2608_25916.TwoTimeAnnealed

import PaperLib.Probability.Distributions.BivariateGaussian.Limits
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Quenched Two-Time Cumulant Generating Functions for AOUPs

This module proves the explicit integral formulas for the quenched-position two-time cumulant
generating functions across the three velocity ensembles (`twoTimeCgfQuAn`, `twoTimeCgfQuZero`,
and `twoTimeCgfQuQu`):

* `twoTimeQuenchedI`, `twoTimeErfKernel`, `twoTimeAuxF`, `twoTimeQuenchedAuxF` — the two-time
  quenched kernels `I_{t_1, t_2}` and `f_{t_1, t_2}`.
* `twoTimeCgfQuAn_eq` — explicit integral formula for `\mu_{\mathrm{qu}, \mathrm{an}}`
  (`Supp_Mat.tex` Eq. (32)).
* `twoTimeCgfQuZero_eq` — explicit integral formula for `\mu_{\mathrm{qu}, 0}`
  (`Supp_Mat.tex` line 328).
* `twoTimeCgfQuQu_eq` — explicit double-integral formula for `\mu_{\mathrm{qu}, \mathrm{qu}}`
  (`Supp_Mat.tex` Eqs. (30)–(31)).

## Source correspondence

* `Main.tex` (`arXiv:2608.25916v1`), Section "Two-time statistics" (`eq: Q Q average two-time`,
  line 330).
* `Supp_Mat.tex` (`arXiv:2608.25916v1`), Section "Two-time current statistics" (Eqs. (30)–(32),
  `eq: 2t_qq`, `eq: 2t_qa`, line 328).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_25916

section QuenchedTwoTimeCGFs

/-- Correlation-integral kernel `I_{t_1, t_2}(h_1, h_2)` from `Supp_Mat.tex` Eq. (31). -/
def twoTimeQuenchedI (D τ pe t1 t2 h1 h2 : ℝ) : ℝ :=
  TauCeti.Real.erfc h1 * TauCeti.Real.erfc h2 +
    (2 / π) * ∫ s in (0 : ℝ)..quenchedCorrCoeff D τ pe t1 t2,
      Real.exp (-(h1 ^ 2 - 2 * s * h1 * h2 + h2 ^ 2) / (1 - s ^ 2)) / √(1 - s ^ 2)

@[simp]
theorem twoTimeQuenchedI_apply (D τ pe t1 t2 h1 h2 : ℝ) :
    twoTimeQuenchedI D τ pe t1 t2 h1 h2 =
      TauCeti.Real.erfc h1 * TauCeti.Real.erfc h2 +
        (2 / π) * ∫ s in (0 : ℝ)..quenchedCorrCoeff D τ pe t1 t2,
          Real.exp (-(h1 ^ 2 - 2 * s * h1 * h2 + h2 ^ 2) / (1 - s ^ 2)) / √(1 - s ^ 2) := (rfl)

/-- Conditional error-function kernel `f_{t_1, t_2}(h_1, h_2)` with correlation `R`. -/
def twoTimeErfKernel (R h1 h2 : ℝ) : ℝ :=
  ∫ x1 in Iic (0 : ℝ), 2 * Real.exp (-(x1 - h1) ^ 2) / √π *
    (1 - TauCeti.Real.erf ((R * x1 + (h2 - h1 * R)) / √(1 - R ^ 2)))

@[simp]
theorem twoTimeErfKernel_apply (R h1 h2 : ℝ) :
    twoTimeErfKernel R h1 h2 =
      ∫ x1 in Iic (0 : ℝ), 2 * Real.exp (-(x1 - h1) ^ 2) / √π *
        (1 - TauCeti.Real.erf ((R * x1 + (h2 - h1 * R)) / √(1 - R ^ 2))) := (rfl)

/-- Kernel `f_{t_1, t_2}(h_1, h_2)` for `twoTimeCgfQuAn` (`Supp_Mat.tex` Eq. (32)). -/
def twoTimeAuxF (D τ pe t1 t2 h1 h2 : ℝ) : ℝ :=
  twoTimeErfKernel (annealedCorrCoeff D τ pe t1 t2) h1 h2

@[simp]
theorem twoTimeAuxF_apply (D τ pe t1 t2 h1 h2 : ℝ) :
    twoTimeAuxF D τ pe t1 t2 h1 h2 =
      ∫ x1 in Iic (0 : ℝ), 2 * Real.exp (-(x1 - h1) ^ 2) / √π *
        (1 - TauCeti.Real.erf ((annealedCorrCoeff D τ pe t1 t2 * x1 +
          (h2 - h1 * annealedCorrCoeff D τ pe t1 t2)) /
          √(1 - (annealedCorrCoeff D τ pe t1 t2) ^ 2))) := (rfl)

/-- Kernel `f_{t_1, t_2}(h_1, h_2)` for `twoTimeCgfQuZero` (`Supp_Mat.tex` line 328). -/
def twoTimeQuenchedAuxF (D τ pe t1 t2 h1 h2 : ℝ) : ℝ :=
  twoTimeErfKernel (quenchedCorrCoeff D τ pe t1 t2) h1 h2

@[simp]
theorem twoTimeQuenchedAuxF_apply (D τ pe t1 t2 h1 h2 : ℝ) :
    twoTimeQuenchedAuxF D τ pe t1 t2 h1 h2 =
      ∫ x1 in Iic (0 : ℝ), 2 * Real.exp (-(x1 - h1) ^ 2) / √π *
        (1 - TauCeti.Real.erf ((quenchedCorrCoeff D τ pe t1 t2 * x1 +
          (h2 - h1 * quenchedCorrCoeff D τ pe t1 t2)) /
          √(1 - (quenchedCorrCoeff D τ pe t1 t2) ^ 2))) := (rfl)

private lemma cdf_gaussianReal_neg_sqrtTwo_mul (h : ℝ) :
    cdf (gaussianReal 0 1) (-√2 * h) = TauCeti.Real.erfc h / 2 := by
  have hsq2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [cdf_gaussianReal_zero_one, show -√2 * h / √2 = -h by field_simp [hsq2],
    TauCeti.Real.erf_neg, ← sub_eq_add_neg, ← TauCeti.Real.erfc_def]

private lemma integrableOn_Ioi_comp_mul {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    IntegrableOn f (Ioi 0) ↔ IntegrableOn (fun z : ℝ ↦ f (s * z)) (Ioi 0) := by
  let g : ℝ → ℝ := (Ioi 0).indicator f
  have hind : (Ioi (0 : ℝ)).indicator (fun z ↦ f (s * z)) = fun z ↦ g (s * z) := by
    ext z
    by_cases hz : 0 < z
    · simp [g, hz, mul_pos hs hz]
    · simp [g, hz, show ¬ (0 < s * z) from fun h ↦ hz ((mul_pos_iff_of_pos_left hs).mp h)]
  rw [IntegrableOn, ← integrable_indicator_iff measurableSet_Ioi, hind,
    integrable_comp_mul_left_iff g hs.ne', integrable_indicator_iff measurableSet_Ioi, IntegrableOn]

private lemma integral_Ioi_comp_mul {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    ∫ y in Ioi (0 : ℝ), f y = s * ∫ z in Ioi (0 : ℝ), f (s * z) := by
  let g : ℝ → ℝ := (Ioi 0).indicator f
  have hind : (Ioi (0 : ℝ)).indicator (fun z ↦ f (s * z)) = fun z ↦ g (s * z) := by
    ext z
    by_cases hz : 0 < z
    · simp [g, hz, mul_pos hs hz]
    · simp [g, hz, show ¬ (0 < s * z) from fun h ↦ hz ((mul_pos_iff_of_pos_left hs).mp h)]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi, hind,
    Measure.integral_comp_mul_left g s, abs_inv, abs_of_pos hs, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

private lemma integrableOn_Ioi_neg_of_Iic {g : ℝ → ℝ}
    (hg : IntegrableOn g (Iic (0 : ℝ))) :
    IntegrableOn (fun y : ℝ ↦ g (-y)) (Ioi (0 : ℝ)) := by
  have hme : MeasurableEmbedding (fun z : ℝ ↦ -z) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have h1 : IntegrableOn g (Iic (-0 : ℝ)) := by simpa using hg
  rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hme.integrableOn_map_iff] at h1
  simp only [Function.comp_def, neg_preimage, neg_Iic, neg_zero] at h1
  exact Iff.mp integrableOn_Ici_iff_integrableOn_Ioi h1

private lemma integral_Iic_zero_eq_Ioi_neg (g : ℝ → ℝ) :
    ∫ y in Iic (0 : ℝ), g y = ∫ y in Ioi (0 : ℝ), g (-y) := by
  have h := integral_comp_neg_Iic (0 : ℝ) (fun y ↦ g (-y))
  simpa only [neg_zero, neg_neg] using h

private lemma twoTimeCgfQu_gaussian_eq {s1 s2 R : ℝ} (hs1 : 0 < s1) (hs2 : 0 < s2)
    (hR : |R| < 1) (ρa ρb lam1 lam2 : ℝ) :
    ∫ y : ℝ, domainWallDensity ρa ρb y * Real.log (if y ≤ 0 then
        1 + (Real.exp lam1 - 1) * cdf (gaussianReal 0 1) (y / s1) +
          (Real.exp lam2 - 1) * cdf (gaussianReal 0 1) (y / s2) +
          (Real.exp lam1 - 1) * (Real.exp lam2 - 1) *
            bivariateStdGaussianCDF (y / s1) (y / s2) R
      else
        1 + (Real.exp (-lam1) - 1) * cdf (gaussianReal 0 1) (-y / s1) +
          (Real.exp (-lam2) - 1) * cdf (gaussianReal 0 1) (-y / s2) +
          (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) *
            bivariateStdGaussianCDF (-y / s1) (-y / s2) R) =
      ρa * (∫ y in Ioi (0 : ℝ),
        Real.log (1 + (Real.exp lam1 - 1) / 2 * TauCeti.Real.erfc (y / (√2 * s1)) +
          (Real.exp lam2 - 1) / 2 * TauCeti.Real.erfc (y / (√2 * s2)) +
          (Real.exp lam1 - 1) * (Real.exp lam2 - 1) / 4 *
            twoTimeErfKernel R (y / (√2 * s1)) (y / (√2 * s2)))) +
      ρb * (∫ y in Ioi (0 : ℝ),
        Real.log (1 + (Real.exp (-lam1) - 1) / 2 * TauCeti.Real.erfc (y / (√2 * s1)) +
          (Real.exp (-lam2) - 1) / 2 * TauCeti.Real.erfc (y / (√2 * s2)) +
          (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) / 4 *
            twoTimeErfKernel R (y / (√2 * s1)) (y / (√2 * s2)))) := by
  let F : ℝ → ℝ := fun y ↦ if y ≤ 0 then
      1 + (Real.exp lam1 - 1) * cdf (gaussianReal 0 1) (y / s1) +
        (Real.exp lam2 - 1) * cdf (gaussianReal 0 1) (y / s2) +
        (Real.exp lam1 - 1) * (Real.exp lam2 - 1) * bivariateStdGaussianCDF (y / s1) (y / s2) R
    else
      1 + (Real.exp (-lam1) - 1) * cdf (gaussianReal 0 1) (-y / s1) +
        (Real.exp (-lam2) - 1) * cdf (gaussianReal 0 1) (-y / s2) +
        (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) *
          bivariateStdGaussianCDF (-y / s1) (-y / s2) R
  let m : ℝ := Real.exp (-|lam1| - |lam2|)
  have hm_pos : 0 < m := Real.exp_pos _
  have hm_le : m ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg lam1, abs_nonneg lam2])
  have hF_meas : Measurable F := by
    refine Measurable.ite (measurableSet_le measurable_id measurable_const) ?_ ?_
    · exact (((measurable_const.add (measurable_const.mul ((monotone_cdf _).measurable.comp
        (measurable_id.div_const _)))).add (measurable_const.mul ((monotone_cdf _).measurable.comp
        (measurable_id.div_const _)))).add (measurable_const.mul
        ((measurable_bivariateStdGaussianCDF _).comp
          ((measurable_id.div_const _).prodMk (measurable_id.div_const _)))))
    · exact (((measurable_const.add (measurable_const.mul ((monotone_cdf _).measurable.comp
        (measurable_id.neg.div_const _)))).add (measurable_const.mul
        ((monotone_cdf _).measurable.comp
          (measurable_id.neg.div_const _)))).add (measurable_const.mul
        ((measurable_bivariateStdGaussianCDF _).comp
          ((measurable_id.neg.div_const _).prodMk (measurable_id.neg.div_const _)))))
  have hF_low : ∀ y : ℝ, m ≤ F y := by
    intro y
    by_cases hy : y ≤ 0
    · simpa [F, hy] using (twoTimeCombination_bounds (lam1 := lam1) (lam2 := lam2) hR.le).1
    · simpa [F, hy, abs_neg] using
        (twoTimeCombination_bounds (lam1 := -lam1) (lam2 := -lam2) hR.le).1
  have hlog_le : ∀ y : ℝ, |Real.log (F y)| ≤ m⁻¹ * |F y - 1| :=
    fun y ↦ abs_log_le_inv_mul_abs_sub_one hm_pos hm_le (hF_low y)
  have h1_Iic := (integral_Iic_cdf_gaussianReal_div hs1).1
  have h2_Iic := (integral_Iic_cdf_gaussianReal_div hs2).1
  have h1_Ioi : IntegrableOn (fun y : ℝ ↦ cdf (gaussianReal 0 1) (-y / s1)) (Ioi 0) :=
    integrableOn_Ioi_neg_of_Iic h1_Iic
  have h2_Ioi : IntegrableOn (fun y : ℝ ↦ cdf (gaussianReal 0 1) (-y / s2)) (Ioi 0) :=
    integrableOn_Ioi_neg_of_Iic h2_Iic
  have hint_Iic :
      IntegrableOn (fun y : ℝ ↦ domainWallDensity ρa ρb y * Real.log (F y)) (Iic 0) := by
    let env := fun y : ℝ ↦ |ρa| * m⁻¹ * ((|Real.exp lam1 - 1| +
        |Real.exp lam1 - 1| * |Real.exp lam2 - 1|) * cdf (gaussianReal 0 1) (y / s1) +
        |Real.exp lam2 - 1| * cdf (gaussianReal 0 1) (y / s2))
    have henv : IntegrableOn env (Iic 0) :=
      ((h1_Iic.const_mul _).add (h2_Iic.const_mul _)).const_mul _
    refine henv.mono' ((measurable_domainWallDensity ρa ρb).mul (hF_meas.log)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iic fun y hy ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, domainWallDensity_of_nonpos hy]
    have hFsub : |F y - 1| ≤
        (|Real.exp lam1 - 1| + |Real.exp lam1 - 1| * |Real.exp lam2 - 1|) *
          cdf (gaussianReal 0 1) (y / s1) +
          |Real.exp lam2 - 1| * cdf (gaussianReal 0 1) (y / s2) := by
      have hFeq : F y - 1 = (Real.exp lam1 - 1) * cdf (gaussianReal 0 1) (y / s1) +
          (Real.exp lam2 - 1) * cdf (gaussianReal 0 1) (y / s2) +
          (Real.exp lam1 - 1) * (Real.exp lam2 - 1) *
            bivariateStdGaussianCDF (y / s1) (y / s2) R := by
        dsimp only [F]; rw [ite_eq_left (mem_Iic.mp hy)]; ring
      rw [hFeq]
      have htri := abs_add_three ((Real.exp lam1 - 1) * cdf (gaussianReal 0 1) (y / s1))
        ((Real.exp lam2 - 1) * cdf (gaussianReal 0 1) (y / s2))
        ((Real.exp lam1 - 1) * (Real.exp lam2 - 1) * bivariateStdGaussianCDF (y / s1) (y / s2) R)
      simp only [abs_mul, abs_of_nonneg (cdf_nonneg _ _),
        abs_of_nonneg (bivariateStdGaussianCDF_nonneg _ _ _)] at htri
      have hb := bivariateStdGaussianCDF_le_fst (x1 := y / s1) (x2 := y / s2) hR.le
      have hp := mul_nonneg (abs_nonneg (Real.exp lam1 - 1)) (abs_nonneg (Real.exp lam2 - 1))
      have hm := mul_le_mul_of_nonneg_left hb hp
      linarith
    calc |ρa| * |Real.log (F y)|
        ≤ |ρa| * (m⁻¹ * |F y - 1|) := mul_le_mul_of_nonneg_left (hlog_le y) (abs_nonneg _)
      _ = |ρa| * m⁻¹ * |F y - 1| := by ring
      _ ≤ env y := mul_le_mul_of_nonneg_left hFsub (by positivity)
  have hint_Ioi :
      IntegrableOn (fun y : ℝ ↦ domainWallDensity ρa ρb y * Real.log (F y)) (Ioi 0) := by
    let env := fun y : ℝ ↦ |ρb| * m⁻¹ * ((|Real.exp (-lam1) - 1| +
        |Real.exp (-lam1) - 1| * |Real.exp (-lam2) - 1|) * cdf (gaussianReal 0 1) (-y / s1) +
        |Real.exp (-lam2) - 1| * cdf (gaussianReal 0 1) (-y / s2))
    have henv : IntegrableOn env (Ioi 0) :=
      ((h1_Ioi.const_mul _).add (h2_Ioi.const_mul _)).const_mul _
    refine henv.mono' ((measurable_domainWallDensity ρa ρb).mul (hF_meas.log)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_)
    have hnot : ¬ (y ≤ 0) := not_le.mpr hy
    rw [Real.norm_eq_abs, abs_mul, domainWallDensity_of_pos hy]
    have hFsub : |F y - 1| ≤
        (|Real.exp (-lam1) - 1| + |Real.exp (-lam1) - 1| * |Real.exp (-lam2) - 1|) *
          cdf (gaussianReal 0 1) (-y / s1) +
          |Real.exp (-lam2) - 1| * cdf (gaussianReal 0 1) (-y / s2) := by
      have hFeq : F y - 1 = (Real.exp (-lam1) - 1) * cdf (gaussianReal 0 1) (-y / s1) +
          (Real.exp (-lam2) - 1) * cdf (gaussianReal 0 1) (-y / s2) +
          (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) *
            bivariateStdGaussianCDF (-y / s1) (-y / s2) R := by
        dsimp only [F]; rw [ite_eq_right hnot]; ring
      rw [hFeq]
      have htri := abs_add_three ((Real.exp (-lam1) - 1) * cdf (gaussianReal 0 1) (-y / s1))
        ((Real.exp (-lam2) - 1) * cdf (gaussianReal 0 1) (-y / s2))
        ((Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) *
          bivariateStdGaussianCDF (-y / s1) (-y / s2) R)
      simp only [abs_mul, abs_of_nonneg (cdf_nonneg _ _),
        abs_of_nonneg (bivariateStdGaussianCDF_nonneg _ _ _)] at htri
      have hb := bivariateStdGaussianCDF_le_fst (x1 := -y / s1) (x2 := -y / s2) hR.le
      have hp := mul_nonneg (abs_nonneg (Real.exp (-lam1) - 1)) (abs_nonneg (Real.exp (-lam2) - 1))
      have hm := mul_le_mul_of_nonneg_left hb hp
      linarith
    calc |ρb| * |Real.log (F y)|
        ≤ |ρb| * (m⁻¹ * |F y - 1|) := mul_le_mul_of_nonneg_left (hlog_le y) (abs_nonneg _)
      _ = |ρb| * m⁻¹ * |F y - 1| := by ring
      _ ≤ env y := mul_le_mul_of_nonneg_left hFsub (by positivity)
  have hsq2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have harg_rew : ∀ s y : ℝ, -y / s = -√2 * (y / (√2 * s)) := fun s y ↦ by
    field_simp [hsq2]
  have hIic_eq : ∫ y in Iic (0 : ℝ), domainWallDensity ρa ρb y * Real.log (F y) =
      ρa * ∫ y in Ioi (0 : ℝ), Real.log (1 + (Real.exp lam1 - 1) / 2 *
        TauCeti.Real.erfc (y / (√2 * s1)) + (Real.exp lam2 - 1) / 2 *
        TauCeti.Real.erfc (y / (√2 * s2)) + (Real.exp lam1 - 1) * (Real.exp lam2 - 1) / 4 *
        twoTimeErfKernel R (y / (√2 * s1)) (y / (√2 * s2))) := by
    have hcongr : ∫ y in Iic (0 : ℝ), domainWallDensity ρa ρb y * Real.log (F y) =
        ρa * ∫ y in Iic (0 : ℝ),
          Real.log (1 + (Real.exp lam1 - 1) * cdf (gaussianReal 0 1) (y / s1) +
            (Real.exp lam2 - 1) * cdf (gaussianReal 0 1) (y / s2) +
            (Real.exp lam1 - 1) * (Real.exp lam2 - 1) *
              bivariateStdGaussianCDF (y / s1) (y / s2) R) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Iic fun y hy ↦ ?_
      dsimp only [F]
      rw [domainWallDensity_of_nonpos hy, ite_eq_left (mem_Iic.mp hy)]
    rw [hcongr]
    congr 1
    rw [integral_Iic_zero_eq_Ioi_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [harg_rew s1 y, harg_rew s2 y, cdf_gaussianReal_neg_sqrtTwo_mul,
      cdf_gaussianReal_neg_sqrtTwo_mul,
      show (Real.exp lam1 - 1) * (Real.exp lam2 - 1) *
        bivariateStdGaussianCDF (-√2 * (y / (√2 * s1))) (-√2 * (y / (√2 * s2))) R =
        (Real.exp lam1 - 1) * (Real.exp lam2 - 1) / 4 *
          (4 * bivariateStdGaussianCDF (-√2 * (y / (√2 * s1))) (-√2 * (y / (√2 * s2))) R) by ring,
      bivariateStdGaussianCDF_eq_integral_erf _ _ hR, ← twoTimeErfKernel_apply]
    ring_nf
  have hIoi_eq : ∫ y in Ioi (0 : ℝ), domainWallDensity ρa ρb y * Real.log (F y) =
      ρb * ∫ y in Ioi (0 : ℝ), Real.log (1 + (Real.exp (-lam1) - 1) / 2 *
        TauCeti.Real.erfc (y / (√2 * s1)) + (Real.exp (-lam2) - 1) / 2 *
        TauCeti.Real.erfc (y / (√2 * s2)) + (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) / 4 *
        twoTimeErfKernel R (y / (√2 * s1)) (y / (√2 * s2))) := by
    have hcongr : ∫ y in Ioi (0 : ℝ), domainWallDensity ρa ρb y * Real.log (F y) =
        ρb * ∫ y in Ioi (0 : ℝ),
          Real.log (1 + (Real.exp (-lam1) - 1) * cdf (gaussianReal 0 1) (-y / s1) +
            (Real.exp (-lam2) - 1) * cdf (gaussianReal 0 1) (-y / s2) +
            (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) *
              bivariateStdGaussianCDF (-y / s1) (-y / s2) R) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      have hnot : ¬ (y ≤ 0) := not_le.mpr hy
      dsimp only [F]
      rw [domainWallDensity_of_pos hy, ite_eq_right hnot]
    rw [hcongr]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [harg_rew s1 y, harg_rew s2 y, cdf_gaussianReal_neg_sqrtTwo_mul,
      cdf_gaussianReal_neg_sqrtTwo_mul,
      show (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) *
        bivariateStdGaussianCDF (-√2 * (y / (√2 * s1))) (-√2 * (y / (√2 * s2))) R =
        (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) / 4 *
          (4 * bivariateStdGaussianCDF (-√2 * (y / (√2 * s1))) (-√2 * (y / (√2 * s2))) R) by ring,
      bivariateStdGaussianCDF_eq_integral_erf _ _ hR, ← twoTimeErfKernel_apply]
    ring_nf
  rw [← intervalIntegral.integral_Iic_add_Ioi hint_Iic hint_Ioi, hIic_eq, hIoi_eq]

/-- Explicit integral formula for `\mu_{\mathrm{qu}, \mathrm{an}}(\lambda_1, \lambda_2)`
(`Supp_Mat.tex` Eq. (32)). -/
theorem twoTimeCgfQuAn_eq {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe ρa ρb : ℝ)
    (ht1 : 0 < t1) (ht12 : t1 < t2) (lam1 lam2 : ℝ) :
    twoTimeCgfQuAn D τ pe ρa ρb t1 t2 lam1 lam2 =
      ρa * (∫ y in Ioi (0 : ℝ),
        Real.log (1 +
          (Real.exp lam1 - 1) / 2 * TauCeti.Real.erfc (y / (√2 * annealedStd D τ pe t1)) +
          (Real.exp lam2 - 1) / 2 * TauCeti.Real.erfc (y / (√2 * annealedStd D τ pe t2)) +
          (Real.exp lam1 - 1) * (Real.exp lam2 - 1) / 4 *
            twoTimeAuxF D τ pe t1 t2 (y / (√2 * annealedStd D τ pe t1))
              (y / (√2 * annealedStd D τ pe t2)))) +
      ρb * (∫ y in Ioi (0 : ℝ),
        Real.log (1 +
          (Real.exp (-lam1) - 1) / 2 * TauCeti.Real.erfc (y / (√2 * annealedStd D τ pe t1)) +
          (Real.exp (-lam2) - 1) / 2 * TauCeti.Real.erfc (y / (√2 * annealedStd D τ pe t2)) +
          (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) / 4 *
            twoTimeAuxF D τ pe t1 t2 (y / (√2 * annealedStd D τ pe t1))
              (y / (√2 * annealedStd D τ pe t2)))) := by
  have ht2 := ht1.trans ht12
  have hs1 := annealedStd_pos hD hτ pe ht1
  have hs2 := annealedStd_pos hD hτ pe ht2
  have hR := abs_annealedCorrCoeff_lt_one hD hτ pe ht1 ht12
  have hgen := twoTimeCgfQu_gaussian_eq hs1 hs2 hR ρa ρb lam1 lam2
  rw [twoTimeCgfQuAn_apply]
  rw [show twoTimeAuxF D τ pe t1 t2 = twoTimeErfKernel (annealedCorrCoeff D τ pe t1 t2) from rfl,
    ← hgen]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  congr 2
  by_cases hy : y ≤ 0
  · rw [ite_eq_left hy, twoTimeAnnealedFactor_of_nonpos hy, annealedParticleFactor_of_nonpos hy,
      annealedParticleFactor_of_nonpos hy, integral_Ioi_annealedPropagator_eq_cdf hD hτ pe ht1 y,
      integral_Ioi_annealedPropagator_eq_cdf hD hτ pe ht2 y,
      integral_Ioi_twoTimeAnnealedPropagator hD hτ pe ht1 ht12 y]
    ring
  · have hy' : 0 < y := lt_of_not_ge hy
    rw [ite_eq_right hy, twoTimeAnnealedFactor_of_pos hy', annealedParticleFactor_of_pos hy',
      annealedParticleFactor_of_pos hy', integral_Iic_annealedPropagator_eq_cdf hD hτ pe ht1 y,
      integral_Iic_annealedPropagator_eq_cdf hD hτ pe ht2 y,
      integral_Iic_twoTimeAnnealedPropagator hD hτ pe ht1 ht12 y]
    ring

/-- Explicit integral formula for `\mu_{\mathrm{qu}, 0}(\lambda_1, \lambda_2)`
(`Supp_Mat.tex` line 328). -/
theorem twoTimeCgfQuZero_eq {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe ρa ρb : ℝ)
    (ht1 : 0 < t1) (ht12 : t1 < t2) (lam1 lam2 : ℝ) :
    twoTimeCgfQuZero D τ pe ρa ρb t1 t2 lam1 lam2 =
      ρa * (∫ y in Ioi (0 : ℝ),
        Real.log (1 +
          (Real.exp lam1 - 1) / 2 * TauCeti.Real.erfc (y / (√2 * quenchedStd D τ pe t1)) +
          (Real.exp lam2 - 1) / 2 * TauCeti.Real.erfc (y / (√2 * quenchedStd D τ pe t2)) +
          (Real.exp lam1 - 1) * (Real.exp lam2 - 1) / 4 *
            twoTimeQuenchedAuxF D τ pe t1 t2 (y / (√2 * quenchedStd D τ pe t1))
              (y / (√2 * quenchedStd D τ pe t2)))) +
      ρb * (∫ y in Ioi (0 : ℝ),
        Real.log (1 +
          (Real.exp (-lam1) - 1) / 2 * TauCeti.Real.erfc (y / (√2 * quenchedStd D τ pe t1)) +
          (Real.exp (-lam2) - 1) / 2 * TauCeti.Real.erfc (y / (√2 * quenchedStd D τ pe t2)) +
          (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) / 4 *
            twoTimeQuenchedAuxF D τ pe t1 t2 (y / (√2 * quenchedStd D τ pe t1))
              (y / (√2 * quenchedStd D τ pe t2)))) := by
  have ht2 := ht1.trans ht12
  have hs1 := quenchedStd_pos hD hτ pe ht1
  have hs2 := quenchedStd_pos hD hτ pe ht2
  have hR := abs_quenchedCorrCoeff_lt_one hD hτ pe ht1 ht12
  have hgen := twoTimeCgfQu_gaussian_eq hs1 hs2 hR ρa ρb lam1 lam2
  rw [twoTimeCgfQuZero_apply]
  rw [show twoTimeQuenchedAuxF D τ pe t1 t2 = twoTimeErfKernel (quenchedCorrCoeff D τ pe t1 t2)
    from rfl, ← hgen]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  congr 2
  have hmp0 : ∀ t : ℝ, meanPos τ y 0 t = y := fun t ↦ by simp [meanPos_apply]
  by_cases hy : y ≤ 0
  · rw [ite_eq_left hy, twoTimeParticleFactor_of_nonpos hy, singleParticleFactor_of_nonpos hy,
      singleParticleFactor_of_nonpos hy, integral_Ioi_quenchedPropagator_eq_cdf hD hτ pe ht1 y 0,
      integral_Ioi_quenchedPropagator_eq_cdf hD hτ pe ht2 y 0,
      integral_Ioi_twoTimeQuenchedPropagator hD hτ pe ht1 ht12 y 0, hmp0 t1, hmp0 t2]
    ring
  · have hy' : 0 < y := lt_of_not_ge hy
    rw [ite_eq_right hy, twoTimeParticleFactor_of_pos hy', singleParticleFactor_of_pos hy',
      singleParticleFactor_of_pos hy', integral_Iic_quenchedPropagator_eq_cdf hD hτ pe ht1 y 0,
      integral_Iic_quenchedPropagator_eq_cdf hD hτ pe ht2 y 0,
      integral_Iic_twoTimeQuenchedPropagator hD hτ pe ht1 ht12 y 0, hmp0 t1, hmp0 t2]
    ring

private lemma maxwellBoltzmannPDF_mul_scale {D τ pe : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe)
    (c z : ℝ) (hc : |c| = √2 * √(D * pe ^ 2 / τ)) :
    maxwellBoltzmannPDF D τ pe (c * z) * |c| = Real.exp (-z ^ 2) / √π := by
  set s0 : ℝ := √(D * pe ^ 2 / τ)
  have hs0 : 0 < s0 := Real.sqrt_pos.mpr (by positivity)
  have hsq2 : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr two_pos
  have hc_sq : c ^ 2 = 2 * s0 ^ 2 := by
    have h1 : |c| ^ 2 = (√2 * s0) ^ 2 := congr_arg (· ^ 2) hc
    rw [sq_abs, mul_pow, Real.sq_sqrt two_pos.le] at h1
    exact h1
  have hv_pos : 0 < D * pe ^ 2 / τ := by positivity
  rw [maxwellBoltzmannPDF_apply, gaussianPDFReal_def]
  dsimp only
  rw [Real.coe_toNNReal _ hv_pos.le, sub_zero, hc]
  have hden : √(2 * π * (D * pe ^ 2 / τ)) = √2 * √π * s0 := by
    rw [show 2 * π * (D * pe ^ 2 / τ) = (2 * π) * (D * pe ^ 2 / τ) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul two_pos.le]
  have hexp : -(c * z) ^ 2 / (2 * (D * pe ^ 2 / τ)) = -z ^ 2 := by
    rw [mul_pow, hc_sq, Real.sq_sqrt hv_pos.le]
    field_simp [hs0.ne']
  rw [hden, hexp]
  field_simp [hsq2.ne', hs0.ne', (Real.sqrt_pos.mpr pi_pos).ne']

/-- Explicit double-integral formula for `\mu_{\mathrm{qu}, \mathrm{qu}}(\lambda_1, \lambda_2)`
(`Supp_Mat.tex` Eqs. (30)–(31)). -/
theorem twoTimeCgfQuQu_eq {D τ pe ρa ρb t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hpe : 0 < pe) (ht1 : 0 < t1) (ht12 : t1 < t2) (lam1 lam2 : ℝ) :
    twoTimeCgfQuQu D τ pe ρa ρb t1 t2 lam1 lam2 =
      ∫ y in Ioi (0 : ℝ), ∫ z : ℝ, (Real.exp (-z ^ 2) / √π) * √2 *
        (ρa * Real.log (1 + (Real.exp lam1 - 1) / 2 *
            TauCeti.Real.erfc ((y + driftCoeff D τ pe t1 * z) / quenchedStd D τ pe t1) +
            (Real.exp lam2 - 1) / 2 *
            TauCeti.Real.erfc ((y + driftCoeff D τ pe t2 * z) / quenchedStd D τ pe t2) +
            (Real.exp lam1 - 1) * (Real.exp lam2 - 1) / 4 *
            twoTimeQuenchedI D τ pe t1 t2
              ((y + driftCoeff D τ pe t1 * z) / quenchedStd D τ pe t1)
              ((y + driftCoeff D τ pe t2 * z) / quenchedStd D τ pe t2)) +
         ρb * Real.log (1 + (Real.exp (-lam1) - 1) / 2 *
            TauCeti.Real.erfc ((y + driftCoeff D τ pe t1 * z) / quenchedStd D τ pe t1) +
            (Real.exp (-lam2) - 1) / 2 *
            TauCeti.Real.erfc ((y + driftCoeff D τ pe t2 * z) / quenchedStd D τ pe t2) +
            (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) / 4 *
            twoTimeQuenchedI D τ pe t1 t2
              ((y + driftCoeff D τ pe t1 * z) / quenchedStd D τ pe t1)
              ((y + driftCoeff D τ pe t2 * z) / quenchedStd D τ pe t2))) := by
  have ht2 := ht1.trans ht12
  have hs1 := quenchedStd_pos hD hτ pe ht1
  have hs2 := quenchedStd_pos hD hτ pe ht2
  have hR := abs_quenchedCorrCoeff_lt_one hD hτ pe ht1 ht12
  have hsq2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  let m : ℝ := Real.exp (-|lam1| - |lam2|)
  have hm_pos : 0 < m := Real.exp_pos _
  have hm_le : m ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg lam1, abs_nonneg lam2])
  have hprod_sub := integrable_prod_twoTimeQuenched_sub_one hD hτ hpe ht1 ht12 (ρa := ρa) (ρb := ρb)
    lam1 lam2
  let G : ℝ × ℝ → ℝ := fun uy ↦ maxwellBoltzmannPDF D τ pe uy.1 * (domainWallDensity ρa ρb uy.2 *
    Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 uy.2 uy.1))
  have hG_meas : Measurable G := by
    have hm_mb : Measurable (fun u : ℝ ↦ maxwellBoltzmannPDF D τ pe u) := by
      simp only [maxwellBoltzmannPDF_apply]; exact measurable_gaussianPDFReal 0 _
    exact (hm_mb.comp measurable_fst).mul
      (((measurable_domainWallDensity ρa ρb).comp measurable_snd).mul
        ((measurable_twoTimeParticleFactor hD hτ pe lam1 lam2 ht1 ht12).log))
  have hG_int : Integrable G ((volume : Measure ℝ).prod volume) := by
    refine (hprod_sub.norm.const_mul m⁻¹).mono' hG_meas.aestronglyMeasurable
      (ae_of_all _ fun ⟨u, y⟩ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (maxwellBoltzmannPDF_nonneg D τ pe u)]
    have hlog := abs_log_le_inv_mul_abs_sub_one hm_pos hm_le
      (twoTimeParticleFactor_bounds hD hτ pe ht1 ht12 lam1 lam2 y u).1
    calc maxwellBoltzmannPDF D τ pe u * (|domainWallDensity ρa ρb y| *
          |Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u)|)
        ≤ maxwellBoltzmannPDF D τ pe u * (|domainWallDensity ρa ρb y| *
            (m⁻¹ * |twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u - 1|)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog (abs_nonneg _))
              (maxwellBoltzmannPDF_nonneg D τ pe u)
      _ = m⁻¹ * (maxwellBoltzmannPDF D τ pe u *
            (|domainWallDensity ρa ρb y| *
              |twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u - 1|)) := by ring
      _ = m⁻¹ * ‖maxwellBoltzmannPDF D τ pe (u, y).1 * (domainWallDensity ρa ρb (u, y).2 *
            (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 (u, y).2 (u, y).1 - 1))‖ := by
            rw [Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_nonneg (maxwellBoltzmannPDF_nonneg D τ pe u)]
  have hG_y : Integrable (fun y : ℝ ↦ ∫ u : ℝ, G (u, y)) volume := by
    have hswap' := (integrable_prod_iff' hG_meas.aestronglyMeasurable).mp hG_int
    refine hswap'.2.mono' hG_meas.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
      (ae_of_all _ fun y ↦ norm_integral_le_integral_norm _)
  have houter_int : Integrable (fun y : ℝ ↦ domainWallDensity ρa ρb y *
      ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u)) volume := by
    refine hG_y.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [G]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ by ring)
  have hint_Iic : IntegrableOn (fun y : ℝ ↦ domainWallDensity ρa ρb y *
      ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u)) (Iic 0) :=
    houter_int.integrableOn
  have hint_Ioi : IntegrableOn (fun y : ℝ ↦ domainWallDensity ρa ρb y *
      ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u)) (Ioi 0) :=
    houter_int.integrableOn
  let s0 : ℝ := √(D * pe ^ 2 / τ)
  have hs0 : 0 < s0 := Real.sqrt_pos.mpr (by positivity)
  let logA : ℝ → ℝ → ℝ := fun y z ↦
    ρa * Real.log (1 + (Real.exp lam1 - 1) / 2 *
      TauCeti.Real.erfc ((y + driftCoeff D τ pe t1 * z) / quenchedStd D τ pe t1) +
      (Real.exp lam2 - 1) / 2 *
      TauCeti.Real.erfc ((y + driftCoeff D τ pe t2 * z) / quenchedStd D τ pe t2) +
      (Real.exp lam1 - 1) * (Real.exp lam2 - 1) / 4 *
      twoTimeQuenchedI D τ pe t1 t2
        ((y + driftCoeff D τ pe t1 * z) / quenchedStd D τ pe t1)
        ((y + driftCoeff D τ pe t2 * z) / quenchedStd D τ pe t2))
  let logB : ℝ → ℝ → ℝ := fun y z ↦
    ρb * Real.log (1 + (Real.exp (-lam1) - 1) / 2 *
      TauCeti.Real.erfc ((y + driftCoeff D τ pe t1 * z) / quenchedStd D τ pe t1) +
      (Real.exp (-lam2) - 1) / 2 *
      TauCeti.Real.erfc ((y + driftCoeff D τ pe t2 * z) / quenchedStd D τ pe t2) +
      (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) / 4 *
      twoTimeQuenchedI D τ pe t1 t2
        ((y + driftCoeff D τ pe t1 * z) / quenchedStd D τ pe t1)
        ((y + driftCoeff D τ pe t2 * z) / quenchedStd D τ pe t2))
  let w : ℝ → ℝ := fun z ↦ Real.exp (-z ^ 2) / √π
  have hs0_tau : s0 * τ = pe * √(D * τ) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    dsimp only [s0]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hτ.ne']
  have hd_vel : ∀ t : ℝ, s0 * (τ * (1 - Real.exp (-t / τ))) = driftCoeff D τ pe t := fun t ↦ by
    rw [driftCoeff_apply, ← hs0_tau]; ring
  have hlogA_eq : ∀ y : ℝ, 0 < y → ∀ z : ℝ,
      Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 (-√2 * y) (-(√2 * s0 * z))) * ρa * √2 =
        logA y z * √2 := by
    intro y hy z
    have hyn : -√2 * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsq2.le) hy.le
    rw [twoTimeParticleFactor_of_nonpos hyn, singleParticleFactor_of_nonpos hyn,
      singleParticleFactor_of_nonpos hyn, integral_Ioi_quenchedPropagator_eq_cdf hD hτ pe ht1 _ _,
      integral_Ioi_quenchedPropagator_eq_cdf hD hτ pe ht2 _ _,
      integral_Ioi_twoTimeQuenchedPropagator hD hτ pe ht1 ht12 _ _]
    have hmp_rew : ∀ t : ℝ, meanPos τ (-√2 * y) (-(√2 * s0 * z)) t / quenchedStd D τ pe t =
        -√2 * ((y + driftCoeff D τ pe t * z) / quenchedStd D τ pe t) := fun t ↦ by
      rw [meanPos_apply]
      calc (-√2 * y + -(√2 * s0 * z) * τ * (1 - Real.exp (-t / τ))) / quenchedStd D τ pe t
          = (-√2 * y - √2 * (s0 * (τ * (1 - Real.exp (-t / τ)))) * z) / quenchedStd D τ pe t := by
              ring
        _ = -√2 * ((y + driftCoeff D τ pe t * z) / quenchedStd D τ pe t) := by
              rw [hd_vel t]; ring
    rw [hmp_rew t1, hmp_rew t2, cdf_gaussianReal_neg_sqrtTwo_mul, cdf_gaussianReal_neg_sqrtTwo_mul,
      show (Real.exp lam1 - 1) * (Real.exp lam2 - 1) *
        bivariateStdGaussianCDF (-√2 * ((y + driftCoeff D τ pe t1 * z) / quenchedStd D τ pe t1))
          (-√2 * ((y + driftCoeff D τ pe t2 * z) / quenchedStd D τ pe t2))
          (quenchedCorrCoeff D τ pe t1 t2) =
        (Real.exp lam1 - 1) * (Real.exp lam2 - 1) / 4 *
          (4 * bivariateStdGaussianCDF
            (-√2 * ((y + driftCoeff D τ pe t1 * z) / quenchedStd D τ pe t1))
            (-√2 * ((y + driftCoeff D τ pe t2 * z) / quenchedStd D τ pe t2))
            (quenchedCorrCoeff D τ pe t1 t2)) by ring,
      bivariateStdGaussianCDF_eq_erfc_add_integral _ _ hR, ← twoTimeQuenchedI_apply]
    dsimp only [logA]
    ring_nf
  have hlogB_eq : ∀ y : ℝ, 0 < y → ∀ z : ℝ,
      Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 (√2 * y) (√2 * s0 * z)) * ρb * √2 =
        logB y z * √2 := by
    intro y hy z
    have hyp : 0 < √2 * y := mul_pos hsq2 hy
    rw [twoTimeParticleFactor_of_pos hyp, singleParticleFactor_of_pos hyp,
      singleParticleFactor_of_pos hyp, integral_Iic_quenchedPropagator_eq_cdf hD hτ pe ht1 _ _,
      integral_Iic_quenchedPropagator_eq_cdf hD hτ pe ht2 _ _,
      integral_Iic_twoTimeQuenchedPropagator hD hτ pe ht1 ht12 _ _]
    have hmp_rew : ∀ t : ℝ, -meanPos τ (√2 * y) (√2 * s0 * z) t / quenchedStd D τ pe t =
        -√2 * ((y + driftCoeff D τ pe t * z) / quenchedStd D τ pe t) := fun t ↦ by
      rw [meanPos_apply]
      calc -(√2 * y + √2 * s0 * z * τ * (1 - Real.exp (-t / τ))) / quenchedStd D τ pe t
          = -(√2 * y + √2 * (s0 * (τ * (1 - Real.exp (-t / τ)))) * z) / quenchedStd D τ pe t := by
              ring
        _ = -√2 * ((y + driftCoeff D τ pe t * z) / quenchedStd D τ pe t) := by
              rw [hd_vel t]; ring
    rw [hmp_rew t1, hmp_rew t2, cdf_gaussianReal_neg_sqrtTwo_mul, cdf_gaussianReal_neg_sqrtTwo_mul,
      show (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) *
        bivariateStdGaussianCDF (-√2 * ((y + driftCoeff D τ pe t1 * z) / quenchedStd D τ pe t1))
          (-√2 * ((y + driftCoeff D τ pe t2 * z) / quenchedStd D τ pe t2))
          (quenchedCorrCoeff D τ pe t1 t2) =
        (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) / 4 *
          (4 * bivariateStdGaussianCDF
            (-√2 * ((y + driftCoeff D τ pe t1 * z) / quenchedStd D τ pe t1))
            (-√2 * ((y + driftCoeff D τ pe t2 * z) / quenchedStd D τ pe t2))
            (quenchedCorrCoeff D τ pe t1 t2)) by ring,
      bivariateStdGaussianCDF_eq_erfc_add_integral _ _ hR, ← twoTimeQuenchedI_apply]
    dsimp only [logB]
    ring_nf
  have hpointA : ∀ y : ℝ, 0 < y →
      √2 * (ρa * ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 (-√2 * y) u)) =
      ∫ z : ℝ, w z * √2 * logA y z := by
    intro y hy
    have hc_abs : |-(√2 * s0)| = √2 * s0 := by
      rw [abs_neg, abs_of_pos (mul_pos hsq2 hs0)]
    have hc_abs_pos : 0 < |-(√2 * s0)| := by rw [hc_abs]; exact mul_pos hsq2 hs0
    have hcomp := Measure.integral_comp_mul_left
      (fun u : ℝ ↦ maxwellBoltzmannPDF D τ pe u *
        Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 (-√2 * y) u)) (-(√2 * s0))
    rw [abs_inv, smul_eq_mul] at hcomp
    symm at hcomp
    rw [inv_mul_eq_iff_eq_mul₀ hc_abs_pos.ne'] at hcomp
    rw [hcomp]
    calc √2 * (ρa * (|-(√2 * s0)| * ∫ z : ℝ, maxwellBoltzmannPDF D τ pe (-(√2 * s0) * z) *
          Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 (-√2 * y) (-(√2 * s0) * z))))
        = ∫ z : ℝ, √2 * (ρa * (|-(√2 * s0)| * (maxwellBoltzmannPDF D τ pe (-(√2 * s0) * z) *
            Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 (-√2 * y)
              (-(√2 * s0) * z))))) := by
            rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      _ = ∫ z : ℝ, w z * √2 * logA y z := by
            refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
            have hmb := maxwellBoltzmannPDF_mul_scale hD hτ hpe (-(√2 * s0)) z hc_abs
            have hl := hlogA_eq y hy z
            have harg : -(√2 * s0) * z = -(√2 * s0 * z) := by ring
            calc √2 * (ρa * (|-(√2 * s0)| * (maxwellBoltzmannPDF D τ pe (-(√2 * s0) * z) *
                  Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 (-√2 * y)
                    (-(√2 * s0) * z)))))
                = (maxwellBoltzmannPDF D τ pe (-(√2 * s0) * z) * |-(√2 * s0)|) *
                    (Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 (-√2 * y)
                      (-(√2 * s0 * z))) * ρa * √2) := by rw [harg]; ring
              _ = w z * (logA y z * √2) := by rw [hmb, hl]
              _ = w z * √2 * logA y z := by ring
  have hpointB : ∀ y : ℝ, 0 < y →
      √2 * (ρb * ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 (√2 * y) u)) =
      ∫ z : ℝ, w z * √2 * logB y z := by
    intro y hy
    have hc_abs : |√2 * s0| = √2 * s0 := abs_of_pos (mul_pos hsq2 hs0)
    have hcomp := Measure.integral_comp_mul_left
      (fun u : ℝ ↦ maxwellBoltzmannPDF D τ pe u *
        Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 (√2 * y) u)) (√2 * s0)
    rw [abs_inv, smul_eq_mul] at hcomp
    symm at hcomp
    rw [inv_mul_eq_iff_eq_mul₀ (by positivity)] at hcomp
    rw [hcomp]
    calc √2 * (ρb * (|√2 * s0| * ∫ z : ℝ, maxwellBoltzmannPDF D τ pe (√2 * s0 * z) *
          Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 (√2 * y) (√2 * s0 * z))))
        = ∫ z : ℝ, √2 * (ρb * (|√2 * s0| * (maxwellBoltzmannPDF D τ pe (√2 * s0 * z) *
            Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 (√2 * y) (√2 * s0 * z))))) := by
            rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      _ = ∫ z : ℝ, w z * √2 * logB y z := by
            refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
            have hmb := maxwellBoltzmannPDF_mul_scale hD hτ hpe (√2 * s0) z hc_abs
            have hl := hlogB_eq y hy z
            calc √2 * (ρb * (|√2 * s0| * (maxwellBoltzmannPDF D τ pe (√2 * s0 * z) *
                  Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 (√2 * y)
                    (√2 * s0 * z)))))
                = (maxwellBoltzmannPDF D τ pe (√2 * s0 * z) * |√2 * s0|) *
                    (Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 (√2 * y)
                      (√2 * s0 * z)) * ρb * √2) := by ring
              _ = w z * (logB y z * √2) := by rw [hmb, hl]
              _ = w z * √2 * logB y z := by ring
  have hmeas_inner_u : Measurable (fun y : ℝ ↦ ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
      Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u)) := by
    have hm_mb : Measurable (fun u : ℝ ↦ maxwellBoltzmannPDF D τ pe u) := by
      rw [funext (maxwellBoltzmannPDF_apply D τ pe)]; exact measurable_gaussianPDFReal 0 _
    exact (((hm_mb.comp measurable_fst).mul
      (measurable_twoTimeParticleFactor hD hτ pe lam1 lam2 ht1
        ht12).log).stronglyMeasurable.integral_prod_left).measurable
  have hint_A_Ioi : IntegrableOn (fun y : ℝ ↦ ∫ z : ℝ, w z * √2 * logA y z) (Ioi 0) := by
    have hi_Iic_a : IntegrableOn (fun y : ℝ ↦ ρa * ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u)) (Iic 0) :=
      hint_Iic.congr_fun (fun y hy ↦ by dsimp only; rw [domainWallDensity_of_nonpos hy])
        measurableSet_Iic
    have hi_neg : IntegrableOn (fun y : ℝ ↦ ρa * ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 (-y) u)) (Ioi 0) :=
      integrableOn_Ioi_neg_of_Iic hi_Iic_a
    have hi_scaled : IntegrableOn (fun y : ℝ ↦ √2 * (ρa * ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 (-√2 * y) u))) (Ioi 0) := by
      have hsc : IntegrableOn (fun y : ℝ ↦ √2 * (ρa * ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
          Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 (-(√2 * y)) u))) (Ioi 0) :=
        ((integrableOn_Ioi_comp_mul hsq2 _).mp hi_neg).const_mul √2
      exact hsc.congr_fun (fun y _ ↦ by rw [neg_mul]) measurableSet_Ioi
    exact hi_scaled.congr_fun (fun y hy ↦ hpointA y hy) measurableSet_Ioi
  have hint_B_Ioi : IntegrableOn (fun y : ℝ ↦ ∫ z : ℝ, w z * √2 * logB y z) (Ioi 0) := by
    have hi_Ioi_b : IntegrableOn (fun y : ℝ ↦ ρb * ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u)) (Ioi 0) :=
      hint_Ioi.congr_fun (fun y hy ↦ by dsimp only; rw [domainWallDensity_of_pos hy])
        measurableSet_Ioi
    have hi_scaled : IntegrableOn (fun y : ℝ ↦ √2 * (ρb * ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 (√2 * y) u))) (Ioi 0) :=
      ((integrableOn_Ioi_comp_mul hsq2 _).mp hi_Ioi_b).const_mul √2
    exact hi_scaled.congr_fun (fun y hy ↦ hpointB y hy) measurableSet_Ioi
  have hIic_eq : ∫ y in Iic (0 : ℝ), domainWallDensity ρa ρb y *
      ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u) =
      ∫ y in Ioi (0 : ℝ), ∫ z : ℝ, w z * √2 * logA y z := by
    have hcongr : ∫ y in Iic (0 : ℝ), domainWallDensity ρa ρb y *
        ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
          Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u) =
        ∫ y in Iic (0 : ℝ), ρa * ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
          Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u) :=
      setIntegral_congr_fun measurableSet_Iic fun y hy ↦ by
        rw [domainWallDensity_of_nonpos hy]
    rw [hcongr, integral_Iic_zero_eq_Ioi_neg, integral_Ioi_comp_mul hsq2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [← neg_mul]
    exact hpointA y hy
  have hIoi_eq : ∫ y in Ioi (0 : ℝ), domainWallDensity ρa ρb y *
      ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u) =
      ∫ y in Ioi (0 : ℝ), ∫ z : ℝ, w z * √2 * logB y z := by
    have hcongr : ∫ y in Ioi (0 : ℝ), domainWallDensity ρa ρb y *
        ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
          Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u) =
        ∫ y in Ioi (0 : ℝ), ρb * ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
          Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u) :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
        rw [domainWallDensity_of_pos hy]
    rw [hcongr, integral_Ioi_comp_mul hsq2, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ hpointB y hy
  have hw_int : Integrable w volume := by
    simpa [w] using (integrable_exp_neg_mul_sq one_pos).div_const (√π)
  have hinner_add : ∀ y : ℝ, 0 < y →
      (∫ z : ℝ, w z * √2 * logA y z) + (∫ z : ℝ, w z * √2 * logB y z) =
      ∫ z : ℝ, (Real.exp (-z ^ 2) / √π) * √2 * (logA y z + logB y z) := by
    intro y hy
    have hlog_bnd : ∀ y0 u0 : ℝ,
        |Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y0 u0)| ≤ |lam1| + |lam2| := by
      intro y0 u0
      have hb := twoTimeParticleFactor_bounds hD hτ pe ht1 ht12 lam1 lam2 y0 u0
      rw [abs_le]
      constructor
      · have h1 := Real.log_le_log (Real.exp_pos _) hb.1
        rw [Real.log_exp] at h1
        linarith
      · have h2 := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hb.1) hb.2
        rw [Real.log_exp] at h2
        exact h2
    have hmeasA : Measurable (fun z : ℝ ↦ logA y z) := by
      have hm_arg : Measurable (fun z : ℝ ↦ -(√2 * s0 * z)) :=
        ((measurable_const.mul measurable_const).mul measurable_id).neg
      have hfn : (fun z : ℝ ↦ logA y z) = fun z : ℝ ↦
          Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 (-√2 * y) (-(√2 * s0 * z))) *
            ρa :=
        funext fun z ↦ (mul_right_cancel₀ hsq2.ne' (hlogA_eq y hy z)).symm
      rw [hfn]
      exact (((measurable_twoTimeParticleFactor hD hτ pe lam1 lam2 ht1 ht12).comp
        (hm_arg.prodMk measurable_const)).log).mul_const ρa
    have hmeasB : Measurable (fun z : ℝ ↦ logB y z) := by
      have hm_arg : Measurable (fun z : ℝ ↦ √2 * s0 * z) :=
        (measurable_const.mul measurable_const).mul measurable_id
      have hfn : (fun z : ℝ ↦ logB y z) = fun z : ℝ ↦
          Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 (√2 * y) (√2 * s0 * z)) * ρb :=
        funext fun z ↦ (mul_right_cancel₀ hsq2.ne' (hlogB_eq y hy z)).symm
      rw [hfn]
      exact (((measurable_twoTimeParticleFactor hD hτ pe lam1 lam2 ht1 ht12).comp
        (hm_arg.prodMk measurable_const)).log).mul_const ρb
    have hw_meas : Measurable w :=
      (Real.continuous_exp.comp (continuous_id.pow 2).neg).measurable.div_const √π
    have hpA : Integrable (fun z : ℝ ↦ w z * √2 * logA y z) volume := by
      refine ((hw_int.const_mul √2).const_mul (|ρa| * (|lam1| + |lam2|))).mono'
        (((hw_meas.mul measurable_const).mul hmeasA).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      have hl : |logA y z| ≤ |ρa| * (|lam1| + |lam2|) := by
        have heq := mul_right_cancel₀ hsq2.ne' (hlogA_eq y hy z)
        rw [← heq, abs_mul, mul_comm _ |ρa|]
        exact mul_le_mul_of_nonneg_left (hlog_bnd _ _) (abs_nonneg _)
      have hw_nn : 0 ≤ w z := by dsimp [w]; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw_nn, abs_of_nonneg hsq2.le]
      calc w z * √2 * |logA y z| ≤ w z * √2 * (|ρa| * (|lam1| + |lam2|)) := by gcongr
        _ = |ρa| * (|lam1| + |lam2|) * (√2 * w z) := by ring
    have hpB : Integrable (fun z : ℝ ↦ w z * √2 * logB y z) volume := by
      refine ((hw_int.const_mul √2).const_mul (|ρb| * (|lam1| + |lam2|))).mono'
        (((hw_meas.mul measurable_const).mul hmeasB).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      have hl : |logB y z| ≤ |ρb| * (|lam1| + |lam2|) := by
        have heq := mul_right_cancel₀ hsq2.ne' (hlogB_eq y hy z)
        rw [← heq, abs_mul, mul_comm _ |ρb|]
        exact mul_le_mul_of_nonneg_left (hlog_bnd _ _) (abs_nonneg _)
      have hw_nn : 0 ≤ w z := by dsimp [w]; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw_nn, abs_of_nonneg hsq2.le]
      calc w z * √2 * |logB y z| ≤ w z * √2 * (|ρb| * (|lam1| + |lam2|)) := by gcongr
        _ = |ρb| * (|lam1| + |lam2|) * (√2 * w z) := by ring
    rw [← integral_add hpA hpB]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [w]
    ring
  rw [twoTimeCgfQuQu_apply, ← intervalIntegral.integral_Iic_add_Ioi hint_Iic hint_Ioi,
    hIic_eq, hIoi_eq, ← integral_add hint_A_Ioi hint_B_Ioi]
  exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ hinner_add y hy

end QuenchedTwoTimeCGFs

end Papers.arxiv_2608_25916
