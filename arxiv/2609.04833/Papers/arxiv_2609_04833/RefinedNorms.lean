module
/- Source paper attribution (adapted work):
Authors: Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, and Mengmeng Zhou.
Title: Norm of the generalized Hilbert operator on weighted Bergman spaces.
Source: arXiv:2609.04833v1, https://arxiv.org/abs/2609.04833v1.
Copyright (c) 2026 Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, and Mengmeng Zhou.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode).
Distributed WITHOUT WARRANTY OF ANY KIND (CC BY 4.0 Section 5).
Modifications: Adapted and formalized in Lean 4 by Formal Papers; no endorsement by the original
authors is implied. -/

public import Papers.arxiv_2609_04833.ExactNorms
public import Papers.arxiv_2609_04833.SmallExponentNorms
import PaperLib.Analysis.Complex.DiskSpace.BergmanDensity
import PaperLib.Analysis.SpecialFunctions.BetaBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Refined Norm Characterizations of $\mathcal{H}_b$ on $A_1^p(\mathbb{D})$ and $A_0^p(\mathbb{D})$

Formalizes the refined $\alpha = 1$ norm characterization (Proposition 3.1, `\label{pro5.1}`) and
the sharp horocycle-radius $\alpha = 0$ norm characterization repairing Proposition 3.2
(`\label{pro5..11}`) from Section 3, lines 1431--1505 of
`GeneralizedhilbertOperators+20260802.tex`
(`arXiv:2609.04833`, staged `2026-09-04` source), re-exporting `SmallExponentNorms`
(`thm_3_4_iii_divergent_witness`, Theorem 3.4 `\label{thm3.8}`, and outer-integral
convergence/divergence witnesses):

* `Papers.«arxiv-2609.04833».norm_genHilbertCLM_alpha_one_eq_beta_of_refined`: Proposition 3.1 on
  $A_1^p(\mathbb{D})$ under integrability of the two outer integrals on $(0, 1)$.
* `Papers.«arxiv-2609.04833».weightedBergmanNorm_rpow_genHilbertSliceCLM_zero_le_radial_sharp`,
  `Papers.«arxiv-2609.04833».radSliceGap`, `Papers.«arxiv-2609.04833».radSliceQuad`,
  `Papers.«arxiv-2609.04833».radSliceGap_crossing_of_lt_two_add_sqrt_two`,
  `Papers.«arxiv-2609.04833».radSliceGap_nonpos_of_quad_nonneg`,
  `Papers.«arxiv-2609.04833».norm_genHilbertCLM_alpha_zero_eq_beta_of_lt_two_add_sqrt_two`,
  `Papers.«arxiv-2609.04833».norm_genHilbertCLM_alpha_zero_eq_beta_of_quad_nonneg`: sharp
  horocycle-radius ($|z| > s / (2 - s)$ on $D_s$) slice bound and callback-free exact norm
  criteria on $A_0^p(\mathbb{D})$.
* `Papers.«arxiv-2609.04833».radSliceGap_zero_seven_halves_nonpos`,
  `Papers.«arxiv-2609.04833».norm_genHilbertCLM_zero_seven_halves_eq_beta`: unconditional
  sub-threshold verification at $b = 0, p = 7 / 2 < 2 + \sqrt{3} = p_0$.

## Formalization notes

1. **Proposition 3.1 (`\label{pro5.1}`, `arXiv:2609.04833`, lines 1433--1442)**: requires
   integrability of both outer $s$-integrals on $(0, 1)$, which holds for
   $p > (3 + \sqrt{3}) / 2$ (`integrableOn_prop_3_10_of_gt`) and fails at $b = 1, p = 2$
   (`prop_3_10_divergent_witness`).
2. **Proposition 3.2 (`\label{pro5..11}`, `arXiv:2609.04833`, lines 1496--1505)**: the printed
   $\alpha = 0$ integral condition carries over $\alpha = 1$ exponents (see
   `prop_3_11_divergent_first_integral`, `prop_3_11_convergent_slice_counterexample`, and
   Lemma 2.8 `\label{l28}` in `KernelLemmas.lean`); replacing $s^2$ by the exact horocycle inner
   radius $s / (2 - s)$ of $D_s$ yields
   `norm_genHilbertCLM_alpha_zero_eq_beta_of_lt_two_add_sqrt_two` and
   `norm_genHilbertCLM_alpha_zero_eq_beta_of_quad_nonneg`.
-/
@[expose] public section
noncomputable section
open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2609_04833

/-- Scoped `Fact` witness for `(1 : ℝ) ≤ 7 / 2`. -/
scoped instance instFactOneLeSevenHalves : Fact ((1 : ℝ) ≤ 7 / 2) := ⟨by norm_num⟩

section AnnulusAndFubiniHelpers
private lemma integral_Ioo_zero_one_eq_rn (f : ℝ → ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, f x = ∫ x in (0 : ℝ)..1, f x := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]

private lemma integrableOn_Ioo_rpow_sub_one_rn {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun s : ℝ ↦ s ^ (u - 1) * (1 - s) ^ (v - 1)) (Ioo (0 : ℝ) 1) volume :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hu hv ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩)

private lemma beta_two_five_halves_rn : beta (1 + (1 : ℝ)) (2 + (1 : ℝ) / 2) = 4 / 35 := by
  have hG52 : Real.Gamma (5 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [beta, show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num,
    show (2 : ℝ) + 5 / 2 = 7 / 2 + 1 by norm_num, Real.Gamma_two,
    Real.Gamma_add_one (by norm_num), show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num)]
  field_simp [hG52]; norm_num

private lemma polar_annulus_integral {p α r₀ M : ℝ} [Fact (1 ≤ p)]
    (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hM : 0 ≤ M) {W : ℝ → ℝ} (hW_cont : ContinuousOn W (Ioo r₀ 1))
    (hW_nn : ∀ r ∈ Ioo r₀ 1, 0 ≤ W r) (hW_bd : ∀ r ∈ Ioo r₀ 1, W r ≤ M * (1 - r ^ 2) ^ α)
    (f : DiskWeightedBergmanSpace p α) :
    let A : Set ℂ := {z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < 1}
    Integrable (A.indicator fun z ↦ W ‖z‖ * ‖f z‖ ^ p) diskAreaMeasure ∧
      ∫ z, (A.indicator fun z ↦ W ‖z‖ * ‖f z‖ ^ p) z ∂diskAreaMeasure =
        ∫ r in Ioo r₀ 1, radialCircleMean p f r * (r * W r) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  let A : Set ℂ := {z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < 1}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let g : ℂ → ℝ := A.indicator fun z ↦ W ‖z‖ * ‖f z‖ ^ p
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ indicator_nonneg
    (fun w hw ↦ mul_nonneg (hW_nn ‖w‖ hw) (Real.rpow_nonneg (norm_nonneg _) _)) z
  have hcont_A : ContinuousOn (fun z : ℂ ↦ W ‖z‖ * ‖f z‖ ^ p) A :=
    (hW_cont.comp continuous_norm.continuousOn fun _ hz ↦ hz).mul
      ((f.continuousOn.mono fun _ (hz : _ ∈ A) ↦ mem_ball_zero_iff.mpr hz.2).norm.rpow_const
        fun _ _ ↦ Or.inr hp0.le)
  have hmeas_g : AEStronglyMeasurable g diskAreaMeasure := by
    rw [diskAreaMeasure_def]
    exact (((aestronglyMeasurable_indicator_iff hA_open.measurableSet).mpr
      (hcont_A.aestronglyMeasurable (μ := volume) hA_open.measurableSet)).mono_measure
      Measure.restrict_le_self).smul_measure _
  have hdom : Integrable (fun z : ℂ ↦ M * ((1 - ‖z‖ ^ 2) ^ α * ‖f z‖ ^ p)) diskAreaMeasure :=
    ((integrable_weightedDiskAreaMeasure_iff.mp f.integrable_norm_rpow).congr
      (ae_mem_ball_diskAreaMeasure.mono fun _ _ ↦ rfl)).const_mul M
  have hg_int : Integrable g diskAreaMeasure := hdom.mono' hmeas_g
    (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
      rw [Real.norm_of_nonneg (hg_nn z)]; dsimp only [g]
      by_cases hzA : z ∈ A
      · rw [indicator_of_mem hzA]
        exact (mul_le_mul_of_nonneg_right (hW_bd ‖z‖ hzA)
          (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq (by ring)
      · rw [indicator_of_notMem hzA]
        exact mul_nonneg hM (mul_nonneg (Real.rpow_nonneg
          (by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]) _)
          (Real.rpow_nonneg (norm_nonneg _) _)))
  refine ⟨hg_int, ?_⟩
  rw [integral_diskAreaMeasure_eq_integral_circleAverage_real hg_int]
  have hcongr : ∀ r ∈ Ioo (0 : ℝ) 1, 2 * r * Real.circleAverage g 0 r =
      (Ioo r₀ 1).indicator (fun r ↦ radialCircleMean p f r * (r * W r)) r := fun r hr ↦ by
    by_cases hrs : r₀ < r
    · rw [indicator_of_mem (show r ∈ Ioo r₀ 1 from ⟨hrs, hr.2⟩)]
      have havg : Real.circleAverage g 0 r = W r * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := by
        rw [← smul_eq_mul, ← Real.circleAverage_smul]
        refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
        have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr.1] using hw
        dsimp only [g, Pi.smul_apply, smul_eq_mul]
        rw [indicator_of_mem (show w ∈ A from ⟨by rwa [hwn], by rw [hwn]; exact hr.2⟩), hwn]
      rw [havg, radialCircleMean_def]; ring
    · rw [indicator_of_notMem (fun h : r ∈ Ioo r₀ 1 ↦ hrs h.1)]
      have havg0 : Real.circleAverage g 0 r = Real.circleAverage (fun _ ↦ (0 : ℝ)) 0 r :=
        Real.circleAverage_congr_sphere fun w hw ↦ by
          have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr.1] using hw
          dsimp only [g]
          rw [indicator_of_notMem (fun hwA : w ∈ A ↦ hrs (by have h1 := hwA.1; rwa [hwn] at h1))]
      rw [havg0, Real.circleAverage_const, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr (Ioo_subset_Ioo_left hr₀.1.le)]

private lemma swap_Ioo_curve {g h : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    (hg0 : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ g s) (hh0 : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ h r)
    (hh1 : ∀ r ∈ Ioo (0 : ℝ) 1, h r ≤ 1)
    (hiff : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) 1, g s < r ↔ s < h r)
    (hK : Integrable (Function.uncurry fun s r : ℝ ↦ if g s < r then H s r else 0)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))) :
    IntegrableOn (fun s ↦ ∫ r in Ioo (g s) 1, H s r) (Ioo 0 1) volume ∧
      IntegrableOn (fun r ↦ ∫ s in (0 : ℝ)..(h r), H s r) (Ioo 0 1) volume ∧
      ∫ s in Ioo (0 : ℝ) 1, ∫ r in Ioo (g s) 1, H s r =
        ∫ r in Ioo (0 : ℝ) 1, ∫ s in (0 : ℝ)..(h r), H s r := by
  let K (s r : ℝ) := if g s < r then H s r else 0
  have hL : ∀ s ∈ Ioo (0 : ℝ) 1, (∫ r in Ioo (0 : ℝ) 1, K s r) = ∫ r in Ioo (g s) 1, H s r :=
    fun s hs ↦ by
      trans ∫ r in Ioo (0 : ℝ) 1, (Ioo (g s) 1).indicator (H s) r
      · exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
          dsimp only [K]; split_ifs with hlt
          · rw [indicator_of_mem (⟨hlt, hr.2⟩ : r ∈ Ioo (g s) 1)]
          · rw [indicator_of_notMem fun hr' : r ∈ Ioo (g s) 1 ↦ hlt hr'.1]
      · rw [setIntegral_indicator measurableSet_Ioo,
          inter_eq_right.mpr (Ioo_subset_Ioo_left (hg0 s hs))]
  have hR : ∀ r ∈ Ioo (0 : ℝ) 1,
      (∫ s in Ioo (0 : ℝ) 1, K s r) = ∫ s in (0 : ℝ)..(h r), H s r := fun r hr ↦ by
    trans ∫ s in Ioo (0 : ℝ) 1, (Ioo 0 (h r)).indicator (fun s ↦ H s r) s
    · refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      dsimp only [K]; split_ifs with hlt
      · rw [indicator_of_mem (⟨hs.1, (hiff s hs r hr).mp hlt⟩ : s ∈ Ioo 0 (h r))]
      · rw [indicator_of_notMem fun hs' : s ∈ Ioo 0 (h r) ↦ hlt ((hiff s hs r hr).mpr hs'.2)]
    · rw [setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo_right (hh1 r hr)),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hh0 r hr)]
  exact ⟨IntegrableOn.congr_fun hK.integral_prod_left hL measurableSet_Ioo,
    IntegrableOn.congr_fun hK.integral_prod_right hR measurableSet_Ioo,
    (setIntegral_congr_fun measurableSet_Ioo hL).symm.trans
      ((integral_integral_swap hK).trans (setIntegral_congr_fun measurableSet_Ioo hR))⟩

private lemma tonelli_Ioo_curve {g : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    (hg0 : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ g s)
    (hmeas : Measurable (Function.uncurry fun s r : ℝ ↦ if g s < r then H s r else 0))
    (hnn : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (g s) 1, 0 ≤ H s r)
    (hr_int : ∀ s ∈ Ioo (0 : ℝ) 1, IntegrableOn (H s) (Ioo (g s) 1) volume)
    (hs_int : IntegrableOn (fun s ↦ ∫ r in Ioo (g s) 1, H s r) (Ioo (0 : ℝ) 1) volume) :
    Integrable (Function.uncurry fun s r : ℝ ↦ if g s < r then H s r else 0)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let K (s r : ℝ) := if g s < r then H s r else 0
  have hprod_ae : ∀ᵐ q ∂(μ.prod μ), q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 := by
    rw [show μ.prod μ = (volume.prod volume).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) from
      Measure.prod_restrict (Ioo 0 1) (Ioo 0 1)]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hK_nn : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → q.2 ∈ Ioo (0 : ℝ) 1 → 0 ≤ K q.1 q.2 :=
    fun q h1 h2 ↦ by
      dsimp only [K]; split_ifs with hlt
      · exact hnn q.1 h1 q.2 ⟨hlt, h2.2⟩
      · exact le_rfl
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr_ae (hprod_ae.mono fun q hq ↦ by
    rw [Function.uncurry_apply_pair, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hK_nn q hq.1 hq.2)])]
  change ∫⁻ q, ENNReal.ofReal (Function.uncurry K q) ∂(μ.prod μ) < ∞
  rw [lintegral_prod _ hmeas.ennreal_ofReal.aemeasurable]; simp_rw [Function.uncurry_apply_pair]
  rw [show ∫⁻ s, ∫⁻ r, ENNReal.ofReal (K s r) ∂μ ∂μ =
      ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (∫ r in Ioo (g s) 1, H s r) from
      setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [setLIntegral_congr_fun measurableSet_Ioo (fun r hr ↦ by
          dsimp only [K]; split_ifs with hlt
          · rw [indicator_of_mem (⟨hlt, hr.2⟩ : r ∈ Ioo (g s) 1)]
          · rw [ENNReal.ofReal_zero, indicator_of_notMem fun hr' : r ∈ Ioo (g s) 1 ↦ hlt hr'.1] :
          EqOn _ ((Ioo (g s) 1).indicator fun r ↦ ENNReal.ofReal (H s r)) (Ioo 0 1)),
          setLIntegral_indicator measurableSet_Ioo,
          inter_eq_left.mpr (Ioo_subset_Ioo_left (hg0 s hs)),
          ← ofReal_integral_eq_lintegral_ofReal (hr_int s hs)
            ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ hnn s hs r hr)],
    ← ofReal_integral_eq_lintegral_ofReal hs_int ((ae_restrict_mem measurableSet_Ioo).mono
      fun s hs ↦ setIntegral_nonneg measurableSet_Ioo fun r hr ↦ hnn s hs r hr)]
  exact ENNReal.ofReal_lt_top
end AnnulusAndFubiniHelpers

/-! ### 1. Refined $\alpha = 1$ Norm Characterization (Proposition 3.1) -/

section Proposition310
private lemma one_sub_sq_sub_le_two_mul_refined {s r : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hr : r ∈ Ioo (s ^ 2) 1) :
    0 < r - s * r ^ (1 / 2 : ℝ) * (1 - r ^ (1 / 2 : ℝ)) / (1 - s) ∧
      1 - r ^ 2 - (1 - r) ^ 2 / (1 - s) ≤
        2 * (1 - r) * (r - s * r ^ (1 / 2 : ℝ) * (1 - r ^ (1 / 2 : ℝ)) / (1 - s)) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hr0 : 0 < r := (sq_pos_of_pos hs.1).trans hr.1
  let u : ℝ := r ^ (1 / 2 : ℝ)
  have hu_sqrt : u = Real.sqrt r := (Real.sqrt_eq_rpow r).symm
  have hu_sq : u ^ 2 = r := by rw [hu_sqrt, Real.sq_sqrt hr0.le]
  have hsu : s < u := by
    rw [hu_sqrt, ← Real.sqrt_sq hs.1.le]; exact Real.sqrt_lt_sqrt (sq_nonneg s) hr.1
  refine ⟨?_, ?_⟩
  · have hpos : 0 < u * (u - s) / (1 - s) :=
      div_pos (mul_pos (hs.1.trans hsu) (sub_pos.mpr hsu)) h1s
    rwa [show u * (u - s) / (1 - s) = u ^ 2 - s * u * (1 - u) / (1 - s) by
      field_simp [h1s.ne']; ring, hu_sq] at hpos
  · have hdiff : 2 * (1 - r) * (r - s * u * (1 - u) / (1 - s)) -
        (1 - r ^ 2 - (1 - r) ^ 2 / (1 - s)) = (1 - r) * s * (1 - u) ^ 2 / (1 - s) := by
      rw [← hu_sq]; field_simp [h1s.ne']; ring
    linarith [div_nonneg (mul_nonneg (mul_nonneg (sub_pos.mpr hr.2).le hs.1.le) (sq_nonneg (1 - u)))
      h1s.le]

private lemma sliceNorm_rpow_alpha_one_le_refined {b p s : ℝ} [Fact (1 ≤ p)]
    (hs : s ∈ Ioo (0 : ℝ) 1) (f : DiskWeightedBergmanSpace p 1) :
    weightedBergmanNorm p 1 (genHilbertSliceCLM b p 1 hs f) ^ p ≤
      2 ^ (1 : ℝ) * (1 + 1) * betaKernel b p 1 s ^ p *
        ∫ r in Ioo (s ^ 2) 1, radialCircleMean p f r *
          (r ^ (p - 5) * (1 - r) *
            (r - s * r ^ (1 / 2 : ℝ) * (1 - r ^ (1 / 2 : ℝ)) / (1 - s))) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs.1
  have hs2_lt : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
  let W : ℝ → ℝ := fun r ↦
    r ^ (p - 6) * (2 * (1 - r) * (r - s * r ^ (1 / 2 : ℝ) * (1 - r ^ (1 / 2 : ℝ)) / (1 - s)))
  let C : ℝ := 2 * max 1 ((s ^ 2) ^ (p - 5))
  have hW_cont : ContinuousOn W (Ioo (s ^ 2) 1) :=
    (continuousOn_id.rpow_const fun r (hr : r ∈ Ioo (s ^ 2) 1) ↦
      Or.inl (hs2.trans hr.1).ne').mul ((continuousOn_const.mul
        (continuousOn_const.sub continuousOn_id)).mul (continuousOn_id.sub
          (((continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num))).mul
            (continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ ↦
              Or.inr (by norm_num)))).div_const (1 - s))))
  have hW_nn : ∀ r ∈ Ioo (s ^ 2) 1, 0 ≤ W r := fun r hr ↦
    mul_nonneg (Real.rpow_nonneg (hs2.trans hr.1).le _)
      (mul_nonneg (mul_nonneg zero_le_two (sub_pos.mpr hr.2).le)
        (one_sub_sq_sub_le_two_mul_refined hs hr).1.le)
  have hW_bd : ∀ r ∈ Ioo (s ^ 2) 1, W r ≤ C * (1 - r ^ 2) ^ (1 : ℝ) := fun r hr ↦ by
    have hr0 : 0 < r := hs2.trans hr.1
    have hsub_le : r - s * r ^ (1 / 2 : ℝ) * (1 - r ^ (1 / 2 : ℝ)) / (1 - s) ≤ r :=
      sub_le_self _ (div_nonneg (mul_nonneg (mul_nonneg hs.1.le (Real.rpow_nonneg hr0.le _))
        (sub_nonneg.mpr (Real.rpow_le_one hr0.le hr.2.le (by norm_num)))) (sub_pos.mpr hs.2).le)
    have hrpow_bd : r ^ (p - 5) ≤ max 1 ((s ^ 2) ^ (p - 5)) := by
      rcases le_or_gt 0 (p - 5) with hexp | hexp
      · exact (Real.rpow_le_one hr0.le hr.2.le hexp).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hs2 hr.1.le hexp.le).trans (le_max_right _ _)
    have hr_p : r ^ (p - 6) * r = r ^ (p - 5) := by
      rw [← Real.rpow_add_one hr0.ne']; congr 1; ring
    have h1r2 : 1 - r ≤ (1 - r ^ 2) ^ (1 : ℝ) := by rw [Real.rpow_one]; nlinarith [hr.2]
    calc W r ≤ r ^ (p - 6) * (2 * (1 - r) * r) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub_le (by linarith [hr.2]))
            (Real.rpow_nonneg hr0.le _)
      _ = 2 * (r ^ (p - 5) * (1 - r)) := by rw [← hr_p]; ring
      _ ≤ C * (1 - r ^ 2) ^ (1 : ℝ) := (mul_le_mul_of_nonneg_left
          (mul_le_mul hrpow_bd h1r2 (sub_pos.mpr hr.2).le
            (le_max_of_le_left zero_le_one)) zero_le_two).trans_eq (by dsimp [C]; ring)
  obtain ⟨hg_int, hpolar⟩ := polar_annulus_integral (α := 1) ⟨hs2, hs2_lt⟩
    (mul_nonneg zero_le_two (le_max_of_le_left zero_le_one)) hW_cont hW_nn hW_bd f
  let A : Set ℂ := {z : ℂ | s ^ 2 < ‖z‖ ∧ ‖z‖ < 1}
  have hDs_le : ∫ z in ball (sliceImageCenter s : ℂ) (sliceImageRadius s),
        ‖z‖ ^ (p - 4 - 2 * (1 : ℝ)) * ‖f z‖ ^ p *
          ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
            sliceImageRadius s) ^ (1 : ℝ) ∂diskAreaMeasure ≤
      ∫ z, (A.indicator fun z ↦ W ‖z‖ * ‖f z‖ ^ p) z ∂diskAreaMeasure := by
    refine (setIntegral_mono_on (integrableOn_sliceImage_factored hs f) hg_int.integrableOn
      isOpen_ball.measurableSet fun z hz ↦ ?_).trans (setIntegral_le_integral hg_int
      (Eventually.of_forall fun z ↦ indicator_nonneg
        (fun x hzA ↦ mul_nonneg (hW_nn ‖x‖ hzA) (Real.rpow_nonneg (norm_nonneg _) _)) z))
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (mem_ball_zero_of_mem_sliceImage hs hz)
    have hzs2 : s ^ 2 < ‖z‖ := sq_lt_norm_of_mem_sliceImage hs hz
    rw [indicator_of_mem (show z ∈ A from ⟨hzs2, hz1⟩), Real.rpow_one,
      show p - 4 - 2 * (1 : ℝ) = p - 6 by ring]
    exact (mul_le_mul_of_nonneg_left ((sliceImage_sq_diff_div_le_one_sub_sq_sub hs z).trans
      (one_sub_sq_sub_le_two_mul_refined hs ⟨hzs2, hz1⟩).2)
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _))).trans_eq (by dsimp [W]; ring)
  rw [weightedBergmanNorm_rpow_genHilbertSliceCLM_eq_factored b hs f, div_eq_mul_inv,
    inv_s_one_sub_eq_betaKernel_rpow hs hp0]
  refine (mul_le_mul_of_nonneg_left (hDs_le.trans_eq hpolar)
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (betaKernel_pos b p 1 hs.1 hs.2).le _))).trans_eq ?_
  have hcongr : ∫ r in Ioo (s ^ 2) 1, radialCircleMean p f r * (r * W r) =
      2 * ∫ r in Ioo (s ^ 2) 1, radialCircleMean p f r *
        (r ^ (p - 5) * (1 - r) * (r - s * r ^ (1 / 2 : ℝ) * (1 - r ^ (1 / 2 : ℝ)) / (1 - s))) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr_p : r * r ^ (p - 6) = r ^ (p - 5) := by
      rw [mul_comm, ← Real.rpow_add_one ((hs2.trans hr.1).ne')]; congr 1; ring
    dsimp [W]
    calc radialCircleMean p f r * (r * (r ^ (p - 6) *
            (2 * (1 - r) * (r - s * r ^ (1 / 2 : ℝ) * (1 - r ^ (1 / 2 : ℝ)) / (1 - s)))))
        = 2 * (radialCircleMean p f r * ((r * r ^ (p - 6)) * (1 - r) *
            (r - s * r ^ (1 / 2 : ℝ) * (1 - r ^ (1 / 2 : ℝ)) / (1 - s)))) := by ring
      _ = _ := by rw [hr_p]
  rw [hcongr, Real.rpow_one]; ring

/-- Refined exact operator norm characterization on $A_1^p(\mathbb{D})$ when `0 ≤ b`,
`3 / (b + 1) < p`, `b < 3 / p`, and `p < (11 + √97) / 4`, under integrability of both outer
integrals on `(0, 1)`. -/
theorem norm_genHilbertCLM_alpha_one_eq_beta_of_refined {b p : ℝ} [Fact (1 ≤ p)]
    (hb : 0 ≤ b) (hbp : 3 / (b + 1) < p) (hb_lt : b < 3 / p)
    (hp_hi : p < (11 + Real.sqrt 97) / 4)
    (hInt₁ : IntegrableOn
      (fun s : ℝ ↦ betaKernel b p 1 s * ∫ r in (s ^ 2 : ℝ)..1, r ^ (p - 4) * (1 - r))
      (Ioo (0 : ℝ) 1) volume)
    (hInt₂ : IntegrableOn
      (fun s : ℝ ↦ s * betaKernel b p 1 s / (1 - s) *
        ∫ r in (s ^ 2 : ℝ)..1, r ^ (p - 9 / 2) * (1 - r) * (1 - r ^ (1 / 2 : ℝ)))
      (Ioo (0 : ℝ) 1) volume)
    (hle :
      (∫ s in (0 : ℝ)..1, betaKernel b p 1 s * ∫ r in (s ^ 2 : ℝ)..1, r ^ (p - 4) * (1 - r)) -
        (∫ s in (0 : ℝ)..1, s * betaKernel b p 1 s / (1 - s) *
          ∫ r in (s ^ 2 : ℝ)..1, r ^ (p - 9 / 2) * (1 - r) * (1 - r ^ (1 / 2 : ℝ))) ≤
        (4 / 35) * beta (3 / p) (1 + b - 3 / p)) :
    ‖genHilbertCLM b p 1 (one_lt_of_integrableOn_prop_3_10 hInt₁)
      (by have := (div_lt_iff₀ (by linarith)).mp hbp; linarith)‖ =
      beta (3 / p) (b + 1 - 3 / p) := by
  have hp : 1 < p := one_lt_of_integrableOn_prop_3_10 hInt₁
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hbp' : (1 : ℝ) + 2 < p * (b + 1) := by have := (div_lt_iff₀ (by linarith)).mp hbp; linarith
  have hα' : (-1 : ℝ) < 1 := by norm_num
  suffices hub : ‖genHilbertCLM b p 1 hp hbp'‖ ≤ beta ((1 + 2) / p) (b + 1 - (1 + 2) / p) by
    simpa [show ((1 : ℝ) + 2) / p = 3 / p by norm_num] using
      le_antisymm hub (beta_le_norm_genHilbertCLM b p 1 hb hp hbp')
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let k := betaKernel b p 1
  let k₂ (s : ℝ) := s * k s / (1 - s)
  let ker₁ (r : ℝ) := r ^ (p - 4) * (1 - r)
  let ker₂ (r : ℝ) := r ^ (p - 9 / 2) * (1 - r) * (1 - r ^ (1 / 2 : ℝ))
  let w (r : ℝ) := (1 - r) ^ (1 : ℝ) * r ^ (1 + (1 : ℝ) / 2)
  have hiff_sq : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) 1, s ^ 2 < r ↔ s < Real.sqrt r :=
    fun s hs r _ ↦ by rw [← Real.sqrt_lt_sqrt_iff (sq_nonneg s), Real.sqrt_sq hs.1.le]
  have hh1_sq : ∀ r ∈ Ioo (0 : ℝ) 1, Real.sqrt r ≤ 1 := fun _ hr ↦ Real.sqrt_le_one.mpr hr.2.le
  have hk_meas : Measurable k := by
    change Measurable fun s ↦ betaKernel b p 1 s; simp_rw [betaKernel_def]; fun_prop
  have hk₂_meas : Measurable k₂ := by dsimp [k₂]; fun_prop
  have hker₁_int : ∀ s ∈ Ioo (0 : ℝ) 1, IntegrableOn ker₁ (Ioo (s ^ 2) 1) volume := fun s hs ↦
    ((continuousOn_id.rpow_const fun r (hr : r ∈ Icc (s ^ 2) 1) ↦
      Or.inl ((sq_pos_of_pos hs.1).trans_le hr.1).ne').mul
      (continuousOn_const.sub continuousOn_id)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hker₂_int : ∀ s ∈ Ioo (0 : ℝ) 1, IntegrableOn ker₂ (Ioo (s ^ 2) 1) volume := fun s hs ↦
    (((continuousOn_id.rpow_const fun r (hr : r ∈ Icc (s ^ 2) 1) ↦
      Or.inl ((sq_pos_of_pos hs.1).trans_le hr.1).ne').mul
      (continuousOn_const.sub continuousOn_id)).mul
      (continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ ↦
        Or.inr (by norm_num)))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hIoo_eq₁ : EqOn (fun s : ℝ ↦ k s * ∫ r in Ioo (s ^ 2) 1, ker₁ r)
      (fun s : ℝ ↦ k s * ∫ r in (s ^ 2 : ℝ)..1, ker₁ r) (Ioo 0 1) := fun s hs ↦ by
    dsimp only; rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (sq_le_one_iff₀ hs.1.le |>.mpr hs.2.le)]
  have hIoo_eq₂ : EqOn (fun s : ℝ ↦ k₂ s * ∫ r in Ioo (s ^ 2) 1, ker₂ r)
      (fun s : ℝ ↦ k₂ s * ∫ r in (s ^ 2 : ℝ)..1, ker₂ r) (Ioo 0 1) := fun s hs ↦ by
    dsimp only; rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (sq_le_one_iff₀ hs.1.le |>.mpr hs.2.le)]
  have hG₁_int : Integrable (Function.uncurry fun s r : ℝ ↦
      if s ^ 2 < r then k s * ker₁ r else 0) (μ.prod μ) :=
    tonelli_Ioo_curve (fun s _ ↦ sq_nonneg s)
      (Measurable.ite (isOpen_lt (continuous_fst.pow 2) continuous_snd).measurableSet
        ((hk_meas.comp measurable_fst).mul ((measurable_snd.pow_const _).mul
          (continuous_const.sub continuous_snd).measurable)) measurable_const)
      (fun s hs r hr ↦ mul_nonneg (betaKernel_nonneg b p 1 hs.1.le hs.2.le) (mul_nonneg
        (Real.rpow_nonneg ((sq_pos_of_pos hs.1).trans hr.1).le _) (sub_pos.mpr hr.2).le))
      (fun s hs ↦ (hker₁_int s hs).const_mul _)
      ((hInt₁.congr_fun hIoo_eq₁.symm measurableSet_Ioo).congr_fun
        (fun s _ ↦ (integral_const_mul (k s) _).symm) measurableSet_Ioo)
  have hG₂_int : Integrable (Function.uncurry fun s r : ℝ ↦
      if s ^ 2 < r then k₂ s * ker₂ r else 0) (μ.prod μ) :=
    tonelli_Ioo_curve (fun s _ ↦ sq_nonneg s)
      (Measurable.ite (isOpen_lt (continuous_fst.pow 2) continuous_snd).measurableSet
        ((hk₂_meas.comp measurable_fst).mul (((measurable_snd.pow_const _).mul
          (continuous_const.sub continuous_snd).measurable).mul
          (measurable_const.sub (measurable_snd.pow_const _)))) measurable_const)
      (fun s hs r hr ↦ by
        have hr0 : 0 < r := (sq_pos_of_pos hs.1).trans hr.1
        exact mul_nonneg (div_nonneg (mul_nonneg hs.1.le (betaKernel_nonneg b p 1 hs.1.le hs.2.le))
          (sub_pos.mpr hs.2).le) (mul_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _)
            (sub_pos.mpr hr.2).le)
            (sub_nonneg.mpr (Real.rpow_le_one hr0.le hr.2.le (by norm_num)))))
      (fun s hs ↦ (hker₂_int s hs).const_mul _)
      ((hInt₂.congr_fun hIoo_eq₂.symm measurableSet_Ioo).congr_fun
        (fun s _ ↦ (integral_const_mul (k₂ s) _).symm) measurableSet_Ioo)
  obtain ⟨_, hG₁_r_int, hG₁_swap⟩ := swap_Ioo_curve (fun s _ ↦ sq_nonneg s)
    (fun r _ ↦ Real.sqrt_nonneg r) hh1_sq hiff_sq hG₁_int
  obtain ⟨_, hG₂_r_int, hG₂_swap⟩ := swap_Ioo_curve (fun s _ ↦ sq_nonneg s)
    (fun r _ ↦ Real.sqrt_nonneg r) hh1_sq hiff_sq hG₂_int
  have hw_int : IntegrableOn w (Ioo 0 1) volume := IntegrableOn.congr_fun
    (integrableOn_Ioo_rpow_sub_one_rn (u := 5 / 2) (v := 2) (by norm_num) (by norm_num))
    (fun _ _ ↦ by dsimp [w]; norm_num [mul_comm]) measurableSet_Ioo
  have hgap_pt : ∀ r ∈ Ioo (0 : ℝ) 1, w r * kernelGapOne b p (Real.sqrt r) =
      (∫ s in (0 : ℝ)..(Real.sqrt r), k s * ker₁ r) -
        (∫ s in (0 : ℝ)..(Real.sqrt r), k₂ s * ker₂ r) - w r * ∫ s in (0 : ℝ)..1, k s :=
    fun r hr ↦ by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
      have hpow1 : r ^ (1 + (1 : ℝ) / 2) * (Real.sqrt r) ^ (2 * p - 11) = r ^ (p - 4) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.1.le, ← Real.rpow_add hr.1]; congr 1; ring
      have hpow2 : r ^ (1 + (1 : ℝ) / 2) * (Real.sqrt r) ^ (2 * p - 12) = r ^ (p - 9 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.1.le, ← Real.rpow_add hr.1]; congr 1; ring
      dsimp [w, ker₁, ker₂, k₂, k]
      rw [Real.rpow_one, kernelGapOne_def, ← Real.sqrt_eq_rpow]
      calc (1 - r) * r ^ (1 + (1 : ℝ) / 2) *
              ((Real.sqrt r) ^ (2 * p - 11) * (∫ t in (0 : ℝ)..(Real.sqrt r), betaKernel b p 1 t) -
                (Real.sqrt r) ^ (2 * p - 12) * (1 - Real.sqrt r) *
                  (∫ t in (0 : ℝ)..(Real.sqrt r), t * betaKernel b p 1 t / (1 - t)) -
                ∫ t in (0 : ℝ)..1, betaKernel b p 1 t)
          = (1 - r) * (r ^ (1 + (1 : ℝ) / 2) * (Real.sqrt r) ^ (2 * p - 11)) *
              (∫ t in (0 : ℝ)..(Real.sqrt r), betaKernel b p 1 t) -
            (1 - r) * (r ^ (1 + (1 : ℝ) / 2) * (Real.sqrt r) ^ (2 * p - 12)) * (1 - Real.sqrt r) *
              (∫ t in (0 : ℝ)..(Real.sqrt r), t * betaKernel b p 1 t / (1 - t)) -
            (1 - r) * r ^ (1 + (1 : ℝ) / 2) * ∫ t in (0 : ℝ)..1, betaKernel b p 1 t := by ring
        _ = _ := by rw [hpow1, hpow2]; ring
  have hg0_int : IntegrableOn (fun r ↦ w r * kernelGapOne b p (Real.sqrt r)) (Ioo 0 1) volume :=
    IntegrableOn.congr_fun ((hG₁_r_int.sub hG₂_r_int).sub (hw_int.mul_const _))
      (fun r hr ↦ by rw [Pi.sub_apply, Pi.sub_apply, hgap_pt r hr]) measurableSet_Ioo
  have hg0_nonpos : ∫ r in Ioo (0 : ℝ) 1, w r * kernelGapOne b p (Real.sqrt r) ≤ 0 := by
    have h1_eq : ∫ r in Ioo (0 : ℝ) 1, ∫ s in (0 : ℝ)..(Real.sqrt r), k s * ker₁ r =
        ∫ s in (0 : ℝ)..1, k s * ∫ r in (s ^ 2 : ℝ)..1, ker₁ r := by
      rw [← hG₁_swap, ← integral_Ioo_zero_one_eq_rn]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        (integral_const_mul (k s) _).trans (hIoo_eq₁ hs)
    have h2_eq : ∫ r in Ioo (0 : ℝ) 1, ∫ s in (0 : ℝ)..(Real.sqrt r), k₂ s * ker₂ r =
        ∫ s in (0 : ℝ)..1, k₂ s * ∫ r in (s ^ 2 : ℝ)..1, ker₂ r := by
      rw [← hG₂_swap, ← integral_Ioo_zero_one_eq_rn]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        (integral_const_mul (k₂ s) _).trans (hIoo_eq₂ hs)
    have hw_val : ∫ r in Ioo (0 : ℝ) 1, w r = 4 / 35 := by
      rw [setIntegral_congr_fun measurableSet_Ioo (fun (r : ℝ) _ ↦ (by
        dsimp [w]; norm_num; ring : r ^ (2 + (1 : ℝ) / 2 - 1) * (1 - r) ^ (1 + (1 : ℝ) - 1) =
          w r).symm), integral_Ioo_zero_one_eq_rn,
        TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num) (by norm_num), beta_comm,
        beta_two_five_halves_rn]
    have hsub_eq : ∫ r in Ioo (0 : ℝ) 1, w r * kernelGapOne b p (Real.sqrt r) =
        ((∫ r in Ioo (0 : ℝ) 1, ∫ s in (0 : ℝ)..(Real.sqrt r), k s * ker₁ r) -
          ∫ r in Ioo (0 : ℝ) 1, ∫ s in (0 : ℝ)..(Real.sqrt r), k₂ s * ker₂ r) -
        (∫ r in Ioo (0 : ℝ) 1, w r) * ∫ s in (0 : ℝ)..1, k s := by
      rw [setIntegral_congr_fun measurableSet_Ioo hgap_pt,
        integral_sub (f := fun r ↦ (∫ s in (0 : ℝ)..(Real.sqrt r), k s * ker₁ r) -
          ∫ s in (0 : ℝ)..(Real.sqrt r), k₂ s * ker₂ r) (hG₁_r_int.sub hG₂_r_int)
          (hw_int.mul_const _), integral_sub hG₁_r_int hG₂_r_int, integral_mul_const]
    rw [hsub_eq, h1_eq, h2_eq, hw_val, integral_betaKernel_zero_one hα' hp0 hbp',
      show ((1 : ℝ) + 2) / p = 3 / p by norm_num, show b + 1 - 3 / p = 1 + b - 3 / p by ring]
    linarith
  refine norm_genHilbertCLM_le_beta_of_radial_gap (α := 1) zero_le_one hp hbp' fun f _ ↦ ?_
  let φ := radialCircleMean p f
  let J := ∫ r in Ioo (0 : ℝ) 1, φ r * (1 - r) ^ (1 : ℝ) * r ^ (1 + (1 : ℝ) / 2)
  let ker (s r : ℝ) :=
    r ^ (p - 5) * (1 - r) * (r - s * r ^ (1 / 2 : ℝ) * (1 - r ^ (1 / 2 : ℝ)) / (1 - s))
  let I_slice (s : ℝ) := ∫ r in Ioo (s ^ 2) 1, φ r * ker s r
  let H_f (s r : ℝ) := k s * (φ r * ker s r)
  let K_f (s r : ℝ) := if s ^ 2 < r then H_f s r else 0
  have hprod_ae : ∀ᵐ q ∂(μ.prod μ), q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 := by
    rw [show μ.prod μ = (volume.prod volume).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) from
      Measure.prod_restrict (Ioo 0 1) (Ioo 0 1)]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hKf_aem : AEStronglyMeasurable (Function.uncurry K_f) (μ.prod μ) := by
    have hφ_aem : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ φ q.2) (μ.prod μ) :=
      (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo ((radialCircleMean_monoOn f).mono
        Ioo_subset_Ico_self)).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    have hbase_m : Measurable (Function.uncurry fun s r : ℝ ↦
        if s ^ 2 < r then k s * ker s r else 0) :=
      Measurable.ite (isOpen_lt (continuous_fst.pow 2) continuous_snd).measurableSet
        ((hk_meas.comp measurable_fst).mul (((measurable_snd.pow_const _).mul
          (continuous_const.sub continuous_snd).measurable).mul
          (measurable_snd.sub (((measurable_fst.mul (measurable_snd.pow_const _)).mul
            (measurable_const.sub (measurable_snd.pow_const _))).div
            (continuous_const.sub continuous_fst).measurable)))) measurable_const
    exact (hφ_aem.mul hbase_m.aestronglyMeasurable).congr (Eventually.of_forall fun ⟨s, r⟩ ↦ by
      simp only [Pi.mul_apply, Function.uncurry_apply_pair, K_f, H_f]; split_ifs <;> ring)
  let C₂ : ℝ := max 1 ((1 / 2 : ℝ) ^ (p - 4 - (1 + (1 : ℝ) / 2)))
  have hKf_int : Integrable (Function.uncurry K_f) (μ.prod μ) := by
    refine ((hG₁_int.const_mul (φ (1 / 2))).add (((integrableOn_Ioo_betaKernel hα' hp0
      hbp').integrable.mul_prod (integrableOn_radialCircleMean_weighted zero_le_one
        f).integrable).const_mul C₂)).mono' hKf_aem (hprod_ae.mono fun q hq ↦ ?_)
    have hker_le : ∀ (hsq : q.1 ^ 2 < q.2), 0 ≤ ker q.1 q.2 ∧ ker q.1 q.2 ≤ ker₁ q.2 := fun hsq ↦
      ⟨mul_nonneg (mul_nonneg (Real.rpow_nonneg hq.2.1.le _) (sub_pos.mpr hq.2.2).le)
        (one_sub_sq_sub_le_two_mul_refined hq.1 ⟨hsq, hq.2.2⟩).1.le, by
        have hsub : q.2 - q.1 * q.2 ^ (1 / 2 : ℝ) * (1 - q.2 ^ (1 / 2 : ℝ)) / (1 - q.1) ≤ q.2 :=
          sub_le_self _ (div_nonneg (mul_nonneg (mul_nonneg hq.1.1.le (Real.rpow_nonneg hq.2.1.le
            _)) (sub_nonneg.mpr (Real.rpow_le_one hq.2.1.le hq.2.2.le (by norm_num))))
            (sub_pos.mpr hq.1.2).le)
        have hrp : q.2 ^ (p - 5) * q.2 = q.2 ^ (p - 4) := by
          rw [← Real.rpow_add_one hq.2.1.ne']; congr 1; ring
        dsimp [ker, ker₁]
        exact (mul_le_mul_of_nonneg_left hsub (mul_nonneg (Real.rpow_nonneg hq.2.1.le _)
          (sub_pos.mpr hq.2.2).le)).trans_eq (by rw [← hrp]; ring)⟩
    have hKf_nn : 0 ≤ K_f q.1 q.2 := by
      dsimp [K_f, H_f]; split_ifs with hsq
      · exact mul_nonneg (betaKernel_nonneg b p 1 hq.1.1.le hq.1.2.le)
          (mul_nonneg (radialCircleMean_nonneg p f q.2) (hker_le hsq).1)
      · exact le_rfl
    have hG1_nn : 0 ≤ (if q.1 ^ 2 < q.2 then k q.1 * ker₁ q.2 else 0) := by
      split_ifs
      · exact mul_nonneg (betaKernel_nonneg b p 1 hq.1.1.le hq.1.2.le)
          (mul_nonneg (Real.rpow_nonneg hq.2.1.le _) (sub_pos.mpr hq.2.2).le)
      · exact le_rfl
    have hKf_le_G1 : K_f q.1 q.2 ≤ φ q.2 * (if q.1 ^ 2 < q.2 then k q.1 * ker₁ q.2 else 0) := by
      dsimp [K_f, H_f]; split_ifs with hsq
      · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hker_le hsq).2
          (radialCircleMean_nonneg p f q.2)) (betaKernel_nonneg b p 1 hq.1.1.le hq.1.2.le)).trans_eq
          (by ring)
      · rw [mul_zero]
    rw [Function.uncurry_apply_pair, Pi.add_apply, Real.norm_of_nonneg hKf_nn]
    rcases le_or_gt q.2 (1 / 2) with hq2 | hq2
    · have h1 := hKf_le_G1.trans (mul_le_mul_of_nonneg_right ((radialCircleMean_monoOn f)
        ⟨hq.2.1.le, hq.2.2⟩ ⟨by norm_num, by norm_num⟩ hq2) hG1_nn)
      have h2 : 0 ≤ C₂ * (k q.1 * (φ q.2 * (1 - q.2) ^ (1 : ℝ) * q.2 ^ (1 + (1 : ℝ) / 2))) :=
        mul_nonneg (le_max_of_le_left zero_le_one) (mul_nonneg (betaKernel_nonneg b p 1 hq.1.1.le
          hq.1.2.le) (mul_nonneg (mul_nonneg (radialCircleMean_nonneg p f q.2)
          (Real.rpow_nonneg (sub_pos.mpr hq.2.2).le _)) (Real.rpow_nonneg hq.2.1.le _)))
      change K_f q.1 q.2 ≤ φ (1 / 2) * (if q.1 ^ 2 < q.2 then k q.1 * ker₁ q.2 else 0) + _
      linarith
    · have hpow : q.2 ^ (p - 4) ≤ C₂ * q.2 ^ (1 + (1 : ℝ) / 2) := by
        rw [show q.2 ^ (p - 4) =
            q.2 ^ (p - 4 - (1 + (1 : ℝ) / 2)) * q.2 ^ (1 + (1 : ℝ) / 2) by
          rw [← Real.rpow_add hq.2.1]; congr 1; ring]
        exact mul_le_mul_of_nonneg_right ((le_or_gt 0 _).elim
          (fun he ↦ (Real.rpow_le_one hq.2.1.le hq.2.2.le he).trans (le_max_left _ _))
          (fun he ↦ (Real.rpow_le_rpow_of_nonpos (by norm_num) hq2.le he.le).trans
            (le_max_right _ _))) (Real.rpow_nonneg hq.2.1.le _)
      have hG_bd : (if q.1 ^ 2 < q.2 then k q.1 * ker₁ q.2 else 0) ≤ k q.1 * ker₁ q.2 := by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (betaKernel_nonneg b p 1 hq.1.1.le hq.1.2.le)
            (mul_nonneg (Real.rpow_nonneg hq.2.1.le _) (sub_pos.mpr hq.2.2).le)
      have hle₂ : K_f q.1 q.2 ≤
          C₂ * (k q.1 * (φ q.2 * (1 - q.2) ^ (1 : ℝ) * q.2 ^ (1 + (1 : ℝ) / 2))) := by
        refine (hKf_le_G1.trans (mul_le_mul_of_nonneg_left (hG_bd.trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (sub_pos.mpr hq.2.2).le)
            (betaKernel_nonneg b p 1 hq.1.1.le hq.1.2.le)))
          (radialCircleMean_nonneg p f q.2))).trans_eq ?_
        rw [Real.rpow_one]; ring
      change K_f q.1 q.2 ≤ φ (1 / 2) * (if q.1 ^ 2 < q.2 then k q.1 * ker₁ q.2 else 0) + _
      linarith [mul_nonneg (radialCircleMean_nonneg p f (1 / 2)) hG1_nn]
  obtain ⟨hslice_int', hF_r_int, hF_swap⟩ := swap_Ioo_curve (fun s _ ↦ sq_nonneg s)
    (fun r _ ↦ Real.sqrt_nonneg r) hh1_sq hiff_sq hKf_int
  have hslice_eq : EqOn (fun s ↦ ∫ r in Ioo (s ^ 2) 1, H_f s r) (fun s ↦ k s * I_slice s)
      (Ioo 0 1) := fun s _ ↦ by dsimp [H_f, I_slice]; exact integral_const_mul (k s) _
  have hslice_int : IntegrableOn (fun s ↦ k s * I_slice s) (Ioo 0 1) volume :=
    hslice_int'.congr_fun hslice_eq measurableSet_Ioo
  have hF_r_eq : ∀ r ∈ Ioo (0 : ℝ) 1, (∫ s in (0 : ℝ)..(Real.sqrt r), H_f s r) =
      φ r * (w r * kernelGapOne b p (Real.sqrt r) + w r * ∫ s in (0 : ℝ)..1, k s) := fun r hr ↦ by
    have hsr0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
    have hsr1 : Real.sqrt r < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith [hr.2])
    have hii1 := (intervalIntegrable_betaKernel (b := b) hα' hp0 hbp' ⟨le_rfl, zero_le_one⟩
      ⟨hsr0, hsr1.le⟩).mul_const (φ r * ker₁ r)
    have hii2 := (intervalIntegrable_mul_betaKernel_div_one_sub (b := b) (p := p) (α := 1) hα' hp0
      hsr0 hsr1).mul_const (φ r * ker₂ r)
    have hpt_s : EqOn (fun s ↦ H_f s r) (fun s ↦ k s * (φ r * ker₁ r) - k₂ s * (φ r * ker₂ r))
        (uIcc 0 (Real.sqrt r)) := fun s hs ↦ by
      rw [uIcc_of_le hsr0] at hs
      have h1s : 1 - s ≠ 0 := by linarith [hs.2, hsr1]
      have hrp : r ^ (p - 5) * r = r ^ (p - 4) := by
        rw [← Real.rpow_add_one hr.1.ne']; congr 1; ring
      have hrp2 : r ^ (p - 5) * r ^ (1 / 2 : ℝ) = r ^ (p - 9 / 2) := by
        rw [← Real.rpow_add hr.1]; congr 1; ring
      dsimp [H_f, ker, ker₁, ker₂, k₂]
      calc k s * (φ r * (r ^ (p - 5) * (1 - r) *
              (r - s * r ^ (1 / 2 : ℝ) * (1 - r ^ (1 / 2 : ℝ)) / (1 - s))))
          = k s * (φ r * ((r ^ (p - 5) * r) * (1 - r))) - (s * k s / (1 - s)) *
              (φ r * ((r ^ (p - 5) * r ^ (1 / 2 : ℝ)) * (1 - r) * (1 - r ^ (1 / 2 : ℝ)))) := by
              field_simp [h1s]
        _ = _ := by rw [hrp, hrp2]
    rw [intervalIntegral.integral_congr hpt_s, intervalIntegral.integral_sub hii1 hii2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    have hg_r := hgap_pt r hr
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const] at hg_r
    have hc := congrArg (φ r * ·) hg_r; dsimp [k, k₂] at hc ⊢; linarith
  have hrcm_J_int : IntegrableOn (fun r ↦ φ r * (w r * ∫ s in (0 : ℝ)..1, k s)) (Ioo 0 1) volume :=
    IntegrableOn.congr_fun ((integrableOn_radialCircleMean_weighted zero_le_one f).mul_const _)
      (fun _ _ ↦ by dsimp [w]; ring) measurableSet_Ioo
  have hfg_int : IntegrableOn (fun r ↦ φ r * (w r * kernelGapOne b p (Real.sqrt r)))
      (Ioo 0 1) volume :=
    IntegrableOn.congr_fun ((hF_r_int.congr_fun hF_r_eq measurableSet_Ioo).sub hrcm_J_int)
      (fun _ _ ↦ by rw [Pi.sub_apply]; ring) measurableSet_Ioo
  refine ⟨I_slice, hslice_int, fun {s} hs ↦ ?_, ?_⟩
  · have hβp := betaKernel_pos b p 1 hs.1 hs.2
    rw [Real.div_rpow (weightedBergmanNorm_nonneg _) hβp.le,
      div_le_iff₀ (Real.rpow_pos_of_pos hβp _)]
    linarith [sliceNorm_rpow_alpha_one_le_refined (b := b) hs f]
  · have hL : ∫ s in Ioo (0 : ℝ) 1, k s * (I_slice s - J) =
        ∫ r in Ioo (0 : ℝ) 1, φ r * (w r * kernelGapOne b p (Real.sqrt r)) := by
      have h1 : ∫ s in Ioo (0 : ℝ) 1, k s * I_slice s =
          ∫ r in Ioo (0 : ℝ) 1,
            φ r * (w r * kernelGapOne b p (Real.sqrt r) + w r * ∫ s in (0 : ℝ)..1, k s) :=
        (setIntegral_congr_fun measurableSet_Ioo hslice_eq.symm).trans
          (hF_swap.trans (setIntegral_congr_fun measurableSet_Ioo hF_r_eq))
      have h2 : ∫ r in Ioo (0 : ℝ) 1, φ r * (w r * ∫ s in (0 : ℝ)..1, k s) =
          (∫ s in (0 : ℝ)..1, k s) * J := by
        rw [setIntegral_congr_fun measurableSet_Ioo (fun r _ ↦ by
          dsimp [w]; ring : ∀ r ∈ Ioo (0 : ℝ) 1,
            φ r * (w r * ∫ s in (0 : ℝ)..1, k s) =
              (φ r * (1 - r) ^ (1 : ℝ) * r ^ (1 + (1 : ℝ) / 2)) * ∫ s in (0 : ℝ)..1, k s),
          integral_mul_const, mul_comm]
      rw [setIntegral_congr_fun measurableSet_Ioo (fun s _ ↦ mul_sub (k s) _ _),
        integral_sub hslice_int ((integrableOn_Ioo_betaKernel hα' hp0 hbp').mul_const J),
        integral_mul_const, integral_Ioo_zero_one_eq_rn k, h1,
        setIntegral_congr_fun measurableSet_Ioo (fun r _ ↦ mul_add (φ r) _ _),
        integral_add hfg_int hrcm_J_int, h2]; ring
    change ∫ s in Ioo (0 : ℝ) 1, k s * (I_slice s - J) ≤ 0
    rw [hL]
    obtain ⟨c, hc_mem, hc_pos, hc_neg⟩ := kernelGapOne_crossing hb hp hbp hp_hi hb_lt
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_mem.1
    have hc2_lt : c ^ 2 < 1 := by nlinarith [hc_mem.1, hc_mem.2]
    refine integral_mul_nonpos_of_crossing hc2_pos hc2_lt (fun r _ ↦ radialCircleMean_nonneg p f r)
      (radialCircleMean_monoOn f) hg0_int hg0_nonpos hfg_int (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr (hr.2.trans hc2_lt)).le _)
        (Real.rpow_nonneg hr.1.le _)) (hc_pos _ ⟨Real.sqrt_pos.mpr hr.1, by
          rw [← Real.sqrt_sq hc_mem.1.le]; exact Real.sqrt_lt_sqrt hr.1.le hr.2⟩).le
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)
        (Real.rpow_nonneg (hc2_pos.trans_le hr.1).le _)) (hc_neg _ ⟨by
          rw [← Real.sqrt_sq hc_mem.1.le]; exact Real.sqrt_le_sqrt hr.1,
          (Real.sqrt_lt' one_pos).mpr (by linarith [hr.2])⟩)
end Proposition310

/-! ### 2. Horocycle-Radius $\alpha = 0$ Norm Characterization (Repaired Proposition 3.2) -/

section Proposition311
/-- **Sharp horocycle-radius slice upper bound for `α = 0`**: for `1 ≤ p`, `s ∈ (0, 1)`, and
`f : DiskWeightedBergmanSpace p 0`, replacing `s ^ 2` by the exact inner radius `s / (2 - s)` of
$D_s$ yields
`weightedBergmanNorm p 0 (genHilbertSliceCLM b p 0 hs f) ^ p ≤ betaKernel b p 0 s ^ p *
∫ r in Ioo (s / (2 - s)) 1, radialCircleMean p f r * r ^ (p - 3)`. -/
theorem weightedBergmanNorm_rpow_genHilbertSliceCLM_zero_le_radial_sharp (b : ℝ) {p : ℝ}
    [Fact (1 ≤ p)] {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (f : DiskWeightedBergmanSpace p 0) :
    weightedBergmanNorm p 0 (genHilbertSliceCLM b p 0 hs f) ^ p ≤
      betaKernel b p 0 s ^ p * ∫ r in Ioo (s / (2 - s)) 1, radialCircleMean p f r * r ^ (p - 3) :=
  by
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
    have hr₀_pos : 0 < s / (2 - s) := div_pos hs.1 (by linarith [hs.2])
    have hr₀_lt : s / (2 - s) < 1 := (div_lt_one (by linarith [hs.2])).mpr (by linarith [hs.2])
    let C : ℝ := max 1 ((s / (2 - s)) ^ (p - 4))
    obtain ⟨hg_int, hpolar⟩ := polar_annulus_integral (α := 0) (r₀ := s / (2 - s)) (M := C)
      (W := fun r ↦ r ^ (p - 4)) ⟨hr₀_pos, hr₀_lt⟩ (le_max_of_le_left zero_le_one)
      (continuousOn_id.rpow_const fun r (hr : r ∈ Ioo (s / (2 - s)) 1) ↦
        Or.inl (hr₀_pos.trans hr.1).ne')
      (fun _ hr ↦ Real.rpow_nonneg (hr₀_pos.trans hr.1).le _)
      (fun r hr ↦ by
        rw [Real.rpow_zero, mul_one]
        rcases le_or_gt 0 (p - 4) with hexp | hexp
        · exact (Real.rpow_le_one (hr₀_pos.trans hr.1).le hr.2.le hexp).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_nonpos hr₀_pos hr.1.le hexp.le).trans (le_max_right _ _)) f
    let A : Set ℂ := {z : ℂ | s / (2 - s) < ‖z‖ ∧ ‖z‖ < 1}
    have hDs_le : ∫ z in ball (sliceImageCenter s : ℂ) (sliceImageRadius s),
          ‖z‖ ^ (p - 4 - 2 * (0 : ℝ)) * ‖f z‖ ^ p *
            ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
              sliceImageRadius s) ^ (0 : ℝ) ∂diskAreaMeasure ≤
        ∫ z, (A.indicator fun z ↦ ‖z‖ ^ (p - 4) * ‖f z‖ ^ p) z ∂diskAreaMeasure := by
      refine (setIntegral_mono_on (integrableOn_sliceImage_factored hs f) hg_int.integrableOn
        isOpen_ball.measurableSet fun z hz ↦ ?_).trans (setIntegral_le_integral hg_int
        (Eventually.of_forall fun z ↦ indicator_nonneg (fun _ _ ↦
          mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)) z))
      rw [indicator_of_mem (show z ∈ A from ⟨div_two_sub_lt_norm_of_mem_sliceImage hs hz,
        mem_ball_zero_iff.mp (mem_ball_zero_of_mem_sliceImage hs hz)⟩), Real.rpow_zero, mul_one,
        show p - 4 - 2 * (0 : ℝ) = p - 4 by ring]
    rw [weightedBergmanNorm_rpow_genHilbertSliceCLM_eq_factored b hs f, div_eq_mul_inv,
      inv_s_one_sub_eq_betaKernel_rpow hs hp0, zero_add, one_mul]
    refine (mul_le_mul_of_nonneg_left (hDs_le.trans_eq hpolar)
      (Real.rpow_nonneg (betaKernel_pos b p 0 hs.1 hs.2).le _)).trans_eq ?_
    congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      rw [mul_comm r, ← Real.rpow_add_one (hr₀_pos.trans hr.1).ne',
        show p - 4 + 1 = p - 3 by ring]

/-- Horocycle-radius radial gap function for `α = 0`:
`radSliceGap b p r = r ^ (p - 4) * (∫ s in 0..(2 * r / (1 + r)), betaKernel b p 0 s) -
∫ s in 0..1, betaKernel b p 0 s`. -/
def radSliceGap (b p r : ℝ) : ℝ :=
  r ^ (p - 4) * (∫ s in (0 : ℝ)..(2 * r / (1 + r)), betaKernel b p 0 s) -
    ∫ s in (0 : ℝ)..1, betaKernel b p 0 s

/-- Definitional expansion of `radSliceGap`. -/
theorem radSliceGap_def (b p r : ℝ) :
    radSliceGap b p r =
      r ^ (p - 4) * (∫ s in (0 : ℝ)..(2 * r / (1 + r)), betaKernel b p 0 s) -
        ∫ s in (0 : ℝ)..1, betaKernel b p 0 s := rfl

private lemma norm_genHilbertCLM_alpha_zero_eq_beta_of_radSliceGap_aux {b p : ℝ} [Fact (1 ≤ p)]
    (hb : 0 ≤ b) (hp : 1 < p) (hbp : 2 / (b + 1) < p)
    (hInt : IntegrableOn
      (fun s : ℝ ↦ betaKernel b p 0 s * ∫ r in Ioo (s / (2 - s)) 1, r ^ (p - 3))
      (Ioo (0 : ℝ) 1) volume)
    (hgap : (∀ r ∈ Ioo (0 : ℝ) 1, radSliceGap b p r ≤ 0) ∨
      (∃ c ∈ Ioo (0 : ℝ) 1,
        (∀ r ∈ Ioo 0 c, 0 ≤ radSliceGap b p r) ∧ (∀ r ∈ Ico c 1, radSliceGap b p r ≤ 0) ∧
        ∫ s in (0 : ℝ)..1, betaKernel b p 0 s * (∫ r in (s / (2 - s) : ℝ)..1, r ^ (p - 3)) ≤
          (1 / 2) * beta (2 / p) (b + 1 - 2 / p))) :
    ‖genHilbertCLM b p 0 hp (by have := (div_lt_iff₀ (by linarith)).mp hbp; linarith)‖ =
      beta (2 / p) (b + 1 - 2 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hbp' : (0 : ℝ) + 2 < p * (b + 1) := by have := (div_lt_iff₀ (by linarith)).mp hbp; linarith
  have hα' : (-1 : ℝ) < 0 := by norm_num
  suffices hub : ‖genHilbertCLM b p 0 hp hbp'‖ ≤ beta ((0 + 2) / p) (b + 1 - (0 + 2) / p) by
    simpa [show ((0 : ℝ) + 2) / p = 2 / p by norm_num] using
      le_antisymm hub (beta_le_norm_genHilbertCLM b p 0 hb hp hbp')
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let k := betaKernel b p 0
  let g (s : ℝ) := s / (2 - s)
  let h (r : ℝ) := 2 * r / (1 + r)
  have hg0 : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ g s := fun s hs ↦ div_nonneg hs.1.le (by linarith [hs.2])
  have hh0 : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ h r := fun _ hr ↦ div_nonneg (by linarith [hr.1])
    (by linarith [hr.1])
  have hh1 : ∀ r ∈ Ioo (0 : ℝ) 1, h r ≤ 1 := fun _ hr ↦
    (div_le_one (by linarith [hr.1])).mpr (by linarith [hr.2])
  have hiff : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) 1, g s < r ↔ s < h r := fun s hs r hr ↦ by
    dsimp [g, h]; rw [div_lt_iff₀ (by linarith [hs.2]), lt_div_iff₀ (by linarith [hr.1])]
    exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩
  have hk_meas : Measurable k := by
    change Measurable fun s ↦ betaKernel b p 0 s; simp_rw [betaKernel_def]; fun_prop
  have hker_int : ∀ s ∈ Ioo (0 : ℝ) 1, IntegrableOn (fun r : ℝ ↦ r ^ (p - 3)) (Ioo (g s) 1)
      volume := fun s hs ↦
    (continuousOn_id.rpow_const fun r (hr : r ∈ Icc (g s) 1) ↦
      Or.inl ((div_pos hs.1 (by linarith [hs.2])).trans_le hr.1).ne').integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hG_int : Integrable (Function.uncurry fun s r : ℝ ↦
      if g s < r then k s * r ^ (p - 3) else 0) (μ.prod μ) :=
    tonelli_Ioo_curve hg0
      (Measurable.ite (measurableSet_lt
        (measurable_fst.div (continuous_const.sub continuous_fst).measurable) measurable_snd)
        ((hk_meas.comp measurable_fst).mul (measurable_snd.pow_const _)) measurable_const)
      (fun s hs _ hr ↦ mul_nonneg (betaKernel_nonneg b p 0 hs.1.le hs.2.le)
        (Real.rpow_nonneg ((div_pos hs.1 (by linarith [hs.2])).trans hr.1).le _))
      (fun s hs ↦ (hker_int s hs).const_mul _)
      (hInt.congr_fun (fun s _ ↦ (integral_const_mul (k s) _).symm) measurableSet_Ioo)
  obtain ⟨_, hG_r_int, hG_swap⟩ := swap_Ioo_curve hg0 hh0 hh1 hiff hG_int
  have hw_int : IntegrableOn (fun r : ℝ ↦ r) (Ioo 0 1) volume :=
    continuous_id.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hgap_pt : ∀ r ∈ Ioo (0 : ℝ) 1, r * radSliceGap b p r =
      (∫ s in (0 : ℝ)..(h r), k s * r ^ (p - 3)) - r * ∫ s in (0 : ℝ)..1, k s := fun r hr ↦ by
    rw [intervalIntegral.integral_mul_const, radSliceGap_def, mul_sub]
    have hrp : r * r ^ (p - 4) = r ^ (p - 3) := by
      rw [mul_comm, ← Real.rpow_add_one hr.1.ne']; congr 1; ring
    dsimp [k, h]; rw [← mul_assoc, hrp, mul_comm (r ^ (p - 3))]
  have hg0_int : IntegrableOn (fun r ↦ r * radSliceGap b p r) (Ioo 0 1) volume :=
    IntegrableOn.congr_fun (hG_r_int.sub (hw_int.mul_const _))
      (fun r hr ↦ by rw [Pi.sub_apply, hgap_pt r hr]) measurableSet_Ioo
  have hg0_eq : ∫ r in Ioo (0 : ℝ) 1, r * radSliceGap b p r =
      (∫ s in (0 : ℝ)..1, k s * ∫ r in (g s)..1, r ^ (p - 3)) -
        (1 / 2) * beta (2 / p) (b + 1 - 2 / p) := by
    have h1_eq : ∫ r in Ioo (0 : ℝ) 1, ∫ s in (0 : ℝ)..(h r), k s * r ^ (p - 3) =
        ∫ s in (0 : ℝ)..1, k s * ∫ r in (g s)..1, r ^ (p - 3) := by
      rw [← hG_swap, ← integral_Ioo_zero_one_eq_rn]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le
            ((div_le_one (by linarith [hs.2])).mpr (by linarith [hs.2]))]
    have hr_half : ∫ r in Ioo (0 : ℝ) 1, r = 1 / 2 := by
      rw [integral_Ioo_zero_one_eq_rn]
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num,
        Real.rpow_one, Real.rpow_zero, mul_one, beta_one_right (by norm_num : (0 : ℝ) < 2)] using
        TauCeti.integral_rpow_mul_one_sub_rpow (a := 2) (b := 1) (by norm_num) zero_lt_one
    rw [setIntegral_congr_fun measurableSet_Ioo hgap_pt, integral_sub hG_r_int (hw_int.mul_const _),
      h1_eq, integral_mul_const, hr_half, integral_betaKernel_zero_one hα' hp0 hbp',
      show ((0 : ℝ) + 2) / p = 2 / p by norm_num]
  refine norm_genHilbertCLM_le_beta_of_radial_gap (α := 0) le_rfl hp hbp' fun f _ ↦ ?_
  let φ := radialCircleMean p f
  let J := ∫ r in Ioo (0 : ℝ) 1, φ r * (1 - r) ^ (0 : ℝ) * r ^ (1 + (0 : ℝ) / 2)
  let I_slice (s : ℝ) := ∫ r in Ioo (g s) 1, φ r * r ^ (p - 3)
  let H_f (s r : ℝ) := k s * (φ r * r ^ (p - 3))
  let K_f (s r : ℝ) := if g s < r then H_f s r else 0
  have hprod_ae : ∀ᵐ q ∂(μ.prod μ), q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 := by
    rw [show μ.prod μ = (volume.prod volume).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) from
      Measure.prod_restrict (Ioo 0 1) (Ioo 0 1)]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hKf_aem : AEStronglyMeasurable (Function.uncurry K_f) (μ.prod μ) := by
    have hφ_aem : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ φ q.2) (μ.prod μ) :=
      (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo ((radialCircleMean_monoOn f).mono
        Ioo_subset_Ico_self)).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    have hbase_m : Measurable (Function.uncurry fun s r : ℝ ↦
        if g s < r then k s * r ^ (p - 3) else 0) :=
      Measurable.ite (measurableSet_lt
        (measurable_fst.div (continuous_const.sub continuous_fst).measurable) measurable_snd)
        ((hk_meas.comp measurable_fst).mul (measurable_snd.pow_const _)) measurable_const
    exact (hφ_aem.mul hbase_m.aestronglyMeasurable).congr (Eventually.of_forall fun ⟨s, r⟩ ↦ by
      simp only [Pi.mul_apply, Function.uncurry_apply_pair, K_f, H_f]; split_ifs <;> ring)
  let C₂ : ℝ := max 1 ((1 / 2 : ℝ) ^ (p - 4))
  have hKf_int : Integrable (Function.uncurry K_f) (μ.prod μ) := by
    refine ((hG_int.const_mul (φ (1 / 2))).add (((integrableOn_Ioo_betaKernel hα' hp0
      hbp').integrable.mul_prod (integrableOn_radialCircleMean_weighted (α := 0) le_rfl
        f).integrable).const_mul C₂)).mono' hKf_aem (hprod_ae.mono fun q hq ↦ ?_)
    have hG_nn : 0 ≤ (if g q.1 < q.2 then k q.1 * q.2 ^ (p - 3) else 0) := by
      split_ifs
      · exact mul_nonneg (betaKernel_nonneg b p 0 hq.1.1.le hq.1.2.le)
          (Real.rpow_nonneg hq.2.1.le _)
      · exact le_rfl
    have hKf_eq : K_f q.1 q.2 = φ q.2 * (if g q.1 < q.2 then k q.1 * q.2 ^ (p - 3) else 0) := by
      dsimp [K_f, H_f]; split_ifs <;> ring
    rw [Function.uncurry_apply_pair, Pi.add_apply,
      Real.norm_of_nonneg (hKf_eq ▸ mul_nonneg (radialCircleMean_nonneg p f q.2) hG_nn)]
    rcases le_or_gt q.2 (1 / 2) with hq2 | hq2
    · have h1 := hKf_eq ▸ mul_le_mul_of_nonneg_right ((radialCircleMean_monoOn f)
        ⟨hq.2.1.le, hq.2.2⟩ ⟨by norm_num, by norm_num⟩ hq2) hG_nn
      have h2 : 0 ≤ C₂ * (k q.1 * (φ q.2 * (1 - q.2) ^ (0 : ℝ) * q.2 ^ (1 + (0 : ℝ) / 2))) :=
        mul_nonneg (le_max_of_le_left zero_le_one) (mul_nonneg (betaKernel_nonneg b p 0 hq.1.1.le
          hq.1.2.le) (mul_nonneg (mul_nonneg (radialCircleMean_nonneg p f q.2)
          (Real.rpow_nonneg (sub_pos.mpr hq.2.2).le _)) (Real.rpow_nonneg hq.2.1.le _)))
      change K_f q.1 q.2 ≤ φ (1 / 2) * (if g q.1 < q.2 then k q.1 * q.2 ^ (p - 3) else 0) + _
      linarith
    · have hpow : q.2 ^ (p - 3) ≤ C₂ * q.2 ^ (1 + (0 : ℝ) / 2) := by
        rw [show (1 + (0 : ℝ) / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
          show q.2 ^ (p - 3) = q.2 ^ (p - 4) * q.2 by
            rw [← Real.rpow_add_one hq.2.1.ne']; congr 1; ring]
        exact mul_le_mul_of_nonneg_right ((le_or_gt 0 _).elim
          (fun he ↦ (Real.rpow_le_one hq.2.1.le hq.2.2.le he).trans (le_max_left _ _))
          (fun he ↦ (Real.rpow_le_rpow_of_nonpos (by norm_num) hq2.le he.le).trans
            (le_max_right _ _))) hq.2.1.le
      have hG_bd : (if g q.1 < q.2 then k q.1 * q.2 ^ (p - 3) else 0) ≤ k q.1 * q.2 ^ (p - 3) := by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (betaKernel_nonneg b p 0 hq.1.1.le hq.1.2.le)
            (Real.rpow_nonneg hq.2.1.le _)
      have hle₂ : K_f q.1 q.2 ≤
          C₂ * (k q.1 * (φ q.2 * (1 - q.2) ^ (0 : ℝ) * q.2 ^ (1 + (0 : ℝ) / 2))) := by
        rw [hKf_eq]; refine (mul_le_mul_of_nonneg_left (hG_bd.trans (mul_le_mul_of_nonneg_left hpow
          (betaKernel_nonneg b p 0 hq.1.1.le hq.1.2.le)))
          (radialCircleMean_nonneg p f q.2)).trans_eq ?_
        rw [Real.rpow_zero]; ring
      change K_f q.1 q.2 ≤ φ (1 / 2) * (if g q.1 < q.2 then k q.1 * q.2 ^ (p - 3) else 0) + _
      linarith [mul_nonneg (radialCircleMean_nonneg p f (1 / 2)) hG_nn]
  obtain ⟨hslice_int', hF_r_int, hF_swap⟩ := swap_Ioo_curve hg0 hh0 hh1 hiff hKf_int
  have hslice_eq : EqOn (fun s ↦ ∫ r in Ioo (g s) 1, H_f s r) (fun s ↦ k s * I_slice s)
      (Ioo 0 1) := fun s _ ↦ by dsimp [H_f, I_slice]; exact integral_const_mul (k s) _
  have hslice_int : IntegrableOn (fun s ↦ k s * I_slice s) (Ioo 0 1) volume :=
    hslice_int'.congr_fun hslice_eq measurableSet_Ioo
  have hF_r_eq : ∀ r ∈ Ioo (0 : ℝ) 1, (∫ s in (0 : ℝ)..(h r), H_f s r) =
      φ r * (r * radSliceGap b p r + r * ∫ s in (0 : ℝ)..1, k s) := fun r hr ↦ by
    dsimp [H_f]; rw [intervalIntegral.integral_mul_const, hgap_pt r hr,
      intervalIntegral.integral_mul_const]; ring
  have hrcm_J_int : IntegrableOn (fun r ↦ φ r * (r * ∫ s in (0 : ℝ)..1, k s)) (Ioo 0 1) volume :=
    IntegrableOn.congr_fun ((integrableOn_radialCircleMean_weighted (α := 0) le_rfl f).mul_const _)
      (fun _ _ ↦ by
        simp only [Real.rpow_zero, show (1 + (0 : ℝ) / 2 : ℝ) = 1 by norm_num,
          Real.rpow_one]; ring) measurableSet_Ioo
  have hfg_int : IntegrableOn (fun r ↦ φ r * (r * radSliceGap b p r)) (Ioo 0 1) volume :=
    IntegrableOn.congr_fun ((hF_r_int.congr_fun hF_r_eq measurableSet_Ioo).sub hrcm_J_int)
      (fun _ _ ↦ by rw [Pi.sub_apply]; ring) measurableSet_Ioo
  refine ⟨I_slice, hslice_int, fun {s} hs ↦ ?_, ?_⟩
  · have hβp := betaKernel_pos b p 0 hs.1 hs.2
    rw [Real.div_rpow (weightedBergmanNorm_nonneg _) hβp.le,
      div_le_iff₀ (Real.rpow_pos_of_pos hβp _), Real.rpow_zero, zero_add, one_mul, one_mul,
      mul_comm]
    exact weightedBergmanNorm_rpow_genHilbertSliceCLM_zero_le_radial_sharp b hs f
  · have hL : ∫ s in Ioo (0 : ℝ) 1, k s * (I_slice s - J) =
        ∫ r in Ioo (0 : ℝ) 1, φ r * (r * radSliceGap b p r) := by
      have h1 : ∫ s in Ioo (0 : ℝ) 1, k s * I_slice s =
          ∫ r in Ioo (0 : ℝ) 1, φ r * (r * radSliceGap b p r + r * ∫ s in (0 : ℝ)..1, k s) :=
        (setIntegral_congr_fun measurableSet_Ioo hslice_eq.symm).trans
          (hF_swap.trans (setIntegral_congr_fun measurableSet_Ioo hF_r_eq))
      have h2 : ∫ r in Ioo (0 : ℝ) 1, φ r * (r * ∫ s in (0 : ℝ)..1, k s) =
          (∫ s in (0 : ℝ)..1, k s) * J := by
        rw [setIntegral_congr_fun measurableSet_Ioo (fun r _ ↦ by
          simp only [Real.rpow_zero, show (1 + (0 : ℝ) / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
          ring : ∀ r ∈ Ioo (0 : ℝ) 1,
            φ r * (r * ∫ s in (0 : ℝ)..1, k s) =
              (φ r * (1 - r) ^ (0 : ℝ) * r ^ (1 + (0 : ℝ) / 2)) * ∫ s in (0 : ℝ)..1, k s),
          integral_mul_const, mul_comm]
      rw [setIntegral_congr_fun measurableSet_Ioo (fun s _ ↦ mul_sub (k s) _ _),
        integral_sub hslice_int ((integrableOn_Ioo_betaKernel hα' hp0 hbp').mul_const J),
        integral_mul_const, integral_Ioo_zero_one_eq_rn k, h1,
        setIntegral_congr_fun measurableSet_Ioo (fun r _ ↦ mul_add (φ r) _ _),
        integral_add hfg_int hrcm_J_int, h2]; ring
    change ∫ s in Ioo (0 : ℝ) 1, k s * (I_slice s - J) ≤ 0
    rw [hL]
    rcases hgap with hall | ⟨c, hc_mem, hc_pos, hc_neg, hIneq⟩
    · exact setIntegral_nonpos measurableSet_Ioo fun r hr ↦
        mul_nonpos_of_nonneg_of_nonpos (radialCircleMean_nonneg p f r)
          (mul_nonpos_of_nonneg_of_nonpos hr.1.le (hall r hr))
    · refine integral_mul_nonpos_of_crossing hc_mem.1 hc_mem.2
        (fun r _ ↦ radialCircleMean_nonneg p f r) (radialCircleMean_monoOn f) hg0_int
        (by linarith [hg0_eq, hIneq]) hfg_int (fun r hr ↦ mul_nonneg hr.1.le (hc_pos r hr))
        (fun r hr ↦ mul_nonpos_of_nonneg_of_nonpos (hc_mem.1.le.trans hr.1) (hc_neg r hr))

/-- Quadratic discriminant factor governing the monotonicity of the auxiliary function of
`radSliceGap b p` in the variable `u = 2 * r / (1 + r) ∈ (0, 1)`:
`radSliceQuad b p u = (2 * p - 8 + 4 / p) + (7 - 2 * p - 2 * b - 2 / p) * u + (b + 1) * u ^ 2`. -/
def radSliceQuad (b p u : ℝ) : ℝ :=
  (2 * p - 8 + 4 / p) + (7 - 2 * p - 2 * b - 2 / p) * u + (b + 1) * u ^ 2

/-- Definitional expansion of `radSliceQuad`. -/
theorem radSliceQuad_def (b p u : ℝ) :
    radSliceQuad b p u =
      (2 * p - 8 + 4 / p) + (7 - 2 * p - 2 * b - 2 / p) * u + (b + 1) * u ^ 2 := rfl

private lemma radSliceQuad_zero (b p : ℝ) : radSliceQuad b p 0 = 2 * p - 8 + 4 / p := by
  simp [radSliceQuad]

private lemma radSliceQuad_one (b p : ℝ) : radSliceQuad b p 1 = 2 / p - b := by
  simp only [radSliceQuad, mul_one, one_pow]; ring

private lemma radSliceU_mem {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    2 * r / (1 + r) ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma continuousOn_primitive_betaKernel_zero {b p : ℝ} (hp0 : 0 < p)
    (hbp : 2 < p * (b + 1)) :
    ContinuousOn (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, betaKernel b p 0 s) (Icc 0 1) := by
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_betaKernel (b := b) (p := p) (α := 0) (by norm_num) hp0
      (by linarith) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩) left_mem_uIcc
  rwa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hc

private noncomputable def radSliceAux (b p u : ℝ) : ℝ :=
  2 * (p - 4) * (∫ s in (0 : ℝ)..u, betaKernel b p 0 s) +
    (2 - u) * u ^ (2 / p) * (1 - u) ^ (b - 2 / p)

private lemma radSliceAux_zero {b p : ℝ} (hp0 : 0 < p) : radSliceAux b p 0 = 0 := by
  simp [radSliceAux, Real.zero_rpow (div_pos zero_lt_two hp0).ne']

private lemma continuousOn_radSliceAux {b p : ℝ} (hp0 : 0 < p) (hbp : 2 < p * (b + 1)) :
    ContinuousOn (radSliceAux b p) (Ico 0 1) := by
  refine (continuousOn_const.mul ((continuousOn_primitive_betaKernel_zero hp0 hbp).mono
    Ico_subset_Icc_self)).add ?_
  refine ((continuousOn_const.sub continuousOn_id).mul
    ((Real.continuous_rpow_const (div_pos zero_lt_two hp0).le).continuousOn)).mul
    fun u (hu : u ∈ Ico (0 : ℝ) 1) ↦ ?_
  exact ((Real.continuousAt_rpow_const (1 - u) _ (Or.inl (sub_pos.mpr hu.2).ne')).comp
    (continuousAt_const.sub continuousAt_id)).continuousWithinAt

private lemma hasDerivAt_radSliceAux {b p u : ℝ} (hp0 : 0 < p) (hbp : 2 < p * (b + 1))
    (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (radSliceAux b p)
      (u ^ (2 / p - 1) * (1 - u) ^ (b - 2 / p - 1) * radSliceQuad b p u) u := by
  have hprim : HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, betaKernel b p 0 s)
      (betaKernel b p 0 u) u := by
    have hm : Measurable (betaKernel b p 0) := by
      change Measurable fun s ↦ betaKernel b p 0 s; simp_rw [betaKernel_def]; fun_prop
    exact intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_betaKernel (b := b) (p := p) (α := 0) (by norm_num) hp0
        (by linarith) ⟨le_rfl, zero_le_one⟩ ⟨hu0.le, hu1.le⟩)
      hm.stronglyMeasurable.stronglyMeasurableAtFilter
      ((continuousOn_betaKernel b p 0).continuousAt (isOpen_Ioo.mem_nhds ⟨hu0, hu1⟩))
  have hprod := ((hasDerivAt_id u).const_sub (2 : ℝ)).mul
    (TauCeti.hasDerivAt_rpow_mul_one_sub_rpow (2 / p) (b - 2 / p)
      (Or.inl hu0.ne') (Or.inl hu1.ne))
  refine ((hprim.const_mul (2 * (p - 4))).add (hprod.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply, id_eq]; ring))).congr_deriv ?_
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hu_p : u ^ (2 / p) = u ^ (2 / p - 1) * u := by
    rw [← Real.rpow_add_one hu0.ne']; congr 1; ring
  have h1u_p : (1 - u) ^ (b - 2 / p) = (1 - u) ^ (b - 2 / p - 1) * (1 - u) := by
    rw [← Real.rpow_add_one h1u.ne']; congr 1; ring
  rw [betaKernel_def, show ((0 : ℝ) + 2) / p = 2 / p by norm_num, hu_p, h1u_p, radSliceQuad_def]
  dsimp only [id_eq]; ring

private lemma radSliceGap_hasDerivAt {b p r : ℝ} (hp0 : 0 < p) (hbp : 2 < p * (b + 1))
    (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (radSliceGap b p)
      ((r ^ (p - 5) / 2) * radSliceAux b p (2 * r / (1 + r))) r := by
  let u : ℝ := 2 * r / (1 + r)
  have hu_mem := radSliceU_mem hr0 hr1
  have hm : Measurable (betaKernel b p 0) := by
    change Measurable fun s ↦ betaKernel b p 0 s; simp_rw [betaKernel_def]; fun_prop
  have hprim : HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, betaKernel b p 0 s)
      (betaKernel b p 0 u) u :=
    intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_betaKernel (b := b) (p := p) (α := 0) (by norm_num) hp0
        (by linarith) ⟨le_rfl, zero_le_one⟩ ⟨hu_mem.1.le, hu_mem.2.le⟩)
      hm.stronglyMeasurable.stronglyMeasurableAtFilter
      ((continuousOn_betaKernel b p 0).continuousAt (isOpen_Ioo.mem_nhds hu_mem))
  have hu_der : HasDerivAt (fun x : ℝ ↦ 2 * x / (1 + x)) (2 / (1 + r) ^ 2) r :=
    (((hasDerivAt_id' r).const_mul 2).div ((hasDerivAt_id' r).const_add 1)
      (by linarith)).congr_deriv (by ring)
  refine (((Real.hasDerivAt_rpow_const (x := r) (p := p - 4) (Or.inl hr0.ne')).mul
    (hprim.comp r hu_der)).sub_const _).congr_deriv ?_
  have hrp : r ^ (p - 4) = r ^ (p - 5) * r := by
    rw [← Real.rpow_add_one hr0.ne']; congr 1; ring
  have hr_m : r ^ (p - 4 - 1) = r ^ (p - 5) := by congr 1; ring
  have h2u : 2 - u = 2 / (1 + r) := by dsimp [u]; field_simp [(by linarith : 1 + r ≠ 0)]; ring
  have hu_p : u ^ (2 / p) = u * u ^ (2 / p - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hu_mem.1.ne']; congr 1; ring
  have hfac : r * (2 / (1 + r) ^ 2) = (1 / 2) * ((2 - u) * u) := by
    dsimp [u]; field_simp [(by linarith : 1 + r ≠ 0)]; ring
  rw [hr_m, hrp, betaKernel_def, show ((0 : ℝ) + 2) / p = 2 / p by norm_num, radSliceAux]
  calc (p - 4) * r ^ (p - 5) * (∫ s in (0 : ℝ)..u, betaKernel b p 0 s) +
          r ^ (p - 5) * r * (u ^ (2 / p - 1) * (1 - u) ^ (b - 2 / p) * (2 / (1 + r) ^ 2))
      = (r ^ (p - 5) / 2) * (2 * (p - 4) * (∫ s in (0 : ℝ)..u, betaKernel b p 0 s)) +
          r ^ (p - 5) * ((r * (2 / (1 + r) ^ 2)) * (u ^ (2 / p - 1) * (1 - u) ^ (b - 2 / p))) := by
        ring
    _ = (r ^ (p - 5) / 2) * (2 * (p - 4) * (∫ s in (0 : ℝ)..u, betaKernel b p 0 s) +
          (2 - u) * (u * u ^ (2 / p - 1)) * (1 - u) ^ (b - 2 / p)) := by
        rw [hfac]; ring
    _ = (r ^ (p - 5) / 2) * (2 * (p - 4) * (∫ s in (0 : ℝ)..u, betaKernel b p 0 s) +
          (2 - u) * u ^ (2 / p) * (1 - u) ^ (b - 2 / p)) := by
        rw [← hu_p]

private lemma continuousOn_radSliceGap {b p : ℝ} (hp0 : 0 < p) (hbp : 2 < p * (b + 1)) :
    ContinuousOn (radSliceGap b p) (Ioc 0 1) := by
  have hu_maps : MapsTo (fun r : ℝ ↦ 2 * r / (1 + r)) (Ioc (0 : ℝ) 1) (Icc 0 1) := fun _ hr ↦
    ⟨div_nonneg (by linarith [hr.1]) (by linarith [hr.1]),
      (div_le_one (by linarith [hr.1])).mpr (by linarith [hr.2])⟩
  exact ((continuousOn_id.rpow_const fun r (hr : r ∈ Ioc 0 1) ↦ Or.inl hr.1.ne').mul
    ((continuousOn_primitive_betaKernel_zero hp0 hbp).comp
      ((Continuous.continuousOn (by fun_prop : Continuous fun r : ℝ ↦ 2 * r)).div
        (Continuous.continuousOn (by fun_prop : Continuous fun r : ℝ ↦ 1 + r))
        fun _ (hr : _ ∈ Ioc 0 1) ↦ by linarith [hr.1]) hu_maps)).sub continuousOn_const

private lemma radSliceGap_one (b p : ℝ) : radSliceGap b p 1 = 0 := by
  rw [radSliceGap_def, Real.one_rpow, one_mul, show (2 : ℝ) * 1 / (1 + 1) = 1 by norm_num,
    sub_self]

private lemma radSliceQuad_crossing {b p : ℝ} (hp : 1 < p) (hp_lt : p < 2 + Real.sqrt 2)
    (hb_lt : b < 2 / p) (hb : 0 ≤ b) :
    ∃ u₀ ∈ Ioo (0 : ℝ) 1,
      (∀ u ∈ Ioo 0 u₀, radSliceQuad b p u < 0) ∧
      (∀ u ∈ Ioo u₀ 1, 0 < radSliceQuad b p u) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsqrt : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have hQ0 : radSliceQuad b p 0 < 0 := by
    rw [radSliceQuad_zero]
    have hmul : (p - (2 - Real.sqrt 2)) * (p - (2 + Real.sqrt 2)) = p ^ 2 - 4 * p + 2 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      nlinarith
    have h1 : 2 - Real.sqrt 2 < p := by linarith
    have hpoly : p ^ 2 - 4 * p + 2 < 0 := by
      rw [← hmul]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    rw [show 2 * p - 8 + 4 / p = 2 * (p ^ 2 - 4 * p + 2) / p by field_simp [hp0.ne']; ring]
    exact div_neg_of_neg_of_pos (by linarith) hp0
  have hQ1 : 0 < radSliceQuad b p 1 := by rw [radSliceQuad_one]; linarith
  have hcont : Continuous (radSliceQuad b p) := by unfold radSliceQuad; fun_prop
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := intermediate_value_Ioo (zero_le_one : (0 : ℝ) ≤ 1)
    hcont.continuousOn ⟨hQ0, hQ1⟩
  have hlin : ∀ u : ℝ, radSliceQuad b p u - radSliceQuad b p u₀ =
      (u - u₀) * ((b + 1) * (u + u₀) + (7 - 2 * p - 2 * b - 2 / p)) := fun u ↦ by
    simp only [radSliceQuad_def]; ring
  have hfac0 : 0 < (b + 1) * u₀ + (7 - 2 * p - 2 * b - 2 / p) := by
    have h0 := hlin 0; rw [hu₀_eq, sub_zero] at h0
    have hval0 : (-u₀) * ((b + 1) * u₀ + (7 - 2 * p - 2 * b - 2 / p)) < 0 := by
      simpa only [zero_sub, zero_add] using h0.symm.trans_lt hQ0
    exact pos_of_mul_neg_right hval0 (by linarith [hu₀_mem.1])
  refine ⟨u₀, hu₀_mem, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have h := hlin u; rw [hu₀_eq, sub_zero] at h
    have hcoef : 0 < (b + 1) * (u + u₀) + (7 - 2 * p - 2 * b - 2 / p) := by
      nlinarith [hu.1, hu₀_mem.1]
    nlinarith [hu.2]
  · have h := hlin u; rw [hu₀_eq, sub_zero] at h
    have hcoef : 0 < (b + 1) * (u + u₀) + (7 - 2 * p - 2 * b - 2 / p) := by
      nlinarith [hu.1, hu₀_mem.1]
    nlinarith [hu.1]

/-- **Single sign-crossing of `radSliceGap` below `2 + √2`**: for `0 ≤ b`, `1 < p`,
`2 / (b + 1) < p`, `p < 2 + Real.sqrt 2`, and `b < 2 / p`, `radSliceGap b p` crosses once from
strictly positive to nonpositive on `(0, 1)`. -/
theorem radSliceGap_crossing_of_lt_two_add_sqrt_two {b p : ℝ} (hb : 0 ≤ b) (hp : 1 < p)
    (hbp : 2 / (b + 1) < p) (hp_lt : p < 2 + Real.sqrt 2) (hb_lt : b < 2 / p) :
    ∃ c ∈ Ioo (0 : ℝ) 1,
      (∀ r ∈ Ioo 0 c, 0 < radSliceGap b p r) ∧ (∀ r ∈ Ico c 1, radSliceGap b p r ≤ 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hbp' : 2 < p * (b + 1) := (div_lt_iff₀ (by linarith)).mp hbp
  obtain ⟨u₀, hu₀_mem, hQ_neg, hQ_pos⟩ := radSliceQuad_crossing hp hp_lt hb_lt hb
  have haux_cont := continuousOn_radSliceAux (b := b) (p := p) hp0 hbp'
  have haux_anti := strictAntiOn_of_deriv_neg (convex_Icc 0 u₀)
    (haux_cont.mono (Icc_subset_Ico_right hu₀_mem.2)) fun u hu ↦ by
      rw [interior_Icc] at hu
      rw [(hasDerivAt_radSliceAux hp0 hbp' hu.1 (hu.2.trans hu₀_mem.2)).deriv]
      exact mul_neg_of_pos_of_neg (mul_pos (Real.rpow_pos_of_pos hu.1 _)
        (Real.rpow_pos_of_pos (sub_pos.mpr (hu.2.trans hu₀_mem.2)) _)) (hQ_neg u hu)
  have haux_mono := strictMonoOn_of_deriv_pos (convex_Ico u₀ 1)
    (haux_cont.mono (Ico_subset_Ico_left hu₀_mem.1.le)) fun u hu ↦ by
      rw [interior_Ico] at hu
      rw [(hasDerivAt_radSliceAux hp0 hbp' (hu₀_mem.1.trans hu.1) hu.2).deriv]
      exact mul_pos (mul_pos (Real.rpow_pos_of_pos (hu₀_mem.1.trans hu.1) _)
        (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _)) (hQ_pos u hu)
  have haux_lim : Tendsto (radSliceAux b p) (𝓝[<] 1) atTop := by
    have h1 : Tendsto (fun u : ℝ ↦ (2 - u) * u ^ (2 / p)) (𝓝[<] 1) (𝓝 1) := by
      have hc : Continuous (fun u : ℝ ↦ (2 - u) * u ^ (2 / p)) :=
        (continuous_const.sub continuous_id).mul (Real.continuous_rpow_const (by positivity))
      have h1' : Tendsto (fun u : ℝ ↦ (2 - u) * u ^ (2 / p)) (𝓝[<] 1)
          (𝓝 ((2 - (1 : ℝ)) * (1 : ℝ) ^ (2 / p))) :=
        (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      rwa [show (2 - (1 : ℝ)) * (1 : ℝ) ^ (2 / p) = 1 by norm_num] at h1'
    have hpow : Tendsto (fun u : ℝ ↦ (1 - u) ^ (b - 2 / p)) (𝓝[<] 1) atTop := by
      have hcomp : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] 1) (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have h0' : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] 1) (𝓝 ((1 : ℝ) - 1)) :=
            ((continuous_const.sub continuous_id).tendsto 1).mono_left nhdsWithin_le_nhds
          rwa [sub_self] at h0'
        · filter_upwards [self_mem_nhdsWithin] with u (hu : u < 1)
          exact sub_pos.mpr hu
      exact (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hb_lt)).comp hcomp
    have hsub : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] (1 : ℝ) := by
      refine le_inf nhdsWithin_le_nhds ?_
      rw [Filter.le_principal_iff]
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with x hx
      exact ⟨hx.1.le, hx.2.le⟩
    have hint' : Tendsto (fun u : ℝ ↦ 2 * (p - 4) * ∫ s in (0 : ℝ)..u, betaKernel b p 0 s)
        (𝓝[<] 1) (𝓝 (2 * (p - 4) * ∫ s in (0 : ℝ)..1, betaKernel b p 0 s)) :=
      (((continuousOn_primitive_betaKernel_zero hp0 hbp').continuousWithinAt
        (right_mem_Icc.mpr zero_le_one)).const_mul _).tendsto.mono_left hsub
    refine (Tendsto.atTop_add (Tendsto.pos_mul_atTop zero_lt_one h1 hpow) hint').congr fun u ↦ ?_
    dsimp [radSliceAux]; ring
  have hneg_left : ∀ u ∈ Ioc 0 u₀, radSliceAux b p u < 0 := fun u hu ↦
    radSliceAux_zero hp0 ▸ haux_anti ⟨le_rfl, hu₀_mem.1.le⟩ ⟨hu.1.le, hu.2⟩ hu.1
  have hev : ∀ᶠ x in 𝓝[<] 1, x ∈ Ioo u₀ 1 := Ioo_mem_nhdsLT hu₀_mem.2
  obtain ⟨u₁', hu₁'_mem, hu₁'_pos⟩ := (hev.and (haux_lim.eventually_gt_atTop 0)).exists
  obtain ⟨u₁, hu₁_mem, hu₁_eq⟩ := intermediate_value_Ioo hu₁'_mem.1.le
    (haux_cont.mono ((Icc_subset_Icc_left hu₀_mem.1.le).trans (Icc_subset_Ico_right hu₁'_mem.2)))
    ⟨hneg_left u₀ ⟨hu₀_mem.1, le_rfl⟩, hu₁'_pos⟩
  have hu₁0 : 0 < u₁ := hu₀_mem.1.trans hu₁_mem.1
  have hu₁1 : u₁ < 1 := hu₁_mem.2.trans hu₁'_mem.2
  have haux_neg : ∀ u ∈ Ioo 0 u₁, radSliceAux b p u < 0 := fun u hu ↦ by
    rcases le_or_gt u u₀ with hle | hgt
    · exact hneg_left u ⟨hu.1, hle⟩
    · exact hu₁_eq ▸ haux_mono ⟨hgt.le, hu.2.trans hu₁1⟩ ⟨hu₁_mem.1.le, hu₁1⟩ hu.2
  have haux_pos : ∀ u ∈ Ioo u₁ 1, 0 < radSliceAux b p u := fun u hu ↦
    hu₁_eq ▸ haux_mono ⟨hu₁_mem.1.le, hu₁1⟩ ⟨hu₁_mem.1.le.trans hu.1.le, hu.2⟩ hu.1
  let r₁ : ℝ := u₁ / (2 - u₁)
  have hr₁0 : 0 < r₁ := div_pos hu₁0 (by linarith)
  have hr₁1 : r₁ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hu_lt : ∀ {r : ℝ}, 0 < r → r < 1 →
      (2 * r / (1 + r) < u₁ ↔ r < r₁) ∧ (u₁ < 2 * r / (1 + r) ↔ r₁ < r) := by
    intro r hr0 hr1
    dsimp [r₁]; constructor
    · rw [div_lt_iff₀ (by linarith), lt_div_iff₀ (by linarith)]
      constructor <;> intro h <;> linarith
    · rw [lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
      constructor <;> intro h <;> linarith
  have hgap_cont := continuousOn_radSliceGap (b := b) (p := p) hp0 hbp'
  have hgap_anti : StrictAntiOn (radSliceGap b p) (Ioc 0 r₁) :=
    strictAntiOn_of_deriv_neg (convex_Ioc 0 r₁) (hgap_cont.mono (Ioc_subset_Ioc_right hr₁1.le))
      fun r hr ↦ by
        rw [interior_Ioc] at hr
        rw [(radSliceGap_hasDerivAt hp0 hbp' hr.1 (hr.2.trans hr₁1)).deriv]
        exact mul_neg_of_pos_of_neg (half_pos (Real.rpow_pos_of_pos hr.1 _))
          (haux_neg _ ⟨div_pos (by linarith [hr.1]) (by linarith [hr.1]),
            (hu_lt hr.1 (hr.2.trans hr₁1)).1.mpr hr.2⟩)
  have hgap_mono : StrictMonoOn (radSliceGap b p) (Icc r₁ 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc r₁ 1) (hgap_cont.mono (Icc_subset_Ioc_left hr₁0))
      fun r hr ↦ by
        rw [interior_Icc] at hr
        rw [(radSliceGap_hasDerivAt hp0 hbp' (hr₁0.trans hr.1) hr.2).deriv]
        exact mul_pos (half_pos (Real.rpow_pos_of_pos (hr₁0.trans hr.1) _))
          (haux_pos _ ⟨(hu_lt (hr₁0.trans hr.1) hr.2).2.mpr hr.1,
            (div_lt_one (by linarith [hr₁0, hr.1])).mpr (by linarith [hr.2])⟩)
  have hgap_neg : ∀ r ∈ Ico r₁ 1, radSliceGap b p r < 0 := fun r hr ↦
    radSliceGap_one b p ▸ hgap_mono ⟨hr.1, hr.2.le⟩ ⟨hr₁1.le, le_rfl⟩ hr.2
  have hgap_lim0 : Tendsto (radSliceGap b p) (𝓝[>] 0) atTop := by
    have hpow_neg : p - 4 + 2 / p < 0 := by
      have hmul : (p - (2 - Real.sqrt 2)) * (p - (2 + Real.sqrt 2)) = p ^ 2 - 4 * p + 2 := by
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two; nlinarith
      have h1 : 2 - Real.sqrt 2 < p := by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
      have hpoly : p ^ 2 - 4 * p + 2 < 0 := by
        rw [← hmul]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
      rw [show p - 4 + 2 / p = (p ^ 2 - 4 * p + 2) / p by field_simp [hp0.ne']]
      exact div_neg_of_neg_of_pos hpoly hp0
    have hpow_int : ∀ {u : ℝ}, 0 ≤ u → u < 1 →
        (p / 2) * u ^ (2 / p) ≤ ∫ s in (0 : ℝ)..u, betaKernel b p 0 s := fun {u} hu0 hu1 ↦ by
      have ha : 0 < 2 / p := by positivity
      have hi := intervalIntegral.integral_mono_on hu0
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 / p - 1))
        (intervalIntegrable_betaKernel (b := b) (p := p) (α := 0) (by norm_num) hp0
          (by linarith) ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1.le⟩) fun s hs ↦ by
          rw [betaKernel_def, show ((0 : ℝ) + 2) / p = 2 / p by norm_num]
          exact le_mul_of_one_le_right (Real.rpow_nonneg hs.1 _)
            (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith [hs.2, hu1])
              (by linarith [hs.1]) (sub_neg.mpr hb_lt).le)
      rwa [_root_.integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow ha.ne',
        sub_zero, div_eq_inv_mul, inv_div] at hi
    have hlim_rhs : Tendsto (fun r : ℝ ↦ (p / 2) * r ^ (p - 4 + 2 / p) +
        -(∫ s in (0 : ℝ)..1, betaKernel b p 0 s)) (𝓝[>] 0) atTop :=
      ((tendsto_rpow_neg_nhdsGT_zero hpow_neg).const_mul_atTop (half_pos hp0)).atTop_add
        tendsto_const_nhds
    refine tendsto_atTop_mono' _ ?_ hlim_rhs
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    have hu_mem := radSliceU_mem hr.1 hr.2
    have hpow_r : r ≤ 2 * r / (1 + r) :=
      (le_div_iff₀ (by linarith [hr.1])).mpr (by nlinarith [hr.1, hr.2])
    have hint_le : (p / 2) * r ^ (2 / p) ≤
        ∫ s in (0 : ℝ)..(2 * r / (1 + r)), betaKernel b p 0 s :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.1.le hpow_r (by positivity : 0 ≤ 2 / p))
        (by positivity)).trans (hpow_int hu_mem.1.le hu_mem.2)
    have hmul := mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hr.1.le (p - 4))
    have hexp : r ^ (p - 4) * ((p / 2) * r ^ (2 / p)) = (p / 2) * r ^ (p - 4 + 2 / p) := by
      rw [mul_left_comm, ← Real.rpow_add hr.1]
    dsimp only [radSliceGap]; linarith
  have hev0 : ∀ᶠ x in 𝓝[>] 0, x ∈ Ioo 0 r₁ := Ioo_mem_nhdsGT hr₁0
  obtain ⟨r₀, hr₀_mem, hr₀_pos⟩ := (hev0.and (hgap_lim0.eventually_gt_atTop 0)).exists
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Ioo' hr₀_mem.2.le
    (hgap_cont.mono ((Icc_subset_Ioc_left hr₀_mem.1).trans (Ioc_subset_Ioc_right hr₁1.le)))
    ⟨hgap_neg r₁ ⟨le_rfl, hr₁1⟩, hr₀_pos⟩
  have hc0 : 0 < c := hr₀_mem.1.trans hc_mem.1
  have hc1 : c < 1 := hc_mem.2.trans hr₁1
  refine ⟨c, ⟨hc0, hc1⟩, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · exact hc_eq ▸ hgap_anti ⟨hr.1, hr.2.le.trans hc_mem.2.le⟩ ⟨hc0, hc_mem.2.le⟩ hr.2
  · rcases le_or_gt r r₁ with hle | hgt
    · exact hc_eq ▸ hgap_anti.antitoneOn ⟨hc0, hc_mem.2.le⟩ ⟨hc0.trans_le hr.1, hle⟩ hr.1
    · exact (hgap_neg r ⟨hgt.le, hr.2⟩).le

/-- **Quadratic nonpositivity criterion for `radSliceGap`**: if `0 ≤ b`, `0 < p`,
`2 / (b + 1) < p`, and `radSliceQuad b p u ≥ 0` on `[0, 1]`, then `radSliceGap b p r ≤ 0` for all
`r ∈ (0, 1)`. -/
theorem radSliceGap_nonpos_of_quad_nonneg {b p : ℝ} (hb : 0 ≤ b) (hp0 : 0 < p)
    (hbp : 2 / (b + 1) < p) (hQ : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ radSliceQuad b p u) :
    ∀ r ∈ Ioo (0 : ℝ) 1, radSliceGap b p r ≤ 0 := by
  have hb1 : 0 < b + 1 := by linarith
  have hbp' : 2 < p * (b + 1) := (div_lt_iff₀ hb1).mp hbp
  have haux_cont := continuousOn_radSliceAux (b := b) (p := p) hp0 hbp'
  have haux_mono : MonotoneOn (radSliceAux b p) (Ico 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1) haux_cont
      (fun u hu ↦ by rw [interior_Ico] at hu; exact (hasDerivAt_radSliceAux hp0 hbp' hu.1
        hu.2).hasDerivWithinAt)
      (fun u hu ↦ by
        rw [interior_Ico] at hu
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
          (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)) (hQ u ⟨hu.1.le, hu.2.le⟩))
  have haux_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ radSliceAux b p u := fun u hu ↦
    radSliceAux_zero hp0 ▸ haux_mono ⟨le_rfl, zero_lt_one⟩ ⟨hu.1.le, hu.2⟩ hu.1.le
  have hgap_mono : MonotoneOn (radSliceGap b p) (Ioc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 1)
      (continuousOn_radSliceGap (b := b) (p := p) hp0 hbp')
      (fun r hr ↦ by rw [interior_Ioc] at hr; exact (radSliceGap_hasDerivAt hp0 hbp' hr.1
        hr.2).hasDerivWithinAt)
      (fun r hr ↦ by
        rw [interior_Ioc] at hr
        exact mul_nonneg (div_nonneg (Real.rpow_nonneg hr.1.le _) zero_le_two)
          (haux_nn _ (radSliceU_mem hr.1 hr.2)))
  intro r hr
  exact radSliceGap_one b p ▸ hgap_mono ⟨hr.1, hr.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hr.2.le

/-- **Callback-free `α = 0` horocycle-radius exact norm (`p < 2 + √2`)**: for `0 ≤ b`, `1 < p`,
`2 / (b + 1) < p`, `p < 2 + √2`, and `b < 2 / p`, if `s ↦ betaKernel b p 0 s * ∫ r in
Ioo (s / (2 - s)) 1, r ^ (p - 3)` is integrable on `(0, 1)` and the horocycle integral satisfies
`∫ s in 0..1, betaKernel b p 0 s * ∫ r in (s / (2 - s))..1, r ^ (p - 3) ≤ (1 / 2) * B(2 / p,
b + 1 - 2 / p)`, then `‖genHilbertCLM b p 0‖ = B(2 / p, b + 1 - 2 / p)`. -/
theorem norm_genHilbertCLM_alpha_zero_eq_beta_of_lt_two_add_sqrt_two {b p : ℝ} [Fact (1 ≤ p)]
    (hb : 0 ≤ b) (hp : 1 < p) (hbp : 2 / (b + 1) < p) (hp_lt : p < 2 + Real.sqrt 2)
    (hb_lt : b < 2 / p)
    (hInt : IntegrableOn
      (fun s : ℝ ↦ betaKernel b p 0 s * ∫ r in Ioo (s / (2 - s)) 1, r ^ (p - 3))
      (Ioo (0 : ℝ) 1) volume)
    (hIneq : ∫ s in (0 : ℝ)..1,
        betaKernel b p 0 s * (∫ r in (s / (2 - s) : ℝ)..1, r ^ (p - 3)) ≤
      (1 / 2) * beta (2 / p) (b + 1 - 2 / p)) :
    ‖genHilbertCLM b p 0 hp (by have := (div_lt_iff₀ (by linarith)).mp hbp; linarith)‖ =
      beta (2 / p) (b + 1 - 2 / p) := by
  obtain ⟨c, hc_mem, hc_pos, hc_neg⟩ :=
    radSliceGap_crossing_of_lt_two_add_sqrt_two hb hp hbp hp_lt hb_lt
  exact norm_genHilbertCLM_alpha_zero_eq_beta_of_radSliceGap_aux hb hp hbp hInt
    (Or.inr ⟨c, hc_mem, fun r hr ↦ (hc_pos r hr).le, hc_neg, hIneq⟩)

/-- **Callback-free `α = 0` horocycle-radius exact norm (`radSliceQuad ≥ 0`)**: for `0 ≤ b`,
`1 < p`, `2 / (b + 1) < p`, if `radSliceQuad b p u ≥ 0` on `[0, 1]` and `s ↦ betaKernel b p 0 s *
∫ r in Ioo (s / (2 - s)) 1, r ^ (p - 3)` is integrable on `(0, 1)`, then
`‖genHilbertCLM b p 0‖ = B(2 / p, b + 1 - 2 / p)`. -/
theorem norm_genHilbertCLM_alpha_zero_eq_beta_of_quad_nonneg {b p : ℝ} [Fact (1 ≤ p)]
    (hb : 0 ≤ b) (hp : 1 < p) (hbp : 2 / (b + 1) < p)
    (hQ : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ radSliceQuad b p u)
    (hInt : IntegrableOn
      (fun s : ℝ ↦ betaKernel b p 0 s * ∫ r in Ioo (s / (2 - s)) 1, r ^ (p - 3))
      (Ioo (0 : ℝ) 1) volume) :
    ‖genHilbertCLM b p 0 hp (by have := (div_lt_iff₀ (by linarith)).mp hbp; linarith)‖ =
      beta (2 / p) (b + 1 - 2 / p) :=
  norm_genHilbertCLM_alpha_zero_eq_beta_of_radSliceGap_aux hb hp hbp hInt
    (Or.inl (radSliceGap_nonpos_of_quad_nonneg hb (zero_lt_one.trans hp) hbp hQ))

/-- **Sub-threshold intended-domain non-vacuity witness for `radSliceGap`**: at `b = 0` and
`p = 7 / 2 < 2 + √3 = pThreshold 0`, `radSliceGap 0 (7 / 2) r ≤ 0` for all `r ∈ (0, 1)`. -/
theorem radSliceGap_zero_seven_halves_nonpos :
    ∀ r ∈ Ioo (0 : ℝ) 1, radSliceGap 0 (7 / 2) r ≤ 0 := by
  refine radSliceGap_nonpos_of_quad_nonneg le_rfl (by norm_num) (by norm_num) fun u _ ↦ ?_
  rw [show radSliceQuad 0 (7 / 2) u = (u - 2 / 7) ^ 2 + 3 / 49 by rw [radSliceQuad_def]; ring]
  positivity

/-- **Sub-threshold exact norm evaluation at `b = 0, p = 7 / 2 < 2 + √3`**:
`7 / 2 < pThreshold 0` and `‖genHilbertCLM 0 (7 / 2) 0‖ = B(4 / 7, 3 / 7)`. -/
theorem norm_genHilbertCLM_zero_seven_halves_eq_beta :
    (7 / 2 : ℝ) < pThreshold 0 ∧
      ‖genHilbertCLM 0 (7 / 2) 0 (by norm_num) (by norm_num)‖ = beta (4 / 7) (3 / 7) := by
  refine ⟨by
    rw [pThreshold_zero]; linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (3 / 2 : ℝ) ^ 2 < 3)],
    ?_⟩
  have hfull : IntegrableOn (fun r : ℝ ↦ r ^ ((7 / 2 : ℝ) - 3)) (Ioo (0 : ℝ) 1) volume :=
    (Real.continuous_rpow_const (by norm_num)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hanti : AntitoneOn (fun s : ℝ ↦ ∫ r in Ioo (s / (2 - s)) 1, r ^ ((7 / 2 : ℝ) - 3))
      (Ioo (0 : ℝ) 1) := fun s₁ hs₁ s₂ hs₂ h12 ↦
    setIntegral_mono_set (hfull.mono_set (Ioo_subset_Ioo_left
      (div_nonneg hs₁.1.le (by linarith [hs₁.2]))))
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ Real.rpow_nonneg
        ((div_pos hs₁.1 (by linarith [hs₁.2])).trans hr.1).le _)
      (Eventually.of_forall (Ioo_subset_Ioo_left (by
        rw [div_le_div_iff₀ (by linarith [hs₁.2]) (by linarith [hs₂.2])]; nlinarith)))
  have hInt : IntegrableOn
      (fun s : ℝ ↦ betaKernel 0 (7 / 2) 0 s * ∫ r in Ioo (s / (2 - s)) 1, r ^ ((7 / 2 : ℝ) - 3))
      (Ioo (0 : ℝ) 1) volume := by
    have hm : AEStronglyMeasurable
        (fun s : ℝ ↦ betaKernel 0 (7 / 2) 0 s * ∫ r in Ioo (s / (2 - s)) 1, r ^ ((7 / 2 : ℝ) - 3))
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ((continuousOn_betaKernel 0 (7 / 2) 0).aestronglyMeasurable measurableSet_Ioo).mul
        (((aemeasurable_restrict_of_monotoneOn measurableSet_Ioo fun _ h₁ _ h₂ h12 ↦
          neg_le_neg (hanti h₁ h₂ h12)).aestronglyMeasurable.neg).congr
          (Eventually.of_forall fun _ ↦ neg_neg _))
    refine ((integrableOn_Ioo_betaKernel (b := 0) (p := 7 / 2) (α := 0) (by norm_num)
      (by norm_num) (by norm_num)).mul_const
        (∫ r in Ioo (0 : ℝ) 1, r ^ ((7 / 2 : ℝ) - 3))).mono' hm
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
    have hgs0 : 0 ≤ s / (2 - s) := div_nonneg hs.1.le (by linarith [hs.2])
    rw [Real.norm_of_nonneg (mul_nonneg (betaKernel_nonneg 0 (7 / 2) 0 hs.1.le hs.2.le)
      (setIntegral_nonneg measurableSet_Ioo fun r hr ↦ Real.rpow_nonneg (hgs0.trans hr.1.le) _))]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hfull
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ Real.rpow_nonneg hr.1.le _)
      (Eventually.of_forall (Ioo_subset_Ioo_left hgs0)))
      (betaKernel_nonneg 0 (7 / 2) 0 hs.1.le hs.2.le)
  exact (norm_genHilbertCLM_alpha_zero_eq_beta_of_quad_nonneg (b := 0) (p := 7 / 2) le_rfl
    (by norm_num) (by norm_num) (fun u _ ↦ by
      rw [show radSliceQuad 0 (7 / 2) u = (u - 2 / 7) ^ 2 + 3 / 49 by
        rw [radSliceQuad_def]; ring]
      positivity) hInt).trans (by norm_num)
end Proposition311

end Papers.arxiv_2609_04833
end
