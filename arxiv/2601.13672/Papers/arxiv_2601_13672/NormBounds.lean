/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlong Bao, Liu Tian, Hasi Wulan, "The
   norm of the Hilbert matrix operator on Bergman spaces", arXiv:2601.13672,
   https://arxiv.org/abs/2601.13672, DOI: https://doi.org/10.4153/S0008439526101751. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13672.AuxiliaryFunction
public import PaperLib.Analysis.Complex.DiskSpace.HilbertMatrix

import PaperLib.Analysis.Complex.DiskSpace.HilbertComposition
import PaperLib.Analysis.Complex.DiskSpace.HilbertLowerBound
import PaperLib.Analysis.Complex.DiskSpace.HilbertMatrixIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hilbert Matrix Operator Norm on Weighted Bergman Spaces

Formalizes the main operator-norm theorems of Bao, Tian, and Wulan (`arXiv:2601.13672v1`) for
the Hilbert matrix operator `Complex.DiskWeightedBergmanSpace.hilbertMatrixCLM` on
`Complex.DiskWeightedBergmanSpace p α`:

* Theorem A (`hilbertLowerBound`, Karapetrović 2018 Theorem 1.1):
  $\pi / \sin((\alpha + 2)\pi / p) \le \|\mathcal{H}\|_{A_\alpha^p}$.
* Radial annulus majorant `kernelK` ($K_{p,\alpha}(t)$), radial norm integral `radialNormJ`
  ($J_{p,\alpha} = (\alpha + 1)\|f\|_{A_\alpha^p}^p$), elementary concavity inequality, Fubini
  reduction to `auxF`, and the general upper bound `norm_hilbertMatrixCLM_le_of_auxF_nonpos`.
* Proposition 2.1 (`norm_hilbertMatrixCLM_eq_of_alphaLow_le_le_alphaUp`):
  exact operator norm on the $\alpha(p)$-band $\max\{\alpha_{\mathrm{low}}(p), 0\} \le \alpha \le
  \alpha_{\mathrm{up}}(p)$ (under the repaired hypothesis $1/2 < p$, $6 p^2 - 11 p + 4 \ge 0$,
  $p \neq 1/3$).
* Proposition 3.1 (`norm_hilbertMatrixCLM_eq_of_pCurve_le`):
  exact operator norm on the $p(\alpha)$-region $\alpha \ge 0$, $p \ge p_3(\alpha)$.
* Theorem 4.1 (`norm_hilbertMatrixCLM_eq_of_zero_le_le_alphaUp`):
  exact operator norm on the full region $0 \le \alpha \le \alpha_{\mathrm{up}}(p)$ (under
  $1/2 < p$, $6 p^2 - 11 p + 4 \ge 0$, $p \neq 1/3$).
* Concrete joint-satisfiability witnesses for Remark 3 (`p = 17, α = 9` and `p = 20, α = 9`) and
  comparison corollaries for Remark 5 and Section 4.

## Source correspondence

* `BTW2026arXiv.tex` (`arXiv:2601.13672v1`):
  - Theorem `\ref{1ower bound}`: `hilbertLowerBound`.
  - Section 2 proof (`\eqref{C1}`--`\eqref{X2}`): `kernelK`, `radialNormJ`, `radialNormJ_eq`,
    `rpow_sub_rpow_le_of_nonneg_of_pos`, `norm_hilbertMatrixCLM_le_of_auxF_nonpos`.
  - Proposition `\ref{1main}`: `norm_hilbertMatrixCLM_eq_of_alphaLow_le_le_alphaUp`.
  - Proposition `\ref{2main}`: `norm_hilbertMatrixCLM_eq_of_pCurve_le`.
  - Theorem `\ref{corr}`: `norm_hilbertMatrixCLM_eq_of_zero_le_le_alphaUp`.
  - Remark 3 & Remark 5 & Section 4 (`\eqref{ZZZZ:::1}`):
    `norm_hilbertMatrixCLM_witness_17_9`, `norm_hilbertMatrixCLM_witness_20_9`,
    `norm_hilbertMatrixCLM_eq_on_pCurve_Ico_pCurveDK`,
    `norm_hilbertMatrixCLM_eq_of_le_max_prev_curves`.

## Formalization Notes

* Remark 1, Proposition 2.1, and Theorem 4.1 omit the
  condition $1 / 2 < p$ alongside $6 p^2 - 11 p + 4 \ge 0$ and $p \neq 1/3$; see
  `Papers/arxiv_2601_13672/Curves.lean` (`errata_remark1_counterexample_one_half`,
  `errata_remark1_counterexample_four_elevenths`, `alphaUp_lt_sub_two_iff`) and
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Complex.DiskWeightedBergmanSpace MeasureTheory Metric Set
open scoped Real

namespace Papers.arxiv_2601_13672

/-! ### Karapetrović Lower Bound (Theorem A) -/

/-- Karapetrović's lower bound (Theorem A / Theorem `\ref{1ower bound}`): for
$1 < \alpha + 2 < p$ (with $1 \le p$ and $-1 < \alpha$),
$\pi / \sin((\alpha + 2)\pi / p) \le \|\mathcal{H}\|_{A_\alpha^p}$. -/
theorem hilbertLowerBound {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα2 : 1 < α + 2) (hpα : α + 2 < p) :
    Real.pi / Real.sin ((α + 2) * Real.pi / p) ≤ ‖hilbertMatrixCLM p α hα2 hpα‖ :=
  norm_hilbertMatrixCLM_ge_pi_div_sin hα2 hpα

/-! ### Radial Kernel $K_{p,\alpha}(t)$, Norm Integral $J_{p,\alpha}$, and Concavity -/

/-- Radial annulus majorant $K_{p,\alpha}(t)$ appearing in the proof of Proposition 2.1. -/
def kernelK (p α t : ℝ) (f : DiskWeightedBergmanSpace p α) : ℝ :=
  2 * (α + 1) *
    ∫ r in Ioo (t / (2 - t)) 1,
      (1 - r ^ 2 - (1 - r) ^ 2 / (1 - t)) ^ α * r ^ (p - 3 - 2 * α) *
        Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r

/-- Definitional expansion of `kernelK`. -/
theorem kernelK_def (p α t : ℝ) (f : DiskWeightedBergmanSpace p α) :
    kernelK p α t f =
      2 * (α + 1) *
        ∫ r in Ioo (t / (2 - t)) 1,
          (1 - r ^ 2 - (1 - r) ^ 2 / (1 - t)) ^ α * r ^ (p - 3 - 2 * α) *
            Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := by
  rfl

/-- Normalized radial norm integral
$J_{p,\alpha} = 2(\alpha + 1) \int_0^1 M_p^p(r, f) (1 - r^2)^\alpha r\,\mathrm{d}r$. -/
def radialNormJ (p α : ℝ) (f : DiskWeightedBergmanSpace p α) : ℝ :=
  2 * (α + 1) *
    ∫ r in Ioo (0 : ℝ) 1,
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r * (1 - r ^ 2) ^ α * r

/-- Definitional expansion of `radialNormJ`. -/
theorem radialNormJ_def (p α : ℝ) (f : DiskWeightedBergmanSpace p α) :
    radialNormJ p α f =
      2 * (α + 1) *
        ∫ r in Ioo (0 : ℝ) 1,
          Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r * (1 - r ^ 2) ^ α * r := by
  rfl

/-- Exact norm identity `radialNormJ p α f = (α + 1) * ‖f‖ ^ p`, matching the paper's
$(\alpha + 1)$-normalized $A_\alpha^p$ norm. -/
theorem radialNormJ_eq {p α : ℝ} [Fact (1 ≤ p)]
    (f : DiskWeightedBergmanSpace p α) :
    radialNormJ p α f = (α + 1) * ‖f‖ ^ p := by
  rw [f.norm_rpow_eq_integral,
    integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real f.integrable_norm_rpow,
    radialNormJ_def, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  ring

/-- Elementary concavity inequality (`\cite[p. 39]{HLP}`): for `0 ≤ x`, `0 < y`, and
`0 < β ≤ 1`, we have $x^\beta - y^\beta \le \beta y^{\beta - 1}(x - y)$. -/
theorem rpow_sub_rpow_le_of_nonneg_of_pos {x y β : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    x ^ β - y ^ β ≤ β * y ^ (β - 1) * (x - y) := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted hβ0.le (sub_nonneg.mpr hβ1)
    (div_nonneg hx hy.le) zero_le_one (add_sub_cancel β 1)
  rw [Real.one_rpow, mul_one, Real.div_rpow hx hy.le] at hgm
  have hmul := mul_le_mul_of_nonneg_right hgm (Real.rpow_pos_of_pos hy β).le
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hy β).ne'] at hmul
  have hy_sub : y ^ (β - 1) = y ^ β * y⁻¹ := by
    rw [← Real.rpow_neg_one y, ← Real.rpow_add hy, sub_eq_add_neg]
  have hrhs : (β * (x / y) + (1 - β) * 1) * y ^ β = y ^ β + β * y ^ (β - 1) * (x - y) := by
    rw [hy_sub]; field_simp [hy.ne']; ring
  linarith

/-! ### Private Radial Integrability, Annulus Majorant, and Fubini Lemmas -/

private lemma circleAverage_norm_rpow_nonneg {p α : ℝ} (f : DiskWeightedBergmanSpace p α)
    (r : ℝ) : 0 ≤ Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r :=
  Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p

private lemma aestronglyMeasurable_circleAverage_norm_rpow {p α : ℝ} [Fact (1 ≤ p)]
    (f : DiskWeightedBergmanSpace p α) :
    AEStronglyMeasurable (fun r : ℝ ↦ Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hrad := integrableOn_radial_circleAverage_weighted f.integrable_norm_rpow
  have hinv_meas : Measurable (fun r : ℝ ↦ (2 * r * (1 - r ^ 2) ^ α)⁻¹) :=
    ((measurable_const.mul measurable_id).mul
      ((measurable_const.sub (measurable_id.pow_const 2)).pow_const α)).inv
  refine (hinv_meas.aestronglyMeasurable.mul hrad.aestronglyMeasurable).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hden_pos : 0 < 2 * r * (1 - r ^ 2) ^ α :=
    mul_pos (mul_pos two_pos hr.1) (Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2]) α)
  dsimp only [Pi.mul_apply]
  rw [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul]

private lemma integrableOn_kernelK_and_norm_rpow_le {p α t : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα0 : 0 ≤ α) (ht0 : 0 < t) (ht1 : t < 1) (f : DiskWeightedBergmanSpace p α) :
    IntegrableOn (fun r : ℝ ↦ (1 - r ^ 2 - (1 - r) ^ 2 / (1 - t)) ^ α * r ^ (p - 3 - 2 * α) *
        Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) (Ioo (t / (2 - t)) 1) volume ∧
      0 ≤ kernelK p α t f ∧
      ‖hilbertWeightedCompCLM p α ht0 ht1 f‖ ^ p ≤
        (t ^ (α + 2 - p) / (1 - t) ^ (α + 2)) * ((α + 1)⁻¹ * kernelK p α t f) := by
  have hα : -1 < α := Fact.out
  have hα1 : 0 < α + 1 := by linarith
  let a : ℝ := t / (2 - t)
  have ha0 : 0 < a := div_pos ht0 (by linarith)
  have ha1 : a < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let A : Set ℂ := {w ∈ ball (0 : ℂ) 1 | a < ‖w‖}
  have hA_meas : MeasurableSet A :=
    (isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)).measurableSet
  let G : ℂ → ℝ := fun w ↦
    (1 - ‖w‖ ^ 2 - (1 - ‖w‖) ^ 2 / (1 - t)) ^ α * ‖f w‖ ^ p * ‖w‖ ^ (p - 4 - 2 * α)
  have hG_int : IntegrableOn G A diskAreaMeasure :=
    integrableOn_hilbertAnnulus_norm_rpow hα0 ht0 ht1 f
  have hG_ind_int : Integrable (A.indicator G) diskAreaMeasure :=
    (integrable_indicator_iff hA_meas).mpr hG_int
  have h_rad_int : IntegrableOn (fun r : ℝ ↦ 2 * r * Real.circleAverage (A.indicator G) 0 r)
      (Ioo (0 : ℝ) 1) volume := integrableOn_radial_circleAverage hG_ind_int
  have h_lo_zero : ∀ r ∈ Ioo (0 : ℝ) a, Real.circleAverage (A.indicator G) 0 r = 0 := by
    intro r hr
    refine Real.circleAverage_const_on_circle fun w hw ↦ ?_
    have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr.1] using hw
    exact indicator_of_notMem (fun hmem ↦ by linarith [hmem.2, hr.2]) _
  have h_hi_eq : ∀ r ∈ Ioo a 1,
      2 * r * Real.circleAverage (A.indicator G) 0 r =
        2 * ((1 - r ^ 2 - (1 - r) ^ 2 / (1 - t)) ^ α * r ^ (p - 3 - 2 * α) *
          Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) := by
    intro r hr
    have hr0 : 0 < r := ha0.trans hr.1
    have havg : Real.circleAverage (A.indicator G) 0 r =
        ((1 - r ^ 2 - (1 - r) ^ 2 / (1 - t)) ^ α * r ^ (p - 4 - 2 * α)) *
          Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := by
      rw [← smul_eq_mul, ← Real.circleAverage_smul]
      refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
      have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hw
      have hwA : w ∈ A := ⟨mem_ball_zero_iff.mpr (hwn ▸ hr.2), hwn ▸ hr.1⟩
      dsimp only [Pi.smul_apply, G]
      rw [indicator_of_mem hwA, hwn, smul_eq_mul]
      ring
    have hrpow : r * r ^ (p - 4 - 2 * α) = r ^ (p - 3 - 2 * α) := by
      calc r * r ^ (p - 4 - 2 * α)
          = r ^ (1 : ℝ) * r ^ (p - 4 - 2 * α) := by rw [Real.rpow_one]
        _ = r ^ (1 + (p - 4 - 2 * α)) := (Real.rpow_add hr0 1 (p - 4 - 2 * α)).symm
        _ = r ^ (p - 3 - 2 * α) := by congr 1; ring
    rw [havg]
    calc 2 * r * (((1 - r ^ 2 - (1 - r) ^ 2 / (1 - t)) ^ α * r ^ (p - 4 - 2 * α)) *
          Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r)
        = 2 * ((1 - r ^ 2 - (1 - r) ^ 2 / (1 - t)) ^ α * (r * r ^ (p - 4 - 2 * α)) *
            Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) := by ring
      _ = 2 * ((1 - r ^ 2 - (1 - r) ^ 2 / (1 - t)) ^ α * r ^ (p - 3 - 2 * α) *
            Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) := by rw [hrpow]
  have hint_ker : IntegrableOn
      (fun r : ℝ ↦ (1 - r ^ 2 - (1 - r) ^ 2 / (1 - t)) ^ α * r ^ (p - 3 - 2 * α) *
        Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) (Ioo a 1) volume := by
    have hhi := Integrable.const_mul (h_rad_int.mono_set (Ioo_subset_Ioo_left ha0.le)) (2⁻¹ : ℝ)
    refine IntegrableOn.congr_fun hhi (fun r hr ↦ ?_) measurableSet_Ioo
    rw [h_hi_eq r hr, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
  have h_ann_eq : ∫ w in A, G w ∂diskAreaMeasure = (α + 1)⁻¹ * kernelK p α t f := by
    have hIoc_rad := (integrableOn_Ioc_iff_integrableOn_Ioo).mpr h_rad_int
    have hsplit : ∫ r in Ioo (0 : ℝ) 1, 2 * r * Real.circleAverage (A.indicator G) 0 r =
        (∫ r in Ioo (0 : ℝ) a, 2 * r * Real.circleAverage (A.indicator G) 0 r) +
          ∫ r in Ioo a 1, 2 * r * Real.circleAverage (A.indicator G) 0 r := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc ha0.le ha1.le,
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hIoc_rad.mono_set (Ioc_subset_Ioc_right ha1.le))
          (hIoc_rad.mono_set (Ioc_subset_Ioc_left ha0.le)),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have h0_int : ∫ r in Ioo (0 : ℝ) a, 2 * r * Real.circleAverage (A.indicator G) 0 r = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by rw [h_lo_zero r hr, mul_zero],
        integral_zero]
    rw [← integral_indicator hA_meas, integral_diskAreaMeasure_eq_integral_circleAverage_real
      hG_ind_int, hsplit, h0_int, zero_add,
      setIntegral_congr_fun measurableSet_Ioo h_hi_eq, integral_const_mul, kernelK_def]
    dsimp only [a]
    rw [← mul_assoc, show (α + 1)⁻¹ * (2 * (α + 1)) = 2 by field_simp [hα1.ne']]
  have hK_nn : 0 ≤ kernelK p α t f := by
    rw [kernelK_def]
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun r hr ↦ ?_)
    have hrad_nn := (radial_hilbertMajorant_pos ht1 hr.1 hr.2).le
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hrad_nn _)
      (Real.rpow_nonneg (ha0.trans hr.1).le _)) (circleAverage_norm_rpow_nonneg f r)
  have hnorm_le := (norm_rpow_hilbertWeightedCompCLM_le_of_nonneg hα0 ht0 ht1 f).trans_eq
    (by rw [h_ann_eq])
  exact ⟨hint_ker, hK_nn, hnorm_le⟩

private lemma integrableOn_radialMajorant {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα0 : 0 ≤ α) (hpα : α + 2 < p) (f : DiskWeightedBergmanSpace p α) :
    IntegrableOn (fun r : ℝ ↦ (1 - r) ^ α * r ^ (p - 3 - α) *
        Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) (Ioo (0 : ℝ) 1) volume := by
  have hp0 : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hM_meas := aestronglyMeasurable_circleAverage_norm_rpow f
  have hg_meas : AEStronglyMeasurable (fun r : ℝ ↦ (1 - r) ^ α * r ^ (p - 3 - α) *
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((((measurable_const.sub measurable_id).pow_const α).mul
      (measurable_id.pow_const (p - 3 - α))).aestronglyMeasurable).mul hM_meas
  obtain ⟨C₀, _, hC₀⟩ := exists_norm_eval_le_on_compact (isCompact_closedBall (0 : ℂ) (1 / 2))
    (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1)) (p := p) (α := α)
  have hint_lo : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ α * r ^ (p - 3 - α) *
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) (Ioo (0 : ℝ) (1 / 2)) volume := by
    have hrpow_int : IntegrableOn (fun r : ℝ ↦ r ^ (p - 3 - α)) (Ioo (0 : ℝ) (1 / 2)) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr (by linarith)
    refine (hrpow_int.const_mul ((C₀ * ‖f‖) ^ p)).mono'
      (hg_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right (by norm_num)) le_rfl))
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
    have hr0 : 0 < r := hr.1
    have hr1 : r < 1 := hr.2.trans (by norm_num)
    have h1r_le : (1 - r) ^ α ≤ 1 := Real.rpow_le_one (sub_nonneg.mpr hr1.le) (by linarith) hα0
    have hci : CircleIntegrable (fun z ↦ ‖f z‖ ^ p) 0 r := by
      refine ContinuousOn.circleIntegrable' ?_
      have hsub : sphere (0 : ℂ) |r| ⊆ ball (0 : ℂ) 1 := fun z hz ↦ by
        rw [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hz
        exact mem_ball_zero_iff.mpr (hz ▸ hr1)
      exact (f.continuousOn.mono hsub).norm.rpow_const fun _ _ ↦ Or.inr hp0.le
    have hM_le : Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r ≤ (C₀ * ‖f‖) ^ p := by
      refine Real.circleAverage_mono_on_of_le_circle hci fun z hz ↦ ?_
      rw [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hz
      have hzK : z ∈ closedBall (0 : ℂ) (1 / 2) := mem_closedBall_zero_iff.mpr (hz ▸ hr.2.le)
      exact Real.rpow_le_rpow (norm_nonneg _) (hC₀ f z hzK) hp0.le
    have hnn : 0 ≤ (1 - r) ^ α * r ^ (p - 3 - α) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hr1).le _) (Real.rpow_nonneg hr0.le _))
        (circleAverage_norm_rpow_nonneg f r)
    rw [Real.norm_of_nonneg hnn]
    calc (1 - r) ^ α * r ^ (p - 3 - α) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r
        ≤ 1 * r ^ (p - 3 - α) * (C₀ * ‖f‖) ^ p :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1r_le (Real.rpow_nonneg hr0.le _)) hM_le
            (circleAverage_norm_rpow_nonneg f r)
            (mul_nonneg zero_le_one (Real.rpow_nonneg hr0.le _))
      _ = (C₀ * ‖f‖) ^ p * r ^ (p - 3 - α) := by ring
  have hint_hi : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ α * r ^ (p - 3 - α) *
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) (Ioo (1 / 2) 1) volume := by
    let C₁ : ℝ := max 1 ((1 / 2 : ℝ) ^ (p - 3 - α))
    have hrad := (integrableOn_radial_circleAverage_weighted f.integrable_norm_rpow).mono_set
      (Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 1 / 2))
    refine (hrad.const_mul C₁).mono'
      (hg_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left (by norm_num)) le_rfl))
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
    have hr0 : 0 < r := lt_trans (by norm_num) hr.1
    have h1r : 0 < 1 - r := sub_pos.mpr hr.2
    have h1r_le : (1 - r) ^ α ≤ (1 - r ^ 2) ^ α :=
      Real.rpow_le_rpow h1r.le (by nlinarith [hr.1, hr.2]) hα0
    have hrpow_le : r ^ (p - 3 - α) ≤ C₁ := by
      rcases le_or_gt (p - 3 - α) 0 with hexp | hexp
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hr.1.le hexp).trans (le_max_right _ _)
      · exact (Real.rpow_le_one hr0.le hr.2.le hexp.le).trans (le_max_left _ _)
    have hnn : 0 ≤ (1 - r) ^ α * r ^ (p - 3 - α) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg h1r.le _) (Real.rpow_nonneg hr0.le _))
        (circleAverage_norm_rpow_nonneg f r)
    rw [Real.norm_of_nonneg hnn]
    calc (1 - r) ^ α * r ^ (p - 3 - α) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r
        ≤ (1 - r ^ 2) ^ α * C₁ * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1r_le hrpow_le (Real.rpow_nonneg hr0.le _)
            (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _)) (circleAverage_norm_rpow_nonneg f r)
      _ ≤ (1 - r ^ 2) ^ α * C₁ * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r * (2 * r) :=
          le_mul_of_one_le_right (mul_nonneg (mul_nonneg (Real.rpow_nonneg
            (by nlinarith [hr.1, hr.2]) _) (le_trans zero_le_one (le_max_left _ _)))
            (circleAverage_norm_rpow_nonneg f r)) (by linarith [hr.1])
      _ = C₁ * (2 * r * (1 - r ^ 2) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) := by ring
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
    ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  exact ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint_lo).union
    ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint_hi)

private lemma integrableOn_radialLower {p α : ℝ} [Fact (1 ≤ p)] (hα0 : 0 ≤ α)
    (f : DiskWeightedBergmanSpace p α) :
    IntegrableOn (fun r : ℝ ↦ (1 - r) ^ α * r ^ (α / 2 + 1) *
        Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) (Ioo (0 : ℝ) 1) volume := by
  have hM_meas := aestronglyMeasurable_circleAverage_norm_rpow f
  have h_meas : AEStronglyMeasurable (fun r : ℝ ↦ (1 - r) ^ α * r ^ (α / 2 + 1) *
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((((measurable_const.sub measurable_id).pow_const α).mul
      (measurable_id.pow_const (α / 2 + 1))).aestronglyMeasurable).mul hM_meas
  refine ((integrableOn_radial_circleAverage_weighted f.integrable_norm_rpow).const_mul
    (2⁻¹ : ℝ)).mono' h_meas ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have h1r_le : (1 - r) ^ α ≤ (1 - r ^ 2) ^ α :=
    Real.rpow_le_rpow h1r.le (by nlinarith [hr.1, hr.2]) hα0
  have hr_le : r ^ (α / 2 + 1) ≤ r := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2.le
      (by linarith : (1 : ℝ) ≤ α / 2 + 1)
  have hnn : 0 ≤ (1 - r) ^ α * r ^ (α / 2 + 1) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg h1r.le _) (Real.rpow_nonneg hr.1.le _))
      (circleAverage_norm_rpow_nonneg f r)
  rw [Real.norm_of_nonneg hnn]
  calc (1 - r) ^ α * r ^ (α / 2 + 1) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r
      ≤ (1 - r ^ 2) ^ α * r * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1r_le hr_le (Real.rpow_nonneg hr.1.le _)
          (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _)) (circleAverage_norm_rpow_nonneg f r)
    _ = 2⁻¹ * (2 * r * (1 - r ^ 2) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) := by ring

private lemma kernelK_le_radialMajorant {p α t : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα0 : 0 ≤ α) (hpα : α + 2 < p) (ht0 : 0 < t) (ht1 : t < 1)
    (f : DiskWeightedBergmanSpace p α) :
    kernelK p α t f ≤ 2 ^ (α + 1) * (α + 1) *
      ∫ r in Ioo (t / (2 - t)) 1,
        (1 - r) ^ α * r ^ (p - 3 - α) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := by
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have ha0 : 0 ≤ t / (2 - t) := div_nonneg ht0.le (by linarith)
  have hint_K := (integrableOn_kernelK_and_norm_rpow_le hα0 ht0 ht1 f).1
  have hint_maj := (integrableOn_radialMajorant hα0 hpα f).mono_set (Ioo_subset_Ioo_left ha0)
  rw [kernelK_def]
  have hmono :
      ∫ r in Ioo (t / (2 - t)) 1,
        (1 - r ^ 2 - (1 - r) ^ 2 / (1 - t)) ^ α * r ^ (p - 3 - 2 * α) *
          Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r ≤
      ∫ r in Ioo (t / (2 - t)) 1,
        (2 : ℝ) ^ α * ((1 - r) ^ α * r ^ (p - 3 - α) *
          Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) := by
    refine setIntegral_mono_on hint_K (hint_maj.const_mul _) measurableSet_Ioo fun r hr ↦ ?_
    have hr0 : 0 < r := lt_of_le_of_lt ha0 hr.1
    have hrad_pos : 0 < 1 - r ^ 2 - (1 - r) ^ 2 / (1 - t) :=
      radial_hilbertMajorant_pos ht1 hr.1 hr.2
    have hdiv_ge : (1 - r) ^ 2 ≤ (1 - r) ^ 2 / (1 - t) :=
      le_div_self (sq_nonneg _) h1t (sub_le_self 1 ht0.le)
    have hrad_le : 1 - r ^ 2 - (1 - r) ^ 2 / (1 - t) ≤ 2 * r * (1 - r) := by
      have hid : 1 - r ^ 2 - (1 - r) ^ 2 = 2 * r * (1 - r) := by ring
      linarith
    have hrpow_rad : (1 - r ^ 2 - (1 - r) ^ 2 / (1 - t)) ^ α ≤
        (2 : ℝ) ^ α * r ^ α * (1 - r) ^ α := by
      refine (Real.rpow_le_rpow hrad_pos.le hrad_le hα0).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (sub_pos.mpr hr.2).le, Real.mul_rpow zero_le_two hr0.le]
    have hrpow_r : r ^ α * r ^ (p - 3 - 2 * α) = r ^ (p - 3 - α) := by
      rw [← Real.rpow_add hr0]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_right hrpow_rad
      (mul_nonneg (Real.rpow_nonneg hr0.le (p - 3 - 2 * α)) (circleAverage_norm_rpow_nonneg f r))
    calc (1 - r ^ 2 - (1 - r) ^ 2 / (1 - t)) ^ α * r ^ (p - 3 - 2 * α) *
          Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r
        = (1 - r ^ 2 - (1 - r) ^ 2 / (1 - t)) ^ α *
            (r ^ (p - 3 - 2 * α) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) := by ring
      _ ≤ ((2 : ℝ) ^ α * r ^ α * (1 - r) ^ α) *
            (r ^ (p - 3 - 2 * α) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) := hmul
      _ = (2 : ℝ) ^ α * ((1 - r) ^ α * (r ^ α * r ^ (p - 3 - 2 * α)) *
            Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) := by ring
      _ = (2 : ℝ) ^ α * ((1 - r) ^ α * r ^ (p - 3 - α) *
            Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) := by rw [hrpow_r]
  rw [integral_const_mul] at hmono
  calc 2 * (α + 1) *
        ∫ r in Ioo (t / (2 - t)) 1,
          (1 - r ^ 2 - (1 - r) ^ 2 / (1 - t)) ^ α * r ^ (p - 3 - 2 * α) *
            Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r
      ≤ 2 * (α + 1) * ((2 : ℝ) ^ α * ∫ r in Ioo (t / (2 - t)) 1,
          (1 - r) ^ α * r ^ (p - 3 - α) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = 2 ^ (α + 1) * (α + 1) * ∫ r in Ioo (t / (2 - t)) 1,
          (1 - r) ^ α * r ^ (p - 3 - α) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := by
        rw [Real.rpow_add two_pos, Real.rpow_one]; ring

private lemma radialNormJ_ge_radialLower {p α : ℝ} [Fact (1 ≤ p)]
    (hα0 : 0 ≤ α) (f : DiskWeightedBergmanSpace p α) :
    2 ^ (α + 1) * (α + 1) *
        ∫ r in Ioo (0 : ℝ) 1,
          (1 - r) ^ α * r ^ (α / 2 + 1) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r ≤
      radialNormJ p α f := by
  have hα1 : 0 < α + 1 := by linarith
  have hint_lo := integrableOn_radialLower hα0 f
  have hint_J : IntegrableOn (fun r : ℝ ↦
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r * (1 - r ^ 2) ^ α * r)
      (Ioo (0 : ℝ) 1) volume := by
    refine IntegrableOn.congr_fun
      (Integrable.const_mul (integrableOn_radial_circleAverage_weighted f.integrable_norm_rpow)
        (2⁻¹ : ℝ)) (fun r _ ↦ by ring) measurableSet_Ioo
  rw [radialNormJ_def]
  have hmono :
      ∫ r in Ioo (0 : ℝ) 1, (2 : ℝ) ^ α *
          ((1 - r) ^ α * r ^ (α / 2 + 1) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) ≤
      ∫ r in Ioo (0 : ℝ) 1,
          Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r * (1 - r ^ 2) ^ α * r := by
    refine setIntegral_mono_on (hint_lo.const_mul _) hint_J measurableSet_Ioo fun r hr ↦ ?_
    have h1r : 0 < 1 - r := sub_pos.mpr hr.2
    have hsqrt_le : 2 * Real.sqrt r ≤ 1 + r := by
      nlinarith [sq_nonneg (1 - Real.sqrt r), Real.sq_sqrt hr.1.le]
    have h1pr_rpow : (2 : ℝ) ^ α * r ^ (α / 2) ≤ (1 + r) ^ α := by
      have hpow : (2 : ℝ) ^ α * (Real.sqrt r) ^ α ≤ (1 + r) ^ α := by
        rw [← Real.mul_rpow zero_le_two (Real.sqrt_nonneg r)]
        exact Real.rpow_le_rpow (by positivity) hsqrt_le hα0
      rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.1.le, mul_comm (1 / 2 : ℝ) α, mul_one_div] at hpow
    have h1r2_ge : (2 : ℝ) ^ α * (1 - r) ^ α * r ^ (α / 2) ≤ (1 - r ^ 2) ^ α := by
      have hfac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      rw [hfac, Real.mul_rpow h1r.le (by linarith [hr.1])]
      calc (2 : ℝ) ^ α * (1 - r) ^ α * r ^ (α / 2)
          = (1 - r) ^ α * ((2 : ℝ) ^ α * r ^ (α / 2)) := by ring
        _ ≤ (1 - r) ^ α * (1 + r) ^ α :=
            mul_le_mul_of_nonneg_left h1pr_rpow (Real.rpow_nonneg h1r.le _)
    have hrpow_r : r ^ (α / 2 + 1) = r ^ (α / 2) * r := by
      rw [Real.rpow_add hr.1, Real.rpow_one]
    calc (2 : ℝ) ^ α * ((1 - r) ^ α * r ^ (α / 2 + 1) *
            Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r)
        = ((2 : ℝ) ^ α * (1 - r) ^ α * r ^ (α / 2)) *
            (r * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) := by rw [hrpow_r]; ring
      _ ≤ (1 - r ^ 2) ^ α * (r * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) :=
          mul_le_mul_of_nonneg_right h1r2_ge
            (mul_nonneg hr.1.le (circleAverage_norm_rpow_nonneg f r))
      _ = Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r * (1 - r ^ 2) ^ α * r := by ring
  rw [integral_const_mul] at hmono
  calc 2 ^ (α + 1) * (α + 1) *
        ∫ r in Ioo (0 : ℝ) 1,
          (1 - r) ^ α * r ^ (α / 2 + 1) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r
      = 2 * (α + 1) * ((2 : ℝ) ^ α * ∫ r in Ioo (0 : ℝ) 1,
          (1 - r) ^ α * r ^ (α / 2 + 1) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) := by
        rw [Real.rpow_add two_pos, Real.rpow_one]; ring
    _ ≤ 2 * (α + 1) * ∫ r in Ioo (0 : ℝ) 1,
          Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r * (1 - r ^ 2) ^ α * r :=
        mul_le_mul_of_nonneg_left hmono (by positivity)

private lemma aestronglyMeasurable_kernelK {p α : ℝ} [Fact (1 ≤ p)]
    (f : DiskWeightedBergmanSpace p α) :
    AEStronglyMeasurable (fun t : ℝ ↦ kernelK p α t f) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let M_f : ℝ → ℝ := fun r ↦ Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r
  have hM_prod : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ M_f q.2) (μ.prod μ) :=
    (aestronglyMeasurable_circleAverage_norm_rpow f).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 / (2 - q.1) < q.2}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt (measurable_fst.div (measurable_const.sub measurable_fst)) measurable_snd
  have hcoeff_meas : Measurable (fun q : ℝ × ℝ ↦
      (1 - q.2 ^ 2 - (1 - q.2) ^ 2 / (1 - q.1)) ^ α * q.2 ^ (p - 3 - 2 * α)) :=
    ((measurable_const.sub (measurable_snd.pow_const 2)).sub
      (((measurable_const.sub measurable_snd).pow_const 2).div
        (measurable_const.sub measurable_fst))).pow_const α |>.mul
      (measurable_snd.pow_const (p - 3 - 2 * α))
  let F : ℝ × ℝ → ℝ := S.indicator fun q ↦
    (1 - q.2 ^ 2 - (1 - q.2) ^ 2 / (1 - q.1)) ^ α * q.2 ^ (p - 3 - 2 * α) * M_f q.2
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) :=
    (hcoeff_meas.aestronglyMeasurable.mul hM_prod).indicator hS_meas
  have hint_meas := hF_meas.integral_prod_right'
  have hconst_meas : AEStronglyMeasurable (fun _ : ℝ ↦ 2 * (α + 1)) μ :=
    measurable_const.aestronglyMeasurable
  refine (hconst_meas.mul hint_meas).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ha0 : 0 < t / (2 - t) := div_pos ht.1 (by linarith [ht.2])
  have hS_t : {r : ℝ | (t, r) ∈ S} ∩ Ioo (0 : ℝ) 1 = Ioo (t / (2 - t)) 1 := by
    ext r
    simp only [S, mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ha0.trans h1, h2⟩⟩
  have hmS : MeasurableSet {r : ℝ | t / (2 - t) < r} :=
    measurableSet_lt measurable_const measurable_id
  have h_eq : (∫ r, F (t, r) ∂μ) = ∫ r in Ioo (t / (2 - t)) 1,
      (1 - r ^ 2 - (1 - r) ^ 2 / (1 - t)) ^ α * r ^ (p - 3 - 2 * α) * M_f r := by
    have hfun : (fun r ↦ F (t, r)) = {r : ℝ | t / (2 - t) < r}.indicator fun r ↦
        (1 - r ^ 2 - (1 - r) ^ 2 / (1 - t)) ^ α * r ^ (p - 3 - 2 * α) * M_f r := by
      ext r; by_cases hr : t / (2 - t) < r <;> simp [F, S, hr]
    rw [hfun, integral_indicator hmS]
    dsimp only [μ]
    rw [Measure.restrict_restrict hmS,
      show {r : ℝ | t / (2 - t) < r} = {r : ℝ | (t, r) ∈ S} from rfl, hS_t]
  rw [Pi.mul_apply, h_eq, kernelK_def]

private lemma integrableOn_hilbertWeight_mul_kernelK_and_rpow {p α : ℝ} [Fact (1 ≤ p)]
    [Fact (-1 < α)] (hα0 : 0 ≤ α) (hpα : α + 2 < p) (f : DiskWeightedBergmanSpace p α) :
    IntegrableOn (fun t : ℝ ↦
        (t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p)) * kernelK p α t f)
      (Ioo (0 : ℝ) 1) volume ∧
      IntegrableOn (fun t : ℝ ↦
        (t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p)) * (kernelK p α t f) ^ (1 / p))
      (Ioo (0 : ℝ) 1) volume := by
  have hp0 : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hα : -1 < α := Fact.out
  have hs0 : 0 < (α + 2) / p := div_pos (by linarith) hp0
  have hs1 : (α + 2) / p < 1 := (div_lt_one hp0).mpr hpα
  let w : ℝ → ℝ := fun t ↦ t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p)
  have hw_int : IntegrableOn w (Ioo (0 : ℝ) 1) volume := integrableOn_hilbertKernel hs0 hs1
  have hw_nn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ w t := fun t ht ↦
    div_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
  let h : ℝ → ℝ := fun r ↦
    (1 - r) ^ α * r ^ (p - 3 - α) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r
  have hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume := integrableOn_radialMajorant hα0 hpα f
  let C_K : ℝ := 2 ^ (α + 1) * (α + 1) * ∫ r in Ioo (0 : ℝ) 1, h r
  have hK_meas := aestronglyMeasurable_kernelK f
  have hKr_meas : AEStronglyMeasurable (fun t : ℝ ↦ (kernelK p α t f) ^ (1 / p))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable hK_meas
  have hK_bd : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ kernelK p α t f ∧ kernelK p α t f ≤ C_K := by
    intro t ht
    have hK_nn := (integrableOn_kernelK_and_norm_rpow_le hα0 ht.1 ht.2 f).2.1
    have hK_maj := kernelK_le_radialMajorant hα0 hpα ht.1 ht.2 f
    have ha0 : 0 ≤ t / (2 - t) := div_nonneg ht.1.le (by linarith [ht.2])
    have hint_sub : ∫ r in Ioo (t / (2 - t)) 1, h r ≤ ∫ r in Ioo (0 : ℝ) 1, h r :=
      setIntegral_mono_set hh_int ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)
          (Real.rpow_nonneg hr.1.le _)) (circleAverage_norm_rpow_nonneg f r))
        (Filter.Eventually.of_forall (Ioo_subset_Ioo_left ha0))
    refine ⟨hK_nn, hK_maj.trans (mul_le_mul_of_nonneg_left hint_sub (by positivity))⟩
  refine ⟨(hw_int.const_mul C_K).mono' (hw_int.aestronglyMeasurable.mul hK_meas)
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_),
    (hw_int.const_mul (C_K ^ (1 / p))).mono'
      (hw_int.aestronglyMeasurable.mul hKr_meas)
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)⟩
  · have hbd := hK_bd t ht
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nn t ht) hbd.1), mul_comm C_K]
    exact mul_le_mul_of_nonneg_left hbd.2 (hw_nn t ht)
  · have hbd := hK_bd t ht
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nn t ht) (Real.rpow_nonneg hbd.1 _)),
      mul_comm (C_K ^ (1 / p))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hbd.1 hbd.2 (by positivity)) (hw_nn t ht)

private lemma integral_weight_mul_kernelK_sub_radialNormJ_nonpos {p α : ℝ} [Fact (1 ≤ p)]
    [Fact (-1 < α)] (hα0 : 0 ≤ α) (hpα : α + 2 < p)
    (hF : ∀ r ∈ Ioc (0 : ℝ) 1, auxF p α r ≤ 0) (f : DiskWeightedBergmanSpace p α) :
    ∫ t in Ioo (0 : ℝ) 1, (t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p)) *
      (kernelK p α t f - radialNormJ p α f) ≤ 0 := by
  have hp0 : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hα : -1 < α := Fact.out
  have hα1 : 0 < α + 1 := by linarith
  have hs0 : 0 < (α + 2) / p := div_pos (by linarith) hp0
  have hs1 : (α + 2) / p < 1 := (div_lt_one hp0).mpr hpα
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let w : ℝ → ℝ := fun t ↦ t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p)
  have hw_int : Integrable w μ := integrableOn_hilbertKernel hs0 hs1
  have hKw_int : Integrable (fun t : ℝ ↦ w t * kernelK p α t f) μ :=
    (integrableOn_hilbertWeight_mul_kernelK_and_rpow hα0 hpα f).1
  let h : ℝ → ℝ := fun r ↦
    (1 - r) ^ α * r ^ (p - 3 - α) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r
  let h_lo : ℝ → ℝ := fun r ↦
    (1 - r) ^ α * r ^ (α / 2 + 1) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r
  have hh_int : Integrable h μ := integrableOn_radialMajorant hα0 hpα f
  have hhlo_int : Integrable h_lo μ := integrableOn_radialLower hα0 f
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 / (2 - q.1) < q.2}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt (measurable_fst.div (measurable_const.sub measurable_fst)) measurable_snd
  let F : ℝ → ℝ → ℝ := fun t r ↦ if t / (2 - t) < r then w t * h r else 0
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine ((hw_int.mul_prod hh_int).indicator hS_meas).congr
      (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only [Function.uncurry, F, S]
    by_cases hq : q.1 / (2 - q.1) < q.2
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hq, ↓reduceIte]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hq, ↓reduceIte]
  have h_fubini :
      (∫ t in Ioo (0 : ℝ) 1, w t * ∫ r in Ioo (t / (2 - t)) 1, h r) =
        ∫ r in Ioo (0 : ℝ) 1, h r * ∫ t in Ioo (0 : ℝ) (2 * r / (1 + r)), w t := by
    have h_lhs : (∫ t in Ioo (0 : ℝ) 1, w t * ∫ r in Ioo (t / (2 - t)) 1, h r) =
        ∫ t, ∫ r, F t r ∂μ ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have ha0 : 0 < t / (2 - t) := div_pos ht.1 (by linarith [ht.2])
      have hsub : {r : ℝ | t / (2 - t) < r} ∩ Ioo (0 : ℝ) 1 = Ioo (t / (2 - t)) 1 := by
        ext r; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ha0.trans h1, h2⟩⟩
      have hmS : MeasurableSet {r : ℝ | t / (2 - t) < r} :=
        measurableSet_lt measurable_const measurable_id
      rw [← integral_const_mul]
      have hfun : (fun r ↦ F t r) =
          {r : ℝ | t / (2 - t) < r}.indicator (fun r ↦ w t * h r) := by
        ext r; by_cases hr : t / (2 - t) < r <;> simp [F, hr]
      rw [hfun, integral_indicator hmS]
      dsimp only [μ]
      rw [Measure.restrict_restrict hmS, hsub]
    have h_rhs : (∫ r in Ioo (0 : ℝ) 1, h r * ∫ t in Ioo (0 : ℝ) (2 * r / (1 + r)), w t) =
        ∫ r, ∫ t, F t r ∂μ ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hb1 : 2 * r / (1 + r) < 1 := (div_lt_one (by linarith [hr.1])).mpr (by linarith [hr.2])
      have hsub : {t : ℝ | t / (2 - t) < r} ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (2 * r / (1 + r)) := by
        ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
        constructor
        · rintro ⟨hlt, ht0, _⟩
          have h2t : 0 < 2 - t := by linarith
          have h1r : 0 < 1 + r := by linarith [hr.1]
          rw [div_lt_iff₀ h2t] at hlt
          exact ⟨ht0, (lt_div_iff₀ h1r).mpr (by linarith)⟩
        · rintro ⟨ht0, hlt⟩
          have h1r : 0 < 1 + r := by linarith [hr.1]
          have hlt' := (lt_div_iff₀ h1r).mp hlt
          have ht1 : t < 1 := hlt.trans hb1
          exact ⟨(div_lt_iff₀ (by linarith)).mpr (by linarith), ht0, ht1⟩
      have hmS : MeasurableSet {t : ℝ | t / (2 - t) < r} :=
        measurableSet_lt (measurable_id.div (measurable_const.sub measurable_id)) measurable_const
      rw [← integral_const_mul]
      have hfun : (fun t ↦ F t r) =
          {t : ℝ | t / (2 - t) < r}.indicator (fun t ↦ h r * w t) := by
        ext t; by_cases ht : t / (2 - t) < r <;> simp [F, ht, mul_comm]
      rw [hfun, integral_indicator hmS]
      dsimp only [μ]
      rw [Measure.restrict_restrict hmS, hsub]
    rw [h_lhs, h_rhs, integral_integral_swap hF_int]
  have hF_proj : IntegrableOn (fun t : ℝ ↦ w t * ∫ r in Ioo (t / (2 - t)) 1, h r)
      (Ioo (0 : ℝ) 1) volume := by
    refine Integrable.congr hF_int.integral_prod_left (ae_restrict_mem measurableSet_Ioo |>.mono
      fun t ht ↦ ?_)
    have ha0 : 0 < t / (2 - t) := div_pos ht.1 (by linarith [ht.2])
    have hsub : {r : ℝ | t / (2 - t) < r} ∩ Ioo (0 : ℝ) 1 = Ioo (t / (2 - t)) 1 := by
      ext r; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ha0.trans h1, h2⟩⟩
    have hmS : MeasurableSet {r : ℝ | t / (2 - t) < r} :=
      measurableSet_lt measurable_const measurable_id
    have hfun : (fun r ↦ Function.uncurry F (t, r)) =
        {r : ℝ | t / (2 - t) < r}.indicator (fun r ↦ w t * h r) := by
      ext r; by_cases hr : t / (2 - t) < r <;> simp [Function.uncurry, F, hr]
    dsimp only
    rw [hfun, integral_indicator hmS]
    dsimp only [μ]
    rw [Measure.restrict_restrict hmS, hsub, integral_const_mul]
  have h1_int : IntegrableOn (fun t : ℝ ↦ w t * (kernelK p α t f - radialNormJ p α f))
      (Ioo (0 : ℝ) 1) volume :=
    IntegrableOn.congr_fun
      (hKw_int.sub (hw_int.mul_const (radialNormJ p α f)))
      (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioo
  have h2_int : IntegrableOn (fun t : ℝ ↦ 2 ^ (α + 1) * (α + 1) *
      (w t * ∫ r in Ioo (t / (2 - t)) 1, h r) - w t * (2 ^ (α + 1) * (α + 1) *
        ∫ r in Ioo (0 : ℝ) 1, h_lo r)) (Ioo (0 : ℝ) 1) volume :=
    (hF_proj.const_mul (2 ^ (α + 1) * (α + 1))).sub
      (hw_int.mul_const (2 ^ (α + 1) * (α + 1) * ∫ r in Ioo (0 : ℝ) 1, h_lo r))
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, w t * (kernelK p α t f - radialNormJ p α f) ≤
      2 ^ (α + 1) * (α + 1) * (w t * ∫ r in Ioo (t / (2 - t)) 1, h r) -
        w t * (2 ^ (α + 1) * (α + 1) * ∫ r in Ioo (0 : ℝ) 1, h_lo r) := by
    intro t ht
    have hw_nn : 0 ≤ w t := div_nonneg (Real.rpow_nonneg ht.1.le _)
      (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
    have hK := kernelK_le_radialMajorant hα0 hpα ht.1 ht.2 f
    have hJ := radialNormJ_ge_radialLower hα0 f
    have hsub : kernelK p α t f - radialNormJ p α f ≤
        2 ^ (α + 1) * (α + 1) * (∫ r in Ioo (t / (2 - t)) 1, h r) -
          2 ^ (α + 1) * (α + 1) * (∫ r in Ioo (0 : ℝ) 1, h_lo r) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub hw_nn
    linarith
  have h_le := setIntegral_mono_on h1_int h2_int measurableSet_Ioo hpt
  have hr_left_int : IntegrableOn (fun r : ℝ ↦ h r * ∫ t in Ioo (0 : ℝ) (2 * r / (1 + r)), w t)
      (Ioo (0 : ℝ) 1) volume := by
    have hbw : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, w t := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      div_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
    have h_eq_proj : IntegrableOn (fun r : ℝ ↦ h r * ∫ t in Ioo (0 : ℝ) (2 * r / (1 + r)), w t)
        (Ioo (0 : ℝ) 1) volume := by
      refine hF_int.integral_prod_right.congr ((ae_restrict_mem measurableSet_Ioo).mono
        fun r hr ↦ ?_)
      have hb1 : 2 * r / (1 + r) < 1 := (div_lt_one (by linarith [hr.1])).mpr (by linarith [hr.2])
      have hsub : {t : ℝ | t / (2 - t) < r} ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (2 * r / (1 + r)) := by
        ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
        constructor
        · rintro ⟨hlt, ht0, _⟩
          rw [div_lt_iff₀ (by linarith)] at hlt
          exact ⟨ht0, (lt_div_iff₀ (by linarith [hr.1])).mpr (by linarith)⟩
        · rintro ⟨ht0, hlt⟩
          have hlt' := (lt_div_iff₀ (by linarith [hr.1])).mp hlt
          exact ⟨(div_lt_iff₀ (by linarith [hlt.trans hb1])).mpr (by linarith), ht0, hlt.trans hb1⟩
      have hmS : MeasurableSet {t : ℝ | t / (2 - t) < r} :=
        measurableSet_lt (measurable_id.div (measurable_const.sub measurable_id)) measurable_const
      have hfun : (fun t ↦ Function.uncurry F (t, r)) =
          {t : ℝ | t / (2 - t) < r}.indicator (fun t ↦ h r * w t) := by
        ext t; by_cases ht : t / (2 - t) < r <;> simp [Function.uncurry, F, ht, mul_comm]
      dsimp only
      rw [hfun, integral_indicator hmS]
      dsimp only [μ]
      rw [Measure.restrict_restrict hmS, hsub, integral_const_mul]
    exact (hh_int.mul_const (∫ t in Ioo (0 : ℝ) 1, w t)).mono' h_eq_proj.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
        have hb1 : 2 * r / (1 + r) ≤ 1 :=
          (div_le_one (by linarith [hr.1])).mpr (by linarith [hr.2])
        have hh_nn : 0 ≤ h r := mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)
          (Real.rpow_nonneg hr.1.le _)) (circleAverage_norm_rpow_nonneg f r)
        have hw_sub : 0 ≤ ∫ t in Ioo (0 : ℝ) (2 * r / (1 + r)), w t :=
          setIntegral_nonneg measurableSet_Ioo fun t ht ↦
            div_nonneg (Real.rpow_nonneg ht.1.le _)
              (Real.rpow_nonneg (sub_pos.mpr (ht.2.trans_le hb1)).le _)
        have hw_mono : ∫ t in Ioo (0 : ℝ) (2 * r / (1 + r)), w t ≤ ∫ t in Ioo (0 : ℝ) 1, w t :=
          setIntegral_mono_set hw_int ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
            div_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _))
            (Filter.Eventually.of_forall (Ioo_subset_Ioo_right hb1))
        rw [Real.norm_of_nonneg (mul_nonneg hh_nn hw_sub)]
        exact mul_le_mul_of_nonneg_left hw_mono hh_nn)
  have hr_right_int : IntegrableOn (fun r : ℝ ↦ h_lo r * ∫ t in Ioo (0 : ℝ) 1, w t)
      (Ioo (0 : ℝ) 1) volume :=
    hhlo_int.mul_const (∫ t in Ioo (0 : ℝ) 1, w t)
  have h_r_nonpos : ∫ r in Ioo (0 : ℝ) 1,
      (h r * (∫ t in Ioo (0 : ℝ) (2 * r / (1 + r)), w t) -
        h_lo r * (∫ t in Ioo (0 : ℝ) 1, w t)) ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioo fun r hr ↦ ?_
    have hrpow_id : r ^ (p - 3 - α) = r ^ (α / 2 + 1) * r ^ (p - 4 - 3 * α / 2) := by
      rw [← Real.rpow_add hr.1]; congr 1; ring
    have hfactor : h r * (∫ t in Ioo (0 : ℝ) (2 * r / (1 + r)), w t) -
        h_lo r * (∫ t in Ioo (0 : ℝ) 1, w t) =
        ((1 - r) ^ α * r ^ (α / 2 + 1) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) *
          auxF p α r := by
      dsimp only [h, h_lo]
      rw [hrpow_id, auxF_def]
      ring
    rw [hfactor]
    have hcoeff_nn : 0 ≤ (1 - r) ^ α * r ^ (α / 2 + 1) *
        Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)
        (Real.rpow_nonneg hr.1.le _)) (circleAverage_norm_rpow_nonneg f r)
    exact mul_nonpos_of_nonneg_of_nonpos hcoeff_nn (hF r ⟨hr.1, hr.2.le⟩)
  have h2_eq : (∫ t in Ioo (0 : ℝ) 1,
      (2 ^ (α + 1) * (α + 1) * (w t * ∫ r in Ioo (t / (2 - t)) 1, h r) -
        w t * (2 ^ (α + 1) * (α + 1) * ∫ r in Ioo (0 : ℝ) 1, h_lo r))) =
      2 ^ (α + 1) * (α + 1) * ∫ r in Ioo (0 : ℝ) 1,
        (h r * (∫ t in Ioo (0 : ℝ) (2 * r / (1 + r)), w t) -
          h_lo r * (∫ t in Ioo (0 : ℝ) 1, w t)) := by
    rw [integral_sub (hF_proj.const_mul (2 ^ (α + 1) * (α + 1)))
        (hw_int.mul_const (2 ^ (α + 1) * (α + 1) * ∫ r in Ioo (0 : ℝ) 1, h_lo r)),
      integral_const_mul, integral_mul_const, h_fubini,
      integral_sub hr_left_int hr_right_int, integral_mul_const]
    ring
  refine h_le.trans_eq h2_eq |>.trans ?_
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h_r_nonpos

/-! ### Main Operator-Norm Upper Bound via `auxF` -/

/-- General upper bound from nonpositivity of `auxF p α` on `(0, 1]`: for `1 ≤ p`,
`0 ≤ α`, `1 < α + 2 < p`, if `auxF p α r ≤ 0` on `(0, 1]`, then
`‖hilbertMatrixCLM p α hα2 hpα‖ ≤ π / sin ((α + 2) * π / p)`. -/
theorem norm_hilbertMatrixCLM_le_of_auxF_nonpos {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα0 : 0 ≤ α) (hα2 : 1 < α + 2) (hpα : α + 2 < p)
    (hF : ∀ r ∈ Ioc (0 : ℝ) 1, auxF p α r ≤ 0) :
    ‖hilbertMatrixCLM p α hα2 hpα‖ ≤ Real.pi / Real.sin ((α + 2) * Real.pi / p) := by
  have hp : 1 ≤ p := Fact.out
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hα : -1 < α := Fact.out
  have hα1 : 0 < α + 1 := by linarith
  have hs0 : 0 < (α + 2) / p := div_pos (by linarith) hp0
  have hs1 : (α + 2) / p < 1 := (div_lt_one hp0).mpr hpα
  let κ : ℝ := Real.pi / Real.sin ((α + 2) * Real.pi / p)
  have hκ_eq : κ = ∫ t in Ioo (0 : ℝ) 1, t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p) := by
    dsimp only [κ]
    rw [show (α + 2) * Real.pi / p = Real.pi * ((α + 2) / p) by ring,
      ← betaIntegral_compl_eq_pi_div_sin hs0 hs1]
  have hκ_nn : 0 ≤ κ := by
    rw [hκ_eq]
    exact setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      div_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
  refine ContinuousLinearMap.opNorm_le_bound _ hκ_nn fun f ↦ ?_
  by_cases hf : f = 0
  · subst hf; simp
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hJ_eq : radialNormJ p α f = (α + 1) * ‖f‖ ^ p := radialNormJ_eq f
  have hJ_pos : 0 < radialNormJ p α f := by
    rw [hJ_eq]; positivity
  let w : ℝ → ℝ := fun t ↦ t ^ ((α + 2) / p - 1) / (1 - t) ^ ((α + 2) / p)
  have hw_int : IntegrableOn w (Ioo (0 : ℝ) 1) volume := integrableOn_hilbertKernel hs0 hs1
  have hKw_int : IntegrableOn (fun t : ℝ ↦ w t * kernelK p α t f) (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_hilbertWeight_mul_kernelK_and_rpow hα0 hpα f).1
  have h_mink := norm_hilbertMatrixCLM_apply_le_integral hα0 hα2 hpα f
  have hT_bd : ∀ t ∈ Ioo (0 : ℝ) 1,
      (if ht : 0 < t ∧ t < 1 then ‖hilbertWeightedCompCLM p α ht.1 ht.2 f‖ else 0) ≤
        (α + 1) ^ (-(1 / p)) * (w t * (kernelK p α t f) ^ (1 / p)) := by
    intro t ht
    simp only [ht.1, ht.2, and_self, ↓reduceDIte]
    have hpow_le := (integrableOn_kernelK_and_norm_rpow_le hα0 ht.1 ht.2 f).2.2
    have hK_nn := (integrableOn_kernelK_and_norm_rpow_le hα0 ht.1 ht.2 f).2.1
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hpow_le
      (by positivity : 0 ≤ 1 / p)
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h_lhs : (‖hilbertWeightedCompCLM p α ht.1 ht.2 f‖ ^ p) ^ (1 / p) =
        ‖hilbertWeightedCompCLM p α ht.1 ht.2 f‖ := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    have h_rhs : ((t ^ (α + 2 - p) / (1 - t) ^ (α + 2)) * ((α + 1)⁻¹ * kernelK p α t f)) ^
        (1 / p) = (α + 1) ^ (-(1 / p)) * (w t * (kernelK p α t f) ^ (1 / p)) := by
      rw [Real.mul_rpow (div_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg h1t.le _))
          (mul_nonneg (inv_nonneg.mpr hα1.le) hK_nn),
        Real.div_rpow (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg h1t.le _),
        Real.mul_rpow (inv_nonneg.mpr hα1.le) hK_nn, ← Real.rpow_mul ht.1.le,
        ← Real.rpow_mul h1t.le, Real.inv_rpow hα1.le, ← Real.rpow_neg hα1.le,
        show (α + 2 - p) * (1 / p) = (α + 2) / p - 1 by field_simp [hp0.ne'],
        show (α + 2) * (1 / p) = (α + 2) / p by ring]
      dsimp only [w]; ring
    linarith
  have hKr_int : IntegrableOn (fun t : ℝ ↦ w t * (kernelK p α t f) ^ (1 / p))
      (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_hilbertWeight_mul_kernelK_and_rpow hα0 hpα f).2
  have h_mink2 : ‖hilbertMatrixCLM p α hα2 hpα f‖ ≤
      (α + 1) ^ (-(1 / p)) * ∫ t in Ioo (0 : ℝ) 1, w t * (kernelK p α t f) ^ (1 / p) := by
    have h_mono := setIntegral_mono_on (integrableOn_norm_hilbertWeightedCompCLM hα0 hpα f)
      (hKr_int.const_mul ((α + 1) ^ (-(1 / p)))) measurableSet_Ioo hT_bd
    rw [integral_const_mul] at h_mono
    exact h_mink.trans h_mono
  have h_sub_le : ∫ t in Ioo (0 : ℝ) 1,
      (w t * (kernelK p α t f) ^ (1 / p) - w t * (radialNormJ p α f) ^ (1 / p)) ≤
      (1 / p * (radialNormJ p α f) ^ (1 / p - 1)) *
        ∫ t in Ioo (0 : ℝ) 1, w t * (kernelK p α t f - radialNormJ p α f) := by
    have h1_int : IntegrableOn (fun t : ℝ ↦
        w t * (kernelK p α t f) ^ (1 / p) - w t * (radialNormJ p α f) ^ (1 / p))
        (Ioo (0 : ℝ) 1) volume :=
      hKr_int.sub (hw_int.mul_const ((radialNormJ p α f) ^ (1 / p)))
    have h2_int : IntegrableOn (fun t : ℝ ↦
        (1 / p * (radialNormJ p α f) ^ (1 / p - 1)) *
          (w t * (kernelK p α t f - radialNormJ p α f))) (Ioo (0 : ℝ) 1) volume :=
      (IntegrableOn.congr_fun
        (hKw_int.sub (hw_int.mul_const (radialNormJ p α f)))
        (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioo).const_mul _
    rw [← integral_const_mul]
    refine setIntegral_mono_on h1_int h2_int measurableSet_Ioo fun t ht ↦ ?_
    have hw_nn : 0 ≤ w t := div_nonneg (Real.rpow_nonneg ht.1.le _)
      (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
    have hK_nn := (integrableOn_kernelK_and_norm_rpow_le hα0 ht.1 ht.2 f).2.1
    have hconc := rpow_sub_rpow_le_of_nonneg_of_pos hK_nn hJ_pos (by positivity : 0 < 1 / p)
      ((div_le_one hp0).mpr hp)
    have hmul := mul_le_mul_of_nonneg_left hconc hw_nn
    linarith
  have h_sub_nonpos : ∫ t in Ioo (0 : ℝ) 1,
      (w t * (kernelK p α t f) ^ (1 / p) - w t * (radialNormJ p α f) ^ (1 / p)) ≤ 0 := by
    refine h_sub_le.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_)
    exact integral_weight_mul_kernelK_sub_radialNormJ_nonpos hα0 hpα hF f
  have h_J_bound : ∫ t in Ioo (0 : ℝ) 1, w t * (kernelK p α t f) ^ (1 / p) ≤
      κ * (radialNormJ p α f) ^ (1 / p) := by
    rw [integral_sub hKr_int (hw_int.mul_const ((radialNormJ p α f) ^ (1 / p))),
      integral_mul_const, ← hκ_eq] at h_sub_nonpos
    linarith
  have h_final_id : (α + 1) ^ (-(1 / p)) * (κ * (radialNormJ p α f) ^ (1 / p)) = κ * ‖f‖ := by
    rw [hJ_eq, Real.mul_rpow hα1.le (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    have h_canc : (α + 1) ^ (-(1 / p)) * (α + 1) ^ (1 / p) = 1 := by
      rw [← Real.rpow_add hα1, neg_add_cancel, Real.rpow_zero]
    calc (α + 1) ^ (-(1 / p)) * (κ * ((α + 1) ^ (1 / p) * ‖f‖))
        = ((α + 1) ^ (-(1 / p)) * (α + 1) ^ (1 / p)) * (κ * ‖f‖) := by ring
      _ = κ * ‖f‖ := by rw [h_canc, one_mul]
  exact h_mink2.trans ((mul_le_mul_of_nonneg_left h_J_bound
    (Real.rpow_nonneg hα1.le _)).trans_eq h_final_id)

/-! ### Proposition 2.1, Proposition 3.1, and Theorem 4.1 -/

/-- **Proposition 2.1**: under the repaired standing hypotheses `1 / 2 < p`,
`0 ≤ alphaDiscriminant p`, `p ≠ 1 / 3`, and the $\alpha(p)$-band
`max (alphaLow p) 0 ≤ α ≤ alphaUp p`, the norm of the Hilbert matrix operator on
$A_\alpha^p(\mathbb{D})$ equals $\pi / \sin((\alpha + 2)\pi / p)$. -/
theorem norm_hilbertMatrixCLM_eq_of_alphaLow_le_le_alphaUp {p α : ℝ}
    [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 / 2 < p) (hdisc : 0 ≤ alphaDiscriminant p) (hp13 : p ≠ 1 / 3)
    (hlow : max (alphaLow p) 0 ≤ α) (hup : α ≤ alphaUp p) :
    ‖hilbertMatrixCLM p α
        (one_lt_two.trans_le (le_add_of_nonneg_left ((le_max_right _ _).trans hlow)))
        (add_two_lt_of_le_alphaUp hp hdisc hp13 hup)‖ =
      Real.pi / Real.sin ((α + 2) * Real.pi / p) := by
  have hα0 : 0 ≤ α := (le_max_right _ _).trans hlow
  have hα2 : 1 < α + 2 := one_lt_two.trans_le (le_add_of_nonneg_left hα0)
  have hpα : α + 2 < p := add_two_lt_of_le_alphaUp hp hdisc hp13 hup
  have hF := auxF_nonpos_of_alphaLow_le_le_alphaUp (by linarith) hpα hdisc hp13
    ((le_max_left _ _).trans hlow) hup
  exact le_antisymm (norm_hilbertMatrixCLM_le_of_auxF_nonpos hα0 hα2 hpα hF)
    (hilbertLowerBound hα2 hpα)

/-- **Proposition 3.1**: for `0 ≤ α` and
`(9 + 3 * α + Real.sqrt (9 * α ^ 2 + 30 * α + 33)) / 4 ≤ p` (i.e. `pCurve α ≤ p`), the norm
of the Hilbert matrix operator on $A_\alpha^p(\mathbb{D})$ equals
$\pi / \sin((\alpha + 2)\pi / p)$. -/
theorem norm_hilbertMatrixCLM_eq_of_pCurve_le {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα : 0 ≤ α) (hp : pCurve α ≤ p) :
    ‖hilbertMatrixCLM p α (one_lt_two.trans_le (le_add_of_nonneg_left hα))
        (lt_of_lt_of_le (pCurveCritical_def α ▸ pCurveCritical_lt_pCurve hα) hp)‖ =
      Real.pi / Real.sin ((α + 2) * Real.pi / p) := by
  have hα2 : 1 < α + 2 := one_lt_two.trans_le (le_add_of_nonneg_left hα)
  have hpα : α + 2 < p :=
    lt_of_lt_of_le (pCurveCritical_def α ▸ pCurveCritical_lt_pCurve hα) hp
  exact le_antisymm
    (norm_hilbertMatrixCLM_le_of_auxF_nonpos hα hα2 hpα (auxF_nonpos_of_pCurve_le hα hp))
    (hilbertLowerBound hα2 hpα)

/-- **Theorem 4.1**: under the repaired standing hypotheses `1 / 2 < p`,
`0 ≤ alphaDiscriminant p`, `p ≠ 1 / 3`, and `0 ≤ α ≤ alphaUp p`, the norm of the Hilbert matrix
operator on $A_\alpha^p(\mathbb{D})$ equals $\pi / \sin((\alpha + 2)\pi / p)$. -/
theorem norm_hilbertMatrixCLM_eq_of_zero_le_le_alphaUp {p α : ℝ}
    [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 / 2 < p) (hdisc : 0 ≤ alphaDiscriminant p) (hp13 : p ≠ 1 / 3)
    (hα0 : 0 ≤ α) (hup : α ≤ alphaUp p) :
    ‖hilbertMatrixCLM p α (one_lt_two.trans_le (le_add_of_nonneg_left hα0))
        (add_two_lt_of_le_alphaUp hp hdisc hp13 hup)‖ =
      Real.pi / Real.sin ((α + 2) * Real.pi / p) := by
  have hpα : α + 2 < p := add_two_lt_of_le_alphaUp hp hdisc hp13 hup
  have hp2 : 2 < p := by linarith
  rcases le_or_gt (alphaLow p) α with hlow | hlt_low
  · exact norm_hilbertMatrixCLM_eq_of_alphaLow_le_le_alphaUp hp hdisc hp13 (max_le hlow hα0) hup
  · have hcurve : α ≤ alphaCurveProp2 p :=
      hlt_low.le.trans (alphaLow_lt_alphaCurveProp2 hp2).le
    have hp_curve : pCurve α ≤ p := (pCurve_le_iff_le_alphaCurveProp2 hα0 hpα).mpr hcurve
    exact norm_hilbertMatrixCLM_eq_of_pCurve_le hα0 hp_curve

/-! ### Witnesses and Literature-Comparison Corollaries -/

/-- Joint-satisfiability witness for Remark 3 and Proposition 2.1 at $p = 17$, $\alpha = 9$: all
hypotheses of Proposition 2.1 hold while Proposition 3.1's `pCurve 9 ≤ 17` fails. -/
theorem norm_hilbertMatrixCLM_witness_17_9 :
    ∃ (hα2 : 1 < (9 : ℝ) + 2) (hpα : (9 : ℝ) + 2 < 17)
      (_ : Fact (1 ≤ (17 : ℝ))) (_ : Fact (-1 < (9 : ℝ))),
      ‖hilbertMatrixCLM 17 9 hα2 hpα‖ =
        Real.pi / Real.sin (((9 : ℝ) + 2) * Real.pi / 17) ∧
      (17 : ℝ) < pCurve 9 := by
  have : Fact (1 ≤ (17 : ℝ)) := ⟨by norm_num⟩
  have : Fact (-1 < (9 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨hdisc, hp13, hlow, hup, hlt⟩ := remark3_witness_17
  have hα2 : 1 < (9 : ℝ) + 2 := by norm_num
  have hpα : (9 : ℝ) + 2 < 17 := by norm_num
  refine ⟨hα2, hpα, inferInstance, inferInstance, ?_, hlt⟩
  exact norm_hilbertMatrixCLM_eq_of_alphaLow_le_le_alphaUp (by norm_num) hdisc hp13 hlow hup

/-- Joint-satisfiability witness for Remark 3 and Proposition 3.1 at $p = 20$, $\alpha = 9$: all
hypotheses of Proposition 3.1 hold while Proposition 2.1's `alphaLow 20 ≤ 9` fails, and both
propositions combine into Theorem 4.1. -/
theorem norm_hilbertMatrixCLM_witness_20_9 :
    ∃ (hα2 : 1 < (9 : ℝ) + 2) (hpα : (9 : ℝ) + 2 < 20)
      (_ : Fact (1 ≤ (20 : ℝ))) (_ : Fact (-1 < (9 : ℝ))),
      ‖hilbertMatrixCLM 20 9 hα2 hpα‖ =
        Real.pi / Real.sin (((9 : ℝ) + 2) * Real.pi / 20) ∧
      (9 : ℝ) < alphaLow 20 := by
  have : Fact (1 ≤ (20 : ℝ)) := ⟨by norm_num⟩
  have : Fact (-1 < (9 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨_hdisc, _hp13, hpc, hlow⟩ := remark3_witness_20
  have hα2 : 1 < (9 : ℝ) + 2 := by norm_num
  have hpα : (9 : ℝ) + 2 < 20 := by norm_num
  refine ⟨hα2, hpα, inferInstance, inferInstance, ?_, hlow⟩
  exact norm_hilbertMatrixCLM_eq_of_pCurve_le (by norm_num) hpc

/-- Remark 5 improvement window: for every `0 ≤ α`, the interval
`[pCurve α, pCurveDK α)` is nonempty and Karapetrović's conjecture holds for all `p` in it. -/
theorem norm_hilbertMatrixCLM_eq_on_pCurve_Ico_pCurveDK {α : ℝ}
    [Fact (-1 < α)] (hα : 0 ≤ α) :
    (Set.Ico (pCurve α) (pCurveDK α)).Nonempty ∧
      ∀ {p : ℝ} [Fact (1 ≤ p)], p ∈ Set.Ico (pCurve α) (pCurveDK α) →
        ∃ (hα2 : 1 < α + 2) (hpα : α + 2 < p),
          ‖hilbertMatrixCLM p α hα2 hpα‖ = Real.pi / Real.sin ((α + 2) * Real.pi / p) := by
  refine ⟨⟨pCurve α, left_mem_Ico.mpr (pCurve_lt_pCurveDK hα)⟩, fun {p} _ hp ↦ ?_⟩
  exact ⟨one_lt_two.trans_le (le_add_of_nonneg_left hα),
    lt_of_lt_of_le (pCurveCritical_def α ▸ pCurveCritical_lt_pCurve hα) hp.1,
    norm_hilbertMatrixCLM_eq_of_pCurve_le hα hp.1⟩

/-- Section 4 coverage (`\eqref{ZZZZ:::1}`): for `2 < p` and any `0 ≤ α` in the union of the
three prior $\alpha(p)$-ranges (`alphaCurveProp2`, `alphaCurveK1`, `alphaCurveDK`),
Theorem 4.1 applies to yield `‖hilbertMatrixCLM p α ...‖ = π / sin ((α + 2) * π / p)`. -/
theorem norm_hilbertMatrixCLM_eq_of_le_max_prev_curves {p α : ℝ}
    [Fact (1 ≤ p)] [Fact (-1 < α)] (hp2 : 2 < p) (hα0 : 0 ≤ α)
    (hprev : α ≤ max (alphaCurveProp2 p) (max (alphaCurveK1 p) (alphaCurveDK p))) :
    ∃ (hα2 : 1 < α + 2) (hpα : α + 2 < p),
      ‖hilbertMatrixCLM p α hα2 hpα‖ = Real.pi / Real.sin ((α + 2) * Real.pi / p) := by
  have hdisc : 0 ≤ alphaDiscriminant p := by
    rw [alphaDiscriminant_factor]; nlinarith
  have hup := hprev.trans (max_prev_curves_le_alphaUp hp2 (hα0.trans hprev))
  exact ⟨one_lt_two.trans_le (le_add_of_nonneg_left hα0),
    add_two_lt_of_le_alphaUp (by linarith) hdisc (by linarith) hup,
    norm_hilbertMatrixCLM_eq_of_zero_le_le_alphaUp (by linarith) hdisc (by linarith) hα0 hup⟩

end Papers.arxiv_2601_13672

end
