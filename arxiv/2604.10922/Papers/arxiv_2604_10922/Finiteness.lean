module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Milanian, Alex Dytso, Martina
   Cardone, "$α$-Mutual Information for the Gaussian Noise Channel", arXiv:2604.10922 (v3),
   https://arxiv.org/abs/2604.10922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2604_10922.AlphaIMMSE
public import Papers.arxiv_2604_10922.QuantizerInfoDim

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Finiteness and Sharp Moment Thresholds (`arXiv:2604.10922v3`)

Equivalent characterizations of the finiteness of Gaussian $\alpha$-mutual information and sharp
moment thresholds and moment-constrained supremum behavior around $k = \alpha - 1$ for Milanian,
Dytso, and Cardone, *"$\alpha$-Mutual Information for the Gaussian Noise Channel"*
(`arXiv:2604.10922v3`), proved under standard Lean axioms.

## Main declarations

- `tiltedOutputPartition_pos_and_le_of_lt_one`, `eLpNorm_awgnOutputPDF_pos_and_lt_top_of_lt_one`,
  `awgnAlphaMI_lt_top_and_renyiInfoDim_bounds_of_lt_one`: Theorem 1 Case 1 ($\alpha \in (0, 1)$).
- `eLpNorm_awgnOutputPDF_lt_top_iff_hasTiltedOutputPDF`, `awgnFloorUpperConst`,
  `awgnFloorLowerConst`, `awgnAlphaMI_inv_ereal_bounds_floor`,
  `finiteness_awgnAlphaMI_tfae_of_one_lt`, `awgnAlphaMI_lt_top_iff_renyiEntropyRV_floor_lt_top`,
  `hasTiltedOutputPDF_iff_renyiEntropyRV_floor_lt_top`: Theorem 1 Case 2 ($\alpha > 1$) eight-way
  equivalence and explicit integer-part Rényi entropy bounds.
- `hasTiltedOutputPDF_of_moment_gt_sub_one`, `awgnAlphaMI_lt_top_of_moment_gt_sub_one`,
  `hasTiltedOutputPDF_of_moment`, `awgnAlphaMI_lt_top_of_moment`,
  `hasTiltedOutputPDF_of_integrable_rpow`, `awgnAlphaMI_lt_top_of_integrable_rpow`,
  `iSup_awgnAlphaMI_moment_le_lt_top`, `not_exists_moment_alpha_lt_top_awgnAlphaMI_eq_top`,
  `exists_symmetric_moment_sub_one_lt_top_awgnAlphaMI_eq_top`,
  `exists_zero_mean_moment_sub_one_lt_top_awgnAlphaMI_eq_top`,
  `iSup_awgnAlphaMI_moment_le_eq_top`, `iSup_awgnAlphaMI_moment_le_eq_top_of_zero_le`:
  Proposition 1 and moment-constrained supremum dichotomy around the sharp critical exponent
  $k = \alpha - 1$.

## Source correspondence

- `\label{thm:FinitenessAlphaMI}` (`ArXiv_Revision_v2.tex:433-450`) and Appendix F
  `\label{app:FinitenessAlphaMI}` (`ArXiv_Revision_v2.tex:1634-1742`).
- `\label{prop:moment_conditions}` (`ArXiv_Revision_v2.tex:457-491`) and Remark
  (`ArXiv_Revision_v2.tex:497-505`).
-/

public section

namespace Papers.arxiv_2604_10922

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

/-! ### Theorem 1: Finiteness of Gaussian $\alpha$-Mutual Information -/

private lemma continuous_awgnOutputPDF_aux (P : Measure ℝ) [IsProbabilityMeasure P] {s : ℝ}
    (hs : 0 < s) : Continuous (awgnOutputPDF P s) := by
  rw [funext (awgnOutputPDF_def P s)]
  exact continuous_iff_continuousAt.mpr fun y ↦
    (hasDerivAt_gaussianSmoothedPDF P (inv_pos.mpr hs) y).continuousAt

private lemma awgnOutputPDF_pos_aux (P : Measure ℝ) [IsProbabilityMeasure P] {s : ℝ}
    (hs : 0 < s) (y : ℝ) : 0 < awgnOutputPDF P s y := by
  rw [awgnOutputPDF_def]; exact gaussianSmoothedPDF_pos P (inv_pos.mpr hs) y

/-- Equivalence between $L^{1/\alpha}$-norm finiteness $\|f_{\mathsf{Y}}(\cdot;
\alpha\,\mathrm{snr})\|_{1/\alpha} < \infty$ and `HasTiltedOutputPDF α P snr` for $\alpha > 0$
and $\mathrm{snr} > 0$. -/
theorem eLpNorm_awgnOutputPDF_lt_top_iff_hasTiltedOutputPDF (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr) :
    eLpNorm (awgnOutputPDF P (α * snr)) (ENNReal.ofReal (1 / α)) volume < ∞ ↔
      HasTiltedOutputPDF α P snr := by
  have hs : 0 < α * snr := mul_pos hα hsnr
  have hp0 : ENNReal.ofReal (1 / α) ≠ 0 := (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hα)).ne'
  have hm0 := (continuous_awgnOutputPDF_aux P hs).measurable.aestronglyMeasurable (μ := volume)
  rw [hasTiltedOutputPDF_iff_integrable P hs,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hm0,
    ENNReal.toReal_ofReal (one_div_nonneg.mpr hα.le), one_div_one_div]
  have hcongr : (fun y ↦ ‖awgnOutputPDF P (α * snr) y‖ₑ ^ (1 / α)) =
      fun y ↦ ENNReal.ofReal (awgnOutputPDF P (α * snr) y ^ (1 / α)) := funext fun y ↦ by
    have hnn := (awgnOutputPDF_pos_aux P hs y).le
    rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn (one_div_nonneg.mpr hα.le)]
  rw [hcongr, ENNReal.rpow_lt_top_iff_of_pos hα]
  have hm := ((continuous_awgnOutputPDF_aux P hs).measurable.pow_const (1 / α)).aestronglyMeasurable
    (μ := volume)
  have hnn : 0 ≤ᵐ[volume] fun t ↦ awgnOutputPDF P (α * snr) t ^ (1 / α) :=
    ae_of_all _ fun t ↦ Real.rpow_nonneg (awgnOutputPDF_pos_aux P hs t).le _
  exact ⟨fun hlt ↦ ⟨hm, (hasFiniteIntegral_iff_ofReal hnn).mpr hlt⟩,
    fun hint ↦ (hasFiniteIntegral_iff_ofReal hnn).mp hint.2⟩

/-- Explicit subcritical partition bound (`ArXiv_Revision_v2.tex:1642-1648`): for
$0 < \alpha < 1$ and $\mathrm{snr} > 0$,
$0 < \int_{\mathbb{R}} f_{\mathsf{Y}}(t; \alpha\,\mathrm{snr})^{1/\alpha}\,dt
\le (\sqrt{\alpha\,\mathrm{snr}})^{1/\alpha} / \sqrt{\mathrm{snr}}$. -/
theorem tiltedOutputPartition_pos_and_le_of_lt_one (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hsnr : 0 < snr) :
    0 < tiltedOutputPartition α P snr ∧
      tiltedOutputPartition α P snr ≤ Real.sqrt (α * snr) ^ (1 / α) / Real.sqrt snr := by
  have hfin := hasTiltedOutputPDF_of_lt_one P hα0 hα1 hsnr
  refine ⟨hfin.2, ?_⟩
  have hexp := exp_div_mul_awgnAlphaMI P hα0 hα1.ne hsnr hfin
  rw [← tiltedOutputPartition_def] at hexp
  have hle1 : Real.exp (((α - 1) / α) * (awgnAlphaMI α P snr).toReal) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hα1.le) hα0.le) ENNReal.toReal_nonneg)
  rw [hexp] at hle1
  have hpart_le :
      tiltedOutputPartition α P snr ≤ Real.exp (-(((α - 1) / α) * awgnDelta α snr)) := by
    have hmul :=
      mul_le_mul_of_nonneg_right hle1 (Real.exp_pos (-(((α - 1) / α) * awgnDelta α snr))).le
    rwa [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
  have hexp_eq : Real.exp (-(((α - 1) / α) * awgnDelta α snr)) =
      (2 * Real.pi) ^ ((1 - 1 / α) / 2) * (Real.sqrt (α * snr) ^ (1 / α) / Real.sqrt snr) := by
    have hrhs : Real.sqrt (α * snr) ^ (1 / α) / Real.sqrt snr =
        α ^ (1 / (2 * α)) * snr ^ (1 / (2 * α) - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        Real.mul_rpow hα0.le hsnr.le, mul_div_assoc, ← Real.rpow_sub hsnr]
      congr 1 <;> (congr 1; ring)
    rw [hrhs, awgnDelta_def, Real.rpow_def_of_pos Real.two_pi_pos, Real.rpow_def_of_pos hα0,
      Real.rpow_def_of_pos hsnr, ← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp [hα0.ne', (sub_ne_zero.mpr hα1.ne')]; ring
  refine hpart_le.trans (hexp_eq ▸ mul_le_of_le_one_left (by positivity) ?_)
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi])
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (one_lt_one_div hα0 hα1).le) (by positivity))

/-- Positivity and finiteness of $\|f_{\mathsf{Y}}(\cdot; \alpha\,\mathrm{snr})\|_{1/\alpha}$ for
$0 < \alpha < 1$ and $\mathrm{snr} > 0$ (`ArXiv_Revision_v2.tex:1638`). -/
theorem eLpNorm_awgnOutputPDF_pos_and_lt_top_of_lt_one (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hsnr : 0 < snr) :
    0 < eLpNorm (awgnOutputPDF P (α * snr)) (ENNReal.ofReal (1 / α)) volume ∧
      eLpNorm (awgnOutputPDF P (α * snr)) (ENNReal.ofReal (1 / α)) volume < ∞ := by
  have hfin := hasTiltedOutputPDF_of_lt_one P hα0 hα1 hsnr
  refine ⟨?_, (eLpNorm_awgnOutputPDF_lt_top_iff_hasTiltedOutputPDF P hα0 hsnr).mpr hfin⟩
  have hs : 0 < α * snr := mul_pos hα0 hsnr
  have hp0 : ENNReal.ofReal (1 / α) ≠ 0 := (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hα0)).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
    (continuous_awgnOutputPDF_aux P hs).measurable.aestronglyMeasurable,
    ENNReal.toReal_ofReal (one_div_nonneg.mpr hα0.le), one_div_one_div]
  have hcongr : (fun y ↦ ‖awgnOutputPDF P (α * snr) y‖ₑ ^ (1 / α)) =
      fun y ↦ ENNReal.ofReal (awgnOutputPDF P (α * snr) y ^ (1 / α)) := funext fun y ↦ by
    have hnn := (awgnOutputPDF_pos_aux P hs y).le
    rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn (one_div_nonneg.mpr hα0.le)]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hfin.1
    (ae_of_all _ fun t ↦ Real.rpow_nonneg (awgnOutputPDF_pos_aux P hs t).le _),
    ← tiltedOutputPartition_def]
  exact ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hfin.2) ENNReal.ofReal_ne_top

/-- **Theorem 1, Case 1** (`\label{thm:FinitenessAlphaMI}`, `ArXiv_Revision_v2.tex:437`): for
every Borel probability measure $P$ on $\mathbb{R}$, $0 < \alpha < 1$, and $\mathrm{snr} > 0$,
$I_\alpha(\mathsf{X}; \mathrm{snr}) < \infty$ and
$0 \le \underline{d}_{1/\alpha}(\mathsf{X}) \le \overline{d}_{1/\alpha}(\mathsf{X}) \le 1$. -/
theorem awgnAlphaMI_lt_top_and_renyiInfoDim_bounds_of_lt_one (P : Measure ℝ)
    [IsProbabilityMeasure P] {α snr : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hsnr : 0 < snr) :
    awgnAlphaMI α P snr < ∞ ∧
      0 ≤ lowerRenyiInfoDim (1 / α) P ∧ upperRenyiInfoDim (1 / α) P ≤ 1 := by
  have hfin := hasTiltedOutputPDF_of_lt_one P hα0 hα1 hsnr
  have h1α : 1 < ENNReal.ofReal (1 / α) :=
    ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr
      (one_lt_one_div hα0 hα1)
  exact ⟨awgnAlphaMI_lt_top_of_hasTiltedOutputPDF P hα0 hα1.ne hsnr hfin,
    lowerRenyiInfoDim_nonneg P (one_div_pos.mpr hα0),
    upperRenyiInfoDim_le_one_of_floor_lt_top P (one_div_pos.mpr hα0)
      (renyiEntropyRV_lt_top_of_one_lt h1α _ P)⟩

/-! ### Theorem 1, Case 2: Supercritical Eight-Way Equivalence ($\alpha > 1$) -/

private lemma lintegral_eq_tsum_floor (μ : Measure ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ = ∑' k : ℤ, ∫⁻ x in {x : ℝ | ⌊x⌋ = k}, f x ∂μ := by
  have hμ : μ = Measure.sum (fun k : ℤ ↦ μ.restrict {x : ℝ | ⌊x⌋ = k}) := by
    ext s hs; rw [Measure.sum_apply _ hs]; simp_rw [Measure.restrict_apply hs]
    rw [← measure_iUnion (f := fun k : ℤ ↦ s ∩ {x : ℝ | ⌊x⌋ = k}) (fun i j hij ↦
      Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.2.symm.trans hj.2))
      fun k ↦ hs.inter (Int.measurable_floor (measurableSet_singleton k))]
    congr 1; ext x; simp
  conv_lhs => rw [hμ]; exact lintegral_sum_measure f _

private lemma ennreal_rpow_tsum_le {ι : Type*} (f : ι → ℝ≥0∞) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) : (∑' i : ι, f i) ^ p ≤ ∑' i : ι, (f i) ^ p := by
  classical
  have hfin : ∀ s : Finset ι, (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, (f i) ^ p := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos hp0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1).trans (add_le_add le_rfl ih)
  have hsum_le : ∑' i : ι, f i ≤ (∑' i : ι, (f i) ^ p) ^ (1 / p) := by
    rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
    calc ∑ i ∈ s, f i = ((∑ i ∈ s, f i) ^ p) ^ (1 / p) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ (∑' i : ι, (f i) ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow ((hfin s).trans (sum_le_tsum s)) (by positivity)
  calc (∑' i : ι, f i) ^ p ≤ ((∑' i : ι, (f i) ^ p) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow hsum_le hp0.le
    _ = ∑' i : ι, (f i) ^ p := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

/-- Explicit constant $C_\alpha = (2\pi)^{-1/(2\alpha)} e^{1/(2\alpha)} \sqrt{4\pi\alpha} =
\int_{\mathbb{R}} \bigl(\frac{1}{\sqrt{2\pi}} e^{-y^2/4} e^{1/2}\bigr)^{1/\alpha}\,dy$ from
Appendix F (`ArXiv_Revision_v2.tex:1704-1705`). -/
def awgnFloorUpperConst (α : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(1 / (2 * α))) * Real.exp (1 / (2 * α)) * Real.sqrt (4 * Real.pi * α)

/-- Explicit lower-bound constant $\frac{1}{\sqrt{2\pi}} e^{-2}$ from Appendix F
(`ArXiv_Revision_v2.tex:1720, 1728, 1737`). -/
def awgnFloorLowerConst : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2)

theorem awgnFloorUpperConst_pos {α : ℝ} (hα : 0 < α) : 0 < awgnFloorUpperConst α := by
  dsimp [awgnFloorUpperConst]; positivity

theorem awgnFloorLowerConst_pos : 0 < awgnFloorLowerConst := by
  dsimp [awgnFloorLowerConst]; positivity

private lemma lintegral_awgnOutputPDF_one_bounds_floor (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα : 1 < α) :
    ENNReal.ofReal (awgnFloorLowerConst ^ (1 / α)) *
        (∑' k : ℤ, (P {x : ℝ | ⌊x⌋ = k}) ^ (1 / α)) ≤
      ∫⁻ y, ENNReal.ofReal (awgnOutputPDF P 1 y ^ (1 / α)) ∂volume ∧
    ∫⁻ y, ENNReal.ofReal (awgnOutputPDF P 1 y ^ (1 / α)) ∂volume ≤
      ENNReal.ofReal (awgnFloorUpperConst α) *
        (∑' k : ℤ, (P {x : ℝ | ⌊x⌋ = k}) ^ (1 / α)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hp0 : 0 < 1 / α := one_div_pos.mpr hα0
  have hp1 : 1 / α ≤ 1 := div_le_one_of_le₀ hα.le hα0.le
  let g : ℝ → ℝ := fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (1 / 2) * Real.exp (-t ^ 2 / 4)
  have hg_pos : ∀ t, 0 < g t := fun t ↦ by dsimp [g]; positivity
  have hcell_ub : ∀ (k : ℤ) (y x : ℝ), ⌊x⌋ = k →
      gaussianPDFReal x (Real.toNNReal (1 : ℝ)⁻¹) y ≤ g (y - k) := fun k y x hxk ↦ by
    obtain ⟨hx1, hx2⟩ := Int.floor_eq_iff.mp hxk
    have hsq : -(y - x) ^ 2 / 2 ≤ 1 / 2 + -(y - (k : ℝ)) ^ 2 / 4 := by
      nlinarith [sq_nonneg ((y - (k : ℝ)) / 2 - (x - (k : ℝ))),
        show (x - (k : ℝ)) ^ 2 ≤ 1 by nlinarith]
    rw [inv_one, gaussianPDFReal_toNNReal_of_pos one_pos, mul_one]; dsimp [g]
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simpa using hsq)) (by positivity)
  have hcell_lb : ∀ (k : ℤ) (y x : ℝ), ⌊y⌋ = k → ⌊x⌋ = k →
      awgnFloorLowerConst ≤ gaussianPDFReal x (Real.toNNReal (1 : ℝ)⁻¹) y :=
    fun k y x hyk hxk ↦ by
      obtain ⟨hx1, hx2⟩ := Int.floor_eq_iff.mp hxk; obtain ⟨hy1, hy2⟩ := Int.floor_eq_iff.mp hyk
      have hdiff : |y - x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [inv_one, gaussianPDFReal_toNNReal_of_pos one_pos, mul_one]; dsimp [awgnFloorLowerConst]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        nlinarith [sq_abs (y - x), sq_nonneg |y - x|])) (by positivity)
  have hpdf_l : ∀ y : ℝ, ENNReal.ofReal (awgnOutputPDF P 1 y) =
      ∫⁻ x, ENNReal.ofReal (gaussianPDFReal x (Real.toNNReal (1 : ℝ)⁻¹) y) ∂P := fun y ↦ by
    rw [awgnOutputPDF_def, gaussianSmoothedPDF_def, ofReal_integral_eq_lintegral_ofReal
      (integrable_gaussianPDFReal_left P (by simp) y)
      (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg _ _ _)]
  have hint_g : ∫⁻ t : ℝ, ENNReal.ofReal (g t ^ (1 / α)) ∂volume =
      ENNReal.ofReal (awgnFloorUpperConst α) := by
    have hpt : (fun t : ℝ ↦ g t ^ (1 / α)) = fun t : ℝ ↦
        ((2 * Real.pi) ^ (-(1 / (2 * α))) * Real.exp (1 / (2 * α))) *
          Real.exp (-(1 / (4 * α)) * t ^ 2) := funext fun t ↦ by
      dsimp [g]; rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow,
        ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.exp_mul, ← Real.exp_mul]
      congr 1; · (congr 1 <;> (congr 1; ring))
      · congr 1; ring
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hpt ▸ (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * α))).const_mul _)
      (ae_of_all _ fun t ↦ (Real.rpow_pos_of_pos (hg_pos t) _).le)]
    congr 1; rw [hpt, integral_const_mul, integral_gaussian (1 / (4 * α))]
    dsimp [awgnFloorUpperConst]; congr 2; field_simp [hα0.ne']
  constructor
  · rw [lintegral_eq_tsum_floor volume, ← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun k ↦ ?_
    have hk_m : MeasurableSet {x : ℝ | ⌊x⌋ = k} := Int.measurable_floor (measurableSet_singleton k)
    have hvol : volume {y : ℝ | ⌊y⌋ = k} = 1 := by
      rw [show {y : ℝ | ⌊y⌋ = k} = Set.Ico (k : ℝ) ((k : ℝ) + 1) from
        Set.ext fun _ ↦ Int.floor_eq_iff, Real.volume_Ico]; simp
    have hc : ENNReal.ofReal (awgnFloorLowerConst ^ (1 / α)) * (P {x : ℝ | ⌊x⌋ = k}) ^ (1 / α) =
        ∫⁻ _ in {y : ℝ | ⌊y⌋ = k}, ENNReal.ofReal (awgnFloorLowerConst ^ (1 / α)) *
          (P {x : ℝ | ⌊x⌋ = k}) ^ (1 / α) ∂volume := by rw [setLIntegral_const, hvol, mul_one]
    refine hc.trans_le (lintegral_mono_ae ((ae_restrict_mem hk_m).mono fun y hy ↦ ?_))
    have h1 : ENNReal.ofReal awgnFloorLowerConst * P {x : ℝ | ⌊x⌋ = k} ≤
        ENNReal.ofReal (awgnOutputPDF P 1 y) := by
      rw [hpdf_l y, lintegral_eq_tsum_floor P]
      refine (?_ : _ ≤ ∫⁻ x in {x : ℝ | ⌊x⌋ = k},
          ENNReal.ofReal (gaussianPDFReal x (Real.toNNReal (1 : ℝ)⁻¹) y) ∂P).trans
        (le_tsum (fun j : ℤ ↦ ∫⁻ x in {x : ℝ | ⌊x⌋ = j},
          ENNReal.ofReal (gaussianPDFReal x (Real.toNNReal (1 : ℝ)⁻¹) y) ∂P) k)
      rw [← setLIntegral_const]
      exact lintegral_mono_ae ((ae_restrict_mem hk_m).mono fun x hx ↦
        ENNReal.ofReal_le_ofReal (hcell_lb k y x hy hx))
    rw [← ENNReal.ofReal_rpow_of_nonneg (awgnOutputPDF_pos_aux P one_pos y).le hp0.le,
      ← ENNReal.ofReal_rpow_of_nonneg awgnFloorLowerConst_pos.le hp0.le,
      ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    exact ENNReal.rpow_le_rpow h1 hp0.le
  · have hm_g : ∀ k : ℤ, Measurable fun y : ℝ ↦ ENNReal.ofReal (g (y - k) ^ (1 / α)) := fun k ↦
      ENNReal.measurable_ofReal.comp
        ((Continuous.rpow_const (by dsimp [g]; fun_prop) fun _ ↦ Or.inl (hg_pos _).ne').measurable)
    calc ∫⁻ y, ENNReal.ofReal (awgnOutputPDF P 1 y ^ (1 / α)) ∂volume
        ≤ ∫⁻ y, ∑' k : ℤ, (P {x : ℝ | ⌊x⌋ = k}) ^ (1 / α) *
            ENNReal.ofReal (g (y - k) ^ (1 / α)) ∂volume := lintegral_mono fun y ↦ by
          rw [← ENNReal.ofReal_rpow_of_nonneg (awgnOutputPDF_pos_aux P one_pos y).le hp0.le,
            hpdf_l y, lintegral_eq_tsum_floor P]
          refine (ennreal_rpow_tsum_le _ hp0 hp1).trans (tsum_le_tsum fun k ↦ ?_)
          have h1 : ∫⁻ x in {x : ℝ | ⌊x⌋ = k},
                ENNReal.ofReal (gaussianPDFReal x (Real.toNNReal (1 : ℝ)⁻¹) y) ∂P ≤
              P {x : ℝ | ⌊x⌋ = k} * ENNReal.ofReal (g (y - k)) :=
            (lintegral_mono_ae ((ae_restrict_mem (Int.measurable_floor
              (measurableSet_singleton k))).mono fun x hx ↦
              ENNReal.ofReal_le_ofReal (hcell_ub k y x hx))).trans_eq
              (by rw [setLIntegral_const, mul_comm]; rfl)
          exact (ENNReal.rpow_le_rpow h1 hp0.le).trans_eq (by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
              ENNReal.ofReal_rpow_of_nonneg (hg_pos (y - k)).le hp0.le])
      _ = ∑' k : ℤ, (P {x : ℝ | ⌊x⌋ = k}) ^ (1 / α) * ENNReal.ofReal (awgnFloorUpperConst α) := by
          rw [lintegral_tsum fun k ↦ (hm_g k).aemeasurable.const_mul _]
          exact tsum_congr fun k ↦ by
            rw [lintegral_const_mul _ (hm_g k),
              lintegral_sub_right_eq_self (fun t : ℝ ↦ ENNReal.ofReal (g t ^ (1 / α))) (k : ℝ),
              hint_g]
      _ = ENNReal.ofReal (awgnFloorUpperConst α) * ∑' k : ℤ, (P {x : ℝ | ⌊x⌋ = k}) ^ (1 / α) := by
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ ↦ mul_comm _ _

private lemma ereal_coe_renyiEntropyRV_floor_of_one_lt (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα : 1 < α) :
    (renyiEntropyRV (ENNReal.ofReal (1 / α)) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P : EReal) =
      (((α / (α - 1)) : ℝ) : EReal) *
        ENNReal.log (∑' k : ℤ, (P {x : ℝ | ⌊x⌋ = k}) ^ (1 / α)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα; have hp0 : 0 < 1 / α := one_div_pos.mpr hα0
  have hp1 : 1 / α < 1 := (div_lt_one hα0).mpr hα
  have hsum : HasSum (fun k : ℤ ↦ P {x : ℝ | ⌊x⌋ = k}) 1 :=
    hasSum_fiber_of_countable Int.measurable_floor P
  let p : PMF ℤ := ⟨fun k ↦ P {x : ℝ | ⌊x⌋ = k}, hsum⟩
  have hne1 : ENNReal.ofReal (1 / α) ≠ 1 := fun h ↦ hp1.ne (by
    have h1 := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_one] at h1)
  rw [show (fun x : ℝ ↦ (⌊x⌋ : ℝ)) = Int.cast ∘ Int.floor from rfl,
    renyiEntropyRV_comp_of_injective Int.cast_injective _ Int.floor P,
    renyiEntropyRV_of_hasSum _ hsum]
  change (pmfRenyiEntropy (ENNReal.ofReal (1 / α)) p : EReal) = _
  rw [pmfRenyiEntropy_of_ne (ENNReal.ofReal_pos.mpr hp0).ne' hne1 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le,
    show (1 - 1 / α)⁻¹ = α / (α - 1) by field_simp [hα0.ne', (sub_pos.mpr hα).ne']]
  have h1S : 1 ≤ ∑' k : ℤ, (p k) ^ (1 / α) := p.tsum_coe ▸ tsum_le_tsum fun k ↦ by
    simpa using ENNReal.rpow_le_rpow_of_exponent_ge (p.coe_le_one k) hp1.le
  exact EReal.coe_toENNReal (EReal.mul_nonneg
    (EReal.coe_nonneg.mpr (div_pos hα0 (sub_pos.mpr hα)).le) (ENNReal.zero_le_log_iff.mpr h1S))

/-- Two-sided `EReal` bounds between $I_\alpha(\mathsf{X}; 1/\alpha)$ and
$H_{1/\alpha}(\lfloor \mathsf{X} \rfloor)$ for $\alpha > 1$
(`ArXiv_Revision_v2.tex:1711-1716, 1734-1738`). -/
theorem awgnAlphaMI_inv_ereal_bounds_floor (P : Measure ℝ) [IsProbabilityMeasure P] {α : ℝ}
    (hα : 1 < α) :
    (((α - 1)⁻¹ * Real.log awgnFloorLowerConst : ℝ) : EReal) +
        (renyiEntropyRV (ENNReal.ofReal (1 / α)) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P : EReal) +
        (awgnDelta α (1 / α) : EReal) ≤
      (awgnAlphaMI α P (1 / α) : EReal) ∧
    (awgnAlphaMI α P (1 / α) : EReal) ≤
      (((α / (α - 1)) * Real.log (awgnFloorUpperConst α) : ℝ) : EReal) +
        (renyiEntropyRV (ENNReal.ofReal (1 / α)) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P : EReal) +
        (awgnDelta α (1 / α) : EReal) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hc_pos : 0 < α / (α - 1) := div_pos hα0 (sub_pos.mpr hα)
  obtain ⟨hlb, hub⟩ := lintegral_awgnOutputPDF_one_bounds_floor P hα
  have hmi := awgnAlphaMI_ereal_eq_second P hα0 hα.ne' (one_div_pos.mpr hα0)
  rw [mul_one_div_cancel hα0.ne'] at hmi
  rw [hmi, ereal_coe_renyiEntropyRV_floor_of_one_lt P hα]
  set S := ∑' k : ℤ, (P {x : ℝ | ⌊x⌋ = k}) ^ (1 / α)
  let p : PMF ℤ := ⟨fun k ↦ P {x : ℝ | ⌊x⌋ = k}, hasSum_fiber_of_countable Int.measurable_floor P⟩
  obtain ⟨k0, hk0⟩ := p.support_nonempty
  have hS_pos : 0 < S :=
    (ENNReal.rpow_pos ((p.apply_pos_iff k0).mpr hk0) (p.apply_ne_top k0)).trans_le
      (le_tsum (fun k : ℤ ↦ (P {x : ℝ | ⌊x⌋ = k}) ^ (1 / α)) k0)
  have hdist : ∀ (c : ℝ) (hc : 0 < c),
      (((α / (α - 1)) : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal c * S) =
        (((α / (α - 1)) * Real.log c : ℝ) : EReal) +
          (((α / (α - 1)) : ℝ) : EReal) * ENNReal.log S := fun c hc ↦ by
    rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos hc]
    by_cases hStop : S = ∞
    · rw [hStop, ENNReal.log_top, EReal.coe_add_top, EReal.coe_mul_top_of_pos hc_pos,
        EReal.coe_add_top]
    · rw [ENNReal.log_pos_real hS_pos.ne' hStop]; norm_cast; ring
  constructor
  · have hlog1 := mul_le_mul_of_nonneg_left (ENNReal.log_monotone hlb)
      (EReal.coe_nonneg.mpr hc_pos.le)
    rw [hdist _ (Real.rpow_pos_of_pos awgnFloorLowerConst_pos _),
      Real.log_rpow awgnFloorLowerConst_pos,
      show (α / (α - 1)) * (1 / α * Real.log awgnFloorLowerConst) =
        (α - 1)⁻¹ * Real.log awgnFloorLowerConst by
        field_simp [hα0.ne', (sub_pos.mpr hα).ne']] at hlog1
    exact add_le_add hlog1 le_rfl
  · have hlog2 := mul_le_mul_of_nonneg_left (ENNReal.log_monotone hub)
      (EReal.coe_nonneg.mpr hc_pos.le)
    rw [hdist _ (awgnFloorUpperConst_pos hα0)] at hlog2; exact add_le_add hlog2 le_rfl

/-- Direct equivalence $I_\alpha(\mathsf{X}; \mathrm{snr}) < \infty \iff
H_{1/\alpha}(\lfloor \mathsf{X} \rfloor) < \infty$ for $\alpha > 1$ and $\mathrm{snr} > 0$. -/
theorem awgnAlphaMI_lt_top_iff_renyiEntropyRV_floor_lt_top (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα : 1 < α) (hsnr : 0 < snr) :
    awgnAlphaMI α P snr < ∞ ↔
      renyiEntropyRV (ENNReal.ofReal (1 / α)) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞ := by
  have hα0 : 0 < α := zero_lt_one.trans hα; have hsnr0 : 0 < 1 / α := one_div_pos.mpr hα0
  have hprop : awgnAlphaMI α P snr < ∞ ↔ awgnAlphaMI α P (1 / α) < ∞ := by
    rw [← hasTiltedOutputPDF_iff_awgnAlphaMI_lt_top P hα hsnr,
      ← hasTiltedOutputPDF_iff_awgnAlphaMI_lt_top P hα hsnr0]
    exact ⟨hasTiltedOutputPDF_of_hasTiltedOutputPDF P hα0 hsnr hsnr0,
      hasTiltedOutputPDF_of_hasTiltedOutputPDF P hα0 hsnr0 hsnr⟩
  rw [hprop]; obtain ⟨hlb, hub⟩ := awgnAlphaMI_inv_ereal_bounds_floor P hα
  constructor <;> intro hlt <;> by_contra htop <;> rw [not_lt, top_le_iff] at htop
  · rw [htop, EReal.coe_ennreal_top, EReal.coe_add_top, EReal.top_add_coe] at hlb
    exact hlt.ne (EReal.coe_ennreal_eq_top_iff.mp (top_unique hlb))
  · rw [htop, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hlt.ne, ← EReal.coe_add,
      ← EReal.coe_add] at hub
    exact EReal.coe_ne_top _ (top_unique hub)

/-- Direct equivalence `HasTiltedOutputPDF α P snr ↔ H_{1/α}(⌊X⌋) < ∞` for $\alpha > 1$ and
$\mathrm{snr} > 0$. -/
theorem hasTiltedOutputPDF_iff_renyiEntropyRV_floor_lt_top (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα : 1 < α) (hsnr : 0 < snr) :
    HasTiltedOutputPDF α P snr ↔
      renyiEntropyRV (ENNReal.ofReal (1 / α)) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞ :=
  (hasTiltedOutputPDF_iff_awgnAlphaMI_lt_top P hα hsnr).trans
    (awgnAlphaMI_lt_top_iff_renyiEntropyRV_floor_lt_top P hα hsnr)

/-- **Theorem 1, Case 2** (`\label{thm:FinitenessAlphaMI}`, `ArXiv_Revision_v2.tex:438-448`): for
any Borel probability measure $P$ on $\mathbb{R}$ and $\alpha > 1$, all eight finiteness conditions
`(a)`–`(h)` are mutually equivalent. -/
theorem finiteness_awgnAlphaMI_tfae_of_one_lt (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα : 1 < α) :
    [∃ snr > 0, awgnAlphaMI α P snr < ∞,
     ∀ snr > 0, awgnAlphaMI α P snr < ∞,
     ∃ snr > 0, eLpNorm (awgnOutputPDF P (α * snr)) (ENNReal.ofReal (1 / α)) volume < ∞,
     ∀ snr > 0, eLpNorm (awgnOutputPDF P (α * snr)) (ENNReal.ofReal (1 / α)) volume < ∞,
     ∃ snr > 0, HasTiltedOutputPDF α P snr,
     ∀ snr > 0, HasTiltedOutputPDF α P snr,
     renyiEntropyRV (ENNReal.ofReal (1 / α)) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞,
     0 ≤ lowerRenyiInfoDim (1 / α) P ∧ upperRenyiInfoDim (1 / α) P ≤ 1].TFAE := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  tfae_have 1 → 7
  | ⟨snr, hsnr, hlt⟩ => (awgnAlphaMI_lt_top_iff_renyiEntropyRV_floor_lt_top P hα hsnr).mp hlt
  tfae_have 7 → 2
  | hfl, snr, hsnr => (awgnAlphaMI_lt_top_iff_renyiEntropyRV_floor_lt_top P hα hsnr).mpr hfl
  tfae_have 2 → 1 | hall => ⟨1, one_pos, hall 1 one_pos⟩
  tfae_have 2 → 6
  | hall, snr, hsnr => (hasTiltedOutputPDF_iff_awgnAlphaMI_lt_top P hα hsnr).mpr (hall snr hsnr)
  tfae_have 6 → 5 | hall => ⟨1, one_pos, hall 1 one_pos⟩
  tfae_have 5 → 1
  | ⟨snr, hsnr, hfin⟩ => ⟨snr, hsnr, (hasTiltedOutputPDF_iff_awgnAlphaMI_lt_top P hα hsnr).mp hfin⟩
  tfae_have 6 → 4
  | hall, snr, hsnr =>
      (eLpNorm_awgnOutputPDF_lt_top_iff_hasTiltedOutputPDF P hα0 hsnr).mpr (hall snr hsnr)
  tfae_have 4 → 3 | hall => ⟨1, one_pos, hall 1 one_pos⟩
  tfae_have 3 → 5
  | ⟨snr, hsnr, hlp⟩ =>
      ⟨snr, hsnr, (eLpNorm_awgnOutputPDF_lt_top_iff_hasTiltedOutputPDF P hα0 hsnr).mp hlp⟩
  tfae_have 7 → 8
  | hfl => ⟨lowerRenyiInfoDim_nonneg P (one_div_pos.mpr hα0),
      upperRenyiInfoDim_le_one_of_floor_lt_top P (one_div_pos.mpr hα0) hfl⟩
  tfae_have 8 → 7
  | ⟨_, hup⟩ => renyiEntropyRV_floor_lt_top_of_lowerRenyiInfoDim_lt_top P (one_div_pos.mpr hα0)
      ((le_trans liminf_le_limsup hup).trans_lt (EReal.coe_lt_top 1))
  tfae_finish

/-! ### Proposition 1 and Moment-Constrained Supremum Dichotomy -/

private lemma renyiEntropyRV_floor_lt_top_iff_tsum_lt_top (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα : 1 < α) :
    renyiEntropyRV (ENNReal.ofReal (1 / α)) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞ ↔
      (∑' z : ℤ, (P {x : ℝ | ⌊x⌋ = z}) ^ (1 / α)) < ∞ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hereal := ereal_coe_renyiEntropyRV_floor_of_one_lt P hα
  let p : PMF ℤ := ⟨fun z ↦ P {x : ℝ | ⌊x⌋ = z}, hasSum_fiber_of_countable Int.measurable_floor P⟩
  obtain ⟨z0, hz0⟩ := p.support_nonempty
  have hpos : 0 < ∑' z : ℤ, (P {x : ℝ | ⌊x⌋ = z}) ^ (1 / α) :=
    (ENNReal.rpow_pos ((p.apply_pos_iff z0).mpr hz0) (p.apply_ne_top z0)).trans_le
      (le_tsum (fun z : ℤ ↦ (P {x : ℝ | ⌊x⌋ = z}) ^ (1 / α)) z0)
  constructor
  · intro hfl; by_contra hStop; rw [not_lt, top_le_iff] at hStop
    rw [hStop, ENNReal.log_top, EReal.coe_mul_top_of_pos (div_pos hα0 (sub_pos.mpr hα))] at hereal
    exact hfl.ne (EReal.coe_ennreal_eq_top_iff.mp hereal)
  · intro hS; rw [ENNReal.log_pos_real hpos.ne' hS.ne, ← EReal.coe_mul] at hereal
    rw [lt_top_iff_ne_top]; intro htop; rw [htop, EReal.coe_ennreal_top] at hereal
    exact EReal.coe_ne_top _ hereal.symm

private lemma tsum_floor_rpow_le_of_moment_le (P : Measure ℝ) [IsProbabilityMeasure P]
    {α k P₀ : ℝ} (hα : 1 < α) (hk : α - 1 < k)
    (hmom : ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂P ≤ ENNReal.ofReal P₀) :
    (∑' z : ℤ, (P {x : ℝ | ⌊x⌋ = z}) ^ (1 / α)) ≤
      2 + 2 * (ENNReal.ofReal P₀) ^ (1 / α) *
        (ENNReal.ofReal (∑' n : ℕ, ((((n + 1 : ℕ) : ℝ) ^ (k / (α - 1)))⁻¹))) ^ ((α - 1) / α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα; have hsub : 0 < α - 1 := sub_pos.mpr hα
  have hk0 : 0 < k := hsub.trans hk
  have hpq : α.HolderConjugate (α / (α - 1)) :=
    Real.holderConjugate_iff.mpr ⟨hα, by field_simp [hα0.ne', hsub.ne']; ring⟩
  have hzeta : Summable (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) ^ (k / (α - 1)))⁻¹)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr ((one_lt_div hsub).mpr hk))
  set Z : ℝ := ∑' n : ℕ, ((((n + 1 : ℕ) : ℝ) ^ (k / (α - 1)))⁻¹)
  have htail : ∀ (idx : ℕ → ℤ) (h_inj : Function.Injective idx)
      (h_lb : ∀ n x, ⌊x⌋ = idx n → ((n + 1 : ℕ) : ℝ) ≤ |x|),
      (∑' n : ℕ, (P {x : ℝ | ⌊x⌋ = idx n}) ^ (1 / α)) ≤
        (ENNReal.ofReal P₀) ^ (1 / α) * (ENNReal.ofReal Z) ^ ((α - 1) / α) :=
    fun idx h_inj h_lb ↦ by
      let u : ℕ → ℝ≥0∞ := fun n ↦
        (ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ k) * P {x : ℝ | ⌊x⌋ = idx n}) ^ (1 / α)
      let v : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) ^ (k / α))⁻¹)
      have huv : ∀ n : ℕ, (P {x : ℝ | ⌊x⌋ = idx n}) ^ (1 / α) = u n * v n := fun n ↦ by
        have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
        dsimp [u, v]
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hα0.le),
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hn k), ← Real.rpow_mul hn.le,
          mul_one_div, mul_comm (ENNReal.ofReal _), mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          mul_inv_cancel₀ (Real.rpow_pos_of_pos hn _).ne', ENNReal.ofReal_one, mul_one]
      simp_rw [huv]
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count hpq
        (measurable_of_countable u).aemeasurable (measurable_of_countable v).aemeasurable
      simp only [Pi.mul_apply, lintegral_count] at hhold
      have hu_le : ∑' n : ℕ, u n ^ α ≤ ENNReal.ofReal P₀ := by
        have h1 : ∀ n : ℕ, u n ^ α ≤
            ∫⁻ x in {x : ℝ | ⌊x⌋ = idx n}, ENNReal.ofReal (|x| ^ k) ∂P := fun n ↦ by
          dsimp [u]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hα0.ne', ENNReal.rpow_one,
            ← setLIntegral_const]
          exact lintegral_mono_ae ((ae_restrict_mem
            (Int.measurable_floor (measurableSet_singleton _))).mono fun x hx ↦
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) (h_lb n x hx) hk0.le))
        exact ((tsum_le_tsum h1).trans (tsum_comp_le_tsum_of_injective h_inj
          fun z ↦ ∫⁻ x in {x : ℝ | ⌊x⌋ = z}, ENNReal.ofReal (|x| ^ k) ∂P)).trans
          ((lintegral_eq_tsum_floor P _).symm.trans_le hmom)
      have hv_le : (∑' n : ℕ, v n ^ (α / (α - 1))) ^ (1 / (α / (α - 1))) ≤
          (ENNReal.ofReal Z) ^ ((α - 1) / α) := by
        rw [show 1 / (α / (α - 1)) = (α - 1) / α by field_simp [hα0.ne', hsub.ne']]
        refine ENNReal.rpow_le_rpow (le_of_eq ?_) (div_nonneg hsub.le hα0.le)
        have hv_pow : (fun n : ℕ ↦ v n ^ (α / (α - 1))) = fun n : ℕ ↦
            ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) ^ (k / (α - 1)))⁻¹) := funext fun n ↦ by
          dsimp [v]; have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
          rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.inv_rpow (by positivity),
            ← Real.rpow_mul hn.le,
            show k / α * (α / (α - 1)) = k / (α - 1) by field_simp [hα0.ne', hsub.ne']]
        rw [hv_pow, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hzeta]
      exact hhold.trans (mul_le_mul (ENNReal.rpow_le_rpow hu_le (one_div_nonneg.mpr hα0.le))
        hv_le zero_le zero_le)
  have hpos_sum := htail (fun n : ℕ ↦ ((n + 1 : ℕ) : ℤ))
    (fun a b h ↦ by have := Int.ofNat.inj h; omega) fun n x hx ↦
      (by exact_mod_cast (hx ▸ Int.floor_le x) : ((n + 1 : ℕ) : ℝ) ≤ x).trans (le_abs_self x)
  have hneg_sum := htail (fun n : ℕ ↦ -((n + 2 : ℕ) : ℤ))
    (fun a b h ↦ by have := Int.ofNat.inj (neg_inj.mp h); omega) fun n x hx ↦ by
      have hlt := hx ▸ Int.lt_floor_add_one x
      exact (by push_cast at hlt ⊢; linarith : ((n + 1 : ℕ) : ℝ) ≤ -x).trans (neg_le_abs x)
  let f : ℤ → ℝ≥0∞ := fun z ↦ (P {x : ℝ | ⌊x⌋ = z}) ^ (1 / α)
  let fp : ℤ → ℝ≥0∞ := fun z ↦ if 1 ≤ z then f z else 0
  let fn : ℤ → ℝ≥0∞ := fun z ↦ if z ≤ -2 then f z else 0
  have hfp_eq : (∑' z : ℤ, fp z) ≤ ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) :=
    (Function.Injective.tsum_eq (g := fun n : ℕ ↦ ((n + 1 : ℕ) : ℤ))
      (fun a b h ↦ by have := Int.ofNat.inj h; omega) fun z hz ↦ by
        by_cases h1 : 1 ≤ z; · exact ⟨(z - 1).toNat, by dsimp; omega⟩
        · simp [fp, h1] at hz).symm.trans_le (tsum_le_tsum fun n ↦ by simp [fp])
  have hfn_eq : (∑' z : ℤ, fn z) ≤ ∑' n : ℕ, f (-((n + 2 : ℕ) : ℤ)) :=
    (Function.Injective.tsum_eq (g := fun n : ℕ ↦ -((n + 2 : ℕ) : ℤ))
      (fun a b h ↦ by have := Int.ofNat.inj (neg_inj.mp h); omega) fun z hz ↦ by
        by_cases h2 : z ≤ -2; · exact ⟨(-z - 2).toNat, by dsimp; omega⟩
        · simp [fn, h2] at hz).symm.trans_le (tsum_le_tsum fun n ↦ by simp [fn])
  calc ∑' z : ℤ, f z
      ≤ ∑' z : ℤ, ((if z = 0 then 1 else 0) + (if z = -1 then 1 else 0) + fp z + fn z) :=
        tsum_le_tsum fun z ↦ by
          have hf1 : f z ≤ 1 := by
            simpa [f] using ENNReal.rpow_le_rpow (prob_le_one (μ := P)) (by positivity)
          rcases le_or_gt 1 z with h1 | h1
          · simp only [fp, h1, ↓reduceIte]; exact le_add_of_le_of_nonneg le_add_self zero_le
          · rcases le_or_gt z (-2) with h2 | h2
            · simp only [fn, h2, ↓reduceIte]; exact le_add_self
            · rcases (by omega : z = 0 ∨ z = -1) with rfl | rfl <;>
                { simp only [fp, fn]; norm_num; exact hf1 }
    _ = 2 + (∑' z : ℤ, fp z) + ∑' z : ℤ, fn z := by
        rw [tsum_add, tsum_add, tsum_add, tsum_ite_eq, tsum_ite_eq]; ring
    _ ≤ 2 + (ENNReal.ofReal P₀) ^ (1 / α) * (ENNReal.ofReal Z) ^ ((α - 1) / α) +
          (ENNReal.ofReal P₀) ^ (1 / α) * (ENNReal.ofReal Z) ^ ((α - 1) / α) :=
        add_le_add (add_le_add le_rfl (hfp_eq.trans hpos_sum)) (hfn_eq.trans hneg_sum)
    _ = 2 + 2 * (ENNReal.ofReal P₀) ^ (1 / α) * (ENNReal.ofReal Z) ^ ((α - 1) / α) := by ring

/-- Sharp Hölder moment sufficiency (`k > α - 1`): for any Borel probability measure $P$ on
$\mathbb{R}$, $\alpha > 1$, $\alpha - 1 < k$, and $\mathrm{snr} > 0$,
$\int^- |x|^k\,dP < \infty$ implies `HasTiltedOutputPDF α P snr`. -/
theorem hasTiltedOutputPDF_of_moment_gt_sub_one (P : Measure ℝ) [IsProbabilityMeasure P]
    {α k snr : ℝ} (hα : 1 < α) (hk : α - 1 < k) (hsnr : 0 < snr)
    (hmom : (∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂P) < ∞) : HasTiltedOutputPDF α P snr := by
  rw [hasTiltedOutputPDF_iff_renyiEntropyRV_floor_lt_top P hα hsnr,
    renyiEntropyRV_floor_lt_top_iff_tsum_lt_top P hα]
  exact (tsum_floor_rpow_le_of_moment_le P hα hk
    (le_of_eq (ENNReal.ofReal_toReal hmom.ne).symm)).trans_lt (ENNReal.add_lt_top.mpr
      ⟨by simp, ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (by simp)
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top))
        (ENNReal.rpow_lt_top_of_nonneg
          (div_nonneg (sub_nonneg.mpr hα.le) (zero_lt_one.trans hα).le) ENNReal.ofReal_ne_top)⟩)

/-- Sharp Hölder moment sufficiency (`k > α - 1`): for $\alpha > 1$, $\alpha - 1 < k$, and
$\mathrm{snr} > 0$, $\int^- |x|^k\,dP < \infty$ implies $I_\alpha(\mathsf{X}; \mathrm{snr}) <
\infty$. -/
theorem awgnAlphaMI_lt_top_of_moment_gt_sub_one (P : Measure ℝ) [IsProbabilityMeasure P]
    {α k snr : ℝ} (hα : 1 < α) (hk : α - 1 < k) (hsnr : 0 < snr)
    (hmom : (∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂P) < ∞) : awgnAlphaMI α P snr < ∞ :=
  (hasTiltedOutputPDF_iff_awgnAlphaMI_lt_top P hα hsnr).mp
    (hasTiltedOutputPDF_of_moment_gt_sub_one P hα hk hsnr hmom)

/-- **Proposition 1, Item 1** (`\label{prop:moment_conditions}`, `ArXiv_Revision_v2.tex:460`): for
$\alpha > 1$, $k > \alpha - 1$, and $\mathrm{snr} > 0$, $\int^- |x|^k\,dP < \infty$ implies
`HasTiltedOutputPDF α P snr`. -/
theorem hasTiltedOutputPDF_of_moment (P : Measure ℝ) [IsProbabilityMeasure P]
    {α k snr : ℝ} (hα : 1 < α) (hk : α - 1 < k) (hsnr : 0 < snr)
    (hmom : (∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂P) < ∞) : HasTiltedOutputPDF α P snr :=
  hasTiltedOutputPDF_of_moment_gt_sub_one P hα hk hsnr hmom

/-- **Proposition 1, Item 1** (`\label{prop:moment_conditions}`, `ArXiv_Revision_v2.tex:460`): for
$\alpha > 1$, $k > \alpha - 1$, and $\mathrm{snr} > 0$, $\int^- |x|^k\,dP < \infty$ implies
$I_\alpha(\mathsf{X}; \mathrm{snr}) < \infty$. -/
theorem awgnAlphaMI_lt_top_of_moment (P : Measure ℝ) [IsProbabilityMeasure P]
    {α k snr : ℝ} (hα : 1 < α) (hk : α - 1 < k) (hsnr : 0 < snr)
    (hmom : (∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂P) < ∞) : awgnAlphaMI α P snr < ∞ :=
  awgnAlphaMI_lt_top_of_moment_gt_sub_one P hα hk hsnr hmom

/-- Bochner `Integrable` wrapper for `hasTiltedOutputPDF_of_moment_gt_sub_one`
($k > \alpha - 1$). -/
theorem hasTiltedOutputPDF_of_integrable_rpow (P : Measure ℝ) [IsProbabilityMeasure P]
    {α k snr : ℝ} (hα : 1 < α) (hk : α - 1 < k) (hsnr : 0 < snr)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ k) P) : HasTiltedOutputPDF α P snr := by
  refine hasTiltedOutputPDF_of_moment_gt_sub_one P hα hk hsnr ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hmom (ae_of_all _ fun x ↦ Real.rpow_nonneg (by simp) k)]
  exact ENNReal.ofReal_lt_top

/-- Bochner `Integrable` wrapper for `awgnAlphaMI_lt_top_of_integrable_rpow` ($k > \alpha - 1$). -/
theorem awgnAlphaMI_lt_top_of_integrable_rpow (P : Measure ℝ) [IsProbabilityMeasure P]
    {α k snr : ℝ} (hα : 1 < α) (hk : α - 1 < k) (hsnr : 0 < snr)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ k) P) : awgnAlphaMI α P snr < ∞ :=
  (hasTiltedOutputPDF_iff_awgnAlphaMI_lt_top P hα hsnr).mp
    (hasTiltedOutputPDF_of_integrable_rpow P hα hk hsnr hmom)

/-- Sharpness consequence of Proposition 1 (`k = α > α - 1`): for every $\alpha > 1$ and
$\mathrm{snr} > 0$, no Borel probability measure on $\mathbb{R}$ can satisfy
$\mathbb{E}[|\mathsf{X}|^\alpha] < \infty$ and $I_\alpha(\mathsf{X}; \mathrm{snr}) = \infty$. -/
theorem not_exists_moment_alpha_lt_top_awgnAlphaMI_eq_top {α snr : ℝ} (hα : 1 < α)
    (hsnr : 0 < snr) :
    ¬ ∃ P : ProbabilityMeasure ℝ,
        Integrable (fun x : ℝ ↦ |x| ^ α) (P : Measure ℝ) ∧
          awgnAlphaMI α (P : Measure ℝ) snr = ∞ := by
  rintro ⟨P, hint, htop⟩
  exact (awgnAlphaMI_lt_top_of_integrable_rpow (P : Measure ℝ) hα (by linarith) hsnr hint).ne htop

/-- Complementary uniform finiteness of the moment-constrained supremum whenever $k > \alpha - 1$
(showing that the critical threshold $k = \alpha - 1$ in the Remark at
`ArXiv_Revision_v2.tex:500-505` is sharp). -/
theorem iSup_awgnAlphaMI_moment_le_lt_top {α k P₀ snr : ℝ} (hα : 1 < α) (hk : α - 1 < k)
    (_hP₀ : 0 ≤ P₀) (hsnr : 0 < snr) :
    (⨆ (P : ProbabilityMeasure ℝ)
        (_ : ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(P : Measure ℝ) ≤ ENNReal.ofReal P₀),
        awgnAlphaMI α (P : Measure ℝ) snr) < ∞ := by
  have hα0 : 0 < α := zero_lt_one.trans hα; have hsub : 0 < α - 1 := sub_pos.mpr hα
  let Z : ℝ := ∑' n : ℕ, ((((n + 1 : ℕ) : ℝ) ^ (k / (α - 1)))⁻¹)
  let B_S : ℝ≥0∞ := 2 + 2 * (ENNReal.ofReal P₀) ^ (1 / α) * (ENNReal.ofReal Z) ^ ((α - 1) / α)
  have hBS_lt : B_S < ∞ := ENNReal.add_lt_top.mpr ⟨by simp, ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (by simp) (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      ENNReal.ofReal_ne_top))
    (ENNReal.rpow_lt_top_of_nonneg (div_nonneg hsub.le hα0.le) ENNReal.ofReal_ne_top)⟩
  let s_hi : ℝ := max snr (1 / α); have hs_hi : 0 < s_hi := lt_max_of_lt_left hsnr
  let B_hi : ℝ≥0∞ := ENNReal.ofReal ((α / (α - 1)) *
    Real.log (Real.sqrt (α * s_hi) ^ (1 / α) * (awgnFloorUpperConst α * B_S.toReal)) +
    awgnDelta α s_hi)
  refine (iSup₂_le (a := B_hi) fun P hmom ↦ ?_).trans_lt ENNReal.ofReal_lt_top
  refine (awgnAlphaMI_mono_snr (P : Measure ℝ) hsnr (le_max_left snr (1 / α))).trans ?_
  have hfin_hi := hasTiltedOutputPDF_of_moment_gt_sub_one (P : Measure ℝ) hα hk hs_hi
    (hmom.trans_lt ENNReal.ofReal_lt_top)
  rw [awgnAlphaMI_eq_ofReal_second (P : Measure ℝ) hα0 hα.ne' hs_hi hfin_hi]
  refine ENNReal.ofReal_le_ofReal (add_le_add
    (mul_le_mul_of_nonneg_left (Real.log_le_log hfin_hi.2 ?_) (div_pos hα0 hsub).le) le_rfl)
  have h1_le_hi : 1 ≤ α * s_hi :=
    (mul_one_div_cancel hα0.ne').symm.trans_le (mul_le_mul_of_nonneg_left (le_max_right _ _) hα0.le)
  have hpt_le : ∀ y : ℝ, awgnOutputPDF (P : Measure ℝ) (α * s_hi) y ≤
      Real.sqrt (α * s_hi) * awgnOutputPDF (P : Measure ℝ) 1 y := fun y ↦ by
    rw [awgnOutputPDF_def, awgnOutputPDF_def, gaussianSmoothedPDF_def, gaussianSmoothedPDF_def,
      ← integral_const_mul]
    refine integral_mono (integrable_gaussianPDFReal_left _ (inv_pos.mpr (mul_pos hα0 hs_hi)) y)
      ((integrable_gaussianPDFReal_left _ (by simp) y).const_mul _) fun x ↦ ?_
    rw [gaussianPDFReal_toNNReal_of_pos (inv_pos.mpr (mul_pos hα0 hs_hi)), inv_one,
      gaussianPDFReal_toNNReal_of_pos one_pos, mul_one,
      show (Real.sqrt (2 * Real.pi * (α * s_hi)⁻¹))⁻¹ =
        Real.sqrt (α * s_hi) * (Real.sqrt (2 * Real.pi))⁻¹ by
        rw [Real.sqrt_mul Real.two_pi_pos.le, Real.sqrt_inv, mul_inv, inv_inv, mul_comm], mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by positivity)) (by positivity)
    rw [show -(y - x) ^ 2 / (2 * (α * s_hi)⁻¹) = -(α * s_hi) * (y - x) ^ 2 / 2 by
      field_simp [(mul_pos hα0 hs_hi).ne']]; nlinarith [sq_nonneg (y - x)]
  have hfin1_int : Integrable (fun t ↦ awgnOutputPDF (P : Measure ℝ) 1 t ^ (1 / α)) volume := by
    have h := (hasTiltedOutputPDF_of_hasTiltedOutputPDF
      (P : Measure ℝ) hα0 hs_hi (one_div_pos.mpr hα0) hfin_hi).1
    rwa [mul_one_div_cancel hα0.ne'] at h
  have hpart_hi : tiltedOutputPartition α (P : Measure ℝ) s_hi ≤
      Real.sqrt (α * s_hi) ^ (1 / α) * ∫ y, awgnOutputPDF (P : Measure ℝ) 1 y ^ (1 / α) := by
    rw [tiltedOutputPartition_def, ← integral_const_mul]
    refine integral_mono hfin_hi.1 (hfin1_int.const_mul _) fun y ↦ ?_
    rw [← Real.mul_rpow (by positivity) (awgnOutputPDF_pos_aux (P : Measure ℝ) one_pos y).le]
    exact Real.rpow_le_rpow (awgnOutputPDF_pos_aux (P : Measure ℝ) (mul_pos hα0 hs_hi) y).le
      (hpt_le y) (one_div_nonneg.mpr hα0.le)
  refine hpart_hi.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hub := (lintegral_awgnOutputPDF_one_bounds_floor (P : Measure ℝ) hα).2.trans
    (mul_le_mul_of_nonneg_left (tsum_floor_rpow_le_of_moment_le (P : Measure ℝ) hα hk hmom)
      zero_le)
  rw [← ofReal_integral_eq_lintegral_ofReal hfin1_int
    (ae_of_all _ fun y ↦ Real.rpow_nonneg (awgnOutputPDF_pos_aux (P : Measure ℝ) one_pos y).le _)]
    at hub
  have hto := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBS_lt).ne hub
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun y ↦
    Real.rpow_nonneg (awgnOutputPDF_pos_aux (P : Measure ℝ) one_pos y).le _),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (awgnFloorUpperConst_pos hα0).le] at hto

/-- **Proposition 1, Item 2** (`\label{prop:moment_conditions}`, `ArXiv_Revision_v2.tex:461`): for
every $\alpha > 1$ and $\mathrm{snr} > 0$, there exists a symmetric Borel probability measure $P$
on $\mathbb{R}$ with $\mathbb{E}[|\mathsf{X}|^{\alpha - 1}] < \infty$ and
$I_\alpha(\mathsf{X}; \mathrm{snr}) = \infty$. -/
theorem exists_symmetric_moment_sub_one_lt_top_awgnAlphaMI_eq_top {α snr : ℝ} (hα : 1 < α)
    (hsnr : 0 < snr) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ P.map Neg.neg = P ∧
      Integrable (fun x : ℝ ↦ |x| ^ (α - 1)) P ∧ awgnAlphaMI α P snr = ∞ := by
  have hα0 : 0 < α := zero_lt_one.trans hα; have hsub : 0 < α - 1 := sub_pos.mpr hα
  let u : ℕ → ℝ := fun n ↦ ((((n + 2 : ℕ) : ℝ) ^ α * (Real.log ((n + 2 : ℕ) : ℝ)) ^ α)⁻¹)
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ by
    have : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega))
    dsimp [u]; positivity
  have hu_mom : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ (α - 1) * u n) := by
    refine ((summable_inv_mul_log_rpow_iff hα0).mpr hα).congr fun n ↦ ?_
    have hn : 0 < ((n + 2 : ℕ) : ℝ) := by positivity
    have hlog : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega))
    dsimp [u]; rw [show ((n + 2 : ℕ) : ℝ) ^ α = ((n + 2 : ℕ) : ℝ) ^ (α - 1) * ((n + 2 : ℕ) : ℝ)
      by conv_lhs => rw [show α = (α - 1) + 1 by ring]; rw [Real.rpow_add hn, Real.rpow_one]]
    field_simp [(Real.rpow_pos_of_pos hn _).ne', hn.ne', (Real.rpow_pos_of_pos hlog α).ne']
  have hu_sum : Summable u := Summable.of_nonneg_of_le (fun n ↦ (hu_pos n).le) (fun n ↦
    (one_mul (u n)).symm.trans_le (mul_le_mul_of_nonneg_right
      (Real.one_le_rpow (by exact_mod_cast (by omega)) hsub.le) (hu_pos n).le)) hu_mom
  let S : ℝ := ∑' n : ℕ, u n
  have hS_pos : 0 < S := (hu_pos 0).trans_le (hu_sum.le_tsum 0 fun k _ ↦ (hu_pos k).le)
  have hp_enn : HasSum (fun n : ℕ ↦ ENNReal.ofReal (u n / S)) 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.tendsto_ofReal (div_self hS_pos.ne' ▸ hu_sum.hasSum.div_const S)).congr fun s ↦
      by rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ div_nonneg (hu_pos i).le hS_pos.le]
  let qPMF : PMF ℕ := ⟨fun n ↦ ENNReal.ofReal (u n / S), hp_enn⟩
  let w : ℕ → ℝ := fun n ↦ ((n + 2 : ℕ) : ℝ); let W : Measure ℝ := (qPMF.map w).toMeasure
  let P : Measure ℝ := (2⁻¹ : ℝ≥0∞) • W + (2⁻¹ : ℝ≥0∞) • W.map Neg.neg
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
  let _ : IsProbabilityMeasure P := hP_prob
  have hP_symm : P.map Neg.neg = P := by
    ext s hs; simp only [P, Measure.map_apply measurable_neg hs, add_apply, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_neg (measurable_neg hs), Set.preimage_preimage, neg_neg,
      Set.preimage_id', add_comm]
  have hW_mom : Integrable (fun x : ℝ ↦ |x| ^ (α - 1)) W := by
    refine ⟨(Continuous.measurable (by fun_prop)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg x) _)).mpr ?_⟩
    rw [show W = qPMF.toMeasure.map w from
        (PMF.toMeasure_map w qPMF (measurable_of_countable w)).symm,
      lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (|x| ^ (α - 1))) (by fun_prop)
        (measurable_of_countable w), lintegral_countable']
    have hterm : (fun n : ℕ ↦ ENNReal.ofReal (|w n| ^ (α - 1)) * qPMF.toMeasure {n}) =
        fun n : ℕ ↦ ENNReal.ofReal (S⁻¹ * (((n + 2 : ℕ) : ℝ) ^ (α - 1) * u n)) := funext fun n ↦ by
      rw [PMF.toMeasure_apply_singleton qPMF n (measurableSet_singleton n),
        show |w n| = ((n + 2 : ℕ) : ℝ) from abs_of_nonneg (by positivity)]
      change ENNReal.ofReal (((n + 2 : ℕ) : ℝ) ^ (α - 1)) * ENNReal.ofReal (u n / S) = _
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (inv_nonneg.mpr hS_pos.le)
      (mul_nonneg (by positivity) (hu_pos n).le)) (hu_mom.mul_left S⁻¹)]
    exact ENNReal.ofReal_lt_top
  have hP_mom : Integrable (fun x : ℝ ↦ |x| ^ (α - 1)) P :=
    (hW_mom.smul_measure (by norm_num)).add_measure
      (((integrable_map_measure (Continuous.measurable (by fun_prop)).aestronglyMeasurable
        measurable_neg.aemeasurable).mpr (hW_mom.congr (ae_of_all _ fun x ↦ by simp))).smul_measure
          (by norm_num))
  have hMI_top : awgnAlphaMI α P snr = ∞ := by
    by_contra hne_top
    have hS_fl_lt := (renyiEntropyRV_floor_lt_top_iff_tsum_lt_top P hα).mp
      ((awgnAlphaMI_lt_top_iff_renyiEntropyRV_floor_lt_top P hα hsnr).mp
        (lt_top_iff_ne_top.mpr hne_top))
    apply (show ¬ Summable (fun n : ℕ ↦ ((2 * S) ^ (1 / α))⁻¹ *
        ((((n + 2 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ (1 : ℝ))⁻¹)) by
      rw [summable_mul_left_iff (inv_ne_zero (Real.rpow_pos_of_pos (by positivity) _).ne'),
        summable_inv_mul_log_rpow_iff one_pos]; exact not_lt.mpr le_rfl)
    have hterm_ge : ∀ n : ℕ, ENNReal.ofReal (((2 * S) ^ (1 / α))⁻¹ *
        ((((n + 2 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ (1 : ℝ))⁻¹)) ≤
          (P {x : ℝ | ⌊x⌋ = ((n + 2 : ℕ) : ℤ)}) ^ (1 / α) := fun n ↦ by
      have hp_ge : ENNReal.ofReal (u n / (2 * S)) ≤ P {x : ℝ | ⌊x⌋ = ((n + 2 : ℕ) : ℤ)} := by
        have h1 : (2⁻¹ : ℝ≥0∞) * W {w n} ≤ P {x : ℝ | ⌊x⌋ = ((n + 2 : ℕ) : ℤ)} := by
          dsimp [P]; exact (mul_le_mul_of_nonneg_left (measure_mono (Set.singleton_subset_iff.mpr
            (Int.floor_natCast _))) zero_le).trans le_self_add
        have hqn : qPMF n ≤ W {w n} := by
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply]
          simpa using le_tsum (fun m ↦ if w n = w m then qPMF m else 0) n
        have heq_half : ENNReal.ofReal (u n / (2 * S)) = (2⁻¹ : ℝ≥0∞) * qPMF n := by
          change ENNReal.ofReal (u n / (2 * S)) = (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal (u n / S)
          rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ)⁻¹ by
              rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
            ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        exact (heq_half.trans_le (mul_le_mul_of_nonneg_left hqn zero_le)).trans h1
      refine (le_of_eq ?_).trans (ENNReal.rpow_le_rpow hp_ge (one_div_nonneg.mpr hα0.le))
      rw [ENNReal.ofReal_rpow_of_pos (div_pos (hu_pos n) (by positivity))]; congr 1
      have hn : 0 < ((n + 2 : ℕ) : ℝ) := by positivity
      have hlog : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega))
      dsimp [u]; rw [div_rpow (hu_pos n).le (by positivity), Real.inv_rpow (by positivity),
        Real.mul_rpow (Real.rpow_nonneg hn.le α) (Real.rpow_nonneg hlog.le α),
        ← Real.rpow_mul hn.le, ← Real.rpow_mul hlog.le, mul_one_div_cancel hα0.ne',
        Real.rpow_one, Real.rpow_one, div_eq_inv_mul]; ring
    have hnn_term : ∀ n : ℕ, 0 ≤ ((2 * S) ^ (1 / α))⁻¹ *
        ((((n + 2 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ (1 : ℝ))⁻¹) := fun n ↦ by
      have : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega))
      positivity
    refine summable_of_sum_le (c := (∑' k : ℤ, (P {x : ℝ | ⌊x⌋ = k}) ^ (1 / α)).toReal)
      hnn_term fun s ↦ ?_
    rw [← ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦ hnn_term n)]
    refine ENNReal.toReal_mono hS_fl_lt.ne ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hnn_term n]
    exact ((Finset.sum_le_sum fun n _ ↦ hterm_ge n).trans_eq
      (Finset.sum_image (f := fun k : ℤ ↦ (P {x : ℝ | ⌊x⌋ = k}) ^ (1 / α))
        fun a _ b _ hab ↦ by omega).symm).trans (sum_le_tsum _)
  exact ⟨P, hP_prob, hP_symm, hP_mom, hMI_top⟩

/-- Zero-mean symmetric critical-order specialization (`2 ≤ α`): for $\alpha \ge 2$ and
$\mathrm{snr} > 0$, there exists a symmetric zero-mean Borel probability measure $P$ on
$\mathbb{R}$ with $\mathbb{E}[|\mathsf{X}|^{\alpha - 1}] < \infty$ and
$I_\alpha(\mathsf{X}; \mathrm{snr}) = \infty$. -/
theorem exists_zero_mean_moment_sub_one_lt_top_awgnAlphaMI_eq_top {α snr : ℝ} (hα : 2 ≤ α)
    (hsnr : 0 < snr) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ Integrable id P ∧ (∫ x, x ∂P = 0) ∧
      Integrable (fun x : ℝ ↦ |x| ^ (α - 1)) P ∧ awgnAlphaMI α P snr = ∞ := by
  obtain ⟨P, hprob, hsymm, hmom, htop⟩ :=
    exists_symmetric_moment_sub_one_lt_top_awgnAlphaMI_eq_top (by linarith : 1 < α) hsnr
  let _ : IsProbabilityMeasure P := hprob
  have hint1 : Integrable id P :=
    (hmom.add (integrable_const (1 : ℝ))).mono' aemeasurable_id.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, id_eq]; dsimp only [Pi.add_apply]
        rcases le_total |x| 1 with hx1 | hx1
        · linarith [Real.rpow_nonneg (abs_nonneg x) (α - 1)]
        · have := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : 1 ≤ α - 1)
          rw [Real.rpow_one] at this; linarith)
  have hmean0 : ∫ x, x ∂P = 0 := by
    have hneg : ∫ x, x ∂(P.map Neg.neg) = -(∫ x, x ∂P) :=
      (integral_map (μ := P) (φ := Neg.neg) measurable_neg.aemeasurable
        (f := fun y : ℝ ↦ y) measurable_id.aestronglyMeasurable).trans (integral_neg fun x : ℝ ↦ x)
    rw [hsymm] at hneg; linarith
  exact ⟨P, hprob, hint1, hmean0, hmom, htop⟩

/-- **Remark 3** (`ArXiv_Revision_v2.tex:497-505`): moment-constrained supremum divergence for
$\alpha > 1$, $0 < k \le \alpha - 1$, $P_0 > 0$, and $\mathrm{snr} > 0$,
$\sup_{\mathbb{E}[|\mathsf{X}|^k] \le P_0} I_\alpha(\mathsf{X}; \mathrm{snr}) = \infty$. -/
theorem iSup_awgnAlphaMI_moment_le_eq_top {α k P₀ snr : ℝ} (hα : 1 < α) (hk0 : 0 < k)
    (hk : k ≤ α - 1) (hP₀ : 0 < P₀) (hsnr : 0 < snr) :
    (⨆ (P : ProbabilityMeasure ℝ)
        (_ : ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(P : Measure ℝ) ≤ ENNReal.ofReal P₀),
        awgnAlphaMI α (P : Measure ℝ) snr) = ∞ := by
  obtain ⟨Q, hQprob, _, hQmom, hQtop⟩ :=
    exists_symmetric_moment_sub_one_lt_top_awgnAlphaMI_eq_top hα hsnr
  let _ : IsProbabilityMeasure Q := hQprob
  have hQk_int : Integrable (fun x : ℝ ↦ |x| ^ k) Q :=
    (hQmom.add (integrable_const (1 : ℝ))).mono'
      (Continuous.measurable (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) k)]; dsimp only [Pi.add_apply]
        rcases le_total |x| 1 with hx1 | hx1
        · have h1 := Real.rpow_le_one (abs_nonneg x) hx1 hk0.le
          linarith [Real.rpow_nonneg (abs_nonneg x) (α - 1)]
        · linarith [Real.rpow_le_rpow_of_exponent_le hx1 hk])
  let M : ℝ := ∫ x, |x| ^ k ∂Q; have hM_nn : 0 ≤ M := integral_nonneg fun x ↦ by positivity
  let δ : ℝ := min (2⁻¹ : ℝ) (P₀ / (M + 1))
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hP₀ (by linarith))
  have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let μ : Measure ℝ := ENNReal.ofReal (1 - δ) • Measure.dirac 0 + ENNReal.ofReal δ • Q
  let P_bad : ProbabilityMeasure ℝ := ⟨μ, ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hδ_lt1.le) hδ_pos.le, sub_add_cancel,
      ENNReal.ofReal_one]⟩⟩
  have hμ_mom : ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(P_bad : Measure ℝ) ≤ ENNReal.ofReal P₀ := by
    change ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂μ ≤ ENNReal.ofReal P₀
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (by fun_prop), abs_zero, Real.zero_rpow hk0.ne', ENNReal.ofReal_zero,
      smul_zero, zero_add, smul_eq_mul, ← ofReal_integral_eq_lintegral_ofReal hQk_int
        (ae_of_all _ fun x ↦ by positivity), ← ENNReal.ofReal_mul hδ_pos.le]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul (min_le_right _ _) (by linarith) hM_nn
      (div_nonneg hP₀.le (by linarith))).trans_eq (div_mul_cancel₀ P₀ (by linarith)))
  have hμ_top : awgnAlphaMI α (P_bad : Measure ℝ) snr = ∞ := by
    by_contra hne
    have hS_μ_lt := (renyiEntropyRV_floor_lt_top_iff_tsum_lt_top (P_bad : Measure ℝ) hα).mp
      ((awgnAlphaMI_lt_top_iff_renyiEntropyRV_floor_lt_top (P_bad : Measure ℝ) hα hsnr).mp
        (lt_top_iff_ne_top.mpr hne))
    have hc : 0 < (ENNReal.ofReal δ) ^ (1 / α) :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hδ_pos) ENNReal.ofReal_ne_top
    have hle : (ENNReal.ofReal δ) ^ (1 / α) * (∑' z : ℤ, (Q {x : ℝ | ⌊x⌋ = z}) ^ (1 / α)) ≤
        ∑' z : ℤ, ((P_bad : Measure ℝ) {x : ℝ | ⌊x⌋ = z}) ^ (1 / α) := by
      rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun z ↦ ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr (zero_lt_one.trans hα).le)]
      exact ENNReal.rpow_le_rpow (le_add_self : ENNReal.ofReal δ * Q _ ≤ μ _) (by positivity)
    have hS_Q_lt : (∑' z : ℤ, (Q {x : ℝ | ⌊x⌋ = z}) ^ (1 / α)) < ∞ := by
      by_contra hQStop; rw [not_lt, top_le_iff] at hQStop
      rw [hQStop, ENNReal.mul_top hc.ne'] at hle; exact hS_μ_lt.not_ge hle
    exact ((awgnAlphaMI_lt_top_iff_renyiEntropyRV_floor_lt_top Q hα hsnr).mpr
      ((renyiEntropyRV_floor_lt_top_iff_tsum_lt_top Q hα).mpr hS_Q_lt)).ne hQtop
  exact top_unique (hμ_top ▸ le_iSup₂ (f := fun (P : ProbabilityMeasure ℝ)
    (_ : ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(P : Measure ℝ) ≤ ENNReal.ofReal P₀) ↦
    awgnAlphaMI α (P : Measure ℝ) snr) P_bad hμ_mom)

/-- **Remark 3** (`ArXiv_Revision_v2.tex:497-505`) extended to include the boundary $k = 0$: for
$\alpha > 1$, $0 \le k \le \alpha - 1$, $P_0 > 0$ (with $1 \le P_0$ when $k = 0$ so that the
constraint $\mathbb{E}[|\mathsf{X}|^0] = 1 \le P_0$ is feasible), and $\mathrm{snr} > 0$,
$\sup_{\mathbb{E}[|\mathsf{X}|^k] \le P_0} I_\alpha(\mathsf{X}; \mathrm{snr}) = \infty$. -/
theorem iSup_awgnAlphaMI_moment_le_eq_top_of_zero_le {α k P₀ snr : ℝ} (hα : 1 < α)
    (hk0 : 0 ≤ k) (hk : k ≤ α - 1) (hP₀ : 0 < P₀) (hk0_P₀ : k = 0 → 1 ≤ P₀) (hsnr : 0 < snr) :
    (⨆ (P : ProbabilityMeasure ℝ)
        (_ : ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(P : Measure ℝ) ≤ ENNReal.ofReal P₀),
        awgnAlphaMI α (P : Measure ℝ) snr) = ∞ := by
  rcases hk0.eq_or_lt with rfl | hk_pos
  · obtain ⟨Q, hQprob, _, _, hQtop⟩ :=
      exists_symmetric_moment_sub_one_lt_top_awgnAlphaMI_eq_top hα hsnr
    let P_bad : ProbabilityMeasure ℝ := ⟨Q, hQprob⟩
    have hP_mom : ∫⁻ x, ENNReal.ofReal (|x| ^ (0 : ℝ)) ∂(P_bad : Measure ℝ) ≤
      ENNReal.ofReal P₀ := by
      simp only [Real.rpow_zero, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (hk0_P₀ rfl)
    exact top_unique (hQtop ▸ le_iSup₂ (f := fun (P : ProbabilityMeasure ℝ)
      (_ : ∫⁻ x, ENNReal.ofReal (|x| ^ (0 : ℝ)) ∂(P : Measure ℝ) ≤ ENNReal.ofReal P₀) ↦
      awgnAlphaMI α (P : Measure ℝ) snr) P_bad hP_mom)
  · exact iSup_awgnAlphaMI_moment_le_eq_top hα hk_pos hk hP₀ hsnr

end

end Papers.arxiv_2604_10922
