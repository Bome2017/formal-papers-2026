module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Milanian, Alex Dytso, Martina
   Cardone, "$\alpha$-Mutual Information for the Gaussian Noise Channel", arXiv:2604.10922 (v3),
   https://arxiv.org/abs/2604.10922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10922.LowSNRTiltedVariance

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2604_10922.GaussianChannelExamples
import TauCeti.MeasureTheory.Integral.Scheffe
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Low-SNR Behavior of $\alpha$-MMSE and $\alpha$-Mutual Information (`arXiv:2604.10922v3`)

Supercritical ($\alpha > 1$) tilted input moment convergence and combined variance convergence
$\mathrm{Var}(\mathsf{X}_\alpha) \to \mathrm{Var}(\mathsf{X})$ (Appendix K), low-SNR continuity
of the tilted MMSE at $\mathrm{snr} = 0^+$ across all $\alpha > 0$ (Proposition 4), low-SNR
asymptotics $I_\alpha(\mathsf{X}; \mathrm{snr}) / \mathrm{snr} \to \frac{\alpha}{2}
\mathrm{Var}(\mathsf{X})$ for all $\alpha > 0$ (Proposition 5), and closed-form verification on
$\mathcal{N}(0, 1)$ for Milanian, Dytso, and Cardone (`arXiv:2604.10922v3`), proved under standard
Lean axioms.

## Main declarations

- `memLp_two_tiltedInputMeasure_of_one_lt`,
  `tendsto_tiltedInputMeasure_moment_nhdsGT_zero_of_one_lt`,
  `tendsto_variance_tiltedInputMeasure_nhdsGT_zero`: Appendix K moment and variance convergence.
- `tendsto_mmseAlpha_nhdsGT_zero_of_lt_one`, `tendsto_mmseAlpha_one_nhdsGT_zero`,
  `tendsto_mmseAlpha_nhdsGT_zero_of_one_lt`, `tendsto_mmseAlpha_nhdsGT_zero`: Proposition 4.
- `tendsto_awgnAlphaMI_div_snr_nhdsGT_zero_of_ne_one`,
  `tendsto_awgnAlphaMI_div_snr_nhdsGT_zero_one`, `tendsto_awgnAlphaMI_div_snr_nhdsGT_zero`:
  Proposition 5 across all $\alpha > 0$.
- `mmseAlpha_gaussianReal_std`, `lowSNR_gaussianReal_std_check`: closed-form $\mathcal{N}(0, 1)$
  MMSE and low-SNR sanity check.

## Source correspondence

- Prop 4:
  `ArXiv_Revision_v2.tex:900-960`.
- App K:
  `ArXiv_Revision_v2.tex:955-961, 2472-2733`.
- Prop 5: `ArXiv_Revision_v2.tex:966-983`.
-/

public section

namespace Papers.arxiv_2604_10922

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

private lemma integral_inv_mul_rescaled {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ) :
    ∫ u, c⁻¹ * g (u / c) = ∫ y, g y := by
  simp_rw [div_eq_inv_mul]; rw [integral_const_mul, Measure.integral_comp_mul_left g, inv_inv,
    abs_of_pos hc, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

private lemma mul_div_sqrt_eq {t u : ℝ} (ht : 0 < t) : t * (u / Real.sqrt t) = Real.sqrt t * u := by
  conv_lhs => arg 1; rw [← Real.mul_self_sqrt ht.le]
  rw [mul_assoc, mul_div_cancel₀ _ (Real.sqrt_pos.mpr ht).ne']

private lemma integrable_pow_of_memLp_two (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) {k : ℕ} (hk : k ≤ 2) : Integrable (fun x : ℝ ↦ x ^ k) P := by
  interval_cases k <;> [simp; exact (hP.integrable one_le_two).congr
    (ae_of_all _ fun _ ↦ (pow_one _).symm); exact hP.integrable_sq]

private lemma measurable_tiltedJointRatio (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (ht : 0 < α * snr) :
    Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal
      (gaussianPDFReal p.1 (Real.toNNReal (α * snr)⁻¹) p.2 *
        (tiltedOutputPDF α P snr p.2 / awgnOutputPDF P (α * snr) p.2)) := by
  have hm1 : Measurable fun p : ℝ × ℝ ↦ gaussianPDFReal p.1 (Real.toNNReal (α * snr)⁻¹) p.2 := by
    simp_rw [gaussianPDFReal_toNNReal_of_pos (inv_pos.mpr ht)]; fun_prop
  have hm_f := (continuous_awgnOutputPDF_of_pos P ht).measurable
  have hm_t : Measurable (tiltedOutputPDF α P snr) := by
    rw [funext (tiltedOutputPDF_def α P snr)]; exact (hm_f.pow_const _).div_const _
  exact ENNReal.measurable_ofReal.comp
    (hm1.mul ((hm_t.comp measurable_snd).div (hm_f.comp measurable_snd)))

/-! ### Appendix K Case 2 ($\alpha > 1$) and Variance Convergence -/

private lemma integrable_rpow_of_le_const (P : Measure ℝ) [IsProbabilityMeasure P] {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hmq : Integrable (fun x : ℝ ↦ |x| ^ q) P) :
    Integrable (fun x : ℝ ↦ |x| ^ p) P := by
  refine (hmq.add (integrable_const (1 : ℝ))).mono'
    (Continuous.measurable (by fun_prop)).aestronglyMeasurable (ae_of_all P fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p)]; dsimp only [Pi.add_apply]
  rcases le_total |x| 1 with hx1 | hx1
  · linarith [Real.rpow_le_one (abs_nonneg x) hx1 hp0, Real.rpow_nonneg (abs_nonneg x) q]
  · linarith [Real.rpow_le_rpow_of_exponent_le hx1 hpq]

private lemma memLp_two_of_integrable_four_alpha (P : Measure ℝ) [IsProbabilityMeasure P] {α : ℝ}
    (hα : 1 < α) (hm4 : Integrable (fun x : ℝ ↦ |x| ^ (4 * α)) P) : MemLp id 2 P :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr <|
    (integrable_rpow_of_le_const P (p := 2) (by norm_num) (by linarith) hm4).congr
      (ae_of_all P fun x ↦ by dsimp only [id_eq]; rw [Real.rpow_two, sq_abs])

private lemma holder_cancel_const_eq {α snr : ℝ} (hα : 1 < α) (hsnr : 0 < snr) :
    Real.sqrt (α * snr / (2 * Real.pi)) ^ (1 / (2 * α)) *
        Real.exp (-(((2 * α - 1) / (2 * α)) * awgnDelta (2 * α) (2⁻¹ * snr))) /
      Real.exp (-(((α - 1) / α) * awgnDelta α snr)) = Real.sqrt 2 := by
  have hα0 := zero_lt_one.trans hα; have h2pi : 0 < 2 * Real.pi := by positivity
  rw [awgnDelta_def, awgnDelta_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    Real.rpow_def_of_pos (by positivity), Real.log_div (mul_pos hα0 hsnr).ne' h2pi.ne',
    Real.log_mul hα0.ne' hsnr.ne', Real.log_mul (by norm_num) hα0.ne',
    Real.log_mul (by norm_num : (2⁻¹ : ℝ) ≠ 0) hsnr.ne', Real.log_inv,
    ← Real.exp_add, ← Real.exp_sub, Real.sqrt_eq_rpow, Real.rpow_def_of_pos two_pos]
  congr 1; field_simp [hα0.ne', (by linarith : 2 * α - 1 ≠ 0), (by linarith : 1 - α ≠ 0),
    (by linarith : 1 - 2 * α ≠ 0)]; ring

private lemma holder_y_bound_of_one_lt (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα : 1 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (y : ℝ) :
    ∫⁻ x, ENNReal.ofReal (gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y *
        (tiltedOutputPDF α P snr y / awgnOutputPDF P (α * snr) y)) * φ x ∂P ≤
      (∫⁻ x, φ x ^ (2 * α) ∂P) ^ (1 / (2 * α)) *
        ENNReal.ofReal ((Real.sqrt (α * snr / (2 * Real.pi))) ^ (1 / (2 * α)) *
          ((tiltedOutputPartition α P snr)⁻¹ * awgnOutputPDF P (α * snr) y ^ (1 / (2 * α)))) := by
  have hα0 := zero_lt_one.trans hα; have ht := mul_pos hα0 hsnr; have hinv := inv_pos.mpr ht
  have hf_pos := awgnOutputPDF_pos_of_pos P ht y
  let p : ℝ := 2 * α; let q : ℝ := (2 * α) / (2 * α - 1)
  have hq0 : 0 ≤ q := div_nonneg (by positivity) (by linarith)
  have hq1 : 1 < q := by dsimp [q]; rw [one_lt_div (by linarith)]; linarith
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨by dsimp [p]; linarith, by
    dsimp [p, q]; field_simp [(by linarith : 2 * α ≠ 0), (by linarith : 2 * α - 1 ≠ 0)]; ring⟩
  have hm_v : Measurable fun x : ℝ ↦
      ENNReal.ofReal (gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y) := by
    simp_rw [gaussianPDFReal_toNNReal_of_pos hinv _ y]
    exact ENNReal.measurable_ofReal.comp (by fun_prop)
  have hfac : (fun x : ℝ ↦ ENNReal.ofReal (gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y *
        (tiltedOutputPDF α P snr y / awgnOutputPDF P (α * snr) y)) * φ x) =
      fun x ↦ ENNReal.ofReal (tiltedOutputPDF α P snr y / awgnOutputPDF P (α * snr) y) *
        (φ x * ENNReal.ofReal (gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y)) :=
    funext fun x ↦ by
      rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), mul_comm (ENNReal.ofReal _), mul_assoc,
        mul_comm (φ x)]
  simp_rw [hfac]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hφ.aemeasurable hm_v.aemeasurable
  let M_ker : ℝ := Real.sqrt (α * snr / (2 * Real.pi))
  have hM : 0 < M_ker := by dsimp [M_ker]; positivity
  have hV1 : ∫⁻ x, ENNReal.ofReal (gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y) ^ q ∂P ≤
      ENNReal.ofReal (M_ker ^ (q - 1)) * ENNReal.ofReal (awgnOutputPDF P (α * snr) y) := by
    refine (lintegral_mono (g := fun x ↦ ENNReal.ofReal (M_ker ^ (q - 1)) *
        ENNReal.ofReal (gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y)) fun x ↦ ?_).trans_eq ?_
    · have hg_pos := gaussianPDFReal_pos x (Real.toNNReal (α * snr)⁻¹) y
        (Real.toNNReal_pos.mpr hinv).ne'
      have hker_le : gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y ≤ M_ker := by
        rw [gaussianPDFReal_toNNReal_of_pos hinv x y,
          show (Real.sqrt (2 * Real.pi * (α * snr)⁻¹))⁻¹ = M_ker by
            dsimp [M_ker]; rw [Real.sqrt_div ht.le, Real.sqrt_mul Real.two_pi_pos.le,
              Real.sqrt_inv, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]]
        exact mul_le_of_le_one_right hM.le (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      dsimp only
      rw [ENNReal.ofReal_rpow_of_nonneg hg_pos.le hq0, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y ^ q =
          gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y ^ (q - 1) *
            gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y by
        rw [← Real.rpow_add_one hg_pos.ne', sub_add_cancel]]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hg_pos.le hker_le (sub_nonneg.mpr hq1.le)) hg_pos.le
    · rw [lintegral_const_mul _ hm_v,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal_left P hinv y)
          (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg _ _ _),
        ← gaussianSmoothedPDF_def, ← awgnOutputPDF_def]
  have hV_le : (∫⁻ x, ENNReal.ofReal
        (gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y) ^ q ∂P) ^ (1 / q) ≤
      ENNReal.ofReal (M_ker ^ (1 / (2 * α)) * awgnOutputPDF P (α * snr) y ^ (1 / q)) := by
    refine (ENNReal.rpow_le_rpow hV1 (one_div_nonneg.mpr hq0)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hf_pos.le (by positivity), ← Real.rpow_mul hM.le,
      show (q - 1) * (1 / q) = 1 / (2 * α) by
        dsimp [q]; field_simp [hα0.ne', (by linarith : 2 * α - 1 ≠ 0)]; ring,
      ← ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hhold.trans (mul_le_mul_of_nonneg_left hV_le zero_le))
    zero_le).trans_eq ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul (div_nonneg (hfin.tiltedOutputPDF_pos ht y).le hf_pos.le)]
  congr 2
  have hpow : awgnOutputPDF P (α * snr) y ^ (1 / α) * (awgnOutputPDF P (α * snr) y)⁻¹ *
        awgnOutputPDF P (α * snr) y ^ (1 / q) = awgnOutputPDF P (α * snr) y ^ (1 / (2 * α)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hf_pos, ← Real.rpow_add hf_pos]
    congr 1; dsimp [q]; field_simp [hα0.ne', (by linarith : 2 * α - 1 ≠ 0)]; ring
  rw [tiltedOutputPDF_def, div_eq_mul_inv, div_eq_mul_inv, ← hpow]; ring

private lemma setLIntegral_rpow_tiltedInputMeasure_le_of_one_lt (P : Measure ℝ)
    [IsProbabilityMeasure P] {α snr : ℝ} (hα : 1 < α) (hsnr : 0 < snr)
    (hm4 : Integrable (fun x : ℝ ↦ |x| ^ (4 * α)) P) {S : Set ℝ} (hS : MeasurableSet S)
    {k : ℕ} (_hk : k ≤ 2) :
    ∫⁻ x in S, ENNReal.ofReal (|x| ^ k) ∂tiltedInputMeasure α P snr ≤
      ENNReal.ofReal (Real.sqrt 2 *
          Real.exp (((2 * α - 1) / (2 * α)) * (awgnAlphaMI (2 * α) P (2⁻¹ * snr)).toReal -
            ((α - 1) / α) * (awgnAlphaMI α P snr).toReal)) *
        (∫⁻ x in S, ENNReal.ofReal (|x| ^ (2 * (k : ℝ) * α)) ∂P) ^ (1 / (2 * α)) := by
  have hα0 := zero_lt_one.trans hα; have ht := mul_pos hα0 hsnr
  have hfin_α := hasTiltedOutputPDF_of_integrable_rpow P (k := 4 * α) hα (by linarith) hsnr hm4
  have hfin_β := hasTiltedOutputPDF_of_integrable_rpow P (α := 2 * α) (k := 4 * α)
    (by linarith) (by linarith) (by positivity : 0 < 2⁻¹ * snr) hm4
  let φ : ℝ → ℝ≥0∞ := S.indicator fun x ↦ ENNReal.ofReal (|x| ^ k)
  have hφ : Measurable φ :=
    (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const k)).indicator hS
  rw [← lintegral_indicator hS, tiltedInputMeasure_def, lintegral_map hφ measurable_fst,
    tiltedJointMeasure_eq_withDensity P ht]
  change (∫⁻ a : ℝ × ℝ, (φ ∘ Prod.fst) a ∂_) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul₀ (measurable_tiltedJointRatio P ht).aemeasurable
      (hφ.comp measurable_fst).aemeasurable,
    lintegral_prod_symm _ ((measurable_tiltedJointRatio P ht).mul
      (hφ.comp measurable_fst)).aemeasurable]
  let U : ℝ≥0∞ := (∫⁻ x in S, ENNReal.ofReal (|x| ^ (2 * (k : ℝ) * α)) ∂P) ^ (1 / (2 * α))
  have hU_eq : (∫⁻ x, φ x ^ (2 * α) ∂P) ^ (1 / (2 * α)) = U := by
    dsimp [U]; congr 1; rw [← lintegral_indicator hS]; refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ S
    · simp only [φ, Set.indicator_of_mem hx]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← Real.rpow_natCast |x| k, ← Real.rpow_mul (abs_nonneg x)]; congr 2; ring
    · simp only [φ, Set.indicator_of_notMem hx]; exact ENNReal.zero_rpow_of_pos (by positivity)
  refine (lintegral_mono fun y ↦ (holder_y_bound_of_one_lt P hα hsnr hfin_α hφ y).trans_eq
    (by rw [hU_eq])).trans_eq ?_
  let M_ker : ℝ := Real.sqrt (α * snr / (2 * Real.pi))
  have hm_y : Measurable fun y : ℝ ↦
      ENNReal.ofReal (awgnOutputPDF P (α * snr) y ^ (1 / (2 * α))) :=
    ENNReal.measurable_ofReal.comp ((continuous_awgnOutputPDF_of_pos P ht).measurable.pow_const _)
  have heq_y : (fun y : ℝ ↦ ENNReal.ofReal (M_ker ^ (1 / (2 * α)) *
        ((tiltedOutputPartition α P snr)⁻¹ * awgnOutputPDF P (α * snr) y ^ (1 / (2 * α))))) =
      fun y ↦ ENNReal.ofReal (M_ker ^ (1 / (2 * α)) * (tiltedOutputPartition α P snr)⁻¹) *
        ENNReal.ofReal (awgnOutputPDF P (α * snr) y ^ (1 / (2 * α))) := funext fun y ↦ by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (inv_nonneg.mpr hfin_α.2.le))]
  rw [lintegral_const_mul U (heq_y ▸ hm_y.const_mul _), mul_comm U, heq_y,
    lintegral_const_mul _ hm_y, show ∫⁻ y, ENNReal.ofReal (awgnOutputPDF P (α * snr) y ^
      (1 / (2 * α))) ∂volume = ENNReal.ofReal (tiltedOutputPartition (2 * α) P (2⁻¹ * snr)) by
      have heq_s : (fun y : ℝ ↦ ENNReal.ofReal (awgnOutputPDF P (α * snr) y ^ (1 / (2 * α)))) =
          fun y ↦ ENNReal.ofReal (awgnOutputPDF P (2 * α * (2⁻¹ * snr)) y ^ (1 / (2 * α))) :=
        funext fun y ↦ by rw [show 2 * α * (2⁻¹ * snr) = α * snr by ring]
      rw [heq_s, ← ofReal_integral_eq_lintegral_ofReal hfin_β.1 (ae_of_all _ fun y ↦
        Real.rpow_nonneg (awgnOutputPDF_pos_of_pos P (by positivity) y).le _),
        ← tiltedOutputPartition_def],
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (inv_nonneg.mpr hfin_α.2.le))]
  congr 2
  rw [tiltedOutputPartition_eq_exp_mul P hα0 hα.ne' hsnr hfin_α,
    tiltedOutputPartition_eq_exp_mul P (by linarith) (by linarith) (by positivity) hfin_β]
  have hcancel := holder_cancel_const_eq hα hsnr; dsimp [M_ker] at hcancel ⊢
  rw [← hcancel, mul_inv, Real.exp_sub, div_eq_mul_inv, div_eq_mul_inv]; ring

theorem memLp_two_tiltedInputMeasure_of_one_lt (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα : 1 < α) (hsnr : 0 < snr)
    (hm4 : Integrable (fun x : ℝ ↦ |x| ^ (4 * α)) P) :
    MemLp id 2 (tiltedInputMeasure α P snr) := by
  let _ := isProbabilityMeasure_tiltedInputMeasure P (zero_lt_one.trans hα) hsnr
    (hasTiltedOutputPDF_of_integrable_rpow P (k := 4 * α) hα (by linarith) hsnr hm4)
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
  refine ⟨Continuous.measurable (by fun_prop) |>.aestronglyMeasurable, ?_⟩
  have hle := setLIntegral_rpow_tiltedInputMeasure_le_of_one_lt P hα hsnr hm4 MeasurableSet.univ
    (k := 2) (by omega)
  rw [Measure.restrict_univ, Measure.restrict_univ] at hle
  have h4α : ∫⁻ x, ENNReal.ofReal (|x| ^ (2 * (2 : ℝ) * α)) ∂P < ∞ := by
    have h4 : Integrable (fun x : ℝ ↦ |x| ^ (2 * (2 : ℝ) * α)) P := by
      simpa [show (2 * (2 : ℝ) * α) = 4 * α by ring] using hm4
    rw [← ofReal_integral_eq_lintegral_ofReal h4 (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  rw [hasFiniteIntegral_def, show (fun x : ℝ ↦ (‖id x ^ 2‖ₑ : ℝ≥0∞)) =
      fun x : ℝ ↦ ENNReal.ofReal (|x| ^ (2 : ℕ)) from
    funext fun x ↦ by rw [id_eq, Real.eNorm_eq_ofReal (sq_nonneg x), sq_abs]]
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) h4α.ne))

private lemma tendsto_norm_sub_rescaledTiltedPDF_one_lt (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα : 1 < α) (hm4 : Integrable (fun x : ℝ ↦ |x| ^ (4 * α)) P) :
    Tendsto (fun snr ↦ ∫ u, ‖rescaledTiltedPDF α P snr u - gaussianPDFReal 0 (Real.toNNReal α) u‖)
      (𝓝[>] 0) (𝓝 0) := by
  have hα0 := zero_lt_one.trans hα
  have hfin : ∀ {snr}, 0 < snr → HasTiltedOutputPDF α P snr := fun hs ↦
    hasTiltedOutputPDF_of_integrable_rpow P (k := 4 * α) hα (by linarith) hs hm4
  let gα := gaussianPDFReal 0 (Real.toNNReal α)
  let r : ℝ → ℝ → ℝ := fun snr u ↦ if 0 < snr then rescaledTiltedPDF α P snr u else gα u
  have hr_pos : ∀ snr, 0 < snr → r snr = rescaledTiltedPDF α P snr := fun _ h ↦
    funext fun _ ↦ ite_eq_left_iff.mpr fun hn ↦ absurd h hn
  have hr_nonpos : ∀ snr, ¬0 < snr → r snr = gα := fun _ h ↦
    funext fun _ ↦ ite_eq_right_iff.mpr fun hp ↦ absurd hp h
  have hgα : Integrable gα volume := integrable_gaussianPDFReal 0 (Real.toNNReal α)
  have hr_int : Tendsto (fun snr ↦ ∫ u, r snr u) (𝓝[>] 0) (𝓝 (∫ u, gα u)) := by
    rw [integral_gaussianPDFReal_eq_one 0 (Real.toNNReal_pos.mpr hα0).ne']
    exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun snr h ↦ by
      change 1 = ∫ u, r snr u; rw [hr_pos snr h]
      exact (integral_rescaledTiltedPDF_eq_one P hα0 h (hfin h)).symm)
  have hsc := MeasureTheory.tendsto_integral_norm_sub_of_tendsto_integral (f := r) (g := gα)
    (fun snr ↦ if h : 0 < snr then (hr_pos snr h) ▸ integrable_rescaledTiltedPDF P hα0 h (hfin h)
      else (hr_nonpos snr h) ▸ hgα) hgα
    (fun snr ↦ if h : 0 < snr then hr_pos snr h ▸ ae_of_all _ fun u ↦
      (rescaledTiltedPDF_pos P hα0 h (hfin h) u).le else
      hr_nonpos snr h ▸ ae_of_all _ fun u ↦ gaussianPDFReal_nonneg _ _ u)
    (ae_of_all _ fun u ↦ (tendsto_rescaledTiltedPDF_nhdsGT_zero P hα0
      (Or.inr ⟨1, one_pos, hfin one_pos⟩) u).congr'
      (eventually_mem_nhdsWithin.mono fun snr h ↦ hr_pos snr h ▸ rfl)) hr_int
  exact hsc.congr' (eventually_mem_nhdsWithin.mono fun snr h ↦ by
    change ∫ u, ‖r snr u - gα u‖ = _; rw [hr_pos snr h])

private lemma abs_integral_le_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hm : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) : |∫ x, f x ∂μ| ≤ B :=
  abs_integral_le_integral_abs.trans ((integral_mono
    (Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact hb x)).abs (integrable_const _) hb).trans_eq
    (by rw [integral_const, probReal_univ, one_smul]))

private lemma setIntegral_trunc_tiltedInputMeasure (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr)
    (M : ℝ) (k : ℕ) :
    ∫ x in {x : ℝ | |x| ≤ M}, x ^ k ∂tiltedInputMeasure α P snr =
      ∫ u, (∫ x, (if |x| ≤ M then x ^ k else 0)
          ∂tiltedPosterior P (α * snr) (Real.sqrt (α * snr) * u)) *
        rescaledTiltedPDF α P snr u := by
  have ht := mul_pos hα hsnr; have hsq := Real.sqrt_pos.mpr ht
  let A : Set ℝ := {x : ℝ | |x| ≤ M}; let f : ℝ → ℝ := fun x ↦ if |x| ≤ M then x ^ k else 0
  have hA : MeasurableSet A := measurableSet_le measurable_norm measurable_const
  have hf : Measurable f := Measurable.ite hA (measurable_id.pow_const k) measurable_const
  let _ := hfin.isProbabilityMeasure_tiltedOutputMeasure ht
  let _ := isProbabilityMeasure_tiltedInputMeasure P hα hsnr hfin
  have hint_c : Integrable (fun p : ℝ × ℝ ↦ f p.2)
      ((tiltedOutputMeasure α P snr) ⊗ₘ (awgnPosteriorKernel P (α * snr))) :=
    Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable ((max M 0) ^ k)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]; dsimp [f]; split_ifs with h
        · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h.trans (le_max_left M 0)) k
        · rw [abs_zero]; positivity)
  have hm_ty : Measurable fun y ↦ ENNReal.ofReal (tiltedOutputPDF α P snr y) := by
    simp_rw [tiltedOutputPDF_def]
    exact ENNReal.measurable_ofReal.comp
      (((continuous_awgnOutputPDF_of_pos P ht).measurable.pow_const _).div_const _)
  have h_y : ∫ x in A, x ^ k ∂tiltedInputMeasure α P snr =
      ∫ y, (∫ x, f x ∂tiltedPosterior P (α * snr) (α * snr * y)) * tiltedOutputPDF α P snr y := by
    rw [← integral_indicator hA,
      show (∫ x, A.indicator (fun x ↦ x ^ k) x ∂tiltedInputMeasure α P snr) =
          ∫ x, f x ∂tiltedInputMeasure α P snr from
        integral_congr_ae (ae_of_all _ fun x ↦ by simp [f, A, Set.indicator_apply]),
      tiltedInputMeasure_def, tiltedJointMeasure_def,
      Measure.map_map measurable_fst measurable_swap,
      show Prod.fst ∘ Prod.swap = (Prod.snd : ℝ × ℝ → ℝ) from rfl,
      integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
      Measure.integral_compProd hint_c, tiltedOutputMeasure_def,
      integral_withDensity_eq_integral_toReal_smul hm_ty
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [awgnPosteriorKernel_of_pos P ht, smul_eq_mul, mul_comm,
        ENNReal.toReal_ofReal (hfin.tiltedOutputPDF_pos ht y).le])
  rw [h_y, ← integral_inv_mul_rescaled hsq
    (fun y ↦ (∫ x, f x ∂tiltedPosterior P (α * snr) (α * snr * y)) * tiltedOutputPDF α P snr y)]
  congr 1; ext u; rw [mul_div_sqrt_eq ht, rescaledTiltedPDF_def]; ring

private lemma tendsto_truncatedMoment_tiltedInputMeasure_of_one_lt (P : Measure ℝ)
    [IsProbabilityMeasure P] {α : ℝ} (hα : 1 < α)
    (hm4 : Integrable (fun x : ℝ ↦ |x| ^ (4 * α)) P) (M : ℝ) (hM : 0 ≤ M) (k : ℕ) :
    Tendsto (fun snr ↦ ∫ x in {x : ℝ | |x| ≤ M}, x ^ k ∂tiltedInputMeasure α P snr) (𝓝[>] 0)
      (𝓝 (∫ x in {x : ℝ | |x| ≤ M}, x ^ k ∂P)) := by
  have hα0 := zero_lt_one.trans hα; let A : Set ℝ := {x : ℝ | |x| ≤ M}
  have hA : MeasurableSet A := measurableSet_le measurable_norm measurable_const
  let f : ℝ → ℝ := fun x ↦ if |x| ≤ M then x ^ k else 0
  have hf_meas : Measurable f := Measurable.ite hA (measurable_id.pow_const k) measurable_const
  have hf_bd : ∀ x : ℝ, |f x| ≤ M ^ k := fun x ↦ by
    dsimp [f]; split_ifs with h
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg x) h k
    · rw [abs_zero]; positivity
  let gα := gaussianPDFReal 0 (Real.toNNReal α)
  have hgα_pos : ∀ u, 0 < gα u := fun u ↦
    gaussianPDFReal_pos 0 (Real.toNNReal α) u (Real.toNNReal_pos.mpr hα0).ne'
  have hgα_int : Integrable gα volume := integrable_gaussianPDFReal 0 (Real.toNNReal α)
  have hgα_1 : ∫ u, gα u = 1 := integral_gaussianPDFReal_eq_one 0 (Real.toNNReal_pos.mpr hα0).ne'
  let H : ℝ → ℝ → ℝ := fun snr u ↦ ∫ x, f x ∂tiltedPosterior P (α * snr) (Real.sqrt (α * snr) * u)
  let L : ℝ := ∫ x, f x ∂P
  have hmH : ∀ snr, 0 < snr → Measurable (H snr) := fun snr hsnr ↦ by
    have hmZ : Measurable fun u ↦ tiltedPartitionZ P (α * snr) (Real.sqrt (α * snr) * u) := by
      simp_rw [tiltedPartitionZ_def]
      exact (Continuous.stronglyMeasurable (by fun_prop)).integral_prod_left.measurable
    dsimp [H]; simp_rw [fun u ↦ integral_tiltedPosterior_eq_div_Z P (mul_pos hα0 hsnr) _ f]
    exact (((hf_meas.comp measurable_fst).mul
      (Continuous.measurable (by fun_prop))).stronglyMeasurable.integral_prod_left.measurable).div
        hmZ
  have hH_bd : ∀ snr u, 0 < snr → |H snr u| ≤ M ^ k := fun snr u hsnr ↦ by
    let _ := isProbabilityMeasure_tiltedPosterior P (mul_pos hα0 hsnr) (Real.sqrt (α * snr) * u)
    exact abs_integral_le_bound hf_meas hf_bd
  have hL_bd : |L| ≤ M ^ k := abs_integral_le_bound (μ := P) hf_meas hf_bd
  have h_diff_bd : ∀ snr u, 0 < snr → |H snr u - L| * gα u ≤ (2 * M ^ k) * gα u := fun snr u h ↦
    mul_le_mul_of_nonneg_right (by linarith [abs_sub (H snr u) L, hH_bd snr u h]) (hgα_pos u).le
  have h_diff_int : ∀ snr, 0 < snr → Integrable (fun u ↦ |H snr u - L| * gα u) volume :=
    fun snr hsnr ↦ (hgα_int.const_mul (2 * M ^ k)).mono'
      (((continuous_abs.measurable.comp ((hmH snr hsnr).sub_const L)).mul
        (Continuous.measurable (by dsimp [gα]; simp only [gaussianPDFReal_def]; fun_prop)))
        |>.aestronglyMeasurable)
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hgα_pos u).le)]
        exact h_diff_bd snr u hsnr)
  have h_dct : Tendsto (fun snr ↦ ∫ u, |H snr u - L| * gα u) (𝓝[>] 0) (𝓝 0) := by
    have ht0 := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := 𝓝[>] (0 : ℝ))
      (F := fun snr u ↦ |H snr u - L| * gα u) (f := fun _ ↦ 0) (fun u ↦ (2 * M ^ k) * gα u)
      (eventually_mem_nhdsWithin.mono fun snr h ↦ (h_diff_int snr h).aestronglyMeasurable)
      (eventually_mem_nhdsWithin.mono fun snr (h : 0 < snr) ↦ ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hgα_pos u).le)]
        exact h_diff_bd snr u h)
      (hgα_int.const_mul _) (ae_of_all _ fun u ↦ by
        simpa [H, L, f] using (((tendsto_truncatedMoment_rescaled_nhdsGT_zero P hα0 M k u).sub
          (tendsto_const_nhds (x := L))).abs).mul (tendsto_const_nhds (x := gα u)))
    simpa [integral_zero] using ht0
  have heq_A : ∫ x in A, x ^ k ∂P = L :=
    (integral_indicator hA).symm.trans (integral_congr_ae (ae_of_all P fun x ↦ by
      simp [f, A, Set.indicator_apply]))
  rw [heq_A, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using
    ((tendsto_norm_sub_rescaledTiltedPDF_one_lt P hα hm4).const_mul (M ^ k)).add h_dct)
  filter_upwards [self_mem_nhdsWithin] with snr hsnr
  have hfin := hasTiltedOutputPDF_of_integrable_rpow P (k := 4 * α) hα (by linarith) hsnr hm4
  have h_res := integrable_rescaledTiltedPDF P hα0 hsnr hfin
  have h_Hres : Integrable (fun u ↦ H snr u * rescaledTiltedPDF α P snr u) volume :=
    (h_res.const_mul (M ^ k)).mono' (((hmH snr hsnr).mul
      (continuous_rescaledTiltedPDF P hα0 hsnr).measurable).aestronglyMeasurable)
      (ae_of_all _ fun u ↦ by
        rw [norm_mul, Real.norm_of_nonneg (rescaledTiltedPDF_pos P hα0 hsnr hfin u).le,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hH_bd snr u hsnr)
          (rescaledTiltedPDF_pos P hα0 hsnr hfin u).le)
  rw [setIntegral_trunc_tiltedInputMeasure P hα0 hsnr hfin M k, Real.norm_eq_abs]
  have h1 : Integrable (fun u ↦ M ^ k * ‖rescaledTiltedPDF α P snr u - gα u‖) volume :=
    (h_res.sub hgα_int).norm.const_mul (M ^ k)
  calc |(∫ u, H snr u * rescaledTiltedPDF α P snr u) - L|
      = |∫ u, (H snr u * rescaledTiltedPDF α P snr u - L * gα u)| := congrArg abs (by
          rw [integral_sub h_Hres (hgα_int.const_mul L), integral_const_mul, hgα_1, mul_one])
    _ ≤ ∫ u, |H snr u * rescaledTiltedPDF α P snr u - L * gα u| := abs_integral_le_integral_abs
    _ ≤ ∫ u, (M ^ k * ‖rescaledTiltedPDF α P snr u - gα u‖ + |H snr u - L| * gα u) := by
        refine integral_mono (h_Hres.sub (hgα_int.const_mul L)).abs
          (h1.add (h_diff_int snr hsnr)) fun u ↦ ?_
        have htri : |H snr u * rescaledTiltedPDF α P snr u - L * gα u| ≤
            |H snr u| * |rescaledTiltedPDF α P snr u - gα u| + |H snr u - L| * gα u :=
          (congrArg abs (by ring : H snr u * rescaledTiltedPDF α P snr u - L * gα u =
            H snr u * (rescaledTiltedPDF α P snr u - gα u) + (H snr u - L) * gα u)).trans_le
            ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos (hgα_pos u)]))
        rw [Real.norm_eq_abs]
        exact htri.trans (add_le_add (mul_le_mul_of_nonneg_right (hH_bd snr u hsnr) (abs_nonneg _))
          le_rfl)
    _ = (M ^ k * ∫ u, ‖rescaledTiltedPDF α P snr u - gα u‖) + ∫ u, |H snr u - L| * gα u := by
        rw [integral_add h1 (h_diff_int snr hsnr), integral_const_mul]

private lemma tendsto_tailIntegral_abs_gt_atTop (P : Measure ℝ) {f : ℝ → ℝ} (hf : Integrable f P)
    (hf_nn : ∀ x, 0 ≤ f x) :
    Tendsto (fun n : ℕ ↦ ∫ x in {x : ℝ | (n : ℝ) < |x|}, f x ∂P) atTop (𝓝 0) := by
  have hlim := tendsto_integral_filter_of_dominated_convergence f
    (Eventually.of_forall fun _ : ℕ ↦
      hf.aestronglyMeasurable.indicator (measurableSet_lt measurable_const measurable_norm))
    (Eventually.of_forall fun _ ↦ ae_of_all P fun x ↦ by
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hf_nn _) x)]
      exact Set.indicator_le_self' (fun _ _ ↦ hf_nn _) x)
    hf (ae_of_all P fun x ↦ tendsto_const_nhds.congr'
      ((eventually_ge_atTop (⌈|x|⌉₊ + 1)).mono fun n hn ↦ by
        dsimp only; rw [Set.indicator_of_notMem (by
          simp only [Set.mem_ofPred_eq, not_lt]
          exact (Nat.le_ceil |x|).trans (Nat.cast_le.mpr (Nat.le_of_succ_le hn)))]))
  rw [integral_zero] at hlim
  exact hlim.congr fun n ↦ integral_indicator (measurableSet_lt measurable_const measurable_norm)

/-- **Appendix K, Case 2** (`1 < α`): for $k \in \{0, 1, 2\}$ and
$\mathbb{E}[|\mathsf{X}|^{4\alpha}] < \infty$, $\mathbb{E}[\mathsf{X}_\alpha^k] \to
\mathbb{E}[\mathsf{X}^k]$ as $\mathrm{snr} \to 0^+$. -/
theorem tendsto_tiltedInputMeasure_moment_nhdsGT_zero_of_one_lt (P : Measure ℝ)
    [IsProbabilityMeasure P] {α : ℝ} (hα : 1 < α)
    (hm4 : Integrable (fun x : ℝ ↦ |x| ^ (4 * α)) P) (k : ℕ) (hk : k ≤ 2) :
    Tendsto (fun snr ↦ ∫ x, x ^ k ∂tiltedInputMeasure α P snr) (𝓝[>] 0)
      (𝓝 (∫ x, x ^ k ∂P)) := by
  have hα0 := zero_lt_one.trans hα
  have hint_P_k := integrable_pow_of_memLp_two P (memLp_two_of_integrable_four_alpha P hα hm4) hk
  have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have hint_2kα : Integrable (fun x : ℝ ↦ |x| ^ (2 * (k : ℝ) * α)) P :=
    integrable_rpow_of_le_const P (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hα0.le)
      hm4
  let B : ℝ :=
    Real.sqrt 2 * Real.exp (((2 * α - 1) / (2 * α)) * (awgnAlphaMI (2 * α) P 2⁻¹).toReal)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have htail_Xα0 : Tendsto (fun n : ℕ ↦ B * (∫ x in {x : ℝ | (n : ℝ) < |x|},
      |x| ^ (2 * (k : ℝ) * α) ∂P) ^ (1 / (2 * α))) atTop (𝓝 0) := by
    have hpow := (Real.continuous_rpow_const (q := 1 / (2 * α)) (by positivity)).tendsto 0 |>.comp
      (tendsto_tailIntegral_abs_gt_atTop P hint_2kα (fun _ ↦ by positivity))
    rw [Function.comp_def, Real.zero_rpow (by positivity)] at hpow; simpa using hpow.const_mul B
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_tailIntegral_abs_gt_atTop P hint_P_k.abs (fun _ ↦ abs_nonneg _)).eventually
      (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 3)))
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.mp
    (htail_Xα0.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 3)))
  let N : ℕ := max n₁ n₂
  let A : Set ℝ := {x : ℝ | |x| ≤ (N : ℝ)}; let Ac : Set ℝ := {x : ℝ | (N : ℝ) < |x|}
  have hA : MeasurableSet A := measurableSet_le measurable_norm measurable_const
  have hAc : MeasurableSet Ac := measurableSet_lt measurable_const measurable_norm
  have hAc_eq : Aᶜ = Ac := by ext x; simp [A, Ac]
  have hP_tail : ∫ x in Ac, |x ^ k| ∂P < ε / 3 := by
    have h1 := hn₁ N (le_max_left n₁ n₂)
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (setIntegral_nonneg hAc fun _ _ ↦ abs_nonneg _)] at h1
  have hXα_tail : ∀ snr ∈ Set.Ioc (0 : ℝ) 1,
      |∫ x in Ac, x ^ k ∂tiltedInputMeasure α P snr| < ε / 3 := fun snr ⟨hsnr0, hsnr1⟩ ↦ by
    let _ := isProbabilityMeasure_tiltedInputMeasure P hα0 hsnr0
      (hasTiltedOutputPDF_of_integrable_rpow P (k := 4 * α) hα (by linarith) hsnr0 hm4)
    have hint_α := integrable_pow_of_memLp_two (tiltedInputMeasure α P snr)
      (memLp_two_tiltedInputMeasure_of_one_lt P hα hsnr0 hm4) hk
    have h1 := setLIntegral_rpow_tiltedInputMeasure_le_of_one_lt P hα hsnr0 hm4 hAc hk
    have hfin_2α := awgnAlphaMI_lt_top_of_integrable_rpow P (α := 2 * α) (by linarith)
      (by linarith) (by norm_num : (0 : ℝ) < 2⁻¹) hm4
    have h_mi := ENNReal.toReal_mono hfin_2α.ne (awgnAlphaMI_mono_snr P (α := 2 * α)
      (snr₁ := 2⁻¹ * snr) (snr₂ := 2⁻¹) (by positivity) (by nlinarith))
    have h_exp_le : Real.sqrt 2 *
          Real.exp (((2 * α - 1) / (2 * α)) * (awgnAlphaMI (2 * α) P (2⁻¹ * snr)).toReal -
            ((α - 1) / α) * (awgnAlphaMI α P snr).toReal) ≤ B :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <| by
        have h_sub_nn : 0 ≤ ((α - 1) / α) * (awgnAlphaMI α P snr).toReal :=
          mul_nonneg (div_nonneg (sub_nonneg.mpr hα.le) hα0.le) ENNReal.toReal_nonneg
        have h2α_nn : 0 ≤ (2 * α - 1) / (2 * α) := div_nonneg (by linarith) (by linarith)
        nlinarith) (Real.sqrt_nonneg 2)
    rw [show ∫⁻ x in Ac, ENNReal.ofReal (|x| ^ k) ∂tiltedInputMeasure α P snr =
        ENNReal.ofReal (∫ x in Ac, |x ^ k| ∂tiltedInputMeasure α P snr) by
        simp_rw [← abs_pow]; exact (ofReal_integral_eq_lintegral_ofReal hint_α.abs.integrableOn
          (ae_of_all _ fun _ ↦ abs_nonneg _)).symm,
      show ∫⁻ x in Ac, ENNReal.ofReal (|x| ^ (2 * (k : ℝ) * α)) ∂P =
        ENNReal.ofReal (∫ x in Ac, |x| ^ (2 * (k : ℝ) * α) ∂P) from
        (ofReal_integral_eq_lintegral_ofReal hint_2kα.integrableOn
          (ae_of_all _ fun _ ↦ by positivity)).symm,
      ENNReal.ofReal_rpow_of_nonneg (setIntegral_nonneg hAc fun _ _ ↦ by positivity)
        (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h1
    have h2 := hn₂ N (le_max_right n₁ n₂)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hB_pos.le
      (Real.rpow_nonneg (setIntegral_nonneg hAc fun _ _ ↦ by positivity) _))] at h2
    exact ((abs_integral_le_integral_abs).trans (((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      h1).trans (mul_le_mul_of_nonneg_right h_exp_le
        (Real.rpow_nonneg (setIntegral_nonneg hAc fun _ _ ↦ by positivity) _)))).trans_lt h2
  have htrunc := tendsto_truncatedMoment_tiltedInputMeasure_of_one_lt P hα hm4 N
    (Nat.cast_nonneg N) k
  rw [Metric.tendsto_nhds] at htrunc
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, htrunc (ε / 3) (by positivity)] with snr hsnr htr
  let _ := isProbabilityMeasure_tiltedInputMeasure P hα0 hsnr.1
    (hasTiltedOutputPDF_of_integrable_rpow P (k := 4 * α) hα (by linarith) hsnr.1 hm4)
  have hsplit_α : ∫ x, x ^ k ∂tiltedInputMeasure α P snr =
      (∫ x in A, x ^ k ∂tiltedInputMeasure α P snr) +
        ∫ x in Ac, x ^ k ∂tiltedInputMeasure α P snr :=
    hAc_eq ▸ (integral_add_compl hA (integrable_pow_of_memLp_two (tiltedInputMeasure α P snr)
      (memLp_two_tiltedInputMeasure_of_one_lt P hα hsnr.1 hm4) hk)).symm
  have hsplit_P : ∫ x, x ^ k ∂P = (∫ x in A, x ^ k ∂P) + ∫ x in Ac, x ^ k ∂P :=
    hAc_eq ▸ (integral_add_compl hA hint_P_k).symm
  rw [Real.dist_eq, hsplit_α, hsplit_P]; rw [Real.dist_eq] at htr
  calc |(∫ x in A, x ^ k ∂tiltedInputMeasure α P snr) +
          (∫ x in Ac, x ^ k ∂tiltedInputMeasure α P snr) -
          ((∫ x in A, x ^ k ∂P) + ∫ x in Ac, x ^ k ∂P)|
      = |(∫ x in A, x ^ k ∂tiltedInputMeasure α P snr - ∫ x in A, x ^ k ∂P) +
          (∫ x in Ac, x ^ k ∂tiltedInputMeasure α P snr - ∫ x in Ac, x ^ k ∂P)| := by ring_nf
    _ ≤ |∫ x in A, x ^ k ∂tiltedInputMeasure α P snr - ∫ x in A, x ^ k ∂P| +
          (|∫ x in Ac, x ^ k ∂tiltedInputMeasure α P snr| + |∫ x in Ac, x ^ k ∂P|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add htr (add_lt_add (hXα_tail snr hsnr)
        ((abs_integral_le_integral_abs).trans_lt hP_tail))
    _ = ε := by ring

private lemma variance_tendsto_of_moment_tendsto (P : Measure ℝ) [IsProbabilityMeasure P] {α : ℝ}
    (hP : MemLp id 2 P)
    (hL2 : ∀ᶠ snr in 𝓝[>] 0, IsProbabilityMeasure (tiltedInputMeasure α P snr) ∧
      MemLp id 2 (tiltedInputMeasure α P snr))
    (hm1 : Tendsto (fun snr ↦ ∫ x, x ^ 1 ∂tiltedInputMeasure α P snr) (𝓝[>] 0) (𝓝 (∫ x, x ^ 1 ∂P)))
    (hm2 : Tendsto (fun snr ↦ ∫ x, x ^ 2 ∂tiltedInputMeasure α P snr) (𝓝[>] 0)
      (𝓝 (∫ x, x ^ 2 ∂P))) :
    Tendsto (fun snr ↦ Var[id; tiltedInputMeasure α P snr]) (𝓝[>] 0) (𝓝 Var[id; P]) := by
  have heq : (fun snr ↦ Var[id; tiltedInputMeasure α P snr]) =ᶠ[𝓝[>] 0] fun snr ↦
      (∫ x, x ^ 2 ∂tiltedInputMeasure α P snr) - (∫ x, x ^ 1 ∂tiltedInputMeasure α P snr) ^ 2 :=
    hL2.mono fun _ ⟨_, hmem⟩ ↦ by simpa using variance_eq_sub hmem
  rw [tendsto_congr' heq, variance_eq_sub hP]
  simpa using hm2.sub (hm1.pow 2)

/-- **Appendix K** (`\label{eq:VarXalphaToVarX}`, `ArXiv_Revision_v2.tex:955-961, 2472-2733`): for
every $\alpha > 0$ under the moment hypotheses of Proposition 4,
$\lim_{\mathrm{snr} \to 0^+} \mathrm{Var}(\mathsf{X}_\alpha) = \mathrm{Var}(\mathsf{X})$. -/
theorem tendsto_variance_tiltedInputMeasure_nhdsGT_zero (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα : 0 < α)
    (hmom : if α ≤ 1 then MemLp id 2 P else Integrable (fun x : ℝ ↦ |x| ^ (4 * α)) P) :
    Tendsto (fun snr ↦ Var[id; tiltedInputMeasure α P snr]) (𝓝[>] 0) (𝓝 Var[id; P]) := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · have hP : MemLp id 2 P := by simpa [hlt.le] using hmom
    exact variance_tendsto_of_moment_tendsto P hP (eventually_mem_nhdsWithin.mono fun snr hsnr ↦
      ⟨isProbabilityMeasure_tiltedInputMeasure P hα hsnr
        (hasTiltedOutputPDF_of_lt_one P hα hlt hsnr),
       memLp_two_tiltedInputMeasure_of_lt_one P hα hlt hsnr hP⟩)
      (tendsto_tiltedInputMeasure_moment_nhdsGT_zero_of_lt_one P hα hlt hP 1 (by omega))
      (tendsto_tiltedInputMeasure_moment_nhdsGT_zero_of_lt_one P hα hlt hP 2 (by omega))
  · exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ hsnr ↦ by
      dsimp only; rw [tiltedInputMeasure_one P hsnr])
  · have hm4 : Integrable (fun x : ℝ ↦ |x| ^ (4 * α)) P := by simpa [not_le.mpr hgt] using hmom
    exact variance_tendsto_of_moment_tendsto P (memLp_two_of_integrable_four_alpha P hgt hm4)
      (eventually_mem_nhdsWithin.mono fun snr hsnr ↦
        ⟨isProbabilityMeasure_tiltedInputMeasure P hα hsnr
          (hasTiltedOutputPDF_of_integrable_rpow P (k := 4 * α) hgt (by linarith) hsnr hm4),
         memLp_two_tiltedInputMeasure_of_one_lt P hgt hsnr hm4⟩)
      (tendsto_tiltedInputMeasure_moment_nhdsGT_zero_of_one_lt P hgt hm4 1 (by omega))
      (tendsto_tiltedInputMeasure_moment_nhdsGT_zero_of_one_lt P hgt hm4 2 (by omega))

/-! ### Proposition 4: Continuity of $\mathrm{mmse}_\alpha$ at $\mathrm{snr} = 0^+$ -/

private lemma tendsto_mmseAlpha_of_sandwich (P : Measure ℝ) [IsProbabilityMeasure P] {α : ℝ}
    (hα : 0 < α) (hP : MemLp id 2 P) (hfin : α ≤ 1 ∨ ∃ δ > 0, HasTiltedOutputPDF α P δ)
    (hub : ∀ᶠ snr in 𝓝[>] 0, mmseAlpha α P snr ≤ Var[id; tiltedInputMeasure α P snr])
    (hvar : Tendsto (fun snr ↦ Var[id; tiltedInputMeasure α P snr]) (𝓝[>] 0) (𝓝 Var[id; P])) :
    Tendsto (mmseAlpha α P) (𝓝[>] 0) (𝓝 Var[id; P]) := by
  have hli := ofReal_variance_le_liminf_mmseAlpha P hα hP hfin
  have hls : Filter.limsup (fun snr ↦ ENNReal.ofReal (mmseAlpha α P snr)) (𝓝[>] 0) ≤
      ENNReal.ofReal Var[id; P] :=
    (limsup_le_limsup (hub.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h)).trans_eq
      (ENNReal.tendsto_ofReal hvar).limsup_eq
  have htend_enn := tendsto_of_liminf_eq_limsup
    (le_antisymm ((liminf_le_limsup (f := 𝓝[>] 0)).trans hls) hli)
    (le_antisymm hls (hli.trans (liminf_le_limsup (f := 𝓝[>] 0))))
  simpa [Function.comp_def, ENNReal.toReal_ofReal (mmseAlpha_nonneg α P _),
    ENNReal.toReal_ofReal (variance_nonneg id P)] using
      (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp htend_enn

/-- **Proposition 4, Case $\alpha \in (0, 1)$** (`\label{prop:continutity_mmse_zero_snr}`,
`ArXiv_Revision_v2.tex:900-913`): for $0 < \alpha < 1$ and $\mathbb{E}[\mathsf{X}^2] < \infty$,
$\lim_{\mathrm{snr} \to 0^+} \mathrm{mmse}_\alpha(\mathsf{X}; \mathrm{snr}) =
\mathrm{Var}(\mathsf{X})$. -/
theorem tendsto_mmseAlpha_nhdsGT_zero_of_lt_one (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hP : MemLp id 2 P) :
    Tendsto (mmseAlpha α P) (𝓝[>] 0) (𝓝 Var[id; P]) :=
  tendsto_mmseAlpha_of_sandwich P hα0 hP (Or.inl hα1.le)
    (eventually_mem_nhdsWithin.mono fun _ hsnr ↦ mmseAlpha_le_variance_tiltedInputMeasure P hα0
      hsnr (hasTiltedOutputPDF_of_lt_one P hα0 hα1 hsnr)
      (memLp_two_tiltedInputMeasure_of_lt_one P hα0 hα1 hsnr hP))
    (tendsto_variance_tiltedInputMeasure_nhdsGT_zero P hα0 (by simpa [hα1.le] using hP))

/-- **Proposition 4, Case $\alpha = 1$** (`\label{prop:continutity_mmse_zero_snr}`,
`ArXiv_Revision_v2.tex:900-913`): for $\alpha = 1$ and $\mathbb{E}[\mathsf{X}^2] < \infty$,
$\lim_{\mathrm{snr} \to 0^+} \mathrm{mmse}_1(\mathsf{X}; \mathrm{snr}) =
\mathrm{Var}(\mathsf{X})$. -/
theorem tendsto_mmseAlpha_one_nhdsGT_zero (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) :
    Tendsto (mmseAlpha 1 P) (𝓝[>] 0) (𝓝 Var[id; P]) :=
  tendsto_mmseAlpha_of_sandwich P one_pos hP (Or.inl le_rfl)
    (eventually_mem_nhdsWithin.mono fun _ hsnr ↦ by
      rw [tiltedInputMeasure_one P hsnr]; exact mmseAlpha_one_le_variance P hsnr hP)
    (tendsto_variance_tiltedInputMeasure_nhdsGT_zero P one_pos (by simpa using hP))

/-- **Proposition 4, Case $\alpha > 1$** (`\label{prop:continutity_mmse_zero_snr}`,
`ArXiv_Revision_v2.tex:900-913`): for $\alpha > 1$ and
$\mathbb{E}[|\mathsf{X}|^{4\alpha}] < \infty$,
$\lim_{\mathrm{snr} \to 0^+} \mathrm{mmse}_\alpha(\mathsf{X}; \mathrm{snr}) =
\mathrm{Var}(\mathsf{X})$. -/
theorem tendsto_mmseAlpha_nhdsGT_zero_of_one_lt (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα : 1 < α) (hm4 : Integrable (fun x : ℝ ↦ |x| ^ (4 * α)) P) :
    Tendsto (mmseAlpha α P) (𝓝[>] 0) (𝓝 Var[id; P]) :=
  tendsto_mmseAlpha_of_sandwich P (zero_lt_one.trans hα)
    (memLp_two_of_integrable_four_alpha P hα hm4)
    (Or.inr ⟨1, one_pos, hasTiltedOutputPDF_of_integrable_rpow P (k := 4 * α)
      hα (by linarith) one_pos hm4⟩)
    (eventually_mem_nhdsWithin.mono fun _ hsnr ↦ mmseAlpha_le_variance_tiltedInputMeasure P
      (zero_lt_one.trans hα) hsnr
      (hasTiltedOutputPDF_of_integrable_rpow P (k := 4 * α) hα (by linarith) hsnr hm4)
      (memLp_two_tiltedInputMeasure_of_one_lt P hα hsnr hm4))
    (tendsto_variance_tiltedInputMeasure_nhdsGT_zero P (zero_lt_one.trans hα)
      (by simpa [not_le.mpr hα] using hm4))

/-- **Proposition 4** (`\label{prop:continutity_mmse_zero_snr}`, `ArXiv_Revision_v2.tex:900-913`):
for every $\alpha > 0$ under the moment condition `\label{eq:MomentConstrContinuityMMSE}`
($\mathbb{E}[\mathsf{X}^2] < \infty$ for $\alpha \le 1$, $\mathbb{E}[|\mathsf{X}|^{4\alpha}] <
\infty$ for $\alpha > 1$),
$\lim_{\mathrm{snr} \to 0^+} \mathrm{mmse}_\alpha(\mathsf{X}; \mathrm{snr}) =
\mathrm{Var}(\mathsf{X})$. -/
theorem tendsto_mmseAlpha_nhdsGT_zero (P : Measure ℝ) [IsProbabilityMeasure P] {α : ℝ}
    (hα : 0 < α)
    (hmom : if α ≤ 1 then MemLp id 2 P else Integrable (fun x : ℝ ↦ |x| ^ (4 * α)) P) :
    Tendsto (mmseAlpha α P) (𝓝[>] 0) (𝓝 Var[id; P]) := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · exact tendsto_mmseAlpha_nhdsGT_zero_of_lt_one P hα hlt (by simpa [hlt.le] using hmom)
  · exact tendsto_mmseAlpha_one_nhdsGT_zero P (by simpa using hmom)
  · exact tendsto_mmseAlpha_nhdsGT_zero_of_one_lt P hgt (by simpa [not_le.mpr hgt] using hmom)

/-! ### Proposition 5: Low-SNR Behavior of $\alpha$-Mutual Information -/

/-- **Proposition 5, Non-Shannon orders** (`\label{prop:LowSNRAlphaMI}`,
`ArXiv_Revision_v2.tex:966-983`): for $\alpha \in (0, 1) \cup (1, \infty)$ under the hypotheses of
Proposition 4,
$\lim_{\mathrm{snr} \to 0^+} \frac{1}{\mathrm{snr}} I_\alpha(\mathsf{X}; \mathrm{snr}) =
\frac{\alpha}{2}\mathrm{Var}(\mathsf{X})$. -/
theorem tendsto_awgnAlphaMI_div_snr_nhdsGT_zero_of_ne_one (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hmom : if α ≤ 1 then MemLp id 2 P else Integrable (fun x : ℝ ↦ |x| ^ (4 * α)) P) :
    Tendsto (fun snr ↦ (awgnAlphaMI α P snr).toReal / snr) (𝓝[>] 0)
      (𝓝 ((α / 2) * Var[id; P])) := by
  have hfin_all : ∀ snr > 0, HasTiltedOutputPDF α P snr := fun snr hsnr ↦ by
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · exact hasTiltedOutputPDF_of_lt_one P hα hlt hsnr
    · exact hasTiltedOutputPDF_of_integrable_rpow P (k := 4 * α) hgt (by linarith) hsnr
        (by simpa [not_le.mpr hgt] using hmom)
  have hmmse := tendsto_mmseAlpha_nhdsGT_zero P hα hmom
  rw [Metric.tendsto_nhds] at hmmse ⊢; intro ε hε
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp (hmmse (ε / (α / 2) / 2) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hδ] with snr ⟨hsnr0, hsnrδ⟩
  rw [awgnAlphaMI_toReal_eq_integral_mmseAlpha P hα hα1 hsnr0 (hfin_all snr hsnr0), mul_div_assoc,
    Real.dist_eq, show (α / 2) * ((∫ γ in Set.Ioo 0 snr, mmseAlpha α P γ) / snr) -
      (α / 2) * Var[id; P] =
      (α / 2) * ((∫ γ in Set.Ioo 0 snr, mmseAlpha α P γ) / snr - Var[id; P]) by ring,
    abs_mul, abs_of_pos (by positivity : 0 < α / 2)]
  have hint_mmse := integrableOn_mmseAlpha_Ioo P hα hα1 hsnr0 (hfin_all snr hsnr0)
  have hvol_ne : volume (Set.Ioo (0 : ℝ) snr) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne
  have hint_c : IntegrableOn (fun _ : ℝ ↦ Var[id; P]) (Set.Ioo 0 snr) volume :=
    integrableOn_const (hs := hvol_ne)
  have hvol : volume.real (Set.Ioo (0 : ℝ) snr) = snr := by
    rw [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hsnr0.le]
  have h_bd : |(∫ γ in Set.Ioo 0 snr, (mmseAlpha α P γ - Var[id; P])) / snr| ≤
      ε / (α / 2) / 2 := by
    rw [abs_div, abs_of_pos hsnr0, div_le_iff₀ hsnr0]
    refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on (hint_mmse.sub hint_c).abs
      (integrableOn_const (hs := hvol_ne)) measurableSet_Ioo (g := fun _ ↦ ε / (α / 2) / 2)
      fun γ hγ ↦ ?_).trans_eq (by rw [setIntegral_const, hvol, smul_eq_mul, mul_comm]))
    have hd := hδ_ball ⟨Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hγ.1]; exact hγ.2.trans hsnrδ), hγ.1⟩
    change dist (mmseAlpha α P γ) Var[id; P] < ε / (α / 2) / 2 at hd
    rw [Real.dist_eq] at hd; exact hd.le
  rw [show (∫ γ in Set.Ioo 0 snr, mmseAlpha α P γ) / snr - Var[id; P] =
      (∫ γ in Set.Ioo 0 snr, (mmseAlpha α P γ - Var[id; P])) / snr by
    rw [integral_sub hint_mmse hint_c, setIntegral_const, hvol, smul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ hsnr0.ne']]
  calc (α / 2) * |(∫ γ in Set.Ioo 0 snr, (mmseAlpha α P γ - Var[id; P])) / snr|
      ≤ (α / 2) * (ε / (α / 2) / 2) := mul_le_mul_of_nonneg_left h_bd (by positivity)
    _ = ε / 2 := by field_simp [(by positivity : α / 2 ≠ 0)]
    _ < ε := half_lt_self hε

private theorem awgnAlphaMI_one_le_ofReal_half_log (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) {snr : ℝ} (hsnr : 0 < snr) :
    awgnAlphaMI 1 P snr ≤ ENNReal.ofReal (2⁻¹ * Real.log (1 + snr * Var[id; P])) := by
  let v := Var[id; P]; let m := ∫ x, x ∂P
  rcases eq_or_lt_of_le (variance_nonneg id P) with hv0 | hv_pos
  · have hle := awgnAlphaMI_one_le_lintegral_klDiv P (gaussianReal m (Real.toNNReal snr⁻¹)) snr
    have hae : (fun x : ℝ ↦ klDiv (awgnKernel snr x) (gaussianReal m (Real.toNNReal snr⁻¹))) =ᵐ[P]
        fun _ ↦ 0 := (ae_eq_integral_of_variance_eq_zero hP hv0.symm).mono fun x hx ↦ by
      have hxm : x = m := hx; dsimp only; rw [awgnKernel_of_pos hsnr, hxm]; exact klDiv_self _
    rw [lintegral_congr_ae hae, lintegral_zero] at hle
    rw [le_antisymm hle zero_le, ← hv0, mul_zero, add_zero, Real.log_one, mul_zero,
      ENNReal.ofReal_zero]
  · have hinv := inv_pos.mpr hsnr; have hsum := add_pos hv_pos hinv
    let v₁ := Real.toNNReal snr⁻¹; let v₀ := Real.toNNReal (v + snr⁻¹)
    have hv₁ := (Real.toNNReal_pos.mpr hinv).ne'; have hv₀ := (Real.toNNReal_pos.mpr hsum).ne'
    have hle := awgnAlphaMI_one_le_lintegral_klDiv P (gaussianReal m v₀) snr
    have hpt : ∀ x : ℝ, klDiv (awgnKernel snr x) (gaussianReal m v₀) = ENNReal.ofReal (2⁻¹ *
        (Real.log ((v + snr⁻¹) / snr⁻¹) + (snr⁻¹ + (x - m) ^ 2) / (v + snr⁻¹) - 1)) := fun x ↦ by
      rw [awgnKernel_of_pos hsnr, klDiv_gaussianReal x m hv₁ hv₀,
        Real.coe_toNNReal _ hinv.le, Real.coe_toNNReal _ hsum.le]
    have hnn_pt : ∀ x : ℝ, 0 ≤ 2⁻¹ * (Real.log ((v + snr⁻¹) / snr⁻¹) +
        (snr⁻¹ + (x - m) ^ 2) / (v + snr⁻¹) - 1) := fun x ↦ by
      have hnn := ENNReal.toReal_nonneg (a := klDiv (gaussianReal x v₁) (gaussianReal m v₀))
      rwa [toReal_klDiv_gaussianReal x m hv₁ hv₀, Real.coe_toNNReal _ hinv.le,
        Real.coe_toNNReal _ hsum.le] at hnn
    have hint_kl : Integrable (fun x : ℝ ↦
        2⁻¹ * (Real.log ((v + snr⁻¹) / snr⁻¹) + (snr⁻¹ + (x - m) ^ 2) / (v + snr⁻¹) - 1)) P :=
      (((integrable_const _).add (((integrable_const _).add
        (integrable_sub_sq_of_memLp_two hP m)).div_const _)).sub (integrable_const _)).const_mul _
    simp_rw [hpt] at hle
    rw [← ofReal_integral_eq_lintegral_ofReal hint_kl (ae_of_all _ hnn_pt)] at hle
    refine hle.trans_eq ?_; congr 1
    have hsq_eq : ∫ x, (x - m) ^ 2 ∂P = v := by
      rw [integral_sub_sq_eq_variance_add_sq hP m]; simp [m, v]
    have hlin : (fun x : ℝ ↦
        Real.log ((v + snr⁻¹) / snr⁻¹) + (snr⁻¹ + (x - m) ^ 2) / (v + snr⁻¹) - 1) =
        fun x ↦ (Real.log ((v + snr⁻¹) / snr⁻¹) + snr⁻¹ / (v + snr⁻¹) - 1) +
          (v + snr⁻¹)⁻¹ * (x - m) ^ 2 := by ext x; ring
    rw [integral_const_mul, hlin, integral_add (integrable_const _)
      ((integrable_sub_sq_of_memLp_two hP m).const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, hsq_eq,
      show (v + snr⁻¹) / snr⁻¹ = 1 + snr * v by field_simp [hsnr.ne']; ring]
    dsimp [v]; field_simp [hsum.ne', hsnr.ne']; ring

/-- **Proposition 5, Shannon order $\alpha = 1$** (`\label{prop:LowSNRAlphaMI}`,
`ArXiv_Revision_v2.tex:966-983`): for $\alpha = 1$ and $\mathbb{E}[\mathsf{X}^2] < \infty$,
$\lim_{\mathrm{snr} \to 0^+} \frac{1}{\mathrm{snr}} I_1(\mathsf{X}; \mathrm{snr}) =
\frac{1}{2}\mathrm{Var}(\mathsf{X})$. -/
theorem tendsto_awgnAlphaMI_div_snr_nhdsGT_zero_one (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) :
    Tendsto (fun snr ↦ (awgnAlphaMI 1 P snr).toReal / snr) (𝓝[>] 0)
      (𝓝 ((1 / 2) * Var[id; P])) := by
  let v := Var[id; P]
  have hfin1 : ∀ snr > 0, awgnAlphaMI 1 P snr < ∞ := fun snr hsnr ↦
    (awgnAlphaMI_one_le_ofReal_half_log P hP hsnr).trans_lt ENNReal.ofReal_lt_top
  have hderiv_ub : Tendsto (fun snr : ℝ ↦ (2⁻¹ * Real.log (1 + snr * v)) / snr) (𝓝[>] 0)
      (𝓝 ((1 / 2) * v)) := by
    have hd := (((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add 1 |>.log
      (by norm_num)).const_mul (2⁻¹ : ℝ)
    simpa [slope, smul_eq_mul, div_eq_inv_mul] using
      (by simpa using hd : HasDerivAt (fun s : ℝ ↦ 2⁻¹ * Real.log (1 + s * v)) ((1 / 2) * v) 0)
        |>.tendsto_slope_zero_right.congr' (eventually_mem_nhdsWithin.mono fun _ _ ↦ by simp)
  have hub_ev : ∀ᶠ snr in 𝓝[>] 0,
      (awgnAlphaMI 1 P snr).toReal / snr ≤ (2⁻¹ * Real.log (1 + snr * v)) / snr :=
    eventually_mem_nhdsWithin.mono fun snr hsnr ↦ by
      have h_nn : 0 ≤ 2⁻¹ * Real.log (1 + snr * v) := mul_nonneg (by positivity)
        (Real.log_nonneg (by linarith [mul_nonneg hsnr.le (variance_nonneg id P)]))
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (awgnAlphaMI_one_le_ofReal_half_log P hP hsnr)
      rw [ENNReal.toReal_ofReal h_nn] at hto; exact div_le_div_of_nonneg_right hto hsnr.le
  have hbd_le := (hderiv_ub.isBoundedUnder_le).mono_le hub_ev
  have hbd_ge : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≥ ·)
      fun snr ↦ (awgnAlphaMI 1 P snr).toReal / snr :=
    ⟨0, eventually_mem_nhdsWithin.mono fun _ hsnr ↦ div_nonneg ENNReal.toReal_nonneg hsnr.le⟩
  have hls : Filter.limsup (fun snr ↦ (awgnAlphaMI 1 P snr).toReal / snr) (𝓝[>] 0) ≤ (1 / 2) * v :=
    (limsup_le_limsup hub_ev hbd_ge.isCoboundedUnder_flip
      hderiv_ub.isBoundedUnder_le).trans_eq hderiv_ub.limsup_eq
  have hli_alpha' : ∀ α' ∈ Set.Ioo (0 : ℝ) 1,
      (α' / 2) * v ≤ Filter.liminf (fun snr ↦ (awgnAlphaMI 1 P snr).toReal / snr) (𝓝[>] 0) :=
    fun α' ⟨hα'0, hα'1⟩ ↦ by
      have hsub := tendsto_awgnAlphaMI_div_snr_nhdsGT_zero_of_ne_one P hα'0 hα'1.ne
        (by simpa [hα'1.le] using hP)
      have hle_ev : ∀ᶠ snr in 𝓝[>] 0,
          (awgnAlphaMI α' P snr).toReal / snr ≤ (awgnAlphaMI 1 P snr).toReal / snr :=
        eventually_mem_nhdsWithin.mono fun snr hsnr ↦ div_le_div_of_nonneg_right
          (ENNReal.toReal_mono (hfin1 snr hsnr).ne <| by
            rw [awgnAlphaMI_def, awgnAlphaMI_def, ENNReal.ofReal_one]
            exact sibsonMutualInfo_le_sibsonMutualInfo P _ (ENNReal.ofReal_le_one.mpr hα'1.le))
          hsnr.le
      exact hsub.liminf_eq ▸
        liminf_le_liminf hle_ev hsub.isBoundedUnder_ge hbd_le.isCoboundedUnder_ge
  have hli : (1 / 2) * v ≤ Filter.liminf (fun snr ↦ (awgnAlphaMI 1 P snr).toReal / snr) (𝓝[>] 0) :=
    le_of_tendsto ((((continuous_id.div_const 2).mul continuous_const).tendsto 1).mono_left
      nhdsWithin_le_nhds) (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun _ h ↦ hli_alpha' _ h)
  exact tendsto_of_liminf_eq_limsup
    (le_antisymm ((liminf_le_limsup hbd_le hbd_ge).trans hls) hli)
    (le_antisymm hls (hli.trans (liminf_le_limsup hbd_le hbd_ge)))

/-- **Proposition 5** (`\label{prop:LowSNRAlphaMI}`, `ArXiv_Revision_v2.tex:966-983`): for every
$\alpha > 0$ under the hypotheses of Proposition 4,
$\lim_{\mathrm{snr} \to 0^+} \frac{1}{\mathrm{snr}} I_\alpha(\mathsf{X}; \mathrm{snr}) =
\frac{\alpha}{2}\mathrm{Var}(\mathsf{X})$. -/
theorem tendsto_awgnAlphaMI_div_snr_nhdsGT_zero (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα : 0 < α)
    (hmom : if α ≤ 1 then MemLp id 2 P else Integrable (fun x : ℝ ↦ |x| ^ (4 * α)) P) :
    Tendsto (fun snr ↦ (awgnAlphaMI α P snr).toReal / snr) (𝓝[>] 0)
      (𝓝 ((α / 2) * Var[id; P])) := by
  by_cases hα1 : α = 1
  · subst hα1; exact tendsto_awgnAlphaMI_div_snr_nhdsGT_zero_one P (by simpa using hmom)
  · exact tendsto_awgnAlphaMI_div_snr_nhdsGT_zero_of_ne_one P hα hα1 hmom

/-! ### Concrete Sanity Check on $\mathsf{X} \sim \mathcal{N}(0, 1)$ -/

/-- Exact closed-form $\mathrm{mmse}_\alpha(\mathcal{N}(0, 1); \mathrm{snr}) =
(1 + \alpha\,\mathrm{snr})^{-1}$ for all $\alpha > 0$ and $\mathrm{snr} > 0$. -/
theorem mmseAlpha_gaussianReal_std {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr) :
    mmseAlpha α (gaussianReal 0 1) snr = (1 + α * snr)⁻¹ := by
  have ht := mul_pos hα hsnr; have hden : 0 < 1 + α * snr := by positivity
  have hfin : HasTiltedOutputPDF α (gaussianReal 0 1) snr := by
    simpa using hasTiltedOutputPDF_gaussianReal hα zero_le_one hsnr
  let _ := hfin.isProbabilityMeasure_tiltedOutputMeasure ht
  have hcond : ∀ y : ℝ, awgnCondVar (gaussianReal 0 1) (α * snr) y = (1 + α * snr)⁻¹ := fun y ↦ by
    have hden' : 0 < 1 + ((1 : ℝ≥0) : ℝ) * (α * snr) := by simpa using hden
    let m : ℝ := ((1 : ℝ≥0) : ℝ) * (α * snr * y) / (1 + ((1 : ℝ≥0) : ℝ) * (α * snr))
    rw [awgnCondVar_def, tiltedPosterior_gaussianReal (1 : ℝ≥0) hden' (α * snr * y),
      tiltedPosteriorMean_gaussianReal (1 : ℝ≥0) hden' (α * snr * y),
      integral_sub_sq_eq_variance_add_sq (memLp_id_gaussianReal 2) m, integral_id_gaussianReal,
      variance_id_gaussianReal, sub_self, sq, mul_zero, add_zero]
    simp [hden.le]
  rw [mmseAlpha_eq_integral_tiltedOutputMeasure (gaussianReal 0 1) hα hsnr hfin]
  simp_rw [hcond]; rw [integral_const, probReal_univ, one_smul]

/-- Concrete verification of Proposition 4, Appendix K, and Proposition 5 on standard normal input
$\mathsf{X} \sim \mathcal{N}(0, 1)$ for every $\alpha > 0$. -/
theorem lowSNR_gaussianReal_std_check {α : ℝ} (hα : 0 < α) :
    Var[id; (gaussianReal 0 1 : Measure ℝ)] = 1 ∧
      Tendsto (mmseAlpha α (gaussianReal 0 1)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun snr ↦ Var[id; tiltedInputMeasure α (gaussianReal 0 1) snr]) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun snr ↦ (awgnAlphaMI α (gaussianReal 0 1) snr).toReal / snr) (𝓝[>] 0)
        (𝓝 (α / 2)) := by
  have hvar1 : Var[id; (gaussianReal 0 1 : Measure ℝ)] = 1 := by simp
  have hm4 : Integrable (fun x : ℝ ↦ |x| ^ (4 * α)) (gaussianReal 0 1) := by
    let N := Nat.ceil (4 * α)
    have hpow : Integrable (fun x : ℝ ↦ |x| ^ N) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal N).integrable_norm_pow'.congr
        (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs])
    exact integrable_rpow_of_le_const (gaussianReal 0 1) (by positivity) (Nat.le_ceil _)
      (by simpa [Real.rpow_natCast] using hpow)
  have hmom : if α ≤ 1 then MemLp id 2 (gaussianReal 0 1) else
      Integrable (fun x : ℝ ↦ |x| ^ (4 * α)) (gaussianReal 0 1) := by
    split_ifs <;> [exact memLp_id_gaussianReal 2; exact hm4]
  refine ⟨hvar1, ?_, ?_, ?_⟩
  · simpa [hvar1] using tendsto_mmseAlpha_nhdsGT_zero (gaussianReal 0 1) hα hmom
  · simpa [hvar1] using tendsto_variance_tiltedInputMeasure_nhdsGT_zero (gaussianReal 0 1) hα hmom
  · simpa [hvar1] using tendsto_awgnAlphaMI_div_snr_nhdsGT_zero (gaussianReal 0 1) hα hmom

end

end Papers.arxiv_2604_10922

