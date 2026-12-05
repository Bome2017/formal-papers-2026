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

public import Papers.arxiv_2604_10922.Finiteness
public import Papers.arxiv_2604_10922.ZeroSNRContinuity

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Low-SNR Rescaled Tilted Laws and Variance Convergence (`arXiv:2604.10922v3`)

Rescaled Sibson tilted output density $\tilde{f}_{\mathsf{Y}_\alpha}(u)$ in the standardized
coordinate $u = \sqrt{\alpha\,\mathrm{snr}}\,y$, pointwise convergence of the rescaled density and
conditional variance as $\mathrm{snr} \to 0^+$, Fatou lower bound for Proposition 4, tilted
total-variance upper bound (including $\mathsf{X}_1 = \mathsf{X}$ at $\alpha = 1$), and Appendix K
moment convergence for $\alpha \in (0, 1)$ for Milanian, Dytso, and Cardone, *"$\alpha$-Mutual
Information for the Gaussian Noise Channel"* (`arXiv:2604.10922v3`), proved under standard Lean
axioms.

## Main declarations

- `rescaledTiltedPDF`, `continuous_rescaledTiltedPDF`, `rescaledTiltedPDF_pos`,
  `integrable_rescaledTiltedPDF`, `integral_rescaledTiltedPDF_eq_one`,
  `tendsto_rescaledTiltedPDF_nhdsGT_zero`, `tendsto_awgnCondVar_rescaled_nhdsGT_zero`: rescaled
  tilted output density in $u = \sqrt{\alpha\,\mathrm{snr}}\,y$ and pointwise limits.
- `ofReal_variance_le_liminf_mmseAlpha`, `variance_le_liminf_mmseAlpha`: Fatou lower bound for
  Proposition 4.
- `isProbabilityMeasure_tiltedJointMeasure`, `isProbabilityMeasure_tiltedInputMeasure`,
  `mmseAlpha_le_variance_tiltedInputMeasure`, `tiltedInputMeasure_one`,
  `mmseAlpha_one_le_variance`: tilted total-variance upper bound and $\alpha = 1$ identity.
- `memLp_two_tiltedInputMeasure_of_lt_one`,
  `tendsto_tiltedInputMeasure_moment_nhdsGT_zero_of_lt_one`: Appendix K moment convergence for
  $0 < \alpha < 1$.

## Source correspondence

- Prop 4 Fatou lower bound:
  `ArXiv_Revision_v2.tex:900-960`.
- App K:
  `ArXiv_Revision_v2.tex:955-961, 2472-2733`.
-/

public section

namespace Papers.arxiv_2604_10922

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

/-! ### Rescaled Tilted Output Density and Pointwise Posterior Convergence -/

/-- Rescaled Sibson tilted output density in the standardized coordinate
$u = \sqrt{\alpha\,\mathrm{snr}}\,y$:
$\tilde{f}_{\mathsf{Y}_\alpha}(u) =
(\alpha\,\mathrm{snr})^{-1/2} f_{\mathsf{Y}_\alpha}(u / \sqrt{\alpha\,\mathrm{snr}})$. -/
@[expose] def rescaledTiltedPDF (α : ℝ) (P : Measure ℝ) (snr u : ℝ) : ℝ :=
  (Real.sqrt (α * snr))⁻¹ * tiltedOutputPDF α P snr (u / Real.sqrt (α * snr))

theorem rescaledTiltedPDF_def (α : ℝ) (P : Measure ℝ) (snr u : ℝ) :
    rescaledTiltedPDF α P snr u =
      (Real.sqrt (α * snr))⁻¹ * tiltedOutputPDF α P snr (u / Real.sqrt (α * snr)) := rfl

private lemma integral_inv_mul_rescaled {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ) :
    ∫ u, c⁻¹ * g (u / c) = ∫ y, g y := by
  simp_rw [div_eq_inv_mul]; rw [integral_const_mul, Measure.integral_comp_mul_left g, inv_inv,
    abs_of_pos hc, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

private lemma integrable_inv_mul_rescaled {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : Integrable g volume) : Integrable (fun u ↦ c⁻¹ * g (u / c)) volume := by
  simp_rw [div_eq_inv_mul]; exact (hg.comp_mul_left' (inv_ne_zero hc.ne')).const_mul _

private lemma lintegral_ofReal_mul_rescaled {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : Measurable fun u ↦ ENNReal.ofReal (g u)) :
    ∫⁻ y, ENNReal.ofReal c * ENNReal.ofReal (g (c * y)) = ∫⁻ u, ENNReal.ofReal (g u) := by
  have hm : Measurable fun y : ℝ ↦ ENNReal.ofReal (g (c * y)) := hg.comp (measurable_const_mul c)
  have h2 : (∫⁻ y, ENNReal.ofReal (g (c * y))) =
      ∫⁻ u, ENNReal.ofReal (g u) ∂(Measure.map (fun x : ℝ ↦ c • x) volume) := by
    rw [lintegral_map hg (measurable_const_smul c)]; simp [smul_eq_mul]
  rw [lintegral_const_mul _ hm, h2, Measure.map_addHaar_smul volume hc.ne', Module.finrank_self,
    pow_one, abs_of_pos (inv_pos.mpr hc), lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

private lemma stdGaussian_le_inv_sqrt_two_pi (t : ℝ) :
    gaussianPDFReal 0 1 t ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))

private lemma measurable_stdGaussian_shifted (c : ℝ) :
    Measurable fun t : ℝ ↦ gaussianPDFReal 0 1 (t - c) :=
  Continuous.measurable (by simp only [gaussianPDFReal_def]; fun_prop)

private lemma integrable_stdGaussian_shifted_vol (c : ℝ) :
    Integrable (fun u : ℝ ↦ gaussianPDFReal 0 1 (u - c)) volume :=
  (show (fun u : ℝ ↦ gaussianPDFReal 0 1 (u - c)) = fun u ↦ gaussianPDFReal c 1 u from
    funext fun _ ↦ by simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]) ▸
    integrable_gaussianPDFReal c 1

private lemma integrable_stdGaussian_shifted (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (u : ℝ) :
    Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * x)) P :=
  Integrable.of_bound (Continuous.measurable (by
    simp only [gaussianPDFReal_def]; fun_prop)).aestronglyMeasurable (Real.sqrt (2 * Real.pi))⁻¹
    (ae_of_all P fun _ ↦ (Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 _)).trans_le
      (stdGaussian_le_inv_sqrt_two_pi _))

private lemma integral_stdGaussian_shifted_pos (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (u : ℝ) : 0 < ∫ x, gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * x) ∂P :=
  (integral_pos_iff_support_of_nonneg (fun _ ↦ gaussianPDFReal_nonneg 0 1 _)
    (integrable_stdGaussian_shifted P u)).mpr <| by
    rw [Function.support_eq_univ fun _ ↦ (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne', measure_univ]
    exact zero_lt_one

private lemma mul_div_sqrt_eq {t u : ℝ} (ht : 0 < t) : t * (u / Real.sqrt t) = Real.sqrt t * u := by
  conv_lhs => arg 1; rw [← Real.mul_self_sqrt ht.le]
  rw [mul_assoc, mul_div_cancel₀ _ (Real.sqrt_pos.mpr ht).ne']

private lemma integrable_pow_of_memLp_two (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) {k : ℕ} (hk : k ≤ 2) : Integrable (fun x : ℝ ↦ x ^ k) P := by
  interval_cases k <;> [simp; exact (hP.integrable one_le_two).congr
    (ae_of_all _ fun _ ↦ (pow_one _).symm); exact hP.integrable_sq]

private lemma integral_stdGaussian_shifted_le (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (u : ℝ) :
    ∫ z, gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * z) ∂P ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  simpa [probReal_univ] using integral_mono (integrable_stdGaussian_shifted P u)
    (integrable_const _) (fun _ ↦ stdGaussian_le_inv_sqrt_two_pi _)

private lemma measurable_integral_stdGaussian_shifted (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} :
    Measurable fun u : ℝ ↦ ∫ z, gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * z) ∂P := by
  simp only [gaussianPDFReal_def]
  exact (Continuous.stronglyMeasurable (by fun_prop)).integral_prod_left.measurable

private lemma hasTiltedOutputPDF_eventually {P : Measure ℝ} [IsProbabilityMeasure P] {α : ℝ}
    (hα : 0 < α) (hfin : α ≤ 1 ∨ ∃ δ > 0, HasTiltedOutputPDF α P δ) :
    ∀ᶠ snr in 𝓝[>] 0, HasTiltedOutputPDF α P snr := by
  rcases hfin with hle | ⟨δ, hδ, hδ_fin⟩
  · by_cases hα1 : α = 1
    · subst hα1; exact eventually_mem_nhdsWithin.mono fun _ h ↦ hasTiltedOutputPDF_one P h
    · exact eventually_mem_nhdsWithin.mono fun _ h ↦
        hasTiltedOutputPDF_of_lt_one P hα (lt_of_le_of_ne hle hα1) h
  · exact eventually_mem_nhdsWithin.mono fun _ h ↦
      hasTiltedOutputPDF_of_hasTiltedOutputPDF P hα hδ h hδ_fin

/-- Continuity of the rescaled Sibson tilted output density `rescaledTiltedPDF α P snr`. -/
theorem continuous_rescaledTiltedPDF (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα : 0 < α) (hsnr : 0 < snr) : Continuous (rescaledTiltedPDF α P snr) := by
  have hc : Continuous (tiltedOutputPDF α P snr) := by
    rw [funext (tiltedOutputPDF_def α P snr)]
    exact ((continuous_awgnOutputPDF_of_pos P (mul_pos hα hsnr)).rpow_const fun y ↦
      Or.inl (awgnOutputPDF_pos_of_pos P (mul_pos hα hsnr) y).ne').div_const _
  rw [funext (rescaledTiltedPDF_def α P snr)]
  exact continuous_const.mul (hc.comp (continuous_id.div_const _))

theorem rescaledTiltedPDF_pos (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) (u : ℝ) :
    0 < rescaledTiltedPDF α P snr u :=
  (rescaledTiltedPDF_def α P snr u).symm ▸ mul_pos
    (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hα hsnr)))
    (hfin.tiltedOutputPDF_pos (mul_pos hα hsnr) _)

theorem integrable_rescaledTiltedPDF (P : Measure ℝ) {α snr : ℝ}
    (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    Integrable (rescaledTiltedPDF α P snr) volume :=
  (funext (rescaledTiltedPDF_def α P snr)) ▸ integrable_inv_mul_rescaled
    (Real.sqrt_pos.mpr (mul_pos hα hsnr)) hfin.integrable_tiltedOutputPDF

theorem integral_rescaledTiltedPDF_eq_one (P : Measure ℝ) {α snr : ℝ}
    (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    ∫ u, rescaledTiltedPDF α P snr u = 1 := by
  rw [funext (rescaledTiltedPDF_def α P snr),
    integral_inv_mul_rescaled (Real.sqrt_pos.mpr (mul_pos hα hsnr)),
    hfin.integral_tiltedOutputPDF_eq_one]

private noncomputable def limitGaussianScaleConst (α : ℝ) : ℝ :=
  (2 * Real.pi) ^ ((1 - 1 / α) / 2) * α ^ (1 / 2 : ℝ)

private lemma limitGaussianScaleConst_pos {α : ℝ} (hα : 0 < α) :
    0 < limitGaussianScaleConst α := by dsimp [limitGaussianScaleConst]; positivity

private lemma stdGaussian_rpow_eq_scale_mul_gaussianPDFReal {α : ℝ} (hα : 0 < α) (u : ℝ) :
    gaussianPDFReal 0 1 u ^ (1 / α) =
      limitGaussianScaleConst α * gaussianPDFReal 0 (Real.toNNReal α) u := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, Real.coe_toNNReal α hα.le]
  rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul,
    show -u ^ 2 / 2 * (1 / α) = -u ^ 2 / (2 * α) by ring, ← mul_assoc]
  congr 1; dsimp [limitGaussianScaleConst]; simp only [Real.sqrt_eq_rpow]
  rw [← Real.rpow_neg h2pi.le, ← Real.rpow_mul h2pi.le, Real.mul_rpow h2pi.le hα.le, mul_inv,
    ← Real.rpow_neg h2pi.le, ← Real.rpow_neg hα.le]
  simp_rw [Real.rpow_def_of_pos h2pi, Real.rpow_def_of_pos hα, ← Real.exp_add]; congr 1; ring

/-- Exponential expression for `tiltedOutputPartition α P snr` in terms of `awgnAlphaMI` and
`awgnDelta`. -/
theorem tiltedOutputPartition_eq_exp_mul (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    tiltedOutputPartition α P snr = Real.exp (((α - 1) / α) * (awgnAlphaMI α P snr).toReal) *
      Real.exp (-(((α - 1) / α) * awgnDelta α snr)) := by
  have hexp := exp_div_mul_awgnAlphaMI P hα hα1 hsnr hfin
  rwa [← tiltedOutputPartition_def, ← div_eq_iff (Real.exp_pos _).ne', div_eq_mul_inv,
    ← Real.exp_neg, eq_comm] at hexp

private lemma rescaledTiltedPDF_eq_of_ne_one (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) (u : ℝ) :
    rescaledTiltedPDF α P snr u =
      Real.exp (-(((α - 1) / α) * (awgnAlphaMI α P snr).toReal)) *
        ((limitGaussianScaleConst α)⁻¹ *
          (∫ x, gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * x) ∂P) ^ (1 / α)) := by
  have ht := mul_pos hα hsnr; have hsq := Real.sqrt_pos.mpr ht
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hawgn : awgnOutputPDF P (α * snr) (u / Real.sqrt (α * snr)) =
      Real.sqrt (α * snr) * ∫ x, gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * x) ∂P := by
    rw [awgnOutputPDF_eq_sqrt_mul_integral P ht]; congr 1
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp; rw [mul_sub, mul_div_cancel₀ _ hsq.ne'])
  have hdelta : Real.exp (-(((α - 1) / α) * awgnDelta α snr)) =
      limitGaussianScaleConst α * Real.sqrt (α * snr) ^ (1 / α - 1) := by
    rw [awgnDelta_def]; dsimp [limitGaussianScaleConst]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, Real.mul_rpow hα.le hsnr.le]
    simp_rw [Real.rpow_def_of_pos h2pi, Real.rpow_def_of_pos hα, Real.rpow_def_of_pos hsnr,
      ← Real.exp_add]; congr 1; field_simp [hα.ne', sub_ne_zero.mpr hα1]; ring
  rw [rescaledTiltedPDF_def, tiltedOutputPDF_def, hawgn,
    Real.mul_rpow hsq.le (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg 0 1 _),
    tiltedOutputPartition_eq_exp_mul P hα hα1 hsnr hfin, hdelta, Real.rpow_sub_one hsq.ne',
    Real.exp_neg]
  field_simp [hsq.ne', (Real.rpow_pos_of_pos hsq (1 / α)).ne', (Real.exp_pos _).ne',
    (limitGaussianScaleConst_pos hα).ne']

private lemma tendsto_exp_neg_div_mul_awgnAlphaMI (P : Measure ℝ) [IsProbabilityMeasure P] {α : ℝ}
    (hα : 0 < α) (hex : ∃ δ > 0, awgnAlphaMI α P δ < ∞) :
    Tendsto (fun snr ↦ Real.exp (-(((α - 1) / α) * (awgnAlphaMI α P snr).toReal)))
      (𝓝[>] 0) (𝓝 1) := by
  have h0 : Tendsto (fun snr ↦ -(((α - 1) / α) * (awgnAlphaMI α P snr).toReal)) (𝓝[>] 0) (𝓝 0) :=
    by simpa using ((tendsto_awgnAlphaMI_toReal_nhdsGT_zero P hα hex).const_mul ((α - 1) / α)).neg
  have h1 := (Real.continuous_exp.tendsto 0).comp h0
  rwa [Real.exp_zero] at h1

private lemma tendsto_integral_stdGaussian_shifted_nhdsGT_zero (P : Measure ℝ)
    [IsProbabilityMeasure P] (α u : ℝ) :
    Tendsto (fun snr : ℝ ↦ ∫ x, gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * x) ∂P)
      (𝓝[>] 0) (𝓝 (gaussianPDFReal 0 1 u)) := by
  simpa using tendsto_integral_filter_of_dominated_convergence (μ := P) (l := 𝓝[>] (0 : ℝ))
    (F := fun snr x ↦ gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * x))
    (f := fun _ ↦ gaussianPDFReal 0 1 u) (fun _ ↦ (Real.sqrt (2 * Real.pi))⁻¹)
    (Eventually.of_forall fun snr ↦
      (integrable_stdGaussian_shifted P (α := α) (snr := snr) u).aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ ae_of_all P fun _ ↦
      (Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 _)).trans_le
        (stdGaussian_le_inv_sqrt_two_pi _))
    (integrable_const _) (ae_of_all P fun x ↦ by
      simpa using (Continuous.tendsto (by simp only [gaussianPDFReal_def]; fun_prop :
        Continuous fun snr : ℝ ↦ gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * x)) 0).mono_left
        nhdsWithin_le_nhds)

/-- Pointwise convergence of the rescaled Sibson tilted output density in $u = \sqrt{\alpha\,
\mathrm{snr}}\,y$ to the centered Gaussian density $\mathcal{N}(0, \alpha)$ as
$\mathrm{snr} \to 0^+$, for every $\alpha > 0$. -/
theorem tendsto_rescaledTiltedPDF_nhdsGT_zero (P : Measure ℝ) [IsProbabilityMeasure P] {α : ℝ}
    (hα : 0 < α) (hfin : α ≤ 1 ∨ ∃ δ > 0, HasTiltedOutputPDF α P δ) (u : ℝ) :
    Tendsto (fun snr ↦ rescaledTiltedPDF α P snr u) (𝓝[>] 0)
      (𝓝 (gaussianPDFReal 0 (Real.toNNReal α) u)) := by
  by_cases hα1 : α = 1
  · subst hα1
    have heq : (fun snr ↦ rescaledTiltedPDF 1 P snr u) =ᶠ[𝓝[>] 0]
        fun snr ↦ ∫ x, gaussianPDFReal 0 1 (u - Real.sqrt (1 * snr) * x) ∂P :=
      eventually_mem_nhdsWithin.mono fun snr hsnr ↦ by
        dsimp only; rw [rescaledTiltedPDF_def, tiltedOutputPDF_one P hsnr,
          awgnOutputPDF_eq_sqrt_mul_integral P hsnr, one_mul, ← mul_assoc,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr hsnr).ne', one_mul]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by
          dsimp; rw [mul_sub, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hsnr).ne'])
    rw [tendsto_congr' heq, show (Real.toNNReal (1 : ℝ)) = 1 by simp]
    exact tendsto_integral_stdGaussian_shifted_nhdsGT_zero P 1 u
  · have hex_fin : ∃ δ > 0, awgnAlphaMI α P δ < ∞ := by
      rcases hfin with hle | ⟨δ, hδ, hδ_fin⟩
      · exact ⟨1, one_pos, awgnAlphaMI_lt_top_of_hasTiltedOutputPDF P hα hα1 one_pos
          (hasTiltedOutputPDF_of_lt_one P hα (lt_of_le_of_ne hle hα1) one_pos)⟩
      · exact ⟨δ, hδ, awgnAlphaMI_lt_top_of_hasTiltedOutputPDF P hα hα1 hδ hδ_fin⟩
    have heq : (fun snr ↦ rescaledTiltedPDF α P snr u) =ᶠ[𝓝[>] 0]
        fun snr ↦ Real.exp (-(((α - 1) / α) * (awgnAlphaMI α P snr).toReal)) *
          ((limitGaussianScaleConst α)⁻¹ *
            (∫ x, gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * x) ∂P) ^ (1 / α)) :=
      (eventually_mem_nhdsWithin.and (hasTiltedOutputPDF_eventually hα hfin)).mono
        fun snr ⟨hsnr, hfin_s⟩ ↦ rescaledTiltedPDF_eq_of_ne_one P hα hα1 hsnr hfin_s u
    have hI_lim : Tendsto (fun snr ↦ (limitGaussianScaleConst α)⁻¹ *
          (∫ x, gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * x) ∂P) ^ (1 / α))
        (𝓝[>] 0) (𝓝 (gaussianPDFReal 0 (Real.toNNReal α) u)) := by
      have hpow := ((tendsto_integral_stdGaussian_shifted_nhdsGT_zero P α u).rpow_const
        (p := 1 / α) (Or.inl (gaussianPDFReal_pos 0 1 u one_ne_zero).ne')).const_mul
        (limitGaussianScaleConst α)⁻¹
      rwa [stdGaussian_rpow_eq_scale_mul_gaussianPDFReal hα u,
        inv_mul_cancel_left₀ (limitGaussianScaleConst_pos hα).ne'] at hpow
    rw [tendsto_congr' heq]
    simpa using (tendsto_exp_neg_div_mul_awgnAlphaMI P hα hex_fin).mul hI_lim

private lemma tendsto_integral_mul_exp_tilted_nhdsGT_zero (P : Measure ℝ)
    {α : ℝ} (hα : 0 < α) {ξ : ℝ → ℝ} (hξ : Integrable ξ P) (u : ℝ) :
    Tendsto (fun snr : ℝ ↦
        ∫ x, ξ x * Real.exp (Real.sqrt (α * snr) * u * x - (α * snr) * x ^ 2 / 2) ∂P)
      (𝓝[>] 0) (𝓝 (∫ x, ξ x ∂P)) :=
  tendsto_integral_filter_of_dominated_convergence (fun x ↦ Real.exp (u ^ 2 / 2) * ‖ξ x‖)
    (Eventually.of_forall fun _ ↦
      hξ.aestronglyMeasurable.mul (Continuous.measurable (by fun_prop)).aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun snr hsnr ↦ ae_of_all P fun x ↦ by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (by nlinarith [sq_nonneg (u - Real.sqrt (α * snr) * x),
          Real.sq_sqrt (mul_pos hα hsnr).le])) (norm_nonneg _))
    (hξ.norm.const_mul _) (ae_of_all P fun x ↦ by
      simpa using (Continuous.tendsto (by fun_prop : Continuous fun snr : ℝ ↦
        ξ x * Real.exp (Real.sqrt (α * snr) * u * x - (α * snr) * x ^ 2 / 2)) 0).mono_left
        nhdsWithin_le_nhds)

/-- Expectation under `tiltedPosterior P t b` expressed via the partition function
`tiltedPartitionZ P t b`. -/
theorem integral_tiltedPosterior_eq_div_Z (P : Measure ℝ) [IsProbabilityMeasure P] {t : ℝ}
    (ht : 0 < t) (b : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂tiltedPosterior P t b =
      (∫ x, g x * Real.exp (b * x - t * x ^ 2 / 2) ∂P) / tiltedPartitionZ P t b := by
  have hZpos := tiltedPartitionZ_pos_of_pos P ht b
  rw [tiltedPosterior_def, MeasureTheory.integral_tilted, ← tiltedPartitionZ_def, ← integral_div]
  exact integral_congr_ae (ae_of_all P fun x ↦ by simp only [smul_eq_mul]; ring)

private lemma tendsto_integral_tiltedPosterior_rescaled (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα : 0 < α) {ξ : ℝ → ℝ} (hξ : Integrable ξ P) (u : ℝ) :
    Tendsto (fun snr ↦ ∫ x, ξ x ∂tiltedPosterior P (α * snr) (Real.sqrt (α * snr) * u))
      (𝓝[>] 0) (𝓝 (∫ x, ξ x ∂P)) := by
  have hZ : Tendsto (fun snr ↦ tiltedPartitionZ P (α * snr) (Real.sqrt (α * snr) * u)) (𝓝[>] 0)
      (𝓝 1) := by
    simpa [tiltedPartitionZ_def] using
      tendsto_integral_mul_exp_tilted_nhdsGT_zero P hα (integrable_const (1 : ℝ)) u
  have heq : (fun snr ↦ ∫ x, ξ x ∂tiltedPosterior P (α * snr) (Real.sqrt (α * snr) * u)) =ᶠ[𝓝[>] 0]
      fun snr ↦ (∫ x, ξ x * Real.exp (Real.sqrt (α * snr) * u * x - (α * snr) * x ^ 2 / 2) ∂P) /
        tiltedPartitionZ P (α * snr) (Real.sqrt (α * snr) * u) :=
    eventually_mem_nhdsWithin.mono fun _ hsnr ↦
      integral_tiltedPosterior_eq_div_Z P (mul_pos hα hsnr) _ _
  rw [tendsto_congr' heq]
  exact ((tendsto_integral_mul_exp_tilted_nhdsGT_zero P hα hξ u).div hZ one_ne_zero).trans_eq
    (by rw [div_one])

private lemma awgnCondVar_eq_integral_sq_sub_sq (P : Measure ℝ) [IsProbabilityMeasure P] {t : ℝ}
    (ht : 0 < t) (y : ℝ) :
    awgnCondVar P t y =
      (∫ x, x ^ 2 ∂tiltedPosterior P t (t * y)) - (tiltedPosteriorMean P t (t * y)) ^ 2 := by
  let _ := isProbabilityMeasure_tiltedPosterior P ht (t * y)
  have hint1 : Integrable (fun x : ℝ ↦ x) (tiltedPosterior P t (t * y)) := by
    rw [tiltedPosterior_def, MeasureTheory.integrable_tilted_iff (integrable_exp_tilted P ht _)]
    simpa [mul_comm] using integrable_mul_exp_tilted P ht (t * y)
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) (tiltedPosterior P t (t * y)) := by
    rw [tiltedPosterior_def, MeasureTheory.integrable_tilted_iff (integrable_exp_tilted P ht _)]
    simpa [mul_comm] using integrable_pow_mul_exp_tilted P ht (t * y) 2
  let m := tiltedPosteriorMean P t (t * y)
  have hsub : (fun x : ℝ ↦ (x - m) ^ 2) = fun x ↦ (x ^ 2 - 2 * m * x) + m ^ 2 := by ext x; ring
  rw [awgnCondVar_def, hsub, integral_add (f := fun x ↦ x ^ 2 - 2 * m * x)
      (hint2.sub (hint1.const_mul _)) (integrable_const _),
    integral_sub (f := fun x ↦ x ^ 2) hint2 (hint1.const_mul _), integral_const_mul,
    integral_const, probReal_univ, one_smul, integral_id_tiltedPosterior P t (t * y)]
  dsimp [m]; ring

/-- Pointwise convergence of the conditional variance in the rescaled coordinate
$u = \sqrt{\alpha\,\mathrm{snr}}\,y$:
$\mathrm{Var}(\mathsf{X} \mid \mathsf{Y} = u / \sqrt{\alpha\,\mathrm{snr}}; \alpha\,\mathrm{snr})
\to \mathrm{Var}(\mathsf{X})$ as $\mathrm{snr} \to 0^+$. -/
theorem tendsto_awgnCondVar_rescaled_nhdsGT_zero (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα : 0 < α) (hP : MemLp id 2 P) (u : ℝ) :
    Tendsto (fun snr ↦ awgnCondVar P (α * snr) (u / Real.sqrt (α * snr))) (𝓝[>] 0)
      (𝓝 Var[id; P]) := by
  have heq : (fun snr ↦ awgnCondVar P (α * snr) (u / Real.sqrt (α * snr))) =ᶠ[𝓝[>] 0]
      fun snr ↦ (∫ x, x ^ 2 ∂tiltedPosterior P (α * snr) (Real.sqrt (α * snr) * u)) -
        (∫ x, x ∂tiltedPosterior P (α * snr) (Real.sqrt (α * snr) * u)) ^ 2 :=
    eventually_mem_nhdsWithin.mono fun snr hsnr ↦ by
      have ht := mul_pos hα hsnr
      dsimp only; rw [awgnCondVar_eq_integral_sq_sub_sq P ht, mul_div_sqrt_eq ht,
        ← integral_id_tiltedPosterior]
  rw [tendsto_congr' heq, variance_eq_sub hP]
  simpa using (tendsto_integral_tiltedPosterior_rescaled P hα hP.integrable_sq u).sub
    ((tendsto_integral_tiltedPosterior_rescaled P hα (hP.integrable one_le_two) u).pow 2)

/-- Pointwise convergence of truncated posterior $k$-th moments in the rescaled coordinate
$u = \sqrt{\alpha\,\mathrm{snr}}\,y$ as $\mathrm{snr} \to 0^+$. -/
theorem tendsto_truncatedMoment_rescaled_nhdsGT_zero (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα : 0 < α) (M : ℝ) (k : ℕ) (u : ℝ) :
    Tendsto (fun snr ↦ ∫ x, (if |x| ≤ M then x ^ k else 0)
        ∂tiltedPosterior P (α * snr) (Real.sqrt (α * snr) * u))
      (𝓝[>] 0) (𝓝 (∫ x, (if |x| ≤ M then x ^ k else 0) ∂P)) := by
  refine tendsto_integral_tiltedPosterior_rescaled P hα (Integrable.of_bound
    (Measurable.ite (measurableSet_le measurable_norm measurable_const) (measurable_id.pow_const k)
      measurable_const).aestronglyMeasurable ((max M 0) ^ k) (ae_of_all P fun x ↦ ?_)) u
  simp only [Real.norm_eq_abs]; split_ifs with h
  · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg x) (h.trans (le_max_left M 0)) k
  · rw [abs_zero]; positivity

/-! ### Fatou Lower Bound in Proposition 4 via Rescaled Coordinate -/

private lemma measurable_awgnCondVar (P : Measure ℝ) [IsProbabilityMeasure P] {t : ℝ}
    (ht : 0 < t) : Measurable (awgnCondVar P t) := by
  have hmZ : Measurable fun y : ℝ ↦ tiltedPartitionZ P t (t * y) := by
    simp_rw [tiltedPartitionZ_def]
    exact (Continuous.stronglyMeasurable (by fun_prop)).integral_prod_left.measurable
  have hm1 : Measurable fun y : ℝ ↦ tiltedPosteriorMean P t (t * y) := by
    simp_rw [tiltedPosteriorMean_def]
    exact ((Continuous.stronglyMeasurable (by fun_prop)).integral_prod_left.measurable).div hmZ
  have hm2 : Measurable fun y : ℝ ↦ ∫ x, x ^ 2 ∂tiltedPosterior P t (t * y) := by
    simp_rw [fun y ↦ integral_tiltedPosterior_eq_div_Z P ht (t * y) (fun x : ℝ ↦ x ^ 2)]
    exact ((Continuous.stronglyMeasurable (by fun_prop)).integral_prod_left.measurable).div hmZ
  rw [funext (awgnCondVar_eq_integral_sq_sub_sq P ht)]; exact hm2.sub (hm1.pow_const 2)

/-- Fatou lower bound for Proposition 4 in `ℝ≥0∞`, proved via the rescaled coordinate
$u = \sqrt{\alpha\,\mathrm{snr}}\,y$. -/
theorem ofReal_variance_le_liminf_mmseAlpha (P : Measure ℝ) [IsProbabilityMeasure P] {α : ℝ}
    (hα : 0 < α) (hP : MemLp id 2 P) (hfin : α ≤ 1 ∨ ∃ δ > 0, HasTiltedOutputPDF α P δ) :
    ENNReal.ofReal Var[id; P] ≤
      Filter.liminf (fun snr ↦ ENNReal.ofReal (mmseAlpha α P snr)) (𝓝[>] 0) := by
  let F : ℝ → ℝ → ℝ≥0∞ := fun snr u ↦ if 0 < snr then ENNReal.ofReal
    (awgnCondVar P (α * snr) (u / Real.sqrt (α * snr)) * rescaledTiltedPDF α P snr u) else 0
  have hmF : ∀ snr : ℝ, Measurable (F snr) := fun snr ↦ by
    dsimp [F]; split_ifs with hsnr
    · exact ENNReal.measurable_ofReal.comp (((measurable_awgnCondVar P (mul_pos hα hsnr)).comp
        (measurable_id.div_const _)).mul (continuous_rescaledTiltedPDF P hα hsnr).measurable)
    · exact measurable_const
  have hpt_lim : ∀ u : ℝ, ENNReal.ofReal (Var[id; P] * gaussianPDFReal 0 (Real.toNNReal α) u) ≤
        Filter.liminf (fun snr ↦ F snr u) (𝓝[>] 0) := fun u ↦
    ((ENNReal.tendsto_ofReal ((tendsto_awgnCondVar_rescaled_nhdsGT_zero P hα hP u).mul
      (tendsto_rescaledTiltedPDF_nhdsGT_zero P hα hfin u))).congr'
      (eventually_mem_nhdsWithin.mono fun _ hsnr ↦
        (ite_eq_left_iff.mpr fun h ↦ absurd hsnr h).symm)).liminf_eq.symm.le
  have hnorm : ENNReal.ofReal Var[id; P] =
      ∫⁻ u, ENNReal.ofReal (Var[id; P] * gaussianPDFReal 0 (Real.toNNReal α) u) ∂volume := by
    have hm_g : Measurable fun u : ℝ ↦ ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal α) u) := by
      simp only [gaussianPDFReal_def]; exact ENNReal.measurable_ofReal.comp (by fun_prop)
    simp_rw [ENNReal.ofReal_mul (variance_nonneg id P)]
    rw [lintegral_const_mul _ hm_g,
      lintegral_gaussianPDFReal_eq_one 0 (Real.toNNReal_pos.mpr hα).ne', mul_one]
  refine ((hnorm ▸ lintegral_mono hpt_lim).trans (lintegral_liminf_le hmF)).trans_eq
    (liminf_congr ?_)
  filter_upwards [self_mem_nhdsWithin, hasTiltedOutputPDF_eventually hα hfin] with snr hsnr hfin_s
  have hsq := Real.sqrt_pos.mpr (mul_pos hα hsnr)
  have heq : (fun u ↦ awgnCondVar P (α * snr) (u / Real.sqrt (α * snr)) *
        rescaledTiltedPDF α P snr u) =
      fun u ↦ (Real.sqrt (α * snr))⁻¹ * (awgnCondVar P (α * snr) (u / Real.sqrt (α * snr)) *
        tiltedOutputPDF α P snr (u / Real.sqrt (α * snr))) :=
    funext fun _ ↦ by rw [rescaledTiltedPDF_def]; ring
  have hint_u := heq ▸ integrable_inv_mul_rescaled hsq
    (integrable_awgnCondVar_mul_tiltedOutputPDF P hα hsnr hfin_s)
  rw [show F snr = fun u ↦ ENNReal.ofReal (awgnCondVar P (α * snr) (u / Real.sqrt (α * snr)) *
      rescaledTiltedPDF α P snr u) from funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hsnr h,
    ← ofReal_integral_eq_lintegral_ofReal hint_u (ae_of_all _ fun u ↦
      mul_nonneg (awgnCondVar_nonneg _ _ _) (rescaledTiltedPDF_pos P hα hsnr hfin_s u).le), heq,
    integral_inv_mul_rescaled hsq (fun y ↦ awgnCondVar P (α * snr) y * tiltedOutputPDF α P snr y),
    ← mmseAlpha_eq_integral_awgnCondVar P hα hsnr hfin_s]

/-- Real-valued Fatou lower bound for Proposition 4 under eventual boundedness from above:
$\mathrm{Var}(\mathsf{X}) \le \liminf_{\mathrm{snr} \to 0^+} \mathrm{mmse}_\alpha(\mathsf{X};
\mathrm{snr})$. -/
theorem variance_le_liminf_mmseAlpha (P : Measure ℝ) [IsProbabilityMeasure P] {α : ℝ}
    (hα : 0 < α) (hP : MemLp id 2 P) (hfin : α ≤ 1 ∨ ∃ δ > 0, HasTiltedOutputPDF α P δ)
    (hbd : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≤ ·) (mmseAlpha α P)) :
    Var[id; P] ≤ Filter.liminf (mmseAlpha α P) (𝓝[>] 0) := by
  have hcobd := hbd.isCoboundedUnder_flip
  by_contra hlt; push Not at hlt
  have hpos : 0 ≤ Filter.liminf (mmseAlpha α P) (𝓝[>] 0) :=
    le_liminf_of_le hcobd (Eventually.of_forall fun _ ↦ mmseAlpha_nonneg _ _ _)
  obtain ⟨b, hlb, hbv⟩ := exists_between hlt
  have hb0 : 0 < b := hpos.trans_lt hlb
  have hev := eventually_lt_of_lt_liminf (((ENNReal.ofReal_lt_ofReal_iff (hb0.trans hbv)).mpr
    hbv).trans_le (ofReal_variance_le_liminf_mmseAlpha P hα hP hfin))
  exact (not_lt_of_ge (le_liminf_of_le hcobd (hev.mono fun _ hsnr ↦
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb0.le).mp hsnr).le))) hlb

/-! ### Tilted Total-Variance Upper Bound and Appendix K ($\alpha < 1$) -/

theorem isProbabilityMeasure_tiltedJointMeasure (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    IsProbabilityMeasure (tiltedJointMeasure α P snr) := by
  let _ := hfin.isProbabilityMeasure_tiltedOutputMeasure (mul_pos hα hsnr)
  rw [tiltedJointMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance

theorem isProbabilityMeasure_tiltedInputMeasure (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    IsProbabilityMeasure (tiltedInputMeasure α P snr) := by
  let _ := isProbabilityMeasure_tiltedJointMeasure P hα hsnr hfin; rw [tiltedInputMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance

/-- Law-of-total-variance upper bound on `mmseAlpha`: whenever $\mathsf{X}_\alpha$ has finite
second moment under `tiltedInputMeasure α P snr`,
$\mathrm{mmse}_\alpha(\mathsf{X}; \mathrm{snr}) \le \mathrm{Var}(\mathsf{X}_\alpha)$. -/
theorem mmseAlpha_le_variance_tiltedInputMeasure (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr)
    (hL2 : MemLp id 2 (tiltedInputMeasure α P snr)) :
    mmseAlpha α P snr ≤ Var[id; tiltedInputMeasure α P snr] := by
  let _ := isProbabilityMeasure_tiltedInputMeasure P hα hsnr hfin
  let c : ℝ := ∫ x, x ∂tiltedInputMeasure α P snr
  have hinf_le : mmseAlphaENNReal α P snr ≤
      ∫⁻ p, ENNReal.ofReal ((p.1 - c) ^ 2) ∂tiltedJointMeasure α P snr := by
    rw [mmseAlphaENNReal_def]; exact iInf₂_le (fun _ ↦ c) measurable_const
  have hmap : ∫⁻ p, ENNReal.ofReal ((p.1 - c) ^ 2) ∂tiltedJointMeasure α P snr =
      ∫⁻ x, ENNReal.ofReal ((x - c) ^ 2) ∂tiltedInputMeasure α P snr := by
    rw [tiltedInputMeasure_def]
    exact (lintegral_map (f := fun x ↦ ENNReal.ofReal ((x - c) ^ 2))
      (ENNReal.measurable_ofReal.comp ((measurable_id.sub measurable_const).pow_const 2))
      measurable_fst).symm
  have hvar : ∫⁻ x, ENNReal.ofReal ((x - c) ^ 2) ∂tiltedInputMeasure α P snr =
      ENNReal.ofReal Var[id; tiltedInputMeasure α P snr] := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sub_sq_of_memLp_two hL2 c)
        (ae_of_all _ fun _ ↦ sq_nonneg _), integral_sub_sq_eq_variance_add_sq hL2 c]; simp [c]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hinf_le.trans_eq (hmap.trans hvar))
  rwa [← mmseAlpha_def, ENNReal.toReal_ofReal (variance_nonneg id _)] at hto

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

/-- At $\alpha = 1$ and $\mathrm{snr} > 0$, the tilted input marginal coincides with the prior
$P$. -/
theorem tiltedInputMeasure_one (P : Measure ℝ) [IsProbabilityMeasure P] {snr : ℝ}
    (hsnr : 0 < snr) : tiltedInputMeasure 1 P snr = P := by
  have h1s : 0 < 1 * snr := by simpa using hsnr
  ext s hs
  rw [tiltedInputMeasure_def, Measure.map_apply measurable_fst hs,
    tiltedJointMeasure_eq_withDensity P h1s,
    show Prod.fst ⁻¹' s = s ×ˢ Set.univ by ext ⟨x, y⟩; simp,
    withDensity_apply _ (hs.prod MeasurableSet.univ),
    ← lintegral_indicator (hs.prod MeasurableSet.univ),
    lintegral_prod _ ((measurable_tiltedJointRatio P h1s).indicator
      (hs.prod MeasurableSet.univ)).aemeasurable]
  have hinner : ∀ x : ℝ, ∫⁻ y, (s ×ˢ Set.univ).indicator (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (gaussianPDFReal p.1 (Real.toNNReal (1 * snr)⁻¹) p.2 *
        (tiltedOutputPDF 1 P snr p.2 / awgnOutputPDF P (1 * snr) p.2))) (x, y) ∂volume =
      s.indicator 1 x := fun x ↦ by
    by_cases hx : x ∈ s
    · rw [lintegral_congr fun y ↦ Set.indicator_of_mem (Set.mk_mem_prod hx (Set.mem_univ y)) _,
        Set.indicator_of_mem hx]
      simp_rw [Pi.one_apply, one_mul, tiltedOutputPDF_one P hsnr,
        div_self (awgnOutputPDF_pos_of_pos P hsnr _).ne', mul_one]
      exact lintegral_gaussianPDFReal_eq_one x (Real.toNNReal_pos.mpr (inv_pos.mpr hsnr)).ne'
    · simp [Set.indicator_of_notMem (fun h : (x, _) ∈ s ×ˢ Set.univ ↦ hx h.1),
        Set.indicator_of_notMem hx]
  simp_rw [hinner, lintegral_indicator_one hs]

/-- At $\alpha = 1$, $\mathrm{mmse}_1(\mathsf{X}; \mathrm{snr}) \le \mathrm{Var}(\mathsf{X})$ for
all $\mathrm{snr} > 0$. -/
theorem mmseAlpha_one_le_variance (P : Measure ℝ) [IsProbabilityMeasure P] {snr : ℝ}
    (hsnr : 0 < snr) (hP : MemLp id 2 P) : mmseAlpha 1 P snr ≤ Var[id; P] := by
  have hmem : MemLp id 2 (tiltedInputMeasure 1 P snr) := by rwa [tiltedInputMeasure_one P hsnr]
  have h := mmseAlpha_le_variance_tiltedInputMeasure P one_pos hsnr
    (hasTiltedOutputPDF_one P hsnr) hmem
  rwa [tiltedInputMeasure_one P hsnr] at h

private noncomputable def tiltedInputWeight₀ (α : ℝ) (P : Measure ℝ) (snr x : ℝ) : ℝ :=
  (limitGaussianScaleConst α)⁻¹ *
    ∫ u, (∫ z, gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * z) ∂P) ^ (1 / α - 1) *
      gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * x) ∂volume

private lemma tiltedInputWeight₀_nonneg {α : ℝ} (hα : 0 < α) (P : Measure ℝ) (snr x : ℝ) :
    0 ≤ tiltedInputWeight₀ α P snr x :=
  mul_nonneg (inv_nonneg.mpr (limitGaussianScaleConst_pos hα).le) (integral_nonneg fun _ ↦
    mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg 0 1 _) _)
      (gaussianPDFReal_nonneg 0 1 _))

private lemma measurable_tiltedInputWeight₀ (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} : Measurable (tiltedInputWeight₀ α P snr) := by
  have hm_u : Measurable (Function.uncurry fun u x : ℝ ↦
      (∫ z, gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * z) ∂P) ^ (1 / α - 1) *
        gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * x)) :=
    (((measurable_integral_stdGaussian_shifted P).comp measurable_fst).pow_const _).mul
      (Continuous.measurable (by simp only [gaussianPDFReal_def]; fun_prop))
  change Measurable fun x : ℝ ↦ (limitGaussianScaleConst α)⁻¹ * ∫ u, _ ∂volume
  exact (hm_u.stronglyMeasurable.integral_prod_left.measurable).const_mul _

private lemma stdGaussian_shifted_rpow_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (P : Measure ℝ) [IsProbabilityMeasure P] (snr u : ℝ) :
    (∫ z, gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * z) ∂P) ^ (1 / α - 1) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ ^ (1 / α - 1) :=
  Real.rpow_le_rpow (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg 0 1 _)
    (integral_stdGaussian_shifted_le P u) (sub_nonneg.mpr (one_lt_one_div hα0 hα1).le)

private lemma tiltedInputWeight₀_le_inv_sqrt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (P : Measure ℝ) [IsProbabilityMeasure P] (snr x : ℝ) :
    tiltedInputWeight₀ α P snr x ≤ α ^ (-(1 / 2 : ℝ)) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hbd : Integrable (fun u : ℝ ↦
      (∫ z, gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * z) ∂P) ^ (1 / α - 1) *
        gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * x)) volume :=
    ((integrable_stdGaussian_shifted_vol _).const_mul
      ((Real.sqrt (2 * Real.pi))⁻¹ ^ (1 / α - 1))).mono'
      (((measurable_integral_stdGaussian_shifted P).pow_const _).mul
        (measurable_stdGaussian_shifted _)).aestronglyMeasurable (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg
          (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg 0 1 _) _) (gaussianPDFReal_nonneg 0 1 _))]
        exact mul_le_mul_of_nonneg_right (stdGaussian_shifted_rpow_le hα0 hα1 P snr u)
          (gaussianPDFReal_nonneg 0 1 _))
  have hint_le := integral_mono hbd ((integrable_stdGaussian_shifted_vol _).const_mul
      ((Real.sqrt (2 * Real.pi))⁻¹ ^ (1 / α - 1)))
    fun u ↦ mul_le_mul_of_nonneg_right (stdGaussian_shifted_rpow_le hα0 hα1 P snr u)
      (gaussianPDFReal_nonneg 0 1 _)
  have h1 : ∫ u : ℝ, gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * x) = 1 :=
    (show (fun u : ℝ ↦ gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * x)) =
      fun u ↦ gaussianPDFReal (Real.sqrt (α * snr) * x) 1 u from
      funext fun _ ↦ by simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]) ▸
      integral_gaussianPDFReal_eq_one _ one_ne_zero
  rw [integral_const_mul, h1, mul_one] at hint_le
  have hconst_eq : (limitGaussianScaleConst α)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ ^ (1 / α - 1) =
      α ^ (-(1 / 2 : ℝ)) := by
    dsimp [limitGaussianScaleConst]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi.le, ← Real.rpow_mul h2pi.le,
      Real.rpow_def_of_pos h2pi, Real.rpow_def_of_pos h2pi, Real.rpow_def_of_pos hα0,
      Real.rpow_def_of_pos hα0, mul_inv, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add,
      ← Real.exp_add]; congr 1; ring
  rw [tiltedInputWeight₀, ← hconst_eq]
  exact mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (limitGaussianScaleConst_pos hα0).le)

private lemma tiltedInputMeasure_eq_withDensity_of_lt_one (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hsnr : 0 < snr) :
    tiltedInputMeasure α P snr = P.withDensity fun x ↦ ENNReal.ofReal
      (Real.exp (-(((α - 1) / α) * (awgnAlphaMI α P snr).toReal)) *
        tiltedInputWeight₀ α P snr x) := by
  have ht := mul_pos hα0 hsnr; have hsq := Real.sqrt_pos.mpr ht
  have hfin := hasTiltedOutputPDF_of_lt_one P hα0 hα1 hsnr
  let c : ℝ := Real.exp (-(((α - 1) / α) * (awgnAlphaMI α P snr).toReal))
  ext s hs
  rw [tiltedInputMeasure_def, Measure.map_apply measurable_fst hs,
    tiltedJointMeasure_eq_withDensity P ht,
    show Prod.fst ⁻¹' s = s ×ˢ Set.univ by ext ⟨x, y⟩; simp,
    withDensity_apply _ (hs.prod MeasurableSet.univ), withDensity_apply _ hs,
    ← lintegral_indicator (hs.prod MeasurableSet.univ), ← lintegral_indicator hs,
    lintegral_prod _ ((measurable_tiltedJointRatio P ht).indicator
      (hs.prod MeasurableSet.univ)).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s
  · rw [lintegral_congr fun y ↦ Set.indicator_of_mem (Set.mk_mem_prod hx (Set.mem_univ y)) _,
      Set.indicator_of_mem hx]
    let g : ℝ → ℝ := fun u ↦ (limitGaussianScaleConst α)⁻¹ *
      (∫ z, gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * z) ∂P) ^ (1 / α - 1) *
        gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * x)
    have hg_m : Measurable g := (((measurable_integral_stdGaussian_shifted P).pow_const _).const_mul
      _).mul (measurable_stdGaussian_shifted _)
    have hg_nn : ∀ u, 0 ≤ g u := fun _ ↦ mul_nonneg (mul_nonneg
      (inv_nonneg.mpr (limitGaussianScaleConst_pos hα0).le)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg 0 1 _) _))
      (gaussianPDFReal_nonneg 0 1 _)
    have hg_int : Integrable g volume := ((integrable_stdGaussian_shifted_vol _).const_mul
      ((limitGaussianScaleConst α)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ ^ (1 / α - 1))).mono'
      hg_m.aestronglyMeasurable (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (hg_nn u)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (stdGaussian_shifted_rpow_le hα0 hα1 P snr u)
          (inv_nonneg.mpr (limitGaussianScaleConst_pos hα0).le)) (gaussianPDFReal_nonneg 0 1 _))
    have hpt_y : ∀ y : ℝ, ENNReal.ofReal (gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y *
          (tiltedOutputPDF α P snr y / awgnOutputPDF P (α * snr) y)) =
        ENNReal.ofReal (Real.sqrt (α * snr)) * ENNReal.ofReal (c * g (Real.sqrt (α * snr) * y)) :=
      fun y ↦ by
        let u := Real.sqrt (α * snr) * y
        have h_res := rescaledTiltedPDF_eq_of_ne_one P hα0 hα1.ne hsnr hfin u
        rw [rescaledTiltedPDF_def, mul_div_cancel_left₀ y hsq.ne'] at h_res
        have h_awgn : awgnOutputPDF P (α * snr) y = Real.sqrt (α * snr) *
            ∫ z, gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * z) ∂P := by
          rw [awgnOutputPDF_eq_sqrt_mul_integral P ht]; congr 1
          exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [u]; rw [mul_sub])
        have h_ker : gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y =
            Real.sqrt (α * snr) * gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * x) := by
          rw [gaussianPDFReal_toNNReal_of_pos (inv_pos.mpr ht) x y]
          simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
          rw [show (Real.sqrt (2 * Real.pi * (α * snr)⁻¹))⁻¹ =
              Real.sqrt (α * snr) * (Real.sqrt (2 * Real.pi))⁻¹ by
              rw [Real.sqrt_mul Real.two_pi_pos.le, Real.sqrt_inv, mul_inv, inv_inv, mul_comm],
            show -(y - x) ^ 2 / (2 * (α * snr)⁻¹) = -(u - Real.sqrt (α * snr) * x) ^ 2 / 2 by
              dsimp only [u]; rw [← mul_sub, mul_pow, Real.sq_sqrt ht.le]; field_simp [ht.ne'],
            mul_assoc]
        have htilted_y := congrArg (Real.sqrt (α * snr) * ·) h_res
        rw [← mul_assoc, mul_inv_cancel₀ hsq.ne', one_mul] at htilted_y
        rw [← ENNReal.ofReal_mul hsq.le, h_ker, htilted_y, h_awgn]; congr 1
        have hI := integral_stdGaussian_shifted_pos (α := α) (snr := snr) P u
        dsimp only [c, g, u] at hI ⊢; rw [Real.rpow_sub_one hI.ne' (1 / α)]; field_simp [hsq.ne']
    simp_rw [hpt_y]
    rw [lintegral_ofReal_mul_rescaled hsq (ENNReal.measurable_ofReal.comp (hg_m.const_mul c)),
      ← ofReal_integral_eq_lintegral_ofReal (hg_int.const_mul c)
        (ae_of_all _ fun u ↦ mul_nonneg (Real.exp_pos _).le (hg_nn u)), integral_const_mul,
      show ∫ u, g u = tiltedInputWeight₀ α P snr x by
        dsimp [tiltedInputWeight₀, g]; rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_assoc (_ : ℝ) _ _)]
  · simp [Set.indicator_of_notMem (fun h : (x, _) ∈ s ×ˢ Set.univ ↦ hx h.1),
      Set.indicator_of_notMem hx]

private lemma tendsto_tiltedInputWeight₀_nhdsGT_zero (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    Tendsto (fun snr ↦ tiltedInputWeight₀ α P snr x) (𝓝[>] 0) (𝓝 1) := by
  let b : ℝ → ℝ := fun u ↦ ((Real.sqrt (2 * Real.pi))⁻¹ ^ (1 / α - 1) *
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (α * x ^ 2 / 2)) * Real.exp (-(1 / 4 : ℝ) * u ^ 2)
  have hlim_int := tendsto_integral_filter_of_dominated_convergence (F := fun snr u ↦
      (∫ z, gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * z) ∂P) ^ (1 / α - 1) *
        gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * x))
    (f := fun u ↦ gaussianPDFReal 0 1 u ^ (1 / α - 1) * gaussianPDFReal 0 1 u) b
    (Eventually.of_forall fun _ ↦ (((measurable_integral_stdGaussian_shifted P).pow_const
      _).mul (measurable_stdGaussian_shifted _)).aestronglyMeasurable)
    (eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun snr ⟨hsnr0, hsnr1⟩ ↦ ae_of_all _ fun u ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg 0 1 _) _) (gaussianPDFReal_nonneg 0 1 _))]
      have hg : gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * x) ≤
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (α * x ^ 2 / 2) *
            Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
        simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hsq1 : (Real.sqrt (α * snr) * x) ^ 2 ≤ α * x ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_pos hα0 hsnr0).le]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hα0.le hsnr1) (sq_nonneg x)
        nlinarith [sq_nonneg (u / 2 - Real.sqrt (α * snr) * x)]
      simpa [b, mul_assoc] using mul_le_mul (stdGaussian_shifted_rpow_le hα0 hα1 P snr u) hg
        (gaussianPDFReal_nonneg 0 1 _) (by positivity))
    ((integrable_exp_neg_mul_sq (by positivity)).const_mul _) (ae_of_all _ fun u ↦
      ((tendsto_integral_stdGaussian_shifted_nhdsGT_zero P α u).rpow_const (p := 1 / α - 1)
        (Or.inl (gaussianPDFReal_pos 0 1 u one_ne_zero).ne')).mul (by
          simpa using (Continuous.tendsto (by simp only [gaussianPDFReal_def]; fun_prop :
            Continuous fun snr : ℝ ↦ gaussianPDFReal 0 1 (u - Real.sqrt (α * snr) * x))
            0).mono_left nhdsWithin_le_nhds))
  have hval : (limitGaussianScaleConst α)⁻¹ *
      ∫ u, gaussianPDFReal 0 1 u ^ (1 / α - 1) * gaussianPDFReal 0 1 u ∂volume = 1 := by
    have heq : (fun u : ℝ ↦ gaussianPDFReal 0 1 u ^ (1 / α - 1) * gaussianPDFReal 0 1 u) =
        fun u ↦ limitGaussianScaleConst α * gaussianPDFReal 0 (Real.toNNReal α) u :=
      funext fun u ↦ by
        rw [← stdGaussian_rpow_eq_scale_mul_gaussianPDFReal hα0 u,
          Real.rpow_sub_one (gaussianPDFReal_pos 0 1 u one_ne_zero).ne',
          div_mul_cancel₀ _ (gaussianPDFReal_pos 0 1 u one_ne_zero).ne']
    rw [heq, integral_const_mul, integral_gaussianPDFReal_eq_one 0 (Real.toNNReal_pos.mpr hα0).ne',
      mul_one, inv_mul_cancel₀ (limitGaussianScaleConst_pos hα0).ne']
  exact (hval ▸ hlim_int.const_mul (limitGaussianScaleConst α)⁻¹).congr fun _ ↦ rfl

theorem memLp_two_tiltedInputMeasure_of_lt_one (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hsnr : 0 < snr) (hP : MemLp id 2 P) :
    MemLp id 2 (tiltedInputMeasure α P snr) := by
  let _ := isProbabilityMeasure_tiltedInputMeasure P hα0 hsnr
    (hasTiltedOutputPDF_of_lt_one P hα0 hα1 hsnr)
  let c : ℝ := Real.exp (-(((α - 1) / α) * (awgnAlphaMI α P snr).toReal))
  let w : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (c * tiltedInputWeight₀ α P snr x)
  have hw_m : Measurable w :=
    ENNReal.measurable_ofReal.comp ((measurable_tiltedInputWeight₀ P).const_mul _)
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id,
    tiltedInputMeasure_eq_withDensity_of_lt_one P hα0 hα1 hsnr]
  change Integrable (fun x : ℝ ↦ x ^ 2) (P.withDensity w)
  rw [integrable_withDensity_iff_integrable_smul₀' hw_m.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (hP.integrable_sq.const_mul (c * α ^ (-(1 / 2 : ℝ)))).mono'
    (hw_m.ennreal_toReal.smul (Continuous.measurable (by fun_prop))).aestronglyMeasurable
    (ae_of_all P fun x ↦ ?_)
  dsimp only [smul_eq_mul, w]
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le
      (tiltedInputWeight₀_nonneg hα0 P snr x)), Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (Real.exp_pos _).le (tiltedInputWeight₀_nonneg hα0 P snr x)) (sq_nonneg x))]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (tiltedInputWeight₀_le_inv_sqrt hα0 hα1 P snr x) (Real.exp_pos _).le) (sq_nonneg x)).trans_eq
    (by simp [c, mul_assoc])

/-- **Appendix K, Case 1** (`0 < α < 1`): for $k \in \{0, 1, 2\}$ and
$\mathbb{E}[\mathsf{X}^2] < \infty$, $\mathbb{E}[\mathsf{X}_\alpha^k] \to
\mathbb{E}[\mathsf{X}^k]$ as $\mathrm{snr} \to 0^+$. -/
theorem tendsto_tiltedInputMeasure_moment_nhdsGT_zero_of_lt_one (P : Measure ℝ)
    [IsProbabilityMeasure P] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hP : MemLp id 2 P)
    (k : ℕ) (hk : k ≤ 2) :
    Tendsto (fun snr ↦ ∫ x, x ^ k ∂tiltedInputMeasure α P snr) (𝓝[>] 0)
      (𝓝 (∫ x, x ^ k ∂P)) := by
  have heq : (fun snr ↦ ∫ x, x ^ k ∂tiltedInputMeasure α P snr) =ᶠ[𝓝[>] 0]
      fun snr ↦ Real.exp (-(((α - 1) / α) * (awgnAlphaMI α P snr).toReal)) *
        ∫ x, x ^ k * tiltedInputWeight₀ α P snr x ∂P :=
    eventually_mem_nhdsWithin.mono fun snr hsnr ↦ by
      let w : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
        (Real.exp (-(((α - 1) / α) * (awgnAlphaMI α P snr).toReal)) * tiltedInputWeight₀ α P snr x)
      have hw_m : Measurable w :=
        ENNReal.measurable_ofReal.comp ((measurable_tiltedInputWeight₀ P).const_mul _)
      dsimp only; rw [tiltedInputMeasure_eq_withDensity_of_lt_one P hα0 hα1 hsnr]
      change ∫ x, x ^ k ∂(P.withDensity w) = _
      rw [integral_withDensity_eq_integral_toReal_smul hw_m
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
      exact integral_congr_ae (ae_of_all P fun x ↦ by
        dsimp only [w]; rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le
          (tiltedInputWeight₀_nonneg hα0 P snr x))]; ring)
  rw [tendsto_congr' heq]
  have hint_lim := tendsto_integral_filter_of_dominated_convergence
    (F := fun snr x ↦ x ^ k * tiltedInputWeight₀ α P snr x) (f := fun x ↦ x ^ k)
    (fun x ↦ α ^ (-(1 / 2 : ℝ)) * |x ^ k|)
    (Eventually.of_forall fun _ ↦ ((Continuous.measurable (by fun_prop)).mul
      (measurable_tiltedInputWeight₀ P)).aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun snr _ ↦ ae_of_all P fun x ↦ by
      rw [norm_mul, Real.norm_eq_abs,
        Real.norm_of_nonneg (tiltedInputWeight₀_nonneg hα0 P snr x), mul_comm]
      exact mul_le_mul_of_nonneg_right (tiltedInputWeight₀_le_inv_sqrt hα0 hα1 P snr x)
        (abs_nonneg _))
    ((integrable_pow_of_memLp_two P hP hk).abs.const_mul _) (ae_of_all P fun x ↦ by
      simpa using tendsto_const_nhds.mul (tendsto_tiltedInputWeight₀_nhdsGT_zero P hα0 hα1 x))
  simpa using (tendsto_exp_neg_div_mul_awgnAlphaMI P hα0 ⟨1, one_pos,
    awgnAlphaMI_lt_top_of_hasTiltedOutputPDF P hα0 hα1.ne one_pos
      (hasTiltedOutputPDF_of_lt_one P hα0 hα1 one_pos)⟩).mul hint_lim

end

end Papers.arxiv_2604_10922
