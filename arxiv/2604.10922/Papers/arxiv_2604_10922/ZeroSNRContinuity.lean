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

public import Papers.arxiv_2604_10922.AlphaIMMSE

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Zero-SNR Continuity and Integral $\alpha$-I-MMSE (`arXiv:2604.10922v3`)

Right-continuity of $I_\alpha(\mathsf{X}; \mathrm{snr})$ at $\mathrm{snr} = 0^+$ for all
$\alpha > 0$, Shannon-case KL comparison helpers, and the integral $\alpha$-I-MMSE identity starting
at $\mathrm{snr} = 0$ for Milanian, Dytso, and Cardone, *"$\alpha$-Mutual Information for the
Gaussian Noise Channel"* (`arXiv:2604.10922v3`), proved under standard Lean axioms.

## Main declarations

- `continuous_awgnOutputPDF_of_pos`, `awgnOutputPDF_pos_of_pos`,
  `klDiv_withDensity_le_add_of_mul_le`, `awgnAlphaMI_one_eq_lintegral_klDiv`,
  `awgnAlphaMI_one_le_lintegral_klDiv`, `awgnAlphaMI_one_le_of_bounded`,
  `awgn_one_cond_part_le`: Shannon-case ($\alpha = 1$) output density and KL-divergence comparison
  bounds.
- `tendsto_awgnAlphaMI_nhdsGT_zero`, `tendsto_awgnAlphaMI_toReal_nhdsGT_zero`,
  `tendsto_awgnAlphaMI_nhdsGT_zero_of_lt_one`,
  `tendsto_awgnAlphaMI_toReal_nhdsGT_zero_of_lt_one`: Proposition 2 ($\mathrm{snr} \to 0^+$ limit
  for all $\alpha > 0$).
- `integrableOn_mmseAlpha_Ioo`, `awgnAlphaMI_toReal_eq_integral_mmseAlpha`,
  `awgnAlphaMI_toReal_eq_intervalIntegral_mmseAlpha`: integral $\alpha$-I-MMSE relationship from
  $\mathrm{snr} = 0$.

## Source correspondence

- `\label{prop:LimitSNRToZeroAlphaMI}` (`ArXiv_Revision_v2.tex:512-523`) and Appendix G
  `\label{app:LimitSNRToZeroAlphaMI}` (`ArXiv_Revision_v2.tex:1746-1849`).
- `\label{eq:FTCLowSNR}` (`ArXiv_Revision_v2.tex:795-798`).
-/

public section

namespace Papers.arxiv_2604_10922

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

/-! ### Output Density Helpers and Shannon-Case KL Bounds -/

/-- Continuity of the AWGN output Lebesgue density `awgnOutputPDF P s` for any probability
measure `P` and `s > 0`. -/
theorem continuous_awgnOutputPDF_of_pos (P : Measure ℝ) [IsProbabilityMeasure P] {s : ℝ}
    (hs : 0 < s) : Continuous (awgnOutputPDF P s) := by
  rw [funext (awgnOutputPDF_def P s)]
  exact continuous_iff_continuousAt.mpr fun y ↦
    (hasDerivAt_gaussianSmoothedPDF P (inv_pos.mpr hs) y).continuousAt

/-- Strict positivity of the AWGN output Lebesgue density `awgnOutputPDF P s y` for any
probability measure `P` and `s > 0`. -/
theorem awgnOutputPDF_pos_of_pos (P : Measure ℝ) [IsProbabilityMeasure P] {s : ℝ}
    (hs : 0 < s) (y : ℝ) : 0 < awgnOutputPDF P s y := by
  rw [awgnOutputPDF_def]; exact gaussianSmoothedPDF_pos P (inv_pos.mpr hs) y

/-! ### Proposition 2: Continuity of $\alpha$-Mutual Information at $\mathrm{snr} = 0^+$ -/

private lemma continuous_stdGaussian_rpow_of_continuous {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) {α : ℝ} (hα : 0 ≤ α) :
    Continuous fun z ↦ ENNReal.ofReal (gaussianPDFReal 0 1 (f z) ^ α) := by
  have h1 : Continuous fun t : ℝ ↦ gaussianPDFReal 0 1 t := by
    have heq : (fun t : ℝ ↦ gaussianPDFReal 0 1 t) = fun t : ℝ ↦
        (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-(t - 0) ^ 2 / (2 * 1)) := funext fun t ↦ by
      rw [show (1 : ℝ≥0) = (1 : ℝ).toNNReal by simp, gaussianPDFReal_toNNReal_of_pos one_pos]
    rw [heq]; exact continuous_const.mul (Real.continuous_exp.comp
      (((continuous_id.sub continuous_const).pow 2).neg.div_const _))
  exact ENNReal.continuous_ofReal.comp ((h1.comp hf).rpow_const fun _ ↦ Or.inr hα)

private lemma measurable_stdGaussian_rpow_uncurry {s α : ℝ} (hα : 0 ≤ α) :
    Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (gaussianPDFReal 0 1 (p.2 - s * p.1) ^ α) :=
  (continuous_stdGaussian_rpow_of_continuous
    (continuous_snd.sub (continuous_const.mul continuous_fst)) hα).measurable

private lemma measurable_stdGaussian_rpow_left {s u α : ℝ} (hα : 0 ≤ α) :
    Measurable fun x : ℝ ↦ ENNReal.ofReal (gaussianPDFReal 0 1 (u - s * x) ^ α) :=
  (continuous_stdGaussian_rpow_of_continuous
    (continuous_const.sub (continuous_const.mul continuous_id)) hα).measurable

private lemma tendsto_setLIntegral_abs_gt_atTop (P : Measure ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hfin : ∫⁻ x, f x ∂P ≠ ∞) :
    Tendsto (fun n : ℕ ↦ ∫⁻ x in {x : ℝ | (n : ℝ) < |x|}, f x ∂P) atTop (𝓝 0) := by
  have hmeas : ∀ n : ℕ, MeasurableSet {x : ℝ | (n : ℝ) < |x|} := fun _ ↦
    measurableSet_lt measurable_const measurable_norm
  have h0 : Tendsto (fun n : ℕ ↦ ∫⁻ x, ({x : ℝ | (n : ℝ) < |x|}).indicator f x ∂P) atTop
      (𝓝 (∫⁻ _, 0 ∂P)) :=
    tendsto_lintegral_of_dominated_convergence f (fun n ↦ hf.indicator (hmeas n))
      (fun _ ↦ ae_of_all _ fun x ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le) x) hfin
      (ae_of_all _ fun x ↦ tendsto_const_nhds.congr'
        ((eventually_ge_atTop (⌈|x|⌉₊ + 1)).mono fun n hn ↦ by
          dsimp only; rw [Set.indicator_of_notMem (by
            simp only [Set.mem_ofPred_eq, not_lt]
            exact (Nat.le_ceil |x|).trans (by exact_mod_cast (Nat.le_succ _ |>.trans hn)))]))
  rw [lintegral_zero] at h0; exact h0.congr fun n ↦ lintegral_indicator (hmeas n) f

private def awgnScaledPartition (α : ℝ) (P : Measure ℝ) (snr : ℝ) : ℝ≥0∞ :=
  ∫⁻ u, (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 (u - Real.sqrt snr * x) ^ α) ∂P) ^ (1 / α)
    ∂volume

private lemma measurable_awgnScaledIntegrand (P : Measure ℝ) [SFinite P] {α snr : ℝ} (hα : 0 ≤ α) :
    Measurable fun u : ℝ ↦
      (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 (u - Real.sqrt snr * x) ^ α) ∂P) ^ (1 / α) :=
  ((measurable_stdGaussian_rpow_uncurry (s := Real.sqrt snr) hα).lintegral_prod_left'
    (μ := P)).pow_const (1 / α)

private lemma ereal_exp_div_mul_awgnAlphaMI_eq_scaled (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) :
    EReal.exp ((((α - 1) / α : ℝ) : EReal) * (awgnAlphaMI α P snr : EReal)) =
      awgnScaledPartition α P snr := by
  have hsq : 0 < Real.sqrt snr := Real.sqrt_pos.mpr hsnr
  rw [ereal_exp_div_mul_awgnAlphaMI P hα0 hα1 hsnr]
  let G : ℝ → ℝ≥0∞ := fun u ↦
    (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 (u - Real.sqrt snr * x) ^ α) ∂P) ^ (1 / α)
  have hmG : Measurable G := measurable_awgnScaledIntegrand P hα0.le
  have hpt : ∀ y : ℝ,
      (∫⁻ x, ENNReal.ofReal
          ((Real.sqrt snr * gaussianPDFReal 0 1 (Real.sqrt snr * (y - x))) ^ α) ∂P) ^ (1 / α) =
        ENNReal.ofReal (Real.sqrt snr) * G (Real.sqrt snr • y) := fun y ↦ by
    have hinner : ∀ x : ℝ,
        ENNReal.ofReal ((Real.sqrt snr * gaussianPDFReal 0 1 (Real.sqrt snr * (y - x))) ^ α) =
          ENNReal.ofReal (Real.sqrt snr ^ α) *
            ENNReal.ofReal (gaussianPDFReal 0 1 (Real.sqrt snr * y - Real.sqrt snr * x) ^ α) :=
      fun x ↦ by rw [mul_sub, Real.mul_rpow hsq.le (gaussianPDFReal_nonneg 0 1 _),
        ENNReal.ofReal_mul (Real.rpow_nonneg hsq.le α)]
    simp_rw [hinner]
    rw [lintegral_const_mul _ (measurable_stdGaussian_rpow_left hα0.le),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hα0.le),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hsq α), ← Real.rpow_mul hsq.le,
      mul_one_div_cancel hα0.ne', Real.rpow_one]; rfl
  simp_rw [hpt]
  rw [lintegral_const_mul _ (f := fun y ↦ G (Real.sqrt snr • y))
      (hmG.comp (measurable_const_smul _)),
    ← lintegral_map (f := G) hmG (measurable_const_smul (Real.sqrt snr)),
    Measure.map_addHaar_smul volume hsq.ne', Module.finrank_self, pow_one,
    abs_of_pos (inv_pos.mpr hsq), lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul hsq.le, mul_inv_cancel₀ hsq.ne', ENNReal.ofReal_one, one_mul]; rfl

private lemma tendsto_awgnAlphaMI_of_tendsto_scaled (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hfin : ∀ᶠ snr in 𝓝[>] 0, awgnAlphaMI α P snr < ∞)
    (hZ : Tendsto (awgnScaledPartition α P) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (awgnAlphaMI α P) (𝓝[>] 0) (𝓝 0) := by
  have hev_eq : (awgnAlphaMI α P) =ᶠ[𝓝[>] 0]
      fun snr ↦ ENNReal.ofReal ((α / (α - 1)) * Real.log (awgnScaledPartition α P snr).toReal) := by
    filter_upwards [self_mem_nhdsWithin, hfin] with snr hsnr hmi_lt
    have hZ_eq := ereal_exp_div_mul_awgnAlphaMI_eq_scaled P hα0 hα1 hsnr
    rw [← EReal.coe_ennreal_toReal hmi_lt.ne, ← EReal.coe_mul, EReal.exp_coe] at hZ_eq
    rw [← hZ_eq, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp,
      show (α / (α - 1)) * (((α - 1) / α) * (awgnAlphaMI α P snr).toReal) =
        (awgnAlphaMI α P snr).toReal by field_simp [hα0.ne', sub_ne_zero.mpr hα1],
      ENNReal.ofReal_toReal hmi_lt.ne]
  rw [tendsto_congr' hev_eq, show (0 : ℝ≥0∞) = ENNReal.ofReal 0 by simp]
  exact ENNReal.tendsto_ofReal (by
    have hZ_log : Tendsto (fun snr ↦ Real.log (awgnScaledPartition α P snr).toReal) (𝓝[>] 0)
        (𝓝 (Real.log 1)) :=
      (ENNReal.toReal_one ▸ (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hZ).log one_ne_zero
    simpa using hZ_log.const_mul (α / (α - 1)))

/-- Unconditional right-continuity at $\mathrm{snr} = 0^+$ for subcritical orders
$\alpha \in (0, 1)$ (`ArXiv_Revision_v2.tex:1827-1847`). -/
theorem tendsto_awgnAlphaMI_nhdsGT_zero_of_lt_one (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (awgnAlphaMI α P) (𝓝[>] 0) (𝓝 0) := by
  have hZ_le1 : ∀ᶠ snr in 𝓝[>] 0, awgnScaledPartition α P snr ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with snr hsnr
    have hmi_lt := awgnAlphaMI_lt_top_of_hasTiltedOutputPDF P hα0 hα1.ne hsnr
      (hasTiltedOutputPDF_of_lt_one P hα0 hα1 hsnr)
    rw [← ereal_exp_div_mul_awgnAlphaMI_eq_scaled P hα0 hα1.ne hsnr,
      ← EReal.coe_ennreal_toReal hmi_lt.ne, ← EReal.coe_mul]
    exact (EReal.exp_monotone (EReal.coe_nonpos.mpr (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hα1.le) hα0.le)
      ENNReal.toReal_nonneg))).trans_eq EReal.exp_zero
  have hpt_liminf : ∀ u : ℝ, ENNReal.ofReal (gaussianPDFReal 0 1 u) ≤
      Filter.liminf (fun snr : ℝ ↦
        (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 (u - Real.sqrt snr * x) ^ α) ∂P) ^ (1 / α))
        (𝓝[>] 0) := fun u ↦ by
    have hinner : ENNReal.ofReal (gaussianPDFReal 0 1 u ^ α) ≤
        Filter.liminf (fun snr : ℝ ↦
          ∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 (u - Real.sqrt snr * x) ^ α) ∂P) (𝓝[>] 0) := by
      rw [← (by simp : ∫⁻ _ : ℝ, ENNReal.ofReal (gaussianPDFReal 0 1 u ^ α) ∂P =
        ENNReal.ofReal (gaussianPDFReal 0 1 u ^ α))]
      refine (lintegral_mono fun x ↦ ?_).trans (lintegral_liminf_le' (μ := P) (u := 𝓝[>] 0)
        fun snr ↦ (measurable_stdGaussian_rpow_left hα0.le).aemeasurable)
      have hc : Continuous fun snr : ℝ ↦
          ENNReal.ofReal (gaussianPDFReal 0 1 (u - Real.sqrt snr * x) ^ α) :=
        continuous_stdGaussian_rpow_of_continuous
          (continuous_const.sub (Real.continuous_sqrt.mul continuous_const)) hα0.le
      exact le_of_eq (by simpa using ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).liminf_eq.symm)
    refine ENNReal.le_of_forall_lt_one_mul_le fun a ha ↦ ?_
    have hφ_pos : 0 < gaussianPDFReal 0 1 u := gaussianPDFReal_pos 0 1 u one_ne_zero
    have ha_mul_lt : (a * ENNReal.ofReal (gaussianPDFReal 0 1 u)) ^ α <
        ENNReal.ofReal (gaussianPDFReal 0 1 u ^ α) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hα0.le, ENNReal.ofReal_rpow_of_nonneg hφ_pos.le hα0.le,
        mul_comm (a ^ α)]
      exact (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hφ_pos α)).ne'
        ENNReal.ofReal_ne_top (ENNReal.rpow_lt_one ha hα0)).trans_eq (mul_one _)
    have hev := eventually_lt_of_lt_liminf (ha_mul_lt.trans_le hinner)
    refine le_liminf_of_le (by isBoundedDefault) (hev.mono fun snr hsnr ↦ ?_)
    calc a * ENNReal.ofReal (gaussianPDFReal 0 1 u)
        = ((a * ENNReal.ofReal (gaussianPDFReal 0 1 u)) ^ α) ^ (1 / α) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hα0.ne', ENNReal.rpow_one]
      _ ≤ (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 (u - Real.sqrt snr * x) ^ α) ∂P) ^ (1 / α) :=
          ENNReal.rpow_le_rpow hsnr.le (one_div_nonneg.mpr hα0.le)
  have h1_le_liminf : 1 ≤ Filter.liminf (awgnScaledPartition α P) (𝓝[>] 0) := by
    rw [← lintegral_gaussianPDFReal_eq_one 0 one_ne_zero]
    exact (lintegral_mono hpt_liminf).trans (lintegral_liminf_le' (μ := volume)
      fun snr ↦ (measurable_awgnScaledIntegrand P hα0.le).aemeasurable)
  have hlimsup_le1 : Filter.limsup (awgnScaledPartition α P) (𝓝[>] 0) ≤ 1 :=
    (limsup_le_limsup hZ_le1).trans_eq (limsup_const (1 : ℝ≥0∞))
  exact tendsto_awgnAlphaMI_of_tendsto_scaled P hα0 hα1.ne
    ((eventually_mem_of_tendsto_nhdsWithin (a := 0) (f := id) tendsto_id).mono fun snr hsnr ↦
      awgnAlphaMI_lt_top_of_hasTiltedOutputPDF P hα0 hα1.ne hsnr
        (hasTiltedOutputPDF_of_lt_one P hα0 hα1 hsnr))
    (tendsto_of_liminf_eq_limsup
      (le_antisymm ((liminf_le_limsup (f := 𝓝[>] 0)).trans hlimsup_le1) h1_le_liminf)
      (le_antisymm hlimsup_le1 (h1_le_liminf.trans (liminf_le_limsup (f := 𝓝[>] 0)))))

private lemma stdGaussian_rpow_le_const (s u α : ℝ) (hα : 0 ≤ α) :
    ∀ x : ℝ, gaussianPDFReal 0 1 (u - s * x) ^ α ≤ (Real.sqrt (2 * Real.pi))⁻¹ ^ α := fun x ↦ by
  refine Real.rpow_le_rpow (gaussianPDFReal_nonneg 0 1 _) ?_ hα
  rw [show (1 : ℝ≥0) = (1 : ℝ).toNNReal by simp, gaussianPDFReal_toNNReal_of_pos one_pos,
    mul_one, sub_zero]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (u - s * x)]))

private lemma tendsto_awgnAlphaMI_nhdsGT_zero_of_one_lt (P : Measure ℝ) [IsProbabilityMeasure P]
    {α δ : ℝ} (hα : 1 < α) (hδ : 0 < δ) (hδ_fin : awgnAlphaMI α P δ < ∞) :
    Tendsto (awgnAlphaMI α P) (𝓝[>] 0) (𝓝 0) := by
  have hα0 : 0 < α := zero_lt_one.trans hα; have hp0 : 0 < 1 / α := one_div_pos.mpr hα0
  have hp1 : 1 / α ≤ 1 := div_le_one_of_le₀ hα.le hα0.le
  have hZ_ge1 : ∀ᶠ snr in 𝓝[>] 0, 1 ≤ awgnScaledPartition α P snr := by
    filter_upwards [self_mem_nhdsWithin] with snr hsnr
    rw [← ereal_exp_div_mul_awgnAlphaMI_eq_scaled P hα0 hα.ne' hsnr]
    exact EReal.exp_zero.symm.trans_le (EReal.exp_monotone (EReal.mul_nonneg
      (EReal.coe_nonneg.mpr (div_pos (sub_pos.mpr hα) hα0).le) (EReal.coe_ennreal_nonneg _)))
  have hZδ_lt : awgnScaledPartition α P δ < ∞ := by
    rw [← ereal_exp_div_mul_awgnAlphaMI_eq_scaled P hα0 hα.ne' hδ,
      ← EReal.coe_ennreal_toReal hδ_fin.ne, ← EReal.coe_mul, EReal.exp_coe]
    exact ENNReal.ofReal_lt_top
  let tailC : ℝ → ℝ → ℝ≥0∞ := fun snr M ↦ ∫⁻ u, (∫⁻ x in {x : ℝ | M < |x|},
    ENNReal.ofReal (gaussianPDFReal 0 1 (u - Real.sqrt snr * x) ^ α) ∂P) ^ (1 / α) ∂volume
  have htail_mono : ∀ {snr : ℝ} (M : ℝ), 0 < snr → snr ≤ δ → tailC snr M ≤ tailC δ M :=
    fun {snr} M hsnr hle ↦ by
      let Ac : Set ℝ := {x : ℝ | M < |x|}
      by_cases hP0 : P Ac = 0
      · dsimp [tailC]; simp [Ac, Measure.restrict_eq_zero.mpr hP0]
      · have hPtop : P Ac ≠ ∞ := measure_ne_top P Ac
        let PM : Measure ℝ := (P Ac)⁻¹ • P.restrict Ac
        let _ : IsProbabilityMeasure PM :=
          ⟨by simp [PM, smul_apply, ENNReal.inv_mul_cancel hP0 hPtop]⟩
        have hres : P.restrict Ac = (P Ac) • PM := by
          ext s _; simp [PM, smul_apply, ← mul_assoc, ENNReal.mul_inv_cancel hP0 hPtop]
        have hC_eq : ∀ s > 0, tailC s M = (P Ac) ^ (1 / α) * awgnScaledPartition α PM s :=
          fun s _ ↦ by
            dsimp [tailC, awgnScaledPartition]
            rw [← lintegral_const_mul _ (measurable_awgnScaledIntegrand PM hα0.le)]
            refine lintegral_congr fun u ↦ ?_
            change (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 (u - Real.sqrt s * x) ^ α)
              ∂P.restrict Ac) ^ (1 / α) = _
            rw [hres, lintegral_smul_measure, smul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        rw [hC_eq snr hsnr, hC_eq δ hδ,
          ← ereal_exp_div_mul_awgnAlphaMI_eq_scaled PM hα0 hα.ne' hsnr,
          ← ereal_exp_div_mul_awgnAlphaMI_eq_scaled PM hα0 hα.ne' hδ]
        exact mul_le_mul_of_nonneg_left (EReal.exp_monotone (mul_le_mul_of_nonneg_left
          (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (awgnAlphaMI_mono_snr PM hsnr hle))
          (EReal.coe_nonneg.mpr (div_pos (sub_pos.mpr hα) hα0).le))) zero_le
  have htrunc_ls : ∀ M : ℝ, 0 ≤ M →
      Filter.limsup (awgnScaledPartition α P) (𝓝[>] 0) ≤ 1 + tailC δ M := fun M hM ↦ by
    let A : Set ℝ := {x : ℝ | |x| ≤ M}
    have hA : MeasurableSet A := measurableSet_le measurable_norm measurable_const
    let FA : ℝ → ℝ → ℝ≥0∞ := fun snr u ↦
      (∫⁻ x in A, ENNReal.ofReal (gaussianPDFReal 0 1 (u - Real.sqrt snr * x) ^ α) ∂P) ^ (1 / α)
    let b : ℝ → ℝ := fun u ↦
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (δ * M ^ 2 / 2)) * Real.exp (-u ^ 2 / 4)
    have hFA_m : ∀ snr : ℝ, Measurable (FA snr) := fun _ ↦
      measurable_awgnScaledIntegrand (P.restrict A) hα0.le
    have hZA_lim : Tendsto (fun snr ↦ ∫⁻ u, FA snr u ∂volume) (𝓝[>] 0)
        (𝓝 (∫⁻ u, ENNReal.ofReal (gaussianPDFReal 0 1 u) * (P A) ^ (1 / α) ∂volume)) := by
      refine tendsto_lintegral_filter_of_dominated_convergence (fun u ↦ ENNReal.ofReal (b u))
        (Eventually.of_forall hFA_m) ?_ ?_ (ae_of_all _ fun u ↦ ?_)
      · filter_upwards [Ioc_mem_nhdsGT hδ] with snr hsnr; refine ae_of_all _ fun u ↦ ?_
        have hb_pos : 0 < b u := by dsimp [b]; positivity
        have h1 : ∫⁻ x in A, ENNReal.ofReal (gaussianPDFReal 0 1 (u - Real.sqrt snr * x) ^ α) ∂P ≤
            ENNReal.ofReal (b u ^ α) :=
          ((lintegral_mono_ae ((ae_restrict_mem hA).mono fun x hx ↦ ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow (gaussianPDFReal_nonneg 0 1 _) (by
              rw [show (1 : ℝ≥0) = (1 : ℝ).toNNReal by simp,
                gaussianPDFReal_toNNReal_of_pos one_pos, mul_one, sub_zero]
              dsimp [b]; rw [mul_assoc, ← Real.exp_add]
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have hx2 : x ^ 2 ≤ M ^ 2 := by
                simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_nonneg hM]; exact hx : |x| ≤ |M|)
              have hsq1 : (Real.sqrt snr * x) ^ 2 ≤ δ * M ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hsnr.1.le]
                exact mul_le_mul hsnr.2 hx2 (sq_nonneg x) hδ.le
              nlinarith [sq_nonneg (u / 2 - Real.sqrt snr * x)]) hα0.le))).trans_eq
            (setLIntegral_const A _)).trans (mul_le_of_le_one_right zero_le prob_le_one)
        exact (ENNReal.rpow_le_rpow h1 hp0.le).trans_eq (by
          rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hb_pos α),
            ← Real.rpow_mul hb_pos.le, mul_one_div_cancel hα0.ne', Real.rpow_one])
      · have hint : Integrable (fun u : ℝ ↦
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (δ * M ^ 2 / 2)) *
              Real.exp (-(1 / 4) * u ^ 2)) volume :=
          (integrable_exp_neg_mul_sq (by positivity)).const_mul _
        have heq : (fun u ↦ ENNReal.ofReal (b u)) = fun u ↦ ENNReal.ofReal
            (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (δ * M ^ 2 / 2)) *
              Real.exp (-(1 / 4) * u ^ 2)) := by ext u; dsimp [b]; ring_nf
        rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]
        exact ENNReal.ofReal_ne_top
      · have hinner_lim : Tendsto (fun snr : ℝ ↦
            ∫⁻ x in A, ENNReal.ofReal (gaussianPDFReal 0 1 (u - Real.sqrt snr * x) ^ α) ∂P)
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal (gaussianPDFReal 0 1 u ^ α) * P A)) := by
          rw [← setLIntegral_const A (ENNReal.ofReal (gaussianPDFReal 0 1 u ^ α))]
          refine tendsto_lintegral_filter_of_dominated_convergence
            (fun _ ↦ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ α))
            (Eventually.of_forall fun _ ↦ measurable_stdGaussian_rpow_left hα0.le)
            (Eventually.of_forall fun snr ↦ ae_of_all _ fun x ↦
              ENNReal.ofReal_le_ofReal (stdGaussian_rpow_le_const (Real.sqrt snr) u α hα0.le x))
            (by rw [lintegral_const, Measure.restrict_apply_univ]
                exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
            (ae_of_all _ fun x ↦ by
              simpa using ((continuous_stdGaussian_rpow_of_continuous (continuous_const.sub
                (Real.continuous_sqrt.mul continuous_const)) hα0.le).tendsto 0).mono_left
                  nhdsWithin_le_nhds)
        refine ((ENNReal.continuous_rpow_const.tendsto _).comp hinner_lim).congr'
          (Eventually.of_forall fun _ ↦ rfl) |>.trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (gaussianPDFReal_nonneg 0 1 u) α) hp0.le,
          ← Real.rpow_mul (gaussianPDFReal_nonneg 0 1 u), mul_one_div_cancel hα0.ne', Real.rpow_one]
    have hsplit : ∀ᶠ snr in 𝓝[>] 0,
        awgnScaledPartition α P snr ≤ (∫⁻ u, FA snr u ∂volume) + tailC δ M := by
      filter_upwards [Ioc_mem_nhdsGT hδ] with snr ⟨hsnr, hle⟩
      refine ((lintegral_mono fun u ↦ ?_).trans_eq (lintegral_add_left (hFA_m snr) _)).trans
        (add_le_add le_rfl (htail_mono M hsnr hle))
      rw [← lintegral_add_compl _ hA, show Aᶜ = {x : ℝ | M < |x|} by ext x; simp [A]]
      exact ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1
    have hlim_val : ∫⁻ u, ENNReal.ofReal (gaussianPDFReal 0 1 u) * (P A) ^ (1 / α) ∂volume ≤ 1 := by
      have hm1 : Measurable fun u : ℝ ↦ ENNReal.ofReal (gaussianPDFReal 0 1 u) := by
        simpa using (continuous_stdGaussian_rpow_of_continuous continuous_id zero_le_one).measurable
      rw [lintegral_mul_const _ hm1, lintegral_gaussianPDFReal_eq_one 0 one_ne_zero, one_mul]
      exact (ENNReal.rpow_le_rpow (prob_le_one (μ := P)) hp0.le).trans_eq (ENNReal.one_rpow _)
    exact (limsup_le_limsup hsplit).trans
      (((hZA_lim.add tendsto_const_nhds).limsup_eq).trans_le (add_le_add hlim_val le_rfl))
  have htail_zero : Tendsto (fun n : ℕ ↦ tailC δ (n : ℝ)) atTop (𝓝 0) := by
    let F : ℕ → ℝ → ℝ≥0∞ := fun n u ↦ (∫⁻ x in {x : ℝ | (n : ℝ) < |x|},
      ENNReal.ofReal (gaussianPDFReal 0 1 (u - Real.sqrt δ * x) ^ α) ∂P) ^ (1 / α)
    let B : ℝ → ℝ≥0∞ := fun u ↦
      (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 (u - Real.sqrt δ * x) ^ α) ∂P) ^ (1 / α)
    have hlim0 : Tendsto (fun n ↦ ∫⁻ u, F n u ∂volume) atTop (𝓝 (∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂volume)) :=
      tendsto_lintegral_of_dominated_convergence B
        (fun n ↦ measurable_awgnScaledIntegrand (P.restrict {x : ℝ | (n : ℝ) < |x|}) hα0.le)
        (fun _ ↦ ae_of_all _ fun u ↦ ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) hp0.le)
        hZδ_lt.ne (ae_of_all _ fun u ↦ by
          have hfin_u :
              ∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 (u - Real.sqrt δ * x) ^ α) ∂P ≠ ∞ :=
            ((lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
              (stdGaussian_rpow_le_const (Real.sqrt δ) u α hα0.le x)).trans_lt
                (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top)).ne
          have hinner0 := tendsto_setLIntegral_abs_gt_atTop P
            (measurable_stdGaussian_rpow_left (s := Real.sqrt δ) (u := u) hα0.le) hfin_u
          have hpow0 := ((ENNReal.continuous_rpow_const (y := 1 / α)).tendsto 0).comp hinner0
          rw [Function.comp_def, ENNReal.zero_rpow_of_pos hp0] at hpow0
          exact hpow0)
    rw [lintegral_zero] at hlim0
    exact hlim0
  have hls1 : Filter.limsup (awgnScaledPartition α P) (𝓝[>] 0) ≤ 1 :=
    ge_of_tendsto' ((tendsto_const_nhds.add htail_zero).trans_eq (by rw [add_zero]))
      fun n ↦ htrunc_ls (n : ℝ) (Nat.cast_nonneg n)
  have h1li : 1 ≤ Filter.liminf (awgnScaledPartition α P) (𝓝[>] 0) :=
    liminf_const (f := 𝓝[>] (0 : ℝ)) (1 : ℝ≥0∞) ▸ liminf_le_liminf hZ_ge1
  exact tendsto_awgnAlphaMI_of_tendsto_scaled P hα0 hα.ne'
    (eventually_of_mem (Ioc_mem_nhdsGT hδ)
      fun _ h ↦ (awgnAlphaMI_mono_snr P h.1 h.2).trans_lt hδ_fin)
    (tendsto_of_liminf_eq_limsup
      (le_antisymm ((liminf_le_limsup (f := 𝓝[>] 0)).trans hls1) h1li)
      (le_antisymm hls1 (h1li.trans (liminf_le_limsup (f := 𝓝[>] 0)))))

/-- Pointwise KL-divergence comparison for positive probability densities satisfying `c * h ≤ f`
everywhere on `ℝ`. -/
theorem klDiv_withDensity_le_add_of_mul_le {g f h : ℝ → ℝ} (hg : Measurable g)
    (hf : Measurable f) (hh : Measurable h) (hg0 : ∀ y, 0 < g y) (hf0 : ∀ y, 0 < f y)
    (hh0 : ∀ y, 0 < h y) (hg1 : ∫⁻ y, ENNReal.ofReal (g y) ∂volume = 1)
    (hf1 : ∫⁻ y, ENNReal.ofReal (f y) ∂volume = 1)
    (hh1 : ∫⁻ y, ENNReal.ofReal (h y) ∂volume = 1) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hle : ∀ y, c * h y ≤ f y) :
    klDiv (volume.withDensity fun y ↦ ENNReal.ofReal (g y))
        (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) ≤
      klDiv (volume.withDensity fun y ↦ ENNReal.ofReal (g y))
          (volume.withDensity fun y ↦ ENNReal.ofReal (h y)) +
        ENNReal.ofReal (-Real.log c) := by
  let _ : IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hg1]⟩
  have hkl_eq : ∀ (q : ℝ → ℝ), Measurable q → (∀ y, 0 < q y) →
      ∫⁻ y, ENNReal.ofReal (q y) ∂volume = 1 →
      klDiv (volume.withDensity fun y ↦ ENNReal.ofReal (g y))
          (volume.withDensity fun y ↦ ENNReal.ofReal (q y)) =
        ∫⁻ y, ENNReal.ofReal (q y * klFun (g y / q y)) ∂volume := fun q hq hq0 hq1 ↦ by
    let μq : Measure ℝ := volume.withDensity fun y ↦ ENNReal.ofReal (q y)
    let _ : IsProbabilityMeasure μq :=
      ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hq1]⟩
    have hmq := hq.ennreal_ofReal
    have hm_div : Measurable (fun y ↦ ENNReal.ofReal (g y / q y)) :=
      ENNReal.measurable_ofReal.comp (hg.div hq)
    have hdiv_eq : (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) =
        μq.withDensity (fun y ↦ ENNReal.ofReal (g y / q y)) := by
      dsimp [μq]; rw [← withDensity_mul volume hmq hm_div]; congr 1; ext y
      change ENNReal.ofReal (g y) = ENNReal.ofReal (q y) * ENNReal.ofReal (g y / q y)
      rw [← ENNReal.ofReal_mul (hq0 y).le, mul_div_cancel₀ _ (hq0 y).ne']
    have hac : (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) ≪ μq :=
      hdiv_eq ▸ withDensity_absolutelyContinuous _ _
    have hrn := hdiv_eq ▸ Measure.rnDeriv_withDensity μq hm_div
    have hm_kl : Measurable (fun y ↦ ENNReal.ofReal (klFun (g y / q y))) :=
      ENNReal.measurable_ofReal.comp (measurable_klFun.comp (hg.div hq))
    change klDiv (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) μq = _
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    have hcongr : ∫⁻ x, ENNReal.ofReal
        (klFun ((volume.withDensity fun y ↦ ENNReal.ofReal (g y)).rnDeriv μq x).toReal) ∂μq =
        ∫⁻ y, ENNReal.ofReal (klFun (g y / q y)) ∂μq :=
      lintegral_congr_ae (hrn.mono fun y hy ↦ by
        dsimp only; rw [hy, ENNReal.toReal_ofReal (div_nonneg (hg0 y).le (hq0 y).le)])
    rw [hcongr]
    dsimp only [μq]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hmq.aemeasurable hm_kl.aemeasurable]
    exact lintegral_congr fun y ↦ (ENNReal.ofReal_mul (hq0 y).le).symm
  rw [hkl_eq f hf hf0 hf1, hkl_eq h hh hh0 hh1]
  have hnlog : 0 ≤ -Real.log c := neg_nonneg.mpr (Real.log_nonpos hc0.le hc1)
  refine (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp ?_
  have hlhs : (∫⁻ y, ENNReal.ofReal (f y * klFun (g y / f y)) ∂volume) + 1 =
      ∫⁻ y, (ENNReal.ofReal (f y * klFun (g y / f y)) + ENNReal.ofReal (h y)) ∂volume := by
    rw [lintegral_add_right _ hh.ennreal_ofReal, hh1]
  have hrhs : (∫⁻ y, ENNReal.ofReal (h y * klFun (g y / h y)) ∂volume) +
        ENNReal.ofReal (-Real.log c) + 1 =
      ∫⁻ y, (ENNReal.ofReal (h y * klFun (g y / h y)) +
        ENNReal.ofReal (-Real.log c * g y) + ENNReal.ofReal (f y)) ∂volume := by
    rw [lintegral_add_right _ hf.ennreal_ofReal,
      lintegral_add_right _ (hg.const_mul _).ennreal_ofReal, hf1]
    congr 2; simp_rw [ENNReal.ofReal_mul hnlog]
    rw [lintegral_const_mul _ hg.ennreal_ofReal, hg1, mul_one]
  rw [hlhs, hrhs]; refine lintegral_mono fun y ↦ ?_
  have hkf := mul_nonneg (hf0 y).le (klFun_nonneg (div_nonneg (hg0 y).le (hf0 y).le))
  have hkh := mul_nonneg (hh0 y).le (klFun_nonneg (div_nonneg (hg0 y).le (hh0 y).le))
  rw [← ENNReal.ofReal_add hkf (hh0 y).le, ← ENNReal.ofReal_add hkh (mul_nonneg hnlog (hg0 y).le),
    ← ENNReal.ofReal_add (add_nonneg hkh (mul_nonneg hnlog (hg0 y).le)) (hf0 y).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [klFun_apply, klFun_apply, Real.log_div (hg0 y).ne' (hf0 y).ne',
    Real.log_div (hg0 y).ne' (hh0 y).ne']
  have hlog_le : Real.log c + Real.log (h y) ≤ Real.log (f y) :=
    (Real.log_mul hc0.ne' (hh0 y).ne').symm.trans_le (Real.log_le_log (mul_pos hc0 (hh0 y)) (hle y))
  have hcancel : ∀ q > 0, q * (g y / q * (Real.log (g y) - Real.log q) + 1 - g y / q) =
      g y * (Real.log (g y) - Real.log q) + q - g y := fun q hq ↦ by field_simp [hq.ne']
  rw [hcancel (f y) (hf0 y), hcancel (h y) (hh0 y)]; nlinarith [hg0 y]

/-- Integrated KL-divergence representation of Shannon mutual information
$I_1(P; s) = \int D_{\mathrm{KL}}(\mathcal{N}(x, s^{-1}) \,\|\, P_{\mathsf{Y}})\,dP(x)$. -/
theorem awgnAlphaMI_one_eq_lintegral_klDiv (P : Measure ℝ) [IsProbabilityMeasure P] (s : ℝ) :
    awgnAlphaMI 1 P s = ∫⁻ x, klDiv (awgnKernel s x) (awgnKernel s ∘ₘ P) ∂P := by
  rw [awgnAlphaMI_def, ENNReal.ofReal_one, sibsonMutualInfo_one_eq_klDiv,
    ← Measure.compProd_const, TauCeti.klDiv_compProd_right]; rfl

/-- Variational KL-divergence upper bound for Shannon mutual information against an arbitrary
auxiliary probability measure `Q`:
$I_1(\mu; s) \le \int D_{\mathrm{KL}}(\mathcal{N}(x, s^{-1}) \,\|\, Q)\,d\mu(x)$. -/
theorem awgnAlphaMI_one_le_lintegral_klDiv (μ Q : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure Q] (s : ℝ) :
    awgnAlphaMI 1 μ s ≤ ∫⁻ x, klDiv (awgnKernel s x) Q ∂μ := by
  rw [awgnAlphaMI_def, ENNReal.ofReal_one, sibsonMutualInfo_one_eq_klDiv]
  calc klDiv (μ ⊗ₘ awgnKernel s) (μ.prod (awgnKernel s ∘ₘ μ))
      ≤ klDiv (awgnKernel s ∘ₘ μ) Q + klDiv (μ ⊗ₘ awgnKernel s) (μ.prod (awgnKernel s ∘ₘ μ)) :=
        le_add_self
    _ = klDiv (μ ⊗ₘ awgnKernel s) (μ.prod Q) := (klDiv_compProd_prod_eq_add μ (awgnKernel s) Q).symm
    _ = ∫⁻ x, klDiv (awgnKernel s x) Q ∂μ := by
        rw [← Measure.compProd_const, TauCeti.klDiv_compProd_right]; rfl

/-- Quadratic Shannon mutual information upper bound
$I_1(P; \mathrm{snr}) \le \mathrm{snr}\,M^2 / 2$ for inputs supported in $[-M, M]$. -/
theorem awgnAlphaMI_one_le_of_bounded (P : Measure ℝ) [IsProbabilityMeasure P]
    {snr M : ℝ} (hsnr : 0 < snr) (hM : 0 ≤ M) (hae : ∀ᵐ x ∂P, |x| ≤ M) :
    awgnAlphaMI 1 P snr ≤ ENNReal.ofReal (snr * M ^ 2 / 2) := by
  let v : ℝ≥0 := Real.toNNReal snr⁻¹
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr (inv_pos.mpr hsnr)).ne'
  refine (awgnAlphaMI_one_le_lintegral_klDiv P (gaussianReal 0 v) snr).trans
    ((lintegral_mono_ae (hae.mono fun x hx ↦ ?_)).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one]))
  rw [awgnKernel_of_pos hsnr, klDiv_gaussianReal_same_var x 0 hv, sub_zero,
    Real.coe_toNNReal _ (inv_pos.mpr hsnr).le,
    show x ^ 2 / (2 * snr⁻¹) = snr * x ^ 2 / 2 by field_simp [hsnr.ne']]
  exact ENNReal.ofReal_le_ofReal (by
    have hx2 : x ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM]); nlinarith)

private lemma binaryEntropy_le_four_sqrt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 2⁻¹) :
    -(1 - p) * Real.log (1 - p) + (-p * Real.log p) ≤ 4 * Real.sqrt p := by
  have hq0 : 0 < 1 - p := by linarith
  have h1 : -(1 - p) * Real.log (1 - p) ≤ 2 * Real.sqrt p := by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hq0); rw [Real.log_inv] at hlog
    have hmul : -(1 - p) * Real.log (1 - p) ≤ p := by
      have := mul_le_mul_of_nonneg_left (show -Real.log (1 - p) ≤ p / (1 - p) by
        linarith [show (1 - p)⁻¹ - 1 = p / (1 - p) by field_simp [hq0.ne']; ring]) hq0.le
      linarith [mul_div_cancel₀ p hq0.ne']
    nlinarith [Real.mul_self_sqrt hp0.le, Real.sqrt_le_one.mpr (by linarith : p ≤ 1),
      Real.sqrt_pos.mpr hp0]
  have h2 : -p * Real.log p ≤ 2 * Real.sqrt p := by
    have hrt : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
    have hlog_rt := Real.log_le_sub_one_of_pos (inv_pos.mpr hrt); rw [Real.log_inv] at hlog_rt
    have hlog_p : -Real.log p ≤ 2 * (Real.sqrt p)⁻¹ := by
      conv_lhs => rw [← Real.sq_sqrt hp0.le]
      rw [Real.log_pow, Nat.cast_ofNat]; linarith
    calc -p * Real.log p = p * (-Real.log p) := by ring
      _ ≤ p * (2 * (Real.sqrt p)⁻¹) := mul_le_mul_of_nonneg_left hlog_p hp0.le
      _ = 2 * Real.sqrt p := by
          conv_lhs => arg 1; rw [← Real.mul_self_sqrt hp0.le]
          field_simp [hrt.ne']
  linarith

/-- Conditional Shannon KL bound on a positive-measure subset `S` with conditional probability
measure `Q`:
$\int_S D_{\mathrm{KL}}(\mathcal{N}(x, \mathrm{snr}^{-1}) \,\|\, P_{\mathsf{Y}})\,dP(x) \le
P(S)\, I_1(Q; \mathrm{snr}) - P(S)\log P(S)$. -/
theorem awgn_one_cond_part_le (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {S : Set ℝ} {snr : ℝ} (hsnr : 0 < snr) (hS0 : P S ≠ 0)
    (hres : P.restrict S = (P S) • Q)
    (hcy : ∀ y, (P S).toReal * awgnOutputPDF Q snr y ≤ awgnOutputPDF P snr y) :
    ∫⁻ x in S, klDiv (awgnKernel snr x) (awgnKernel snr ∘ₘ P) ∂P ≤
      (P S) * awgnAlphaMI 1 Q snr + (P S) * ENNReal.ofReal (-Real.log (P S).toReal) := by
  have hS_pos : 0 < (P S).toReal := ENNReal.toReal_pos hS0 (measure_ne_top P S)
  have hS_le1 : (P S).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hv : (Real.toNNReal snr⁻¹) ≠ 0 := (Real.toNNReal_pos.mpr (inv_pos.mpr hsnr)).ne'
  have h1_out : ∀ (R : Measure ℝ) [IsProbabilityMeasure R],
      ∫⁻ y, ENNReal.ofReal (awgnOutputPDF R snr y) ∂volume = 1 := fun R _ ↦ by
    rw [funext (awgnOutputPDF_def R snr), ← ofReal_integral_eq_lintegral_ofReal
      (integrable_gaussianSmoothedPDF R (inv_pos.mpr hsnr))
      (ae_of_all _ fun y ↦ (gaussianSmoothedPDF_pos R (inv_pos.mpr hsnr) y).le),
      integral_gaussianSmoothedPDF_eq_one R (inv_pos.mpr hsnr), ENNReal.ofReal_one]
  have hkl : ∀ x, klDiv (awgnKernel snr x) (awgnKernel snr ∘ₘ P) ≤
      klDiv (awgnKernel snr x) (awgnKernel snr ∘ₘ Q) + ENNReal.ofReal (-Real.log (P S).toReal) :=
    fun x ↦ by
      rw [awgnKernel_of_pos hsnr, gaussianReal_of_var_ne_zero x hv, gaussianPDF_def,
        awgnKernel_comp_eq_withDensity P hsnr, awgnKernel_comp_eq_withDensity Q hsnr]
      exact klDiv_withDensity_le_add_of_mul_le (by simp only [gaussianPDFReal_def]; fun_prop)
        (continuous_awgnOutputPDF_of_pos P hsnr).measurable
        (continuous_awgnOutputPDF_of_pos Q hsnr).measurable (fun y ↦ gaussianPDFReal_pos x _ y hv)
        (awgnOutputPDF_pos_of_pos P hsnr) (awgnOutputPDF_pos_of_pos Q hsnr)
        (lintegral_gaussianPDFReal_eq_one x hv) (h1_out P) (h1_out Q) hS_pos hS_le1 hcy
  have hleS := lintegral_mono (μ := P.restrict S) hkl
  rw [lintegral_add_right _ measurable_const,
    show ∫⁻ _ in S, ENNReal.ofReal (-Real.log (P S).toReal) ∂P =
      (P S) * ENNReal.ofReal (-Real.log (P S).toReal) by rw [setLIntegral_const, mul_comm]] at hleS
  change ∫⁻ a, klDiv (awgnKernel snr a) (awgnKernel snr ∘ₘ P) ∂P.restrict S ≤
    (∫⁻ a, klDiv (awgnKernel snr a) (awgnKernel snr ∘ₘ Q) ∂P.restrict S) +
      P S * ENNReal.ofReal (-Real.log (P S).toReal) at hleS
  rw [hres, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
    ← awgnAlphaMI_one_eq_lintegral_klDiv Q snr] at hleS
  have hlhs : ∫⁻ x in S, klDiv (awgnKernel snr x) (awgnKernel snr ∘ₘ P) ∂P =
      (P S) * ∫⁻ x, klDiv (awgnKernel snr x) (awgnKernel snr ∘ₘ P) ∂Q := by
    rw [hres, lintegral_smul_measure, smul_eq_mul]
  exact hlhs.trans_le hleS

private lemma tendsto_awgnAlphaMI_one_nhdsGT_zero (P : Measure ℝ) [IsProbabilityMeasure P]
    {δ : ℝ} (hδ : 0 < δ) (hδ_fin : awgnAlphaMI 1 P δ < ∞) :
    Tendsto (awgnAlphaMI 1 P) (𝓝[>] 0) (𝓝 0) := by
  let err : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (4 * Real.sqrt (P {x : ℝ | (n : ℝ) < |x|}).toReal) +
    ∫⁻ x in {x : ℝ | (n : ℝ) < |x|}, klDiv (awgnKernel δ x) (awgnKernel δ ∘ₘ P) ∂P
  have hAc_t : Tendsto (fun n : ℕ ↦ P {x : ℝ | (n : ℝ) < |x|}) atTop (𝓝 0) := by
    simpa using tendsto_setLIntegral_abs_gt_atTop P (f := 1) measurable_const (by simp)
  have herr0 : Tendsto err atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (4 * Real.sqrt (P {x | (n : ℝ) < |x|}).toReal))
        atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (((Real.continuous_sqrt.tendsto 0).comp
        (ENNReal.toReal_zero ▸
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hAc_t)).const_mul 4)
    have h2 := tendsto_setLIntegral_abs_gt_atTop P (ProbabilityTheory.Kernel.measurable_klDiv
      (κ := awgnKernel δ) (η := Kernel.const ℝ (awgnKernel δ ∘ₘ P)))
      (awgnAlphaMI_one_eq_lintegral_klDiv P δ ▸ hδ_fin.ne)
    simpa [err] using h1.add h2
  have hlimsup_le : ∀ᶠ n : ℕ in atTop, Filter.limsup (awgnAlphaMI 1 P) (𝓝[>] 0) ≤ err n := by
    filter_upwards [(tendsto_order.mp hAc_t).2 (2⁻¹ : ℝ≥0∞) (by norm_num)] with n hn_lt
    let A : Set ℝ := {x : ℝ | |x| ≤ (n : ℝ)}; let Ac : Set ℝ := {x : ℝ | (n : ℝ) < |x|}
    have hA : MeasurableSet A := measurableSet_le measurable_norm measurable_const
    have hAc_eq : Aᶜ = Ac := by ext x; simp [A, Ac]
    have hquad0 : Tendsto (fun snr : ℝ ↦ ENNReal.ofReal (snr * (n : ℝ) ^ 2 / 2))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (((continuous_id.mul continuous_const).div_const 2).tendsto
        0 |>.mono_left nhdsWithin_le_nhds)
    by_cases hPAc0 : P Ac = 0
    · have hbd : ∀ᶠ snr in 𝓝[>] 0, awgnAlphaMI 1 P snr ≤ ENNReal.ofReal (snr * (n : ℝ) ^ 2 / 2) :=
        eventually_mem_nhdsWithin.mono fun snr hsnr ↦
          awgnAlphaMI_one_le_of_bounded P hsnr (Nat.cast_nonneg n)
            (ae_iff.mpr (by simpa [A, Ac] using hPAc0))
      exact ((limsup_le_limsup hbd).trans_eq hquad0.limsup_eq).trans zero_le
    · have hp_lt : (P Ac).toReal < 2⁻¹ := by
        simpa using (ENNReal.toReal_lt_toReal (measure_ne_top P Ac) (by norm_num)).mpr hn_lt
      have hp_pos : 0 < (P Ac).toReal := ENNReal.toReal_pos hPAc0 (measure_ne_top P Ac)
      have hPA_eq : (P A).toReal = 1 - (P Ac).toReal := by
        have htr := congrArg ENNReal.toReal (show P A + P Ac = 1 by
          rw [← hAc_eq, measure_add_measure_compl hA, measure_univ])
        rw [ENNReal.toReal_add (measure_ne_top P A) (measure_ne_top P Ac),
          ENNReal.toReal_one] at htr; linarith
      have hPA0 : P A ≠ 0 := fun h0 ↦ by simp [h0] at hPA_eq; linarith
      let P₀ : Measure ℝ := (P A)⁻¹ • P.restrict A
      let P₁ : Measure ℝ := (P Ac)⁻¹ • P.restrict Ac
      let _ : IsProbabilityMeasure P₀ :=
        ⟨by simp [P₀, smul_apply, ENNReal.inv_mul_cancel hPA0 (measure_ne_top P A)]⟩
      let _ : IsProbabilityMeasure P₁ :=
        ⟨by simp [P₁, smul_apply, ENNReal.inv_mul_cancel hPAc0 (measure_ne_top P Ac)]⟩
      have hres0 : P.restrict A = (P A) • P₀ := by
        ext s _; simp [P₀, smul_apply, ← mul_assoc,
          ENNReal.mul_inv_cancel hPA0 (measure_ne_top P A)]
      have hres1 : P.restrict Ac = (P Ac) • P₁ := by
        ext s _; simp [P₁, smul_apply, ← mul_assoc,
          ENNReal.mul_inv_cancel hPAc0 (measure_ne_top P Ac)]
      have hP_decomp : P = (P A) • P₀ + (P Ac) • P₁ := by
        rw [← hres0, ← hres1, ← hAc_eq, Measure.restrict_add_restrict_compl hA]
      have hbin_le : (P A) * ENNReal.ofReal (-Real.log (P A).toReal) +
          (P Ac) * ENNReal.ofReal (-Real.log (P Ac).toReal) ≤
            ENNReal.ofReal (4 * Real.sqrt (P Ac).toReal) := by
        have h1 : P A * ENNReal.ofReal (-Real.log (P A).toReal) =
            ENNReal.ofReal ((P A).toReal * (-Real.log (P A).toReal)) := by
          conv_lhs => arg 1; rw [← ENNReal.ofReal_toReal (measure_ne_top P A)]
          rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        have h2 : P Ac * ENNReal.ofReal (-Real.log (P Ac).toReal) =
            ENNReal.ofReal ((P Ac).toReal * (-Real.log (P Ac).toReal)) := by
          conv_lhs => arg 1; rw [← ENNReal.ofReal_toReal (measure_ne_top P Ac)]
          rw [← ENNReal.ofReal_mul hp_pos.le]
        rw [h1, h2, ← ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg
          (neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg
            (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one))))
          (mul_nonneg hp_pos.le (neg_nonneg.mpr (Real.log_nonpos hp_pos.le (by linarith)))),
          hPA_eq]
        exact ENNReal.ofReal_le_ofReal
          (by linarith [binaryEntropy_le_four_sqrt hp_pos hp_lt])
      have hev_bound : ∀ᶠ snr in 𝓝[>] 0,
          awgnAlphaMI 1 P snr ≤ ENNReal.ofReal (snr * (n : ℝ) ^ 2 / 2) + err n := by
        filter_upwards [Ioc_mem_nhdsGT hδ] with snr ⟨hsnr, hle⟩
        have hpdf_d : ∀ y : ℝ, awgnOutputPDF P snr y =
            (P A).toReal * awgnOutputPDF P₀ snr y + (P Ac).toReal * awgnOutputPDF P₁ snr y :=
          fun y ↦ by
            simp only [awgnOutputPDF_def, gaussianSmoothedPDF_def]; conv_lhs => rw [hP_decomp]
            rw [integral_add_measure
              ((integrable_gaussianPDFReal_left P₀ (inv_pos.mpr hsnr) y).smul_measure
                (measure_ne_top P A))
              ((integrable_gaussianPDFReal_left P₁ (inv_pos.mpr hsnr) y).smul_measure
                (measure_ne_top P Ac)),
              integral_smul_measure (c := P A), integral_smul_measure (c := P Ac),
              smul_eq_mul, smul_eq_mul]
        have hpart0 : ∫⁻ x in A, klDiv (awgnKernel snr x) (awgnKernel snr ∘ₘ P) ∂P ≤
            ENNReal.ofReal (snr * (n : ℝ) ^ 2 / 2) +
              (P A) * ENNReal.ofReal (-Real.log (P A).toReal) := by
          have h1 := awgn_one_cond_part_le P P₀ hsnr hPA0 hres0 fun y ↦ by
            rw [hpdf_d y]; linarith [mul_nonneg hp_pos.le (awgnOutputPDF_pos_of_pos P₁ hsnr y).le]
          have hP0_ae : ∀ᵐ x ∂P₀, |x| ≤ (n : ℝ) := by
            rw [ae_iff]; simp only [P₀, smul_apply, smul_eq_mul, mul_eq_zero]
            exact Or.inr (by change (P.restrict A) Aᶜ = 0; rw [Measure.restrict_apply hA.compl,
              compl_inter_self, measure_empty])
          exact h1.trans (add_le_add ((mul_le_mul_of_nonneg_left
            (awgnAlphaMI_one_le_of_bounded P₀ hsnr (Nat.cast_nonneg n) hP0_ae) zero_le).trans
            (mul_le_of_le_one_left zero_le prob_le_one)) le_rfl)
        have hpart1 : ∫⁻ x in Ac, klDiv (awgnKernel snr x) (awgnKernel snr ∘ₘ P) ∂P ≤
            (∫⁻ x in Ac, klDiv (awgnKernel δ x) (awgnKernel δ ∘ₘ P) ∂P) +
              (P Ac) * ENNReal.ofReal (-Real.log (P Ac).toReal) := by
          have h1 := awgn_one_cond_part_le P P₁ hsnr hPAc0 hres1 fun y ↦ by
            rw [hpdf_d y]; linarith [mul_nonneg (ENNReal.toReal_nonneg (a := P A))
              (awgnOutputPDF_pos_of_pos P₀ hsnr y).le]
          have hmono1 := (awgnAlphaMI_mono_snr P₁ hsnr hle).trans
            (awgnAlphaMI_one_le_lintegral_klDiv P₁ (awgnKernel δ ∘ₘ P) δ)
          have hmul_eq : (P Ac) * ∫⁻ x, klDiv (awgnKernel δ x) (awgnKernel δ ∘ₘ P) ∂P₁ =
              ∫⁻ x in Ac, klDiv (awgnKernel δ x) (awgnKernel δ ∘ₘ P) ∂P := by
            rw [hres1, lintegral_smul_measure (c := P Ac), smul_eq_mul]
          exact h1.trans (add_le_add
            ((mul_le_mul_of_nonneg_left hmono1 zero_le).trans_eq hmul_eq) le_rfl)
        rw [awgnAlphaMI_one_eq_lintegral_klDiv P snr, ← lintegral_add_compl _ hA, hAc_eq]
        calc (∫⁻ x in A, klDiv (awgnKernel snr x) (awgnKernel snr ∘ₘ P) ∂P) +
              ∫⁻ x in Ac, klDiv (awgnKernel snr x) (awgnKernel snr ∘ₘ P) ∂P
            ≤ (ENNReal.ofReal (snr * (n : ℝ) ^ 2 / 2) +
                (P A) * ENNReal.ofReal (-Real.log (P A).toReal)) +
              ((∫⁻ x in Ac, klDiv (awgnKernel δ x) (awgnKernel δ ∘ₘ P) ∂P) +
                (P Ac) * ENNReal.ofReal (-Real.log (P Ac).toReal)) := add_le_add hpart0 hpart1
          _ = ENNReal.ofReal (snr * (n : ℝ) ^ 2 / 2) +
              (((P A) * ENNReal.ofReal (-Real.log (P A).toReal) +
                (P Ac) * ENNReal.ofReal (-Real.log (P Ac).toReal)) +
                ∫⁻ x in Ac, klDiv (awgnKernel δ x) (awgnKernel δ ∘ₘ P) ∂P) := by abel
          _ ≤ ENNReal.ofReal (snr * (n : ℝ) ^ 2 / 2) + err n :=
              add_le_add le_rfl (add_le_add hbin_le le_rfl)
      have hlim_err : Tendsto (fun snr : ℝ ↦ ENNReal.ofReal (snr * (n : ℝ) ^ 2 / 2) + err n)
          (𝓝[>] 0) (𝓝 (err n)) := by simpa using hquad0.add (tendsto_const_nhds (x := err n))
      exact (limsup_le_limsup hev_bound).trans_eq hlim_err.limsup_eq
  have hlimsup0 : Filter.limsup (awgnAlphaMI 1 P) (𝓝[>] 0) ≤ 0 := ge_of_tendsto herr0 hlimsup_le
  exact tendsto_of_liminf_eq_limsup
    (le_antisymm ((liminf_le_limsup (f := 𝓝[>] 0)).trans hlimsup0) zero_le)
    (le_antisymm hlimsup0 zero_le)

/-- **Proposition 2** (`\label{prop:LimitSNRToZeroAlphaMI}`, `ArXiv_Revision_v2.tex:512-523`): for
every $\alpha > 0$, if $I_\alpha(\mathsf{X}; \delta) < \infty$ for some $\delta > 0$, then
$\lim_{\mathrm{snr} \to 0^+} I_\alpha(\mathsf{X}; \mathrm{snr}) = 0$. -/
theorem tendsto_awgnAlphaMI_nhdsGT_zero (P : Measure ℝ) [IsProbabilityMeasure P] {α : ℝ}
    (hα : 0 < α) (hfin : ∃ δ > 0, awgnAlphaMI α P δ < ∞) :
    Tendsto (awgnAlphaMI α P) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ, hδ, hδ_fin⟩ := hfin
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · exact tendsto_awgnAlphaMI_nhdsGT_zero_of_lt_one P hα hlt
  · exact tendsto_awgnAlphaMI_one_nhdsGT_zero P hδ hδ_fin
  · exact tendsto_awgnAlphaMI_nhdsGT_zero_of_one_lt P hgt hδ hδ_fin

/-- Real-valued version of Proposition 2 (`toReal`): if $I_\alpha(\mathsf{X}; \delta) < \infty$
for some $\delta > 0$, then $\lim_{\mathrm{snr} \to 0^+} (I_\alpha(\mathsf{X};
\mathrm{snr})).\mathrm{toReal} = 0$. -/
theorem tendsto_awgnAlphaMI_toReal_nhdsGT_zero (P : Measure ℝ) [IsProbabilityMeasure P] {α : ℝ}
    (hα : 0 < α) (hfin : ∃ δ > 0, awgnAlphaMI α P δ < ∞) :
    Tendsto (fun snr ↦ (awgnAlphaMI α P snr).toReal) (𝓝[>] 0) (𝓝 0) :=
  ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_awgnAlphaMI_nhdsGT_zero P hα hfin)

/-- Real-valued unconditional zero-SNR continuity for $\alpha \in (0, 1)$. -/
theorem tendsto_awgnAlphaMI_toReal_nhdsGT_zero_of_lt_one (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun snr ↦ (awgnAlphaMI α P snr).toReal) (𝓝[>] 0) (𝓝 0) :=
  ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_awgnAlphaMI_nhdsGT_zero_of_lt_one P hα0 hα1)

/-! ### Integral $\alpha$-I-MMSE Relationship from $\mathrm{snr} = 0$ -/

private lemma eventually_mem_Ioo_div_add_two {snr γ : ℝ} (hγ : γ ∈ Set.Ioo 0 snr) :
    ∀ᶠ n : ℕ in atTop, γ ∈ Set.Ioo (snr / ((n : ℝ) + 2)) snr :=
  (eventually_ge_atTop (⌈snr / γ⌉₊ + 1)).mono fun n hn ↦ by
    have h1 : (⌈snr / γ⌉₊ : ℝ) < (n : ℝ) + 2 := by exact_mod_cast (by omega : ⌈snr / γ⌉₊ < n + 2)
    exact ⟨(div_lt_iff₀ (by positivity)).mpr (((div_lt_iff₀ hγ.1).mp
      ((Nat.le_ceil (snr / γ)).trans_lt h1)).trans_eq (mul_comm _ _)), hγ.2⟩

/-- Integrability of `mmseAlpha α P` on `(0, snr)` whenever `HasTiltedOutputPDF α P snr` holds
(`ArXiv_Revision_v2.tex:795-798`). -/
theorem integrableOn_mmseAlpha_Ioo (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    IntegrableOn (mmseAlpha α P) (Set.Ioo 0 snr) volume := by
  have hm : ContinuousOn (mmseAlpha α P) (Set.Ioi 0) := continuousOn_mmseAlpha P hα0 hα1 hsnr hfin
  refine ⟨(hm.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun γ ↦ mmseAlpha_nonneg α P γ)).mpr ?_⟩
  let a : ℕ → ℝ := fun n ↦ snr / ((n : ℝ) + 2)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ div_pos hsnr (by positivity)
  have ha_le : ∀ n, a n ≤ snr := fun n ↦
    div_le_self hsnr.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let Fseq : ℕ → ℝ → ℝ≥0∞ := fun n ↦
    (Set.Ioo (a n) snr).indicator (fun γ ↦ ENNReal.ofReal (mmseAlpha α P γ))
  have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := volume.restrict (Set.Ioo 0 snr))
    (f := Fseq) (F := fun γ ↦ ENNReal.ofReal (mmseAlpha α P γ))
    (fun _ ↦ ((ENNReal.measurable_ofReal.comp_aemeasurable
      ((hm.mono Ioo_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioo).aemeasurable).indicator measurableSet_Ioo))
    (ae_of_all _ fun γ m n hmn ↦ by
      have hsub : Set.Ioo (a m) snr ⊆ Set.Ioo (a n) snr :=
        Set.Ioo_subset_Ioo_left (by dsimp only [a]; gcongr)
      exact Set.indicator_le_indicator_of_subset hsub (fun _ ↦ zero_le) γ)
    ((ae_restrict_mem measurableSet_Ioo).mono fun γ hγ ↦ tendsto_const_nhds.congr'
      ((eventually_mem_Ioo_div_add_two hγ).mono fun n hn ↦ by
        dsimp only [Fseq, a]
        exact (Set.indicator_of_mem hn (fun γ ↦ ENNReal.ofReal (mmseAlpha α P γ))).symm))
  have hbound : ∀ n, ∫⁻ γ in Set.Ioo 0 snr, Fseq n γ ∂volume ≤
      ENNReal.ofReal ((2 / α) * (awgnAlphaMI α P snr).toReal) := fun n ↦ by
    have hint_n : IntegrableOn (mmseAlpha α P) (Set.Ioo (a n) snr) volume :=
      (hm.mono (fun γ hγ ↦ (ha_pos n).trans_le hγ.1 : Set.Icc (a n) snr ⊆ Set.Ioi 0)
        |>.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hftc := awgnAlphaMI_sub_eq_integral_mmseAlpha P hα0 hα1 (ha_pos n) hsnr
      (hasTiltedOutputPDF_of_hasTiltedOutputPDF P hα0 hsnr (ha_pos n) hfin)
    rw [intervalIntegral.integral_of_le (ha_le n),
      MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Ioo_subset_Ioo_left (ha_pos n).le),
      ← ofReal_integral_eq_lintegral_ofReal hint_n (ae_of_all _ fun γ ↦ mmseAlpha_nonneg α P γ)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ∫ γ in Set.Ioo (a n) snr, mmseAlpha α P γ =
        (2 / α) * ((awgnAlphaMI α P snr).toReal - (awgnAlphaMI α P (a n)).toReal) := by
      field_simp [hα0.ne'] at hftc ⊢; linarith
    rw [h1]; exact mul_le_mul_of_nonneg_left (sub_le_self _ ENNReal.toReal_nonneg) (by positivity)
  exact (le_of_tendsto' hlim hbound).trans_lt ENNReal.ofReal_lt_top

/-- **Integral $\alpha$-I-MMSE relationship from $\mathrm{snr} = 0$** (`\label{eq:FTCLowSNR}`,
`ArXiv_Revision_v2.tex:795-798`): for $\alpha \in (0, 1) \cup (1, \infty)$ and $\mathrm{snr} > 0$
with `HasTiltedOutputPDF α P snr`, $I_\alpha(\mathsf{X}; \mathrm{snr}) =
\frac{\alpha}{2} \int_0^{\mathrm{snr}} \mathrm{mmse}_\alpha(\mathsf{X}; \gamma)\,d\gamma$. -/
theorem awgnAlphaMI_toReal_eq_integral_mmseAlpha (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    (awgnAlphaMI α P snr).toReal = (α / 2) * ∫ γ in Set.Ioo 0 snr, mmseAlpha α P γ := by
  have hint := integrableOn_mmseAlpha_Ioo P hα0 hα1 hsnr hfin
  let a : ℕ → ℝ := fun n ↦ snr / ((n : ℝ) + 2)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ div_pos hsnr (by positivity)
  have ha_le : ∀ n, a n ≤ snr := fun n ↦
    div_le_self hsnr.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ha_t : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨by
    simpa using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds), Eventually.of_forall ha_pos⟩
  have hlhs : Tendsto (fun n ↦ (awgnAlphaMI α P snr).toReal - (awgnAlphaMI α P (a n)).toReal)
      atTop (𝓝 ((awgnAlphaMI α P snr).toReal)) := by
    simpa using tendsto_const_nhds.sub ((tendsto_awgnAlphaMI_toReal_nhdsGT_zero P hα0
      ⟨snr, hsnr, awgnAlphaMI_lt_top_of_hasTiltedOutputPDF P hα0 hα1 hsnr hfin⟩).comp ha_t)
  have hrhs : Tendsto (fun n ↦ (α / 2) * ∫ γ in Set.Ioo (a n) snr, mmseAlpha α P γ) atTop
      (𝓝 ((α / 2) * ∫ γ in Set.Ioo 0 snr, mmseAlpha α P γ)) := by
    refine Tendsto.const_mul (α / 2) ((tendsto_integral_of_dominated_convergence (mmseAlpha α P)
      (F := fun n ↦ (Set.Ioo (a n) snr).indicator (mmseAlpha α P))
      (fun _ ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioo) hint
      (fun n ↦ ae_of_all _ fun γ ↦ by
        rw [Real.norm_eq_abs]; by_cases h : γ ∈ Set.Ioo (a n) snr
        · rw [Set.indicator_of_mem h, abs_of_nonneg (mmseAlpha_nonneg α P γ)]
        · rw [Set.indicator_of_notMem h, abs_zero]; exact mmseAlpha_nonneg α P γ)
      ((ae_restrict_mem measurableSet_Ioo).mono fun γ hγ ↦ tendsto_const_nhds.congr'
        ((eventually_mem_Ioo_div_add_two hγ).mono fun n hn ↦ by
          dsimp only; rw [Set.indicator_of_mem hn]))).congr fun n ↦ by
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr (Ioo_subset_Ioo_left (ha_pos n).le)])
  exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ by
    have hftc := awgnAlphaMI_sub_eq_integral_mmseAlpha P hα0 hα1 (ha_pos n) hsnr
      (hasTiltedOutputPDF_of_hasTiltedOutputPDF P hα0 hsnr (ha_pos n) hfin)
    rw [intervalIntegral.integral_of_le (ha_le n),
      MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
    exact hftc.symm)

/-- Interval-integral formulation of `awgnAlphaMI_toReal_eq_integral_mmseAlpha`. -/
theorem awgnAlphaMI_toReal_eq_intervalIntegral_mmseAlpha (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    (awgnAlphaMI α P snr).toReal = (α / 2) * ∫ γ in (0 : ℝ)..snr, mmseAlpha α P γ := by
  rw [intervalIntegral.integral_of_le hsnr.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact awgnAlphaMI_toReal_eq_integral_mmseAlpha P hα0 hα1 hsnr hfin

end

end Papers.arxiv_2604_10922
