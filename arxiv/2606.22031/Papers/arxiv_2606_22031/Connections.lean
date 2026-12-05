module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan J.S. Isneri, Piero Montecchiari,
   "Prescribed–energy connecting orbits for quasilinear conservative systems", arXiv:2606.22031,
   https://arxiv.org/abs/2606.22031, DOI: https://doi.org/10.1016/j.jde.2026.114667. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22031.ContactTimes

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Energy Conservation, C² Regularity, and Minimal c-Connections

Section 3.2 of `Piero-Renan_2026_.tex`: positive time-dilation
invariance (`IsW1PhiCurve.comp_div_const`), a.e. energy conservation, classical
`C²` regularity and pointwise Euler–Lagrange / energy identities,
`IsCConnection` / `IsMinimalCConnection`, asymptotic derivative
vanishing, and existence, plus `[Nontrivial]` positive and negative witnesses.

## Main declarations

* `Papers.arxiv_2606_22031.IsW1PhiCurve.comp_div_const`,
  `Papers.arxiv_2606_22031.ae_energy_eq_neg_on_contact`.
* `Papers.arxiv_2606_22031.contDiffOn_two_contact`,
  `Papers.arxiv_2606_22031.hasDerivAt_momentumField_on_contact`,
  `Papers.arxiv_2606_22031.energy_eq_neg_on_contact`.
* `Papers.arxiv_2606_22031.IsCConnection`, `Papers.arxiv_2606_22031.IsMinimalCConnection`.
* `Papers.arxiv_2606_22031.IsCConnection.tendsto_deriv_rightAt_zero`,
  `Papers.arxiv_2606_22031.IsCConnection.tendsto_deriv_leftAt_zero`,
  `Papers.arxiv_2606_22031.IsCConnection.mem_vcMinus_of_coe`,
  `Papers.arxiv_2606_22031.IsCConnection.mem_vcPlus_of_coe`,
  `Papers.arxiv_2606_22031.IsCConnection.derivWithin_eq_zero_of_coe`.
* `Papers.arxiv_2606_22031.contDiff_one_of_mem_normalizedMinimizerSet`,
  `Papers.arxiv_2606_22031.isMinimalCConnection_of_mem_normalizedMinimizerSet`,
  `Papers.arxiv_2606_22031.exists_minimalCConnection_bounded`,
  `Papers.arxiv_2606_22031.exists_minimalCConnection`.

## Source correspondence

* `\label{l12}`, `\label{thm:main}`: Section 3.2.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2606_22031

/-! ### Lemma `\label{l12}`: Dilation invariance and energy conservation a.e. -/

section EnergyConservationAE

private lemma map_volume_div_const {s : ℝ} (hs : 0 < s) :
    Measure.map (fun t : ℝ ↦ t / s) volume = ENNReal.ofReal s • volume := by
  simpa [div_eq_mul_inv, abs_of_pos hs] using Real.map_volume_mul_right (inv_ne_zero hs.ne')

private lemma measurePreserving_div_const {s : ℝ} (hs : 0 < s) {T : Set ℝ} (hT : MeasurableSet T) :
    MeasurePreserving (fun t : ℝ ↦ t / s) (volume.restrict ((fun t : ℝ ↦ t / s) ⁻¹' T))
      (ENNReal.ofReal s • volume.restrict T) := by
  refine ⟨measurable_id.div_const s, ?_⟩
  rw [← Measure.restrict_map (by fun_prop : Measurable (fun t : ℝ ↦ t / s)) hT,
    map_volume_div_const hs, Measure.restrict_smul]

/-- Positive time-dilation invariance of `IsW1PhiCurve` (`t ↦ q (t / s)` for `s > 0`). -/
theorem IsW1PhiCurve.comp_div_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ϕ : ℝ → ℝ} (hΦ : IsNFunction (nFunctionOfDensity ϕ)) {q : ℝ → E}
    (hq : IsW1PhiCurve ϕ q) {s : ℝ} (hs : 0 < s) : IsW1PhiCurve ϕ (fun t ↦ q (t / s)) := by
  have _ := hq.memW1PhiLoc.hasWeakLineDerivOn_top.completeSpace
  have hu_cont : Continuous (fun t ↦ q (t / s)) := hq.continuous.comp (continuous_id.div_const s)
  have hderiv_mem : ∀ a b : ℝ, a < b →
      MemOrlicz (toYoungFunction (nFunctionOfDensity ϕ)) (fun t ↦ deriv q (t / s))
        (volume.restrict (Ioo a b)) := fun a b _ ↦ by
    have hpre : (fun t : ℝ ↦ t / s) ⁻¹' Ioo (a / s) (b / s) = Ioo a b := by
      ext t; simp only [mem_preimage, mem_Ioo, div_lt_div_iff_of_pos_right hs]
    have hmp := hpre ▸ measurePreserving_div_const hs (T := Ioo (a / s) (b / s)) measurableSet_Ioo
    have hq_mem := hq.memW1PhiLoc.memOrlicz_Ioo_right (a / s) (b / s)
    refine memOrlicz_iff.2 ⟨hq_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
      ((hmp.quasiMeasurePreserving).mono_right Measure.smul_absolutelyContinuous), ?_⟩
    have hlt := hq_mem.eLuxemburgNorm_lt_top; rw [eLuxemburgNorm_def, iInf_lt_iff] at hlt
    obtain ⟨c₀, hc₀⟩ := hlt; rw [iInf_lt_iff] at hc₀; obtain ⟨hc₀_pos, hc₀_int⟩ := hc₀
    rw [iInf_lt_iff] at hc₀_int; obtain ⟨hc₀_le, _⟩ := hc₀_int
    let k : ℝ≥0 := max 1 ⟨s, hs.le⟩; let c₁ : ℝ≥0 := k * c₀
    have hk1 : (1 : ℝ≥0) ≤ k := le_max_left _ _
    have hint_le : ∫⁻ t in Ioo a b,
        toYoungFunction (nFunctionOfDensity ϕ) (‖deriv q (t / s)‖₊ / c₁) ∂volume ≤ 1 := by
      have hscale := hmp.lintegral_comp' (f := fun r ↦
        toYoungFunction (nFunctionOfDensity ϕ) (‖deriv q r‖₊ / c₁))
        (hΦ.isYoungFunction.measurable.comp_aemeasurable
          ((hq_mem.aestronglyMeasurable.nnNorm.aemeasurable.div_const c₁).mono_ac
            Measure.smul_absolutelyContinuous))
      simp only [lintegral_smul_measure, smul_eq_mul] at hscale
      have hmon : ∫⁻ r in Ioo (a / s) (b / s),
          toYoungFunction (nFunctionOfDensity ϕ) (‖deriv q r‖₊ / c₁) ∂volume ≤
          ((k⁻¹ : ℝ≥0) : ℝ≥0∞) * ∫⁻ r in Ioo (a / s) (b / s),
            toYoungFunction (nFunctionOfDensity ϕ) (‖deriv q r‖₊ / c₀) ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]; refine lintegral_mono fun r ↦ ?_
        rw [show ‖deriv q r‖₊ / c₁ = k⁻¹ * (‖deriv q r‖₊ / c₀) by
          simp only [c₁, div_eq_mul_inv, mul_inv]; ring]
        exact hΦ.isYoungFunction.map_mul_le (inv_le_one_of_one_le₀ hk1) (‖deriv q r‖₊ / c₀)
      have hprod : ENNReal.ofReal s * ((k⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
        rw [ENNReal.ofReal_eq_coe_nnreal hs.le, ← ENNReal.coe_mul, ← ENNReal.coe_one,
          ENNReal.coe_le_coe]
        exact mul_inv_le_one_of_le₀ (le_max_right (1 : ℝ≥0) ⟨s, hs.le⟩) (zero_le : 0 ≤ k)
      rw [hscale]
      calc ENNReal.ofReal s * ∫⁻ r in Ioo (a / s) (b / s),
            toYoungFunction (nFunctionOfDensity ϕ) (‖deriv q r‖₊ / c₁) ∂volume
          ≤ ENNReal.ofReal s * (((k⁻¹ : ℝ≥0) : ℝ≥0∞) * ∫⁻ r in Ioo (a / s) (b / s),
              toYoungFunction (nFunctionOfDensity ϕ) (‖deriv q r‖₊ / c₀) ∂volume) :=
            mul_le_mul_right hmon _
        _ = (ENNReal.ofReal s * ((k⁻¹ : ℝ≥0) : ℝ≥0∞)) * ∫⁻ r in Ioo (a / s) (b / s),
              toYoungFunction (nFunctionOfDensity ϕ) (‖deriv q r‖₊ / c₀) ∂volume := by ring
        _ ≤ 1 * 1 := mul_le_mul' hprod hc₀_le
        _ = 1 := one_mul 1
    exact (show eLuxemburgNorm (toYoungFunction (nFunctionOfDensity ϕ))
      (fun t ↦ deriv q (t / s)) (volume.restrict (Ioo a b)) ≤ c₁ by
        rw [eLuxemburgNorm_def]; exact iInf₂_le_of_le c₁
          (mul_pos (zero_lt_one.trans_le hk1) hc₀_pos) (iInf_le _ hint_le)).trans_lt
      ENNReal.coe_lt_top
  refine IsW1PhiCurve.of_memW1PhiLoc hu_cont (MemW1PhiLoc.of_integral_eq_sub hΦ (fun a b ↦ ?_)
    (fun a b _ ↦ memOrlicz_Ioo_of_continuous hΦ hu_cont a b)
    fun a b hab ↦ (hderiv_mem a b hab).const_smul hΦ.isYoungFunction s⁻¹)
  change ∫ r in a..b, s⁻¹ • deriv q (r / s) = q (b / s) - q (a / s)
  rw [intervalIntegral.integral_smul, intervalIntegral.inv_smul_integral_comp_div,
    hq.integral_eq_sub (a / s) (b / s)]

private lemma integrable_nFunction_div_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m) {qShift : ℝ → E}
    (hqS : IsW1PhiCurve ϕ qShift)
    (hΦ : Integrable (fun t ↦ nFunctionOfDensity ϕ ‖deriv qShift t‖) (volume.restrict (Ioi 0)))
    {s : ℝ} (hs : s ∈ Icc (1 / 2 : ℝ) 2) :
    Integrable (fun t ↦ s * nFunctionOfDensity ϕ (‖deriv qShift t‖ / s))
      (volume.restrict (Ioi 0)) := by
  have hs_pos : 0 < s := by linarith [hs.1]
  refine ((hΦ.const_mul (2 * 2 ^ m)).mono' ((continuous_const.mul (hϕ.isNFunction.continuous.comp
    (continuous_id.div_const s))).comp_aestronglyMeasurable
    hqS.aestronglyMeasurable_deriv.norm).restrict (Eventually.of_forall fun t ↦ ?_))
  rw [Real.norm_of_nonneg (mul_nonneg hs_pos.le (hϕ.isNFunction.nonneg _))]
  have h1 := (hϕ.nFunctionOfDensity_mul_scaling_abs ‖deriv qShift t‖ s⁻¹).2
  rw [abs_of_pos (inv_pos.2 hs_pos), ← div_eq_mul_inv] at h1
  have hinv_le : s⁻¹ ≤ 2 := (inv_le_comm₀ hs_pos zero_lt_two).2 (by simpa using hs.1)
  have hsim_le : simonenkoUpper ℓ m s⁻¹ ≤ 2 ^ m := by
    rw [simonenkoUpper_def]
    exact max_le ((Real.rpow_le_rpow (inv_nonneg.2 hs_pos.le) hinv_le hϕ.left_pos.le).trans
        (Real.rpow_le_rpow_of_exponent_le one_le_two hϕ.le))
      (Real.rpow_le_rpow (inv_nonneg.2 hs_pos.le) hinv_le hϕ.right_pos.le)
  calc s * nFunctionOfDensity ϕ (‖deriv qShift t‖ / s)
      ≤ 2 * (2 ^ m * nFunctionOfDensity ϕ ‖deriv qShift t‖) := mul_le_mul hs.2
          (h1.trans (mul_le_mul_of_nonneg_right hsim_le (hϕ.isNFunction.nonneg _)))
          (hϕ.isNFunction.nonneg _) zero_le_two
    _ = 2 * 2 ^ m * nFunctionOfDensity ϕ ‖deriv qShift t‖ := by ring

private lemma actionOn_Ioi_dilate_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : Continuous V)
    {c : ℝ} {qShift : ℝ → E} (hqS : qShift ∈ admissibleClass ϕ V c)
    (hΦ : Integrable (fun t ↦ nFunctionOfDensity ϕ ‖deriv qShift t‖) (volume.restrict (Ioi 0)))
    (hV_int : Integrable (fun t ↦ V (qShift t) - c) (volume.restrict (Ioi 0)))
    {s : ℝ} (hs : s ∈ Icc (1 / 2 : ℝ) 2) :
    actionOn ϕ V c (Ioi 0) (fun t ↦ if t ≤ 0 then qShift t else qShift (t / s)) =
      ENNReal.ofReal (∫ t in Ioi 0, (s * nFunctionOfDensity ϕ (‖deriv qShift t‖ / s) +
        s * (V (qShift t) - c))) := by
  have hs_pos : 0 < s := by linarith [hs.1]
  let qs : ℝ → E := fun t ↦ if t ≤ 0 then qShift t else qShift (t / s)
  have hpre0 : (fun t : ℝ ↦ t / s) ⁻¹' Ioi 0 = Ioi 0 := by ext t; simp [hs_pos]
  have hmp0 := hpre0 ▸ measurePreserving_div_const hs_pos (T := Ioi 0) measurableSet_Ioi
  have hqs_deriv : deriv qs =ᵐ[volume.restrict (Ioi 0)] fun t ↦ s⁻¹ • deriv qShift (t / s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, (hmp0.quasiMeasurePreserving.mono_right
      Measure.smul_absolutelyContinuous).ae (ae_restrict_of_ae hqS.1.ae_hasDerivAt)]
      with t (ht : 0 < t) hhd
    have hev : qs =ᶠ[𝓝 t] fun u ↦ qShift (u / s) :=
      Filter.Eventually.mono (Ioi_mem_nhds ht) fun u (hu : 0 < u) ↦ by simp [qs, not_le.2 hu]
    exact (hev.hasDerivAt_iff.2 (hhd.scomp t (by simpa using (hasDerivAt_id t).div_const s))).deriv
  have hcongr_qs : actionOn ϕ V c (Ioi 0) qs = ∫⁻ t in Ioi 0, ENNReal.ofReal
      (nFunctionOfDensity ϕ (‖deriv qShift (t / s)‖ / s) + (V (qShift (t / s)) - c)) ∂volume := by
    rw [actionOn_def]
    refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi |>.and hqs_deriv).mono
      fun t ⟨(ht : 0 < t), hdt⟩ ↦ ?_)
    change ENNReal.ofReal (nFunctionOfDensity ϕ ‖deriv qs t‖ + (V (qs t) - c)) = _
    rw [hdt, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs_pos.le), ← div_eq_inv_mul,
      show qs t = qShift (t / s) by simp [qs, not_le.2 ht]]
  have hcomp_lin : ∫⁻ t in Ioi 0, ENNReal.ofReal
        (nFunctionOfDensity ϕ (‖deriv qShift (t / s)‖ / s) + (V (qShift (t / s)) - c)) ∂volume =
      ENNReal.ofReal s * ∫⁻ t in Ioi 0, ENNReal.ofReal
        (nFunctionOfDensity ϕ (‖deriv qShift t‖ / s) + (V (qShift t) - c)) ∂volume := by
    have ham : AEMeasurable (fun t ↦ ENNReal.ofReal (nFunctionOfDensity ϕ (‖deriv qShift t‖ / s) +
        (V (qShift t) - c))) (ENNReal.ofReal s • volume.restrict (Ioi 0)) :=
      (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (((hϕ.isNFunction.continuous.comp (continuous_id.div_const s)).comp_aestronglyMeasurable
          hqS.1.aestronglyMeasurable_deriv.norm).add
          ((hV.comp hqS.1.continuous).sub continuous_const).aestronglyMeasurable).aemeasurable
        ).mono_ac (Measure.smul_absolutelyContinuous.trans
          (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))
    simpa [lintegral_smul_measure] using hmp0.lintegral_comp' ham
  have hmul_in : ENNReal.ofReal s * ∫⁻ t in Ioi 0, ENNReal.ofReal
        (nFunctionOfDensity ϕ (‖deriv qShift t‖ / s) + (V (qShift t) - c)) ∂volume =
      ∫⁻ t in Ioi 0, ENNReal.ofReal
        (s * nFunctionOfDensity ϕ (‖deriv qShift t‖ / s) + s * (V (qShift t) - c)) ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun t ↦ by rw [← ENNReal.ofReal_mul hs_pos.le, mul_add]
  have hint_s : Integrable (fun t ↦ s * nFunctionOfDensity ϕ (‖deriv qShift t‖ / s) +
      s * (V (qShift t) - c)) (volume.restrict (Ioi 0)) := by
    simpa [Pi.add_def] using (integrable_nFunction_div_Ioi hϕ hqS.1 hΦ hs).add (hV_int.const_mul s)
  rw [hcongr_qs, hcomp_lin, hmul_in, ofReal_integral_eq_lintegral_ofReal hint_s
    (Eventually.of_forall fun t ↦ add_nonneg (mul_nonneg hs_pos.le (hϕ.isNFunction.nonneg _))
      (mul_nonneg hs_pos.le (sub_nonneg.2 (hqS.2 t))))]

private lemma hasDerivAt_dilate_action_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} {c : ℝ}
    {qShift : ℝ → E} (hqS : qShift ∈ admissibleClass ϕ V c)
    (hΦ : Integrable (fun t ↦ nFunctionOfDensity ϕ ‖deriv qShift t‖) (volume.restrict (Ioi 0)))
    (hV_int : Integrable (fun t ↦ V (qShift t) - c) (volume.restrict (Ioi 0))) :
    HasDerivAt (fun s : ℝ ↦ ∫ t in Ioi 0, (s * nFunctionOfDensity ϕ (‖deriv qShift t‖ / s) -
      nFunctionOfDensity ϕ ‖deriv qShift t‖ + (s - 1) * (V (qShift t) - c)))
      (∫ t in Ioi 0, (-energyDensity ϕ ‖deriv qShift t‖ + (V (qShift t) - c))) 1 := by
  let f : ℝ → ℝ := fun s ↦ ∫ t in Ioi 0, (s * nFunctionOfDensity ϕ (‖deriv qShift t‖ / s) -
    nFunctionOfDensity ϕ ‖deriv qShift t‖ + (s - 1) * (V (qShift t) - c))
  let F : ℝ → ℝ → ℝ := fun s t ↦ (s * nFunctionOfDensity ϕ (‖deriv qShift t‖ / s) -
    nFunctionOfDensity ϕ ‖deriv qShift t‖) / (s - 1) + (V (qShift t) - c)
  have htend : Tendsto (fun s ↦ ∫ t in Ioi 0, F s t) (𝓝[≠] (1 : ℝ))
      (𝓝 (∫ t in Ioi 0, (-energyDensity ϕ ‖deriv qShift t‖ + (V (qShift t) - c)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ (1 + m) * 2 ^ m * nFunctionOfDensity ϕ ‖deriv qShift t‖ + (V (qShift t) - c)) ?_ ?_
      ((hΦ.const_mul ((1 + m) * 2 ^ m)).add hV_int) ?_
    · exact eventually_nhdsWithin_of_forall fun s _ ↦ ((((continuous_const.mul
        (hϕ.isNFunction.continuous.comp (continuous_id.div_const s))).sub
        hϕ.isNFunction.continuous).div_const (s - 1)).comp_aestronglyMeasurable
        hqS.1.aestronglyMeasurable_deriv.norm).restrict.add hV_int.aestronglyMeasurable
    · filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 2))] with s hs
      refine Eventually.of_forall fun t ↦ (norm_add_le _ _).trans ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hqS.2 t))]
      exact add_le_add (hϕ.abs_div_mul_nFunctionOfDensity_div_sub_le ‖deriv qShift t‖ hs) le_rfl
    · refine Eventually.of_forall fun t ↦ ?_
      have hsl := hasDerivAt_iff_tendsto_slope.1
        (hϕ.hasDerivAt_mul_nFunctionOfDensity_div_one ‖deriv qShift t‖)
      rw [show slope (fun τ ↦ τ * nFunctionOfDensity ϕ (‖deriv qShift t‖ / τ)) 1 = fun s ↦
          (s * nFunctionOfDensity ϕ (‖deriv qShift t‖ / s) -
            nFunctionOfDensity ϕ ‖deriv qShift t‖) / (s - 1) from by
          ext s; rw [slope_def_field, one_mul, div_one]] at hsl
      exact hsl.add_const (V (qShift t) - c)
  have hslope : slope f 1 =ᶠ[𝓝[≠] (1 : ℝ)] fun s ↦ ∫ t in Ioi 0, F s t := by
    filter_upwards [self_mem_nhdsWithin] with s hs_ne
    rw [slope_def_field, (show f 1 = 0 by simp [f]), sub_zero, div_eq_inv_mul, ← smul_eq_mul,
      ← MeasureTheory.integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [F]; rw [smul_eq_mul]; field_simp [sub_ne_zero.2 hs_ne]
  exact hasDerivAt_iff_tendsto_slope.2 (htend.congr' hslope.symm)

private lemma integral_Ioi_energy_sub_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {V : E → ℝ} (hV : Continuous V) {c R : ℝ} {VcMinus VcPlus : Set E}
    (hsep : IsSublevelSeparated V c VcMinus VcPlus) {q : ℝ → E}
    (hq : q ∈ normalizedMinimizerSet ϕ V c R VcMinus VcPlus)
    (hΦ_univ : Integrable (fun t ↦ nFunctionOfDensity ϕ ‖deriv q t‖) volume)
    (hV_univ : Integrable (fun t ↦ V (q t) - c) volume) (r : ℝ) :
    ∫ t in Ioi r, (energyDensity ϕ ‖deriv q t‖ - (V (q t) - c)) = 0 := by
  have hmem := mem_normalizedMinimizerSet_iff.1 hq
  have hfin_q : actionFun ϕ V c q < ⊤ := hmem.2.2.1 ▸ minAction_lt_top hϕ hV hsep
  let qShift : ℝ → E := fun t ↦ q (t + r)
  have hqS_mem : qShift ∈ admissibleSet ϕ V c VcMinus VcPlus := admissibleSet_translate hϕ hmem.1 r
  have hqS_act : actionFun ϕ V c qShift = actionFun ϕ V c q := actionFun_translate r
  have hqS_fin : actionFun ϕ V c qShift < ⊤ := hqS_act ▸ hfin_q
  have hqS_deriv : ∀ t, deriv qShift t = deriv q (t + r) := fun t ↦ deriv_comp_add_const q r t
  have hmp_add : MeasurePreserving (· + r) volume volume := measurePreserving_add_right volume r
  have hΦ_qS : Integrable (fun t ↦ nFunctionOfDensity ϕ ‖deriv qShift t‖)
      (volume.restrict (Ioi 0)) := (((hmp_add.integrable_comp_emb
    (measurableEmbedding_addRight r)).2 hΦ_univ).congr (Eventually.of_forall fun t ↦ by
      simp [hqS_deriv])).integrableOn
  have hV_qS : Integrable (fun t ↦ V (qShift t) - c) (volume.restrict (Ioi 0)) :=
    ((hmp_add.integrable_comp_emb (measurableEmbedding_addRight r)).2 hV_univ).integrableOn
  let qs : ℝ → ℝ → E := fun s t ↦ if t ≤ 0 then qShift t else qShift (t / s)
  let f : ℝ → ℝ := fun s ↦ ∫ t in Ioi 0, (s * nFunctionOfDensity ϕ (‖deriv qShift t‖ / s) -
    nFunctionOfDensity ϕ ‖deriv qShift t‖ + (s - 1) * (V (qShift t) - c))
  have hf_nonneg : ∀ s ∈ Icc (1 / 2 : ℝ) 2, 0 ≤ f s := fun s hs ↦ by
    have hs_pos : 0 < s := by linarith [hs.1]
    have hqs_adm : qs s ∈ admissibleSet ϕ V c VcMinus VcPlus := admissibleSet_tendsto
      ⟨hqS_mem.1.1.piecewise hϕ (hqS_mem.1.1.comp_div_const hϕ.isNFunction hs_pos) (by simp),
        fun t ↦ by dsimp [qs]; split_ifs <;> exact hqS_mem.1.2 _⟩
      ((tendsto_infDist_atBot_zero hϕ hV hsep hqS_mem hqS_fin fun t ↦ hmem.2.2.2 (t + r)).congr' <|
        Filter.Eventually.mono (Iic_mem_atBot 0) fun t (ht : t ≤ 0) ↦ by simp [qs, ht])
      (((tendsto_infDist_atTop_zero hϕ hV hsep hqS_mem hqS_fin fun t ↦ hmem.2.2.2 (t + r)).comp
        (Filter.Tendsto.atTop_div_const hs_pos tendsto_id)).congr' <|
        Filter.Eventually.mono (Ioi_mem_atTop 0) fun t (ht : 0 < t) ↦ by simp [qs, not_le.2 ht])
    have hact_le : actionFun ϕ V c qShift ≤ actionFun ϕ V c (qs s) :=
      hqS_act ▸ hmem.2.2.1 ▸ iInf₂_le (qs s) hqs_adm
    have hIio_eq : actionOn ϕ V c (Iio 0) (qs s) = actionOn ϕ V c (Iio 0) qShift :=
      actionOn_congr_on_ae measurableSet_Iio (fun t (ht : t < 0) ↦ by simp [qs, ht.le])
        ((ae_restrict_mem measurableSet_Iio).mono fun t (ht : t < 0) ↦ by
          have hev : qs s =ᶠ[𝓝 t] qShift :=
            Filter.Eventually.mono (Iio_mem_nhds ht) fun u (hu : u < 0) ↦ by simp [qs, hu.le]
          exact hev.deriv_eq)
    rw [actionFun_eq_add_Iio_Ioi ϕ V c 0 qShift,
      actionFun_eq_add_Iio_Ioi ϕ V c 0 (qs s), hIio_eq] at hact_le
    have hIoi_le := (ENNReal.add_le_add_iff_left
      ((actionOn_le_actionFun (Iio 0) qShift).trans_lt hqS_fin).ne).1 hact_le
    rw [actionOn_eq_ofReal_integral hϕ.isNFunction hV measurableSet_Ioi hqS_mem.1.1
        (fun t _ ↦ hqS_mem.1.2 t) ((actionOn_le_actionFun (Ioi 0) qShift).trans_lt hqS_fin),
      actionOn_Ioi_dilate_eq hϕ hV hqS_mem.1 hΦ_qS hV_qS hs, ENNReal.ofReal_le_ofReal_iff
        (integral_nonneg fun t ↦ add_nonneg (mul_nonneg hs_pos.le (hϕ.isNFunction.nonneg _))
          (mul_nonneg hs_pos.le (sub_nonneg.2 (hqS_mem.1.2 t))))] at hIoi_le
    have hdiff_eq : f s =
        (∫ t in Ioi 0, (s * nFunctionOfDensity ϕ (‖deriv qShift t‖ / s) + s * (V (qShift t) - c)))
        - (∫ t in Ioi 0, (nFunctionOfDensity ϕ ‖deriv qShift t‖ + (V (qShift t) - c))) := by
      have hint₁ : Integrable (fun t ↦ s * nFunctionOfDensity ϕ (‖deriv qShift t‖ / s) +
          s * (V (qShift t) - c)) (volume.restrict (Ioi 0)) := by
        simpa [Pi.add_def] using (integrable_nFunction_div_Ioi hϕ hqS_mem.1.1 hΦ_qS hs).add
          (hV_qS.const_mul s)
      have hint₂ : Integrable (fun t ↦ nFunctionOfDensity ϕ ‖deriv qShift t‖ + (V (qShift t) - c))
          (volume.restrict (Ioi 0)) := by simpa [Pi.add_def] using hΦ_qS.add hV_qS
      dsimp only [f]; rw [← MeasureTheory.integral_sub hint₁ hint₂]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp only; ring)
    linarith
  have hloc_min : IsLocalMin f 1 := Filter.Eventually.mono (Icc_mem_nhds
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)) fun s hs ↦
    (by simp [f] : f 1 = 0) ▸ hf_nonneg s hs
  have hL0 : ∫ t in Ioi 0, (-energyDensity ϕ ‖deriv qShift t‖ + (V (qShift t) - c)) = 0 := by
    rw [← (hasDerivAt_dilate_action_one hϕ hqS_mem.1 hΦ_qS hV_qS).deriv]
    exact hloc_min.deriv_eq_zero
  have hneg_eq : ∫ t in Ioi 0, (energyDensity ϕ ‖deriv qShift t‖ - (V (qShift t) - c)) = 0 := by
    rw [show (fun t ↦ energyDensity ϕ ‖deriv qShift t‖ - (V (qShift t) - c)) =
        fun t ↦ -(-energyDensity ϕ ‖deriv qShift t‖ + (V (qShift t) - c)) from by ext t; ring,
      MeasureTheory.integral_neg, hL0, neg_zero]
  have hpre_r : (· + r) ⁻¹' Ioi r = Ioi 0 := by ext t; simp
  have hmap := (measurableEmbedding_addRight r).setIntegral_map
    (fun t ↦ energyDensity ϕ ‖deriv q t‖ - (V (q t) - c)) (Ioi r) (μ := volume)
  rw [hmp_add.map_eq, hpre_r] at hmap; rw [hmap]
  refine (MeasureTheory.integral_congr_ae (Eventually.of_forall fun t ↦ ?_)).trans hneg_eq
  dsimp only [qShift]; rw [hqS_deriv t]

/-- Almost-everywhere energy conservation `E_q(t) = -c` on `(α_q, ω_q)`. -/
theorem ae_energy_eq_neg_on_contact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {V : E → ℝ} (hV : Continuous V) {c R : ℝ} {VcMinus VcPlus : Set E}
    (hsep : IsSublevelSeparated V c VcMinus VcPlus) {q : ℝ → E}
    (hq : q ∈ normalizedMinimizerSet ϕ V c R VcMinus VcPlus) :
    ∀ᵐ t ∂(volume.restrict (openInterval (contactLeft q VcMinus) (contactRight q VcMinus VcPlus))),
      energy ϕ V q (deriv q) t = -c := by
  have hm := mem_normalizedMinimizerSet_iff.1 hq
  have hfin : actionFun ϕ V c q < ⊤ := hm.2.2.1 ▸ minAction_lt_top hϕ hV hsep
  have hΦ_univ : Integrable (fun t ↦ nFunctionOfDensity ϕ ‖deriv q t‖) volume := by
    rw [← integrableOn_univ]; exact integrableOn_nFunction_deriv_of_actionOn_lt_top
      hϕ.isNFunction MeasurableSet.univ hm.1.1.1 (fun t _ ↦ hm.1.1.2 t) hfin
  have hV_univ : Integrable (fun t ↦ V (q t) - c) volume := by
    rw [← integrableOn_univ]; exact integrableOn_sub_of_actionOn_lt_top
      hϕ.isNFunction hV MeasurableSet.univ hm.1.1.1 (fun t _ ↦ hm.1.1.2 t) hfin
  have hen_int : Integrable (fun t ↦ energyDensity ϕ ‖deriv q t‖ - (V (q t) - c)) volume := by
    refine ((hΦ_univ.const_mul (m - 1)).mono'
      ((hϕ.continuous_energyDensity.comp continuous_norm).comp_aestronglyMeasurable
        hm.1.1.1.aestronglyMeasurable_deriv) (Eventually.of_forall fun t ↦ ?_)).sub hV_univ
    dsimp only [Function.comp_apply]
    rw [Real.norm_of_nonneg (hϕ.energyDensity_nonneg _)]; exact (hϕ.energyDensity_bounds _).2
  let g : ℝ → ℝ := fun t ↦ energyDensity ϕ ‖deriv q t‖ - (V (q t) - c)
  have hint_zero : ∀ x : ℝ, ∫ t in (0 : ℝ)..x, g t = 0 := fun x ↦ by
    have hle_zero : ∀ a b : ℝ, a ≤ b → ∫ t in a..b, g t = 0 := fun a b hab ↦ by
      rw [intervalIntegral.integral_of_le hab]
      have hadd := setIntegral_union (s := Ioc a b) (t := Ioi b) (Set.disjoint_left.2
        fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2) measurableSet_Ioi hen_int.integrableOn
        hen_int.integrableOn
      rw [Ioc_union_Ioi_eq_Ioi hab] at hadd
      have ha0 := integral_Ioi_energy_sub_eq_zero hϕ hV hsep hq hΦ_univ hV_univ a
      have hb0 := integral_Ioi_energy_sub_eq_zero hϕ hV hsep hq hΦ_univ hV_univ b
      dsimp [g]; linarith
    rcases le_total 0 x with hx | hx
    · exact hle_zero 0 x hx
    · rw [intervalIntegral.integral_symm, hle_zero x 0 hx, neg_zero]
  refine ae_restrict_of_ae ?_
  have hn : ∀ n : ℕ, ∀ᵐ x : ℝ, x ∈ uIcc (-(n + 1 : ℝ)) (n + 1) → g x = 0 := fun n ↦ by
    filter_upwards [(hen_int.intervalIntegrable (a := -(n + 1 : ℝ))
      (b := n + 1)).ae_hasDerivAt_integral] with x hx hx_mem
    have hd := hx hx_mem 0 (by
      rw [uIcc_of_le (by linarith [n.cast_nonneg (α := ℝ)])]
      exact ⟨by linarith [n.cast_nonneg (α := ℝ)], by linarith [n.cast_nonneg (α := ℝ)]⟩)
    rw [show (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, g t) = fun _ ↦ 0 from funext hint_zero] at hd
    exact hd.unique (hasDerivAt_const x 0)
  filter_upwards [ae_all_iff.2 hn] with x hx
  obtain ⟨n, hn'⟩ := exists_nat_gt |x|
  have hax := abs_lt.1 (hn'.trans (lt_add_one _))
  have hgx := hx n (by
    rw [uIcc_of_le (by linarith [n.cast_nonneg (α := ℝ)])]; exact ⟨by linarith, by linarith⟩)
  rw [energy_apply]; linarith

end EnergyConservationAE

/-! ### Lemma `\label{l233}`: Classical `C²` regularity and everywhere energy conservation -/

section ClassicalRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V)
  {c R : ℝ} {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus) {q : ℝ → E}
  (hq : q ∈ normalizedMinimizerSet ϕ V c R VcMinus VcPlus)

include hϕ hV hsep hq

private lemma contDiffAt_and_hasDerivAt_momentumField_on_contact {t₀ : ℝ}
    (ht₀ : t₀ ∈ openInterval (contactLeft q VcMinus) (contactRight q VcMinus VcPlus)) :
    ContDiffAt ℝ 2 q t₀ ∧
      HasDerivAt (fun s ↦ momentumField ϕ (deriv q s)) (gradient V (q t₀)) t₀ := by
  let α := contactLeft q VcMinus; let ω := contactRight q VcMinus VcPlus
  have hq_curve : IsW1PhiCurve ϕ q := (mem_normalizedMinimizerSet_iff.1 hq).1.1.1
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.1 (isOpen_openInterval α ω) t₀ ht₀
  let a := t₀ - r / 2; let b := t₀ + r / 2
  have hIcc_sub : Icc a b ⊆ openInterval α ω := fun t ht ↦ hr_ball (by
    dsimp only [a, b] at ht; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, hr_pos])
  have hIoo_sub : Ioo a b ⊆ openInterval α ω := Ioo_subset_Icc_self.trans hIcc_sub
  have ht₀_Ioo : t₀ ∈ Ioo a b := by dsimp only [a, b]; exact ⟨by linarith, by linarith⟩
  obtain ⟨c₀, hc₀⟩ := ((isWeakEulerLagrangeOn_contact hϕ hV hsep hq).mono hIoo_sub
    ).exists_ae_eq_add_integral_gradient ht₀_Ioo
  let p : ℝ → E := fun t ↦ c₀ + ∫ s in t₀..t, gradient V (q s)
  have hgrad_cont : Continuous (fun t ↦ gradient V (q t)) :=
    (continuous_gradient_of_contDiff hV).comp hq_curve.continuous
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (gradient V (q t)) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hgrad_cont.intervalIntegrable t₀ t)
      (hgrad_cont.stronglyMeasurableAtFilter _ _) hgrad_cont.continuousAt).const_add c₀
  have hp_cd : ContDiff ℝ 1 p := contDiff_one_iff_deriv.2 ⟨fun t ↦ (hp_deriv t).differentiableAt,
    by simpa only [show deriv p = fun t ↦ gradient V (q t) from
      funext fun t ↦ (hp_deriv t).deriv] using hgrad_cont⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := potential_gap_on_Icc hϕ hV.continuous hsep hq
    (by dsimp only [a, b]; linarith : a ≤ b) hIcc_sub
  obtain ⟨η, hη_pos, hη⟩ := hϕ.exists_pos_le_abs_of_le_energyDensity hδ_pos
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := hϕ.exists_pos_le_norm_momentumField_of_le_norm (E := E) hη_pos
  have hae_p : ∀ᵐ t ∂(volume.restrict (Ioo a b)), ε₀ ≤ ‖p t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae_restrict_of_subset
      hIoo_sub (ae_energy_eq_neg_on_contact hϕ hV.continuous hsep hq), hc₀] with t ht hen hmom
    have hG : δ ≤ energyDensity ϕ ‖deriv q t‖ := by
      rw [energy_apply] at hen; linarith [hδ t (Ioo_subset_Icc_self ht)]
    have hnorm := by simpa only [abs_of_nonneg (norm_nonneg _)] using hη ‖deriv q t‖ hG
    have hmom_ge := hε₀ (deriv q t) hnorm; rwa [hmom] at hmom_ge
  have hp_ne : ∀ t ∈ Ioo a b, p t ≠ 0 := fun t ht hp0 ↦ by
    have hnull : volume {s ∈ Ioo a b | ‖p s‖ < ε₀} = 0 := by
      rw [show {s ∈ Ioo a b | ‖p s‖ < ε₀} = {s | ‖p s‖ < ε₀} ∩ Ioo a b by ext; simp [and_comm],
        ← Measure.restrict_apply' measurableSet_Ioo]
      exact measure_mono_null (fun s hs ↦ not_le.2 hs) (ae_iff.1 hae_p)
    exact (isOpen_Ioo.inter (isOpen_lt (continuous_norm.comp hp_cd.continuous)
      continuous_const)).measure_ne_zero volume ⟨t, ht, by simp [hp0, hε₀_pos]⟩ hnull
  let v : ℝ → E := fun t ↦ momentumInv ϕ (p t)
  have hv_cd : ContDiffOn ℝ 1 v (Ioo a b) :=
    hϕ.contDiffOn_momentumInv_compl_zero.comp hp_cd.contDiffOn fun t ht ↦ hp_ne t ht
  have hv_ae : deriv q =ᵐ[volume.restrict (Ioo a b)] v := by
    filter_upwards [hc₀] with t ht
    have hinv := congrArg (momentumInv ϕ) ht; dsimp [v]; rwa [hϕ.momentumInv_momentumField] at hinv
  have hderiv_q : ∀ t ∈ Ioo a b, HasDerivAt q (v t) t := fun t ht ↦ by
    have hv_int : IntervalIntegrable v volume t₀ t := ContinuousOn.intervalIntegrable
      (hv_cd.continuousOn.mono fun s hs ↦ by
        rw [mem_uIcc] at hs; rcases hs with ⟨_, _⟩ | ⟨_, _⟩ <;>
          exact ⟨by linarith [ht₀_Ioo.1, ht.1], by linarith [ht₀_Ioo.2, ht.2]⟩)
    refine ((intervalIntegral.integral_hasDerivAt_right hv_int
      (hv_cd.continuousOn.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hv_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht))).const_add
      (q t₀)).congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun x hx ↦ ?_)
    have hsubx : uIoc t₀ x ⊆ Ioo a b := fun s hs ↦ by
      have hu := uIoc_subset_uIcc hs; rw [mem_uIcc] at hu
      rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;>
        exact ⟨by linarith [ht₀_Ioo.1, hx.1], by linarith [ht₀_Ioo.2, hx.2]⟩
    have hx_eq : ∫ s in t₀..x, deriv q s = ∫ s in t₀..x, v s := intervalIntegral.integral_congr_ae
      (((ae_restrict_iff' measurableSet_Ioo).1 hv_ae).mono fun s hs hm ↦ hs (hsubx hm))
    dsimp only; rw [← hx_eq, hq_curve.integral_eq_sub t₀ x]; abel
  have hq_cd2 : ContDiffOn ℝ 2 q (Ioo a b) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun t ht ↦ (hderiv_q t ht).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), hv_cd.congr fun t ht ↦ (hderiv_q t ht).deriv⟩
  exact ⟨hq_cd2.contDiffAt (isOpen_Ioo.mem_nhds ht₀_Ioo), (hp_deriv t₀).congr_of_eventuallyEq
    (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht₀_Ioo) fun u hu ↦ by
      dsimp only; rw [(hderiv_q u hu).deriv]; exact hϕ.momentumField_momentumInv (p u))⟩

/-- Classical `C²` regularity on `(α_q, ω_q)`. -/
theorem contDiffOn_two_contact :
    ContDiffOn ℝ 2 q (openInterval (contactLeft q VcMinus) (contactRight q VcMinus VcPlus)) :=
  fun _ ht₀ ↦
    (contDiffAt_and_hasDerivAt_momentumField_on_contact hϕ hV hsep hq ht₀).1.contDiffWithinAt

/-- Classical Euler–Lagrange equation `(ϕ(‖q'(t)‖) q'(t))' = ∇V(q(t))` on `(α_q, ω_q)`. -/
theorem hasDerivAt_momentumField_on_contact :
    ∀ t ∈ openInterval (contactLeft q VcMinus) (contactRight q VcMinus VcPlus),
      HasDerivAt (fun s ↦ momentumField ϕ (deriv q s)) (gradient V (q t)) t :=
  fun _ ht₀ ↦ (contDiffAt_and_hasDerivAt_momentumField_on_contact hϕ hV hsep hq ht₀).2

/-- Pointwise everywhere energy conservation `E_q(t) = -c` on `(α_q, ω_q)`. -/
theorem energy_eq_neg_on_contact :
    ∀ t ∈ openInterval (contactLeft q VcMinus) (contactRight q VcMinus VcPlus),
      energy ϕ V q (deriv q) t = -c := by
  have hcd := contDiffOn_two_contact hϕ hV hsep hq
  exact Measure.eqOn_open_of_ae_eq (ae_energy_eq_neg_on_contact hϕ hV.continuous hsep hq)
    (isOpen_openInterval _ _) (hϕ.continuousOn_energy hV.continuous hcd.continuousOn
      (hcd.continuousOn_deriv_of_isOpen (isOpen_openInterval _ _) (by norm_num)))
    continuousOn_const

end ClassicalRegularity

/-! ### `IsCConnection`, `IsMinimalCConnection`, and existence theorem -/

section Connections

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A `c`-connection between `VcMinus` and `VcPlus` with contact times `α < ω`. -/
def IsCConnection (ϕ : ℝ → ℝ) (V : E → ℝ) (c : ℝ) (VcMinus VcPlus : Set E)
    (α ω : EReal) (q : ℝ → E) : Prop :=
  α < ω ∧ (∃ M : ℝ, ∀ t ∈ openInterval α ω, ‖q t‖ ≤ M) ∧
  ContDiffOn ℝ 1 q (closedInterval α ω) ∧ ContDiffOn ℝ 2 q (openInterval α ω) ∧
  (∀ t ∈ openInterval α ω, HasDerivAt (fun s ↦ momentumField ϕ (deriv q s)) (gradient V (q t)) t) ∧
  (∀ t ∈ openInterval α ω, c < V (q t) ∧ energy ϕ V q (deriv q) t = -c) ∧
  Tendsto (fun t ↦ Metric.infDist (q t) VcMinus) (rightAt α) (𝓝 0) ∧
  Tendsto (fun t ↦ Metric.infDist (q t) VcPlus) (leftAt ω) (𝓝 0)

theorem isCConnection_def (ϕ : ℝ → ℝ) (V : E → ℝ) (c : ℝ) (VcMinus VcPlus : Set E)
    (α ω : EReal) (q : ℝ → E) : IsCConnection ϕ V c VcMinus VcPlus α ω q =
      (α < ω ∧ (∃ M : ℝ, ∀ t ∈ openInterval α ω, ‖q t‖ ≤ M) ∧
      ContDiffOn ℝ 1 q (closedInterval α ω) ∧ ContDiffOn ℝ 2 q (openInterval α ω) ∧
      (∀ t ∈ openInterval α ω, HasDerivAt (fun s ↦ momentumField ϕ (deriv q s))
        (gradient V (q t)) t) ∧ (∀ t ∈ openInterval α ω, c < V (q t) ∧
        energy ϕ V q (deriv q) t = -c) ∧ Tendsto (fun t ↦ Metric.infDist (q t) VcMinus)
        (rightAt α) (𝓝 0) ∧ Tendsto (fun t ↦ Metric.infDist (q t) VcPlus) (leftAt ω) (𝓝 0)) := rfl

@[simp, grind =]
theorem isCConnection_iff {ϕ : ℝ → ℝ} {V : E → ℝ} {c : ℝ} {VcMinus VcPlus : Set E}
    {α ω : EReal} {q : ℝ → E} : IsCConnection ϕ V c VcMinus VcPlus α ω q ↔
      α < ω ∧ (∃ M : ℝ, ∀ t ∈ openInterval α ω, ‖q t‖ ≤ M) ∧
      ContDiffOn ℝ 1 q (closedInterval α ω) ∧ ContDiffOn ℝ 2 q (openInterval α ω) ∧
      (∀ t ∈ openInterval α ω, HasDerivAt (fun s ↦ momentumField ϕ (deriv q s))
        (gradient V (q t)) t) ∧ (∀ t ∈ openInterval α ω, c < V (q t) ∧
        energy ϕ V q (deriv q) t = -c) ∧ Tendsto (fun t ↦ Metric.infDist (q t) VcMinus)
        (rightAt α) (𝓝 0) ∧ Tendsto (fun t ↦ Metric.infDist (q t) VcPlus) (leftAt ω) (𝓝 0) :=
  Iff.rfl

/-- A minimal `c`-connection between `VcMinus` and `VcPlus`. -/
def IsMinimalCConnection (ϕ : ℝ → ℝ) (V : E → ℝ) (c : ℝ) (VcMinus VcPlus : Set E)
    (α ω : EReal) (q : ℝ → E) : Prop :=
  IsCConnection ϕ V c VcMinus VcPlus α ω q ∧
    actionOn ϕ V c (openInterval α ω) q = minAction ϕ V c VcMinus VcPlus

theorem isMinimalCConnection_def (ϕ : ℝ → ℝ) (V : E → ℝ) (c : ℝ) (VcMinus VcPlus : Set E)
    (α ω : EReal) (q : ℝ → E) : IsMinimalCConnection ϕ V c VcMinus VcPlus α ω q =
      (IsCConnection ϕ V c VcMinus VcPlus α ω q ∧
        actionOn ϕ V c (openInterval α ω) q = minAction ϕ V c VcMinus VcPlus) := rfl

@[simp, grind =]
theorem isMinimalCConnection_iff {ϕ : ℝ → ℝ} {V : E → ℝ} {c : ℝ} {VcMinus VcPlus : Set E}
    {α ω : EReal} {q : ℝ → E} : IsMinimalCConnection ϕ V c VcMinus VcPlus α ω q ↔
      IsCConnection ϕ V c VcMinus VcPlus α ω q ∧
        actionOn ϕ V c (openInterval α ω) q = minAction ϕ V c VcMinus VcPlus := Iff.rfl

end Defs

namespace IsCConnection

section Projections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ϕ : ℝ → ℝ} {V : E → ℝ} {c : ℝ} {VcMinus VcPlus : Set E} {α ω : EReal} {q : ℝ → E}

theorem lt (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q) : α < ω := hc.1
theorem bounded (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q) :
    ∃ M : ℝ, ∀ t ∈ openInterval α ω, ‖q t‖ ≤ M := hc.2.1
theorem contDiffOn_one (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q) :
    ContDiffOn ℝ 1 q (closedInterval α ω) := hc.2.2.1
theorem contDiffOn_two (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q) :
    ContDiffOn ℝ 2 q (openInterval α ω) := hc.2.2.2.1
theorem hasDerivAt_momentumField (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q) :
    ∀ t ∈ openInterval α ω, HasDerivAt (fun s ↦ momentumField ϕ (deriv q s)) (gradient V (q t)) t :=
  hc.2.2.2.2.1
theorem lt_potential (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q) :
    ∀ t ∈ openInterval α ω, c < V (q t) := fun t ht ↦ (hc.2.2.2.2.2.1 t ht).1
theorem energy_eq_neg (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q) :
    ∀ t ∈ openInterval α ω, energy ϕ V q (deriv q) t = -c := fun t ht ↦ (hc.2.2.2.2.2.1 t ht).2
theorem tendsto_infDist_rightAt (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q) :
    Tendsto (fun t ↦ Metric.infDist (q t) VcMinus) (rightAt α) (𝓝 0) := hc.2.2.2.2.2.2.1
theorem tendsto_infDist_leftAt (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q) :
    Tendsto (fun t ↦ Metric.infDist (q t) VcPlus) (leftAt ω) (𝓝 0) := hc.2.2.2.2.2.2.2

/-- Every `c`-connection is a weak Euler–Lagrange solution on `(α, ω)`. -/
theorem isWeakEulerLagrangeOn (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q) {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) (hV : ContDiff ℝ 1 V) :
    IsWeakEulerLagrangeOn ϕ V ⟨openInterval α ω, isOpen_openInterval α ω⟩ q (deriv q) :=
  IsWeakEulerLagrangeOn.of_classical (hϕ.continuous_momentumField.comp_continuousOn
      (hc.contDiffOn_two.continuousOn_deriv_of_isOpen (isOpen_openInterval α ω) (by norm_num)))
    ((continuous_gradient_of_contDiff hV).comp_continuousOn hc.contDiffOn_two.continuousOn)
    hc.hasDerivAt_momentumField

private lemma nhdsGT_le_nhdsWithin_closedInterval (hlt : α < ω) {a : ℝ} (ha : α = (a : EReal)) :
    𝓝[>] a ≤ 𝓝[closedInterval α ω] a := le_inf nhdsWithin_le_nhds (le_principal_iff.2
  ((by simpa [ha] using eventually_mem_openInterval_rightAt hlt :
      ∀ᶠ t in 𝓝[>] a, t ∈ openInterval α ω).mono fun _ ht ↦
    openInterval_subset_closedInterval α ω ht))

private lemma nhdsLT_le_nhdsWithin_closedInterval (hlt : α < ω) {b : ℝ} (hb : ω = (b : EReal)) :
    𝓝[<] b ≤ 𝓝[closedInterval α ω] b := le_inf nhdsWithin_le_nhds (le_principal_iff.2
  ((by simpa [hb] using eventually_mem_openInterval_leftAt hlt :
      ∀ᶠ t in 𝓝[<] b, t ∈ openInterval α ω).mono fun _ ht ↦
    openInterval_subset_closedInterval α ω ht))

/-- Contact membership `q a ∈ VcMinus` at a finite left contact time `α = a`. -/
theorem mem_vcMinus_of_coe (hM_closed : IsClosed VcMinus) (hM_ne : VcMinus.Nonempty)
    (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q) {a : ℝ} (ha : α = (a : EReal)) :
    q a ∈ VcMinus := by
  have hcont := (Metric.continuous_infDist_pt VcMinus).continuousAt.comp_continuousWithinAt
    (hc.contDiffOn_one.continuousOn a ⟨ha.le, (ha ▸ hc.lt.le)⟩)
  exact (hM_closed.mem_iff_infDist_zero hM_ne).2 (tendsto_nhds_unique
    (hcont.tendsto.mono_left (nhdsGT_le_nhdsWithin_closedInterval hc.lt ha))
    (by have h := hc.tendsto_infDist_rightAt; rw [ha, rightAt_coe] at h; exact h))

/-- Contact membership `q b ∈ VcPlus` at a finite right contact time `ω = b`. -/
theorem mem_vcPlus_of_coe (hP_closed : IsClosed VcPlus) (hP_ne : VcPlus.Nonempty)
    (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q) {b : ℝ} (hb : ω = (b : EReal)) :
    q b ∈ VcPlus := by
  have hcont := (Metric.continuous_infDist_pt VcPlus).continuousAt.comp_continuousWithinAt
    (hc.contDiffOn_one.continuousOn b ⟨(hb ▸ hc.lt.le), hb.ge⟩)
  exact (hP_closed.mem_iff_infDist_zero hP_ne).2 (tendsto_nhds_unique
    (hcont.tendsto.mono_left (nhdsLT_le_nhdsWithin_closedInterval hc.lt hb))
    (by have h := hc.tendsto_infDist_leftAt; rw [hb, leftAt_coe] at h; exact h))

end Projections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- Vanishing velocity limit `q'(t) → 0` as `t → α⁺`. -/
theorem tendsto_deriv_rightAt_zero {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {V : E → ℝ} (hV : Continuous V) {c : ℝ} {VcMinus VcPlus : Set E} (hM_ne : VcMinus.Nonempty)
    (hM_sub : VcMinus ⊆ sublevel V c) {α ω : EReal} {q : ℝ → E}
    (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q) : Tendsto (deriv q) (rightAt α) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hc.bounded; have hev := eventually_mem_openInterval_rightAt hc.lt
  exact hϕ.tendsto_zero_of_energy_eq_neg hV hM_ne hM_sub (hev.mono fun t ht ↦ hM t ht)
    (hev.mono fun t ht ↦ (hc.lt_potential t ht).le)
    (hev.mono fun t ht ↦ by simpa [energy_apply] using hc.energy_eq_neg t ht)
    hc.tendsto_infDist_rightAt

/-- Vanishing velocity limit `q'(t) → 0` as `t → ω⁻`. -/
theorem tendsto_deriv_leftAt_zero {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {V : E → ℝ} (hV : Continuous V) {c : ℝ} {VcMinus VcPlus : Set E} (hP_ne : VcPlus.Nonempty)
    (hP_sub : VcPlus ⊆ sublevel V c) {α ω : EReal} {q : ℝ → E}
    (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q) : Tendsto (deriv q) (leftAt ω) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hc.bounded; have hev := eventually_mem_openInterval_leftAt hc.lt
  exact hϕ.tendsto_zero_of_energy_eq_neg hV hP_ne hP_sub (hev.mono fun t ht ↦ hM t ht)
    (hev.mono fun t ht ↦ (hc.lt_potential t ht).le)
    (hev.mono fun t ht ↦ by simpa [energy_apply] using hc.energy_eq_neg t ht)
    hc.tendsto_infDist_leftAt

/-- Vanishing one-sided endpoint derivatives `derivWithin q (closedInterval α ω)` at finite
contact times. -/
theorem derivWithin_eq_zero_of_coe {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : Continuous V) {c : ℝ}
    {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus)
    {α ω : EReal} {q : ℝ → E} (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q) :
    (∀ a : ℝ, α = (a : EReal) → derivWithin q (closedInterval α ω) a = 0) ∧
    (∀ b : ℝ, ω = (b : EReal) → derivWithin q (closedInterval α ω) b = 0) := by
  have hcont_d :=
    hc.contDiffOn_one.continuousOn_derivWithin (uniqueDiffOn_closedInterval hc.lt) le_rfl
  have heq_open : ∀ t ∈ openInterval α ω, derivWithin q (closedInterval α ω) t = deriv q t :=
    fun t ht ↦ derivWithin_of_mem_nhds (mem_nhds_iff.2 ⟨openInterval α ω,
      openInterval_subset_closedInterval α ω, isOpen_openInterval α ω, ht⟩)
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have ht1 := (hcont_d a ⟨ha.le, (ha ▸ hc.lt.le)⟩).tendsto.mono_left
      (nhdsGT_le_nhdsWithin_closedInterval hc.lt ha)
    have h0 : Tendsto (deriv q) (𝓝[>] a) (𝓝 0) := by
      simpa [ha] using hc.tendsto_deriv_rightAt_zero hϕ hV hsep.nonempty_left
        hsep.subset_sublevel_left
    exact tendsto_nhds_unique ht1 (h0.congr' (Filter.Eventually.mono
      (by simpa [ha] using eventually_mem_openInterval_rightAt hc.lt) fun t ht ↦
        (heq_open t ht).symm))
  · have ht1 := (hcont_d b ⟨(hb ▸ hc.lt.le), hb.ge⟩).tendsto.mono_left
      (nhdsLT_le_nhdsWithin_closedInterval hc.lt hb)
    have h0 : Tendsto (deriv q) (𝓝[<] b) (𝓝 0) := by
      simpa [hb] using hc.tendsto_deriv_leftAt_zero hϕ hV hsep.nonempty_right
        hsep.subset_sublevel_right
    exact tendsto_nhds_unique ht1 (h0.congr' (Filter.Eventually.mono
      (by simpa [hb] using eventually_mem_openInterval_leftAt hc.lt) fun t ht ↦
        (heq_open t ht).symm))

end IsCConnection

private lemma hasDerivAt_zero_and_continuousAt_deriv_of_const_left {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ϕ : ℝ → ℝ} {q : ℝ → E}
    (hq_curve : IsW1PhiCurve ϕ q) {a : ℝ} (hconst : ∀ t ≤ a, q t = q a)
    (hlim : Tendsto (deriv q) (𝓝[>] a) (𝓝 0)) :
    HasDerivAt q 0 a ∧ ContinuousAt (deriv q) a := by
  have hleft_hd := (hasDerivWithinAt_const a (Iic a) (q a)).congr (fun t ht ↦ hconst t ht) rfl
  have hright_hd : HasDerivWithinAt q 0 (Ioi a) a := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlim (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    have hta : a < t := ht.1; have hta_pos : 0 < t - a := sub_pos.2 hta
    rw [Real.dist_eq, abs_of_pos hta_pos] at hdist
    have hi : ∫ s in a..t, ‖deriv q s‖ ≤ ∫ _ in a..t, (ε / 2) := by
      rw [intervalIntegral.integral_of_le hta.le, intervalIntegral.integral_of_le hta.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_on (hq_curve.memW1PhiLoc.integrableOn_deriv_Ioo a t).norm
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun s hs ↦ by
          have h1 := hδ_spec hs.1
            (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]; linarith [hs.2])
          simpa [Real.dist_eq] using h1.le
    have hnl := (intervalIntegral.norm_integral_le_integral_norm hta.le).trans hi
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm,
      hq_curve.integral_eq_sub a t] at hnl
    rw [slope_def_module, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hta_pos.le)]
    calc (t - a)⁻¹ * ‖q t - q a‖ ≤ (t - a)⁻¹ * ((ε / 2) * (t - a)) :=
          mul_le_mul_of_nonneg_left hnl (inv_nonneg.2 hta_pos.le)
      _ = ε / 2 := by field_simp [hta_pos.ne']
      _ < ε := half_lt_self hε
  have hd_a : HasDerivAt q 0 a := by
    have huni := hleft_hd.union (hasDerivWithinAt_Ioi_iff_Ici.1 hright_hd)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at huni
  refine ⟨hd_a, ?_⟩
  rw [ContinuousAt, hd_a.deriv, ← nhdsWithin_univ, ← Iic_union_Ioi (a := a), nhdsWithin_union,
    tendsto_sup]
  refine ⟨tendsto_const_nhds.congr' (Filter.Eventually.mono self_mem_nhdsWithin
    fun t (ht : t ≤ a) ↦ ?_), hlim⟩
  rcases eq_or_lt_of_le ht with rfl | hlt_a
  · exact hd_a.deriv.symm
  · have hev : q =ᶠ[𝓝 t] fun _ ↦ q a :=
      Filter.Eventually.mono (Iio_mem_nhds hlt_a) fun s (hs : s < a) ↦ hconst s hs.le
    exact (by rw [hev.deriv_eq, deriv_const'] : deriv q t = 0).symm

private lemma diffAt_and_contDeriv_of_isOpen_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℝ → E} {t : ℝ} {U : Set ℝ} (hU : IsOpen U) (ht : t ∈ U) {y : E}
    (hc : ∀ s ∈ U, q s = y) : DifferentiableAt ℝ q t ∧ ContinuousAt (deriv q) t := by
  have h0 : deriv q =ᶠ[𝓝 t] fun _ ↦ (0 : E) := Filter.Eventually.mono (hU.mem_nhds ht) fun s hs ↦ by
    have hevs : q =ᶠ[𝓝 s] fun _ ↦ y := Filter.Eventually.mono (hU.mem_nhds hs) hc
    rw [hevs.deriv_eq, deriv_const']
  exact ⟨((hasDerivAt_const t y).congr_of_eventuallyEq
    (Filter.Eventually.mono (hU.mem_nhds ht) hc)).differentiableAt,
    continuousAt_const.congr h0.symm⟩

section Existence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V)
  {c R : ℝ} {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus)

include hϕ hV hsep

/-- Every normalized minimizer `q ∈ normalizedMinimizerSet` is globally `C¹` on `ℝ` and in
particular `C¹` on `closedInterval (contactLeft q VcMinus) (contactRight q VcMinus VcPlus)`. -/
theorem contDiff_one_of_mem_normalizedMinimizerSet {q : ℝ → E}
    (hq : q ∈ normalizedMinimizerSet ϕ V c R VcMinus VcPlus) : ContDiff ℝ 1 q := by
  let α := contactLeft q VcMinus; let ω := contactRight q VcMinus VcPlus
  have hlt := contactLeft_lt_contactRight hϕ hV.continuous hsep hq
  have hm := mem_normalizedMinimizerSet_iff.1 hq
  have hcd2 := contDiffOn_two_contact hϕ hV hsep hq
  have hen := energy_eq_neg_on_contact hϕ hV hsep hq
  have hpot := lt_potential_on_openInterval_contact hϕ hV.continuous hsep hq
  have hlim_left : Tendsto (deriv q) (rightAt α) (𝓝 0) := hϕ.tendsto_zero_of_energy_eq_neg
    hV.continuous hsep.nonempty_left hsep.subset_sublevel_left
    ((eventually_mem_openInterval_rightAt hlt).mono fun t _ ↦ hm.2.2.2 t)
    ((eventually_mem_openInterval_rightAt hlt).mono fun t ht ↦ (hpot t ht).le)
    ((eventually_mem_openInterval_rightAt hlt).mono fun t ht ↦
      by simpa [energy_apply] using hen t ht)
    (tendsto_infDist_rightAt_contactLeft hϕ hV.continuous hsep hq)
  have hlim_right : Tendsto (deriv q) (leftAt ω) (𝓝 0) := hϕ.tendsto_zero_of_energy_eq_neg
    hV.continuous hsep.nonempty_right hsep.subset_sublevel_right
    ((eventually_mem_openInterval_leftAt hlt).mono fun t _ ↦ hm.2.2.2 t)
    ((eventually_mem_openInterval_leftAt hlt).mono fun t ht ↦ (hpot t ht).le)
    ((eventually_mem_openInterval_leftAt hlt).mono fun t ht ↦
      by simpa [energy_apply] using hen t ht)
    (tendsto_infDist_leftAt_contactRight hϕ hV.continuous hsep hq)
  have hderiv_right : ∀ b : ℝ, ω = (b : EReal) →
      HasDerivAt q 0 b ∧ ContinuousAt (deriv q) b := fun b hb ↦ by
    let qneg : ℝ → E := fun t ↦ q (-t)
    have hlim_neg : Tendsto (deriv qneg) (𝓝[>] (-b)) (𝓝 0) := by
      have hneg0 : Tendsto (fun t ↦ -deriv q t) (𝓝[<] b) (𝓝 0) := by
        simpa using (by simpa [hb] using hlim_right : Tendsto (deriv q) (𝓝[<] b) (𝓝 0)).neg
      exact (hneg0.comp (tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.continuousAt (x := -b)).tendsto
        |>.mono_left nhdsWithin_le_nhds |>.trans_eq (by simp),
        eventually_nhdsWithin_of_forall fun t (ht : -b < t) ↦ neg_lt.1 ht⟩)).congr
        fun t ↦ (deriv_comp_neg q t).symm
    obtain ⟨hd, hcont⟩ := hasDerivAt_zero_and_continuousAt_deriv_of_const_left
      (hm.1.1.1.neg_comp hϕ) (fun t ht ↦ (eq_const_of_contactRight_le hϕ hV.continuous hsep hq hb
        (by linarith)).trans (by simp)) hlim_neg
    refine ⟨((hd.scomp b (hasDerivAt_neg b)).congr_of_eventuallyEq (Eventually.of_forall
      fun t ↦ show q t = (qneg ∘ Neg.neg) t by simp [qneg])).congr_deriv (by simp), ?_⟩
    rw [show deriv q = fun t ↦ -deriv qneg (-t) from funext fun t ↦ by simp [qneg, deriv_comp_neg]]
    exact (hcont.comp continuous_neg.continuousAt).neg
  rw [contDiff_one_iff_deriv]
  have hpoint : ∀ t : ℝ, DifferentiableAt ℝ q t ∧ ContinuousAt (deriv q) t := fun t ↦ by
    by_cases ht_open : t ∈ openInterval α ω
    · exact ⟨((hcd2 t ht_open).contDiffAt ((isOpen_openInterval α ω).mem_nhds ht_open)
          ).differentiableAt (by norm_num), (hcd2.continuousOn_deriv_of_isOpen
          (isOpen_openInterval α ω) (by norm_num)).continuousAt
          ((isOpen_openInterval α ω).mem_nhds ht_open)⟩
    · simp only [mem_openInterval_iff, not_and, not_lt] at ht_open
      by_cases htα : (t : EReal) ≤ α
      · cases hα : α using EReal.rec with
        | bot => exact absurd (hα ▸ htα) (EReal.coe_ne_bot t ∘ le_bot_iff.1)
        | top => exact absurd hα (contactLeft_ne_top q VcMinus)
        | coe a =>
          rcases eq_or_lt_of_le (EReal.coe_le_coe_iff.1 (hα ▸ htα)) with hta | hlt_a
          · subst hta
            obtain ⟨hd, hc⟩ := hasDerivAt_zero_and_continuousAt_deriv_of_const_left hm.1.1.1
              (fun s hs ↦ eq_const_of_le_contactLeft hϕ hV.continuous hsep hq hα hs)
              (by simpa [hα] using hlim_left)
            exact ⟨hd.differentiableAt, hc⟩
          · exact diffAt_and_contDeriv_of_isOpen_const isOpen_Iio hlt_a fun s (hs : s < a) ↦
              eq_const_of_le_contactLeft hϕ hV.continuous hsep hq hα hs.le
      · push Not at htα; have htω := ht_open htα
        cases hω : ω using EReal.rec with
        | bot => exact absurd hω (contactRight_ne_bot q VcMinus VcPlus)
        | top => exact absurd (hω ▸ htω) (EReal.coe_ne_top t ∘ top_le_iff.1)
        | coe b =>
          rcases eq_or_lt_of_le (EReal.coe_le_coe_iff.1 (hω ▸ htω)) with hbt | hgt_b
          · rw [← hbt]; exact ⟨(hderiv_right b hω).1.differentiableAt, (hderiv_right b hω).2⟩
          · exact diffAt_and_contDeriv_of_isOpen_const isOpen_Ioi hgt_b fun s (hs : b < s) ↦
              eq_const_of_contactRight_le hϕ hV.continuous hsep hq hω hs.le
  exact ⟨fun t ↦ (hpoint t).1, continuous_iff_continuousAt.2 fun t ↦ (hpoint t).2⟩

/-- Every normalized minimizer `q ∈ normalizedMinimizerSet` is a minimal `c`-connection with
its contact times `contactLeft q VcMinus` and `contactRight q VcMinus VcPlus`. -/
theorem isMinimalCConnection_of_mem_normalizedMinimizerSet {q : ℝ → E}
    (hq : q ∈ normalizedMinimizerSet ϕ V c R VcMinus VcPlus) :
    IsMinimalCConnection ϕ V c VcMinus VcPlus
      (contactLeft q VcMinus) (contactRight q VcMinus VcPlus) q :=
  ⟨⟨contactLeft_lt_contactRight hϕ hV.continuous hsep hq,
    ⟨R, fun t _ ↦ (mem_normalizedMinimizerSet_iff.1 hq).2.2.2 t⟩,
    (contDiff_one_of_mem_normalizedMinimizerSet hϕ hV hsep hq).contDiffOn,
    contDiffOn_two_contact hϕ hV hsep hq, hasDerivAt_momentumField_on_contact hϕ hV hsep hq,
    fun t ht ↦ ⟨lt_potential_on_openInterval_contact hϕ hV.continuous hsep hq t ht,
      energy_eq_neg_on_contact hϕ hV hsep hq t ht⟩,
    tendsto_infDist_rightAt_contactLeft hϕ hV.continuous hsep hq,
    tendsto_infDist_leftAt_contactRight hϕ hV.continuous hsep hq⟩,
   actionOn_contact_eq_minAction hϕ hV.continuous hsep hq⟩

/-- Existence of a bounded minimal `c`-connection. -/
theorem exists_minimalCConnection_bounded
    (hJ : HasBoundedMinimization (actionFun ϕ V c) (admissibleSet ϕ V c VcMinus VcPlus) R) :
    ∃ α ω : EReal, ∃ q : ℝ → E, IsMinimalCConnection ϕ V c VcMinus VcPlus α ω q ∧
      ∀ t ∈ closedInterval α ω, ‖q t‖ ≤ R := by
  obtain ⟨q, hq⟩ := nonempty_normalizedMinimizerSet hϕ hV.continuous hsep hJ
  exact ⟨contactLeft q VcMinus, contactRight q VcMinus VcPlus, q,
    isMinimalCConnection_of_mem_normalizedMinimizerSet hϕ hV hsep hq,
    fun t _ ↦ (mem_normalizedMinimizerSet_iff.1 hq).2.2.2 t⟩

/-- Existence of a minimal `c`-connection. -/
theorem exists_minimalCConnection
    (hJ : HasBoundedMinimization (actionFun ϕ V c) (admissibleSet ϕ V c VcMinus VcPlus) R) :
    ∃ α ω : EReal, ∃ q : ℝ → E, IsMinimalCConnection ϕ V c VcMinus VcPlus α ω q := by
  obtain ⟨α, ω, q, hmin, _⟩ := exists_minimalCConnection_bounded hϕ hV hsep hJ
  exact ⟨α, ω, q, hmin⟩

end Existence

end Connections

/-! ### Positive and negative `[Nontrivial]` witnesses -/

section Witnesses

private lemma isQuasilinearProfile_const_two : IsQuasilinearProfile (fun _ : ℝ ↦ 2) 2 2 := by
  refine IsQuasilinearProfile.mk_of_bounds contDiffOn_const (fun _ _ ↦ zero_lt_two)
    one_lt_two le_rfl fun s _ ↦ ?_
  have hd : HasDerivAt (fun r : ℝ ↦ (2 : ℝ) * r) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
  rw [hd.deriv, div_self two_ne_zero]; norm_num

private lemma nFunctionOfDensity_const_two (s : ℝ) :
    nFunctionOfDensity (fun _ : ℝ ↦ (2 : ℝ)) s = s ^ 2 := by
  rw [nFunctionOfDensity_def]
  have hhd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 2) (x * 2) x := fun x ↦ by
    simpa [mul_comm] using hasDerivAt_pow 2 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hhd x)
    ((continuous_id.mul continuous_const).intervalIntegrable _ _)]; simp

/-- Positive `[Nontrivial]` witness for `normalizedMinimizerSet`, `IsMinimalCConnection`, and
`IsCConnection` on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
theorem normalizedMinimizerSet_and_minimalCConnection_witness (d : ℕ) [NeZero d] :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x - e₀‖ ^ 2 * ‖x + e₀‖ ^ 2
    (normalizedMinimizerSet (fun _ ↦ 2) V 0 9 {-e₀} {e₀}).Nonempty ∧
      ∃ α ω : EReal, ∃ q : ℝ → EuclideanSpace ℝ (Fin d),
        IsMinimalCConnection (fun _ ↦ 2) V 0 {-e₀} {e₀} α ω q := by
  intro e₀ V; have hϕ := isQuasilinearProfile_const_two; have hn : ‖e₀‖ = 1 := by simp [e₀]
  have hsep : IsSublevelSeparated V 0 {-e₀} {e₀} := isSublevelSeparated_doubleWell
  have hV_cd : ContDiff ℝ 1 V := ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).mul
    ((contDiff_norm_sq ℝ).comp (contDiff_id.add contDiff_const)) |>.of_le le_top
  let q₀ : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ if t ≤ 0 then -e₀ else if t ≤ 1 then (1 - t) • (-e₀) + t • e₀ else e₀
  have hq₀_curve : IsW1PhiCurve (fun _ ↦ 2) q₀ := by
    have heq : (fun t ↦ if t ≤ 0 then if (0 : ℝ) ≤ 1 then (1 - 0 : ℝ) • -e₀ + (0 : ℝ) • e₀
        else (1 - 1 : ℝ) • -e₀ + (1 : ℝ) • e₀ else if t ≤ 1 then (1 - t) • -e₀ + t • e₀
        else (1 - 1 : ℝ) • -e₀ + (1 : ℝ) • e₀) = q₀ := by
      ext t; by_cases h0 : t ≤ 0 <;> by_cases h2 : t ≤ 1 <;> simp [q₀, h0, h2]
    exact heq ▸ (((isW1PhiCurve_segment hϕ (-e₀) e₀).clampRight hϕ 1).clampLeft hϕ 0)
  have hq₀_mem : q₀ ∈ admissibleSet (fun _ ↦ 2) V 0 {-e₀} {e₀} := admissibleSet_tendsto
    ⟨hq₀_curve, fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩
    (tendsto_const_nhds.congr' <| Filter.Eventually.mono (Iic_mem_atBot 0) fun t (ht : t ≤ 0) ↦
      by simp [q₀, ht, Metric.infDist_singleton])
    (tendsto_const_nhds.congr' <| Filter.Eventually.mono (Ioi_mem_atTop 1) fun t (ht : 1 < t) ↦
      by simp [q₀, (by linarith : ¬ t ≤ 0), not_le.2 ht, Metric.infDist_singleton])
  have hq₀_act : actionFun (fun _ ↦ 2) V 0 q₀ ≤ 20 := by
    rw [actionFun_def, actionOn_def, Measure.restrict_univ]
    refine (lintegral_mono_ae (g := Set.indicator (Ioo 0 1) (fun _ ↦ (20 : ℝ≥0∞))) ?_).trans
      (by rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]; norm_num)
    filter_upwards [Measure.ae_ne volume 0, Measure.ae_ne volume 1] with t ht0 ht1
    rcases lt_or_gt_of_ne ht0 with htn | htp
    · have hev : q₀ =ᶠ[𝓝 t] fun _ ↦ -e₀ :=
        Filter.Eventually.mono (Iio_mem_nhds htn) fun s (hs : s < 0) ↦ by simp [q₀, hs.le]
      rw [hev.deriv_eq, deriv_const', norm_zero, hϕ.isNFunction.map_zero, hev.eq_of_nhds]; simp [V]
    · rcases lt_or_gt_of_ne ht1 with htl | htg
      · have hev : q₀ =ᶠ[𝓝 t] fun s ↦ (1 - s) • (-e₀) + s • e₀ := Filter.Eventually.mono
          (Ioo_mem_nhds htp htl) fun s hs ↦ by simp [q₀, not_le.2 hs.1, hs.2.le]
        have hd : HasDerivAt (fun s ↦ (1 - s) • (-e₀) + s • e₀) ((2 : ℝ) • e₀) t :=
          ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const (-e₀)).add
            ((hasDerivAt_id t).smul_const e₀)).congr_deriv (by module)
        have hqt_norm : ‖q₀ t‖ ≤ 1 := by
          simp only [q₀, not_le.2 htp, htl.le, ↓reduceIte]
          exact (norm_add_le _ _).trans_eq (by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.2 htl.le), abs_of_nonneg htp.le, norm_neg, hn]; ring)
        have h1 : ‖q₀ t - e₀‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hn])
        have h2 : ‖q₀ t + e₀‖ ≤ 2 := (norm_add_le _ _).trans (by linarith [hn])
        have hV_le : V (q₀ t) ≤ 16 := by
          dsimp [V]; exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2)
            (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg _) (by norm_num)).trans (by norm_num)
        rw [hev.deriv_eq, hd.deriv, nFunctionOfDensity_const_two, norm_smul,
          Real.norm_of_nonneg zero_le_two, hn, mul_one, sub_zero,
          Set.indicator_of_mem (⟨htp, htl⟩ : t ∈ Ioo 0 1)]
        exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (by norm_num : ENNReal.ofReal 20 ≤ 20)
      · have hev : q₀ =ᶠ[𝓝 t] fun _ ↦ e₀ := Filter.Eventually.mono (Ioi_mem_nhds htg)
          fun s (hs : 1 < s) ↦ by simp [q₀, (by linarith : ¬ s ≤ 0), not_le.2 hs]
        rw [hev.deriv_eq, deriv_const', norm_zero, hϕ.isNFunction.map_zero, hev.eq_of_nhds]
        simp [V]
  have hJ : HasBoundedMinimization (actionFun (fun _ ↦ 2) V 0)
      (admissibleSet (fun _ ↦ 2) V 0 {-e₀} {e₀}) 9 := by
    rw [hasBoundedMinimization_iff_forall_lt]; refine ⟨by norm_num, fun S hS ↦ ?_⟩
    have hS' : minAction (fun _ ↦ 2) V 0 {-e₀} {e₀} < min S 21 := lt_min hS
      (((iInf₂_le q₀ hq₀_mem : minAction _ _ _ _ _ ≤ _).trans hq₀_act).trans_lt (by norm_num))
    simp_rw [minAction_def, iInf_lt_iff] at hS'; obtain ⟨p, hp_mem, hp_act⟩ := hS'
    refine ⟨p, hp_mem, fun t₀ ↦ ?_, hp_act.trans_le (min_le_left _ _)⟩
    by_contra hgt; push Not at hgt
    obtain ⟨s, _, hs_dist⟩ := frequently_atBot.1
      ((mem_admissibleSet_iff_frequently.1 hp_mem).2.1 1 zero_lt_one) (t₀ - 1)
    have hps_norm : ‖p s‖ ≤ 2 := by
      rw [Metric.infDist_singleton, dist_eq_norm] at hs_dist
      calc ‖p s‖ = ‖(p s - (-e₀)) + (-e₀)‖ := by congr 1; abel
        _ ≤ ‖p s - (-e₀)‖ + ‖-e₀‖ := norm_add_le _ _
        _ ≤ 2 := by linarith [show ‖-e₀‖ = 1 by simp [hn]]
    obtain ⟨σ, τ, _, hστ, _, hσ_eq, hτ_eq, hmid⟩ := exists_crossing_up_Icc (by linarith : s ≤ t₀)
      hp_mem.1.1.continuous.norm.continuousOn (by linarith) hgt.le (by norm_num : (3 : ℝ) < 9)
    have hpot : ∀ t ∈ Ioo σ τ, (16 : ℝ) ≤ V (p t) - 0 := fun t ht ↦ by
      have h3 := (hmid t ht).1; have h1 : 2 ≤ ‖p t - e₀‖ := by linarith [norm_sub_norm_le (p t) e₀]
      have h2 : 2 ≤ ‖p t + e₀‖ := by
        have := norm_sub_norm_le (p t) (-e₀); rw [sub_neg_eq_add, norm_neg, hn] at this; linarith
      dsimp [V]; rw [sub_zero]
      exact (by norm_num : (16 : ℝ) = 2 ^ 2 * 2 ^ 2) ▸ mul_le_mul
        (pow_le_pow_left₀ (by norm_num) h1 2) (pow_le_pow_left₀ (by norm_num) h2 2)
        (by norm_num) (sq_nonneg _)
    have hc1 := (actionOn_Ioo_ge_of_sub_potential_ge hϕ hp_mem.1.1 hστ
      (by norm_num : (0 : ℝ) < 16) hpot).2
    have hdisp : (6 : ℝ) ≤ ‖p τ - p σ‖ := by linarith [norm_sub_norm_le (p τ) (p σ), hτ_eq, hσ_eq]
    have hcoeff : actionCoercivityCoeff 2 2 16 = 4 := by
      rw [actionCoercivityCoeff_def, min_self, show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num,
        show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have hfunc : actionCoercivityFunc (fun _ ↦ 2) 2 2 ‖p τ - p σ‖ = ‖p τ - p σ‖ := by
      rw [actionCoercivityFunc_def, min_self, nFunctionOfDensity_const_two,
        ← Real.rpow_natCast ‖p τ - p σ‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    rw [hcoeff, hfunc] at hc1
    have hbad := ((show (24 : ℝ≥0∞) = ENNReal.ofReal (4 * 6) by norm_num) ▸
      ((ENNReal.ofReal_le_ofReal (by linarith)).trans hc1).trans (actionOn_le_actionFun _ _)
      ).trans_lt (hp_act.trans_le (min_le_right _ _)); norm_num at hbad
  exact ⟨nonempty_normalizedMinimizerSet hϕ hV_cd.continuous hsep hJ,
    exists_minimalCConnection hϕ hV_cd hsep hJ⟩

/-- Negative `[Nontrivial]` witnesses for `normalizedMinimizerSet`, `IsCConnection`, and
`IsMinimalCConnection` on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
theorem not_connection_witnesses (d : ℕ) [NeZero d] :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x - e₀‖ ^ 2 * ‖x + e₀‖ ^ 2
    normalizedMinimizerSet (fun s ↦ 1 + s ^ 2) V 0 (1 / 2) {-e₀} {e₀} = ∅ ∧
      ¬ IsCConnection (fun _ ↦ 2) V 0 {-e₀} {e₀} 0 1 (fun t ↦ (2 * t - 1) • e₀) ∧
      ¬ IsMinimalCConnection (fun _ ↦ 2) V 0 {-e₀} {e₀} 0 1 (fun t ↦ (2 * t - 1) • e₀) := by
  intro e₀ V; have hn : ‖e₀‖ = 1 := by simp [e₀]
  have hnotC : ¬ IsCConnection (fun _ ↦ 2) V 0 {-e₀} {e₀} 0 1 (fun t ↦ (2 * t - 1) • e₀) := by
    intro hc
    have hen := hc.energy_eq_neg (1 / 2) (by
      rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
        show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, openInterval_coe_coe]; norm_num)
    have hd : HasDerivAt (fun t : ℝ ↦ (2 * t - 1) • e₀) ((2 : ℝ) • e₀) (1 / 2) :=
      ((((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).sub_const 1).smul_const e₀).congr_deriv (by simp)
    rw [energy_apply, hd.deriv, energyDensity_def, nFunctionOfDensity_const_two, norm_smul, hn,
      Real.norm_of_nonneg zero_le_two, mul_one, show V ((2 * (1 / 2 : ℝ) - 1) • e₀) = 1 by
        rw [show (2 * (1 / 2 : ℝ) - 1) • e₀ = 0 by norm_num]; simp [V, hn]] at hen
    norm_num at hen
  refine ⟨?_, hnotC, fun hm ↦ hnotC hm.1⟩
  ext p; simp only [mem_empty_iff_false, iff_false]; intro hmem
  have hp := mem_normalizedMinimizerSet_iff.1 hmem
  obtain ⟨t, ht⟩ := ((mem_admissibleSet_iff_frequently.1 hp.1).2.2 (1 / 4) (by norm_num)).exists
  rw [Metric.infDist_singleton, dist_eq_norm] at ht
  have htri : ‖e₀‖ - ‖p t‖ ≤ ‖p t - e₀‖ := by
    rw [← dist_zero_right e₀, ← dist_zero_right (p t)]
    calc dist e₀ 0 - dist (p t) 0 ≤ dist e₀ (p t) := sub_le_iff_le_add.2 (dist_triangle _ _ _)
      _ = ‖p t - e₀‖ := by rw [dist_comm, dist_eq_norm]
  linarith [hn, hp.2.2.2 t]

end Witnesses

end Papers.arxiv_2606_22031
