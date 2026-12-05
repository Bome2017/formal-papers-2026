module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Rayan Chouity, Charbel Hannoun, Jihad Fahs, Ibrahim Abou-Faycal,
  "On Linear Estimators for some Stable Vectors",
  arXiv:2601.09554 (v1), https://arxiv.org/abs/2601.09554.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2601_09554/README.md for full attribution and scope. -/

public import Papers.arxiv_2601_09554.LinearMixDefs
public import Papers.arxiv_2601_09554.LinearMixFourier
public import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Distributions.Stable.Support

/-!
# Regular Conditional Distribution and Conditional Mean for Linear-Mix Stable Models

This module connects the linear-mix symmetric `α`-stable (`SαS`) vector model `(X, Y)` from
Section II and Section III-A (`\label{th:linearcondexp}`, `\eqref{eq:condexpct}`) of Chouity,
Hannoun, Fahs, and Abou-Faycal, *On Linear Estimators for some Stable Vectors*
(`arXiv:2601.09554v1`), directly to Mathlib's genuine regular conditional distribution
`ProbabilityTheory.condDistrib` for all `α ∈ Ioc 0 2` (including the heavy-tailed regime
`0 < α ≤ 1` where `X` is not globally integrable), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_09554.hasLaw_linearMix_pair_withDensity`: joint Lebesgue density
  `linearMixJointPDFReal` of `(X, Y)` via Fubini and affine change of variables.
* `Papers.arxiv_2601_09554.integral_linearMixJointPDFReal_fst_eq`: marginalization of the joint
  density `∫ x, p_{X,Y}(x, y) = p_Y(y)` for every `y : ℝ`.
* `Papers.arxiv_2601_09554.isProbabilityMeasure_linearMixCondMeasure`,
  `Papers.arxiv_2601_09554.isMarkovKernel_linearMixCondKernel`,
  `Papers.arxiv_2601_09554.condDistrib_linearMixX_ae_eq`,
  `Papers.arxiv_2601_09554.condDistrib_linearMixX_ae_eq_withDensity`: identification of
  `condDistrib X Y P` with `linearMixCondKernel`.
* `Papers.arxiv_2601_09554.charFun_linearMixCondMeasure`: Fourier inversion identity for
  `charFun (linearMixCondMeasure ... y) t`.
* `Papers.arxiv_2601_09554.integrable_id_linearMixCondMeasure`,
  `Papers.arxiv_2601_09554.integral_linearMixCondMeasure`,
  `Papers.arxiv_2601_09554.integral_condDistrib_linearMix_ae_eq`: conditional first-moment
  integrability and evaluation `∫ x, x ∂(condDistrib X Y P y) = linearMixCondExp ... y` for all
  `α ∈ Ioc 0 2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Filter Complex
open scoped NNReal ENNReal Real Topology ProbabilityTheory FourierTransform RealInnerProductSpace

namespace Papers.arxiv_2601_09554

section JointAndConditionalDensity

private theorem isProbabilityMeasure_map_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private theorem linearMixScale_pos_of_snd {α : ℝ} (hα : 0 < α) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : c₂ ≠ 0)
    (γ₁ : ℝ≥0) {γ₂ : ℝ≥0} (hγ₂ : 0 < γ₂) :
    0 < linearMixScale α c₁ c₂ γ₁ γ₂ := by
  have hcomm : linearMixScale α c₁ c₂ γ₁ γ₂ = linearMixScale α c₂ c₁ γ₂ γ₁ := by
    ext
    simp only [coe_linearMixScale]
    rw [add_comm]
  rw [hcomm]
  exact linearMixScale_pos hα hc₂ hγ₂ γ₁

private theorem stablePDFReal_linearMixY_pos_of_snd {α : ℝ} (hα : α ∈ Ioc 0 2) (a₁ : ℝ)
    {a₂ : ℝ} (ha₂ : a₂ ≠ 0) (γ₁ : ℝ≥0) {γ₂ : ℝ≥0} (hγ₂ : 0 < γ₂) (y : ℝ) :
    0 < stablePDFReal α 0 (linearMixScale α a₁ a₂ γ₁ γ₂) 0 y :=
  stablePDFReal_pos_of_abs_lt_one hα (by simp)
    (linearMixScale_pos_of_snd hα.1 a₁ ha₂ γ₁ hγ₂) 0 y

private theorem lintegral_comp_mul_add {c : ℝ} (hc : c ≠ 0) (b : ℝ) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ u : ℝ, g (c * u + b)) = ENNReal.ofReal |c|⁻¹ * ∫⁻ y : ℝ, g y := by
  rw [← lintegral_map (f := fun v : ℝ ↦ g (v + b)) (g := (c * ·))
      (hg.comp (measurable_id.add_const b)) (measurable_const_mul c),
    Real.map_volume_mul_left hc, lintegral_smul_measure, smul_eq_mul, abs_inv]
  congr 1
  have hadd : (fun v : ℝ ↦ g (v + b)) = fun v : ℝ ↦ g (b + v) := by
    ext v; rw [add_comm]
  rw [hadd]
  exact lintegral_add_left_eq_self (μ := (volume : Measure ℝ)) g b

private theorem integral_comp_mul_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) (b : ℝ) {f : ℝ → E} (hf : AEStronglyMeasurable f volume) :
    (∫ u : ℝ, f (c * u + b)) = |c|⁻¹ • ∫ y : ℝ, f y := by
  have hadd : (fun u : ℝ ↦ f (c * u + b)) = fun u : ℝ ↦ f (b + c * u) := by
    ext u; rw [add_comm]
  have hmap_add : (volume : Measure ℝ).map (fun x : ℝ ↦ b + x) = volume :=
    map_add_left_eq_self volume b
  have hf_add : AEStronglyMeasurable (fun v : ℝ ↦ f (b + v)) volume :=
    (by rw [hmap_add]; exact hf : AEStronglyMeasurable f (volume.map (fun x : ℝ ↦ b +
      x))).comp_measurable
      (measurable_const_add b)
  have hmap := integral_map (μ := (volume : Measure ℝ)) (φ := (c * ·))
    (measurable_const_mul c).aemeasurable
    (by rw [Real.map_volume_mul_left hc]; exact hf_add.smul_measure _)
  rw [hadd, ← hmap, Real.map_volume_mul_left hc, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), abs_inv,
    integral_add_left_eq_self (μ := (volume : Measure ℝ)) f b]

private theorem integrable_comp_mul_add {E : Type*} [NormedAddCommGroup E]
    {c : ℝ} (hc : c ≠ 0) (b : ℝ) {f : ℝ → E} (hf : Integrable f volume) :
    Integrable (fun u : ℝ ↦ f (c * u + b)) volume :=
  (hf.comp_add_right b).comp_mul_left' hc

private theorem integrable_exp_neg_mul_abs_rpow_loc {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    Integrable (fun u : ℝ ↦ Real.exp (-(w * |u| ^ α))) := by
  have h0 : Integrable (fun u : ℝ ↦ Real.exp (-|u| ^ α)) := by
    simpa only [Real.rpow_zero, one_mul] using
      (integrable_abs_rpow_mul_exp_neg_abs_rpow_iff hα (q := 0)).mpr (by norm_num)
  have hc_pos : 0 < w ^ α⁻¹ := Real.rpow_pos_of_pos hw _
  refine (h0.comp_mul_left' hc_pos.ne').congr (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [abs_mul, abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg u),
    ← Real.rpow_mul hw.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]

private theorem stablePDFReal_zero_le_const {α : ℝ} (hα : α ∈ Ioc 0 2) {γ : ℝ≥0} (_hγ : 0 < γ)
    (x : ℝ) :
    stablePDFReal α 0 γ 0 x ≤
      (2 * π)⁻¹ * ∫ t : ℝ, Real.exp (-((γ : ℝ) ^ α * |t| ^ α)) := by
  rw [stablePDFReal_eq hα (by simp) γ 0 x]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hchar (t : ℝ) :
      cexp (-(t * x * I)) * cexp ((0 * t : ℝ) * I + stableCharacteristicExponent α 0 (γ * t)) =
        cexp (-(t * x * I)) * Complex.exp (-(((γ : ℝ) ^ α * |t| ^ α : ℝ) : ℂ)) := by
    have hψ : stableCharacteristicExponent α 0 (γ * t) =
        (-(((γ : ℝ) ^ α * |t| ^ α : ℝ) : ℂ)) := by
      apply Complex.ext
      · simp [hα.1.ne', abs_mul, NNReal.abs_eq,
          Real.mul_rpow (NNReal.coe_nonneg _) (abs_nonneg _)]
      · rw [stableCharacteristicExponent_im_eq_mul]
        simp
    rw [zero_mul, Complex.ofReal_zero, zero_mul, zero_add, hψ]
  simp_rw [hchar]
  have hnorm (t : ℝ) :
      ‖cexp (-(t * x * I)) * Complex.exp (-(((γ : ℝ) ^ α * |t| ^ α : ℝ) : ℂ))‖ =
        Real.exp (-((γ : ℝ) ^ α * |t| ^ α)) := by
    rw [norm_mul, ← neg_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
  calc (∫ t : ℝ, cexp (-(t * x * I)) *
          Complex.exp (-(((γ : ℝ) ^ α * |t| ^ α : ℝ) : ℂ))).re
      ≤ ‖∫ t : ℝ, cexp (-(t * x * I)) *
          Complex.exp (-(((γ : ℝ) ^ α * |t| ^ α : ℝ) : ℂ))‖ := Complex.re_le_norm _
    _ ≤ ∫ t : ℝ, ‖cexp (-(t * x * I)) *
          Complex.exp (-(((γ : ℝ) ^ α * |t| ^ α : ℝ) : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, Real.exp (-((γ : ℝ) ^ α * |t| ^ α)) := by
        simp_rw [hnorm]

private theorem linearMixJointPDFReal_affine_eq {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (ha₂₂ : a₂₂ ≠ 0) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0) (γ₁ γ₂ : ℝ≥0) (y z₁ : ℝ) :
    linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂
        (((a₁₁ * a₂₂ - a₁₂ * a₂₁) / a₂₂) * z₁ + (a₁₂ / a₂₂) * y) y =
      |a₁₁ * a₂₂ - a₁₂ * a₂₁|⁻¹ * (stablePDFReal α 0 γ₁ 0 z₁ *
        stablePDFReal α 0 γ₂ 0 ((y - a₂₁ * z₁) / a₂₂)) := by
  rw [linearMixJointPDFReal_apply]
  have hu₁ :
      (a₂₂ * (((a₁₁ * a₂₂ - a₁₂ * a₂₁) / a₂₂) * z₁ + (a₁₂ / a₂₂) * y) - a₁₂ * y) /
        (a₁₁ * a₂₂ - a₁₂ * a₂₁) = z₁ := by
    have hnum : a₂₂ * (((a₁₁ * a₂₂ - a₁₂ * a₂₁) / a₂₂) * z₁ + (a₁₂ / a₂₂) * y) - a₁₂ * y =
        (a₁₁ * a₂₂ - a₁₂ * a₂₁) * z₁ := by
      field_simp [ha₂₂]
      ring
    rw [hnum, mul_div_cancel_left₀ _ hdet]
  have hu₂ :
      (-a₂₁ * (((a₁₁ * a₂₂ - a₁₂ * a₂₁) / a₂₂) * z₁ + (a₁₂ / a₂₂) * y) + a₁₁ * y) /
        (a₁₁ * a₂₂ - a₁₂ * a₂₁) = (y - a₂₁ * z₁) / a₂₂ := by
    have hnum : -a₂₁ * (((a₁₁ * a₂₂ - a₁₂ * a₂₁) / a₂₂) * z₁ + (a₁₂ / a₂₂) * y) + a₁₁ * y =
        (a₁₁ * a₂₂ - a₁₂ * a₂₁) * ((y - a₂₁ * z₁) / a₂₂) := by
      field_simp [ha₂₂]
      ring
    rw [hnum, mul_div_cancel_left₀ _ hdet]
  rw [hu₁, hu₂, mul_assoc]

/-- Joint Lebesgue probability density of the linear-mix vector `(X, Y)`:
under `0 < α ≤ 2`, `a₂₂ ≠ 0`, `a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0`, `0 < γ₁`, and `0 < γ₂`, `(X, Y)` has
law `(volume : Measure (ℝ × ℝ)).withDensity (ENNReal.ofReal ∘ uncurry linearMixJointPDFReal)`. -/
theorem hasLaw_linearMix_pair_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z₁ Z₂ : Ω → ℝ} {α : ℝ} (hα : α ∈ Ioc 0 2) {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (ha₂₂ : a₂₂ ≠ 0) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0)
    {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hZ₁ : HasLaw Z₁ (stableMeasure α 0 γ₁ 0) P)
    (hZ₂ : HasLaw Z₂ (stableMeasure α 0 γ₂ 0) P)
    (hind : IndepFun Z₁ Z₂ P) :
    HasLaw (fun ω ↦ (linearMixX a₁₁ a₁₂ Z₁ Z₂ ω, linearMixY a₂₁ a₂₂ Z₁ Z₂ ω))
      ((volume : Measure (ℝ × ℝ)).withDensity
        (fun p ↦ ENNReal.ofReal (linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ p.1 p.2))) P := by
  let _ : IsProbabilityMeasure (stableMeasure α 0 γ₁ 0) :=
    isProbabilityMeasure_stableMeasure hα (by simp) γ₁ 0
  let _ : IsProbabilityMeasure P := hZ₁.isProbabilityMeasure
  have hXY_ae : AEMeasurable
      (fun ω ↦ (linearMixX a₁₁ a₁₂ Z₁ Z₂ ω, linearMixY a₂₁ a₂₂ Z₁ Z₂ ω)) P := by
    rw [linearMixX_def, linearMixY_def]
    exact ((hZ₁.aemeasurable.const_mul a₁₁).add (hZ₂.aemeasurable.const_mul a₁₂)).prodMk
      ((hZ₁.aemeasurable.const_mul a₂₁).add (hZ₂.aemeasurable.const_mul a₂₂))
  refine ⟨hXY_ae, ?_⟩
  ext E hE
  let d := a₁₁ * a₂₂ - a₁₂ * a₂₁
  let μ₁ := stableMeasure α 0 γ₁ 0
  let μ₂ := stableMeasure α 0 γ₂ 0
  let _ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_stableMeasure hα (by simp) γ₁ 0
  let _ : IsProbabilityMeasure μ₂ := isProbabilityMeasure_stableMeasure hα (by simp) γ₂ 0
  let T : ℝ × ℝ → ℝ × ℝ := fun z ↦ (a₁₁ * z.1 + a₁₂ * z.2, a₂₁ * z.1 + a₂₂ * z.2)
  have hT_meas : Measurable T := by fun_prop
  have hZ12 := (indepFun_iff_hasLaw_prodMk_prod hZ₁ hZ₂).mp hind
  have hcomp : (fun ω ↦ (linearMixX a₁₁ a₁₂ Z₁ Z₂ ω, linearMixY a₂₁ a₂₂ Z₁ Z₂ ω)) =
      T ∘ (fun ω ↦ (Z₁ ω, Z₂ ω)) := by
    ext ω <;> simp [T, linearMixX_apply, linearMixY_apply]
  have hmap_eq :
      P.map (fun ω ↦ (linearMixX a₁₁ a₁₂ Z₁ Z₂ ω, linearMixY a₂₁ a₂₂ Z₁ Z₂ ω)) E =
        (μ₁.prod μ₂) (T ⁻¹' E) := by
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hT_meas.aemeasurable hZ12.aemeasurable,
      hZ12.map_eq, Measure.map_apply hT_meas hE]
  rw [hmap_eq, Measure.prod_apply (hT_meas hE)]
  let f₁ : ℝ → ℝ≥0∞ := fun z₁ ↦ ENNReal.ofReal (stablePDFReal α 0 γ₁ 0 z₁)
  let f₂ : ℝ → ℝ≥0∞ := fun z₂ ↦ ENNReal.ofReal (stablePDFReal α 0 γ₂ 0 z₂)
  have hf₁_meas : Measurable f₁ :=
    ENNReal.measurable_ofReal.comp (measurable_stablePDFReal α 0 γ₁ 0)
  have hf₂_meas : Measurable f₂ :=
    ENNReal.measurable_ofReal.comp (measurable_stablePDFReal α 0 γ₂ 0)
  have hμ₁ : μ₁ = volume.withDensity f₁ := stableMeasure_eq_withDensity_ofReal α 0 hγ₁ 0
  have hμ₂ : μ₂ = volume.withDensity f₂ := stableMeasure_eq_withDensity_ofReal α 0 hγ₂ 0
  rw [hμ₁, lintegral_withDensity_eq_lintegral_mul _ hf₁_meas
    (measurable_measure_prodMk_left (hT_meas hE))]
  have hinner_z1 : ∀ z₁ : ℝ,
      μ₂ (Prod.mk z₁ ⁻¹' (T ⁻¹' E)) =
        ENNReal.ofReal |a₂₂|⁻¹ * ∫⁻ y : ℝ,
          f₂ ((y - a₂₁ * z₁) / a₂₂) *
            E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((d / a₂₂) * z₁ + (a₁₂ / a₂₂) * y, y) := by
    intro z₁
    have hpre_meas : MeasurableSet (Prod.mk z₁ ⁻¹' (T ⁻¹' E)) :=
      (hT_meas hE).preimage (measurable_const.prodMk measurable_id)
    rw [hμ₂, withDensity_apply _ hpre_meas, ← lintegral_indicator hpre_meas]
    let g₁ : ℝ → ℝ≥0∞ := fun y ↦
      f₂ ((y - a₂₁ * z₁) / a₂₂) *
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((d / a₂₂) * z₁ + (a₁₂ / a₂₂) * y, y)
    have hg₁_meas : Measurable g₁ :=
      (hf₂_meas.comp (by fun_prop)).mul ((measurable_one.indicator hE).comp (by fun_prop))
    have hg₁_eq : (fun z₂ : ℝ ↦ (Prod.mk z₁ ⁻¹' (T ⁻¹' E)).indicator f₂ z₂) =
        fun z₂ : ℝ ↦ g₁ (a₂₂ * z₂ + a₂₁ * z₁) := by
      ext z₂
      dsimp only [g₁]
      have hu₂ : (a₂₂ * z₂ + a₂₁ * z₁ - a₂₁ * z₁) / a₂₂ = z₂ := by
        field_simp [ha₂₂]
        ring
      have hx_eq : (d / a₂₂) * z₁ + (a₁₂ / a₂₂) * (a₂₂ * z₂ + a₂₁ * z₁) =
          a₁₁ * z₁ + a₁₂ * z₂ := by
        dsimp only [d]
        field_simp [ha₂₂]
        ring
      have hy_eq : a₂₂ * z₂ + a₂₁ * z₁ = a₂₁ * z₁ + a₂₂ * z₂ := by ring
      rw [hu₂, hx_eq, hy_eq]
      by_cases hz : (a₁₁ * z₁ + a₁₂ * z₂, a₂₁ * z₁ + a₂₂ * z₂) ∈ E
      · have hz' : z₂ ∈ Prod.mk z₁ ⁻¹' (T ⁻¹' E) := hz
        simp [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
      · have hz' : z₂ ∉ Prod.mk z₁ ⁻¹' (T ⁻¹' E) := hz
        simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
    rw [hg₁_eq]
    exact lintegral_comp_mul_add ha₂₂ (a₂₁ * z₁) hg₁_meas
  simp only [Pi.mul_apply]
  simp_rw [hinner_z1, ← mul_assoc, mul_comm (f₁ _) (ENNReal.ofReal |a₂₂|⁻¹), mul_assoc]
  have hswap_meas : Measurable (fun p : ℝ × ℝ ↦
      f₁ p.1 * (f₂ ((p.2 - a₂₁ * p.1) / a₂₂) *
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((d / a₂₂) * p.1 + (a₁₂ / a₂₂) * p.2, p.2))) :=
    (hf₁_meas.comp measurable_fst).mul
      ((hf₂_meas.comp (by fun_prop)).mul ((measurable_one.indicator hE).comp (by fun_prop)))
  have hpull1 :
      (∫⁻ z₁ : ℝ, f₁ z₁ * ∫⁻ y : ℝ, f₂ ((y - a₂₁ * z₁) / a₂₂) *
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((d / a₂₂) * z₁ + (a₁₂ / a₂₂) * y, y)) =
        ∫⁻ z₁ : ℝ, ∫⁻ y : ℝ, f₁ z₁ * (f₂ ((y - a₂₁ * z₁) / a₂₂) *
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((d / a₂₂) * z₁ + (a₁₂ / a₂₂) * y, y)) := by
    refine lintegral_congr fun z₁ ↦ ?_
    exact (lintegral_const_mul (f₁ z₁)
      ((hf₂_meas.comp (by fun_prop)).mul ((measurable_one.indicator hE).comp (by fun_prop)))).symm
  rw [lintegral_const_mul _ (by fun_prop), hpull1,
    lintegral_lintegral_swap hswap_meas.aemeasurable]
  have hinner_y : ∀ y : ℝ,
      (∫⁻ z₁ : ℝ, f₁ z₁ * (f₂ ((y - a₂₁ * z₁) / a₂₂) *
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((d / a₂₂) * z₁ + (a₁₂ / a₂₂) * y, y))) =
        ENNReal.ofReal |d / a₂₂|⁻¹ * ∫⁻ x : ℝ,
          f₁ ((a₂₂ * x - a₁₂ * y) / d) * f₂ ((-a₂₁ * x + a₁₁ * y) / d) *
            E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) := by
    intro y
    let g₂ : ℝ → ℝ≥0∞ := fun x ↦
      f₁ ((a₂₂ * x - a₁₂ * y) / d) * f₂ ((-a₂₁ * x + a₁₁ * y) / d) *
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)
    have hg₂_meas : Measurable g₂ :=
      ((hf₁_meas.comp (by fun_prop)).mul (hf₂_meas.comp (by fun_prop))).mul
        ((measurable_one.indicator hE).comp (by fun_prop))
    have hg₂_eq :
        (fun z₁ : ℝ ↦ f₁ z₁ * (f₂ ((y - a₂₁ * z₁) / a₂₂) *
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((d / a₂₂) * z₁ + (a₁₂ / a₂₂) * y, y))) =
        fun z₁ : ℝ ↦ g₂ ((d / a₂₂) * z₁ + (a₁₂ / a₂₂) * y) := by
      ext z₁
      dsimp only [g₂]
      have hu₁ : (a₂₂ * ((d / a₂₂) * z₁ + (a₁₂ / a₂₂) * y) - a₁₂ * y) / d = z₁ := by
        have hnum : a₂₂ * ((d / a₂₂) * z₁ + (a₁₂ / a₂₂) * y) - a₁₂ * y = d * z₁ := by
          dsimp only [d]; field_simp [ha₂₂]; ring
        rw [hnum, mul_div_cancel_left₀ _ hdet]
      have hu₂ : (-a₂₁ * ((d / a₂₂) * z₁ + (a₁₂ / a₂₂) * y) + a₁₁ * y) / d =
          (y - a₂₁ * z₁) / a₂₂ := by
        have hnum : -a₂₁ * ((d / a₂₂) * z₁ + (a₁₂ / a₂₂) * y) + a₁₁ * y =
            d * ((y - a₂₁ * z₁) / a₂₂) := by
          dsimp only [d]; field_simp [ha₂₂]; ring
        rw [hnum, mul_div_cancel_left₀ _ hdet]
      rw [hu₁, hu₂, mul_assoc]
    rw [hg₂_eq]
    exact lintegral_comp_mul_add (div_ne_zero hdet ha₂₂) ((a₁₂ / a₂₂) * y) hg₂_meas
  simp_rw [hinner_y]
  have houter_meas : Measurable (fun y : ℝ ↦ ∫⁻ x : ℝ,
      f₁ ((a₂₂ * x - a₁₂ * y) / d) * f₂ ((-a₂₁ * x + a₁₁ * y) / d) *
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) := by
    refine Measurable.lintegral_prod_left' (f := Function.uncurry fun x y : ℝ ↦
      f₁ ((a₂₂ * x - a₁₂ * y) / d) * f₂ ((-a₂₁ * x + a₁₁ * y) / d) *
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) ?_
    exact ((hf₁_meas.comp (by fun_prop)).mul (hf₂_meas.comp (by fun_prop))).mul
      ((measurable_one.indicator hE).comp (by fun_prop))
  rw [lintegral_const_mul _ houter_meas, ← mul_assoc]
  have hjac : ENNReal.ofReal |a₂₂|⁻¹ * ENNReal.ofReal |d / a₂₂|⁻¹ = ENNReal.ofReal |d|⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [abs_div, inv_div]
    field_simp [abs_ne_zero.mpr ha₂₂]
  rw [hjac, ← lintegral_const_mul _ houter_meas]
  let F : ℝ × ℝ → ℝ≥0∞ := E.indicator (fun p ↦
    ENNReal.ofReal (linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ p.1 p.2))
  have hjoint_eq :
      (fun y : ℝ ↦ ENNReal.ofReal |d|⁻¹ * ∫⁻ x : ℝ,
        f₁ ((a₂₂ * x - a₁₂ * y) / d) * f₂ ((-a₂₁ * x + a₁₁ * y) / d) *
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
      fun y : ℝ ↦ ∫⁻ x : ℝ, F (x, y) := by
    ext y
    rw [← lintegral_const_mul _ (by
      exact ((hf₁_meas.comp (by fun_prop)).mul (hf₂_meas.comp (by fun_prop))).mul
        ((measurable_one.indicator hE).comp (by fun_prop)))]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxy : (x, y) ∈ E
    · simp only [F, Set.indicator_of_mem hxy, mul_one, f₁, f₂, linearMixJointPDFReal_apply]
      rw [← ENNReal.ofReal_mul (stablePDFReal_nonneg _ _ _ _ _),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg d)), mul_assoc]
    · simp [F, Set.indicator_of_notMem hxy]
  have hF_meas : Measurable F :=
    (ENNReal.measurable_ofReal.comp
      (continuous_linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂).measurable).indicator hE
  rw [hjoint_eq, ← lintegral_prod_symm F hF_meas.aemeasurable, ← Measure.volume_eq_prod,
    lintegral_indicator hE, withDensity_apply _ hE]

/-- Marginalization of the linear-mix joint density: for every `y : ℝ`,
`∫ x : ℝ, linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y =
  stablePDFReal α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0 y`. -/
theorem integral_linearMixJointPDFReal_fst_eq {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hα : α ∈ Ioc 0 2)
    (ha₂₂ : a₂₂ ≠ 0) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0)
    {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (y : ℝ) :
    ∫ x : ℝ, linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y =
      stablePDFReal α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0 y := by
  set s_Y := linearMixScale α a₂₁ a₂₂ γ₁ γ₂
  have hs_Y : 0 < s_Y := linearMixScale_pos_of_snd hα.1 a₂₁ ha₂₂ γ₁ hγ₂
  let μ₁ := stableMeasure α 0 γ₁ 0
  let μ₂ := stableMeasure α 0 γ₂ 0
  let _ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_stableMeasure hα (by simp) γ₁ 0
  let _ : IsProbabilityMeasure μ₂ := isProbabilityMeasure_stableMeasure hα (by simp) γ₂ 0
  let P₀ : Measure (ℝ × ℝ) := μ₁.prod μ₂
  have hZ₁ : HasLaw Prod.fst μ₁ P₀ := MeasureTheory.measurePreserving_fst.hasLaw
  have hZ₂ : HasLaw Prod.snd μ₂ P₀ := MeasureTheory.measurePreserving_snd.hasLaw
  have hind : IndepFun Prod.fst Prod.snd P₀ :=
    (indepFun_iff_hasLaw_prodMk_prod hZ₁ hZ₂).mpr HasLaw.id
  have hXY := hasLaw_linearMix_pair_withDensity hα ha₂₂ hdet hγ₁ hγ₂ hZ₁ hZ₂ hind
  have hY := hasLaw_linearMixY hα hZ₁ hZ₂ hind a₂₁ a₂₂
  have hY_map_eq :
      P₀.map (linearMixY a₂₁ a₂₂ Prod.fst Prod.snd) =
        volume.withDensity (fun y' : ℝ ↦ ∫⁻ x : ℝ,
          ENNReal.ofReal (linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y')) := by
    have hcomp : linearMixY a₂₁ a₂₂ Prod.fst Prod.snd =
        Prod.snd ∘ (fun ω ↦ (linearMixX a₁₁ a₁₂ Prod.fst Prod.snd ω,
          linearMixY a₂₁ a₂₂ Prod.fst Prod.snd ω)) := rfl
    ext B hB
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXY.aemeasurable,
      hXY.map_eq, Measure.map_apply measurable_snd hB,
      withDensity_apply _ (measurable_snd hB), withDensity_apply _ hB,
      ← lintegral_indicator (measurable_snd hB), ← lintegral_indicator hB,
      Measure.volume_eq_prod, lintegral_prod_symm _ (by
        exact ((ENNReal.measurable_ofReal.comp
          (continuous_linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂).measurable).indicator
          (measurable_snd hB)).aemeasurable)]
    refine lintegral_congr fun y' ↦ ?_
    by_cases hy' : y' ∈ B
    · have hy'_pre : ∀ x : ℝ, (x, y') ∈ Prod.snd ⁻¹' B := fun _ ↦ hy'
      simp [Set.indicator_of_mem hy', Set.indicator_of_mem (hy'_pre _)]
    · have hy'_pre : ∀ x : ℝ, (x, y') ∉ Prod.snd ⁻¹' B := fun _ ↦ hy'
      simp [Set.indicator_of_notMem hy', Set.indicator_of_notMem (hy'_pre _)]
  have hwd_eq :
      volume.withDensity (fun y' : ℝ ↦ ∫⁻ x : ℝ,
          ENNReal.ofReal (linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y')) =
        volume.withDensity (fun y' : ℝ ↦ ENNReal.ofReal (stablePDFReal α 0 s_Y 0 y')) := by
    rw [← hY_map_eq, hY.map_eq, stableMeasure_eq_withDensity_ofReal α 0 hs_Y 0]
  have hae_lint :
      (fun y' : ℝ ↦ ∫⁻ x : ℝ,
          ENNReal.ofReal (linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y')) =ᵐ[volume]
        fun y' : ℝ ↦ ENNReal.ofReal (stablePDFReal α 0 s_Y 0 y') := by
    refine (withDensity_eq_iff_of_sigmaFinite ?_ ?_).mp hwd_eq
    · exact (Measurable.lintegral_prod_left'
        (ENNReal.measurable_ofReal.comp
          (continuous_linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂).measurable)).aemeasurable
    · exact (ENNReal.measurable_ofReal.comp (measurable_stablePDFReal α 0 s_Y 0)).aemeasurable
  have hae_int :
      (fun y' : ℝ ↦ ∫ x : ℝ, linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y') =ᵐ[volume]
        fun y' : ℝ ↦ stablePDFReal α 0 s_Y 0 y' := by
    filter_upwards [hae_lint] with y' hy'
    have hmeas_x : Measurable
        (fun x : ℝ ↦ linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y') :=
      (continuous_linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂).measurable.comp
        (measurable_id.prodMk measurable_const)
    have hint_x : Integrable
        (fun x : ℝ ↦ linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y') := by
      refine ⟨hmeas_x.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      simp_rw [Real.norm_of_nonneg (linearMixJointPDFReal_nonneg _ _ _ _ _ _ _ _ _), hy']
      exact ENNReal.ofReal_lt_top
    rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x ↦ linearMixJointPDFReal_nonneg _ _ _ _ _ _ _ x y')
        hint_x.aestronglyMeasurable,
      hy', ENNReal.toReal_ofReal (stablePDFReal_nonneg α 0 s_Y 0 y')]
  have hchange (y' : ℝ) :
      (∫ x : ℝ, linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y') =
        |a₂₂|⁻¹ * ∫ z₁ : ℝ,
          stablePDFReal α 0 γ₁ 0 z₁ * stablePDFReal α 0 γ₂ 0 ((y' - a₂₁ * z₁) / a₂₂) := by
    let F : ℝ → ℝ := fun x ↦ linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y'
    let G : ℝ → ℝ := fun z₁ ↦
      |a₁₁ * a₂₂ - a₁₂ * a₂₁|⁻¹ *
        (stablePDFReal α 0 γ₁ 0 z₁ * stablePDFReal α 0 γ₂ 0 ((y' - a₂₁ * z₁) / a₂₂))
    have hFG :
        (fun z₁ : ℝ ↦ F (((a₁₁ * a₂₂ - a₁₂ * a₂₁) / a₂₂) * z₁ + (a₁₂ / a₂₂) * y')) = G := by
      ext z₁
      exact linearMixJointPDFReal_affine_eq ha₂₂ hdet γ₁ γ₂ y' z₁
    have hF_meas : AEStronglyMeasurable F volume :=
      ((continuous_linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have hcomp_int := integral_comp_mul_add (div_ne_zero hdet ha₂₂) ((a₁₂ / a₂₂) * y') hF_meas
    rw [hFG, smul_eq_mul] at hcomp_int
    have hG_int : ∫ z₁ : ℝ, G z₁ =
        |a₁₁ * a₂₂ - a₁₂ * a₂₁|⁻¹ * ∫ z₁ : ℝ,
          stablePDFReal α 0 γ₁ 0 z₁ * stablePDFReal α 0 γ₂ 0 ((y' - a₂₁ * z₁) / a₂₂) :=
      integral_const_mul |a₁₁ * a₂₂ - a₁₂ * a₂₁|⁻¹ _
    rw [hG_int] at hcomp_int
    have hF_eq : (∫ x : ℝ, F x) =
        |(a₁₁ * a₂₂ - a₁₂ * a₂₁) / a₂₂| * (|a₁₁ * a₂₂ - a₁₂ * a₂₁|⁻¹ * ∫ z₁ : ℝ,
          stablePDFReal α 0 γ₁ 0 z₁ * stablePDFReal α 0 γ₂ 0 ((y' - a₂₁ * z₁) / a₂₂)) := by
      rw [hcomp_int, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr (div_ne_zero hdet ha₂₂)),
        one_mul]
    rw [hF_eq, abs_div]
    field_simp [abs_ne_zero.mpr ha₂₂, abs_ne_zero.mpr hdet]
  have hcont_lhs : Continuous
      (fun y' : ℝ ↦ ∫ x : ℝ, linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y') := by
    simp_rw [hchange]
    refine continuous_const.mul (continuous_of_dominated
      (bound := fun z₁ : ℝ ↦
        ((2 * π)⁻¹ * ∫ t : ℝ, Real.exp (-((γ₂ : ℝ) ^ α * |t| ^ α))) *
          stablePDFReal α 0 γ₁ 0 z₁)
      ?_ ?_ ?_ ?_)
    · intro y'
      exact ((measurable_stablePDFReal α 0 γ₁ 0).mul
        ((measurable_stablePDFReal α 0 γ₂ 0).comp (by fun_prop))).aestronglyMeasurable
    · intro y'
      refine ae_of_all _ fun z₁ ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stablePDFReal_nonneg _ _ _ _ _)
        (stablePDFReal_nonneg _ _ _ _ _)), mul_comm]
      exact mul_le_mul_of_nonneg_right (stablePDFReal_zero_le_const hα hγ₂ _)
        (stablePDFReal_nonneg _ _ _ _ _)
    · exact (integrable_stablePDFReal α 0 γ₁ 0).const_mul _
    · refine ae_of_all _ fun z₁ ↦ ?_
      exact continuous_const.mul ((continuous_stablePDFReal α 0 γ₂ 0).comp (by fun_prop))
  have hcont_rhs : Continuous (fun y' : ℝ ↦ stablePDFReal α 0 s_Y 0 y') :=
    continuous_stablePDFReal α 0 s_Y 0
  exact congrFun ((Continuous.ae_eq_iff_eq volume hcont_lhs hcont_rhs).mp hae_int) y

/-- For `α ∈ Ioc 0 2`, `a₂₂ ≠ 0`, `a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0`, `0 < γ₁`, and `0 < γ₂`,
`linearMixCondMeasure α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y` is a probability measure for every `y : ℝ`. -/
theorem isProbabilityMeasure_linearMixCondMeasure {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hα : α ∈ Ioc 0 2)
    (ha₂₂ : a₂₂ ≠ 0) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0)
    {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (y : ℝ) :
    IsProbabilityMeasure (linearMixCondMeasure α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y) := by
  refine ⟨?_⟩
  rw [linearMixCondMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  set pY := stablePDFReal α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0 y
  have hpY_pos : 0 < pY := stablePDFReal_linearMixY_pos_of_snd hα a₂₁ ha₂₂ γ₁ hγ₂ y
  have hint_cond : Integrable (linearMixCondPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y) := by
    refine integrable_of_integral_eq_one ?_
    simp only [linearMixCondPDFReal_apply]
    rw [integral_div, integral_linearMixJointPDFReal_fst_eq hα ha₂₂ hdet hγ₁ hγ₂ y,
      div_self hpY_pos.ne']
  rw [← ofReal_integral_eq_lintegral_ofReal hint_cond
    (ae_of_all _ (linearMixCondPDFReal_nonneg α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y))]
  have hint_one : ∫ x : ℝ, linearMixCondPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y x = 1 := by
    simp only [linearMixCondPDFReal_apply]
    rw [integral_div, integral_linearMixJointPDFReal_fst_eq hα ha₂₂ hdet hγ₁ hγ₂ y,
      div_self hpY_pos.ne']
  rw [hint_one, ENNReal.ofReal_one]

/-- The conditional kernel `linearMixCondKernel α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂` is always `s`-finite. -/
instance isSFiniteKernel_linearMixCondKernel (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) :
    IsSFiniteKernel (linearMixCondKernel α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) := by
  rw [linearMixCondKernel_def]
  change IsSFiniteKernel
    ((Kernel.const ℝ volume).withDensity
      (fun y x ↦ ((linearMixCondPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y x).toNNReal : ℝ≥0∞)))
  infer_instance

/-- Under `α ∈ Ioc 0 2`, `a₂₂ ≠ 0`, `a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0`, `0 < γ₁`, and `0 < γ₂`,
`linearMixCondKernel α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂` is a Markov kernel. -/
theorem isMarkovKernel_linearMixCondKernel {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hα : α ∈ Ioc 0 2)
    (ha₂₂ : a₂₂ ≠ 0) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0)
    {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    IsMarkovKernel (linearMixCondKernel α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) :=
  ⟨fun y ↦ by
    rw [linearMixCondKernel_apply]
    exact isProbabilityMeasure_linearMixCondMeasure hα ha₂₂ hdet hγ₁ hγ₂ y⟩

private theorem map_linearMixYX_eq_compProd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z₁ Z₂ : Ω → ℝ} {α : ℝ} (hα : α ∈ Ioc 0 2) {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (ha₂₂ : a₂₂ ≠ 0) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0)
    {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hZ₁ : HasLaw Z₁ (stableMeasure α 0 γ₁ 0) P)
    (hZ₂ : HasLaw Z₂ (stableMeasure α 0 γ₂ 0) P)
    (hind : IndepFun Z₁ Z₂ P) :
    P.map (fun ω ↦ (linearMixY a₂₁ a₂₂ Z₁ Z₂ ω, linearMixX a₁₁ a₁₂ Z₁ Z₂ ω)) =
      (P.map (linearMixY a₂₁ a₂₂ Z₁ Z₂)) ⊗ₘ linearMixCondKernel α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ := by
  let _ : IsProbabilityMeasure (stableMeasure α 0 γ₁ 0) :=
    isProbabilityMeasure_stableMeasure hα (by simp) γ₁ 0
  let _ : IsProbabilityMeasure P := hZ₁.isProbabilityMeasure
  have hXY := hasLaw_linearMix_pair_withDensity hα ha₂₂ hdet hγ₁ hγ₂ hZ₁ hZ₂ hind
  have hY := hasLaw_linearMixY hα hZ₁ hZ₂ hind a₂₁ a₂₂
  let _ : IsProbabilityMeasure (P.map (linearMixY a₂₁ a₂₂ Z₁ Z₂)) :=
    isProbabilityMeasure_map_ae hY.aemeasurable
  set s_Y := linearMixScale α a₂₁ a₂₂ γ₁ γ₂
  have hs_Y : 0 < s_Y := linearMixScale_pos_of_snd hα.1 a₂₁ ha₂₂ γ₁ hγ₂
  ext E hE
  have hswap : (fun ω ↦ (linearMixY a₂₁ a₂₂ Z₁ Z₂ ω, linearMixX a₁₁ a₁₂ Z₁ Z₂ ω)) =
      Prod.swap ∘ (fun ω ↦ (linearMixX a₁₁ a₁₂ Z₁ Z₂ ω, linearMixY a₂₁ a₂₂ Z₁ Z₂ ω)) := rfl
  rw [hswap, ← AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable hXY.aemeasurable,
    hXY.map_eq, Measure.map_apply measurable_swap hE,
    withDensity_apply _ (measurable_swap hE), ← lintegral_indicator (measurable_swap hE),
    Measure.volume_eq_prod, lintegral_prod_symm _ (by
      exact ((ENNReal.measurable_ofReal.comp
        (continuous_linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂).measurable).indicator
        (measurable_swap hE)).aemeasurable)]
  rw [Measure.compProd_apply hE, hY.map_eq, stableMeasure_eq_withDensity_ofReal α 0 hs_Y 0,
    lintegral_withDensity_eq_lintegral_mul _
      (f := fun y : ℝ ↦ ENNReal.ofReal (stablePDFReal α 0 s_Y 0 y))
      (ENNReal.measurable_ofReal.comp (measurable_stablePDFReal α 0 s_Y 0))
      (Kernel.measurable_kernel_prodMk_left hE)]
  refine lintegral_congr fun y ↦ ?_
  have hEy : MeasurableSet (Prod.mk y ⁻¹' E) :=
    hE.preimage (measurable_const.prodMk measurable_id)
  have hcond_meas : Measurable (linearMixCondPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y) :=
    (measurable_linearMixCondPDFReal_uncurry α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂).comp
      (measurable_const.prodMk measurable_id)
  have hconst := @lintegral_const_mul ℝ _ volume
    (ENNReal.ofReal (stablePDFReal α 0 s_Y 0 y))
    ((Prod.mk y ⁻¹' E).indicator
      (fun x ↦ ENNReal.ofReal (linearMixCondPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y x)))
    ((ENNReal.measurable_ofReal.comp hcond_meas).indicator hEy)
  rw [Pi.mul_apply, linearMixCondKernel_apply, linearMixCondMeasure_def,
    withDensity_apply _ hEy, ← lintegral_indicator hEy, ← hconst]
  refine lintegral_congr fun x ↦ ?_
  by_cases hyx : (y, x) ∈ E
  · have hyx' : x ∈ Prod.mk y ⁻¹' E := hyx
    have hxy' : (x, y) ∈ Prod.swap ⁻¹' E := hyx
    simp only [Set.indicator_of_mem hyx', Set.indicator_of_mem hxy', linearMixCondPDFReal_apply]
    have hpY_pos : 0 < stablePDFReal α 0 s_Y 0 y :=
      stablePDFReal_linearMixY_pos_of_snd hα a₂₁ ha₂₂ γ₁ hγ₂ y
    rw [← ENNReal.ofReal_mul hpY_pos.le, mul_div_cancel₀ _ hpY_pos.ne']
  · have hyx' : x ∉ Prod.mk y ⁻¹' E := hyx
    have hxy' : (x, y) ∉ Prod.swap ⁻¹' E := hyx
    simp [Set.indicator_of_notMem hyx', Set.indicator_of_notMem hxy']

/-- Regular conditional distribution of `X` given `Y`: `condDistrib X Y P` agrees almost
everywhere under `P.map Y` with `linearMixCondKernel α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂`. -/
theorem condDistrib_linearMixX_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z₁ Z₂ : Ω → ℝ} {α : ℝ} (hα : α ∈ Ioc 0 2) {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (ha₂₂ : a₂₂ ≠ 0) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0)
    {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hZ₁ : HasLaw Z₁ (stableMeasure α 0 γ₁ 0) P)
    (hZ₂ : HasLaw Z₂ (stableMeasure α 0 γ₂ 0) P)
    (hind : IndepFun Z₁ Z₂ P) :
    condDistrib (linearMixX a₁₁ a₁₂ Z₁ Z₂) (linearMixY a₂₁ a₂₂ Z₁ Z₂) P
      =ᵐ[P.map (linearMixY a₂₁ a₂₂ Z₁ Z₂)]
        linearMixCondKernel α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ := by
  let _ : IsMarkovKernel (linearMixCondKernel α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) :=
    isMarkovKernel_linearMixCondKernel hα ha₂₂ hdet hγ₁ hγ₂
  have hX := hasLaw_linearMixX hα hZ₁ hZ₂ hind a₁₁ a₁₂
  have hY := hasLaw_linearMixY hα hZ₁ hZ₂ hind a₂₁ a₂₂
  exact condDistrib_ae_eq_of_measure_eq_compProd hY.aemeasurable hX.aemeasurable
    (map_linearMixYX_eq_compProd hα ha₂₂ hdet hγ₁ hγ₂ hZ₁ hZ₂ hind)

/-- Explicit Lebesgue density form of `condDistrib_linearMixX_ae_eq`: for `P.map Y`-almost every
`y`, `condDistrib X Y P y = volume.withDensity (ENNReal.ofReal ∘ linearMixCondPDFReal ... y)`. -/
theorem condDistrib_linearMixX_ae_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z₁ Z₂ : Ω → ℝ} {α : ℝ} (hα : α ∈ Ioc 0 2) {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (ha₂₂ : a₂₂ ≠ 0) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0)
    {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hZ₁ : HasLaw Z₁ (stableMeasure α 0 γ₁ 0) P)
    (hZ₂ : HasLaw Z₂ (stableMeasure α 0 γ₂ 0) P)
    (hind : IndepFun Z₁ Z₂ P) :
    ∀ᵐ y ∂(P.map (linearMixY a₂₁ a₂₂ Z₁ Z₂)),
      condDistrib (linearMixX a₁₁ a₁₂ Z₁ Z₂) (linearMixY a₂₁ a₂₂ Z₁ Z₂) P y =
        volume.withDensity
          (fun x ↦ ENNReal.ofReal (linearMixCondPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y x)) := by
  filter_upwards [condDistrib_linearMixX_ae_eq hα ha₂₂ hdet hγ₁ hγ₂ hZ₁ hZ₂ hind] with y hy
  rw [hy, linearMixCondKernel_apply, linearMixCondMeasure_def]

end JointAndConditionalDensity

section ConditionalCharacteristicAndMean

private theorem integral_exp_mul_linearMixJointPDFReal_eq {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (ha₂₂ : a₂₂ ≠ 0) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0) (γ₁ γ₂ : ℝ≥0) (t y' : ℝ) :
    (∫ x : ℝ, Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) *
      (linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y' : ℂ)) =
      ((|a₂₂|⁻¹ : ℝ) : ℂ) * ∫ z₁ : ℝ,
        Complex.exp (((t * (((a₁₁ * a₂₂ - a₁₂ * a₂₁) / a₂₂) * z₁ +
            (a₁₂ / a₂₂) * y') : ℝ) : ℂ) * Complex.I) *
          ((stablePDFReal α 0 γ₁ 0 z₁ *
            stablePDFReal α 0 γ₂ 0 ((y' - a₂₁ * z₁) / a₂₂) : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun x ↦ Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) *
    (linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y' : ℂ)
  let G : ℝ → ℂ := fun z₁ ↦ ((|a₁₁ * a₂₂ - a₁₂ * a₂₁|⁻¹ : ℝ) : ℂ) *
    (Complex.exp (((t * (((a₁₁ * a₂₂ - a₁₂ * a₂₁) / a₂₂) * z₁ +
        (a₁₂ / a₂₂) * y') : ℝ) : ℂ) * Complex.I) *
      ((stablePDFReal α 0 γ₁ 0 z₁ *
        stablePDFReal α 0 γ₂ 0 ((y' - a₂₁ * z₁) / a₂₂) : ℝ) : ℂ))
  have hFG :
      (fun z₁ : ℝ ↦ F (((a₁₁ * a₂₂ - a₁₂ * a₂₁) / a₂₂) * z₁ + (a₁₂ / a₂₂) * y')) = G := by
    ext z₁
    dsimp only [F, G]
    rw [linearMixJointPDFReal_affine_eq ha₂₂ hdet γ₁ γ₂ y' z₁]
    push_cast
    ring
  have hF_meas : AEStronglyMeasurable F volume := by
    have hm : Measurable F := (by fun_prop : Measurable (fun x : ℝ ↦
      Complex.exp (((t * x : ℝ) : ℂ) * Complex.I))).mul
      (Complex.continuous_ofReal.measurable.comp
        ((continuous_linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂).measurable.comp
          (measurable_id.prodMk measurable_const)))
    exact hm.aestronglyMeasurable
  have hcomp := integral_comp_mul_add (div_ne_zero hdet ha₂₂) ((a₁₂ / a₂₂) * y') hF_meas
  rw [hFG, Complex.real_smul] at hcomp
  have hG_int : ∫ z₁ : ℝ, G z₁ = ((|a₁₁ * a₂₂ - a₁₂ * a₂₁|⁻¹ : ℝ) : ℂ) * ∫ z₁ : ℝ,
      Complex.exp (((t * (((a₁₁ * a₂₂ - a₁₂ * a₂₁) / a₂₂) * z₁ +
          (a₁₂ / a₂₂) * y') : ℝ) : ℂ) * Complex.I) *
        ((stablePDFReal α 0 γ₁ 0 z₁ *
          stablePDFReal α 0 γ₂ 0 ((y' - a₂₁ * z₁) / a₂₂) : ℝ) : ℂ) :=
    integral_const_mul ((|a₁₁ * a₂₂ - a₁₂ * a₂₁|⁻¹ : ℝ) : ℂ) _
  rw [hG_int] at hcomp
  have hd_ne : ((|(a₁₁ * a₂₂ - a₁₂ * a₂₁) / a₂₂| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (div_ne_zero hdet ha₂₂))
  have hF_eq : (∫ x : ℝ, F x) =
      ((|(a₁₁ * a₂₂ - a₁₂ * a₂₁) / a₂₂| : ℝ) : ℂ) *
        (((|a₁₁ * a₂₂ - a₁₂ * a₂₁|⁻¹ : ℝ) : ℂ) * ∫ z₁ : ℝ,
          Complex.exp (((t * (((a₁₁ * a₂₂ - a₁₂ * a₂₁) / a₂₂) * z₁ +
              (a₁₂ / a₂₂) * y') : ℝ) : ℂ) * Complex.I) *
            ((stablePDFReal α 0 γ₁ 0 z₁ *
              stablePDFReal α 0 γ₂ 0 ((y' - a₂₁ * z₁) / a₂₂) : ℝ) : ℂ)) := by
    rw [hcomp, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]
  rw [show (∫ x : ℝ, Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) *
      (linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y' : ℂ)) = ∫ x : ℝ, F x from rfl,
    hF_eq, ← mul_assoc, ← Complex.ofReal_mul]
  congr 1
  rw [abs_div]
  congr 1
  field_simp [abs_ne_zero.mpr ha₂₂, abs_ne_zero.mpr hdet]

private theorem continuous_integral_exp_mul_linearMixJointPDFReal {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hα : α ∈ Ioc 0 2) (ha₂₂ : a₂₂ ≠ 0) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0)
    (γ₁ : ℝ≥0) {γ₂ : ℝ≥0} (hγ₂ : 0 < γ₂) (t : ℝ) :
    Continuous (fun y' : ℝ ↦ ∫ x : ℝ, Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) *
      (linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y' : ℂ)) := by
  simp_rw [integral_exp_mul_linearMixJointPDFReal_eq ha₂₂ hdet γ₁ γ₂ t]
  refine continuous_const.mul (continuous_of_dominated
    (bound := fun z₁ : ℝ ↦
      ((2 * π)⁻¹ * ∫ t : ℝ, Real.exp (-((γ₂ : ℝ) ^ α * |t| ^ α))) *
        stablePDFReal α 0 γ₁ 0 z₁)
    ?_ ?_ ?_ ?_)
  · intro y'
    have hc1 : Measurable (fun z₁ : ℝ ↦
        Complex.exp (((t * (((a₁₁ * a₂₂ - a₁₂ * a₂₁) / a₂₂) * z₁ +
            (a₁₂ / a₂₂) * y') : ℝ) : ℂ) * Complex.I)) := by
      fun_prop
    exact (hc1.mul (Complex.continuous_ofReal.measurable.comp
      ((measurable_stablePDFReal α 0 γ₁ 0).mul
        ((measurable_stablePDFReal α 0 γ₂ 0).comp (by fun_prop))))).aestronglyMeasurable
  · intro y'
    refine ae_of_all _ fun z₁ ↦ ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (stablePDFReal_nonneg _ _ _ _ _)
        (stablePDFReal_nonneg _ _ _ _ _)), mul_comm]
    exact mul_le_mul_of_nonneg_right (stablePDFReal_zero_le_const hα hγ₂ _)
      (stablePDFReal_nonneg _ _ _ _ _)
  · exact (integrable_stablePDFReal α 0 γ₁ 0).const_mul _
  · refine ae_of_all _ fun z₁ ↦ ?_
    have hc1 : Continuous (fun y' : ℝ ↦
        Complex.exp (((t * (((a₁₁ * a₂₂ - a₁₂ * a₂₁) / a₂₂) * z₁ +
            (a₁₂ / a₂₂) * y') : ℝ) : ℂ) * Complex.I)) := by
      fun_prop
    have hc2 : Continuous (fun y' : ℝ ↦
        ((stablePDFReal α 0 γ₁ 0 z₁ *
          stablePDFReal α 0 γ₂ 0 ((y' - a₂₁ * z₁) / a₂₂) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (continuous_const.mul ((continuous_stablePDFReal α 0 γ₂ 0).comp (by fun_prop)))
    exact hc1.mul hc2

private theorem integrable_integral_exp_mul_linearMixJointPDFReal {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hα : α ∈ Ioc 0 2) (ha₂₂ : a₂₂ ≠ 0) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0)
    {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (t : ℝ) :
    Integrable (fun y' : ℝ ↦ ∫ x : ℝ, Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) *
      (linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y' : ℂ)) := by
  set s_Y := linearMixScale α a₂₁ a₂₂ γ₁ γ₂
  have hcont := continuous_integral_exp_mul_linearMixJointPDFReal hα ha₂₂ hdet γ₁ hγ₂ t
  refine (integrable_stablePDFReal α 0 s_Y 0).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun y' ↦ ?_)
  calc ‖∫ x : ℝ, Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) *
          (linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y' : ℂ)‖
      ≤ ∫ x : ℝ, ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) *
          (linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y' : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y' := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (linearMixJointPDFReal_nonneg _ _ _ _ _ _ _ _ _)]
    _ = stablePDFReal α 0 s_Y 0 y' :=
        integral_linearMixJointPDFReal_fst_eq hα ha₂₂ hdet hγ₁ hγ₂ y'

private theorem fourier_neg_integral_exp_mul_linearMixJointPDFReal {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hα : α ∈ Ioc 0 2) (ha₂₂ : a₂₂ ≠ 0) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0)
    {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (t w : ℝ) :
    𝓕 (fun u : ℝ ↦ ∫ x : ℝ, Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) *
        (linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x (-u) : ℂ)) w =
      linearMixJointCharFun α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t (2 * π * w) := by
  let f : ℝ → ℂ := fun y' ↦ ∫ x : ℝ, Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) *
    (linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y' : ℂ)
  rw [Real.fourier_eq']
  have hneg :
      (∫ v : ℝ, Complex.exp ((↑(-2 * π * ⟪v, w⟫) * Complex.I)) • f (-v)) =
        ∫ y' : ℝ, Complex.exp (((2 * π * w * y' : ℝ) : ℂ) * Complex.I) * f y' := by
    have h1 :
        (fun v : ℝ ↦ Complex.exp ((↑(-2 * π * ⟪v, w⟫) * Complex.I)) • f (-v)) =
          fun v : ℝ ↦
            (fun y' : ℝ ↦ Complex.exp (((2 * π * w * y' : ℝ) : ℂ) * Complex.I) * f y') (-v) := by
      ext v
      simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
      congr 2
      push_cast
      ring
    rw [h1]
    exact integral_neg_eq_self
      (fun y' : ℝ ↦ Complex.exp (((2 * π * w * y' : ℝ) : ℂ) * Complex.I) * f y') volume
  rw [hneg]
  let μ₁ := stableMeasure α 0 γ₁ 0
  let μ₂ := stableMeasure α 0 γ₂ 0
  let _ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_stableMeasure hα (by simp) γ₁ 0
  let _ : IsProbabilityMeasure μ₂ := isProbabilityMeasure_stableMeasure hα (by simp) γ₂ 0
  let P₀ : Measure (ℝ × ℝ) := μ₁.prod μ₂
  have hZ₁ : HasLaw Prod.fst μ₁ P₀ := MeasureTheory.measurePreserving_fst.hasLaw
  have hZ₂ : HasLaw Prod.snd μ₂ P₀ := MeasureTheory.measurePreserving_snd.hasLaw
  have hind : IndepFun Prod.fst Prod.snd P₀ :=
    (indepFun_iff_hasLaw_prodMk_prod hZ₁ hZ₂).mpr HasLaw.id
  have hXY := hasLaw_linearMix_pair_withDensity hα ha₂₂ hdet hγ₁ hγ₂ hZ₁ hZ₂ hind
  have hjoint_int : Integrable
      (fun p : ℝ × ℝ ↦ linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ p.1 p.2) := by
    have hmeas : Measurable
        (fun p : ℝ × ℝ ↦ linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ p.1 p.2) :=
      (continuous_linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂).measurable
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (linearMixJointPDFReal_nonneg _ _ _ _ _ _ _ _ _)]
    have huniv :
        (∫⁻ p : ℝ × ℝ,
            ENNReal.ofReal (linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ p.1 p.2)) = 1 := by
      have h1 :
          ((volume : Measure (ℝ × ℝ)).withDensity fun p : ℝ × ℝ ↦
              ENNReal.ofReal (linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ p.1 p.2))
            univ =
            ∫⁻ p : ℝ × ℝ,
              ENNReal.ofReal (linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ p.1 p.2) := by
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      rw [← h1, ← hXY.map_eq,
        Measure.map_apply_of_aemeasurable hXY.aemeasurable MeasurableSet.univ,
        preimage_univ, measure_univ]
    rw [huniv]
    exact ENNReal.one_lt_top
  let Φ : ℝ × ℝ → ℂ := fun p ↦
    Complex.exp (((t * p.1 + (2 * π * w) * p.2 : ℝ) : ℂ) * Complex.I) *
      (linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ p.1 p.2 : ℂ)
  have hΦ_meas : Measurable Φ := by
    have hc1 : Measurable (fun p : ℝ × ℝ ↦
        Complex.exp (((t * p.1 + (2 * π * w) * p.2 : ℝ) : ℂ) * Complex.I)) := by
      fun_prop
    exact hc1.mul (Complex.continuous_ofReal.measurable.comp
      (continuous_linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂).measurable)
  have hΦ_int : Integrable Φ (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine hjoint_int.mono' hΦ_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    dsimp only [Φ]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (linearMixJointPDFReal_nonneg _ _ _ _ _ _ _ _ _)]
  have hfub :
      (∫ y' : ℝ, Complex.exp (((2 * π * w * y' : ℝ) : ℂ) * Complex.I) * f y') =
        ∫ p : ℝ × ℝ, Φ p := by
    have hswap := (integral_prod_symm Φ hΦ_int).symm
    rw [← Measure.volume_eq_prod] at hswap
    refine Eq.trans ?_ hswap
    refine integral_congr_ae (ae_of_all _ fun y' ↦ ?_)
    dsimp only [f, Φ]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfub]
  have hwd := integral_withDensity_eq_integral_toReal_smul₀
    (μ := (volume : Measure (ℝ × ℝ)))
    (f := fun p : ℝ × ℝ ↦
      ENNReal.ofReal (linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ p.1 p.2))
    (g := fun p : ℝ × ℝ ↦
      Complex.exp (((t * p.1 + (2 * π * w) * p.2 : ℝ) : ℂ) * Complex.I))
    (ENNReal.measurable_ofReal.comp
      (continuous_linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂).measurable).aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
  have hwd_int :
      (∫ p : ℝ × ℝ, Φ p) =
        ∫ p : ℝ × ℝ, Complex.exp (((t * p.1 + (2 * π * w) * p.2 : ℝ) : ℂ) * Complex.I)
          ∂(P₀.map (fun ω ↦
            (linearMixX a₁₁ a₁₂ Prod.fst Prod.snd ω, linearMixY a₂₁ a₂₂ Prod.fst Prod.snd ω))) := by
    rw [hXY.map_eq, hwd]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only [Φ]
    rw [ENNReal.toReal_ofReal (linearMixJointPDFReal_nonneg _ _ _ _ _ _ _ _ _),
      Complex.real_smul, mul_comm]
  rw [hwd_int, integral_map hXY.aemeasurable (by fun_prop)]
  exact integral_exp_linearMixXY hα hZ₁ hZ₂ hind a₁₁ a₁₂ a₂₁ a₂₂ t (2 * π * w)

/-- Conditional characteristic function identity: for all `t, y : ℝ`,
`charFun (linearMixCondMeasure α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y) t =
  ((2 * π * stablePDFReal α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0 y : ℝ) : ℂ)⁻¹ *
    linearMixFourierI α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t y`. -/
theorem charFun_linearMixCondMeasure {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hα : α ∈ Ioc 0 2)
    (ha₂₂ : a₂₂ ≠ 0) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0)
    {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (t y : ℝ) :
    charFun (linearMixCondMeasure α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y) t =
      ((2 * π * stablePDFReal α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0 y : ℝ) : ℂ)⁻¹ *
        linearMixFourierI α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t y := by
  set s_Y := linearMixScale α a₂₁ a₂₂ γ₁ γ₂
  let _ : IsProbabilityMeasure (linearMixCondMeasure α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y) :=
    isProbabilityMeasure_linearMixCondMeasure hα ha₂₂ hdet hγ₁ hγ₂ y
  have hcond_meas : Measurable (linearMixCondPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y) :=
    (measurable_linearMixCondPDFReal_uncurry α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂).comp
      (measurable_const.prodMk measurable_id)
  let f : ℝ → ℂ := fun y' ↦ ∫ x : ℝ, Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) *
    (linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y' : ℂ)
  let g : ℝ → ℂ := fun u ↦ f (-u)
  have hchar_eq :
      charFun (linearMixCondMeasure α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y) t =
        ((stablePDFReal α 0 s_Y 0 y : ℝ) : ℂ)⁻¹ * f y := by
    rw [charFun_apply_real, linearMixCondMeasure_def]
    have hwd := integral_withDensity_eq_integral_toReal_smul₀ (μ := (volume : Measure ℝ))
      (f := fun x : ℝ ↦ ENNReal.ofReal (linearMixCondPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y x))
      (g := fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
      (ENNReal.measurable_ofReal.comp hcond_meas).aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
    rw [hwd]
    dsimp only [f]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (linearMixCondPDFReal_nonneg α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y x),
      Complex.real_smul, linearMixCondPDFReal_apply]
    push_cast
    ring
  have hg_cont : Continuous g :=
    (continuous_integral_exp_mul_linearMixJointPDFReal hα ha₂₂ hdet γ₁ hγ₂ t).comp
      continuous_neg
  have hg_int : Integrable g :=
    (integrable_integral_exp_mul_linearMixJointPDFReal hα ha₂₂ hdet hγ₁ hγ₂ t).comp_neg
  have hFg_fun : 𝓕 g =
      fun w : ℝ ↦ linearMixJointCharFun α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t (2 * π * w) :=
    funext (fourier_neg_integral_exp_mul_linearMixJointPDFReal hα ha₂₂ hdet hγ₁ hγ₂ t)
  have hFg_int : Integrable (𝓕 g) := by
    have hm : Measurable (𝓕 g) := by
      rw [hFg_fun, linearMixJointCharFun_def]
      fun_prop
    have hc_ne : 2 * π * a₂₂ ≠ 0 := by positivity [Real.pi_pos, ha₂₂]
    have hw2 : 0 < (γ₂ : ℝ) ^ α := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hγ₂) α
    have hbound : Integrable
        (fun w : ℝ ↦ Real.exp (-((γ₂ : ℝ) ^ α * |2 * π * a₂₂ * w + a₁₂ * t| ^ α))) := by
      have h1 := integrable_exp_neg_mul_abs_rpow_loc hα.1 hw2
      refine (integrable_comp_mul_add hc_ne (a₁₂ * t) h1).congr (ae_of_all _ fun w ↦ ?_)
      dsimp only
    refine hbound.mono' hm.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    rw [hFg_fun]
    dsimp only
    rw [linearMixJointCharFun_apply, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    refine Real.exp_le_exp.mpr ?_
    have h1 : 0 ≤ (γ₁ : ℝ) ^ α * |a₁₁ * t + a₂₁ * (2 * π * w)| ^ α := by positivity
    have h2 : a₁₂ * t + a₂₂ * (2 * π * w) = 2 * π * a₂₂ * w + a₁₂ * t := by ring
    rw [h2]
    linarith
  have hinv := congrFun (hg_cont.fourierInv_fourier_eq hg_int hFg_int) (-y)
  have hinv_lhs : (𝓕⁻ (𝓕 g)) (-y) =
      ((2 * π : ℝ) : ℂ)⁻¹ * linearMixFourierI α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t y := by
    rw [Real.fourierInv_eq', hFg_fun]
    let H : ℝ → ℂ := fun s ↦
      linearMixJointCharFun α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t s *
        Complex.exp (-(((s * y : ℝ) : ℂ) * Complex.I))
    have hH_meas : AEStronglyMeasurable H volume := by
      have hm : Measurable H := by
        dsimp only [H]
        rw [linearMixJointCharFun_def]
        fun_prop
      exact hm.aestronglyMeasurable
    have h2pi : (2 * π : ℝ) ≠ 0 := by positivity [Real.pi_pos]
    have hcomp := integral_comp_mul_add h2pi 0 hH_meas
    have hcomp_eq :
        (fun w : ℝ ↦ Complex.exp ((↑(2 * π * ⟪w, -y⟫) * Complex.I)) •
            linearMixJointCharFun α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t (2 * π * w)) =
          fun w : ℝ ↦ H (2 * π * w + 0) := by
      ext w
      dsimp only [H]
      simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, add_zero]
      rw [mul_comm]
      congr 2
      push_cast
      ring
    rw [hcomp_eq, hcomp, Complex.real_smul, abs_of_pos (by positivity : 0 < 2 * π),
      Complex.ofReal_inv]
    congr 1
    have hH_eq : H = fun s : ℝ ↦ linearMixFourierG α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t s y := by
      ext s
      dsimp only [H]
      exact (linearMixFourierG_apply α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t s y).symm
    rw [hH_eq, ← linearMixFourierI_apply]
  have hf_y : f y = ((2 * π : ℝ) : ℂ)⁻¹ * linearMixFourierI α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t y := by
    have hgy : g (-y) = f y := by simp [g]
    rw [← hgy, ← hinv, hinv_lhs]
  rw [hchar_eq, hf_y, ← mul_assoc]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    mul_comm (stablePDFReal α 0 s_Y 0 y) (2 * π), Complex.ofReal_inv]

/-- First-moment integrability under `linearMixCondMeasure` for ALL `α ∈ Ioc 0 2` (including the
heavy-tailed regime `0 < α ≤ 1`): when `a₂₁ ≠ 0`, `a₂₂ ≠ 0`, `a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0`,
`0 < γ₁`, and `0 < γ₂`, `id` is integrable with respect to
`linearMixCondMeasure α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y` for every `y : ℝ`. -/
theorem integrable_id_linearMixCondMeasure {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hα : α ∈ Ioc 0 2)
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0)
    {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (y : ℝ) :
    Integrable id (linearMixCondMeasure α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y) := by
  have hcond_meas : Measurable (linearMixCondPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y) :=
    (measurable_linearMixCondPDFReal_uncurry α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂).comp
      (measurable_const.prodMk measurable_id)
  rw [linearMixCondMeasure_def, integrable_withDensity_ofReal_iff hcond_meas.aemeasurable
    (ae_of_all _ (linearMixCondPDFReal_nonneg α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y))]
  set d := a₁₁ * a₂₂ - a₁₂ * a₂₁
  set pY := stablePDFReal α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0 y
  have hpY_pos : 0 < pY := stablePDFReal_linearMixY_pos_of_snd hα a₂₁ ha₂₂ γ₁ hγ₂ y
  set C₁ := (2 * π)⁻¹ * ∫ t : ℝ, Real.exp (-((γ₁ : ℝ) ^ α * |t| ^ α))
  set K := |d|⁻¹ * (|d / a₂₂| * π⁻¹ + |a₁₂ / a₂₂ * y| * C₁) / pY
  have hc_ne : (-a₂₁ / d) ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha₂₁) hdet
  have hint_u2 : Integrable
      (fun x : ℝ ↦ stablePDFReal α 0 γ₂ 0 ((-a₂₁ * x + a₁₁ * y) / d)) := by
    have h1 := integrable_comp_mul_add hc_ne ((a₁₁ * y) / d) (integrable_stablePDFReal α 0 γ₂ 0)
    refine h1.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    congr 1
    ring
  have hm_prod : Measurable
      (fun x : ℝ ↦ linearMixCondPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y x • id x) :=
    hcond_meas.smul measurable_id
  refine (hint_u2.const_mul K).mono' hm_prod.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [smul_eq_mul, id_eq, mul_comm _ x, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (linearMixCondPDFReal_nonneg α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y x),
    linearMixCondPDFReal_apply, linearMixJointPDFReal_apply]
  set u₁ := (a₂₂ * x - a₁₂ * y) / d
  set u₂ := (-a₂₁ * x + a₁₁ * y) / d
  have hx_eq : x = (d / a₂₂) * u₁ + (a₁₂ / a₂₂) * y := by
    have h1 : d * u₁ = a₂₂ * x - a₁₂ * y := mul_div_cancel₀ (a₂₂ * x - a₁₂ * y) hdet
    have h2 : (d / a₂₂) * u₁ + (a₁₂ / a₂₂) * y = (d * u₁ + a₁₂ * y) / a₂₂ := by ring
    rw [h2, h1, sub_add_cancel, mul_div_cancel_left₀ x ha₂₂]
  have hx_abs : |x| ≤ |d / a₂₂| * |u₁| + |a₁₂ / a₂₂ * y| := by
    calc |x| = |(d / a₂₂) * u₁ + (a₁₂ / a₂₂) * y| := by rw [hx_eq]
      _ ≤ |(d / a₂₂) * u₁| + |(a₁₂ / a₂₂) * y| := abs_add_le _ _
      _ = |d / a₂₂| * |u₁| + |a₁₂ / a₂₂ * y| := by rw [abs_mul]
  have h1 : |u₁| * stablePDFReal α 0 γ₁ 0 u₁ ≤ π⁻¹ :=
    abs_mul_stablePDFReal_le hα hγ₁ u₁
  have h2 : stablePDFReal α 0 γ₁ 0 u₁ ≤ C₁ :=
    stablePDFReal_zero_le_const hα hγ₁ u₁
  have hp1_nn : 0 ≤ stablePDFReal α 0 γ₁ 0 u₁ := stablePDFReal_nonneg α 0 γ₁ 0 u₁
  have hp2_nn : 0 ≤ stablePDFReal α 0 γ₂ 0 u₂ := stablePDFReal_nonneg α 0 γ₂ 0 u₂
  have hnum :
      |x| * (|d|⁻¹ * stablePDFReal α 0 γ₁ 0 u₁ * stablePDFReal α 0 γ₂ 0 u₂) ≤
        |d|⁻¹ * (|d / a₂₂| * π⁻¹ + |a₁₂ / a₂₂ * y| * C₁) * stablePDFReal α 0 γ₂ 0 u₂ := by
    calc |x| * (|d|⁻¹ * stablePDFReal α 0 γ₁ 0 u₁ * stablePDFReal α 0 γ₂ 0 u₂)
        ≤ (|d / a₂₂| * |u₁| + |a₁₂ / a₂₂ * y|) *
            (|d|⁻¹ * stablePDFReal α 0 γ₁ 0 u₁ * stablePDFReal α 0 γ₂ 0 u₂) := by
          gcongr
      _ = |d|⁻¹ * (|d / a₂₂| * (|u₁| * stablePDFReal α 0 γ₁ 0 u₁) +
            |a₁₂ / a₂₂ * y| * stablePDFReal α 0 γ₁ 0 u₁) * stablePDFReal α 0 γ₂ 0 u₂ := by
          ring
      _ ≤ |d|⁻¹ * (|d / a₂₂| * π⁻¹ + |a₁₂ / a₂₂ * y| * C₁) * stablePDFReal α 0 γ₂ 0 u₂ := by
          gcongr
  calc |x| * (|d|⁻¹ * stablePDFReal α 0 γ₁ 0 u₁ * stablePDFReal α 0 γ₂ 0 u₂ / pY)
      = |x| * (|d|⁻¹ * stablePDFReal α 0 γ₁ 0 u₁ * stablePDFReal α 0 γ₂ 0 u₂) / pY := by ring
    _ ≤ (|d|⁻¹ * (|d / a₂₂| * π⁻¹ + |a₁₂ / a₂₂ * y| * C₁) *
          stablePDFReal α 0 γ₂ 0 u₂) / pY :=
        div_le_div_of_nonneg_right hnum hpY_pos.le
    _ = K * stablePDFReal α 0 γ₂ 0 u₂ := by dsimp only [K]; ring

/-- Closed-form conditional expectation under `linearMixCondMeasure` for ALL `α ∈ Ioc 0 2`:
`∫ x : ℝ, x ∂(linearMixCondMeasure α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y) =
  linearMixCondExp α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y`. -/
theorem integral_linearMixCondMeasure {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hα : α ∈ Ioc 0 2)
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0)
    {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (y : ℝ) :
    ∫ x : ℝ, x ∂(linearMixCondMeasure α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y) =
      linearMixCondExp α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y := by
  let μy := linearMixCondMeasure α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y
  let _ : IsProbabilityMeasure μy :=
    isProbabilityMeasure_linearMixCondMeasure hα ha₂₂ hdet hγ₁ hγ₂ y
  have hint_id : Integrable id μy :=
    integrable_id_linearMixCondMeasure hα ha₂₁ ha₂₂ hdet hγ₁ hγ₂ y
  have hmemLp : MemLp id (↑(1 : ℕ)) μy := by
    simpa using memLp_one_iff_integrable.mpr hint_id
  have hiter := iteratedDeriv_charFun (μ := μy) (n := 1) (t := 0) hmemLp
  simp only [iteratedDeriv_one, pow_one, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
    mul_one] at hiter
  have hchar_fun : charFun μy = fun t : ℝ ↦
      ((2 * π * stablePDFReal α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0 y : ℝ) : ℂ)⁻¹ *
        linearMixFourierI α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t y := by
    ext t
    exact charFun_linearMixCondMeasure hα ha₂₂ hdet hγ₁ hγ₂ t y
  have hderiv_I :=
    hasDerivAt_linearMixFourierI_zero (a₁₁ := a₁₁) (a₁₂ := a₁₂) hα.1 ha₂₁ ha₂₂ hγ₁ hγ₂ y
  have hderiv_char : HasDerivAt (charFun μy)
      (((2 * π * stablePDFReal α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0 y : ℝ) : ℂ)⁻¹ *
        ∫ s : ℝ, (linearMixFourierH α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 s : ℂ) *
          linearMixFourierG α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 s y) 0 := by
    rw [hchar_fun]
    exact hderiv_I.const_mul _
  have hfour := linearMix_fourier_condExp_eq (a₁₁ := a₁₁) (a₁₂ := a₁₂) (a₂₂ := a₂₂)
    hα ha₂₁ hγ₁ γ₂ y
  have hderiv_val : deriv (charFun μy) 0 =
      Complex.I * (linearMixCondExp α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y : ℂ) := by
    rw [hderiv_char.deriv, ← hfour]
    set p := stablePDFReal α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0 y
    have hp : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (stablePDFReal_linearMixY_pos_of_snd hα a₂₁ ha₂₂ γ₁ hγ₂ y).ne'
    have h2pi : ((2 * π : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity [Real.pi_pos])
    push_cast
    field_simp [hp, h2pi, Complex.I_ne_zero]
  have heq_complex :
      Complex.I * ((∫ x : ℝ, x ∂μy : ℝ) : ℂ) =
        Complex.I * (linearMixCondExp α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y : ℂ) := by
    rw [← hderiv_val, hiter, integral_complex_ofReal]
  exact Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero heq_complex)

/-- **Theorem 1 (`\label{th:linearcondexp}`, `\eqref{eq:condexpct}`) via genuine regular
conditional distributions for ALL `α ∈ Ioc 0 2` (including `0 < α ≤ 1`):**
for `P.map Y`-almost every `y`, `id` is integrable under `condDistrib X Y P y` and its
conditional mean equals `linearMixCondExp α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y`. -/
theorem integral_condDistrib_linearMix_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z₁ Z₂ : Ω → ℝ} {α : ℝ} (hα : α ∈ Ioc 0 2) {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0)
    {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hZ₁ : HasLaw Z₁ (stableMeasure α 0 γ₁ 0) P)
    (hZ₂ : HasLaw Z₂ (stableMeasure α 0 γ₂ 0) P)
    (hind : IndepFun Z₁ Z₂ P) :
    ∀ᵐ y ∂(P.map (linearMixY a₂₁ a₂₂ Z₁ Z₂)),
      Integrable id
        (condDistrib (linearMixX a₁₁ a₁₂ Z₁ Z₂) (linearMixY a₂₁ a₂₂ Z₁ Z₂) P y) ∧
      ∫ x : ℝ, x ∂(condDistrib (linearMixX a₁₁ a₁₂ Z₁ Z₂)
          (linearMixY a₂₁ a₂₂ Z₁ Z₂) P y) =
        linearMixCondExp α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y := by
  filter_upwards [condDistrib_linearMixX_ae_eq hα ha₂₂ hdet hγ₁ hγ₂ hZ₁ hZ₂ hind] with y hy
  rw [hy, linearMixCondKernel_apply]
  exact ⟨integrable_id_linearMixCondMeasure hα ha₂₁ ha₂₂ hdet hγ₁ hγ₂ y,
    integral_linearMixCondMeasure hα ha₂₁ ha₂₂ hdet hγ₁ hγ₂ y⟩

end ConditionalCharacteristicAndMean

end Papers.arxiv_2601_09554
