/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Mohamad Fakhouri, "RanSOM:
   Second-Order Momentum with Randomized Scaling for Constrained and Unconstrained
   Optimization", arXiv:2602.06824 (v3), https://arxiv.org/abs/2602.06824v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06824.Defs
public import Papers.arxiv_2602_06824.Smoothness
public import Papers.arxiv_2602_06824.SteinMoments
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Stein-Type Identities for Randomized Optimization and Distribution Moments

Formalizes the master integration-by-parts identity, the Exponential and Beta Stein-type lemmas,
their specialization to gradient paths `s ↦ gradient f (x + s • d)` under both uniform Hessian
bounds and pointwise `(L₀, L₁)` geometric smoothness, conditional Stein unbiasedness for
**RanSOM-E** and **RanSOM-B**, and the normalized moment and exponential MGF bounds.

## Main declarations

- **Master Stein identity**: `stein_master_identity`, `stein_master_identity_measure`,
  `stein_master_identity_hasLaw`.
- **Exponential Stein identity**: `stein_exponential_identity_measure_of_integrable`,
  `stein_exponential_identity_hasLaw_of_integrable`, `stein_exponential_identity_measure`,
  `stein_exponential_identity_hasLaw`, `stein_exponential_gradient_path`,
  `stein_exponential_gradient_path_of_pointwise`.
- **Beta Stein identity**: `stein_beta_identity_measure`, `stein_beta_identity_hasLaw`,
  `stein_beta_gradient_path`.
- **Distribution moments & MGFs**: `expMeasure_first_moment`, `expMeasure_second_moment`,
  `expMeasure_descentConst`, `expMeasure_steinWeightMoment`, `expMeasure_rpow_moment`,
  `expMeasure_div_rpow_moment`, `integrable_exp_mul_expMeasure_inv`, `expMeasure_exp_moment`,
  `integrable_rpow_mul_exp_expMeasure`, `expMeasure_rpow_exp_moment`,
  `expMeasure_steinPlusStepMoment_le_tilde`, `expMeasure_steinPlusStepMoment_le_five`,
  `expMeasure_steinPlusStepMoment_le_six`, `expMeasure_steinPlusStepMoment_two`,
  `betaMeasure_one_first_moment`, `betaMeasure_one_second_moment`,
  `betaMeasure_one_descentConst_eq`, `betaMeasure_one_descentConst_le_two`,
  `betaMeasure_one_steinWeightMoment_le`, `betaMeasure_one_steinWeightMoment_le_two_rpow`,
  `betaMeasure_one_steinWeightMoment_le_four`, `betaMeasure_one_steinPlusStepMoment_le`,
  `betaMeasure_one_steinPlusStepMoment_le_hat`, `betaMwsHat_le_twelve`,
  `betaMeasure_one_steinPlusStepMoment_le_twelve`.
- **Appendix C.4 constant envelopes**: `one_div_one_sub_rpow_le_eight`,
  `one_div_one_sub_rpow_le_thirtyTwo`, `steinTildeCB_nonneg`, `steinTildeCB_le`,
  `steinTildeCB_le_fortyEight`, `steinTildeCA_nonneg`, `steinTildeCA_le`,
  `steinCDeltaRpow_nonneg`, `steinCDeltaRpow_le`.
- **Conditional Stein unbiasedness**: `condExp_indep_comp_eq_zero_of_integral_eq_zero`,
  `ransome_stein_condExp_eq_zero`, `ransome_stein_condExp_eq_zero_of_pointwise_schedule`,
  `ransome_stein_condExp_eq_zero_of_pointwise`, `ransomb_stein_condExp_eq_zero`.

## Source correspondence

Formalizes Section 3.1 of `preprint.tex`
and Appendix C.3 and C.4 of
`appendix_body.tex` (`arXiv:2602.06824v3`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_06824

open Filter MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

/-! ### Master Stein integration-by-parts identity (Appendix C.3) -/

section MasterStein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Master Stein Identity (probability-space form, Lemma `lem:app:master`, eq.
`eq:app:master`)**: for a nonnegative a.e. measurable random variable `s : Ω → ℝ` on `(Ω, P)` and
a `C¹` curve `g : ℝ → E` on `[0, ∞)` satisfying `∫_0^∞ ‖g' z‖ P(s > z) dz < ∞`, both
`g (s ω) - g 0` is `P`-integrable and `∫ ω, (g (s ω) - g 0) ∂P = ∫ z in Ioi 0, P(s > z) • g' z`.
-/
theorem stein_master_identity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Ω → ℝ} (hs_meas : AEMeasurable s P) (hs_nonneg : ∀ᵐ ω ∂P, 0 ≤ s ω)
    {g g' : ℝ → E} (hg : ∀ x : ℝ, 0 ≤ x → HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Ici 0))
    (hint : IntegrableOn (fun z : ℝ ↦ ‖g' z‖ * P.real {ω | z < s ω}) (Ioi 0) volume) :
    Integrable (fun ω ↦ g (s ω) - g 0) P ∧
      ∫ ω, (g (s ω) - g 0) ∂P = ∫ z in Ioi (0 : ℝ), P.real {ω | z < s ω} • g' z := by
  let s' : Ω → ℝ := hs_meas.mk s
  have hs'_meas : Measurable s' := hs_meas.measurable_mk
  have hs'_ae : s =ᵐ[P] s' := hs_meas.ae_eq_mk
  have hs'_nonneg : ∀ᵐ ω ∂P, 0 ≤ s' ω :=
    hs_nonneg.mp (hs'_ae.mono fun _ heq h0 ↦ by rwa [← heq])
  have hreal_eq : ∀ z : ℝ, P.real {ω | z < s' ω} = P.real {ω | z < s ω} := fun z ↦ by
    have hset : ({ω | z < s' ω} : Set Ω) =ᵐ[P] {ω | z < s ω} := by
      filter_upwards [hs'_ae] with ω hω; simp [hω]
    rw [Measure.real, Measure.real, MeasureTheory.measure_congr hset]
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : Ω → ℝ → E := fun ω z ↦ if z < s' ω then g' z else 0
  have hm : ∀ z : ℝ, MeasurableSet {ω : Ω | z < s' ω} :=
    fun _ ↦ measurableSet_lt measurable_const hs'_meas
  have hFz_ind : ∀ z : ℝ, (fun ω ↦ F ω z) = ({ω : Ω | z < s' ω}).indicator (fun _ ↦ g' z) :=
    fun z ↦ funext fun ω ↦ by by_cases h : z < s' ω <;> simp [F, Set.indicator, h]
  have hg'_meas : AEStronglyMeasurable g' μ₀ :=
    (hg'_cont.aestronglyMeasurable measurableSet_Ici).mono_ac
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono Ioi_subset_Ici_self le_rfl))
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (P.prod μ₀) := by
    have hprod := hg'_meas.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := P) (ν := μ₀))
    have hlt : MeasurableSet {p : Ω × ℝ | p.2 < s' p.1} :=
      measurableSet_lt measurable_snd (hs'_meas.comp measurable_fst)
    exact (hprod.indicator hlt).congr (ae_of_all _ fun p ↦ by
      by_cases h : p.2 < s' p.1 <;> simp [F, Set.indicator, Function.uncurry, h])
  have hnorm_ω : ∀ z : ℝ,
      ∫ ω, ‖Function.uncurry F (ω, z)‖ ∂P = ‖g' z‖ * P.real {ω | z < s ω} := fun z ↦ by
    have hrew : (fun ω ↦ ‖Function.uncurry F (ω, z)‖) =
        ({ω : Ω | z < s' ω}).indicator (fun _ ↦ ‖g' z‖) := by
      ext ω; by_cases h : z < s' ω <;> simp [F, Set.indicator, Function.uncurry, h]
    rw [hrew, integral_indicator (hm z), setIntegral_const, smul_eq_mul, mul_comm, hreal_eq z]
  have hF_int : Integrable (Function.uncurry F) (P.prod μ₀) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨(ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun z _ ↦ ?_),
      hint.congr_fun (fun z _ ↦ (hnorm_ω z).symm) measurableSet_Ioi⟩
    rw [show (fun ω ↦ Function.uncurry F (ω, z)) = _ from hFz_ind z]
    exact (integrable_const (g' z)).indicator (hm z)
  have hae_eq : (fun ω ↦ ∫ z in Ioi (0 : ℝ), F ω z) =ᵐ[P] fun ω ↦ g (s ω) - g 0 := by
    filter_upwards [hs'_nonneg, hs'_ae] with ω h0 heq
    rw [heq]
    rcases eq_or_lt_of_le h0 with hzero | _
    · have hFz : ∀ z ∈ Ioi (0 : ℝ), F ω z = 0 := fun z hz ↦ by
        simp only [F, ← hzero, (mem_Ioi.1 hz).not_gt, ↓reduceIte]
      rw [setIntegral_congr_fun measurableSet_Ioi hFz, integral_zero, ← hzero, sub_self]
    · have hftc : ∫ z in (0 : ℝ)..s' ω, g' z = g (s' ω) - g 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun z hz ↦ hg z (by rw [uIcc_of_le h0] at hz; exact hz.1))
          (hg'_cont.mono (by rw [uIcc_of_le h0]; exact Icc_subset_Ici_self)).intervalIntegrable
      have hrew : (fun z ↦ F ω z) = (Iio (s' ω)).indicator g' := by ext z; simp [F, Set.indicator]
      rw [hrew, integral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h0, hftc]
  refine ⟨hF_int.integral_prod_left.congr hae_eq, ?_⟩
  rw [← integral_congr_ae hae_eq, MeasureTheory.integral_integral_swap hF_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [hFz_ind z, integral_indicator (hm z), setIntegral_const, hreal_eq z]

/-- **Master Stein Identity (measure form)**: for a probability measure `μ` supported a.e. on
`[0, ∞)` and a `C¹` curve `g : ℝ → E` on `[0, ∞)` with `∫_0^∞ ‖g' z‖ μ(z, ∞) dz < ∞`, both
`g s - g 0` is `μ`-integrable and `∫ s, (g s - g 0) ∂μ = ∫ z in Ioi 0, μ.real (Ioi z) • g' z`. -/
theorem stein_master_identity_measure
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ_nonneg : ∀ᵐ s ∂μ, 0 ≤ s)
    {g g' : ℝ → E} (hg : ∀ x : ℝ, 0 ≤ x → HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Ici 0))
    (hint : IntegrableOn (fun z : ℝ ↦ ‖g' z‖ * μ.real (Ioi z)) (Ioi 0) volume) :
    Integrable (fun s ↦ g s - g 0) μ ∧
      ∫ s, (g s - g 0) ∂μ = ∫ z in Ioi (0 : ℝ), μ.real (Ioi z) • g' z :=
  stein_master_identity aemeasurable_id hμ_nonneg hg hg'_cont hint

/-- **Master Stein Identity (`HasLaw` form, Lemma `lem:app:master`, eq. `eq:app:master`)**:
if `s` has law `μ` on `(Ω, P)` with `s ≥ 0` a.e. and `∫_0^∞ ‖g' z‖ P(s > z) dz < ∞`, then
`g (s ω) - g 0` is `P`-integrable and
`∫ ω, (g (s ω) - g 0) ∂P = ∫ z in Ioi 0, P.real {ω | z < s ω} • g' z`. -/
theorem stein_master_identity_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {s : Ω → ℝ}
    (hs_law : HasLaw s μ P) (hs_nonneg : ∀ᵐ ω ∂P, 0 ≤ s ω)
    {g g' : ℝ → E} (hg : ∀ x : ℝ, 0 ≤ x → HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Ici 0))
    (hint : IntegrableOn (fun z : ℝ ↦ ‖g' z‖ * P.real {ω | z < s ω}) (Ioi 0) volume) :
    Integrable (fun ω ↦ g (s ω) - g 0) P ∧
      ∫ ω, (g (s ω) - g 0) ∂P = ∫ z in Ioi (0 : ℝ), P.real {ω | z < s ω} • g' z := by
  have _ : IsProbabilityMeasure μ := hs_law.isProbabilityMeasure_iff.1 ‹_›
  have hreal : ∀ z : ℝ, P.real {ω | z < s ω} = μ.real (Ioi z) := fun z ↦ by
    rw [Measure.real, Measure.real, ← hs_law.map_eq,
      Measure.map_apply_of_aemeasurable hs_law.aemeasurable measurableSet_Ioi]; rfl
  obtain ⟨hi_μ, heq_μ⟩ := stein_master_identity_measure
    ((hs_law.ae_iff measurableSet_Ici.mem).1 hs_nonneg) hg hg'_cont
    (hint.congr_fun (fun z _ ↦ by dsimp only; rw [hreal z]) measurableSet_Ioi)
  refine ⟨hs_law.integrable_comp hi_μ, ?_⟩
  change ∫ ω, ((fun u ↦ g u - g 0) ∘ s) ω ∂P = _
  rw [hs_law.integral_comp hi_μ.aestronglyMeasurable, heq_μ]
  exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by rw [hreal z]

end MasterStein

/-! ### Exponential Stein identity (Section 3.1 / Appendix C.3, `\label{lem:app:stein}`(1)) -/

section ExponentialStein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Exponential Stein Identity (integrable form, Lemma 3.1(1) / Lemma C.3(1))**:
for `r > 0` and a `C¹` curve `g : ℝ → E` on `[0, ∞)` satisfying the master integrability condition
`IntegrableOn (fun z ↦ ‖g' z‖ * exp (-(r * z))) (Ioi 0) volume`, both `g s - g 0` and `g'` are
integrable against `expMeasure r` and `∫ s, (g s - g 0) ∂(expMeasure r) = r⁻¹ • ∫ s, g' s ∂(...)`.
-/
theorem stein_exponential_identity_measure_of_integrable {r : ℝ} (hr : 0 < r) {g g' : ℝ → E}
    (hg : ∀ x : ℝ, 0 ≤ x → HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Ici 0))
    (hint : IntegrableOn (fun z : ℝ ↦ ‖g' z‖ * Real.exp (-(r * z))) (Ioi 0) volume) :
    Integrable (fun s ↦ g s - g 0) (ProbabilityTheory.expMeasure r) ∧
      Integrable g' (ProbabilityTheory.expMeasure r) ∧
      ∫ s, (g s - g 0) ∂(ProbabilityTheory.expMeasure r) =
        r⁻¹ • ∫ s, g' s ∂(ProbabilityTheory.expMeasure r) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have hsurv : ∀ z ∈ Ioi (0 : ℝ),
      (ProbabilityTheory.expMeasure r).real (Ioi z) = Real.exp (-(r * z)) := fun z hz ↦ by
    rw [TauCeti.Probability.measureReal_Ioi_expMeasure hr z, ite_eq_left hz.le]
  obtain ⟨hi_g, heq_g⟩ := stein_master_identity_measure
    ((TauCeti.Probability.ae_pos_expMeasure r).mono fun _ h ↦ h.le) hg hg'_cont
    (hint.congr_fun (fun z hz ↦ by dsimp only; rw [hsurv z hz]) measurableSet_Ioi)
  have hg'_meas_Ioi : AEStronglyMeasurable g' (volume.restrict (Ioi (0 : ℝ))) :=
    (hg'_cont.aestronglyMeasurable measurableSet_Ici).mono_ac
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono Ioi_subset_Ici_self le_rfl))
  have hexp_smul_int : IntegrableOn (fun z : ℝ ↦ Real.exp (-(r * z)) • g' z) (Ioi 0) := by
    refine hint.mono' (((Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg).aestronglyMeasurable).smul hg'_meas_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z _
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  have hi_g' : Integrable g' (ProbabilityTheory.expMeasure r) := by
    rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr]
    exact IntegrableOn.congr_fun (hexp_smul_int.smul r) (fun z _ ↦ by
      rw [Pi.smul_apply, smul_smul, mul_comm r]) measurableSet_Ioi
  refine ⟨hi_g, hi_g', ?_⟩
  rw [heq_g, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr,
    setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by rw [hsurv z hz]]
  have heq_rhs : ∫ z in Ioi (0 : ℝ), (r * Real.exp (-(r * z))) • g' z =
      r • ∫ z in Ioi (0 : ℝ), Real.exp (-(r * z)) • g' z := by
    rw [← integral_smul]
    exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ (smul_smul r _ (g' z)).symm
  rw [heq_rhs, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- **Exponential Stein Identity (`HasLaw` integrable form)**: if `S` has law `expMeasure r`
(`r > 0`) and `‖g' z‖ * exp (-(r * z))` is integrable on `(0, ∞)`, then `g (S ω) - g 0` and
`g' (S ω)` are `P`-integrable and `∫ ω, (g (S ω) - g 0) ∂P = r⁻¹ • ∫ ω, g' (S ω) ∂P`. -/
theorem stein_exponential_identity_hasLaw_of_integrable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hS : HasLaw S (ProbabilityTheory.expMeasure r) P)
    {g g' : ℝ → E} (hg : ∀ x : ℝ, 0 ≤ x → HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Ici 0))
    (hint : IntegrableOn (fun z : ℝ ↦ ‖g' z‖ * Real.exp (-(r * z))) (Ioi 0) volume) :
    Integrable (fun ω ↦ g (S ω) - g 0) P ∧ Integrable (fun ω ↦ g' (S ω)) P ∧
      ∫ ω, (g (S ω) - g 0) ∂P = r⁻¹ • ∫ ω, g' (S ω) ∂P := by
  obtain ⟨hi_g, hi_g', heq⟩ :=
    stein_exponential_identity_measure_of_integrable hr hg hg'_cont hint
  refine ⟨hS.integrable_comp hi_g, hS.integrable_comp hi_g', ?_⟩
  change ∫ ω, ((fun s ↦ g s - g 0) ∘ S) ω ∂P = r⁻¹ • ∫ ω, (g' ∘ S) ω ∂P
  rw [hS.integral_comp hi_g.aestronglyMeasurable,
    hS.integral_comp hi_g'.aestronglyMeasurable, heq]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma integrableOn_norm_exp_of_bound {r M : ℝ} (hr : 0 < r) {g' : ℝ → E}
    (hg'_cont : ContinuousOn g' (Ici 0)) (hbdd : ∀ x : ℝ, 0 ≤ x → ‖g' x‖ ≤ M) :
    IntegrableOn (fun z : ℝ ↦ ‖g' z‖ * Real.exp (-(r * z))) (Ioi 0) volume := by
  have hint_exp : IntegrableOn (fun z : ℝ ↦ M * Real.exp (-(r * z))) (Ioi 0) volume :=
    IntegrableOn.congr_fun
      ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one hr).const_mul M)
      (fun z _ ↦ by simp) measurableSet_Ioi
  refine hint_exp.mono'
    (((hg'_cont.mono Ioi_subset_Ici_self).norm.aestronglyMeasurable measurableSet_Ioi).mul
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (hbdd z hz.le) (Real.exp_pos _).le

/-- **Exponential Stein Identity (measure form, Lemma 3.1(1) / Lemma C.3(1))**:
for `r > 0` and a differentiable curve `g : ℝ → E` with continuous bounded derivative `g'` on
`[0, ∞)`, `∫ s, (g s - g 0) ∂(expMeasure r) = r⁻¹ • ∫ s, g' s ∂(expMeasure r)`. -/
theorem stein_exponential_identity_measure {r M : ℝ} (hr : 0 < r) {g g' : ℝ → E}
    (hg : ∀ x : ℝ, 0 ≤ x → HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Ici 0))
    (hbdd : ∀ x : ℝ, 0 ≤ x → ‖g' x‖ ≤ M) :
    ∫ s, (g s - g 0) ∂(ProbabilityTheory.expMeasure r) =
      r⁻¹ • ∫ s, g' s ∂(ProbabilityTheory.expMeasure r) :=
  (stein_exponential_identity_measure_of_integrable hr hg hg'_cont
    (integrableOn_norm_exp_of_bound hr hg'_cont hbdd)).2.2

/-- **Exponential Stein Identity (random-variable form)**: if `S` has law `expMeasure r` (`r > 0`),
then `∫ ω, (g (S ω) - g 0) ∂P = r⁻¹ • ∫ ω, g' (S ω) ∂P`. -/
theorem stein_exponential_identity_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {r M : ℝ} (hr : 0 < r)
    (hS : HasLaw S (ProbabilityTheory.expMeasure r) P)
    {g g' : ℝ → E} (hg : ∀ x : ℝ, 0 ≤ x → HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Ici 0))
    (hbdd : ∀ x : ℝ, 0 ≤ x → ‖g' x‖ ≤ M) :
    ∫ ω, (g (S ω) - g 0) ∂P = r⁻¹ • ∫ ω, g' (S ω) ∂P :=
  (stein_exponential_identity_hasLaw_of_integrable hr hS hg hg'_cont
    (integrableOn_norm_exp_of_bound hr hg'_cont hbdd)).2.2

end ExponentialStein

/-! ### Beta Stein identity (Section 3.1 / Appendix C.3, `\label{lem:app:stein}`(2)) -/

section BetaStein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Helper: for `0 < K` and `z ∈ (0, 1)`, `∫ s in Ioo z 1, K * (1 - s) ^ (K - 1) = (1 - z) ^ K`. -/
private lemma integral_betaOne_tail {K z : ℝ} (hK : 0 < K) (hz0 : 0 < z) (hz1 : z < 1) :
    ∫ s in Ioo z 1, K * (1 - s) ^ (K - 1) = (1 - z) ^ K := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz1.le]
  have hderiv : ∀ s ∈ Ioo z 1,
      HasDerivAt (fun t : ℝ ↦ -((1 - t) ^ K)) (K * (1 - s) ^ (K - 1)) s := fun s hs ↦ by
    have hrpow : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ K) (K * (1 - s) ^ (K - 1) * (-1)) s :=
      (Real.hasDerivAt_rpow_const (Or.inl (sub_pos.2 hs.2).ne')).comp s
        (by simpa using (hasDerivAt_id s).const_sub (1 : ℝ))
    convert hrpow.neg using 1; ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ K * (1 - s) ^ (K - 1)) volume z 1 := by
    simpa [sub_self, Real.rpow_zero] using (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow
      zero_lt_one hK ⟨hz0.le, hz1.le⟩ ⟨zero_le_one, le_rfl⟩).const_mul K
  have hc_all : Continuous (fun t : ℝ ↦ -((1 - t) ^ K)) :=
    ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hK.le).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (hab := hz1) (hderiv := hderiv)
    (hint := hint) (ha := hc_all.continuousAt.continuousWithinAt)
    (hb := hc_all.continuousAt.continuousWithinAt)]
  simp [Real.zero_rpow hK.ne']

/-- Helper: for `0 < K` and `x ∈ (0, 1)`, `betaPDFReal 1 K x = K * (1 - x) ^ (K - 1)`. -/
private lemma betaPDFReal_one_eq {K x : ℝ} (hK : 0 < K) (hx : x ∈ Ioo (0 : ℝ) 1) :
    betaPDFReal 1 K x = K * (1 - x) ^ (K - 1) := by
  rw [betaPDFReal, ite_eq_left ⟨hx.1, hx.2⟩, sub_self, Real.rpow_zero, mul_one]
  have hbeta : beta 1 K = 1 / K := by
    rw [beta, Real.Gamma_one, one_mul, add_comm, Real.Gamma_add_one hK.ne']
    field_simp [hK.ne', (Real.Gamma_pos_of_pos hK).ne']
  rw [hbeta]; field_simp [hK.ne']

/-- Helper: survival function `(betaMeasure 1 K).real (Ioi z)` for `K > 0` and `z > 0`. -/
private lemma measureReal_Ioi_betaMeasure_one {K z : ℝ} (hK : 0 < K) (hz0 : 0 < z) :
    (betaMeasure 1 K).real (Ioi z) = if z < 1 then (1 - z) ^ K else 0 := by
  split_ifs with hz1
  · have h1 : (betaMeasure 1 K).real (Ioi z) =
        ∫ s, (Ioi z).indicator (fun _ ↦ (1 : ℝ)) s ∂(betaMeasure 1 K) := by
      rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one]
    rw [h1, TauCeti.Probability.integral_betaMeasure_eq zero_lt_one hK]
    have hrew : (fun s : ℝ ↦ betaPDFReal 1 K s • (Ioi z).indicator (fun _ ↦ (1 : ℝ)) s) =
        (Ioo z 1).indicator (fun s ↦ K * (1 - s) ^ (K - 1)) := by
      ext s
      by_cases hs : s ∈ Ioo z 1
      · simp [hs, hs.1, betaPDFReal_one_eq hK ⟨hz0.trans hs.1, hs.2⟩]
      · simp only [indicator_of_notMem hs, smul_eq_mul, mul_eq_zero]
        by_cases hzs : z < s
        · left; have hns : ¬ s ∈ Ioo (0 : ℝ) 1 := fun h ↦ hs ⟨hzs, h.2⟩
          rw [betaPDFReal, ite_eq_right (fun h ↦ hns ⟨h.1, h.2⟩)]
        · right; simp [Set.indicator, hzs]
    rw [hrew, integral_indicator measurableSet_Ioo, integral_betaOne_tail hK hz0 hz1]
  · have hnull : betaMeasure 1 K (Ioi z) = 0 := by
      refine measure_mono_null (fun s hs ↦ ?_)
        (ae_iff.1 (TauCeti.Probability.ae_mem_Ioo_betaMeasure 1 K))
      intro hs_mem
      exact absurd (lt_trans ((not_lt.1 hz1).trans_lt hs) hs_mem.2) (lt_irrefl 1)
    simp [Measure.real, hnull]

/-- **Beta Stein Identity (measure form, Lemma 3.1(2) / Lemma C.3(2))**:
for `K > 0` and a differentiable curve `g : ℝ → E` with continuous derivative `g'` on `[0, 1]`,
`∫ s, (g s - g 0) ∂(betaMeasure 1 K) = ∫ s, ((1 - s) / K) • g' s ∂(betaMeasure 1 K)`. -/
theorem stein_beta_identity_measure {K : ℝ} (hK : 0 < K) {g g' : ℝ → E}
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Icc 0 1)) :
    ∫ s, (g s - g 0) ∂(ProbabilityTheory.betaMeasure 1 K) =
      ∫ s, ((1 - s) / K) • g' s ∂(ProbabilityTheory.betaMeasure 1 K) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 1 K) :=
    ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one hK
  let gTil : ℝ → E := fun x ↦ if x ≤ 1 then g x else g 1 + (x - 1) • g' 1
  let gTil' : ℝ → E := fun x ↦ if x ≤ 1 then g' x else g' 1
  have hgTil : ∀ x : ℝ, 0 ≤ x → HasDerivAt gTil (gTil' x) x := fun x hx ↦ by
    rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · simpa [gTil', hx1.le] using (hg x ⟨hx, hx1.le⟩).congr_of_eventuallyEq
        (Filter.Eventually.mono (Iio_mem_nhds hx1) fun _ hy ↦ ite_eq_left hy.le)
    · have hleft : HasDerivWithinAt gTil (g' 1) (Iic 1) 1 :=
        (hg 1 ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt.congr
          (fun _ hy ↦ ite_eq_left hy) (ite_eq_left le_rfl)
      have hlin : HasDerivAt (fun y : ℝ ↦ g 1 + (y - 1) • g' 1) (g' 1) 1 := by
        simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).smul_const (g' 1)).const_add (g 1)
      have hright : HasDerivWithinAt gTil (g' 1) (Ici 1) 1 :=
        hlin.hasDerivWithinAt.congr (fun y hy ↦ by
          rcases eq_or_lt_of_le hy with rfl | hy1 <;> simp [gTil, *]) (by simp [gTil])
      simpa [gTil'] using hasDerivWithinAt_univ.1
        ((Set.Iic_union_Ici (a := (1 : ℝ))) ▸ hleft.union hright)
    · have hlin : HasDerivAt (fun y : ℝ ↦ g 1 + (y - 1) • g' 1) (g' 1) x := by
        simpa using (((hasDerivAt_id x).sub_const 1).smul_const (g' 1)).const_add (g 1)
      simpa [gTil', not_le.2 hx1] using hlin.congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioi_mem_nhds hx1) fun _ hy ↦ ite_eq_right (not_le.2 hy))
  have hgTil'_cont : ContinuousOn gTil' (Ici 0) := by
    have hunion : Ici (0 : ℝ) = Icc 0 1 ∪ Ici 1 := by
      ext x; simp only [mem_Ici, mem_union, mem_Icc]
      exact ⟨fun hx ↦ (le_or_gt x 1).imp (fun h ↦ ⟨hx, h⟩) le_of_lt,
        fun h ↦ h.elim And.left fun h ↦ zero_le_one.trans h⟩
    rw [hunion]
    refine ContinuousOn.union_of_isClosed (hg'_cont.congr fun x hx ↦ ite_eq_left hx.2)
      ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ g' 1) (Ici 1)).congr fun x hx ↦ by
        rcases eq_or_lt_of_le hx with rfl | hx1 <;> simp [gTil', *])
      isClosed_Icc isClosed_Ici
  have hrpow_cont : ContinuousOn (fun z : ℝ ↦ (1 - z) ^ K) (Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hK.le
  have h_Ioo : ∀ z ∈ Ioo (0 : ℝ) 1,
      (ProbabilityTheory.betaMeasure 1 K).real (Ioi z) • gTil' z = (1 - z) ^ K • g' z :=
    fun z hz ↦ by
      dsimp [gTil']
      rw [ite_eq_left hz.2.le, measureReal_Ioi_betaMeasure_one hK hz.1, ite_eq_left hz.2]
  have h_Ici : ∀ z ∈ Ici (1 : ℝ),
      (ProbabilityTheory.betaMeasure 1 K).real (Ioi z) • gTil' z = 0 := fun z hz ↦ by
    rw [measureReal_Ioi_betaMeasure_one hK (zero_lt_one.trans_le hz),
      ite_eq_right (not_lt.2 hz), zero_smul]
  have hint_master :
      IntegrableOn (fun z : ℝ ↦ ‖gTil' z‖ * (ProbabilityTheory.betaMeasure 1 K).real (Ioi z))
        (Ioi 0) volume := by
    rw [← Ioo_union_Ici_eq_Ioi zero_lt_one, integrableOn_union]
    refine ⟨((hg'_cont.norm.mul hrpow_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun z hz ↦ by
        dsimp [gTil']
        rw [ite_eq_left hz.2.le, measureReal_Ioi_betaMeasure_one hK hz.1, ite_eq_left hz.2])
        measurableSet_Ioo,
      integrableOn_zero.congr_fun (fun z hz ↦ by
        rw [measureReal_Ioi_betaMeasure_one hK (zero_lt_one.trans_le hz),
          ite_eq_right (not_lt.2 hz), mul_zero]) measurableSet_Ici⟩
  obtain ⟨_, heq_master⟩ := stein_master_identity_measure
    ((TauCeti.Probability.ae_mem_Ioo_betaMeasure 1 K).mono fun _ hs ↦ hs.1.le)
    hgTil hgTil'_cont hint_master
  have hlhs_ae : (fun s ↦ gTil s - gTil 0) =ᵐ[ProbabilityTheory.betaMeasure 1 K]
      fun s ↦ g s - g 0 := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure 1 K] with s hs; simp [gTil, hs.2.le]
  have hint_Ioo : IntegrableOn
      (fun z : ℝ ↦ (ProbabilityTheory.betaMeasure 1 K).real (Ioi z) • gTil' z) (Ioo 0 1) :=
    ((hrpow_cont.smul hg'_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun z hz ↦ (h_Ioo z hz).symm) measurableSet_Ioo
  have hint_Ici : IntegrableOn
      (fun z : ℝ ↦ (ProbabilityTheory.betaMeasure 1 K).real (Ioi z) • gTil' z) (Ici 1) :=
    integrableOn_zero.congr_fun (fun z hz ↦ (h_Ici z hz).symm) measurableSet_Ici
  rw [← integral_congr_ae hlhs_ae, heq_master, ← Ioo_union_Ici_eq_Ioi zero_lt_one,
    setIntegral_union ((Set.Iio_disjoint_Ici le_rfl).mono_left Ioo_subset_Iio_self)
      measurableSet_Ici hint_Ioo hint_Ici,
    setIntegral_congr_fun measurableSet_Ici h_Ici, integral_zero, add_zero,
    setIntegral_congr_fun measurableSet_Ioo h_Ioo,
    TauCeti.Probability.integral_betaMeasure_eq zero_lt_one hK]
  have hrew : (fun z : ℝ ↦ betaPDFReal 1 K z • (((1 - z) / K) • g' z)) =
      (Ioo (0 : ℝ) 1).indicator (fun z ↦ (1 - z) ^ K • g' z) := by
    ext z; by_cases hz : z ∈ Ioo (0 : ℝ) 1
    · simp only [indicator_of_mem hz, betaPDFReal_one_eq hK hz, smul_smul]; congr 1
      have h1z : 0 < 1 - z := sub_pos.2 hz.2
      rw [show (1 - z) ^ K = (1 - z) * (1 - z) ^ (K - 1) by
        conv_lhs => rw [show K = 1 + (K - 1) by ring, Real.rpow_add h1z, Real.rpow_one]]
      field_simp [hK.ne']
    · simp only [indicator_of_notMem hz, betaPDFReal]
      split_ifs with h
      · exact (hz ⟨h.1, h.2⟩).elim
      · simp
  rw [hrew, integral_indicator measurableSet_Ioo]

/-- **Beta Stein Identity (random-variable form)**: if `S` has law `betaMeasure 1 K` (`K > 0`),
then `∫ ω, (g (S ω) - g 0) ∂P = ∫ ω, ((1 - S ω) / K) • g' (S ω) ∂P`. -/
theorem stein_beta_identity_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {K : ℝ} (hK : 0 < K)
    (hS : HasLaw S (ProbabilityTheory.betaMeasure 1 K) P)
    {g g' : ℝ → E} (hg : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Icc 0 1)) :
    ∫ ω, (g (S ω) - g 0) ∂P = ∫ ω, ((1 - S ω) / K) • g' (S ω) ∂P := by
  have hg_cont : ContinuousOn (fun s ↦ g s - g 0) (Icc 0 1) :=
    (HasDerivWithinAt.continuousOn fun x hx ↦ (hg x hx).hasDerivWithinAt).sub continuousOn_const
  have hac : ProbabilityTheory.betaMeasure 1 K ≪ volume.restrict (Icc 0 1) := by
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo]
    exact (withDensity_absolutelyContinuous _ _).trans
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
  have hmeas_rhs : AEStronglyMeasurable (fun z : ℝ ↦ ((1 - z) / K) • g' z)
      (ProbabilityTheory.betaMeasure 1 K) :=
    (((((continuousOn_const.sub continuousOn_id).div_const K).smul
      hg'_cont).aestronglyMeasurable measurableSet_Icc).mono_ac hac)
  change ∫ ω, ((fun s ↦ g s - g 0) ∘ S) ω ∂P =
    ∫ ω, ((fun z ↦ ((1 - z) / K) • g' z) ∘ S) ω ∂P
  rw [hS.integral_comp ((hg_cont.aestronglyMeasurable measurableSet_Icc).mono_ac hac),
    hS.integral_comp hmeas_rhs]
  exact stein_beta_identity_measure hK hg hg'_cont

end BetaStein

/-! ### Gradient-path Stein identities (Section 3.1 / Appendix C.3) -/

private lemma contDiff_gradient_of_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hf.fderiv_right (m := 1) (by decide))

section GradientPathStein

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma grad_line_hasDerivAt {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x d : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ gradient f (x + t • d))
      (fderiv ℝ (gradient f) (x + s • d) d) s := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d s := by
    simpa using ((hasDerivAt_id s).smul_const d).const_add x
  have hfderiv : HasFDerivAt (gradient f) (fderiv ℝ (gradient f) (x + s • d)) (x + s • d) :=
    ((contDiff_gradient_of_two hf).differentiable one_ne_zero (x + s • d)).hasFDerivAt
  simpa [Function.comp_def] using hfderiv.comp_hasDerivAt s hline

private lemma continuousOn_fderiv_grad_line {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x d : E)
    (S : Set ℝ) :
    ContinuousOn (fun s : ℝ ↦ fderiv ℝ (gradient f) (x + s • d) d) S :=
  ((((contDiff_gradient_of_two hf).continuous_fderiv (by decide)).comp
    (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const).continuousOn

/-- **Gradient-path Exponential Stein Identity (Section 3.1)**: for `f : E → ℝ` of class `C²`
with uniformly bounded Hessian operator norm and step size `η > 0`,
`∫ s, (gradient f (x + s • d) - gradient f x) ∂(expMeasure (1 / η)) =`
`η • ∫ s, fderiv ℝ (gradient f) (x + s • d) d ∂(expMeasure (1 / η))`. -/
theorem stein_exponential_gradient_path {f : E → ℝ} {M η : ℝ}
    (hf : ContDiff ℝ 2 f) (hM : ∀ z : E, ‖fderiv ℝ (gradient f) z‖ ≤ M)
    (hη : 0 < η) (x d : E) :
    ∫ s, (gradient f (x + s • d) - gradient f x) ∂(ProbabilityTheory.expMeasure (1 / η)) =
      η • ∫ s, fderiv ℝ (gradient f) (x + s • d) d ∂(ProbabilityTheory.expMeasure (1 / η)) := by
  have hbound : ∀ s : ℝ, 0 ≤ s → ‖fderiv ℝ (gradient f) (x + s • d) d‖ ≤ M * ‖d‖ := fun s _ ↦
    ((fderiv ℝ (gradient f) (x + s • d)).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg d))
  simpa [one_div, inv_inv] using stein_exponential_identity_measure (one_div_pos.2 hη)
    (g := fun t : ℝ ↦ gradient f (x + t • d))
    (g' := fun t : ℝ ↦ fderiv ℝ (gradient f) (x + t • d) d)
    (fun s _ ↦ grad_line_hasDerivAt hf x d s)
    (continuousOn_fderiv_grad_line hf x d (Ici 0)) hbound

/-- **Gradient-path Exponential Stein Identity under Pointwise `(L₀, L₁)` Smoothness (Appendix
C.3)**: assuming `HasPointwiseL0L1HessianBound N L₀ L₁ f`,
`HasNormCompatibility N κ`, `N d ≤ ρ`, `0 < η`, and the MGF condition `L₁ * ρ * η < 1`, both
gradient increment and Hessian-vector product are integrable under `expMeasure (1 / η)` and the
exponential Stein identity holds without any uniform bound on `‖∇²f‖`. -/
theorem stein_exponential_gradient_path_of_pointwise
    {N : Seminorm ℝ E} (hN_zero : ∀ y : E, N y = 0 → y = 0)
    {κ L₀ L₁ ρ η : ℝ} (hN : HasNormCompatibility N κ)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
    {x d : E} (hd : N d ≤ ρ) (hη : 0 < η) (hstep : L₁ * ρ * η < 1) :
    Integrable (fun s ↦ gradient f (x + s • d) - gradient f x)
        (ProbabilityTheory.expMeasure (1 / η)) ∧
      Integrable (fun s ↦ fderiv ℝ (gradient f) (x + s • d) d)
        (ProbabilityTheory.expMeasure (1 / η)) ∧
      ∫ s, (gradient f (x + s • d) - gradient f x) ∂(ProbabilityTheory.expMeasure (1 / η)) =
        η • ∫ s, fderiv ℝ (gradient f) (x + s • d) d ∂(ProbabilityTheory.expMeasure (1 / η)) := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.one_le
  have hrate : 0 < 1 / η - L₁ * ρ := by rw [sub_pos, lt_div_iff₀ hη]; exact hstep
  let C : ℝ := κ * ρ * (L₀ + L₁ * dualNorm N (gradient f x))
  have hcont := continuousOn_fderiv_grad_line hf.contDiff x d (Ici 0)
  have hint_exp : IntegrableOn (fun z : ℝ ↦ C * Real.exp (-((1 / η - L₁ * ρ) * z)))
      (Ioi 0) volume :=
    IntegrableOn.congr_fun
      ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one hrate).const_mul C)
      (fun z _ ↦ by simp) measurableSet_Ioi
  have hint : IntegrableOn
      (fun z : ℝ ↦ ‖fderiv ℝ (gradient f) (x + z • d) d‖ * Real.exp (-(1 / η * z)))
      (Ioi 0) volume := by
    refine hint_exp.mono'
      (((hcont.mono Ioi_subset_Ici_self).norm.aestronglyMeasurable measurableSet_Ioi).mul
        (Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have h1 := hN.norm_le_mul_dualNorm (fderiv ℝ (gradient f) (x + z • d) d)
    have h2 := dualNorm_apply_le_geomOpNorm hN_zero hN (fderiv ℝ (gradient f) (x + z • d)) d
    have h3 := hf.ray_geomOpNorm_le hN_zero hN (x := x) hd hz.le
    have hpt : ‖fderiv ℝ (gradient f) (x + z • d) d‖ ≤ C * Real.exp (L₁ * ρ * z) := by
      have h3' : geomOpNorm N (fderiv ℝ (gradient f) (x + z • d)) * N d ≤
          ((L₀ + L₁ * dualNorm N (gradient f x)) * Real.exp (L₁ * ρ * z)) * ρ :=
        mul_le_mul h3 hd (apply_nonneg N d)
          (mul_nonneg (add_nonneg hf.L0_nonneg
            (mul_nonneg hf.L1_nonneg (dualNorm_nonneg (hN.bddAbove _)))) (Real.exp_pos _).le)
      calc
        ‖fderiv ℝ (gradient f) (x + z • d) d‖ ≤
            κ * (geomOpNorm N (fderiv ℝ (gradient f) (x + z • d)) * N d) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hκ0)
        _ ≤ C * Real.exp (L₁ * ρ * z) := by
          dsimp [C]; nlinarith [mul_le_mul_of_nonneg_left h3' hκ0]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
    calc
      ‖fderiv ℝ (gradient f) (x + z • d) d‖ * Real.exp (-(1 / η * z)) ≤
          (C * Real.exp (L₁ * ρ * z)) * Real.exp (-(1 / η * z)) :=
        mul_le_mul_of_nonneg_right hpt (Real.exp_pos _).le
      _ = C * Real.exp (-((1 / η - L₁ * ρ) * z)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  simpa [one_div, inv_inv] using stein_exponential_identity_measure_of_integrable
    (one_div_pos.2 hη) (g := fun t : ℝ ↦ gradient f (x + t • d))
    (g' := fun t : ℝ ↦ fderiv ℝ (gradient f) (x + t • d) d)
    (fun s _ ↦ grad_line_hasDerivAt hf.contDiff x d s) hcont hint

/-- **Gradient-path Beta Stein Identity (Section 3.1 / 3.4)**: for `f : E → ℝ` of class `C²`
and `K > 0`, `∫ s, (gradient f (x + s • d) - gradient f x) ∂(betaMeasure 1 K) =`
`∫ s, ((1 - s) / K) • fderiv ℝ (gradient f) (x + s • d) d ∂(betaMeasure 1 K)`. -/
theorem stein_beta_gradient_path {f : E → ℝ} {K : ℝ}
    (hf : ContDiff ℝ 2 f) (hK : 0 < K) (x d : E) :
    ∫ s, (gradient f (x + s • d) - gradient f x) ∂(ProbabilityTheory.betaMeasure 1 K) =
      ∫ s, ((1 - s) / K) • fderiv ℝ (gradient f) (x + s • d) d
        ∂(ProbabilityTheory.betaMeasure 1 K) := by
  simpa using stein_beta_identity_measure hK
    (g := fun t : ℝ ↦ gradient f (x + t • d))
    (g' := fun t : ℝ ↦ fderiv ℝ (gradient f) (x + t • d) d)
    (fun s _ ↦ grad_line_hasDerivAt hf x d s) (continuousOn_fderiv_grad_line hf x d (Icc 0 1))

end GradientPathStein


/-! ### Conditional Stein unbiasedness for RanSOM-E and RanSOM-B -/

section ConditionalStein

/-- Conditional expectation of `Φ (Y ω) (s ω)` given `m𝒢` vanishes a.e. when `Y` is
`m𝒢`-measurable, `s` has law `μ` independent of `m𝒢`, and `∫ u, Φ y u ∂μ = 0` for all `y`. -/
theorem condExp_indep_comp_eq_zero_of_integral_eq_zero
    {Ω β E : Type*} {m𝒢 mΩ : MeasurableSpace Ω} [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm𝒢 : m𝒢 ≤ mΩ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s : Ω → ℝ} {Y : Ω → β} {Φ : β → ℝ → E}
    (hs_law : HasLaw s μ P)
    (hs_indep : Indep (MeasurableSpace.comap s inferInstance) m𝒢 P)
    (hY : Measurable[m𝒢] Y)
    (hΦ_meas : StronglyMeasurable (Function.uncurry Φ))
    (hΦ_int : Integrable (fun ω ↦ Φ (Y ω) (s ω)) P)
    (hzero : ∀ y, ∫ u, Φ y u ∂μ = 0) :
    P[fun ω ↦ Φ (Y ω) (s ω) | m𝒢] =ᵐ[P] 0 := by
  symm
  refine MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq hm𝒢 hΦ_int
    (fun A _ _ ↦ integrableOn_zero) ?_ aestronglyMeasurable_zero
  intro A hA _
  have hA_mΩ : MeasurableSet[mΩ] A := hm𝒢 A hA
  let Z : Ω → β × ℝ := fun ω ↦ (Y ω, A.indicator (fun _ ↦ (1 : ℝ)) ω)
  have hZ_m𝒢 : Measurable[m𝒢] Z := hY.prodMk (measurable_const.indicator hA)
  have hZ_mΩ : Measurable Z := hZ_m𝒢.mono hm𝒢 le_rfl
  have hmap_prod : Measure.map (fun ω ↦ (Z ω, s ω)) P = (Measure.map Z P).prod μ := by
    rw [← hs_law.map_eq]
    exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      hZ_mΩ.aemeasurable hs_law.aemeasurable).1
      (ProbabilityTheory.indep_of_indep_of_le_right hs_indep hZ_m𝒢.comap_le).symm
  let Ψ : (β × ℝ) × ℝ → E := fun p ↦ p.1.2 • Φ p.1.1 p.2
  have hΨ_meas : StronglyMeasurable Ψ :=
    (measurable_snd.comp measurable_fst).stronglyMeasurable.smul
      (hΦ_meas.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hΨ_comp : (fun ω ↦ Ψ (Z ω, s ω)) = A.indicator (fun ω ↦ Φ (Y ω) (s ω)) := by
    ext ω; by_cases hω : ω ∈ A <;> simp [Ψ, Z, hω]
  have hΨ_int_prod : Integrable Ψ ((Measure.map Z P).prod μ) := by
    rw [← hmap_prod]
    exact (MeasureTheory.integrable_map_measure hΨ_meas.aestronglyMeasurable
      (hZ_mΩ.aemeasurable.prodMk hs_law.aemeasurable)).2
      ((hΦ_int.indicator hA_mΩ).congr (ae_of_all _ fun ω ↦ (congr_fun hΨ_comp ω).symm))
  have hZ_prob : IsProbabilityMeasure (Measure.map Z P) :=
    ⟨by rw [Measure.map_apply hZ_mΩ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  simp only [Pi.zero_apply, MeasureTheory.setIntegral_const, smul_zero]
  rw [← MeasureTheory.integral_indicator hA_mΩ, ← hΨ_comp,
    ← MeasureTheory.integral_map (hZ_mΩ.aemeasurable.prodMk hs_law.aemeasurable)
      hΨ_meas.aestronglyMeasurable,
    hmap_prod, MeasureTheory.integral_prod Ψ hΨ_int_prod]
  simp only [Ψ, MeasureTheory.integral_smul, hzero, smul_zero, MeasureTheory.integral_zero]

private def ransomeSteinResidual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (η : ℝ) (f : E → ℝ) (p : E × E) (u : ℝ) : E :=
  η • fderiv ℝ (gradient f) (p.1 + u • p.2) p.2 - (gradient f (p.1 + u • p.2) - gradient f p.1)

private lemma ransome_stein_uncurry_stronglyMeasurable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (η : ℝ) {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    StronglyMeasurable (Function.uncurry (ransomeSteinResidual η f)) := by
  have hc1 := contDiff_gradient_of_two hf
  have hpt : Continuous (fun q : (E × E) × ℝ ↦ q.1.1 + q.2 • q.1.2) :=
    (continuous_fst.comp continuous_fst).add
      (continuous_snd.smul (continuous_snd.comp continuous_fst))
  exact ((continuous_const.smul
      (((hc1.continuous_fderiv (by decide)).comp hpt).clm_apply
        (continuous_snd.comp continuous_fst))).sub
    ((hc1.continuous.comp hpt).sub
      (hc1.continuous.comp (continuous_fst.comp continuous_fst)))).stronglyMeasurable

private lemma continuous_seminorm_of_compat {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : Seminorm ℝ E} {κ : ℝ} (hN : HasNormCompatibility N κ) :
    Continuous N := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.1
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (κ + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
  have hdiff : |N y - N x| ≤ N (y - x) := by
    rw [abs_sub_le_iff]
    exact ⟨by have h := map_add_le_add N (y - x) x; rw [sub_add_cancel] at h; linarith,
      by have h := map_add_le_add N (x - y) y
         rw [sub_add_cancel, ← neg_sub y x, map_neg_eq_map] at h; linarith⟩
  have hk1 : κ * dist y x < (κ + 1) * (ε / (κ + 1)) := by
    have hle : κ * dist y x ≤ κ * (ε / (κ + 1)) := mul_le_mul_of_nonneg_left hy.le hκ0
    nlinarith [div_pos hε (by linarith : 0 < κ + 1)]
  calc
    dist (N y) (N x) = |N y - N x| := Real.dist_eq _ _
    _ ≤ N (y - x) := hdiff
    _ ≤ κ * dist y x := by rw [dist_eq_norm]; exact hN.apply_le_mul (y - x)
    _ < (κ + 1) * (ε / (κ + 1)) := hk1
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma ransome_stein_exp_integral_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {η M : ℝ} (hη : 0 < η) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hM : ∀ z : E, ‖fderiv ℝ (gradient f) z‖ ≤ M) (p : E × E) :
    ∫ u, ransomeSteinResidual η f p u ∂(ProbabilityTheory.expMeasure (1 / η)) = 0 := by
  rcases p with ⟨x, d⟩
  have hr : 0 < 1 / η := one_div_pos.2 hη
  have hμ_prob := ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have hc1 := contDiff_gradient_of_two hf
  have hline : Continuous (fun u : ℝ ↦ x + u • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hbd : ∀ u : ℝ, ‖fderiv ℝ (gradient f) (x + u • d) d‖ ≤ M * ‖d‖ := fun u ↦
    ((fderiv ℝ (gradient f) (x + u • d)).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg d))
  have hi1 : Integrable (fun u : ℝ ↦ η • fderiv ℝ (gradient f) (x + u • d) d)
      (ProbabilityTheory.expMeasure (1 / η)) := by
    refine Integrable.of_bound
      ((continuous_const.smul (((hc1.continuous_fderiv (by decide)).comp hline).clm_apply
        continuous_const)).aestronglyMeasurable) (η * (M * ‖d‖)) (ae_of_all _ fun u ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg hη.le]; exact mul_le_mul_of_nonneg_left (hbd u) hη.le
  have hi2 : Integrable (fun u : ℝ ↦ gradient f (x + u • d) - gradient f x)
      (ProbabilityTheory.expMeasure (1 / η)) := by
    have hdom : Integrable (fun u : ℝ ↦ (M * ‖d‖) * u)
        (ProbabilityTheory.expMeasure (1 / η)) := by
      simpa only [pow_one] using
        (TauCeti.Probability.integrable_pow_expMeasure hr 1).const_mul (M * ‖d‖)
    refine hdom.mono'
      (((hc1.continuous.comp hline).sub continuous_const).aestronglyMeasurable) ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (1 / η)] with u hu
    simpa [sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s _ ↦ (grad_line_hasDerivAt hf x d s).hasDerivWithinAt)
      (fun s _ ↦ hbd s) u ⟨hu.le, le_rfl⟩
  dsimp [ransomeSteinResidual]
  rw [integral_sub hi1 hi2, integral_smul, stein_exponential_gradient_path hf hM hη x d, sub_self]

/-- Conditional Stein identity for **RanSOM-E** (Algorithm 1): given `ℱ_t`, the Stein residual
`η • ∇²f(x_{t+1}) d_t - (∇f(x_{t+1}) - ∇f(x_t))` has zero conditional expectation a.e. -/
theorem ransome_stein_condExp_eq_zero
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} {ρ η β M : ℝ}
    (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β)
    (hη : 0 < η) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hM : ∀ z : E, ‖fderiv ℝ (gradient f) z‖ ≤ M) (t : ℕ)
    (hint : Integrable (fun ω ↦
      η • fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω) -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))) P) :
    P[fun ω ↦ η • fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω) -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω)) | ℱ t] =ᵐ[P] 0 := by
  have hμ_prob := ProbabilityTheory.isProbabilityMeasure_expMeasure (one_div_pos.2 hη)
  have hcongr : ∀ ω,
      η • fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω) -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω)) =
      ransomeSteinResidual η f (traj.x t ω, traj.d t ω) (traj.s t ω) := fun ω ↦ by
    dsimp only [ransomeSteinResidual]; rw [traj.x_step t ω]
  have hce :
      P[fun ω ↦ ransomeSteinResidual η f (traj.x t ω, traj.d t ω) (traj.s t ω) | ℱ t] =ᵐ[P] 0 :=
    condExp_indep_comp_eq_zero_of_integral_eq_zero (ℱ.le t) (traj.step_law t)
      (traj.step_indep t) ((traj.x_adapted t).measurable.prodMk (traj.d_adapted t).measurable)
      (ransome_stein_uncurry_stronglyMeasurable η hf) (hint.congr (ae_of_all _ hcongr))
      (ransome_stein_exp_integral_eq_zero hη hf hM)
  exact (MeasureTheory.condExp_congr_ae (ae_of_all _ hcongr)).trans hce

/-- Conditional Stein identity for **RanSOM-E** under pointwise `(L₀, L₁)` geometric smoothness
and arbitrary step-size schedule `η : ℕ → ℝ` (Appendix C.3 / C.5): assuming
`HasPointwiseL0L1HessianBound N L₀ L₁ f`, `HasNormCompatibility N κ`, `0 < η t`, and
`L₁ * ρ * η t < 1`, the conditional expectation given `ℱ_t` of the Stein residual vanishes a.e.
whenever the residual is `P`-integrable. -/
theorem ransome_stein_condExp_eq_zero_of_pointwise_schedule
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ ρ β : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (traj : RanSomeTrajectory P ℱ N ρ η β) (t : ℕ)
    (hη : 0 < η t) (hstep : L₁ * ρ * η t < 1)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
    (hint : Integrable (fun ω ↦
      η t • fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω) -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))) P) :
    P[fun ω ↦ η t • fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω) -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω)) | ℱ t] =ᵐ[P] 0 := by
  have hμ_prob := ProbabilityTheory.isProbabilityMeasure_expMeasure (one_div_pos.2 hη)
  let Φ : E × E → ℝ → E := fun p u ↦
    if N p.2 ≤ ρ then ransomeSteinResidual (η t) f p u else 0
  have hN_meas : MeasurableSet {q : (E × E) × ℝ | N q.1.2 ≤ ρ} :=
    measurableSet_le ((continuous_seminorm_of_compat hN).measurable.comp
      (measurable_snd.comp measurable_fst)) measurable_const
  have hΦ_meas : StronglyMeasurable (Function.uncurry Φ) := by
    have hrew : Function.uncurry Φ =
        ({q : (E × E) × ℝ | N q.1.2 ≤ ρ}).indicator
          (Function.uncurry (ransomeSteinResidual (η t) f)) := by
      ext ⟨p, u⟩
      by_cases hp : N p.2 ≤ ρ <;> simp [Φ, Function.uncurry, Set.indicator, hp]
    rw [hrew]
    exact (ransome_stein_uncurry_stronglyMeasurable (η t) hf.contDiff).indicator hN_meas
  have hzero : ∀ p : E × E,
      ∫ u, Φ p u ∂(ProbabilityTheory.expMeasure (1 / η t)) = 0 := by
    rintro ⟨x, d⟩
    by_cases hd : N d ≤ ρ
    · have hrew : (fun u ↦ Φ (x, d) u) = fun u ↦
          η t • fderiv ℝ (gradient f) (x + u • d) d - (gradient f (x + u • d) - gradient f x) :=
        funext fun u ↦ by simp [Φ, hd, ransomeSteinResidual]
      obtain ⟨hi_g, hi_h, heq⟩ :=
        stein_exponential_gradient_path_of_pointwise (x := x) hN_zero hN hf hd hη hstep
      have hi_smul : Integrable (fun s ↦ η t • fderiv ℝ (gradient f) (x + s • d) d)
          (ProbabilityTheory.expMeasure (1 / η t)) := hi_h.smul (η t)
      rw [hrew, integral_sub hi_smul hi_g, integral_smul, heq, sub_self]
    · simp [Φ, hd]
  have hcongr : ∀ ω,
      η t • fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω) -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω)) =
      Φ (traj.x t ω, traj.d t ω) (traj.s t ω) := fun ω ↦ by
    have hd : N (traj.d t ω) ≤ ρ := (traj.lmo_spec t ω).1
    simp only [Φ, hd, ↓reduceIte, ransomeSteinResidual]; rw [traj.x_step t ω]
  have hce :
      P[fun ω ↦ Φ (traj.x t ω, traj.d t ω) (traj.s t ω) | ℱ t] =ᵐ[P] 0 :=
    condExp_indep_comp_eq_zero_of_integral_eq_zero (ℱ.le t) (traj.step_law t)
      (traj.step_indep t) ((traj.x_adapted t).measurable.prodMk (traj.d_adapted t).measurable)
      hΦ_meas (hint.congr (ae_of_all _ hcongr)) hzero
  exact (MeasureTheory.condExp_congr_ae (ae_of_all _ hcongr)).trans hce

/-- Conditional Stein identity for **RanSOM-E** under pointwise `(L₀, L₁)` geometric smoothness
and constant step size `η > 0` satisfying `L₁ * ρ * η < 1`. -/
theorem ransome_stein_condExp_eq_zero_of_pointwise
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ ρ η β : ℝ} (hN : HasNormCompatibility N κ)
    (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β)
    (hη : 0 < η) (hstep : L₁ * ρ * η < 1)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) (t : ℕ)
    (hint : Integrable (fun ω ↦
      η • fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω) -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))) P) :
    P[fun ω ↦ η • fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω) -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω)) | ℱ t] =ᵐ[P] 0 :=
  ransome_stein_condExp_eq_zero_of_pointwise_schedule hN_zero hN traj t hη hstep hf hint

private def ransombSteinResidual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (η : ℝ) (f : E → ℝ) (p : E × E) (u : ℝ) : E :=
  ((1 - u) / (1 / η - 1)) • fderiv ℝ (gradient f) (p.1 + u • (p.2 - p.1)) (p.2 - p.1) -
    (gradient f (p.1 + u • (p.2 - p.1)) - gradient f p.1)

private lemma ransomb_stein_uncurry_stronglyMeasurable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (η : ℝ) {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    StronglyMeasurable (Function.uncurry (ransombSteinResidual η f)) := by
  have hc1 := contDiff_gradient_of_two hf
  have hdir : Continuous (fun q : (E × E) × ℝ ↦ q.1.2 - q.1.1) :=
    (continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst)
  have hpt : Continuous (fun q : (E × E) × ℝ ↦ q.1.1 + q.2 • (q.1.2 - q.1.1)) :=
    (continuous_fst.comp continuous_fst).add (continuous_snd.smul hdir)
  exact ((((continuous_const.sub continuous_snd).div_const (1 / η - 1)).smul
      (((hc1.continuous_fderiv (by decide)).comp hpt).clm_apply hdir)).sub
    ((hc1.continuous.comp hpt).sub
      (hc1.continuous.comp (continuous_fst.comp continuous_fst)))).stronglyMeasurable

private lemma ransomb_stein_beta_integral_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {f : E → ℝ} (hf : ContDiff ℝ 2 f) (p : E × E) :
    ∫ u, ransombSteinResidual η f p u ∂(ProbabilityTheory.betaMeasure 1 (1 / η - 1)) = 0 := by
  rcases p with ⟨x, v⟩
  set d : E := v - x
  have hK : 0 < 1 / η - 1 := sub_pos.2 (one_lt_one_div hη0 hη1)
  have hμ_prob := ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one hK
  have hc1 := contDiff_gradient_of_two hf
  have hline : Continuous (fun u : ℝ ↦ x + u • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont1 : Continuous (fun u : ℝ ↦
      ((1 - u) / (1 / η - 1)) • fderiv ℝ (gradient f) (x + u • d) d) :=
    ((continuous_const.sub continuous_id).div_const (1 / η - 1)).smul
      (((hc1.continuous_fderiv (by decide)).comp hline).clm_apply continuous_const)
  have hcont2 : Continuous (fun u : ℝ ↦ gradient f (x + u • d) - gradient f x) :=
    (hc1.continuous.comp hline).sub continuous_const
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont1.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont2.continuousOn
  have hi1 : Integrable (fun u : ℝ ↦
      ((1 - u) / (1 / η - 1)) • fderiv ℝ (gradient f) (x + u • d) d)
      (ProbabilityTheory.betaMeasure 1 (1 / η - 1)) := by
    refine Integrable.of_bound hcont1.aestronglyMeasurable M₁ ?_
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure 1 (1 / η - 1)] with u hu
    exact hM₁ u hu
  have hi2 : Integrable (fun u : ℝ ↦ gradient f (x + u • d) - gradient f x)
      (ProbabilityTheory.betaMeasure 1 (1 / η - 1)) := by
    refine Integrable.of_bound hcont2.aestronglyMeasurable M₂ ?_
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure 1 (1 / η - 1)] with u hu
    exact hM₂ u hu
  dsimp [ransombSteinResidual]
  rw [integral_sub hi1 hi2, stein_beta_gradient_path hf hK x d, sub_self]

/-- Conditional Stein identity for **RanSOM-B** (Algorithm 2): given `ℱ_t`, the Stein residual
`((1 - s_t) / K) • ∇²f(x_{t+1}) (v_t - x_t) - (∇f(x_{t+1}) - ∇f(x_t))` with `K = 1 / η - 1`
has zero conditional expectation a.e. -/
theorem ransomb_stein_condExp_eq_zero
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} {η β : ℝ}
    (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β)
    (hη0 : 0 < η) (hη1 : η < 1) {f : E → ℝ} (hf : ContDiff ℝ 2 f) (t : ℕ)
    (hint : Integrable (fun ω ↦
      ((1 - traj.s t ω) / (1 / η - 1)) •
          fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω) -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))) P) :
    P[fun ω ↦ ((1 - traj.s t ω) / (1 / η - 1)) •
        fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω) -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω)) | ℱ t] =ᵐ[P] 0 := by
  have hK : 0 < 1 / η - 1 := sub_pos.2 (one_lt_one_div hη0 hη1)
  have hμ_prob := ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one hK
  have hcongr : ∀ ω,
      ((1 - traj.s t ω) / (1 / η - 1)) •
          fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω) -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω)) =
      ransombSteinResidual η f (traj.x t ω, traj.v t ω) (traj.s t ω) := fun ω ↦ by
    dsimp only [ransombSteinResidual]; rw [traj.x_step t ω]
  have hce :
      P[fun ω ↦ ransombSteinResidual η f (traj.x t ω, traj.v t ω) (traj.s t ω) | ℱ t] =ᵐ[P] 0 :=
    condExp_indep_comp_eq_zero_of_integral_eq_zero (ℱ.le t) (traj.step_law t)
      (traj.step_indep t) ((traj.x_adapted t).measurable.prodMk (traj.v_adapted t).measurable)
      (ransomb_stein_uncurry_stronglyMeasurable η hf) (hint.congr (ae_of_all _ hcongr))
      (ransomb_stein_beta_integral_eq_zero hη0 hη1 hf)
  exact (MeasureTheory.condExp_congr_ae (ae_of_all _ hcongr)).trans hce

end ConditionalStein

end Papers.arxiv_2602_06824
