module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Enrique Aguilar, David Kohns,
   Eric Yanchenko, Shonosuke Sugasawa, Kaoru Irie, Aki Vehtari, and Paul-Christian Bürkner,
   "Proximal R2 Priors for Structured Variance Allocation", arXiv:2610.38879 (v1),
   https://arxiv.org/abs/2610.38879. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38879.NormalBetaPrimeMarginals
public import TauCeti.Probability.Distributions.Gaussian.Transforms

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Origin Asymptotics, Logistic-Normal Negative Moments, and Boundary Failure

Formalizes the remaining results of Section 4.1 and Appendix C.1 of
*Proximal R2 Priors for Structured Variance Allocation* (`arXiv:2610.38879v1`):

- `tendsto_rpow_mul_betaAllocationDensity_origin_of_integrable` (`prop:origin-ln`):
  global-scale-dominated origin asymptotic under `E[\phi^{-a}] < \infty`;
- `tendsto_rpow_mul_betaAllocationDensity_origin_caseI`,
  `tendsto_rpow_mul_betaAllocationDensity_origin_caseII`, and
  `tendsto_betaAllocationDensity_div_rpow_mul_log_origin_caseIII` (`prop:origin`, Cases I--III):
  the three competing origin regimes for regularly varying boundary densities;
- `integrable_eval_rpow_neg_map_softmax` and
  `integrable_eval_rpow_neg_smoothedLogisticNormalPrior` (`lem:neg-moments`):
  finiteness of all negative coordinate moments under unconstrained and smoothed logistic-normal
  allocation priors;
- `marginal_smoothedLogisticNormalPrior_asymptotics` (`cor:marginal-ln`) and the
  no-polynomial-boundary theorems (`not_tendsto_density_rpow_of_forall_integrable_rpow_neg`,
  `not_tendsto_density_rpow_smoothedLogisticNormalPrior`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2610_38879

private lemma smoothedLogisticNormalPrior_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (E : Set (EuclideanSpace ℝ ι)) (lam : ℝ) :
    smoothedLogisticNormalPrior μ S E lam = (smoothedGaussianPrior μ S E lam).map softmax :=
  (rfl)

private lemma smoothedGaussianPrior_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (E : Set (EuclideanSpace ℝ ι)) (lam : ℝ) :
    smoothedGaussianPrior μ S E lam = proxConstrainedMeasure (multivariateGaussian μ S) E lam :=
  (rfl)

private lemma proxConstrainedMeasure_eq {H : Type*} [PseudoMetricSpace H] [MeasurableSpace H]
    (μ : Measure H) (E : Set H) (lam : ℝ) :
    proxConstrainedMeasure μ E lam =
      ((ENNReal.ofReal (proxNormConst μ E lam))⁻¹ •
        μ.withDensity (fun η ↦ ENNReal.ofReal (proxWeight E lam η))) :=
  (rfl)

private lemma tendsto_even_nhdsNE_zero {g : ℝ → ℝ} (heven : ∀ s, g (-s) = g s) {L : ℝ}
    (hpos : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) :
    Tendsto g (nhdsWithin 0 ({0}ᶜ)) (nhds L) := by
  have hcomp : (fun s : ℝ ↦ g |s|) = g := by
    ext s
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs, heven s]
  rw [← hcomp]
  exact hpos.comp tendsto_abs_nhdsNE_zero

private lemma exists_Ioc_of_eventually_nhdsGT {P : ℝ → Prop}
    (hev : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), P x) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ x ∈ Set.Ioc (0 : ℝ) δ, P x := by
  obtain ⟨δ', hδ', hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  let δ : ℝ := min (δ' / 2) (1 / 2)
  refine ⟨δ, lt_min (half_pos hδ') one_half_pos, min_le_right _ _, fun x hx ↦ ?_⟩
  exact hsub ⟨hx.1, hx.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ'))⟩

section NegativeMomentOrigin

/-- Origin asymptotic under finite negative `-a`-th moment (`prop:origin-ln`):
for any allocation measure `μPhi` supported a.e. on `(0, 1]` (including any probability law)
with `0 < a < 1/2`, `0 < b`, and `E[\phi^{-a}] < \infty`,
`|s|^{1 - 2a} p_{\beta_i}(s) → A_{a,b} E[\phi^{-a}]` as `s → 0`. -/
theorem tendsto_rpow_mul_betaAllocationDensity_origin_of_integrable {μPhi : Measure ℝ}
    (hsupp : ∀ᵐ φ ∂μPhi, φ ∈ Set.Ioc (0 : ℝ) 1)
    {a b : ℝ} (ha : 0 < a) (ha_half : a < 1 / 2) (hb : 0 < b)
    (hint : Integrable (fun φ : ℝ ↦ φ ^ (-a)) μPhi) :
    Tendsto (fun s ↦ |s| ^ (1 - 2 * a) * betaAllocationDensity μPhi a b s)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (originConst a b * ∫ φ, φ ^ (-a) ∂μPhi)) := by
  let l := nhdsWithin (0 : ℝ) ({0}ᶜ)
  have hl_ne : ∀ᶠ s in l, s ≠ 0 := eventually_nhdsWithin_of_forall fun _ hs ↦ hs
  have hm : Measurable (normalBetaPrimeDensity a b) := measurable_normalBetaPrimeDensity ha hb
  let H : ℝ → ℝ → ℝ := fun s φ ↦
    φ ^ (-a) * ((|s / Real.sqrt φ|) ^ (1 - 2 * a) *
      normalBetaPrimeDensity a b (s / Real.sqrt φ))
  have hlim_int : Tendsto (fun s : ℝ ↦ ∫ φ, H s φ ∂μPhi) l
      (nhds (∫ φ, originConst a b * φ ^ (-a) ∂μPhi)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun φ : ℝ ↦ originConst a b * φ ^ (-a)) ?_ ?_ (hint.const_mul _) ?_
    · refine Eventually.of_forall fun s ↦ ?_
      exact (by fun_prop : Measurable fun φ : ℝ ↦ H s φ).aestronglyMeasurable
    · refine Eventually.of_forall fun s ↦ ?_
      filter_upwards [hsupp] with φ hφ
      have hbd := rpow_mul_normalBetaPrimeDensity_le_originConst ha ha_half hb (s / Real.sqrt φ)
      have hφa : 0 ≤ φ ^ (-a) := Real.rpow_nonneg hφ.1.le _
      have hnn : 0 ≤ H s φ := mul_nonneg hφa hbd.1
      rw [Real.norm_of_nonneg hnn, mul_comm (originConst a b) (φ ^ (-a))]
      exact mul_le_mul_of_nonneg_left hbd.2 hφa
    · filter_upwards [hsupp] with φ hφ
      have hsq : 0 < Real.sqrt φ := Real.sqrt_pos.mpr hφ.1
      have hdiv_tendsto : Tendsto (fun s : ℝ ↦ s / Real.sqrt φ) l l := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall fun s (hs : s ≠ 0) ↦ div_ne_zero hs hsq.ne'⟩
        have hid : Tendsto (fun s : ℝ ↦ s) l (nhds 0) :=
          (tendsto_id : Tendsto id (nhds (0 : ℝ)) (nhds 0)).mono_left nhdsWithin_le_nhds
        simpa using hid.div_const (Real.sqrt φ)
      have hR := (tendsto_rpow_mul_normalBetaPrimeDensity_origin ha ha_half hb).comp hdiv_tendsto
      have hmul := (tendsto_const_nhds (x := φ ^ (-a))).mul hR
      simpa only [H, Function.comp_apply, mul_comm (φ ^ (-a)) (originConst a b)] using hmul
  rw [integral_const_mul] at hlim_int
  refine hlim_int.congr' ?_
  filter_upwards [hl_ne] with s hs
  rw [betaAllocationDensity_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hsupp] with φ hφ
  have hsq : 0 < Real.sqrt φ := Real.sqrt_pos.mpr hφ.1
  dsimp only [H]
  rw [abs_div, abs_of_pos hsq, Real.div_rpow (abs_nonneg s) hsq.le]
  have hpow : Real.sqrt φ ^ (1 - 2 * a) = φ ^ (1 / 2 - a) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hφ.1.le]
    congr 1
    ring
  rw [hpow]
  have hphi : φ ^ (-a) * (|s| ^ (1 - 2 * a) / φ ^ (1 / 2 - a)) =
      |s| ^ (1 - 2 * a) * φ ^ (-(1 / 2 : ℝ)) := by
    rw [mul_div_assoc', mul_comm (φ ^ (-a)), div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hφ.1.le,
      ← Real.rpow_add hφ.1]
    congr 2
    ring
  rw [← mul_assoc, hphi, mul_assoc]

end NegativeMomentOrigin

section RegularBoundaryOrigin

private lemma withDensity_Ioc_eq_ofReal_indicator (f : ℝ → ℝ) :
    volume.withDensity (fun φ ↦ ENNReal.ofReal (if φ ∈ Set.Ioc (0 : ℝ) 1 then f φ else 0)) =
      volume.withDensity (fun φ ↦ ENNReal.ofReal ((Set.Ioc (0 : ℝ) 1).indicator f φ)) := by
  congr 1
  ext φ
  simp [Set.indicator]

private lemma indicator_Ioc_meas_and_nonneg {f : ℝ → ℝ}
    (hf_meas : AEMeasurable f (volume.restrict (Set.Ioc 0 1)))
    (hf_nn : ∀ φ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ f φ) :
    AEMeasurable ((Set.Ioc (0 : ℝ) 1).indicator f) volume ∧
      0 ≤ᵐ[volume] (Set.Ioc (0 : ℝ) 1).indicator f := by
  refine ⟨(aemeasurable_indicator_iff measurableSet_Ioc).mpr hf_meas, ae_of_all _ fun φ ↦ ?_⟩
  by_cases hφ : φ ∈ Set.Ioc (0 : ℝ) 1
  · simp [hφ, hf_nn φ hφ]
  · simp [hφ]

private lemma ae_mem_Ioc_of_withDensity_Ioc {μPhi : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μPhi = volume.withDensity
      (fun φ ↦ ENNReal.ofReal (if φ ∈ Set.Ioc (0 : ℝ) 1 then f φ else 0))) :
    ∀ᵐ φ ∂μPhi, φ ∈ Set.Ioc (0 : ℝ) 1 := by
  have hcompl : {a : ℝ | a ∉ Set.Ioc (0 : ℝ) 1} = (Set.Ioc (0 : ℝ) 1)ᶜ := rfl
  rw [hμ, ae_iff, hcompl, withDensity_apply _ measurableSet_Ioc.compl]
  exact setLIntegral_eq_zero measurableSet_Ioc.compl fun φ hφ ↦ by
    have hnot : φ ∉ Set.Ioc (0 : ℝ) 1 := hφ
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ENNReal.ofReal_zero]
    rfl

private lemma integrableOn_density_Ioc {μPhi : Measure ℝ} [IsProbabilityMeasure μPhi]
    {f : ℝ → ℝ}
    (hμ : μPhi = volume.withDensity
      (fun φ ↦ ENNReal.ofReal (if φ ∈ Set.Ioc (0 : ℝ) 1 then f φ else 0)))
    (hf_meas : AEMeasurable f (volume.restrict (Set.Ioc 0 1)))
    (hf_nn : ∀ φ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ f φ) :
    IntegrableOn f (Set.Ioc (0 : ℝ) 1) := by
  rw [withDensity_Ioc_eq_ofReal_indicator] at hμ
  obtain ⟨hg_meas, hg_nn⟩ := indicator_Ioc_meas_and_nonneg hf_meas hf_nn
  have hint : Integrable ((Set.Ioc (0 : ℝ) 1).indicator f) volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hμ hg_meas hg_nn
  exact (integrable_indicator_iff measurableSet_Ioc).mp hint

private lemma image_sq_Ioc : (fun u : ℝ ↦ u ^ 2) '' Set.Ioc 0 1 = Set.Ioc 0 1 := by
  ext φ
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨sq_pos_of_pos hu.1, pow_le_one₀ hu.1.le hu.2⟩
  · intro hφ
    exact ⟨Real.sqrt φ, ⟨Real.sqrt_pos.mpr hφ.1, Real.sqrt_le_one.mpr hφ.2⟩,
      Real.sq_sqrt hφ.1.le⟩

private lemma injOn_sq_Ioc : InjOn (fun u : ℝ ↦ u ^ 2) (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  exact (sq_eq_sq₀ hx.1.le hy.1.le).mp hxy

private lemma hasDerivWithinAt_sq_Ioc :
    ∀ u ∈ Set.Ioc (0 : ℝ) 1, HasDerivWithinAt (fun u : ℝ ↦ u ^ 2) (2 * u) (Set.Ioc 0 1) u := by
  intro u _
  simpa using (hasDerivAt_pow 2 u).hasDerivWithinAt

private lemma integrableOn_sq_density_Ioc {μPhi : Measure ℝ} [IsProbabilityMeasure μPhi]
    {f : ℝ → ℝ}
    (hμ : μPhi = volume.withDensity
      (fun φ ↦ ENNReal.ofReal (if φ ∈ Set.Ioc (0 : ℝ) 1 then f φ else 0)))
    (hf_meas : AEMeasurable f (volume.restrict (Set.Ioc 0 1)))
    (hf_nn : ∀ φ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ f φ) :
    IntegrableOn (fun u : ℝ ↦ 2 * u * f (u ^ 2)) (Set.Ioc 0 1) := by
  have hint := integrableOn_density_Ioc hμ hf_meas hf_nn
  rw [← image_sq_Ioc, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc
    hasDerivWithinAt_sq_Ioc injOn_sq_Ioc] at hint
  refine hint.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
  simp [abs_of_pos hu.1, smul_eq_mul, mul_assoc]

private lemma betaAllocationDensity_eq_setIntegral_Ioc_sq {μPhi : Measure ℝ}
    {f : ℝ → ℝ}
    (hμ : μPhi = volume.withDensity
      (fun φ ↦ ENNReal.ofReal (if φ ∈ Set.Ioc (0 : ℝ) 1 then f φ else 0)))
    (hf_meas : AEMeasurable f (volume.restrict (Set.Ioc 0 1)))
    (hf_nn : ∀ φ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ f φ) (a b s : ℝ) :
    betaAllocationDensity μPhi a b s =
      ∫ u in Set.Ioc (0 : ℝ) 1, 2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u) := by
  obtain ⟨hg_meas, hg_nn⟩ := indicator_Ioc_meas_and_nonneg hf_meas hf_nn
  rw [betaAllocationDensity_def, hμ, withDensity_Ioc_eq_ofReal_indicator,
    TauCeti.Probability.integral_withDensity_ofReal hg_meas hg_nn]
  have hind : (fun φ : ℝ ↦ (Set.Ioc (0 : ℝ) 1).indicator f φ • (φ ^ (-(1 / 2 : ℝ)) *
      normalBetaPrimeDensity a b (s / Real.sqrt φ))) =
      (Set.Ioc (0 : ℝ) 1).indicator (fun φ : ℝ ↦ f φ * (φ ^ (-(1 / 2 : ℝ)) *
        normalBetaPrimeDensity a b (s / Real.sqrt φ))) := by
    ext φ
    by_cases hφ : φ ∈ Set.Ioc (0 : ℝ) 1 <;> simp [hφ, smul_eq_mul]
  rw [hind, integral_indicator measurableSet_Ioc]
  nth_rw 1 [← image_sq_Ioc]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hasDerivWithinAt_sq_Ioc
      injOn_sq_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  have h2u : |2 * u| = 2 * u := abs_of_pos (mul_pos two_pos hu.1)
  have hsqrt : Real.sqrt (u ^ 2) = u := Real.sqrt_sq hu.1.le
  have hpow : (u ^ 2) ^ (-(1 / 2 : ℝ)) = u⁻¹ := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu.1.le]
    push_cast
    rw [show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
  dsimp only
  rw [smul_eq_mul, h2u, hsqrt, hpow]
  have hu_ne : u ≠ 0 := hu.1.ne'
  calc
    (2 * u) * (f (u ^ 2) * (u⁻¹ * normalBetaPrimeDensity a b (s / u)))
      = (u * u⁻¹) * (2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u)) := by ring
    _ = 2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u) := by
        rw [mul_inv_cancel₀ hu_ne, one_mul]

private lemma integrableOn_betaAlloc_sq_Ioc {μPhi : Measure ℝ} [IsProbabilityMeasure μPhi]
    {f : ℝ → ℝ}
    (hμ : μPhi = volume.withDensity
      (fun φ ↦ ENNReal.ofReal (if φ ∈ Set.Ioc (0 : ℝ) 1 then f φ else 0)))
    (hf_meas : AEMeasurable f (volume.restrict (Set.Ioc 0 1)))
    (hf_nn : ∀ φ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ f φ) {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : s ≠ 0) :
    IntegrableOn (fun u : ℝ ↦ 2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u))
      (Set.Ioc 0 1) := by
  have hint_sq := integrableOn_sq_density_Ioc hμ hf_meas hf_nn
  have hae_f2 : AEStronglyMeasurable (fun u : ℝ ↦ f (u ^ 2)) (volume.restrict (Set.Ioc 0 1)) := by
    have hdiv : AEStronglyMeasurable (fun u : ℝ ↦ (2 * u)⁻¹ * (2 * u * f (u ^ 2)))
        (volume.restrict (Set.Ioc 0 1)) :=
      (by fun_prop : Measurable fun u : ℝ ↦ (2 * u)⁻¹).aestronglyMeasurable.mul
        hint_sq.aestronglyMeasurable
    refine hdiv.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    field_simp [hu.1.ne']
  have hm_nb : Measurable (normalBetaPrimeDensity a b) := measurable_normalBetaPrimeDensity ha hb
  have hm_nb_div : AEStronglyMeasurable (fun u : ℝ ↦ normalBetaPrimeDensity a b (s / u))
      (volume.restrict (Set.Ioc 0 1)) :=
    (hm_nb.comp (measurable_const.div measurable_id)).aestronglyMeasurable
  have hae_integrand : AEStronglyMeasurable
      (fun u : ℝ ↦ 2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u))
      (volume.restrict (Set.Ioc 0 1)) :=
    (aestronglyMeasurable_const.mul hae_f2).mul hm_nb_div
  refine (hint_sq.const_mul (Real.sqrt Real.pi * |s|)⁻¹).mono' hae_integrand ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hsq_pos : 0 < u ^ 2 := sq_pos_of_pos hu.1
  have hsq_le : u ^ 2 ≤ 1 := pow_le_one₀ hu.1.le hu.2
  have hf_nonneg : 0 ≤ f (u ^ 2) := hf_nn (u ^ 2) ⟨hsq_pos, hsq_le⟩
  have hnb_nonneg : 0 ≤ normalBetaPrimeDensity a b (s / u) := normalBetaPrimeDensity_nonneg a b _
  have hnn : 0 ≤ 2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u) := by positivity
  rw [Real.norm_of_nonneg hnn]
  have hbd := normalBetaPrimeDensity_le_inv_sqrt_pi_mul_abs ha hb (div_ne_zero hs hu.1.ne')
  rw [abs_div, abs_of_pos hu.1] at hbd
  calc
    2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u)
      ≤ 2 * f (u ^ 2) * (Real.sqrt Real.pi * (|s| / u))⁻¹ :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = (Real.sqrt Real.pi * |s|)⁻¹ * (2 * u * f (u ^ 2)) := by
        have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have habs : |s| ≠ 0 := abs_ne_zero.mpr hs
        field_simp [hpi, habs, hu.1.ne']

private lemma betaAllocationDensity_split_sq {μPhi : Measure ℝ} [IsProbabilityMeasure μPhi]
    {f : ℝ → ℝ}
    (hμ : μPhi = volume.withDensity
      (fun φ ↦ ENNReal.ofReal (if φ ∈ Set.Ioc (0 : ℝ) 1 then f φ else 0)))
    (hf_meas : AEMeasurable f (volume.restrict (Set.Ioc 0 1)))
    (hf_nn : ∀ φ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ f φ) {a b δ s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : s ≠ 0) :
    betaAllocationDensity μPhi a b s =
      (∫ u in Set.Ioo (0 : ℝ) δ, 2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u)) +
        ∫ u in Set.Ioc δ 1, 2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u) := by
  have hint := integrableOn_betaAlloc_sq_Ioc hμ hf_meas hf_nn ha hb hs
  have hint1 : IntegrableOn (fun u : ℝ ↦ 2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u))
      (Set.Ioc 0 δ) :=
    hint.mono_set (Set.Ioc_subset_Ioc_right hδ1)
  have hint2 : IntegrableOn (fun u : ℝ ↦ 2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u))
      (Set.Ioc δ 1) :=
    hint.mono_set (Set.Ioc_subset_Ioc_left hδ.le)
  rw [betaAllocationDensity_eq_setIntegral_Ioc_sq hμ hf_meas hf_nn a b s,
    ← Set.Ioc_union_Ioc_eq_Ioc hδ.le hδ1,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint1 hint2,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm]

private lemma image_div_Ioi {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    (fun r : ℝ ↦ s / r) '' Set.Ioi (s / δ) = Set.Ioo 0 δ := by
  ext u
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr0 : 0 < r := (div_pos hs hδ).trans hr
    refine ⟨div_pos hs hr0, (div_lt_iff₀ hr0).mpr ?_⟩
    calc
      s = (s / δ) * δ := (div_mul_cancel₀ s hδ.ne').symm
      _ < r * δ := mul_lt_mul_of_pos_right hr hδ
      _ = δ * r := mul_comm r δ
  · intro hu
    refine ⟨s / u, div_lt_div_of_pos_left hs hu.1 hu.2, ?_⟩
    field_simp [hs.ne', hu.1.ne']

private lemma rpow_mul_setIntegral_Ioo_sq_eq {f : ℝ → ℝ} {a b α δ s : ℝ}
    (hs : 0 < s) (hδ : 0 < δ)
    (hint : IntegrableOn (fun u : ℝ ↦ 2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u))
      (Set.Ioo 0 δ)) :
    IntegrableOn (fun r : ℝ ↦ normalBetaPrimeDensity a b r * r ^ (-2 * α) *
        (2 * f ((s / r) ^ 2) / (s / r) ^ (2 * α - 2))) (Set.Ioi (s / δ)) ∧
      s ^ (1 - 2 * α) * ∫ u in Set.Ioo (0 : ℝ) δ,
          2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u) =
        ∫ r in Set.Ioi (s / δ), normalBetaPrimeDensity a b r * r ^ (-2 * α) *
          (2 * f ((s / r) ^ 2) / (s / r) ^ (2 * α - 2)) := by
  have hd : ∀ r ∈ Set.Ioi (s / δ),
      HasDerivWithinAt (fun r : ℝ ↦ s / r) (-s / r ^ 2) (Set.Ioi (s / δ)) r := by
    intro r hr
    have hr0 : 0 < r := (div_pos hs hδ).trans hr
    have hinv := (HasDerivAt.const_mul s (hasDerivAt_inv hr0.ne')).hasDerivWithinAt
      (s := Set.Ioi (s / δ))
    exact hinv.congr_deriv (by ring)
  have hinj : InjOn (fun r : ℝ ↦ s / r) (Set.Ioi (s / δ)) := by
    intro r₁ hr₁ r₂ hr₂ h
    have hr₁0 : 0 < r₁ := (div_pos hs hδ).trans hr₁
    have hr₂0 : 0 < r₂ := (div_pos hs hδ).trans hr₂
    dsimp only at h
    calc
      r₁ = s / (s / r₁) := by field_simp [hs.ne', hr₁0.ne']
      _ = s / (s / r₂) := by rw [h]
      _ = r₂ := by field_simp [hs.ne', hr₂0.ne']
  have hint_r : IntegrableOn (fun r : ℝ ↦ (s / r ^ 2) *
      (2 * f ((s / r) ^ 2) * normalBetaPrimeDensity a b (s / (s / r)))) (Set.Ioi (s / δ)) := by
    rw [← image_div_Ioi hs hδ, integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi hd hinj] at hint
    refine hint.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    have hr0 : 0 < r := (div_pos hs hδ).trans hr
    dsimp only
    rw [smul_eq_mul, neg_div, abs_neg, abs_of_pos (div_pos hs (sq_pos_of_pos hr0))]
  have hcongr_int : ∀ r ∈ Set.Ioi (s / δ),
      s ^ (1 - 2 * α) * ((s / r ^ 2) *
        (2 * f ((s / r) ^ 2) * normalBetaPrimeDensity a b (s / (s / r)))) =
        normalBetaPrimeDensity a b r * r ^ (-2 * α) *
          (2 * f ((s / r) ^ 2) / (s / r) ^ (2 * α - 2)) := by
    intro r hr
    have hr0 : 0 < r := (div_pos hs hδ).trans hr
    have hsr : 0 < s / r := div_pos hs hr0
    have hssr : s / (s / r) = r := by field_simp [hs.ne', hr0.ne']
    have hpow_ne : (s / r) ^ (2 * α - 2) ≠ 0 := (Real.rpow_pos_of_pos hsr _).ne'
    have hfac : s ^ (1 - 2 * α) * (s / r ^ 2) * (s / r) ^ (2 * α - 2) = r ^ (-2 * α) := by
      rw [Real.div_rpow hs.le hr0.le, div_eq_mul_inv (s ^ (2 * α - 2)),
        div_eq_mul_inv s (r ^ 2)]
      have hs_eq : s ^ (1 - 2 * α) * s * s ^ (2 * α - 2) = 1 := by
        nth_rw 2 [← Real.rpow_one s]
        rw [← Real.rpow_add hs, ← Real.rpow_add hs]
        rw [show 1 - 2 * α + 1 + (2 * α - 2) = 0 by ring, Real.rpow_zero]
      have hr_eq : (r ^ 2)⁻¹ * (r ^ (2 * α - 2))⁻¹ = r ^ (-2 * α) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_neg hr0.le, ← Real.rpow_neg hr0.le,
          ← Real.rpow_add hr0]
        push_cast
        congr 1
        ring
      calc
        s ^ (1 - 2 * α) * (s * (r ^ 2)⁻¹) * (s ^ (2 * α - 2) * (r ^ (2 * α - 2))⁻¹)
          = (s ^ (1 - 2 * α) * s * s ^ (2 * α - 2)) * ((r ^ 2)⁻¹ * (r ^ (2 * α - 2))⁻¹) := by
            ring
        _ = r ^ (-2 * α) := by rw [hs_eq, one_mul, hr_eq]
    rw [hssr]
    calc
      s ^ (1 - 2 * α) * ((s / r ^ 2) * (2 * f ((s / r) ^ 2) * normalBetaPrimeDensity a b r))
        = normalBetaPrimeDensity a b r *
            (s ^ (1 - 2 * α) * (s / r ^ 2) * (s / r) ^ (2 * α - 2)) *
            (2 * f ((s / r) ^ 2) / (s / r) ^ (2 * α - 2)) := by
          field_simp [hpow_ne]
      _ = normalBetaPrimeDensity a b r * r ^ (-2 * α) *
            (2 * f ((s / r) ^ 2) / (s / r) ^ (2 * α - 2)) := by
          rw [hfac]
  have hint_out : IntegrableOn (fun r : ℝ ↦ normalBetaPrimeDensity a b r * r ^ (-2 * α) *
      (2 * f ((s / r) ^ 2) / (s / r) ^ (2 * α - 2))) (Set.Ioi (s / δ)) :=
    IntegrableOn.congr_fun (hint_r.const_mul (s ^ (1 - 2 * α))) hcongr_int measurableSet_Ioi
  refine ⟨hint_out, ?_⟩
  rw [← image_div_Ioi hs hδ, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := (div_pos hs hδ).trans hr
  rw [smul_eq_mul, neg_div, abs_neg, abs_of_pos (div_pos hs (sq_pos_of_pos hr0))]
  exact hcongr_int r hr

private lemma tendsto_ell_nhdsGT {f : ℝ → ℝ} {α C : ℝ}
    (hlim : Tendsto (fun φ : ℝ ↦ f φ / φ ^ (α - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds C)) :
    Tendsto (fun u : ℝ ↦ 2 * f (u ^ 2) / u ^ (2 * α - 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * C)) := by
  have hsq_tendsto : Tendsto (fun u : ℝ ↦ u ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun u hu ↦ sq_pos_of_pos hu⟩
    have hcont : Continuous (fun u : ℝ ↦ u ^ 2) := continuous_pow 2
    simpa using (hcont.continuousAt.tendsto : Tendsto _ (nhds (0 : ℝ)) (nhds _)).mono_left
      nhdsWithin_le_nhds
  have h2 := (tendsto_const_nhds (x := (2 : ℝ))).mul (hlim.comp hsq_tendsto)
  refine h2.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with u (hu : 0 < u)
  have hpow : (u ^ 2) ^ (α - 1) = u ^ (2 * α - 2) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le]
    push_cast
    congr 1
    ring
  dsimp only [Function.comp_apply]
  rw [hpow, mul_div_assoc']

/-- Case I of `prop:origin` (`0 < a < α`, `a < 1/2`):
the global beta-prime scale dominates, `E[\phi_i^{-a}] < \infty`, and
`|s|^{1 - 2a} p_{\beta_i}(s) → A_{a,b} E[\phi_i^{-a}]` as `s → 0`. -/
theorem tendsto_rpow_mul_betaAllocationDensity_origin_caseI {μPhi : Measure ℝ}
    [IsProbabilityMeasure μPhi] {f : ℝ → ℝ}
    (hμ : μPhi = volume.withDensity
      (fun φ ↦ ENNReal.ofReal (if φ ∈ Set.Ioc (0 : ℝ) 1 then f φ else 0)))
    (hf_meas : AEMeasurable f (volume.restrict (Set.Ioc 0 1)))
    (hf_nn : ∀ φ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ f φ)
    {a b α C : ℝ} (ha : 0 < a) (ha_half : a < 1 / 2) (hb : 0 < b) (ha_lt : a < α)
    (hC : 0 < C)
    (hlim : Tendsto (fun φ : ℝ ↦ f φ / φ ^ (α - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds C)) :
    Integrable (fun φ : ℝ ↦ φ ^ (-a)) μPhi ∧
      Tendsto (fun s ↦ |s| ^ (1 - 2 * a) * betaAllocationDensity μPhi a b s)
        (nhdsWithin 0 ({0}ᶜ)) (nhds (originConst a b * ∫ φ, φ ^ (-a) ∂μPhi)) := by
  have hint_neg : Integrable (fun φ : ℝ ↦ φ ^ (-a)) μPhi := by
    obtain ⟨hg_meas, hg_nn⟩ := indicator_Ioc_meas_and_nonneg hf_meas hf_nn
    rw [hμ, withDensity_Ioc_eq_ofReal_indicator,
      TauCeti.Probability.integrable_withDensity_ofReal_iff hg_meas hg_nn]
    have hind_eq : (fun φ : ℝ ↦ (Set.Ioc (0 : ℝ) 1).indicator f φ • φ ^ (-a)) =
        (Set.Ioc (0 : ℝ) 1).indicator (fun φ : ℝ ↦ f φ * φ ^ (-a)) := by
      ext φ
      by_cases hφ : φ ∈ Set.Ioc (0 : ℝ) 1 <;> simp [hφ, smul_eq_mul]
    rw [hind_eq, integrable_indicator_iff measurableSet_Ioc]
    obtain ⟨δ, hδ_pos, hδ_half, hbound⟩ :=
      exists_Ioc_of_eventually_nhdsGT (hlim (Iio_mem_nhds (by linarith : C < 2 * C)))
    have hδ_le1 : δ ≤ 1 := hδ_half.trans (by norm_num)
    have hae_meas : AEStronglyMeasurable (fun φ : ℝ ↦ f φ * φ ^ (-a))
        (volume.restrict (Set.Ioc 0 1)) :=
      hf_meas.aestronglyMeasurable.mul
        (by fun_prop : Measurable fun φ : ℝ ↦ φ ^ (-a)).aestronglyMeasurable
    have hleft : IntegrableOn (fun φ : ℝ ↦ f φ * φ ^ (-a)) (Set.Ioc 0 δ) := by
      have hpow : IntegrableOn (fun φ : ℝ ↦ (2 * C) * φ ^ (α - a - 1)) (Set.Ioc 0 δ) := by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        exact ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := α - a - 1) (t := δ)
          hδ_pos).mpr (by linarith)).const_mul (2 * C)
      refine hpow.mono' (hae_meas.mono_set (Set.Ioc_subset_Ioc_right hδ_le1)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
      have hratio : f φ / φ ^ (α - 1) < 2 * C := hbound φ hφ
      have hφ_pow : 0 < φ ^ (α - 1) := Real.rpow_pos_of_pos hφ.1 _
      have hf_le : f φ ≤ 2 * C * φ ^ (α - 1) := (div_lt_iff₀ hφ_pow).mp hratio |>.le
      have hf_nonneg : 0 ≤ f φ := hf_nn φ ⟨hφ.1, hφ.2.trans hδ_le1⟩
      rw [Real.norm_of_nonneg (mul_nonneg hf_nonneg (Real.rpow_nonneg hφ.1.le _))]
      calc
        f φ * φ ^ (-a) ≤ (2 * C * φ ^ (α - 1)) * φ ^ (-a) :=
          mul_le_mul_of_nonneg_right hf_le (Real.rpow_nonneg hφ.1.le _)
        _ = 2 * C * (φ ^ (α - 1) * φ ^ (-a)) := by ring
        _ = 2 * C * φ ^ (α - a - 1) := by
          rw [← Real.rpow_add hφ.1]
          congr 2
          ring
    have hright : IntegrableOn (fun φ : ℝ ↦ f φ * φ ^ (-a)) (Set.Ioc δ 1) := by
      have hf_int := (integrableOn_density_Ioc hμ hf_meas hf_nn).mono_set
        (Set.Ioc_subset_Ioc_left hδ_pos.le)
      refine (hf_int.const_mul (δ ^ (-a))).mono'
        (hae_meas.mono_set (Set.Ioc_subset_Ioc_left hδ_pos.le)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
      have hφ0 : 0 < φ := hδ_pos.trans hφ.1
      have hle : φ ^ (-a) ≤ δ ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos hδ_pos hφ.1.le (by linarith)
      have hf_nonneg : 0 ≤ f φ := hf_nn φ ⟨hφ0, hφ.2⟩
      rw [Real.norm_of_nonneg (mul_nonneg hf_nonneg (Real.rpow_nonneg hφ0.le _)),
        mul_comm (δ ^ (-a))]
      exact mul_le_mul_of_nonneg_left hle hf_nonneg
    rw [← Set.Ioc_union_Ioc_eq_Ioc hδ_pos.le hδ_le1]
    exact hleft.union hright
  refine ⟨hint_neg, ?_⟩
  exact tendsto_rpow_mul_betaAllocationDensity_origin_of_integrable
    (ae_mem_Ioc_of_withDensity_Ioc hμ) ha ha_half hb hint_neg

/-- Case II of `prop:origin` (`0 < α < a`, `α < 1/2`):
the local allocation scale dominates and
`|s|^{1 - 2\alpha} p_{\beta_i}(s) → C E[|\gamma|^{-2\alpha}]` as `s → 0`. -/
theorem tendsto_rpow_mul_betaAllocationDensity_origin_caseII {μPhi : Measure ℝ}
    [IsProbabilityMeasure μPhi] {f : ℝ → ℝ}
    (hμ : μPhi = volume.withDensity
      (fun φ ↦ ENNReal.ofReal (if φ ∈ Set.Ioc (0 : ℝ) 1 then f φ else 0)))
    (hf_meas : AEMeasurable f (volume.restrict (Set.Ioc 0 1)))
    (hf_nn : ∀ φ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ f φ)
    {a b α C : ℝ} (hb : 0 < b) (hα : 0 < α) (hα_lt : α < a) (hα_half : α < 1 / 2)
    (hC : 0 < C)
    (hlim : Tendsto (fun φ : ℝ ↦ f φ / φ ^ (α - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds C)) :
    Tendsto (fun s ↦ |s| ^ (1 - 2 * α) * betaAllocationDensity μPhi a b s)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (C * ∫ γ, |γ| ^ (-2 * α) ∂(normalBetaPrimeLaw a b))) := by
  have ha : 0 < a := hα.trans hα_lt
  refine tendsto_even_nhdsNE_zero (fun s ↦ by rw [abs_neg, betaAllocationDensity_neg]) ?_
  let ℓ : ℝ → ℝ := fun u ↦ 2 * f (u ^ 2) / u ^ (2 * α - 2)
  have hℓ_lim : Tendsto ℓ (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * C)) := tendsto_ell_nhdsGT hlim
  obtain ⟨δ, hδ_pos, hδ_half, hbound⟩ :=
    exists_Ioc_of_eventually_nhdsGT (hℓ_lim (Iio_mem_nhds (by linarith : 2 * C < 4 * C)))
  have hδ_le1 : δ ≤ 1 := hδ_half.trans (by norm_num)
  have hdom_all := integrableOn_and_integral_Ioi_normalBetaPrimeDensity_mul_rpow_neg
    ha hb hα hα_lt hα_half
  have hJ_lim : Tendsto (fun s : ℝ ↦ s ^ (1 - 2 * α) *
      ∫ u in Set.Ioo (0 : ℝ) δ, 2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (C * ∫ γ, |γ| ^ (-2 * α) ∂(normalBetaPrimeLaw a b))) := by
    let F : ℝ → ℝ → ℝ := fun s r ↦ Set.indicator (Set.Ioi (s / δ))
      (fun r ↦ normalBetaPrimeDensity a b r * r ^ (-2 * α) * ℓ (s / r)) r
    have hdom_lim : Tendsto (fun s : ℝ ↦ ∫ r in Set.Ioi (0 : ℝ), F s r)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∫ r in Set.Ioi (0 : ℝ),
          (2 * C) * (normalBetaPrimeDensity a b r * r ^ (-2 * α)))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun r ↦ (4 * C) * (normalBetaPrimeDensity a b r * r ^ (-2 * α))) ?_ ?_
        (hdom_all.1.const_mul (4 * C)) ?_
      · filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
        have hint_sq := (integrableOn_betaAlloc_sq_Ioc hμ hf_meas hf_nn ha hb hs.ne').mono_set
          (Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right hδ_le1))
        have hr_int := (rpow_mul_setIntegral_Ioo_sq_eq (α := α) hs hδ_pos hint_sq).1
        have hs0 : 0 ≤ s / δ := (div_pos hs hδ_pos).le
        have hzero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ioc 0 (s / δ)) := integrableOn_zero
        have hint_ind : IntegrableOn (F s) (Set.Ioi 0) := by
          rw [← Set.Ioc_union_Ioi_eq_Ioi hs0, integrableOn_union]
          refine ⟨?_, ?_⟩
          · refine hzero.congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
            simp [F, not_lt.mpr hr.2]
          · refine hr_int.congr_fun (fun r (hr : s / δ < r) ↦ ?_) measurableSet_Ioi
            simp [F, hr, ℓ]
        exact hint_ind.aestronglyMeasurable
      · filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
        have hnb : 0 ≤ normalBetaPrimeDensity a b r * r ^ (-2 * α) :=
          mul_nonneg (normalBetaPrimeDensity_nonneg a b r) (Real.rpow_nonneg hr.le _)
        by_cases hrd : s / δ < r
        · have hsr_pos : 0 < s / r := div_pos hs hr
          have hsr_lt : s / r < δ := (div_lt_iff₀ hr).mpr (by
            calc s = (s / δ) * δ := (div_mul_cancel₀ s hδ_pos.ne').symm
            _ < r * δ := mul_lt_mul_of_pos_right hrd hδ_pos
            _ = δ * r := mul_comm r δ)
          have hℓ_lt : ℓ (s / r) < 4 * C := hbound _ ⟨hsr_pos, hsr_lt.le⟩
          have hsr_sq : (s / r) ^ 2 ∈ Set.Ioc (0 : ℝ) 1 :=
            ⟨sq_pos_of_pos hsr_pos, pow_le_one₀ hsr_pos.le (hsr_lt.le.trans hδ_le1)⟩
          have hℓ_nn : 0 ≤ ℓ (s / r) :=
            div_nonneg (mul_nonneg two_pos.le (hf_nn _ hsr_sq)) (Real.rpow_nonneg hsr_pos.le _)
          simp only [F, Set.indicator_of_mem (show r ∈ Set.Ioi (s / δ) from hrd)]
          rw [Real.norm_of_nonneg (mul_nonneg hnb hℓ_nn), mul_comm (4 * C)]
          exact mul_le_mul_of_nonneg_left hℓ_lt.le hnb
        · simp only [F, Set.indicator_of_notMem (show r ∉ Set.Ioi (s / δ) from hrd), norm_zero]
          exact mul_nonneg (by positivity) hnb
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
        have hsr_tendsto : Tendsto (fun s : ℝ ↦ s / r)
            (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, eventually_nhdsWithin_of_forall fun s hs ↦ div_pos hs hr⟩
          have hid : Tendsto (fun s : ℝ ↦ s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
            (tendsto_id : Tendsto id (nhds (0 : ℝ)) (nhds 0)).mono_left nhdsWithin_le_nhds
          simpa using hid.div_const r
        have hℓ_s := hℓ_lim.comp hsr_tendsto
        have hev_ind : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), s / δ < r := by
          have hlt : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), s < r * δ :=
            (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0)
              (Iio_mem_nhds (mul_pos hr hδ_pos))
          exact hlt.mono fun s hs ↦ (div_lt_iff₀ hδ_pos).mpr hs
        have hlim_r := (tendsto_const_nhds (x := normalBetaPrimeDensity a b r * r ^ (-2 * α))).mul
          hℓ_s
        rw [mul_comm (normalBetaPrimeDensity a b r * r ^ (-2 * α)) (2 * C)] at hlim_r
        refine hlim_r.congr' ?_
        filter_upwards [hev_ind] with s hrs
        dsimp only [Function.comp_apply, F]
        rw [Set.indicator_of_mem hrs]
    have heq_lim : ∫ r in Set.Ioi (0 : ℝ), (2 * C) * (normalBetaPrimeDensity a b r * r ^ (-2 * α)) =
        C * ∫ γ, |γ| ^ (-2 * α) ∂(normalBetaPrimeLaw a b) := by
      rw [integral_const_mul, ← hdom_all.2]
      ring
    rw [heq_lim] at hdom_lim
    refine hdom_lim.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
    have hint_sq := (integrableOn_betaAlloc_sq_Ioc hμ hf_meas hf_nn ha hb hs.ne').mono_set
      (Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right hδ_le1))
    rw [(rpow_mul_setIntegral_Ioo_sq_eq (α := α) hs hδ_pos hint_sq).2]
    have hs0 : 0 ≤ s / δ := (div_pos hs hδ_pos).le
    rw [← Set.Ioc_union_Ioi_eq_Ioi hs0,
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (integrableOn_zero.congr_fun (fun r hr ↦ by simp [F, not_lt.mpr hr.2]) measurableSet_Ioc)
        ((rpow_mul_setIntegral_Ioo_sq_eq (α := α) hs hδ_pos hint_sq).1.congr_fun
          (fun r hr ↦ by simp [F, hr, ℓ]) measurableSet_Ioi)]
    have hzero : ∫ r in Set.Ioc 0 (s / δ), F s r = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by simp [F, not_lt.mpr hr.2]
    rw [hzero, zero_add]
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by simp [F, hr, ℓ]
  let c : ℝ := (α + min a (1 / 2)) / 2
  have hc_gt : α < c := by
    have hmin : α < min a (1 / 2) := lt_min hα_lt hα_half
    dsimp only [c]
    linarith
  have hc_lt : c < min a (1 / 2) := by
    have hmin : α < min a (1 / 2) := lt_min hα_lt hα_half
    dsimp only [c]
    linarith
  have hc_pos : 0 < c := hα.trans hc_gt
  obtain ⟨K, hK, hKbd⟩ := exists_normalBetaPrimeDensity_le_rpow_near_zero ha hb hc_pos
    (hc_lt.trans_le (min_le_left _ _)) (hc_lt.trans_le (min_le_right _ _))
  have hTail_lim : Tendsto (fun s : ℝ ↦ s ^ (1 - 2 * α) *
      ∫ u in Set.Ioc δ 1, 2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hzero_tendsto : Tendsto (fun s : ℝ ↦
        ((K * δ ^ (-2 * c)) * ∫ u in Set.Ioc δ 1, 2 * u * f (u ^ 2)) * s ^ (2 * (c - α)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hcont : Continuous (fun s : ℝ ↦ s ^ (2 * (c - α))) :=
        continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
      have hp : Tendsto (fun s : ℝ ↦ s ^ (2 * (c - α))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa [Real.zero_rpow (by linarith : 2 * (c - α) ≠ 0)] using
          (hcont.continuousAt.tendsto : Tendsto _ (nhds (0 : ℝ)) (nhds _)).mono_left
            nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds.mul hp)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero_tendsto ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
      refine mul_nonneg (Real.rpow_nonneg hs.le _)
        (setIntegral_nonneg measurableSet_Ioc fun u hu ↦ ?_)
      have hu0 : 0 < u := hδ_pos.trans hu.1
      exact mul_nonneg (mul_nonneg two_pos.le (hf_nn (u ^ 2) ⟨sq_pos_of_pos hu0,
        pow_le_one₀ hu0.le hu.2⟩)) (normalBetaPrimeDensity_nonneg a b _)
    · have hsmall : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), s ≤ δ := by
        have hlt : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), s < δ :=
          nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)
        exact hlt.mono fun _ h ↦ h.le
      filter_upwards [eventually_mem_nhdsWithin, hsmall] with s (hs : 0 < s) hsδ
      have hint_right := (integrableOn_betaAlloc_sq_Ioc hμ hf_meas hf_nn ha hb hs.ne').mono_set
        (Set.Ioc_subset_Ioc_left hδ_pos.le)
      have hint_dom := (integrableOn_sq_density_Ioc hμ hf_meas hf_nn).mono_set
        (Set.Ioc_subset_Ioc_left hδ_pos.le) |>.const_mul (K * δ ^ (-2 * c) * s ^ (2 * c - 1))
      have hmono : ∫ u in Set.Ioc δ 1, 2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u) ≤
          ∫ u in Set.Ioc δ 1, (K * δ ^ (-2 * c) * s ^ (2 * c - 1)) * (2 * u * f (u ^ 2)) := by
        refine setIntegral_mono_on hint_right hint_dom measurableSet_Ioc fun u hu ↦ ?_
        have hu0 : 0 < u := hδ_pos.trans hu.1
        have hsu_pos : 0 < |s / u| := abs_pos.mpr (div_ne_zero hs.ne' hu0.ne')
        have hsu_le : |s / u| ≤ 1 := by
          rw [abs_of_pos (div_pos hs hu0)]
          exact (div_le_one hu0).mpr (hsδ.trans hu.1.le)
        have hnb_le := hKbd (s / u) hsu_pos hsu_le
        rw [abs_of_pos (div_pos hs hu0), Real.div_rpow hs.le hu0.le] at hnb_le
        have hu_le : u ^ (-2 * c) ≤ δ ^ (-2 * c) :=
          Real.rpow_le_rpow_of_nonpos hδ_pos hu.1.le (by linarith)
        have hpow_u : (u ^ (2 * c - 1))⁻¹ = u * u ^ (-2 * c) := by
          rw [← Real.rpow_neg hu0.le]
          nth_rw 2 [← Real.rpow_one u]
          rw [← Real.rpow_add hu0]
          congr 1
          ring
        have hf0 : 0 ≤ f (u ^ 2) := hf_nn (u ^ 2) ⟨sq_pos_of_pos hu0, pow_le_one₀ hu0.le hu.2⟩
        calc
          2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u)
            ≤ 2 * f (u ^ 2) * (K * (s ^ (2 * c - 1) / u ^ (2 * c - 1))) :=
              mul_le_mul_of_nonneg_left hnb_le (by positivity)
          _ = (K * s ^ (2 * c - 1) * u ^ (-2 * c)) * (2 * u * f (u ^ 2)) := by
              rw [div_eq_mul_inv, hpow_u]
              ring
          _ ≤ (K * δ ^ (-2 * c) * s ^ (2 * c - 1)) * (2 * u * f (u ^ 2)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hle' : K * s ^ (2 * c - 1) * u ^ (-2 * c) ≤
                  K * s ^ (2 * c - 1) * δ ^ (-2 * c) :=
                mul_le_mul_of_nonneg_left hu_le (by positivity)
              linarith
      have hs_pow : s ^ (1 - 2 * α) * s ^ (2 * c - 1) = s ^ (2 * (c - α)) := by
        rw [← Real.rpow_add hs]
        congr 1
        ring
      have hrw : s ^ (1 - 2 * α) * (K * δ ^ (-2 * c) * s ^ (2 * c - 1) *
          ∫ u in Set.Ioc δ 1, 2 * u * f (u ^ 2)) =
          ((K * δ ^ (-2 * c)) * ∫ u in Set.Ioc δ 1, 2 * u * f (u ^ 2)) *
            (s ^ (1 - 2 * α) * s ^ (2 * c - 1)) := by ring
      calc
        s ^ (1 - 2 * α) * ∫ u in Set.Ioc δ 1, 2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u)
          ≤ s ^ (1 - 2 * α) * ∫ u in Set.Ioc δ 1,
              (K * δ ^ (-2 * c) * s ^ (2 * c - 1)) * (2 * u * f (u ^ 2)) :=
            mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hs.le _)
        _ = ((K * δ ^ (-2 * c)) * ∫ u in Set.Ioc δ 1, 2 * u * f (u ^ 2)) *
              s ^ (2 * (c - α)) := by
            rw [integral_const_mul, hrw, hs_pow]
  have hsum := hJ_lim.add hTail_lim
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
  rw [abs_of_pos hs, betaAllocationDensity_split_sq hμ hf_meas hf_nn ha hb hδ_pos hδ_le1 hs.ne',
    mul_add]

/-- Case III of `prop:origin` (`α = a < 1/2`):
equal global and local scales introduce a logarithmic factor,
`p_{\beta_i}(s) / (|s|^{2a - 1} \log(1 / |s|)) → 2 C A_{a,b}` as `s → 0`. -/
theorem tendsto_betaAllocationDensity_div_rpow_mul_log_origin_caseIII {μPhi : Measure ℝ}
    [IsProbabilityMeasure μPhi] {f : ℝ → ℝ}
    (hμ : μPhi = volume.withDensity
      (fun φ ↦ ENNReal.ofReal (if φ ∈ Set.Ioc (0 : ℝ) 1 then f φ else 0)))
    (hf_meas : AEMeasurable f (volume.restrict (Set.Ioc 0 1)))
    (hf_nn : ∀ φ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ f φ)
    {a b α C : ℝ} (ha : 0 < a) (ha_half : a < 1 / 2) (hb : 0 < b) (hαa : α = a) (hC : 0 < C)
    (hlim : Tendsto (fun φ : ℝ ↦ f φ / φ ^ (α - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds C)) :
    Tendsto (fun s ↦ betaAllocationDensity μPhi a b s / (|s| ^ (2 * a - 1) * Real.log (1 / |s|)))
      (nhdsWithin 0 ({0}ᶜ)) (nhds (2 * C * originConst a b)) := by
  rw [hαa] at hlim
  refine tendsto_even_nhdsNE_zero (fun s ↦ by rw [abs_neg, betaAllocationDensity_neg]) ?_
  let ℓ : ℝ → ℝ := fun u ↦ 2 * f (u ^ 2) / u ^ (2 * a - 2)
  have hℓ_lim : Tendsto ℓ (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * C)) := tendsto_ell_nhdsGT hlim
  have hq_lim : Tendsto (fun r : ℝ ↦ r ^ (1 - 2 * a) * normalBetaPrimeDensity a b r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (originConst a b)) := by
    have hgt := (tendsto_rpow_mul_normalBetaPrimeDensity_origin ha ha_half hb).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hx ↦ Set.mem_Ioi.mp hx |>.ne')
    refine hgt.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with r (hr : 0 < r)
    rw [abs_of_pos hr]
  have hA : 0 < originConst a b := originConst_pos ha ha_half hb
  have hlog_atTop : Tendsto (fun s : ℝ ↦ Real.log (1 / s))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hneg : Tendsto (fun s : ℝ ↦ -Real.log s) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
    refine hneg.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
    rw [one_div, Real.log_inv]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := min (min 1 (min C (originConst a b / 2)))
    (ε / (4 * (2 * C + originConst a b + 1)))
  have hη_pos : 0 < η := lt_min (lt_min one_pos (lt_min hC (half_pos hA)))
    (div_pos hε (mul_pos (by norm_num) (by linarith only [hC, hA])))
  have hη_le1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_C : η ≤ 2 * C :=
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans
      (by linarith only [hC])
  have hη_A : η ≤ originConst a b :=
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans
      (by linarith only [hA])
  obtain ⟨δ, hδ_pos, hδ_half, hbd_ℓ⟩ :=
    exists_Ioc_of_eventually_nhdsGT (Metric.tendsto_nhds.mp hℓ_lim η hη_pos)
  have hδ_le1 : δ ≤ 1 := hδ_half.trans (by norm_num)
  obtain ⟨r₀, hr₀_pos, _, hbd_q⟩ :=
    exists_Ioc_of_eventually_nhdsGT (Metric.tendsto_nhds.mp hq_lim η hη_pos)
  let M₁ : ℝ := originConst a b * δ ^ (-2 * a) * ∫ u in Set.Ioc δ 1, 2 * u * f (u ^ 2)
  have hr_tail_dom : IntegrableOn (fun r : ℝ ↦ (2 * C + η) * tailConst a b *
      r ^ (-(2 * a + 2 * b + 1))) (Set.Ioi r₀) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(2 * a + 2 * b + 1) < -1) hr₀_pos).const_mul _
  let M₂ : ℝ := ∫ r in Set.Ioi r₀, (2 * C + η) * tailConst a b * r ^ (-(2 * a + 2 * b + 1))
  have h_err1 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (M₁ + M₂ + (2 * C + η) * (originConst a b + η) * |Real.log (r₀ * δ)|) /
        Real.log (1 / s) < ε / 2 :=
    (tendsto_const_nhds.div_atTop hlog_atTop).eventually (gt_mem_nhds (half_pos hε))
  have h_small : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), s < min (δ * r₀) (1 / 2) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (mul_pos hδ_pos hr₀_pos) one_half_pos))
  filter_upwards [eventually_mem_nhdsWithin, h_small, h_err1] with s (hs : 0 < s) h_lt h_err
  have hs_1 : s < 1 := (h_lt.trans_le (min_le_right _ _)).trans (by norm_num)
  have hsd_lt : s / δ < r₀ :=
    (div_lt_iff₀ hδ_pos).mpr ((h_lt.trans_le (min_le_left _ _)).trans_eq (mul_comm δ r₀))
  have hsd_pos : 0 < s / δ := div_pos hs hδ_pos
  have hlog_pos : 0 < Real.log (1 / s) := Real.log_pos ((one_lt_div hs).mpr hs_1)
  have hint_sq := integrableOn_betaAlloc_sq_Ioc hμ hf_meas hf_nn ha hb hs.ne'
  have hint_Ioo := hint_sq.mono_set (Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right hδ_le1))
  have hsub := rpow_mul_setIntegral_Ioo_sq_eq (α := a) hs hδ_pos hint_Ioo
  have hI_tail : s ^ (1 - 2 * a) * ∫ u in Set.Ioc δ 1,
      2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u) ≤ M₁ := by
    have hdom_u := (integrableOn_sq_density_Ioc hμ hf_meas hf_nn).mono_set
      (Set.Ioc_subset_Ioc_left hδ_pos.le) |>.const_mul
        (originConst a b * δ ^ (-2 * a) * s ^ (2 * a - 1))
    have hmono : ∫ u in Set.Ioc δ 1, 2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u) ≤
        ∫ u in Set.Ioc δ 1, (originConst a b * δ ^ (-2 * a) * s ^ (2 * a - 1)) *
          (2 * u * f (u ^ 2)) := by
      refine setIntegral_mono_on (hint_sq.mono_set (Set.Ioc_subset_Ioc_left hδ_pos.le))
        hdom_u measurableSet_Ioc fun u hu ↦ ?_
      have hu0 : 0 < u := hδ_pos.trans hu.1
      have hbd := (rpow_mul_normalBetaPrimeDensity_le_originConst ha ha_half hb (s / u)).2
      rw [abs_of_pos (div_pos hs hu0), Real.div_rpow hs.le hu0.le] at hbd
      have hnb : normalBetaPrimeDensity a b (s / u) ≤
          originConst a b * (u ^ (1 - 2 * a) / s ^ (1 - 2 * a)) := by
        have hp_pos : 0 < (s ^ (1 - 2 * a) / u ^ (1 - 2 * a)) :=
          div_pos (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos hu0 _)
        have hmul := (le_div_iff₀' hp_pos).mpr hbd
        calc
          normalBetaPrimeDensity a b (s / u) ≤ originConst a b /
              (s ^ (1 - 2 * a) / u ^ (1 - 2 * a)) := hmul
          _ = originConst a b * (u ^ (1 - 2 * a) / s ^ (1 - 2 * a)) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
              ring
      have hu_le : u ^ (-2 * a) ≤ δ ^ (-2 * a) :=
        Real.rpow_le_rpow_of_nonpos hδ_pos hu.1.le (by linarith)
      have hu_pow : u ^ (1 - 2 * a) = u * u ^ (-2 * a) := by
        nth_rw 2 [← Real.rpow_one u]
        rw [← Real.rpow_add hu0]
        congr 1
        ring
      have hs_pow : (s ^ (1 - 2 * a))⁻¹ = s ^ (2 * a - 1) := by
        rw [← Real.rpow_neg hs.le]
        congr 1
        ring
      have hf0 : 0 ≤ f (u ^ 2) := hf_nn (u ^ 2) ⟨sq_pos_of_pos hu0, pow_le_one₀ hu0.le hu.2⟩
      calc
        2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u)
          ≤ 2 * f (u ^ 2) * (originConst a b * (u ^ (1 - 2 * a) / s ^ (1 - 2 * a))) :=
            mul_le_mul_of_nonneg_left hnb (by positivity)
        _ = (originConst a b * u ^ (-2 * a) * s ^ (2 * a - 1)) * (2 * u * f (u ^ 2)) := by
            rw [div_eq_mul_inv, hu_pow, hs_pow]
            ring
        _ ≤ (originConst a b * δ ^ (-2 * a) * s ^ (2 * a - 1)) * (2 * u * f (u ^ 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have := mul_le_mul_of_nonneg_left hu_le hA.le
            exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hs.le _)
    have hs_one : s ^ (1 - 2 * a) * s ^ (2 * a - 1) = 1 := by
      rw [← Real.rpow_add hs, show 1 - 2 * a + (2 * a - 1) = 0 by ring, Real.rpow_zero]
    calc
      s ^ (1 - 2 * a) * ∫ u in Set.Ioc δ 1, 2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u)
        ≤ s ^ (1 - 2 * a) * ∫ u in Set.Ioc δ 1,
            (originConst a b * δ ^ (-2 * a) * s ^ (2 * a - 1)) * (2 * u * f (u ^ 2)) :=
          mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hs.le _)
      _ = M₁ := by
          rw [integral_const_mul]
          dsimp only [M₁]
          calc
            s ^ (1 - 2 * a) * (originConst a b * δ ^ (-2 * a) * s ^ (2 * a - 1) *
                ∫ u in Set.Ioc δ 1, 2 * u * f (u ^ 2))
              = (s ^ (1 - 2 * a) * s ^ (2 * a - 1)) *
                  (originConst a b * δ ^ (-2 * a) * ∫ u in Set.Ioc δ 1, 2 * u * f (u ^ 2)) := by
                ring
            _ = _ := by rw [hs_one, one_mul]
  have hint_r_Ioc : IntegrableOn (fun r : ℝ ↦ normalBetaPrimeDensity a b r * r ^ (-2 * a) *
      ℓ (s / r)) (Set.Ioc (s / δ) r₀) :=
    hsub.1.mono_set Set.Ioc_subset_Ioi_self
  have hint_r_Ioi : IntegrableOn (fun r : ℝ ↦ normalBetaPrimeDensity a b r * r ^ (-2 * a) *
      ℓ (s / r)) (Set.Ioi r₀) :=
    hsub.1.mono_set (Set.Ioi_subset_Ioi hsd_lt.le)
  have hr_split : ∫ r in Set.Ioi (s / δ), normalBetaPrimeDensity a b r * r ^ (-2 * a) *
      ℓ (s / r) =
      (∫ r in Set.Ioc (s / δ) r₀, normalBetaPrimeDensity a b r * r ^ (-2 * a) * ℓ (s / r)) +
        ∫ r in Set.Ioi r₀, normalBetaPrimeDensity a b r * r ^ (-2 * a) * ℓ (s / r) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hsd_lt.le,
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_r_Ioc hint_r_Ioi]
  have hr_tail_le : ∫ r in Set.Ioi r₀, normalBetaPrimeDensity a b r * r ^ (-2 * a) * ℓ (s / r) ≤
      M₂ := by
    refine setIntegral_mono_on hint_r_Ioi hr_tail_dom measurableSet_Ioi fun r (hr : r₀ < r) ↦ ?_
    have hr0 : 0 < r := hr₀_pos.trans hr
    have hsr0 : 0 < s / r := div_pos hs hr0
    have hsr_lt : s / r < δ := (div_lt_iff₀ hr0).mpr (by
      calc s = (s / δ) * δ := (div_mul_cancel₀ s hδ_pos.ne').symm
      _ < r₀ * δ := mul_lt_mul_of_pos_right hsd_lt hδ_pos
      _ < r * δ := mul_lt_mul_of_pos_right hr hδ_pos
      _ = δ * r := mul_comm r δ)
    have hℓ_le : ℓ (s / r) ≤ 2 * C + η := by
      have hdist := hbd_ℓ (s / r) ⟨hsr0, hsr_lt.le⟩
      rw [Real.dist_eq] at hdist
      linarith only [(abs_sub_lt_iff.mp hdist).1]
    have hnb_le := (rpow_mul_normalBetaPrimeDensity_le_tailConst ha hb r).2
    rw [abs_of_pos hr0] at hnb_le
    have hnb_r : normalBetaPrimeDensity a b r ≤ tailConst a b * r ^ (-(2 * b + 1)) := by
      rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv]
      exact (le_div_iff₀' (Real.rpow_pos_of_pos hr0 _)).mpr hnb_le
    have hr_pow : r ^ (-(2 * b + 1)) * r ^ (-2 * a) = r ^ (-(2 * a + 2 * b + 1)) := by
      rw [← Real.rpow_add hr0]
      congr 1
      ring
    have hnb0 : 0 ≤ normalBetaPrimeDensity a b r * r ^ (-2 * a) :=
      mul_nonneg (normalBetaPrimeDensity_nonneg a b r) (Real.rpow_nonneg hr0.le _)
    calc
      normalBetaPrimeDensity a b r * r ^ (-2 * a) * ℓ (s / r)
        ≤ normalBetaPrimeDensity a b r * r ^ (-2 * a) * (2 * C + η) :=
          mul_le_mul_of_nonneg_left hℓ_le hnb0
      _ ≤ (tailConst a b * r ^ (-(2 * b + 1))) * r ^ (-2 * a) * (2 * C + η) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hnb_r (Real.rpow_nonneg hr0.le _))
            (by linarith only [hC, hη_pos])
      _ = (2 * C + η) * tailConst a b * r ^ (-(2 * a + 2 * b + 1)) := by
          rw [mul_assoc (tailConst a b), hr_pow]
          ring
  have hr_tail_nn : 0 ≤ ∫ r in Set.Ioi r₀, normalBetaPrimeDensity a b r * r ^ (-2 * a) *
      ℓ (s / r) := by
    refine setIntegral_nonneg measurableSet_Ioi fun r (hr : r₀ < r) ↦ ?_
    have hr0 : 0 < r := hr₀_pos.trans hr
    have hsr0 : 0 < s / r := div_pos hs hr0
    have hsr_lt : s / r < δ := (div_lt_iff₀ hr0).mpr (by
      calc s = (s / δ) * δ := (div_mul_cancel₀ s hδ_pos.ne').symm
      _ < r₀ * δ := mul_lt_mul_of_pos_right hsd_lt hδ_pos
      _ < r * δ := mul_lt_mul_of_pos_right hr hδ_pos
      _ = δ * r := mul_comm r δ)
    have hℓ0 : 0 ≤ ℓ (s / r) := div_nonneg (mul_nonneg two_pos.le (hf_nn _
      ⟨sq_pos_of_pos hsr0, pow_le_one₀ hsr0.le (hsr_lt.le.trans hδ_le1)⟩))
      (Real.rpow_nonneg hsr0.le _)
    exact mul_nonneg (mul_nonneg (normalBetaPrimeDensity_nonneg a b r) (Real.rpow_nonneg hr0.le _))
      hℓ0
  have hI_tail_nn : 0 ≤ s ^ (1 - 2 * a) *
      ∫ u in Set.Ioc δ 1, 2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u) :=
    mul_nonneg (Real.rpow_nonneg hs.le _) (setIntegral_nonneg measurableSet_Ioc fun u hu ↦
      mul_nonneg (mul_nonneg two_pos.le (hf_nn (u ^ 2) ⟨sq_pos_of_pos (hδ_pos.trans hu.1),
        pow_le_one₀ (hδ_pos.trans hu.1).le hu.2⟩)) (normalBetaPrimeDensity_nonneg a b _))
  have hint_inv : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Set.Ioc (s / δ) r₀) := by
    have hcont : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Set.Icc (s / δ) r₀) :=
      continuousOn_inv₀.mono fun _ hr ↦
        Set.mem_compl_singleton_iff.mpr (hsd_pos.trans_le hr.1).ne'
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hlog_eq : ∫ r in Set.Ioc (s / δ) r₀, r⁻¹ = Real.log (1 / s) + Real.log (r₀ * δ) := by
    rw [← intervalIntegral.integral_of_le hsd_lt.le, integral_inv_of_pos hsd_pos hr₀_pos]
    have harg : r₀ / (s / δ) = (1 / s) * (r₀ * δ) := by
      field_simp [hs.ne', hδ_pos.ne']
    rw [harg, Real.log_mul (one_div_pos.mpr hs).ne' (mul_pos hr₀_pos hδ_pos).ne']
  have hIoc_lower : (2 * C - η) * (originConst a b - η) * (Real.log (1 / s) + Real.log (r₀ * δ)) ≤
      ∫ r in Set.Ioc (s / δ) r₀, normalBetaPrimeDensity a b r * r ^ (-2 * a) * ℓ (s / r) := by
    rw [← hlog_eq, ← integral_const_mul]
    refine setIntegral_mono_on (hint_inv.const_mul _) hint_r_Ioc measurableSet_Ioc fun r hr ↦ ?_
    have hr0 : 0 < r := hsd_pos.trans hr.1
    have hsr0 : 0 < s / r := div_pos hs hr0
    have hsr_lt : s / r < δ := (div_lt_iff₀ hr0).mpr (by
      calc s = (s / δ) * δ := (div_mul_cancel₀ s hδ_pos.ne').symm
      _ < r * δ := mul_lt_mul_of_pos_right hr.1 hδ_pos
      _ = δ * r := mul_comm r δ)
    have hℓ_ge : 2 * C - η ≤ ℓ (s / r) := by
      have hdist := hbd_ℓ (s / r) ⟨hsr0, hsr_lt.le⟩
      rw [Real.dist_eq] at hdist
      linarith only [(abs_sub_lt_iff.mp hdist).2]
    have hq_ge : originConst a b - η ≤ r ^ (1 - 2 * a) * normalBetaPrimeDensity a b r := by
      have hdist := hbd_q r ⟨hr0, hr.2⟩
      rw [Real.dist_eq] at hdist
      linarith only [(abs_sub_lt_iff.mp hdist).2]
    have hpow_r : r ^ (1 - 2 * a) * r⁻¹ = r ^ (-2 * a) := by
      rw [← Real.rpow_neg_one r, ← Real.rpow_add hr0]
      congr 1
      ring
    have hq_ge' : (originConst a b - η) * r⁻¹ ≤ normalBetaPrimeDensity a b r * r ^ (-2 * a) := by
      have hmul := mul_le_mul_of_nonneg_right hq_ge (inv_nonneg.mpr hr0.le)
      calc
        (originConst a b - η) * r⁻¹
          ≤ (r ^ (1 - 2 * a) * normalBetaPrimeDensity a b r) * r⁻¹ := hmul
        _ = normalBetaPrimeDensity a b r * (r ^ (1 - 2 * a) * r⁻¹) := by ring
        _ = normalBetaPrimeDensity a b r * r ^ (-2 * a) := by rw [hpow_r]
    calc
      (2 * C - η) * (originConst a b - η) * r⁻¹
        = ((originConst a b - η) * r⁻¹) * (2 * C - η) := by ring
      _ ≤ (normalBetaPrimeDensity a b r * r ^ (-2 * a)) * ℓ (s / r) :=
          mul_le_mul hq_ge' hℓ_ge (sub_nonneg.mpr hη_C)
            (mul_nonneg (normalBetaPrimeDensity_nonneg a b r) (Real.rpow_nonneg hr0.le _))
  have hIoc_upper :
      ∫ r in Set.Ioc (s / δ) r₀, normalBetaPrimeDensity a b r * r ^ (-2 * a) * ℓ (s / r) ≤
        (2 * C + η) * (originConst a b + η) * (Real.log (1 / s) + Real.log (r₀ * δ)) := by
    rw [← hlog_eq, ← integral_const_mul]
    refine setIntegral_mono_on hint_r_Ioc (hint_inv.const_mul _) measurableSet_Ioc fun r hr ↦ ?_
    have hr0 : 0 < r := hsd_pos.trans hr.1
    have hsr0 : 0 < s / r := div_pos hs hr0
    have hsr_lt : s / r < δ := (div_lt_iff₀ hr0).mpr (by
      calc s = (s / δ) * δ := (div_mul_cancel₀ s hδ_pos.ne').symm
      _ < r * δ := mul_lt_mul_of_pos_right hr.1 hδ_pos
      _ = δ * r := mul_comm r δ)
    have hℓ_le : ℓ (s / r) ≤ 2 * C + η := by
      have hdist := hbd_ℓ (s / r) ⟨hsr0, hsr_lt.le⟩
      rw [Real.dist_eq] at hdist
      linarith only [(abs_sub_lt_iff.mp hdist).1]
    have hq_le : r ^ (1 - 2 * a) * normalBetaPrimeDensity a b r ≤ originConst a b + η := by
      have hdist := hbd_q r ⟨hr0, hr.2⟩
      rw [Real.dist_eq] at hdist
      linarith only [(abs_sub_lt_iff.mp hdist).1]
    have hpow_r : r ^ (1 - 2 * a) * r⁻¹ = r ^ (-2 * a) := by
      rw [← Real.rpow_neg_one r, ← Real.rpow_add hr0]
      congr 1
      ring
    have hq_le' : normalBetaPrimeDensity a b r * r ^ (-2 * a) ≤ (originConst a b + η) * r⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_right hq_le (inv_nonneg.mpr hr0.le)
      calc
        normalBetaPrimeDensity a b r * r ^ (-2 * a)
          = (r ^ (1 - 2 * a) * normalBetaPrimeDensity a b r) * r⁻¹ := by
            rw [← hpow_r]
            ring
        _ ≤ (originConst a b + η) * r⁻¹ := hmul
    calc
      normalBetaPrimeDensity a b r * r ^ (-2 * a) * ℓ (s / r)
        ≤ ((originConst a b + η) * r⁻¹) * (2 * C + η) :=
          mul_le_mul hq_le' hℓ_le
            (div_nonneg (mul_nonneg two_pos.le (hf_nn _ ⟨sq_pos_of_pos hsr0,
              pow_le_one₀ hsr0.le (hsr_lt.le.trans hδ_le1)⟩)) (Real.rpow_nonneg hsr0.le _))
            (mul_nonneg (by linarith only [hA, hη_pos]) (inv_nonneg.mpr hr0.le))
      _ = (2 * C + η) * (originConst a b + η) * r⁻¹ := by ring
  have hfull_eq : betaAllocationDensity μPhi a b s / (|s| ^ (2 * a - 1) * Real.log (1 / |s|)) =
      (s ^ (1 - 2 * a) * betaAllocationDensity μPhi a b s) / Real.log (1 / s) := by
    rw [abs_of_pos hs]
    have hs_inv : (s ^ (2 * a - 1))⁻¹ = s ^ (1 - 2 * a) := by
      rw [← Real.rpow_neg hs.le]
      congr 1
      ring
    rw [← div_div, div_eq_mul_inv (betaAllocationDensity μPhi a b s), hs_inv, mul_comm]
  have hsplit_all : s ^ (1 - 2 * a) * betaAllocationDensity μPhi a b s =
      (∫ r in Set.Ioc (s / δ) r₀, normalBetaPrimeDensity a b r * r ^ (-2 * a) * ℓ (s / r)) +
        (∫ r in Set.Ioi r₀, normalBetaPrimeDensity a b r * r ^ (-2 * a) * ℓ (s / r)) +
        s ^ (1 - 2 * a) * ∫ u in Set.Ioc δ 1,
          2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u) := by
    rw [betaAllocationDensity_split_sq hμ hf_meas hf_nn ha hb hδ_pos hδ_le1 hs.ne', mul_add,
      hsub.2, hr_split]
  have h_upper : (s ^ (1 - 2 * a) * betaAllocationDensity μPhi a b s) / Real.log (1 / s) ≤
      (2 * C + η) * (originConst a b + η) +
        (M₁ + M₂ + (2 * C + η) * (originConst a b + η) * |Real.log (r₀ * δ)|) /
          Real.log (1 / s) := by
    rw [hsplit_all]
    have hnum_le : (∫ r in Set.Ioc (s / δ) r₀,
          normalBetaPrimeDensity a b r * r ^ (-2 * a) * ℓ (s / r)) +
        (∫ r in Set.Ioi r₀, normalBetaPrimeDensity a b r * r ^ (-2 * a) * ℓ (s / r)) +
        s ^ (1 - 2 * a) * ∫ u in Set.Ioc δ 1,
          2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u) ≤
        (2 * C + η) * (originConst a b + η) * Real.log (1 / s) +
          (M₁ + M₂ + (2 * C + η) * (originConst a b + η) * |Real.log (r₀ * δ)|) := by
      have hlog_le : (2 * C + η) * (originConst a b + η) * Real.log (r₀ * δ) ≤
          (2 * C + η) * (originConst a b + η) * |Real.log (r₀ * δ)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      have hdist := mul_add ((2 * C + η) * (originConst a b + η))
        (Real.log (1 / s)) (Real.log (r₀ * δ))
      linarith only [hdist, hIoc_upper, hr_tail_le, hI_tail, hlog_le]
    calc
      ((∫ r in Set.Ioc (s / δ) r₀, normalBetaPrimeDensity a b r * r ^ (-2 * a) * ℓ (s / r)) +
          (∫ r in Set.Ioi r₀, normalBetaPrimeDensity a b r * r ^ (-2 * a) * ℓ (s / r)) +
          s ^ (1 - 2 * a) * ∫ u in Set.Ioc δ 1,
            2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u)) / Real.log (1 / s)
        ≤ ((2 * C + η) * (originConst a b + η) * Real.log (1 / s) +
            (M₁ + M₂ + (2 * C + η) * (originConst a b + η) * |Real.log (r₀ * δ)|)) /
            Real.log (1 / s) := div_le_div_of_nonneg_right hnum_le hlog_pos.le
      _ = _ := by
          rw [add_div, mul_div_cancel_right₀ _ hlog_pos.ne']
  have h_lower : (2 * C - η) * (originConst a b - η) -
        (M₁ + M₂ + (2 * C + η) * (originConst a b + η) * |Real.log (r₀ * δ)|) /
          Real.log (1 / s) ≤
      (s ^ (1 - 2 * a) * betaAllocationDensity μPhi a b s) / Real.log (1 / s) := by
    rw [hsplit_all]
    have hnum_ge : (2 * C - η) * (originConst a b - η) * Real.log (1 / s) -
          (M₁ + M₂ + (2 * C + η) * (originConst a b + η) * |Real.log (r₀ * δ)|) ≤
        (∫ r in Set.Ioc (s / δ) r₀,
          normalBetaPrimeDensity a b r * r ^ (-2 * a) * ℓ (s / r)) +
        (∫ r in Set.Ioi r₀, normalBetaPrimeDensity a b r * r ^ (-2 * a) * ℓ (s / r)) +
        s ^ (1 - 2 * a) * ∫ u in Set.Ioc δ 1,
          2 * f (u ^ 2) * normalBetaPrimeDensity a b (s / u) := by
      have hP_le : (2 * C - η) * (originConst a b - η) ≤
          (2 * C + η) * (originConst a b + η) :=
        mul_le_mul (by linarith only [hη_pos]) (by linarith only [hη_pos])
          (sub_nonneg.mpr hη_A) (by linarith only [hC, hη_pos])
      have h_mul_abs : (2 * C - η) * (originConst a b - η) * |Real.log (r₀ * δ)| ≤
          (2 * C + η) * (originConst a b + η) * |Real.log (r₀ * δ)| :=
        mul_le_mul_of_nonneg_right hP_le (abs_nonneg _)
      have h_mul_log : -((2 * C - η) * (originConst a b - η) * |Real.log (r₀ * δ)|) ≤
          (2 * C - η) * (originConst a b - η) * Real.log (r₀ * δ) := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_abs_le _)
          (mul_nonneg (sub_nonneg.mpr hη_C) (sub_nonneg.mpr hη_A))
      have hM₁_nn : 0 ≤ M₁ := hI_tail_nn.trans hI_tail
      have hM₂_nn : 0 ≤ M₂ := hr_tail_nn.trans hr_tail_le
      have hdist := mul_add ((2 * C - η) * (originConst a b - η))
        (Real.log (1 / s)) (Real.log (r₀ * δ))
      linarith only [hdist, hIoc_lower, hr_tail_nn, hI_tail_nn, h_mul_abs, h_mul_log,
        hM₁_nn, hM₂_nn]
    calc
      (2 * C - η) * (originConst a b - η) -
          (M₁ + M₂ + (2 * C + η) * (originConst a b + η) * |Real.log (r₀ * δ)|) /
            Real.log (1 / s)
        = ((2 * C - η) * (originConst a b - η) * Real.log (1 / s) -
            (M₁ + M₂ + (2 * C + η) * (originConst a b + η) * |Real.log (r₀ * δ)|)) /
            Real.log (1 / s) := by
          rw [sub_div, mul_div_cancel_right₀ _ hlog_pos.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hnum_ge hlog_pos.le
  have hbound_eta : η * (2 * C + originConst a b + 1) ≤ ε / 4 := by
    have h1 : η ≤ ε / (4 * (2 * C + originConst a b + 1)) := min_le_right _ _
    have hpos : 0 < 2 * C + originConst a b + 1 := by linarith only [hC, hA]
    calc
      η * (2 * C + originConst a b + 1)
        ≤ (ε / (4 * (2 * C + originConst a b + 1))) * (2 * C + originConst a b + 1) :=
          mul_le_mul_of_nonneg_right h1 hpos.le
      _ = ε / 4 := by field_simp [hpos.ne']
  have hη_quad1 : (2 * C + η) * (originConst a b + η) - 2 * C * originConst a b < ε / 2 := by
    have hexp : (2 * C + η) * (originConst a b + η) - 2 * C * originConst a b =
        η * (2 * C + originConst a b + η) := by ring
    have h1 : η * (2 * C + originConst a b + η) ≤ η * (2 * C + originConst a b + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hη_le1]) hη_pos.le
    rw [hexp]
    linarith only [h1, hbound_eta, hε]
  have hη_quad2 : 2 * C * originConst a b - (2 * C - η) * (originConst a b - η) < ε / 2 := by
    have hexp : 2 * C * originConst a b - (2 * C - η) * (originConst a b - η) =
        η * (2 * C + originConst a b - η) := by ring
    have h1 : η * (2 * C + originConst a b - η) ≤ η * (2 * C + originConst a b + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hη_pos]) hη_pos.le
    rw [hexp]
    linarith only [h1, hbound_eta, hε]
  rw [Real.dist_eq, abs_lt, hfull_eq]
  constructor <;> linarith only [h_upper, h_lower, h_err, hη_quad1, hη_quad2]

end RegularBoundaryOrigin

section LogisticNormalAsymptotics

/-- All negative coordinate moments of the unconstrained logistic-normal prior are finite
(`lem:neg-moments`). -/
theorem integrable_eval_rpow_neg_map_softmax {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {c : ℝ} (hc : 0 < c)
    (i : ι) :
    Integrable (fun φ : EuclideanSpace ℝ ι ↦ (φ i) ^ (-c))
      ((multivariateGaussian μ S).map softmax) := by
  have hm : Measurable (fun φ : EuclideanSpace ℝ ι ↦ (φ i) ^ (-c)) := by fun_prop
  rw [integrable_map_measure hm.aestronglyMeasurable measurable_softmax.aemeasurable]
  have hcoord : ∀ r : ι, Integrable (fun η : EuclideanSpace ℝ ι ↦ Real.exp (c * (η r - η i)))
      (multivariateGaussian μ S) := by
    intro r
    let θ : EuclideanSpace ℝ ι := EuclideanSpace.single r 1 - EuclideanSpace.single i 1
    have hinner : (fun η : EuclideanSpace ℝ ι ↦ Real.exp (c * (η r - η i))) =
        fun η ↦ Real.exp (c * ⟪θ, η⟫) := by
      ext η
      simp only [θ, inner_sub_left, EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [hinner]
    have hm_exp : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (c * x))
        ((multivariateGaussian μ S).map (fun η ↦ ⟪θ, η⟫)) :=
      (by fun_prop : Measurable fun x : ℝ ↦ Real.exp (c * x)).aestronglyMeasurable
    have hm_in : AEMeasurable (fun η : EuclideanSpace ℝ ι ↦ ⟪θ, η⟫)
        (multivariateGaussian μ S) :=
      (continuous_const.inner continuous_id).measurable.aemeasurable
    have hmap : Integrable (fun x : ℝ ↦ Real.exp (c * x))
        ((multivariateGaussian μ S).map (fun η ↦ ⟪θ, η⟫)) := by
      rw [TauCeti.Probability.map_inner_multivariateGaussian μ θ hS]
      exact integrable_exp_mul_gaussianReal c
    exact (integrable_map_measure hm_exp hm_in).mp hmap
  have hsum_int : Integrable (fun η : EuclideanSpace ℝ ι ↦
      (Fintype.card ι : ℝ) ^ c * ∑ r : ι, Real.exp (c * (η r - η i)))
      (multivariateGaussian μ S) :=
    (integrable_finsetSum Finset.univ fun r _ ↦ hcoord r).const_mul _
  refine hsum_int.mono' (hm.comp measurable_softmax).aestronglyMeasurable (ae_of_all _ fun η ↦ ?_)
  dsimp only [Function.comp_apply]
  have hpos : 0 < softmax η i := softmax_pos η i
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  have hexp_eq : (softmax η i) ^ (-c) = (∑ r : ι, Real.exp (η r - η i)) ^ c := by
    rw [Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le, softmax_apply, inv_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.exp_sub]
  rw [hexp_eq]
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_max_image Finset.univ
    (fun r : ι ↦ Real.exp (η r - η i)) ⟨i, Finset.mem_univ i⟩
  have hsum_le : ∑ r : ι, Real.exp (η r - η i) ≤
      (Fintype.card ι : ℝ) * Real.exp (η r₀ - η i) := by
    calc
      ∑ r : ι, Real.exp (η r - η i) ≤ ∑ _ : ι, Real.exp (η r₀ - η i) :=
        Finset.sum_le_sum fun r _ ↦ hr₀ r (Finset.mem_univ r)
      _ = (Fintype.card ι : ℝ) * Real.exp (η r₀ - η i) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    (∑ r : ι, Real.exp (η r - η i)) ^ c
      ≤ ((Fintype.card ι : ℝ) * Real.exp (η r₀ - η i)) ^ c :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun r _ ↦ (Real.exp_pos _).le) hsum_le hc.le
    _ = (Fintype.card ι : ℝ) ^ c * Real.exp (c * (η r₀ - η i)) := by
        rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm _ c]
    _ ≤ (Fintype.card ι : ℝ) ^ c * ∑ r : ι, Real.exp (c * (η r - η i)) :=
        mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (fun r _ ↦ (Real.exp_pos (c * (η r - η i))).le) (Finset.mem_univ r₀))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- All negative coordinate moments of `smoothedLogisticNormalPrior` are finite
(`lem:neg-moments`). -/
theorem integrable_eval_rpow_neg_smoothedLogisticNormalPrior {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (E : Set (EuclideanSpace ℝ ι)) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) (i : ι) :
    Integrable (fun φ : EuclideanSpace ℝ ι ↦ (φ i) ^ (-c))
      (smoothedLogisticNormalPrior μ S E lam) := by
  have hm : Measurable (fun φ : EuclideanSpace ℝ ι ↦ (φ i) ^ (-c)) := by fun_prop
  have hg_int := integrable_eval_rpow_neg_map_softmax μ hS hc i
  rw [integrable_map_measure hm.aestronglyMeasurable measurable_softmax.aemeasurable] at hg_int
  rw [smoothedLogisticNormalPrior_eq,
    integrable_map_measure hm.aestronglyMeasurable measurable_softmax.aemeasurable,
    smoothedGaussianPrior_eq, proxConstrainedMeasure_eq]
  have hZ := proxNormConst_pos_and_le_one (multivariateGaussian μ S) E hlam
  have hinv_ne : (ENNReal.ofReal (proxNormConst (multivariateGaussian μ S) E lam))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hZ.1).ne'
  refine Integrable.smul_measure ?_ hinv_ne
  rw [TauCeti.Probability.integrable_withDensity_ofReal_iff
    (continuous_proxWeight E lam).measurable.aemeasurable
    (ae_of_all _ fun η ↦ (proxWeight_pos_and_le_one E hlam η).1.le)]
  refine hg_int.mono'
    ((continuous_proxWeight E lam).measurable.aestronglyMeasurable.smul
      (hm.comp measurable_softmax).aestronglyMeasurable) (ae_of_all _ fun η ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (proxWeight_pos_and_le_one E hlam η).1.le
    (Real.rpow_nonneg (softmax_pos η i).le _))]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (softmax_pos η i).le _)
    (proxWeight_pos_and_le_one E hlam η).2

/-- Tail and origin asymptotics for the marginal density of a coefficient under
`smoothedLogisticNormalPrior` (`cor:marginal-ln`). -/
theorem marginal_smoothedLogisticNormalPrior_asymptotics {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (E : Set (EuclideanSpace ℝ ι)) {lam a b : ℝ} (hlam : 0 < lam) (ha : 0 < a) (hb : 0 < b)
    (i : ι) :
    let μPhi := (smoothedLogisticNormalPrior μ S E lam).map (fun φ : EuclideanSpace ℝ ι ↦ φ i)
    Tendsto (fun s ↦ |s| ^ (2 * b + 1) * betaAllocationDensity μPhi a b s)
      (comap abs atTop)
      (nhds (tailConst a b * ∫ φ, (φ i) ^ b ∂(smoothedLogisticNormalPrior μ S E lam))) ∧
      (a < 1 / 2 →
        Tendsto (fun s ↦ |s| ^ (1 - 2 * a) * betaAllocationDensity μPhi a b s)
          (nhdsWithin 0 ({0}ᶜ))
          (nhds (originConst a b * ∫ φ, (φ i) ^ (-a) ∂(smoothedLogisticNormalPrior μ S E lam))) ∧
        Tendsto (betaAllocationDensity μPhi a b) (nhdsWithin 0 ({0}ᶜ)) atTop) := by
  intro μPhi
  let hP : IsProbabilityMeasure (smoothedLogisticNormalPrior μ S E lam) :=
    isProbabilityMeasure_smoothedLogisticNormalPrior μ S E hlam
  have heval : Measurable (fun φ : EuclideanSpace ℝ ι ↦ φ i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  let hμPhi : IsProbabilityMeasure μPhi :=
    (Measure.isProbabilityMeasure_map_iff heval.aemeasurable).mpr hP
  have hsupp : ∀ᵐ φ ∂μPhi, φ ∈ Set.Ioc (0 : ℝ) 1 :=
    ae_mem_Ioc_map_eval_smoothedLogisticNormalPrior μ S E lam i
  have hmom : ∀ q : ℝ,
      ∫ φ, φ ^ q ∂μPhi = ∫ φ, (φ i) ^ q ∂(smoothedLogisticNormalPrior μ S E lam) := fun q ↦
    integral_map heval.aemeasurable
      (by fun_prop : Measurable fun x : ℝ ↦ x ^ q).aestronglyMeasurable
  refine ⟨?_, fun ha_half ↦ ?_⟩
  · simpa only [hmom b] using tendsto_rpow_mul_betaAllocationDensity_tail hsupp ha hb
  · have hint_a : Integrable (fun φ : ℝ ↦ φ ^ (-a)) μPhi := by
      rw [integrable_map_measure
        (by fun_prop : Measurable fun x : ℝ ↦ x ^ (-a)).aestronglyMeasurable heval.aemeasurable]
      exact integrable_eval_rpow_neg_smoothedLogisticNormalPrior μ hS E hlam ha i
    have h_orig : Tendsto (fun s ↦ |s| ^ (1 - 2 * a) * betaAllocationDensity μPhi a b s)
        (nhdsWithin 0 ({0}ᶜ))
        (nhds (originConst a b * ∫ φ, (φ i) ^ (-a) ∂(smoothedLogisticNormalPrior μ S E lam))) := by
      simpa only [hmom (-a)] using
        tendsto_rpow_mul_betaAllocationDensity_origin_of_integrable hsupp ha ha_half hb hint_a
    have h_int_ge_one : 1 ≤ ∫ φ, φ ^ (-a) ∂μPhi := by
      have h1 : (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂μPhi := by simp
      rw [h1]
      refine integral_mono_ae (integrable_const 1) hint_a ?_
      filter_upwards [hsupp] with φ hφ
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hφ.1 hφ.2 (by linarith)
    have hL_pos :
        0 < originConst a b * ∫ φ, (φ i) ^ (-a) ∂(smoothedLogisticNormalPrior μ S E lam) :=
      mul_pos (originConst_pos ha ha_half hb) (by linarith [hmom (-a)])
    have hpow_atTop : Tendsto (fun s : ℝ ↦ |s| ^ (2 * a - 1)) (nhdsWithin 0 ({0}ᶜ)) atTop := by
      have hpos_pow : Tendsto (fun s : ℝ ↦ |s| ^ (1 - 2 * a)) (nhdsWithin 0 ({0}ᶜ))
          (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall fun s (hs : s ≠ 0) ↦
          Real.rpow_pos_of_pos (abs_pos.mpr hs) _⟩
        have hcont : Continuous (fun s : ℝ ↦ |s| ^ (1 - 2 * a)) :=
          continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
        simpa [Real.zero_rpow (by linarith : 1 - 2 * a ≠ 0)] using
          (hcont.continuousAt.tendsto : Tendsto _ (nhds (0 : ℝ)) (nhds _)).mono_left
            nhdsWithin_le_nhds
      have hinv := tendsto_inv_nhdsGT_zero.comp hpos_pow
      refine hinv.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with s (hs : s ≠ 0)
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_neg (abs_nonneg s)]
      congr 1
      ring
    have hdiv_atTop := h_orig.pos_mul_atTop hL_pos hpow_atTop
    refine ⟨h_orig, hdiv_atTop.congr' ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with s (hs : s ≠ 0)
    have hcancel : |s| ^ (1 - 2 * a) * |s| ^ (2 * a - 1) = 1 := by
      rw [← Real.rpow_add (abs_pos.mpr hs),
        show 1 - 2 * a + (2 * a - 1) = 0 by ring, Real.rpow_zero]
    calc
      (|s| ^ (1 - 2 * a) * betaAllocationDensity μPhi a b s) * |s| ^ (2 * a - 1)
        = (|s| ^ (1 - 2 * a) * |s| ^ (2 * a - 1)) * betaAllocationDensity μPhi a b s := by ring
      _ = betaAllocationDensity μPhi a b s := by rw [hcancel, one_mul]

/-- No probability measure having all finite negative moments can admit a density on `(0, 1]`
with polynomial boundary behavior `f(\phi) ~ C \phi^{\alpha - 1}` as `\phi ↓ 0`
(Section 4.1). -/
theorem not_tendsto_density_rpow_of_forall_integrable_rpow_neg {μPhi : Measure ℝ}
    (hall : ∀ c : ℝ, 0 < c → Integrable (fun φ : ℝ ↦ φ ^ (-c)) μPhi)
    {f : ℝ → ℝ}
    (hμ : μPhi = volume.withDensity
      (fun φ ↦ ENNReal.ofReal (if φ ∈ Set.Ioc (0 : ℝ) 1 then f φ else 0)))
    {α C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hlim : Tendsto (fun φ : ℝ ↦ f φ / φ ^ (α - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds C)) :
    False := by
  obtain ⟨δ, hδ_pos, hδ_half, hbound⟩ :=
    exists_Ioc_of_eventually_nhdsGT (hlim (Ioi_mem_nhds (half_lt_self hC)))
  have hδ_le1 : δ ≤ 1 := hδ_half.trans (by norm_num)
  let I : ℕ → Set ℝ := fun n ↦ Set.Ioo (δ / 2 ^ (n + 1)) (δ / 2 ^ n)
  have hI_meas : ∀ n : ℕ, MeasurableSet (I n) := fun _ ↦ measurableSet_Ioo
  have hI_disj : Pairwise (fun m n ↦ Disjoint (I m) (I n)) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    rw [Set.disjoint_left]
    intro x hxm hxn
    have hpow_le : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n :=
      pow_le_pow_right₀ one_le_two hlt
    have hdiv_le : δ / 2 ^ n ≤ δ / 2 ^ (m + 1) :=
      div_le_div_of_nonneg_left hδ_pos.le (by positivity) hpow_le
    linarith [hxm.1, hxn.2]
  have hfin : ∫⁻ φ : ℝ, ‖φ ^ (-α)‖ₑ ∂μPhi < ⊤ := (hall α hα).hasFiniteIntegral
  let c₀ : ℝ≥0∞ := ENNReal.ofReal ((C / 4) * min (2 ^ (1 - α)) 1)
  have hc₀_pos : 0 < c₀ :=
    ENNReal.ofReal_pos.mpr (mul_pos (by linarith) (lt_min (Real.rpow_pos_of_pos two_pos _) one_pos))
  have h_lower_n : ∀ n : ℕ, c₀ ≤ ∫⁻ φ in I n, ‖φ ^ (-α)‖ₑ ∂μPhi := by
    intro n
    let aₙ : ℝ := δ / 2 ^ (n + 1)
    let bₙ : ℝ := δ / 2 ^ n
    have haₙ : 0 < aₙ := div_pos hδ_pos (by positivity)
    have hbₙ : 0 < bₙ := div_pos hδ_pos (by positivity)
    have hμ_ge : ENNReal.ofReal ((C / 2) * aₙ * (min (2 ^ (1 - α)) 1 * bₙ ^ (α - 1))) ≤
        μPhi (I n) := by
      rw [hμ, withDensity_apply _ (hI_meas n)]
      have hconst_le : ∫⁻ _ in I n,
          ENNReal.ofReal ((C / 2) * (min (2 ^ (1 - α)) 1 * bₙ ^ (α - 1))) ∂volume ≤
          ∫⁻ φ in I n, ENNReal.ofReal (if φ ∈ Set.Ioc (0 : ℝ) 1 then f φ else 0) ∂volume := by
        refine setLIntegral_mono' (hI_meas n) fun φ hφ ↦ ENNReal.ofReal_le_ofReal ?_
        have hφ_pos : 0 < φ := haₙ.trans hφ.1
        have hφ_le_δ : φ ≤ δ :=
          hφ.2.le.trans (div_le_self hδ_pos.le (one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2)))
        have hφ_Ioc : φ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hφ_pos, hφ_le_δ.trans hδ_le1⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hφ_Ioc h]
        have hratio : C / 2 < f φ / φ ^ (α - 1) := hbound φ ⟨hφ_pos, hφ_le_δ⟩
        have hf_ge : (C / 2) * φ ^ (α - 1) ≤ f φ :=
          (lt_div_iff₀ (Real.rpow_pos_of_pos hφ_pos _)).mp hratio |>.le
        have hpow_ge : min (2 ^ (1 - α)) 1 * bₙ ^ (α - 1) ≤ φ ^ (α - 1) := by
          rcases le_or_gt 0 (α - 1) with hα1 | hα1
          · have ha_le : aₙ ^ (α - 1) ≤ φ ^ (α - 1) :=
              Real.rpow_le_rpow haₙ.le hφ.1.le hα1
            have ha_eq : aₙ ^ (α - 1) = 2 ^ (1 - α) * bₙ ^ (α - 1) := by
              have hab : aₙ = 2⁻¹ * bₙ := by
                dsimp only [aₙ, bₙ]
                rw [pow_succ]
                ring
              rw [hab, Real.mul_rpow (by positivity) hbₙ.le, Real.inv_rpow two_pos.le,
                ← Real.rpow_neg two_pos.le, neg_sub]
            rw [ha_eq] at ha_le
            exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
              (Real.rpow_nonneg hbₙ.le _)).trans ha_le
          · have hb_le : bₙ ^ (α - 1) ≤ φ ^ (α - 1) :=
              Real.rpow_le_rpow_of_nonpos hφ_pos hφ.2.le hα1.le
            exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
              (Real.rpow_nonneg hbₙ.le _)).trans (by simpa using hb_le)
        exact (mul_le_mul_of_nonneg_left hpow_ge (by linarith)).trans hf_ge
      refine le_trans ?_ hconst_le
      rw [setLIntegral_const, Real.volume_Ioo]
      have hlen : bₙ - aₙ = aₙ := by
        dsimp only [aₙ, bₙ]
        rw [pow_succ]
        ring
      rw [hlen, ← ENNReal.ofReal_mul (by positivity)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    have h_int_ge : ENNReal.ofReal (bₙ ^ (-α)) * μPhi (I n) ≤
        ∫⁻ φ in I n, ‖φ ^ (-α)‖ₑ ∂μPhi := by
      rw [← setLIntegral_const (I n) (ENNReal.ofReal (bₙ ^ (-α)))]
      refine setLIntegral_mono' (hI_meas n) fun φ hφ ↦ ?_
      have hφ_pos : 0 < φ := haₙ.trans hφ.1
      have hle : bₙ ^ (-α) ≤ φ ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hφ_pos hφ.2.le (by linarith)
      rw [Real.eNorm_of_nonneg (Real.rpow_nonneg hφ_pos.le _)]
      exact ENNReal.ofReal_le_ofReal hle
    have hprod_eq : ENNReal.ofReal (bₙ ^ (-α)) *
        ENNReal.ofReal ((C / 2) * aₙ * (min (2 ^ (1 - α)) 1 * bₙ ^ (α - 1))) = c₀ := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hbₙ.le _)]
      congr 1
      have hab : aₙ = bₙ / 2 := by
        dsimp only [aₙ, bₙ]
        rw [pow_succ]
        ring
      have hpow_b : bₙ ^ (-α) * bₙ ^ (α - 1) * bₙ = 1 := by
        nth_rw 3 [← Real.rpow_one bₙ]
        rw [← Real.rpow_add hbₙ, ← Real.rpow_add hbₙ,
          show -α + (α - 1) + 1 = 0 by ring, Real.rpow_zero]
      rw [hab]
      calc
        bₙ ^ (-α) * ((C / 2) * (bₙ / 2) * (min (2 ^ (1 - α)) 1 * bₙ ^ (α - 1)))
          = ((C / 4) * min (2 ^ (1 - α)) 1) * (bₙ ^ (-α) * bₙ ^ (α - 1) * bₙ) := by ring
        _ = (C / 4) * min (2 ^ (1 - α)) 1 := by rw [hpow_b, mul_one]
    calc
      c₀ = ENNReal.ofReal (bₙ ^ (-α)) *
            ENNReal.ofReal ((C / 2) * aₙ * (min (2 ^ (1 - α)) 1 * bₙ ^ (α - 1))) := hprod_eq.symm
      _ ≤ ENNReal.ofReal (bₙ ^ (-α)) * μPhi (I n) := by gcongr
      _ ≤ ∫⁻ φ in I n, ‖φ ^ (-α)‖ₑ ∂μPhi := h_int_ge
  have hsum_top : (∑' _ : ℕ, c₀) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hc₀_pos.ne'
  have hle_total : (∑' n : ℕ, c₀) ≤ ∫⁻ φ : ℝ, ‖φ ^ (-α)‖ₑ ∂μPhi := by
    calc
      (∑' n : ℕ, c₀) ≤ ∑' n : ℕ, ∫⁻ φ in I n, ‖φ ^ (-α)‖ₑ ∂μPhi :=
        tsum_le_tsum h_lower_n
      _ = ∫⁻ φ in ⋃ n : ℕ, I n, ‖φ ^ (-α)‖ₑ ∂μPhi :=
        (lintegral_iUnion hI_meas hI_disj _).symm
      _ ≤ ∫⁻ φ : ℝ, ‖φ ^ (-α)‖ₑ ∂μPhi := setLIntegral_le_lintegral _ _
  rw [hsum_top] at hle_total
  exact hfin.ne (top_unique hle_total)

/-- Coordinate marginals of `smoothedLogisticNormalPrior` cannot possess a density on `(0, 1]`
with polynomial boundary behavior `f(\phi) ~ C \phi^{\alpha - 1}` as `\phi ↓ 0` for any
`\alpha > 0` (Section 4.1). -/
theorem not_tendsto_density_rpow_smoothedLogisticNormalPrior {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (E : Set (EuclideanSpace ℝ ι)) {lam : ℝ} (hlam : 0 < lam) (i : ι)
    {f : ℝ → ℝ}
    (hμ : (smoothedLogisticNormalPrior μ S E lam).map (fun φ : EuclideanSpace ℝ ι ↦ φ i) =
      volume.withDensity
        (fun φ ↦ ENNReal.ofReal (if φ ∈ Set.Ioc (0 : ℝ) 1 then f φ else 0)))
    {α C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hlim : Tendsto (fun φ : ℝ ↦ f φ / φ ^ (α - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds C)) :
    False := by
  have heval : Measurable (fun φ : EuclideanSpace ℝ ι ↦ φ i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  refine not_tendsto_density_rpow_of_forall_integrable_rpow_neg
    (fun c hc ↦ ?_) hμ hα hC hlim
  rw [integrable_map_measure (by fun_prop : Measurable fun x : ℝ ↦ x ^ (-c)).aestronglyMeasurable
    heval.aemeasurable]
  exact integrable_eval_rpow_neg_smoothedLogisticNormalPrior μ hS E hlam hc i

end LogisticNormalAsymptotics

end Papers.arxiv_2610_38879
