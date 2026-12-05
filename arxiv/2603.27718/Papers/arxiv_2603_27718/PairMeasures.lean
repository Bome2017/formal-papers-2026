module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2603_27718.Defs
public import Papers.arxiv_2603_27718.WeibullPseudoTrue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.WithDensity
import Papers.arxiv_2603_27718.WeibullLocalPower
import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.BetaPrime.Basic
import TauCeti.Probability.Distributions.BetaPrime.Gamma
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Shared Bivariate Pair Measures and Proportional Exponential Model

This module formalizes shared bivariate density, product-Gamma, and shear change-of-variables
helpers (`IsJointDensity`, `pairLaw`, `pairLaw_prod_gamma`, `shear_stat_integral_change`)
together with the proportional exponential matched-pair model (Section 2.3 `exIntro`, lines
183–211, `gamma2lambda` lines 188–190 via `gammaPDFReal_two`, `eqBC2020` lines 207–209; Section
6.1 `exIntroCont`, lines 506–520, `eqEquiv` line 509, `eqDistExpMult` line 515;
`inducedRepl20261115.tex`), including `isNuisanceFreeTransform_propExp`,
`propExp_integral_stat_change_bdd`, `propExp_identifiable_param`, and finite-sample ratio MLE
consistency `tendstoInMeasure_ratioMLE_propExp`, from H. S. Battey and N. Reid, *Induced
replication and the assessment of models* (`arXiv:2603.27718v3`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

/-! ### Shared bivariate density and product-Gamma helpers -/

/-- Any joint probability density `g : ℝ × ℝ → ℝ` is Lebesgue integrable on `ℝ × ℝ`. -/
theorem integrable_of_isJointDensity {g : ℝ × ℝ → ℝ} (hg : IsJointDensity g) :
    Integrable g volume := by
  rw [isJointDensity_iff] at hg; by_contra hni; linarith [integral_undef hni, hg.2.2]

/-- The bivariate measure `pairLaw g` associated with a joint density is a probability measure. -/
theorem isProbabilityMeasure_pairLaw {g : ℝ × ℝ → ℝ} (hg : IsJointDensity g) :
    IsProbabilityMeasure (pairLaw g) := by
  have hg_int := integrable_of_isJointDensity hg; rw [isJointDensity_iff] at hg
  exact ⟨by rw [pairLaw_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg.2.1), hg.2.2,
    ENNReal.ofReal_one]⟩

/-- Real probability `(pairLaw g).real E` expressed as an indicator integral against `g`. -/
theorem pairLaw_real_eq_integral_indicator {g : ℝ × ℝ → ℝ} (hg : IsJointDensity g)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    (pairLaw g).real E = ∫ y, E.indicator (fun _ ↦ (1 : ℝ)) y * g y := by
  have hg_int := integrable_of_isJointDensity hg; rw [isJointDensity_iff] at hg
  rw [Measure.real, pairLaw_def, withDensity_apply _ hE,
    ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (Eventually.of_forall hg.2.1),
    ENNReal.toReal_ofReal (setIntegral_nonneg hE fun y _ ↦ hg.2.1 y), ← integral_indicator hE]
  congr 1 with y; by_cases hy : y ∈ E <;> simp [hy]

private theorem prod_gamma_density_ae_eq {a₁ r₁ a₂ r₂ : ℝ} (ha₁ : 0 < a₁) (hr₁ : 0 < r₁)
    (ha₂ : 0 < a₂) (hr₂ : 0 < r₂) :
    (fun y : ℝ × ℝ ↦
      if 0 < y.1 ∧ 0 < y.2 then gammaPDFReal a₁ r₁ y.1 * gammaPDFReal a₂ r₂ y.2 else 0) =ᵐ[volume]
    (fun y : ℝ × ℝ ↦ gammaPDFReal a₁ r₁ y.1 * gammaPDFReal a₂ r₂ y.2) := by
  have hprod : (volume : Measure (ℝ × ℝ))
      ({y : ℝ × ℝ | y.1 = 0} ∪ {y : ℝ × ℝ | y.2 = 0}) = 0 := by
    refine measure_union_null ?_ ?_
    · rw [show {y : ℝ × ℝ | y.1 = 0} = ({0} : Set ℝ) ×ˢ univ by ext; simp]
      change (volume.prod volume) (({0} : Set ℝ) ×ˢ univ) = 0; simp [Measure.prod_prod]
    · rw [show {y : ℝ × ℝ | y.2 = 0} = univ ×ˢ ({0} : Set ℝ) by ext; simp]
      change (volume.prod volume) (univ ×ˢ ({0} : Set ℝ)) = 0; simp [Measure.prod_prod]
  filter_upwards [compl_mem_ae_iff.mpr hprod] with y hy
  simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or] at hy
  by_cases hpos : 0 < y.1 ∧ 0 < y.2
  · simp [hpos]
  · simp only [hpos, ↓reduceIte]; rcases not_and_or.mp hpos with h₁ | h₂
    · have h0 := gammaPDF_of_neg (a := a₁) (r := r₁) (lt_of_le_of_ne (not_lt.mp h₁) hy.1)
      rw [gammaPDF, ENNReal.ofReal_eq_zero] at h0
      simp [le_antisymm h0 (gammaPDFReal_nonneg ha₁ hr₁ y.1)]
    · have h0 := gammaPDF_of_neg (a := a₂) (r := r₂) (lt_of_le_of_ne (not_lt.mp h₂) hy.2)
      rw [gammaPDF, ENNReal.ofReal_eq_zero] at h0
      simp [le_antisymm h0 (gammaPDFReal_nonneg ha₂ hr₂ y.2)]

/-- `pairLaw` of the truncated product Gamma density equals `(gammaMeasure a₁ r₁).prod`
`(gammaMeasure a₂ r₂)`. -/
theorem pairLaw_prod_gamma {a₁ r₁ a₂ r₂ : ℝ} (ha₁ : 0 < a₁) (hr₁ : 0 < r₁)
    (ha₂ : 0 < a₂) (hr₂ : 0 < r₂) :
    pairLaw (fun y : ℝ × ℝ ↦
      if 0 < y.1 ∧ 0 < y.2 then gammaPDFReal a₁ r₁ y.1 * gammaPDFReal a₂ r₂ y.2 else 0) =
      (gammaMeasure a₁ r₁).prod (gammaMeasure a₂ r₂) := by
  rw [pairLaw_def, gammaMeasure_eq_withDensity_ofReal a₁ r₁,
    gammaMeasure_eq_withDensity_ofReal a₂ r₂,
    prod_withDensity ((measurable_gammaPDFReal a₁ r₁).ennreal_ofReal)
      ((measurable_gammaPDFReal a₂ r₂).ennreal_ofReal)]
  change volume.withDensity _ = (volume : Measure (ℝ × ℝ)).withDensity _
  refine withDensity_congr_ae ?_
  filter_upwards [prod_gamma_density_ae_eq ha₁ hr₁ ha₂ hr₂] with y hy
  rw [hy, ENNReal.ofReal_mul (gammaPDFReal_nonneg ha₁ hr₁ y.1)]

private theorem integral_gammaPDFReal_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x, gammaPDFReal a r x = 1 := by
  have hlint : ∫⁻ x, ENNReal.ofReal (gammaPDFReal a r x) = 1 := lintegral_gammaPDF_eq_one ha hr
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gammaPDFReal ha hr)
    (Eventually.of_forall (gammaPDFReal_nonneg ha hr))] at hlint
  simpa [ENNReal.toReal_ofReal (integral_nonneg (gammaPDFReal_nonneg ha hr))] using
    congrArg ENNReal.toReal hlint

/-- Product Gamma densities supported on `(0, ∞) × (0, ∞)` satisfy `IsSupportedJointDensity`. -/
theorem isSupportedJointDensity_prod_gamma {a₁ r₁ a₂ r₂ : ℝ} (ha₁ : 0 < a₁) (hr₁ : 0 < r₁)
    (ha₂ : 0 < a₂) (hr₂ : 0 < r₂) :
    IsSupportedJointDensity (Ioi 0 ×ˢ Ioi 0) (fun y : ℝ × ℝ ↦
      if 0 < y.1 ∧ 0 < y.2 then gammaPDFReal a₁ r₁ y.1 * gammaPDFReal a₂ r₂ y.2 else 0) := by
  rw [isSupportedJointDensity_iff, isJointDensity_iff]
  refine ⟨⟨Measurable.ite (measurableSet_Ioi.prod measurableSet_Ioi)
      (((measurable_gammaPDFReal a₁ r₁).comp measurable_fst).mul
        ((measurable_gammaPDFReal a₂ r₂).comp measurable_snd)) measurable_const, ?_, ?_⟩,
    fun y hy ↦ by simp only [mem_prod, mem_Ioi] at hy; simp [hy]⟩
  · intro y; split_ifs
    · exact mul_nonneg (gammaPDFReal_nonneg ha₁ hr₁ y.1) (gammaPDFReal_nonneg ha₂ hr₂ y.2)
    · exact le_rfl
  · rw [integral_congr_ae (prod_gamma_density_ae_eq ha₁ hr₁ ha₂ hr₂)]
    change ∫ y : ℝ × ℝ, gammaPDFReal a₁ r₁ y.1 * gammaPDFReal a₂ r₂ y.2 ∂(volume.prod volume) = 1
    rw [integral_prod_mul, integral_gammaPDFReal_eq_one ha₁ hr₁,
      integral_gammaPDFReal_eq_one ha₂ hr₂, mul_one]

private def shearStatEquiv (c : ℝ) : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toEquiv :=
    { toFun := fun p ↦ (p.1, p.2 - c * p.1)
      invFun := fun y ↦ (y.1, y.2 + c * y.1)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun y ↦ by ext <;> simp }
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

private theorem measurePreserving_shearStatEquiv (c : ℝ) :
    MeasurePreserving (shearStatEquiv c) (volume.prod volume) (volume.prod volume) :=
  (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := fun y₁ sv ↦ sv - c * y₁)
    (by fun_prop) (Eventually.of_forall fun y₁ ↦ by
      simpa [sub_eq_add_neg] using map_add_right_eq_self (volume : Measure ℝ) (-(c * y₁)))

/-- Shear change-of-variables formula `(y₁, y₂) ↦ (y₁, y₂ + c * y₁)` on `(0, ∞) × (0, ∞)`. -/
theorem shear_stat_integral_change {c : ℝ} (hc : 0 < c) {g : ℝ × ℝ → ℝ}
    (hg : IsSupportedJointDensity (Ioi 0 ×ˢ Ioi 0) g) {h : ℝ × ℝ → ℝ}
    (hint : Integrable (fun y : ℝ × ℝ ↦ h (y.1, y.2 + c * y.1) * g y) volume) :
    ∫ y, h (y.1, y.2 + c * y.1) * g y =
      ∫ sv in Ioi 0, ∫ y₁ in Ioo 0 (sv / c), h (y₁, sv) * g (y₁, sv - c * y₁) := by
  let e := shearStatEquiv c; have hmp := measurePreserving_shearStatEquiv c
  let F : ℝ × ℝ → ℝ := fun y ↦ h (y.1, y.2 + c * y.1) * g y
  have hg_supp := ((isSupportedJointDensity_iff _ _).mp hg).2
  have hint_comp : Integrable (F ∘ e) (volume.prod volume) := by
    change Integrable F (volume.prod volume) at hint
    rw [← hmp.map_eq] at hint; exact e.measurableEmbedding.integrable_map_iff.mp hint
  change ∫ y, F y ∂(volume.prod volume) = _; rw [← hmp.integral_comp' F]
  change ∫ p, (F ∘ e) p ∂(volume.prod volume) = _; rw [integral_prod_symm (F ∘ e) hint_comp]
  simp_rw [show ∀ sv y₁, (F ∘ e) (y₁, sv) = h (y₁, sv) * g (y₁, sv - c * y₁) from fun _ _ ↦ by
    simp [F, e, shearStatEquiv]]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) fun sv hsv ↦
    integral_eq_zero_of_ae (Eventually.of_forall fun y₁ ↦ by
      have hnot : (y₁, sv - c * y₁) ∉ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := fun hm ↦
        hsv (mem_Ioi.mpr (by nlinarith [mem_Ioi.mp hm.1, mem_Ioi.mp hm.2]))
      simp [hg_supp _ hnot])]
  refine setIntegral_congr_fun measurableSet_Ioi fun sv _ ↦ ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 (sv / c)) fun y₁ hy₁ ↦ by
    have hnot : (y₁, sv - c * y₁) ∉ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := fun hm ↦
      hy₁ ⟨hm.1, (lt_div_iff₀ hc).mpr (by linarith [mem_Ioi.mp hm.2, mul_comm c y₁])⟩
    simp [hg_supp _ hnot]]

/-! ### Proportional exponential matched pairs (`exIntro`, `exIntroCont`) -/

/-- `pairLaw (propExpPairDensity γ ψ_star)` coincides with `propExpPairMeasure γ ψ_star`. -/
theorem pairLaw_propExpPairDensity {γ ψ_star : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ_star) :
    pairLaw (propExpPairDensity γ ψ_star) = propExpPairMeasure γ ψ_star := by
  rw [propExpPairDensity_def, propExpPairMeasure_def]
  exact pairLaw_prod_gamma zero_lt_one (mul_pos hγ hψ) zero_lt_one hγ

/-- `propExpPairDensity γ ψ_star` (`0 < γ`, `0 < ψ_star`) is a density on `(0, ∞)²`. -/
theorem isSupportedJointDensity_propExpPairDensity {γ ψ_star : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ_star) :
    IsSupportedJointDensity (Ioi 0 ×ˢ Ioi 0) (propExpPairDensity γ ψ_star) := by
  rw [propExpPairDensity_def]
  exact isSupportedJointDensity_prod_gamma zero_lt_one (mul_pos hγ hψ) zero_lt_one hγ

/-- Under `propExpPairMeasure γ ψ_star`, `(propExpReplicate ψ_star, propExpSuffStat ψ_star)` has
joint law `(uniformMeasure 0 1).prod (gammaMeasure 2 γ)`. -/
theorem map_propExpReplicate_prod_suffStat {γ ψ_star : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ_star) :
    (propExpPairMeasure γ ψ_star).map
        (fun y ↦ (propExpReplicate ψ_star y, propExpSuffStat ψ_star y)) =
      (uniformMeasure 0 1).prod (gammaMeasure 2 γ) := by
  have _ := isProbabilityMeasure_expMeasure (mul_pos hγ hψ)
  have _ := isProbabilityMeasure_expMeasure hγ
  have hcomp : (fun y : ℝ × ℝ ↦ (propExpReplicate ψ_star y, propExpSuffStat ψ_star y)) =
      (fun z : ℝ × ℝ ↦ (z.1 / (z.1 + z.2), z.1 + z.2)) ∘ Prod.map (ψ_star * ·) id := by
    ext y <;> simp [mul_comm, add_comm]
  have hscale : (propExpPairMeasure γ ψ_star).map (Prod.map (ψ_star * ·) id) =
      (gammaMeasure 1 γ).prod (gammaMeasure 1 γ) := by
    rw [propExpPairMeasure_def, ← Measure.map_prod_map _ _ (by fun_prop) measurable_id,
      Measure.map_id, expMeasure_map_const_mul hψ, mul_div_cancel_right₀ γ hψ.ne']; rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hscale,
    map_div_add_prod_gammaMeasure zero_lt_one zero_lt_one hγ, betaMeasure_one_one]; norm_num

/-- Under `propExpPairMeasure γ ψ_star`, `S(ψ*) = Y₀ + Y₁ ψ*` has the `Gamma(2, γ)` law. -/
theorem hasLaw_propExpSuffStat {γ ψ_star : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ_star) :
    HasLaw (propExpSuffStat ψ_star) (gammaMeasure 2 γ) (propExpPairMeasure γ ψ_star) := by
  have _ := isProbabilityMeasure_expMeasure (mul_pos hγ hψ)
  have _ := isProbabilityMeasure_expMeasure hγ
  refine ⟨by rw [propExpSuffStat_def]; fun_prop, ?_⟩
  have h := congrArg (Measure.map Prod.snd) (map_propExpReplicate_prod_suffStat hγ hψ)
  rwa [Measure.map_map measurable_snd
      (by rw [propExpReplicate_def, propExpSuffStat_def]; fun_prop),
    Measure.map_snd_prod, measure_univ, one_smul] at h

/-- Explicit `Gamma(2, γ)` density formula `γ ^ 2 * s * exp (-γ * s)` for `0 ≤ s`. -/
theorem gammaPDFReal_two {γ s : ℝ} (hs : 0 ≤ s) :
    gammaPDFReal 2 γ s = γ ^ 2 * s * Real.exp (-γ * s) := by
  simpa [neg_mul] using gammaPDFReal_nat_eq (k := 2) (by decide) (r := γ) hs

/-- Under `propExpPairMeasure γ ψ_star`, `propExpReplicate ψ_star` has law `uniformMeasure 0 1`.
-/
theorem hasLaw_propExpReplicate {γ ψ_star : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ_star) :
    HasLaw (propExpReplicate ψ_star) (uniformMeasure 0 1) (propExpPairMeasure γ ψ_star) := by
  have _ := isProbabilityMeasure_gammaMeasure two_pos hγ
  refine ⟨by rw [propExpReplicate_def, propExpSuffStat_def]; fun_prop, ?_⟩
  have h := congrArg (Measure.map Prod.fst) (map_propExpReplicate_prod_suffStat hγ hψ)
  rwa [Measure.map_map measurable_fst
      (by rw [propExpReplicate_def, propExpSuffStat_def]; fun_prop),
    Measure.map_fst_prod, measure_univ, one_smul] at h

/-- Conditional density of `Y₁` given `S(ψ*) = s > 0` under `propExpPairDensity γ ψ_star`. -/
theorem propExp_condDensity_eq {γ ψ_star s : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ_star) (hs : 0 < s) :
    (∫ w in Ioo 0 (s / ψ_star), propExpPairDensity γ ψ_star (w, s - w * ψ_star)) =
        gammaPDFReal 2 γ s ∧
      ∀ y₁ ∈ Ioo 0 (s / ψ_star),
        propExpPairDensity γ ψ_star (y₁, s - y₁ * ψ_star) /
            (∫ w in Ioo 0 (s / ψ_star), propExpPairDensity γ ψ_star (w, s - w * ψ_star)) =
          ψ_star / s := by
  have hconst : ∀ w ∈ Ioo 0 (s / ψ_star),
      propExpPairDensity γ ψ_star (w, s - w * ψ_star) = γ ^ 2 * ψ_star * Real.exp (-γ * s) := by
    intro w hw; have hw₀ : 0 < s - w * ψ_star := sub_pos.mpr ((lt_div_iff₀ hψ).mp hw.2)
    rw [propExpPairDensity_apply, ite_eq_left_iff.mpr fun h ↦ (h ⟨hw.1, hw₀⟩).elim]
    simp only [exponentialPDFReal, gammaPDFReal, hw.1.le, hw₀.le, ↓reduceIte, Real.rpow_one,
      Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
    calc γ * ψ_star * Real.exp (-(γ * ψ_star * w)) * (γ * Real.exp (-(γ * (s - w * ψ_star))))
        = γ ^ 2 * ψ_star * (Real.exp (-(γ * ψ_star * w)) *
            Real.exp (-(γ * (s - w * ψ_star)))) := by ring
      _ = γ ^ 2 * ψ_star * Real.exp (-γ * s) := by rw [← Real.exp_add]; congr 2; ring
  have hint : (∫ w in Ioo 0 (s / ψ_star), propExpPairDensity γ ψ_star (w, s - w * ψ_star)) =
      gammaPDFReal 2 γ s := by
    rw [setIntegral_congr_fun measurableSet_Ioo hconst, setIntegral_const, Measure.real,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (div_pos hs hψ).le, smul_eq_mul,
      gammaPDFReal_two hs.le]; field_simp [hψ.ne']
  refine ⟨hint, fun y₁ hy₁ ↦ ?_⟩
  rw [hint, hconst y₁ hy₁, gammaPDFReal_two hs.le]
  field_simp [hγ.ne', hs.ne', Real.exp_ne_zero (-γ * s)]

/-- Under `propExpPairMeasure γ ψ_star`, `ratioStat` has CDF `propExpRatioCDF ψ_star`. -/
theorem cdf_map_ratioStat_propExp {γ ψ_star : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ_star) :
    ⇑(cdf ((propExpPairMeasure γ ψ_star).map ratioStat)) = propExpRatioCDF ψ_star := by
  have _ := isProbabilityMeasure_expMeasure (mul_pos hγ hψ)
  have _ := isProbabilityMeasure_expMeasure hγ
  have hmap : (propExpPairMeasure γ ψ_star).map ratioStat =
      (betaPrimeMeasure 1 1).map (ψ_star⁻¹ * ·) := by
    have hcomp : ratioStat = (ψ_star⁻¹ * ·) ∘ (fun z : ℝ × ℝ ↦ z.1 / z.2) ∘
        Prod.map (ψ_star * ·) id := by
      ext y; simp only [ratioStat_apply, Function.comp_apply]
      change y.1 / y.2 = ψ_star⁻¹ * ((ψ_star * y.1) / y.2); field_simp [hψ.ne']
    have hscale : (propExpPairMeasure γ ψ_star).map (Prod.map (ψ_star * ·) id) =
        (gammaMeasure 1 γ).prod (gammaMeasure 1 γ) := by
      rw [propExpPairMeasure_def, ← Measure.map_prod_map _ _ (by fun_prop) measurable_id,
        Measure.map_id, expMeasure_map_const_mul hψ, mul_div_cancel_right₀ γ hψ.ne']; rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), hscale,
      map_div_gammaMeasure zero_lt_one zero_lt_one hγ]
  have _ := isProbabilityMeasure_betaPrimeMeasure zero_lt_one zero_lt_one
  have hmeas_mul : Measurable (ψ_star⁻¹ * ·) := by fun_prop
  ext z; rw [hmap, Measure.cdf_map (betaPrimeMeasure 1 1) (ψ_star⁻¹ * ·) hmeas_mul.aemeasurable z,
    show ((ψ_star⁻¹ * ·) ⁻¹' Iic z) = Iic (ψ_star * z) by
      ext x; simp only [mem_preimage, mem_Iic]; rw [inv_mul_eq_div, div_le_iff₀' hψ],
    ← cdf_eq_real, cdf_betaPrimeMeasure_eq zero_lt_one zero_lt_one (ψ_star * z),
    propExpRatioCDF_apply]
  by_cases hz : 0 < z
  · have hmem1 : ψ_star * z / (1 + ψ_star * z) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [mul_pos hψ hz]
    simp [hz, not_le.mpr (mul_pos hψ hz),
      regularizedIncompleteBeta_one_right zero_lt_one (by positivity) hmem1]
  · simp [hz, mul_nonpos_of_nonneg_of_nonpos hψ.le (not_lt.mp hz)]

private theorem hasDerivAt_propExpRatioCDF_pos {ψ z : ℝ} (hψ : 0 < ψ) (hz : 0 ≤ z) :
    HasDerivAt (fun w ↦ ψ * w / (1 + ψ * w)) (ψ / (1 + ψ * z) ^ 2) z := by
  have hden : 1 + ψ * z ≠ 0 := by positivity
  have h1 : HasDerivAt (fun w : ℝ ↦ ψ * w) ψ z := by simpa using (hasDerivAt_id z).const_mul ψ
  convert h1.div (h1.const_add 1) hden using 1; field_simp [hden]; ring

/-- Under `propExpPairMeasure γ ψ_star`, `ratioStat` has Lebesgue density
`propExpRatioPDF ψ_star`. -/
theorem map_ratioStat_propExp_eq_withDensity {γ ψ_star : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ_star) :
    (propExpPairMeasure γ ψ_star).map ratioStat =
      volume.withDensity (fun z ↦ ENNReal.ofReal (propExpRatioPDF ψ_star z)) := by
  have hnn : ∀ z, 0 ≤ propExpRatioPDF ψ_star z := fun z ↦ by
    rw [propExpRatioPDF_apply]; split_ifs <;> positivity
  have hint_Ioc : ∀ b : ℝ, 0 < b →
      ∫ w in (0 : ℝ)..b, ψ_star / (1 + ψ_star * w) ^ 2 = ψ_star * b / (1 + ψ_star * b) := by
    intro b hb
    have hc1 : ContinuousOn (fun w ↦ ψ_star / (1 + ψ_star * w) ^ 2) (Icc 0 b) :=
      ContinuousOn.div continuousOn_const (by fun_prop) fun w hw ↦ by
        have := hw.1; positivity
    have hc2 : ContinuousOn (fun w ↦ ψ_star * w / (1 + ψ_star * w)) (Icc 0 b) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw ↦ by have := hw.1; positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right (uIcc_of_le hb.le ▸ hc2)
      (fun w hw ↦ (hasDerivAt_propExpRatioCDF_pos hψ
        (by rw [min_eq_left hb.le] at hw; exact hw.1.le)).hasDerivWithinAt)
      (uIcc_of_le hb.le ▸ hc1).intervalIntegrable]; simp
  have htend : Tendsto (fun b : ℝ ↦ ψ_star * b / (1 + ψ_star * b)) atTop (𝓝 1) := by
    rw [tendsto_congr' (f₂ := fun b : ℝ ↦ 1 - (1 + ψ_star * b)⁻¹) (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      have hden : 1 + ψ_star * b ≠ 0 := by positivity
      field_simp [hden]; ring)]
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      (tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop hψ tendsto_id)))
  have hint1 := integrableOn_Ioi_deriv_of_nonneg' (fun w hw ↦ hasDerivAt_propExpRatioCDF_pos hψ hw)
    (fun w hw ↦ by have := (mem_Ioi.mp hw).le; positivity) htend
  have hint_univ : Integrable (propExpRatioPDF ψ_star) volume :=
    (hint1.congr_fun (fun w hw ↦ by simp [propExpRatioPDF_apply, hw.out])
      measurableSet_Ioi).integrable_of_ae_notMem_eq_zero
      (Eventually.of_forall fun z hz ↦ by simp [propExpRatioPDF_apply, mem_Ioi.not.mp hz])
  have _ := isProbabilityMeasure_expMeasure (mul_pos hγ hψ)
  have _ := isProbabilityMeasure_expMeasure hγ
  have _ : IsProbabilityMeasure ((propExpPairMeasure γ ψ_star).map ratioStat) :=
    ⟨by rw [propExpPairMeasure_def,
      Measure.map_apply (by rw [ratioStat_def]; fun_prop) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have _ := isFiniteMeasure_withDensity_ofReal hint_univ.2
  refine Measure.ext_of_Iic _ _ fun z ↦ ?_
  rw [show ((propExpPairMeasure γ ψ_star).map ratioStat) (Iic z) =
      ENNReal.ofReal (propExpRatioCDF ψ_star z) by
      rw [← ofReal_cdf, cdf_map_ratioStat_propExp hγ hψ],
    withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hint_univ.integrableOn (Eventually.of_forall hnn)]
  congr 1; rw [propExpRatioCDF_apply]
  by_cases hz : 0 < z
  · simp only [hz, ↓reduceIte]
    have hsub : ∫ w in Iic z, propExpRatioPDF ψ_star w =
        ∫ w in Ioc 0 z, propExpRatioPDF ψ_star w := by
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioc]
      congr 1 with w
      by_cases hwpos : 0 < w <;> by_cases hwz : w ≤ z <;> simp [propExpRatioPDF_apply, hwpos, hwz]
    rw [hsub, setIntegral_congr_fun measurableSet_Ioc
      (fun w hw ↦ by rw [propExpRatioPDF_apply, ite_eq_left_iff.mpr fun h ↦ (h hw.1).elim]),
      ← intervalIntegral.integral_of_le hz.le, hint_Ioc z hz]
  · simp only [hz, ↓reduceIte]; symm
    exact setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ by
      simp [propExpRatioPDF_apply, not_lt.mpr (le_trans hw (not_lt.mp hz))]

/-- Identity `propExpReplicate ψ₀ y = propExpRatioCDF ψ₀ (ratioStat y)` on `(0, ∞) × (0, ∞)`. -/
theorem propExpReplicate_eq_propExpRatioCDF_ratioStat {ψ₀ : ℝ} (hψ₀ : 0 < ψ₀) {y : ℝ × ℝ}
    (hy₁ : 0 < y.1) (hy₂ : 0 < y.2) :
    propExpReplicate ψ₀ y = propExpRatioCDF ψ₀ (ratioStat y) := by
  rw [propExpReplicate_apply, ratioStat_apply, propExpRatioCDF_apply,
    ite_eq_left_iff.mpr fun h ↦ (h (div_pos hy₁ hy₂)).elim]
  field_simp [hy₂.ne', (by positivity : y.2 + y.1 * ψ₀ ≠ 0),
    (by positivity : 1 + ψ₀ * (y.1 / y.2) ≠ 0)]

/-- Concrete instantiation of `IsNuisanceFreeTransform` on `propExpPairDensity`. -/
theorem isNuisanceFreeTransform_propExp :
    IsNuisanceFreeTransform (Γ := {γ : ℝ // 0 < γ}) (Ψ := {ψ : ℝ // 0 < ψ})
      (Ioi 0 ×ˢ Ioi 0) (fun γ ψ ↦ propExpPairDensity γ.1 ψ.1)
      ratioStat (Ioi 0) (fun ψ ↦ propExpRatioCDF ψ.1) where
  isSupportedDensity γ ψ := isSupportedJointDensity_propExpPairDensity γ.2 ψ.2
  measurable_transform := by rw [ratioStat_def]; fun_prop
  cdf_map_eq γ ψ := by rw [pairLaw_propExpPairDensity γ.2 ψ.2, cdf_map_ratioStat_propExp γ.2 ψ.2]
  continuous_cdf ψ := by
    rw [show propExpRatioCDF ψ.1 = fun z ↦ if z ≤ 0 then (0 : ℝ) else ψ.1 * z / (1 + ψ.1 * z) by
      ext z; rw [propExpRatioCDF_apply]; by_cases hz : 0 < z <;> simp [hz, not_le.mpr, not_lt.mp]]
    exact continuous_if_le continuous_id continuous_const continuousOn_const
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦ by
        have := ψ.2; have : 0 ≤ z := hz; positivity)
      fun z hz ↦ by subst hz; simp
  monotone_cdf ψ a b hab := by
    have hψ := ψ.2; rw [propExpRatioCDF_apply, propExpRatioCDF_apply]
    by_cases ha : 0 < a
    · simp only [ha, lt_of_lt_of_le ha hab, ↓reduceIte]
      have hb : 0 < b := lt_of_lt_of_le ha hab
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · simp only [ha, ↓reduceIte]; split_ifs with hb; exacts [by positivity, le_rfl]
  preimage_Ioo_eq ψ := by
    have hψ := ψ.2; ext z; simp only [mem_preimage, mem_Ioo, mem_Ioi, propExpRatioCDF_apply]
    by_cases hz : 0 < z
    · simp only [hz, ↓reduceIte, iff_true]
      exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith [mul_pos hψ hz])⟩
    · simp [hz]
  bijOn_supp ψ := by
    have hψ := ψ.2; refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun u hu ↦ ?_⟩
    · have hz' : 0 < z := hz; simp only [mem_Ioo, propExpRatioCDF_apply, hz', ↓reduceIte]
      exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith [mul_pos hψ hz'])⟩
    · simp only [propExpRatioCDF_apply, mem_Ioi.mp hz₁, mem_Ioi.mp hz₂, ↓reduceIte] at heq
      rw [div_eq_div_iff (by linarith [mul_pos hψ hz₁]) (by linarith [mul_pos hψ hz₂])] at heq
      nlinarith
    · have hz : 0 < u / (ψ.1 * (1 - u)) := div_pos hu.1 (mul_pos hψ (sub_pos.mpr hu.2))
      refine ⟨u / (ψ.1 * (1 - u)), hz, ?_⟩
      rw [propExpRatioCDF_apply, ite_eq_left_iff.mpr fun h ↦ (h hz).elim]
      field_simp [hψ.ne', (sub_pos.mpr hu.2).ne']; ring
  supp_nonempty := ⟨1, zero_lt_one⟩
  injective_param z hz ψ₁ ψ₂ heq := by
    simp only [propExpRatioCDF_apply, mem_Ioi.mp hz, ↓reduceIte] at heq
    have h₁ := ψ₁.2; have h₂ := ψ₂.2; have hz' : 0 < z := hz
    rw [div_eq_div_iff (by positivity) (by positivity)] at heq; ext; nlinarith

/-- Bounded change-of-variables formula for `(Y₁, propExpSuffStat ψ₀ (Y₁, Y₀))` on `(0, ∞)²`. -/
theorem propExp_integral_stat_change_bdd {ψ₀ : ℝ} (hψ₀ : 0 < ψ₀) {g : ℝ × ℝ → ℝ}
    (hg : IsSupportedJointDensity (Ioi 0 ×ˢ Ioi 0) g) {h : ℝ × ℝ → ℝ} (hh : Measurable h)
    (hnn : ∀ p, 0 ≤ h p) (hle : ∀ p, h p ≤ 1) :
    ∫ y, h (y.1, propExpSuffStat ψ₀ y) * g y =
      ∫ sv in Ioi 0, ∫ y₁ in Ioo 0 (sv / ψ₀),
        h (y₁, sv) * (g (y₁, sv - y₁ * ψ₀) * |(1 : ℝ)|) := by
  have hg_int := integrable_of_isJointDensity (((isSupportedJointDensity_iff _ _).mp hg).1)
  have hm : Measurable (fun y : ℝ × ℝ ↦ h (y.1, y.2 + ψ₀ * y.1)) :=
    hh.comp (measurable_fst.prodMk (measurable_snd.add (measurable_const.mul measurable_fst)))
  have hint : Integrable (fun y : ℝ × ℝ ↦ h (y.1, y.2 + ψ₀ * y.1) * g y) volume :=
    hg_int.bdd_mul hm.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hnn _)]; exact hle _)
  rw [show (fun y : ℝ × ℝ ↦ h (y.1, propExpSuffStat ψ₀ y) * g y) =
      fun y ↦ h (y.1, y.2 + ψ₀ * y.1) * g y by ext y; simp [mul_comm],
    shear_stat_integral_change hψ₀ hg hint]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦
    setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp [mul_comm]

/-- Parameter identifiability for the conditional density of `Y₁` given `S(ψ₀) = sv` in the
proportional exponential model. -/
theorem propExp_identifiable_param {γ ψ_star ψ₀ : ℝ} (hγ : 0 < γ) (hψs : 0 < ψ_star)
    (hψ₀ : 0 < ψ₀)
    (hae : ∀ᵐ sv ∂(volume.restrict (Ioi 0)),
      0 < (∫ w in Ioo 0 (sv / ψ₀), propExpPairDensity γ ψ_star (w, sv - w * ψ₀) * |(1 : ℝ)|) →
      ∀ᵐ y₁ ∂(volume.restrict (Ioo 0 (sv / ψ₀))),
        (propExpPairDensity γ ψ_star (y₁, sv - y₁ * ψ₀) * |(1 : ℝ)|) /
          (∫ w in Ioo 0 (sv / ψ₀), propExpPairDensity γ ψ_star (w, sv - w * ψ₀) * |(1 : ℝ)|) =
            ψ₀ / sv) :
    ψ_star = ψ₀ := by
  have hfac : ∀ sv w, w ∈ Ioo 0 (sv / ψ₀) → propExpPairDensity γ ψ_star (w, sv - w * ψ₀) =
      γ * (γ * ψ_star) * Real.exp (-γ * sv) * Real.exp (-(γ * (ψ_star - ψ₀)) * w) := by
    intro sv w hw; have hw₀ : 0 < sv - w * ψ₀ := sub_pos.mpr ((lt_div_iff₀ hψ₀).mp hw.2)
    rw [propExpPairDensity_apply, ite_eq_left_iff.mpr fun h ↦ (h ⟨hw.1, hw₀⟩).elim]
    simp only [exponentialPDFReal, gammaPDFReal, hw.1.le, hw₀.le, ↓reduceIte, Real.rpow_one,
      Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
    calc γ * ψ_star * Real.exp (-(γ * ψ_star * w)) * (γ * Real.exp (-(γ * (sv - w * ψ₀))))
        = γ * (γ * ψ_star) * (Real.exp (-(γ * ψ_star * w)) *
            Real.exp (-(γ * (sv - w * ψ₀)))) := by ring
      _ = γ * (γ * ψ_star) * Real.exp (-γ * sv) * Real.exp (-(γ * (ψ_star - ψ₀)) * w) := by
          rw [← Real.exp_add, show -(γ * ψ_star * w) + -(γ * (sv - w * ψ₀)) =
            -γ * sv + -(γ * (ψ_star - ψ₀)) * w by ring, Real.exp_add]; ring
  have hden_pos_of : ∀ {sv : ℝ}, 0 < sv →
      0 < ∫ w in Ioo 0 (sv / ψ₀), propExpPairDensity γ ψ_star (w, sv - w * ψ₀) := by
    intro sv hsv
    have hc : ContinuousOn (fun w ↦ γ * (γ * ψ_star) * Real.exp (-γ * sv) *
        Real.exp (-(γ * (ψ_star - ψ₀)) * w)) (Icc 0 (sv / ψ₀)) := by fun_prop
    refine (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun w ↦ by
      rw [propExpPairDensity_apply]; split_ifs
      · exact mul_nonneg (exponentialPDFReal_nonneg (mul_pos hγ hψs) _)
          (exponentialPDFReal_nonneg hγ _)
      · exact le_rfl)
      ((hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
        (fun w hw ↦ (hfac sv w hw).symm) measurableSet_Ioo)).mpr ?_
    refine lt_of_lt_of_le (isOpen_Ioo.measure_pos (μ := volume) ⟨sv / (2 * ψ₀),
      div_pos hsv (by positivity), div_lt_div_of_pos_left hsv hψ₀ (by linarith)⟩)
      (measure_mono fun w hw ↦ ?_)
    exact ⟨by simp only [Function.mem_support, ne_eq, hfac sv w hw]; positivity, hw⟩
  have hnot : ¬ ∀ᵐ sv ∂(volume.restrict (Ioi (0 : ℝ))), sv ∉ Ioi (0 : ℝ) := fun h ↦ by
    have h0 := ae_iff.mp h
    rw [show {a : ℝ | ¬a ∉ Ioi 0} = Ioi 0 from by ext; simp,
      Measure.restrict_apply measurableSet_Ioi, inter_self] at h0
    exact (isOpen_Ioo.measure_pos (μ := volume) ⟨(1 : ℝ), zero_lt_one, one_lt_two⟩).ne'
      (measure_mono_null Ioo_subset_Ioi_self h0)
  have hex : ∃ sv ∈ Ioi (0 : ℝ),
      ∀ᵐ y₁ ∂(volume.restrict (Ioo 0 (sv / ψ₀))),
        propExpPairDensity γ ψ_star (y₁, sv - y₁ * ψ₀) /
          (∫ w in Ioo 0 (sv / ψ₀), propExpPairDensity γ ψ_star (w, sv - w * ψ₀)) = ψ₀ / sv := by
    by_contra hnone; push Not at hnone
    refine hnot ?_; filter_upwards [hae] with sv h hv
    exact hnone sv hv (by simpa [abs_one, mul_one] using h (by
      simpa [abs_one, mul_one] using hden_pos_of hv))
  rcases hex with ⟨sv, hsv, h_ae_y⟩
  have hden := hden_pos_of hsv
  have hpick : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ sv / ψ₀ →
      ∃ y ∈ Ioo a b, propExpPairDensity γ ψ_star (y, sv - y * ψ₀) /
        (∫ w in Ioo 0 (sv / ψ₀), propExpPairDensity γ ψ_star (w, sv - w * ψ₀)) = ψ₀ / sv := by
    intro a b ha hab hb
    have hpos_ab : (volume.restrict (Ioo 0 (sv / ψ₀))) (Ioo a b) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioo ha hb)]
      exact (isOpen_Ioo.measure_pos (μ := volume) ⟨(a + b) / 2, by linarith, by linarith⟩).ne'
    by_contra hnone; push Not at hnone
    exact hpos_ab (measure_mono_null (fun y hy ↦ by
      simp only [mem_ofPred_eq]; exact fun hEq ↦ hnone y hy (by simpa [abs_one, mul_one] using hEq))
      (ae_iff.mp h_ae_y))
  have hlt : 0 < sv / (2 * ψ₀) := div_pos hsv (by positivity)
  have hlt2 : sv / (2 * ψ₀) < sv / ψ₀ := div_lt_div_of_pos_left hsv hψ₀ (by linarith)
  obtain ⟨y₁, hy₁_ab, heq₁⟩ := hpick 0 (sv / (2 * ψ₀)) le_rfl hlt hlt2.le
  obtain ⟨y₂, hy₂_ab, heq₂⟩ := hpick (sv / (2 * ψ₀)) (sv / ψ₀) hlt.le hlt2 le_rfl
  have hy₁m : y₁ ∈ Ioo 0 (sv / ψ₀) := ⟨hy₁_ab.1, lt_trans hy₁_ab.2 hlt2⟩
  have hy₂m : y₂ ∈ Ioo 0 (sv / ψ₀) := ⟨lt_trans hlt hy₂_ab.1, hy₂_ab.2⟩
  have heq_dens := (div_left_inj₀ hden.ne').mp (heq₁.trans heq₂.symm)
  rw [hfac sv y₁ hy₁m, hfac sv y₂ hy₂m] at heq_dens
  have hcoeff : γ * (γ * ψ_star) * Real.exp (-γ * sv) ≠ 0 := by positivity
  have hexp := Real.exp_injective (mul_left_cancel₀ hcoeff heq_dens)
  have h0 : γ * (ψ_star - ψ₀) * (y₂ - y₁) = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h0' | hne
  · rcases mul_eq_zero.mp h0' with hγ0 | hdiff
    · exact absurd hγ0 hγ.ne'
    · exact sub_eq_zero.mp hdiff
  · exact absurd hne (sub_ne_zero.mpr (lt_trans hy₁_ab.2 hy₂_ab.1).ne')

/-- Consistency of the finite-sample proportional exponential ratio MLE (`eqBC2020`, `ς = 1`)
under independent matched pairs with `propExpPairMeasure (γ j) ψ_star` laws and arbitrary positive
pair-specific nuisance rates `γ j > 0`: `ψ_hat m →_P ψ_star`. -/
theorem tendstoInMeasure_ratioMLE_propExp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ψ_star : ℝ} (hψ : 0 < ψ_star)
    {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j) {Y : ℕ → Ω → ℝ × ℝ}
    (hIndep : iIndepFun Y P)
    (hY : ∀ j, HasLaw (Y j) (propExpPairMeasure (γ j) ψ_star) P)
    {ψ_hat : ℕ → Ω → ℝ}
    (hmax : ∀ m ≥ 1, ∀ᵐ ω ∂P, 0 < ψ_hat m ω ∧
      ∀ ψ > 0, ratioLogLik (fun j : Fin m ↦ ratioStat (Y j ω)) ψ ≤
        ratioLogLik (fun j : Fin m ↦ ratioStat (Y j ω)) (ψ_hat m ω)) :
    TendstoInMeasure P ψ_hat atTop (fun _ ↦ ψ_star) := by
  have hY' : ∀ j, HasLaw (Y j) (weibullPairMeasure 1 (γ j) ψ_star) P := fun j ↦ by
    rw [weibullPairMeasure_one_eq_propExpPairMeasure (hγ j) hψ]; exact hY j
  simpa [weibullPseudoTrue_apply] using
    tendstoInMeasure_ratioMLE_weibull zero_lt_one hψ hγ hIndep hY' hmax

end Papers.arxiv_2603_27718
