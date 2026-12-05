module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Buescu, Henrique M. Oliveira,
   "Temporal invariance of evolutionary entropy and comparative demographic analysis",
   arXiv:2610.15466 (v1), https://arxiv.org/abs/2610.15466. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2610_15466.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Continuous Reproductive-Age Distribution and Change of Temporal Unit

Continuous age-structured demographic analysis and linear temporal rescaling laws for
`arXiv:2610.15466v1` under standard Lean axioms: continuity, strict monotonicity, asymptotic
limits, and unique real root of the Euler–Lotka Laplace integral for bounded reproductive
lifespan; normalization and degree-zero homogeneity of the reproductive-age density; bridges to
`InformationTheory.diffEntropy` and `InformationTheory.shannonEntropy` together with the uniform
window sign example; the Euler–Lotka growth decomposition into evolutionary entropy and
reproductive potential; and exact transformation laws under changes of temporal unit and
reference duration.

## Main declarations

- `Papers.arxiv_2610_15466.eulerLotkaIntegral`,
  `Papers.arxiv_2610_15466.continuous_eulerLotkaIntegral`,
  `Papers.arxiv_2610_15466.strictAnti_eulerLotkaIntegral`,
  `Papers.arxiv_2610_15466.tendsto_eulerLotkaIntegral_atTop`,
  `Papers.arxiv_2610_15466.tendsto_eulerLotkaIntegral_atBot`,
  `Papers.arxiv_2610_15466.existsUnique_isEulerLotkaRate`.
- `Papers.arxiv_2610_15466.integral_normalizedReproductiveDensity`,
  `Papers.arxiv_2610_15466.normalizedReproductiveDensity_eq_reproductiveDensity`,
  `Papers.arxiv_2610_15466.isProbabilityMeasure_ageDensityMeasure_reproductiveDensity`,
  `Papers.arxiv_2610_15466.normalizedReproductiveDensity_const_mul`.
- `Papers.arxiv_2610_15466.diffEntropy_ageDensityMeasure`,
  `Papers.arxiv_2610_15466.cycleEntropy_uniformWindowDensity`,
  `Papers.arxiv_2610_15466.cycleEntropy_uniformWindowDensity_neg`,
  `Papers.arxiv_2610_15466.discreteShannonEntropy_nonneg`,
  `Papers.arxiv_2610_15466.shannonEntropy_withDensity_count`.
- `Papers.arxiv_2610_15466.reproductivePotential_eq_sub`,
  `Papers.arxiv_2610_15466.potential_decomposition`,
  `Papers.arxiv_2610_15466.potential_decomposition_normalized`.
- `Papers.arxiv_2610_15466.scaleNetReproductive_netReproductiveFunction`,
  `Papers.arxiv_2610_15466.integral_scale_Ici`,
  `Papers.arxiv_2610_15466.isEulerLotkaRate_scale`,
  `Papers.arxiv_2610_15466.reproductiveDensity_scale`,
  `Papers.arxiv_2610_15466.ageDensityMeasure_map_mul`.
- `Papers.arxiv_2610_15466.cycleEntropy_scale`,
  `Papers.arxiv_2610_15466.generationTime_scale`,
  `Papers.arxiv_2610_15466.evolutionaryEntropy_scale`,
  `Papers.arxiv_2610_15466.reference_scale_change`.
- `Papers.arxiv_2610_15466.reproductivePotential_scale`,
  `Papers.arxiv_2610_15466.cycleEntropy_change_reference`,
  `Papers.arxiv_2610_15466.evolutionaryEntropy_change_reference`,
  `Papers.arxiv_2610_15466.reproductivePotential_change_reference`.

## Source correspondence

In `temporal_invariance_theory_REV_SUBMISSION_CLEAN.tex`
(`arXiv:2610.15466v1`):
- `\label{sec:continuous_demography}`, `\label{eq:euler_lotka_continuous}`: `eulerLotkaIntegral`,
  `eulerLotkaIntegral_def`, `isEulerLotkaRate_iff_eulerLotkaIntegral`,
  `integrableOn_exp_neg_mul_of_bdd_support`, `continuous_eulerLotkaIntegral`,
  `strictAnti_eulerLotkaIntegral`, `tendsto_eulerLotkaIntegral_atTop`,
  `tendsto_eulerLotkaIntegral_atBot`, `existsUnique_isEulerLotkaRate`.
- `\label{eq:continuous_reproductive_density}`: `integral_normalizedReproductiveDensity`,
  `normalizedReproductiveDensity_eq_reproductiveDensity`, `integral_reproductiveDensity`,
  `isProbabilityMeasure_ageDensityMeasure`,
  `isProbabilityMeasure_ageDensityMeasure_reproductiveDensity`,
  `normalizedReproductiveDensity_const_mul`.
- `\label{rem:differential_entropy_sign}`: `diffEntropy_ageDensityMeasure`,
  `integral_uniformWindowDensity`, `cycleEntropy_uniformWindowDensity`,
  `cycleEntropy_uniformWindowDensity_neg`, `discreteShannonEntropy_nonneg`,
  `discreteShannonEntropy_nonneg_of_hasSum`, `shannonEntropy_withDensity_count`,
  `shannonEntropy_withDensity_count_of_hasSum`.
- `\label{pro:potential_decomposition}`,
  `\label{app:potential_proofs}`: `integrableOn_mul_of_generationTime_pos`,
  `reproductivePotential_eq_sub`, `potential_decomposition`, `potential_decomposition_normalized`.
- `\label{sec:reference_scale}`, `\label{eq:time_unit_reference_scale}`:
  `scaleNetReproductive_netReproductiveFunction`, `integrableOn_scale_Ici_iff`,
  `integral_scale_Ici`, `eulerLotkaIntegral_scale`, `isEulerLotkaRate_scale`,
  `reproductiveDensity_scale`, `ageDensityMeasure_map_mul`.
- `\label{pro:reference_scale_change}`, `\label{eq_EE_scaling}`: `cycleEntropy_scale`,
  `generationTime_scale`, `evolutionaryEntropy_scale`, `reference_scale_change`.
- `\label{cor:potential_unit_reference}`, `\label{pro:reproductive_potential_invariance}`:
  `reproductivePotential_scale`, `integrableOn_mul_log_of_change_reference`,
  `cycleEntropy_change_reference`, `evolutionaryEntropy_change_reference`,
  `reproductivePotential_change_reference`,
  `evolutionaryEntropy_add_reproductivePotential_change_reference`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_15466

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Euler–Lotka Laplace integral and unique real growth rate -/

/-- The continuous Euler–Lotka Laplace integral `∫ a in Ici 0, exp (-r * a) * V a`. -/
noncomputable def eulerLotkaIntegral (V : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ a in Ici (0 : ℝ), Real.exp (-r * a) * V a

/-- Definitional unfolding of `eulerLotkaIntegral`. -/
theorem eulerLotkaIntegral_def (V : ℝ → ℝ) (r : ℝ) :
    eulerLotkaIntegral V r = ∫ a in Ici (0 : ℝ), Real.exp (-r * a) * V a := by rfl

/-- `IsEulerLotkaRate V r` holds if and only if `eulerLotkaIntegral V r = 1`. -/
theorem isEulerLotkaRate_iff_eulerLotkaIntegral {V : ℝ → ℝ} {r : ℝ} :
    IsEulerLotkaRate V r ↔ eulerLotkaIntegral V r = 1 := by
  rw [isEulerLotkaRate_iff_integral_eq_one, eulerLotkaIntegral_def]

private lemma norm_exp_neg_mul_le_of_bdd_support {V : ℝ → ℝ} {L R r a : ℝ}
    (hLV : ∀ x > L, V x = 0) (hr : |r| ≤ R) (ha : a ∈ Ici (0 : ℝ)) :
    ‖Real.exp (-r * a) * V a‖ ≤ Real.exp (R * max L 0) * ‖V a‖ := by
  by_cases haL : a ≤ L
  · rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_right (neg_le_abs r) ha).trans
      (mul_le_mul hr (haL.trans (le_max_left L 0)) ha ((abs_nonneg r).trans hr))
  · push Not at haL; rw [hLV a haL, mul_zero, norm_zero, mul_zero]

/-- If `V` is integrable on `[0, ∞)` and vanishes above a finite reproductive age `L ≥ 0`, then
`a ↦ exp (-r * a) * V a` is Lebesgue integrable on `[0, ∞)` for every `r : ℝ`. -/
theorem integrableOn_exp_neg_mul_of_bdd_support {V : ℝ → ℝ}
    (hV_int : IntegrableOn V (Ici 0) volume) (hL : ∃ L ≥ 0, ∀ a > L, V a = 0) (r : ℝ) :
    IntegrableOn (fun a ↦ Real.exp (-r * a) * V a) (Ici 0) volume := by
  obtain ⟨L, _, hLV⟩ := hL
  refine Integrable.mono' (hV_int.norm.const_mul (Real.exp (|r| * max L 0)))
    ((by fun_prop : Continuous fun a : ℝ ↦ Real.exp (-r * a)).aestronglyMeasurable.mul
      hV_int.aestronglyMeasurable) ?_
  exact (ae_restrict_iff' measurableSet_Ici).mpr <|
    Eventually.of_forall fun a ha ↦ norm_exp_neg_mul_le_of_bdd_support hLV le_rfl ha

/-- If `V` is integrable on `[0, ∞)` and vanishes above a finite reproductive age `L ≥ 0`, then
`eulerLotkaIntegral V` is continuous on `ℝ`. -/
theorem continuous_eulerLotkaIntegral {V : ℝ → ℝ}
    (hV_int : IntegrableOn V (Ici 0) volume) (hL : ∃ L ≥ 0, ∀ a > L, V a = 0) :
    Continuous (eulerLotkaIntegral V) := by
  obtain ⟨L, _, hLV⟩ := hL
  rw [continuous_iff_continuousAt]; intro r₀
  let s : Set ℝ := Icc (r₀ - 1) (r₀ + 1)
  have hcont_sub : Continuous (s.domRestrict (eulerLotkaIntegral V)) := by
    refine MeasureTheory.continuous_of_dominated
      (F := fun (x : s) a ↦ Real.exp (-(x : ℝ) * a) * V a)
      (bound := fun a ↦ Real.exp ((|r₀| + 1) * max L 0) * ‖V a‖) ?_ ?_
      (hV_int.norm.const_mul _) (Eventually.of_forall fun a ↦ by fun_prop)
    · exact fun x ↦
        (by fun_prop : Continuous fun a : ℝ ↦ Real.exp (-(x : ℝ) * a)).aestronglyMeasurable.mul
          hV_int.aestronglyMeasurable
    · refine fun x ↦ (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun a ha ↦ ?_)
      have hx : |(x : ℝ)| ≤ |r₀| + 1 := abs_le.mpr
        ⟨by linarith [x.2.1, neg_abs_le r₀], by linarith [x.2.2, le_abs_self r₀]⟩
      exact norm_exp_neg_mul_le_of_bdd_support hLV hx ha
  exact (continuousOn_iff_continuous_domRestrict.mpr hcont_sub).continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

private lemma exists_pos_setIntegral_Ici {V : ℝ → ℝ} (hV_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ V a)
    (hV_int : IntegrableOn V (Ici 0) volume) (hV_pos : 0 < ∫ a in Ici (0 : ℝ), V a) :
    ∃ δ > 0, 0 < ∫ a in Ici δ, V a := by
  let F : ℕ → ℝ → ℝ := fun n ↦ (Ici (1 / ((n : ℝ) + 1))).indicator V
  have h_tendsto : Tendsto (fun n ↦ ∫ a in Ici (0 : ℝ), F n a) atTop
      (𝓝 (∫ a in Ici (0 : ℝ), V a)) := by
    refine tendsto_integral_of_dominated_convergence (fun a ↦ ‖V a‖)
      (fun _ ↦ hV_int.aestronglyMeasurable.indicator measurableSet_Ici) hV_int.norm
      (fun _ ↦ Eventually.of_forall fun a ↦ norm_indicator_le_norm_self _ _) ?_
    have h0 : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ ae (volume.restrict (Ici (0 : ℝ))) :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))
    filter_upwards [(ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall hV_nonneg),
      h0, ae_restrict_mem measurableSet_Ici] with a _ ha_ne ha_ge
    have ha_pos : 0 < a := lt_of_le_of_ne ha_ge (Ne.symm (by simpa using ha_ne))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds ha_pos)]
      with n hn
    exact (indicator_of_mem (mem_Ici.mpr hn.le) V).symm
  obtain ⟨n, hn⟩ := (h_tendsto.eventually (lt_mem_nhds hV_pos)).exists
  refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
  rwa [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    Ici_inter_Ici, max_eq_left (by positivity)] at hn

/-- Under nonnegativity, integrability, positive total reproductive mass on `[0, ∞)`, and bounded
reproductive lifespan, `eulerLotkaIntegral V` is strictly decreasing on `ℝ`. -/
theorem strictAnti_eulerLotkaIntegral {V : ℝ → ℝ} (hV_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ V a)
    (hV_int : IntegrableOn V (Ici 0) volume) (hV_pos : 0 < ∫ a in Ici (0 : ℝ), V a)
    (hL : ∃ L ≥ 0, ∀ a > L, V a = 0) : StrictAnti (eulerLotkaIntegral V) := by
  intro r₁ r₂ hr
  have hi₁ : IntegrableOn (fun a ↦ Real.exp (-r₁ * a) * V a) (Ioi 0) volume := by
    rw [← integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_neg_mul_of_bdd_support hV_int hL r₁
  have hi₂ : IntegrableOn (fun a ↦ Real.exp (-r₂ * a) * V a) (Ioi 0) volume := by
    rw [← integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_neg_mul_of_bdd_support hV_int hL r₂
  have hV_ioi : IntegrableOn V (Ioi (0 : ℝ)) volume := by
    rwa [← integrableOn_Ici_iff_integrableOn_Ioi]
  have hV_nonneg_ae : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] V :=
    (ae_restrict_iff' measurableSet_Ioi).mpr <|
      Eventually.of_forall fun a ha ↦ hV_nonneg a (le_of_lt ha)
  have hV_pos_ioi : 0 < ∫ a in Ioi (0 : ℝ), V a := by rwa [← integral_Ici_eq_integral_Ioi]
  have hsupp_pos : 0 < volume (Function.support V ∩ Ioi (0 : ℝ)) :=
    (setIntegral_pos_iff_support_of_nonneg_ae hV_nonneg_ae hV_ioi).mp hV_pos_ioi
  let g : ℝ → ℝ := fun a ↦ (Real.exp (-r₁ * a) - Real.exp (-r₂ * a)) * V a
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume :=
    IntegrableOn.congr_fun (hi₁.sub hi₂) (fun a _ ↦ by simp [g, sub_mul]) measurableSet_Ioi
  have hg_nonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun a ha ↦ ?_)
    exact mul_nonneg
      (sub_nonneg.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hr) ha)).le)
      (hV_nonneg a ha.le)
  have hg_supp : Function.support g ∩ Ioi (0 : ℝ) = Function.support V ∩ Ioi (0 : ℝ) := by
    ext a
    simp only [mem_inter_iff, Function.mem_support, ne_eq, g, mul_eq_zero, not_or]
    refine ⟨fun ⟨⟨_, hVa⟩, ha⟩ ↦ ⟨hVa, ha⟩, fun ⟨hVa, ha⟩ ↦ ⟨⟨?_, hVa⟩, ha⟩⟩
    exact sub_ne_zero.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hr) ha)).ne'
  have hg_pos : 0 < ∫ a in Ioi (0 : ℝ), g a := by
    rwa [setIntegral_pos_iff_support_of_nonneg_ae hg_nonneg hg_int, hg_supp]
  have hsub : eulerLotkaIntegral V r₁ - eulerLotkaIntegral V r₂ = ∫ a in Ioi (0 : ℝ), g a := by
    rw [eulerLotkaIntegral_def, eulerLotkaIntegral_def, integral_Ici_eq_integral_Ioi,
      integral_Ici_eq_integral_Ioi, ← integral_sub hi₁ hi₂]
    congr 1; ext a; simp [g, sub_mul]
  linarith

/-- If `V` is Lebesgue integrable on `[0, ∞)`, then `eulerLotkaIntegral V r → 0` as `r → +∞`. -/
theorem tendsto_eulerLotkaIntegral_atTop {V : ℝ → ℝ} (hV_int : IntegrableOn V (Ici 0) volume) :
    Tendsto (eulerLotkaIntegral V) atTop (𝓝 0) := by
  have h0 : ∫ a in Ici (0 : ℝ), (0 : ℝ) = 0 := integral_zero _ _
  rw [← h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun a ↦ ‖V a‖) ?_ ?_ hV_int.norm ?_
  · exact Eventually.of_forall fun r ↦
      (by fun_prop : Continuous fun a : ℝ ↦ Real.exp (-r * a)).aestronglyMeasurable.mul
        hV_int.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun a ha ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) ha))
  · have hae : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ ae (volume.restrict (Ici (0 : ℝ))) :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))
    filter_upwards [hae, ae_restrict_mem measurableSet_Ici] with a ha_ne ha_ge
    have ha_pos : 0 < a := lt_of_le_of_ne ha_ge (Ne.symm (by simpa using ha_ne))
    have hlin : Tendsto (fun r : ℝ ↦ -r * a) atTop atBot := by
      simpa using tendsto_neg_atTop_atBot.atBot_mul_const ha_pos
    simpa using (Real.tendsto_exp_atBot.comp hlin).mul_const (V a)

/-- Under nonnegativity, integrability, positive total reproductive mass on `[0, ∞)`, and bounded
reproductive lifespan, `eulerLotkaIntegral V r → +∞` as `r → -∞`. -/
theorem tendsto_eulerLotkaIntegral_atBot {V : ℝ → ℝ} (hV_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ V a)
    (hV_int : IntegrableOn V (Ici 0) volume) (hV_pos : 0 < ∫ a in Ici (0 : ℝ), V a)
    (hL : ∃ L ≥ 0, ∀ a > L, V a = 0) : Tendsto (eulerLotkaIntegral V) atBot atTop := by
  obtain ⟨δ, hδ_pos, hδ_int⟩ := exists_pos_setIntegral_Ici hV_nonneg hV_int hV_pos
  have h_lower : ∀ᶠ r in atBot, Real.exp (-r * δ) * (∫ a in Ici δ, V a) ≤
      eulerLotkaIntegral V r := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with r hr
    have hint_r := integrableOn_exp_neg_mul_of_bdd_support hV_int hL r
    have hV_δ : IntegrableOn V (Ici δ) volume := hV_int.mono_set (Ici_subset_Ici.mpr hδ_pos.le)
    calc Real.exp (-r * δ) * ∫ a in Ici δ, V a
        = ∫ a in Ici δ, Real.exp (-r * δ) * V a := (integral_const_mul _ _).symm
      _ ≤ ∫ a in Ici δ, Real.exp (-r * a) * V a := by
          refine setIntegral_mono_on (hV_δ.const_mul _)
            (hint_r.mono_set (Ici_subset_Ici.mpr hδ_pos.le)) measurableSet_Ici fun a ha ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha (neg_nonneg.mpr hr)))
            (hV_nonneg a (hδ_pos.le.trans ha))
      _ ≤ eulerLotkaIntegral V r := by
          rw [eulerLotkaIntegral_def]
          refine setIntegral_mono_set hint_r ?_
            (Eventually.of_forall (Ici_subset_Ici.mpr hδ_pos.le))
          exact (ae_restrict_iff' measurableSet_Ici).mpr <|
            Eventually.of_forall fun a ha ↦ mul_nonneg (Real.exp_nonneg _) (hV_nonneg a ha)
  have hlin : Tendsto (fun r : ℝ ↦ -r * δ) atBot atTop :=
    tendsto_neg_atBot_atTop.atTop_mul_const hδ_pos
  exact tendsto_atTop_mono' atBot h_lower
    ((Real.tendsto_exp_atTop.comp hlin).atTop_mul_const hδ_int)

/-- Under nonnegativity, integrability, positive total reproductive mass on `[0, ∞)`, and bounded
reproductive lifespan, the continuous Euler–Lotka equation admits a unique real growth rate `r`. -/
theorem existsUnique_isEulerLotkaRate {V : ℝ → ℝ} (hV_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ V a)
    (hV_int : IntegrableOn V (Ici 0) volume) (hV_pos : 0 < ∫ a in Ici (0 : ℝ), V a)
    (hL : ∃ L ≥ 0, ∀ a > L, V a = 0) : ∃! r : ℝ, IsEulerLotkaRate V r := by
  have h_le : eulerLotkaIntegral V ≤ᶠ[atTop] fun _ ↦ (1 : ℝ) :=
    (tendsto_eulerLotkaIntegral_atTop hV_int).eventually (ge_mem_nhds zero_lt_one)
  have h_ge : (fun _ ↦ (1 : ℝ)) ≤ᶠ[atBot] eulerLotkaIntegral V :=
    (tendsto_eulerLotkaIntegral_atBot hV_nonneg hV_int hV_pos hL).eventually_ge_atTop 1
  obtain ⟨r, hr⟩ := intermediate_value_univ₂_eventually₂
    (continuous_eulerLotkaIntegral hV_int hL) continuous_const h_le h_ge
  refine ⟨r, isEulerLotkaRate_iff_eulerLotkaIntegral.mpr hr, fun r' hr' ↦ ?_⟩
  exact (strictAnti_eulerLotkaIntegral hV_nonneg hV_int hV_pos hL).injective
    ((isEulerLotkaRate_iff_eulerLotkaIntegral.mp hr').trans hr.symm)

/-! ### Normalization, probability measure, and degree-zero homogeneity -/

/-- Whenever `0 < eulerLotkaIntegral V r`, the normalized reproductive-age density integrates to
`1` over `[0, ∞)`. -/
theorem integral_normalizedReproductiveDensity {V : ℝ → ℝ} {r : ℝ}
    (h : 0 < eulerLotkaIntegral V r) :
    ∫ a in Ici (0 : ℝ), normalizedReproductiveDensity V r a = 1 := by
  simp only [normalizedReproductiveDensity_apply]
  rw [integral_div, ← eulerLotkaIntegral_def, div_self h.ne']

/-- At an Euler–Lotka rate `r`, `normalizedReproductiveDensity V r` coincides with
`reproductiveDensity V r`. -/
theorem normalizedReproductiveDensity_eq_reproductiveDensity {V : ℝ → ℝ} {r : ℝ}
    (hr : IsEulerLotkaRate V r) :
    normalizedReproductiveDensity V r = reproductiveDensity V r := by
  ext a
  rw [normalizedReproductiveDensity_apply, reproductiveDensity_apply,
    (isEulerLotkaRate_iff.mp hr).2, div_one]

/-- At an Euler–Lotka rate `r`, `reproductiveDensity V r` integrates to `1` over `[0, ∞)`. -/
theorem integral_reproductiveDensity {V : ℝ → ℝ} {r : ℝ} (hr : IsEulerLotkaRate V r) :
    ∫ a in Ici (0 : ℝ), reproductiveDensity V r a = 1 := by
  simpa [reproductiveDensity_def] using (isEulerLotkaRate_iff.mp hr).2

/-- A nonnegative density `p` on `[0, ∞)` with `∫ a in Ici 0, p a = 1` induces a probability
measure via `ageDensityMeasure p`. -/
theorem isProbabilityMeasure_ageDensityMeasure {p : ℝ → ℝ}
    (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hp_int : ∫ a in Ici (0 : ℝ), p a = 1) :
    IsProbabilityMeasure (ageDensityMeasure p) := by
  have hint : IntegrableOn p (Ici 0) volume := by
    by_contra hnot; rw [IntegrableOn] at hnot; rw [integral_undef hnot] at hp_int
    exact zero_ne_one hp_int
  have h_ae : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] p :=
    (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall hp_nonneg)
  refine ⟨?_⟩
  rw [ageDensityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint h_ae, hp_int, ENNReal.ofReal_one]

/-- When `V` is nonnegative on `[0, ∞)` and `r` satisfies Euler–Lotka, `ageDensityMeasure` of
`reproductiveDensity V r` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_ageDensityMeasure_reproductiveDensity {V : ℝ → ℝ} {r : ℝ}
    (hV_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ V a) (hr : IsEulerLotkaRate V r) :
    IsProbabilityMeasure (ageDensityMeasure (reproductiveDensity V r)) :=
  isProbabilityMeasure_ageDensityMeasure
    (fun a ha ↦ by
      rw [reproductiveDensity_apply]
      exact mul_nonneg (Real.exp_nonneg _) (hV_nonneg a ha))
    (integral_reproductiveDensity hr)

/-- Degree-zero homogeneity: multiplying `V` by a nonzero constant `c` leaves
`normalizedReproductiveDensity` at fixed `r` unchanged. -/
theorem normalizedReproductiveDensity_const_mul {V : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) (r : ℝ) :
    normalizedReproductiveDensity (fun a ↦ c * V a) r = normalizedReproductiveDensity V r := by
  ext a; simp only [normalizedReproductiveDensity_apply]
  have hnum : Real.exp (-r * a) * (c * V a) = c * (Real.exp (-r * a) * V a) := by ring
  have hden : (∫ s in Ici (0 : ℝ), Real.exp (-r * s) * (c * V s)) =
      c * ∫ s in Ici (0 : ℝ), Real.exp (-r * s) * V s := by
    rw [← integral_const_mul]; congr 1; ext s; ring
  rw [hnum, hden, mul_div_mul_left _ _ hc]

/-! ### Differential and discrete entropy bridges and uniform-window sign -/

/-- For a measurable nonnegative function `p : ℝ → ℝ` vanishing on `(-∞, 0)` with integrable
`a ↦ p a * log (p a)` on `[0, ∞)`, the canonical Lebesgue differential entropy of
`ageDensityMeasure p` equals `(cycleEntropy 1 p : EReal)`. -/
theorem diffEntropy_ageDensityMeasure {p : ℝ → ℝ} (hp_meas : Measurable p)
    (hp_neg : ∀ a < 0, p a = 0) (hp_nonneg : ∀ a, 0 ≤ p a)
    (h_int : IntegrableOn (fun a ↦ p a * Real.log (p a)) (Ici 0) volume) :
    InformationTheory.diffEntropy (ageDensityMeasure p) = (cycleEntropy 1 p : EReal) := by
  have hμ_eq : ageDensityMeasure p = volume.withDensity (fun a ↦ ENNReal.ofReal (p a)) := by
    ext s hs
    rw [ageDensityMeasure_def, withDensity_apply _ hs, withDensity_apply _ hs,
      Measure.restrict_restrict hs, ← lintegral_indicator (hs.inter measurableSet_Ici),
      ← lintegral_indicator hs]
    congr 1; ext a
    by_cases ha : a ∈ Ici (0 : ℝ)
    · by_cases has : a ∈ s <;> simp [ha, has]
    · by_cases has : a ∈ s <;> [simp [ha, has, hp_neg a (not_le.mp ha)]; simp [ha, has]]
  let μ := volume.withDensity (fun a ↦ ENNReal.ofReal (p a))
  have hrn : μ.rnDeriv volume =ᵐ[volume] fun a ↦ ENNReal.ofReal (p a) :=
    Measure.rnDeriv_withDensity volume hp_meas.ennreal_ofReal
  have hae : (fun a ↦ (μ.rnDeriv volume a).toReal * Real.log (μ.rnDeriv volume a).toReal)
      =ᵐ[volume] fun a ↦ p a * Real.log (p a) := by
    filter_upwards [hrn] with a ha; rw [ha, ENNReal.toReal_ofReal (hp_nonneg a)]
  have hint_compl : IntegrableOn (fun a ↦ p a * Real.log (p a)) (Ici (0 : ℝ))ᶜ volume :=
    integrableOn_zero.congr_fun (fun a ha ↦ by simp [hp_neg a (not_le.mp ha)])
      measurableSet_Ici.compl
  have hint_univ : Integrable (fun a ↦ p a * Real.log (p a)) volume := by
    rw [← integrableOn_univ, ← union_compl_self (Ici (0 : ℝ))]; exact h_int.union hint_compl
  rw [hμ_eq, InformationTheory.diffEntropy_def,
    InformationTheory.relDiffEntropy_of_integrable (withDensity_absolutelyContinuous volume _)
      (hint_univ.congr hae.symm), integral_congr_ae hae]
  congr 1
  have hcompl_zero : ∫ a in (Ici (0 : ℝ))ᶜ, p a * Real.log (p a) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun a ha ↦ by simp [hp_neg a (not_le.mp ha)]
  rw [← integral_add_compl measurableSet_Ici hint_univ, hcompl_zero, add_zero, cycleEntropy_def]
  simp only [one_mul]

/-- For `0 ≤ a₀` and `0 < ε`, the uniform window density on `[a₀, a₀ + ε]` integrates to `1` over
`[0, ∞)`. -/
theorem integral_uniformWindowDensity {a₀ ε : ℝ} (ha₀ : 0 ≤ a₀) (hε : 0 < ε) :
    ∫ a in Ici (0 : ℝ), uniformWindowDensity a₀ ε a = 1 := by
  have heq : uniformWindowDensity a₀ ε = (Icc a₀ (a₀ + ε)).indicator (fun _ ↦ 1 / ε) :=
    funext fun a ↦ by simp [uniformWindowDensity_apply, Set.indicator_apply]
  have hsub : Icc a₀ (a₀ + ε) ∩ Ici (0 : ℝ) = Icc a₀ (a₀ + ε) :=
    inter_eq_left.mpr fun a ha ↦ ha₀.trans ha.1
  rw [show (∫ a in Ici (0 : ℝ), uniformWindowDensity a₀ ε a) =
      ∫ a in Ici (0 : ℝ), (Icc a₀ (a₀ + ε)).indicator (fun _ ↦ 1 / ε) a by rw [heq],
    integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc, hsub,
    setIntegral_const, Real.volume_real_Icc_of_le (by linarith), add_sub_cancel_left, smul_eq_mul,
    mul_one_div_cancel hε.ne']

/-- For `0 ≤ a₀`, `0 < ε`, and `0 < τ`, the continuous cycle entropy of `uniformWindowDensity a₀ ε`
at reference duration `τ` equals `log (ε / τ)`. -/
theorem cycleEntropy_uniformWindowDensity {a₀ ε τ : ℝ}
    (ha₀ : 0 ≤ a₀) (hε : 0 < ε) (hτ : 0 < τ) :
    cycleEntropy τ (uniformWindowDensity a₀ ε) = Real.log (ε / τ) := by
  have heq : (fun a ↦ uniformWindowDensity a₀ ε a * Real.log (τ * uniformWindowDensity a₀ ε a)) =
      (Icc a₀ (a₀ + ε)).indicator (fun _ ↦ (1 / ε) * Real.log (τ / ε)) := by
    ext a
    by_cases ha : a ∈ Icc a₀ (a₀ + ε)
    · simp only [uniformWindowDensity_apply, ha, ↓reduceIte, indicator_of_mem, mul_one_div]
    · simp [uniformWindowDensity_apply, ha]
  have hsub : Icc a₀ (a₀ + ε) ∩ Ici (0 : ℝ) = Icc a₀ (a₀ + ε) :=
    inter_eq_left.mpr fun a ha ↦ ha₀.trans ha.1
  rw [cycleEntropy_def, heq, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, hsub, setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith), add_sub_cancel_left, smul_eq_mul,
    ← mul_assoc, mul_one_div_cancel hε.ne', one_mul, Real.log_div hτ.ne' hε.ne',
    Real.log_div hε.ne' hτ.ne']
  ring

/-- Whenever `0 ≤ a₀` and `0 < ε < τ`, the continuous cycle entropy of `uniformWindowDensity a₀ ε`
at reference duration `τ` is strictly negative. -/
theorem cycleEntropy_uniformWindowDensity_neg {a₀ ε τ : ℝ}
    (ha₀ : 0 ≤ a₀) (hε : 0 < ε) (hετ : ε < τ) :
    cycleEntropy τ (uniformWindowDensity a₀ ε) < 0 := by
  have hτ : 0 < τ := hε.trans hετ
  rw [cycleEntropy_uniformWindowDensity ha₀ hε hτ]
  exact Real.log_neg (div_pos hε hτ) ((div_lt_one hτ).mpr hετ)

/-- Discrete Shannon entropy `∑' j, -P j * log (P j)` is nonnegative whenever `0 ≤ P j ≤ 1` for
all `j : ℕ`. -/
theorem discreteShannonEntropy_nonneg {P : ℕ → ℝ} (h0 : ∀ j, 0 ≤ P j) (h1 : ∀ j, P j ≤ 1) :
    0 ≤ discreteShannonEntropy P := by
  rw [discreteShannonEntropy_def]
  exact tsum_nonneg fun j ↦ Real.negMulLog_nonneg (h0 j) (h1 j)

/-- Discrete Shannon entropy `discreteShannonEntropy P` is nonnegative for every countable
probability distribution `P : ℕ → ℝ` (`0 ≤ P j` and `HasSum P 1`). -/
theorem discreteShannonEntropy_nonneg_of_hasSum {P : ℕ → ℝ}
    (h0 : ∀ j, 0 ≤ P j) (hP : HasSum P 1) : 0 ≤ discreteShannonEntropy P :=
  discreteShannonEntropy_nonneg h0 fun j ↦
    hP.tsum_eq ▸ Summable.le_tsum hP.summable j fun k _ ↦ h0 k

/-- Bridge between `InformationTheory.shannonEntropy` on `ℕ` (with density `P` against counting
measure) and `ENNReal.ofReal (discreteShannonEntropy P)` when `0 ≤ P j ≤ 1` and
`j ↦ Real.negMulLog (P j)` is summable. -/
theorem shannonEntropy_withDensity_count {P : ℕ → ℝ} (h0 : ∀ j, 0 ≤ P j) (h1 : ∀ j, P j ≤ 1)
    (hsum : Summable (fun j ↦ Real.negMulLog (P j))) :
    InformationTheory.shannonEntropy
        ((Measure.count : Measure ℕ).withDensity fun j ↦ ENNReal.ofReal (P j)) =
      ENNReal.ofReal (discreteShannonEntropy P) := by
  rw [InformationTheory.shannonEntropy_def, discreteShannonEntropy_def,
    ENNReal.ofReal_tsum_of_nonneg (fun j ↦ Real.negMulLog_nonneg (h0 j) (h1 j)) hsum]
  refine tsum_congr fun j ↦ ?_
  congr 2
  rw [Measure.real, withDensity_apply _ (measurableSet_singleton j), lintegral_singleton,
    Measure.count_singleton, mul_one, ENNReal.toReal_ofReal (h0 j)]

/-- For a countable probability distribution `P : ℕ → ℝ` (`0 ≤ P j` and `HasSum P 1`) with summable
entropy terms, `InformationTheory.shannonEntropy` of `(Measure.count).withDensity (ofReal ∘ P)`
equals `ENNReal.ofReal (discreteShannonEntropy P)`. -/
theorem shannonEntropy_withDensity_count_of_hasSum {P : ℕ → ℝ}
    (h0 : ∀ j, 0 ≤ P j) (hP : HasSum P 1) (hsum : Summable (fun j ↦ Real.negMulLog (P j))) :
    InformationTheory.shannonEntropy
        ((Measure.count : Measure ℕ).withDensity fun j ↦ ENNReal.ofReal (P j)) =
      ENNReal.ofReal (discreteShannonEntropy P) :=
  shannonEntropy_withDensity_count h0
    (fun j ↦ hP.tsum_eq ▸ Summable.le_tsum hP.summable j fun k _ ↦ h0 k) hsum

/-! ### Growth-rate decomposition into evolutionary entropy and reproductive potential -/

/-- If `0 < generationTime p`, the first-moment integrand `a ↦ a * p a` is Lebesgue integrable on
`[0, ∞)`. -/
theorem integrableOn_mul_of_generationTime_pos {p : ℝ → ℝ} (hT : 0 < generationTime p) :
    IntegrableOn (fun a ↦ a * p a) (Ici 0) volume := by
  by_contra hnot; rw [IntegrableOn] at hnot
  exact hT.ne' (by rw [generationTime_def, integral_undef hnot])

/-- For `0 < τ`, nonnegative `V` on `[0, ∞)`, positive finite generation time of
`reproductiveDensity V r`, and integrable entropy integrand on `[0, ∞)`, the reproductive
potential equals `r - evolutionaryEntropy τ (reproductiveDensity V r)`. -/
theorem reproductivePotential_eq_sub {τ r : ℝ} {V : ℝ → ℝ} (hτ : 0 < τ)
    (hV_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ V a)
    (hT : 0 < generationTime (reproductiveDensity V r))
    (hS : IntegrableOn
      (fun a ↦ reproductiveDensity V r a * Real.log (τ * reproductiveDensity V r a))
      (Ici 0) volume) :
    reproductivePotential τ V (reproductiveDensity V r) =
      r - evolutionaryEntropy τ (reproductiveDensity V r) := by
  set p := reproductiveDensity V r
  have hT_int : IntegrableOn (fun a ↦ r * (a * p a)) (Ici 0) volume :=
    (integrableOn_mul_of_generationTime_pos hT).const_mul r
  have h_ptwise : ∀ a ∈ Ici (0 : ℝ),
      p a * Real.log (τ * V a) = r * (a * p a) + p a * Real.log (τ * p a) := by
    intro a ha
    rcases (hV_nonneg a ha).eq_or_lt with hV0 | hVpos
    · simp [p, reproductiveDensity_apply, ← hV0]
    · have hp_pos : 0 < p a := by
        simpa [p, reproductiveDensity_apply] using mul_pos (Real.exp_pos _) hVpos
      have hV_eq : τ * V a = Real.exp (r * a) * (τ * p a) := by
        simp only [p, reproductiveDensity_apply]
        calc τ * V a = Real.exp (r * a + (-r * a)) * (τ * V a) := by simp
          _ = Real.exp (r * a) * (τ * (Real.exp (-r * a) * V a)) := by rw [Real.exp_add]; ring
      rw [hV_eq, Real.log_mul (Real.exp_ne_zero _) (mul_pos hτ hp_pos).ne', Real.log_exp]; ring
  rw [reproductivePotential_def, evolutionaryEntropy_def, cycleEntropy_def,
    setIntegral_congr_fun measurableSet_Ici h_ptwise, integral_add hT_int hS, integral_const_mul,
    ← generationTime_def, add_div, mul_div_cancel_right₀ r hT.ne', neg_div, sub_neg_eq_add]

/-- Growth decomposition: under `0 < τ`, nonnegativity of `V` on `[0, ∞)`, positive finite
generation time of `reproductiveDensity V r`, and integrability of the cycle-entropy integrand,
the growth rate `r` equals the sum of evolutionary entropy and reproductive potential. -/
theorem potential_decomposition {τ r : ℝ} {V : ℝ → ℝ} (hτ : 0 < τ)
    (hV_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ V a)
    (hT : 0 < generationTime (reproductiveDensity V r))
    (hS : IntegrableOn
      (fun a ↦ reproductiveDensity V r a * Real.log (τ * reproductiveDensity V r a))
      (Ici 0) volume) :
    r = evolutionaryEntropy τ (reproductiveDensity V r) +
      reproductivePotential τ V (reproductiveDensity V r) := by
  rw [reproductivePotential_eq_sub hτ hV_nonneg hT hS]; ring

/-- Growth decomposition stated for `normalizedReproductiveDensity V r` at an Euler–Lotka rate
`r`. -/
theorem potential_decomposition_normalized {τ r : ℝ} {V : ℝ → ℝ} (hτ : 0 < τ)
    (hV_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ V a) (hr : IsEulerLotkaRate V r)
    (hT : 0 < generationTime (normalizedReproductiveDensity V r))
    (hS : IntegrableOn (fun a ↦ normalizedReproductiveDensity V r a *
      Real.log (τ * normalizedReproductiveDensity V r a)) (Ici 0) volume) :
    r = evolutionaryEntropy τ (normalizedReproductiveDensity V r) +
      reproductivePotential τ V (normalizedReproductiveDensity V r) := by
  rw [normalizedReproductiveDensity_eq_reproductiveDensity hr] at hT hS ⊢
  exact potential_decomposition hτ hV_nonneg hT hS

/-! ### Coordinate-scaling identities under a linear change of temporal unit -/

/-- The net reproductive function commutes with linear rescaling of survivorship and fertility
rate: `Ṽ = l̃ * m̃`. -/
theorem scaleNetReproductive_netReproductiveFunction (c : ℝ) (l m : ℝ → ℝ) :
    scaleNetReproductive c (netReproductiveFunction l m) =
      netReproductiveFunction (scaleSurvivorship c l) (scaleFertility c m) := by
  ext a; simp only [scaleNetReproductive_apply, netReproductiveFunction_apply,
    scaleSurvivorship_apply, scaleFertility_apply]; ring

/-- Linear coordinate scaling `x ↦ (1 / c) * f (x / c)` for `0 < c` preserves `IntegrableOn` on
`[0, ∞)`. -/
theorem integrableOn_scale_Ici_iff {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    IntegrableOn (fun x ↦ (1 / c) * f (x / c)) (Ici (0 : ℝ)) volume ↔
      IntegrableOn f (Ici (0 : ℝ)) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi, integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨fun hg ↦ ?_, fun hf ↦ ?_⟩
  · have hg' : IntegrableOn (fun x ↦ f (c⁻¹ * x)) (Ioi (0 : ℝ)) volume := by
      refine IntegrableOn.congr_fun (hg.const_mul c) (fun x _ ↦ ?_) measurableSet_Ioi
      rw [← mul_assoc, mul_one_div_cancel hc.ne', one_mul, div_eq_inv_mul]
    simpa using (integrableOn_Ioi_comp_mul_left_iff f 0 (inv_pos.mpr hc)).mp hg'
  · have hf0 : IntegrableOn f (Ioi (c⁻¹ * 0)) volume := by simpa using hf
    have hf' := (integrableOn_Ioi_comp_mul_left_iff f 0 (inv_pos.mpr hc)).mpr hf0
    refine IntegrableOn.congr_fun (hf'.const_mul (1 / c)) (fun x _ ↦ ?_) measurableSet_Ioi
    rw [← div_eq_inv_mul]

/-- Change of variables `x = c * a` (`0 < c`) on `[0, ∞)`:
`∫ x in Ici 0, (1 / c) * f (x / c) = ∫ a in Ici 0, f a`. -/
theorem integral_scale_Ici {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    (∫ x in Ici (0 : ℝ), (1 / c) * f (x / c)) = ∫ a in Ici (0 : ℝ), f a := by
  have h1 : (fun x ↦ f (x / c)) = fun x ↦ f (c⁻¹ * x) :=
    funext fun x ↦ congrArg f (div_eq_inv_mul x c)
  rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi, integral_const_mul, h1,
    integral_comp_mul_left_Ioi f 0 (inv_pos.mpr hc), inv_inv, mul_zero, smul_eq_mul, ← mul_assoc,
    one_div_mul_cancel hc.ne', one_mul]

/-- The Euler–Lotka Laplace integral is invariant under simultaneous rescaling of `V` and `r` by
`c > 0`. -/
theorem eulerLotkaIntegral_scale {c : ℝ} (hc : 0 < c) (V : ℝ → ℝ) (r : ℝ) :
    eulerLotkaIntegral (scaleNetReproductive c V) (scaleRate c r) = eulerLotkaIntegral V r := by
  symm; rw [eulerLotkaIntegral_def, eulerLotkaIntegral_def, ← integral_scale_Ici hc]
  congr 1; ext x; simp only [scaleRate_apply, scaleNetReproductive_apply]
  have hexp : -r * (x / c) = -(r / c) * x := by ring
  rw [hexp]; ring

/-- For `0 < c`, `r / c` satisfies the Euler–Lotka equation for `scaleNetReproductive c V` if and
only if `r` satisfies the Euler–Lotka equation for `V`. -/
theorem isEulerLotkaRate_scale {c : ℝ} (hc : 0 < c) {V : ℝ → ℝ} {r : ℝ} :
    IsEulerLotkaRate (scaleNetReproductive c V) (scaleRate c r) ↔ IsEulerLotkaRate V r := by
  rw [isEulerLotkaRate_iff_eulerLotkaIntegral, isEulerLotkaRate_iff_eulerLotkaIntegral,
    eulerLotkaIntegral_scale hc]

/-- Rescaling `V` and `r` transforms `reproductiveDensity` by `scaleDensity c`. -/
theorem reproductiveDensity_scale (c : ℝ) (V : ℝ → ℝ) (r : ℝ) :
    reproductiveDensity (scaleNetReproductive c V) (scaleRate c r) =
      scaleDensity c (reproductiveDensity V r) := by
  ext a
  simp only [reproductiveDensity_apply, scaleRate_apply, scaleNetReproductive_apply,
    scaleDensity_apply]
  have hexp : -(r / c) * a = -r * (a / c) := by ring
  rw [hexp]; ring

/-- Pushing forward `ageDensityMeasure p` along `a ↦ c * a` (`0 < c`) yields
`ageDensityMeasure (scaleDensity c p)`, expressing `p̃(ã) dã = p(a) da` as an equality of
measures. -/
theorem ageDensityMeasure_map_mul {c : ℝ} (hc : 0 < c) (p : ℝ → ℝ) :
    (ageDensityMeasure p).map (fun a ↦ c * a) = ageDensityMeasure (scaleDensity c p) := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.mulLeft₀ c hc.ne'
  have he : (e : ℝ → ℝ) = fun a ↦ c * a := rfl
  have he_symm : ∀ x : ℝ, e.symm x = x / c := fun x ↦ (div_eq_inv_mul x c).symm
  have hmap_restrict : (volume.restrict (Ici (0 : ℝ))).map e =
      ENNReal.ofReal (1 / c) • volume.restrict (Ici (0 : ℝ)) := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, Measure.restrict_apply (hs.preimage e.measurable),
      smul_apply, Measure.restrict_apply hs, smul_eq_mul]
    have hset : e ⁻¹' s ∩ Ici (0 : ℝ) = e ⁻¹' (s ∩ Ici (0 : ℝ)) := by
      ext a; simp [he, mul_nonneg_iff, hc.le, not_le_of_gt hc]
    rw [hset, ← Measure.map_apply e.measurable (hs.inter measurableSet_Ici), he,
      Real.map_volume_mul_left hc.ne', smul_apply, smul_eq_mul, abs_of_pos (inv_pos.mpr hc),
      one_div]
  rw [← he, ageDensityMeasure_def, ageDensityMeasure_def, e.map_withDensity, hmap_restrict,
    withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1; ext x
  rw [Pi.smul_apply, smul_eq_mul, he_symm, scaleDensity_apply,
    ENNReal.ofReal_mul (one_div_nonneg.mpr hc.le)]

/-! ### Transformation of cycle entropy, generation time, and evolutionary entropy -/

/-- Under a linear time-unit scaling `ã = c * a` (`0 < c`) with matching reference numerical value
`τ̃ = c * τ`, continuous cycle entropy is invariant: `S̃ = S`. -/
theorem cycleEntropy_scale {c : ℝ} (hc : 0 < c) (τ : ℝ) (p : ℝ → ℝ) :
    cycleEntropy (scaleReference c τ) (scaleDensity c p) = cycleEntropy τ p := by
  symm; rw [cycleEntropy_def, cycleEntropy_def, ← integral_scale_Ici hc]
  congr 2; ext x; simp only [scaleDensity_apply, scaleReference_apply]
  have harg : c * τ * (1 / c * p (x / c)) = τ * p (x / c) := by field_simp
  rw [harg, mul_assoc]

/-- Under a linear time-unit scaling `ã = c * a` (`0 < c`), generation time scales as
`T̃ = c * T`. -/
theorem generationTime_scale {c : ℝ} (hc : 0 < c) (p : ℝ → ℝ) :
    generationTime (scaleDensity c p) = c * generationTime p := by
  symm; rw [generationTime_def, generationTime_def, ← integral_scale_Ici hc, ← integral_const_mul]
  congr 1; ext x; simp only [scaleDensity_apply]; field_simp

/-- Under a linear time-unit scaling `ã = c * a` (`0 < c`) with `τ̃ = c * τ`, evolutionary entropy
scales as an inverse-time rate: `H̃ = H / c`. -/
theorem evolutionaryEntropy_scale {c : ℝ} (hc : 0 < c) (τ : ℝ) (p : ℝ → ℝ) :
    evolutionaryEntropy (scaleReference c τ) (scaleDensity c p) = evolutionaryEntropy τ p / c := by
  rw [evolutionaryEntropy_def, evolutionaryEntropy_def, cycleEntropy_scale hc,
    generationTime_scale hc, div_mul_eq_div_div_swap]

/-- Combined linear time-scaling laws for cycle entropy, generation time, and evolutionary entropy
under `ã = c * a` (`0 < c`) and `τ̃ = c * τ`. -/
theorem reference_scale_change {c : ℝ} (hc : 0 < c) (τ : ℝ) (p : ℝ → ℝ) :
    cycleEntropy (scaleReference c τ) (scaleDensity c p) = cycleEntropy τ p ∧
      generationTime (scaleDensity c p) = c * generationTime p ∧
      evolutionaryEntropy (scaleReference c τ) (scaleDensity c p) =
        evolutionaryEntropy τ p / c :=
  ⟨cycleEntropy_scale hc τ p, generationTime_scale hc p, evolutionaryEntropy_scale hc τ p⟩

/-! ### Reproductive potential under changes of temporal unit and reference duration -/

/-- Under a linear time-unit scaling `ã = c * a` (`0 < c`) with `τ̃ = c * τ`, reproductive
potential scales as an inverse-time rate: `Φ̃_{τ̃} = Φ_τ / c`. -/
theorem reproductivePotential_scale {c : ℝ} (hc : 0 < c) (τ : ℝ) (V p : ℝ → ℝ) :
    reproductivePotential (scaleReference c τ) (scaleNetReproductive c V) (scaleDensity c p) =
      reproductivePotential τ V p / c := by
  rw [reproductivePotential_def, reproductivePotential_def, generationTime_scale hc,
    ← div_mul_eq_div_div_swap]
  congr 1; symm; rw [← integral_scale_Ici hc]; congr 1; ext x
  simp only [scaleDensity_apply, scaleReference_apply, scaleNetReproductive_apply]
  have harg : c * τ * (1 / c * V (x / c)) = τ * V (x / c) := by field_simp
  rw [harg, mul_assoc]

/-- Replacing a positive reference duration `τ₁ > 0` by `τ₂ > 0` preserves integrability of
`a ↦ p a * log (τ * p a)` on `[0, ∞)` whenever `p ≥ 0` is integrable on `[0, ∞)`. -/
theorem integrableOn_mul_log_of_change_reference {τ₁ τ₂ : ℝ} {p : ℝ → ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hS₁ : IntegrableOn (fun a ↦ p a * Real.log (τ₁ * p a)) (Ici 0) volume) :
    IntegrableOn (fun a ↦ p a * Real.log (τ₂ * p a)) (Ici 0) volume := by
  refine (hS₁.add (hp_int.const_mul (Real.log (τ₂ / τ₁)))).congr_fun (fun a ha ↦ ?_)
    measurableSet_Ici
  simp only [Pi.add_apply]
  rcases (hp_nonneg a ha).eq_or_lt with hp0 | hp_pos
  · simp [← hp0]
  · have harg : τ₂ * p a = (τ₁ * p a) * (τ₂ / τ₁) := by field_simp
    rw [harg, Real.log_mul (mul_pos hτ₁ hp_pos).ne' (div_pos hτ₂ hτ₁).ne']; ring

/-- At fixed age coordinate, changing the reference duration from `τ₁ > 0` to `τ₂ > 0` shifts
continuous cycle entropy of a probability density `p` on `[0, ∞)` by `-log (τ₂ / τ₁)`. -/
theorem cycleEntropy_change_reference {τ₁ τ₂ : ℝ} {p : ℝ → ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_prob : ∫ a in Ici (0 : ℝ), p a = 1)
    (hS₁ : IntegrableOn (fun a ↦ p a * Real.log (τ₁ * p a)) (Ici 0) volume) :
    cycleEntropy τ₂ p = cycleEntropy τ₁ p - Real.log (τ₂ / τ₁) := by
  have hp_int : IntegrableOn p (Ici 0) volume := by
    by_contra hnot; rw [IntegrableOn] at hnot; rw [integral_undef hnot] at hp_prob
    exact zero_ne_one hp_prob
  have h_ptwise : ∀ a ∈ Ici (0 : ℝ),
      p a * Real.log (τ₂ * p a) = p a * Real.log (τ₁ * p a) + Real.log (τ₂ / τ₁) * p a := by
    intro a ha
    rcases (hp_nonneg a ha).eq_or_lt with hp0 | hp_pos
    · simp [← hp0]
    · have harg : τ₂ * p a = (τ₁ * p a) * (τ₂ / τ₁) := by field_simp
      rw [harg, Real.log_mul (mul_pos hτ₁ hp_pos).ne' (div_pos hτ₂ hτ₁).ne']; ring
  rw [cycleEntropy_def, cycleEntropy_def, setIntegral_congr_fun measurableSet_Ici h_ptwise,
    integral_add hS₁ (hp_int.const_mul _), integral_const_mul, hp_prob, mul_one]; ring

/-- At fixed age coordinate, changing the reference duration from `τ₁ > 0` to `τ₂ > 0` shifts
evolutionary entropy of a probability density `p` on `[0, ∞)` by
`-log (τ₂ / τ₁) / generationTime p`. -/
theorem evolutionaryEntropy_change_reference {τ₁ τ₂ : ℝ} {p : ℝ → ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_prob : ∫ a in Ici (0 : ℝ), p a = 1)
    (hS₁ : IntegrableOn (fun a ↦ p a * Real.log (τ₁ * p a)) (Ici 0) volume) :
    evolutionaryEntropy τ₂ p =
      evolutionaryEntropy τ₁ p - Real.log (τ₂ / τ₁) / generationTime p := by
  rw [evolutionaryEntropy_def, evolutionaryEntropy_def,
    cycleEntropy_change_reference hτ₁ hτ₂ hp_nonneg hp_prob hS₁, sub_div]

/-- At fixed age coordinate and Euler–Lotka rate `r` (which is independent of `τ`), changing the
reference duration from `τ₁ > 0` to `τ₂ > 0` shifts the reproductive potential by
`+log (τ₂ / τ₁) / generationTime (reproductiveDensity V r)`. -/
theorem reproductivePotential_change_reference {τ₁ τ₂ r : ℝ} {V : ℝ → ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hV_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ V a)
    (hr : IsEulerLotkaRate V r) (hT : 0 < generationTime (reproductiveDensity V r))
    (hS₁ : IntegrableOn
      (fun a ↦ reproductiveDensity V r a * Real.log (τ₁ * reproductiveDensity V r a))
      (Ici 0) volume) :
    reproductivePotential τ₂ V (reproductiveDensity V r) =
      reproductivePotential τ₁ V (reproductiveDensity V r) +
        Real.log (τ₂ / τ₁) / generationTime (reproductiveDensity V r) := by
  have hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ reproductiveDensity V r a := fun a ha ↦ by
    rw [reproductiveDensity_apply]; exact mul_nonneg (Real.exp_nonneg _) (hV_nonneg a ha)
  have hp_int : IntegrableOn (reproductiveDensity V r) (Ici 0) volume := by
    simpa [reproductiveDensity_def] using (isEulerLotkaRate_iff.mp hr).1
  have hS₂ := integrableOn_mul_log_of_change_reference hτ₁ hτ₂ hp_nonneg hp_int hS₁
  have hΦ₁ := reproductivePotential_eq_sub hτ₁ hV_nonneg hT hS₁
  have hΦ₂ := reproductivePotential_eq_sub hτ₂ hV_nonneg hT hS₂
  have hH := evolutionaryEntropy_change_reference hτ₁ hτ₂ hp_nonneg
    (integral_reproductiveDensity hr) hS₁
  linarith

/-- Invariance of the Euler–Lotka growth rate `r = H_τ + Φ_τ` under replacement of the positive
reference duration `τ₁ > 0` by `τ₂ > 0`: the opposing `±log (τ₂ / τ₁) / T` shifts of `H_τ` and
`Φ_τ` cancel, leaving `r` unchanged. -/
theorem evolutionaryEntropy_add_reproductivePotential_change_reference {τ₁ τ₂ r : ℝ} {V : ℝ → ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hV_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ V a)
    (hr : IsEulerLotkaRate V r) (hT : 0 < generationTime (reproductiveDensity V r))
    (hS₁ : IntegrableOn
      (fun a ↦ reproductiveDensity V r a * Real.log (τ₁ * reproductiveDensity V r a))
      (Ici 0) volume) :
    evolutionaryEntropy τ₂ (reproductiveDensity V r) +
        reproductivePotential τ₂ V (reproductiveDensity V r) = r ∧
      evolutionaryEntropy τ₁ (reproductiveDensity V r) +
        reproductivePotential τ₁ V (reproductiveDensity V r) = r := by
  have hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ reproductiveDensity V r a := fun a ha ↦ by
    rw [reproductiveDensity_apply]; exact mul_nonneg (Real.exp_nonneg _) (hV_nonneg a ha)
  have hp_int : IntegrableOn (reproductiveDensity V r) (Ici 0) volume := by
    simpa [reproductiveDensity_def] using (isEulerLotkaRate_iff.mp hr).1
  have hS₂ := integrableOn_mul_log_of_change_reference hτ₁ hτ₂ hp_nonneg hp_int hS₁
  exact ⟨(potential_decomposition hτ₂ hV_nonneg hT hS₂).symm,
    (potential_decomposition hτ₁ hV_nonneg hT hS₁).symm⟩

end Papers.arxiv_2610_15466
