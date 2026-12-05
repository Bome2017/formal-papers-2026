module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, Zhipeng Lu, "On Completion
   Times under Memoryless Catastrophe", arXiv:2609.16566, https://arxiv.org/abs/2609.16566.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2609_16566.BridgeSharpBound
public import Papers.arxiv_2609_16566.MultiPhaseBase
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
import TauCeti.Probability.Independence.InfinitePi

/-!
# Multi-Phase Phase Transition, Alpha Asymptotics, and Exponential Kolmogorov Rate

This module formalizes §7.2 of
`arXiv:2609.16566` under standard Lean axioms, publicly re-exporting `MultiPhaseBase`:
1. **Perturbation parameter `memAlpha` specialization and asymptotics**: proves the closed form
   `memAlpha (multiPhaseBaseLaw r pStep) q = ρ ^ r * ((1 - q) * σ - q * r) / (σ * (1 - ρ ^ r))`
   and the exact asymptotic equivalence `|α| ~ (q * r / σ) * ρ ^ r` as `r → ∞`.
2. **Gaussian-to-exponential phase transition**: proves weak convergence of the standardized base
   law `standardizedMultiPhaseBaseLaw r pStep` without catastrophe to `gaussianReal 0 1` via
   `tendstoInDistribution_sum_mul_of_identDistrib`, paired with weak convergence under fixed
   catastrophe rate `q` of `normalizedCompletionLaw (multiPhaseBaseLaw (r + 1) pStep) q` to
   `expMeasure 1`.
3. **Exponentially fast sharp two-sided Kolmogorov rate**: proves `Θ(r * ρ ^ r)` two-sided
   Kolmogorov–Smirnov bounds from Theorem 4.15.

## Main declarations

* `Papers.arxiv_2609_16566.memAlpha_multiPhaseBaseLaw`,
  `tendsto_abs_memAlpha_multiPhaseBaseLaw_div` — closed form and asymptotics for `memAlpha`.
* `Papers.arxiv_2609_16566.standardizedMultiPhaseBaseLaw`,
  `tendsto_standardizedMultiPhaseBaseLaw_gaussianReal`,
  `tendsto_normalizedCompletionLaw_multiPhaseBaseLaw_expMeasure`,
  `multiPhase_gaussian_to_exponential_phase_transition` — Gaussian-to-exponential phase
  transition.
* `Papers.arxiv_2609_16566.exists_two_sided_kolmogorovSmirnovDist_multiPhaseBaseLaw` — sharp
  two-sided exponential Kolmogorov rate `Θ(r * ρ ^ r)`.

## Source correspondence

* `arXiv:2609.16566`, §7.2.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### §7.2 Phase Transition, Alpha Asymptotics, and Exponential Kolmogorov Rate -/

/-- Exact closed form for `memAlpha (multiPhaseBaseLaw r pStep) q`:
`α = ρ ^ r * ((1 - q) * σ - q * r) / (σ * (1 - ρ ^ r))`. -/
theorem memAlpha_multiPhaseBaseLaw {r : ℕ} (hr : 1 ≤ r) {pStep q : ℝ}
    (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    memAlpha (multiPhaseBaseLaw r pStep) q =
      mpRho pStep q ^ r * ((1 - q) * mpSigma pStep q - q * (r : ℝ)) /
        (mpSigma pStep q * (1 - mpRho pStep q ^ r)) := by
  have hσ := mpSigma_mem_Ioo hp hq
  have hρ := mpRho_mem_Ioo hp hq
  have hs_ne : 1 - q ≠ 0 := (sub_pos.mpr hq.2).ne'
  have hσ_ne : mpSigma pStep q ≠ 0 := hσ.1.ne'
  have h1ρ_ne : 1 - mpRho pStep q ^ r ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hρ.1.le hρ.2 (by omega))).ne'
  rw [memAlpha_apply, memSuccessProb_multiPhaseBaseLaw r hp hq,
    memJet_multiPhaseBaseLaw_one r hp hq]
  field_simp [hs_ne, hσ_ne, h1ρ_ne]

/-- Asymptotic equivalence `|α| ~ (q * r / σ) * ρ ^ r` as `r → ∞`. -/
theorem tendsto_abs_memAlpha_multiPhaseBaseLaw_div {pStep q : ℝ}
    (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun r : ℕ ↦
        |memAlpha (multiPhaseBaseLaw r pStep) q| /
          ((q * (r : ℝ) / mpSigma pStep q) * mpRho pStep q ^ r))
      atTop (𝓝 1) := by
  have hσ := mpSigma_mem_Ioo hp hq
  have hρ := mpRho_mem_Ioo hp hq
  have h1ρ_tend : Tendsto (fun r : ℕ ↦ 1 - mpRho pStep q ^ r) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2)
  have hinv_r : Tendsto (fun r : ℕ ↦ (1 - q) * mpSigma pStep q / (q * (r : ℝ))) atTop (𝓝 0) := by
    have h_inv : Tendsto (fun r : ℕ ↦ (r : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) _ _)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      h_inv.const_mul ((1 - q) * mpSigma pStep q / q)
  have hnum_tend :
      Tendsto (fun r : ℕ ↦ |((1 - q) * mpSigma pStep q / (q * (r : ℝ))) - 1|) atTop (𝓝 1) := by
    simpa using (hinv_r.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1))).abs
  have hquot_tend :
      Tendsto (fun r : ℕ ↦
        |((1 - q) * mpSigma pStep q / (q * (r : ℝ))) - 1| / (1 - mpRho pStep q ^ r))
        atTop (𝓝 1) := by
    simpa only [Pi.div_def, div_one] using hnum_tend.div h1ρ_tend one_ne_zero
  refine hquot_tend.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hρr_pos : 0 < mpRho pStep q ^ r := pow_pos hρ.1 r
  have h1ρ_pos : 0 < 1 - mpRho pStep q ^ r := sub_pos.mpr (pow_lt_one₀ hρ.1.le hρ.2 (by omega))
  have hσ_pos : 0 < mpSigma pStep q := hσ.1
  have hq_pos : 0 < q := hq.1
  rw [memAlpha_multiPhaseBaseLaw hr hp hq, abs_div, abs_mul,
    abs_of_pos hρr_pos, abs_of_pos (mul_pos hσ_pos h1ρ_pos)]
  have hsplit : (1 - q) * mpSigma pStep q - q * (r : ℝ) =
      (q * (r : ℝ)) * (((1 - q) * mpSigma pStep q / (q * (r : ℝ))) - 1) := by
    field_simp
  rw [hsplit, abs_mul, abs_of_pos (mul_pos hq_pos hr_pos)]
  field_simp

/-- Standardized base completion law `(T₀ - r / pStep) / √(r * (1 - pStep) / pStep ^ 2)` on `ℝ`
without catastrophe. -/
def standardizedMultiPhaseBaseLaw (r : ℕ) (pStep : ℝ) : Measure ℝ :=
  (multiPhaseBaseLaw r pStep).map
    (fun t : ℕ ↦ ((t : ℝ) - (r : ℝ) / pStep) / Real.sqrt ((r : ℝ) * (1 - pStep) / pStep ^ 2))

/-- Unapplied defining equation for `standardizedMultiPhaseBaseLaw`. -/
theorem standardizedMultiPhaseBaseLaw_def :
    standardizedMultiPhaseBaseLaw = fun (r : ℕ) (pStep : ℝ) ↦
      (multiPhaseBaseLaw r pStep).map
        (fun t : ℕ ↦ ((t : ℝ) - (r : ℝ) / pStep) /
          Real.sqrt ((r : ℝ) * (1 - pStep) / pStep ^ 2)) := by
  rfl

@[simp]
theorem standardizedMultiPhaseBaseLaw_apply (r : ℕ) (pStep : ℝ) :
    standardizedMultiPhaseBaseLaw r pStep =
      (multiPhaseBaseLaw r pStep).map
        (fun t : ℕ ↦ ((t : ℝ) - (r : ℝ) / pStep) /
          Real.sqrt ((r : ℝ) * (1 - pStep) / pStep ^ 2)) := by
  rfl

/-- `standardizedMultiPhaseBaseLaw r pStep` is a probability measure on `ℝ` for `pStep ∈ (0, 1)`.
-/
theorem isProbabilityMeasure_standardizedMultiPhaseBaseLaw (r : ℕ) {pStep : ℝ}
    (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (standardizedMultiPhaseBaseLaw r pStep) := by
  let _ := isProbabilityMeasure_multiPhaseBaseLaw r hp
  exact ⟨by
    rw [standardizedMultiPhaseBaseLaw_apply, Measure.map_apply .of_discrete MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

private lemma memLp_and_moments_geom1Law {pStep : ℝ} (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) :
    MemLp (fun x : ℕ ↦ (x : ℝ)) 2 (geom1Law pStep) ∧
      ∫ x : ℕ, (x : ℝ) ∂(geom1Law pStep) = 1 / pStep ∧
      variance (fun x : ℕ ↦ (x : ℝ)) (geom1Law pStep) = (1 - pStep) / pStep ^ 2 := by
  let _ := isProbabilityMeasure_geom1Law pStep
  let p_ui : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one pStep
  have hp_coe : (p_ui : ℝ) = pStep := by
    dsimp [p_ui]; rw [Set.coe_projIcc, min_eq_right hp.2.le, max_eq_right hp.1.le]
  have hp_ne : p_ui ≠ 0 := fun h0 ↦ hp.1.ne' (by rw [← hp_coe, h0]; rfl)
  have hcast : (geom1Law pStep).map (Nat.cast : ℕ → ℝ) =
      ((geometricMeasure p_ui).map (Nat.cast : ℕ → ℝ)).map (fun x : ℝ ↦ x + 1) := by
    rw [geom1Law_apply_eq, Measure.map_map .of_discrete .of_discrete,
      Measure.map_map (by fun_prop) .of_discrete]
    congr 1; ext k; simp
  have hmem2 : MemLp (id : ℝ → ℝ) 2 ((geometricMeasure p_ui).map (Nat.cast : ℕ → ℝ)) := by
    rw [geometricMeasure_eq_negativeBinomialMeasure_one p_ui hp_ne]
    exact memLp_id_map_cast_negativeBinomialMeasure 2
  have hmem_geom : MemLp (fun x : ℕ ↦ (x : ℝ)) 2 (geom1Law pStep) := by
    have hmem_cast : MemLp (id : ℝ → ℝ) 2 ((geom1Law pStep).map (Nat.cast : ℕ → ℝ)) := by
      rw [hcast, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
      exact hmem2.add (memLp_const _)
    exact (memLp_map_measure_iff aestronglyMeasurable_id .of_discrete).mp hmem_cast
  refine ⟨hmem_geom, ?_, ?_⟩
  · rw [← integral_map (f := fun y : ℝ ↦ y) .of_discrete aestronglyMeasurable_id,
      hcast, integral_map (f := fun y : ℝ ↦ y) (by fun_prop) aestronglyMeasurable_id]
    change (∫ x : ℝ, (id x + (1 : ℝ)) ∂((geometricMeasure p_ui).map (Nat.cast : ℕ → ℝ))) = 1 / pStep
    rw [integral_add (hmem2.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    change (∫ x : ℝ, x ∂((geometricMeasure p_ui).map (Nat.cast : ℕ → ℝ))) + 1 = 1 / pStep
    rw [integral_id_map_cast_geometricMeasure, hp_coe]
    have hp0 : pStep ≠ 0 := hp.1.ne'
    field_simp; ring
  · have hid1 : IdentDistrib (fun x : ℕ ↦ (x : ℝ)) (id : ℝ → ℝ)
        (geom1Law pStep) ((geom1Law pStep).map (Nat.cast : ℕ → ℝ)) :=
      ⟨Measurable.of_discrete.aemeasurable, aemeasurable_id, by rw [Measure.map_id]⟩
    have hid2 : IdentDistrib (id : ℝ → ℝ) (fun x : ℝ ↦ x + 1)
        (((geometricMeasure p_ui).map (Nat.cast : ℕ → ℝ)).map (fun x : ℝ ↦ x + 1))
        ((geometricMeasure p_ui).map (Nat.cast : ℕ → ℝ)) :=
      ⟨aemeasurable_id, (by fun_prop : Measurable fun x : ℝ ↦ x + 1).aemeasurable, by simp⟩
    rw [hid1.variance_eq, hcast, hid2.variance_eq]
    have hvar_add : variance (fun x : ℝ ↦ x + (1 : ℝ))
        ((geometricMeasure p_ui).map (Nat.cast : ℕ → ℝ)) =
        variance (id : ℝ → ℝ) ((geometricMeasure p_ui).map (Nat.cast : ℕ → ℝ)) :=
      variance_add_const hmem2.aestronglyMeasurable 1
    rw [hvar_add, variance_id_map_cast_geometricMeasure, hp_coe]

/-- Central limit theorem without catastrophe: for fixed
`pStep ∈ (0, 1)`, the standardized base completion law
`standardizedMultiPhaseBaseLaw r pStep` converges weakly in `ProbabilityMeasure ℝ` to
`gaussianReal 0 1` as `r → ∞`. -/
theorem tendsto_standardizedMultiPhaseBaseLaw_gaussianReal {pStep : ℝ}
    (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun r : ℕ ↦ ⟨standardizedMultiPhaseBaseLaw r pStep,
        isProbabilityMeasure_standardizedMultiPhaseBaseLaw r hp⟩)
      atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  let _ := isProbabilityMeasure_geom1Law pStep
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ geom1Law pStep
  let _ : IsProbabilityMeasure P₀ := inferInstance
  let v₀ : ℝ := (1 - pStep) / pStep ^ 2
  have hv₀_pos : 0 < v₀ := div_pos (sub_pos.mpr hp.2) (sq_pos_of_pos hp.1)
  obtain ⟨hgeom_mem2, hgeom_mean, hgeom_var⟩ := memLp_and_moments_geom1Law hp
  let Z₀ : ℕ → (ℕ → ℕ) → ℝ := fun i ω ↦ ((ω i : ℝ) - 1 / pStep) / Real.sqrt v₀
  have hZ₀_meas : ∀ i, Measurable (Z₀ i) := fun i ↦
    ((Measurable.of_discrete.comp (measurable_pi_apply i)).sub_const _).div_const _
  have hev_i : ∀ i : ℕ, HasLaw (fun ω : ℕ → ℕ ↦ ω i) (geom1Law pStep) P₀ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      Measure.infinitePi_map_eval (μ := fun _ ↦ geom1Law pStep) i⟩
  have hindep_ev : iIndepFun (fun i (ω : ℕ → ℕ) ↦ ω i) P₀ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ geom1Law pStep)
  have hZ₀_ident : ∀ i, IdentDistrib (Z₀ i) (Z₀ 0) P₀ P₀ := fun i ↦ by
    have h0 : IdentDistrib (fun ω : ℕ → ℕ ↦ ω i) (fun ω : ℕ → ℕ ↦ ω 0) P₀ P₀ :=
      ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
        by rw [(hev_i i).map_eq, (hev_i 0).map_eq]⟩
    exact h0.comp (u := fun x : ℕ ↦ ((x : ℝ) - 1 / pStep) / Real.sqrt v₀) .of_discrete
  have hZ₀_indep : iIndepFun Z₀ P₀ :=
    hindep_ev.comp (fun _ x ↦ ((x : ℝ) - 1 / pStep) / Real.sqrt v₀) (fun _ ↦ .of_discrete)
  have h0_mem2 : MemLp (fun ω : ℕ → ℕ ↦ (ω 0 : ℝ)) 2 P₀ :=
    (memLp_map_measure_iff .of_discrete (hev_i 0).aemeasurable).mp
      (by rw [(hev_i 0).map_eq]; exact hgeom_mem2)
  have hZ₀_mem2 : MemLp (Z₀ 0) 2 P₀ :=
    ((h0_mem2.sub (memLp_const _)).const_mul (Real.sqrt v₀)⁻¹).ae_eq
      (ae_of_all _ fun ω ↦ by dsimp [Z₀]; rw [div_eq_mul_inv, mul_comm])
  have hZ₀_mean0 : ∫ ω, Z₀ 0 ω ∂P₀ = 0 := by
    have hm := (hev_i 0).integral_comp (f := (Nat.cast : ℕ → ℝ)) .of_discrete
    change ∫ ω : ℕ → ℕ, (ω 0 : ℝ) ∂P₀ = ∫ x : ℕ, (x : ℝ) ∂(geom1Law pStep) at hm
    dsimp [Z₀]
    rw [integral_div, integral_sub (h0_mem2.integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, hm, hgeom_mean, sub_self, zero_div]
  have hZ₀_sq1 : ∫ ω, Z₀ 0 ω ^ 2 ∂P₀ = 1 := by
    have hid0 : IdentDistrib (fun ω : ℕ → ℕ ↦ (ω 0 : ℝ)) (fun x : ℕ ↦ (x : ℝ))
        P₀ (geom1Law pStep) :=
      ⟨(Measurable.of_discrete.comp (measurable_pi_apply 0)).aemeasurable,
        Measurable.of_discrete.aemeasurable,
        by rw [← (hev_i 0).map_eq,
          AEMeasurable.map_map_of_aemeasurable .of_discrete (hev_i 0).aemeasurable]; rfl⟩
    have hvarZ : variance (Z₀ 0) P₀ = 1 := by
      have hrew : Z₀ 0 = fun ω ↦ (Real.sqrt v₀)⁻¹ * ((ω 0 : ℝ) + -(1 / pStep)) := by
        ext ω; dsimp [Z₀]; ring
      rw [hrew, variance_const_mul, variance_add_const h0_mem2.aestronglyMeasurable _,
        hid0.variance_eq, hgeom_var, inv_pow, Real.sq_sqrt hv₀_pos.le, inv_mul_cancel₀ hv₀_pos.ne']
    rw [variance_eq_sub hZ₀_mem2, hZ₀_mean0] at hvarZ
    simpa [Pi.pow_apply] using hvarZ
  let c : ℕ → ℕ → ℝ := fun r _ ↦ (Real.sqrt (r : ℝ))⁻¹
  have hc_sq : Tendsto (fun r ↦ ∑ j ∈ Finset.range r, c r j ^ 2) atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    simp [c, Real.sq_sqrt hr_pos.le, mul_inv_cancel₀ hr_pos.ne']
  have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, ∀ j < r, |c r j| ≤ ε := fun ε hε ↦ by
    have h_tend : Tendsto (fun r : ℕ ↦ (Real.sqrt (r : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [h_tend.eventually (ge_mem_nhds hε), eventually_ge_atTop 1] with r hr_le _ _ _
    simpa [c, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] using hr_le
  have hclt := ProbabilityTheory.tendstoInDistribution_sum_mul_of_identDistrib
    hZ₀_mean0 hZ₀_sq1 hZ₀_indep hZ₀_ident hc_sq hc_max
    (⟨aemeasurable_id, Measure.map_id⟩ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (1 : ℝ≥0))
      (gaussianReal 0 (1 : ℝ≥0)))
  have h_prob : ∀ r : ℕ, IsProbabilityMeasure
      (P₀.map (fun ω ↦ ∑ j ∈ Finset.range r, c r j * Z₀ j ω)) := fun r ↦
    ⟨by
      have hm : AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range r, c r j * Z₀ j ω) P₀ :=
        Finset.aemeasurable_fun_sum _ fun j _ ↦ (measurable_const.mul (hZ₀_meas j)).aemeasurable
      rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hclt_pm : Tendsto (β := ProbabilityMeasure ℝ)
      (fun r : ℕ ↦ ⟨P₀.map (fun ω ↦ ∑ j ∈ Finset.range r, c r j * Z₀ j ω), h_prob r⟩)
      atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
    have ht := hclt.tendsto
    simpa only [Measure.map_id] using ht
  refine hclt_pm.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr1
  apply ProbabilityMeasure.toMeasure_injective
  dsimp only [ProbabilityMeasure.coe_mk]
  have hsum_law := hasLaw_sum_multiPhaseBaseLaw hp hindep_ev hev_i r
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hsqrt_r : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
  have hsqrt_v : Real.sqrt v₀ ≠ 0 := (Real.sqrt_pos.mpr hv₀_pos).ne'
  have hfun_eq : (fun ω : ℕ → ℕ ↦ ∑ j ∈ Finset.range r, c r j * Z₀ j ω) =
      fun ω ↦ (((∑ j ∈ Finset.range r, ω j : ℕ) : ℝ) - (r : ℝ) / pStep) /
        Real.sqrt ((r : ℝ) * (1 - pStep) / pStep ^ 2) := by
    ext ω; dsimp [c, Z₀]
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_sum,
      show (r : ℝ) * (1 - pStep) / pStep ^ 2 = (r : ℝ) * v₀ by dsimp [v₀]; ring,
      Real.sqrt_mul hr_pos.le]
    field_simp [hsqrt_r, hsqrt_v]
  rw [hfun_eq, standardizedMultiPhaseBaseLaw_apply, ← hsum_law.map_eq,
    AEMeasurable.map_map_of_aemeasurable .of_discrete hsum_law.aemeasurable]
  rfl

/-- Weak convergence of `normalizedCompletionLaw (multiPhaseBaseLaw r pStep) q` to `expMeasure 1`
as `r → ∞` for fixed `pStep, q ∈ (0, 1)` (`\label{sec:mp-transition}`, Corollary 4.6). -/
theorem tendsto_normalizedCompletionLaw_multiPhaseBaseLaw_expMeasure {pStep q : ℝ}
    (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun r : ℕ ↦ ⟨normalizedCompletionLaw (multiPhaseBaseLaw (r + 1) pStep) q,
        let _ := isProbabilityMeasure_multiPhaseBaseLaw (r + 1) hp
        isProbabilityMeasure_normalizedCompletionLaw (multiPhaseBaseLaw_zero (by omega) pStep) hq⟩)
      atTop (𝓝 ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩) := by
  let _ : ∀ r : ℕ, IsProbabilityMeasure (multiPhaseBaseLaw (r + 1) pStep) := fun r ↦
    isProbabilityMeasure_multiPhaseBaseLaw (r + 1) hp
  have hρ := mpRho_mem_Ioo hp hq
  have hp_tend : Tendsto (fun r : ℕ ↦ memSuccessProb (multiPhaseBaseLaw (r + 1) pStep) q)
      atTop (𝓝 0) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).comp (tendsto_add_atTop_nat 1)).congr
      fun r ↦ (memSuccessProb_multiPhaseBaseLaw (r + 1) hp hq).symm
  exact tendsto_normalizedCompletionLaw_expMeasure hq
    (fun r ↦ multiPhaseBaseLaw_zero (by omega) pStep) hp_tend

/-- **Gaussian-to-Exponential Phase Transition**: for any fixed
`pStep, q ∈ (0, 1)`, as `r → ∞`:
1. Without catastrophe, the standardized base completion law `standardizedMultiPhaseBaseLaw r pStep`
   converges weakly to `gaussianReal 0 1`.
2. With fixed catastrophe rate `q`, the normalized completion law
   `normalizedCompletionLaw (multiPhaseBaseLaw (r + 1) pStep) q` converges weakly to `expMeasure 1`.
-/
theorem multiPhase_gaussian_to_exponential_phase_transition {pStep q : ℝ}
    (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun r : ℕ ↦ ⟨standardizedMultiPhaseBaseLaw r pStep,
        isProbabilityMeasure_standardizedMultiPhaseBaseLaw r hp⟩)
      atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) ∧
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun r : ℕ ↦ ⟨normalizedCompletionLaw (multiPhaseBaseLaw (r + 1) pStep) q,
        let _ := isProbabilityMeasure_multiPhaseBaseLaw (r + 1) hp
        isProbabilityMeasure_normalizedCompletionLaw (multiPhaseBaseLaw_zero (by omega) pStep) hq⟩)
      atTop (𝓝 ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩) :=
  ⟨tendsto_standardizedMultiPhaseBaseLaw_gaussianReal hp,
    tendsto_normalizedCompletionLaw_multiPhaseBaseLaw_expMeasure hp hq⟩

/-- **Exponentially Fast Sharp Two-Sided Kolmogorov Rate**: for
fixed `pStep, q ∈ (0, 1)`, there exist positive constants `c₁, c₂` and `R₀ : ℕ` such that for all
`r ≥ R₀`,
`c₁ * (r * ρ ^ r) ≤ d_K(T / E[T], Exp(1)) ≤ c₂ * (r * ρ ^ r)`. -/
theorem exists_two_sided_kolmogorovSmirnovDist_multiPhaseBaseLaw {pStep q : ℝ}
    (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ R₀ : ℕ, ∀ r ≥ R₀,
      c₁ * ((r : ℝ) * mpRho pStep q ^ r) ≤
        kolmogorovSmirnovDist (normalizedCompletionLaw (multiPhaseBaseLaw r pStep) q)
          (expMeasure 1) ∧
      kolmogorovSmirnovDist (normalizedCompletionLaw (multiPhaseBaseLaw r pStep) q)
        (expMeasure 1) ≤ c₂ * ((r : ℝ) * mpRho pStep q ^ r) := by
  obtain ⟨c_A, hcA_pos, C_A, hCA_pos, δ_A, hδA_pos, htwo⟩ :=
    exists_two_sided_kolmogorovSmirnovDist_normalizedCompletionLaw hq
  have hσ := mpSigma_mem_Ioo hp hq
  have hρ := mpRho_mem_Ioo hp hq
  have hσ_pos : 0 < mpSigma pStep q := hσ.1
  have hq_pos : 0 < q := hq.1
  have hα_asymp := tendsto_abs_memAlpha_multiPhaseBaseLaw_div hp hq
  have hrρ_tend : Tendsto (fun r : ℕ ↦ (r : ℝ) * mpRho pStep q ^ r) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one hρ.1.le hρ.2
  have hsum_tend : Tendsto (fun r : ℕ ↦
      memSuccessProb (multiPhaseBaseLaw r pStep) q +
        |memAlpha (multiPhaseBaseLaw r pStep) q|) atTop (𝓝 0) := by
    have hp_tend : Tendsto (fun r : ℕ ↦ memSuccessProb (multiPhaseBaseLaw r pStep) q)
        atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).congr fun r ↦
        (memSuccessProb_multiPhaseBaseLaw r hp hq).symm
    have hα_tend : Tendsto (fun r : ℕ ↦ |memAlpha (multiPhaseBaseLaw r pStep) q|) atTop (𝓝 0) := by
      have hmul := hα_asymp.mul (hrρ_tend.const_mul (q / mpSigma pStep q))
      rw [one_mul, mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with r hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
      have hρr_pos : 0 < mpRho pStep q ^ r := pow_pos hρ.1 r
      have hden_ne : (q * (r : ℝ) / mpSigma pStep q) * mpRho pStep q ^ r ≠ 0 := by positivity
      rw [show (q / mpSigma pStep q) * ((r : ℝ) * mpRho pStep q ^ r) =
          (q * (r : ℝ) / mpSigma pStep q) * mpRho pStep q ^ r by ring]
      exact div_mul_cancel₀ _ hden_ne
    simpa using hp_tend.add hα_tend
  have hev_all : ∀ᶠ r : ℕ in atTop,
      1 ≤ r ∧
      memSuccessProb (multiPhaseBaseLaw r pStep) q +
        |memAlpha (multiPhaseBaseLaw r pStep) q| ≤ δ_A ∧
      (1 / 2 : ℝ) ≤ |memAlpha (multiPhaseBaseLaw r pStep) q| /
        ((q * (r : ℝ) / mpSigma pStep q) * mpRho pStep q ^ r) ∧
      |memAlpha (multiPhaseBaseLaw r pStep) q| /
        ((q * (r : ℝ) / mpSigma pStep q) * mpRho pStep q ^ r) ≤ 2 :=
    (eventually_ge_atTop 1).and
      ((hsum_tend.eventually (ge_mem_nhds hδA_pos)).and
        ((hα_asymp.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
          (hα_asymp.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2)))))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev_all
  refine ⟨c_A * (q / (2 * mpSigma pStep q)), by positivity,
    C_A * (1 + 2 * q / mpSigma pStep q), by positivity, R₀, fun r hrR ↦ ?_⟩
  obtain ⟨hr1, hsum_le, hhalf, htwo_r⟩ := hR₀ r hrR
  let _ := isProbabilityMeasure_multiPhaseBaseLaw r hp
  obtain ⟨hlb, hub⟩ := htwo (multiPhaseBaseLaw r pStep) (multiPhaseBaseLaw_zero hr1 pStep) hsum_le
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hr1_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hρr_pos : 0 < mpRho pStep q ^ r := pow_pos hρ.1 r
  have hden_pos : 0 < (q * (r : ℝ) / mpSigma pStep q) * mpRho pStep q ^ r := by positivity
  have hα_lb : (q / (2 * mpSigma pStep q)) * ((r : ℝ) * mpRho pStep q ^ r) ≤
      |memAlpha (multiPhaseBaseLaw r pStep) q| := by
    have h1 := (le_div_iff₀ hden_pos).mp hhalf
    calc
      (q / (2 * mpSigma pStep q)) * ((r : ℝ) * mpRho pStep q ^ r)
          = (1 / 2 : ℝ) * ((q * (r : ℝ) / mpSigma pStep q) * mpRho pStep q ^ r) := by ring
      _ ≤ |memAlpha (multiPhaseBaseLaw r pStep) q| := h1
  have hα_ub : |memAlpha (multiPhaseBaseLaw r pStep) q| ≤
      (2 * q / mpSigma pStep q) * ((r : ℝ) * mpRho pStep q ^ r) := by
    have h1 := (div_le_iff₀ hden_pos).mp htwo_r
    calc
      |memAlpha (multiPhaseBaseLaw r pStep) q|
          ≤ 2 * ((q * (r : ℝ) / mpSigma pStep q) * mpRho pStep q ^ r) := h1
      _ = (2 * q / mpSigma pStep q) * ((r : ℝ) * mpRho pStep q ^ r) := by ring
  have hp_eq := memSuccessProb_multiPhaseBaseLaw r hp hq
  have hp_le : memSuccessProb (multiPhaseBaseLaw r pStep) q ≤ (r : ℝ) * mpRho pStep q ^ r := by
    rw [hp_eq]
    exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right hr1_real hρr_pos.le)
  refine ⟨?_, ?_⟩
  · have hp_nn : 0 ≤ memSuccessProb (multiPhaseBaseLaw r pStep) q := by rw [hp_eq]; positivity
    calc
      (c_A * (q / (2 * mpSigma pStep q))) * ((r : ℝ) * mpRho pStep q ^ r)
          = c_A * ((q / (2 * mpSigma pStep q)) * ((r : ℝ) * mpRho pStep q ^ r)) := by ring
      _ ≤ c_A * (memSuccessProb (multiPhaseBaseLaw r pStep) q +
            |memAlpha (multiPhaseBaseLaw r pStep) q|) :=
          mul_le_mul_of_nonneg_left (by linarith) hcA_pos.le
      _ ≤ kolmogorovSmirnovDist (normalizedCompletionLaw (multiPhaseBaseLaw r pStep) q)
            (expMeasure 1) := hlb
  · calc
      kolmogorovSmirnovDist (normalizedCompletionLaw (multiPhaseBaseLaw r pStep) q) (expMeasure 1)
          ≤ C_A * (memSuccessProb (multiPhaseBaseLaw r pStep) q +
              |memAlpha (multiPhaseBaseLaw r pStep) q|) := hub
      _ ≤ C_A * ((r : ℝ) * mpRho pStep q ^ r +
            (2 * q / mpSigma pStep q) * ((r : ℝ) * mpRho pStep q ^ r)) :=
          mul_le_mul_of_nonneg_left (add_le_add hp_le hα_ub) hCA_pos.le
      _ = (C_A * (1 + 2 * q / mpSigma pStep q)) * ((r : ℝ) * mpRho pStep q ^ r) := by ring

end Papers.arxiv_2609_16566
