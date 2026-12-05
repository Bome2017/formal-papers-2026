module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyuan Yu, Zhi Chang, Shiwei Lan,
   "Probabilistic Geodesic Flow Matching on Location-Scale Families", arXiv:2609.34613 (v1),
   https://arxiv.org/abs/2609.34613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34613.CFMOptimality
public import Papers.arxiv_2609_34613.PoincareGeodesic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density

/-!
# Moment and Fisher–Rao Energy Bounds for CFM Variance and OT Posterior Collapse

This module formalizes part 3 of Theorem `thm:CFMbound`, the full specialization of Theorem
`thm:CFMbound` (parts 1–3) to the Poincaré geodesic path on bounded-support data, and Remark
`rk:energy_hump` in Zeyuan Yu, Zhi Chang, and Shiwei Lan, *Probabilistic Geodesic Flow Matching on
Location-Scale Families* (`arXiv:2609.34613v1`), under standard Lean axioms.

## Main declarations

* `posteriorVecFieldVar_le_expected_norm_sq`, `posteriorVecFieldVar_le_locationScale_energy`,
  `posteriorVecFieldVar_le_isoExpPower_moment`, `posteriorVecFieldVar_le_fisherRaoFlowEnergy`:
  second-moment, location–scale kinetic energy, exponential-power moment, and Fisher–Rao flow
  energy upper bounds on `posteriorVecFieldVar`.
* `otInterpolant_energy_hump_factor`, `vectorVariance_otInterpolant_eq`,
  `posteriorVecFieldVar_otInterpolant_eq`, `posteriorVecFieldVar_otInterpolant_isoExpPower_eq`:
  exact OT-interpolant posterior variance factorization explaining the mid-interval energy hump.
* `poincareGeodesic_cfm_regularity`, `poincareGeodesic_cfmBound`,
  `poincareGeodesic_cfmBound_of_two_le`: joint regularity and full three-part `thm:CFMbound`
  specialization for conditional Poincaré Fisher–Rao geodesic paths under bounded data support.

## Source correspondence

* `pgFM_arXiv.tex` (`arXiv:2609.34613v1`): Section 4 and Appendix A.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_34613

open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped ENNReal RealInnerProductSpace

/-! ### Moment Identity and Fisher–Rao Flow Energy Bound (`thm:CFMbound` Part 3) -/

section EnergyBound

/-- Second-moment upper bound on the posterior vector-field variance `C` (setting `v = 0` in the
orthogonal decomposition): `C ≤ E_t E_{q(x₁)} E_{P_t(·|x₁)} [‖u_t(x | x₁)‖²]`. -/
theorem posteriorVecFieldVar_le_expected_norm_sq {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    {p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    {u_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hp_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p_cond z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ x, 0 ≤ p_cond t x₁ x)
    (hp_prob : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data,
      Integrable (p_cond t x₁) volume ∧ ∫ x, p_cond t x₁ x = 1)
    (hu_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ u_cond z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hu_L2 : Integrable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        p_cond z.1 z.2.1 z.2.2 * ‖u_cond z.1 z.2.1 z.2.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume))) :
    posteriorVecFieldVar q_data p_cond u_cond ≤
      ∫ t in Icc (0 : ℝ) 1, (∫ x₁, (∫ x, ‖u_cond t x₁ x‖ ^ 2
        ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x))) ∂q_data) := by
  have h := posteriorVecFieldVar_le_cfmLoss q_data hp_meas hp_nonneg hp_prob hu_meas hu_L2
    (v := fun _ _ ↦ 0) aestronglyMeasurable_const (by simp)
  simpa [cfmLoss_apply] using h

/-- Moment-identity upper bound on `posteriorVecFieldVar` for any centered `L²` location–scale
family with conditional densities `p_cond t x₁`. -/
theorem posteriorVecFieldVar_le_locationScale_energy {ι : Type*} [Fintype ι]
    (q_data P₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    [IsProbabilityMeasure P₀] (hmean : ∫ z, z ∂P₀ = 0) (hL2 : MemLp id 2 P₀)
    {μ : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι} {σ : EuclideanSpace ℝ ι → ℝ → ℝ}
    {p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    (hp_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p_cond z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ x, 0 ≤ p_cond t x₁ x)
    (hp_prob : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data,
      Integrable (p_cond t x₁) volume ∧ ∫ x, p_cond t x₁ x = 1)
    (hp_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data,
      volume.withDensity (fun x ↦ ENNReal.ofReal (p_cond t x₁ x)) =
        locationScaleMeasure P₀ (μ x₁ t) (σ x₁ t))
    (hσ_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data, 0 < σ x₁ t)
    (hu_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        locationScaleVectorField (μ z.2.1) (σ z.2.1) z.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hu_L2 : Integrable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        p_cond z.1 z.2.1 z.2.2 *
          ‖locationScaleVectorField (μ z.2.1) (σ z.2.1) z.1 z.2.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume))) :
    posteriorVecFieldVar q_data p_cond
        (fun t x₁ x ↦ locationScaleVectorField (μ x₁) (σ x₁) t x) ≤
      ∫ t in Icc (0 : ℝ) 1, (∫ x₁,
        (‖deriv (μ x₁) t‖ ^ 2 + (∫ z, ‖z‖ ^ 2 ∂P₀) * (deriv (σ x₁) t) ^ 2) ∂q_data) := by
  have h0 := posteriorVecFieldVar_le_expected_norm_sq q_data
    (u_cond := fun t x₁ x ↦ locationScaleVectorField (μ x₁) (σ x₁) t x)
    hp_meas hp_nonneg hp_prob hu_meas hu_L2
  have heq :
      (∫ t in Icc (0 : ℝ) 1, (∫ x₁, (∫ x, ‖locationScaleVectorField (μ x₁) (σ x₁) t x‖ ^ 2
          ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x))) ∂q_data)) =
        ∫ t in Icc (0 : ℝ) 1, (∫ x₁,
          (‖deriv (μ x₁) t‖ ^ 2 + (∫ z, ‖z‖ ^ 2 ∂P₀) * (deriv (σ x₁) t) ^ 2) ∂q_data) := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ integral_congr_ae ?_
    filter_upwards [hp_eq t ht, hσ_pos t ht] with x₁ hpeq hpos
    rw [hpeq, integral_norm_locationScaleVectorField_sq P₀ hmean hL2 (μ x₁) hpos]
  exact h0.trans_eq heq

/-- Exponential-power moment bound (`thm:CFMbound`, part 3) for conditional `isoExpPowerMeasure`
paths with shape `0 < q`. -/
theorem posteriorVecFieldVar_le_isoExpPower_moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (q_data : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    {q : ℝ} (hq : 0 < q)
    {μ : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι} {σ : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hp_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        expPowerPDFReal (μ z.2.1 z.1) (((σ z.2.1 z.1) ^ 2) • (1 : Matrix ι ι ℝ)) q z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hσ_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data, 0 < σ x₁ t)
    (hu_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        locationScaleVectorField (μ z.2.1) (σ z.2.1) z.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hu_L2 : Integrable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        expPowerPDFReal (μ z.2.1 z.1) (((σ z.2.1 z.1) ^ 2) • (1 : Matrix ι ι ℝ)) q z.2.2 *
          ‖locationScaleVectorField (μ z.2.1) (σ z.2.1) z.1 z.2.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hvel_int : Integrable (fun z : ℝ × EuclideanSpace ℝ ι ↦
      ‖deriv (μ z.2) z.1‖ ^ 2 +
        (Fintype.card ι : ℝ) * expPowerVarScale (Fintype.card ι) q * (deriv (σ z.2) z.1) ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod q_data)) :
    posteriorVecFieldVar q_data
        (fun t x₁ x ↦ expPowerPDFReal (μ x₁ t) (((σ x₁ t) ^ 2) • (1 : Matrix ι ι ℝ)) q x)
        (fun t x₁ x ↦ locationScaleVectorField (μ x₁) (σ x₁) t x) ≤
      ∫ x₁, (∫ t in Icc (0 : ℝ) 1,
        (‖deriv (μ x₁) t‖ ^ 2 +
          (Fintype.card ι : ℝ) * expPowerVarScale (Fintype.card ι) q * (deriv (σ x₁) t) ^ 2))
        ∂q_data := by
  let P₀ := expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q
  have : IsProbabilityMeasure P₀ := isProbabilityMeasure_expPowerMeasure hq Matrix.PosDef.one 0
  have hmean : ∫ z, z ∂P₀ = 0 := integral_id_expPowerMeasure_zero_one q
  have hL2 : MemLp id 2 P₀ := memLp_id_expPowerMeasure_zero_one hq
  have hm2 : ∫ z, ‖z‖ ^ 2 ∂P₀ = (Fintype.card ι : ℝ) * expPowerVarScale (Fintype.card ι) q := by
    simpa [P₀] using
      integral_norm_sub_sq_isoExpPowerMeasure hq zero_lt_one (0 : EuclideanSpace ℝ ι)
  have hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ x,
      0 ≤ expPowerPDFReal (μ x₁ t) (((σ x₁ t) ^ 2) • (1 : Matrix ι ι ℝ)) q x :=
    fun _ _ _ _ ↦ expPowerPDFReal_nonneg _ _ _ _
  have hp_prob : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data,
      Integrable (expPowerPDFReal (μ x₁ t) (((σ x₁ t) ^ 2) • (1 : Matrix ι ι ℝ)) q) volume ∧
        ∫ x, expPowerPDFReal (μ x₁ t) (((σ x₁ t) ^ 2) • (1 : Matrix ι ι ℝ)) q x = 1 := by
    intro t ht
    filter_upwards [hσ_pos t ht] with x₁ hpos
    exact ⟨integrable_expPowerPDFReal _ _ _,
      integral_expPowerPDFReal hq (Matrix.PosDef.one.smul (sq_pos_of_pos hpos)) _⟩
  have hp_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data,
      volume.withDensity (fun x ↦ ENNReal.ofReal
          (expPowerPDFReal (μ x₁ t) (((σ x₁ t) ^ 2) • (1 : Matrix ι ι ℝ)) q x)) =
        locationScaleMeasure P₀ (μ x₁ t) (σ x₁ t) := by
    intro t ht
    filter_upwards [hσ_pos t ht] with x₁ hpos
    rw [isoExpPowerMeasure_eq_locationScaleMeasure hq hpos, isoExpPowerMeasure_def,
      expPowerMeasure_def]
    rfl
  have h1 := posteriorVecFieldVar_le_locationScale_energy q_data P₀ hmean hL2 hp_meas hp_nonneg
    hp_prob hp_eq hσ_pos hu_meas hu_L2
  rw [hm2] at h1
  exact h1.trans_eq (integral_integral_swap hvel_int)

/-- Fisher–Rao energy upper bound on `posteriorVecFieldVar` (`thm:CFMbound`, part 3):
for any conditional exponential-power path family whose scale is bounded by `σ_max` on `[0, 1]`,
`C ≤ σ_max ^ 2 * fisherScaleKappa d q * ∫ x₁, fisherRaoFlowEnergy d q (μ x₁) (σ x₁) ∂q_data`. -/
theorem posteriorVecFieldVar_le_fisherRaoFlowEnergy {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (q_data : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    {q σ_max : ℝ} (hq : 0 < q)
    (hμc : 0 < expPowerFisherLocConst (Fintype.card ι) q)
    (hσc : 0 < expPowerFisherScaleConst (Fintype.card ι) q)
    {μ : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι} {σ : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hp_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        expPowerPDFReal (μ z.2.1 z.1) (((σ z.2.1 z.1) ^ 2) • (1 : Matrix ι ι ℝ)) q z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hσ_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data, 0 < σ x₁ t)
    (hσ_le : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data, σ x₁ t ≤ σ_max)
    (hu_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        locationScaleVectorField (μ z.2.1) (σ z.2.1) z.1 z.2.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hu_L2 : Integrable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        expPowerPDFReal (μ z.2.1 z.1) (((σ z.2.1 z.1) ^ 2) • (1 : Matrix ι ι ℝ)) q z.2.2 *
          ‖locationScaleVectorField (μ z.2.1) (σ z.2.1) z.1 z.2.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)))
    (hvel_int : Integrable (fun z : ℝ × EuclideanSpace ℝ ι ↦
      ‖deriv (μ z.2) z.1‖ ^ 2 +
        (Fintype.card ι : ℝ) * expPowerVarScale (Fintype.card ι) q * (deriv (σ z.2) z.1) ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod q_data))
    (hfr_int : Integrable (fun z : ℝ × EuclideanSpace ℝ ι ↦
      expPowerFisherNormSq (Fintype.card ι) q (σ z.2 z.1) (deriv (μ z.2) z.1, deriv (σ z.2) z.1))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod q_data)) :
    posteriorVecFieldVar q_data
        (fun t x₁ x ↦ expPowerPDFReal (μ x₁ t) (((σ x₁ t) ^ 2) • (1 : Matrix ι ι ℝ)) q x)
        (fun t x₁ x ↦ locationScaleVectorField (μ x₁) (σ x₁) t x) ≤
      σ_max ^ 2 * fisherScaleKappa (Fintype.card ι) q *
        ∫ x₁, fisherRaoFlowEnergy (Fintype.card ι) q (μ x₁) (σ x₁) ∂q_data := by
  set d := Fintype.card ι
  set κ := fisherScaleKappa d q
  have hκ_pos : 0 < κ := fisherScaleKappa_pos hμc
  have hstep1 := posteriorVecFieldVar_le_isoExpPower_moment q_data hq hp_meas hσ_pos hu_meas hu_L2
    hvel_int
  refine hstep1.trans ?_
  rw [← integral_integral_swap hvel_int]
  have hrhs_eq : σ_max ^ 2 * κ * ∫ x₁, fisherRaoFlowEnergy d q (μ x₁) (σ x₁) ∂q_data =
      ∫ t in Icc (0 : ℝ) 1, (∫ x₁,
        (σ_max ^ 2 * κ) * expPowerFisherNormSq d q (σ x₁ t) (deriv (μ x₁) t, deriv (σ x₁) t)
        ∂q_data) := by
    simp_rw [fisherRaoFlowEnergy_apply]
    rw [← integral_integral_swap hfr_int, ← integral_const_mul]
    congr 1; funext t; rw [← integral_const_mul]
  rw [hrhs_eq]
  have hvel_slices := ((integrable_prod_iff hvel_int.aestronglyMeasurable).mp hvel_int).1
  have hfr_slices := ((integrable_prod_iff hfr_int.aestronglyMeasurable).mp hfr_int).1
  refine integral_mono_ae hvel_int.integral_prod_left
    ((hfr_int.const_mul (σ_max ^ 2 * κ)).integral_prod_left) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hvel_slices, hfr_slices] with t ht hvt hft
  refine integral_mono_ae hvt (hft.const_mul _) ?_
  filter_upwards [hσ_pos t ht, hσ_le t ht] with x₁ hpos hle
  have hpt := norm_sq_add_varScale_le_fisherScaleKappa_mul_fisherNormSq hμc hσc hpos.ne'
    (deriv (μ x₁) t) (deriv (σ x₁) t)
  have hfn_nn : 0 ≤ expPowerFisherNormSq d q (σ x₁ t) (deriv (μ x₁) t, deriv (σ x₁) t) :=
    expPowerFisherNormSq_nonneg _ hμc.le hσc.le _
  have hsq_le : (σ x₁ t) ^ 2 ≤ σ_max ^ 2 := by nlinarith
  have hmul : (σ x₁ t) ^ 2 * κ *
      expPowerFisherNormSq d q (σ x₁ t) (deriv (μ x₁) t, deriv (σ x₁) t) ≤
      (σ_max ^ 2 * κ) *
        expPowerFisherNormSq d q (σ x₁ t) (deriv (μ x₁) t, deriv (σ x₁) t) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq_le hκ_pos.le) hfn_nn
  linarith [show (d : ℝ) * expPowerVarScale d q * (deriv (σ x₁) t) ^ 2 =
    expPowerVarScale d q * (d : ℝ) * (deriv (σ x₁) t) ^ 2 by ring]

end EnergyBound

/-! ### Exact OT-Interpolant Posterior Variance Identity (`rk:energy_hump`) -/

section OTEnergyHump

/-- Algebraic identity relating the OT-interpolant inverse scale `σ_t⁻¹` to
`1 + (1 - σ_min) * t / σ_t` (`rk:energy_hump`). -/
theorem otInterpolant_energy_hump_factor {σ_min t : ℝ} (hσ : 1 - (1 - σ_min) * t ≠ 0) :
    1 + (1 - σ_min) * t / otInterpolantScale 1 σ_min t = (otInterpolantScale 1 σ_min t)⁻¹ ∧
      (1 + (1 - σ_min) * t / otInterpolantScale 1 σ_min t) ^ 2 =
        (otInterpolantScale 1 σ_min t)⁻¹ ^ 2 := by
  have hσ_eq : otInterpolantScale 1 σ_min t = 1 - (1 - σ_min) * t := by
    rw [otInterpolantScale_apply]; ring
  have h1 : 1 + (1 - σ_min) * t / otInterpolantScale 1 σ_min t =
      (otInterpolantScale 1 σ_min t)⁻¹ := by
    rw [hσ_eq]; field_simp [hσ]; ring
  exact ⟨h1, by rw [h1]⟩

/-- Pointwise collapse of the conditional posterior variance along the OT interpolant:
because the `x`-dependent term of `u_t(x | x₁)` is independent of `x₁`, the conditional variance
factors as `V_{x₁ | x_t = x}[x₁] * (1 + (1 - σ_min) * t / σ_t) ^ 2`. -/
theorem vectorVariance_otInterpolant_eq {ι : Type*} [Fintype ι]
    (μ_post : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ_post]
    (hX : Integrable (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) μ_post)
    {σ_min t : ℝ} (hσ : 1 - (1 - σ_min) * t ≠ 0) (x : EuclideanSpace ℝ ι) :
    vectorVariance μ_post
        (fun x₁ ↦ locationScaleVectorField (otInterpolantLoc 0 x₁) (otInterpolantScale 1 σ_min) t x)
      = vectorVariance μ_post id *
          (1 + (1 - σ_min) * t / otInterpolantScale 1 σ_min t) ^ 2 := by
  set σ_t := otInterpolantScale 1 σ_min t
  have hσ_eq : σ_t = 1 - (1 - σ_min) * t := by
    dsimp only [σ_t]
    rw [otInterpolantScale_apply]
    ring
  have hfun : (fun x₁ ↦ locationScaleVectorField (otInterpolantLoc 0 x₁)
        (otInterpolantScale 1 σ_min) t x) =
      fun x₁ ↦ σ_t⁻¹ • id x₁ + (-(σ_t⁻¹ * (1 - σ_min))) • x := by
    funext x₁
    rw [(hasDerivAt_otConditionalFlow x₁ σ_min t x).2 hσ, ← hσ_eq, smul_sub, smul_smul, id_eq]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hfun, vectorVariance_smul_add μ_post hX, (otInterpolant_energy_hump_factor hσ).2, mul_comm]

/-- Integrated OT-interpolant posterior variance formula (`rk:energy_hump`) for any conditional
density family `p_cond`. -/
theorem posteriorVecFieldVar_otInterpolant_eq {ι : Type*} [Fintype ι]
    (q_data : Measure (EuclideanSpace ℝ ι))
    {p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ} {σ_min : ℝ} (hσ_min : 0 < σ_min)
    (hp_post : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(marginalPathMeasure q_data p_cond t),
      IsProbabilityMeasure (posteriorMeasure q_data p_cond t x) ∧
        Integrable (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
          (posteriorMeasure q_data p_cond t x)) :
    posteriorVecFieldVar q_data p_cond
        (fun t x₁ x ↦
          locationScaleVectorField (otInterpolantLoc 0 x₁) (otInterpolantScale 1 σ_min) t x) =
      ∫ t in Icc (0 : ℝ) 1, (∫ x,
        vectorVariance (posteriorMeasure q_data p_cond t x) id *
          (1 + (1 - σ_min) * t / otInterpolantScale 1 σ_min t) ^ 2
        ∂(marginalPathMeasure q_data p_cond t)) := by
  rw [posteriorVecFieldVar_apply]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ integral_congr_ae ?_
  have hσ_pos : 0 < 1 - (1 - σ_min) * t := by
    have h1 : 1 - (1 - σ_min) * t = (1 - t) * 1 + t * σ_min := by ring
    rw [h1]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · norm_num
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) zero_le_one)
        (mul_pos ht0 hσ_min)
  filter_upwards [hp_post t ht] with x ⟨hprob, hint⟩
  exact vectorVariance_otInterpolant_eq (posteriorMeasure q_data p_cond t x) hint hσ_pos.ne' x

/-- Exact OT-interpolant posterior variance collapse (`rk:energy_hump`) specialized to isotropic
exponential power paths
`isoExpPowerMeasure (otInterpolantLoc 0 x₁ t) (otInterpolantScale 1 σ_min t) q`:
all Bayes posterior regularity conditions hold unconditionally from `Integrable id q_data`. -/
theorem posteriorVecFieldVar_otInterpolant_isoExpPower_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (q_data : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    {q σ_min : ℝ} (hq : 0 < q) (hσ_min : 0 < σ_min)
    (hq_int : Integrable (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) q_data) :
    let p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ :=
      fun t x₁ x ↦ expPowerPDFReal (otInterpolantLoc 0 x₁ t)
        (((otInterpolantScale 1 σ_min t) ^ 2) • (1 : Matrix ι ι ℝ)) q x
    posteriorVecFieldVar q_data p_cond
        (fun t x₁ x ↦
          locationScaleVectorField (otInterpolantLoc 0 x₁) (otInterpolantScale 1 σ_min) t x) =
      ∫ t in Icc (0 : ℝ) 1, (∫ x,
        vectorVariance (posteriorMeasure q_data p_cond t x) id *
          (1 + (1 - σ_min) * t / otInterpolantScale 1 σ_min t) ^ 2
        ∂(marginalPathMeasure q_data p_cond t)) := by
  intro p_cond
  refine posteriorVecFieldVar_otInterpolant_eq q_data hσ_min fun t ht ↦ ae_of_all _ fun x ↦ ?_
  have hσ_pos : 0 < otInterpolantScale 1 σ_min t := by
    rw [otInterpolantScale_apply]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · norm_num
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) zero_le_one)
        (mul_pos ht0 hσ_min)
  have hS : (((otInterpolantScale 1 σ_min t) ^ 2) • (1 : Matrix ι ι ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_pos hσ_pos)
  set M : ℝ := expPowerNormConst (Fintype.card ι) q *
    (otInterpolantScale 1 σ_min t) ^ (-(Fintype.card ι : ℝ))
  have hM_nn : 0 ≤ M :=
    mul_nonneg (expPowerNormConst_pos Fintype.card_pos hq).le (Real.rpow_nonneg hσ_pos.le _)
  have hp_form : ∀ x₁, p_cond t x₁ x = M *
      Real.exp (- (‖x - t • x₁‖ / otInterpolantScale 1 σ_min t) ^ q / 2) := fun x₁ ↦ by
    dsimp only [p_cond, M]
    rw [expPowerPDFReal_smul_one hq hσ_pos, otInterpolantLoc_apply, smul_zero, zero_add]
  have hp_cont : Continuous (fun x₁ ↦ p_cond t x₁ x) := by
    simp_rw [hp_form]
    have hnorm : Continuous (fun x₁ : EuclideanSpace ℝ ι ↦
        ‖x - t • x₁‖ / otInterpolantScale 1 σ_min t) := by fun_prop
    have hrpow : Continuous (fun x₁ : EuclideanSpace ℝ ι ↦
        (‖x - t • x₁‖ / otInterpolantScale 1 σ_min t) ^ q) :=
      hnorm.rpow_const fun x₁ ↦ Or.inr hq.le
    fun_prop
  have hp_pos : ∀ x₁, 0 < p_cond t x₁ x := fun x₁ ↦
    expPowerPDFReal_pos hq hS (otInterpolantLoc 0 x₁ t) x
  have hp_le : ∀ x₁, p_cond t x₁ x ≤ M := fun x₁ ↦ by
    rw [hp_form x₁]
    have hexp_le : Real.exp (- (‖x - t • x₁‖ / otInterpolantScale 1 σ_min t) ^ q / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hnn : 0 ≤ (‖x - t • x₁‖ / otInterpolantScale 1 σ_min t) ^ q :=
        Real.rpow_nonneg (div_nonneg (norm_nonneg _) hσ_pos.le) q
      linarith
    nlinarith
  have hp_int : Integrable (fun x₁ ↦ p_cond t x₁ x) q_data :=
    (integrable_const M).mono' hp_cont.aestronglyMeasurable (ae_of_all _ fun x₁ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hp_pos x₁).le]; exact hp_le x₁)
  have hmarg_pos : 0 < marginalDensity q_data p_cond t x := by
    rw [marginalDensity_apply]
    exact (integral_pos_iff_support_of_nonneg (fun x₁ ↦ (hp_pos x₁).le) hp_int).mpr (by
      rw [Function.support_eq_univ fun x₁ ↦ (hp_pos x₁).ne', measure_univ]
      exact zero_lt_one)
  have hprob : IsProbabilityMeasure (posteriorMeasure q_data p_cond t x) :=
    isProbabilityMeasure_posteriorMeasure q_data (fun x₁ ↦ (hp_pos x₁).le) hp_int hmarg_pos
  refine ⟨hprob, ?_⟩
  rw [posteriorMeasure_apply, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (hp_cont.measurable.aemeasurable.div_const _)
    (ae_of_all _ fun x₁ ↦ div_nonneg (hp_pos x₁).le hmarg_pos.le)]
  refine (hq_int.norm.const_mul (M / marginalDensity q_data p_cond t x)).mono'
    ((hp_cont.div_const _).aestronglyMeasurable.smul hq_int.aestronglyMeasurable)
    (ae_of_all _ fun x₁ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hp_pos x₁).le hmarg_pos.le)]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hp_le x₁) hmarg_pos.le)
    (norm_nonneg _)

end OTEnergyHump

/-! ### Full Poincaré Geodesic CFM Specialization (`thm:CFMbound` Parts 1–3) -/

section PoincareCFMBound

private lemma expPowerFisherRaoDist_sq_le_of_norm_le {ι : Type*} [Fintype ι] {d : ℕ} {q : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    {σ_min M : ℝ} (hσm : 0 < σ_min) {x₁ : EuclideanSpace ℝ ι} (hx₁ : ‖x₁‖ ≤ M) :
    expPowerFisherRaoDist d q 0 1 x₁ σ_min ^ 2 ≤
      expPowerFisherScaleConst d q *
        Real.arcosh (1 + (expPowerFisherLocConst d q * M ^ 2 +
          expPowerFisherScaleConst d q * |σ_min - 1| ^ 2) /
          (2 * expPowerFisherScaleConst d q * σ_min)) ^ 2 := by
  have hden : 0 < 2 * expPowerFisherScaleConst d q * σ_min := by positivity
  have hnorm_le : ‖x₁ - 0‖ ^ 2 ≤ M ^ 2 := by
    rw [sub_zero]; exact pow_le_pow_left₀ (norm_nonneg x₁) hx₁ 2
  set u : ℝ := 1 + (expPowerFisherLocConst d q * ‖x₁ - 0‖ ^ 2 +
    expPowerFisherScaleConst d q * |σ_min - 1| ^ 2) /
    (2 * expPowerFisherScaleConst d q * 1 * σ_min)
  set v : ℝ := 1 + (expPowerFisherLocConst d q * M ^ 2 +
    expPowerFisherScaleConst d q * |σ_min - 1| ^ 2) /
    (2 * expPowerFisherScaleConst d q * σ_min)
  have hu_ge1 : 1 ≤ u := by
    have hnum_nn : 0 ≤ expPowerFisherLocConst d q * ‖x₁ - 0‖ ^ 2 +
        expPowerFisherScaleConst d q * |σ_min - 1| ^ 2 := by positivity
    have hden1 : 0 < 2 * expPowerFisherScaleConst d q * 1 * σ_min := by positivity
    linarith [div_nonneg hnum_nn hden1.le]
  have huv : u ≤ v := by
    dsimp only [u, v]
    rw [mul_one (2 * expPowerFisherScaleConst d q)]
    refine add_le_add_right (div_le_div_of_nonneg_right ?_ hden.le) 1
    nlinarith [hμc.le, hnorm_le]
  have harc : Real.arcosh u ≤ Real.arcosh v :=
    (Real.arcosh_le_arcosh (by linarith) (by linarith)).mpr huv
  have harc_sq : Real.arcosh u ^ 2 ≤ Real.arcosh v ^ 2 :=
    pow_le_pow_left₀ (Real.arcosh_nonneg hu_ge1) harc 2
  rw [expPowerFisherRaoDist_def, mul_pow, Real.sq_sqrt hσc.le]
  exact mul_le_mul_of_nonneg_left harc_sq hσc.le

/-- Joint measurability, normalization, uniform scale bounds, and `L²`/Fisher–Rao energy
integrability for conditional exponential-power paths along the Poincaré Fisher–Rao geodesic
when `q_data` has bounded support and `0 < σ_min ≤ 1`. -/
theorem poincareGeodesic_cfm_regularity {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (q_data : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    {q σ_min M : ℝ} (hq : 0 < q)
    (hμc : 0 < expPowerFisherLocConst (Fintype.card ι) q)
    (hσc : 0 < expPowerFisherScaleConst (Fintype.card ι) q)
    (hσm : 0 < σ_min) (hσm_le : σ_min ≤ 1) (hx₁_bd : ∀ᵐ x₁ ∂q_data, ‖x₁‖ ≤ M) :
    let d := Fintype.card ι
    let μ : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι :=
      fun x₁ ↦ poincareGeodesicLoc d q 0 x₁ 1 σ_min
    let σ : EuclideanSpace ℝ ι → ℝ → ℝ :=
      fun x₁ ↦ poincareGeodesicScale d q 0 x₁ 1 σ_min
    let p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ :=
      fun t x₁ x ↦ expPowerPDFReal (μ x₁ t) (((σ x₁ t) ^ 2) • (1 : Matrix ι ι ℝ)) q x
    let u_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
      fun t x₁ x ↦ locationScaleVectorField (μ x₁) (σ x₁) t x
    let σ_bound : ℝ :=
      √(1 + expPowerFisherLocConst d q * M ^ 2 / (4 * expPowerFisherScaleConst d q))
    AEStronglyMeasurable
        (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p_cond z.1 z.2.1 z.2.2)
        ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ x, 0 ≤ p_cond t x₁ x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data,
        Integrable (p_cond t x₁) volume ∧ ∫ x, p_cond t x₁ x = 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data, 0 < σ x₁ t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data, σ x₁ t ≤ σ_bound) ∧
      AEStronglyMeasurable
        (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ u_cond z.1 z.2.1 z.2.2)
        ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)) ∧
      Integrable
        (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          p_cond z.1 z.2.1 z.2.2 * ‖u_cond z.1 z.2.1 z.2.2‖ ^ 2)
        ((volume.restrict (Icc (0 : ℝ) 1)).prod (q_data.prod volume)) ∧
      Integrable (fun z : ℝ × EuclideanSpace ℝ ι ↦
        ‖deriv (μ z.2) z.1‖ ^ 2 + (d : ℝ) * expPowerVarScale d q * (deriv (σ z.2) z.1) ^ 2)
        ((volume.restrict (Icc (0 : ℝ) 1)).prod q_data) ∧
      Integrable (fun z : ℝ × EuclideanSpace ℝ ι ↦
        expPowerFisherNormSq d q (σ z.2 z.1) (deriv (μ z.2) z.1, deriv (σ z.2) z.1))
        ((volume.restrict (Icc (0 : ℝ) 1)).prod q_data) := by
  intro d μ σ p_cond u_cond σ_bound
  set μI := volume.restrict (Icc (0 : ℝ) 1)
  have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  obtain ⟨hμ_m, hσ_m, hdμ_m, hdσ_m⟩ :=
    measurable_poincareGeodesic_and_deriv d q (0 : EuclideanSpace ℝ ι) zero_lt_one hσm
  have hσ_all : ∀ x₁ t, 0 < σ x₁ t := fun x₁ t ↦
    poincareGeodesicScale_pos 0 x₁ hμc hσc zero_lt_one hσm t
  have hμ3 : Measurable fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ μ z.2.1 z.1 :=
    hμ_m.comp (measurable_snd.fst.prodMk measurable_fst)
  have hσ3 : Measurable fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ σ z.2.1 z.1 :=
    hσ_m.comp (measurable_snd.fst.prodMk measurable_fst)
  have hdμ3 :
      Measurable fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ deriv (μ z.2.1) z.1 :=
    hdμ_m.comp (measurable_snd.fst.prodMk measurable_fst)
  have hdσ3 :
      Measurable fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ deriv (σ z.2.1) z.1 :=
    hdσ_m.comp (measurable_snd.fst.prodMk measurable_fst)
  have hp_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p_cond z.1 z.2.1 z.2.2)
      (μI.prod (q_data.prod volume)) := by
    have heq : (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p_cond z.1 z.2.1 z.2.2) =
        fun z ↦ expPowerNormConst d q * (σ z.2.1 z.1) ^ (-(d : ℝ)) *
          Real.exp (- (‖z.2.2 - μ z.2.1 z.1‖ / σ z.2.1 z.1) ^ q / 2) :=
      funext fun z ↦ expPowerPDFReal_smul_one hq (hσ_all z.2.1 z.1) (μ z.2.1 z.1) z.2.2
    rw [heq]; exact (by fun_prop : Measurable _).aestronglyMeasurable
  have hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ x, 0 ≤ p_cond t x₁ x :=
    fun _ _ _ _ ↦ expPowerPDFReal_nonneg _ _ _ _
  have hp_prob : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data,
      Integrable (p_cond t x₁) volume ∧ ∫ x, p_cond t x₁ x = 1 := fun t _ ↦
    ae_of_all _ fun x₁ ↦ ⟨integrable_expPowerPDFReal _ _ _,
      integral_expPowerPDFReal hq (Matrix.PosDef.one.smul (sq_pos_of_pos (hσ_all x₁ t))) _⟩
  have hσ_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data, 0 < σ x₁ t :=
    fun t _ ↦ ae_of_all _ fun x₁ ↦ hσ_all x₁ t
  have hσ_le : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x₁ ∂q_data, σ x₁ t ≤ σ_bound := fun t ht ↦
    hx₁_bd.mono fun x₁ hx₁ ↦ poincareGeodesicScale_le_of_norm_le x₁ hμc hσc hσm hσm_le hx₁ ht
  have hu_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ u_cond z.1 z.2.1 z.2.2)
      (μI.prod (q_data.prod volume)) := by
    have heq : (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ u_cond z.1 z.2.1 z.2.2) =
        fun z ↦ deriv (μ z.2.1) z.1 +
          (deriv (σ z.2.1) z.1 / σ z.2.1 z.1) • (z.2.2 - μ z.2.1 z.1) := by
      funext z; dsimp only [u_cond]; rw [locationScaleVectorField_apply]
    rw [heq]; exact (by fun_prop : Measurable _).aestronglyMeasurable
  set E_max : ℝ := expPowerFisherScaleConst d q *
    Real.arcosh (1 + (expPowerFisherLocConst d q * M ^ 2 +
      expPowerFisherScaleConst d q * |σ_min - 1| ^ 2) /
      (2 * expPowerFisherScaleConst d q * σ_min)) ^ 2
  have hσ2 : Measurable fun z : ℝ × EuclideanSpace ℝ ι ↦ σ z.2 z.1 :=
    hσ_m.comp (measurable_snd.prodMk measurable_fst)
  have hdμ2 : Measurable fun z : ℝ × EuclideanSpace ℝ ι ↦ deriv (μ z.2) z.1 :=
    hdμ_m.comp (measurable_snd.prodMk measurable_fst)
  have hdσ2 : Measurable fun z : ℝ × EuclideanSpace ℝ ι ↦ deriv (σ z.2) z.1 :=
    hdσ_m.comp (measurable_snd.prodMk measurable_fst)
  have hfr_meas : AEStronglyMeasurable (fun z : ℝ × EuclideanSpace ℝ ι ↦
      expPowerFisherNormSq d q (σ z.2 z.1) (deriv (μ z.2) z.1, deriv (σ z.2) z.1))
      (μI.prod q_data) := by
    have heq : (fun z : ℝ × EuclideanSpace ℝ ι ↦
        expPowerFisherNormSq d q (σ z.2 z.1) (deriv (μ z.2) z.1, deriv (σ z.2) z.1)) =
        fun z ↦ (expPowerFisherLocConst d q * ‖deriv (μ z.2) z.1‖ ^ 2 +
          expPowerFisherScaleConst d q * (deriv (σ z.2) z.1) ^ 2) / (σ z.2 z.1) ^ 2 :=
      funext fun z ↦ expPowerFisherNormSq_def _ _ _ _
    rw [heq]; exact (by fun_prop : Measurable _).aestronglyMeasurable
  have hfr_int : Integrable (fun z : ℝ × EuclideanSpace ℝ ι ↦
      expPowerFisherNormSq d q (σ z.2 z.1) (deriv (μ z.2) z.1, deriv (σ z.2) z.1))
      (μI.prod q_data) := by
    refine (integrable_const E_max).mono' hfr_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hx₁_bd] with z hz
    have hnn := expPowerFisherNormSq_nonneg (σ z.2 z.1) hμc.le hσc.le
      (deriv (μ z.2) z.1, deriv (σ z.2) z.1)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn,
      (fisherRaoFlowEnergy_poincareGeodesic 0 z.2 hμc hσc zero_lt_one hσm).1 z.1]
    exact expPowerFisherRaoDist_sq_le_of_norm_le hμc hσc hσm hz
  have hvel_meas : AEStronglyMeasurable (fun z : ℝ × EuclideanSpace ℝ ι ↦
      ‖deriv (μ z.2) z.1‖ ^ 2 + (d : ℝ) * expPowerVarScale d q * (deriv (σ z.2) z.1) ^ 2)
      (μI.prod q_data) := (by fun_prop : Measurable _).aestronglyMeasurable
  have hvel_int : Integrable (fun z : ℝ × EuclideanSpace ℝ ι ↦
      ‖deriv (μ z.2) z.1‖ ^ 2 + (d : ℝ) * expPowerVarScale d q * (deriv (σ z.2) z.1) ^ 2)
      (μI.prod q_data) := by
    have hκ_nn : 0 ≤ fisherScaleKappa d q := (fisherScaleKappa_pos hμc).le
    have hvs_nn : 0 ≤ expPowerVarScale d q := expPowerVarScale_nonneg d hq
    refine (integrable_const (σ_bound ^ 2 * fisherScaleKappa d q * E_max)).mono' hvel_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
      Measure.quasiMeasurePreserving_snd.ae hx₁_bd] with z hzI hzM
    have hnn : 0 ≤ ‖deriv (μ z.2) z.1‖ ^ 2 +
        (d : ℝ) * expPowerVarScale d q * (deriv (σ z.2) z.1) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hpt := norm_sq_add_varScale_le_fisherScaleKappa_mul_fisherNormSq hμc hσc
      (hσ_all z.2 z.1).ne' (deriv (μ z.2) z.1) (deriv (σ z.2) z.1)
    have hσ2_le : (σ z.2 z.1) ^ 2 ≤ σ_bound ^ 2 := pow_le_pow_left₀ (hσ_all z.2 z.1).le
      (poincareGeodesicScale_le_of_norm_le z.2 hμc hσc hσm hσm_le hzM hzI) 2
    have hfr_le : expPowerFisherNormSq d q (σ z.2 z.1) (deriv (μ z.2) z.1, deriv (σ z.2) z.1) ≤
        E_max := by
      rw [(fisherRaoFlowEnergy_poincareGeodesic 0 z.2 hμc hσc zero_lt_one hσm).1 z.1]
      exact expPowerFisherRaoDist_sq_le_of_norm_le hμc hσc hσm hzM
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hσ2_le hκ_nn) hfr_le
      (expPowerFisherNormSq_nonneg (σ z.2 z.1) hμc.le hσc.le _) (mul_nonneg (sq_nonneg _) hκ_nn)
    linarith [show (d : ℝ) * expPowerVarScale d q * (deriv (σ z.2) z.1) ^ 2 =
      expPowerVarScale d q * (d : ℝ) * (deriv (σ z.2) z.1) ^ 2 by ring]
  have hu_L2 : Integrable
      (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        p_cond z.1 z.2.1 z.2.2 * ‖u_cond z.1 z.2.1 z.2.2‖ ^ 2)
      (μI.prod (q_data.prod volume)) := by
    let P₀ := expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q
    have : IsProbabilityMeasure P₀ := isProbabilityMeasure_expPowerMeasure hq Matrix.PosDef.one 0
    have hmean : ∫ z, z ∂P₀ = 0 := integral_id_expPowerMeasure_zero_one q
    have hL2 : MemLp id 2 P₀ := memLp_id_expPowerMeasure_zero_one hq
    have hm2 : ∫ z, ‖z‖ ^ 2 ∂P₀ = (d : ℝ) * expPowerVarScale d q := by
      simpa only [P₀, d, sub_zero, one_pow, mul_one, one_smul] using
        integral_norm_sub_sq_isoExpPowerMeasure hq zero_lt_one (0 : EuclideanSpace ℝ ι)
    have hslice_x₁ : ∀ t x₁,
        Integrable (fun x ↦ p_cond t x₁ x * ‖u_cond t x₁ x‖ ^ 2) volume ∧
        ∫ x, p_cond t x₁ x * ‖u_cond t x₁ x‖ ^ 2 =
          ‖deriv (μ x₁) t‖ ^ 2 + (d : ℝ) * expPowerVarScale d q * (deriv (σ x₁) t) ^ 2 := by
      intro t x₁
      have hp_eq : volume.withDensity (fun x ↦ ENNReal.ofReal (p_cond t x₁ x)) =
          locationScaleMeasure P₀ (μ x₁ t) (σ x₁ t) := by
        rw [isoExpPowerMeasure_eq_locationScaleMeasure hq (hσ_all x₁ t), isoExpPowerMeasure_def,
          expPowerMeasure_def]
        rfl
      have hp_aem : AEMeasurable (p_cond t x₁) volume :=
        (measurable_expPowerPDFReal _ _ _).aemeasurable
      have hp_nn : 0 ≤ᵐ[volume] p_cond t x₁ := ae_of_all _ fun x ↦ expPowerPDFReal_nonneg _ _ _ _
      have hu_cont : Continuous (fun x ↦ ‖u_cond t x₁ x‖ ^ 2) := by
        have heq : (fun x ↦ ‖u_cond t x₁ x‖ ^ 2) =
            fun x ↦ ‖deriv (μ x₁) t + (deriv (σ x₁) t / σ x₁ t) • (x - μ x₁ t)‖ ^ 2 := by
          funext x; dsimp only [u_cond]; rw [locationScaleVectorField_apply]
        rw [heq]; fun_prop
      have hcomp : ∀ z : EuclideanSpace ℝ ι,
          ‖u_cond t x₁ (locationScaleTransform (μ x₁ t) (σ x₁ t) z)‖ ^ 2 =
            (‖deriv (μ x₁) t‖ ^ 2 + 2 * deriv (σ x₁) t * ⟪deriv (μ x₁) t, z⟫) +
              (deriv (σ x₁) t) ^ 2 * ‖z‖ ^ 2 := fun z ↦ by
        dsimp only [u_cond]
        rw [locationScaleTransform_apply, locationScaleVectorField_apply, add_sub_cancel_left,
          smul_smul, div_mul_cancel₀ _ (hσ_all x₁ t).ne', norm_add_sq_real, real_inner_smul_right,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have hu_int_ls : Integrable (fun x ↦ ‖u_cond t x₁ x‖ ^ 2)
          (locationScaleMeasure P₀ (μ x₁ t) (σ x₁ t)) := by
        rw [locationScaleMeasure_def]
        refine (integrable_map_measure hu_cont.aestronglyMeasurable
          (measurable_locationScaleTransform (μ x₁ t) (σ x₁ t)).aemeasurable).mpr ?_
        rw [Function.comp_def]; simp_rw [hcomp]
        have hint_in : Integrable (fun z : EuclideanSpace ℝ ι ↦ ⟪deriv (μ x₁) t, z⟫) P₀ :=
          (innerSL ℝ (deriv (μ x₁) t)).integrable_comp (hL2.integrable one_le_two)
        exact ((integrable_const _).add (hint_in.const_mul _)).add
          ((hL2.integrable_norm_pow two_ne_zero).const_mul _)
      refine ⟨?_, ?_⟩
      · have hint := (TauCeti.Probability.integrable_withDensity_ofReal_iff hp_aem hp_nn).mp
          (hp_eq ▸ hu_int_ls)
        simpa only [smul_eq_mul] using hint
      · have hint := TauCeti.Probability.integral_withDensity_ofReal hp_aem hp_nn
          (fun x ↦ ‖u_cond t x₁ x‖ ^ 2)
        simp only [smul_eq_mul] at hint
        rw [← hint, hp_eq,
          integral_norm_locationScaleVectorField_sq P₀ hmean hL2 (μ x₁) (hσ_all x₁ t), hm2]
    have hF_meas : AEStronglyMeasurable
        (fun z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          p_cond z.1 z.2.1 z.2.2 * ‖u_cond z.1 z.2.1 z.2.2‖ ^ 2)
        (μI.prod (q_data.prod volume)) := hp_meas.mul (hu_meas.norm.pow 2)
    have habs (t : ℝ) (x₁ x : EuclideanSpace ℝ ι) :
        ‖p_cond t x₁ x * ‖u_cond t x₁ x‖ ^ 2‖ = p_cond t x₁ x * ‖u_cond t x₁ x‖ ^ 2 := by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (expPowerPDFReal_nonneg _ _ _ _) (sq_nonneg _))]
    have hvel_slices := ((integrable_prod_iff hvel_meas).mp hvel_int).1
    have hslice_prod : ∀ᵐ t ∂μI, Integrable (fun w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        p_cond t w.1 w.2 * ‖u_cond t w.1 w.2‖ ^ 2) (q_data.prod volume) := by
      filter_upwards [hF_meas.prodMk_left, hvel_slices] with t htm htvel
      refine (integrable_prod_iff htm).mpr ⟨ae_of_all _ fun x₁ ↦ (hslice_x₁ t x₁).1, ?_⟩
      refine htvel.congr (ae_of_all _ fun x₁ ↦ ?_)
      exact (hslice_x₁ t x₁).2.symm.trans
        (integral_congr_ae (ae_of_all _ fun x ↦ (habs t x₁ x).symm))
    refine (integrable_prod_iff hF_meas).mpr ⟨hslice_prod, ?_⟩
    refine hvel_int.integral_prod_left.congr ?_
    filter_upwards [hslice_prod] with t htprod
    have h1 : ∫ w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ‖p_cond t w.1 w.2 * ‖u_cond t w.1 w.2‖ ^ 2‖ ∂(q_data.prod volume) =
        ∫ w, p_cond t w.1 w.2 * ‖u_cond t w.1 w.2‖ ^ 2 ∂(q_data.prod volume) :=
      integral_congr_ae (ae_of_all _ fun w ↦ habs t w.1 w.2)
    rw [h1, integral_prod _ htprod]
    exact (integral_congr_ae (ae_of_all _ fun x₁ ↦ (hslice_x₁ t x₁).2)).symm
  exact ⟨hp_meas, hp_nonneg, hp_prob, hσ_pos, hσ_le, hu_meas, hu_L2, hvel_int, hfr_int⟩

/-- Full specialization of Theorem `thm:CFMbound` (parts 1–3) to the Poincaré Fisher–Rao geodesic
path `(poincareGeodesicLoc, poincareGeodesicScale)` between `(0, 1)` and `(x₁, σ_min)` when
`q_data` has bounded support `∀ᵐ x₁ ∂q_data, ‖x₁‖ ≤ M` and `0 < σ_min ≤ 1`. -/
theorem poincareGeodesic_cfmBound {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Nonempty Θ] (q_data : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    {q σ_min M : ℝ} (hq : 0 < q)
    (hμc : 0 < expPowerFisherLocConst (Fintype.card ι) q)
    (hσc : 0 < expPowerFisherScaleConst (Fintype.card ι) q)
    (hσm : 0 < σ_min) (hσm_le : σ_min ≤ 1) (hx₁_bd : ∀ᵐ x₁ ∂q_data, ‖x₁‖ ≤ M)
    (v : Θ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hv_meas : ∀ θ : Θ, AEStronglyMeasurable (Function.uncurry (v θ))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume))
    (hv_L2 : ∀ θ : Θ, Integrable
      (fun z : ℝ × EuclideanSpace ℝ ι ↦
        marginalDensity q_data
          (fun t x₁ x ↦ expPowerPDFReal (poincareGeodesicLoc (Fintype.card ι) q 0 x₁ 1 σ_min t)
            (((poincareGeodesicScale (Fintype.card ι) q 0 x₁ 1 σ_min t) ^ 2) •
              (1 : Matrix ι ι ℝ)) q x) z.1 z.2 *
          ‖v θ z.1 z.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume)) :
    let μ : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι :=
      fun x₁ ↦ poincareGeodesicLoc (Fintype.card ι) q 0 x₁ 1 σ_min
    let σ : EuclideanSpace ℝ ι → ℝ → ℝ :=
      fun x₁ ↦ poincareGeodesicScale (Fintype.card ι) q 0 x₁ 1 σ_min
    let p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ :=
      fun t x₁ x ↦ expPowerPDFReal (μ x₁ t) (((σ x₁ t) ^ 2) • (1 : Matrix ι ι ℝ)) q x
    let u_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
      fun t x₁ x ↦ locationScaleVectorField (μ x₁) (σ x₁) t x
    let σ_bound : ℝ := √(1 + expPowerFisherLocConst (Fintype.card ι) q * M ^ 2 /
      (4 * expPowerFisherScaleConst (Fintype.card ι) q))
    (∀ θ : Θ, cfmLoss q_data
        (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x)) u_cond (v θ) =
      fmLoss (marginalPathMeasure q_data p_cond) (marginalVectorField q_data p_cond u_cond) (v θ) +
        posteriorVecFieldVar q_data p_cond u_cond) ∧
      posteriorVecFieldVar q_data p_cond u_cond ≤ ⨅ θ : Θ, cfmLoss q_data
        (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x)) u_cond (v θ) ∧
      ((⨅ θ : Θ, cfmLoss q_data
          (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x)) u_cond (v θ)) =
          posteriorVecFieldVar q_data p_cond u_cond ↔
        (⨅ θ : Θ, fmLoss (marginalPathMeasure q_data p_cond)
          (marginalVectorField q_data p_cond u_cond) (v θ)) = 0) ∧
      cfmLoss q_data (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x))
          u_cond (marginalVectorField q_data p_cond u_cond) =
        posteriorVecFieldVar q_data p_cond u_cond ∧
      posteriorVecFieldVar q_data p_cond u_cond ≤
        σ_bound ^ 2 * fisherScaleKappa (Fintype.card ι) q *
          ∫ x₁, expPowerFisherRaoDist (Fintype.card ι) q 0 1 x₁ σ_min ^ 2 ∂q_data ∧
      ∫ x₁, fisherRaoFlowEnergy (Fintype.card ι) q (μ x₁) (σ x₁) ∂q_data =
        ∫ x₁, expPowerFisherRaoDist (Fintype.card ι) q 0 1 x₁ σ_min ^ 2 ∂q_data := by
  intro μ σ p_cond u_cond σ_bound
  obtain ⟨hp_meas, hp_nonneg, hp_prob, hσ_pos, hσ_le, hu_meas, hu_L2, hvel_int, hfr_int⟩ :=
    poincareGeodesic_cfm_regularity q_data hq hμc hσc hσm hσm_le hx₁_bd
  have henergy_eq :
      ∫ x₁, fisherRaoFlowEnergy (Fintype.card ι) q (μ x₁) (σ x₁) ∂q_data =
        ∫ x₁, expPowerFisherRaoDist (Fintype.card ι) q 0 1 x₁ σ_min ^ 2 ∂q_data := by
    congr 1; funext x₁
    exact (fisherRaoFlowEnergy_poincareGeodesic 0 x₁ hμc hσc zero_lt_one hσm).2
  refine ⟨fun θ ↦ cfmLoss_eq_fmLoss_add_posteriorVecFieldVar q_data (p_cond := p_cond)
      (u_cond := u_cond) hp_meas hp_nonneg hp_prob hu_meas hu_L2 (hv_meas θ) (hv_L2 θ),
    posteriorVecFieldVar_le_iInf_cfmLoss q_data (p_cond := p_cond) (u_cond := u_cond) v
      hp_meas hp_nonneg hp_prob hu_meas hu_L2 hv_meas hv_L2,
    iInf_cfmLoss_eq_posteriorVecFieldVar_iff q_data (p_cond := p_cond) (u_cond := u_cond) v
      hp_meas hp_nonneg hp_prob hu_meas hu_L2 hv_meas hv_L2,
    cfmLoss_marginalVectorField_eq_posteriorVecFieldVar q_data (p_cond := p_cond)
      (u_cond := u_cond) hp_meas hp_nonneg hp_prob hu_meas hu_L2,
    ?_, henergy_eq⟩
  exact (posteriorVecFieldVar_le_fisherRaoFlowEnergy q_data hq hμc hσc (μ := μ) (σ := σ)
    hp_meas hσ_pos hσ_le hu_meas hu_L2 hvel_int hfr_int).trans_eq (congrArg _ henergy_eq)

/-- In dimension `2 ≤ Fintype.card ι`, the Poincaré geodesic `thm:CFMbound` specialization
(`poincareGeodesic_cfmBound`) holds for every shape `0 < q` without further restriction on `q`. -/
theorem poincareGeodesic_cfmBound_of_two_le {ι Θ : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty Θ] (hd : 2 ≤ Fintype.card ι)
    (q_data : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q_data]
    {q σ_min M : ℝ} (hq : 0 < q)
    (hσm : 0 < σ_min) (hσm_le : σ_min ≤ 1) (hx₁_bd : ∀ᵐ x₁ ∂q_data, ‖x₁‖ ≤ M)
    (v : Θ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hv_meas : ∀ θ : Θ, AEStronglyMeasurable (Function.uncurry (v θ))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume))
    (hv_L2 : ∀ θ : Θ, Integrable
      (fun z : ℝ × EuclideanSpace ℝ ι ↦
        marginalDensity q_data
          (fun t x₁ x ↦ expPowerPDFReal (poincareGeodesicLoc (Fintype.card ι) q 0 x₁ 1 σ_min t)
            (((poincareGeodesicScale (Fintype.card ι) q 0 x₁ 1 σ_min t) ^ 2) •
              (1 : Matrix ι ι ℝ)) q x) z.1 z.2 *
          ‖v θ z.1 z.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume)) :
    let d := Fintype.card ι
    let μ : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι :=
      fun x₁ ↦ poincareGeodesicLoc d q 0 x₁ 1 σ_min
    let σ : EuclideanSpace ℝ ι → ℝ → ℝ :=
      fun x₁ ↦ poincareGeodesicScale d q 0 x₁ 1 σ_min
    let p_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ :=
      fun t x₁ x ↦ expPowerPDFReal (μ x₁ t) (((σ x₁ t) ^ 2) • (1 : Matrix ι ι ℝ)) q x
    let u_cond : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
      fun t x₁ x ↦ locationScaleVectorField (μ x₁) (σ x₁) t x
    let σ_bound : ℝ :=
      √(1 + expPowerFisherLocConst d q * M ^ 2 / (4 * expPowerFisherScaleConst d q))
    (∀ θ : Θ, cfmLoss q_data
        (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x)) u_cond (v θ) =
      fmLoss (marginalPathMeasure q_data p_cond) (marginalVectorField q_data p_cond u_cond) (v θ) +
        posteriorVecFieldVar q_data p_cond u_cond) ∧
      posteriorVecFieldVar q_data p_cond u_cond ≤ ⨅ θ : Θ, cfmLoss q_data
        (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x)) u_cond (v θ) ∧
      ((⨅ θ : Θ, cfmLoss q_data
          (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x)) u_cond (v θ)) =
          posteriorVecFieldVar q_data p_cond u_cond ↔
        (⨅ θ : Θ, fmLoss (marginalPathMeasure q_data p_cond)
          (marginalVectorField q_data p_cond u_cond) (v θ)) = 0) ∧
      cfmLoss q_data (fun t x₁ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_cond t x₁ x))
          u_cond (marginalVectorField q_data p_cond u_cond) =
        posteriorVecFieldVar q_data p_cond u_cond ∧
      posteriorVecFieldVar q_data p_cond u_cond ≤
        σ_bound ^ 2 * fisherScaleKappa d q *
          ∫ x₁, expPowerFisherRaoDist d q 0 1 x₁ σ_min ^ 2 ∂q_data ∧
      ∫ x₁, fisherRaoFlowEnergy d q (μ x₁) (σ x₁) ∂q_data =
        ∫ x₁, expPowerFisherRaoDist d q 0 1 x₁ σ_min ^ 2 ∂q_data := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact poincareGeodesic_cfmBound q_data hq (expPowerFisherLocConst_pos_of_two_le hd hq)
    (expPowerFisherScaleConst_pos Fintype.card_pos hq) hσm hσm_le hx₁_bd v hv_meas hv_L2

end PoincareCFMBound

end Papers.arxiv_2609_34613

end
end
