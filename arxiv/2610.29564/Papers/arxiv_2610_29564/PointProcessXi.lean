module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Andreis, Luca Avena, Rajat Subhra
   Hazra, Elena Matteini, "Inhomogeneous random graphs: how heavy tails reshape connectivity",
   arXiv:2610.29564, https://arxiv.org/abs/2610.29564v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2610_29564.PointProcessApproximation

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Giant-Component Moments, Zero Probability, and Non-Degeneracy of Ξ

This module establishes the Laplace expectation formula for $\psi_w(\Pi)$, the mean formula for
$\Xi = F(\Pi)$, the Section 4 zero-set characterization $F(\Pi) = 0 \iff \Pi([1, \infty]) \ne 0$,
the exact zero probability $\mathbb{P}(\Xi = 0) = 1 - e^{-\lambda}$, almost-sure strict bound
$\Xi < 1$, and positive variance $\mathrm{Var}(\Xi) > 0$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_29564.integral_psiFunctional_pppLaw`
- `Papers.arxiv_2610_29564.integral_giantCompFunctional_pppLaw`
- `Papers.arxiv_2610_29564.ae_giantCompFunctional_eq_zero_iff`
- `Papers.arxiv_2610_29564.measureReal_giantCompFunctional_eq_zero`
- `Papers.arxiv_2610_29564.ae_giantCompFunctional_lt_one`
- `Papers.arxiv_2610_29564.variance_giantCompFunctional_pos`

## Source correspondence

`Arxiv_version_FINAL.tex`:
- Section 1.2.2 (line 711) & Section 4 (lines 1682, 1718–1743):
  `integral_psiFunctional_pppLaw`, `integral_giantCompFunctional_pppLaw`,
  `ae_giantCompFunctional_eq_zero_iff`, `measureReal_giantCompFunctional_eq_zero`,
  `ae_giantCompFunctional_lt_one`, `variance_giantCompFunctional_pos`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Measure ProbabilityTheory Real Set Topology
open scoped BigOperators CompactlySupported ENNReal NNReal Topology

namespace Papers.arxiv_2610_29564

/-- Laplace expectation of `ψ_w(Π)` under `pppLaw α lam` (`0 < α < 1`, `0 < lam`, `0 < w`):
`E[ψ_w(Π)] = exp (-(lam / (1 - α)) * w ^ α)`. -/
theorem integral_psiFunctional_pppLaw {α lam w : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hw : 0 < w) :
    ∫ μ : PPPSpace, psiFunctional w μ ∂(pppLaw α lam : Measure PPPSpace) =
      Real.exp (-(lam / (1 - α)) * w ^ α) := by
  let P : Measure PPPSpace := (pppLaw α lam : Measure PPPSpace)
  let U := Set.Iio (posENNRealOfReal w⁻¹ (inv_pos.mpr hw))
  let S := Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw))
  let φ : PosENNReal → ℝ≥0∞ := fun z ↦
    if z ∈ S then ⊤ else ENNReal.ofReal (-Real.log (1 - z.1.toReal * w))
  have hφ_meas : Measurable φ :=
    Measurable.ite measurableSet_Ici measurable_const
      (ENNReal.measurable_ofReal.comp ((Real.measurable_log.comp (measurable_const.sub
        ((ENNReal.measurable_toReal.comp measurable_subtype_coe).mul measurable_const))).neg))
  have hg_meas : Measurable (logIntegrand w) :=
    measurable_logIntegrand_uncurried.comp (measurable_const.prodMk measurable_id)
  have hg_int := integrable_logIntegrand_pppIntensity hα0 hα1 hlam hw
  have hae_lap : ∀ᵐ μ : PPPSpace ∂P,
      ENNReal.ofReal (psiFunctional w μ) =
        (ENNReal.expNeg (∫⁻ z, φ z ∂(μ : Measure PosENNReal)) : ℝ≥0∞) := by
    filter_upwards [(isPoissonRandomMeasure_pppLaw α lam).ae_integrable hg_meas hg_int] with μ hμ_g
    by_cases h0 : (μ : Measure PosENNReal) S = 0
    · rw [psiFunctional_of_pos_of_integrable hw hμ_g, ite_eq_left h0]
      have hae_notS : ∀ᵐ z ∂(μ : Measure PosENNReal), z ∉ S := ae_iff.mpr (by simpa using h0)
      have hlint_eq : ∫⁻ z, φ z ∂(μ : Measure PosENNReal) =
          ∫⁻ z, ENNReal.ofReal (logIntegrand w z) ∂(μ : Measure PosENNReal) := by
        refine lintegral_congr_ae (hae_notS.mono fun z hz ↦ ?_)
        have hmemU : z ∈ U := not_le.mp (show ¬ posENNRealOfReal w⁻¹ (inv_pos.mpr hw) ≤ z from hz)
        change φ z = ENNReal.ofReal (logIntegrand w z)
        rw [congrFun (logIntegrand_of_pos hw) z, indicator_of_mem hmemU]
        simp [φ, hz]
      have h_ind : U.indicator (fun z : PosENNReal ↦ -Real.log (1 - z.1.toReal * w)) =
          logIntegrand w := (logIntegrand_of_pos hw).symm
      rw [hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hμ_g
        (ae_of_all _ (logIntegrand_nonneg w)), ← integral_indicator measurableSet_Iio, h_ind]
      set I := ∫ z, logIntegrand w z ∂(μ : Measure PosENNReal)
      have hI_nn : 0 ≤ I := integral_nonneg (logIntegrand_nonneg w)
      have hcoe : ENNReal.ofReal I = (Real.toNNReal I : ℝ≥0∞) := rfl
      rw [hcoe, ENNReal.expNeg_coe, Real.coe_toNNReal I hI_nn, ENNReal.ofReal]
    · rw [psiFunctional_of_pos hw, ite_eq_right h0, ENNReal.ofReal_zero]
      have htop_int : ∫⁻ z, φ z ∂(μ : Measure PosENNReal) = ⊤ := by
        refine top_unique ?_
        calc (⊤ : ℝ≥0∞) = ⊤ * (μ : Measure PosENNReal) S := (ENNReal.top_mul h0).symm
          _ = ∫⁻ z, S.indicator (fun _ ↦ ⊤) z ∂(μ : Measure PosENNReal) :=
              (lintegral_indicator_const measurableSet_Ici ⊤).symm
          _ ≤ ∫⁻ z, φ z ∂(μ : Measure PosENNReal) := lintegral_mono fun z ↦ by
              by_cases hz : z ∈ S <;> simp [φ, hz]
      simp [htop_int]
  have hlap := (isPoissonRandomMeasure_pppLaw α lam).laplaceFunctional_eq_expNeg hφ_meas
  rw [Measure.laplaceFunctional_def] at hlap
  have hlint_psi : ∫⁻ μ : PPPSpace, ENNReal.ofReal (psiFunctional w μ) ∂P =
      (ENNReal.expNeg (∫⁻ z, 1 - (ENNReal.expNeg (φ z) : ℝ≥0∞) ∂pppIntensity α lam) : ℝ≥0∞) :=
    (lintegral_congr_ae hae_lap).trans hlap
  have hrate : ∫⁻ z, 1 - (ENNReal.expNeg (φ z) : ℝ≥0∞) ∂pppIntensity α lam =
      ENNReal.ofReal ((lam / (1 - α)) * w ^ α) := by
    rw [lintegral_pppIntensity hα0 hlam (by fun_prop)]
    have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
        (1 - (ENNReal.expNeg (φ (posENNRealOfRealOrTop t)) : ℝ≥0∞)) *
            ENNReal.ofReal (lam * α * t ^ (-(α + 1))) =
          ENNReal.ofReal (min (t * w) 1 * (lam * α * t ^ (-(α + 1)))) := by
      intro t (ht : 0 < t)
      rw [posENNRealOfRealOrTop_of_pos ht]
      by_cases hge : w⁻¹ ≤ t
      · have hmem : posENNRealOfReal t ht ∈ S :=
          (posENNRealOfReal_le_iff (inv_pos.mpr hw) ht).mpr hge
        have htw : 1 ≤ t * w := by
          have := mul_le_mul_of_nonneg_right hge hw.le; rwa [inv_mul_cancel₀ hw.ne'] at this
        simp [φ, hmem, min_eq_right htw]
      · have hnmem : posENNRealOfReal t ht ∉ S := by
          change ¬ posENNRealOfReal w⁻¹ (inv_pos.mpr hw) ≤ posENNRealOfReal t ht
          rw [posENNRealOfReal_le_iff (inv_pos.mpr hw) ht]; exact hge
        have htw : t * w < 1 := by
          have := mul_lt_mul_of_pos_right (not_le.mp hge) hw; rwa [inv_mul_cancel₀ hw.ne'] at this
        have htw_nn : 0 ≤ t * w := mul_nonneg ht.le hw.le
        have hlog_nn : 0 ≤ -Real.log (1 - t * w) :=
          neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith [htw_nn]))
        have hexp_eq : (ENNReal.expNeg (ENNReal.ofReal (-Real.log (1 - t * w))) : ℝ≥0∞) =
            ENNReal.ofReal (1 - t * w) := by
          have hcoe : ENNReal.ofReal (-Real.log (1 - t * w)) =
              (Real.toNNReal (-Real.log (1 - t * w)) : ℝ≥0∞) := rfl
          rw [hcoe, ENNReal.expNeg_coe, Real.coe_toNNReal _ hlog_nn, neg_neg,
            Real.exp_log (by linarith), ENNReal.ofReal]
        rw [min_eq_left htw.le]
        simp only [φ, hnmem, ite_false, toReal_posENNRealOfReal, hexp_eq]
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith),
          show (1 : ℝ) - (1 - t * w) = t * w by ring, ← ENNReal.ofReal_mul (by positivity)]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
    have hi1 : IntegrableOn (fun t : ℝ ↦ (lam * α * w) * t ^ (-α)) (Set.Ioc 0 w⁻¹) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := w⁻¹) (by linarith)).const_mul
        (lam * α * w) |>.1
    have hi1' : IntegrableOn (fun t : ℝ ↦ min (t * w) 1 * (lam * α * t ^ (-(α + 1))))
        (Set.Ioc 0 w⁻¹) := hi1.congr_fun (fun t ⟨ht0, htle⟩ ↦ by
      have htw : t * w ≤ 1 := by
        have := mul_le_mul_of_nonneg_right htle hw.le; rwa [inv_mul_cancel₀ hw.ne'] at this
      dsimp only
      rw [min_eq_left htw]
      calc (lam * α * w) * t ^ (-α)
          = (lam * α * w) * (t ^ (1 : ℝ) * t ^ (-(α + 1))) := by
            rw [← rpow_add ht0]; congr 2; ring
        _ = t * w * (lam * α * t ^ (-(α + 1))) := by rw [rpow_one]; ring) measurableSet_Ioc
    have hi2 : IntegrableOn (fun t : ℝ ↦ lam * α * t ^ (-(α + 1))) (Set.Ioi w⁻¹) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) (inv_pos.mpr hw)).const_mul _
    have hi2' : IntegrableOn (fun t : ℝ ↦ min (t * w) 1 * (lam * α * t ^ (-(α + 1))))
        (Set.Ioi w⁻¹) := hi2.congr_fun (fun t (ht : w⁻¹ < t) ↦ by
      have htw : 1 ≤ t * w := by
        have := mul_le_mul_of_nonneg_right ht.le hw.le; rwa [inv_mul_cancel₀ hw.ne'] at this
      dsimp only; rw [min_eq_right htw, one_mul]) measurableSet_Ioi
    have hsplit_int : ∫ t in Set.Ioi (0 : ℝ), min (t * w) 1 * (lam * α * t ^ (-(α + 1))) =
        (lam / (1 - α)) * w ^ α := by
      have hU : Set.Ioi (0 : ℝ) = Set.Ioc 0 w⁻¹ ∪ Set.Ioi w⁻¹ :=
        (Ioc_union_Ioi_eq_Ioi (inv_nonneg.mpr hw.le)).symm
      rw [hU, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi1' hi2',
        setIntegral_congr_fun measurableSet_Ioc (fun t ⟨ht0, htle⟩ ↦ by
          have htw : t * w ≤ 1 := by
            have := mul_le_mul_of_nonneg_right htle hw.le; rwa [inv_mul_cancel₀ hw.ne'] at this
          change min (t * w) 1 * (lam * α * t ^ (-(α + 1))) = (lam * α * w) * t ^ (-α)
          rw [min_eq_left htw]
          calc t * w * (lam * α * t ^ (-(α + 1)))
              = (lam * α * w) * (t ^ (1 : ℝ) * t ^ (-(α + 1))) := by rw [rpow_one]; ring
            _ = (lam * α * w) * t ^ (-α) := by rw [← rpow_add ht0]; congr 2; ring),
        setIntegral_congr_fun measurableSet_Ioi (fun t (ht : w⁻¹ < t) ↦ by
          have htw : 1 ≤ t * w := by
            have := mul_le_mul_of_nonneg_right ht.le hw.le; rwa [inv_mul_cancel₀ hw.ne'] at this
          change min (t * w) 1 * (lam * α * t ^ (-(α + 1))) = lam * α * t ^ (-(α + 1))
          rw [min_eq_right htw, one_mul]),
        ← intervalIntegral.integral_of_le (inv_nonneg.mpr hw.le),
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        zero_rpow (by linarith : -α + 1 ≠ 0), sub_zero,
        integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (inv_pos.mpr hw)]
      have hw1 : w⁻¹ ^ (-α + 1) = w ^ (α - 1) := by
        rw [inv_rpow hw.le, ← rpow_neg hw.le]; congr 1; ring
      have hw2 : w⁻¹ ^ (-(α + 1) + 1) = w ^ α := by
        rw [inv_rpow hw.le, ← rpow_neg hw.le]; congr 1; ring
      have hwa : w * w ^ (α - 1) = w ^ α := by
        calc w * w ^ (α - 1) = w ^ (1 : ℝ) * w ^ (α - 1) := by rw [rpow_one]
          _ = w ^ (1 + (α - 1)) := by rw [← rpow_add hw]
          _ = w ^ α := by congr 1; ring
      rw [hw1, hw2, show lam * α * w * (w ^ (α - 1) / (-α + 1)) =
        lam * α * (w * w ^ (α - 1)) / (1 - α) by ring, hwa]
      have hne1 : (1 - α) ≠ 0 := sub_ne_zero.mpr hα1.ne'
      have hne2 : -(α + 1) + 1 ≠ 0 := by linarith
      field_simp [hne1, hne2]; ring
    have htotal_int : IntegrableOn (fun t : ℝ ↦ min (t * w) 1 * (lam * α * t ^ (-(α + 1))))
        (Set.Ioi (0 : ℝ)) := by
      rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 w⁻¹ ∪ Set.Ioi w⁻¹ from
        (Ioc_union_Ioi_eq_Ioi (inv_nonneg.mpr hw.le)).symm]
      exact hi1'.union hi2'
    rw [← ofReal_integral_eq_lintegral_ofReal htotal_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by positivity), hsplit_int]
  rw [hrate] at hlint_psi
  have hc_nn : 0 ≤ (lam / (1 - α)) * w ^ α :=
    mul_nonneg (div_nonneg hlam.le (sub_pos.mpr hα1).le) (rpow_nonneg hw.le α)
  have hexp_rhs : (ENNReal.expNeg (ENNReal.ofReal ((lam / (1 - α)) * w ^ α)) : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (-(lam / (1 - α)) * w ^ α)) := by
    have hcoe : ENNReal.ofReal ((lam / (1 - α)) * w ^ α) =
        (Real.toNNReal ((lam / (1 - α)) * w ^ α) : ℝ≥0∞) := rfl
    rw [hcoe, ENNReal.expNeg_coe, Real.coe_toNNReal _ hc_nn, neg_mul, ENNReal.ofReal]
  rw [hexp_rhs] at hlint_psi
  have hpsi_int : Integrable (psiFunctional w) P :=
    Integrable.of_bound (measurable_psiFunctional w).aestronglyMeasurable 1
      (ae_of_all _ fun μ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (psiFunctional_bounds w μ).1]
        exact (psiFunctional_bounds w μ).2)
  rw [← ofReal_integral_eq_lintegral_ofReal hpsi_int
      (ae_of_all _ fun μ ↦ (psiFunctional_bounds w μ).1)] at hlint_psi
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun μ ↦ (psiFunctional_bounds w μ).1)
    (Real.exp_pos _).le).mp hlint_psi

/-- Expectation formula for `Ξ = F(Π)` under `pppLaw α lam` (`0 < α < 1`, `0 < lam`):
`E[F(Π)] = ∫_{w ≥ 1} exp(-(lam / (1 - α)) * w ^ α) dPareto(1, α)`. -/
theorem integral_giantCompFunctional_pppLaw {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) :
    ∫ μ : PPPSpace, giantCompFunctional α μ ∂(pppLaw α lam : Measure PPPSpace) =
      ∫ w, Real.exp (-(lam / (1 - α)) * w ^ α) ∂ProbabilityTheory.paretoMeasure 1 α := by
  let P : Measure PPPSpace := (pppLaw α lam : Measure PPPSpace)
  let Q : Measure ℝ := ProbabilityTheory.paretoMeasure 1 α
  have : IsProbabilityMeasure Q := ProbabilityTheory.isProbabilityMeasure_paretoMeasure one_pos hα0
  have hprod_int : Integrable (fun p : PPPSpace × ℝ ↦ psiFunctional p.2 p.1) (P.prod Q) :=
    Integrable.of_bound
      (measurable_psiFunctional_uncurried.comp measurable_swap).aestronglyMeasurable 1
      (ae_of_all _ fun ⟨μ, w⟩ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (psiFunctional_bounds w μ).1]
        exact (psiFunctional_bounds w μ).2)
  simp_rw [giantCompFunctional_of_pos hα0]
  rw [integral_integral_swap hprod_int]
  refine integral_congr_ae ((TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α).mono fun w hw ↦ ?_)
  exact integral_psiFunctional_pppLaw hα0 hα1 hlam (one_pos.trans_le hw)

/-- Zero-set characterization of `F(Π)`: almost surely under `pppLaw α lam`
(`0 < α < 1`, `0 < lam`), `F(Π) = 0 ↔ Π([1, ∞]) ≠ 0`. -/
theorem ae_giantCompFunctional_eq_zero_iff {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) :
    ∀ᵐ μ : PPPSpace ∂(pppLaw α lam : Measure PPPSpace),
      giantCompFunctional α μ = 0 ↔
        (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal 1 one_pos)) ≠ 0 := by
  let Q := ProbabilityTheory.paretoMeasure 1 α
  have : IsProbabilityMeasure Q := ProbabilityTheory.isProbabilityMeasure_paretoMeasure one_pos hα0
  let smallSum : PosENNReal → ℝ := fun z ↦ if z.1 < ENNReal.ofReal 1 then z.1.toReal else 0
  have hsmall_meas : Measurable smallSum :=
    Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
      (ENNReal.measurable_toReal.comp measurable_subtype_coe) measurable_const
  have hsmall_int : Integrable smallSum (pppIntensity α lam) := by
    rw [integrable_pppIntensity_iff hα0 hlam hsmall_meas]
    have hcongr : EqOn
        (fun t : ℝ ↦ smallSum (posENNRealOfRealOrTop t) * (lam * α * t ^ (-(α + 1))))
        ((Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ lam * α * t ^ (-α))) (Set.Ioi 0) := by
      intro t (ht : 0 < t); dsimp only
      by_cases ht1 : t < 1
      · have hlt : (posENNRealOfReal t ht).1 < ENNReal.ofReal 1 :=
          (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr ht1
        simp only [posENNRealOfRealOrTop_of_pos ht, smallSum, hlt, ite_true,
          toReal_posENNRealOfReal, mem_Ioo, ht, ht1, and_self, indicator_of_mem]
        calc t * (lam * α * t ^ (-(α + 1))) = lam * α * (t ^ (1 : ℝ) * t ^ (-(α + 1))) := by
              rw [rpow_one]; ring
          _ = lam * α * t ^ (-α) := by rw [← rpow_add ht]; congr 2; ring
      · have hge : ¬ (posENNRealOfReal t ht).1 < ENNReal.ofReal 1 := by
          change ¬ ENNReal.ofReal t < ENNReal.ofReal 1
          rw [ENNReal.ofReal_lt_ofReal_iff one_pos]; exact ht1
        have hsm0 : smallSum (posENNRealOfRealOrTop t) = 0 := by
          rw [posENNRealOfRealOrTop_of_pos ht]; dsimp only [smallSum]; exact ite_eq_right hge
        have hnmem : t ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ ht1 h.2
        rw [hsm0, zero_mul, indicator_of_notMem hnmem]
    rw [integrableOn_congr_fun hcongr measurableSet_Ioi]
    exact Integrable.integrableOn ((integrable_indicator_iff measurableSet_Ioo).mpr
      (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1.mono_set
        Ioo_subset_Ioc_self).const_mul (lam * α)))
  filter_upwards [ae_isIntegerValued_pppLaw α lam, ae_psiFunctional_eq_tprod_pppLaw hα0 hα1 hlam,
    (isPoissonRandomMeasure_pppLaw α lam).ae_integrable hsmall_meas hsmall_int] with
    μ hμ_int ⟨hatoms, _⟩ hμ_small
  have : SigmaFinite (μ : Measure PosENNReal) := inferInstance
  constructor
  · intro hF0
    by_contra h0
    let A := (μ : Measure PosENNReal).positiveSingletons
    have hμ_sum : (μ : Measure PosENNReal) =
        Measure.sum (fun x : A ↦ Measure.dirac (x : PosENNReal)) := by
      rw [hμ_int.eq_sum_smul_dirac]; congr 1; ext x; rw [(hatoms x.1 x.2).1, one_smul]
    have hall_lt1 (x : A) : x.1.1.toReal < 1 := by
      have hnmem : x.1 ∉ Set.Ici (posENNRealOfReal 1 one_pos) := fun hmem ↦
        not_le_of_gt zero_lt_one <| by
          have hle := measure_mono (μ := (μ : Measure PosENNReal)) (singleton_subset_iff.mpr hmem)
          rwa [(hatoms x.1 x.2).1, h0] at hle
      exact ((ENNReal.toReal_lt_toReal (hatoms x.1 x.2).2 ENNReal.ofReal_ne_top).mpr
        (not_le.mp hnmem)).trans_eq (ENNReal.toReal_ofReal zero_le_one)
    have hfin_ge : {x : A | ENNReal.ofReal (1 / 2) ≤ x.1.1}.Finite := by
      have hmass_lt : (μ : Measure PosENNReal)
          (Set.Ici (posENNRealOfReal (1 / 2) (by norm_num))) < ∞ :=
        (isCompact_Ici_posENNRealOfReal (by norm_num)).measure_lt_top
      rw [hμ_sum, Measure.sum_apply _ measurableSet_Ici] at hmass_lt
      refine (ENNReal.finite_const_le_of_tsum_ne_top hmass_lt.ne one_ne_zero).subset fun x hx ↦ ?_
      change 1 ≤ (Measure.dirac x.1 : Measure PosENNReal)
        (Set.Ici (posENNRealOfReal (1 / 2) (by norm_num)))
      rw [Measure.dirac_apply' _ measurableSet_Ici]
      have hmem : (x : PosENNReal) ∈ Set.Ici (posENNRealOfReal (1 / 2) (by norm_num)) := hx
      rw [indicator_of_mem hmem, Pi.one_apply]
    let S_big := hfin_ge.toFinset
    let M : ℝ := if hne : S_big.Nonempty then
      max (1 / 2) (S_big.sup' hne fun x ↦ x.1.1.toReal) else 1 / 2
    have hM_ge : 1 / 2 ≤ M := by
      dsimp only [M]; split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    have hM_lt1 : M < 1 := by
      dsimp only [M]; split_ifs with hne
      · exact max_lt (by norm_num) ((Finset.sup'_lt_iff hne).mpr fun x _ ↦ hall_lt1 x)
      · norm_num
    have hall_le_M (x : A) : x.1.1.toReal ≤ M := by
      by_cases hx : x ∈ S_big
      · have hne : S_big.Nonempty := ⟨x, hx⟩
        dsimp only [M]; rw [dite_eq_left hne]
        exact (Finset.le_sup' (f := fun y : A ↦ y.1.1.toReal) hx).trans (le_max_right _ _)
      · have hlt : x.1.1 < ENNReal.ofReal (1 / 2) := not_le.mp (by simpa [S_big] using hx)
        exact (((ENNReal.toReal_lt_toReal (hatoms x.1 x.2).2 ENNReal.ofReal_ne_top).mpr
          hlt).le.trans_eq (ENNReal.toReal_ofReal (by norm_num))).trans hM_ge
    let u₀ : ℝ := (1 + M⁻¹) / 2
    have hM0 : 0 < M := by linarith
    have h1_lt_invM : 1 < M⁻¹ := (one_lt_inv₀ hM0).mpr hM_lt1
    have hu₀_gt1 : 1 < u₀ := by dsimp [u₀]; linarith
    have hu₀_lt_invM : u₀ < M⁻¹ := by dsimp [u₀]; linarith
    have hu₀_pos : 0 < u₀ := one_pos.trans hu₀_gt1
    have hpsi_mono : ∀ w ∈ Set.Icc 1 u₀, psiFunctional u₀ μ ≤ psiFunctional w μ :=
      fun _ ⟨_, hwu₀⟩ ↦ psiFunctional_antitone μ hwu₀
    have hpsi_pos : ∀ w ∈ Set.Icc 1 u₀, 0 < psiFunctional w μ := by
      have hwM : u₀ * M < 1 := by
        have := mul_lt_mul_of_pos_right hu₀_lt_invM hM0; rwa [inv_mul_cancel₀ hM0.ne'] at this
      have htail_u₀ : (μ : Measure PosENNReal)
          (Set.Ici (posENNRealOfReal u₀⁻¹ (inv_pos.mpr hu₀_pos))) = 0 := by
        rw [hμ_sum, Measure.sum_apply _ measurableSet_Ici]
        refine tsum_eq_zero_iff.mpr fun x ↦ ?_
        rw [Measure.dirac_apply' _ measurableSet_Ici]
        have hnmem : x.1 ∉ Set.Ici (posENNRealOfReal u₀⁻¹ (inv_pos.mpr hu₀_pos)) := by
          intro hmem
          have hge : u₀⁻¹ ≤ x.1.1.toReal :=
            (ENNReal.toReal_ofReal (inv_nonneg.mpr hu₀_pos.le)) ▸
              ENNReal.toReal_mono (hatoms x.1 x.2).2 hmem
          have hux : 1 ≤ u₀ * x.1.1.toReal := by
            have := mul_le_mul_of_nonneg_left hge hu₀_pos.le
            rwa [mul_inv_cancel₀ hu₀_pos.ne'] at this
          have : u₀ * x.1.1.toReal ≤ u₀ * M := mul_le_mul_of_nonneg_left (hall_le_M x) hu₀_pos.le
          linarith
        simp [hnmem]
      have hae_atoms : ∀ᵐ z ∂(μ : Measure PosENNReal), z ∈ A := by
        rw [ae_iff, hμ_sum, show {a : PosENNReal | a ∉ A} = Aᶜ from rfl,
          Measure.sum_apply _ (Measure.measurableSet_positiveSingletons _).compl]
        refine tsum_eq_zero_iff.mpr fun x ↦ ?_
        rw [Measure.dirac_apply' _ (Measure.measurableSet_positiveSingletons _).compl]
        change (Aᶜ).indicator 1 x.1 = 0
        rw [indicator_of_notMem (not_not.mpr x.2)]
      have hint_u₀ : Integrable (logIntegrand u₀) (μ : Measure PosENNReal) := by
        let C_u := u₀ / (1 - u₀ * M)
        refine Integrable.mono' (hμ_small.const_mul C_u)
          (measurable_logIntegrand_uncurried.comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
        filter_upwards [hae_atoms] with z hzA
        rw [Real.norm_eq_abs, abs_of_nonneg (logIntegrand_nonneg u₀ z)]
        have hlt1_z : z.1 < ENNReal.ofReal 1 := by
          rw [← ENNReal.ofReal_toReal (hatoms z hzA).2]
          exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (hall_lt1 ⟨z, hzA⟩)
        have hsm : smallSum z = z.1.toReal := by dsimp [smallSum]; rw [ite_eq_left hlt1_z]
        have hzu_le : z.1.toReal * u₀ ≤ u₀ * M := by
          linarith [mul_le_mul_of_nonneg_left (hall_le_M ⟨z, hzA⟩) hu₀_pos.le]
        have hzu_lt1 : z.1.toReal * u₀ < 1 := hzu_le.trans_lt hwM
        have hmemU : z ∈ Set.Iio (posENNRealOfReal u₀⁻¹ (inv_pos.mpr hu₀_pos)) := by
          change z.1 < ENNReal.ofReal u₀⁻¹
          rw [← ENNReal.ofReal_toReal (hatoms z hzA).2]
          refine (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hu₀_pos)).mpr ?_
          have := mul_lt_mul_of_pos_right hzu_lt1 (inv_pos.mpr hu₀_pos)
          rwa [mul_inv_cancel_right₀ hu₀_pos.ne', one_mul] at this
        rw [logIntegrand_of_pos hu₀_pos, indicator_of_mem hmemU, hsm]
        have hpos_den : 0 < 1 - z.1.toReal * u₀ := by linarith
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos_den)
        rw [Real.log_inv] at hinv
        have h1 : (1 - z.1.toReal * u₀)⁻¹ - 1 = (z.1.toReal * u₀) / (1 - z.1.toReal * u₀) := by
          field_simp [hpos_den.ne']; ring
        have h2 : (z.1.toReal * u₀) / (1 - z.1.toReal * u₀) ≤ C_u * z.1.toReal := by
          rw [div_le_iff₀ hpos_den]
          dsimp [C_u]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
          have hz_nn : 0 ≤ z.1.toReal := ENNReal.toReal_nonneg
          have hsub_le : 1 - u₀ * M ≤ 1 - z.1.toReal * u₀ := by linarith
          calc z.1.toReal * u₀ * (1 - u₀ * M)
              = u₀ * z.1.toReal * (1 - u₀ * M) := by ring
            _ ≤ u₀ * z.1.toReal * (1 - z.1.toReal * u₀) :=
                mul_le_mul_of_nonneg_left hsub_le (mul_nonneg hu₀_pos.le hz_nn)
        linarith
      have hu₀_pos_psi : 0 < psiFunctional u₀ μ := by
        rw [psiFunctional_of_pos_of_integrable hu₀_pos hint_u₀, ite_eq_left htail_u₀]
        exact Real.exp_pos _
      exact fun w hw ↦ hu₀_pos_psi.trans_le (hpsi_mono w hw)
    have hQ_pos : 0 < Q.real (Set.Icc 1 u₀) := by
      have h1 : Q.real (Set.Iic u₀) = cdf Q u₀ := (cdf_eq_real Q u₀).symm
      have hsub : Q.real (Set.Iio 1) = 0 := by
        rw [measureReal_eq_zero_iff]
        exact measure_mono_null (fun _ hw ↦ not_le.mpr hw)
          (ae_iff.mp (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α))
      have hunion : Set.Iic u₀ = Set.Iio 1 ∪ Set.Icc 1 u₀ := by
        ext w; simp only [mem_Iic, mem_union, mem_Iio, mem_Icc]
        refine ⟨fun hw ↦ ?_, fun h ↦ ?_⟩
        · rcases lt_or_ge w 1 with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, hw⟩
        · rcases h with h | ⟨_, hw⟩
          · linarith
          · exact hw
      have hdisj : Disjoint (Set.Iio (1 : ℝ)) (Set.Icc 1 u₀) :=
        disjoint_left.mpr fun _ hlt hge ↦ not_lt.mpr hge.1 hlt
      rw [hunion, measureReal_union hdisj measurableSet_Icc, hsub, zero_add] at h1
      rw [h1, TauCeti.Probability.cdf_paretoMeasure_eq one_pos hα0 u₀,
        ite_eq_right (not_lt.mpr hu₀_gt1.le), one_div, inv_rpow hu₀_pos.le,
        ← rpow_neg hu₀_pos.le]
      have : u₀ ^ (-α) < 1 := rpow_lt_one_of_one_lt_of_neg hu₀_gt1 (by linarith)
      linarith
    have hint_F : Integrable (fun w ↦ psiFunctional w μ) Q :=
      Integrable.of_bound (measurable_psiFunctional_uncurried.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
        (ae_of_all _ fun w ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (psiFunctional_bounds w μ).1]
          exact (psiFunctional_bounds w μ).2)
    have hpos_F : 0 < giantCompFunctional α μ := by
      rw [giantCompFunctional_of_pos hα0]
      calc 0 < Q.real (Set.Icc 1 u₀) * psiFunctional u₀ μ :=
            mul_pos hQ_pos (hpsi_pos u₀ ⟨hu₀_gt1.le, le_rfl⟩)
        _ = ∫ w, (Set.Icc 1 u₀).indicator (fun _ ↦ psiFunctional u₀ μ) w ∂Q := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
        _ ≤ ∫ w, psiFunctional w μ ∂Q := integral_mono
            ((integrable_const _).indicator measurableSet_Icc) hint_F fun w ↦ by
              by_cases hw : w ∈ Set.Icc 1 u₀
              · simp [hw, hpsi_mono w hw]
              · simp [hw, (psiFunctional_bounds w μ).1]
    exact hpos_F.ne' hF0
  · intro hne0
    rw [giantCompFunctional_of_pos hα0]
    refine integral_eq_zero_of_ae ((TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α).mono
      fun w (hw1 : 1 ≤ w) ↦ ?_)
    have hw0 : 0 < w := one_pos.trans_le hw1
    have hsub : Set.Ici (posENNRealOfReal 1 one_pos) ⊆
        Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw0)) :=
      Ici_subset_Ici.mpr ((posENNRealOfReal_le_iff (inv_pos.mpr hw0) one_pos).mpr
        (inv_le_one_of_one_le₀ hw1))
    have hne_w : (μ : Measure PosENNReal)
        (Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw0))) ≠ 0 :=
      fun h0 ↦ hne0 (measure_mono_null hsub h0)
    change psiFunctional w μ = 0
    rw [psiFunctional_of_pos hw0, ite_eq_right hne_w]

/-- Zero probability formula for `Ξ = F(Π)`: for `0 < α < 1` and `0 < lam`,
`P(Ξ = 0) = 1 - exp (-lam)`. -/
theorem measureReal_giantCompFunctional_eq_zero {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) :
    (pppLaw α lam : Measure PPPSpace).real {μ : PPPSpace | giantCompFunctional α μ = 0} =
      1 - Real.exp (-lam) := by
  let P : Measure PPPSpace := (pppLaw α lam : Measure PPPSpace)
  let S := Set.Ici (posENNRealOfReal 1 one_pos)
  have hcongr : P.real {μ : PPPSpace | giantCompFunctional α μ = 0} =
      P.real {μ : PPPSpace | (μ : Measure PosENNReal) S ≠ 0} := by
    rw [Measure.real, Measure.real]
    exact congrArg ENNReal.toReal
      (measure_congr (ae_giantCompFunctional_eq_zero_iff hα0 hα1 hlam))
  rw [hcongr]
  have hS_meas : MeasurableSet {μ : PPPSpace | (μ : Measure PosENNReal) S = 0} :=
    measurableSet_eq_fun ((Measure.measurable_coe measurableSet_Ici).comp
      LocallyFiniteMeasure.measurable_toMeasure) measurable_const
  have hcompl : {μ : PPPSpace | (μ : Measure PosENNReal) S ≠ 0} =
      {μ : PPPSpace | (μ : Measure PosENNReal) S = 0}ᶜ := by ext μ; simp
  rw [hcompl, measureReal_compl hS_meas, probReal_univ]
  congr 1
  have hfin : pppIntensity α lam S < ∞ := by
    rw [pppIntensity_Ici hα0 hlam one_pos]; exact ENNReal.ofReal_lt_top
  have hmS : Measurable (fun μ : PPPSpace ↦ (μ : Measure PosENNReal) S) :=
    (Measure.measurable_coe measurableSet_Ici).comp LocallyFiniteMeasure.measurable_toMeasure
  have hlaw := (isPoissonRandomMeasure_pppLaw α lam).hasLaw measurableSet_Ici hfin
  have h0_eq : {μ : PPPSpace | (μ : Measure PosENNReal) S = 0} =
      (fun μ : PPPSpace ↦ (μ : Measure PosENNReal) S) ⁻¹' {(0 : ℝ≥0∞)} := rfl
  rw [Measure.real, h0_eq, ← Measure.map_apply hmS (measurableSet_singleton _), hlaw.map_eq,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have hpre0 : ((Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(0 : ℝ≥0∞)}) = {0} := by ext k; simp
  rw [hpre0, pppIntensity_Ici hα0 hlam one_pos, one_rpow, mul_one]
  have hnn : (ENNReal.ofReal lam).toNNReal = Real.toNNReal lam := rfl
  rw [hnn, poissonMeasure_singleton, Real.coe_toNNReal lam hlam.le, pow_zero, Nat.factorial_zero,
    Nat.cast_one, mul_one, div_one, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Almost surely under `pppLaw α lam` (`0 < α < 1`, `0 < lam`), `F(Π) < 1`. -/
theorem ae_giantCompFunctional_lt_one {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    ∀ᵐ μ : PPPSpace ∂(pppLaw α lam : Measure PPPSpace), giantCompFunctional α μ < 1 := by
  let Q := ProbabilityTheory.paretoMeasure 1 α
  have : IsProbabilityMeasure Q := ProbabilityTheory.isProbabilityMeasure_paretoMeasure one_pos hα0
  filter_upwards [ae_isIntegerValued_pppLaw α lam, ae_univ_eq_top_pppLaw hα0 hlam,
    ae_psiFunctional_eq_tprod_pppLaw hα0 hα1 hlam] with μ hμ_int hμ_univ ⟨hatoms, _⟩
  have : SigmaFinite (μ : Measure PosENNReal) := inferInstance
  have hne : (μ : Measure PosENNReal).positiveSingletons.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hμ0 : (μ : Measure PosENNReal) Set.univ = 0 := by
      rw [hμ_int.eq_sum_smul_dirac, Measure.sum_apply _ MeasurableSet.univ]
      refine tsum_eq_zero_iff.mpr fun x ↦ ?_
      have hx : x.1 ∈ (∅ : Set PosENNReal) := hemp ▸ x.2
      exact hx.elim
    exact ENNReal.top_ne_zero (hμ_univ.symm.trans hμ0)
  obtain ⟨z₀, hz₀⟩ := hne
  have hz₀_pos : 0 < z₀.1.toReal := ENNReal.toReal_pos z₀.2.ne' (hatoms z₀ hz₀).2
  let w₀ : ℝ := max 2 z₀.1.toReal⁻¹
  have hw₀_pos : 0 < w₀ := by positivity
  have hw₀_ge1 : 1 < w₀ := by dsimp [w₀]; linarith [le_max_left 2 z₀.1.toReal⁻¹]
  have hpsi_zero : ∀ w ≥ w₀, psiFunctional w μ = 0 := by
    intro w hw
    have hw0 : 0 < w := hw₀_pos.trans_le hw
    have hw_inv_le : w⁻¹ ≤ z₀.1.toReal := by
      have h1 : z₀.1.toReal⁻¹ ≤ w := (le_max_right 2 z₀.1.toReal⁻¹).trans hw
      have := inv_anti₀ (inv_pos.mpr hz₀_pos) h1
      rwa [inv_inv] at this
    have hmem : z₀ ∈ Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw0)) := by
      change ENNReal.ofReal w⁻¹ ≤ z₀.1
      rw [← ENNReal.ofReal_toReal (hatoms z₀ hz₀).2]
      exact ENNReal.ofReal_le_ofReal hw_inv_le
    have hne0 : (μ : Measure PosENNReal)
        (Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw0))) ≠ 0 := by
      intro h0
      have hle := measure_mono (μ := (μ : Measure PosENNReal)) (singleton_subset_iff.mpr hmem)
      rw [(hatoms z₀ hz₀).1, h0] at hle
      exact not_le_of_gt zero_lt_one hle
    rw [psiFunctional_of_pos hw0, ite_eq_right hne0]
  have hQ_tail : 0 < Q.real (Set.Ioi w₀) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real Q w₀,
      TauCeti.Probability.cdf_paretoMeasure_eq one_pos hα0 w₀,
      ite_eq_right (not_lt.mpr hw₀_ge1.le), one_div, inv_rpow hw₀_pos.le,
      ← rpow_neg hw₀_pos.le]
    have hlt1 : w₀ ^ (-α) < 1 := rpow_lt_one_of_one_lt_of_neg hw₀_ge1 (by linarith)
    have hpos : 0 < w₀ ^ (-α) := rpow_pos_of_pos hw₀_pos (-α)
    linarith
  have hint_F : Integrable (fun w ↦ psiFunctional w μ) Q :=
    Integrable.of_bound (measurable_psiFunctional_uncurried.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (psiFunctional_bounds w μ).1]
        exact (psiFunctional_bounds w μ).2)
  rw [giantCompFunctional_of_pos hα0]
  calc ∫ w, psiFunctional w μ ∂Q
      ≤ ∫ w, (Set.Iic w₀).indicator (fun _ ↦ (1 : ℝ)) w ∂Q :=
        integral_mono hint_F ((integrable_const 1).indicator measurableSet_Iic) fun w ↦ by
          by_cases hw : w ≤ w₀
          · simp [hw, (psiFunctional_bounds w μ).2]
          · simp [hw, hpsi_zero w (not_le.mp hw).le]
    _ = Q.real (Set.Iic w₀) := by
        rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
    _ = 1 - Q.real (Set.Ioi w₀) := by
        rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]; ring
    _ < 1 := by linarith

/-- Non-degeneracy of the random giant-component limit `Ξ = F(Π)`: for `0 < α < 1` and `0 < lam`,
`Var(F(Π)) > 0`. -/
theorem variance_giantCompFunctional_pos {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) :
    0 < ProbabilityTheory.variance (giantCompFunctional α)
      (pppLaw α lam : Measure PPPSpace) := by
  let P : Measure PPPSpace := (pppLaw α lam : Measure PPPSpace)
  have hmem2 : MemLp (giantCompFunctional α) 2 P :=
    MemLp.of_bound (measurable_giantCompFunctional α).aestronglyMeasurable 1
      (ae_of_all _ fun μ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (giantCompFunctional_bounds α μ).1]
        exact (giantCompFunctional_bounds α μ).2)
  have hvar_nn : 0 ≤ ProbabilityTheory.variance (giantCompFunctional α) P :=
    variance_nonneg _ _
  refine lt_of_le_of_ne hvar_nn fun hvar0 ↦ ?_
  set c := ∫ μ : PPPSpace, giantCompFunctional α μ ∂P
  have hsq_int : Integrable (fun μ : PPPSpace ↦ (giantCompFunctional α μ - c) ^ 2) P :=
    (hmem2.sub (memLp_const c)).integrable_sq
  have hvar_eq : ProbabilityTheory.variance (giantCompFunctional α) P =
      ∫ μ : PPPSpace, (giantCompFunctional α μ - c) ^ 2 ∂P :=
    variance_eq_integral (measurable_giantCompFunctional α).aemeasurable
  have hae_const : ∀ᵐ μ : PPPSpace ∂P, giantCompFunctional α μ = c := by
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      hsq_int).mp (hvar_eq ▸ hvar0.symm)
    exact hae0.mono fun μ hμ ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hμ)
  have hc_pos : 0 < c := by
    rw [show c = ∫ w, Real.exp (-(lam / (1 - α)) * w ^ α) ∂ProbabilityTheory.paretoMeasure 1 α from
      integral_giantCompFunctional_pppLaw hα0 hα1 hlam]
    let Q := ProbabilityTheory.paretoMeasure 1 α
    have : IsProbabilityMeasure Q :=
      ProbabilityTheory.isProbabilityMeasure_paretoMeasure one_pos hα0
    have hint : Integrable (fun w ↦ Real.exp (-(lam / (1 - α)) * w ^ α)) Q :=
      Integrable.of_bound (by fun_prop) 1
        ((TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α).mono fun w hw ↦ by
          have : 0 ≤ (lam / (1 - α)) * w ^ α :=
            mul_nonneg (div_nonneg hlam.le (sub_pos.mpr hα1).le)
              (rpow_nonneg (zero_le_one.trans hw) α)
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (by linarith))
    have hQ2 : 0 < Q.real (Set.Iic 2) := by
      rw [← cdf_eq_real Q 2, TauCeti.Probability.cdf_paretoMeasure_eq one_pos hα0 2,
        ite_eq_right (by norm_num), one_div, inv_rpow (by norm_num),
        ← rpow_neg (by norm_num)]
      have hlt1 : (2 : ℝ) ^ (-α) < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      linarith
    calc 0 < Q.real (Set.Iic 2) * Real.exp (-(lam / (1 - α)) * (2 : ℝ) ^ α) :=
          mul_pos hQ2 (Real.exp_pos _)
      _ = ∫ w, (Set.Iic 2).indicator
            (fun _ ↦ Real.exp (-(lam / (1 - α)) * (2 : ℝ) ^ α)) w ∂Q := by
          rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul]
      _ ≤ ∫ w, Real.exp (-(lam / (1 - α)) * w ^ α) ∂Q :=
          integral_mono_ae ((integrable_const _).indicator measurableSet_Iic) hint
            ((TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α).mono fun w hw1 ↦ by
              by_cases hw2 : w ≤ 2
              · rw [indicator_of_mem hw2]
                have hpow : w ^ α ≤ (2 : ℝ) ^ α := rpow_le_rpow (zero_le_one.trans hw1) hw2 hα0.le
                have hc0 : 0 ≤ lam / (1 - α) := div_nonneg hlam.le (sub_pos.mpr hα1).le
                exact Real.exp_le_exp.mpr (by nlinarith)
              · rw [indicator_of_notMem hw2]; exact (Real.exp_pos _).le)
  have hprob0 : P.real {μ : PPPSpace | giantCompFunctional α μ = 0} = 0 := by
    rw [measureReal_eq_zero_iff]
    exact measure_mono_null (fun μ (h0 : giantCompFunctional α μ = 0) ↦
      show μ ∉ {μ : PPPSpace | giantCompFunctional α μ = c} from fun hc ↦ hc_pos.ne' (hc ▸ h0))
      (ae_iff.mp hae_const)
  rw [measureReal_giantCompFunctional_eq_zero hα0 hα1 hlam] at hprob0
  have hexp_lt : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith


end Papers.arxiv_2610_29564
