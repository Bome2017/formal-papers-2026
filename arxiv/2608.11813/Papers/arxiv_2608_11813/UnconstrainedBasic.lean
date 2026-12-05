module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung-Soo Byun, Yong-Woo Lee, Eui Yoo,
   "Confinement transitions in half-space constrained Riesz gases", arXiv:2608.11813 (v1),
   https://arxiv.org/abs/2608.11813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2608_11813.RieszEnergy

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Foundations for the Unconstrained Equilibrium Measure (Proposition 2.1)

Develops the measure-theoretic, scaling, spherical-moment, and hypergeometric foundations
for Proposition 2.1 (`Prop_eq msr unconstrained`) of *Confinement transitions in half-space
constrained Riesz gases* (`arXiv:2608.11813v1`):

1. Measurability, support, integrability, probability mass, second moment, and dilation scaling
   of `unconstrainedMeasure`, `rieszPotential`, and `rieszEnergy`.
2. Uniform spherical quadratic moment identity `integral_toSphere_inner_sq` on unit spheres in
   all dimensions `d ≥ 1`.
3. Quadratic transformation `ordinaryHypergeometric_quad_transform` (DLMF 15.8.21), Euler–Beta
   hypergeometric integration `integral_beta_ordinaryHypergeometric_mul_unit`, symmetric binomial
   identity `even_one_sub_rpow_add_one_add_rpow`, and the chord Möbius Beta integral
   `chord_mobius_beta_integral`.

## Main declarations

- `Papers.«arxiv-2608.11813».measurable_unconstrainedDensity`
- `Papers.«arxiv-2608.11813».unconstrainedMeasure_support_subset`
- `Papers.«arxiv-2608.11813».unconstrainedMeasure_ball_compl_eq_zero`
- `Papers.«arxiv-2608.11813».integrable_unconstrainedDensity`
- `Papers.«arxiv-2608.11813».integral_unconstrainedDensity`
- `Papers.«arxiv-2608.11813».isProbabilityMeasure_unconstrainedMeasure`
- `Papers.«arxiv-2608.11813».isProbabilityMeasure_unconstrainedMeasure_zero_dim`
- `Papers.«arxiv-2608.11813».integrable_norm_sq_unconstrainedMeasure`
- `Papers.«arxiv-2608.11813».unconstrainedMeasure_eq_map_smul`
- `Papers.«arxiv-2608.11813».rieszPotential_unconstrainedMeasure_scaling_ne_zero`
- `Papers.«arxiv-2608.11813».rieszPotential_unconstrainedMeasure_scaling_zero`
- `Papers.«arxiv-2608.11813».rieszPotential_unconstrainedMeasure_ne_top_of_scaling`
- `Papers.«arxiv-2608.11813».rieszEnergy_unconstrainedMeasure_scaling_ne_top`
- `Papers.«arxiv-2608.11813».integral_toSphere_inner_sq`
- `Papers.«arxiv-2608.11813».ordinaryHypergeometric_quad_transform`
- `Papers.«arxiv-2608.11813».integral_beta_ordinaryHypergeometric_mul_unit`
- `Papers.«arxiv-2608.11813».even_one_sub_rpow_add_one_add_rpow`
- `Papers.«arxiv-2608.11813».chord_mobius_beta_integral`

## Source correspondence

- `main.tex` (`arXiv:2608.11813v1`):
  Proposition 2.1 (`Prop_eq msr unconstrained`, lines 712–723 and 1050–1148), Eq.
  `eq:surface area`, and Eq. `def of quad transform 2F1` (DLMF 15.8.21).
-/

public section

namespace Papers.arxiv_2608_11813

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace Nat

/-! ### Section 1: Measurability, Support, Probability Mass, and Scaling -/

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Measurability of `unconstrainedDensity d s C`. -/
theorem measurable_unconstrainedDensity (d : ℕ) (s C : ℝ) :
    Measurable (unconstrainedDensity d s C) := by
  have heq : unconstrainedDensity d s C = fun x : Euc d ↦
      if ‖x‖ ≤ unconstrainedRadius d s C then
        (Real.Gamma (s / 2 + 2) /
          (Real.Gamma (2 - ((d : ℝ) - s) / 2) *
            (Real.sqrt Real.pi * unconstrainedRadius d s C) ^ d)) *
          (1 - ‖x‖ ^ 2 / unconstrainedRadius d s C ^ 2) ^ (1 - ((d : ℝ) - s) / 2)
      else 0 := funext (unconstrainedDensity_def d s C)
  rw [heq]
  exact Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
    (by fun_prop) measurable_const

/-- `unconstrainedMeasure d s C` puts zero mass outside
`Metric.closedBall 0 (unconstrainedRadius d s C)`. -/
theorem unconstrainedMeasure_support_subset (d : ℕ) (s C : ℝ) :
    unconstrainedMeasure d s C (Metric.closedBall 0 (unconstrainedRadius d s C))ᶜ = 0 := by
  rw [unconstrainedMeasure_def, withDensity_apply _ measurableSet_closedBall.compl]
  refine setLIntegral_eq_zero measurableSet_closedBall.compl fun x hx ↦ ?_
  have hnot : ¬ ‖x‖ ≤ unconstrainedRadius d s C := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  simp [unconstrainedDensity_def, hnot]

/-- For `d ≥ 1`, `unconstrainedMeasure d s C` puts zero mass outside the open ball
`Metric.ball 0 (unconstrainedRadius d s C)`. -/
theorem unconstrainedMeasure_ball_compl_eq_zero {d : ℕ} (hd : 1 ≤ d) (s C : ℝ) :
    unconstrainedMeasure d s C (Metric.ball 0 (unconstrainedRadius d s C))ᶜ = 0 := by
  have : Nontrivial (Euc d) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hsub : (Metric.ball (0 : Euc d) (unconstrainedRadius d s C))ᶜ ⊆
      (Metric.closedBall (0 : Euc d) (unconstrainedRadius d s C))ᶜ ∪
        Metric.sphere (0 : Euc d) (unconstrainedRadius d s C) := by
    intro x hx
    simp only [mem_compl_iff, mem_ball, dist_zero_right, not_lt, mem_union, mem_closedBall,
      mem_sphere] at hx ⊢
    rcases eq_or_lt_of_le hx with heq | hgt
    · exact Or.inr heq.symm
    · exact Or.inl (not_le.mpr hgt)
  have hsphere : unconstrainedMeasure d s C
      (Metric.sphere (0 : Euc d) (unconstrainedRadius d s C)) = 0 := by
    rw [unconstrainedMeasure_def, withDensity_apply _ Metric.isClosed_sphere.measurableSet]
    exact setLIntegral_measure_zero _ _ (Measure.addHaar_sphere _ _ _)
  exact measure_mono_null hsub
    (measure_union_null (unconstrainedMeasure_support_subset d s C) hsphere)

private lemma unconstrained_radial_lintegral {d : ℕ} (hd : 1 ≤ d) {s C : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d) (hC : 0 < C) :
    ∫⁻ x : Euc d, ENNReal.ofReal (unconstrainedDensity d s C x) = 1 := by
  have : Nontrivial (Euc d) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  set R := unconstrainedRadius d s C
  have hR : 0 < R := unconstrainedRadius_pos (by linarith) hs_high hC
  set p : ℝ := 1 - ((d : ℝ) - s) / 2
  have hp1 : 0 < p + 1 := by dsimp only [p]; linarith
  set c : ℝ := Real.Gamma (s / 2 + 2) / (Real.Gamma (2 - ((d : ℝ) - s) / 2) *
      (Real.sqrt Real.pi * R) ^ d)
  have hc_pos : 0 < c := by
    have hg1 : 0 < Real.Gamma (s / 2 + 2) := Real.Gamma_pos_of_pos (by linarith)
    have hg2 : 0 < Real.Gamma (2 - ((d : ℝ) - s) / 2) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hmeas : Measurable (fun x : Euc d ↦ ENNReal.ofReal (unconstrainedDensity d s C x)) :=
    (measurable_unconstrainedDensity d s C).ennreal_ofReal
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas, finrank_euclideanSpace_fin]
  let ψ : ℝ → ℝ := fun r ↦ (r / R) ^ 2
  have hψ_deriv : ∀ r ∈ Ioo (0 : ℝ) R, HasDerivWithinAt ψ (2 * r / R ^ 2) (Ioo 0 R) r :=
    fun r _ ↦ (((hasDerivAt_id' r).div_const R).pow 2).congr_deriv (by ring) |>.hasDerivWithinAt
  have hψ_inj : InjOn ψ (Ioo 0 R) := fun r₁ hr₁ r₂ hr₂ h ↦ mul_right_cancel₀ (inv_ne_zero hR.ne')
    ((sq_eq_sq₀ (div_nonneg hr₁.1.le hR.le) (div_nonneg hr₂.1.le hR.le)).mp h)
  have hψ_img : ψ '' Ioo (0 : ℝ) R = Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_image, mem_Ioo, ψ]; constructor
    · rintro ⟨r, ⟨hr0, hrR⟩, rfl⟩
      exact ⟨sq_pos_of_pos (div_pos hr0 hR),
        (sq_lt_one_iff₀ (div_nonneg hr0.le hR.le)).mpr ((div_lt_one hR).mpr hrR)⟩
    · rintro ⟨hu0, hu1⟩
      refine ⟨R * Real.sqrt u, ⟨mul_pos hR (Real.sqrt_pos.mpr hu0), ?_⟩, ?_⟩
      · nlinarith [show Real.sqrt u < 1 by simpa using Real.sqrt_lt_sqrt hu0.le hu1]
      · rw [mul_div_cancel_left₀ _ hR.ne', Real.sq_sqrt hu0.le]
  have hbeta_int : IntegrableOn (fun u : ℝ ↦ u ^ ((d : ℝ) / 2 - 1) * (1 - u) ^ p) (Ioo 0 1) := by
    simpa only [add_sub_cancel_right] using
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨(by positivity : 0 < (d : ℝ) / 2), hp1⟩
  have hjac : ∀ r ∈ Ioo (0 : ℝ) R, |2 * r / R ^ 2| • ((ψ r) ^ ((d : ℝ) / 2 - 1) * (1 - ψ r) ^ p) =
      (2 / R ^ d) * (r ^ (d - 1) * (1 - r ^ 2 / R ^ 2) ^ p) := fun r hr ↦ by
    have hr0 : 0 < r := hr.1
    rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * r / R ^ 2)]
    have hpow : (ψ r) ^ ((d : ℝ) / 2 - 1) = r ^ ((d : ℝ) - 2) / R ^ ((d : ℝ) - 2) := by
      rw [show ψ r = (r / R) ^ 2 from rfl, ← Real.rpow_natCast (r / R) 2,
        ← Real.rpow_mul (div_nonneg hr0.le hR.le),
        show (2 : ℕ) * ((d : ℝ) / 2 - 1) = (d : ℝ) - 2 by push_cast; ring,
        Real.div_rpow hr0.le hR.le]
    have hr_pow : r * r ^ ((d : ℝ) - 2) = r ^ (d - 1) := by
      rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub hd, Nat.cast_one]
      nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add hr0]; congr 1; ring
    have hR_pow : R ^ 2 * R ^ ((d : ℝ) - 2) = R ^ d := by
      rw [← Real.rpow_natCast R d, ← Real.rpow_natCast R 2, ← Real.rpow_add hR]
      congr 1; push_cast; ring
    have hψ1 : 1 - ψ r = 1 - r ^ 2 / R ^ 2 := by dsimp only [ψ]; ring
    rw [hpow, hψ1, ← hr_pow, ← hR_pow]
    field_simp [hR.ne', (Real.rpow_pos_of_pos hR ((d : ℝ) - 2)).ne']
  have hrad_int : IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) * (1 - r ^ 2 / R ^ 2) ^ p) (Ioo 0 R) := by
    have hback := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hψ_deriv hψ_inj (fun u : ℝ ↦ u ^ ((d : ℝ) / 2 - 1) * (1 - u) ^ p)).mp (hψ_img ▸ hbeta_int)
    refine IntegrableOn.congr_fun (hback.const_mul (R ^ d / 2)) (fun r hr ↦ ?_) measurableSet_Ioo
    rw [hjac r hr]; field_simp [pow_ne_zero d hR.ne']
  have hrad_val : ∫ r in Ioo (0 : ℝ) R, r ^ (d - 1) * (1 - r ^ 2 / R ^ 2) ^ p =
      (R ^ d / 2) * ProbabilityTheory.beta ((d : ℝ) / 2) (p + 1) := by
    have himg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hψ_deriv hψ_inj
      (fun u : ℝ ↦ u ^ ((d : ℝ) / 2 - 1) * (1 - u) ^ p)
    rw [hψ_img, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      show (fun u : ℝ ↦ u ^ ((d : ℝ) / 2 - 1) * (1 - u) ^ p) =
        fun u ↦ u ^ ((d : ℝ) / 2 - 1) * (1 - u) ^ ((p + 1) - 1) by simp [add_sub_cancel_right],
      TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) hp1,
      setIntegral_congr_fun measurableSet_Ioo hjac, integral_const_mul] at himg
    calc ∫ r in Ioo (0 : ℝ) R, r ^ (d - 1) * (1 - r ^ 2 / R ^ 2) ^ p
        = (R ^ d / 2) * ((2 / R ^ d) *
            ∫ r in Ioo (0 : ℝ) R, r ^ (d - 1) * (1 - r ^ 2 / R ^ 2) ^ p) := by
          field_simp [pow_ne_zero d hR.ne']
      _ = (R ^ d / 2) * ProbabilityTheory.beta ((d : ℝ) / 2) (p + 1) := by rw [← himg]
  have hinner (u : Metric.sphere (0 : Euc d) 1) :
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
          ENNReal.ofReal (unconstrainedDensity d s C (r • (u : Euc d))) =
        ENNReal.ofReal (c * ((R ^ d / 2) * ProbabilityTheory.beta ((d : ℝ) / 2) (p + 1))) := by
    have hcongr : EqOn (fun r : ℝ ↦ ENNReal.ofReal (r ^ (d - 1)) *
          ENNReal.ofReal (unconstrainedDensity d s C (r • (u : Euc d))))
        (fun r : ℝ ↦ (Iic R).indicator
          (fun r ↦ ENNReal.ofReal (c * (r ^ (d - 1) * (1 - r ^ 2 / R ^ 2) ^ p))) r)
        (Ioi 0) := fun r (hr0 : 0 < r) ↦ by
      have hnorm : ‖r • (u : Euc d)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0.le]
      dsimp only; rw [unconstrainedDensity_def, hnorm]
      by_cases hrR : r ≤ unconstrainedRadius d s C
      · have hrR' : r ≤ R := hrR
        simp only [hrR, ↓reduceIte, indicator_of_mem (show r ∈ Iic R from hrR'),
          ← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
        congr 1; dsimp only [c, p, R]; ring
      · have hrR' : ¬ r ≤ R := hrR
        simp only [hrR, ↓reduceIte, indicator_of_notMem (show r ∉ Iic R from hrR'),
          ENNReal.ofReal_zero, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      setLIntegral_indicator measurableSet_Iic, inter_comm, Ioi_inter_Iic,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) R)]
        fun r ↦ c * (r ^ (d - 1) * (1 - r ^ 2 / R ^ 2) ^ p) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hbase : 0 ≤ 1 - r ^ 2 / R ^ 2 := by
        linarith [(div_le_one (sq_pos_of_pos hR)).mpr (sq_le_sq' (by linarith [hr.1]) hr.2.le)]
      exact mul_nonneg hc_pos.le (mul_nonneg (pow_nonneg hr.1.le _) (Real.rpow_nonneg hbase _))
    rw [← ofReal_integral_eq_lintegral_ofReal (hrad_int.const_mul c) hnn,
      integral_const_mul, hrad_val]
  simp_rw [hinner]
  rw [lintegral_const, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    ← ENNReal.ofReal_mul (mul_nonneg hc_pos.le (mul_nonneg (by positivity)
      (ProbabilityTheory.beta_pos (by positivity) hp1).le))]
  have hg_d : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg_s : Real.Gamma (s / 2 + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg_p : Real.Gamma (2 - ((d : ℝ) - s) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsqrt_pow : (Real.sqrt Real.pi) ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; congr 1; ring
  have hpi_ne : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hR_ne : R ^ d ≠ 0 := pow_ne_zero d hR.ne'
  have hcancel : c * (R ^ d / 2 * ProbabilityTheory.beta ((d : ℝ) / 2) (p + 1)) *
      (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) = 1 := by
    rw [ProbabilityTheory.beta, show (d : ℝ) / 2 + (p + 1) = s / 2 + 2 by dsimp only [p]; ring,
      show p + 1 = 2 - ((d : ℝ) - s) / 2 by dsimp only [p]; ring]
    dsimp only [c]; rw [mul_pow, hsqrt_pow]; simp only [div_eq_mul_inv, mul_inv]
    calc Real.Gamma (s / 2 + 2) * ((Real.Gamma (2 - ((d : ℝ) - s) / 2))⁻¹ *
          ((Real.pi ^ ((d : ℝ) / 2))⁻¹ * (R ^ d)⁻¹)) * (R ^ d * 2⁻¹ *
          (Real.Gamma ((d : ℝ) / 2) * Real.Gamma (2 - ((d : ℝ) - s) / 2) *
            (Real.Gamma (s / 2 + 2))⁻¹)) *
          (2 * Real.pi ^ ((d : ℝ) / 2) * (Real.Gamma ((d : ℝ) / 2))⁻¹)
        = (Real.Gamma (s / 2 + 2) * (Real.Gamma (s / 2 + 2))⁻¹) *
            (Real.Gamma (2 - ((d : ℝ) - s) / 2) * (Real.Gamma (2 - ((d : ℝ) - s) / 2))⁻¹) *
            (Real.Gamma ((d : ℝ) / 2) * (Real.Gamma ((d : ℝ) / 2))⁻¹) *
            (Real.pi ^ ((d : ℝ) / 2) * (Real.pi ^ ((d : ℝ) / 2))⁻¹) *
            (R ^ d * (R ^ d)⁻¹) * (2 * 2⁻¹) := by ring
      _ = 1 := by simp [hg_s, hg_p, hg_d, hpi_ne, hR_ne]
  rw [hcancel, ENNReal.ofReal_one]

/-- `unconstrainedDensity d s C` is Lebesgue integrable on `ℝ^d` for `1 ≤ d`, `s ∈ (d - 3, d)`,
and `C > 0`. -/
theorem integrable_unconstrainedDensity {d : ℕ} (hd : 1 ≤ d) {s C : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d) (hC : 0 < C) :
    Integrable (unconstrainedDensity d s C) := by
  refine ⟨(measurable_unconstrainedDensity d s C).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : (fun x : Euc d ↦ ‖unconstrainedDensity d s C x‖ₑ) =
      fun x ↦ ENNReal.ofReal (unconstrainedDensity d s C x) := funext fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (unconstrainedDensity_nonneg hd hs_low hs_high hC x)]
  rw [hcongr, unconstrained_radial_lintegral hd hs_low hs_high hC]
  exact ENNReal.one_lt_top

/-- The integral of `unconstrainedDensity d s C` over `ℝ^d` equals `1`. -/
theorem integral_unconstrainedDensity {d : ℕ} (hd : 1 ≤ d) {s C : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d) (hC : 0 < C) :
    ∫ x : EuclideanSpace ℝ (Fin d), unconstrainedDensity d s C x = 1 := by
  have h := unconstrained_radial_lintegral hd hs_low hs_high hC
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_unconstrainedDensity hd hs_low hs_high hC)
    (ae_of_all _ (unconstrainedDensity_nonneg hd hs_low hs_high hC))] at h
  have hnn : 0 ≤ ∫ x : Euc d, unconstrainedDensity d s C x :=
    integral_nonneg (unconstrainedDensity_nonneg hd hs_low hs_high hC)
  simpa [ENNReal.toReal_ofReal hnn] using congrArg ENNReal.toReal h

/-- `unconstrainedMeasure d s C` is a probability measure on `ℝ^d` for `d ≥ 1`, `s ∈ (d - 3, d)`,
and `C > 0`. -/
theorem isProbabilityMeasure_unconstrainedMeasure {d : ℕ} (hd : 1 ≤ d) {s C : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d) (hC : 0 < C) :
    IsProbabilityMeasure (unconstrainedMeasure d s C) :=
  ⟨by rw [unconstrainedMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    unconstrained_radial_lintegral hd hs_low hs_high hC]⟩

/-- In dimension `d = 0`, `unconstrainedMeasure 0 s C` is a probability measure for `s ∈ (-2, 0)`
and `C > 0`. -/
theorem isProbabilityMeasure_unconstrainedMeasure_zero_dim {s C : ℝ}
    (hs_low : -2 < s) (hs_high : s < 0) (hC : 0 < C) :
    IsProbabilityMeasure (unconstrainedMeasure 0 s C) := by
  have hR : 0 < unconstrainedRadius 0 s C :=
    unconstrainedRadius_pos hs_low (by simpa using hs_high) hC
  have hdens : (fun x : Euc 0 ↦ ENNReal.ofReal (unconstrainedDensity 0 s C x)) = 1 := by
    funext x
    have hx0 : ‖x‖ = 0 := by simp [Subsingleton.elim x 0]
    have hGamma_ne : Real.Gamma (s / 2 + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have harg : 2 - (((0 : ℕ) : ℝ) - s) / 2 = s / 2 + 2 := by simp; ring
    rw [unconstrainedDensity_def, hx0]
    simp only [hR.le, ↓reduceIte, harg]
    simp [hGamma_ne]
  refine ⟨?_⟩
  rw [unconstrainedMeasure_def, hdens, withDensity_one]
  exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (ι := Fin 0)).measure_preimage_equiv univ).trans (by
      change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) univ = 1; simp)

/-- `x ↦ ‖x‖^2` is integrable against `unconstrainedMeasure d s C` for `d ≥ 1`, `s ∈ (d - 3, d)`,
and `C > 0`. -/
theorem integrable_norm_sq_unconstrainedMeasure {d : ℕ} (hd : 1 ≤ d) {s C : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d) (hC : 0 < C) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (unconstrainedMeasure d s C) := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have : IsProbabilityMeasure (unconstrainedMeasure d s C) :=
    isProbabilityMeasure_unconstrainedMeasure hd hs_low hs_high hC
  set R := unconstrainedRadius d s C
  have hR : 0 < R := unconstrainedRadius_pos (by linarith) hs_high hC
  refine ⟨by fun_prop, HasFiniteIntegral.mono' (integrable_const (R ^ 2)).hasFiniteIntegral ?_⟩
  have hae : ∀ᵐ x ∂unconstrainedMeasure d s C, x ∈ Metric.closedBall 0 R := by
    rw [ae_iff]; exact unconstrainedMeasure_support_subset d s C
  filter_upwards [hae] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_sq' (by linarith [norm_nonneg x, hR.le])
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)

/-- Scaling pushforward relation: `unconstrainedMeasure d s C` is the image of the unit-radius
measure `unconstrainedMeasure d s (quadConst d s)` under `x ↦ unconstrainedRadius d s C • x`. -/
theorem unconstrainedMeasure_eq_map_smul {d : ℕ} {s C : ℝ}
    (hs_low : -2 < s) (hs_high : s < d) (hC : 0 < C) :
    unconstrainedMeasure d s C =
      (unconstrainedMeasure d s (quadConst d s)).map (fun x ↦ unconstrainedRadius d s C • x) := by
  set R := unconstrainedRadius d s C
  have hR : 0 < R := unconstrainedRadius_pos hs_low hs_high hC
  have hC0 : 0 < quadConst d s := quadConst_pos hs_low hs_high
  have hR1 : unconstrainedRadius d s (quadConst d s) = 1 := unconstrainedRadius_quadConst hC0
  have hdens : ∀ x : Euc d, ENNReal.ofReal (unconstrainedDensity d s C x) =
      ENNReal.ofReal (R⁻¹ ^ d) *
        ENNReal.ofReal (unconstrainedDensity d s (quadConst d s) (R⁻¹ • x)) := fun x ↦ by
    rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hR.le) d)]
    congr 1
    have hnorm : ‖R⁻¹ • x‖ = ‖x‖ / R := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div]
    rw [unconstrainedDensity_def, unconstrainedDensity_def, hR1, hnorm]
    by_cases hx : ‖x‖ ≤ R
    · have hx' : ‖x‖ / R ≤ 1 := (div_le_one hR).mpr hx
      simp only [show ‖x‖ ≤ unconstrainedRadius d s C from hx, hx', ↓reduceIte]
      have hsq : 1 - (‖x‖ / R) ^ 2 / 1 ^ 2 = 1 - ‖x‖ ^ 2 / unconstrainedRadius d s C ^ 2 := by
        dsimp only [R]; ring
      have hpow : (Real.sqrt Real.pi * unconstrainedRadius d s C) ^ d =
          R ^ d * (Real.sqrt Real.pi * 1) ^ d := by dsimp only [R]; ring
      rw [hsq, hpow, inv_pow]
      set B := (1 - ‖x‖ ^ 2 / unconstrainedRadius d s C ^ 2) ^ (1 - ((d : ℝ) - s) / 2)
      field_simp [pow_ne_zero d hR.ne']
    · have hx' : ¬ ‖x‖ / R ≤ 1 := by rwa [div_le_one hR]
      simp only [show ¬ ‖x‖ ≤ unconstrainedRadius d s C from hx, hx', ↓reduceIte, mul_zero]
  have hmap : (volume : Measure (Euc d)).map (fun x ↦ R • x) =
      ENNReal.ofReal (R⁻¹ ^ d) • (volume : Measure (Euc d)) := by
    rw [Measure.map_addHaar_smul _ hR.ne', finrank_euclideanSpace_fin, inv_pow,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hR.le d))]
  ext A hA
  have hcomp : (fun x : Euc d ↦ A.indicator (fun y : Euc d ↦
        ENNReal.ofReal (unconstrainedDensity d s (quadConst d s) (R⁻¹ • y))) (R • x)) =
      ((fun x : Euc d ↦ R • x) ⁻¹' A).indicator
        (fun x ↦ ENNReal.ofReal (unconstrainedDensity d s (quadConst d s) x)) := by
    ext x; by_cases hx : R • x ∈ A <;> simp [hx, inv_smul_smul₀ hR.ne']
  have hm_dens : Measurable (fun y : Euc d ↦
      ENNReal.ofReal (unconstrainedDensity d s (quadConst d s) (R⁻¹ • y))) :=
    ((measurable_unconstrainedDensity d s (quadConst d s)).comp
      (measurable_const_smul R⁻¹)).ennreal_ofReal
  have hlhs : ∫⁻ x in A, ENNReal.ofReal (unconstrainedDensity d s C x) =
      ENNReal.ofReal (R⁻¹ ^ d) *
        ∫⁻ x in A, ENNReal.ofReal (unconstrainedDensity d s (quadConst d s) (R⁻¹ • x)) := by
    rw [setLIntegral_congr_fun hA fun x _ ↦ hdens x, lintegral_const_mul _ hm_dens]
  rw [unconstrainedMeasure_def, unconstrainedMeasure_def,
    Measure.map_apply (measurable_const_smul R) hA, withDensity_apply _ hA, hlhs,
    withDensity_apply _ ((measurable_const_smul R) hA),
    ← lintegral_indicator ((measurable_const_smul R) hA), ← hcomp,
    ← lintegral_map (hm_dens.indicator hA) (measurable_const_smul R), hmap,
    lintegral_smul_measure, smul_eq_mul, lintegral_indicator hA]

private lemma rieszKernel_smul_ne_zero {d : ℕ} {s R : ℝ} (hs : s ≠ 0) (hR : 0 < R)
    (x y : Euc d) :
    rieszKernel s (R • x - y) = ((R ^ (-s) : ℝ) : EReal) * rieszKernel s (x - R⁻¹ • y) := by
  have hdiff : R • x - y = R • (x - R⁻¹ • y) := by rw [smul_sub, smul_inv_smul₀ hR.ne']
  have hnorm : ‖R • x - y‖ = R * ‖x - R⁻¹ • y‖ := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hR.le]
  have hrp_pos : (0 : EReal) < ((R ^ (-s) : ℝ) : EReal) :=
    EReal.coe_pos.mpr (Real.rpow_pos_of_pos hR _)
  by_cases h0 : x - R⁻¹ • y = 0
  · have h0' : R • x - y = 0 := by rw [hdiff, h0, smul_zero]
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · simp [rieszKernel_of_neg hneg, rieszKernelReal_of_ne_zero hs, h0, h0',
        Real.zero_rpow (by linarith : -s ≠ 0)]
    · rw [h0, h0', rieszKernel_zero_of_nonneg hpos.le, EReal.mul_top_of_pos hrp_pos]
  · have h0' : R • x - y ≠ 0 := fun h ↦ h0 (by
      have := congrArg (R⁻¹ • ·) h
      rwa [hdiff, inv_smul_smul₀ hR.ne', smul_zero] at this)
    rw [rieszKernel_of_ne_zero s h0', rieszKernel_of_ne_zero s h0,
      rieszKernelReal_of_ne_zero hs, rieszKernelReal_of_ne_zero hs, hnorm,
      Real.mul_rpow hR.le (norm_nonneg _), ← EReal.coe_mul]
    congr 1; ring

private lemma rieszKernel_smul_zero {d : ℕ} {R : ℝ} (hR : 0 < R) (x y : Euc d) :
    rieszKernel 0 (R • x - y) = ((-Real.log R : ℝ) : EReal) + rieszKernel 0 (x - R⁻¹ • y) := by
  have hdiff : R • x - y = R • (x - R⁻¹ • y) := by rw [smul_sub, smul_inv_smul₀ hR.ne']
  have hnorm : ‖R • x - y‖ = R * ‖x - R⁻¹ • y‖ := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hR.le]
  by_cases h0 : x - R⁻¹ • y = 0
  · have h0' : R • x - y = 0 := by rw [hdiff, h0, smul_zero]
    rw [h0, h0', rieszKernel_zero_of_nonneg le_rfl, EReal.coe_add_top]
  · have h0' : R • x - y ≠ 0 := fun h ↦ h0 (by
      have := congrArg (R⁻¹ • ·) h
      rwa [hdiff, inv_smul_smul₀ hR.ne', smul_zero] at this)
    rw [rieszKernel_of_ne_zero 0 h0', rieszKernel_of_ne_zero 0 h0, rieszKernelReal_zero,
      rieszKernelReal_zero, hnorm, Real.log_mul hR.ne' (norm_pos_iff.mpr h0).ne', ← EReal.coe_add]
    congr 1; ring

private lemma erealIntegral_map_smul_const_mul {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {f : α → EReal} (hf : AEMeasurable f P)
    {m : ℝ} (hm : ∀ z, (m : EReal) ≤ f z) {c : ℝ} (hc : 0 < c) :
    erealIntegral P (fun z ↦ (c : EReal) * f z) = (c : EReal) * erealIntegral P f := by
  have hcm : ∀ z, ((c * m : ℝ) : EReal) ≤ (c : EReal) * f z := fun z ↦
    EReal.coe_mul c m ▸ mul_le_mul_of_nonneg_left (hm z) (EReal.coe_nonneg.mpr hc.le)
  have hcf : AEMeasurable (fun z ↦ (c : EReal) * f z) P := aemeasurable_const.mul hf
  rw [erealIntegral_eq_add_lintegral_sub P hcf hcm, erealIntegral_eq_add_lintegral_sub P hf hm]
  have hpt : (fun z ↦ ((c : EReal) * f z - ((c * m : ℝ) : EReal)).toENNReal) =
      fun z ↦ ENNReal.ofReal c * (f z - (m : EReal)).toENNReal := funext fun z ↦ by
    have hmz := hm z
    induction hfz : f z using EReal.rec with
    | bot => rw [hfz] at hmz; exact absurd hmz (not_le_of_gt (EReal.bot_lt_coe m))
    | top =>
      rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc), EReal.top_sub_coe, EReal.top_sub_coe]
      simp [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub, EReal.real_coe_toENNReal,
        EReal.real_coe_toENNReal, ← ENNReal.ofReal_mul hc.le]; congr 1; ring
  rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  set I := ∫⁻ z, (f z - (m : EReal)).toENNReal ∂P
  by_cases hI : I = ⊤
  · rw [hI, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne', EReal.coe_ennreal_top,
      EReal.top_add_coe, EReal.top_add_coe, EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)]
  · have hI' : (I : EReal) = ((I.toReal : ℝ) : EReal) := by
      nth_rw 1 [← ENNReal.ofReal_toReal hI]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hc.le, hI', ← EReal.coe_mul,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_mul]; congr 1; ring

private lemma erealIntegral_map_smul_const_add {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {f : α → EReal} (hf : AEMeasurable f P)
    {m : ℝ} (hm : ∀ z, (m : EReal) ≤ f z) (c : ℝ) :
    erealIntegral P (fun z ↦ (c : EReal) + f z) = (c : EReal) + erealIntegral P f := by
  have hcm : ∀ z, ((c + m : ℝ) : EReal) ≤ (c : EReal) + f z := fun z ↦
    EReal.coe_add c m ▸ add_le_add le_rfl (hm z)
  have hcf : AEMeasurable (fun z ↦ (c : EReal) + f z) P := aemeasurable_const.add hf
  rw [erealIntegral_eq_add_lintegral_sub P hcf hcm, erealIntegral_eq_add_lintegral_sub P hf hm]
  have hpt : (fun z ↦ ((c : EReal) + f z - ((c + m : ℝ) : EReal)).toENNReal) =
      fun z ↦ (f z - (m : EReal)).toENNReal := funext fun z ↦ by
    have hmz := hm z
    induction hfz : f z using EReal.rec with
    | bot => rw [hfz] at hmz; exact absurd hmz (not_le_of_gt (EReal.bot_lt_coe m))
    | top => simp
    | coe r => simp_rw [← EReal.coe_add, ← EReal.coe_sub]; congr 2; ring
  rw [hpt]; set I := ∫⁻ z, (f z - (m : EReal)).toENNReal ∂P
  by_cases hI : I = ⊤
  · simp [hI]
  · have hI' : (I : EReal) = ((I.toReal : ℝ) : EReal) := by
      nth_rw 1 [← ENNReal.ofReal_toReal hI]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    rw [hI', ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]; congr 1; ring

private lemma rieszPotential_map_smul_aux {d : ℕ} (hd : 1 ≤ d) {s C : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d) (hC : 0 < C) (y : Euc d) :
    let R := unconstrainedRadius d s C
    let μ₁ := unconstrainedMeasure d s (quadConst d s)
    let g : Euc d → EReal := fun x ↦ if ‖x‖ ≤ 1 then
      rieszKernel s (x - R⁻¹ • y) else (-((1 + ‖R⁻¹ • y‖ ^ 2) + 1) : ℝ)
    rieszPotential s (unconstrainedMeasure d s C) y =
        erealIntegral μ₁ (fun x ↦ rieszKernel s (R • x - y)) ∧
      ((∀ f : EReal → EReal,
        erealIntegral μ₁ (fun x ↦ f (rieszKernel s (x - R⁻¹ • y))) =
          erealIntegral μ₁ (fun x ↦ f (g x))) ∧
        (∃ m0 : ℝ, (∀ x, (m0 : EReal) ≤ g x) ∧ Measurable g)) := by
  intro R μ₁ g
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hs2 : -2 < s := by linarith
  have hR : 0 < R := unconstrainedRadius_pos hs2 hs_high hC
  have hC0 : 0 < quadConst d s := quadConst_pos hs2 hs_high
  have hR1 : unconstrainedRadius d s (quadConst d s) = 1 := unconstrainedRadius_quadConst hC0
  have hae : ∀ᵐ x ∂μ₁, ‖x‖ ≤ 1 := by
    have h0 : μ₁ {x : Euc d | ¬ ‖x‖ ≤ 1} = 0 := by
      change (unconstrainedMeasure d s (quadConst d s)) {x : Euc d | ¬ ‖x‖ ≤ 1} = 0
      convert unconstrainedMeasure_support_subset d s (quadConst d s) using 2
      ext x; simp [Metric.closedBall, dist_zero_right, hR1]
    exact ae_iff.mpr h0
  have hmap_int : rieszPotential s (unconstrainedMeasure d s C) y =
      erealIntegral μ₁ (fun x ↦ rieszKernel s (R • x - y)) := by
    rw [rieszPotential_def, unconstrainedMeasure_eq_map_smul hs2 hs_high hC, erealIntegral_def,
      erealIntegral_def]
    have hk_pos : Measurable (fun x : Euc d ↦ (rieszKernel s (x - y)).toENNReal) :=
      ((measurable_rieszKernel s).comp (measurable_id.sub measurable_const)).ereal_toENNReal
    have hk_neg : Measurable (fun x : Euc d ↦ (-rieszKernel s (x - y)).toENNReal) :=
      ((measurable_rieszKernel s).comp (measurable_id.sub measurable_const)).neg.ereal_toENNReal
    rw [lintegral_map hk_pos (measurable_const_smul R),
      lintegral_map hk_neg (measurable_const_smul R)]
  obtain ⟨M, _, hM⟩ := rieszKernel_lower_bound (d := d) hs2 one_pos
  have hg_meas : Measurable g := Measurable.ite
    (measurableSet_le continuous_norm.measurable measurable_const)
    ((measurable_rieszKernel s).comp (measurable_id.sub measurable_const)) measurable_const
  let m0 : ℝ := min (-(1 + ‖R⁻¹ • y‖ ^ 2) - M) (-((1 + ‖R⁻¹ • y‖ ^ 2) + 1))
  have hg_lb : ∀ x, (m0 : EReal) ≤ g x := fun x ↦ by
    dsimp only [g, m0]
    split_ifs with hx
    · refine le_trans ?_ (hM x (R⁻¹ • y))
      rw [EReal.coe_le_coe_iff]
      have hnx : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      linarith [min_le_left (-(1 + ‖R⁻¹ • y‖ ^ 2) - M) (-((1 + ‖R⁻¹ • y‖ ^ 2) + 1))]
    · rw [EReal.coe_le_coe_iff]; exact min_le_right _ _
  refine ⟨hmap_int, fun f ↦ ?_, ⟨m0, hg_lb, hg_meas⟩⟩
  rw [erealIntegral_def, erealIntegral_def]
  have heq : (fun x ↦ f (rieszKernel s (x - R⁻¹ • y))) =ᵐ[μ₁] fun x ↦ f (g x) :=
    hae.mono fun x hx ↦ by simp [g, hx]
  rw [lintegral_congr_ae (heq.mono fun x hx ↦ congrArg EReal.toENNReal hx),
    lintegral_congr_ae (heq.mono fun x hx ↦ congrArg (fun v ↦ (-v).toENNReal) hx)]

/-- Potential scaling relation for `s ≠ 0` under `unconstrainedMeasure d s C`. -/
theorem rieszPotential_unconstrainedMeasure_scaling_ne_zero {d : ℕ} (hd : 1 ≤ d) {s C : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d) (hs0 : s ≠ 0) (hC : 0 < C)
    (y : EuclideanSpace ℝ (Fin d)) :
    rieszPotential s (unconstrainedMeasure d s C) y =
      ((unconstrainedRadius d s C ^ (-s) : ℝ) : EReal) *
        rieszPotential s (unconstrainedMeasure d s (quadConst d s))
          ((unconstrainedRadius d s C)⁻¹ • y) := by
  have hs2 : -2 < s := by have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; linarith
  set R := unconstrainedRadius d s C
  have hR : 0 < R := unconstrainedRadius_pos hs2 hs_high hC
  let μ₁ := unconstrainedMeasure d s (quadConst d s)
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_unconstrainedMeasure hd hs_low hs_high
    (quadConst_pos hs2 hs_high)
  obtain ⟨hmap, hcongr, m0, hg_lb, hg_meas⟩ := rieszPotential_map_smul_aux hd hs_low hs_high hC y
  rw [hmap]
  have hker : (fun x ↦ rieszKernel s (R • x - y)) =
      fun x ↦ ((R ^ (-s) : ℝ) : EReal) * rieszKernel s (x - R⁻¹ • y) :=
    funext fun x ↦ rieszKernel_smul_ne_zero hs0 hR x y
  change erealIntegral μ₁ (fun x ↦ rieszKernel s (R • x - y)) = _
  rw [hker, hcongr (fun v ↦ ((R ^ (-s) : ℝ) : EReal) * v), rieszPotential_def, hcongr (fun v ↦ v)]
  exact erealIntegral_map_smul_const_mul μ₁ hg_meas.aemeasurable hg_lb (Real.rpow_pos_of_pos hR _)

/-- Potential scaling relation for `s = 0` under `unconstrainedMeasure d 0 C`. -/
theorem rieszPotential_unconstrainedMeasure_scaling_zero {d : ℕ} (hd : 1 ≤ d) {C : ℝ}
    (hs_low : (d : ℝ) - 3 < 0) (hs_high : (0 : ℝ) < d) (hC : 0 < C)
    (y : EuclideanSpace ℝ (Fin d)) :
    rieszPotential 0 (unconstrainedMeasure d 0 C) y =
      ((-Real.log (unconstrainedRadius d 0 C) : ℝ) : EReal) +
        rieszPotential 0 (unconstrainedMeasure d 0 (quadConst d 0))
          ((unconstrainedRadius d 0 C)⁻¹ • y) := by
  set R := unconstrainedRadius d 0 C
  have hR : 0 < R := unconstrainedRadius_pos (by norm_num) hs_high hC
  let μ₁ := unconstrainedMeasure d 0 (quadConst d 0)
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_unconstrainedMeasure hd hs_low hs_high
    (quadConst_pos (by norm_num) hs_high)
  obtain ⟨hmap, hcongr, m0, hg_lb, hg_meas⟩ := rieszPotential_map_smul_aux hd hs_low hs_high hC y
  rw [hmap]
  have hker : (fun x ↦ rieszKernel 0 (R • x - y)) =
      fun x ↦ ((-Real.log R : ℝ) : EReal) + rieszKernel 0 (x - R⁻¹ • y) :=
    funext fun x ↦ rieszKernel_smul_zero hR x y
  change erealIntegral μ₁ (fun x ↦ rieszKernel 0 (R • x - y)) = _
  rw [hker, hcongr (fun v ↦ ((-Real.log R : ℝ) : EReal) + v), rieszPotential_def,
    hcongr (fun v ↦ v)]
  exact erealIntegral_map_smul_const_add μ₁ hg_meas.aemeasurable hg_lb (-Real.log R)

/-- If the unit-radius potential is finite at `R⁻¹ • y`, then `rieszPotential` of
`unconstrainedMeasure d s C` is finite at `y`. -/
theorem rieszPotential_unconstrainedMeasure_ne_top_of_scaling {d : ℕ} (hd : 1 ≤ d) {s C : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d) (hC : 0 < C) {y : EuclideanSpace ℝ (Fin d)}
    (hfin : rieszPotential s (unconstrainedMeasure d s (quadConst d s))
      ((unconstrainedRadius d s C)⁻¹ • y) ≠ ⊤) :
    rieszPotential s (unconstrainedMeasure d s C) y ≠ ⊤ := by
  have hs2 : -2 < s := by have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; linarith
  have hC0 : 0 < quadConst d s := quadConst_pos hs2 hs_high
  have : IsProbabilityMeasure (unconstrainedMeasure d s (quadConst d s)) :=
    isProbabilityMeasure_unconstrainedMeasure hd hs_low hs_high hC0
  have hbot := rieszPotential_ne_bot hs2
    (integrable_norm_sq_unconstrainedMeasure hd hs_low hs_high hC0)
    ((unconstrainedRadius d s C)⁻¹ • y)
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [rieszPotential_unconstrainedMeasure_scaling_zero hd hs_low hs_high hC y]
    exact EReal.add_ne_top (EReal.coe_ne_top _) hfin
  · rw [rieszPotential_unconstrainedMeasure_scaling_ne_zero hd hs_low hs_high hs0 hC y]
    exact (EReal.mul_ne_top _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _), Or.inr hbot,
      Or.inl (EReal.coe_ne_top _), Or.inr hfin⟩

/-- If the unit-radius measure has finite Riesz energy, then so does `unconstrainedMeasure d s C`
for any `C > 0`. -/
theorem rieszEnergy_unconstrainedMeasure_scaling_ne_top {d : ℕ} (hd : 1 ≤ d) {s C : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d) (hC : 0 < C)
    (hfin : rieszEnergy s (quadPotential (quadConst d s))
      (unconstrainedMeasure d s (quadConst d s)) ≠ ⊤) :
    rieszEnergy s (quadPotential C) (unconstrainedMeasure d s C) ≠ ⊤ := by
  have hs2 : -2 < s := by have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; linarith
  set R := unconstrainedRadius d s C
  have hR : 0 < R := unconstrainedRadius_pos hs2 hs_high hC
  have hC0 : 0 < quadConst d s := quadConst_pos hs2 hs_high
  let μ := unconstrainedMeasure d s C
  let μ₁ := unconstrainedMeasure d s (quadConst d s)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_unconstrainedMeasure hd hs_low hs_high hC
  have : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_unconstrainedMeasure hd hs_low hs_high hC0
  have h₁_top := ae_rieszKernel_ne_top_self_of_rieszEnergy_ne_top hs2 hC0
    (measurable_quadPotential _) (fun _ ↦ le_rfl) hfin
  have h₁_int := integrable_rieszKernelReal_self_of_rieszEnergy_ne_top hs2 hC0
    (measurable_quadPotential _) (fun _ ↦ le_rfl) hfin
  have hprod_eq : μ.prod μ = (μ₁.prod μ₁).map (Prod.map (R • ·) (R • ·)) := by
    rw [show μ = μ₁.map (R • ·) from unconstrainedMeasure_eq_map_smul hs2 hs_high hC,
      Measure.map_prod_map μ₁ μ₁ (measurable_const_smul R) (measurable_const_smul R)]
  have hμ_top : ∀ᵐ p ∂(μ.prod μ), rieszKernel s (p.1 - p.2) ≠ ⊤ := by
    have hm_set : MeasurableSet ((fun a : Euc d × Euc d ↦ rieszKernel s (a.1 - a.2)) ⁻¹' {⊤}) :=
      ((measurable_rieszKernel s).comp (measurable_fst.sub measurable_snd))
        (measurableSet_singleton ⊤)
    have hpre : (Prod.map (R • ·) (R • ·)) ⁻¹'
          ((fun a : Euc d × Euc d ↦ rieszKernel s (a.1 - a.2)) ⁻¹' {⊤}) =
        {p : Euc d × Euc d | ¬rieszKernel s (R • p.1 - R • p.2) ≠ ⊤} := by ext p; simp
    rw [hprod_eq, ae_iff, show {a : Euc d × Euc d | ¬rieszKernel s (a.1 - a.2) ≠ ⊤} =
        (fun a : Euc d × Euc d ↦ rieszKernel s (a.1 - a.2)) ⁻¹' {⊤} from by ext; simp,
      Measure.map_apply ((measurable_const_smul R).prodMap (measurable_const_smul R)) hm_set,
      hpre, ← ae_iff]
    filter_upwards [h₁_top] with p hp; rw [← smul_sub]
    rcases eq_or_ne (p.1 - p.2) 0 with h0 | hne
    · rw [h0, smul_zero]; rwa [h0] at hp
    · rw [rieszKernel_of_ne_zero s (smul_ne_zero hR.ne' hne)]; exact EReal.coe_ne_top _
  have hμ_int : Integrable (fun p : Euc d × Euc d ↦ rieszKernelReal s (p.1 - p.2))
      (μ.prod μ) := by
    rw [hprod_eq]
    refine (integrable_map_measure ((measurable_rieszKernelReal s).comp
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      ((measurable_const_smul R).prodMap (measurable_const_smul R)).aemeasurable).mpr ?_
    rcases eq_or_ne s 0 with rfl | hs0
    · refine ((integrable_const (-Real.log R)).add h₁_int).congr (h₁_top.mono fun p hp ↦ ?_)
      have hne : p.1 - p.2 ≠ 0 := fun h ↦ hp (by rw [h, rieszKernel_zero_of_nonneg le_rfl])
      dsimp only [Function.comp_apply, Prod.map, Pi.add_apply, Pi.sub_apply]
      rw [← smul_sub, rieszKernelReal_zero, rieszKernelReal_zero, norm_smul,
        Real.norm_of_nonneg hR.le, Real.log_mul hR.ne' (norm_pos_iff.mpr hne).ne']; ring
    · refine (h₁_int.const_mul (R ^ (-s))).congr (ae_of_all _ fun p ↦ ?_)
      dsimp only [Function.comp_apply, Prod.map, Pi.sub_apply]
      rw [← smul_sub, rieszKernelReal_of_ne_zero hs0, rieszKernelReal_of_ne_zero hs0, norm_smul,
        Real.norm_of_nonneg hR.le, Real.mul_rpow hR.le (norm_nonneg _)]; ring
  have hV_int : Integrable (fun x : Euc d ↦ (quadPotential C x).toReal) μ := by
    simpa only [quadPotential_def, EReal.toReal_coe] using
      (integrable_norm_sq_unconstrainedMeasure hd hs_low hs_high hC).const_mul C
  have hK_ae : ∀ᵐ p ∂(μ.prod μ),
      rieszKernel s (p.1 - p.2) + ((1 / 2 : ℝ) : EReal) *
        (quadPotential C p.1 + quadPotential C p.2) =
      ((rieszKernelReal s (p.1 - p.2) +
        (1 / 2) * ((quadPotential C p.1).toReal + (quadPotential C p.2).toReal) : ℝ) : EReal) :=
    hμ_top.mono fun p hp ↦ by
      rw [rieszKernel_eq_coe_of_ne_top hp, quadPotential_def, quadPotential_def,
        EReal.toReal_coe, EReal.toReal_coe, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add]
  have hK_int : Integrable (fun p : Euc d × Euc d ↦
      (rieszKernel s (p.1 - p.2) + ((1 / 2 : ℝ) : EReal) *
        (quadPotential C p.1 + quadPotential C p.2)).toReal) (μ.prod μ) :=
    (hμ_int.add (((hV_int.comp_fst μ).add (hV_int.comp_snd μ)).const_mul (1 / 2))).congr
      (hK_ae.mono fun p hp ↦ by dsimp only [Pi.add_apply]; rw [hp, EReal.toReal_coe])
  rw [rieszEnergy_def, erealIntegral_of_integrable (μ.prod μ)
    (hK_ae.mono fun _ h ↦ h ▸ EReal.coe_ne_bot _) (hK_ae.mono fun _ h ↦ h ▸ EReal.coe_ne_top _)
    hK_int]
  exact EReal.coe_ne_top _

/-! ### Section 2: Spherical Quadratic Moment -/

private def flipCoordLIE (d : ℕ) (i : Fin d) : Euc d ≃ₗᵢ[ℝ] Euc d where
  toFun x := WithLp.toLp 2 fun k ↦ if k = i then -x k else x k
  invFun x := WithLp.toLp 2 fun k ↦ if k = i then -x k else x k
  map_add' x y := by ext k; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext k; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
  left_inv x := by ext k; simp only; split_ifs <;> simp
  right_inv x := by ext k; simp only; split_ifs <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (if k = i then -x k else x k) ^ 2 = x k ^ 2; split_ifs <;> ring

private lemma integral_toSphere_lie {d : ℕ} (T : Euc d ≃ₗᵢ[ℝ] Euc d) {g : Euc d → ℝ}
    (hg : Continuous g) :
    ∫ u : Metric.sphere (0 : Euc d) 1, g (T (u : Euc d)) ∂(volume : Measure (Euc d)).toSphere =
      ∫ u : Metric.sphere (0 : Euc d) 1, g (u : Euc d) ∂(volume : Measure (Euc d)).toSphere := by
  have hpres : ∀ x ∈ Metric.sphere (0 : Euc d) 1, T x ∈ Metric.sphere (0 : Euc d) 1 := by
    intro x hx; simpa using hx
  let f : Metric.sphere (0 : Euc d) 1 → Metric.sphere (0 : Euc d) 1 := Subtype.map T hpres
  have hmap :
      ((volume : Measure (Euc d)).toSphere).map f = (volume : Measure (Euc d)).toSphere := by
    rw [LinearIsometryEquiv.map_toSphere, T.measurePreserving.map_eq]
  have hf : Measurable f := T.continuous.measurable.subtype_map hpres
  have h := integral_map hf.aemeasurable (hg.comp continuous_subtype_val).aestronglyMeasurable
    (μ := (volume : Measure (Euc d)).toSphere)
  rw [hmap] at h; exact h.symm

private lemma continuous_sphere_coord_mul {d : ℕ} (i j : Fin d) :
    Continuous (fun u : Metric.sphere (0 : Euc d) 1 ↦ (u : Euc d) i * (u : Euc d) j) :=
  ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp continuous_subtype_val).mul
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).comp continuous_subtype_val)

private lemma integral_toSphere_coord_mul_eq_zero {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    ∫ u : Metric.sphere (0 : Euc d) 1, (u : Euc d) i * (u : Euc d) j
        ∂(volume : Measure (Euc d)).toSphere = 0 := by
  let S := flipCoordLIE d i
  have hcont : Continuous (fun x : Euc d ↦ x i * x j) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)
  have heq := integral_toSphere_lie S hcont
  have hneg : ∫ u : Metric.sphere (0 : Euc d) 1, (u : Euc d) i * (u : Euc d) j
      ∂(volume : Measure (Euc d)).toSphere =
      -(∫ u : Metric.sphere (0 : Euc d) 1, (u : Euc d) i * (u : Euc d) j
        ∂(volume : Measure (Euc d)).toSphere) := by
    rw [← integral_neg, ← heq]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    change S (u : Euc d) i * S (u : Euc d) j = -((u : Euc d) i * (u : Euc d) j)
    simp [S, flipCoordLIE, hij.symm]
  linarith

private lemma integral_toSphere_coord_sq_eq {d : ℕ} (i j : Fin d) :
    ∫ u : Metric.sphere (0 : Euc d) 1, (u : Euc d) i ^ 2
        ∂(volume : Measure (Euc d)).toSphere =
      ∫ u : Metric.sphere (0 : Euc d) 1, (u : Euc d) j ^ 2
        ∂(volume : Measure (Euc d)).toSphere := by
  let P := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have hcont : Continuous (fun x : Euc d ↦ x j ^ 2) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).pow 2
  rw [← integral_toSphere_lie P hcont]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp [P, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

/-- Uniform spherical quadratic moment identity on `S^{d-1} ⊂ ℝ^d` for `d ≥ 1`:
`∫ u ∈ S^{d-1}, ⟪y, u⟫^2 dσ(u) = (1 / d) * ‖y‖^2 * |S^{d-1}|`. -/
theorem integral_toSphere_inner_sq {d : ℕ} (hd : 1 ≤ d) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ⟪y, (u : EuclideanSpace ℝ (Fin d))⟫ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere =
      (1 / (d : ℝ)) * ‖y‖ ^ 2 *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hdiag : (d : ℝ) * ∫ u : Metric.sphere (0 : Euc d) 1, (u : Euc d) i₀ ^ 2
      ∂(volume : Measure (Euc d)).toSphere = (volume : Measure (Euc d)).toSphere.real univ := by
    have hsum_eq : ∑ i : Fin d, ∫ u : Metric.sphere (0 : Euc d) 1, (u : Euc d) i ^ 2
        ∂(volume : Measure (Euc d)).toSphere =
        (d : ℝ) * ∫ u : Metric.sphere (0 : Euc d) 1, (u : Euc d) i₀ ^ 2
          ∂(volume : Measure (Euc d)).toSphere := by
      rw [Finset.sum_congr rfl fun i _ ↦ integral_toSphere_coord_sq_eq i i₀, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
    rw [← hsum_eq, ← integral_finsetSum Finset.univ fun i _ ↦
      (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp
        continuous_subtype_val).pow 2).integrable_toSphere]
    have h1 : (fun u : Metric.sphere (0 : Euc d) 1 ↦ ∑ i : Fin d, (u : Euc d) i ^ 2) =
        fun _ ↦ (1 : ℝ) := funext fun u ↦ by
      rw [← EuclideanSpace.real_norm_sq_eq, norm_eq_of_mem_sphere u, one_pow]
    rw [h1, integral_const, smul_eq_mul, mul_one]
  have hi_val : ∀ i : Fin d, ∫ u : Metric.sphere (0 : Euc d) 1, (u : Euc d) i ^ 2
      ∂(volume : Measure (Euc d)).toSphere =
      (1 / (d : ℝ)) * (volume : Measure (Euc d)).toSphere.real univ := fun i ↦ by
    rw [integral_toSphere_coord_sq_eq i i₀, ← hdiag]
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    field_simp [hd0]
  have hexp : (fun u : Metric.sphere (0 : Euc d) 1 ↦ ⟪y, (u : Euc d)⟫ ^ 2) =
      fun u : Metric.sphere (0 : Euc d) 1 ↦
        ∑ i : Fin d, ∑ j : Fin d, (y i * y j) * ((u : Euc d) i * (u : Euc d) j) := by
    funext u
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, sq,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      ((continuous_sphere_coord_mul i j).integrable_toSphere.const_mul (y i * y j))]
  have hterm : ∀ i : Fin d, ∫ u : Metric.sphere (0 : Euc d) 1,
      (∑ j : Fin d, (y i * y j) * ((u : Euc d) i * (u : Euc d) j))
      ∂(volume : Measure (Euc d)).toSphere =
      y i ^ 2 * ((1 / (d : ℝ)) * (volume : Measure (Euc d)).toSphere.real univ) := fun i ↦ by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      ((continuous_sphere_coord_mul i j).integrable_toSphere.const_mul (y i * y j)),
      Finset.sum_eq_single i]
    · rw [integral_const_mul, show (fun u : Metric.sphere (0 : Euc d) 1 ↦
          (u : Euc d) i * (u : Euc d) i) = fun u : Metric.sphere (0 : Euc d) 1 ↦ (u : Euc d) i ^ 2
        from funext fun u ↦ (sq _).symm, hi_val i]; ring
    · intro j _ hji
      rw [integral_const_mul, integral_toSphere_coord_mul_eq_zero hji.symm, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hterm, ← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq]; ring

/-! ### Section 3: Hypergeometric Quadratic Transform and Beta Integration -/

private lemma quadratic_argument_mem_ball {z : ℝ} (hz : z ∈ Set.Ioo (-1 / 6 : ℝ) 1) :
    ‖4 * z / (1 + z) ^ 2‖ < 1 := by
  have hz1 : 0 < 1 + z := by linarith [hz.1]
  rw [Real.norm_eq_abs, abs_div, abs_sq, div_lt_one (sq_pos_of_pos hz1)]
  rcases le_or_gt 0 z with hz0 | hz0
  · rw [abs_of_nonneg (by linarith)]; nlinarith [sq_pos_of_pos (sub_pos.mpr hz.2)]
  · rw [abs_of_neg (by linarith)]; nlinarith [hz.1]

private lemma deriv_quad_y1 (a : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo (-1 / 6 : ℝ) 1) :
    let u : ℝ → ℝ := fun t ↦ 4 * t / (1 + t) ^ 2
    let p : ℝ → ℝ := fun t ↦ (1 + t) ^ (-(2 * a))
    HasDerivAt p (-(2 * a) / (1 + z) * p z) z ∧
    HasDerivAt u (4 * (1 - z) / (1 + z) ^ 3) z ∧
    HasDerivAt (fun t ↦ -(2 * a) / (1 + t) * p t)
      ((2 * a * (2 * a + 1) / (1 + z) ^ 2) * p z) z ∧
    HasDerivAt (fun t ↦ 4 * (1 - t) / (1 + t) ^ 3) (8 * (z - 2) / (1 + z) ^ 4) z := by
  have hz1 : 0 < 1 + z := by linarith [hz.1]
  have hz1_ne : 1 + z ≠ 0 := hz1.ne'
  have hp : HasDerivAt (fun t ↦ (1 + t) ^ (-(2 * a)))
      (-(2 * a) / (1 + z) * (1 + z) ^ (-(2 * a))) z := by
    refine (((hasDerivAt_id' z).const_add 1).rpow_const (Or.inl hz1_ne)
      (p := -(2 * a))).congr_deriv ?_
    rw [show -(2 * a) - 1 = (-1 : ℝ) + -(2 * a) by ring, Real.rpow_add hz1, Real.rpow_neg_one]
    ring
  have hu : HasDerivAt (fun t ↦ 4 * t / (1 + t) ^ 2) (4 * (1 - z) / (1 + z) ^ 3) z :=
    (((hasDerivAt_id' z).const_mul 4).div (((hasDerivAt_id' z).const_add 1).pow 2)
      (pow_ne_zero 2 hz1_ne)).congr_deriv (by
        dsimp only [Pi.pow_apply]; field_simp [hz1_ne]; ring)
  have hp2 : HasDerivAt (fun t ↦ -(2 * a) / (1 + t) * (1 + t) ^ (-(2 * a)))
      ((2 * a * (2 * a + 1) / (1 + z) ^ 2) * (1 + z) ^ (-(2 * a))) z := by
    have hd1 : HasDerivAt (fun t ↦ -(2 * a) / (1 + t)) (2 * a / (1 + z) ^ 2) z :=
      ((hasDerivAt_const z (-(2 * a))).div ((hasDerivAt_id' z).const_add 1) hz1_ne).congr_deriv
        (by ring)
    exact (hd1.mul hp).congr_deriv (by field_simp [hz1_ne]; ring)
  have hu2 : HasDerivAt (fun t ↦ 4 * (1 - t) / (1 + t) ^ 3) (8 * (z - 2) / (1 + z) ^ 4) z :=
    ((((hasDerivAt_const z 1).sub (hasDerivAt_id' z)).const_mul 4).div
      (((hasDerivAt_id' z).const_add 1).pow 3) (pow_ne_zero 3 hz1_ne)).congr_deriv (by
        dsimp only [Pi.pow_apply, Pi.sub_apply]; field_simp [hz1_ne]; ring)
  exact ⟨hp, hu, hp2, hu2⟩

private lemma quad_transform_ode_y1 (a : ℝ) {b z : ℝ} (hb : 0 < b)
    (hz : z ∈ Set.Ioo (-1 / 6 : ℝ) 1) :
    let y₁ : ℝ → ℝ := fun t ↦ (1 + t) ^ (-(2 * a)) *
      ordinaryHypergeometric a b (2 * b) (4 * t / (1 + t) ^ 2)
    z * (1 - z ^ 2) * deriv (deriv y₁) z +
      (2 * b - (4 * a - 2 * b + 2) * z ^ 2) * deriv y₁ z -
      4 * a * (a - b + 1 / 2) * z * y₁ z = 0 := by
  intro y₁
  have hc : ∀ n : ℕ, 2 * b + n ≠ 0 := fun n ↦ by positivity
  have hc1 : ∀ n : ℕ, (2 * b + 1) + n ≠ 0 := fun n ↦ by positivity
  let u : ℝ → ℝ := fun t ↦ 4 * t / (1 + t) ^ 2
  let F : ℝ → ℝ := ordinaryHypergeometric a b (2 * b)
  let F1 : ℝ → ℝ := fun t ↦ a * b / (2 * b) * ordinaryHypergeometric (a + 1) (b + 1) (2 * b + 1) t
  let p : ℝ → ℝ := fun t ↦ (1 + t) ^ (-(2 * a))
  have hz1_ne : 1 + z ≠ 0 := (by linarith [hz.1] : 0 < 1 + z).ne'
  have hy1_deriv : ∀ t ∈ Set.Ioo (-1 / 6 : ℝ) 1, HasDerivAt y₁
      (-(2 * a) / (1 + t) * p t * F (u t) + p t * (4 * (1 - t) / (1 + t) ^ 3) * F1 (u t)) t := by
    intro t ht
    obtain ⟨hp, hu, _, _⟩ := deriv_quad_y1 a ht
    have hF :=
      (hasDerivAt_ordinaryHypergeometric a b hc (quadratic_argument_mem_ball ht)).comp t hu
    refine (hp.mul hF).congr_deriv ?_
    dsimp only [F1, u, p, F, Function.comp_apply]; ring
  have hd_eq : deriv y₁ =ᶠ[𝓝 z] fun t ↦
      -(2 * a) / (1 + t) * p t * F (u t) + p t * (4 * (1 - t) / (1 + t) ^ 3) * F1 (u t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht using (hy1_deriv t ht).deriv
  obtain ⟨hp, hu, hp2, hu2⟩ := deriv_quad_y1 a hz
  have hball : ‖u z‖ < 1 := quadratic_argument_mem_ball hz
  have hdF : deriv F =ᶠ[𝓝 (u z)] F1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show u z ∈ Metric.ball 0 1 by
      simpa [Metric.mem_ball, dist_zero_right] using hball)] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw; exact deriv_ordinaryHypergeometric a b hc hw
  have hF1_deriv : HasDerivAt F1 (a * b / (2 * b) * ((a + 1) * (b + 1) / (2 * b + 1) *
      ordinaryHypergeometric (a + 2) (b + 2) (2 * b + 2) (u z))) (u z) := by
    simpa [add_assoc, one_add_one_eq_two] using
      (hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) hc1 hball).const_mul (a * b / (2 * b))
  have hd2F : deriv (deriv F) (u z) = a * b / (2 * b) * ((a + 1) * (b + 1) / (2 * b + 1) *
      ordinaryHypergeometric (a + 2) (b + 2) (2 * b + 2) (u z)) := by
    rw [hdF.deriv_eq, hF1_deriv.deriv]
  have hF1u : HasDerivAt (fun t ↦ F1 (u t))
      (4 * (1 - z) / (1 + z) ^ 3 * deriv (deriv F) (u z)) z :=
    ((hd2F ▸ hF1_deriv).comp z hu).congr_deriv (by ring)
  have hF1_eq : F1 (u z) = deriv F (u z) := (deriv_ordinaryHypergeometric a b hc hball).symm
  have hFu : HasDerivAt (fun t ↦ F (u t)) (4 * (1 - z) / (1 + z) ^ 3 * deriv F (u z)) z := by
    refine ((hasDerivAt_ordinaryHypergeometric a b hc hball).comp z hu).congr_deriv ?_
    change F1 (u z) * (4 * (1 - z) / (1 + z) ^ 3) = _; rw [hF1_eq]; ring
  have hd2 := ((hp2.mul hFu).add ((hp.mul hu2).mul hF1u)).congr_of_eventuallyEq hd_eq
  rw [hd2.deriv, (hy1_deriv z hz).deriv, hF1_eq]; dsimp only [Pi.mul_apply]
  have hode := ordinaryHypergeometric_ode a b hc hball
  change u z * (1 - u z) * deriv (deriv F) (u z) +
    (2 * b - (a + b + 1) * u z) * deriv F (u z) - a * b * F (u z) = 0 at hode
  have hmul : z * (1 - z ^ 2) *
        ((2 * a * (2 * a + 1) / (1 + z) ^ 2 * p z * F (u z) +
          -(2 * a) / (1 + z) * p z * (4 * (1 - z) / (1 + z) ^ 3 * deriv F (u z))) +
        ((-(2 * a) / (1 + z) * p z * (4 * (1 - z) / (1 + z) ^ 3) +
          p z * (8 * (z - 2) / (1 + z) ^ 4)) * deriv F (u z) +
          p z * (4 * (1 - z) / (1 + z) ^ 3) *
            (4 * (1 - z) / (1 + z) ^ 3 * deriv (deriv F) (u z)))) +
      (2 * b - (4 * a - 2 * b + 2) * z ^ 2) *
        (-(2 * a) / (1 + z) * p z * F (u z) +
          p z * (4 * (1 - z) / (1 + z) ^ 3) * deriv F (u z)) -
      4 * a * (a - b + 1 / 2) * z * y₁ z =
      4 * (1 - z) / (1 + z) * p z *
        (u z * (1 - u z) * deriv (deriv F) (u z) +
          (2 * b - (a + b + 1) * u z) * deriv F (u z) - a * b * F (u z)) := by
    dsimp only [y₁, u, p, F]; field_simp [hz1_ne]; ring
  rw [hmul, hode, mul_zero]

private lemma quad_transform_ode_y2 (a : ℝ) {b z : ℝ} (hb : 0 < b)
    (hz : z ∈ Set.Ioo (-1 / 6 : ℝ) 1) :
    let y₂ : ℝ → ℝ := fun t ↦ ordinaryHypergeometric a (a - b + 1 / 2) (b + 1 / 2) (t ^ 2)
    z * (1 - z ^ 2) * deriv (deriv y₂) z +
      (2 * b - (4 * a - 2 * b + 2) * z ^ 2) * deriv y₂ z -
      4 * a * (a - b + 1 / 2) * z * y₂ z = 0 := by
  intro y₂
  let c₂ : ℝ := b + 1 / 2; let b₂ : ℝ := a - b + 1 / 2
  let G : ℝ → ℝ := ordinaryHypergeometric a b₂ c₂
  let G1 : ℝ → ℝ := fun w ↦ a * b₂ / c₂ * ordinaryHypergeometric (a + 1) (b₂ + 1) (c₂ + 1) w
  have hc : ∀ n : ℕ, c₂ + n ≠ 0 := fun n ↦ by dsimp only [c₂]; positivity
  have hc1 : ∀ n : ℕ, (c₂ + 1) + n ≠ 0 := fun n ↦ by dsimp only [c₂]; positivity
  have hz_sq : ∀ t ∈ Set.Ioo (-1 / 6 : ℝ) 1, ‖t ^ 2‖ < 1 := fun t ht ↦ by
    have ht1 : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
    simpa [Real.norm_eq_abs, abs_sq, sq_abs] using (by nlinarith [abs_nonneg t] : |t| ^ 2 < 1)
  have hy2_deriv : ∀ t ∈ Set.Ioo (-1 / 6 : ℝ) 1, HasDerivAt y₂ (2 * t * G1 (t ^ 2)) t := by
    intro t ht
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by ring)
    exact ((hasDerivAt_ordinaryHypergeometric a b₂ hc (hz_sq t ht)).comp
      (h := fun x : ℝ ↦ x ^ 2) t hsq).congr_deriv (by dsimp only [G1]; ring)
  have hd_eq : deriv y₂ =ᶠ[𝓝 z] fun t ↦ 2 * t * G1 (t ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht using (hy2_deriv t ht).deriv
  have hball : ‖z ^ 2‖ < 1 := hz_sq z hz
  have hdG : deriv G (z ^ 2) = G1 (z ^ 2) := deriv_ordinaryHypergeometric a b₂ hc hball
  have hd_nhd : deriv G =ᶠ[𝓝 (z ^ 2)] G1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ^ 2 ∈ Metric.ball 0 1 by
      simpa [Metric.mem_ball, dist_zero_right] using hball)] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw; exact deriv_ordinaryHypergeometric a b₂ hc hw
  have hG1_deriv : HasDerivAt G1 (a * b₂ / c₂ * ((a + 1) * (b₂ + 1) / (c₂ + 1) *
      ordinaryHypergeometric (a + 2) (b₂ + 2) (c₂ + 2) (z ^ 2))) (z ^ 2) := by
    simpa [add_assoc, one_add_one_eq_two] using
      (hasDerivAt_ordinaryHypergeometric (a + 1) (b₂ + 1) hc1 hball).const_mul (a * b₂ / c₂)
  have hd2G : deriv (deriv G) (z ^ 2) = a * b₂ / c₂ * ((a + 1) * (b₂ + 1) / (c₂ + 1) *
      ordinaryHypergeometric (a + 2) (b₂ + 2) (c₂ + 2) (z ^ 2)) := by
    rw [hd_nhd.deriv_eq, hG1_deriv.deriv]
  have hG1_sq : HasDerivAt (fun t ↦ G1 (t ^ 2)) (2 * z * deriv (deriv G) (z ^ 2)) z := by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * z) z :=
      (hasDerivAt_pow 2 z).congr_deriv (by ring)
    exact ((hd2G ▸ hG1_deriv).comp (h := fun x : ℝ ↦ x ^ 2) z hsq).congr_deriv (by ring)
  have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 z :=
    ((hasDerivAt_id' z).const_mul 2).congr_deriv (by ring)
  have hd2 := (h2t.mul hG1_sq).congr_of_eventuallyEq hd_eq
  rw [hd2.deriv, (hy2_deriv z hz).deriv, ← hdG]
  have hode := ordinaryHypergeometric_ode a b₂ hc hball
  change z ^ 2 * (1 - z ^ 2) * deriv (deriv G) (z ^ 2) +
    (c₂ - (a + b₂ + 1) * z ^ 2) * deriv G (z ^ 2) - a * b₂ * G (z ^ 2) = 0 at hode
  have hmul : z * (1 - z ^ 2) *
        (2 * deriv G (z ^ 2) + 2 * z * (2 * z * deriv (deriv G) (z ^ 2))) +
      (2 * b - (4 * a - 2 * b + 2) * z ^ 2) * (2 * z * deriv G (z ^ 2)) -
      4 * a * (a - b + 1 / 2) * z * y₂ z =
      4 * z * (z ^ 2 * (1 - z ^ 2) * deriv (deriv G) (z ^ 2) +
        (c₂ - (a + b₂ + 1) * z ^ 2) * deriv G (z ^ 2) - a * b₂ * G (z ^ 2)) := by
    dsimp only [y₂, G, b₂, c₂]; ring
  rw [hmul, hode, mul_zero]

private lemma iteratedDeriv_eq_zero_of_ode {D : ℝ → ℝ} {a b : ℝ} (hb : 0 < b)
    (hD_an : AnalyticOnNhd ℝ D (Set.Ioo (-1 / 6 : ℝ) 1)) (hD0 : D 0 = 0)
    (hode : ∀ z ∈ Set.Ioo (-1 / 6 : ℝ) 1,
      z * (1 - z ^ 2) * deriv (deriv D) z +
        (2 * b - (4 * a - 2 * b + 2) * z ^ 2) * deriv D z -
        4 * a * (a - b + 1 / 2) * z * D z = 0) :
    ∀ k : ℕ, iteratedDeriv k D 0 = 0 := by
  let U : Set ℝ := Set.Ioo (-1 / 6 : ℝ) 1
  have h0U : (0 : ℝ) ∈ U := ⟨by norm_num, zero_lt_one⟩
  have hD1_an : AnalyticOnNhd ℝ (deriv D) U := hD_an.deriv_of_isOpen isOpen_Ioo
  have hD2_an : AnalyticOnNhd ℝ (deriv (deriv D)) U := hD1_an.deriv_of_isOpen isOpen_Ioo
  have hD_at (k : ℕ) : ContDiffAt ℝ k D 0 := (hD_an 0 h0U).contDiffAt.of_le le_top
  have hD1_at (k : ℕ) : ContDiffAt ℝ k (deriv D) 0 := (hD1_an 0 h0U).contDiffAt.of_le le_top
  have hD2_at (k : ℕ) : ContDiffAt ℝ k (deriv (deriv D)) 0 :=
    (hD2_an 0 h0U).contDiffAt.of_le le_top
  let p₁ : ℝ → ℝ := fun z ↦ z - z ^ 3
  let p₂ : ℝ → ℝ := fun z ↦ 2 * b - (4 * a - 2 * b + 2) * z ^ 2
  let p₃ : ℝ → ℝ := fun z ↦ -(4 * a * (a - b + 1 / 2)) * z
  have hp₁ : ∀ k : ℕ, ContDiffAt ℝ k p₁ 0 := fun _ ↦ (by fun_prop)
  have hp₂ : ∀ k : ℕ, ContDiffAt ℝ k p₂ 0 := fun _ ↦ (by fun_prop)
  have hp₃ : ∀ k : ℕ, ContDiffAt ℝ k p₃ 0 := fun _ ↦ (by fun_prop)
  have hL_zero :
      (fun z ↦ p₁ z * deriv (deriv D) z + p₂ z * deriv D z + p₃ z * D z) =ᶠ[𝓝 0] 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds h0U] with z hz
    have h := hode z hz; dsimp only [p₁, p₂, p₃, Pi.zero_apply]; linear_combination h
  have hp₁_0 : p₁ 0 = 0 := by simp [p₁]
  have hp₁_1 : iteratedDeriv 1 p₁ 0 = 1 := by
    rw [iteratedDeriv_one]
    exact (((hasDerivAt_id' (0 : ℝ)).sub (hasDerivAt_pow 3 (0 : ℝ))).congr_deriv
      (by norm_num)).deriv
  have hp₂_0 : p₂ 0 = 2 * b := by simp [p₂]
  have hp₃_0 : p₃ 0 = 0 := by simp [p₃]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | n
    · simpa using hD0
    · have hid := hL_zero.iteratedDeriv_eq n
      have hsum_eq : iteratedDeriv n (fun z ↦ p₁ z * deriv (deriv D) z + p₂ z * deriv D z +
            p₃ z * D z) 0 =
          iteratedDeriv n (fun z ↦ p₁ z * deriv (deriv D) z) 0 +
            iteratedDeriv n (fun z ↦ p₂ z * deriv D z) 0 +
            iteratedDeriv n (fun z ↦ p₃ z * D z) 0 := by
        rw [iteratedDeriv_fun_add (((hp₁ n).mul (hD2_at n)).add ((hp₂ n).mul (hD1_at n)))
          ((hp₃ n).mul (hD_at n)),
          iteratedDeriv_fun_add ((hp₁ n).mul (hD2_at n)) ((hp₂ n).mul (hD1_at n))]
      rw [iteratedDeriv_fun_mul (hp₁ n) (hD2_at n), iteratedDeriv_fun_mul (hp₂ n) (hD1_at n),
        iteratedDeriv_fun_mul (hp₃ n) (hD_at n)] at hsum_eq
      have hT1 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv i p₁ 0 *
            iteratedDeriv (n - i) (deriv (deriv D)) 0 =
          (n : ℝ) * iteratedDeriv (n + 1) D 0 := by
        rcases n with _ | m
        · simp [hp₁_0]
        · have hrest : ∀ i ∈ Finset.range (m + 2), i ≠ 1 →
              ((m + 1).choose i : ℝ) * iteratedDeriv i p₁ 0 *
                iteratedDeriv (m + 1 - i) (deriv (deriv D)) 0 = 0 := fun i hi hi1 ↦ by
            have hi' : i < m + 2 := Finset.mem_range.mp hi
            rcases eq_or_ne i 0 with rfl | hi0
            · simp [hp₁_0]
            · have hi2 : 2 ≤ i := by omega
              rw [← iteratedDeriv_succ', ← iteratedDeriv_succ',
                ih (m + 1 - i + 2) (by omega), mul_zero]
          rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega)) hrest]
          simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, hp₁_1, mul_one,
            Nat.add_sub_cancel, ← iteratedDeriv_succ']
      have hT2 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv i p₂ 0 *
            iteratedDeriv (n - i) (deriv D) 0 =
          2 * b * iteratedDeriv (n + 1) D 0 := by
        have hrest : ∀ i ∈ Finset.range (n + 1), i ≠ 0 →
            (n.choose i : ℝ) * iteratedDeriv i p₂ 0 * iteratedDeriv (n - i) (deriv D) 0 = 0 :=
          fun i hi hi0 ↦ by
            have hi' : i < n + 1 := Finset.mem_range.mp hi
            have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
            rw [← iteratedDeriv_succ', ih (n - i + 1) (by omega), mul_zero]
        rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ n)) hrest]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, hp₂_0,
          Nat.sub_zero, ← iteratedDeriv_succ']
      have hT3 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv i p₃ 0 *
            iteratedDeriv (n - i) D 0 = 0 := Finset.sum_eq_zero fun i hi ↦ by
        have hi' : i < n + 1 := Finset.mem_range.mp hi
        rcases eq_or_ne i 0 with rfl | hi0
        · simp [hp₃_0]
        · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
          rw [ih (n - i) (by omega), mul_zero]
      rw [hT1, hT2, hT3, add_zero] at hsum_eq
      have h0 : iteratedDeriv n (0 : ℝ → ℝ) 0 = 0 := by
        change iteratedDeriv n (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0
        rw [iteratedDeriv_const]; split_ifs <;> rfl
      rw [hid, h0] at hsum_eq
      have hfac : ((n : ℝ) + 2 * b) * iteratedDeriv (n + 1) D 0 = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left (by positivity)

private lemma eventuallyEq_zero_of_iteratedDeriv_eq_zero {D : ℝ → ℝ}
    (hD : AnalyticAt ℝ D 0) (hk : ∀ k : ℕ, iteratedDeriv k D 0 = 0) :
    D =ᶠ[𝓝 0] 0 := by
  obtain ⟨p, r, hp⟩ := hD
  have hp_zero : ∀ n : ℕ, p n = 0 := fun n ↦ by
    have hf := hp.iteratedFDeriv_eq_sum_of_completeSpace (n := n) (fun _ ↦ (1 : ℝ))
    have hiter : iteratedFDeriv ℝ n D 0 (fun _ ↦ (1 : ℝ)) = iteratedDeriv n D 0 := rfl
    rw [hiter, hk n] at hf
    have hsum : ∑ _ : Equiv.Perm (Fin n), p n (fun _ ↦ (1 : ℝ)) =
        (n ! : ℝ) * p n (fun _ ↦ (1 : ℝ)) := by
      simp [Finset.sum_const, Fintype.card_perm, nsmul_eq_mul]
    rw [hsum] at hf
    have h1 : p n (fun _ ↦ (1 : ℝ)) = 0 :=
      (mul_eq_zero.mp hf.symm).resolve_left (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
    rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (p n), h1,
      ContinuousMultilinearMap.mkPiRing_zero]
  filter_upwards [Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hp.r_pos)] with z hz
  have hs := hp.hasSum (by simpa using hz : 0 + z ∈ Metric.eball (0 : ℝ) r)
  simp only [hp_zero, zero_apply] at hs; simpa using hs.unique hasSum_zero

/-- **DLMF 15.8.21 quadratic transformation**: for `0 < b`, `a : ℝ`, and `0 ≤ z < 1`,
`(1 + z)^(-(2 * a)) * ₂F₁(a, b; 2 * b; 4 * z / (1 + z)^2) = ₂F₁(a, a - b + 1/2; b + 1/2; z^2)`.
-/
theorem ordinaryHypergeometric_quad_transform (a : ℝ) {b z : ℝ} (hb : 0 < b)
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (1 + z) ^ (-(2 * a)) * ordinaryHypergeometric a b (2 * b) (4 * z / (1 + z) ^ 2) =
      ordinaryHypergeometric a (a - b + 1 / 2) (b + 1 / 2) (z ^ 2) := by
  let U : Set ℝ := Set.Ioo (-1 / 6 : ℝ) 1
  let y₁ : ℝ → ℝ := fun t ↦ (1 + t) ^ (-(2 * a)) *
    ordinaryHypergeometric a b (2 * b) (4 * t / (1 + t) ^ 2)
  let y₂ : ℝ → ℝ := fun t ↦ ordinaryHypergeometric a (a - b + 1 / 2) (b + 1 / 2) (t ^ 2)
  have hu_an : AnalyticOnNhd ℝ (fun t : ℝ ↦ 4 * t / (1 + t) ^ 2) U :=
    (analyticOnNhd_const.mul analyticOnNhd_id).div
      ((analyticOnNhd_const.add analyticOnNhd_id).pow 2)
      fun _ ht ↦ pow_ne_zero 2 (by linarith [ht.1])
  have hp_an : AnalyticOnNhd ℝ (fun t : ℝ ↦ (1 + t) ^ (-(2 * a))) U := fun t ht ↦
    ((Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -(2 * a))).analyticOnNhd _ (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, ENNReal.ofReal_lt_one]
      exact abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩))
  have hy₁_an : AnalyticOnNhd ℝ y₁ U := hp_an.mul
    ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a b (2 * b)).comp hu_an fun t ht ↦ by
      rw [Metric.mem_ball, dist_zero_right]; exact quadratic_argument_mem_ball ht)
  have hy₂_an : AnalyticOnNhd ℝ y₂ U :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a (a - b + 1 / 2) (b + 1 / 2)).comp
      (analyticOnNhd_id.pow 2) fun t ht ↦ by
        have ht1 : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_sq, sq_abs] using
          (by nlinarith [abs_nonneg t] : |t| ^ 2 < 1)
  have hD_an : AnalyticOnNhd ℝ (y₁ - y₂) U := hy₁_an.sub hy₂_an
  have h0U : (0 : ℝ) ∈ U := ⟨by norm_num, zero_lt_one⟩
  have hode_D : ∀ t ∈ U, t * (1 - t ^ 2) * deriv (deriv (y₁ - y₂)) t +
      (2 * b - (4 * a - 2 * b + 2) * t ^ 2) * deriv (y₁ - y₂) t -
      4 * a * (a - b + 1 / 2) * t * (y₁ - y₂) t = 0 := fun t ht ↦ by
    have hd1 : deriv (y₁ - y₂) =ᶠ[𝓝 t] fun x ↦ deriv y₁ x - deriv y₂ x := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      exact deriv_sub (hy₁_an x hx).differentiableAt (hy₂_an x hx).differentiableAt
    rw [hd1.deriv_eq, deriv_fun_sub ((hy₁_an.deriv_of_isOpen isOpen_Ioo) t ht).differentiableAt
      ((hy₂_an.deriv_of_isOpen isOpen_Ioo) t ht).differentiableAt, hd1.eq_of_nhds, Pi.sub_apply]
    linear_combination quad_transform_ode_y1 a hb ht - quad_transform_ode_y2 a hb ht
  have hev : (y₁ - y₂) =ᶠ[𝓝 0] 0 := eventuallyEq_zero_of_iteratedDeriv_eq_zero (hD_an 0 h0U)
    (iteratedDeriv_eq_zero_of_ode hb hD_an (by simp [y₁, y₂]) hode_D)
  exact sub_eq_zero.mp (hD_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo
    h0U hev ⟨by linarith, hz1⟩)

private lemma neg_one_pow_mul_ringChoose_neg_real (b : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose (-b) n = (ascPochhammer ℝ n).eval b / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : (-1 : ℝ) ^ n * Ring.choose (-b) n * (n ! : ℝ) = (ascPochhammer ℝ n).eval b :=
      (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℝ) * Ring.choose (-b) (n + 1) =
        Ring.choose (-b) n * (-b - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-b) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℝ) ^ n * (n ! : ℝ) * (-hchoose) + (b + (n : ℝ)) * hprev

private lemma hasSum_one_sub_rpow_neg_real (b : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / (n ! : ℝ) * y ^ n) ((1 - y) ^ (-b)) := by
  have hy_ball : -y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hy
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -b)).hasSum hy_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul y, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-b) n),
    neg_one_pow_mul_ringChoose_neg_real]

private lemma summable_norm_ordinaryHypergeometric_real (a b c : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b c n‖ * r ^ n) := by
  have hmem : r ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a b c).radius :=
    Metric.eball_subset_eball (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ a b c) (by
      rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg hr0]
      exact ENNReal.ofReal_lt_one.mpr hr1)
  refine ((ordinaryHypergeometricSeries ℝ a b c).summable_norm_apply hmem).congr fun n ↦ ?_
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, norm_mul, norm_pow]
  simp_rw [Real.norm_eq_abs, abs_of_nonneg hr0]

/-- Euler–Beta integration formula for `₂F₁(a, b; p; t * u)`:
`(Β(p, q))⁻¹ * ∫ u in 0..1, u^(p - 1) * (1 - u)^(q - 1) * ₂F₁(a, b; p; t * u)`
`= ₂F₁(a, b; p + q; t)` for `0 < p`, `0 < q`, and `|t| < 1`. -/
theorem integral_beta_ordinaryHypergeometric_mul_unit (a b : ℝ) {p q t : ℝ} (hp : 0 < p)
    (hq : 0 < q) (ht : |t| < 1) :
    (ProbabilityTheory.beta p q)⁻¹ *
        ∫ u in (0 : ℝ)..1, u ^ (p - 1) * (1 - u) ^ (q - 1) *
          ordinaryHypergeometric a b p (t * u) =
      ordinaryHypergeometric a b (p + q) t := by
  have hc_norm : Summable (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b p n * t ^ n‖) :=
    (summable_norm_ordinaryHypergeometric_real a b p (abs_nonneg t) ht).congr fun n ↦ by
      simp only [norm_mul, norm_pow, Real.norm_eq_abs]
  have hbeta := hasSum_beta_power_series hp hq hc_norm
    (f := fun u ↦ u ^ (p - 1) * (1 - u) ^ (q - 1) * ordinaryHypergeometric a b p (t * u))
    fun u ⟨hu0, hu1⟩ ↦ by
      have htu : ‖t * u‖ < 1 := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu0]
        exact (mul_le_of_le_one_right (abs_nonneg t) hu1.le).trans_lt ht
      refine ((hasSum_ordinaryHypergeometric a b p htu).mul_left
        (u ^ (p - 1) * (1 - u) ^ (q - 1))).congr_fun fun n ↦ ?_
      simp only [smul_eq_mul, mul_pow]; ring
  have hGp : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  have hGq : Real.Gamma q ≠ 0 := (Real.Gamma_pos_of_pos hq).ne'
  have hGpq : Real.Gamma (p + q) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  refine (hbeta.mul_left (ProbabilityTheory.beta p q)⁻¹).unique
    ((hasSum_ordinaryHypergeometric a b (p + q) (by simpa [Real.norm_eq_abs] using ht)).congr_fun
      fun n ↦ ?_)
  have hGpn : Real.Gamma (p + n) = (ascPochhammer ℝ n).eval p * Real.Gamma p :=
    (div_eq_iff hGp).mp
      (Real.Gamma_add_nat_div_Gamma_eq p fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hGpqn : Real.Gamma (p + q + n) =
      (ascPochhammer ℝ n).eval (p + q) * Real.Gamma (p + q) :=
    (div_eq_iff hGpq).mp
      (Real.Gamma_add_nat_div_Gamma_eq (p + q) fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hpoch_p : (ascPochhammer ℝ n).eval p ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpoch_pq : (ascPochhammer ℝ n).eval (p + q) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩
    linarith [Nat.cast_nonneg (α := ℝ) k]
  simp only [smul_eq_mul, ProbabilityTheory.beta, ordinaryHypergeometricCoefficient]
  rw [show p + (n : ℝ) + q = p + q + n by ring, hGpn, hGpqn]
  field_simp [hGp, hGq, hGpq, hpoch_p, hpoch_pq]

/-- Even binomial combination:
`((1 - q)^(-s) + (1 + q)^(-s)) / 2 = ₂F₁(s/2, (s+1)/2; 1/2; q^2)` for `|q| < 1`. -/
theorem even_one_sub_rpow_add_one_add_rpow (s : ℝ) {q : ℝ} (hq : |q| < 1) :
    ((1 - q) ^ (-s) + (1 + q) ^ (-s)) / 2 =
      ordinaryHypergeometric (s / 2) ((s + 1) / 2) (1 / 2) (q ^ 2) := by
  have h1 := hasSum_one_sub_rpow_neg_real s hq
  have h2 := hasSum_one_sub_rpow_neg_real s (by simpa [abs_neg] using hq : |-q| < 1)
  rw [sub_neg_eq_add] at h2
  have heven : HasSum (fun n : ℕ ↦ if Even n then
      (ascPochhammer ℝ n).eval s / (n ! : ℝ) * q ^ n else 0)
      (1 / 2 * ((1 - q) ^ (-s) + (1 + q) ^ (-s))) :=
    ((h1.add h2).mul_left (1 / 2 : ℝ)).congr_fun fun n ↦ by
      rcases Nat.even_or_odd n with hn | hn
      · simp only [hn, ↓reduceIte]; rw [hn.neg_pow]; ring
      · simp only [Nat.not_even_iff_odd.mpr hn, ↓reduceIte]; rw [hn.neg_pow]; ring
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun m₁ m₂ h ↦ by dsimp only at h; omega
  have heven_sub := (hinj.hasSum_iff (f := fun n : ℕ ↦ if Even n then
      (ascPochhammer ℝ n).eval s / (n ! : ℝ) * q ^ n else 0) fun n hn ↦ by
    have hne : ¬ Even n := by rintro ⟨m, rfl⟩; exact hn ⟨m, by ring⟩
    simp [hne]).mpr heven
  have hsub : HasSum (fun m : ℕ ↦ (ascPochhammer ℝ (2 * m)).eval s / ((2 * m)! : ℝ) *
      (q ^ 2) ^ m) (((1 - q) ^ (-s) + (1 + q) ^ (-s)) / 2) := by
    rw [show (((1 - q) ^ (-s) + (1 + q) ^ (-s)) / 2) =
      1 / 2 * ((1 - q) ^ (-s) + (1 + q) ^ (-s)) by ring]
    refine heven_sub.congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, even_two_mul m, ↓reduceIte, pow_mul]
  have hq2 : ‖q ^ 2‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_sq, sq_abs] using (by nlinarith [abs_nonneg q] : |q| ^ 2 < 1)
  refine hsub.unique ((hasSum_ordinaryHypergeometric (s / 2) ((s + 1) / 2) (1 / 2) hq2).congr_fun
    fun m ↦ ?_)
  have hcoeff : (ascPochhammer ℝ (2 * m)).eval s / ((2 * m)! : ℝ) =
      ordinaryHypergeometricCoefficient (s / 2) ((s + 1) / 2) (1 / 2) m := by
    induction m with
    | zero => simp [ordinaryHypergeometricCoefficient]
    | succ m ih =>
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hhalf : (1 / 2 : ℝ) + (m : ℝ) ≠ 0 := by positivity
      have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have h2m_fac : ((2 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * m).factorial_ne_zero
      have hpoch_half : (ascPochhammer ℝ m).eval (1 / 2 : ℝ) ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hfac2 : ((2 * (m + 1))! : ℝ) =
          (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * ((2 * m)! : ℝ) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hpoch2 : (ascPochhammer ℝ (2 * (m + 1))).eval s =
          (ascPochhammer ℝ (2 * m)).eval s * (s + 2 * (m : ℝ)) * (s + 2 * (m : ℝ) + 1) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, ascPochhammer_succ_eval,
          ascPochhammer_succ_eval]; push_cast; ring
      simp only [ordinaryHypergeometricCoefficient] at ih ⊢
      rw [hfac2, hpoch2, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
        ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        (div_eq_iff h2m_fac).mp ih]
      have h2m2 : (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hm_fac, h2m_fac, hm1, hhalf, hpoch_half, h2m2]; ring
  rw [hcoeff]

/-- Core Beta integral identity for the chord Möbius substitution:
`∫ v in 0..1, v^(α - 1) * (1 - v)^(1 - α) * ((1 - u₀ * √v)^(-3) + (1 + u₀ * √v)^(-3))`
`= 2 * Γ(α) * Γ(2 - α) * (1 - u₀^2)^(-α - 1) * (1 + (2 * α - 1) * u₀^2)`
for `0 < α < 2` and `|u₀| < 1`. -/
theorem chord_mobius_beta_integral {α u₀ : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hu₀ : |u₀| < 1) :
    ∫ v in (0 : ℝ)..1, v ^ (α - 1) * (1 - v) ^ (1 - α) *
        ((1 - u₀ * Real.sqrt v) ^ (-3 : ℝ) + (1 + u₀ * Real.sqrt v) ^ (-3 : ℝ)) =
      2 * Real.Gamma α * Real.Gamma (2 - α) * (1 - u₀ ^ 2) ^ (-α - 1) *
        (1 + (2 * α - 1) * u₀ ^ 2) := by
  have h2α : 0 < 2 - α := by linarith
  have hu2 : |u₀ ^ 2| < 1 := by
    simpa [abs_sq, sq_abs] using (by nlinarith [abs_nonneg u₀] : |u₀| ^ 2 < 1)
  have hpoch3 : ∀ m : ℕ, (ascPochhammer ℝ m).eval (3 : ℝ) / (m ! : ℝ) =
      ((m : ℝ) + 1) * ((m : ℝ) + 2) / 2 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        (div_eq_iff hm_fac).mp ih]
      field_simp [hm1, hm_fac]; ring
  let c : ℕ → ℝ := fun m ↦ 2 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * (u₀ ^ 2) ^ m
  have hc_norm : Summable (fun m : ℕ ↦ ‖c m‖) := by
    let g : ℕ → ℝ := fun m ↦ ‖(ascPochhammer ℝ m).eval (3 : ℝ) / (m ! : ℝ) * (u₀ ^ 2) ^ m‖
    have hg : Summable g := by
      refine (summable_norm_ordinaryHypergeometric_real 3 1 1 (abs_nonneg (u₀ ^ 2)) hu2).congr
        fun m ↦ ?_
      have hm_pos : (0 : ℝ) < m ! := Nat.cast_pos.mpr m.factorial_pos
      simp only [g, Real.norm_eq_abs, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one,
        abs_mul, abs_inv, abs_div, abs_pow, abs_of_pos hm_pos]
      field_simp [hm_pos.ne']
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (hg.mul_left 8)
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hgm : g m = ((m : ℝ) + 1) * ((m : ℝ) + 2) / 2 * (|u₀| ^ 2) ^ m := by
      dsimp only [g]; rw [hpoch3 m, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow,
        abs_of_pos (by positivity : 0 < ((m : ℝ) + 1) * ((m : ℝ) + 2) / 2)]
    rw [hgm]
    simp only [c, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hm1,
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos (by positivity : 0 < 2 * (m : ℝ) + 1)]
    have hlin : 2 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) ≤
        8 * (((m : ℝ) + 1) * ((m : ℝ) + 2) / 2) := by nlinarith
    nlinarith [pow_nonneg (sq_nonneg |u₀|) m]
  have hpt : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      HasSum (fun m : ℕ ↦ (v ^ m * (v ^ (α - 1) * (1 - v) ^ (2 - α - 1))) * c m)
        (v ^ (α - 1) * (1 - v) ^ (1 - α) *
          ((1 - u₀ * Real.sqrt v) ^ (-3 : ℝ) + (1 + u₀ * Real.sqrt v) ^ (-3 : ℝ))) :=
    fun v ⟨hv0, hv1⟩ ↦ by
      set q := u₀ * Real.sqrt v
      have hq_abs : |q| < 1 := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]
        exact (mul_le_of_le_one_right (abs_nonneg u₀)
          (by simpa using Real.sqrt_lt_sqrt hv0.le hv1 : Real.sqrt v < 1).le).trans_lt hu₀
      have h1q : 0 < 1 - q := by linarith [(abs_lt.mp hq_abs).2]
      have h1pq : 0 < 1 + q := by linarith [(abs_lt.mp hq_abs).1]
      have hq2_abs : |q ^ 2| < 1 := by
        simpa [abs_sq, sq_abs] using (by nlinarith [abs_nonneg q] : |q| ^ 2 < 1)
      have h1q2 : 0 < 1 - q ^ 2 := by linarith [(abs_lt.mp hq2_abs).2]
      have hpow_alg : (1 - q) ^ (-3 : ℝ) + (1 + q) ^ (-3 : ℝ) =
          (2 + 6 * q ^ 2) * (1 - q ^ 2) ^ (-3 : ℝ) := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1q.le,
          Real.rpow_neg h1pq.le, Real.rpow_neg h1q2.le, Real.rpow_natCast, Real.rpow_natCast,
          Real.rpow_natCast, show (1 - q ^ 2) ^ 3 = (1 - q) ^ 3 * (1 + q) ^ 3 by ring]
        field_simp [pow_ne_zero 3 h1q.ne', pow_ne_zero 3 h1pq.ne']; ring
      have hq2_eq : q ^ 2 = u₀ ^ 2 * v := by dsimp only [q]; rw [mul_pow, Real.sq_sqrt hv0.le]
      have hsum0 := hasSum_one_sub_rpow_neg_real 3 (by rwa [hq2_eq] at hq2_abs)
      have hsum1 : HasSum (fun m : ℕ ↦ ((m : ℝ) + 1) * ((m : ℝ) + 2) * (u₀ ^ 2 * v) ^ m)
          (2 * (1 - u₀ ^ 2 * v) ^ (-3 : ℝ)) :=
        (hsum0.mul_left 2).congr_fun fun m ↦ by rw [hpoch3 m]; ring
      have hsum2 : HasSum (fun k : ℕ ↦ if k = 0 then 0 else
            3 * (k : ℝ) * ((k : ℝ) + 1) * (u₀ ^ 2 * v) ^ k)
          (6 * (u₀ ^ 2 * v) * (1 - u₀ ^ 2 * v) ^ (-3 : ℝ)) := by
        rw [← hasSum_nat_add_iff' 1]
        simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, sub_zero,
          Nat.add_one_ne_zero]
        refine (hsum0.mul_left (6 * (u₀ ^ 2 * v))).congr_fun fun m ↦ ?_
        rw [hpoch3 m]; simp only [Nat.cast_add, Nat.cast_one, pow_succ]; ring
      have hsum_comb : HasSum (fun m : ℕ ↦ c m * v ^ m)
          ((1 - q) ^ (-3 : ℝ) + (1 + q) ^ (-3 : ℝ)) := by
        rw [hpow_alg, hq2_eq, show (2 + 6 * (u₀ ^ 2 * v)) * (1 - u₀ ^ 2 * v) ^ (-3 : ℝ) =
            2 * (1 - u₀ ^ 2 * v) ^ (-3 : ℝ) +
              6 * (u₀ ^ 2 * v) * (1 - u₀ ^ 2 * v) ^ (-3 : ℝ) by ring]
        refine (hsum1.add hsum2).congr_fun fun m ↦ ?_
        cases m with
        | zero => simp [c]
        | succ k =>
          simp only [c, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one, mul_pow]; ring
      refine (hsum_comb.mul_left (v ^ (α - 1) * (1 - v) ^ (1 - α))).congr_fun fun m ↦ ?_
      rw [show (2 - α - 1 : ℝ) = 1 - α by ring]; ring
  have hbeta := hasSum_beta_power_series hα0 h2α hc_norm hpt
  have hGa : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
  have hsum_a := hasSum_one_sub_rpow_neg_real α hu2
  have hsum_a1 : HasSum (fun m : ℕ ↦ 2 * (m : ℝ) * ((ascPochhammer ℝ m).eval α / (m ! : ℝ) *
      (u₀ ^ 2) ^ m)) (2 * α * u₀ ^ 2 * (1 - u₀ ^ 2) ^ (-(α + 1))) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, mul_zero, zero_mul,
      sub_zero]
    refine ((hasSum_one_sub_rpow_neg_real (α + 1) hu2).mul_left (2 * α * u₀ ^ 2)).congr_fun
      fun m ↦ ?_
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [← eval_ascPochhammer_succ_left_real m α, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, pow_succ]; field_simp [hm1]
  have hsum_rhs := (hsum_a.add hsum_a1).mul_left (2 * Real.Gamma α * Real.Gamma (2 - α))
  have h1u0 : 0 < 1 - u₀ ^ 2 := by linarith [(abs_lt.mp hu2).2]
  have hrhs_eq : 2 * Real.Gamma α * Real.Gamma (2 - α) *
      ((1 - u₀ ^ 2) ^ (-α) + 2 * α * u₀ ^ 2 * (1 - u₀ ^ 2) ^ (-(α + 1))) =
      2 * Real.Gamma α * Real.Gamma (2 - α) * (1 - u₀ ^ 2) ^ (-α - 1) *
        (1 + (2 * α - 1) * u₀ ^ 2) := by
    have hpow : (1 - u₀ ^ 2) ^ (-α) = (1 - u₀ ^ 2) * (1 - u₀ ^ 2) ^ (-α - 1) := by
      nth_rw 2 [← Real.rpow_one (1 - u₀ ^ 2)]; rw [← Real.rpow_add h1u0]; congr 1; ring
    rw [show -(α + 1) = -α - 1 by ring, hpow]; ring
  rw [hrhs_eq] at hsum_rhs
  refine hbeta.unique (hsum_rhs.congr_fun fun m ↦ ?_)
  have hGam : Real.Gamma (α + m) = (ascPochhammer ℝ m).eval α * Real.Gamma α :=
    (div_eq_iff hGa).mp
      (Real.Gamma_add_nat_div_Gamma_eq α fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hGm2 : Real.Gamma (α + m + (2 - α)) = ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) := by
    rw [show α + (m : ℝ) + (2 - α) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial, Nat.factorial_succ, Nat.cast_mul]
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  simp only [c, smul_eq_mul, ProbabilityTheory.beta]
  rw [hGam, hGm2, Nat.cast_add, Nat.cast_one]
  field_simp [hm1, Nat.cast_ne_zero.mpr m.factorial_ne_zero]; ring
where
  eval_ascPochhammer_succ_left_real (n : ℕ) (a : ℝ) :
      a * (ascPochhammer ℝ n).eval (a + 1) = (ascPochhammer ℝ (n + 1)).eval a := by
    have h1 : (Polynomial.X + 1 : Polynomial ℝ) =
        (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℝ) := by simp
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1,
      ascPochhammer_eval_comp]; simp

end Papers.arxiv_2608_11813
