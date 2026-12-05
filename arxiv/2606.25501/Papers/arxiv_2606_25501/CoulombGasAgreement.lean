module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "An RDT based approach to
   large deviations of Wishart and Wigner matrices spectral edges", arXiv:2606.25501,
   https://arxiv.org/abs/2606.25501v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25501.RateFunctions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import TauCeti.Analysis.SpecialFunctions.Integrals.SqrtQuadratic
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytic Agreement of RDT and Coulomb Gas Spectral-Edge Rate Functions

Under standard Lean axioms, this module formalizes the exact analytic agreements between the
Random Duality Theory (RDT) spectral-edge rate functions (`zetaWishartMax`, `zetaWishartMin`,
`zetaWignerMax`) and the statistical-physics Coulomb gas rate functions of Majumdar–Vergassola
(2009) and Katzav–Perez-Castillo (2010), together with the printed-kernel discrepancy
counterexample and Wigner lower-edge negation symmetry.

## Main declarations

* Wishart upper spectral edge: `Papers.arxiv_2606_25501.mpLowerEdge`,
  `Papers.arxiv_2606_25501.mpUpperEdge`, `Papers.arxiv_2606_25501.wishartMaxCoulombIntegral`,
  `Papers.arxiv_2606_25501.phiWishartMaxCoulomb`,
  `Papers.arxiv_2606_25501.wishartMaxCoulombIntegralPrinted`,
  `Papers.arxiv_2606_25501.phiWishartMaxCoulombPrinted`,
  `Papers.arxiv_2606_25501.intervalIntegrable_wishartMaxCoulombIntegral`,
  `Papers.arxiv_2606_25501.phiWishartMaxCoulomb_eq_zetaWishartMax`,
  `Papers.arxiv_2606_25501.zetaWishartMax_lt_phiWishartMaxCoulombPrinted`,
  `Papers.arxiv_2606_25501.counterexample_eq_agr1_printed_kernel`,
  `Papers.arxiv_2606_25501.table1_wishartMax_agreement`.
* Wishart lower spectral edge: `Papers.arxiv_2606_25501.phiWishartMinCoulomb`,
  `Papers.arxiv_2606_25501.phiWishartMinCoulomb_eq_zetaWishartMin`,
  `Papers.arxiv_2606_25501.table2_wishartMin_agreement`.
* Wigner upper and lower spectral edges: `Papers.arxiv_2606_25501.hypergeom3F2WignerTerm`,
  `Papers.arxiv_2606_25501.hypergeom3F2Wigner`, `Papers.arxiv_2606_25501.phiWignerMaxCoulomb`,
  `Papers.arxiv_2606_25501.phiWignerMinCoulomb`, `Papers.arxiv_2606_25501.zetaWignerMin`,
  `Papers.arxiv_2606_25501.summable_hypergeom3F2Wigner`,
  `Papers.arxiv_2606_25501.hypergeom3F2Wigner_eq_closed`,
  `Papers.arxiv_2606_25501.phiWignerMaxCoulomb_eq_zetaWignerMax`,
  `Papers.arxiv_2606_25501.phiWignerMinCoulomb_eq_zetaWignerMin`,
  `Papers.arxiv_2606_25501.wigner_coulomb_witness_two`.

## Source correspondence

* Stojnic, M. (2026), *An RDT based approach to large deviations of Wishart and Wigner matrices
  spectral edges*, `arXiv:2606.25501`:
  - Section 2.3.1, `(eq:agr1)`, Table 1:
    `phiWishartMaxCoulomb_eq_zetaWishartMax`, `counterexample_eq_agr1_printed_kernel`,
    `table1_wishartMax_agreement`.
  - Section 2.3.2, `(eq:minagr1)`, Table 2:
    `phiWishartMinCoulomb_eq_zetaWishartMin`, `table2_wishartMin_agreement`.
  - Section 3.2.1, `(eq:wigagr1)`, Figure 2, Table 3:
    `hypergeom3F2Wigner_eq_closed`, `phiWignerMaxCoulomb_eq_zetaWignerMax`,
    `phiWignerMinCoulomb_eq_zetaWignerMin`.

## Formalization Notes

* Equation `(eq:agr1)` prints the Marchenko–Pastur density denominator as `2 \pi x` (using the
  shifted exterior variable `x = u^2 - (\sqrt{\alpha} + 1)^2`) instead of the integration variable
  `2 \pi x'`. With the printed `2 \pi x` kernel (`phiWishartMaxCoulombPrinted`), the resulting
  value strictly exceeds `zetaWishartMax` whenever `\sqrt{2}(\sqrt{\alpha} + 1) < u`, e.g., at
  `\alpha = 4, u = 5` and `u = 6` (`zetaWishartMax_lt_phiWishartMaxCoulombPrinted`,
  `counterexample_eq_agr1_printed_kernel`).
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2606_25501

/-! ### 1. Wishart upper spectral edge: Majumdar–Vergassola Coulomb gas integral -/

section WishartMaxCoulomb

/-- Lower endpoint `(√α - 1) ^ 2` of the Marchenko–Pastur bulk spectrum. -/
@[expose] def mpLowerEdge (α : ℝ) : ℝ := (√α - 1) ^ 2

/-- Definitional unfolding of `mpLowerEdge`. -/
theorem mpLowerEdge_def (α : ℝ) : mpLowerEdge α = (√α - 1) ^ 2 := rfl

/-- Upper endpoint `(√α + 1) ^ 2` of the Marchenko–Pastur bulk spectrum. -/
@[expose] def mpUpperEdge (α : ℝ) : ℝ := (√α + 1) ^ 2

/-- Definitional unfolding of `mpUpperEdge`. -/
theorem mpUpperEdge_def (α : ℝ) : mpUpperEdge α = (√α + 1) ^ 2 := rfl

/-- Majumdar–Vergassola Coulomb gas integral `I_Φ` using the true Marchenko–Pastur kernel
`1 / (2 * π * x')`. -/
@[expose] def wishartMaxCoulombIntegral (α u : ℝ) : ℝ :=
  let b := mpUpperEdge α
  let a := mpLowerEdge α
  let x := u ^ 2 - b
  ∫ x' in a..b,
    Real.log ((x + b - x') / (b - x')) * (√((b - x') * (x' - a)) / (2 * π * x'))

/-- Definitional unfolding of `wishartMaxCoulombIntegral`. -/
theorem wishartMaxCoulombIntegral_def (α u : ℝ) :
    wishartMaxCoulombIntegral α u =
      let b := mpUpperEdge α
      let a := mpLowerEdge α
      let x := u ^ 2 - b
      ∫ x' in a..b,
        Real.log ((x + b - x') / (b - x')) * (√((b - x') * (x' - a)) / (2 * π * x')) := rfl

/-- Majumdar–Vergassola Wishart upper-edge Coulomb gas rate function `Φ_u` with the true
`2 * π * x'` kernel. -/
@[expose] def phiWishartMaxCoulomb (α u : ℝ) : ℝ :=
  let b := mpUpperEdge α
  let x := u ^ 2 - b
  x / 2 - ((α - 1) / 2) * Real.log ((x + b) / b) - wishartMaxCoulombIntegral α u

/-- Definitional unfolding of `phiWishartMaxCoulomb`. -/
theorem phiWishartMaxCoulomb_def (α u : ℝ) :
    phiWishartMaxCoulomb α u =
      let b := mpUpperEdge α
      let x := u ^ 2 - b
      x / 2 - ((α - 1) / 2) * Real.log ((x + b) / b) - wishartMaxCoulombIntegral α u := rfl

/-- Literal printed Majumdar–Vergassola Coulomb gas integral with `2 * π * x` in the
denominator. -/
@[expose] def wishartMaxCoulombIntegralPrinted (α u : ℝ) : ℝ :=
  let b := mpUpperEdge α
  let a := mpLowerEdge α
  let x := u ^ 2 - b
  ∫ x' in a..b,
    Real.log ((x + b - x') / (b - x')) * (√((b - x') * (x' - a)) / (2 * π * x))

/-- Definitional unfolding of `wishartMaxCoulombIntegralPrinted`. -/
theorem wishartMaxCoulombIntegralPrinted_def (α u : ℝ) :
    wishartMaxCoulombIntegralPrinted α u =
      let b := mpUpperEdge α
      let a := mpLowerEdge α
      let x := u ^ 2 - b
      ∫ x' in a..b,
        Real.log ((x + b - x') / (b - x')) * (√((b - x') * (x' - a)) / (2 * π * x)) := rfl

/-- Literal printed Wishart upper-edge Coulomb gas rate function `Φ_u` with `2 * π * x` in the
denominator. -/
@[expose] def phiWishartMaxCoulombPrinted (α u : ℝ) : ℝ :=
  let b := mpUpperEdge α
  let x := u ^ 2 - b
  x / 2 - ((α - 1) / 2) * Real.log ((x + b) / b) - wishartMaxCoulombIntegralPrinted α u

/-- Definitional unfolding of `phiWishartMaxCoulombPrinted`. -/
theorem phiWishartMaxCoulombPrinted_def (α u : ℝ) :
    phiWishartMaxCoulombPrinted α u =
      let b := mpUpperEdge α
      let x := u ^ 2 - b
      x / 2 - ((α - 1) / 2) * Real.log ((x + b) / b) -
        wishartMaxCoulombIntegralPrinted α u := rfl

private lemma mpEdges_props {α : ℝ} (hα : 1 ≤ α) :
    0 ≤ mpLowerEdge α ∧ mpLowerEdge α < mpUpperEdge α ∧
      (mpLowerEdge α + mpUpperEdge α) / 2 = α + 1 ∧
      √(mpLowerEdge α * mpUpperEdge α) = α - 1 := by
  have hsqrt : 1 ≤ √α := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hα
  have hsq : √α ^ 2 = α := Real.sq_sqrt (by linarith)
  rw [mpLowerEdge_def, mpUpperEdge_def]
  refine ⟨sq_nonneg _, by nlinarith, by linear_combination hsq, ?_⟩
  have hprod : (√α - 1) ^ 2 * (√α + 1) ^ 2 = (α - 1) ^ 2 := by
    calc (√α - 1) ^ 2 * (√α + 1) ^ 2 = (√α ^ 2 - 1) ^ 2 := by ring
      _ = (α - 1) ^ 2 := by rw [hsq]
  rw [hprod, Real.sqrt_sq (by linarith)]

private lemma real_log_one_add_le_two_sqrt {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ 2 * √t := by
  have hpos : 0 < √(1 + t) := Real.sqrt_pos.mpr (by linarith)
  have hlog : Real.log (√(1 + t)) ≤ √(1 + t) - 1 := Real.log_le_sub_one_of_pos hpos
  have hsq : Real.log (1 + t) = 2 * Real.log (√(1 + t)) := by
    nth_rw 1 [← Real.sq_sqrt (by linarith : 0 ≤ 1 + t)]
    rw [Real.log_pow]
    norm_num
  have hsqrt : √(1 + t) ≤ 1 + √t := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sqrt_nonneg t, Real.sq_sqrt ht]
  linarith

private def wishartMaxIntegrand (α u x' : ℝ) : ℝ :=
  Real.log ((u ^ 2 - x') / (mpUpperEdge α - x')) *
    (√((mpUpperEdge α - x') * (x' - mpLowerEdge α)) / (2 * π * x'))

private lemma wishartMaxIntegrand_eq (α u x' : ℝ) :
    let b := mpUpperEdge α
    let a := mpLowerEdge α
    let x := u ^ 2 - b
    Real.log ((x + b - x') / (b - x')) * (√((b - x') * (x' - a)) / (2 * π * x')) =
      wishartMaxIntegrand α u x' := by
  simp only [wishartMaxIntegrand, sub_add_cancel]

private lemma wishartMaxIntegrand_nonneg_and_le {α u x' : ℝ} (hα : 1 ≤ α) (hu : √α + 1 ≤ u)
    (hx' : x' ∈ Set.Ioo (mpLowerEdge α) (mpUpperEdge α)) :
    0 ≤ wishartMaxIntegrand α u x' ∧
      wishartMaxIntegrand α u x' ≤ (√(u ^ 2 - mpUpperEdge α) / π) * x' ^ (-1 / 2 : ℝ) := by
  let a := mpLowerEdge α
  let b := mpUpperEdge α
  obtain ⟨ha, _, _, _⟩ := mpEdges_props hα
  have hx'0 : 0 < x' := lt_of_le_of_lt ha hx'.1
  have hbx' : 0 < b - x' := sub_pos.mpr hx'.2
  have hub : b ≤ u ^ 2 := by dsimp [b]; rw [mpUpperEdge_def]; nlinarith [Real.sqrt_nonneg α]
  have hx_nn : 0 ≤ u ^ 2 - b := sub_nonneg.mpr hub
  have harg : (u ^ 2 - x') / (b - x') = 1 + (u ^ 2 - b) / (b - x') := by
    field_simp [hbx'.ne']; ring
  have hlog_nn : 0 ≤ Real.log ((u ^ 2 - x') / (b - x')) := by
    rw [harg]; exact Real.log_nonneg (by linarith [div_nonneg hx_nn hbx'.le])
  have hlog_le : Real.log ((u ^ 2 - x') / (b - x')) ≤ 2 * √(u ^ 2 - b) / √(b - x') := by
    rw [harg]
    refine (real_log_one_add_le_two_sqrt (div_nonneg hx_nn hbx'.le)).trans_eq ?_
    rw [Real.sqrt_div hx_nn]; ring
  have hsqrt_prod : √((b - x') * (x' - a)) = √(b - x') * √(x' - a) :=
    Real.sqrt_mul hbx'.le _
  have hker_nn : 0 ≤ √((b - x') * (x' - a)) / (2 * π * x') := by positivity
  refine ⟨mul_nonneg hlog_nn hker_nn, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hlog_le hker_nn
  have hsqrt_bx_ne : √(b - x') ≠ 0 := (Real.sqrt_pos.mpr hbx').ne'
  have hsqrt_x'a_le : √(x' - a) ≤ √x' := Real.sqrt_le_sqrt (by linarith)
  have hinv_rpow : √x' / x' = x' ^ (-1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num,
      Real.rpow_sub hx'0, Real.rpow_one]
  calc wishartMaxIntegrand α u x'
      ≤ (2 * √(u ^ 2 - b) / √(b - x')) * (√((b - x') * (x' - a)) / (2 * π * x')) := hmul
    _ = (√(u ^ 2 - b) / π) * (√(x' - a) / x') := by
        rw [hsqrt_prod]; field_simp [hsqrt_bx_ne, Real.pi_pos.ne', hx'0.ne']
    _ ≤ (√(u ^ 2 - b) / π) * (√x' / x') := by gcongr
    _ = (√(u ^ 2 - b) / π) * x' ^ (-1 / 2 : ℝ) := by rw [hinv_rpow]

private lemma integrableOn_wishartMaxIntegrand {α u : ℝ} (hα : 1 ≤ α) (hu : √α + 1 ≤ u) :
    IntegrableOn (wishartMaxIntegrand α u) (Set.Ioo (mpLowerEdge α) (mpUpperEdge α)) volume := by
  let a := mpLowerEdge α
  let b := mpUpperEdge α
  obtain ⟨_, hab, _, _⟩ := mpEdges_props hα
  have hrpow : IntervalIntegrable (fun x' : ℝ ↦ (√(u ^ 2 - b) / π) * x' ^ (-1 / 2 : ℝ))
      volume a b :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le] at hrpow
  refine hrpow.mono' ?_ ?_
  · have hmeas : Measurable (wishartMaxIntegrand α u) :=
      (Real.measurable_log.comp ((measurable_const.sub measurable_id).div
        (measurable_const.sub measurable_id))).mul
        ((Real.continuous_sqrt.measurable.comp ((measurable_const.sub measurable_id).mul
          (measurable_id.sub measurable_const))).div (measurable_const.mul measurable_id))
    exact hmeas.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x' hx'
    obtain ⟨h0, hle⟩ := wishartMaxIntegrand_nonneg_and_le hα hu hx'
    rw [Real.norm_of_nonneg h0]
    exact hle

/-- Integrability of the Majumdar–Vergassola integrand on `[mpLowerEdge α, mpUpperEdge α]`
for `1 ≤ α` and `√α + 1 ≤ u`. -/
theorem intervalIntegrable_wishartMaxCoulombIntegral {α u : ℝ} (hα : 1 ≤ α)
    (hu : √α + 1 ≤ u) :
    let b := mpUpperEdge α
    let a := mpLowerEdge α
    let x := u ^ 2 - b
    IntervalIntegrable
      (fun x' ↦ Real.log ((x + b - x') / (b - x')) * (√((b - x') * (x' - a)) / (2 * π * x')))
      volume a b := by
  obtain ⟨_, hab, _, _⟩ := mpEdges_props hα
  simp_rw [wishartMaxIntegrand_eq]
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr
    (integrableOn_wishartMaxIntegrand hα hu)

private lemma wishartMaxCoulombIntegral_eq_Ioo (α u : ℝ) (hα : 1 ≤ α) :
    wishartMaxCoulombIntegral α u =
      ∫ x' in Set.Ioo (mpLowerEdge α) (mpUpperEdge α), wishartMaxIntegrand α u x' := by
  obtain ⟨_, hab, _, _⟩ := mpEdges_props hα
  rw [wishartMaxCoulombIntegral_def]
  simp_rw [wishartMaxIntegrand_eq]
  rw [intervalIntegral.integral_of_le hab.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private lemma wishartMaxCoulombIntegral_at_edge {α : ℝ} (hα : 1 ≤ α) :
    wishartMaxCoulombIntegral α (√α + 1) = 0 := by
  rw [wishartMaxCoulombIntegral_eq_Ioo _ _ hα]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x' hx' ↦ ?_
  have hbx' : mpUpperEdge α - x' ≠ 0 := (sub_pos.mpr hx'.2).ne'
  have hu : (√α + 1) ^ 2 = mpUpperEdge α := (mpUpperEdge_def α).symm
  simp [wishartMaxIntegrand, hu, div_self hbx']

private lemma tendsto_wishartMaxCoulombIntegral_at_edge {α : ℝ} (hα : 1 ≤ α) :
    Tendsto (wishartMaxCoulombIntegral α) (𝓝[≥] (√α + 1)) (𝓝 0) := by
  let a := mpLowerEdge α
  let b := mpUpperEdge α
  obtain ⟨_, hab, _, _⟩ := mpEdges_props hα
  let I₀ : ℝ := ∫ x' in Set.Ioo a b, x' ^ (-1 / 2 : ℝ)
  have hrpow : IntegrableOn (fun x' : ℝ ↦ x' ^ (-1 / 2 : ℝ)) (Set.Ioo a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2))
  have hbound : ∀ u ∈ Set.Ici (√α + 1),
      0 ≤ wishartMaxCoulombIntegral α u ∧
        wishartMaxCoulombIntegral α u ≤ (√(u ^ 2 - b) / π) * I₀ := by
    intro u hu
    rw [wishartMaxCoulombIntegral_eq_Ioo _ _ hα]
    refine ⟨setIntegral_nonneg measurableSet_Ioo fun x' hx' ↦
        (wishartMaxIntegrand_nonneg_and_le hα hu hx').1, ?_⟩
    calc ∫ x' in Set.Ioo a b, wishartMaxIntegrand α u x'
        ≤ ∫ x' in Set.Ioo a b, (√(u ^ 2 - b) / π) * x' ^ (-1 / 2 : ℝ) := by
          refine setIntegral_mono_on (integrableOn_wishartMaxIntegrand hα hu) (hrpow.const_mul _)
            measurableSet_Ioo fun x' hx' ↦ (wishartMaxIntegrand_nonneg_and_le hα hu hx').2
      _ = (√(u ^ 2 - b) / π) * I₀ := integral_const_mul _ _
  have hlim : Tendsto (fun u : ℝ ↦ (√(u ^ 2 - b) / π) * I₀) (𝓝[≥] (√α + 1)) (𝓝 0) := by
    have h0 : (√((√α + 1) ^ 2 - b) / π) * I₀ = 0 := by
      dsimp [b]; rw [mpUpperEdge_def, sub_self, Real.sqrt_zero, zero_div, zero_mul]
    rw [← h0]
    exact (by fun_prop : Continuous fun u : ℝ ↦ (√(u ^ 2 - b) / π) * I₀).continuousWithinAt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (eventually_mem_nhdsWithin.mono fun u hu ↦ (hbound u hu).1)
    (eventually_mem_nhdsWithin.mono fun u hu ↦ (hbound u hu).2)

private lemma integral_wishartMax_deriv_kernel {α u : ℝ} (hα : 1 ≤ α) (hu : √α + 1 < u) :
    ∫ x' in mpLowerEdge α..mpUpperEdge α,
        (2 * u / (u ^ 2 - x')) *
          (√((mpUpperEdge α - x') * (x' - mpLowerEdge α)) / (2 * π * x')) =
      (u ^ 2 - α + 1 - √((u ^ 2 - mpUpperEdge α) * (u ^ 2 - mpLowerEdge α))) / u := by
  let a := mpLowerEdge α
  let b := mpUpperEdge α
  obtain ⟨ha, hab, hsum, hprod⟩ := mpEdges_props hα
  have hu_pos : 0 < u := by linarith [Real.sqrt_nonneg α]
  have hb_lt : b < u ^ 2 := by dsimp [b]; rw [mpUpperEdge_def]; nlinarith [Real.sqrt_nonneg α]
  have hcongr : ∀ x' ∈ Set.uIcc a b,
      (2 * u / (u ^ 2 - x')) * (√((b - x') * (x' - a)) / (2 * π * x')) =
        (1 / (π * u)) *
          (√((x' - a) * (b - x')) / x' + √((x' - a) * (b - x')) / (u ^ 2 - x')) := by
    intro x' hx'
    rw [uIcc_of_le hab.le] at hx'
    have hcomm : (b - x') * (x' - a) = (x' - a) * (b - x') := mul_comm _ _
    rcases eq_or_lt_of_le hx'.1 with rfl | hx'_gt
    · simp [a, b]
    rcases eq_or_lt_of_le hx'.2 with rfl | hx'_lt
    · simp [b]
    have hx'0 : x' ≠ 0 := (lt_of_le_of_lt ha hx'_gt).ne'
    have hux' : u ^ 2 - x' ≠ 0 := by linarith
    rw [hcomm]
    field_simp [hu_pos.ne', Real.pi_pos.ne', hx'0, hux']
    ring
  have hint1 : IntervalIntegrable (fun x' ↦ √((x' - a) * (b - x')) / x') volume a b :=
    TauCeti.intervalIntegrable_sqrt_mul_sub_mul_sub_div ha (ha.trans hab.le)
  have hint2 : IntervalIntegrable (fun x' ↦ √((x' - a) * (b - x')) / (u ^ 2 - x')) volume a b := by
    have hcomp := (TauCeti.intervalIntegrable_sqrt_mul_sub_mul_sub_div
      (by linarith : 0 ≤ u ^ 2 - b) (by linarith : 0 ≤ u ^ 2 - a)).comp_sub_left (u ^ 2)
    rw [sub_sub_cancel, sub_sub_cancel] at hcomp
    refine hcomp.symm.congr fun x' _ ↦ ?_
    have halg : (u ^ 2 - x' - (u ^ 2 - b)) * (u ^ 2 - a - (u ^ 2 - x')) =
        (x' - a) * (b - x') := by ring
    simp only [halg]
  have hI1 : ∫ x' in a..b, √((x' - a) * (b - x')) / x' = 2 * π := by
    rw [TauCeti.integral_sqrt_mul_sub_mul_sub_div ha hab.le, hsum, hprod]; ring
  have hI2 : ∫ x' in a..b, √((x' - a) * (b - x')) / (u ^ 2 - x') =
      π * (u ^ 2 - α - 1 - √((u ^ 2 - b) * (u ^ 2 - a))) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun y ↦ √((y - (u ^ 2 - b)) * ((u ^ 2 - a) - y)) / y) (u ^ 2) (a := a) (b := b)
    have heq : (fun x' ↦ √((x' - a) * (b - x')) / (u ^ 2 - x')) =
        (fun x' ↦ √((u ^ 2 - x' - (u ^ 2 - b)) * ((u ^ 2 - a) - (u ^ 2 - x'))) / (u ^ 2 - x')) := by
      ext x'; congr 2; ring
    rw [heq, hsub, TauCeti.integral_sqrt_mul_sub_mul_sub_div (by linarith) (by linarith)]
    have hhalf : ((u ^ 2 - b) + (u ^ 2 - a)) / 2 = u ^ 2 - (α + 1) := by linarith [hsum]
    rw [hhalf]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hint1 hint2, hI1, hI2]
  field_simp [Real.pi_pos.ne', hu_pos.ne']
  ring

private lemma hasDerivAt_phiWishartMaxCoulomb {α u₀ : ℝ} (hα : 1 ≤ α) (hu₀ : √α + 1 < u₀) :
    HasDerivAt (phiWishartMaxCoulomb α) (hatC3WishartMax α u₀) u₀ := by
  let a := mpLowerEdge α
  let b := mpUpperEdge α
  obtain ⟨ha, hab, _, _⟩ := mpEdges_props hα
  have hu₀_pos : 0 < u₀ := by linarith [Real.sqrt_nonneg α]
  have hb_pos : 0 < b := lt_of_le_of_lt ha hab
  let r : ℝ := (u₀ - (√α + 1)) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let uMin : ℝ := (u₀ + (√α + 1)) / 2
  let uMax : ℝ := u₀ + r
  have huMin : √α + 1 < uMin := by dsimp [uMin]; linarith
  have hb_lt_uMin : b < uMin ^ 2 := by
    dsimp [b]; rw [mpUpperEdge_def]; nlinarith [Real.sqrt_nonneg α]
  let F : ℝ → ℝ → ℝ := wishartMaxIntegrand α
  let F' : ℝ → ℝ → ℝ := fun u x' ↦
    (2 * u / (u ^ 2 - x')) * (√((b - x') * (x' - a)) / (2 * π * x'))
  let C : ℝ := uMax / (π * (uMin ^ 2 - b))
  have hC_nn : 0 ≤ C := by positivity
  let bound : ℝ → ℝ := fun x' ↦ C * (√((x' - a) * (b - x')) / x')
  have hbound_int : Integrable bound (volume.restrict (Set.Ioo a b)) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      (TauCeti.intervalIntegrable_sqrt_mul_sub_mul_sub_div ha (ha.trans hab.le))).const_mul C
  have h_ball_gt : ∀ u ∈ Metric.ball u₀ r, √α + 1 < u := fun u hu ↦ by
    have hdist : |u - u₀| < r := by simpa [Real.dist_eq] using hu
    dsimp [r] at hdist
    linarith [(abs_lt.mp hdist).1]
  have hF_meas : ∀ᶠ u in 𝓝 u₀, AEStronglyMeasurable (F u) (volume.restrict (Set.Ioo a b)) := by
    filter_upwards [Metric.ball_mem_nhds u₀ hr] with u hu
    have hcont : ContinuousOn (F u) (Set.Ioo a b) := by
      have hub : b < u ^ 2 := by
        have := h_ball_gt u hu
        dsimp [b]; rw [mpUpperEdge_def]; nlinarith [Real.sqrt_nonneg α]
      refine ContinuousOn.mul (ContinuousOn.log (ContinuousOn.div (by fun_prop) (by fun_prop)
        (fun x' hx' ↦ (sub_pos.mpr hx'.2).ne')) (fun x' hx' ↦ ?_)) ?_
      · exact (div_pos (by linarith [hx'.2]) (sub_pos.mpr hx'.2)).ne'
      · exact ContinuousOn.div (by fun_prop) (by fun_prop)
          (fun x' hx' ↦ by have : 0 < x' := lt_of_le_of_lt ha hx'.1; positivity)
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have hF'_meas : AEStronglyMeasurable (F' u₀) (volume.restrict (Set.Ioo a b)) := by
    have hub : b < u₀ ^ 2 := by dsimp [b]; rw [mpUpperEdge_def]; nlinarith [Real.sqrt_nonneg α]
    have hcont : ContinuousOn (F' u₀) (Set.Ioo a b) :=
      ContinuousOn.mul
        (ContinuousOn.div (by fun_prop) (by fun_prop) (fun x' hx' ↦ by linarith [hx'.2]))
        (ContinuousOn.div (by fun_prop) (by fun_prop)
          (fun x' hx' ↦ by have : 0 < x' := lt_of_le_of_lt ha hx'.1; positivity))
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have h_bound : ∀ᵐ x' ∂volume.restrict (Set.Ioo a b),
      ∀ u ∈ Metric.ball u₀ r, ‖F' u x'‖ ≤ bound x' := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x' hx' u hu
    have hdist : |u - u₀| < r := by simpa [Real.dist_eq] using hu
    dsimp [uMin, uMax, r] at hdist ⊢
    have hu_lo : uMin < u := by dsimp [uMin]; linarith [(abs_lt.mp hdist).1]
    have hu_hi : u < uMax := by dsimp [uMax, r]; linarith [(abs_lt.mp hdist).2]
    have hu_pos : 0 < u := lt_trans (by linarith [Real.sqrt_nonneg α]) huMin |>.trans hu_lo
    have hden_lo : 0 < uMin ^ 2 - b := sub_pos.mpr hb_lt_uMin
    have hu_sq : uMin ^ 2 ≤ u ^ 2 := by
      have : 0 ≤ uMin := by linarith [Real.sqrt_nonneg α]
      nlinarith
    have hden_le : uMin ^ 2 - b ≤ u ^ 2 - x' := by linarith [hx'.2]
    have hx'0 : 0 < x' := lt_of_le_of_lt ha hx'.1
    have hF'_nn : 0 ≤ F' u x' := by
      have : 0 < u ^ 2 - x' := lt_of_lt_of_le hden_lo hden_le
      positivity
    rw [abs_of_nonneg hF'_nn]
    have hcomm : √((b - x') * (x' - a)) = √((x' - a) * (b - x')) := by rw [mul_comm]
    calc F' u x'
        = (u / (π * (u ^ 2 - x'))) * (√((x' - a) * (b - x')) / x') := by
          simp only [F', hcomm]
          field_simp [Real.pi_pos.ne', hx'0.ne', (lt_of_lt_of_le hden_lo hden_le).ne']
      _ ≤ (uMax / (π * (uMin ^ 2 - b))) * (√((x' - a) * (b - x')) / x') := by gcongr
  have h_diff : ∀ᵐ x' ∂volume.restrict (Set.Ioo a b),
      ∀ u ∈ Metric.ball u₀ r, HasDerivAt (F · x') (F' u x') u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x' hx' u hu
    have hu_gt := h_ball_gt u hu
    have hbx' : 0 < b - x' := sub_pos.mpr hx'.2
    have hux' : 0 < u ^ 2 - x' := by
      have : b < u ^ 2 := by dsimp [b]; rw [mpUpperEdge_def]; nlinarith [Real.sqrt_nonneg α]
      linarith [hx'.2]
    have harg : HasDerivAt (fun v : ℝ ↦ (v ^ 2 - x') / (b - x')) (2 * u / (b - x')) u := by
      simpa using (((hasDerivAt_pow 2 u).sub_const x').div_const (b - x'))
    have hlog := harg.log (div_pos hux' hbx').ne'
    refine (hlog.mul_const (√((b - x') * (x' - a)) / (2 * π * x'))).congr_deriv ?_
    simp only [F']
    field_simp [hbx'.ne', hux'.ne', Real.pi_pos.ne']
  obtain ⟨_, hI_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds u₀ hr) hF_meas (integrableOn_wishartMaxIntegrand hα hu₀.le)
    hF'_meas h_bound hbound_int h_diff
  have hI_congr : (fun u ↦ ∫ x' in Set.Ioo a b, F u x') = wishartMaxCoulombIntegral α := by
    ext u; exact (wishartMaxCoulombIntegral_eq_Ioo α u hα).symm
  rw [hI_congr] at hI_deriv
  have hI_val : ∫ x' in Set.Ioo a b, F' u₀ x' =
      (u₀ ^ 2 - α + 1 - √((u₀ ^ 2 - b) * (u₀ ^ 2 - a))) / u₀ := by
    have hrestrict : (volume.restrict (Set.Ioo a b)) = (volume.restrict (Set.Ioc a b)) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc
    rw [hrestrict, ← intervalIntegral.integral_of_le hab.le]
    exact integral_wishartMax_deriv_kernel hα hu₀
  rw [hI_val] at hI_deriv
  have hphi_eq : phiWishartMaxCoulomb α = fun u ↦
      (u ^ 2 - b) / 2 - ((α - 1) / 2) * Real.log (u ^ 2 / b) -
        wishartMaxCoulombIntegral α u := by
    ext u; dsimp only [b]; simp [phiWishartMaxCoulomb_def]
  rw [hphi_eq]
  have h1 : HasDerivAt (fun u : ℝ ↦ (u ^ 2 - b) / 2) u₀ u₀ := by
    simpa using (((hasDerivAt_pow 2 u₀).sub_const b).div_const 2)
  have h2 : HasDerivAt (fun u : ℝ ↦ ((α - 1) / 2) * Real.log (u ^ 2 / b)) ((α - 1) / u₀) u₀ := by
    have hlog := (((hasDerivAt_pow 2 u₀).div_const b).log
      (div_pos (sq_pos_of_pos hu₀_pos) hb_pos).ne').const_mul ((α - 1) / 2)
    refine hlog.congr_deriv ?_
    field_simp [hu₀_pos.ne', hb_pos.ne']; ring
  refine ((h1.sub h2).sub hI_deriv).congr_deriv ?_
  rw [hatC3WishartMax_def]
  dsimp [a, b]; rw [mpUpperEdge_def, mpLowerEdge_def]
  field_simp [hu₀_pos.ne']
  ring

private lemma hasDerivAt_zetaWishartMax {α u₀ : ℝ} (hα : 1 ≤ α) (hu₀ : √α + 1 < u₀) :
    HasDerivAt (zetaWishartMax α) (hatC3WishartMax α u₀) u₀ := by
  have hα_pos : 0 < α := by linarith
  have hsqrtα_pos : 0 < √α := Real.sqrt_pos.mpr hα_pos
  have hu₀_pos : 0 < u₀ := by linarith [Real.sqrt_nonneg α]
  let a := mpLowerEdge α
  let b := mpUpperEdge α
  obtain ⟨_, _, hsum, _⟩ := mpEdges_props hα
  let Z : ℝ → ℝ := fun u ↦
    let S := √((u ^ 2 - b) * (u ^ 2 - a))
    S / 2 - α * Real.log ((u ^ 2 + α - 1 + S) / (2 * √α * u)) -
      Real.log ((u ^ 2 - α + 1 + S) / (2 * u))
  have hZ_eq : ∀ᶠ u in 𝓝 u₀, zetaWishartMax α u = Z u := by
    filter_upwards [eventually_gt_nhds hu₀] with u hu
    simpa only [Z, b, a, mpUpperEdge_def, mpLowerEdge_def] using
      zetaWishartMax_eq_closed hα_pos hu.le
  let S₀ : ℝ := √((u₀ ^ 2 - b) * (u₀ ^ 2 - a))
  have h1 : 0 < u₀ ^ 2 - b := by dsimp [b]; rw [mpUpperEdge_def]; nlinarith [Real.sqrt_nonneg α]
  have h2 : 0 < u₀ ^ 2 - a := by
    dsimp [a]; rw [mpLowerEdge_def]; nlinarith [Real.sqrt_nonneg α]
  have hS₀_pos : 0 < S₀ := Real.sqrt_pos.mpr (mul_pos h1 h2)
  have hS₀_sq : S₀ ^ 2 = (u₀ ^ 2 - b) * (u₀ ^ 2 - a) := Real.sq_sqrt (mul_pos h1 h2).le
  have hsqα : √α ^ 2 = α := Real.sq_sqrt hα_pos.le
  have hb_exp : b = α + 1 + 2 * √α := by
    dsimp only [b]; rw [mpUpperEdge_def]; linear_combination hsqα
  have ha_exp : a = α + 1 - 2 * √α := by
    dsimp only [a]; rw [mpLowerEdge_def]; linear_combination hsqα
  have hS₀_poly : S₀ ^ 2 = u₀ ^ 4 - 2 * (α + 1) * u₀ ^ 2 + (α - 1) ^ 2 := by
    rw [hS₀_sq, hb_exp, ha_exp]
    linear_combination -4 * hsqα
  have hg : HasDerivAt (fun u : ℝ ↦ (u ^ 2 - b) * (u ^ 2 - a))
      (4 * u₀ * (u₀ ^ 2 - α - 1)) u₀ := by
    have d1 := ((hasDerivAt_pow 2 u₀).sub_const b)
    have d2 := ((hasDerivAt_pow 2 u₀).sub_const a)
    refine (d1.mul d2).congr_deriv ?_
    have : a + b = 2 * (α + 1) := by linarith [hsum]
    change ↑2 * u₀ ^ (2 - 1) * (u₀ ^ 2 - a) + (u₀ ^ 2 - b) * (↑2 * u₀ ^ (2 - 1)) =
      4 * u₀ * (u₀ ^ 2 - α - 1)
    linear_combination -2 * u₀ * this
  have hS_deriv : HasDerivAt (fun u : ℝ ↦ √((u ^ 2 - b) * (u ^ 2 - a)))
      (2 * u₀ * (u₀ ^ 2 - α - 1) / S₀) u₀ := by
    refine (hg.sqrt (mul_pos h1 h2).ne').congr_deriv ?_
    change 4 * u₀ * (u₀ ^ 2 - α - 1) / (2 * S₀) = _
    ring
  have hposα : 0 < u₀ ^ 2 + α - 1 + S₀ := by
    have : 0 < u₀ ^ 2 + α - 1 := by nlinarith [Real.sq_sqrt hα_pos.le, Real.sqrt_nonneg α]
    linarith
  have hpos1 : 0 < u₀ ^ 2 - α + 1 + S₀ := by
    have : 0 < u₀ ^ 2 - α + 1 := by nlinarith [Real.sq_sqrt hα_pos.le, Real.sqrt_nonneg α]
    linarith
  have hA_num : HasDerivAt (fun u : ℝ ↦ u ^ 2 + α - 1 + √((u ^ 2 - b) * (u ^ 2 - a)))
      (2 * u₀ + 2 * u₀ * (u₀ ^ 2 - α - 1) / S₀) u₀ :=
    ((((hasDerivAt_pow 2 u₀).add_const α).sub_const 1).add hS_deriv).congr_deriv (by ring)
  have hA_den : HasDerivAt (fun u : ℝ ↦ 2 * √α * u) (2 * √α) u₀ := by
    simpa only [mul_one] using (hasDerivAt_id' u₀).const_mul (2 * √α)
  have hA : HasDerivAt (fun u : ℝ ↦ Real.log ((u ^ 2 + α - 1 + √((u ^ 2 - b) * (u ^ 2 - a))) /
      (2 * √α * u))) ((u₀ ^ 2 - α + 1) / (u₀ * S₀)) u₀ := by
    refine ((hA_num.div hA_den (by positivity)).log
      (div_pos hposα (by positivity)).ne').congr_deriv ?_
    have hfac : 2 * u₀ ^ 2 * (S₀ + u₀ ^ 2 - α - 1) - S₀ * (u₀ ^ 2 + α - 1 + S₀) =
        (u₀ ^ 2 - α + 1) * (u₀ ^ 2 + α - 1 + S₀) := by
      linear_combination -hS₀_poly
    simp only [Pi.div_apply, show √((u₀ ^ 2 - b) * (u₀ ^ 2 - a)) = S₀ from rfl]
    field_simp [hS₀_pos.ne', hu₀_pos.ne', hsqrtα_pos.ne', hposα.ne']
    linear_combination hfac
  have hB_num : HasDerivAt (fun u : ℝ ↦ u ^ 2 - α + 1 + √((u ^ 2 - b) * (u ^ 2 - a)))
      (2 * u₀ + 2 * u₀ * (u₀ ^ 2 - α - 1) / S₀) u₀ :=
    ((((hasDerivAt_pow 2 u₀).sub_const α).add_const 1).add hS_deriv).congr_deriv (by ring)
  have hB_den : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 u₀ := by
    simpa only [mul_one] using (hasDerivAt_id' u₀).const_mul 2
  have hB : HasDerivAt (fun u : ℝ ↦ Real.log ((u ^ 2 - α + 1 + √((u ^ 2 - b) * (u ^ 2 - a))) /
      (2 * u))) ((u₀ ^ 2 + α - 1) / (u₀ * S₀)) u₀ := by
    refine ((hB_num.div hB_den (by positivity)).log
      (div_pos hpos1 (by positivity)).ne').congr_deriv ?_
    have hfac : 2 * u₀ ^ 2 * (S₀ + u₀ ^ 2 - α - 1) - S₀ * (u₀ ^ 2 - α + 1 + S₀) =
        (u₀ ^ 2 + α - 1) * (u₀ ^ 2 - α + 1 + S₀) := by
      linear_combination -hS₀_poly
    simp only [Pi.div_apply, show √((u₀ ^ 2 - b) * (u₀ ^ 2 - a)) = S₀ from rfl]
    field_simp [hS₀_pos.ne', hu₀_pos.ne', hpos1.ne']
    linear_combination hfac
  have hZ_deriv : HasDerivAt Z (hatC3WishartMax α u₀) u₀ := by
    refine (((hS_deriv.div_const 2).sub (hA.const_mul α)).sub hB).congr_deriv ?_
    rw [hatC3WishartMax_def]
    have hS₀_rew : √((u₀ ^ 2 - (√α + 1) ^ 2) * (u₀ ^ 2 - (√α - 1) ^ 2)) = S₀ := by
      dsimp only [S₀, b, a]; rw [mpUpperEdge_def, mpLowerEdge_def]
    rw [hS₀_rew]
    field_simp [hS₀_pos.ne', hu₀_pos.ne']
    linear_combination -hS₀_poly
  exact hZ_deriv.congr_of_eventuallyEq hZ_eq

/-- Exact agreement between the Majumdar–Vergassola Coulomb gas rate function and the RDT rate
function `zetaWishartMax` for all `1 ≤ α` and `√α + 1 ≤ u`. -/
theorem phiWishartMaxCoulomb_eq_zetaWishartMax {α u : ℝ} (hα : 1 ≤ α) (hu : √α + 1 ≤ u) :
    phiWishartMaxCoulomb α u = zetaWishartMax α u := by
  have hα_pos : 0 < α := by linarith
  have hsqrtα_pos : 0 < √α := Real.sqrt_pos.mpr hα_pos
  let u₀ : ℝ := √α + 1
  let d : ℝ → ℝ := fun v ↦ phiWishartMaxCoulomb α v - zetaWishartMax α v
  have hd_edge : d u₀ = 0 := by
    have hphi0 : phiWishartMaxCoulomb α u₀ = 0 := by
      rw [phiWishartMaxCoulomb_def, wishartMaxCoulombIntegral_at_edge hα, mpUpperEdge_def]
      dsimp only [u₀]; simp
    rw [show d u₀ = phiWishartMaxCoulomb α u₀ - zetaWishartMax α u₀ from rfl, hphi0,
      zetaWishartMax_eq_zero_of_le hα_pos le_rfl, sub_zero]
  have hcont_phi : ContinuousOn (phiWishartMaxCoulomb α) (Set.Ici u₀) := by
    intro v hv
    rcases eq_or_lt_of_le (show u₀ ≤ v from hv) with rfl | hv_gt
    · have hI : ContinuousWithinAt (wishartMaxCoulombIntegral α) (Set.Ici u₀) u₀ := by
        rw [ContinuousWithinAt, wishartMaxCoulombIntegral_at_edge hα]
        exact tendsto_wishartMaxCoulombIntegral_at_edge hα
      have hpre : ContinuousWithinAt (fun w : ℝ ↦ (w ^ 2 - mpUpperEdge α) / 2 -
          ((α - 1) / 2) * Real.log ((w ^ 2 - mpUpperEdge α + mpUpperEdge α) / mpUpperEdge α))
          (Set.Ici u₀) u₀ := by
        refine ContinuousAt.continuousWithinAt ?_
        have hden : mpUpperEdge α ≠ 0 := by rw [mpUpperEdge_def]; positivity
        have hnum : u₀ ^ 2 - mpUpperEdge α + mpUpperEdge α ≠ 0 := by
          dsimp only [u₀]; rw [mpUpperEdge_def, sub_add_cancel]; positivity
        have harg : (u₀ ^ 2 - mpUpperEdge α + mpUpperEdge α) / mpUpperEdge α ≠ 0 :=
          div_ne_zero hnum hden
        fun_prop (disch := first | exact hden | exact harg)
      have heq : phiWishartMaxCoulomb α = fun w ↦
          ((w ^ 2 - mpUpperEdge α) / 2 -
            ((α - 1) / 2) * Real.log ((w ^ 2 - mpUpperEdge α + mpUpperEdge α) / mpUpperEdge α)) -
          wishartMaxCoulombIntegral α w := by
        ext w; exact phiWishartMaxCoulomb_def α w
      rw [heq]
      exact hpre.sub hI
    · exact (hasDerivAt_phiWishartMaxCoulomb hα hv_gt).continuousAt.continuousWithinAt
  have hcont_zeta : ContinuousOn (zetaWishartMax α) (Set.Ici u₀) := by
    let Z : ℝ → ℝ := fun v ↦
      let S := √((v ^ 2 - mpUpperEdge α) * (v ^ 2 - mpLowerEdge α))
      S / 2 - α * Real.log ((v ^ 2 + α - 1 + S) / (2 * √α * v)) -
        Real.log ((v ^ 2 - α + 1 + S) / (2 * v))
    have hZ_eq : Set.EqOn (zetaWishartMax α) Z (Set.Ici u₀) := fun v hv ↦ by
      simpa only [Z, mpUpperEdge_def, mpLowerEdge_def] using zetaWishartMax_eq_closed hα_pos hv
    refine ContinuousOn.congr ?_ hZ_eq
    have hcontS : ContinuousOn
        (fun v : ℝ ↦ √((v ^ 2 - mpUpperEdge α) * (v ^ 2 - mpLowerEdge α))) (Set.Ici u₀) := by
      fun_prop
    refine ContinuousOn.sub (ContinuousOn.sub (hcontS.div_const 2)
      (continuousOn_const.mul (ContinuousOn.log ?_ ?_))) (ContinuousOn.log ?_ ?_)
    · exact ((by fun_prop : ContinuousOn _ (Set.Ici u₀)).add hcontS).div
        (by fun_prop) (fun v hv ↦ by have : 0 < v := lt_of_lt_of_le (by positivity) hv; positivity)
    · intro v hv
      have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv
      have h1 : 0 < v ^ 2 + α - 1 := by
        have : u₀ ^ 2 ≤ v ^ 2 := by nlinarith [show u₀ ≤ v from hv]
        nlinarith [Real.sq_sqrt hα_pos.le, Real.sqrt_nonneg α]
      have hS : 0 ≤ √((v ^ 2 - mpUpperEdge α) * (v ^ 2 - mpLowerEdge α)) := Real.sqrt_nonneg _
      exact (div_pos (by linarith) (by positivity)).ne'
    · exact ((by fun_prop : ContinuousOn _ (Set.Ici u₀)).add hcontS).div
        (by fun_prop) (fun v hv ↦ by have : 0 < v := lt_of_lt_of_le (by positivity) hv; positivity)
    · intro v hv
      have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv
      have h2 : 0 < v ^ 2 - α + 1 := by
        have : u₀ ^ 2 ≤ v ^ 2 := by nlinarith [show u₀ ≤ v from hv]
        nlinarith [Real.sq_sqrt hα_pos.le, Real.sqrt_nonneg α]
      have hS : 0 ≤ √((v ^ 2 - mpUpperEdge α) * (v ^ 2 - mpLowerEdge α)) := Real.sqrt_nonneg _
      exact (div_pos (by linarith) (by positivity)).ne'
  have hcont_d : ContinuousOn d (Set.Ici u₀) := hcont_phi.sub hcont_zeta
  have hderiv_d : ∀ v ∈ interior (Set.Ici u₀),
      HasDerivWithinAt d 0 (interior (Set.Ici u₀)) v := by
    intro v hv
    rw [interior_Ici] at hv
    simpa only [sub_self] using ((hasDerivAt_phiWishartMaxCoulomb hα hv).fun_sub
      (hasDerivAt_zetaWishartMax hα hv)).hasDerivWithinAt (s := interior (Set.Ici u₀))
  have hmono : MonotoneOn d (Set.Ici u₀) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici u₀) hcont_d hderiv_d (fun _ _ ↦ le_rfl)
  have hanti : AntitoneOn d (Set.Ici u₀) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici u₀) hcont_d hderiv_d (fun _ _ ↦ le_rfl)
  have hle : d u ≤ d u₀ := hanti (le_rfl : u₀ ∈ Set.Ici u₀) hu hu
  have hge : d u₀ ≤ d u := hmono (le_rfl : u₀ ∈ Set.Ici u₀) hu hu
  linarith [show d u = phiWishartMaxCoulomb α u - zetaWishartMax α u from rfl]

/-- For `1 ≤ α` and `√2 * (√α + 1) < u`, the literal printed Coulomb gas formula with
`2 * π * x` strictly overestimates `zetaWishartMax α u`. -/
theorem zetaWishartMax_lt_phiWishartMaxCoulombPrinted {α u : ℝ} (hα : 1 ≤ α)
    (hu : √2 * (√α + 1) < u) :
    zetaWishartMax α u < phiWishartMaxCoulombPrinted α u := by
  let a := mpLowerEdge α
  let b := mpUpperEdge α
  let x := u ^ 2 - b
  obtain ⟨ha, hab, hsum, _⟩ := mpEdges_props hα
  have h2b : 2 * b < u ^ 2 := by
    have hsq : (√2 * (√α + 1)) ^ 2 = 2 * b := by
      dsimp [b]; rw [mpUpperEdge_def]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h0 : 0 ≤ √2 * (√α + 1) := by positivity
    nlinarith
  have hb_pos : 0 < b := lt_of_le_of_lt ha hab
  have hbx : b < x := by dsimp [x]; linarith
  have hx_pos : 0 < x := hb_pos.trans hbx
  have hu_ge : √α + 1 ≤ u := by
    have hu_pos : 0 < u := lt_of_le_of_lt (by positivity) hu
    have h1 : (√α + 1) ^ 2 < u ^ 2 := by
      dsimp [b] at h2b; rw [mpUpperEdge_def] at h2b; linarith [sq_nonneg (√α + 1)]
    have h0 : 0 ≤ √α + 1 := by positivity
    nlinarith
  let g : ℝ → ℝ := wishartMaxIntegrand α u
  let gp : ℝ → ℝ := fun x' ↦
    Real.log ((x + b - x') / (b - x')) * (√((b - x') * (x' - a)) / (2 * π * x))
  have hg_int : IntervalIntegrable g volume a b := by
    have := intervalIntegrable_wishartMaxCoulombIntegral hα hu_ge
    simpa only [wishartMaxIntegrand_eq] using this
  have hgp_le : ∀ x' ∈ Set.Ioo a b, 0 ≤ gp x' ∧ gp x' ≤ (b / x) * g x' := by
    intro x' hx'
    have hbx' : 0 < b - x' := sub_pos.mpr hx'.2
    have hx'0 : 0 < x' := lt_of_le_of_lt ha hx'.1
    have harg : 1 ≤ (x + b - x') / (b - x') := by
      rw [le_div_iff₀ hbx']; linarith
    have hlog : 0 ≤ Real.log ((x + b - x') / (b - x')) := Real.log_nonneg harg
    have hsqrt_nn : 0 ≤ √((b - x') * (x' - a)) := Real.sqrt_nonneg _
    refine ⟨mul_nonneg hlog (div_nonneg hsqrt_nn (by positivity)), ?_⟩
    have hcomm : (x + b - x') = u ^ 2 - x' := by dsimp [x]; ring
    have hker_le : √((b - x') * (x' - a)) / (2 * π * x) ≤
        (b / x) * (√((b - x') * (x' - a)) / (2 * π * x')) := by
      calc √((b - x') * (x' - a)) / (2 * π * x)
          = (x' / x) * (√((b - x') * (x' - a)) / (2 * π * x')) := by
            field_simp [Real.pi_pos.ne', hx_pos.ne', hx'0.ne']
        _ ≤ (b / x) * (√((b - x') * (x' - a)) / (2 * π * x')) := by gcongr; exact hx'.2.le
    dsimp only [gp, g, wishartMaxIntegrand]
    rw [hcomm]
    have hlog' : 0 ≤ Real.log ((u ^ 2 - x') / (b - x')) := hcomm ▸ hlog
    calc Real.log ((u ^ 2 - x') / (b - x')) * (√((b - x') * (x' - a)) / (2 * π * x))
        ≤ Real.log ((u ^ 2 - x') / (b - x')) *
            ((b / x) * (√((b - x') * (x' - a)) / (2 * π * x'))) :=
          mul_le_mul_of_nonneg_left hker_le hlog'
      _ = (b / x) * (Real.log ((u ^ 2 - x') / (b - x')) *
            (√((b - x') * (x' - a)) / (2 * π * x'))) := by ring
  have hgp_int : IntervalIntegrable gp volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    have hg_Ioo : IntegrableOn (fun x' ↦ (b / x) * g x') (Set.Ioo a b) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hg_int).const_mul _
    refine hg_Ioo.mono' ?_ ?_
    · have hmeas : Measurable gp :=
        (Real.measurable_log.comp ((measurable_const.sub measurable_id).div
          (measurable_const.sub measurable_id))).mul
          ((Real.continuous_sqrt.measurable.comp ((measurable_const.sub measurable_id).mul
            (measurable_id.sub measurable_const))).div measurable_const)
      exact hmeas.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x' hx'
      rw [Real.norm_of_nonneg (hgp_le x' hx').1]
      exact (hgp_le x' hx').2
  have hI_le : wishartMaxCoulombIntegralPrinted α u ≤ (b / x) * wishartMaxCoulombIntegral α u := by
    rw [wishartMaxCoulombIntegralPrinted_def, wishartMaxCoulombIntegral_eq_Ioo _ _ hα,
      intervalIntegral.integral_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← integral_const_mul]
    have hgp_eq : (fun x' : ℝ ↦ Real.log ((x + b - x') / (b - x')) *
        (√((b - x') * (x' - a)) / (2 * π * x))) = gp := rfl
    have hg_eq : (fun x' : ℝ ↦ (b / x) * wishartMaxIntegrand α u x') =
        (fun x' : ℝ ↦ (b / x) * g x') := rfl
    change ∫ x' in Set.Ioo a b, gp x' ≤ ∫ x' in Set.Ioo a b, (b / x) * g x'
    exact setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hgp_int)
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hg_int).const_mul _)
      measurableSet_Ioo (fun x' hx' ↦ (hgp_le x' hx').2)
  have hI_pos : 0 < wishartMaxCoulombIntegral α u := by
    let c₁ := a + (b - a) / 4
    let c₂ := a + 3 * (b - a) / 4
    have hc1 : a < c₁ := by dsimp [c₁]; linarith
    have hc12 : c₁ < c₂ := by dsimp [c₁, c₂]; linarith
    have hc2 : c₂ < b := by dsimp [c₂]; linarith
    let m : ℝ := Real.log (1 + x / (b - a)) * ((b - a) / 4 / (2 * π * b))
    have hm_pos : 0 < m := by
      have hlog_pos : 0 < Real.log (1 + x / (b - a)) :=
        Real.log_pos (by linarith [div_pos hx_pos (sub_pos.mpr hab)])
      positivity
    have hg_nn_all : ∀ x' ∈ Set.Icc a b, 0 ≤ g x' := fun x' hx' ↦ by
      rcases eq_or_lt_of_le hx'.1 with rfl | hlt1
      · simp [g, wishartMaxIntegrand, a]
      rcases eq_or_lt_of_le hx'.2 with rfl | hlt2
      · simp [g, wishartMaxIntegrand, b]
      exact (wishartMaxIntegrand_nonneg_and_le hα hu_ge ⟨hlt1, hlt2⟩).1
    have hg_ge_m : ∀ x' ∈ Set.Icc c₁ c₂, m ≤ g x' := fun x' hx' ↦ by
      have hx'_Ioo : x' ∈ Set.Ioo a b := ⟨lt_of_lt_of_le hc1 hx'.1, lt_of_le_of_lt hx'.2 hc2⟩
      have hbx' : 0 < b - x' := sub_pos.mpr hx'_Ioo.2
      have hx'0 : 0 < x' := lt_of_le_of_lt ha hx'_Ioo.1
      have harg_ge : 1 ≤ (u ^ 2 - x') / (b - x') := by
        rw [le_div_iff₀ hbx']; dsimp only [x] at hx_pos; linarith [hx'.2]
      have hlog_ge : Real.log (1 + x / (b - a)) ≤ Real.log ((u ^ 2 - x') / (b - x')) := by
        refine Real.log_le_log (by positivity) ?_
        have hrew : (u ^ 2 - x') / (b - x') = 1 + x / (b - x') := by
          dsimp [x]; field_simp [hbx'.ne']; ring
        rw [hrew]
        gcongr; exact hx'_Ioo.1.le
      have hsqrt_ge : (b - a) / 4 ≤ √((b - x') * (x' - a)) := by
        have h1 : (b - a) / 4 ≤ b - x' := by dsimp [c₂] at hx'; linarith [hx'.2]
        have h2 : (b - a) / 4 ≤ x' - a := by dsimp [c₁] at hx'; linarith [hx'.1]
        exact (Real.sqrt_sq (by linarith : 0 ≤ (b - a) / 4)).symm.le.trans
          (Real.sqrt_le_sqrt (by nlinarith))
      have hker_ge : (b - a) / 4 / (2 * π * b) ≤ √((b - x') * (x' - a)) / (2 * π * x') := by
        calc (b - a) / 4 / (2 * π * b)
            ≤ √((b - x') * (x' - a)) / (2 * π * b) := by gcongr
          _ ≤ √((b - x') * (x' - a)) / (2 * π * x') := by gcongr; exact hx'_Ioo.2.le
      exact mul_le_mul hlog_ge hker_ge (by positivity) (Real.log_nonneg harg_ge)
    have hint_ac1 : IntervalIntegrable g volume a c₁ :=
      hg_int.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
        (by rw [Set.uIcc_of_le hab.le]; exact ⟨hc1.le, (hc12.trans hc2).le⟩))
    have hint_c12 : IntervalIntegrable g volume c₁ c₂ :=
      hg_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hab.le]; exact ⟨hc1.le, (hc12.trans hc2).le⟩)
        (by rw [Set.uIcc_of_le hab.le]; exact ⟨(hc1.trans hc12).le, hc2.le⟩))
    have hint_c2b : IntervalIntegrable g volume c₂ b :=
      hg_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hab.le]; exact ⟨(hc1.trans hc12).le, hc2.le⟩) (Set.right_mem_uIcc))
    have hint_c1b : IntervalIntegrable g volume c₁ b := hint_c12.trans hint_c2b
    have hsplit1 : ∫ x' in a..b, g x' = (∫ x' in a..c₁, g x') + ∫ x' in c₁..b, g x' :=
      (intervalIntegral.integral_add_adjacent_intervals hint_ac1 hint_c1b).symm
    have hsplit2 : ∫ x' in c₁..b, g x' = (∫ x' in c₁..c₂, g x') + ∫ x' in c₂..b, g x' :=
      (intervalIntegral.integral_add_adjacent_intervals hint_c12 hint_c2b).symm
    have hpos1 : 0 ≤ ∫ x' in a..c₁, g x' :=
      intervalIntegral.integral_nonneg hc1.le fun x' hx' ↦
        hg_nn_all x' ⟨hx'.1, hx'.2.trans (hc12.trans hc2).le⟩
    have hpos2 : 0 ≤ ∫ x' in c₂..b, g x' :=
      intervalIntegral.integral_nonneg hc2.le fun x' hx' ↦
        hg_nn_all x' ⟨(hc1.trans hc12).le.trans hx'.1, hx'.2⟩
    have hpos_mid : m * (c₂ - c₁) ≤ ∫ x' in c₁..c₂, g x' := by
      have hconst : ∫ _ in c₁..c₂, m = m * (c₂ - c₁) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      exact intervalIntegral.integral_mono_on hc12.le intervalIntegrable_const hint_c12 hg_ge_m
    have hI_eq : wishartMaxCoulombIntegral α u = ∫ x' in a..b, g x' := by
      rw [wishartMaxCoulombIntegral_def]; simp_rw [wishartMaxIntegrand_eq]; rfl
    rw [hI_eq, hsplit1, hsplit2]
    nlinarith
  have hI_lt : wishartMaxCoulombIntegralPrinted α u < wishartMaxCoulombIntegral α u := by
    have hbx_lt : b / x < 1 := (div_lt_one hx_pos).mpr hbx
    nlinarith
  rw [← phiWishartMaxCoulomb_eq_zetaWishartMax hα hu_ge, phiWishartMaxCoulomb_def,
    phiWishartMaxCoulombPrinted_def]
  linarith

/-- Concrete printed-kernel discrepancy witness at `α = 4, u = 5`: the printed `2 * π * x`
denominator strictly differs from `zetaWishartMax 4 5`, whereas the true `2 * π * x'` kernel
gives exact equality. -/
theorem counterexample_eq_agr1_printed_kernel :
    phiWishartMaxCoulombPrinted 4 5 ≠ zetaWishartMax 4 5 ∧
      phiWishartMaxCoulomb 4 5 = zetaWishartMax 4 5 := by
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlt : √2 * (√4 + 1) < 5 := by
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hsqrt4]
    nlinarith [Real.sqrt_nonneg 2]
  exact ⟨(zetaWishartMax_lt_phiWishartMaxCoulombPrinted (by norm_num) hlt).ne',
    phiWishartMaxCoulomb_eq_zetaWishartMax (by norm_num) (by rw [hsqrt4]; norm_num)⟩

/-- Exact Wishart upper-edge agreement at `α = 4`, `u ∈ {4, 5, 6}`, together with the
printed-kernel discrepancy at `u = 6`. -/
theorem table1_wishartMax_agreement :
    phiWishartMaxCoulomb 4 4 = zetaWishartMax 4 4 ∧
      phiWishartMaxCoulomb 4 5 = zetaWishartMax 4 5 ∧
      phiWishartMaxCoulomb 4 6 = zetaWishartMax 4 6 ∧
      phiWishartMaxCoulombPrinted 4 6 ≠ zetaWishartMax 4 6 := by
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlt6 : √2 * (√4 + 1) < 6 := by
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hsqrt4]
    nlinarith [Real.sqrt_nonneg 2]
  refine ⟨phiWishartMaxCoulomb_eq_zetaWishartMax (by norm_num) (by rw [hsqrt4]; norm_num),
    phiWishartMaxCoulomb_eq_zetaWishartMax (by norm_num) (by rw [hsqrt4]; norm_num),
    phiWishartMaxCoulomb_eq_zetaWishartMax (by norm_num) (by rw [hsqrt4]; norm_num),
    (zetaWishartMax_lt_phiWishartMaxCoulombPrinted (by norm_num) hlt6).ne'⟩

end WishartMaxCoulomb

/-! ### 2. Wishart lower spectral edge: Katzav–Perez-Castillo agreement -/

section WishartMinCoulomb

/-- Katzav–Perez-Castillo Wishart lower-edge Coulomb gas rate function `Φ_l`. -/
@[expose] def phiWishartMinCoulomb (α u : ℝ) : ℝ :=
  let b := mpUpperEdge α
  let a := mpLowerEdge α
  let x := a - u ^ 2
  let iPhi1 := 2 * Real.log ((√(x + b - a) - √x) / √(b - a))
  let iPhi2 := (α - 1) * Real.log (1 + 2 * √(x / a) * (√(x + b - a) - √x) / (b - a))
  (-((α - 1) / 2)) * Real.log (1 - x / a) - (1 / 2) * √x * √(x + b - a) + iPhi1 + iPhi2

/-- Definitional unfolding of `phiWishartMinCoulomb`. -/
theorem phiWishartMinCoulomb_def (α u : ℝ) :
    phiWishartMinCoulomb α u =
      let b := mpUpperEdge α
      let a := mpLowerEdge α
      let x := a - u ^ 2
      let iPhi1 := 2 * Real.log ((√(x + b - a) - √x) / √(b - a))
      let iPhi2 := (α - 1) * Real.log (1 + 2 * √(x / a) * (√(x + b - a) - √x) / (b - a))
      (-((α - 1) / 2)) * Real.log (1 - x / a) - (1 / 2) * √x * √(x + b - a) + iPhi1 + iPhi2 :=
  rfl

/-- Exact agreement between the Katzav–Perez-Castillo Coulomb gas rate function and the RDT rate
function `zetaWishartMin` for all `1 < α` and `0 < u ≤ √α - 1`. -/
theorem phiWishartMinCoulomb_eq_zetaWishartMin {α u : ℝ} (hα : 1 < α) (hu0 : 0 < u)
    (hu : u ≤ √α - 1) :
    phiWishartMinCoulomb α u = zetaWishartMin α u := by
  have hα_pos : 0 < α := by linarith
  have hsqrtα_gt : 1 < √α := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hα
  have hsqrtα_pos : 0 < √α := by linarith
  have hsqα : √α ^ 2 = α := Real.sq_sqrt hα_pos.le
  let a := mpLowerEdge α
  let b := mpUpperEdge α
  have ha_eq : a = (√α - 1) ^ 2 := mpLowerEdge_def α
  have hb_eq : b = (√α + 1) ^ 2 := mpUpperEdge_def α
  have ha_pos : 0 < a := by rw [ha_eq]; positivity
  have hba_eq : b - a = 4 * √α := by rw [hb_eq, ha_eq]; ring
  have hba_pos : 0 < b - a := by rw [hba_eq]; positivity
  let x := a - u ^ 2
  have hx_nn : 0 ≤ x := by dsimp [x]; rw [ha_eq]; nlinarith
  have hxba_eq : x + b - a = b - u ^ 2 := by dsimp [x]; ring
  have hxba_pos : 0 < x + b - a := by rw [hxba_eq, hb_eq]; nlinarith
  let p := √(x + b - a)
  let q := √x
  let S := √(((√α - 1) ^ 2 - u ^ 2) * ((√α + 1) ^ 2 - u ^ 2))
  have hp_pos : 0 < p := Real.sqrt_pos.mpr hxba_pos
  have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
  have hp_sq : p ^ 2 = (√α + 1) ^ 2 - u ^ 2 := by
    dsimp [p]; rw [Real.sq_sqrt hxba_pos.le, hxba_eq, hb_eq]
  have hq_sq : q ^ 2 = (√α - 1) ^ 2 - u ^ 2 := by
    dsimp only [q]; rw [Real.sq_sqrt hx_nn]; dsimp only [x]; rw [ha_eq]
  have hS_eq : S = q * p := by
    dsimp [S, q, p]
    rw [← ha_eq, ← hb_eq, ← hxba_eq]
    exact Real.sqrt_mul hx_nn _
  have hS_sq : S ^ 2 = ((√α - 1) ^ 2 - u ^ 2) * ((√α + 1) ^ 2 - u ^ 2) := by
    refine Real.sq_sqrt ?_
    rw [← ha_eq, ← hb_eq]
    exact mul_nonneg hx_nn (by rw [← hxba_eq]; exact hxba_pos.le)
  have hS_id : S ^ 2 = u ^ 4 - 2 * (α + 1) * u ^ 2 + (α - 1) ^ 2 := by
    have hfac1 : (√α - 1) ^ 2 = α + 1 - 2 * √α := by linear_combination hsqα
    have hfac2 : (√α + 1) ^ 2 = α + 1 + 2 * √α := by linear_combination hsqα
    rw [hS_sq, hfac1, hfac2]
    linear_combination -4 * hsqα
  have hp_gt_q : q < p := by
    have hsq : q ^ 2 < p ^ 2 := by rw [hq_sq, hp_sq, ← ha_eq, ← hb_eq]; linarith
    nlinarith
  let A := (α - 1 + u ^ 2 + S) / (2 * √α * u)
  let B := (α - 1 - u ^ 2 - S) / (2 * u)
  have hA_pos : 0 < A := by
    dsimp [A]; have : 0 ≤ S := Real.sqrt_nonneg _; positivity
  have hB_pos : 0 < B := by
    have hdiff : α - 1 - u ^ 2 > 0 := by nlinarith [hsqα]
    have hsq_lt : S ^ 2 < (α - 1 - u ^ 2) ^ 2 := by
      have : S ^ 2 + 4 * u ^ 2 = (α - 1 - u ^ 2) ^ 2 := by linear_combination hS_id
      nlinarith [sq_pos_of_pos hu0]
    have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
    have hS_lt : S < α - 1 - u ^ 2 := by nlinarith
    dsimp [B]; exact div_pos (by linarith) (by positivity)
  have hratio_pos : 0 < u / (√α - 1) := div_pos hu0 (by linarith)
  have h1xa : 1 - x / a = (u / (√α - 1)) ^ 2 := by
    dsimp [x]; rw [ha_eq]; field_simp [(show √α - 1 ≠ 0 by linarith)]; ring
  have hsqrt_xa : √(x / a) = q / (√α - 1) := by
    dsimp [q]; rw [Real.sqrt_div hx_nn, ha_eq, Real.sqrt_sq (by linarith)]
  have hiPhi2_arg : 1 + 2 * √(x / a) * (p - q) / (b - a) = (u / (√α - 1)) * A := by
    have hnum : 2 * √α * (√α - 1) + q * p - q ^ 2 = α - 1 + u ^ 2 + S := by
      rw [← hS_eq, hq_sq]; linear_combination hsqα
    calc 1 + 2 * √(x / a) * (p - q) / (b - a)
        = (2 * √α * (√α - 1) + q * p - q ^ 2) / (2 * √α * (√α - 1)) := by
          rw [hsqrt_xa, hba_eq]
          field_simp [hsqrtα_pos.ne', (show √α - 1 ≠ 0 by linarith)]
          ring
      _ = (α - 1 + u ^ 2 + S) / (2 * √α * (√α - 1)) := by rw [hnum]
      _ = (u / (√α - 1)) * A := by
          dsimp [A]; field_simp [hsqrtα_pos.ne', hu0.ne', (show √α - 1 ≠ 0 by linarith)]
  have hiPhi1_sq : ((p - q) / √(b - a)) ^ 2 = A * B := by
    rw [div_pow, Real.sq_sqrt hba_pos.le, hba_eq]
    have hpq_sq : (p - q) ^ 2 = 2 * (α + 1 - u ^ 2 - S) := by
      calc (p - q) ^ 2 = p ^ 2 + q ^ 2 - 2 * (q * p) := by ring
        _ = (√α + 1) ^ 2 - u ^ 2 + ((√α - 1) ^ 2 - u ^ 2) - 2 * S := by rw [hp_sq, hq_sq, hS_eq]
        _ = 2 * (α + 1 - u ^ 2 - S) := by linear_combination 2 * hsqα
    have hAB_num : (α - 1 + u ^ 2 + S) * (α - 1 - u ^ 2 - S) =
        2 * u ^ 2 * (α + 1 - u ^ 2 - S) := by
      linear_combination -hS_id
    calc (p - q) ^ 2 / (4 * √α)
        = (2 * u ^ 2 * (α + 1 - u ^ 2 - S)) / (4 * √α * u ^ 2) := by
          rw [hpq_sq]; field_simp [hsqrtα_pos.ne', hu0.ne']
      _ = ((α - 1 + u ^ 2 + S) * (α - 1 - u ^ 2 - S)) / (4 * √α * u ^ 2) := by rw [← hAB_num]
      _ = A * B := by dsimp [A, B]; ring
  have hlog1 : 2 * Real.log ((p - q) / √(b - a)) = Real.log A + Real.log B := by
    have hpos_frac : 0 < (p - q) / √(b - a) :=
      div_pos (sub_pos.mpr hp_gt_q) (Real.sqrt_pos.mpr hba_pos)
    have hpow2 : 2 * Real.log ((p - q) / √(b - a)) =
        Real.log (((p - q) / √(b - a)) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [hpow2, hiPhi1_sq, Real.log_mul hA_pos.ne' hB_pos.ne']
  have hlog2 : -((α - 1) / 2) * Real.log (1 - x / a) +
      (α - 1) * Real.log (1 + 2 * √(x / a) * (p - q) / (b - a)) = (α - 1) * Real.log A := by
    rw [h1xa, hiPhi2_arg, Real.log_pow, Real.log_mul hratio_pos.ne' hA_pos.ne']
    push_cast; ring
  rw [phiWishartMinCoulomb_def, zetaWishartMin_eq_closed hα hu0 hu]
  change (-((α - 1) / 2)) * Real.log (1 - x / a) - (1 / 2) * q * p +
      2 * Real.log ((p - q) / √(b - a)) +
      (α - 1) * Real.log (1 + 2 * √(x / a) * (p - q) / (b - a)) =
    -(S / 2) + α * Real.log A + Real.log B
  rw [show (-((α - 1) / 2)) * Real.log (1 - x / a) - (1 / 2) * q * p +
      2 * Real.log ((p - q) / √(b - a)) +
      (α - 1) * Real.log (1 + 2 * √(x / a) * (p - q) / (b - a)) =
      -(1 / 2 * (q * p)) + 2 * Real.log ((p - q) / √(b - a)) +
      (-((α - 1) / 2) * Real.log (1 - x / a) +
      (α - 1) * Real.log (1 + 2 * √(x / a) * (p - q) / (b - a))) by ring,
    ← hS_eq, hlog1, hlog2]
  ring

/-- Concrete witness (`α = 4`, `u = 1 / 2`) for Wishart lower-edge Coulomb gas agreement and
positivity. -/
theorem table2_wishartMin_agreement :
    phiWishartMinCoulomb 4 (1 / 2) = zetaWishartMin 4 (1 / 2) ∧
      0 < phiWishartMinCoulomb 4 (1 / 2) := by
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have heq := phiWishartMinCoulomb_eq_zetaWishartMin (by norm_num : (1 : ℝ) < 4)
    (by norm_num : (0 : ℝ) < 1 / 2) (by rw [hsqrt4]; norm_num)
  have hpos := zetaWishartMin_pos_of_lt (by norm_num : (1 : ℝ) < 4)
    (by norm_num : (0 : ℝ) < 1 / 2) (by rw [hsqrt4]; norm_num)
  exact ⟨heq, heq ▸ hpos⟩

end WishartMinCoulomb

/-! ### 3. Wigner upper and lower spectral edges: Majumdar–Vergassola `3F2` rate function -/

section WignerCoulomb

/-- The `k`-th term of the generalized hypergeometric series `_3F_2([1, 1, 3/2]; [2, 3]; z)`. -/
@[expose] def hypergeom3F2WignerTerm (z : ℝ) (k : ℕ) : ℝ :=
  ((ascPochhammer ℝ k).eval 1 * (ascPochhammer ℝ k).eval 1 *
      (ascPochhammer ℝ k).eval (3 / 2)) /
    ((ascPochhammer ℝ k).eval 2 * (ascPochhammer ℝ k).eval 3 * (k.factorial : ℝ)) * z ^ k

/-- Definitional unfolding of `hypergeom3F2WignerTerm`. -/
theorem hypergeom3F2WignerTerm_def (z : ℝ) (k : ℕ) :
    hypergeom3F2WignerTerm z k =
      ((ascPochhammer ℝ k).eval 1 * (ascPochhammer ℝ k).eval 1 *
          (ascPochhammer ℝ k).eval (3 / 2)) /
        ((ascPochhammer ℝ k).eval 2 * (ascPochhammer ℝ k).eval 3 *
          (k.factorial : ℝ)) * z ^ k := rfl

/-- Generalized hypergeometric function `G(z) = _3F_2([1, 1, 3/2]; [2, 3]; z)`. -/
@[expose] def hypergeom3F2Wigner (z : ℝ) : ℝ := ∑' k : ℕ, hypergeom3F2WignerTerm z k

/-- Definitional unfolding of `hypergeom3F2Wigner`. -/
theorem hypergeom3F2Wigner_def (z : ℝ) :
    hypergeom3F2Wigner z = ∑' k : ℕ, hypergeom3F2WignerTerm z k := rfl

/-- Majumdar–Vergassola Wigner upper-edge Coulomb gas rate function `\bar{\Phi}_u`. -/
@[expose] def phiWignerMaxCoulomb (u : ℝ) : ℝ :=
  (u ^ 2 - 1) / 2 - Real.log (u * √2) + (1 / (4 * u ^ 2)) * hypergeom3F2Wigner (2 / u ^ 2)

/-- Definitional unfolding of `phiWignerMaxCoulomb`. -/
theorem phiWignerMaxCoulomb_def (u : ℝ) :
    phiWignerMaxCoulomb u =
      (u ^ 2 - 1) / 2 - Real.log (u * √2) +
        (1 / (4 * u ^ 2)) * hypergeom3F2Wigner (2 / u ^ 2) := rfl

/-- Reflected Wigner lower-edge Coulomb gas rate function `\bar{\Phi}_l(u) = \bar{\Phi}_u(-u)`. -/
@[expose] def phiWignerMinCoulomb (u : ℝ) : ℝ := phiWignerMaxCoulomb (-u)

/-- Definitional unfolding of `phiWignerMinCoulomb`. -/
theorem phiWignerMinCoulomb_def (u : ℝ) : phiWignerMinCoulomb u = phiWignerMaxCoulomb (-u) := rfl

/-- Reflected Wigner lower-edge RDT rate function `\bar{\zeta}_l(u) = \bar{\zeta}_u(-u)`. -/
@[expose] def zetaWignerMin (u : ℝ) : ℝ := zetaWignerMax (-u)

/-- Definitional unfolding of `zetaWignerMin`. -/
theorem zetaWignerMin_def (u : ℝ) : zetaWignerMin u = zetaWignerMax (-u) := rfl

private def hypergeom3F2Coeff (k : ℕ) : ℝ :=
  ((ascPochhammer ℝ k).eval 1 * (ascPochhammer ℝ k).eval 1 *
      (ascPochhammer ℝ k).eval (3 / 2)) /
    ((ascPochhammer ℝ k).eval 2 * (ascPochhammer ℝ k).eval 3 * (k.factorial : ℝ))

private lemma hypergeom3F2Term_eq (z : ℝ) (k : ℕ) :
    hypergeom3F2WignerTerm z k = hypergeom3F2Coeff k * z ^ k := rfl

private lemma hypergeom3F2Coeff_eq (k : ℕ) :
    hypergeom3F2Coeff k =
      2 * (ascPochhammer ℝ k).eval (3 / 2) /
        (((k + 1 : ℝ) * (k + 2 : ℝ)) * ((k + 1).factorial : ℝ)) := by
  have h1 : (ascPochhammer ℝ k).eval 1 = (k.factorial : ℝ) := ascPochhammer_eval_one ℝ k
  have h2 : (ascPochhammer ℝ k).eval 2 = ((k + 1).factorial : ℝ) := by
    have h := factorial_mul_ascPochhammer ℝ 1 k
    simpa [Nat.factorial_one, add_comm 1 k, one_add_one_eq_two] using h
  have h3 : (ascPochhammer ℝ k).eval 3 = ((k + 2).factorial : ℝ) / 2 := by
    have h := factorial_mul_ascPochhammer ℝ 2 k
    rw [Nat.factorial_two, Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num, add_comm 2 k] at h
    linarith
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1_eq : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hk2_eq : ((k + 2).factorial : ℝ) = (k + 2 : ℝ) * ((k + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hk1_ne : ((k + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
  dsimp [hypergeom3F2Coeff]
  rw [h1, h2, h3, hk2_eq]
  have hk1p : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2p : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hk_ne, hk1_ne, hk1p, hk2p]
  rw [hk1_eq]
  ring

private lemma ascPochhammer_three_halves_bounds (k : ℕ) :
    0 ≤ (ascPochhammer ℝ k).eval (3 / 2) ∧
      (ascPochhammer ℝ k).eval (3 / 2) ≤ ((k + 1).factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ (k + 1), Nat.cast_mul]
    push_cast
    refine ⟨mul_nonneg ih.1 (by positivity), ?_⟩
    have hk_le : (3 / 2 : ℝ) + k ≤ (k : ℝ) + 1 + 1 := by linarith
    rw [mul_comm ((k : ℝ) + 1 + 1)]
    exact mul_le_mul ih.2 hk_le (by positivity) (by positivity)

private lemma hypergeom3F2Coeff_bounds (k : ℕ) :
    0 ≤ hypergeom3F2Coeff k ∧
      hypergeom3F2Coeff k ≤ 2 / ((k + 1 : ℝ) * (k + 2 : ℝ)) ∧
      (k + 2 : ℝ) * (k + 1 : ℝ) * hypergeom3F2Coeff k ≤ 2 := by
  obtain ⟨hp_nn, hp_le⟩ := ascPochhammer_three_halves_bounds k
  have hk1_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [hypergeom3F2Coeff_eq]
  refine ⟨by positivity, ?_, ?_⟩
  · have hdiv : 2 * (ascPochhammer ℝ k).eval (3 / 2) / ((k + 1).factorial : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hk1_pos]; linarith
    calc 2 * (ascPochhammer ℝ k).eval (3 / 2) /
          (((k + 1 : ℝ) * (k + 2 : ℝ)) * ((k + 1).factorial : ℝ))
        = (2 * (ascPochhammer ℝ k).eval (3 / 2) / ((k + 1).factorial : ℝ)) /
            ((k + 1 : ℝ) * (k + 2 : ℝ)) := by
          rw [div_div, mul_comm ((k + 1).factorial : ℝ)]
      _ ≤ 2 / ((k + 1 : ℝ) * (k + 2 : ℝ)) := by gcongr
  · have hmul : (k + 2 : ℝ) * (k + 1 : ℝ) *
        (2 * (ascPochhammer ℝ k).eval (3 / 2) /
          (((k + 1 : ℝ) * (k + 2 : ℝ)) * ((k + 1).factorial : ℝ))) =
        2 * (ascPochhammer ℝ k).eval (3 / 2) / ((k + 1).factorial : ℝ) := by
      field_simp [(show (k + 1 : ℝ) ≠ 0 by positivity), (show (k + 2 : ℝ) ≠ 0 by positivity),
        hk1_pos.ne']
    rw [hmul, div_le_iff₀ hk1_pos]
    linarith

private lemma summable_hypergeom3F2_of_abs_le_one {z : ℝ} (hz : |z| ≤ 1) :
    Summable (hypergeom3F2WignerTerm z) := by
  have hsum_sq : Summable (fun k : ℕ ↦ (2 : ℝ) / ((k + 1 : ℝ) ^ 2)) := by
    have h := ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
      Nat.succ_injective).mul_left 2
    refine h.congr fun k ↦ ?_
    simp only [Function.comp_def, Nat.cast_succ]
    ring
  refine hsum_sq.of_norm_bounded fun k ↦ ?_
  obtain ⟨hc_nn, hc_le, _⟩ := hypergeom3F2Coeff_bounds k
  rw [hypergeom3F2Term_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nn, abs_pow]
  calc hypergeom3F2Coeff k * |z| ^ k
      ≤ hypergeom3F2Coeff k * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg z) hz) hc_nn
    _ ≤ 2 / ((k + 1 : ℝ) * (k + 2 : ℝ)) := by simpa only [mul_one] using hc_le
    _ ≤ 2 / ((k + 1 : ℝ) ^ 2) := by
        gcongr; nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]

/-- Absolute convergence of `_3F_2([1, 1, 3/2]; [2, 3]; z)` on `0 ≤ z ≤ 1`. -/
theorem summable_hypergeom3F2Wigner {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Summable (hypergeom3F2WignerTerm z) :=
  summable_hypergeom3F2_of_abs_le_one (abs_le.mpr ⟨by linarith, hz1⟩)

private lemma four_mul_choose_half_eq (k : ℕ) :
    4 * Ring.choose ((1 / 2 : ℝ) + (k + 1 : ℕ) - 1) (k + 1) =
      (k + 2 : ℝ) * (k + 1 : ℝ) * hypergeom3F2Coeff k := by
  have hchoose : Ring.choose ((1 / 2 : ℝ) + (k + 1 : ℕ) - 1) (k + 1) =
      ((k + 1).factorial : ℝ)⁻¹ * (ascPochhammer ℝ (k + 1)).eval (1 / 2) := by
    simp only [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_cast, Polynomial.ascPochhammer_smeval_eq_eval,
      smul_eq_mul]
    congr 2
    push_cast; ring
  have hpoch : (ascPochhammer ℝ (k + 1)).eval (1 / 2) =
      (1 / 2 : ℝ) * (ascPochhammer ℝ k).eval (3 / 2) := by
    rw [ascPochhammer_succ_left, eval_mul, eval_X,
      show (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) by simp,
      ascPochhammer_eval_comp, eval₂_add, eval₂_X, eval₂_one]
    norm_num
  have hk1_ne : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hchoose, hpoch, hypergeom3F2Coeff_eq]
  field_simp [hk1_ne, (show (k + 1 : ℝ) ≠ 0 by positivity), (show (k + 2 : ℝ) ≠ 0 by positivity)]
  ring

private lemma hasSum_secondDeriv_series {z : ℝ} (hz : |z| < 1) :
    HasSum (fun k : ℕ ↦ (k + 2 : ℝ) * (k + 1 : ℝ) * hypergeom3F2Coeff k * z ^ (k + 1))
      (4 * (1 / (1 - z) ^ (1 / 2 : ℝ) - 1)) := by
  have heball : z ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact hz
  have hbin := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)).hasSum_sub heball
  simp only [sub_zero] at hbin
  have h0 : (FormalMultilinearSeries.ofScalars ℝ
      (fun n : ℕ ↦ Ring.choose ((1 / 2 : ℝ) + (n : ℝ) - 1) n) 0) (fun _ ↦ z) = 1 := by
    rw [FormalMultilinearSeries.ofScalars_apply_eq]
    simp
  have hbin' : HasSum (fun n : ℕ ↦ Ring.choose ((1 / 2 : ℝ) + (n : ℝ) - 1) n * z ^ n)
      (1 / (1 - z) ^ (1 / 2 : ℝ)) := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hbin
  have hsplit := (hasSum_nat_add_iff' 1).mpr hbin'
  have hsum0 : ∑ i ∈ Finset.range 1, Ring.choose ((1 / 2 : ℝ) + (i : ℝ) - 1) i * z ^ i = 1 := by
    simp
  rw [hsum0] at hsplit
  have hscaled := hsplit.mul_left 4
  refine hscaled.congr_fun fun k ↦ ?_
  have hfour := four_mul_choose_half_eq k
  push_cast at hfour ⊢
  calc (k + 2 : ℝ) * (k + 1 : ℝ) * hypergeom3F2Coeff k * z ^ (k + 1)
      = (4 * Ring.choose ((1 / 2 : ℝ) + ((k : ℝ) + 1) - 1) (k + 1)) * z ^ (k + 1) := by
        rw [hfour]
    _ = 4 * (Ring.choose ((1 / 2 : ℝ) + ((k : ℝ) + 1) - 1) (k + 1) * z ^ (k + 1)) := by ring

/-- Closed-form evaluation of `_3F_2([1, 1, 3/2]; [2, 3]; z)` on `0 < z ≤ 1`. -/
theorem hypergeom3F2Wigner_eq_closed {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    hypergeom3F2Wigner z =
      (-8 * z * Real.log ((1 + √(1 - z)) / 2) + 4 * z + 8 * √(1 - z) - 8) / z ^ 2 := by
  let H : ℝ → ℝ := fun t ↦
    -8 * t * Real.log ((1 + √(1 - t)) / 2) + 4 * t + 8 * √(1 - t) - 8
  let H' : ℝ → ℝ := fun t ↦ -8 * Real.log ((1 + √(1 - t)) / 2)
  let H'' : ℝ → ℝ := fun t ↦ 4 / (√(1 - t) * (1 + √(1 - t)))
  have hH0 : H 0 = 0 := by simp [H]
  have hH'0 : H' 0 = 0 := by simp [H']
  have hH_deriv : ∀ t : ℝ, |t| < 1 → HasDerivAt H (H' t) t := by
    intro t ht
    have ht1 : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
    have hs_pos : 0 < √(1 - t) := Real.sqrt_pos.mpr ht1
    have hden_pos : 0 < (1 + √(1 - t)) / 2 := by linarith
    have hs_deriv : HasDerivAt (fun x : ℝ ↦ √(1 - x)) (-1 / (2 * √(1 - t))) t := by
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      exact (hsub.sqrt ht1.ne').congr_deriv (by ring)
    have hlog_deriv : HasDerivAt (fun x : ℝ ↦ Real.log ((1 + √(1 - x)) / 2))
        (-1 / (2 * √(1 - t) * (1 + √(1 - t)))) t := by
      have harg := ((hasDerivAt_const t (1 : ℝ)).fun_add hs_deriv).div_const 2
      refine (harg.log hden_pos.ne').congr_deriv ?_
      field_simp [hs_pos.ne', (by linarith : 1 + √(1 - t) ≠ 0)]; ring
    have hmul := ((hasDerivAt_id' t).const_mul (-8 : ℝ)).fun_mul hlog_deriv
    have hlin := (hasDerivAt_id' t).const_mul (4 : ℝ)
    have hsq := hs_deriv.const_mul (8 : ℝ)
    refine (((hmul.fun_add hlin).fun_add hsq).sub_const 8).congr_deriv ?_
    have hsq' : √(1 - t) ^ 2 = 1 - t := Real.sq_sqrt ht1.le
    change -8 * 1 * Real.log ((1 + √(1 - t)) / 2) +
        -8 * t * (-1 / (2 * √(1 - t) * (1 + √(1 - t)))) + 4 * 1 +
        8 * (-1 / (2 * √(1 - t))) = H' t
    dsimp [H']
    field_simp [hs_pos.ne', (by linarith : 1 + √(1 - t) ≠ 0)]
    linear_combination 8 * hsq'
  have hH'_deriv : ∀ t : ℝ, |t| < 1 → HasDerivAt H' (H'' t) t := by
    intro t ht
    have ht1 : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
    have hs_pos : 0 < √(1 - t) := Real.sqrt_pos.mpr ht1
    have hden_pos : 0 < (1 + √(1 - t)) / 2 := by linarith
    have hs_deriv : HasDerivAt (fun x : ℝ ↦ √(1 - x)) (-1 / (2 * √(1 - t))) t := by
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      exact (hsub.sqrt ht1.ne').congr_deriv (by ring)
    have hlog_deriv :=
      (((hasDerivAt_const t (1 : ℝ)).fun_add hs_deriv).div_const 2).log hden_pos.ne'
    refine (hlog_deriv.const_mul (-8 : ℝ)).congr_deriv ?_
    dsimp [H'']
    field_simp [hs_pos.ne', (by linarith : 1 + √(1 - t) ≠ 0)]; ring
  have hH_on_open : ∀ z₀ ∈ Set.Ioo (0 : ℝ) 1, hypergeom3F2Wigner z₀ = H z₀ / z₀ ^ 2 := by
    intro z₀ hz₀
    let r : ℝ := (1 + z₀) / 2
    have hr0 : 0 < r := by dsimp [r]; linarith [hz₀.1]
    have hr1 : r < 1 := by dsimp [r]; linarith [hz₀.2]
    have hz₀_r : z₀ < r := by dsimp [r]; linarith [hz₀.2]
    let u : ℕ → ℝ := fun k ↦ 2 * r ^ k
    have hu : Summable u := (summable_geometric_of_lt_one hr0.le hr1).mul_left 2
    let S : ℝ → ℝ := fun t ↦ ∑' k : ℕ, hypergeom3F2Coeff k * t ^ (k + 2)
    let S₁ : ℝ → ℝ := fun t ↦ ∑' k : ℕ, (k + 2 : ℝ) * hypergeom3F2Coeff k * t ^ (k + 1)
    let S₂ : ℝ → ℝ := fun t ↦
      ∑' k : ℕ, (k + 2 : ℝ) * (k + 1 : ℝ) * hypergeom3F2Coeff k * t ^ k
    have hS_deriv : ∀ t ∈ Metric.ball (0 : ℝ) r, HasDerivAt S (S₁ t) t := fun t ht ↦ by
      refine hasDerivAt_tsum_of_isPreconnected
        (g := fun (k : ℕ) t ↦ hypergeom3F2Coeff k * t ^ (k + 2))
        (g' := fun (k : ℕ) t ↦ (k + 2 : ℝ) * hypergeom3F2Coeff k * t ^ (k + 1))
        hu Metric.isOpen_ball (convex_ball (0 : ℝ) r).isPreconnected
        ?_ ?_ (Metric.mem_ball_self hr0) ?_ ht
      · intro k y _
        have hp := hasDerivAt_pow (k + 2) y
        refine (hp.const_mul (hypergeom3F2Coeff k)).congr_deriv ?_
        push_cast; ring
      · intro k y hy
        have hyr : |y| ≤ r := (by simpa [Real.dist_eq] using hy : |y| < r).le
        obtain ⟨hc_nn, _, h2_le⟩ := hypergeom3F2Coeff_bounds k
        have h1_le : (k + 2 : ℝ) * hypergeom3F2Coeff k ≤ 2 := by
          have hk1 : (1 : ℝ) ≤ k + 1 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
          have hnn : 0 ≤ (k + 2 : ℝ) * hypergeom3F2Coeff k := by positivity
          have h := mul_le_mul_of_nonneg_left hk1 hnn
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg hc_nn, abs_pow]
        calc (k + 2 : ℝ) * hypergeom3F2Coeff k * |y| ^ (k + 1)
            ≤ 2 * r ^ (k + 1) := mul_le_mul h1_le (pow_le_pow_left₀ (abs_nonneg y) hyr _)
              (by positivity) (by norm_num)
          _ ≤ 2 * r ^ k := by
              have : r ^ (k + 1) ≤ r ^ k := pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_succ k)
              linarith
      · simp [summable_zero]
    have hS1_deriv : ∀ t ∈ Metric.ball (0 : ℝ) r, HasDerivAt S₁ (S₂ t) t := fun t ht ↦ by
      refine hasDerivAt_tsum_of_isPreconnected
        (g := fun (k : ℕ) t ↦ (k + 2 : ℝ) * hypergeom3F2Coeff k * t ^ (k + 1))
        (g' := fun (k : ℕ) t ↦ (k + 2 : ℝ) * (k + 1 : ℝ) * hypergeom3F2Coeff k * t ^ k)
        hu Metric.isOpen_ball (convex_ball (0 : ℝ) r).isPreconnected
        ?_ ?_ (Metric.mem_ball_self hr0) ?_ ht
      · intro k y _
        have hp := hasDerivAt_pow (k + 1) y
        refine (hp.const_mul ((k + 2 : ℝ) * hypergeom3F2Coeff k)).congr_deriv ?_
        push_cast; ring
      · intro k y hy
        have hyr : |y| ≤ r := (by simpa [Real.dist_eq] using hy : |y| < r).le
        obtain ⟨hc_nn, _, h2_le⟩ := hypergeom3F2Coeff_bounds k
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity), abs_of_nonneg hc_nn, abs_pow]
        exact mul_le_mul h2_le (pow_le_pow_left₀ (abs_nonneg y) hyr _) (by positivity) (by norm_num)
      · simp [summable_zero]
    have hS2_eq : ∀ t ∈ Metric.ball (0 : ℝ) r, H'' t = S₂ t := fun t ht ↦ by
      have htr : |t| < r := by simpa [Real.dist_eq] using ht
      have ht1 : |t| < 1 := htr.trans hr1
      rcases eq_or_ne t 0 with rfl | ht0
      · have h0 : H'' 0 = 2 := by dsimp [H'']; norm_num
        have hS0 : S₂ 0 = 2 := by
          have hsum0 : HasSum
              (fun k : ℕ ↦ (k + 2 : ℝ) * (k + 1 : ℝ) * hypergeom3F2Coeff k * (0 : ℝ) ^ k) 2 := by
            have heq :
                (fun k : ℕ ↦ (k + 2 : ℝ) * (k + 1 : ℝ) * hypergeom3F2Coeff k * (0 : ℝ) ^ k) =
                (fun k : ℕ ↦ if k = 0 then (2 : ℝ) else 0) := by
              funext k; cases k with
              | zero => simp [hypergeom3F2Coeff]
              | succ k => simp
            rw [heq]
            simpa using hasSum_ite_eq (0 : ℕ) (2 : ℝ)
          exact hsum0.tsum_eq
        rw [h0, hS0]
      · have hs := (hasSum_secondDeriv_series ht1).div_const t
        have heq :
            (fun k : ℕ ↦ ((k + 2 : ℝ) * (k + 1 : ℝ) * hypergeom3F2Coeff k * t ^ (k + 1)) / t) =
            fun k : ℕ ↦ (k + 2 : ℝ) * (k + 1 : ℝ) * hypergeom3F2Coeff k * t ^ k := by
          funext k; rw [pow_succ]; field_simp [ht0]
        rw [heq] at hs
        have htsum : S₂ t = 4 * (1 / (1 - t) ^ (1 / 2 : ℝ) - 1) / t := hs.tsum_eq
        rw [htsum, ← Real.sqrt_eq_rpow]
        have h1t : 0 < 1 - t := by linarith [(abs_lt.mp ht1).2]
        have hsq : √(1 - t) ^ 2 = 1 - t := Real.sq_sqrt h1t.le
        have hsqrt_pos : 0 < √(1 - t) := Real.sqrt_pos.mpr h1t
        dsimp [H'']
        field_simp [hsqrt_pos.ne', (by linarith : 1 + √(1 - t) ≠ 0), ht0]
        linear_combination hsq
    have hdiff1 : ∀ t ∈ Metric.ball (0 : ℝ) r, H' t = S₁ t := by
      have hdiffOn : DifferentiableOn ℝ (fun u ↦ H' u - S₁ u) (Metric.ball (0 : ℝ) r) :=
        fun y hy ↦
          ((hH'_deriv y ((by simpa [Real.dist_eq] using hy : |y| < r).trans hr1)).fun_sub
            (hS1_deriv y hy)).differentiableAt.differentiableWithinAt
      have hderiv : ∀ y ∈ Metric.ball (0 : ℝ) r, deriv (fun u ↦ H' u - S₁ u) y = 0 := fun y hy ↦ by
        have h1 := hH'_deriv y ((by simpa [Real.dist_eq] using hy : |y| < r).trans hr1)
        have h2 := hS1_deriv y hy
        have hsub := h1.fun_sub h2
        rw [hS2_eq y hy, sub_self] at hsub
        exact hsub.deriv
      have h0 : H' 0 - S₁ 0 = 0 := by simp [H', S₁]
      intro t ht
      have hconst := (Metric.isOpen_ball (x := (0 : ℝ)) (ε := r)).is_const_of_deriv_eq_zero
        (convex_ball (0 : ℝ) r).isPreconnected hdiffOn hderiv ht (Metric.mem_ball_self hr0)
      linarith
    have hdiff0 : ∀ t ∈ Metric.ball (0 : ℝ) r, H t = S t := by
      have hdiffOn : DifferentiableOn ℝ (fun u ↦ H u - S u) (Metric.ball (0 : ℝ) r) :=
        fun y hy ↦
          ((hH_deriv y ((by simpa [Real.dist_eq] using hy : |y| < r).trans hr1)).fun_sub
            (hS_deriv y hy)).differentiableAt.differentiableWithinAt
      have hderiv : ∀ y ∈ Metric.ball (0 : ℝ) r, deriv (fun u ↦ H u - S u) y = 0 := fun y hy ↦ by
        have h1 := hH_deriv y ((by simpa [Real.dist_eq] using hy : |y| < r).trans hr1)
        have h2 := hS_deriv y hy
        have hsub := h1.fun_sub h2
        rw [hdiff1 y hy, sub_self] at hsub
        exact hsub.deriv
      have h0 : H 0 - S 0 = 0 := by simp [H, S]
      intro t ht
      have hconst := (Metric.isOpen_ball (x := (0 : ℝ)) (ε := r)).is_const_of_deriv_eq_zero
        (convex_ball (0 : ℝ) r).isPreconnected hdiffOn hderiv ht (Metric.mem_ball_self hr0)
      linarith
    have hz₀_ball : z₀ ∈ Metric.ball (0 : ℝ) r := by
      simpa [Real.dist_eq, abs_of_pos hz₀.1] using hz₀_r
    have hHz₀ := hdiff0 z₀ hz₀_ball
    have hS_factor : S z₀ = z₀ ^ 2 * hypergeom3F2Wigner z₀ := by
      dsimp only [S]
      rw [hypergeom3F2Wigner_def, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [hypergeom3F2Term_eq, pow_add]; ring
    rw [hS_factor] at hHz₀
    rw [hHz₀]
    field_simp [hz₀.1.ne']
  rcases eq_or_lt_of_le hz1 with rfl | hz1_lt
  · have hbound_sum : Summable hypergeom3F2Coeff := by
      have h := summable_hypergeom3F2Wigner zero_le_one le_rfl
      refine h.congr fun k ↦ ?_
      rw [hypergeom3F2Term_eq, one_pow, mul_one]
    have hlim_lhs : Tendsto hypergeom3F2Wigner (𝓝[<] 1) (𝓝 (hypergeom3F2Wigner 1)) := by
      rw [show hypergeom3F2Wigner = fun z ↦ ∑' k : ℕ, hypergeom3F2Coeff k * z ^ k from
        funext fun z ↦ by simp only [hypergeom3F2Wigner_def, hypergeom3F2Term_eq]]
      refine tendsto_tsum_of_dominated_convergence hbound_sum (fun k ↦ ?_) ?_
      · exact (continuous_const.mul (continuous_id.pow k)).continuousWithinAt
      · have hIoo : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
        filter_upwards [hIoo] with t ht k
        obtain ⟨hc_nn, _, _⟩ := hypergeom3F2Coeff_bounds k
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nn, abs_pow, abs_of_pos ht.1]
        exact mul_le_of_le_one_right hc_nn (pow_le_one₀ ht.1.le ht.2.le)
    have hlim_rhs : Tendsto (fun t : ℝ ↦ H t / t ^ 2) (𝓝[<] 1) (𝓝 (H 1 / 1 ^ 2)) := by
      refine ContinuousWithinAt.div ?_ (continuousWithinAt_id.pow 2) (by norm_num)
      have hpos : (0 : ℝ) < (1 + √(1 - 1)) / 2 := by norm_num
      fun_prop (disch := exact hpos.ne')
    have h_eq_ev : ∀ᶠ t in 𝓝[<] (1 : ℝ), hypergeom3F2Wigner t = H t / t ^ 2 := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      exact hH_on_open t ht
    exact tendsto_nhds_unique (hlim_lhs.congr' h_eq_ev) hlim_rhs
  · exact hH_on_open z ⟨hz0, hz1_lt⟩

/-- Exact agreement between the Majumdar–Vergassola Wigner upper-edge Coulomb gas rate function
and `zetaWignerMax` for all `√2 ≤ u`. -/
theorem phiWignerMaxCoulomb_eq_zetaWignerMax {u : ℝ} (hu : √2 ≤ u) :
    phiWignerMaxCoulomb u = zetaWignerMax u := by
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hu_pos : 0 < u := lt_of_lt_of_le hsqrt2_pos hu
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu2_ge : 2 ≤ u ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hz0 : 0 < 2 / u ^ 2 := by positivity
  have hz1 : 2 / u ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hu_pos)).mpr hu2_ge
  let s := √(u ^ 2 - 2)
  have hs_eq : √(1 - 2 / u ^ 2) = s / u := by
    have hdiv : 1 - 2 / u ^ 2 = (u ^ 2 - 2) / u ^ 2 := by field_simp [hu_pos.ne']
    rw [hdiv, Real.sqrt_div (sub_nonneg.mpr hu2_ge), Real.sqrt_sq hu_pos.le]
  have hG := hypergeom3F2Wigner_eq_closed hz0 hz1
  rw [hs_eq] at hG
  have hpos_arg1 : 0 < (u + s) / (2 * u) := by
    have : 0 ≤ s := Real.sqrt_nonneg _; positivity
  have hpos_arg2 : 0 < u * √2 := by positivity
  have hpos_arg3 : 0 < (u + s) / √2 := by
    have : 0 ≤ s := Real.sqrt_nonneg _; positivity
  have hlog_comb : Real.log (u * √2) + Real.log ((1 + s / u) / 2) = Real.log ((u + s) / √2) := by
    have h1 : (1 + s / u) / 2 = (u + s) / (2 * u) := by field_simp [hu_pos.ne']
    have h2' : (u * √2) * ((u + s) / (2 * u)) = (u + s) / √2 := by
      field_simp [hu_pos.ne', hsqrt2_pos.ne']; rw [h2]; ring
    rw [h1, ← Real.log_mul hpos_arg2.ne' hpos_arg1.ne', h2']
  have hterm : (1 / (4 * u ^ 2)) * hypergeom3F2Wigner (2 / u ^ 2) =
      -Real.log ((1 + s / u) / 2) + 1 / 2 + u * s / 2 - u ^ 2 / 2 := by
    rw [hG]
    field_simp [hu_pos.ne']
    ring
  rw [phiWignerMaxCoulomb_def, zetaWignerMax_eq_closed hu, hterm]
  linear_combination -hlog_comb

/-- Lower-edge symmetry agreement for the Wigner ensemble (`\bar{\Phi}_l(u) = \bar{\zeta}_l(u)`)
for all `u ≤ -√2`. -/
theorem phiWignerMinCoulomb_eq_zetaWignerMin {u : ℝ} (hu : u ≤ -√2) :
    phiWignerMinCoulomb u = zetaWignerMin u := by
  rw [phiWignerMinCoulomb_def, zetaWignerMin_def]
  exact phiWignerMaxCoulomb_eq_zetaWignerMax (by linarith)

/-- Concrete exterior Wigner witness at `u = 2` (upper edge) and `u = -2` (lower edge). -/
theorem wigner_coulomb_witness_two :
    phiWignerMaxCoulomb 2 = zetaWignerMax 2 ∧ 0 < phiWignerMaxCoulomb 2 ∧
      phiWignerMinCoulomb (-2) = zetaWignerMin (-2) := by
  have hsqrt2_lt : √(2 : ℝ) < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have heq := phiWignerMaxCoulomb_eq_zetaWignerMax hsqrt2_lt.le
  have hpos := zetaWignerMax_pos_of_gt hsqrt2_lt
  have hmin := phiWignerMinCoulomb_eq_zetaWignerMin (by linarith : (-2 : ℝ) ≤ -√2)
  exact ⟨heq, heq ▸ hpos, hmin⟩

end WignerCoulomb

end Papers.arxiv_2606_25501
