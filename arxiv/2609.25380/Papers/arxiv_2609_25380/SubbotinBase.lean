module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Eichelsbacher, "Stein Solution
   Factors via Mills Ratios: Affine Birth Rates and Symmetric Potential Distributions",
   arXiv:2609.25380 (v1), https://arxiv.org/abs/2609.25380. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25380.ContinuousFactors
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.GeneralizedNormal.Basic
public import TauCeti.Probability.Distributions.GeneralizedNormal.Cdf

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Tricomi

/-!
# Even-Power and Subbotin Stein Solution Factors

Formalization under standard Lean axioms of the Subbotin potentials, smooth regime `β ≥ 2`, and
even-power / quartic / Curie--Weiss specializations in Section 8 of Peter Eichelsbacher, *Stein
Solution Factors via Mills Ratios: Affine Birth Rates and Symmetric Potential Distributions*
(`arXiv:2609.25380v1`):

1. **Subbotin (exponential-power) potentials, normalization, density, CDF, and calculus**:
   definition of `subbotinPotential β lam x = lam * |x| ^ β`, identification of the associated
   probability law with `TauCeti.Probability.generalizedNormalMeasure`, exact formulas for the
   normalizing constant, density, cumulative distribution function (via `TauCeti.regularizedGamma`),
   and Kolmogorov envelope, together with `C¹` global regularity for `β > 1` and smooth higher-order
   derivatives away from the origin.
2. **Smooth regime `β ≥ 2` and polynomial specializations**: verification of `IsSymmetricPotential`,
   `IsConvexUnimodalPotential`, `IsReciprocalDriftConvexPotential`, and `HasOneCrossingPotential`
   for `subbotinPotential β lam` (`2 ≤ β`, `0 < lam`), exact Kolmogorov factor
   `Γ(1 / β) / (2 * β * lam ^ (1 / β))` and sharp unit first-order Stein factors, classical
   Rapin--Swan normalization `lam = (β * (β - 1))⁻¹`, and specializations to even-power targets
   `lam * x ^ (2 * k)`, quartic targets `lam * x ^ 4`, and the critical Curie--Weiss potential
   `x ^ 4 / 12`.

## Main declarations

* `Papers.«arxiv-2609.25380».subbotinPotential`,
  `Papers.«arxiv-2609.25380».integrable_exp_neg_subbotinPotential`,
  `Papers.«arxiv-2609.25380».subbotin_symmetricPotentialNorm`,
  `Papers.«arxiv-2609.25380».subbotin_symmetricPotentialPDF`,
  `Papers.«arxiv-2609.25380».subbotin_symmetricPotentialCDF`,
  `Papers.«arxiv-2609.25380».contDiff_one_subbotinPotential`: Subbotin potential definitions,
  generalized normal identification, and `C¹` calculus.
* `Papers.«arxiv-2609.25380».isSymmetricPotential_subbotin`,
  `Papers.«arxiv-2609.25380».isConvexUnimodalPotential_subbotin`,
  `Papers.«arxiv-2609.25380».isReciprocalDriftConvexPotential_subbotin`,
  `Papers.«arxiv-2609.25380».hasOneCrossingPotential_subbotin`,
  `Papers.«arxiv-2609.25380».subbotin_kolmogorovFactor_of_two_le`,
  `Papers.«arxiv-2609.25380».subbotin_firstOrder_sharp_of_two_le`,
  `Papers.«arxiv-2609.25380».subbotin_classical_factors_of_two_le`,
  `Papers.«arxiv-2609.25380».evenPower_kolmogorovFactor`,
  `Papers.«arxiv-2609.25380».quartic_kolmogorovFactor`,
  `Papers.«arxiv-2609.25380».curieWeiss_kolmogorovFactor`: smooth Subbotin (`β ≥ 2`), classical
  Subbotin parameterization, even-power, quartic, and critical Curie--Weiss Stein solution factors.

## Source correspondence

Formalizes Section 8 (`\label{sec:continuous-examples}`, including `\label{rem:power-exponential}`)
of `MillsBirthDeath_Symmetric.tex`.

-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2609_25380

/-! ### 1. Subbotin Potentials, Generalized Normal Identification, and Calculus -/

section SubbotinBasics

/-- The scaled Subbotin (exponential-power) potential `V(x) = lam * |x| ^ β`. -/
def subbotinPotential (β lam x : ℝ) : ℝ := lam * |x| ^ β

/-- Definitional equation for `subbotinPotential`. -/
theorem subbotinPotential_def (β lam : ℝ) :
    subbotinPotential β lam = fun x : ℝ ↦ lam * |x| ^ β := rfl

/-- Pointwise evaluation of `subbotinPotential β lam x`. -/
@[simp, grind =] theorem subbotinPotential_apply (β lam x : ℝ) :
    subbotinPotential β lam x = lam * |x| ^ β := rfl

/-- Symmetry `V(-x) = V(x)` for `subbotinPotential β lam`. -/
theorem subbotinPotential_even (β lam : ℝ) : Function.Even (subbotinPotential β lam) := by
  intro x
  simp [subbotinPotential_apply]

/-- Normalization `V(0) = 0` for `subbotinPotential β lam` when `β > 0`. -/
theorem subbotinPotential_zero {β : ℝ} (hβ : 0 < β) (lam : ℝ) :
    subbotinPotential β lam 0 = 0 := by
  simp [subbotinPotential_apply, Real.zero_rpow hβ.ne']

private lemma generalizedNormalPDFReal_subbotin_eq {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (x : ℝ) :
    TauCeti.Probability.generalizedNormalPDFReal 0 (lam ^ (-1 / β)) β x =
      (β * lam ^ (1 / β) / (2 * Real.Gamma (1 / β))) *
        Real.exp (-subbotinPotential β lam x) := by
  have hs : 0 < lam ^ (-1 / β) := Real.rpow_pos_of_pos hlam _
  have habs : |(x - 0) / lam ^ (-1 / β)| ^ β = lam * |x| ^ β := by
    rw [sub_zero, abs_div, abs_of_pos hs, Real.div_rpow (abs_nonneg x) hs.le,
      ← Real.rpow_mul hlam.le, neg_div, one_div, neg_mul, inv_mul_cancel₀ hβ.ne',
      Real.rpow_neg_one, div_inv_eq_mul, mul_comm]
  have hΓ : 0 < Real.Gamma (1 / β) := Real.Gamma_pos_of_pos (one_div_pos.mpr hβ)
  have hpref : β / (2 * lam ^ (-1 / β) * Real.Gamma β⁻¹) =
      β * lam ^ (1 / β) / (2 * Real.Gamma (1 / β)) := by
    rw [one_div, neg_div, Real.rpow_neg hlam.le]
    field_simp [hΓ.ne']
  rw [TauCeti.Probability.generalizedNormalPDFReal_of_pos hs hβ, habs, hpref,
    subbotinPotential_apply]

/-- Integrability of `exp (-lam * |x| ^ β)` on `ℝ` for `β > 0` and `lam > 0`. -/
theorem integrable_exp_neg_subbotinPotential {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    Integrable (fun x : ℝ ↦ Real.exp (-subbotinPotential β lam x)) volume := by
  let c : ℝ := β * lam ^ (1 / β) / (2 * Real.Gamma (1 / β))
  have hΓ : 0 < Real.Gamma (1 / β) := Real.Gamma_pos_of_pos (one_div_pos.mpr hβ)
  have hc : c ≠ 0 := by
    have : 0 < c := by positivity
    exact this.ne'
  have hint : Integrable (fun x : ℝ ↦ c * Real.exp (-subbotinPotential β lam x)) volume := by
    have heq : (fun x : ℝ ↦ c * Real.exp (-subbotinPotential β lam x)) =
        TauCeti.Probability.generalizedNormalPDFReal 0 (lam ^ (-1 / β)) β := by
      ext x
      exact (generalizedNormalPDFReal_subbotin_eq hβ hlam x).symm
    rw [heq]
    exact TauCeti.Probability.integrable_generalizedNormalPDFReal 0 (lam ^ (-1 / β)) β
  simpa only [inv_mul_cancel_left₀ hc] using hint.const_mul c⁻¹

/-- Normalizing constant `Z_{β, lam} = 2 * Γ(1 / β) / (β * lam ^ (1 / β))` for `β, lam > 0`. -/
theorem subbotin_symmetricPotentialNorm {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    symmetricPotentialNorm (subbotinPotential β lam) =
      2 * Real.Gamma (1 / β) / (β * lam ^ (1 / β)) := by
  let c : ℝ := β * lam ^ (1 / β) / (2 * Real.Gamma (1 / β))
  have hs : 0 < lam ^ (-1 / β) := Real.rpow_pos_of_pos hlam _
  have hΓ : 0 < Real.Gamma (1 / β) := Real.Gamma_pos_of_pos (one_div_pos.mpr hβ)
  have hc_pos : 0 < c := by positivity
  have hint1 : ∫ x : ℝ, c * Real.exp (-subbotinPotential β lam x) = 1 := by
    have heq : (fun x : ℝ ↦ c * Real.exp (-subbotinPotential β lam x)) =
        TauCeti.Probability.generalizedNormalPDFReal 0 (lam ^ (-1 / β)) β := by
      ext x
      exact (generalizedNormalPDFReal_subbotin_eq hβ hlam x).symm
    rw [heq]
    have : IsProbabilityMeasure
        (TauCeti.Probability.generalizedNormalMeasure 0 (lam ^ (-1 / β)) β) :=
      TauCeti.Probability.isProbabilityMeasure_generalizedNormalMeasure hs hβ 0
    have hint_gn := TauCeti.Probability.integrable_generalizedNormalPDFReal 0 (lam ^ (-1 / β)) β
    have hnonneg_gn : 0 ≤
        ∫ x : ℝ, TauCeti.Probability.generalizedNormalPDFReal 0 (lam ^ (-1 / β)) β x :=
      integral_nonneg fun x ↦ TauCeti.Probability.generalizedNormalPDFReal_nonneg 0 _ β x
    have hofReal : ENNReal.ofReal
        (∫ x : ℝ, TauCeti.Probability.generalizedNormalPDFReal 0 (lam ^ (-1 / β)) β x) =
        TauCeti.Probability.generalizedNormalMeasure 0 (lam ^ (-1 / β)) β Set.univ := by
      rw [← setIntegral_univ, ofReal_integral_eq_lintegral_ofReal hint_gn.integrableOn
        (ae_of_all _ fun x ↦ TauCeti.Probability.generalizedNormalPDFReal_nonneg 0 _ β x),
        TauCeti.Probability.generalizedNormalMeasure_eq_withDensity,
        withDensity_apply _ MeasurableSet.univ]
      simp_rw [TauCeti.Probability.generalizedNormalPDF_eq_ofReal]
    rw [← ENNReal.toReal_ofReal hnonneg_gn, hofReal, measure_univ, ENNReal.toReal_one]
  rw [integral_const_mul, ← symmetricPotentialNorm_def] at hint1
  have hZ : symmetricPotentialNorm (subbotinPotential β lam) = c⁻¹ :=
    eq_inv_of_mul_eq_one_right hint1
  rw [hZ, inv_div]

/-- Identification of `symmetricPotentialPDF (subbotinPotential β lam)` with
`TauCeti.Probability.generalizedNormalPDFReal 0 (lam ^ (-1 / β)) β`. -/
theorem subbotin_symmetricPotentialPDF {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (x : ℝ) :
    symmetricPotentialPDF (subbotinPotential β lam) x =
      TauCeti.Probability.generalizedNormalPDFReal 0 (lam ^ (-1 / β)) β x := by
  rw [symmetricPotentialPDF_apply, subbotin_symmetricPotentialNorm hβ hlam, inv_div,
    generalizedNormalPDFReal_subbotin_eq hβ hlam]

/-- Explicit density formula `p_{β, lam}(x) = β * lam ^ (1 / β) / (2 * Γ(1 / β)) *
exp (-lam * |x| ^ β)` for `β > 0` and `lam > 0`. -/
theorem subbotin_symmetricPotentialPDF_eq {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (x : ℝ) :
    symmetricPotentialPDF (subbotinPotential β lam) x =
      β * lam ^ (1 / β) / (2 * Real.Gamma (1 / β)) * Real.exp (-lam * |x| ^ β) := by
  rw [subbotin_symmetricPotentialPDF hβ hlam, generalizedNormalPDFReal_subbotin_eq hβ hlam,
    subbotinPotential_apply]
  ring_nf

/-- Cumulative distribution function `F_{β, lam}(x) = (1 + sign x * P(1 / β, lam * |x| ^ β)) / 2`
for `β > 0` and `lam > 0`. -/
theorem subbotin_symmetricPotentialCDF {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (x : ℝ) :
    symmetricPotentialCDF (subbotinPotential β lam) x =
      (1 + Real.sign x * TauCeti.regularizedGamma (1 / β) (lam * |x| ^ β)) / 2 := by
  have hs : 0 < lam ^ (-1 / β) := Real.rpow_pos_of_pos hlam _
  let μ := TauCeti.Probability.generalizedNormalMeasure 0 (lam ^ (-1 / β)) β
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_generalizedNormalMeasure hs hβ 0
  have hint_on : IntegrableOn
      (TauCeti.Probability.generalizedNormalPDFReal 0 (lam ^ (-1 / β)) β) (Set.Iic x) volume :=
    (TauCeti.Probability.integrable_generalizedNormalPDFReal 0 (lam ^ (-1 / β)) β).integrableOn
  have hofReal : ENNReal.ofReal
      (∫ t in Set.Iic x, TauCeti.Probability.generalizedNormalPDFReal 0 (lam ^ (-1 / β)) β t) =
      μ (Set.Iic x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_of_all _ fun t ↦ TauCeti.Probability.generalizedNormalPDFReal_nonneg 0 _ β t)]
    dsimp only [μ]
    rw [TauCeti.Probability.generalizedNormalMeasure_eq_withDensity,
      withDensity_apply _ measurableSet_Iic]
    simp_rw [TauCeti.Probability.generalizedNormalPDF_eq_ofReal]
  have hnonneg : 0 ≤
      ∫ t in Set.Iic x, TauCeti.Probability.generalizedNormalPDFReal 0 (lam ^ (-1 / β)) β t :=
    integral_nonneg fun t ↦ TauCeti.Probability.generalizedNormalPDFReal_nonneg 0 _ β t
  have hcdf_eq :
      (∫ t in Set.Iic x, TauCeti.Probability.generalizedNormalPDFReal 0 (lam ^ (-1 / β)) β t) =
      cdf μ x := by
    rw [← ENNReal.toReal_ofReal hnonneg, hofReal, cdf_eq_real]
    rfl
  have habs : |x / lam ^ (-1 / β)| ^ β = lam * |x| ^ β := by
    rw [abs_div, abs_of_pos hs, Real.div_rpow (abs_nonneg x) hs.le,
      ← Real.rpow_mul hlam.le, neg_div, one_div, neg_mul, inv_mul_cancel₀ hβ.ne',
      Real.rpow_neg_one, div_inv_eq_mul, mul_comm]
  rw [symmetricPotentialCDF_apply]
  simp_rw [subbotin_symmetricPotentialPDF hβ hlam]
  rw [hcdf_eq, TauCeti.Probability.cdf_generalizedNormalMeasure_eq hs hβ x, sub_zero, one_div, habs]

/-- Pointwise Kolmogorov envelope formula for `subbotinPotential β lam` (`β > 0`, `lam > 0`). -/
theorem subbotin_symmetricPotentialEnvelope_eq {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (x : ℝ) :
    symmetricPotentialEnvelope (subbotinPotential β lam) x =
      Real.Gamma (1 / β) / (2 * β * lam ^ (1 / β)) *
        (Real.exp (lam * |x| ^ β) *
          (1 - TauCeti.regularizedGamma (1 / β) (lam * |x| ^ β) ^ 2)) := by
  let a := 1 / β
  let u := lam * |x| ^ β
  let P := TauCeti.regularizedGamma a u
  have hsignP : (Real.sign x * P) ^ 2 = P ^ 2 := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [sign_of_neg hx]
      ring
    · have hu0 : u = 0 := by simp [u, Real.zero_rpow hβ.ne']
      have hP0 : P = 0 := by simp [P, hu0]
      simp [hP0]
    · rw [sign_of_pos hx]
      ring
  have hnum : symmetricPotentialCDF (subbotinPotential β lam) x *
      (1 - symmetricPotentialCDF (subbotinPotential β lam) x) = (1 - P ^ 2) / 4 := by
    rw [subbotin_symmetricPotentialCDF hβ hlam x]
    dsimp only [a, u, P]
    calc
      (1 + Real.sign x * P) / 2 * (1 - (1 + Real.sign x * P) / 2)
          = (1 - (Real.sign x * P) ^ 2) / 4 := by ring
      _ = (1 - P ^ 2) / 4 := by rw [hsignP]
  have hΓ : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos (one_div_pos.mpr hβ)).ne'
  have hlam_a : lam ^ a ≠ 0 := (Real.rpow_pos_of_pos hlam a).ne'
  rw [symmetricPotentialEnvelope_apply, hnum, subbotin_symmetricPotentialPDF_eq hβ hlam x]
  dsimp only [a, u, P]
  rw [show -lam * |x| ^ β = -(lam * |x| ^ β) by ring, Real.exp_neg]
  field_simp [hβ.ne', hlam_a, hΓ, Real.exp_ne_zero u]
  ring

private lemma not_integrable_exp_neg_subbotin {β lam : ℝ} (h : ¬ (0 < β ∧ 0 < lam)) :
    ¬ Integrable (fun y : ℝ ↦ Real.exp (-subbotinPotential β lam y)) volume := by
  intro hint
  by_cases hlam : 0 < lam
  · have hβ : β ≤ 0 := not_lt.mp fun hβ' ↦ h ⟨hβ', hlam⟩
    have hint1 : IntegrableOn (fun _ : ℝ ↦ Real.exp (-lam)) (Set.Ioi 1) volume := by
      refine Integrable.mono' hint.integrableOn (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
      have hy_rpow : |y| ^ β ≤ 1 := by
        rw [abs_of_pos (zero_lt_one.trans hy)]
        exact Real.rpow_le_one_of_one_le_of_nonpos hy.le hβ
      have hle_exp : Real.exp (-lam) ≤ Real.exp (-subbotinPotential β lam y) := by
        rw [subbotinPotential_apply]
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_right hlam.le hy_rpow))
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hle_exp
    rw [integrableOn_const_iff] at hint1
    rcases hint1 with h0 | hlt
    · exact absurd h0 (by simp [Real.exp_ne_zero])
    · rw [Real.volume_Ioi] at hlt
      exact lt_irrefl ⊤ hlt
  · have hle : lam ≤ 0 := not_lt.mp hlam
    have hint1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi 1) volume := by
      refine Integrable.mono' hint.integrableOn (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
      have hV_nonpos : subbotinPotential β lam y ≤ 0 := by
        rw [subbotinPotential_apply]
        exact mul_nonpos_of_nonpos_of_nonneg hle (Real.rpow_nonneg (abs_nonneg y) β)
      have hle_exp : (1 : ℝ) ≤ Real.exp (-subbotinPotential β lam y) :=
        Real.one_le_exp (neg_nonneg.mpr hV_nonpos)
      rw [Real.norm_of_nonneg zero_le_one]
      exact hle_exp
    rw [integrableOn_const_iff] at hint1
    rcases hint1 with h0 | hlt
    · exact absurd h0 (by simp)
    · rw [Real.volume_Ioi] at hlt
      exact lt_irrefl ⊤ hlt

/-- Evenness `H_{β, lam}(-x) = H_{β, lam}(x)` of the Subbotin Kolmogorov envelope. -/
theorem subbotin_symmetricPotentialEnvelope_even (β lam x : ℝ) :
    symmetricPotentialEnvelope (subbotinPotential β lam) (-x) =
      symmetricPotentialEnvelope (subbotinPotential β lam) x := by
  have hV : Function.Even (subbotinPotential β lam) := subbotinPotential_even β lam
  by_cases h : 0 < β ∧ 0 < lam
  · have hInt := integrable_exp_neg_subbotinPotential h.1 h.2
    rw [symmetricPotentialEnvelope_apply, symmetricPotentialEnvelope_apply,
      symmetricPotentialCDF_neg hV hInt x, symmetricPotentialPDF_even hV x]
    ring
  · have hZ : symmetricPotentialNorm (subbotinPotential β lam) = 0 := by
      rw [symmetricPotentialNorm_def]
      exact integral_undef (not_integrable_exp_neg_subbotin h)
    rw [symmetricPotentialEnvelope_apply, symmetricPotentialEnvelope_apply,
      symmetricPotentialPDF_apply, symmetricPotentialPDF_apply, hZ, inv_zero, zero_mul,
      zero_mul, div_zero, div_zero]

/-- Global first derivative `HasDerivAt (subbotinPotential β lam)
(sign x * β * lam * |x| ^ (β - 1)) x` for `β > 1`. -/
theorem hasDerivAt_subbotinPotential {β : ℝ} (hβ : 1 < β) (lam x : ℝ) :
    HasDerivAt (subbotinPotential β lam) (Real.sign x * β * lam * |x| ^ (β - 1)) x := by
  have heq_fn : subbotinPotential β lam = fun y : ℝ ↦ lam * |y| ^ β :=
    subbotinPotential_def β lam
  rw [heq_fn]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hnx : 0 < -x := neg_pos.mpr hx
    have hd1 : HasDerivAt (fun y : ℝ ↦ (-y) ^ β) (β * (-x) ^ (β - 1) * (-1)) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hnx.ne')).comp x (hasDerivAt_neg x)
    have hd2 : HasDerivAt (fun y : ℝ ↦ |y| ^ β) (-β * (-x) ^ (β - 1)) x := by
      refine (hd1.congr_of_eventuallyEq ?_).congr_deriv (by ring)
      filter_upwards [Iio_mem_nhds hx] with y (hy : y < 0)
      rw [abs_of_neg hy]
    refine (hd2.const_mul lam).congr_deriv ?_
    rw [Real.sign_of_neg hx, abs_of_neg hx]
    ring
  · rw [Real.sign_zero, zero_mul, zero_mul, zero_mul]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add]
    have h0 : lam * |(0 : ℝ)| ^ β = 0 := by
      rw [abs_zero, Real.zero_rpow (by linarith : β ≠ 0), mul_zero]
    have hbound : ∀ t : ℝ, t ≠ 0 →
        ‖t⁻¹ • (lam * |t| ^ β - lam * |(0 : ℝ)| ^ β)‖ ≤ |lam| * |t| ^ (β - 1) := by
      intro t ht
      rw [h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) β)]
      have ht_abs : 0 < |t| := abs_pos.mpr ht
      have hpow : |t|⁻¹ * |t| ^ β = |t| ^ (β - 1) := by
        rw [← Real.rpow_neg_one |t|, ← Real.rpow_add ht_abs, neg_add_eq_sub]
      rw [← hpow]
      ring_nf
      rfl
    have htend : Tendsto (fun t : ℝ ↦ |lam| * |t| ^ (β - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ |lam| * |t| ^ (β - 1)) 0 := by
        refine ContinuousAt.const_mul ?_ |lam|
        exact (continuousAt_id.abs).rpow_const (Or.inr (by linarith : 0 ≤ β - 1))
      have hval : |lam| * |(0 : ℝ)| ^ (β - 1) = 0 := by
        rw [abs_zero, Real.zero_rpow (by linarith : β - 1 ≠ 0), mul_zero]
      have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      rwa [hval] at hlim
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hbound t ht
  · have hd1 : HasDerivAt (fun y : ℝ ↦ |y| ^ β) (β * x ^ (β - 1)) x := by
      refine (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
      rw [abs_of_pos hy]
    refine (hd1.const_mul lam).congr_deriv ?_
    rw [Real.sign_of_pos hx, abs_of_pos hx]
    ring

/-- Pointwise first derivative of `subbotinPotential β lam` for `β > 1`. -/
theorem deriv_subbotinPotential {β : ℝ} (hβ : 1 < β) (lam x : ℝ) :
    deriv (subbotinPotential β lam) x = Real.sign x * β * lam * |x| ^ (β - 1) :=
  (hasDerivAt_subbotinPotential hβ lam x).deriv

/-- Global `C¹` regularity of `subbotinPotential β lam` for `β > 1`. -/
theorem contDiff_one_subbotinPotential {β : ℝ} (hβ : 1 < β) (lam : ℝ) :
    ContDiff ℝ 1 (subbotinPotential β lam) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_subbotinPotential hβ lam x).differentiableAt, ?_⟩
  rw [show deriv (subbotinPotential β lam) =
      fun x : ℝ ↦ Real.sign x * β * lam * |x| ^ (β - 1) from
    funext (deriv_subbotinPotential hβ lam), continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hcont : ContinuousAt (fun y : ℝ ↦ (-1 : ℝ) * β * lam * (-y) ^ (β - 1)) x := by
      refine ContinuousAt.const_mul ?_ _
      exact (continuousAt_id.neg).rpow_const (Or.inl (neg_pos.mpr hx).ne')
    refine hcont.congr ?_
    filter_upwards [Iio_mem_nhds hx] with y (hy : y < 0)
    rw [Real.sign_of_neg hy, abs_of_neg hy]
  · have hval : Real.sign (0 : ℝ) * β * lam * |(0 : ℝ)| ^ (β - 1) = 0 := by simp
    rw [ContinuousAt, hval]
    have htend : Tendsto (fun y : ℝ ↦ (β * |lam|) * |y| ^ (β - 1)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hcont : ContinuousAt (fun y : ℝ ↦ (β * |lam|) * |y| ^ (β - 1)) 0 := by
        refine ContinuousAt.const_mul ?_ _
        exact (continuousAt_id.abs).rpow_const (Or.inr (by linarith : 0 ≤ β - 1))
      have h0 : (β * |lam|) * |(0 : ℝ)| ^ (β - 1) = 0 := by
        rw [abs_zero, Real.zero_rpow (by linarith : β - 1 ≠ 0), mul_zero]
      have hlim := hcont.tendsto
      rwa [h0] at hlim
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun y ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (zero_lt_one.trans hβ),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) (β - 1))]
    have hsign : |Real.sign y| ≤ 1 := by
      rcases lt_trichotomy y 0 with hy | rfl | hy
      · rw [Real.sign_of_neg hy, abs_neg, abs_one]
      · simp
      · rw [Real.sign_of_pos hy, abs_one]
    calc
      |Real.sign y| * β * |lam| * |y| ^ (β - 1)
          ≤ 1 * β * |lam| * |y| ^ (β - 1) := by gcongr
      _ = (β * |lam|) * |y| ^ (β - 1) := by ring
  · have hcont : ContinuousAt (fun y : ℝ ↦ (1 : ℝ) * β * lam * y ^ (β - 1)) x := by
      refine ContinuousAt.const_mul ?_ _
      exact continuousAt_id.rpow_const (Or.inl hx.ne')
    refine hcont.congr ?_
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
    rw [Real.sign_of_pos hy, abs_of_pos hy]

/-- Smoothness of `subbotinPotential β lam` of arbitrary order on `{0}ᶜ`. -/
theorem contDiffOn_subbotinPotential_compl_zero (β lam : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (subbotinPotential β lam) {0}ᶜ := by
  have hcompl : ({0}ᶜ : Set ℝ) = Set.Iio 0 ∪ Set.Ioi 0 := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    exact ne_iff_lt_or_gt
  rw [hcompl]
  refine ContDiffOn.union_of_isOpen ?_ ?_ isOpen_Iio isOpen_Ioi
  · have h1 : ContDiffOn ℝ n (fun y : ℝ ↦ lam * (-y) ^ β) (Set.Iio 0) := by
      rw [isOpen_Iio.contDiffOn_iff]
      intro y (hy : y < 0)
      exact contDiffAt_const.mul
        ((Real.contDiffAt_rpow_const_of_ne (n := n) (neg_pos.mpr hy).ne').comp y
          contDiff_neg.contDiffAt)
    refine h1.congr fun y (hy : y < 0) ↦ ?_
    rw [subbotinPotential_apply, abs_of_neg hy]
  · have h1 : ContDiffOn ℝ n (fun y : ℝ ↦ lam * y ^ β) (Set.Ioi 0) := by
      rw [isOpen_Ioi.contDiffOn_iff]
      intro y (hy : 0 < y)
      exact contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne (n := n) hy.ne')
    refine h1.congr fun y (hy : 0 < y) ↦ ?_
    rw [subbotinPotential_apply, abs_of_pos hy]

/-- Second derivative `HasDerivAt (deriv (subbotinPotential β lam))` on `{0}ᶜ` for `β > 1`. -/
theorem hasDerivAt_deriv_subbotinPotential_ne {β : ℝ} (hβ : 1 < β) (lam : ℝ) {x : ℝ}
    (hx : x ≠ 0) :
    HasDerivAt (deriv (subbotinPotential β lam)) (β * (β - 1) * lam * |x| ^ (β - 2)) x := by
  have heq : deriv (subbotinPotential β lam) =
      fun y : ℝ ↦ Real.sign y * β * lam * |y| ^ (β - 1) :=
    funext (deriv_subbotinPotential hβ lam)
  rw [heq]
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hnx : 0 < -x := neg_pos.mpr hlt
    have hd1 : HasDerivAt (fun y : ℝ ↦ (-y) ^ (β - 1)) ((β - 1) * (-x) ^ (β - 2) * (-1)) x := by
      have h := (Real.hasDerivAt_rpow_const (Or.inl hnx.ne') (p := β - 1)).comp x
        (hasDerivAt_neg x)
      rwa [show β - 1 - 1 = β - 2 by ring] at h
    have hd2 : HasDerivAt (fun y : ℝ ↦ (-1 : ℝ) * β * lam * (-y) ^ (β - 1))
        ((-1 : ℝ) * β * lam * ((β - 1) * (-x) ^ (β - 2) * (-1))) x :=
      hd1.const_mul _
    refine (hd2.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds hlt] with y (hy : y < 0)
      rw [Real.sign_of_neg hy, abs_of_neg hy]
    · rw [abs_of_neg hlt]
      ring
  · have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ (β - 1)) ((β - 1) * x ^ (β - 2)) x := by
      have h := Real.hasDerivAt_rpow_const (Or.inl hgt.ne') (p := β - 1)
      rwa [show β - 1 - 1 = β - 2 by ring] at h
    have hd2 : HasDerivAt (fun y : ℝ ↦ (1 : ℝ) * β * lam * y ^ (β - 1))
        ((1 : ℝ) * β * lam * ((β - 1) * x ^ (β - 2))) x :=
      hd1.const_mul _
    refine (hd2.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hgt] with y (hy : 0 < y)
      rw [Real.sign_of_pos hy, abs_of_pos hy]
    · rw [abs_of_pos hgt]
      ring

/-- Pointwise second derivative of `subbotinPotential β lam` on `{0}ᶜ` for `β > 1`. -/
theorem second_deriv_subbotinPotential_ne {β : ℝ} (hβ : 1 < β) (lam : ℝ) {x : ℝ} (hx : x ≠ 0) :
    deriv (deriv (subbotinPotential β lam)) x = β * (β - 1) * lam * |x| ^ (β - 2) :=
  (hasDerivAt_deriv_subbotinPotential_ne hβ lam hx).deriv

/-- Pointwise third derivative of `subbotinPotential β lam` on `{0}ᶜ` for `β > 1`. -/
theorem third_deriv_subbotinPotential_ne {β : ℝ} (hβ : 1 < β) (lam : ℝ) {x : ℝ} (hx : x ≠ 0) :
    deriv (deriv (deriv (subbotinPotential β lam))) x =
      Real.sign x * β * (β - 1) * (β - 2) * lam * |x| ^ (β - 3) := by
  have heq : Set.EqOn (deriv (deriv (subbotinPotential β lam)))
      (fun y : ℝ ↦ β * (β - 1) * lam * |y| ^ (β - 2)) {0}ᶜ :=
    fun y hy ↦ second_deriv_subbotinPotential_ne hβ lam hy
  have hev : deriv (deriv (subbotinPotential β lam)) =ᶠ[𝓝 x]
      fun y : ℝ ↦ β * (β - 1) * lam * |y| ^ (β - 2) :=
    Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hx) heq
  rw [hev.deriv_eq]
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hnx : 0 < -x := neg_pos.mpr hlt
    have hd1 : HasDerivAt (fun y : ℝ ↦ (-y) ^ (β - 2)) ((β - 2) * (-x) ^ (β - 3) * (-1)) x := by
      have h := (Real.hasDerivAt_rpow_const (Or.inl hnx.ne') (p := β - 2)).comp x
        (hasDerivAt_neg x)
      rwa [show β - 2 - 1 = β - 3 by ring] at h
    have hd2 : HasDerivAt (fun y : ℝ ↦ β * (β - 1) * lam * (-y) ^ (β - 2))
        (β * (β - 1) * lam * ((β - 2) * (-x) ^ (β - 3) * (-1))) x :=
      hd1.const_mul _
    refine (hd2.congr_of_eventuallyEq ?_).deriv.trans ?_
    · filter_upwards [Iio_mem_nhds hlt] with y (hy : y < 0)
      rw [abs_of_neg hy]
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]
      ring
  · have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ (β - 2)) ((β - 2) * x ^ (β - 3)) x := by
      have h := Real.hasDerivAt_rpow_const (Or.inl hgt.ne') (p := β - 2)
      rwa [show β - 2 - 1 = β - 3 by ring] at h
    have hd2 : HasDerivAt (fun y : ℝ ↦ β * (β - 1) * lam * y ^ (β - 2))
        (β * (β - 1) * lam * ((β - 2) * x ^ (β - 3))) x :=
      hd1.const_mul _
    refine (hd2.congr_of_eventuallyEq ?_).deriv.trans ?_
    · filter_upwards [Ioi_mem_nhds hgt] with y (hy : 0 < y)
      rw [abs_of_pos hy]
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]
      ring

end SubbotinBasics

/-! ### 2. Smooth Regime `β ≥ 2` and Even-Power, Quartic, and Curie--Weiss Targets -/

section SmoothRegime

/-- Global second derivative of `subbotinPotential β lam` for `β ≥ 2`. -/
theorem hasDerivAt_deriv_subbotinPotential {β : ℝ} (hβ : 2 ≤ β) (lam x : ℝ) :
    HasDerivAt (deriv (subbotinPotential β lam)) (β * (β - 1) * lam * |x| ^ (β - 2)) x := by
  have hβ1 : 1 < β := by linarith
  rcases eq_or_lt_of_le hβ with hβ2 | hβ2
  · subst hβ2
    have heq : deriv (subbotinPotential 2 lam) = fun y : ℝ ↦ 2 * lam * y := by
      ext y
      rw [deriv_subbotinPotential hβ1 lam y]
      rcases lt_trichotomy y 0 with hy | rfl | hy
      · rw [Real.sign_of_neg hy, abs_of_neg hy]
        norm_num
      · simp
      · rw [Real.sign_of_pos hy, abs_of_pos hy]
        norm_num
    rw [heq]
    have hd := (hasDerivAt_id x).const_mul (2 * lam)
    refine hd.congr_deriv ?_
    norm_num
  · by_cases hx : x = 0
    · subst hx
      have h0 : β * (β - 1) * lam * |(0 : ℝ)| ^ (β - 2) = 0 := by
        rw [abs_zero, Real.zero_rpow (by linarith : β - 2 ≠ 0), mul_zero]
      rw [h0, hasDerivAt_iff_tendsto_slope_zero]
      simp only [zero_add]
      have hd0 : deriv (subbotinPotential β lam) 0 = 0 := by
        simp [deriv_subbotinPotential hβ1]
      have heq_slope : (fun t : ℝ ↦ t⁻¹ •
          (deriv (subbotinPotential β lam) t - deriv (subbotinPotential β lam) 0)) =ᶠ[𝓝[≠] 0]
          fun t : ℝ ↦ (β * lam) * |t| ^ (β - 2) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [hd0, sub_zero, smul_eq_mul, deriv_subbotinPotential hβ1 lam t]
        have ht_abs : 0 < |t| := abs_pos.mpr ht
        have htsign : t⁻¹ * Real.sign t = |t|⁻¹ := by
          rcases lt_or_gt_of_ne ht with hlt | hgt
          · rw [Real.sign_of_neg hlt, abs_of_neg hlt]
            ring
          · rw [Real.sign_of_pos hgt, abs_of_pos hgt, mul_one]
        calc
          t⁻¹ * (Real.sign t * β * lam * |t| ^ (β - 1))
              = (β * lam) * ((t⁻¹ * Real.sign t) * |t| ^ (β - 1)) := by ring
          _ = (β * lam) * (|t|⁻¹ * |t| ^ (β - 1)) := by rw [htsign]
          _ = (β * lam) * |t| ^ (β - 2) := by
            rw [← Real.rpow_neg_one |t|, ← Real.rpow_add ht_abs]
            ring_nf
      refine Tendsto.congr' heq_slope.symm ?_
      have hcont : ContinuousAt (fun t : ℝ ↦ (β * lam) * |t| ^ (β - 2)) 0 := by
        refine ContinuousAt.const_mul ?_ _
        exact (continuousAt_id.abs).rpow_const (Or.inr (by linarith : 0 ≤ β - 2))
      have hval : (β * lam) * |(0 : ℝ)| ^ (β - 2) = 0 := by
        rw [abs_zero, Real.zero_rpow (by linarith : β - 2 ≠ 0), mul_zero]
      have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      rwa [hval] at hlim
    · exact hasDerivAt_deriv_subbotinPotential_ne hβ1 lam hx

/-- Pointwise second derivative of `subbotinPotential β lam` on `ℝ` for `β ≥ 2`. -/
theorem second_deriv_subbotinPotential {β : ℝ} (hβ : 2 ≤ β) (lam x : ℝ) :
    deriv (deriv (subbotinPotential β lam)) x = β * (β - 1) * lam * |x| ^ (β - 2) :=
  (hasDerivAt_deriv_subbotinPotential hβ lam x).deriv

/-- Global `C²` regularity of `subbotinPotential β lam` for `β ≥ 2`. -/
theorem contDiff_two_subbotinPotential {β : ℝ} (hβ : 2 ≤ β) (lam : ℝ) :
    ContDiff ℝ 2 (subbotinPotential β lam) := by
  have hβ1 : 1 < β := by linarith
  have hdiff1 : Differentiable ℝ (subbotinPotential β lam) :=
    fun x ↦ (hasDerivAt_subbotinPotential hβ1 lam x).differentiableAt
  have hdiff2 : Differentiable ℝ (deriv (subbotinPotential β lam)) :=
    fun x ↦ (hasDerivAt_deriv_subbotinPotential hβ lam x).differentiableAt
  have hcont2 : Continuous (deriv (deriv (subbotinPotential β lam))) := by
    have heq : deriv (deriv (subbotinPotential β lam)) =
        fun x : ℝ ↦ β * (β - 1) * lam * |x| ^ (β - 2) :=
      funext (second_deriv_subbotinPotential hβ lam)
    rw [heq]
    rcases eq_or_lt_of_le hβ with hβ2 | hβ2
    · rw [← hβ2]
      simp only [sub_self, Real.rpow_zero, mul_one]
      exact continuous_const
    · exact continuous_const.mul
        ((continuous_id.abs).rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ β - 2))
  rw [← Nat.cast_ofNat (n := 2), show (2 : ℕ) = 1 + 1 by rfl, Nat.cast_add, Nat.cast_one,
    contDiff_succ_iff_deriv]
  refine ⟨hdiff1, fun h ↦ absurd h (by decide), ?_⟩
  rw [contDiff_one_iff_deriv]
  exact ⟨hdiff2, hcont2⟩

/-- `subbotinPotential β lam` satisfies `IsSymmetricPotential` for `β ≥ 2` and `lam > 0`. -/
theorem isSymmetricPotential_subbotin {β lam : ℝ} (hβ : 2 ≤ β) (hlam : 0 < lam) :
    IsSymmetricPotential (subbotinPotential β lam) where
  contDiff_two := contDiff_two_subbotinPotential hβ lam
  contDiffOn_three := contDiffOn_subbotinPotential_compl_zero β lam 3
  even := subbotinPotential_even β lam
  map_zero := subbotinPotential_zero (by linarith) lam
  integrable_exp_neg := integrable_exp_neg_subbotinPotential (by linarith) hlam

/-- `subbotinPotential β lam` satisfies `IsConvexUnimodalPotential` for `β ≥ 2` and `lam > 0`. -/
theorem isConvexUnimodalPotential_subbotin {β lam : ℝ} (hβ : 2 ≤ β) (hlam : 0 < lam) :
    IsConvexUnimodalPotential (subbotinPotential β lam) where
  deriv_pos_of_pos x hx := by
    rw [deriv_subbotinPotential (by linarith) lam x, Real.sign_of_pos hx, abs_of_pos hx]
    positivity
  second_deriv_nonneg x := by
    rw [second_deriv_subbotinPotential hβ lam x]
    have hβ1 : 0 ≤ β - 1 := by linarith
    have hrpow : 0 ≤ |x| ^ (β - 2) := Real.rpow_nonneg (abs_nonneg x) (β - 2)
    positivity

/-- Reciprocal-drift convexity identity for `subbotinPotential β lam` away from the origin. -/
theorem subbotin_reciprocalDrift_identity {β : ℝ} (hβ : 1 < β) (lam : ℝ) {x : ℝ} (hx : x ≠ 0) :
    2 * (deriv (deriv (subbotinPotential β lam)) x) ^ 2 -
        deriv (subbotinPotential β lam) x *
          deriv (deriv (deriv (subbotinPotential β lam))) x =
      β ^ 3 * (β - 1) * lam ^ 2 * |x| ^ (2 * β - 4) := by
  rw [deriv_subbotinPotential hβ lam x, second_deriv_subbotinPotential_ne hβ lam hx,
    third_deriv_subbotinPotential_ne hβ lam hx]
  have hx_abs : 0 < |x| := abs_pos.mpr hx
  have hsign_sq : Real.sign x * Real.sign x = 1 := by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [Real.sign_of_neg hlt]
      norm_num
    · rw [Real.sign_of_pos hgt]
      norm_num
  have hp1 : (|x| ^ (β - 2)) ^ 2 = |x| ^ (2 * β - 4) := by
    rw [← Real.rpow_natCast (|x| ^ (β - 2)) 2, ← Real.rpow_mul hx_abs.le]
    ring_nf
  have hp2 : |x| ^ (β - 1) * |x| ^ (β - 3) = |x| ^ (2 * β - 4) := by
    rw [← Real.rpow_add hx_abs]
    ring_nf
  calc
    2 * (β * (β - 1) * lam * |x| ^ (β - 2)) ^ 2 -
        (Real.sign x * β * lam * |x| ^ (β - 1)) *
          (Real.sign x * β * (β - 1) * (β - 2) * lam * |x| ^ (β - 3))
        = 2 * β ^ 2 * (β - 1) ^ 2 * lam ^ 2 * (|x| ^ (β - 2)) ^ 2 -
            (Real.sign x * Real.sign x) * β ^ 2 * (β - 1) * (β - 2) * lam ^ 2 *
              (|x| ^ (β - 1) * |x| ^ (β - 3)) := by ring
    _ = (2 * β ^ 2 * (β - 1) ^ 2 * lam ^ 2 - β ^ 2 * (β - 1) * (β - 2) * lam ^ 2) *
          |x| ^ (2 * β - 4) := by rw [hsign_sq, hp1, hp2]; ring
    _ = β ^ 3 * (β - 1) * lam ^ 2 * |x| ^ (2 * β - 4) := by ring

/-- `subbotinPotential β lam` satisfies `IsReciprocalDriftConvexPotential` for `β ≥ 2` and
`lam > 0`. -/
theorem isReciprocalDriftConvexPotential_subbotin {β lam : ℝ} (hβ : 2 ≤ β) (hlam : 0 < lam) :
    IsReciprocalDriftConvexPotential (subbotinPotential β lam) where
  reciprocal_drift_convex x hx := by
    rw [subbotin_reciprocalDrift_identity (by linarith) lam hx]
    have hβ1 : 0 ≤ β - 1 := by linarith
    have hrpow : 0 ≤ |x| ^ (2 * β - 4) := Real.rpow_nonneg (abs_nonneg x) (2 * β - 4)
    positivity

/-- `subbotinPotential β lam` satisfies `HasOneCrossingPotential` for `β ≥ 2` and `lam > 0`. -/
theorem hasOneCrossingPotential_subbotin {β lam : ℝ} (hβ : 2 ≤ β) (hlam : 0 < lam) :
    HasOneCrossingPotential (subbotinPotential β lam) := by
  let V := subbotinPotential β lam
  let p := symmetricPotentialPDF V
  let F := symmetricPotentialCDF V
  let K := potentialCrossingFn V
  have hβ_pos : 0 < β := by linarith
  have hβ1 : 1 < β := by linarith
  have hV : IsSymmetricPotential V := isSymmetricPotential_subbotin hβ hlam
  have hC1 := hV.contDiff_one
  have hInt := hV.integrable_exp_neg
  let K₁ : ℝ → ℝ := fun x ↦ 8 * p 0 * p x - β * (β - 1) * lam * x ^ (β - 2)
  have hKd : ∀ x : ℝ, 0 ≤ x → HasDerivAt K (K₁ x) x := by
    intro x hx
    have hdF := hasDerivAt_symmetricPotentialCDF hC1 hInt x
    have hd1 : HasDerivAt (fun y : ℝ ↦ 4 * p 0 * (2 * F y - 1))
        (4 * p 0 * (2 * p x)) x := ((hdF.const_mul 2).sub_const 1).const_mul _
    have hd2 : HasDerivAt (deriv V) (β * (β - 1) * lam * x ^ (β - 2)) x := by
      have h := hasDerivAt_deriv_subbotinPotential hβ lam x
      rwa [abs_of_nonneg hx] at h
    refine ((hd1.sub hd2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv
      ?_
    · dsimp only [K, p, F]
      rw [potentialCrossingFn_apply]
      rfl
    · dsimp only [K₁]
      ring
  have hK_cont : Continuous K := by
    dsimp only [K]
    rw [potentialCrossingFn_def]
    have hp_cont : Continuous p :=
      (Real.continuous_exp.comp hV.continuous.neg).const_mul (symmetricPotentialNorm V)⁻¹
    have hF_cont : Continuous F := continuous_symmetricPotentialCDF hInt
    have hdV_cont : Continuous (deriv V) := hC1.continuous_deriv le_rfl
    exact (continuous_const.mul ((continuous_const.mul hF_cont).sub continuous_const)).sub hdV_cont
  have hK₁_cont : ContinuousOn K₁ (Set.Ici 0) := by
    have hp_cont : Continuous p :=
      (Real.continuous_exp.comp hV.continuous.neg).const_mul (symmetricPotentialNorm V)⁻¹
    refine (continuous_const.mul hp_cont).continuousOn.sub ?_
    rcases eq_or_lt_of_le hβ with hβ2 | hβ2
    · subst hβ2
      simp only [sub_self, Real.rpow_zero, mul_one]
      exact continuousOn_const
    · exact continuousOn_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ β - 2)).continuousOn
  have hp_anti : StrictAntiOn p (Set.Ici 0) := by
    intro x hx y hy hxy
    dsimp only [p, V]
    rw [symmetricPotentialPDF_apply, symmetricPotentialPDF_apply, subbotinPotential_apply,
      subbotinPotential_apply, abs_of_nonneg hx, abs_of_nonneg hy]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg ?_))
      (inv_pos.mpr (symmetricPotentialNorm_pos hInt))
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx hxy hβ_pos) hlam
  have hK₁_anti : StrictAntiOn K₁ (Set.Ici 0) := by
    intro x hx y hy hxy
    have hp0_pos : 0 < p 0 := symmetricPotentialPDF_pos hInt 0
    have h1 : 8 * p 0 * p y < 8 * p 0 * p x :=
      mul_lt_mul_of_pos_left (hp_anti hx hy hxy) (by positivity)
    have h2 : β * (β - 1) * lam * x ^ (β - 2) ≤ β * (β - 1) * lam * y ^ (β - 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow hx hxy.le (by linarith : 0 ≤ β - 2)
    dsimp only [K₁]
    linarith
  have hK₁_zero : 0 < K₁ 0 := by
    have hp0_eq : p 0 = β * lam ^ (1 / β) / (2 * Real.Gamma (1 / β)) := by
      rw [show p 0 = symmetricPotentialPDF V 0 from rfl,
        subbotin_symmetricPotentialPDF_eq hβ_pos hlam 0]
      simp [Real.zero_rpow hβ_pos.ne']
    rcases eq_or_lt_of_le hβ with hβ2 | hβ2
    · subst hβ2
      have hpi4 : 1 < 4 / Real.pi := (one_lt_div Real.pi_pos).mpr Real.pi_lt_four
      have hsq : (lam ^ (1 / 2 : ℝ)) ^ 2 = lam := by
        rw [← Real.rpow_natCast (lam ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hlam.le]
        norm_num
      have h8p : 8 * p 0 * p 0 = 8 * lam / Real.pi := by
        rw [hp0_eq]
        have hΓhalf : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
        have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        rw [hΓhalf]
        calc
          8 * (2 * lam ^ (1 / 2 : ℝ) / (2 * Real.sqrt Real.pi)) *
              (2 * lam ^ (1 / 2 : ℝ) / (2 * Real.sqrt Real.pi))
              = 8 * (lam ^ (1 / 2 : ℝ)) ^ 2 / (Real.sqrt Real.pi) ^ 2 := by
                field_simp [hpi_ne]
          _ = 8 * lam / Real.pi := by rw [hsq, Real.sq_sqrt Real.pi_pos.le]
      dsimp only [K₁]
      simp only [sub_self, Real.rpow_zero, mul_one]
      rw [h8p]
      have hcalc : 8 * lam / Real.pi - 2 * (2 - 1) * lam = 2 * lam * (4 / Real.pi - 1) := by ring
      rw [hcalc]
      exact mul_pos (by positivity) (sub_pos.mpr hpi4)
    · have h0pow : (0 : ℝ) ^ (β - 2) = 0 := Real.zero_rpow (by linarith : β - 2 ≠ 0)
      have hp0_pos : 0 < p 0 := symmetricPotentialPDF_pos hInt 0
      dsimp only [K₁]
      rw [h0pow, mul_zero, sub_zero]
      positivity
  let c : ℝ := max 1 (8 * p 0 ^ 2 / lam ^ 2 + 1)
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc_pos : 0 < c := lt_of_lt_of_le one_pos hc1
  have hc_neg : K₁ c < 0 := by
    have hpow2 : 1 ≤ c ^ (β - 2) := Real.one_le_rpow hc1 (by linarith)
    have hpowβ : c ≤ c ^ β := Real.self_le_rpow_of_one_le hc1 (by linarith)
    have hterm2 : 2 * lam ≤ β * (β - 1) * lam * c ^ (β - 2) := by
      have hβ_ge : 2 ≤ β * (β - 1) := by nlinarith
      calc
        2 * lam = 2 * lam * 1 := by ring
        _ ≤ (β * (β - 1)) * lam * c ^ (β - 2) := by gcongr
    have hexp_le : Real.exp (-lam * c ^ β) ≤ (lam * c)⁻¹ := by
      have hu_pos : 0 < lam * c := mul_pos hlam hc_pos
      have h1 : lam * c ≤ lam * c ^ β := mul_le_mul_of_nonneg_left hpowβ hlam.le
      have h2 : Real.exp (-(lam * c ^ β)) ≤ Real.exp (-(lam * c)) :=
        Real.exp_le_exp.mpr (neg_le_neg h1)
      have h3 : Real.exp (-(lam * c)) ≤ (lam * c + 1)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (lam * c)])
      have h4 : (lam * c + 1)⁻¹ ≤ (lam * c)⁻¹ := inv_anti₀ hu_pos (by linarith)
      simpa only [neg_mul] using h2.trans (h3.trans h4)
    have hp_eq : p c = p 0 * Real.exp (-lam * c ^ β) := by
      rw [show p c = symmetricPotentialPDF V c from rfl,
        subbotin_symmetricPotentialPDF_eq hβ_pos hlam c, abs_of_pos hc_pos]
      have hp0_eq : p 0 = β * lam ^ (1 / β) / (2 * Real.Gamma (1 / β)) := by
        rw [show p 0 = symmetricPotentialPDF V 0 from rfl,
          subbotin_symmetricPotentialPDF_eq hβ_pos hlam 0]
        simp [Real.zero_rpow hβ_pos.ne']
      rw [hp0_eq]
    have hp0_pos : 0 < p 0 := symmetricPotentialPDF_pos hInt 0
    have hterm1 : 8 * p 0 * p c < lam := by
      have hc_gt : 8 * p 0 ^ 2 / lam ^ 2 < c := by
        have := le_max_right (1 : ℝ) (8 * p 0 ^ 2 / lam ^ 2 + 1)
        linarith
      have hmul_lt : 8 * p 0 ^ 2 < lam * (lam * c) := by
        have h1 : 8 * p 0 ^ 2 < lam ^ 2 * c := (div_lt_iff₀' (sq_pos_of_pos hlam)).mp hc_gt
        linarith
      calc
        8 * p 0 * p c = 8 * p 0 ^ 2 * Real.exp (-lam * c ^ β) := by rw [hp_eq]; ring
        _ ≤ 8 * p 0 ^ 2 * (lam * c)⁻¹ := mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ < (lam * (lam * c)) * (lam * c)⁻¹ :=
          mul_lt_mul_of_pos_right hmul_lt (inv_pos.mpr (mul_pos hlam hc_pos))
        _ = lam := by field_simp [hlam.ne', hc_pos.ne']
    dsimp only [K₁]
    linarith
  have hIcc_sub : Set.Icc 0 c ⊆ Set.Ici 0 := fun x hx ↦ hx.1
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := intermediate_value_Icc' hc_pos.le (hK₁_cont.mono hIcc_sub)
    ⟨hc_neg.le, hK₁_zero.le⟩
  have hc₁_pos : 0 < c₁ := by
    rcases eq_or_lt_of_le hc₁_mem.1 with h0 | hpos
    · rw [← h0] at hc₁_eq
      linarith
    · exact hpos
  have hK_inc : StrictMonoOn K (Set.Icc 0 c₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 c₁) hK_cont.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hKd x hx.1.le).deriv, ← hc₁_eq]
    exact hK₁_anti hx.1.le hc₁_mem.1 hx.2
  have hK_dec : StrictAntiOn K (Set.Ici c₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici c₁) hK_cont.continuousOn fun x hx ↦ ?_
    rw [interior_Ici, mem_Ioi] at hx
    rw [(hKd x (hc₁_pos.le.trans hx.le)).deriv, ← hc₁_eq]
    exact hK₁_anti hc₁_mem.1 (hc₁_pos.le.trans hx.le) hx
  have hK0 : K 0 = 0 := by
    dsimp only [K]
    rw [potentialCrossingFn_apply, symmetricPotentialCDF_zero hV.even hInt,
      (deriv_even_odd hC1 hV.even).2]
    ring
  have hKc₁_pos : 0 < K c₁ := by
    rw [← hK0]
    exact hK_inc ⟨le_rfl, hc₁_pos.le⟩ ⟨hc₁_pos.le, le_rfl⟩ hc₁_pos
  let b : ℝ := max (c₁ + 1) ((4 * p 0 + 1) / (β * lam) + 1)
  have hcb : c₁ < b := by
    have := le_max_left (c₁ + 1) ((4 * p 0 + 1) / (β * lam) + 1)
    linarith
  have hb1 : 1 ≤ b := by
    have : 1 ≤ c₁ + 1 := by linarith
    exact this.trans (le_max_left _ _)
  have hb_pos : 0 < b := lt_of_lt_of_le one_pos hb1
  have hKb_neg : K b < 0 := by
    have hpow : b ≤ b ^ (β - 1) := Real.self_le_rpow_of_one_le hb1 (by linarith)
    have hb_gt : (4 * p 0 + 1) / (β * lam) < b := by
      have := le_max_right (c₁ + 1) ((4 * p 0 + 1) / (β * lam) + 1)
      linarith
    have hdrift_gt : 4 * p 0 + 1 < β * lam * b ^ (β - 1) := by
      have h1 : 4 * p 0 + 1 < β * lam * b := (div_lt_iff₀' (by positivity)).mp hb_gt
      have h2 : β * lam * b ≤ β * lam * b ^ (β - 1) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      linarith
    have hF_le : 4 * p 0 * (2 * F b - 1) ≤ 4 * p 0 := by
      have hFb : F b < 1 := symmetricPotentialCDF_lt_one hInt b
      have hp0_pos : 0 < p 0 := symmetricPotentialPDF_pos hInt 0
      nlinarith
    have hdVb : deriv V b = β * lam * b ^ (β - 1) := by
      rw [deriv_subbotinPotential hβ1 lam b, Real.sign_of_pos hb_pos, abs_of_pos hb_pos, one_mul]
    dsimp only [K]
    rw [potentialCrossingFn_apply, hdVb]
    linarith
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc' hcb.le hK_cont.continuousOn
    ⟨hKb_neg.le, hKc₁_pos.le⟩
  have hcx₀ : c₁ < x₀ := by
    rcases eq_or_lt_of_le hx₀_mem.1 with h0 | hpos
    · rw [← h0] at hx₀_eq
      linarith
    · exact hpos
  refine ⟨x₀, hc₁_pos.trans hcx₀, ?_, hx₀_eq, ?_⟩
  · intro x ⟨hx0, hxx₀⟩
    by_cases hxc : x ≤ c₁
    · rw [← hK0]
      exact hK_inc ⟨le_rfl, hc₁_pos.le⟩ ⟨hx0.le, hxc⟩ hx0
    · rw [← hx₀_eq]
      exact hK_dec (not_le.mp hxc).le hx₀_mem.1 hxx₀
  · intro x (hx : x₀ < x)
    rw [← hx₀_eq]
    exact hK_dec hx₀_mem.1 (hcx₀.trans hx).le hx

/-- Exact Kolmogorov factor `C_K(β, lam) = Γ(1 / β) / (2 * β * lam ^ (1 / β))` for `β ≥ 2` and
`lam > 0`. -/
theorem subbotin_kolmogorovFactor_of_two_le {β lam : ℝ} (hβ : 2 ≤ β) (hlam : 0 < lam) :
    symmetricPotentialKolmogorovFactor (subbotinPotential β lam) =
      Real.Gamma (1 / β) / (2 * β * lam ^ (1 / β)) := by
  have hβ_pos : 0 < β := by linarith
  have hV := isSymmetricPotential_subbotin hβ hlam
  have hCU := isConvexUnimodalPotential_subbotin hβ hlam
  have hOC := hasOneCrossingPotential_subbotin hβ hlam
  rw [@symmetricPotentialKolmogorovFactor_eq_of_oneCrossing (subbotinPotential β lam) hV hCU hOC,
    subbotin_symmetricPotentialPDF_eq hβ_pos hlam 0]
  simp only [abs_zero, Real.zero_rpow hβ_pos.ne', mul_zero, Real.exp_zero, mul_one]
  have hΓ : Real.Gamma (1 / β) ≠ 0 := (Real.Gamma_pos_of_pos (one_div_pos.mpr hβ_pos)).ne'
  have hlam_a : lam ^ (1 / β) ≠ 0 := (Real.rpow_pos_of_pos hlam (1 / β)).ne'
  field_simp [hβ_pos.ne', hlam_a, hΓ]
  ring

/-- Sharp unit first-order Stein factors for `subbotinPotential β lam` when `β ≥ 2` and
`lam > 0`. -/
theorem subbotin_firstOrder_sharp_of_two_le {β lam : ℝ} (hβ : 2 ≤ β) (hlam : 0 < lam) :
    sSup (Set.range (fun z ↦
      sSup ((fun x ↦ |deriv (symmetricPotentialIndSol
        (subbotinPotential β lam) z) x|) '' {z}ᶜ))) = 1 ∧
    sSup (Set.range (fun z ↦
      sSup (Set.range (fun x ↦
        |deriv (subbotinPotential β lam) x *
          symmetricPotentialIndSol (subbotinPotential β lam) z x|)))) = 1 := by
  have hV := isSymmetricPotential_subbotin hβ hlam
  have hCU := isConvexUnimodalPotential_subbotin hβ hlam
  have hRDC := isReciprocalDriftConvexPotential_subbotin hβ hlam
  exact ⟨@sSup_range_sSup_abs_deriv_indSol_eq_one (subbotinPotential β lam) hV hCU hRDC,
    @sSup_range_sSup_abs_deriv_mul_indSol_eq_one (subbotinPotential β lam) hV hCU hRDC⟩

/-- Classical Subbotin parameterization (`rem:power-exponential`): for `lam = (β * (β - 1))⁻¹`
and `2 ≤ β`, exact Kolmogorov factor `(β * (β - 1)) ^ (1 / β) * Γ(1 / β) / (2 * β)`, sharp
unit first-order derivative and drift factors, and negative score formula
`deriv (subbotinPotential β lam) x = Real.sign x * |x| ^ (β - 1) / (β - 1)`. -/
theorem subbotin_classical_factors_of_two_le {β : ℝ} (hβ : 2 ≤ β) :
    symmetricPotentialKolmogorovFactor (subbotinPotential β (β * (β - 1))⁻¹) =
      (β * (β - 1)) ^ (1 / β) * Real.Gamma (1 / β) / (2 * β) ∧
    sSup (Set.range (fun z ↦
      sSup ((fun x ↦ |deriv (symmetricPotentialIndSol
        (subbotinPotential β (β * (β - 1))⁻¹) z) x|) '' {z}ᶜ))) = 1 ∧
    sSup (Set.range (fun z ↦
      sSup (Set.range (fun x ↦
        |deriv (subbotinPotential β (β * (β - 1))⁻¹) x *
          symmetricPotentialIndSol (subbotinPotential β (β * (β - 1))⁻¹) z x|)))) = 1 ∧
    ∀ x : ℝ, deriv (subbotinPotential β (β * (β - 1))⁻¹) x =
      Real.sign x * |x| ^ (β - 1) / (β - 1) := by
  have hβ_pos : 0 < β := by linarith
  have hβ1_pos : 0 < β - 1 := by linarith
  have hprod_pos : 0 < β * (β - 1) := mul_pos hβ_pos hβ1_pos
  have hlam : 0 < (β * (β - 1))⁻¹ := inv_pos.mpr hprod_pos
  have hK := subbotin_kolmogorovFactor_of_two_le hβ hlam
  have hpow : ((β * (β - 1))⁻¹) ^ (1 / β) = ((β * (β - 1)) ^ (1 / β))⁻¹ :=
    Real.inv_rpow hprod_pos.le (1 / β)
  have hK' : symmetricPotentialKolmogorovFactor (subbotinPotential β (β * (β - 1))⁻¹) =
      (β * (β - 1)) ^ (1 / β) * Real.Gamma (1 / β) / (2 * β) := by
    rw [hK, hpow, div_eq_mul_inv, mul_inv, mul_inv, inv_inv]
    ring
  have hFO := subbotin_firstOrder_sharp_of_two_le hβ hlam
  refine ⟨hK', hFO.1, hFO.2, fun x ↦ ?_⟩
  rw [deriv_subbotinPotential (by linarith : 1 < β) (β * (β - 1))⁻¹ x]
  field_simp [hβ_pos.ne', hβ1_pos.ne']

/-- Identification `subbotinPotential (2 * k : ℕ) lam x = lam * x ^ (2 * k)` for even powers. -/
theorem subbotin_evenPower_eq (k : ℕ) (lam x : ℝ) :
    subbotinPotential ((2 * k : ℕ) : ℝ) lam x = lam * x ^ (2 * k) := by
  rw [subbotinPotential_apply, Real.rpow_natCast]
  congr 1
  rw [pow_mul, sq_abs, ← pow_mul]

/-- Even-power normalizing density formula (`k ≥ 1`, `lam > 0`). -/
theorem evenPower_symmetricPotentialPDF {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    symmetricPotentialPDF (fun y : ℝ ↦ lam * y ^ (2 * k)) x =
      (k : ℝ) * lam ^ (1 / ((2 * k : ℕ) : ℝ)) / Real.Gamma (1 / ((2 * k : ℕ) : ℝ)) *
        Real.exp (-lam * x ^ (2 * k)) := by
  have hfun : (fun y : ℝ ↦ lam * y ^ (2 * k)) = subbotinPotential ((2 * k : ℕ) : ℝ) lam := by
    ext y
    exact (subbotin_evenPower_eq k lam y).symm
  have hβ_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
  have hpow : |x| ^ ((2 * k : ℕ) : ℝ) = x ^ (2 * k) := by
    rw [Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
  rw [hfun, subbotin_symmetricPotentialPDF_eq hβ_pos hlam x, hpow]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hΓ_ne : Real.Gamma (1 / ((2 * k : ℕ) : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (one_div_pos.mpr hβ_pos)).ne'
  push_cast
  field_simp [hk_ne, hΓ_ne]

/-- Even-power Kolmogorov factor `C_K(2 * k, lam) = Γ(1 / (2 * k)) / (4 * k * lam ^ (1 / (2 * k)))`
for `k ≥ 1` and `lam > 0`. -/
theorem evenPower_kolmogorovFactor {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    symmetricPotentialKolmogorovFactor (subbotinPotential ((2 * k : ℕ) : ℝ) lam) =
      Real.Gamma (1 / ((2 * k : ℕ) : ℝ)) /
        (4 * (k : ℝ) * lam ^ (1 / ((2 * k : ℕ) : ℝ))) := by
  have hβ2 : (2 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
    have : 2 ≤ 2 * k := by omega
    exact_mod_cast this
  rw [subbotin_kolmogorovFactor_of_two_le hβ2 hlam]
  push_cast
  ring

/-- Even-power Kolmogorov factor on the monomial potential `x ↦ lam * x ^ (2 * k)`. -/
theorem evenPower_monomial_kolmogorovFactor {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    symmetricPotentialKolmogorovFactor (fun x : ℝ ↦ lam * x ^ (2 * k)) =
      Real.Gamma (1 / ((2 * k : ℕ) : ℝ)) /
        (4 * (k : ℝ) * lam ^ (1 / ((2 * k : ℕ) : ℝ))) := by
  have hfun : (fun x : ℝ ↦ lam * x ^ (2 * k)) = subbotinPotential ((2 * k : ℕ) : ℝ) lam := by
    ext x
    exact (subbotin_evenPower_eq k lam x).symm
  rw [hfun, evenPower_kolmogorovFactor hk hlam]

/-- Sharp unit first-order Stein factors for even-power potentials
`subbotinPotential (2 * k) lam`. -/
theorem evenPower_firstOrder_sharp {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    sSup (Set.range (fun z ↦
      sSup ((fun x ↦ |deriv (symmetricPotentialIndSol
        (subbotinPotential ((2 * k : ℕ) : ℝ) lam) z) x|) '' {z}ᶜ))) = 1 ∧
    sSup (Set.range (fun z ↦
      sSup (Set.range (fun x ↦
        |deriv (subbotinPotential ((2 * k : ℕ) : ℝ) lam) x *
          symmetricPotentialIndSol
            (subbotinPotential ((2 * k : ℕ) : ℝ) lam) z x|)))) = 1 := by
  have hβ2 : (2 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
    have : 2 ≤ 2 * k := by omega
    exact_mod_cast this
  exact subbotin_firstOrder_sharp_of_two_le hβ2 hlam

/-- Sharp unit first-order Stein factors on the monomial potential `x ↦ lam * x ^ (2 * k)`. -/
theorem evenPower_monomial_firstOrder_sharp {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    sSup (Set.range (fun z ↦
      sSup ((fun x ↦ |deriv (symmetricPotentialIndSol
        (fun y : ℝ ↦ lam * y ^ (2 * k)) z) x|) '' {z}ᶜ))) = 1 ∧
    sSup (Set.range (fun z ↦
      sSup (Set.range (fun x ↦
        |deriv (fun y : ℝ ↦ lam * y ^ (2 * k)) x *
          symmetricPotentialIndSol (fun y : ℝ ↦ lam * y ^ (2 * k)) z x|)))) = 1 := by
  have hfun : (fun y : ℝ ↦ lam * y ^ (2 * k)) = subbotinPotential ((2 * k : ℕ) : ℝ) lam := by
    ext y
    exact (subbotin_evenPower_eq k lam y).symm
  rw [hfun]
  exact evenPower_firstOrder_sharp hk hlam

/-- Quartic Kolmogorov factor `C_K(lam * x ^ 4) = Γ(1 / 4) / (8 * lam ^ (1 / 4))` for `lam > 0`. -/
theorem quartic_kolmogorovFactor {lam : ℝ} (hlam : 0 < lam) :
    symmetricPotentialKolmogorovFactor (fun x : ℝ ↦ lam * x ^ 4) =
      Real.Gamma (1 / 4) / (8 * lam ^ (1 / 4 : ℝ)) := by
  have h := evenPower_monomial_kolmogorovFactor (k := 2) (by decide) hlam
  norm_num at h ⊢
  exact h

/-- Sharp unit first-order Stein factors for the quartic potential `x ↦ lam * x ^ 4` (`lam > 0`). -/
theorem quartic_firstOrder_sharp {lam : ℝ} (hlam : 0 < lam) :
    sSup (Set.range (fun z ↦
      sSup ((fun x ↦ |deriv (symmetricPotentialIndSol
        (fun y : ℝ ↦ lam * y ^ 4) z) x|) '' {z}ᶜ))) = 1 ∧
    sSup (Set.range (fun z ↦
      sSup (Set.range (fun x ↦
        |deriv (fun y : ℝ ↦ lam * y ^ 4) x *
          symmetricPotentialIndSol (fun y : ℝ ↦ lam * y ^ 4) z x|)))) = 1 := by
  have h := evenPower_monomial_firstOrder_sharp (k := 2) (by decide) hlam
  norm_num at h ⊢
  exact h

/-- Critical Curie--Weiss Kolmogorov factor `C_K(x ^ 4 / 12) = 12 ^ (1 / 4) * Γ(1 / 4) / 8`. -/
theorem curieWeiss_kolmogorovFactor :
    symmetricPotentialKolmogorovFactor (fun x : ℝ ↦ x ^ 4 / 12) =
      (12 : ℝ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4) / 8 := by
  have hfun : (fun x : ℝ ↦ x ^ 4 / 12) = fun x : ℝ ↦ (1 / 12 : ℝ) * x ^ 4 := by
    ext x
    ring
  rw [hfun, quartic_kolmogorovFactor (by norm_num)]
  have h12 : ((1 / 12 : ℝ) ^ (1 / 4 : ℝ))⁻¹ = (12 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.inv_rpow (by norm_num), one_div, inv_inv]
  calc
    Real.Gamma (1 / 4) / (8 * (1 / 12 : ℝ) ^ (1 / 4 : ℝ))
        = ((1 / 12 : ℝ) ^ (1 / 4 : ℝ))⁻¹ * Real.Gamma (1 / 4) / 8 := by ring
    _ = (12 : ℝ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4) / 8 := by rw [h12]

/-- Sharp unit first-order Stein factors for the critical Curie--Weiss potential `x ^ 4 / 12`. -/
theorem curieWeiss_firstOrder_sharp :
    sSup (Set.range (fun z ↦
      sSup ((fun x ↦ |deriv (symmetricPotentialIndSol
        (fun y : ℝ ↦ y ^ 4 / 12) z) x|) '' {z}ᶜ))) = 1 ∧
    sSup (Set.range (fun z ↦
      sSup (Set.range (fun x ↦
        |deriv (fun y : ℝ ↦ y ^ 4 / 12) x *
          symmetricPotentialIndSol (fun y : ℝ ↦ y ^ 4 / 12) z x|)))) = 1 := by
  have hfun : (fun y : ℝ ↦ y ^ 4 / 12) = fun y : ℝ ↦ (1 / 12 : ℝ) * y ^ 4 := by
    ext y
    ring
  rw [hfun]
  exact quartic_firstOrder_sharp (by norm_num)

end SmoothRegime


end Papers.arxiv_2609_25380
