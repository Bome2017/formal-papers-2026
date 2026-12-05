module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj Bhagwat, William E. Strawderman,
   Edward I. George, "Proper Bayes minimax multiple shrinkage estimation", arXiv:2607.23717,
   https://arxiv.org/abs/2607.23717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23717.MultipleShrinkage
public import TauCeti.Probability.Distributions.MultivariateT.PDF

import PaperLib.Statistics.Bayesian.NormalInverseGamma
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Rescaled Multivariate Student-$t$ Priors for Proper Bayes Minimax Multiple Shrinkage

This module formalizes the rescaled multivariate Student-$t$ normal variance mixture family from
Section 5 (Example 3) of Pankaj Bhagwat, William E. Strawderman, and Edward I. George,
"Proper Bayes minimax multiple shrinkage estimation" (`arXiv:2607.23717`).

Under the shrinkage-scale mixing density
`h_{m,κ}(λ) = ((m κ / 2)^(m / 2) / Γ(m / 2)) λ^(m / 2 - 1) (1 - λ)^(-(m + 2) / 2)`
`  * exp(-m κ λ / (2 (1 - λ)))`
on `(0, 1)` for `m > 0` and `κ > 0`, the unrescaled (`a = 1`) hierarchical normal variance mixture
prior `θ | λ ~ N_d(θ₀, ((1 - λ) / λ) I_d)` marginalizes exactly to the `d`-dimensional multivariate
Student-$t$ law with location `θ₀`, scale matrix `κ I_d`, and `m` degrees of freedom. Verifying all
monotonicity, integrability, and endpoint conditions for `κ ≥ (m + 2) / m`, we establish
monotonicity and sharp `[0, d + m]` bounds for the associated shrinkage function `r(t)`, prove the
exact limit `lim_{t → ∞} r(t) = d + m` and supremum `sup_{t ≥ 0} r(t) = d + m`, characterize the
allowable parameter region `0 < m < d - 4` (requiring `d ≥ 6` for integer degrees of freedom), and
deduce proper Bayes optimality and minimaxity of the rescaled Student-$t$ multiple-shrinkage
estimator together with an unconditional two-target witness in `ℝ^6`.

All proofs are carried out under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_23717.studentMixingDensity`,
  `Papers.arxiv_2607_23717.studentMixingDensity_pos`,
  `Papers.arxiv_2607_23717.integral_studentMixingDensity_eq_one`,
  `Papers.arxiv_2607_23717.integrableOn_studentMixingDensity`,
  `Papers.arxiv_2607_23717.isProbabilityMeasure_mixingMeasure_student`:
  Student-$t$ shrinkage mixing density `h_{m,κ}` on `(0, 1)`, strict positivity, unit normalization,
  and probability-measure property.
- `Papers.arxiv_2607_23717.varianceMixturePrior_studentMixingDensity_one`,
  `Papers.arxiv_2607_23717.varianceMixturePrior_studentMixingDensity_one_zero`,
  `Papers.arxiv_2607_23717.integral_studentMixingDensity_mul_multivariateGaussianPDFReal`,
  `Papers.arxiv_2607_23717.integral_studentMixingDensity_mul_multivariateGaussianPDFReal_zero`,
  `Papers.arxiv_2607_23717.multivariateTPDFReal_zero_smul_one`:
  exact measure-level and density-level marginalization of the hierarchical Student-$t$ prior at
  `a = 1` to `TauCeti.Probability.multivariateTMeasure` and
  `TauCeti.Probability.multivariateTPDFReal`.
- `Papers.arxiv_2607_23717.absolutelyContinuousOnInterval_studentMixingDensity`,
  `Papers.arxiv_2607_23717.logDerivShrinkage_studentMixingDensity`,
  `Papers.arxiv_2607_23717.deriv_logDerivShrinkage_studentMixingDensity`,
  `Papers.arxiv_2607_23717.monotoneOn_logDerivShrinkage_studentMixingDensity`,
  `Papers.arxiv_2607_23717.le_logDerivShrinkage_studentMixingDensity`,
  `Papers.arxiv_2607_23717.integrableOn_logDerivShrinkage_studentMixingDensity`,
  `Papers.arxiv_2607_23717.tendsto_rpow_mul_studentMixingDensity_nhdsWithin_Ioi_zero`,
  `Papers.arxiv_2607_23717.tendsto_studentMixingDensity_nhdsWithin_Iio_one`:
  closed-form score `ℓ(λ)` and derivative `ℓ'(λ)`, monotonicity and lower bound `A = 1 - m / 2`
  for `κ ≥ (m + 2) / m`, weighted score integrability, and endpoint limits at `0⁺` and `1⁻`.
- `Papers.arxiv_2607_23717.monotoneOn_varianceMixtureShrinkageFun_studentMixingDensity`,
  `Papers.arxiv_2607_23717.antitoneOn_varianceMixtureShrinkageFun_studentMixingDensity_div`,
  `Papers.arxiv_2607_23717.varianceMixtureShrinkageFun_studentMixingDensity_bounds`,
  `Papers.arxiv_2607_23717.tendsto_varianceMixtureShrinkageFun_studentMixingDensity_atTop`,
  `Papers.arxiv_2607_23717.sSup_varianceMixtureShrinkageFun_studentMixingDensity`:
  monotonicity of `r`, antitonicity of `r(t) / t`, `[0, d + m]` bounds, exact limit `d + m` at `∞`,
  and exact supremum `sup_{t ≥ 0} r(t) = d + m`.
- `Papers.arxiv_2607_23717.studentRhoMax`,
  `Papers.arxiv_2607_23717.studentThreshold`,
  `Papers.arxiv_2607_23717.student_upper_bound_range_iff`,
  `Papers.arxiv_2607_23717.student_nat_dof_range_iff`,
  `Papers.arxiv_2607_23717.isBayesEstimator_and_isMinimaxEstimator_studentMultiplePrior`,
  `Papers.arxiv_2607_23717.isBayesEstimator_and_isMinimaxEstimator_student_six_example`:
  allowable parameter characterizations, threshold `t_{m,κ}`, proper Bayes minimax multiple
  shrinkage theorem, and concrete unconditional two-target witness in `ℝ^6`.

## Source correspondence

Corresponds to Section 5, Example 3 (lines 642–818) of `arXiv:2607.23717`:
- Mixing density and exact Student-$t$ prior marginalization (lines 644–671):
  `studentMixingDensity`, `integral_studentMixingDensity_eq_one`,
  `isProbabilityMeasure_mixingMeasure_student`, `varianceMixturePrior_studentMixingDensity_one`,
  `integral_studentMixingDensity_mul_multivariateGaussianPDFReal_zero`,
  `multivariateTPDFReal_zero_smul_one`,
  `integral_studentMixingDensity_mul_multivariateGaussianPDFReal_zero_eq`.
- Score, derivative, and regularity verification for  (lines 673–735):
  `absolutelyContinuousOnInterval_studentMixingDensity`,
  `logDerivShrinkage_studentMixingDensity`, `deriv_logDerivShrinkage_studentMixingDensity`,
  `monotoneOn_logDerivShrinkage_studentMixingDensity`,
  `le_logDerivShrinkage_studentMixingDensity`,
  `integrableOn_logDerivShrinkage_studentMixingDensity`,
  `tendsto_rpow_mul_studentMixingDensity_nhdsWithin_Ioi_zero`,
  `tendsto_studentMixingDensity_nhdsWithin_Iio_one`.
- Shrinkage monotonicity, sharp bounds, and asymptotic limit (lines 736–770):
  `monotoneOn_varianceMixtureShrinkageFun_studentMixingDensity`,
  `deriv_varianceMixtureShrinkageFun_studentMixingDensity_nonneg`,
  `antitoneOn_varianceMixtureShrinkageFun_studentMixingDensity_div`,
  `varianceMixtureShrinkageFun_studentMixingDensity_bounds`,
  `tendsto_varianceMixtureShrinkageFun_studentMixingDensity_atTop`,
  `sSup_varianceMixtureShrinkageFun_studentMixingDensity`.
- Parameter range, threshold `t_{m,κ}`, and proper Bayes minimaxity under
   (lines 770–818):
  `studentRhoMax`, `studentThreshold`, `student_upper_bound_range_iff`,
  `five_le_of_student_dof_range`, `student_nat_dof_range_iff`,
  `six_le_of_student_nat_dof_range`, `studentRhoMax_eq_div`, `studentRhoMax_pos`,
  `studentThreshold_pos`, `sub_two_le_studentThreshold`,
  `varianceMixtureShrinkageFun_studentThreshold`,
  `isBayesEstimator_and_isMinimaxEstimator_studentMultiplePrior`,
  `isMinimaxEstimator_studentMultiplePrior`,
  `isBayesEstimator_and_isMinimaxEstimator_student_six_example`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2607_23717

/-! ### 1. Student-$t$ Mixing Density, Normalization, and Marginal Prior Identity -/

/-- Mixing density
`h_{m,κ}(λ) = ((m κ / 2)^(m / 2) / Γ(m / 2)) λ^(m / 2 - 1) (1 - λ)^(-(m + 2) / 2)`
`  * exp(-m κ λ / (2 (1 - λ)))`
on `(0, 1)` generating the multivariate Student-$t$ prior with `m` degrees of freedom and scale
parameter `κ`. -/
def studentMixingDensity (m κ l : ℝ) : ℝ :=
  (m * κ / 2) ^ (m / 2) / Real.Gamma (m / 2) * l ^ (m / 2 - 1) *
    (1 - l) ^ (-(m + 2) / 2) * Real.exp (-(m * κ * l) / (2 * (1 - l)))

/-- Definitional unfolding of `studentMixingDensity`. -/
theorem studentMixingDensity_def (m κ l : ℝ) :
    studentMixingDensity m κ l =
      (m * κ / 2) ^ (m / 2) / Real.Gamma (m / 2) * l ^ (m / 2 - 1) *
        (1 - l) ^ (-(m + 2) / 2) * Real.exp (-(m * κ * l) / (2 * (1 - l))) := rfl

/-- Pointwise evaluation of `studentMixingDensity`. -/
@[simp, grind =]
theorem studentMixingDensity_apply (m κ l : ℝ) :
    studentMixingDensity m κ l =
      (m * κ / 2) ^ (m / 2) / Real.Gamma (m / 2) * l ^ (m / 2 - 1) *
        (1 - l) ^ (-(m + 2) / 2) * Real.exp (-(m * κ * l) / (2 * (1 - l))) := rfl

/-- Strict positivity of `studentMixingDensity m κ` on `(0, 1)` for `m > 0` and `κ > 0`. -/
theorem studentMixingDensity_pos {m κ l : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (hl : l ∈ Ioo (0 : ℝ) 1) : 0 < studentMixingDensity m κ l := by
  rw [studentMixingDensity_def]
  have h1 : 0 < 1 - l := sub_pos.mpr hl.2
  have hΓ : 0 < Real.Gamma (m / 2) := Real.Gamma_pos_of_pos (half_pos hm)
  have h0 : 0 < l := hl.1
  positivity

/-- Nonnegativity of `studentMixingDensity m κ` on `(0, 1)` for `m > 0` and `κ > 0`. -/
theorem studentMixingDensity_nonneg {m κ l : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (hl : l ∈ Ioo (0 : ℝ) 1) : 0 ≤ studentMixingDensity m κ l :=
  (studentMixingDensity_pos hm hκ hl).le

private def invOneAdd (s : ℝ) : ℝ := 1 / (1 + s)

private lemma invOneAdd_mem_Ioo {s : ℝ} (hs : 0 < s) : invOneAdd s ∈ Ioo (0 : ℝ) 1 := by
  dsimp [invOneAdd]
  exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma hasDerivAt_invOneAdd {s : ℝ} (hs : 0 < s) :
    HasDerivAt invOneAdd (-((1 + s) ^ 2)⁻¹) s := by
  have h1 : 1 + s ≠ 0 := by linarith
  have hd := ((hasDerivAt_id s).const_add 1).inv h1
  convert hd using 1
  · ext u; simp [invOneAdd]
  · dsimp only [id_eq]; ring

private lemma injOn_invOneAdd : InjOn invOneAdd (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  dsimp [invOneAdd] at hxy
  have hx1 : 1 + x ≠ 0 := by linarith [mem_Ioi.mp hx]
  have hy1 : 1 + y ≠ 0 := by linarith [mem_Ioi.mp hy]
  have heq : 1 + x = 1 + y := by field_simp [hx1, hy1] at hxy; linarith
  linarith

private lemma image_invOneAdd_Ioi : invOneAdd '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
  ext l
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact invOneAdd_mem_Ioo hs
  · intro hl
    refine ⟨(1 - l) / l, div_pos (sub_pos.mpr hl.2) hl.1, ?_⟩
    dsimp [invOneAdd]
    have hl0 : l ≠ 0 := hl.1.ne'
    have h1 : 1 + (1 - l) / l = 1 / l := by field_simp [hl0]; ring
    rw [h1, one_div_one_div]

private lemma one_sub_div_invOneAdd {s : ℝ} (hs : 0 < s) :
    (1 - invOneAdd s) / invOneAdd s = s := by
  dsimp [invOneAdd]
  have hs1 : 1 + s ≠ 0 := by linarith
  field_simp [hs1]
  ring

private lemma one_div_invOneAdd_sub_one {s : ℝ} (hs : 0 < s) :
    1 / invOneAdd s - 1 = s := by
  dsimp [invOneAdd]
  have hs1 : 1 + s ≠ 0 := by linarith
  field_simp [hs1]
  ring

private lemma inv_sq_mul_studentMixingDensity_invOneAdd {m κ s : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (hs : 0 < s) :
    ((1 + s) ^ 2)⁻¹ * studentMixingDensity m κ (invOneAdd s) =
      inverseGammaPDFReal (m / 2) (m * κ / 2) s := by
  have hs1 : 0 < 1 + s := by linarith
  have hα : 0 < m / 2 := half_pos hm
  have hβ : 0 < m * κ / 2 := by positivity
  rw [studentMixingDensity_def, inverseGammaPDFReal_of_pos hα hβ hs]
  have h1sub : 1 - invOneAdd s = s * (1 + s)⁻¹ := by
    dsimp [invOneAdd]; field_simp [hs1.ne']; ring
  have hexp : -(m * κ * invOneAdd s) / (2 * (1 - invOneAdd s)) = -(m * κ / 2) / s := by
    rw [h1sub]; dsimp [invOneAdd]; field_simp [hs.ne', hs1.ne']
  have hl_rpow : (invOneAdd s) ^ (m / 2 - 1) = (1 + s) ^ (1 - m / 2) := by
    dsimp [invOneAdd]
    rw [one_div, Real.inv_rpow hs1.le, ← Real.rpow_neg hs1.le]
    congr 1; ring
  have h1_rpow : (1 - invOneAdd s) ^ (-(m + 2) / 2) =
      s ^ (-(m / 2) - 1) * (1 + s) ^ (m / 2 + 1) := by
    rw [h1sub, Real.mul_rpow hs.le (inv_nonneg.mpr hs1.le), Real.inv_rpow hs1.le,
      ← Real.rpow_neg hs1.le]
    congr 1
    · congr 1; ring
    · congr 1; ring
  have hjac_rpow : ((1 + s) ^ 2)⁻¹ = (1 + s) ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast (1 + s) 2, ← Real.rpow_neg hs1.le]; norm_num
  have hcomb : (1 + s) ^ (-2 : ℝ) * ((1 + s) ^ (1 - m / 2) * (1 + s) ^ (m / 2 + 1)) = 1 := by
    rw [← Real.rpow_add hs1, ← Real.rpow_add hs1]
    have hexp0 : (-2 : ℝ) + (1 - m / 2 + (m / 2 + 1)) = 0 := by ring
    rw [hexp0, Real.rpow_zero]
  rw [hexp, hl_rpow, h1_rpow, hjac_rpow]
  set C := (m * κ / 2) ^ (m / 2) / Real.Gamma (m / 2)
  set E := Real.exp (-(m * κ / 2) / s)
  calc (1 + s) ^ (-2 : ℝ) *
        (C * (1 + s) ^ (1 - m / 2) * (s ^ (-(m / 2) - 1) * (1 + s) ^ (m / 2 + 1)) * E)
      = ((1 + s) ^ (-2 : ℝ) * ((1 + s) ^ (1 - m / 2) * (1 + s) ^ (m / 2 + 1))) *
          (C * s ^ (-(m / 2) - 1) * E) := by ring
    _ = C * s ^ (-(m / 2) - 1) * E := by rw [hcomb, one_mul]

private lemma map_invOneAdd_inverseGammaMeasure {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ) :
    (inverseGammaMeasure (m / 2) (m * κ / 2)).map invOneAdd =
      mixingMeasure (studentMixingDensity m κ) := by
  have hrest : inverseGammaMeasure (m / 2) (m * κ / 2) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity (inverseGammaPDF (m / 2) (m * κ / 2)) := by
    conv_lhs => rw [inverseGammaMeasure_eq_withDensity, ← indicator_Ioi_inverseGammaPDF]
    exact withDensity_indicator (s := Ioi (0 : ℝ)) measurableSet_Ioi _
  have hweight : inverseGammaPDF (m / 2) (m * κ / 2) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun s ↦ ENNReal.ofReal |-((1 + s) ^ 2)⁻¹| *
        (fun l ↦ ENNReal.ofReal (studentMixingDensity m κ l)) (invOneAdd s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs1 : 0 < 1 + s := by linarith [mem_Ioi.mp hs]
    rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs1)),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)),
      inv_sq_mul_studentMixingDensity_invOneAdd hm hκ hs, inverseGammaPDF_eq_ofReal]
  rw [hrest, withDensity_congr_ae hweight,
    TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul measurableSet_Ioi
      (f := fun l ↦ ENNReal.ofReal (studentMixingDensity m κ l))
      (fun s hs ↦ (hasDerivAt_invOneAdd hs).hasDerivWithinAt) injOn_invOneAdd,
    image_invOneAdd_Ioi, mixingMeasure_def]

/-- The Student-$t$ mixing density `studentMixingDensity m κ` integrates to `1` over `(0, 1)` for
`m > 0` and `κ > 0`. -/
theorem integral_studentMixingDensity_eq_one {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ) :
    ∫ l in Ioo (0 : ℝ) 1, studentMixingDensity m κ l = 1 := by
  rw [← image_invOneAdd_Ioi,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun s hs ↦ (hasDerivAt_invOneAdd hs).hasDerivWithinAt) injOn_invOneAdd]
  have hcongr : EqOn
      (fun s ↦ |-((1 + s) ^ 2)⁻¹| • studentMixingDensity m κ (invOneAdd s))
      (inverseGammaPDFReal (m / 2) (m * κ / 2)) (Ioi (0 : ℝ)) := by
    intro s hs
    have hs1 : 0 < 1 + s := by linarith [mem_Ioi.mp hs]
    dsimp only
    rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs1))]
    exact inv_sq_mul_studentMixingDensity_invOneAdd hm hκ hs
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_eq_integral_of_ae_compl_eq_zero]
  · exact ProbabilityTheory.integral_inverseGammaPDFReal_eq_one (half_pos hm) (by positivity)
  · exact ae_of_all _ fun s hs ↦ inverseGammaPDFReal_of_nonpos (not_lt.mp hs) _ _

/-- `studentMixingDensity m κ` is integrable on `(0, 1)` for `m > 0` and `κ > 0`. -/
theorem integrableOn_studentMixingDensity {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ) :
    IntegrableOn (studentMixingDensity m κ) (Ioo (0 : ℝ) 1) volume :=
  Integrable.of_integral_ne_zero
    (by rw [integral_studentMixingDensity_eq_one hm hκ]; exact one_ne_zero)

/-- For `m > 0` and `κ > 0`, `mixingMeasure (studentMixingDensity m κ)` is a probability measure. -/
theorem isProbabilityMeasure_mixingMeasure_student {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ) :
    IsProbabilityMeasure (mixingMeasure (studentMixingDensity m κ)) :=
  isProbabilityMeasure_mixingMeasure (fun _ hl ↦ studentMixingDensity_nonneg hm hκ hl)
    (integral_studentMixingDensity_eq_one hm hκ)

/-- **Exact measure-level Student-$t$ marginal prior at unit scale (`a = 1`)**: for `m > 0`,
`κ > 0`, and any center `θ₀ ∈ ℝ^d`, the hierarchical normal variance mixture prior
`varianceMixturePrior (studentMixingDensity m κ) 1 θ₀` equals the multivariate Student-$t$ law
`multivariateTMeasure θ₀ (κ • 1) m`. -/
theorem varianceMixturePrior_studentMixingDensity_one {d : ℕ} {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    varianceMixturePrior (studentMixingDensity m κ) 1 θ₀ =
      multivariateTMeasure θ₀ (κ • (1 : Matrix (Fin d) (Fin d) ℝ)) m := by
  have hmeas_φ : Measurable invOneAdd := by unfold invOneAdd; fun_prop
  have hmeas_K : Measurable fun l : ℝ ↦
      multivariateGaussian θ₀ (((1 / l) - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    measurable_multivariateGaussian.comp (measurable_const.prodMk (by fun_prop))
  rw [varianceMixturePrior_def, ← map_invOneAdd_inverseGammaMeasure hm hκ,
    Measure.bind_map hmeas_φ.aemeasurable hmeas_K.aemeasurable]
  have hae : (fun s : ℝ ↦
        multivariateGaussian θ₀ (((1 / invOneAdd s) - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      =ᵐ[inverseGammaMeasure (m / 2) (m * κ / 2)]
      fun s ↦ multivariateGaussian θ₀ (s • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    filter_upwards [ae_pos_inverseGammaMeasure (m / 2) (m * κ / 2)] with s hs
    rw [one_div_invOneAdd_sub_one hs]
  rw [Measure.bind_congr_right hae,
    ProbabilityTheory.bind_inverseGammaMeasure_multivariateGaussian θ₀
      Matrix.PosDef.one.posSemidef (half_pos hm) (by positivity)]
  have hscale : (m * κ / 2) / (m / 2) = κ := by field_simp [hm.ne']
  have hdof : 2 * (m / 2) = m := by ring
  rw [hscale, hdof]

/-- Specialization of `varianceMixturePrior_studentMixingDensity_one` to center `θ₀ = 0`. -/
theorem varianceMixturePrior_studentMixingDensity_one_zero {d : ℕ} {m κ : ℝ}
    (hm : 0 < m) (hκ : 0 < κ) :
    varianceMixturePrior (studentMixingDensity m κ) 1 (0 : EuclideanSpace ℝ (Fin d)) =
      multivariateTMeasure 0 (κ • (1 : Matrix (Fin d) (Fin d) ℝ)) m :=
  varianceMixturePrior_studentMixingDensity_one hm hκ 0

/-- **Exact density-level Student-$t$ marginalization at unit scale (`a = 1`)**: integrating
`N_d(θ₀, ((1 - λ) / λ) I_d)` against `studentMixingDensity m κ` over `(0, 1)` produces
`multivariateTPDFReal θ₀ (κ • 1) m θ`. -/
theorem integral_studentMixingDensity_mul_multivariateGaussianPDFReal {d : ℕ} {m κ : ℝ}
    (hm : 0 < m) (hκ : 0 < κ) (θ₀ θ : EuclideanSpace ℝ (Fin d)) :
    (∫ l in Ioo (0 : ℝ) 1,
        studentMixingDensity m κ l *
          multivariateGaussianPDFReal θ₀
            (((1 - l) / l) • (1 : Matrix (Fin d) (Fin d) ℝ)) θ) =
      multivariateTPDFReal θ₀ (κ • (1 : Matrix (Fin d) (Fin d) ℝ)) m θ := by
  rw [← image_invOneAdd_Ioi,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun s hs ↦ (hasDerivAt_invOneAdd hs).hasDerivWithinAt) injOn_invOneAdd]
  have hcongr : EqOn
      (fun s ↦ |-((1 + s) ^ 2)⁻¹| •
        (studentMixingDensity m κ (invOneAdd s) *
          multivariateGaussianPDFReal θ₀
            (((1 - invOneAdd s) / invOneAdd s) • (1 : Matrix (Fin d) (Fin d) ℝ)) θ))
      (fun s ↦ inverseGammaPDFReal (m / 2) (m * κ / 2) s *
        multivariateGaussianPDFReal θ₀ (s • (1 : Matrix (Fin d) (Fin d) ℝ)) θ)
      (Ioi (0 : ℝ)) := by
    intro s hs
    have hs1 : 0 < 1 + s := by linarith [mem_Ioi.mp hs]
    dsimp only
    rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs1)), ← mul_assoc,
      inv_sq_mul_studentMixingDensity_invOneAdd hm hκ hs, one_sub_div_invOneAdd hs]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_eq_integral_of_ae_compl_eq_zero]
  · rw [ProbabilityTheory.integral_inverseGammaPDFReal_mul_multivariateGaussianPDFReal
      θ₀ Matrix.PosDef.one (half_pos hm) (by positivity) θ]
    have hscale : (m * κ / 2) / (m / 2) = κ := by field_simp [hm.ne']
    have hdof : 2 * (m / 2) = m := by ring
    rw [hscale, hdof]
  · refine ae_of_all _ fun s hs ↦ ?_
    simp [inverseGammaPDFReal_of_nonpos (not_lt.mp hs)]

/-- Centered (`θ₀ = 0`) density-level Student-$t$ marginalization formula at `a = 1`. -/
theorem integral_studentMixingDensity_mul_multivariateGaussianPDFReal_zero {d : ℕ} {m κ : ℝ}
    (hm : 0 < m) (hκ : 0 < κ) (θ : EuclideanSpace ℝ (Fin d)) :
    (∫ l in Ioo (0 : ℝ) 1,
        studentMixingDensity m κ l *
          multivariateGaussianPDFReal 0
            (((1 - l) / l) • (1 : Matrix (Fin d) (Fin d) ℝ)) θ) =
      multivariateTPDFReal 0 (κ • (1 : Matrix (Fin d) (Fin d) ℝ)) m θ :=
  integral_studentMixingDensity_mul_multivariateGaussianPDFReal hm hκ 0 θ

/-- Closed-form expression for the centered isotropic multivariate Student-$t$ density
`multivariateTPDFReal 0 (κ • 1) m θ` when `m > 0` and `κ > 0`. -/
theorem multivariateTPDFReal_zero_smul_one {d : ℕ} {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    multivariateTPDFReal 0 (κ • (1 : Matrix (Fin d) (Fin d) ℝ)) m θ =
      Real.Gamma ((m + d) / 2) / (Real.Gamma (m / 2) * (m * Real.pi * κ) ^ ((d : ℝ) / 2)) *
        (1 + ‖θ‖ ^ 2 / (m * κ)) ^ (-(m + d) / 2) := by
  have hiso := ProbabilityTheory.isoStudentTPDFReal_eq_multivariateTPDFReal
    (α := m / 2) (β := m * κ / 2) (half_pos hm) (by positivity) (0 : EuclideanSpace ℝ (Fin d)) θ
  have hscale : (m * κ / 2) / (m / 2) = κ := by field_simp [hm.ne']
  have hdof : 2 * (m / 2) = m := by ring
  rw [hscale, hdof] at hiso
  rw [← hiso, ProbabilityTheory.isoStudentTPDFReal_def, ProbabilityTheory.isoStudentTConst_def,
    Fintype.card_fin, sub_zero,
    show m / 2 + (d : ℝ) / 2 = (m + d) / 2 by ring,
    show 2 * Real.pi * (m * κ / 2) = m * Real.pi * κ by ring,
    show 2 * (m * κ / 2) = m * κ by ring,
    show -((m + (d : ℝ)) / 2) = -(m + d) / 2 by ring]

/-- Closed-form centered Student-$t$ marginalization identity on `ℝ^d` at `a = 1`. -/
theorem integral_studentMixingDensity_mul_multivariateGaussianPDFReal_zero_eq {d : ℕ} {m κ : ℝ}
    (hm : 0 < m) (hκ : 0 < κ) (θ : EuclideanSpace ℝ (Fin d)) :
    (∫ l in Ioo (0 : ℝ) 1,
        studentMixingDensity m κ l *
          multivariateGaussianPDFReal 0
            (((1 - l) / l) • (1 : Matrix (Fin d) (Fin d) ℝ)) θ) =
      Real.Gamma ((m + d) / 2) / (Real.Gamma (m / 2) * (m * Real.pi * κ) ^ ((d : ℝ) / 2)) *
        (1 + ‖θ‖ ^ 2 / (m * κ)) ^ (-(m + d) / 2) :=
  (integral_studentMixingDensity_mul_multivariateGaussianPDFReal_zero hm hκ θ).trans
    (multivariateTPDFReal_zero_smul_one hm hκ θ)

/-! ### 2. Score `ℓ(λ)`, Derivative `ℓ'(λ)`, and Regularity Conditions -/

private lemma contDiffAt_studentMixingDensity (m κ : ℝ) {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ⊤ (studentMixingDensity m κ) l := by
  have hl0 : l ≠ 0 := hl.1.ne'
  have hl1 : 1 - l ≠ 0 := (sub_pos.mpr hl.2).ne'
  have h2l1 : 2 * (1 - l) ≠ 0 := mul_ne_zero two_ne_zero hl1
  unfold studentMixingDensity
  have hf1 : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ x ^ (m / 2 - 1)) l :=
    contDiffAt_id.rpow_const_of_ne hl0
  have hf2 : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ (1 - x) ^ (-(m + 2) / 2)) l :=
    (contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne hl1
  have hf3 : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ Real.exp (-(m * κ * x) / (2 * (1 - x)))) l :=
    Real.contDiff_exp.contDiffAt.comp l
      (((contDiffAt_const.mul contDiffAt_id).neg).div
        (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)) h2l1)
  exact ((contDiffAt_const.mul hf1).mul hf2).mul hf3

/-- Smoothness (`C^1`) of `studentMixingDensity m κ` on every compact subinterval `[u, v] ⊂ (0, 1)`.
-/
theorem contDiffOn_studentMixingDensity (m κ : ℝ) {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (hv : v < 1) :
    ContDiffOn ℝ 1 (studentMixingDensity m κ) (uIcc u v) := by
  rw [uIcc_of_le huv]
  intro l hl
  exact ((contDiffAt_studentMixingDensity m κ
    ⟨hu.trans_le hl.1, hl.2.trans_lt hv⟩).of_le le_top).contDiffWithinAt

/-- Local absolute continuity of `studentMixingDensity m κ` on every compact subinterval
`[u, v] ⊂ (0, 1)`. -/
theorem absolutelyContinuousOnInterval_studentMixingDensity (m κ : ℝ) {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (hv : v < 1) :
    AbsolutelyContinuousOnInterval (studentMixingDensity m κ) u v :=
  (contDiffOn_studentMixingDensity m κ hu huv hv).absolutelyContinuousOnInterval

private lemma hasDerivAt_one_sub (l : ℝ) : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) l :=
  (((hasDerivAt_const l (1 : ℝ)).sub (hasDerivAt_id l)).congr_of_eventuallyEq
    (.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num)

private lemma hasDerivAt_div_one_sub {l : ℝ} (hl : l ≠ 1) :
    HasDerivAt (fun x : ℝ ↦ x / (1 - x)) (1 / (1 - l) ^ 2) l := by
  have hl1 : 1 - l ≠ 0 := sub_ne_zero.mpr hl.symm
  have hd := (hasDerivAt_id l).div (hasDerivAt_one_sub l) hl1
  refine hd.congr_deriv ?_
  dsimp only [id_eq]
  field_simp [hl1]
  ring

private lemma hasDerivAt_studentMixingDensity (m κ : ℝ) {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (studentMixingDensity m κ)
      (studentMixingDensity m κ l *
        ((m / 2 - 1) / l + (m + 2) / (2 * (1 - l)) - m * κ / (2 * (1 - l) ^ 2))) l := by
  have hl0 : l ≠ 0 := hl.1.ne'
  have hl1_pos : 0 < 1 - l := sub_pos.mpr hl.2
  have hl1 : 1 - l ≠ 0 := hl1_pos.ne'
  set C := (m * κ / 2) ^ (m / 2) / Real.Gamma (m / 2)
  have hf1 : HasDerivAt (fun x : ℝ ↦ x ^ (m / 2 - 1))
      ((m / 2 - 1) * l ^ (m / 2 - 1) / l) l := by
    have hd := Real.hasDerivAt_rpow_const (x := l) (p := m / 2 - 1) (Or.inl hl0)
    refine hd.congr_deriv ?_
    rw [Real.rpow_sub_one hl0]; ring
  have hf2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (-(m + 2) / 2))
      ((m + 2) * (1 - l) ^ (-(m + 2) / 2) / (2 * (1 - l))) l := by
    have hd := (hasDerivAt_one_sub l).rpow_const (p := -(m + 2) / 2) (Or.inl hl1)
    refine hd.congr_deriv ?_
    rw [Real.rpow_sub_one hl1]; field_simp [hl1]
  have hf3 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(m * κ * x) / (2 * (1 - x))))
      ((-m * κ / (2 * (1 - l) ^ 2)) * Real.exp (-(m * κ * l) / (2 * (1 - l)))) l := by
    have hlin : (fun x : ℝ ↦ -(m * κ * x) / (2 * (1 - x))) =
        fun x ↦ -(m * κ / 2) * (x / (1 - x)) := by
      ext x
      by_cases hx : 1 - x = 0
      · simp [hx]
      · field_simp [hx]
    have hg : HasDerivAt (fun x : ℝ ↦ -(m * κ * x) / (2 * (1 - x)))
        (-m * κ / (2 * (1 - l) ^ 2)) l := by
      rw [hlin]
      refine ((hasDerivAt_div_one_sub hl.2.ne).const_mul (-(m * κ / 2))).congr_deriv ?_
      field_simp [hl1]
    exact hg.exp.congr_deriv (by ring)
  have hprod := (((hf1.const_mul C).mul hf2).mul hf3)
  refine (hprod.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.mul_apply, studentMixingDensity_def, C]
  · dsimp only [Pi.mul_apply, studentMixingDensity_def, C]
    field_simp [hl0, hl1]
    ring

/-- Closed-form logarithmic derivative score `ℓ(λ) = -λ h'_{m,κ}(λ) / h_{m,κ}(λ)` on `(0, 1)`
for `m > 0` and `κ > 0`:
`ℓ(λ) = 1 - m / 2 - (m + 2) λ / (2 (1 - λ)) + m κ λ / (2 (1 - λ)²)`. -/
theorem logDerivShrinkage_studentMixingDensity {m κ l : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (hl : l ∈ Ioo (0 : ℝ) 1) :
    logDerivShrinkage (studentMixingDensity m κ) l =
      1 - m / 2 - (m + 2) * l / (2 * (1 - l)) + m * κ * l / (2 * (1 - l) ^ 2) := by
  have hh_ne : studentMixingDensity m κ l ≠ 0 := (studentMixingDensity_pos hm hκ hl).ne'
  have hl0 : l ≠ 0 := hl.1.ne'
  have hl1 : 1 - l ≠ 0 := (sub_pos.mpr hl.2).ne'
  rw [logDerivShrinkage_def, (hasDerivAt_studentMixingDensity m κ hl).deriv]
  field_simp [hh_ne, hl0, hl1]
  ring

private lemma hasDerivAt_logDerivShrinkage_studentMixingDensity {m κ l : ℝ}
    (hm : 0 < m) (hκ : 0 < κ) (hl : l ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (logDerivShrinkage (studentMixingDensity m κ))
      ((m * κ - (m + 2) + (m * κ + m + 2) * l) / (2 * (1 - l) ^ 3)) l := by
  have hl1 : 1 - l ≠ 0 := (sub_pos.mpr hl.2).ne'
  have heq : logDerivShrinkage (studentMixingDensity m κ) =ᶠ[𝓝 l]
      fun x ↦ (1 - m / 2) - ((m + 2) / 2) * (x / (1 - x)) +
        (m * κ / 2) * (x / (1 - x) ^ 2) := by
    filter_upwards [Ioo_mem_nhds hl.1 hl.2] with x hx
    have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    rw [logDerivShrinkage_studentMixingDensity hm hκ hx]
    field_simp [hx1]
  have hd_sq : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (-2 * (1 - l)) l :=
    ((hasDerivAt_one_sub l).pow 2).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x : ℝ ↦ x / (1 - x) ^ 2) ((1 + l) / (1 - l) ^ 3) l := by
    have hd := (hasDerivAt_id l).div hd_sq (pow_ne_zero 2 hl1)
    refine hd.congr_deriv ?_
    dsimp only [id_eq]
    field_simp [hl1]
    ring
  have hd_rhs := (((hasDerivAt_const l (1 - m / 2)).sub
    ((hasDerivAt_div_one_sub hl.2.ne).const_mul ((m + 2) / 2))).add
      (hd2.const_mul (m * κ / 2)))
  refine (hd_rhs.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp [hl1]
  ring

/-- Exact derivative formula for `logDerivShrinkage (studentMixingDensity m κ)` on `(0, 1)` when
`m > 0` and `κ > 0`:
`ℓ'(λ) = (m κ - (m + 2) + (m κ + m + 2) λ) / (2 (1 - λ)³)`. -/
theorem deriv_logDerivShrinkage_studentMixingDensity {m κ l : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (hl : l ∈ Ioo (0 : ℝ) 1) :
    deriv (logDerivShrinkage (studentMixingDensity m κ)) l =
      (m * κ - (m + 2) + (m * κ + m + 2) * l) / (2 * (1 - l) ^ 3) :=
  (hasDerivAt_logDerivShrinkage_studentMixingDensity hm hκ hl).deriv

/-- When `m > 0` and `(m + 2) / m ≤ κ`, `logDerivShrinkage (studentMixingDensity m κ)` is
non-decreasing on `(0, 1)`. -/
theorem monotoneOn_logDerivShrinkage_studentMixingDensity {m κ : ℝ}
    (hm : 0 < m) (hκ : (m + 2) / m ≤ κ) :
    MonotoneOn (logDerivShrinkage (studentMixingDensity m κ)) (Ioo (0 : ℝ) 1) := by
  have hκ_pos : 0 < κ := (div_pos (by linarith) hm).trans_le hκ
  have hmκ : m + 2 ≤ κ * m := (div_le_iff₀ hm).mp hκ
  have hcont : ContinuousOn (logDerivShrinkage (studentMixingDensity m κ)) (Ioo (0 : ℝ) 1) :=
    fun l hl ↦ (hasDerivAt_logDerivShrinkage_studentMixingDensity hm hκ_pos
      hl).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (logDerivShrinkage (studentMixingDensity m κ))
      (interior (Ioo (0 : ℝ) 1)) := by
    rw [interior_Ioo]
    exact fun l hl ↦ (hasDerivAt_logDerivShrinkage_studentMixingDensity hm hκ_pos
      hl).differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) hcont hdiff fun l hl ↦ ?_
  rw [interior_Ioo] at hl
  rw [deriv_logDerivShrinkage_studentMixingDensity hm hκ_pos hl]
  have hnum : 0 ≤ m * κ - (m + 2) + (m * κ + m + 2) * l := by
    nlinarith [hl.1, hm, hκ_pos]
  have hden : 0 ≤ 2 * (1 - l) ^ 3 := by
    have : 0 < 1 - l := sub_pos.mpr hl.2
    positivity
  exact div_nonneg hnum hden

/-- When `m > 0` and `(m + 2) / m ≤ κ`, `1 - m / 2 ≤ logDerivShrinkage (studentMixingDensity m κ) l`
for all `l ∈ (0, 1)`. -/
theorem le_logDerivShrinkage_studentMixingDensity {m κ l : ℝ}
    (hm : 0 < m) (hκ : (m + 2) / m ≤ κ) (hl : l ∈ Ioo (0 : ℝ) 1) :
    1 - m / 2 ≤ logDerivShrinkage (studentMixingDensity m κ) l := by
  have hκ_pos : 0 < κ := (div_pos (by linarith) hm).trans_le hκ
  have hmκ : m + 2 ≤ κ * m := (div_le_iff₀ hm).mp hκ
  have hl1_pos : 0 < 1 - l := sub_pos.mpr hl.2
  rw [logDerivShrinkage_studentMixingDensity hm hκ_pos hl]
  suffices h0 : 0 ≤ -((m + 2) * l / (2 * (1 - l))) + m * κ * l / (2 * (1 - l) ^ 2) by linarith
  have hrew : -((m + 2) * l / (2 * (1 - l))) + m * κ * l / (2 * (1 - l) ^ 2) =
      l * (m * κ - (m + 2) + (m + 2) * l) / (2 * (1 - l) ^ 2) := by
    field_simp [hl1_pos.ne']; ring
  rw [hrew]
  exact div_nonneg (mul_nonneg hl.1.le (by nlinarith [hl.1, hm])) (by positivity)

private lemma mul_div_one_sub_studentMixingDensity {m κ l : ℝ}
    (hm : 0 < m) (hκ : 0 < κ) (hl : l ∈ Ioo (0 : ℝ) 1) :
    (l / (1 - l)) * studentMixingDensity m κ l =
      κ⁻¹ * studentMixingDensity (m + 2) (m * κ / (m + 2)) l := by
  have hm2 : 0 < m + 2 := by linarith
  have hmκ2 : 0 < m * κ / 2 := by positivity
  have hl1 : 0 < 1 - l := sub_pos.mpr hl.2
  rw [studentMixingDensity_def, studentMixingDensity_def]
  have hprod : (m + 2) * (m * κ / (m + 2)) / 2 = m * κ / 2 := by
    field_simp [hm2.ne']
  have hgam : Real.Gamma ((m + 2) / 2) = (m / 2) * Real.Gamma (m / 2) := by
    rw [show (m + 2) / 2 = m / 2 + 1 by ring, Real.Gamma_add_one (half_pos hm).ne']
  have hc_pow : (m * κ / 2) ^ ((m + 2) / 2) = (m * κ / 2) ^ (m / 2) * (m * κ / 2) := by
    rw [show (m + 2) / 2 = m / 2 + 1 by ring, Real.rpow_add hmκ2, Real.rpow_one]
  have hl_pow : l ^ ((m + 2) / 2 - 1) = l ^ (m / 2 - 1) * l := by
    rw [show (m + 2) / 2 - 1 = (m / 2 - 1) + 1 by ring, Real.rpow_add hl.1, Real.rpow_one]
  have h1_pow : (1 - l) ^ (-(m + 2 + 2) / 2) = (1 - l) ^ (-(m + 2) / 2) / (1 - l) := by
    rw [show -(m + 2 + 2) / 2 = -(m + 2) / 2 - 1 by ring, Real.rpow_sub_one hl1.ne']
  have hexp : -((m + 2) * (m * κ / (m + 2)) * l) / (2 * (1 - l)) =
      -(m * κ * l) / (2 * (1 - l)) := by
    congr 2; field_simp [hm2.ne']
  rw [hprod, hgam, hc_pow, hl_pow, h1_pow, hexp]
  have hΓ_ne : Real.Gamma (m / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hm)).ne'
  field_simp [hm.ne', hκ.ne', hl1.ne', hΓ_ne]

/-- Weighted score integrability `∫_{(0,1)} λ^(d/2) h_{m,κ}(λ) |ℓ(λ)| dλ < ∞` for every dimension
`d` and parameters `m > 0`, `κ > 0`. -/
theorem integrableOn_logDerivShrinkage_studentMixingDensity (d : ℕ) {m κ : ℝ}
    (hm : 0 < m) (hκ : 0 < κ) :
    IntegrableOn
      (fun l ↦ l ^ ((d : ℝ) / 2) * studentMixingDensity m κ l *
        |logDerivShrinkage (studentMixingDensity m κ) l|)
      (Ioo (0 : ℝ) 1) volume := by
  set m₁ := m + 2
  set κ₁ := m * κ / (m + 2)
  have hm₁ : 0 < m₁ := by dsimp [m₁]; linarith
  have hκ₁ : 0 < κ₁ := by dsimp [κ₁]; positivity
  set m₂ := m₁ + 2
  set κ₂ := m₁ * κ₁ / (m₁ + 2)
  have hm₂ : 0 < m₂ := by dsimp [m₂]; linarith
  have hκ₂ : 0 < κ₂ := by dsimp [κ₂]; positivity
  set c₀ := |1 - m / 2|
  set c₁ := |m * κ - m - 2| / (2 * κ)
  set c₂ := m * κ / (2 * κ * κ₁)
  let dom : ℝ → ℝ := fun l ↦
    c₀ * studentMixingDensity m κ l +
      c₁ * studentMixingDensity m₁ κ₁ l +
      c₂ * studentMixingDensity m₂ κ₂ l
  have hdom_int : IntegrableOn dom (Ioo (0 : ℝ) 1) volume :=
    (((integrableOn_studentMixingDensity hm hκ).const_mul c₀).add
      ((integrableOn_studentMixingDensity hm₁ hκ₁).const_mul c₁)).add
      ((integrableOn_studentMixingDensity hm₂ hκ₂).const_mul c₂)
  have hcont : ContinuousOn
      (fun l ↦ l ^ ((d : ℝ) / 2) * studentMixingDensity m κ l *
        |logDerivShrinkage (studentMixingDensity m κ) l|) (Ioo (0 : ℝ) 1) := by
    intro l hl
    have hc1 : ContinuousWithinAt (fun x : ℝ ↦ x ^ ((d : ℝ) / 2)) (Ioo (0 : ℝ) 1) l :=
      (Real.continuousAt_rpow_const l _ (Or.inl hl.1.ne')).continuousWithinAt
    have hc2 : ContinuousWithinAt (studentMixingDensity m κ) (Ioo (0 : ℝ) 1) l :=
      (contDiffAt_studentMixingDensity m κ hl).continuousAt.continuousWithinAt
    have hc3 : ContinuousWithinAt (fun x ↦ |logDerivShrinkage (studentMixingDensity m κ) x|)
        (Ioo (0 : ℝ) 1) l :=
      (hasDerivAt_logDerivShrinkage_studentMixingDensity hm hκ
        hl).continuousAt.norm.continuousWithinAt
    exact (hc1.mul hc2).mul hc3
  refine hdom_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
  have hl_pos := studentMixingDensity_pos hm hκ hl
  have hl1 : 0 < 1 - l := sub_pos.mpr hl.2
  have hld_le : l ^ ((d : ℝ) / 2) ≤ 1 := Real.rpow_le_one hl.1.le hl.2.le (by positivity)
  have hℓ_poly : logDerivShrinkage (studentMixingDensity m κ) l =
      (1 - m / 2) + ((m * κ - m - 2) / 2) * (l / (1 - l)) +
        (m * κ / 2) * (l / (1 - l)) ^ 2 := by
    rw [logDerivShrinkage_studentMixingDensity hm hκ hl]
    field_simp [hl1.ne']
    ring
  have hℓ_abs : |logDerivShrinkage (studentMixingDensity m κ) l| ≤
      |1 - m / 2| + (|m * κ - m - 2| / 2) * (l / (1 - l)) +
        (m * κ / 2) * (l / (1 - l)) ^ 2 := by
    rw [hℓ_poly]
    have hq_nn : 0 ≤ l / (1 - l) := div_nonneg hl.1.le hl1.le
    have hab1 := abs_add_le
      ((1 - m / 2) + ((m * κ - m - 2) / 2) * (l / (1 - l)))
      ((m * κ / 2) * (l / (1 - l)) ^ 2)
    have hab2 := abs_add_le (1 - m / 2) (((m * κ - m - 2) / 2) * (l / (1 - l)))
    have hterm2 : |((m * κ - m - 2) / 2) * (l / (1 - l))| =
        (|m * κ - m - 2| / 2) * (l / (1 - l)) := by
      rw [abs_mul, abs_div, (abs_of_pos zero_lt_two : |(2 : ℝ)| = 2), abs_of_nonneg hq_nn]
    have hterm3 : |(m * κ / 2) * (l / (1 - l)) ^ 2| = (m * κ / 2) * (l / (1 - l)) ^ 2 :=
      abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
    linarith
  have hshift1 := mul_div_one_sub_studentMixingDensity hm hκ hl
  have hshift2 : (l / (1 - l)) ^ 2 * studentMixingDensity m κ l =
      (κ * κ₁)⁻¹ * studentMixingDensity m₂ κ₂ l := by
    calc (l / (1 - l)) ^ 2 * studentMixingDensity m κ l
        = (l / (1 - l)) * ((l / (1 - l)) * studentMixingDensity m κ l) := by ring
      _ = (l / (1 - l)) * (κ⁻¹ * studentMixingDensity m₁ κ₁ l) := by rw [hshift1]
      _ = κ⁻¹ * ((l / (1 - l)) * studentMixingDensity m₁ κ₁ l) := by ring
      _ = κ⁻¹ * (κ₁⁻¹ * studentMixingDensity m₂ κ₂ l) := by
          rw [mul_div_one_sub_studentMixingDensity hm₁ hκ₁ hl]
      _ = (κ * κ₁)⁻¹ * studentMixingDensity m₂ κ₂ l := by rw [mul_inv]; ring
  rw [Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg hl.1.le _) hl_pos.le) (abs_nonneg _))]
  calc l ^ ((d : ℝ) / 2) * studentMixingDensity m κ l *
          |logDerivShrinkage (studentMixingDensity m κ) l|
      ≤ 1 * studentMixingDensity m κ l *
          |logDerivShrinkage (studentMixingDensity m κ) l| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hld_le hl_pos.le) (abs_nonneg _)
    _ ≤ studentMixingDensity m κ l *
          (|1 - m / 2| + (|m * κ - m - 2| / 2) * (l / (1 - l)) +
            (m * κ / 2) * (l / (1 - l)) ^ 2) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left hℓ_abs hl_pos.le
    _ = |1 - m / 2| * studentMixingDensity m κ l +
          (|m * κ - m - 2| / 2) * ((l / (1 - l)) * studentMixingDensity m κ l) +
          (m * κ / 2) * ((l / (1 - l)) ^ 2 * studentMixingDensity m κ l) := by ring
    _ = dom l := by
        rw [hshift1, hshift2]
        dsimp only [dom, c₀, c₁, c₂, m₁, κ₁]
        field_simp [hκ.ne', hκ₁.ne']

/-- Left-endpoint boundary limit `lim_{λ → 0⁺} λ^(d / 2 + 1) h_{m,κ}(λ) = 0` for `m > 0`. -/
theorem tendsto_rpow_mul_studentMixingDensity_nhdsWithin_Ioi_zero (d : ℕ) {m κ : ℝ}
    (hm : 0 < m) :
    Tendsto (fun l ↦ l ^ ((d : ℝ) / 2 + 1) * studentMixingDensity m κ l) (𝓝[>] 0) (𝓝 0) := by
  set C := (m * κ / 2) ^ (m / 2) / Real.Gamma (m / 2)
  set p := ((d : ℝ) + m) / 2
  have hp : 0 < p := by dsimp [p]; positivity
  let g : ℝ → ℝ := fun l ↦
    C * l ^ p * (1 - l) ^ (-(m + 2) / 2) * Real.exp (-(m * κ * l) / (2 * (1 - l)))
  have heq : g =ᶠ[𝓝[>] 0] fun l ↦ l ^ ((d : ℝ) / 2 + 1) * studentMixingDensity m κ l := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with l hl
    dsimp only [g]
    rw [studentMixingDensity_def]
    have hrp : l ^ ((d : ℝ) / 2 + 1) * l ^ (m / 2 - 1) = l ^ p := by
      rw [← Real.rpow_add hl.1]
      congr 1; dsimp [p]; ring
    calc C * l ^ p * (1 - l) ^ (-(m + 2) / 2) * Real.exp (-(m * κ * l) / (2 * (1 - l)))
        = C * (l ^ ((d : ℝ) / 2 + 1) * l ^ (m / 2 - 1)) *
            (1 - l) ^ (-(m + 2) / 2) * Real.exp (-(m * κ * l) / (2 * (1 - l))) := by rw [hrp]
      _ = l ^ ((d : ℝ) / 2 + 1) *
            (C * l ^ (m / 2 - 1) * (1 - l) ^ (-(m + 2) / 2) *
              Real.exp (-(m * κ * l) / (2 * (1 - l)))) := by ring
  have ht1 : Tendsto (fun l : ℝ ↦ l ^ p) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using
      (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
  have ht2 : Tendsto (fun l : ℝ ↦ (1 - l) ^ (-(m + 2) / 2)) (𝓝 (0 : ℝ)) (𝓝 1) := by
    have hc : ContinuousAt (fun l : ℝ ↦ (1 - l) ^ (-(m + 2) / 2)) 0 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))
    simpa using hc.tendsto
  have ht3 : Tendsto (fun l : ℝ ↦ Real.exp (-(m * κ * l) / (2 * (1 - l)))) (𝓝 (0 : ℝ)) (𝓝 1) := by
    have hc : ContinuousAt (fun l : ℝ ↦ Real.exp (-(m * κ * l) / (2 * (1 - l)))) 0 :=
      Real.continuous_exp.continuousAt.comp
        (((continuousAt_const.mul continuousAt_id).neg).div
          (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) (by norm_num))
    simpa using hc.tendsto
  have hg0 : Tendsto g (𝓝 0) (𝓝 0) := by
    have hprod := ((tendsto_const_nhds (x := C).mul ht1).mul ht2).mul ht3
    simpa only [mul_zero, zero_mul, mul_one] using hprod
  exact (hg0.mono_left nhdsWithin_le_nhds).congr' heq

/-- Right-endpoint boundary limit `h₁ = lim_{λ → 1⁻} h_{m,κ}(λ) = 0` for `m > 0` and `κ > 0`. -/
theorem tendsto_studentMixingDensity_nhdsWithin_Iio_one {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ) :
    Tendsto (studentMixingDensity m κ) (𝓝[<] 1) (𝓝 0) := by
  set C := (m * κ / 2) ^ (m / 2) / Real.Gamma (m / 2) * Real.exp (m * κ / 2)
  let g : ℝ → ℝ := fun l ↦
    (C * l ^ (m / 2 - 1)) *
      (((1 - l)⁻¹) ^ ((m + 2) / 2) * Real.exp (-(m * κ / 2) * (1 - l)⁻¹))
  have heq : g =ᶠ[𝓝[<] 1] studentMixingDensity m κ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with l hl
    have hl1 : 0 < 1 - l := sub_pos.mpr hl.2
    dsimp only [g, C]
    rw [studentMixingDensity_def]
    have hrp : ((1 - l)⁻¹) ^ ((m + 2) / 2) = (1 - l) ^ (-(m + 2) / 2) := by
      rw [Real.inv_rpow hl1.le, ← Real.rpow_neg hl1.le]
      congr 1; ring
    have hexp : Real.exp (m * κ / 2) * Real.exp (-(m * κ / 2) * (1 - l)⁻¹) =
        Real.exp (-(m * κ * l) / (2 * (1 - l))) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hl1.ne']
      ring
    rw [hrp]
    calc (m * κ / 2) ^ (m / 2) / Real.Gamma (m / 2) * Real.exp (m * κ / 2) * l ^ (m / 2 - 1) *
          ((1 - l) ^ (-(m + 2) / 2) * Real.exp (-(m * κ / 2) * (1 - l)⁻¹))
        = (m * κ / 2) ^ (m / 2) / Real.Gamma (m / 2) * l ^ (m / 2 - 1) *
            (1 - l) ^ (-(m + 2) / 2) *
            (Real.exp (m * κ / 2) * Real.exp (-(m * κ / 2) * (1 - l)⁻¹)) := by ring
      _ = _ := by rw [hexp]
  have hsub_gt : Tendsto (fun l : ℝ ↦ 1 - l) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun l : ℝ ↦ 1 - l) := continuous_const.sub continuous_id
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with l (hl : l < 1) using sub_pos.mpr hl
  have hinv_top : Tendsto (fun l : ℝ ↦ (1 - l)⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub_gt
  have htail : Tendsto
      (fun l : ℝ ↦ ((1 - l)⁻¹) ^ ((m + 2) / 2) * Real.exp (-(m * κ / 2) * (1 - l)⁻¹))
      (𝓝[<] 1) (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((m + 2) / 2) (m * κ / 2)
      (by positivity)).comp hinv_top
  have hhead : Tendsto (fun l : ℝ ↦ C * l ^ (m / 2 - 1)) (𝓝[<] 1) (𝓝 C) := by
    have hc : ContinuousAt (fun l : ℝ ↦ C * l ^ (m / 2 - 1)) 1 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hg0 : Tendsto g (𝓝[<] 1) (𝓝 (C * 0)) := hhead.mul htail
  rw [mul_zero] at hg0
  exact hg0.congr' heq

/-! ### 3. Shrinkage Monotonicity, Sharp Bounds, and Exact Limit `d + m` at Infinity -/

private lemma exists_monotoneOn_studentMixingDensity {m κ : ℝ}
    (hm : 0 < m) (hκ : (m + 2) / m ≤ κ) :
    ∃ ℓ₀ : ℝ → ℝ, MonotoneOn ℓ₀ (Ioo (0 : ℝ) 1) ∧
      (∀ l ∈ Ioo (0 : ℝ) 1, 1 - m / 2 ≤ ℓ₀ l) ∧
      ℓ₀ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        logDerivShrinkage (studentMixingDensity m κ) :=
  exists_monotoneOn_ae_eq_logDerivShrinkage
    (monotoneOn_logDerivShrinkage_studentMixingDensity hm hκ)
    (fun _ hl ↦ le_logDerivShrinkage_studentMixingDensity hm hκ hl)

private lemma exists_tendsto_studentMixingDensity_one {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ) :
    ∃ h₁ : ℝ, Tendsto (studentMixingDensity m κ) (𝓝[<] 1) (𝓝 h₁) :=
  ⟨0, tendsto_studentMixingDensity_nhdsWithin_Iio_one hm hκ⟩

/-- For `m > 0` and `(m + 2) / m ≤ κ`, the Student-$t$ shrinkage function
`varianceMixtureShrinkageFun d (studentMixingDensity m κ)` is non-decreasing on `[0, ∞)`. -/
theorem monotoneOn_varianceMixtureShrinkageFun_studentMixingDensity (d : ℕ) {m κ : ℝ}
    (hm : 0 < m) (hκ : (m + 2) / m ≤ κ) :
    MonotoneOn (varianceMixtureShrinkageFun d (studentMixingDensity m κ)) (Ici 0) := by
  have hκ_pos : 0 < κ := (div_pos (by linarith) hm).trans_le hκ
  exact monotoneOn_varianceMixtureShrinkageFun d (integrableOn_studentMixingDensity hm hκ_pos)
    (fun _ ↦ studentMixingDensity_pos hm hκ_pos)
    (fun _ _ ↦ absolutelyContinuousOnInterval_studentMixingDensity m κ)
    (exists_monotoneOn_studentMixingDensity hm hκ)
    (integrableOn_logDerivShrinkage_studentMixingDensity d hm hκ_pos)
    (tendsto_rpow_mul_studentMixingDensity_nhdsWithin_Ioi_zero d hm)
    (exists_tendsto_studentMixingDensity_one hm hκ_pos)

/-- Nonnegativity of `deriv (varianceMixtureShrinkageFun d (studentMixingDensity m κ))` on
`[0, ∞)` when `m > 0` and `(m + 2) / m ≤ κ`. -/
theorem deriv_varianceMixtureShrinkageFun_studentMixingDensity_nonneg (d : ℕ) {m κ t : ℝ}
    (hm : 0 < m) (hκ : (m + 2) / m ≤ κ) (ht : 0 ≤ t) :
    0 ≤ deriv (varianceMixtureShrinkageFun d (studentMixingDensity m κ)) t := by
  have hκ_pos : 0 < κ := (div_pos (by linarith) hm).trans_le hκ
  have hmono := monotoneOn_varianceMixtureShrinkageFun_studentMixingDensity d hm hκ
  have hdiff := (contDiff_varianceMixtureShrinkageFun d
    (integrableOn_studentMixingDensity hm hκ_pos)
    (fun _ ↦ studentMixingDensity_pos hm hκ_pos)).differentiable (by decide) t
  rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  exact hmono.derivWithin_nonneg

/-- Antitonicity of `t ↦ varianceMixtureShrinkageFun d (studentMixingDensity m κ) t / t` on
`(0, ∞)` for `m > 0` and `κ > 0`. -/
theorem antitoneOn_varianceMixtureShrinkageFun_studentMixingDensity_div (d : ℕ) {m κ : ℝ}
    (hm : 0 < m) (hκ : 0 < κ) :
    AntitoneOn (fun t ↦ varianceMixtureShrinkageFun d (studentMixingDensity m κ) t / t) (Ioi 0) :=
  antitoneOn_varianceMixtureShrinkageFun_div d
    (integrableOn_studentMixingDensity hm hκ) (fun _ ↦ studentMixingDensity_pos hm hκ)

/-- Sharp lower and upper bounds `0 ≤ r(t) ≤ d + m` for the Student-$t$ shrinkage function on
`[0, ∞)` when `m > 0` and `(m + 2) / m ≤ κ`. -/
theorem varianceMixtureShrinkageFun_studentMixingDensity_bounds (d : ℕ) {m κ t : ℝ}
    (hm : 0 < m) (hκ : (m + 2) / m ≤ κ) (ht : 0 ≤ t) :
    0 ≤ varianceMixtureShrinkageFun d (studentMixingDensity m κ) t ∧
      varianceMixtureShrinkageFun d (studentMixingDensity m κ) t ≤ (d : ℝ) + m := by
  have hκ_pos : 0 < κ := (div_pos (by linarith) hm).trans_le hκ
  exact varianceMixtureShrinkageFun_le_of_le d (integrableOn_studentMixingDensity hm hκ_pos)
    (fun _ ↦ studentMixingDensity_pos hm hκ_pos)
    (fun _ _ ↦ absolutelyContinuousOnInterval_studentMixingDensity m κ)
    (exists_monotoneOn_studentMixingDensity hm hκ)
    (integrableOn_logDerivShrinkage_studentMixingDensity d hm hκ_pos)
    (tendsto_rpow_mul_studentMixingDensity_nhdsWithin_Ioi_zero d hm)
    (exists_tendsto_studentMixingDensity_one hm hκ_pos)
    (by linarith : (d : ℝ) + 2 - 2 * (1 - m / 2) ≤ (d : ℝ) + m) ht

private lemma integrableOn_rpow_studentMixingDensity_mul_exp (d : ℕ) {m κ : ℝ}
    (hm : 0 < m) (hκ : 0 < κ) (t : ℝ) :
    IntegrableOn
      (fun l ↦ l ^ ((d : ℝ) / 2) * studentMixingDensity m κ l * Real.exp (-(l * t) / 2))
      (Ioo (0 : ℝ) 1) volume := by
  have hh := integrableOn_studentMixingDensity hm hκ
  have hmeas : AEStronglyMeasurable
      (fun l : ℝ ↦ l ^ ((d : ℝ) / 2) * Real.exp (-(l * t) / 2))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity)).mul
      (Real.continuous_exp.comp
        (((continuous_id.mul continuous_const).neg).div_const 2)).continuousOn).aestronglyMeasurable
      measurableSet_Ioo
  have hbdd : ∀ᵐ l ∂volume.restrict (Ioo (0 : ℝ) 1),
      ‖l ^ ((d : ℝ) / 2) * Real.exp (-(l * t) / 2)‖ ≤ Real.exp (|t| / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hl.1.le _) (Real.exp_pos _).le)]
    have hexp : Real.exp (-(l * t) / 2) ≤ Real.exp (|t| / 2) := Real.exp_le_exp.mpr <| by
      have hlt : -(l * t) ≤ |t| := calc -(l * t) ≤ |l * t| := neg_le_abs _
        _ = l * |t| := by rw [abs_mul, abs_of_nonneg hl.1.le]
        _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right hl.2.le (abs_nonneg t)
        _ = |t| := one_mul _
      linarith
    exact (mul_le_mul (Real.rpow_le_one hl.1.le hl.2.le (by positivity)) hexp
      (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
  simpa only [IntegrableOn, mul_right_comm _ _ (studentMixingDensity m κ _),
    mul_comm (studentMixingDensity m κ _)] using hh.bdd_mul hmeas hbdd

private lemma integral_rpow_studentMixingDensity_pos_on_Ioo (d : ℕ) {m κ b : ℝ}
    (hm : 0 < m) (hκ : 0 < κ) (hb0 : 0 < b) (hb1 : b ≤ 1) :
    0 < ∫ l in Ioo (0 : ℝ) b, l ^ ((d : ℝ) / 2) * studentMixingDensity m κ l := by
  have hint_full : IntegrableOn
      (fun l ↦ l ^ ((d : ℝ) / 2) * studentMixingDensity m κ l) (Ioo (0 : ℝ) 1) volume := by
    simpa using integrableOn_rpow_studentMixingDensity_mul_exp d hm hκ 0
  have hint : IntegrableOn
      (fun l ↦ l ^ ((d : ℝ) / 2) * studentMixingDensity m κ l) (Ioo (0 : ℝ) b) volume :=
    hint_full.mono_set (Ioo_subset_Ioo_right hb1)
  have hae : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) b)]
      fun l ↦ l ^ ((d : ℝ) / 2) * studentMixingDensity m κ l := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    exact mul_nonneg (Real.rpow_nonneg hl.1.le _)
      (studentMixingDensity_nonneg hm hκ ⟨hl.1, hl.2.trans_le hb1⟩)
  rw [integral_pos_iff_support_of_nonneg_ae hae hint]
  have hsub : Ioo (0 : ℝ) b ⊆ Function.support
      (fun l ↦ l ^ ((d : ℝ) / 2) * studentMixingDensity m κ l) := fun l hl ↦
    (mul_pos (Real.rpow_pos_of_pos hl.1 _)
      (studentMixingDensity_pos hm hκ ⟨hl.1, hl.2.trans_le hb1⟩)).ne'
  calc (0 : ℝ≥0∞) < ENNReal.ofReal (b - 0) := by simp [hb0]
    _ = volume (Ioo (0 : ℝ) b) := Real.volume_Ioo.symm
    _ = (volume.restrict (Ioo (0 : ℝ) b)) (Ioo (0 : ℝ) b) := by simp
    _ ≤ (volume.restrict (Ioo (0 : ℝ) b))
          (Function.support fun l ↦ l ^ ((d : ℝ) / 2) * studentMixingDensity m κ l) :=
        measure_mono hsub

/-- **Exact asymptotic limit of the Student-$t$ shrinkage function**: for every dimension `d` and
parameters `m > 0`, `κ > 0`,
`lim_{t → ∞} varianceMixtureShrinkageFun d (studentMixingDensity m κ) t = d + m`. -/
theorem tendsto_varianceMixtureShrinkageFun_studentMixingDensity_atTop (d : ℕ) {m κ : ℝ}
    (hm : 0 < m) (hκ : 0 < κ) :
    Tendsto (varianceMixtureShrinkageFun d (studentMixingDensity m κ))
      atTop (𝓝 ((d : ℝ) + m)) := by
  set h := studentMixingDensity m κ
  set ℓ := logDerivShrinkage h
  let ψ : ℝ → ℝ := fun l ↦ ℓ l - (1 - m / 2)
  let w : ℝ → ℝ → ℝ := fun t l ↦ l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2)
  have hh_int := integrableOn_studentMixingDensity hm hκ
  have hℓ_int := integrableOn_logDerivShrinkage_studentMixingDensity d hm hκ
  have hψ_cont : ContinuousOn ψ (Ioo (0 : ℝ) 1) := fun l hl ↦
    ((hasDerivAt_logDerivShrinkage_studentMixingDensity hm hκ hl).continuousAt.sub
      continuousAt_const).continuousWithinAt
  have hψ_int0 : IntegrableOn (fun l ↦ l ^ ((d : ℝ) / 2) * h l * |ψ l|)
      (Ioo (0 : ℝ) 1) volume := by
    have hw0_int : IntegrableOn (fun l ↦ l ^ ((d : ℝ) / 2) * h l * |1 - m / 2|)
        (Ioo (0 : ℝ) 1) volume := by
      have h0 := (integrableOn_rpow_studentMixingDensity_mul_exp d hm hκ 0).mul_const |1 - m / 2|
      simpa only [IntegrableOn, h, mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one] using h0
    have hmeas : AEStronglyMeasurable (fun l ↦ l ^ ((d : ℝ) / 2) * h l * |ψ l|)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      refine ContinuousOn.aestronglyMeasurable (fun l hl ↦ ?_) measurableSet_Ioo
      exact (((Real.continuousAt_rpow_const l _ (Or.inl hl.1.ne')).continuousWithinAt.mul
        (contDiffAt_studentMixingDensity m κ hl).continuousAt.continuousWithinAt).mul
        (hψ_cont l hl).norm)
    refine (hℓ_int.add hw0_int).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    have hw_nn : 0 ≤ l ^ ((d : ℝ) / 2) * h l :=
      mul_nonneg (Real.rpow_nonneg hl.1.le _) (studentMixingDensity_nonneg hm hκ hl)
    dsimp only [Pi.add_apply, ψ, ℓ, h]
    rw [Real.norm_of_nonneg (mul_nonneg hw_nn (abs_nonneg _)), ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) hw_nn
  have hψ_wt_int : ∀ {t : ℝ}, 0 ≤ t →
      IntegrableOn (fun l ↦ |ψ l| * w t l) (Ioo (0 : ℝ) 1) volume := by
    intro t ht
    have hexp_meas : AEStronglyMeasurable (fun l : ℝ ↦ Real.exp (-(l * t) / 2))
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (Real.continuous_exp.comp
        (((continuous_id.mul continuous_const).neg).div_const 2)).aestronglyMeasurable
    have hexp_bdd : ∀ᵐ l ∂volume.restrict (Ioo (0 : ℝ) 1),
        ‖Real.exp (-(l * t) / 2)‖ ≤ 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [hl.1]
    simpa only [IntegrableOn, w, show ∀ l, Real.exp (-(l * t) / 2) *
      (l ^ ((d : ℝ) / 2) * h l * |ψ l|) =
        |ψ l| * (l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2))
      from fun _ ↦ by ring] using hψ_int0.bdd_mul hexp_meas hexp_bdd
  have hψ_signed_int : ∀ {t : ℝ}, 0 ≤ t →
      IntegrableOn (fun l ↦ ψ l * w t l) (Ioo (0 : ℝ) 1) volume := by
    intro t ht
    have hmeas : AEStronglyMeasurable (fun l ↦ ψ l * w t l)
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (hψ_cont.aestronglyMeasurable measurableSet_Ioo).mul
        (integrableOn_rpow_studentMixingDensity_mul_exp d hm hκ t).aestronglyMeasurable
    refine (hψ_wt_int ht).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    have hw_nn : 0 ≤ w t l := mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hl.1.le _) (studentMixingDensity_nonneg hm hκ hl))
      (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
  have hψ_zero : Tendsto ψ (𝓝[>] 0) (𝓝 0) := by
    let q : ℝ → ℝ := fun l ↦ -(m + 2) * l / (2 * (1 - l)) + m * κ * l / (2 * (1 - l) ^ 2)
    have hq_eq : q =ᶠ[𝓝[>] 0] ψ := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with l hl
      dsimp only [ψ, ℓ, h, q]
      rw [logDerivShrinkage_studentMixingDensity hm hκ hl]
      ring
    have hq_cont : ContinuousAt q 0 := by
      dsimp only [q]
      have h1 : ContinuousAt (fun l : ℝ ↦ -(m + 2) * l / (2 * (1 - l))) 0 :=
        ((continuousAt_const.mul continuousAt_id).div
          (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) (by norm_num))
      have h2 : ContinuousAt (fun l : ℝ ↦ m * κ * l / (2 * (1 - l) ^ 2)) 0 :=
        ((continuousAt_const.mul continuousAt_id).div
          (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2)) (by norm_num))
      exact h1.add h2
    have hq0 : Tendsto q (𝓝 0) (𝓝 0) := by simpa [q] using hq_cont.tendsto
    exact (hq0.mono_left nhdsWithin_le_nhds).congr' hq_eq
  have hr_diff : ∀ {t : ℝ}, 0 < t →
      varianceMixtureShrinkageFun d h t - ((d : ℝ) + m) =
        -2 * ((∫ l in Ioo (0 : ℝ) 1, ψ l * w t l) /
          (∫ l in Ioo (0 : ℝ) 1, w t l)) := by
    intro t ht
    have hibp := varianceMixtureShrinkageFun_eq_sub_expectation d hh_int
      (fun _ hl ↦ studentMixingDensity_pos hm hκ hl)
      (fun _ _ hu huv hv ↦ absolutelyContinuousOnInterval_studentMixingDensity m κ hu huv hv)
      (EventuallyEq.rfl : ℓ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] logDerivShrinkage h)
      hℓ_int
      (tendsto_rpow_mul_studentMixingDensity_nhdsWithin_Ioi_zero d hm)
      (tendsto_studentMixingDensity_nhdsWithin_Iio_one hm hκ) ht
    have hw_int : IntegrableOn (w t) (Ioo (0 : ℝ) 1) volume :=
      integrableOn_rpow_studentMixingDensity_mul_exp d hm hκ t
    have hden_pos : 0 < ∫ l in Ioo (0 : ℝ) 1, w t l := by
      have hpos := varianceMixtureProfile_pos d hh_int
        (fun _ hl ↦ studentMixingDensity_pos hm hκ hl) t
      rw [varianceMixtureProfile_def] at hpos
      exact pos_of_mul_pos_right hpos (Real.rpow_nonneg (by positivity) _)
    have hnum_split : (∫ l in Ioo (0 : ℝ) 1, ℓ l * l ^ ((d : ℝ) / 2) * h l *
          Real.exp (-(l * t) / 2)) =
        (∫ l in Ioo (0 : ℝ) 1, ψ l * w t l) +
          (1 - m / 2) * ∫ l in Ioo (0 : ℝ) 1, w t l := by
      have hcongr : (fun l ↦ ℓ l * l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2)) =
          fun l ↦ ψ l * w t l + (1 - m / 2) * w t l := by
        ext l; dsimp only [ψ, w]; ring
      rw [hcongr, integral_add (hψ_signed_int ht.le) (hw_int.const_mul (1 - m / 2)),
        integral_const_mul]
    rw [hibp, mul_zero, zero_div, sub_zero, hnum_split]
    change ((d : ℝ) + 2 - 2 * (((∫ l in Ioo (0 : ℝ) 1, ψ l * w t l) +
        (1 - m / 2) * ∫ l in Ioo (0 : ℝ) 1, w t l) /
        ∫ l in Ioo (0 : ℝ) 1, w t l)) - ((d : ℝ) + m) = _
    field_simp [hden_pos.ne']
    ring
  suffices hlim : Tendsto
      (fun t ↦ (∫ l in Ioo (0 : ℝ) 1, ψ l * w t l) / (∫ l in Ioo (0 : ℝ) 1, w t l))
      atTop (𝓝 0) by
    have h2 : Tendsto
        (fun t ↦ ((d : ℝ) + m) + -2 *
          ((∫ l in Ioo (0 : ℝ) 1, ψ l * w t l) / (∫ l in Ioo (0 : ℝ) 1, w t l)))
        atTop (𝓝 ((d : ℝ) + m)) := by
      simpa using tendsto_const_nhds.add (hlim.const_mul (-2))
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    linarith [hr_diff ht]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hψ_zero (ε / 2) (half_pos hε)
  set δ := min (δ₀ / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by norm_num)
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  have hδ_lt_one : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hψ_head : ∀ l ∈ Ioo (0 : ℝ) δ, |ψ l| ≤ ε / 2 := fun l hl ↦ by
    have hlt := hδ₀_bd hl.1
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hl.1]; linarith [hl.2, hδ_lt_δ₀])
    rw [Real.dist_eq, sub_zero] at hlt
    exact hlt.le
  set M_ψ := ∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2) * h l * |ψ l|
  set c₀ := ∫ l in Ioo (0 : ℝ) (δ / 2), l ^ ((d : ℝ) / 2) * h l
  have hc₀_pos : 0 < c₀ :=
    integral_rpow_studentMixingDensity_pos_on_Ioo d hm hκ (half_pos hδ_pos) (by linarith)
  have htail_lim : Tendsto (fun t : ℝ ↦ (M_ψ / c₀) * Real.exp (-(δ / 4) * t)) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-(δ / 4) * t)) atTop (𝓝 0) := by
      simpa [Real.rpow_zero, one_mul] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (δ / 4) (by positivity)
    simpa using hexp0.const_mul (M_ψ / c₀)
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 2) (half_pos hε)
  refine ⟨max T₀ 1, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right T₀ 1).trans ht)
  have ht_T₀ : T₀ ≤ t := (le_max_left T₀ 1).trans ht
  have hw_int : IntegrableOn (w t) (Ioo (0 : ℝ) 1) volume :=
    integrableOn_rpow_studentMixingDensity_mul_exp d hm hκ t
  have hden_pos : 0 < ∫ l in Ioo (0 : ℝ) 1, w t l := by
    have hpos := varianceMixtureProfile_pos d hh_int
      (fun _ hl ↦ studentMixingDensity_pos hm hκ hl) t
    rw [varianceMixtureProfile_def] at hpos
    exact pos_of_mul_pos_right hpos (Real.rpow_nonneg (by positivity) _)
  have hunion : Ioo (0 : ℝ) δ ∪ Ico δ 1 = Ioo (0 : ℝ) 1 :=
    Ioo_union_Ico_eq_Ioo hδ_pos hδ_lt_one.le
  have hdisj : Disjoint (Ioo (0 : ℝ) δ) (Ico δ 1) :=
    Set.disjoint_left.mpr fun l hl1 hl2 ↦ not_le_of_gt hl1.2 hl2.1
  have hsplit : (∫ l in Ioo (0 : ℝ) 1, |ψ l| * w t l) =
      (∫ l in Ioo (0 : ℝ) δ, |ψ l| * w t l) + (∫ l in Ico δ 1, |ψ l| * w t l) := by
    rw [← hunion]
    exact setIntegral_union hdisj measurableSet_Ico
      ((hψ_wt_int ht_pos.le).mono_set (Ioo_subset_Ioo_right hδ_lt_one.le))
      ((hψ_wt_int ht_pos.le).mono_set (Ico_subset_Ioo_left hδ_pos))
  have hhead_le : (∫ l in Ioo (0 : ℝ) δ, |ψ l| * w t l) ≤
      (ε / 2) * ∫ l in Ioo (0 : ℝ) 1, w t l := by
    have hsub : Ioo (0 : ℝ) δ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hδ_lt_one.le
    have h1 : (∫ l in Ioo (0 : ℝ) δ, |ψ l| * w t l) ≤
        ∫ l in Ioo (0 : ℝ) δ, (ε / 2) * w t l := by
      refine setIntegral_mono_on ((hψ_wt_int ht_pos.le).mono_set hsub)
        ((hw_int.mono_set hsub).const_mul (ε / 2)) measurableSet_Ioo fun l hl ↦ ?_
      have hw_nn : 0 ≤ w t l := mul_nonneg
        (mul_nonneg (Real.rpow_nonneg hl.1.le _) (studentMixingDensity_nonneg hm hκ (hsub hl)))
        (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right (hψ_head l hl) hw_nn
    have h2 : (∫ l in Ioo (0 : ℝ) δ, w t l) ≤ ∫ l in Ioo (0 : ℝ) 1, w t l := by
      refine setIntegral_mono_set hw_int ?_ hsub.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
      exact mul_nonneg
        (mul_nonneg (Real.rpow_nonneg hl.1.le _) (studentMixingDensity_nonneg hm hκ hl))
        (Real.exp_pos _).le
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (half_pos hε).le)
  have htail_num : (∫ l in Ico δ 1, |ψ l| * w t l) ≤
      M_ψ * Real.exp (-(δ * t) / 2) := by
    have hsub : Ico δ 1 ⊆ Ioo (0 : ℝ) 1 := Ico_subset_Ioo_left hδ_pos
    have h1 : (∫ l in Ico δ 1, |ψ l| * w t l) ≤
        ∫ l in Ico δ 1, Real.exp (-(δ * t) / 2) * (l ^ ((d : ℝ) / 2) * h l * |ψ l|) := by
      refine setIntegral_mono_on ((hψ_wt_int ht_pos.le).mono_set hsub)
        ((hψ_int0.mono_set hsub).const_mul _) measurableSet_Ico fun l hl ↦ ?_
      have hl_ioo := hsub hl
      have hw0_nn : 0 ≤ l ^ ((d : ℝ) / 2) * h l * |ψ l| :=
        mul_nonneg
          (mul_nonneg (Real.rpow_nonneg hl_ioo.1.le _) (studentMixingDensity_nonneg hm hκ hl_ioo))
          (abs_nonneg _)
      have hexp_le : Real.exp (-(l * t) / 2) ≤ Real.exp (-(δ * t) / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hl.1, ht_pos])
      calc |ψ l| * w t l
          = Real.exp (-(l * t) / 2) * (l ^ ((d : ℝ) / 2) * h l * |ψ l|) := by dsimp only [w]; ring
        _ ≤ Real.exp (-(δ * t) / 2) * (l ^ ((d : ℝ) / 2) * h l * |ψ l|) :=
            mul_le_mul_of_nonneg_right hexp_le hw0_nn
    have h2 : (∫ l in Ico δ 1, l ^ ((d : ℝ) / 2) * h l * |ψ l|) ≤ M_ψ := by
      refine setIntegral_mono_set hψ_int0 ?_ hsub.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
      exact mul_nonneg
        (mul_nonneg (Real.rpow_nonneg hl.1.le _) (studentMixingDensity_nonneg hm hκ hl))
        (abs_nonneg _)
    rw [integral_const_mul] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq (mul_comm _ _))
  have hden_ge : c₀ * Real.exp (-(δ * t) / 4) ≤ ∫ l in Ioo (0 : ℝ) 1, w t l := by
    have hsub : Ioo (0 : ℝ) (δ / 2) ⊆ Ioo (0 : ℝ) 1 :=
      Ioo_subset_Ioo_right (by linarith)
    have hw0_int : IntegrableOn (fun l ↦ l ^ ((d : ℝ) / 2) * h l)
        (Ioo (0 : ℝ) (δ / 2)) volume := by
      have h0 := (integrableOn_rpow_studentMixingDensity_mul_exp d hm hκ 0).mono_set hsub
      simpa only [h, mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one] using h0
    have h1 : Real.exp (-(δ * t) / 4) * c₀ ≤ ∫ l in Ioo (0 : ℝ) (δ / 2), w t l := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hw0_int.const_mul _) (hw_int.mono_set hsub)
        measurableSet_Ioo fun l hl ↦ ?_
      have hw0_nn : 0 ≤ l ^ ((d : ℝ) / 2) * h l :=
        mul_nonneg (Real.rpow_nonneg hl.1.le _) (studentMixingDensity_nonneg hm hκ (hsub hl))
      have hexp_ge : Real.exp (-(δ * t) / 4) ≤ Real.exp (-(l * t) / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hl.2, ht_pos])
      calc Real.exp (-(δ * t) / 4) * (l ^ ((d : ℝ) / 2) * h l)
          ≤ Real.exp (-(l * t) / 2) * (l ^ ((d : ℝ) / 2) * h l) :=
            mul_le_mul_of_nonneg_right hexp_ge hw0_nn
        _ = w t l := by dsimp only [w]; ring
    have h2 : (∫ l in Ioo (0 : ℝ) (δ / 2), w t l) ≤ ∫ l in Ioo (0 : ℝ) 1, w t l := by
      refine setIntegral_mono_set hw_int ?_ hsub.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
      exact mul_nonneg
        (mul_nonneg (Real.rpow_nonneg hl.1.le _) (studentMixingDensity_nonneg hm hκ hl))
        (Real.exp_pos _).le
    linarith
  have habs_int : |∫ l in Ioo (0 : ℝ) 1, ψ l * w t l| ≤
      ∫ l in Ioo (0 : ℝ) 1, |ψ l| * w t l := by
    calc |∫ l in Ioo (0 : ℝ) 1, ψ l * w t l|
        ≤ ∫ l in Ioo (0 : ℝ) 1, ‖ψ l * w t l‖ :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ = ∫ l in Ioo (0 : ℝ) 1, |ψ l| * w t l := by
          refine setIntegral_congr_fun measurableSet_Ioo fun l hl ↦ ?_
          have hw_nn : 0 ≤ w t l := mul_nonneg
            (mul_nonneg (Real.rpow_nonneg hl.1.le _) (studentMixingDensity_nonneg hm hκ hl))
            (Real.exp_pos _).le
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
  have hM_nn : 0 ≤ M_ψ := by
    refine setIntegral_nonneg measurableSet_Ioo fun l hl ↦ ?_
    exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hl.1.le _) (studentMixingDensity_nonneg hm hκ hl))
      (abs_nonneg _)
  have htail_div : (∫ l in Ico δ 1, |ψ l| * w t l) / (∫ l in Ioo (0 : ℝ) 1, w t l) < ε / 2 := by
    have h1 : (∫ l in Ico δ 1, |ψ l| * w t l) / (∫ l in Ioo (0 : ℝ) 1, w t l) ≤
        (M_ψ * Real.exp (-(δ * t) / 2)) / (c₀ * Real.exp (-(δ * t) / 4)) := by
      calc (∫ l in Ico δ 1, |ψ l| * w t l) / (∫ l in Ioo (0 : ℝ) 1, w t l)
          ≤ (M_ψ * Real.exp (-(δ * t) / 2)) / (∫ l in Ioo (0 : ℝ) 1, w t l) :=
            div_le_div_of_nonneg_right htail_num hden_pos.le
        _ ≤ (M_ψ * Real.exp (-(δ * t) / 2)) / (c₀ * Real.exp (-(δ * t) / 4)) :=
            div_le_div_of_nonneg_left (mul_nonneg hM_nn (Real.exp_pos _).le)
              (mul_pos hc₀_pos (Real.exp_pos _)) hden_ge
    have h2 : (M_ψ * Real.exp (-(δ * t) / 2)) / (c₀ * Real.exp (-(δ * t) / 4)) =
        (M_ψ / c₀) * Real.exp (-(δ / 4) * t) := by
      have hexp_split : Real.exp (-(δ * t) / 2) =
          Real.exp (-(δ / 4) * t) * Real.exp (-(δ * t) / 4) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split]
      field_simp [hc₀_pos.ne', (Real.exp_pos (-(δ * t) / 4)).ne']
    have h3 := hT₀ t ht_T₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (div_nonneg hM_nn hc₀_pos.le)
      (Real.exp_pos _).le)] at h3
    linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hden_pos]
  calc |∫ l in Ioo (0 : ℝ) 1, ψ l * w t l| / ∫ l in Ioo (0 : ℝ) 1, w t l
      ≤ (∫ l in Ioo (0 : ℝ) 1, |ψ l| * w t l) / ∫ l in Ioo (0 : ℝ) 1, w t l :=
        div_le_div_of_nonneg_right habs_int hden_pos.le
    _ = (∫ l in Ioo (0 : ℝ) δ, |ψ l| * w t l) / (∫ l in Ioo (0 : ℝ) 1, w t l) +
          (∫ l in Ico δ 1, |ψ l| * w t l) / (∫ l in Ioo (0 : ℝ) 1, w t l) := by
        rw [hsplit, add_div]
    _ < ε / 2 + ε / 2 := by
        have hh_div : (∫ l in Ioo (0 : ℝ) δ, |ψ l| * w t l) /
            (∫ l in Ioo (0 : ℝ) 1, w t l) ≤ ε / 2 := (div_le_iff₀ hden_pos).mpr hhead_le
        linarith
    _ = ε := add_halves ε

/-- For `m > 0` and `(m + 2) / m ≤ κ`, the exact supremum of the Student-$t$ shrinkage function
over `[0, ∞)` is `d + m`. -/
theorem sSup_varianceMixtureShrinkageFun_studentMixingDensity (d : ℕ) {m κ : ℝ}
    (hm : 0 < m) (hκ : (m + 2) / m ≤ κ) :
    sSup (varianceMixtureShrinkageFun d (studentMixingDensity m κ) '' Ici 0) = (d : ℝ) + m := by
  have hκ_pos : 0 < κ := (div_pos (by linarith) hm).trans_le hκ
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨0, 0, le_rfl, varianceMixtureShrinkageFun_zero d _⟩ ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact (varianceMixtureShrinkageFun_studentMixingDensity_bounds d hm hκ ht).2
  · intro c hc
    have hev := (tendsto_varianceMixtureShrinkageFun_studentMixingDensity_atTop d hm
      hκ_pos).eventually (Ioi_mem_nhds hc)
    obtain ⟨T, hT⟩ := eventually_atTop.mp hev
    exact ⟨_, ⟨max T 0, le_max_right T 0, rfl⟩, hT (max T 0) (le_max_left T 0)⟩

/-! ### 4. Parameter Ranges, Threshold `t_{m,κ}`, Proper Bayes Minimaxity, and `ℝ^6` Witness -/

/-- Maximum allowable cross-region radius parameter `ρ_max = (d - m - 4) / (2 (m + 2))` for the
Student-$t$ multiple-shrinkage family with `b = d + m`. -/
def studentRhoMax (d : ℕ) (m : ℝ) : ℝ :=
  ((d : ℝ) - m - 4) / (2 * (m + 2))

/-- Definitional unfolding of `studentRhoMax`. -/
theorem studentRhoMax_def (d : ℕ) (m : ℝ) :
    studentRhoMax d m = ((d : ℝ) - m - 4) / (2 * (m + 2)) := rfl

/-- Pointwise evaluation of `studentRhoMax`. -/
@[simp, grind =]
theorem studentRhoMax_apply (d : ℕ) (m : ℝ) :
    studentRhoMax d m = ((d : ℝ) - m - 4) / (2 * (m + 2)) := rfl

/-- Generalized inverse threshold
`t_{m,κ} = inf {t > 0 : varianceMixtureShrinkageFun d (studentMixingDensity m κ) t ≥ d - 2}`
for the Student-$t$ mixing density. -/
def studentThreshold (d : ℕ) (m κ : ℝ) : ℝ :=
  varianceMixtureThreshold d (studentMixingDensity m κ)

/-- Definitional unfolding of `studentThreshold`. -/
theorem studentThreshold_def (d : ℕ) (m κ : ℝ) :
    studentThreshold d m κ = varianceMixtureThreshold d (studentMixingDensity m κ) := rfl

/-- Pointwise evaluation of `studentThreshold`. -/
@[simp, grind =]
theorem studentThreshold_apply (d : ℕ) (m κ : ℝ) :
    studentThreshold d m κ = varianceMixtureThreshold d (studentMixingDensity m κ) := rfl

/-- For `m > 0`, the multiple-shrinkage upper-bound range `d - 2 < d + m < 2 (d - 2)` is
equivalent to `m < d - 4`. -/
theorem student_upper_bound_range_iff {d : ℕ} {m : ℝ} (hm : 0 < m) :
    ((d : ℝ) - 2 < (d : ℝ) + m ∧ (d : ℝ) + m < 2 * ((d : ℝ) - 2)) ↔ m < (d : ℝ) - 4 :=
  ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- Any real degrees-of-freedom parameter `m` satisfying `0 < m < d - 4` forces `5 ≤ d`. -/
theorem five_le_of_student_dof_range {d : ℕ} {m : ℝ} (hm : 0 < m) (hmd : m < (d : ℝ) - 4) :
    5 ≤ d := by
  have hd_gt : (4 : ℝ) < (d : ℝ) := by linarith
  exact Nat.lt_iff_add_one_le.mp (by exact_mod_cast hd_gt : 4 < d)

/-- For integer degrees of freedom `m_nat : ℕ`, the allowable Student-$t$ range
`0 < m_nat < d - 4` is equivalent to `1 ≤ m_nat ∧ m_nat + 5 ≤ d`. -/
theorem student_nat_dof_range_iff {d m_nat : ℕ} :
    (0 < (m_nat : ℝ) ∧ (m_nat : ℝ) < (d : ℝ) - 4) ↔ (1 ≤ m_nat ∧ m_nat + 5 ≤ d) := by
  constructor
  · rintro ⟨hpos, hlt⟩
    have hm1 : 1 ≤ m_nat := Nat.lt_iff_add_one_le.mp (by exact_mod_cast hpos : 0 < m_nat)
    have hd_lt : (m_nat + 4 : ℕ) < d := by
      have : ((m_nat + 4 : ℕ) : ℝ) < (d : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact ⟨hm1, by omega⟩
  · rintro ⟨hm1, hmd⟩
    have hpos : (0 : ℝ) < (m_nat : ℝ) := by exact_mod_cast (by omega : 0 < m_nat)
    have hle : ((m_nat + 5 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmd
    exact ⟨hpos, by push_cast at hle; linarith⟩

/-- Any integer degrees-of-freedom parameter `m_nat : ℕ` satisfying `1 ≤ m_nat` and
`m_nat + 5 ≤ d` forces dimension `6 ≤ d`. -/
theorem six_le_of_student_nat_dof_range {d m_nat : ℕ} (hm : 1 ≤ m_nat) (hmd : m_nat + 5 ≤ d) :
    6 ≤ d := by omega

/-- Algebraic simplification of `(2 (d - 2) - (d + m)) / (2 (d + m) - 2 (d - 2))` to
`studentRhoMax d m = (d - m - 4) / (2 (m + 2))`. -/
theorem studentRhoMax_eq_div (d : ℕ) (m : ℝ) :
    (2 * ((d : ℝ) - 2) - ((d : ℝ) + m)) / (2 * ((d : ℝ) + m) - 2 * ((d : ℝ) - 2)) =
      studentRhoMax d m := by
  rw [studentRhoMax_def]
  congr 1 <;> ring

/-- Positivity of `studentRhoMax d m` when `0 < m` and `m < d - 4`. -/
theorem studentRhoMax_pos {d : ℕ} {m : ℝ} (hm : 0 < m) (hmd : m < (d : ℝ) - 4) :
    0 < studentRhoMax d m := by
  rw [studentRhoMax_def]
  exact div_pos (by linarith) (by linarith)

/-- Strict positivity `0 < studentThreshold d m κ` in dimension `d ≥ 3` for `m > 0` and `κ > 0`. -/
theorem studentThreshold_pos {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ) :
    0 < studentThreshold d m κ :=
  varianceMixtureThreshold_pos hd (integrableOn_studentMixingDensity hm hκ)
    (fun _ hl ↦ studentMixingDensity_pos hm hκ hl)

/-- Lower bound `d - 2 ≤ studentThreshold d m κ` in dimension `d ≥ 3` for `m > 0` and `κ > 0`. -/
theorem sub_two_le_studentThreshold {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ) :
    (d : ℝ) - 2 ≤ studentThreshold d m κ :=
  sub_two_le_varianceMixtureThreshold hd (integrableOn_studentMixingDensity hm hκ)
    (fun _ hl ↦ studentMixingDensity_pos hm hκ hl)

/-- Exact attainment `r(t_{m,κ}) = d - 2` at `studentThreshold d m κ` in dimension `d ≥ 3` for
`m > 0` and `κ > 0`. -/
theorem varianceMixtureShrinkageFun_studentThreshold {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm : 0 < m) (hκ : 0 < κ) :
    varianceMixtureShrinkageFun d (studentMixingDensity m κ) (studentThreshold d m κ) =
      (d : ℝ) - 2 :=
  varianceMixtureShrinkageFun_threshold hd (integrableOn_studentMixingDensity hm hκ)
    (fun _ hl ↦ studentMixingDensity_pos hm hκ hl)

/-- **Proper Bayes and minimax multiple shrinkage under rescaled multivariate Student-$t$ priors**:
for `0 < m < d - 4`, `κ ≥ (m + 2) / m`, positive weights `w_i > 0` summing to `1`,
`0 < ρ < 1` with `ρ ≤ (d - m - 4) / (2 (m + 2))`, and
`a ≥ max 1 (D / t_{m,κ} * (1 + 1 / ρ)²)`, the finite mixture prior
`varianceMixtureMultiplePrior w θ (studentMixingDensity m κ) a` is a proper probability measure,
and its induced multiple-shrinkage estimator is simultaneously proper Bayes and minimax. -/
theorem isBayesEstimator_and_isMinimaxEstimator_studentMultiplePrior {d k : ℕ}
    {w : Fin k → ℝ} {θ : Fin k → EuclideanSpace ℝ (Fin d)} {m κ ρ a : ℝ}
    (hm : 0 < m) (hmd : m < (d : ℝ) - 4) (hκ : (m + 2) / m ≤ κ)
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hρ_pos : 0 < ρ) (hρ_lt_one : ρ < 1) (hρ_le : ρ ≤ studentRhoMax d m)
    (ha : max 1 (maxTargetDistSq θ / studentThreshold d m κ * (1 + 1 / ρ) ^ 2) ≤ a) :
    IsProbabilityMeasure
        (varianceMixtureMultiplePrior w θ (studentMixingDensity m κ) a) ∧
      IsBayesEstimator squaredErrorLoss (gaussianLocationKernel d)
        (Kernel.deterministic
          (multipleShrinkageEstimator w θ
            (rescaledVarianceMixtureProfile d (studentMixingDensity m κ) a))
          (measurable_multipleShrinkageEstimator w θ
            ((contDiff_rescaledVarianceMixtureProfile
              (integrableOn_studentMixingDensity hm ((div_pos (by linarith) hm).trans_le hκ))
              (zero_lt_one.trans_le ((le_max_left _ _).trans ha))).of_le one_le_two)))
        (varianceMixtureMultiplePrior w θ (studentMixingDensity m κ) a) ∧
      IsMinimaxEstimator
        (multipleShrinkageEstimator w θ
          (rescaledVarianceMixtureProfile d (studentMixingDensity m κ) a)) := by
  have hκ_pos : 0 < κ := (div_pos (by linarith) hm).trans_le hκ
  have hb_range := (student_upper_bound_range_iff hm).mpr hmd
  exact isBayesEstimator_and_isMinimaxEstimator_varianceMixtureMultiplePrior hw hw_sum
    (integral_studentMixingDensity_eq_one hm hκ_pos)
    (fun _ hl ↦ studentMixingDensity_pos hm hκ_pos hl)
    (fun _ _ hu huv hv ↦ absolutelyContinuousOnInterval_studentMixingDensity m κ hu huv hv)
    (exists_monotoneOn_studentMixingDensity hm hκ)
    (integrableOn_logDerivShrinkage_studentMixingDensity d hm hκ_pos)
    (tendsto_rpow_mul_studentMixingDensity_nhdsWithin_Ioi_zero d hm)
    ⟨0, tendsto_studentMixingDensity_nhdsWithin_Iio_one hm hκ_pos⟩
    (by linarith : (d : ℝ) + 2 - 2 * (1 - m / 2) ≤ (d : ℝ) + m)
    hb_range.1 hb_range.2 hρ_pos hρ_lt_one
    (by rwa [studentRhoMax_eq_div]) ha

/-- Minimaxity of Brown's Bayes estimator under the rescaled Student-$t$ finite mixture prior
`varianceMixtureMultiplePrior w θ (studentMixingDensity m κ) a`. -/
theorem isMinimaxEstimator_studentMultiplePrior {d k : ℕ}
    {w : Fin k → ℝ} {θ : Fin k → EuclideanSpace ℝ (Fin d)} {m κ ρ a : ℝ}
    (hm : 0 < m) (hmd : m < (d : ℝ) - 4) (hκ : (m + 2) / m ≤ κ)
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hρ_pos : 0 < ρ) (hρ_lt_one : ρ < 1) (hρ_le : ρ ≤ studentRhoMax d m)
    (ha : max 1 (maxTargetDistSq θ / studentThreshold d m κ * (1 + 1 / ρ) ^ 2) ≤ a) :
    IsMinimaxEstimator
      (brownEstimator
        (priorMarginalDensity
          (varianceMixtureMultiplePrior w θ (studentMixingDensity m κ) a))) := by
  have hκ_pos : 0 < κ := (div_pos (by linarith) hm).trans_le hκ
  rw [brownEstimator_varianceMixtureMultiplePrior_eq θ (fun i ↦ (hw i).le)
    (integrableOn_studentMixingDensity hm hκ_pos)
    (fun _ hl ↦ studentMixingDensity_nonneg hm hκ_pos hl) ((le_max_left _ _).trans ha)]
  exact (isBayesEstimator_and_isMinimaxEstimator_studentMultiplePrior
    hm hmd hκ hw hw_sum hρ_pos hρ_lt_one hρ_le ha).2.2

/-- **Unconditional proper Bayes minimax two-target witness in `ℝ^6`**: for dimension `d = 6`
(the minimal integer-degrees-of-freedom dimension), Cauchy degrees of freedom `m = 1`, scale
`κ = 3 = (m + 2) / m`, distinct shrinkage targets `0` and `e₀` in `ℝ^6`, equal weights `1 / 2`,
`ρ = 1 / 6 = studentRhoMax 6 1`, and explicit scale `a = 13`, the rescaled Student-$t$ mixture
prior is a probability measure and its multiple-shrinkage estimator is both proper Bayes and
minimax. -/
theorem isBayesEstimator_and_isMinimaxEstimator_student_six_example :
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let θ : Fin 2 → EuclideanSpace ℝ (Fin 6) := ![0, EuclideanSpace.single (0 : Fin 6) 1]
    IsProbabilityMeasure
        (varianceMixtureMultiplePrior w θ (studentMixingDensity 1 3) 13) ∧
      IsBayesEstimator squaredErrorLoss (gaussianLocationKernel 6)
        (Kernel.deterministic
          (multipleShrinkageEstimator w θ
            (rescaledVarianceMixtureProfile 6 (studentMixingDensity 1 3) 13))
          (measurable_multipleShrinkageEstimator w θ
            ((contDiff_rescaledVarianceMixtureProfile
              (integrableOn_studentMixingDensity zero_lt_one (by norm_num))
              (by norm_num : (0 : ℝ) < 13)).of_le one_le_two)))
        (varianceMixtureMultiplePrior w θ (studentMixingDensity 1 3) 13) ∧
      IsMinimaxEstimator
        (multipleShrinkageEstimator w θ
          (rescaledVarianceMixtureProfile 6 (studentMixingDensity 1 3) 13)) := by
  intro w θ
  have hw : ∀ i : Fin 2, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hw_sum : ∑ i : Fin 2, w i = 1 := by rw [Fin.sum_univ_two]; norm_num [w]
  obtain ⟨i, j, hij, hD_eq⟩ := exists_ne_eq_maxTargetDistSq θ le_rfl
  have hD_val : maxTargetDistSq θ = 1 := by
    rw [← hD_eq]; fin_cases i <;> fin_cases j <;> simp [θ] at hij ⊢
  have ht_ge : (4 : ℝ) ≤ studentThreshold 6 1 3 := by
    have h := sub_two_le_studentThreshold (d := 6) (m := 1) (κ := 3)
      (by decide) zero_lt_one (by norm_num)
    norm_num at h
    exact h
  have ha : max 1
      (maxTargetDistSq θ / studentThreshold 6 1 3 * (1 + 1 / (1 / 6 : ℝ)) ^ 2) ≤ 13 := by
    refine max_le (by norm_num) ?_
    rw [hD_val]
    have hdiv : 1 / studentThreshold 6 1 3 ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) ht_ge
    calc 1 / studentThreshold 6 1 3 * (1 + 1 / (1 / 6 : ℝ)) ^ 2
        ≤ (1 / 4) * (1 + 1 / (1 / 6 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
      _ = 49 / 4 := by norm_num
      _ ≤ 13 := by norm_num
  exact isBayesEstimator_and_isMinimaxEstimator_studentMultiplePrior
    (m := 1) (κ := 3) (ρ := 1 / 6) (a := 13)
    zero_lt_one (by norm_num) (by norm_num) hw hw_sum
    (by norm_num) (by norm_num) (by simp [studentRhoMax]; norm_num) ha

end Papers.arxiv_2607_23717
