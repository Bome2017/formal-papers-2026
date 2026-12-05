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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Analysis.Convolution.Density
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Normal Variance Mixture Marginals and Shrinkage Regularity

This module formalizes the hierarchical normal variance mixture priors, rescaled radial marginal
profiles, exact Gaussian marginalization identity, monotonicity and boundedness properties of the
associated shrinkage function via integration by parts and monotone likelihood ratio, and the
existence and characterization of the minimaxity threshold for Section 5 of Bhagwat, Strawderman,
and George (`arXiv:2607.23717`).

All proofs are carried out under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_23717.mixingMeasure`: Lebesgue measure on `(0, 1)` weighted by `h`.
* `Papers.arxiv_2607_23717.varianceMixturePrior`: hierarchical normal variance mixture prior
  `θ | λ ~ N_d(θ₀, ((a / λ) - 1) I_d)` with `λ ~ mixingMeasure h`.
* `Papers.arxiv_2607_23717.varianceMixtureMultiplePrior`: finite mixture of translated normal
  variance mixture priors `∑ i, w_i π_a(· - θ_i)`.
* `Papers.arxiv_2607_23717.varianceMixtureProfile`,
  `Papers.arxiv_2607_23717.rescaledVarianceMixtureProfile`: radial marginal density profiles
  `f_h(t)` and `f_{h,a}(t)`.
* `Papers.arxiv_2607_23717.integral_multivariateGaussianPDFReal_varianceMixturePrior`: exact
  Gaussian marginalization identity evaluating the marginal observation density under `π_a`.
* `Papers.arxiv_2607_23717.contDiff_varianceMixtureProfile`,
  `Papers.arxiv_2607_23717.deriv_varianceMixtureProfile`,
  `Papers.arxiv_2607_23717.varianceMixtureProfile_pos`: smoothness, derivative formula, and
  strict positivity of `f_h`.
* `Papers.arxiv_2607_23717.varianceMixtureShrinkageFun`: the Baranchik shrinkage function
  `r(t) = -2 f_h'(t) t / f_h(t)` induced by a normal variance mixture prior.
* `Papers.arxiv_2607_23717.logDerivShrinkage`: logarithmic derivative `-λ h'(λ) / h(λ)` of the
  mixing density.
* `Papers.arxiv_2607_23717.varianceMixtureShrinkageFun_eq_sub_expectation`,
  `Papers.arxiv_2607_23717.monotoneOn_varianceMixtureShrinkageFun`,
  `Papers.arxiv_2607_23717.antitoneOn_varianceMixtureShrinkageFun_div`,
  `Papers.arxiv_2607_23717.varianceMixtureShrinkageFun_bounds`: integration-by-parts identity,
  monotonicity of `r`, antitonicity of `r(t) / t`, and sharp upper bound `d + 2 - 2 A`.
* `Papers.arxiv_2607_23717.varianceMixtureThreshold`,
  `Papers.arxiv_2607_23717.exists_pos_le_varianceMixtureShrinkageFun`,
  `Papers.arxiv_2607_23717.varianceMixtureShrinkageFun_threshold`: threshold
  `t_⋆ = inf {t > 0 : r(t) ≥ d - 2}`, nonemptiness of the superlevel set in dimension `d ≥ 3`,
  positivity, and exact attainment `r(t_⋆) = d - 2`.

## Source correspondence

* Hierarchical normal variance mixture prior (, Section 5):
  `mixingMeasure`, `varianceMixturePrior`, `varianceMixtureMultiplePrior`,
  `isProbabilityMeasure_mixingMeasure`, `isProbabilityMeasure_varianceMixturePrior`,
  `isProbabilityMeasure_varianceMixtureMultiplePrior`, `posDef_varianceMixturePriorCov`.
* Marginal density and rescaling formulas (Section 5, lines 438–444 and 508–514):
  `varianceMixtureProfile`, `rescaledVarianceMixtureProfile`,
  `rescaledVarianceMixtureProfile_eq_div_rpow`,
  `integral_multivariateGaussianPDFReal_varianceMixturePrior`,
  `deriv_varianceMixtureProfile`, `deriv_rescaledVarianceMixtureProfile`,
  `rescaledVarianceMixtureShrinkageFun_eq`.
* Shrinkage regularity under normal variance mixtures (, Section 5):
  `logDerivShrinkage`, `varianceMixtureShrinkageFun_eq_div_integral`,
  `varianceMixtureShrinkageFun_eq_sub_expectation`,
  `monotoneOn_varianceMixtureShrinkageFun`, `deriv_varianceMixtureShrinkageFun_nonneg`,
  `antitoneOn_varianceMixtureShrinkageFun_div`, `varianceMixtureShrinkageFun_bounds`,
  `varianceMixtureShrinkageFun_le_of_le`.
* Threshold existence and characterization ( setup,
  Section 5): `varianceMixtureThreshold`, `exists_pos_le_varianceMixtureShrinkageFun`,
  `sub_two_le_varianceMixtureThreshold`, `varianceMixtureThreshold_pos`,
  `varianceMixtureShrinkageFun_threshold`, `varianceMixtureShrinkageFun_le_sub_two_of_le_threshold`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace Convolution

namespace Papers.arxiv_2607_23717

/-! ### Mixing Measure and Hierarchical Normal Variance Mixture Priors -/

/-- The mixing measure on `(0, 1)` with density `h : ℝ → ℝ` with respect to Lebesgue measure. -/
def mixingMeasure (h : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun l ↦ ENNReal.ofReal (h l))

/-- Unfolding lemma for `mixingMeasure`. -/
theorem mixingMeasure_def (h : ℝ → ℝ) :
    mixingMeasure h =
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun l ↦ ENNReal.ofReal (h l)) := rfl

/-- If `h` is nonnegative on `(0, 1)` and integrates to `1` over `(0, 1)`, then `h` is integrable
on `(0, 1)` and `mixingMeasure h` is a probability measure. -/
theorem isProbabilityMeasure_mixingMeasure {h : ℝ → ℝ}
    (hnonneg : ∀ l ∈ Ioo (0 : ℝ) 1, 0 ≤ h l) (hint1 : ∫ l in Ioo (0 : ℝ) 1, h l = 1) :
    IsProbabilityMeasure (mixingMeasure h) := by
  have hint := Integrable.of_integral_ne_zero (by rw [hint1]; exact one_ne_zero)
  have hae : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl using hnonneg l hl
  refine ⟨?_⟩
  rw [mixingMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hae, hint1, ENNReal.ofReal_one]

/-- Rescaled hierarchical normal variance mixture prior `π_a` centered at `θ₀ ∈ ℝ^d`, defined by
`θ | λ ~ N_d(θ₀, ((a / λ) - 1) I_d)` with `λ ~ mixingMeasure h` on `(0, 1)`. -/
def varianceMixturePrior {d : ℕ} (h : ℝ → ℝ) (a : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (mixingMeasure h).bind fun l ↦
    multivariateGaussian θ₀ (((a / l) - 1) • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Unfolding lemma for `varianceMixturePrior`. -/
theorem varianceMixturePrior_def {d : ℕ} (h : ℝ → ℝ) (a : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    varianceMixturePrior h a θ₀ = (mixingMeasure h).bind fun l ↦
      multivariateGaussian θ₀ (((a / l) - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

private lemma measurable_varianceMixtureKernel {d : ℕ} (a : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    Measurable fun l : ℝ ↦
      multivariateGaussian θ₀ (((a / l) - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  measurable_multivariateGaussian.comp (measurable_const.prodMk (by fun_prop))

/-- For `a ≥ 1` and `λ ∈ (0, 1)`, the conditional covariance matrix `((a / λ) - 1) I_d` of the
rescaled normal variance mixture prior is positive definite. -/
theorem posDef_varianceMixturePriorCov {d : ℕ} {a l : ℝ} (ha : 1 ≤ a) (hl : l ∈ Ioo (0 : ℝ) 1) :
    (((a / l) - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (sub_pos.mpr ((one_lt_div hl.1).mpr (hl.2.trans_le ha)))

/-- Whenever `mixingMeasure h` is a probability measure, `varianceMixturePrior h a θ₀` is a
probability measure for every scale `a` and center `θ₀`. -/
theorem isProbabilityMeasure_varianceMixturePrior {d : ℕ} {h : ℝ → ℝ}
    [IsProbabilityMeasure (mixingMeasure h)] (a : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (varianceMixturePrior h a θ₀) :=
  isProbabilityMeasure_bind (measurable_varianceMixtureKernel a θ₀).aemeasurable
    (Eventually.of_forall fun _ ↦ inferInstance)

/-- Finite mixture prior `π_{*a} = ∑ i, w_i π_a(· - θ_i)` combining rescaled normal variance
mixture priors centered at candidate targets `θ_1, ..., θ_k`. -/
def varianceMixtureMultiplePrior {d k : ℕ} (w : Fin k → ℝ)
    (θ : Fin k → EuclideanSpace ℝ (Fin d)) (h : ℝ → ℝ) (a : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ i : Fin k, ENNReal.ofReal (w i) • varianceMixturePrior h a (θ i)

/-- Unfolding lemma for `varianceMixtureMultiplePrior`. -/
theorem varianceMixtureMultiplePrior_def {d k : ℕ} (w : Fin k → ℝ)
    (θ : Fin k → EuclideanSpace ℝ (Fin d)) (h : ℝ → ℝ) (a : ℝ) :
    varianceMixtureMultiplePrior w θ h a =
      ∑ i : Fin k, ENNReal.ofReal (w i) • varianceMixturePrior h a (θ i) := rfl

/-- If `w` is a nonnegative weight vector summing to `1` and `mixingMeasure h` is a probability
measure, then `varianceMixtureMultiplePrior w θ h a` is a probability measure. -/
theorem isProbabilityMeasure_varianceMixtureMultiplePrior {d k : ℕ} {w : Fin k → ℝ}
    (θ : Fin k → EuclideanSpace ℝ (Fin d)) {h : ℝ → ℝ} (a : ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    [IsProbabilityMeasure (mixingMeasure h)] :
    IsProbabilityMeasure (varianceMixtureMultiplePrior w θ h a) := by
  have hprob : ∀ i, IsProbabilityMeasure (varianceMixturePrior h a (θ i)) :=
    fun i ↦ isProbabilityMeasure_varianceMixturePrior a (θ i)
  refine ⟨?_⟩; rw [varianceMixtureMultiplePrior_def]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  have h1 : ∀ i : Fin k, varianceMixturePrior h a (θ i) univ = 1 :=
    fun i ↦ (hprob i).measure_univ
  simp_rw [h1, mul_one, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw_nonneg i, hw_sum,
    ENNReal.ofReal_one]

/-! ### Radial Marginal Profiles and Exact Gaussian Marginalization -/

/-- Radial marginal density profile `f_h(t) = (2π)^(-d/2) ∫_{(0,1)} λ^(d/2) h(λ) exp(-λ t / 2) dλ`
associated with a normal variance mixture prior in dimension `d`. -/
def varianceMixtureProfile (d : ℕ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) *
    ∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2)

/-- Unfolding lemma for `varianceMixtureProfile`. -/
theorem varianceMixtureProfile_def (d : ℕ) (h : ℝ → ℝ) (t : ℝ) :
    varianceMixtureProfile d h t =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2) := rfl

/-- Rescaled radial marginal density profile
`f_{h,a}(t) = (2π a)^(-d/2) ∫_{(0,1)} λ^(d/2) h(λ) exp(-λ t / (2a)) dλ`. -/
def rescaledVarianceMixtureProfile (d : ℕ) (h : ℝ → ℝ) (a t : ℝ) : ℝ :=
  (2 * Real.pi * a) ^ (-(d : ℝ) / 2) *
    ∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / (2 * a))

/-- Unfolding lemma for `rescaledVarianceMixtureProfile`. -/
theorem rescaledVarianceMixtureProfile_def (d : ℕ) (h : ℝ → ℝ) (a t : ℝ) :
    rescaledVarianceMixtureProfile d h a t =
      (2 * Real.pi * a) ^ (-(d : ℝ) / 2) *
        ∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / (2 * a)) := rfl

/-- At unit scale `a = 1`, the rescaled profile coincides with `varianceMixtureProfile`. -/
@[simp, grind =]
theorem rescaledVarianceMixtureProfile_one (d : ℕ) (h : ℝ → ℝ) (t : ℝ) :
    rescaledVarianceMixtureProfile d h 1 t = varianceMixtureProfile d h t := by
  simp [rescaledVarianceMixtureProfile_def, varianceMixtureProfile_def]

/-- For `0 < a`, the rescaled profile satisfies `f_{h,a}(t) = f_h(t / a) / a^(d/2)`. -/
theorem rescaledVarianceMixtureProfile_eq_div_rpow (d : ℕ) (h : ℝ → ℝ) {a : ℝ} (ha : 0 < a)
    (t : ℝ) :
    rescaledVarianceMixtureProfile d h a t =
      varianceMixtureProfile d h (t / a) / a ^ ((d : ℝ) / 2) := by
  rw [rescaledVarianceMixtureProfile_def, varianceMixtureProfile_def]
  have hpow : (2 * Real.pi * a) ^ (-(d : ℝ) / 2) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) / a ^ ((d : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) ha.le, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
      Real.rpow_neg ha.le, ← div_eq_mul_inv]
  simp_rw [show ∀ l : ℝ, -(l * (t / a)) / 2 = -(l * t) / (2 * a) from fun l ↦ by ring]
  rw [hpow]; ring

private lemma integrableOn_rpow_mul_exp_Ioo {h : ℝ → ℝ} (hh : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    {p : ℝ} (hp : 0 ≤ p) (c : ℝ) :
    IntegrableOn (fun l ↦ l ^ p * h l * Real.exp (c * l)) (Ioo (0 : ℝ) 1) volume := by
  have hmeas : AEStronglyMeasurable (fun l : ℝ ↦ l ^ p * Real.exp (c * l))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp).mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn).aestronglyMeasurable measurableSet_Ioo
  have hbdd : ∀ᵐ l ∂volume.restrict (Ioo (0 : ℝ) 1),
      ‖l ^ p * Real.exp (c * l)‖ ≤ Real.exp |c| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    have hexp : Real.exp (c * l) ≤ Real.exp |c| := Real.exp_le_exp.mpr <| by
      calc c * l ≤ |c * l| := le_abs_self _
        _ = |c| * l := by rw [abs_mul, abs_of_nonneg hl.1.le]
        _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left hl.2.le (abs_nonneg c)
        _ = |c| := mul_one _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hl.1.le p) (Real.exp_pos _).le)]
    exact (mul_le_mul (Real.rpow_le_one hl.1.le hl.2.le hp) hexp (Real.exp_pos _).le
      zero_le_one).trans_eq (one_mul _)
  simpa only [IntegrableOn, mul_right_comm _ _ (h _), mul_comm (h _)] using
    hh.bdd_mul hmeas hbdd

private lemma multivariateGaussianPDFReal_smul_one {d : ℕ} (θ₀ x : EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : 0 < c) :
    multivariateGaussianPDFReal θ₀ (c • (1 : Matrix (Fin d) (Fin d) ℝ)) x =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * c ^ (-(d : ℝ) / 2) *
        Real.exp (-‖x - θ₀‖ ^ 2 / (2 * c)) := by
  rw [multivariateGaussianPDFReal_def]; dsimp only
  have hdet_rpow : (c ^ d) ^ (-(1 : ℝ) / 2) = c ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_natCast c d, ← Real.rpow_mul hc.le]; congr 1; ring
  have hinv : (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    let _ : Invertible c := invertibleOfNonzero hc.ne'
    rw [Matrix.inv_smul (1 : Matrix (Fin d) (Fin d) ℝ) c (by simp), invOf_eq_inv]; simp
  have hlin : (c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (x - θ₀) =
      c⁻¹ • (x - θ₀) := by ext j; simp
  rw [Fintype.card_fin, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
    mul_one, hdet_rpow, hinv, hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]
  congr 2; ring

private lemma multivariateGaussianPDFReal_one {d : ℕ} (θ₀ x : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal θ₀ (1 : Matrix (Fin d) (Fin d) ℝ) x =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - θ₀‖ ^ 2 / 2) := by
  simpa using multivariateGaussianPDFReal_smul_one θ₀ x zero_lt_one

private lemma continuous_multivariateGaussianPDFReal {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : Continuous (multivariateGaussianPDFReal m S) := by
  rw [multivariateGaussianPDFReal_def]
  have hlin : Continuous
      (S⁻¹.toEuclideanLin : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    (S⁻¹.toEuclideanLin).continuous_of_finiteDimensional
  fun_prop

private lemma norm_multivariateGaussianPDFReal_one_le {d : ℕ} (m x : EuclideanSpace ℝ (Fin d)) :
    ‖multivariateGaussianPDFReal m (1 : Matrix (Fin d) (Fin d) ℝ) x‖ ≤
      (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
  rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg m 1 x),
    multivariateGaussianPDFReal_one]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
    (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖x - m‖]))

private lemma integral_multivariateGaussianPDFReal_one_eq {d : ℕ}
    (θ₀ x : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 ≤ s) :
    ∫ θ, multivariateGaussianPDFReal θ (1 : Matrix (Fin d) (Fin d) ℝ) x
        ∂multivariateGaussian θ₀ (s • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      multivariateGaussianPDFReal θ₀ ((s + 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) x := by
  have hsymm : ∀ θ, multivariateGaussianPDFReal θ (1 : Matrix (Fin d) (Fin d) ℝ) x =
      multivariateGaussianPDFReal 0 (1 : Matrix (Fin d) (Fin d) ℝ) (x - θ) := fun θ ↦ by
    rw [multivariateGaussianPDFReal_one θ x, multivariateGaussianPDFReal_one 0 (x - θ), sub_zero]
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp only [zero_smul, zero_add, multivariateGaussian_zero_right]
    rw [integral_dirac, multivariateGaussianPDFReal_one θ₀ x, one_smul,
      multivariateGaussianPDFReal_one θ₀ x]
  · set S₁ : Matrix (Fin d) (Fin d) ℝ := s • 1; set S₂ : Matrix (Fin d) (Fin d) ℝ := 1
    have hS₁ : S₁.PosDef := Matrix.PosDef.one.smul hs_pos
    have hS₂ : S₂.PosDef := Matrix.PosDef.one
    set f := multivariateGaussianPDFReal θ₀ S₁; set g := multivariateGaussianPDFReal 0 S₂
    have hf_int : Integrable f volume := by
      have hprob : IsProbabilityMeasure (multivariateGaussian θ₀ S₁) := inferInstance
      rw [multivariateGaussian_eq_withDensity hS₁ θ₀] at hprob
      have h1 : Integrable (fun _ ↦ (1 : ℝ))
          (volume.withDensity (multivariateGaussianPDF θ₀ S₁)) := integrable_const 1
      rw [integrable_withDensity_iff_integrable_smul' (measurable_multivariateGaussianPDF θ₀ S₁)
        (ae_of_all _ (multivariateGaussianPDF_lt_top θ₀ S₁))] at h1
      simpa only [toReal_multivariateGaussianPDF, smul_eq_mul, mul_one] using h1
    have hg_cont := continuous_multivariateGaussianPDFReal 0 S₂
    have hg_bdd : ∀ y, ‖g y‖ ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) :=
      norm_multivariateGaussianPDFReal_one_le 0
    have hconv_ex := convolutionExists_of_integrable_of_ae_norm_le
      (ContinuousLinearMap.mul ℝ ℝ) hf_int hg_cont.aestronglyMeasurable (.of_forall hg_bdd)
    have hconv_cont := BddAbove.continuous_convolution_right_of_integrable
      (ContinuousLinearMap.mul ℝ ℝ)
      ⟨(2 * Real.pi) ^ (-(d : ℝ) / 2), forall_mem_range.2 hg_bdd⟩ hf_int hg_cont
    have hf0 := multivariateGaussianPDFReal_nonneg θ₀ S₁
    have hg0 := multivariateGaussianPDFReal_nonneg 0 S₂
    have hmeas_eq :
        volume.withDensity (fun y ↦ ENNReal.ofReal
            ((f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) y)) =
          volume.withDensity (fun y ↦ ENNReal.ofReal
            (multivariateGaussianPDFReal θ₀ (S₁ + S₂) y)) := by
      rw [← conv_withDensity_ofReal_eq_withDensity_convolution
        (measurable_multivariateGaussianPDFReal θ₀ S₁)
        (measurable_multivariateGaussianPDFReal 0 S₂) hf0 hg0 (.of_forall hconv_ex)]
      simp only [← multivariateGaussianPDF_def]
      rw [← multivariateGaussian_eq_withDensity hS₁ θ₀,
        ← multivariateGaussian_eq_withDensity hS₂ 0,
        multivariateGaussian_conv_multivariateGaussian θ₀ 0 hS₁.posSemidef hS₂.posSemidef,
        add_zero, multivariateGaussian_eq_withDensity (hS₁.add hS₂) θ₀]
    have hpt := congrFun (continuous_eq_of_withDensity_ofReal_eq hconv_cont
      (continuous_multivariateGaussianPDFReal θ₀ (S₁ + S₂))
      (fun y ↦ integral_nonneg fun z ↦ mul_nonneg (hf0 z) (hg0 (y - z)))
      (multivariateGaussianPDFReal_nonneg θ₀ (S₁ + S₂)) hmeas_eq) x
    rw [← show S₁ + S₂ = (s + 1) • (1 : Matrix (Fin d) (Fin d) ℝ) by simp [S₁, S₂, add_smul],
      ← hpt, convolution_def, multivariateGaussian_eq_withDensity hS₁ θ₀,
      integral_withDensity_eq_integral_toReal_smul (measurable_multivariateGaussianPDF θ₀ S₁)
        (ae_of_all _ (multivariateGaussianPDF_lt_top θ₀ S₁))]
    refine integral_congr_ae (.of_forall fun θ ↦ ?_)
    simp only [toReal_multivariateGaussianPDF, smul_eq_mul, ContinuousLinearMap.mul_apply',
      hsymm θ, f, g, S₂]

/-- **Exact Gaussian marginalization identity**: for `a ≥ 1` and a nonnegative integrable mixing
density `h` on `(0, 1)`, integrating the unit-covariance observation density
`N_d(θ, I_d)` against `varianceMixturePrior h a θ₀` yields
`rescaledVarianceMixtureProfile d h a (‖x - θ₀‖ ^ 2)`. -/
theorem integral_multivariateGaussianPDFReal_varianceMixturePrior {d : ℕ} {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hh_nonneg : ∀ l ∈ Ioo (0 : ℝ) 1, 0 ≤ h l) {a : ℝ} (ha : 1 ≤ a)
    (θ₀ x : EuclideanSpace ℝ (Fin d)) :
    ∫ θ, multivariateGaussianPDFReal θ (1 : Matrix (Fin d) (Fin d) ℝ) x
        ∂varianceMixturePrior h a θ₀ =
      rescaledVarianceMixtureProfile d h a (‖x - θ₀‖ ^ 2) := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  set K : ℝ → Measure (EuclideanSpace ℝ (Fin d)) := fun l ↦
    multivariateGaussian θ₀ (((a / l) - 1) • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hK : Measurable K := measurable_varianceMixtureKernel a θ₀
  set φ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun θ ↦ multivariateGaussianPDFReal θ (1 : Matrix (Fin d) (Fin d) ℝ) x
  have hφ_symm : ∀ θ, φ θ = multivariateGaussianPDFReal x (1 : Matrix (Fin d) (Fin d) ℝ) θ :=
    fun θ ↦ by simp only [φ, multivariateGaussianPDFReal_one, norm_sub_rev]
  have hφ_cont : Continuous φ := by
    rw [funext hφ_symm]; exact continuous_multivariateGaussianPDFReal x 1
  have hφ_bdd : ∀ θ, ‖φ θ‖ ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) := fun θ ↦ by
    rw [hφ_symm θ]; exact norm_multivariateGaussianPDFReal_one_le x θ
  have hmix_fin : IsFiniteMeasure (mixingMeasure h) := ⟨by
    rw [mixingMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hae : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] h := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl using hh_nonneg l hl
    rw [← ofReal_integral_eq_lintegral_ofReal hh_int hae]; exact ENNReal.ofReal_lt_top⟩
  have hbind_fin : IsFiniteMeasure (varianceMixturePrior h a θ₀) := ⟨by
    rw [varianceMixturePrior_def, Measure.bind_apply MeasurableSet.univ hK.aemeasurable]
    simp_rw [show ∀ l, K l univ = 1 from fun l ↦ measure_univ, lintegral_const, one_mul]
    exact measure_lt_top _ _⟩
  have hφ_int : Integrable φ (varianceMixturePrior h a θ₀) :=
    (integrable_const ((2 * Real.pi) ^ (-(d : ℝ) / 2))).mono' hφ_cont.aestronglyMeasurable
      (.of_forall hφ_bdd)
  rw [varianceMixturePrior_def, Measure.integral_bind hK.aemeasurable hφ_int, mixingMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀
      hh_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    rescaledVarianceMixtureProfile_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun l hl ↦ ?_
  have hs_pos : 0 ≤ a / l - 1 := by rw [sub_nonneg, one_le_div hl.1]; exact hl.2.le.trans ha
  have hK_int : ∫ θ, φ θ ∂K l =
      multivariateGaussianPDFReal θ₀ ((a / l) • (1 : Matrix (Fin d) (Fin d) ℝ)) x := by
    simpa only [K, φ, sub_add_cancel] using integral_multivariateGaussianPDFReal_one_eq θ₀ x hs_pos
  rw [ENNReal.toReal_ofReal (hh_nonneg l hl), smul_eq_mul, hK_int,
    multivariateGaussianPDFReal_smul_one θ₀ x (div_pos ha_pos hl.1)]
  have hpow : (a / l) ^ (-(d : ℝ) / 2) = a ^ (-(d : ℝ) / 2) * l ^ ((d : ℝ) / 2) := by
    rw [Real.div_rpow ha_pos.le hl.1.le,
      show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hl.1.le, div_inv_eq_mul]
  have h2pi : (2 * Real.pi * a) ^ (-(d : ℝ) / 2) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * a ^ (-(d : ℝ) / 2) :=
    Real.mul_rpow (by positivity) ha_pos.le
  have hexp : -‖x - θ₀‖ ^ 2 / (2 * (a / l)) = -(l * ‖x - θ₀‖ ^ 2) / (2 * a) := by
    field_simp [hl.1.ne', ha_pos.ne']
  rw [hpow, h2pi, hexp]; ring

/-! ### Smoothness, Derivatives, and Shrinkage Function of Radial Profiles -/

private lemma hasDerivAt_integral_rpow_mul_exp {h : ℝ → ℝ}
    (hh : IntegrableOn h (Ioo (0 : ℝ) 1) volume) {p : ℝ} (hp : 0 ≤ p) (t₀ : ℝ) :
    HasDerivAt
      (fun t ↦ ∫ l in Ioo (0 : ℝ) 1, l ^ p * h l * Real.exp (-(l * t) / 2))
      (∫ l in Ioo (0 : ℝ) 1, -(1 / 2) * (l ^ (p + 1) * h l * Real.exp (-(l * t₀) / 2))) t₀ := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun t l ↦ l ^ p * h l * Real.exp (-(l * t) / 2)
  let F' : ℝ → ℝ → ℝ := fun t l ↦ -(1 / 2) * (l ^ (p + 1) * h l * Real.exp (-(l * t) / 2))
  let bound : ℝ → ℝ := fun l ↦ (1 / 2) * (|h l| * Real.exp ((|t₀| + 1) / 2))
  have hF_int : ∀ t, Integrable (F t) μ := fun t ↦ by
    simpa only [IntegrableOn, F, show ∀ l, -(l * t) / 2 = (-t / 2) * l from fun l ↦ by ring] using
      integrableOn_rpow_mul_exp_Ioo hh hp (-t / 2)
  have hF'_int : Integrable (F' t₀) μ := by
    have := integrableOn_rpow_mul_exp_Ioo hh (by linarith : 0 ≤ p + 1) (-t₀ / 2)
    simpa only [IntegrableOn, F',
      show ∀ l, -(l * t₀) / 2 = (-t₀ / 2) * l from fun l ↦ by ring] using this.const_mul (-(1 / 2))
  have h_bound : ∀ᵐ l ∂μ, ∀ t ∈ Metric.ball t₀ 1, ‖F' t l‖ ≤ bound l := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl t ht
    have ht_abs : |t| ≤ |t₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht; linarith [abs_sub_abs_le_abs_sub t t₀]
    have hexp : Real.exp (-(l * t) / 2) ≤ Real.exp ((|t₀| + 1) / 2) :=
      Real.exp_le_exp.mpr <| by
        have hlt : -(l * t) ≤ |t| := calc -(l * t) ≤ |l * t| := neg_le_abs _
          _ = l * |t| := by rw [abs_mul, abs_of_nonneg hl.1.le]
          _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right hl.2.le (abs_nonneg t)
          _ = |t| := one_mul _
        linarith
    simp only [F', bound, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (Real.rpow_nonneg hl.1.le _),
      abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc l ^ (p + 1) * |h l| * Real.exp (-(l * t) / 2)
        ≤ (1 * |h l|) * Real.exp ((|t₀| + 1) / 2) := mul_le_mul (mul_le_mul_of_nonneg_right
          (Real.rpow_le_one hl.1.le hl.2.le (by linarith)) (abs_nonneg _)) hexp
          (Real.exp_pos _).le (mul_nonneg zero_le_one (abs_nonneg _))
      _ = |h l| * Real.exp ((|t₀| + 1) / 2) := by ring
  have h_diff : ∀ᵐ l ∂μ, ∀ t ∈ Metric.ball t₀ 1, HasDerivAt (F · l) (F' t l) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl t _
    have h1 : HasDerivAt (fun s : ℝ ↦ (-l / 2) * s) (-l / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (-l / 2)
    have h1' : HasDerivAt (fun s : ℝ ↦ -(l * s) / 2) (-l / 2) t :=
      h1.congr_of_eventuallyEq (.of_forall fun s ↦ by dsimp only; ring)
    convert (h1'.exp.const_mul (l ^ p * h l)) using 1
    simp only [F']; rw [Real.rpow_add hl.1, Real.rpow_one]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ zero_lt_one)
    (.of_forall fun t ↦ (hF_int t).aestronglyMeasurable) (hF_int t₀)
    hF'_int.aestronglyMeasurable h_bound
    ((hh.norm.mul_const (Real.exp ((|t₀| + 1) / 2))).const_mul (1 / 2)) h_diff).2

/-- Differentiability and exact derivative formula for `varianceMixtureProfile` at every `t ∈ ℝ`. -/
theorem hasDerivAt_varianceMixtureProfile (d : ℕ) {h : ℝ → ℝ}
    (hh : IntegrableOn h (Ioo (0 : ℝ) 1) volume) (t : ℝ) :
    HasDerivAt (varianceMixtureProfile d h)
      (-(1 / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2 + 1) * h l * Real.exp (-(l * t) / 2)) t := by
  have hd := (hasDerivAt_integral_rpow_mul_exp hh (by positivity : 0 ≤ (d : ℝ) / 2) t).const_mul
    ((2 * Real.pi) ^ (-(d : ℝ) / 2))
  refine hd.congr_deriv ?_; rw [integral_const_mul]; ring

/-- Derivative of the radial marginal profile `f_h(t)`:
`f_h'(t) = -(1 / 2) (2π)^(-d/2) ∫_{(0,1)} λ^(d/2 + 1) h(λ) exp(-λ t / 2) dλ`. -/
theorem deriv_varianceMixtureProfile (d : ℕ) {h : ℝ → ℝ}
    (hh : IntegrableOn h (Ioo (0 : ℝ) 1) volume) (t : ℝ) :
    deriv (varianceMixtureProfile d h) t =
      -(1 / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2 + 1) * h l * Real.exp (-(l * t) / 2) :=
  (hasDerivAt_varianceMixtureProfile d hh t).deriv

/-- Because the mixing parameter `λ ∈ (0, 1)` is bounded, `varianceMixtureProfile d h` is `C^2`
on all of `ℝ` whenever `h` is integrable on `(0, 1)`. -/
theorem contDiff_varianceMixtureProfile (d : ℕ) {h : ℝ → ℝ}
    (hh : IntegrableOn h (Ioo (0 : ℝ) 1) volume) :
    ContDiff ℝ 2 (varianceMixtureProfile d h) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_varianceMixtureProfile d hh t).differentiableAt, by simp, ?_⟩
  have hderiv_eq : deriv (varianceMixtureProfile d h) = fun t ↦
      (-(1 / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
        ∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2 + 1) * h l * Real.exp (-(l * t) / 2) :=
    funext (deriv_varianceMixtureProfile d hh)
  rw [hderiv_eq, show ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  have hd2 : ∀ t, HasDerivAt
      (fun s ↦ (-(1 / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
        ∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2 + 1) * h l * Real.exp (-(l * s) / 2))
      ((-(1 / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
        ∫ l in Ioo (0 : ℝ) 1,
          -(1 / 2) * (l ^ ((d : ℝ) / 2 + 2) * h l * Real.exp (-(l * t) / 2))) t := fun t ↦
    ((hasDerivAt_integral_rpow_mul_exp hh (by positivity : 0 ≤ (d : ℝ) / 2 + 1) t).const_mul
      (-(1 / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2))).congr_deriv (by congr 2; ext l; ring_nf)
  refine ⟨fun t ↦ (hd2 t).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun s ↦ (-(1 / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
      ∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2 + 1) * h l * Real.exp (-(l * s) / 2)) =
      fun t ↦ (-(1 / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
        ∫ l in Ioo (0 : ℝ) 1,
          -(1 / 2) * (l ^ ((d : ℝ) / 2 + 2) * h l * Real.exp (-(l * t) / 2)) from
    funext fun t ↦ (hd2 t).deriv, show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
  refine Continuous.const_mul (continuous_iff_continuousAt.mpr fun t ↦ ?_) _
  rw [show (fun s ↦ ∫ l in Ioo (0 : ℝ) 1,
      -(1 / 2) * (l ^ ((d : ℝ) / 2 + 2) * h l * Real.exp (-(l * s) / 2))) =
      fun s ↦ -(1 / 2) * ∫ l in Ioo (0 : ℝ) 1,
        l ^ ((d : ℝ) / 2 + 2) * h l * Real.exp (-(l * s) / 2) from
    funext fun s ↦ integral_const_mul _ _]
  exact ((hasDerivAt_integral_rpow_mul_exp hh
    (by positivity : 0 ≤ (d : ℝ) / 2 + 2) t).const_mul (-(1 / 2))).differentiableAt.continuousAt

private lemma integral_rpow_mul_exp_pos {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hh_pos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < h l) {p : ℝ} (hp : 0 ≤ p) (t : ℝ) :
    0 < ∫ l in Ioo (0 : ℝ) 1, l ^ p * h l * Real.exp (-(l * t) / 2) := by
  have hint : IntegrableOn (fun l ↦ l ^ p * h l * Real.exp (-(l * t) / 2))
      (Ioo (0 : ℝ) 1) volume := by
    simpa only [show ∀ l, -(l * t) / 2 = (-t / 2) * l from fun l ↦ by ring] using
      integrableOn_rpow_mul_exp_Ioo hh_int hp (-t / 2)
  have hae : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun l ↦ l ^ p * h l * Real.exp (-(l * t) / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hl.1.le p) (hh_pos l hl).le)
      (Real.exp_pos _).le
  rw [integral_pos_iff_support_of_nonneg_ae hae hint]
  have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support
      (fun l ↦ l ^ p * h l * Real.exp (-(l * t) / 2)) := fun l hl ↦
    (mul_pos (mul_pos (Real.rpow_pos_of_pos hl.1 p) (hh_pos l hl)) (Real.exp_pos _)).ne'
  calc (0 : ℝ≥0∞) < ENNReal.ofReal (1 - 0) := by simp
    _ = volume (Ioo (0 : ℝ) 1) := Real.volume_Ioo.symm
    _ = (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo (0 : ℝ) 1) := by simp
    _ ≤ (volume.restrict (Ioo (0 : ℝ) 1))
          (Function.support fun l ↦ l ^ p * h l * Real.exp (-(l * t) / 2)) := measure_mono hsub

/-- If `h` is integrable and strictly positive on `(0, 1)`, then `varianceMixtureProfile d h t > 0`
for every `t ∈ ℝ`. -/
theorem varianceMixtureProfile_pos (d : ℕ) {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hh_pos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < h l) (t : ℝ) :
    0 < varianceMixtureProfile d h t :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (integral_rpow_mul_exp_pos hh_int hh_pos (by positivity) t)

/-- Baranchik shrinkage function `r(t) = -2 f_h'(t) t / f_h(t)` associated with the radial marginal
profile `f_h` of a normal variance mixture prior. -/
def varianceMixtureShrinkageFun (d : ℕ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  -2 * deriv (varianceMixtureProfile d h) t * t / varianceMixtureProfile d h t

/-- Unfolding lemma for `varianceMixtureShrinkageFun`. -/
theorem varianceMixtureShrinkageFun_def (d : ℕ) (h : ℝ → ℝ) (t : ℝ) :
    varianceMixtureShrinkageFun d h t =
      -2 * deriv (varianceMixtureProfile d h) t * t / varianceMixtureProfile d h t := rfl

/-- At `t = 0`, the shrinkage function vanishes. -/
@[simp, grind =]
theorem varianceMixtureShrinkageFun_zero (d : ℕ) (h : ℝ → ℝ) :
    varianceMixtureShrinkageFun d h 0 = 0 := by simp [varianceMixtureShrinkageFun_def]

/-- Under integrability and positivity of `h`, `varianceMixtureShrinkageFun d h` is `C^1` on `ℝ`. -/
theorem contDiff_varianceMixtureShrinkageFun (d : ℕ) {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hh_pos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < h l) :
    ContDiff ℝ 1 (varianceMixtureShrinkageFun d h) := by
  have hf2 := contDiff_varianceMixtureProfile d hh_int
  unfold varianceMixtureShrinkageFun
  exact ((contDiff_const.mul (contDiff_succ_iff_deriv.mp hf2).2.2).mul contDiff_id).div
    (hf2.of_le one_le_two) fun t ↦ (varianceMixtureProfile_pos d hh_int hh_pos t).ne'

/-- Integral ratio representation of `varianceMixtureShrinkageFun`:
`r(t) = t * (∫_{(0,1)} λ^(d/2 + 1) h(λ) exp(-λ t / 2) dλ) /
  (∫_{(0,1)} λ^(d/2) h(λ) exp(-λ t / 2) dλ)`. -/
theorem varianceMixtureShrinkageFun_eq_div_integral (d : ℕ) {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume) (t : ℝ) :
    varianceMixtureShrinkageFun d h t =
      t * (∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2 + 1) * h l * Real.exp (-(l * t) / 2)) /
        (∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2)) := by
  rw [varianceMixtureShrinkageFun_def, deriv_varianceMixtureProfile d hh_int t,
    varianceMixtureProfile_def]
  have hc : (2 * Real.pi) ^ (-(d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  set I₁ := ∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2 + 1) * h l * Real.exp (-(l * t) / 2)
  set I₀ := ∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2)
  calc -2 * (-(1 / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) * I₁) * t /
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) * I₀)
      = ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (t * I₁)) /
          ((2 * Real.pi) ^ (-(d : ℝ) / 2) * I₀) := by ring
    _ = t * I₁ / I₀ := mul_div_mul_left (t * I₁) I₀ hc

/-- Derivative of the rescaled marginal profile: for `0 < a`,
`f_{h,a}'(t) = f_h'(t / a) / a^(d/2 + 1)`. -/
theorem deriv_rescaledVarianceMixtureProfile (d : ℕ) {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    deriv (rescaledVarianceMixtureProfile d h a) t =
      deriv (varianceMixtureProfile d h) (t / a) / a ^ ((d : ℝ) / 2 + 1) := by
  have heq : rescaledVarianceMixtureProfile d h a =
      fun s ↦ varianceMixtureProfile d h (s / a) / a ^ ((d : ℝ) / 2) :=
    funext fun s ↦ rescaledVarianceMixtureProfile_eq_div_rpow d h ha s
  have hd : HasDerivAt (fun s ↦ varianceMixtureProfile d h (s / a) / a ^ ((d : ℝ) / 2))
      ((deriv (varianceMixtureProfile d h) (t / a) * a⁻¹) / a ^ ((d : ℝ) / 2)) t := by
    have h1 := (hasDerivAt_varianceMixtureProfile d hh_int (t / a)).comp t
      ((hasDerivAt_id t).div_const a)
    rw [(hasDerivAt_varianceMixtureProfile d hh_int (t / a)).deriv]
    simpa [div_eq_mul_inv] using h1.div_const (a ^ ((d : ℝ) / 2))
  rw [heq, hd.deriv, Real.rpow_add ha, Real.rpow_one]
  field_simp [ha.ne', (Real.rpow_pos_of_pos ha ((d : ℝ) / 2)).ne']

/-- Rescaling identity for the shrinkage function: for `0 < a`, replacing `f_h` by `f_{h,a}`
rescales the shrinkage function to `r(t / a)`. -/
theorem rescaledVarianceMixtureShrinkageFun_eq (d : ℕ) {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    -2 * deriv (rescaledVarianceMixtureProfile d h a) t * t /
        rescaledVarianceMixtureProfile d h a t =
      varianceMixtureShrinkageFun d h (t / a) := by
  rw [deriv_rescaledVarianceMixtureProfile d hh_int ha t,
    rescaledVarianceMixtureProfile_eq_div_rpow d h ha t, varianceMixtureShrinkageFun_def,
    Real.rpow_add ha, Real.rpow_one]
  have ha_pow : a ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  by_cases hf : varianceMixtureProfile d h (t / a) = 0
  · simp [hf]
  · field_simp [ha.ne', ha_pow, hf]

/-- For `0 ≤ t`, a positive integrable mixing density `h` on `(0, 1)` satisfies
`0 ≤ r(t) ≤ t` because `0 < λ < 1` implies `0 ≤ λ^(d/2 + 1) ≤ λ^(d/2)`. -/
theorem varianceMixtureShrinkageFun_nonneg_and_le_self (d : ℕ) {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hh_pos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < h l) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ varianceMixtureShrinkageFun d h t ∧ varianceMixtureShrinkageFun d h t ≤ t := by
  rw [varianceMixtureShrinkageFun_eq_div_integral d hh_int t]
  have hden_pos := integral_rpow_mul_exp_pos hh_int hh_pos (by positivity : 0 ≤ (d : ℝ) / 2) t
  have hnum_pos := integral_rpow_mul_exp_pos hh_int hh_pos (by positivity : 0 ≤ (d : ℝ) / 2 + 1) t
  have hnum_le_den :
      (∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2 + 1) * h l * Real.exp (-(l * t) / 2)) ≤
        ∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2) := by
    have hi1 : IntegrableOn
        (fun l ↦ l ^ ((d : ℝ) / 2 + 1) * h l * Real.exp (-(l * t) / 2)) (Ioo (0 : ℝ) 1) volume := by
      simpa only [show ∀ l, -(l * t) / 2 = (-t / 2) * l from fun l ↦ by ring] using
        integrableOn_rpow_mul_exp_Ioo hh_int (by positivity) (-t / 2)
    have hi0 : IntegrableOn
        (fun l ↦ l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2)) (Ioo (0 : ℝ) 1) volume := by
      simpa only [show ∀ l, -(l * t) / 2 = (-t / 2) * l from fun l ↦ by ring] using
        integrableOn_rpow_mul_exp_Ioo hh_int (by positivity) (-t / 2)
    refine setIntegral_mono_on hi1 hi0 measurableSet_Ioo fun l hl ↦ ?_
    have hrpow : l ^ ((d : ℝ) / 2 + 1) ≤ l ^ ((d : ℝ) / 2) := by
      rw [Real.rpow_add hl.1, Real.rpow_one]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hl.1.le _) hl.2.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrpow (hh_pos l hl).le) (Real.exp_pos _).le
  exact ⟨div_nonneg (mul_nonneg ht hnum_pos.le) hden_pos.le,
    (div_le_iff₀ hden_pos).mpr (mul_le_mul_of_nonneg_left hnum_le_den ht)⟩

/-! ### Integration by Parts, Monotone Likelihood Ratio, and Shrinkage Bounds -/

/-- Logarithmic derivative shrinkage score `ℓ(λ) = -λ h'(λ) / h(λ)` of the mixing density `h`. -/
def logDerivShrinkage (h : ℝ → ℝ) (l : ℝ) : ℝ := -l * deriv h l / h l

/-- Unfolding lemma for `logDerivShrinkage`. -/
theorem logDerivShrinkage_def (h : ℝ → ℝ) (l : ℝ) :
    logDerivShrinkage h l = -l * deriv h l / h l := rfl

/-- Constructor for the almost-everywhere monotone lower-bounded representative hypothesis when
`logDerivShrinkage h` itself is monotone and bounded below by `A` on `(0, 1)`. -/
theorem exists_monotoneOn_ae_eq_logDerivShrinkage {h : ℝ → ℝ} {A : ℝ}
    (hmono : MonotoneOn (logDerivShrinkage h) (Ioo (0 : ℝ) 1))
    (hbound : ∀ l ∈ Ioo (0 : ℝ) 1, A ≤ logDerivShrinkage h l) :
    ∃ ℓ₀ : ℝ → ℝ, MonotoneOn ℓ₀ (Ioo (0 : ℝ) 1) ∧ (∀ l ∈ Ioo (0 : ℝ) 1, A ≤ ℓ₀ l) ∧
      ℓ₀ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] logDerivShrinkage h :=
  ⟨logDerivShrinkage h, hmono, hbound, EventuallyEq.rfl⟩

/-- Any limit `h₁` of a positive mixing density `h` on `(0, 1)` as `λ → 1⁻` is nonnegative. -/
theorem nonneg_of_tendsto_nhdsWithin_Iio_one {h : ℝ → ℝ} {h₁ : ℝ}
    (hh_pos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < h l) (hh₁ : Tendsto h (𝓝[<] 1) (𝓝 h₁)) : 0 ≤ h₁ := by
  have hev : ∀ᶠ l in 𝓝[<] (1 : ℝ), 0 ≤ h l := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds zero_lt_one] with l hl0 hl1 using (hh_pos l ⟨hl0, hl1⟩).le
  exact ge_of_tendsto hh₁ hev

private lemma intervalIntegral_ibp_varianceMixture (d : ℕ) {h : ℝ → ℝ}
    (hh_pos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < h l)
    (hh_ac : ∀ u v, 0 < u → u ≤ v → v < 1 → AbsolutelyContinuousOnInterval h u v)
    {u v t : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v < 1) :
    t * (∫ l in u..v, l ^ ((d : ℝ) / 2 + 1) * h l * Real.exp (-(l * t) / 2)) =
      ((d : ℝ) + 2) * (∫ l in u..v, l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2)) -
        2 * (∫ l in u..v, logDerivShrinkage h l * l ^ ((d : ℝ) / 2) * h l *
          Real.exp (-(l * t) / 2)) -
        2 * (v ^ ((d : ℝ) / 2 + 1) * h v * Real.exp (-(v * t) / 2) -
          u ^ ((d : ℝ) / 2 + 1) * h u * Real.exp (-(u * t) / 2)) := by
  let p : ℝ := (d : ℝ) / 2 + 1
  let F : ℝ → ℝ := fun l ↦ l ^ p * h l
  let G : ℝ → ℝ := fun l ↦ Real.exp (-(l * t) / 2)
  have hpow_c1 : ContDiffOn ℝ 1 (fun l : ℝ ↦ l ^ p) (uIcc u v) :=
    uIcc_of_le huv ▸ ContDiffOn.rpow_const_of_ne contDiffOn_id fun l hl ↦ by linarith [hl.1]
  have hF_ac : AbsolutelyContinuousOnInterval F u v :=
    hpow_c1.absolutelyContinuousOnInterval.mul (hh_ac u v hu huv hv)
  have hG_ac : AbsolutelyContinuousOnInterval G u v :=
    (Real.contDiff_exp.comp (((contDiff_id.mul contDiff_const).neg).div_const 2)).contDiffOn
      |>.absolutelyContinuousOnInterval
  have hibp := AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub hF_ac hG_ac
  have hG_deriv : ∀ l, HasDerivAt G (-(t / 2) * G l) l := fun l ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (-t / 2) * s) (-t / 2) l := by
      simpa using (hasDerivAt_id l).const_mul (-t / 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ -(s * t) / 2) (-t / 2) l :=
      h1.congr_of_eventuallyEq (.of_forall fun s ↦ by dsimp only; ring)
    convert h2.exp using 1; simp only [G]; ring
  have h_ae : ∀ᵐ l, l ∈ uIoc u v →
      deriv F l * G l + F l * deriv G l =
        (((d : ℝ) + 2) / 2 * (l ^ ((d : ℝ) / 2) * h l * G l) -
          logDerivShrinkage h l * l ^ ((d : ℝ) / 2) * h l * G l) -
          (t / 2) * (l ^ p * h l * G l) := by
    filter_upwards [(hh_ac u v hu huv hv).ae_differentiableAt] with l hl_diff hl_mem
    rw [uIoc_of_le huv] at hl_mem
    have hl_icc : l ∈ uIcc u v := uIcc_of_le huv ▸ Ioc_subset_Icc_self hl_mem
    have hl_pos : 0 < l := hu.trans hl_mem.1
    have hh_ne : h l ≠ 0 := (hh_pos l ⟨hl_pos, hl_mem.2.trans_lt hv⟩).ne'
    have hd_pow : HasDerivAt (fun s : ℝ ↦ s ^ p) (p * l ^ ((d : ℝ) / 2)) l := by
      convert Real.hasDerivAt_rpow_const (p := p) (Or.inl hl_pos.ne') using 1; simp [p]
    have hdF : HasDerivAt F (p * l ^ ((d : ℝ) / 2) * h l + l ^ p * deriv h l) l :=
      hd_pow.mul (hl_diff hl_icc).hasDerivAt
    rw [hdF.deriv, (hG_deriv l).deriv, logDerivShrinkage_def]
    have hrp : l ^ p = l ^ ((d : ℝ) / 2) * l := by
      simp only [p]; rw [Real.rpow_add hl_pos, Real.rpow_one]
    simp only [F, p] at hrp ⊢; rw [hrp]; field_simp [hh_ne]; ring
  rw [intervalIntegral.integral_congr_ae h_ae] at hibp
  have hi_f1 : IntervalIntegrable (fun l ↦ ((d : ℝ) + 2) / 2 * (l ^ ((d : ℝ) / 2) * h l * G l))
      volume u v := ContinuousOn.intervalIntegrable <| by
    rw [uIcc_of_le huv]
    exact continuousOn_const.mul (((continuousOn_id.rpow_const fun l (hl : l ∈ Icc u v) ↦
      Or.inl (hu.trans_le hl.1).ne').mul (uIcc_of_le huv ▸ (hh_ac u v hu huv hv).continuousOn)).mul
      (uIcc_of_le huv ▸ hG_ac.continuousOn))
  have hi_f3 : IntervalIntegrable (fun l ↦ (t / 2) * (l ^ p * h l * G l)) volume u v :=
    ContinuousOn.intervalIntegrable
      (continuousOn_const.mul (hF_ac.continuousOn.mul hG_ac.continuousOn))
  have hi_tot : IntervalIntegrable
      (fun l ↦ (((d : ℝ) + 2) / 2 * (l ^ ((d : ℝ) / 2) * h l * G l) -
          logDerivShrinkage h l * l ^ ((d : ℝ) / 2) * h l * G l) -
          (t / 2) * (l ^ p * h l * G l)) volume u v :=
    ((hF_ac.intervalIntegrable_deriv.mul_continuousOn hG_ac.continuousOn).add
      (hG_ac.intervalIntegrable_deriv.continuousOn_mul hF_ac.continuousOn)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr h_ae)
  have hi_diff : IntervalIntegrable
      (fun l ↦ ((d : ℝ) + 2) / 2 * (l ^ ((d : ℝ) / 2) * h l * G l) -
        logDerivShrinkage h l * l ^ ((d : ℝ) / 2) * h l * G l) volume u v := by
    simpa only [sub_add_cancel] using hi_tot.add hi_f3
  have hi_f2 : IntervalIntegrable
      (fun l ↦ logDerivShrinkage h l * l ^ ((d : ℝ) / 2) * h l * G l) volume u v := by
    simpa only [sub_sub_cancel] using hi_f1.sub hi_diff
  rw [intervalIntegral.integral_sub hi_diff hi_f3, intervalIntegral.integral_sub hi_f1 hi_f2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hibp
  simp only [F, G, p] at hibp; linarith

private lemma a_seq_tendsto : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr fun n ↦ by
    simp only [Function.comp_def]; push_cast; ring

private lemma b_seq_tendsto : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 3)) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub a_seq_tendsto

private lemma ab_seq_bounds (n : ℕ) : 0 < (1 : ℝ) / ((n : ℝ) + 3) ∧
    (1 : ℝ) / ((n : ℝ) + 3) ≤ 1 - 1 / ((n : ℝ) + 3) ∧ 1 - (1 : ℝ) / ((n : ℝ) + 3) < 1 := by
  have h1 : 0 < (1 : ℝ) / ((n : ℝ) + 3) := by positivity
  have h2 : (1 : ℝ) / ((n : ℝ) + 3) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact ⟨h1, by linarith, by linarith⟩

/-- **Integration-by-parts identity for the normal variance mixture shrinkage function**:
under local absolute continuity, boundary behavior at `0` and `1`, and integrability of
`λ^(d/2) h(λ) |ℓ(λ)|`, for every `t > 0` and any a.e. representative `ℓ₀` of `logDerivShrinkage h`
on `(0, 1)`,
`r(t) = (d + 2) - 2 E^*_t[ℓ₀(λ)] - 2 h₁ / ∫_{(0,1)} λ^(d/2) h(λ) exp(t (1 - λ) / 2) dλ`. -/
theorem varianceMixtureShrinkageFun_eq_sub_expectation (d : ℕ) {h ℓ₀ : ℝ → ℝ} {h₁ : ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hh_pos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < h l)
    (hh_ac : ∀ u v, 0 < u → u ≤ v → v < 1 → AbsolutelyContinuousOnInterval h u v)
    (hℓ_ae : ℓ₀ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] logDerivShrinkage h)
    (hℓ_int : IntegrableOn (fun l ↦ l ^ ((d : ℝ) / 2) * h l * |logDerivShrinkage h l|)
      (Ioo (0 : ℝ) 1) volume)
    (h_zero : Tendsto (fun l ↦ l ^ ((d : ℝ) / 2 + 1) * h l) (𝓝[>] 0) (𝓝 0))
    (h_one : Tendsto h (𝓝[<] 1) (𝓝 h₁))
    {t : ℝ} (ht : 0 < t) :
    varianceMixtureShrinkageFun d h t =
      ((d : ℝ) + 2) -
        2 * ((∫ l in Ioo (0 : ℝ) 1, ℓ₀ l * l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2)) /
          (∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2))) -
        2 * h₁ / (∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2) * h l * Real.exp (t * (1 - l) / 2)) := by
  let a_seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  let b_seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 3)
  have ha_pos : ∀ n, 0 < a_seq n := fun n ↦ (ab_seq_bounds n).1
  have hab : ∀ n, a_seq n ≤ b_seq n := fun n ↦ (ab_seq_bounds n).2.1
  have hb_lt : ∀ n, b_seq n < 1 := fun n ↦ (ab_seq_bounds n).2.2
  have ha_nhds : Tendsto a_seq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ a_seq_tendsto
      (Eventually.of_forall ha_pos)
  have hb_nhds : Tendsto b_seq atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ b_seq_tendsto
      (Eventually.of_forall hb_lt)
  have hcover : AECover (volume.restrict (Ioo (0 : ℝ) 1)) atTop
      (fun n ↦ Ioc (a_seq n) (b_seq n)) := aecover_Ioo_of_Ioc a_seq_tendsto b_seq_tendsto
  have hsub_ioo : ∀ n, Ioc (a_seq n) (b_seq n) ⊆ Ioo (0 : ℝ) 1 := fun n l hl ↦
    ⟨(ha_pos n).trans hl.1, hl.2.trans_lt (hb_lt n)⟩
  have hrest_eq : ∀ n (g : ℝ → ℝ), ∫ l in a_seq n..b_seq n, g l =
      ∫ l in Ioc (a_seq n) (b_seq n), g l ∂volume.restrict (Ioo (0 : ℝ) 1) := fun n g ↦ by
    rw [intervalIntegral.integral_of_le (hab n),
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left (hsub_ioo n)]
  set f₁ : ℝ → ℝ := fun l ↦ l ^ ((d : ℝ) / 2 + 1) * h l * Real.exp (-(l * t) / 2)
  set f₀ : ℝ → ℝ := fun l ↦ l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2)
  set fℓ : ℝ → ℝ :=
    fun l ↦ logDerivShrinkage h l * l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2)
  have hf₁_int : IntegrableOn f₁ (Ioo (0 : ℝ) 1) volume := by
    simpa only [f₁, show ∀ l, -(l * t) / 2 = (-t / 2) * l from fun l ↦ by ring] using
      integrableOn_rpow_mul_exp_Ioo hh_int (by positivity) (-t / 2)
  have hf₀_int : IntegrableOn f₀ (Ioo (0 : ℝ) 1) volume := by
    simpa only [f₀, show ∀ l, -(l * t) / 2 = (-t / 2) * l from fun l ↦ by ring] using
      integrableOn_rpow_mul_exp_Ioo hh_int (by positivity) (-t / 2)
  have hfℓ_int : IntegrableOn fℓ (Ioo (0 : ℝ) 1) volume := by
    have hexp_meas : AEStronglyMeasurable (fun l : ℝ ↦ Real.exp (-(l * t) / 2))
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (Real.continuous_exp.comp
        (((continuous_id.mul continuous_const).neg).div_const 2)).aestronglyMeasurable
    have hexp_bdd : ∀ᵐ l ∂volume.restrict (Ioo (0 : ℝ) 1), ‖Real.exp (-(l * t) / 2)‖ ≤ 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; nlinarith [hl.1]
    have hmeas_fℓ : AEStronglyMeasurable fℓ (volume.restrict (Ioo (0 : ℝ) 1)) := by
      refine hcover.aestronglyMeasurable fun n ↦ ?_
      rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left (hsub_ioo n)]
      have hint_n : IntervalIntegrable fℓ volume (a_seq n) (b_seq n) := by
        have hdh :=
          (hh_ac (a_seq n) (b_seq n) (ha_pos n) (hab n) (hb_lt n)).intervalIntegrable_deriv
        have hcont : ContinuousOn (fun l ↦ -l ^ ((d : ℝ) / 2 + 1) * Real.exp (-(l * t) / 2))
            (uIcc (a_seq n) (b_seq n)) := uIcc_of_le (hab n) ▸
          (continuousOn_id.rpow_const fun l (hl : l ∈ Icc (a_seq n) (b_seq n)) ↦
            Or.inl (ne_of_gt ((ha_pos n).trans_le hl.1))).neg.mul
            (Real.continuous_exp.comp
              (((continuous_id.mul continuous_const).neg).div_const 2)).continuousOn
        refine (hdh.continuousOn_mul hcont).congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with l hl
        rw [uIoc_of_le (hab n)] at hl
        have hl_ioo : l ∈ Ioo (0 : ℝ) 1 := hsub_ioo n hl
        simp only [fℓ, logDerivShrinkage_def]
        rw [Real.rpow_add hl_ioo.1, Real.rpow_one]; field_simp [(hh_pos l hl_ioo).ne']
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hab n)).mp hint_n).aestronglyMeasurable
    refine (hℓ_int.bdd_mul hexp_meas hexp_bdd).mono' hmeas_fℓ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    simp only [fℓ, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hl.1.le _),
      abs_of_pos (hh_pos l hl), abs_of_pos (Real.exp_pos _)]; exact le_of_eq (by ring)
  have ht_f₁ : Tendsto (fun n ↦ ∫ l in a_seq n..b_seq n, f₁ l) atTop
      (𝓝 (∫ l in Ioo (0 : ℝ) 1, f₁ l)) := by
    simp_rw [hrest_eq]; exact hcover.integral_tendsto_of_countably_generated hf₁_int
  have ht_f₀ : Tendsto (fun n ↦ ∫ l in a_seq n..b_seq n, f₀ l) atTop
      (𝓝 (∫ l in Ioo (0 : ℝ) 1, f₀ l)) := by
    simp_rw [hrest_eq]; exact hcover.integral_tendsto_of_countably_generated hf₀_int
  have ht_fℓ : Tendsto (fun n ↦ ∫ l in a_seq n..b_seq n, fℓ l) atTop
      (𝓝 (∫ l in Ioo (0 : ℝ) 1, fℓ l)) := by
    simp_rw [hrest_eq]; exact hcover.integral_tendsto_of_countably_generated hfℓ_int
  have ht_b : Tendsto
      (fun n ↦ (b_seq n) ^ ((d : ℝ) / 2 + 1) * h (b_seq n) * Real.exp (-(b_seq n * t) / 2))
      atTop (𝓝 (h₁ * Real.exp (-t / 2))) := by
    have hp1 : Tendsto (fun n ↦ (b_seq n) ^ ((d : ℝ) / 2 + 1)) atTop
        (𝓝 ((1 : ℝ) ^ ((d : ℝ) / 2 + 1))) :=
      (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)).tendsto.comp b_seq_tendsto
    have hp3 : Tendsto (fun n ↦ Real.exp (-(b_seq n * t) / 2)) atTop
        (𝓝 (Real.exp (-(1 * t) / 2))) :=
      (Real.continuous_exp.comp
        (((continuous_id.mul continuous_const).neg).div_const 2)).continuousAt.tendsto.comp
        b_seq_tendsto
    simpa [one_mul] using (hp1.mul (h_one.comp hb_nhds)).mul hp3
  have ht_a : Tendsto
      (fun n ↦ (a_seq n) ^ ((d : ℝ) / 2 + 1) * h (a_seq n) * Real.exp (-(a_seq n * t) / 2))
      atTop (𝓝 0) := by
    have hp2 : Tendsto (fun n ↦ Real.exp (-(a_seq n * t) / 2)) atTop
        (𝓝 (Real.exp (-(0 * t) / 2))) :=
      (Real.continuous_exp.comp
        (((continuous_id.mul continuous_const).neg).div_const 2)).continuousAt.tendsto.comp
        a_seq_tendsto
    simpa using (h_zero.comp ha_nhds).mul hp2
  have hibp_lim : t * (∫ l in Ioo (0 : ℝ) 1, f₁ l) =
      ((d : ℝ) + 2) * (∫ l in Ioo (0 : ℝ) 1, f₀ l) - 2 * (∫ l in Ioo (0 : ℝ) 1, fℓ l) -
        2 * (h₁ * Real.exp (-t / 2) - 0) :=
    tendsto_nhds_unique (ht_f₁.const_mul t) ((((ht_f₀.const_mul ((d : ℝ) + 2)).sub
      (ht_fℓ.const_mul 2)).sub ((ht_b.sub ht_a).const_mul 2)).congr fun n ↦
        (intervalIntegral_ibp_varianceMixture d hh_pos hh_ac (ha_pos n) (hab n) (hb_lt n)).symm)
  have hℓ₀_eq : (∫ l in Ioo (0 : ℝ) 1, ℓ₀ l * l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2)) =
      ∫ l in Ioo (0 : ℝ) 1, fℓ l :=
    integral_congr_ae (by filter_upwards [hℓ_ae] with l hl; simp only [fℓ, hl])
  have hden_pos : 0 < ∫ l in Ioo (0 : ℝ) 1, f₀ l :=
    integral_rpow_mul_exp_pos hh_int hh_pos (by positivity) t
  have hden_shift :
      (∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2) * h l * Real.exp (t * (1 - l) / 2)) =
        Real.exp (t / 2) * ∫ l in Ioo (0 : ℝ) 1, f₀ l := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun l _ ↦ ?_
    simp only [f₀]
    calc l ^ ((d : ℝ) / 2) * h l * Real.exp (t * (1 - l) / 2)
        = l ^ ((d : ℝ) / 2) * h l * Real.exp (t / 2 + -(l * t) / 2) := by congr 2; ring
      _ = Real.exp (t / 2) * (l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2)) := by
          rw [Real.exp_add]; ring
  rw [varianceMixtureShrinkageFun_eq_div_integral d hh_int t]
  change t * (∫ l in Ioo (0 : ℝ) 1, f₁ l) / (∫ l in Ioo (0 : ℝ) 1, f₀ l) = _
  rw [hibp_lim, hℓ₀_eq, hden_shift]
  have hexp_ne : Real.exp (t / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hexp_inv : Real.exp (-(t / 2)) * Real.exp (t / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [show -t / 2 = -(t / 2) by ring]
  field_simp [hden_pos.ne', hexp_ne]; linear_combination -2 * h₁ * hexp_inv

private lemma aestronglyMeasurable_of_monotoneOn_Ioo {ψ : ℝ → ℝ}
    (hψ : MonotoneOn ψ (Ioo (0 : ℝ) 1)) :
    AEStronglyMeasurable ψ (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let a_seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  let b_seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 3)
  have hcover : AECover (volume.restrict (Ioo (0 : ℝ) 1)) atTop
      (fun n ↦ Ioc (a_seq n) (b_seq n)) := aecover_Ioo_of_Ioc a_seq_tendsto b_seq_tendsto
  refine hcover.aestronglyMeasurable fun n ↦ ?_
  have ha_pos := (ab_seq_bounds n).1
  have hab := (ab_seq_bounds n).2.1
  have hb_lt := (ab_seq_bounds n).2.2
  have hsub : Ioc (a_seq n) (b_seq n) ⊆ Ioo (0 : ℝ) 1 := fun l hl ↦
    ⟨ha_pos.trans hl.1, hl.2.trans_lt hb_lt⟩
  rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left hsub]
  let g : ℝ → ℝ := fun x ↦ ψ (max (a_seq n) (min x (b_seq n)))
  have hg_mono : Monotone g := fun x y hxy ↦ hψ
    ⟨ha_pos.trans_le (le_max_left _ _), (max_le hab (min_le_right _ _)).trans_lt hb_lt⟩
    ⟨ha_pos.trans_le (le_max_left _ _), (max_le hab (min_le_right _ _)).trans_lt hb_lt⟩
    (max_le_max le_rfl (min_le_min_right _ hxy))
  refine hg_mono.measurable.aestronglyMeasurable.restrict.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simp [g, min_eq_left hx.2, max_eq_right hx.1.le]

private lemma integrableOn_mono_mul_rpow_exp (d : ℕ) {h ψ : ℝ → ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hh_pos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < h l)
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Ioo (0 : ℝ) 1)))
    (hψ_int : IntegrableOn (fun l ↦ l ^ ((d : ℝ) / 2) * h l * |ψ l|) (Ioo (0 : ℝ) 1) volume)
    (t : ℝ) :
    IntegrableOn (fun l ↦ ψ l * (l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2)))
      (Ioo (0 : ℝ) 1) volume := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hw_int : Integrable (fun l ↦ l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2)) μ := by
    simpa only [IntegrableOn, show ∀ l, -(l * t) / 2 = (-t / 2) * l from fun l ↦ by ring] using
      integrableOn_rpow_mul_exp_Ioo hh_int (by positivity) (-t / 2)
  have hexp_meas : AEStronglyMeasurable (fun l : ℝ ↦ Real.exp (-(l * t) / 2)) μ :=
    (Real.continuous_exp.comp
      (((continuous_id.mul continuous_const).neg).div_const 2)).aestronglyMeasurable
  have hexp_bdd : ∀ᵐ l ∂μ, ‖Real.exp (-(l * t) / 2)‖ ≤ Real.exp (|t| / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; refine Real.exp_le_exp.mpr ?_
    have hlt : -(l * t) ≤ |t| := calc -(l * t) ≤ |l * t| := neg_le_abs _
      _ = l * |t| := by rw [abs_mul, abs_of_nonneg hl.1.le]
      _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right hl.2.le (abs_nonneg t)
      _ = |t| := one_mul _
    linarith
  refine (hψ_int.bdd_mul hexp_meas hexp_bdd).mono' (hψ_meas.mul hw_int.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hl.1.le _),
    abs_of_pos (hh_pos l hl), abs_of_pos (Real.exp_pos _)]; exact le_of_eq (by ring)

private lemma setIntegral_exp_shift_eq (d : ℕ) (h : ℝ → ℝ) (t : ℝ) :
    (∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2) * h l * Real.exp (t * (1 - l) / 2)) =
      Real.exp (t / 2) *
        ∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2) := by
  rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun l _ ↦ ?_
  calc l ^ ((d : ℝ) / 2) * h l * Real.exp (t * (1 - l) / 2)
      = l ^ ((d : ℝ) / 2) * h l * Real.exp (t / 2 + -(l * t) / 2) := by congr 2; ring
    _ = Real.exp (t / 2) * (l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2)) := by
        rw [Real.exp_add]; ring

private lemma antitoneOn_tiltedExpectation (d : ℕ) {h ψ : ℝ → ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hh_pos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < h l)
    (hψ_mono : MonotoneOn ψ (Ioo (0 : ℝ) 1))
    (hψ_int : IntegrableOn (fun l ↦ l ^ ((d : ℝ) / 2) * h l * |ψ l|) (Ioo (0 : ℝ) 1) volume) :
    AntitoneOn (fun t ↦
      (∫ l in Ioo (0 : ℝ) 1, ψ l * l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2)) /
        (∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2))) (Ici 0) := by
  intro t₁ _ t₂ _ ht₁₂
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let w : ℝ → ℝ → ℝ := fun t l ↦ l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2)
  have hw_int : ∀ t, Integrable (w t) μ := fun t ↦ by
    simpa only [IntegrableOn, w, show ∀ l, -(l * t) / 2 = (-t / 2) * l from fun l ↦ by ring] using
      integrableOn_rpow_mul_exp_Ioo hh_int (by positivity) (-t / 2)
  have hψw_int : ∀ t, Integrable (fun l ↦ ψ l * w t l) μ := fun t ↦
    integrableOn_mono_mul_rpow_exp d hh_int hh_pos
      (aestronglyMeasurable_of_monotoneOn_Ioo hψ_mono) hψ_int t
  have hden₁ := integral_rpow_mul_exp_pos hh_int hh_pos (by positivity : 0 ≤ (d : ℝ) / 2) t₁
  have hden₂ := integral_rpow_mul_exp_pos hh_int hh_pos (by positivity : 0 ≤ (d : ℝ) / 2) t₂
  have hrew : ∀ t, (∫ l in Ioo (0 : ℝ) 1, ψ l * l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2)) =
      ∫ l, ψ l * w t l ∂μ := fun t ↦
    integral_congr_ae (.of_forall fun l ↦ by simp only [w]; ring)
  dsimp only; rw [hrew t₁, hrew t₂]
  change (∫ l, ψ l * w t₂ l ∂μ) / (∫ l, w t₂ l ∂μ) ≤ (∫ l, ψ l * w t₁ l ∂μ) / (∫ l, w t₁ l ∂μ)
  rw [div_le_div_iff₀ hden₂ hden₁]
  have hprod₁ : (∫ x, ψ x * w t₁ x ∂μ) * (∫ y, w t₂ y ∂μ) =
      ∫ p : ℝ × ℝ, (ψ p.1 * w t₁ p.1) * w t₂ p.2 ∂(μ.prod μ) :=
    (integral_prod_mul (fun x ↦ ψ x * w t₁ x) (w t₂)).symm
  have hprod₂ : (∫ x, ψ x * w t₂ x ∂μ) * (∫ y, w t₁ y ∂μ) =
      ∫ p : ℝ × ℝ, (ψ p.1 * w t₂ p.1) * w t₁ p.2 ∂(μ.prod μ) :=
    (integral_prod_mul (fun x ↦ ψ x * w t₂ x) (w t₁)).symm
  have hprod₂_swap : (∫ x, ψ x * w t₂ x ∂μ) * (∫ y, w t₁ y ∂μ) =
      ∫ p : ℝ × ℝ, w t₁ p.1 * (ψ p.2 * w t₂ p.2) ∂(μ.prod μ) := by
    rw [mul_comm, ← integral_prod_mul (w t₁) (fun y ↦ ψ y * w t₂ y)]
  have hprod₁_swap : (∫ x, ψ x * w t₁ x ∂μ) * (∫ y, w t₂ y ∂μ) =
      ∫ p : ℝ × ℝ, w t₂ p.1 * (ψ p.2 * w t₁ p.2) ∂(μ.prod μ) := by
    rw [mul_comm, ← integral_prod_mul (w t₂) (fun y ↦ ψ y * w t₁ y)]
  have hint_a : Integrable (fun p : ℝ × ℝ ↦ (ψ p.1 * w t₁ p.1) * w t₂ p.2) (μ.prod μ) :=
    (hψw_int t₁).smul_prod (hw_int t₂)
  have hint_b : Integrable (fun p : ℝ × ℝ ↦ (ψ p.1 * w t₂ p.1) * w t₁ p.2) (μ.prod μ) :=
    (hψw_int t₂).smul_prod (hw_int t₁)
  have hint_c : Integrable (fun p : ℝ × ℝ ↦ w t₁ p.1 * (ψ p.2 * w t₂ p.2)) (μ.prod μ) :=
    (hw_int t₁).smul_prod (hψw_int t₂)
  have hint_d : Integrable (fun p : ℝ × ℝ ↦ w t₂ p.1 * (ψ p.2 * w t₁ p.2)) (μ.prod μ) :=
    (hw_int t₂).smul_prod (hψw_int t₁)
  suffices hdiff : 0 ≤
      (∫ p : ℝ × ℝ, (ψ p.1 * w t₁ p.1) * w t₂ p.2 ∂(μ.prod μ) +
        ∫ p : ℝ × ℝ, w t₂ p.1 * (ψ p.2 * w t₁ p.2) ∂(μ.prod μ)) -
      (∫ p : ℝ × ℝ, (ψ p.1 * w t₂ p.1) * w t₁ p.2 ∂(μ.prod μ) +
        ∫ p : ℝ × ℝ, w t₁ p.1 * (ψ p.2 * w t₂ p.2) ∂(μ.prod μ)) by
    rw [← hprod₁, ← hprod₁_swap, ← hprod₂, ← hprod₂_swap] at hdiff; linarith
  have hdiff1 : Integrable (fun p : ℝ × ℝ ↦
      (ψ p.1 * w t₁ p.1) * w t₂ p.2 + w t₂ p.1 * (ψ p.2 * w t₁ p.2)) (μ.prod μ) :=
    hint_a.add hint_d
  have hdiff2 : Integrable (fun p : ℝ × ℝ ↦
      (ψ p.1 * w t₂ p.1) * w t₁ p.2 + w t₁ p.1 * (ψ p.2 * w t₂ p.2)) (μ.prod μ) :=
    hint_b.add hint_c
  rw [(integral_add hint_a hint_d).symm, (integral_add hint_b hint_c).symm,
    ← integral_sub hdiff1 hdiff2]
  have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
    rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  refine integral_nonneg_of_ae ?_; filter_upwards [hae_prod] with p ⟨hp₁, hp₂⟩
  have hw_rel : ∀ z : ℝ, w t₁ z = Real.exp ((t₂ - t₁) * z / 2) * w t₂ z := fun z ↦ by
    simp only [w, show -(z * t₁) / 2 = (t₂ - t₁) * z / 2 + -(z * t₂) / 2 from by ring, Real.exp_add]
    ring
  change 0 ≤ ((ψ p.1 * w t₁ p.1) * w t₂ p.2 + w t₂ p.1 * (ψ p.2 * w t₁ p.2)) -
    ((ψ p.1 * w t₂ p.1) * w t₁ p.2 + w t₁ p.1 * (ψ p.2 * w t₂ p.2))
  rw [show ((ψ p.1 * w t₁ p.1) * w t₂ p.2 + w t₂ p.1 * (ψ p.2 * w t₁ p.2)) -
      ((ψ p.1 * w t₂ p.1) * w t₁ p.2 + w t₁ p.1 * (ψ p.2 * w t₂ p.2)) =
    (ψ p.1 - ψ p.2) * (Real.exp ((t₂ - t₁) * p.1 / 2) - Real.exp ((t₂ - t₁) * p.2 / 2)) *
      (w t₂ p.1 * w t₂ p.2) from by rw [hw_rel p.1, hw_rel p.2]; ring]
  have hw_pos : 0 ≤ w t₂ p.1 * w t₂ p.2 := mul_nonneg
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₁.1.le _) (hh_pos p.1 hp₁).le) (Real.exp_pos _).le)
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₂.1.le _) (hh_pos p.2 hp₂).le) (Real.exp_pos _).le)
  have hsign : 0 ≤ (ψ p.1 - ψ p.2) *
      (Real.exp ((t₂ - t₁) * p.1 / 2) - Real.exp ((t₂ - t₁) * p.2 / 2)) := by
    rcases le_total p.1 p.2 with hle | hge
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hψ_mono hp₁ hp₂ hle))
        (sub_nonpos.mpr (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr ht₁₂)) zero_le_two)))
    · exact mul_nonneg (sub_nonneg.mpr (hψ_mono hp₂ hp₁ hge))
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hge (sub_nonneg.mpr ht₁₂)) zero_le_two)))
  exact mul_nonneg hsign hw_pos

/-- **Monotonicity of `varianceMixtureShrinkageFun`**: when `h` is positive, integrable, and locally
absolutely continuous on `(0, 1)` with monotone a.e. logarithmic-derivative score `ℓ ≥ A`,
integrable `λ^(d/2) h(λ) |ℓ(λ)|`, and boundary limits at `0` and `1`, the shrinkage function `r(t)`
is non-decreasing on `[0, ∞)`. -/
theorem monotoneOn_varianceMixtureShrinkageFun (d : ℕ) {h : ℝ → ℝ} {A : ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hh_pos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < h l)
    (hh_ac : ∀ u v, 0 < u → u ≤ v → v < 1 → AbsolutelyContinuousOnInterval h u v)
    (hℓ_mono : ∃ ℓ₀ : ℝ → ℝ, MonotoneOn ℓ₀ (Ioo (0 : ℝ) 1) ∧ (∀ l ∈ Ioo (0 : ℝ) 1, A ≤ ℓ₀ l) ∧
      ℓ₀ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] logDerivShrinkage h)
    (hℓ_int : IntegrableOn (fun l ↦ l ^ ((d : ℝ) / 2) * h l * |logDerivShrinkage h l|)
      (Ioo (0 : ℝ) 1) volume)
    (h_zero : Tendsto (fun l ↦ l ^ ((d : ℝ) / 2 + 1) * h l) (𝓝[>] 0) (𝓝 0))
    (h_one : ∃ h₁ : ℝ, Tendsto h (𝓝[<] 1) (𝓝 h₁)) :
    MonotoneOn (varianceMixtureShrinkageFun d h) (Ici 0) := by
  obtain ⟨ℓ₀, hℓ₀_mono, _, hℓ₀_ae⟩ := hℓ_mono; obtain ⟨h₁, hh₁⟩ := h_one
  have hh₁_nonneg : 0 ≤ h₁ := nonneg_of_tendsto_nhdsWithin_Iio_one hh_pos hh₁
  have hℓ₀_int : IntegrableOn (fun l ↦ l ^ ((d : ℝ) / 2) * h l * |ℓ₀ l|) (Ioo (0 : ℝ) 1) volume :=
    hℓ_int.congr_fun_ae (by filter_upwards [hℓ₀_ae] with l hl; rw [hl])
  have hanti := antitoneOn_tiltedExpectation d hh_int hh_pos hℓ₀_mono hℓ₀_int
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  rcases eq_or_lt_of_le (ht₁ : 0 ≤ t₁) with rfl | ht₁_pos
  · rw [varianceMixtureShrinkageFun_zero]
    exact (varianceMixtureShrinkageFun_nonneg_and_le_self d hh_int hh_pos ht₂).1
  · have ht₂_pos : 0 < t₂ := ht₁_pos.trans_le ht₁₂
    rw [varianceMixtureShrinkageFun_eq_sub_expectation d hh_int hh_pos hh_ac hℓ₀_ae hℓ_int
        h_zero hh₁ ht₁_pos,
      varianceMixtureShrinkageFun_eq_sub_expectation d hh_int hh_pos hh_ac hℓ₀_ae hℓ_int
        h_zero hh₁ ht₂_pos]
    have h1 := hanti ht₁ ht₂ ht₁₂
    have hshift_pos :
        0 < ∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2) * h l * Real.exp (t₁ * (1 - l) / 2) := by
      rw [setIntegral_exp_shift_eq]
      exact mul_pos (Real.exp_pos _) (integral_rpow_mul_exp_pos hh_int hh_pos (by positivity) t₁)
    have hden_le :
        (∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2) * h l * Real.exp (t₁ * (1 - l) / 2)) ≤
          ∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2) * h l * Real.exp (t₂ * (1 - l) / 2) := by
      have hi : ∀ t : ℝ, IntegrableOn
          (fun l ↦ l ^ ((d : ℝ) / 2) * h l * Real.exp (t * (1 - l) / 2))
          (Ioo (0 : ℝ) 1) volume := fun t ↦ by
        have h1' : IntegrableOn
            (fun l ↦ Real.exp (t / 2) * (l ^ ((d : ℝ) / 2) * h l * Real.exp (-t / 2 * l)))
            (Ioo (0 : ℝ) 1) volume := (integrableOn_rpow_mul_exp_Ioo hh_int
              (by positivity : 0 ≤ (d : ℝ) / 2) (-t / 2)).const_mul (Real.exp (t / 2))
        refine h1'.congr_fun (fun l _ ↦ ?_) measurableSet_Ioo
        calc Real.exp (t / 2) * (l ^ ((d : ℝ) / 2) * h l * Real.exp (-t / 2 * l))
            = l ^ ((d : ℝ) / 2) * h l * (Real.exp (t / 2) * Real.exp (-t / 2 * l)) := by ring
          _ = l ^ ((d : ℝ) / 2) * h l * Real.exp (t * (1 - l) / 2) := by
              rw [← Real.exp_add]; congr 2; ring
      refine setIntegral_mono_on (hi t₁) (hi t₂) measurableSet_Ioo fun l hl ↦ ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ht₁₂ (sub_nonneg.mpr hl.2.le)) zero_le_two))
        (mul_nonneg (Real.rpow_nonneg hl.1.le _) (hh_pos l hl).le)
    have h2 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * h₁) hshift_pos hden_le
    linarith

/-- Nonnegativity of `deriv (varianceMixtureShrinkageFun d h) t` for every `t ≥ 0` under local
absolute continuity, monotone lower-bounded `logDerivShrinkage h`, and boundary regularity of `h`.
-/
theorem deriv_varianceMixtureShrinkageFun_nonneg (d : ℕ) {h : ℝ → ℝ} {A : ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hh_pos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < h l)
    (hh_ac : ∀ u v, 0 < u → u ≤ v → v < 1 → AbsolutelyContinuousOnInterval h u v)
    (hℓ_mono : ∃ ℓ₀ : ℝ → ℝ, MonotoneOn ℓ₀ (Ioo (0 : ℝ) 1) ∧ (∀ l ∈ Ioo (0 : ℝ) 1, A ≤ ℓ₀ l) ∧
      ℓ₀ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] logDerivShrinkage h)
    (hℓ_int : IntegrableOn (fun l ↦ l ^ ((d : ℝ) / 2) * h l * |logDerivShrinkage h l|)
      (Ioo (0 : ℝ) 1) volume)
    (h_zero : Tendsto (fun l ↦ l ^ ((d : ℝ) / 2 + 1) * h l) (𝓝[>] 0) (𝓝 0))
    (h_one : ∃ h₁ : ℝ, Tendsto h (𝓝[<] 1) (𝓝 h₁))
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ deriv (varianceMixtureShrinkageFun d h) t := by
  have hmono := monotoneOn_varianceMixtureShrinkageFun d hh_int hh_pos hh_ac hℓ_mono hℓ_int
    h_zero h_one
  have hdiff := (contDiff_varianceMixtureShrinkageFun d hh_int hh_pos).differentiable (by decide) t
  rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  exact hmono.derivWithin_nonneg

/-- **Antitonicity of `r(t) / t`**: for any integrable positive mixing density `h` on `(0, 1)`,
the ratio `t ↦ varianceMixtureShrinkageFun d h t / t` is non-increasing on `(0, ∞)`. -/
theorem antitoneOn_varianceMixtureShrinkageFun_div (d : ℕ) {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hh_pos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < h l) :
    AntitoneOn (fun t ↦ varianceMixtureShrinkageFun d h t / t) (Ioi 0) := by
  have hid_int : IntegrableOn (fun l ↦ l ^ ((d : ℝ) / 2) * h l * |l|) (Ioo (0 : ℝ) 1) volume := by
    have h1 := integrableOn_rpow_mul_exp_Ioo hh_int (by positivity : 0 ≤ (d : ℝ) / 2 + 1) 0
    refine h1.congr_fun (fun l hl ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [zero_mul, Real.exp_zero, mul_one, abs_of_pos hl.1, Real.rpow_add hl.1, Real.rpow_one]; ring
  have hanti := antitoneOn_tiltedExpectation d hh_int hh_pos
    (monotone_id.monotoneOn _) (by simpa only [id_eq] using hid_int)
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  have h1 := hanti (le_of_lt ht₁) (le_of_lt ht₂) ht₁₂
  have heq : ∀ t : ℝ, 0 < t →
      varianceMixtureShrinkageFun d h t / t =
        (∫ l in Ioo (0 : ℝ) 1, id l * l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2)) /
          (∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2)) := by
    intro t ht_pos
    rw [varianceMixtureShrinkageFun_eq_div_integral d hh_int t,
      div_div, mul_comm _ t, ← div_div, mul_div_cancel_left₀ _ ht_pos.ne']
    congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun l hl ↦ by
      rw [id_eq, Real.rpow_add hl.1, Real.rpow_one]; ring
  dsimp only at h1 ⊢; rwa [heq t₁ ht₁, heq t₂ ht₂]

/-- **Sharp upper and lower bounds for `varianceMixtureShrinkageFun`**: under local absolute
continuity, boundary regularity of `h`, and a monotone a.e. representative `ℓ₀ ≥ A` on `(0, 1)`,
`0 ≤ r(t) ≤ d + 2 - 2 A` for all `t ≥ 0`. -/
theorem varianceMixtureShrinkageFun_bounds (d : ℕ) {h : ℝ → ℝ} {A : ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hh_pos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < h l)
    (hh_ac : ∀ u v, 0 < u → u ≤ v → v < 1 → AbsolutelyContinuousOnInterval h u v)
    (hℓ_mono : ∃ ℓ₀ : ℝ → ℝ, MonotoneOn ℓ₀ (Ioo (0 : ℝ) 1) ∧ (∀ l ∈ Ioo (0 : ℝ) 1, A ≤ ℓ₀ l) ∧
      ℓ₀ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] logDerivShrinkage h)
    (hℓ_int : IntegrableOn (fun l ↦ l ^ ((d : ℝ) / 2) * h l * |logDerivShrinkage h l|)
      (Ioo (0 : ℝ) 1) volume)
    (h_zero : Tendsto (fun l ↦ l ^ ((d : ℝ) / 2 + 1) * h l) (𝓝[>] 0) (𝓝 0))
    (h_one : ∃ h₁ : ℝ, Tendsto h (𝓝[<] 1) (𝓝 h₁))
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ varianceMixtureShrinkageFun d h t ∧
      varianceMixtureShrinkageFun d h t ≤ (d : ℝ) + 2 - 2 * A := by
  have hpos_bound : ∀ s : ℝ, 0 < s → varianceMixtureShrinkageFun d h s ≤ (d : ℝ) + 2 - 2 * A := by
    intro s hs_pos
    obtain ⟨ℓ₀, hℓ₀_mono, hℓ₀_A, hℓ₀_ae⟩ := hℓ_mono; obtain ⟨h₁, hh₁⟩ := h_one
    have hh₁_nonneg : 0 ≤ h₁ := nonneg_of_tendsto_nhdsWithin_Iio_one hh_pos hh₁
    rw [varianceMixtureShrinkageFun_eq_sub_expectation d hh_int hh_pos hh_ac hℓ₀_ae hℓ_int
      h_zero hh₁ hs_pos]
    have hden_pos := integral_rpow_mul_exp_pos hh_int hh_pos (by positivity : 0 ≤ (d : ℝ) / 2) s
    have hshift_pos :
        0 < ∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2) * h l * Real.exp (s * (1 - l) / 2) := by
      rw [setIntegral_exp_shift_eq]; exact mul_pos (Real.exp_pos _) hden_pos
    have hexp_A : A ≤
        (∫ l in Ioo (0 : ℝ) 1, ℓ₀ l * l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * s) / 2)) /
          (∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * s) / 2)) := by
      rw [le_div_iff₀ hden_pos, ← integral_const_mul]
      have hw_int : IntegrableOn (fun l ↦ l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * s) / 2))
          (Ioo (0 : ℝ) 1) volume := by
        simpa only [show ∀ l, -(l * s) / 2 = (-s / 2) * l from fun l ↦ by ring] using
          integrableOn_rpow_mul_exp_Ioo hh_int (by positivity) (-s / 2)
      have hℓ₀_int : IntegrableOn (fun l ↦ l ^ ((d : ℝ) / 2) * h l * |ℓ₀ l|)
          (Ioo (0 : ℝ) 1) volume :=
        hℓ_int.congr_fun_ae (by filter_upwards [hℓ₀_ae] with l hl; rw [hl])
      have hi1 : IntegrableOn (fun l ↦ ℓ₀ l * l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * s) / 2))
          (Ioo (0 : ℝ) 1) volume := (integrableOn_mono_mul_rpow_exp d hh_int hh_pos
          (aestronglyMeasurable_of_monotoneOn_Ioo hℓ₀_mono) hℓ₀_int s).congr_fun
          (fun l _ ↦ by ring) measurableSet_Ioo
      refine setIntegral_mono_on (hw_int.const_mul A) hi1 measurableSet_Ioo fun l hl ↦ ?_
      have hpos_w : 0 ≤ l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * s) / 2) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hl.1.le _) (hh_pos l hl).le) (Real.exp_pos _).le
      exact (mul_le_mul_of_nonneg_right (hℓ₀_A l hl) hpos_w).trans_eq (by ring)
    have hrem_nonneg : 0 ≤ 2 * h₁ /
        (∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2) * h l * Real.exp (s * (1 - l) / 2)) :=
      div_nonneg (by positivity) hshift_pos.le
    linarith
  refine ⟨(varianceMixtureShrinkageFun_nonneg_and_le_self d hh_int hh_pos ht).1, ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact (monotoneOn_varianceMixtureShrinkageFun d hh_int hh_pos hh_ac hℓ_mono hℓ_int
      h_zero h_one (le_rfl : (0 : ℝ) ∈ Ici 0) zero_le_one zero_le_one).trans
      (hpos_bound 1 zero_lt_one)
  · exact hpos_bound t ht_pos

/-- Corollary of `varianceMixtureShrinkageFun_bounds`: if `d + 2 - 2 A ≤ b`, then
`0 ≤ r(t) ≤ b` for all `t ≥ 0`. -/
theorem varianceMixtureShrinkageFun_le_of_le (d : ℕ) {h : ℝ → ℝ} {A b : ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hh_pos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < h l)
    (hh_ac : ∀ u v, 0 < u → u ≤ v → v < 1 → AbsolutelyContinuousOnInterval h u v)
    (hℓ_mono : ∃ ℓ₀ : ℝ → ℝ, MonotoneOn ℓ₀ (Ioo (0 : ℝ) 1) ∧ (∀ l ∈ Ioo (0 : ℝ) 1, A ≤ ℓ₀ l) ∧
      ℓ₀ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] logDerivShrinkage h)
    (hℓ_int : IntegrableOn (fun l ↦ l ^ ((d : ℝ) / 2) * h l * |logDerivShrinkage h l|)
      (Ioo (0 : ℝ) 1) volume)
    (h_zero : Tendsto (fun l ↦ l ^ ((d : ℝ) / 2 + 1) * h l) (𝓝[>] 0) (𝓝 0))
    (h_one : ∃ h₁ : ℝ, Tendsto h (𝓝[<] 1) (𝓝 h₁))
    (hb : (d : ℝ) + 2 - 2 * A ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ varianceMixtureShrinkageFun d h t ∧ varianceMixtureShrinkageFun d h t ≤ b :=
  let ⟨h1, h2⟩ := varianceMixtureShrinkageFun_bounds d hh_int hh_pos hh_ac hℓ_mono hℓ_int
    h_zero h_one ht
  ⟨h1, h2.trans hb⟩

/-! ### Minimaxity Threshold `t_⋆ = inf {t > 0 : r(t) ≥ d - 2}` -/

/-- The critical threshold `t_⋆ = inf {t > 0 : r(t) ≥ d - 2}` governing the scale factor `a`
required for superharmonicity on the inner ball covering all shrinkage targets. -/
def varianceMixtureThreshold (d : ℕ) (h : ℝ → ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ (d : ℝ) - 2 ≤ varianceMixtureShrinkageFun d h t}

/-- Unfolding lemma for `varianceMixtureThreshold`. -/
theorem varianceMixtureThreshold_def (d : ℕ) (h : ℝ → ℝ) :
    varianceMixtureThreshold d h =
      sInf {t : ℝ | 0 < t ∧ (d : ℝ) - 2 ≤ varianceMixtureShrinkageFun d h t} := rfl

private lemma radial_lintegral_varianceMixtureProfile_lt_top {d : ℕ} (hd : 1 ≤ d) {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hh_pos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < h l) :
    (∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ ((d : ℝ) / 2 - 1) * varianceMixtureProfile d h t)) < ⊤ := by
  let μ_t := volume.restrict (Ioi (0 : ℝ))
  let μ_l := volume.restrict (Ioo (0 : ℝ) 1)
  have hd_pos : 0 < (d : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith
  have hm_h : AEMeasurable h μ_l := hh_int.aestronglyMeasurable.aemeasurable
  have heq_f : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ ((d : ℝ) / 2 - 1) * varianceMixtureProfile d h t) =
        ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2)) *
          ∫⁻ l, ENNReal.ofReal (h l) *
            ENNReal.ofReal (t ^ ((d : ℝ) / 2 - 1) * l ^ ((d : ℝ) / 2) *
              Real.exp (-(l * t) / 2)) ∂μ_l := by
    intro t ht
    rw [varianceMixtureProfile_def, ← mul_assoc, mul_comm (t ^ _), mul_assoc,
      ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    congr 1; rw [← integral_const_mul]
    have hi : IntegrableOn (fun l ↦ l ^ ((d : ℝ) / 2) * h l * Real.exp (-t / 2 * l))
        (Ioo (0 : ℝ) 1) volume :=
      integrableOn_rpow_mul_exp_Ioo hh_int (by positivity : 0 ≤ (d : ℝ) / 2) (-t / 2)
    have hi' : IntegrableOn (fun l ↦ t ^ ((d : ℝ) / 2 - 1) *
        (l ^ ((d : ℝ) / 2) * h l * Real.exp (-t / 2 * l))) (Ioo (0 : ℝ) 1) volume :=
      hi.const_mul _
    have hint_l : Integrable (fun l ↦ t ^ ((d : ℝ) / 2 - 1) *
        (l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2))) μ_l :=
      hi'.congr_fun (fun l _ ↦ by dsimp only; congr 2; ring_nf) measurableSet_Ioo
    have hnn_l : 0 ≤ᵐ[μ_l] fun l ↦ t ^ ((d : ℝ) / 2 - 1) *
        (l ^ ((d : ℝ) / 2) * h l * Real.exp (-(l * t) / 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
      exact mul_nonneg (Real.rpow_nonneg ht.le _)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hl.1.le _) (hh_pos l hl).le) (Real.exp_pos _).le)
    rw [ofReal_integral_eq_lintegral_ofReal hint_l hnn_l]; refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    rw [← ENNReal.ofReal_mul (hh_pos l hl).le]; congr 1; ring
  calc (∫⁻ t, ENNReal.ofReal (t ^ ((d : ℝ) / 2 - 1) * varianceMixtureProfile d h t) ∂μ_t)
      = ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2)) *
          ∫⁻ t, ∫⁻ l, ENNReal.ofReal (h l) *
            ENNReal.ofReal (t ^ ((d : ℝ) / 2 - 1) * l ^ ((d : ℝ) / 2) *
              Real.exp (-(l * t) / 2)) ∂μ_l ∂μ_t := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using heq_f t ht
    _ = ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2)) *
          ∫⁻ l, ∫⁻ t, ENNReal.ofReal (h l) *
            ENNReal.ofReal (t ^ ((d : ℝ) / 2 - 1) * l ^ ((d : ℝ) / 2) *
              Real.exp (-(l * t) / 2)) ∂μ_t ∂μ_l := by
        congr 1; refine lintegral_lintegral_swap ?_
        exact (hm_h.ennreal_ofReal.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd).mul
          (by fun_prop : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal
            (p.1 ^ ((d : ℝ) / 2 - 1) * p.2 ^ ((d : ℝ) / 2) *
              Real.exp (-(p.2 * p.1) / 2))).aemeasurable
    _ < ⊤ := by
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        set C_gam := (1 / 2 : ℝ) ^ (-(d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2)
        have hinner : ∀ l ∈ Ioo (0 : ℝ) 1,
            (∫⁻ t, ENNReal.ofReal (h l) *
              ENNReal.ofReal (t ^ ((d : ℝ) / 2 - 1) * l ^ ((d : ℝ) / 2) *
                Real.exp (-(l * t) / 2)) ∂μ_t) =
              ENNReal.ofReal (h l) * ENNReal.ofReal C_gam := by
          intro l hl; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1
          have hb_pos : 0 < l / 2 := half_pos hl.1
          have hq : -1 < (d : ℝ) / 2 - 1 := by linarith
          have hgam_int := (integrableOn_rpow_mul_exp_neg_mul_rpow hq zero_lt_one hb_pos).const_mul
            (l ^ ((d : ℝ) / 2))
          have hnn_gam : 0 ≤ᵐ[μ_t] fun t : ℝ ↦ l ^ ((d : ℝ) / 2) *
              (t ^ ((d : ℝ) / 2 - 1) * Real.exp (-(l / 2) * t ^ (1 : ℝ))) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact mul_nonneg (Real.rpow_nonneg hl.1.le _)
              (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
          have heq_int : (∫⁻ t, ENNReal.ofReal (t ^ ((d : ℝ) / 2 - 1) * l ^ ((d : ℝ) / 2) *
              Real.exp (-(l * t) / 2)) ∂μ_t) =
              ENNReal.ofReal (l ^ ((d : ℝ) / 2) *
                ∫ t in Ioi (0 : ℝ),
                  t ^ ((d : ℝ) / 2 - 1) * Real.exp (-(l / 2) * t ^ (1 : ℝ))) := by
            rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hgam_int hnn_gam]
            refine lintegral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
            rw [Real.rpow_one]; congr 1; rw [mul_left_comm (l ^ _), ← mul_assoc]; congr 2; ring
          rw [heq_int, integral_rpow_mul_exp_neg_mul_rpow zero_lt_one hq hb_pos]; congr 1
          rw [sub_add_cancel, div_one, one_div_one, mul_one,
            show -((d : ℝ) / 2) = -(d : ℝ) / 2 by ring,
            show (l / 2) ^ (-(d : ℝ) / 2) = l ^ (-(d : ℝ) / 2) * (1 / 2) ^ (-(d : ℝ) / 2) from by
              rw [div_eq_mul_one_div, Real.mul_rpow hl.1.le (by positivity)],
            ← mul_assoc, ← mul_assoc, ← Real.rpow_add hl.1,
            show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
          simp [C_gam]
        have hcongr : (∫⁻ l, ∫⁻ t, ENNReal.ofReal (h l) *
            ENNReal.ofReal (t ^ ((d : ℝ) / 2 - 1) * l ^ ((d : ℝ) / 2) *
              Real.exp (-(l * t) / 2)) ∂μ_t ∂μ_l) =
            (∫⁻ l, ENNReal.ofReal (h l) ∂μ_l) * ENNReal.ofReal C_gam := by
          rw [← lintegral_mul_const'' _ hm_h.ennreal_ofReal]; refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl using hinner l hl
        rw [hcongr]; refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
        have hae_nn : 0 ≤ᵐ[μ_l] h := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl using (hh_pos l hl).le
        rw [← ofReal_integral_eq_lintegral_ofReal hh_int hae_nn]; exact ENNReal.ofReal_lt_top

/-- **Nonemptiness of the minimaxity threshold set**: in dimension `d ≥ 3`, for any integrable
positive mixing density `h` on `(0, 1)`, the proper marginal `m_h` cannot satisfy `r(t) < d - 2`
for all `t > 0` (otherwise `m_h(x) ≥ c ‖x‖^(-(d - 2))` for `‖x‖ ≥ 1`, contradicting radial
integrability on `ℝ^d`). Hence there exists `t > 0` with `d - 2 ≤ r(t)`. -/
theorem exists_pos_le_varianceMixtureShrinkageFun {d : ℕ} (hd : 3 ≤ d) {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hh_pos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < h l) :
    ∃ t > 0, (d : ℝ) - 2 ≤ varianceMixtureShrinkageFun d h t := by
  by_contra h_all; push Not at h_all
  set f := varianceMixtureProfile d h
  let p : ℝ := ((d : ℝ) - 2) / 2
  let g : ℝ → ℝ := fun t ↦ t ^ p * f t
  have hf_pos : ∀ t, 0 < f t := varianceMixtureProfile_pos d hh_int hh_pos
  have hg_deriv : ∀ t ∈ Ici (1 : ℝ),
      HasDerivAt g (p * t ^ (p - 1) * f t + t ^ p * deriv f t) t := fun t ht ↦
    (Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans_le ht).ne')).mul
      (hasDerivAt_varianceMixtureProfile d hh_int t).differentiableAt.hasDerivAt
  have hg_mono : MonotoneOn g (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht; rw [interior_Ici] at ht
    have ht_pos : 0 < t := zero_lt_one.trans ht
    rw [(hg_deriv t ht.le).deriv]
    have hr_lt := h_all t ht_pos
    rw [varianceMixtureShrinkageFun_def, div_lt_iff₀ (hf_pos t)] at hr_lt
    have hpow_split : t ^ p = t ^ (p - 1) * t := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add ht_pos, Real.rpow_one]
    calc (0 : ℝ) ≤ t ^ (p - 1) * (p * f t + t * deriv f t) :=
          mul_nonneg (Real.rpow_nonneg ht_pos.le _) (by simp only [p]; linarith)
      _ = p * t ^ (p - 1) * f t + t ^ p * deriv f t := by rw [hpow_split]; ring
  have hf_lower : ∀ t ≥ (1 : ℝ), f 1 / t ≤ t ^ ((d : ℝ) / 2 - 1) * f t := fun t ht ↦ by
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hg_le := hg_mono (le_rfl : (1 : ℝ) ∈ Ici 1) ht ht
    simp only [g, Real.one_rpow, one_mul] at hg_le
    rw [div_le_iff₀ ht_pos, show (d : ℝ) / 2 - 1 = p by simp only [p]; ring]
    exact hg_le.trans (le_mul_of_one_le_right
      (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (hf_pos t).le) ht)
  have hfin := radial_lintegral_varianceMixtureProfile_lt_top (by omega : 1 ≤ d) hh_int hh_pos
  set M : ℝ := (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((d : ℝ) / 2 - 1) * f t)).toReal
  let T : ℝ := Real.exp ((M + 1) / f 1)
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hT_gt : 1 < T := Real.one_lt_exp_iff.mpr (div_pos (by linarith) (hf_pos 1))
  have hint_inv : IntervalIntegrable (fun t : ℝ ↦ f 1 / t) volume 1 T :=
    ContinuousOn.intervalIntegrable (uIcc_of_le hT_gt.le ▸ continuousOn_const.div continuousOn_id
      fun t (ht : t ∈ Icc 1 T) ↦ (zero_lt_one.trans_le ht.1).ne')
  have hlog_int : ∫ t in (1 : ℝ)..T, f 1 / t = M + 1 := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul,
      integral_inv_of_pos zero_lt_one (zero_lt_one.trans hT_gt), div_one]
    simp only [T, Real.log_exp]; field_simp [(hf_pos 1).ne']
  have hint_rad : IntervalIntegrable (fun t ↦ t ^ ((d : ℝ) / 2 - 1) * f t) volume 1 T :=
    ContinuousOn.intervalIntegrable (uIcc_of_le hT_gt.le ▸
      (continuousOn_id.rpow_const fun t (ht : t ∈ Icc 1 T) ↦
        Or.inl (zero_lt_one.trans_le ht.1).ne').mul
        (contDiff_varianceMixtureProfile d hh_int).continuous.continuousOn)
  have hle_int : M + 1 ≤ ∫ t in (1 : ℝ)..T, t ^ ((d : ℝ) / 2 - 1) * f t :=
    hlog_int ▸ intervalIntegral.integral_mono_on hT_gt.le hint_inv hint_rad fun t ht ↦
      hf_lower t ht.1
  have hle_M : ∫ t in (1 : ℝ)..T, t ^ ((d : ℝ) / 2 - 1) * f t ≤ M := by
    rw [intervalIntegral.integral_of_le hT_gt.le]
    have hioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT_gt.le).mp hint_rad
    have hnn_ioc : 0 ≤ᵐ[volume.restrict (Ioc 1 T)] fun t ↦ t ^ ((d : ℝ) / 2 - 1) * f t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht.1).le _) (hf_pos t).le
    have hlt_le : ENNReal.ofReal (∫ t in Ioc 1 T, t ^ ((d : ℝ) / 2 - 1) * f t) ≤
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((d : ℝ) / 2 - 1) * f t) := by
      rw [ofReal_integral_eq_lintegral_ofReal hioc hnn_ioc]
      exact lintegral_mono' (Measure.restrict_mono (fun t (ht : t ∈ Ioc 1 T) ↦
        zero_lt_one.trans ht.1) le_rfl) le_rfl
    exact ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_ioc) ▸ ENNReal.toReal_mono hfin.ne hlt_le
  linarith

/-- Lower bound `d - 2 ≤ varianceMixtureThreshold d h` for `d ≥ 3`
(since `r(t) ≤ t` on `[0, ∞)`). -/
theorem sub_two_le_varianceMixtureThreshold {d : ℕ} (hd : 3 ≤ d) {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hh_pos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < h l) :
    (d : ℝ) - 2 ≤ varianceMixtureThreshold d h := by
  rw [varianceMixtureThreshold_def]
  refine le_csInf (exists_pos_le_varianceMixtureShrinkageFun hd hh_int hh_pos) ?_
  rintro t ⟨ht_pos, ht_ge⟩
  exact ht_ge.trans (varianceMixtureShrinkageFun_nonneg_and_le_self d hh_int hh_pos ht_pos.le).2

/-- Strict positivity `0 < varianceMixtureThreshold d h` in dimension `d ≥ 3`. -/
theorem varianceMixtureThreshold_pos {d : ℕ} (hd : 3 ≤ d) {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hh_pos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < h l) :
    0 < varianceMixtureThreshold d h := by
  have hd_cast : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  linarith [sub_two_le_varianceMixtureThreshold hd hh_int hh_pos]

/-- By continuity of `r` and `r(0) = 0 < d - 2`, the shrinkage function attains `d - 2` exactly
at the threshold `varianceMixtureThreshold d h` when `d ≥ 3`. -/
theorem varianceMixtureShrinkageFun_threshold {d : ℕ} (hd : 3 ≤ d) {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hh_pos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < h l) :
    varianceMixtureShrinkageFun d h (varianceMixtureThreshold d h) = (d : ℝ) - 2 := by
  set S := {t : ℝ | 0 < t ∧ (d : ℝ) - 2 ≤ varianceMixtureShrinkageFun d h t}
  set t_star := varianceMixtureThreshold d h
  have hS_ne : S.Nonempty := exists_pos_le_varianceMixtureShrinkageFun hd hh_int hh_pos
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.le⟩
  have ht_pos : 0 < t_star := varianceMixtureThreshold_pos hd hh_int hh_pos
  have hr_cont := (contDiff_varianceMixtureShrinkageFun d hh_int hh_pos).continuous
  refine le_antisymm ?_ ?_
  · by_contra hgt; push Not at hgt
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hr_cont) t_star hgt
    set δ := min (ε / 2) (t_star / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos ht_pos)
    have ht' : t_star - δ ∈ S := by
      refine ⟨by linarith [min_le_right (ε / 2) (t_star / 2)], le_of_lt (hball ?_)⟩
      rw [Metric.mem_ball, Real.dist_eq, show t_star - δ - t_star = -δ by ring,
        abs_neg, abs_of_pos hδ_pos]; linarith [min_le_left (ε / 2) (t_star / 2)]
    have hle' : t_star ≤ t_star - δ := csInf_le hS_bdd ht'; linarith
  · by_contra hlt; push Not at hlt
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hr_cont continuous_const) t_star hlt
    obtain ⟨t, htS, ht_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right t_star hε)
    have ht_ge : t_star ≤ t := csInf_le hS_bdd htS
    have hmem : t ∈ Metric.ball t_star ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_ge)]; linarith
    exact (not_le_of_gt (hball hmem)) htS.2

/-- For every `t ∈ [0, varianceMixtureThreshold d h]`, `varianceMixtureShrinkageFun d h t ≤ d - 2`
(holds unconditionally without monotonicity of `r`, since `r(0) = 0 < d - 2` and any `t ∈ (0, t_⋆)`
lies strictly below `inf {s > 0 : r(s) ≥ d - 2}`). -/
theorem varianceMixtureShrinkageFun_le_sub_two_of_le_threshold {d : ℕ} (hd : 3 ≤ d) {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hh_pos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < h l)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ varianceMixtureThreshold d h) :
    varianceMixtureShrinkageFun d h t ≤ (d : ℝ) - 2 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [varianceMixtureShrinkageFun_zero]
    have hd_cast : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith
  · rcases eq_or_lt_of_le ht with rfl | ht_lt
    · exact (varianceMixtureShrinkageFun_threshold hd hh_int hh_pos).le
    · by_contra hgt; push Not at hgt
      have hle : varianceMixtureThreshold d h ≤ t :=
        csInf_le ⟨0, fun s (hs : s ∈ {s : ℝ | 0 < s ∧
          (d : ℝ) - 2 ≤ varianceMixtureShrinkageFun d h s}) ↦ hs.1.le⟩ ⟨ht_pos, hgt.le⟩
      linarith

end Papers.arxiv_2607_23717
