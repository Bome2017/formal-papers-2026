module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor N. Wolf, Jay W. McMahon,
   "Approximate Relative Entropy Constraints for Nonlinear Covariance Steering Under
   Distribution Ambiguity", arXiv:2607.16914 (v1), https://arxiv.org/abs/2607.16914v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Moments.Covariance

/-!
# Variational Relative Entropy Bounds for Chance Constraints and Mean Squared Error

This module formalizes Section 3.1 ("Constraining Expected Quantities Under Distribution
Ambiguity") of Trevor N. Wolf and Jay W. McMahon, *Approximate Relative Entropy Constraints
for Nonlinear Covariance Steering Under Distribution Ambiguity* (`arXiv:2607.16914v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_16914.donskerVaradhan_upper_bound`: risk-sensitive exponential-moment
  upper bound on `∫ x, g x ∂π` in terms of `klDiv π πHat` and the surrogate exponential moment.
* `Papers.arxiv_2607_16914.gibbsTiltProbabilityMeasure` and
  `Papers.arxiv_2607_16914.donskerVaradhan_eq_iSup`: Gibbs exponential tilting of a
  surrogate probability measure and the Donsker–Varadhan variational representation.
* `Papers.arxiv_2607_16914.chanceConstraint_compl_le_iff`,
  `Papers.arxiv_2607_16914.chanceConstraint_kl_upper_bound`,
  `Papers.arxiv_2607_16914.gaussian_halfspace_prob_eq_cdf`, and
  `Papers.arxiv_2607_16914.gaussian_halfspace_risk_upper_bound`: relative-entropy upper
  bounds on failure probabilities and specialization to Gaussian half-spaces.
* `Papers.arxiv_2607_16914.existsUnique_riskUpperBound_minimizer`,
  `Papers.arxiv_2607_16914.riskUpperBound_minimizer_tendsto_zero`, and
  `Papers.arxiv_2607_16914.tendsto_riskUpperBound_minimizer`: existence, uniqueness, and
  zero-entropy limit of the optimal risk-sensitivity parameter.
* `Papers.arxiv_2607_16914.mse_kl_upper_bound`,
  `Papers.arxiv_2607_16914.gaussian_mse_upper_bound`,
  `Papers.arxiv_2607_16914.existsUnique_mseUpperBound_minimizer`,
  `Papers.arxiv_2607_16914.mseUpperBound_minimizer_tendsto_zero`,
  `Papers.arxiv_2607_16914.tendsto_mseUpperBound_minimizer`, and
  `Papers.arxiv_2607_16914.gaussian_surrogate_mse_eq_trace`: relative-entropy upper bound on
  mean squared error, Gaussian log-determinant formula, unique optimal parameter, and
  zero-entropy trace limit.
* `Papers.arxiv_2607_16914.klDiv_multivariateGaussian` and
  `Papers.arxiv_2607_16914.exists_nontrivial_gaussian_kl_risk_and_mse_witness`: closed-form
  relative entropy between nondegenerate multivariate Gaussians and a joint non-vacuity
  witness on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* `eqn:DV_formula` (`methods.tex`, lines 10–22): `donskerVaradhan_eq_iSup` and
  `donskerVaradhan_eq_iSup_subtype`.
* `eqn:general_upper_bound` (`methods.tex`, lines 30–34): `donskerVaradhan_upper_bound`.
* `eqn:upper_bound_risk` (`methods.tex`, lines 48–123): `chanceConstraint_compl_le_iff`,
  `chanceConstraint_kl_upper_bound`, `gaussian_halfspace_prob_eq_cdf`, and
  `gaussian_halfspace_risk_upper_bound`.
* `eqn:gaussian_risk` (`methods.tex`, lines 125–150): `existsUnique_riskUpperBound_minimizer`,
  `riskUpperBound_minimizer_tendsto_zero`, and `tendsto_riskUpperBound_minimizer`.
* `eqn:MSE_general_ub` (`methods.tex`, lines 156–166): `mse_kl_upper_bound`.
* `eqn:MSE_upper_bound` (`methods.tex`, lines 168–190): `gaussian_mse_upper_bound`,
  `existsUnique_mseUpperBound_minimizer`, `mseUpperBound_minimizer_tendsto_zero`,
  `tendsto_mseUpperBound_minimizer`, and `gaussian_surrogate_mse_eq_trace`.

## Formalization Notes

* `methods.tex`, lines 49–55: prints the strict complement inequality
  `\mathbb{P}[\boldsymbol{x}_t \notin \mathcal{S}_t] < \epsilon` in place of `\le \epsilon`;
  see `README.md#formalization-notes` (Item 6),
  `erratum_chanceConstraint_strict_ineq_counterexample` (`ErrataWitnesses.lean`), and the repaired
  equivalence `chanceConstraint_compl_le_iff` below.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Topology ENNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2607_16914

/-! ### Donsker–Varadhan Variational Formula and Risk-Sensitive Upper Bound -/

private lemma integrable_exp_mul_of_bounded {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {g : α → ℝ} (hg : Measurable g)
    (hbdd : ∃ C, ∀ x, |g x| ≤ C) (lam : ℝ) :
    Integrable (fun x ↦ Real.exp (lam * g x)) μ := by
  have ⟨C, hC⟩ := hbdd
  refine Integrable.of_bound (hg.const_mul lam).exp.aestronglyMeasurable
    (Real.exp (|lam| * C)) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans
    ((abs_mul lam (g x)).trans_le (mul_le_mul_of_nonneg_left (hC x) (abs_nonneg lam))))

/-- Risk-sensitive exponential-moment upper bound on the expectation of an observable `g` under a
probability measure `π` in terms of a surrogate probability measure `πHat` and `klDiv π πHat`. -/
theorem donskerVaradhan_upper_bound {α : Type*} [MeasurableSpace α]
    (π πHat : ProbabilityMeasure α) {lam : ℝ} (hlam : 0 < lam) (g : α → ℝ)
    (hg : Integrable g π) (hexp : Integrable (fun x ↦ Real.exp (lam * g x)) πHat)
    (hkl : klDiv (π : Measure α) πHat ≠ ⊤) :
    ∫ x, g x ∂π ≤
      lam⁻¹ * (Real.log (∫ x, Real.exp (lam * g x) ∂πHat) +
        (klDiv (π : Measure α) πHat).toReal) := by
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    (μ := (π : Measure α)) (ν := (πHat : Measure α)) (hg.const_mul lam) hexp
  rw [ENNReal.ofReal_le_iff_le_toReal hkl, integral_const_mul] at hdv
  rw [le_inv_mul_iff₀ hlam]
  linarith

/-- The Gibbs exponentially tilted probability measure `Z⁻¹ exp (lam * g) πHat` associated with
a bounded measurable observable `g`, inverse temperature `lam`, and reference probability measure
`πHat`. -/
def gibbsTiltProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (πHat : ProbabilityMeasure α) (g : α → ℝ) (hg : Measurable g)
    (hbdd : ∃ C, ∀ x, |g x| ≤ C) (lam : ℝ) : ProbabilityMeasure α :=
  ⟨(πHat : Measure α).tilted (fun x ↦ lam * g x), by
    have ⟨C, hC⟩ := hbdd
    refine isProbabilityMeasure_tilted (Integrable.of_bound
      (hg.const_mul lam).exp.aestronglyMeasurable (Real.exp (|lam| * C)) (ae_of_all _ fun x ↦ ?_))
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans
      ((abs_mul lam (g x)).trans_le (mul_le_mul_of_nonneg_left (hC x) (abs_nonneg lam))))⟩

@[simp]
theorem coe_gibbsTiltProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (πHat : ProbabilityMeasure α) (g : α → ℝ) (hg : Measurable g)
    (hbdd : ∃ C, ∀ x, |g x| ≤ C) (lam : ℝ) :
    (gibbsTiltProbabilityMeasure πHat g hg hbdd lam : Measure α) =
      (πHat : Measure α).tilted (fun x ↦ lam * g x) :=
  rfl

private lemma klDiv_gibbsTilt_aux {α : Type*} [MeasurableSpace α]
    (πHat : ProbabilityMeasure α) (g : α → ℝ) (hg : Measurable g)
    (hbdd : ∃ C, ∀ x, |g x| ≤ C) (lam : ℝ) :
    klDiv (gibbsTiltProbabilityMeasure πHat g hg hbdd lam : Measure α) πHat =
      ENNReal.ofReal (lam * ∫ x, g x ∂(gibbsTiltProbabilityMeasure πHat g hg hbdd lam) -
        Real.log (∫ x, Real.exp (lam * g x) ∂πHat)) ∧
      0 ≤ lam * ∫ x, g x ∂(gibbsTiltProbabilityMeasure πHat g hg hbdd lam) -
        Real.log (∫ x, Real.exp (lam * g x) ∂πHat) := by
  let μHat : Measure α := πHat
  let μTilt : Measure α := gibbsTiltProbabilityMeasure πHat g hg hbdd lam
  let f : α → ℝ := fun x ↦ lam * g x
  have hexp : Integrable (fun x ↦ Real.exp (f x)) μHat :=
    integrable_exp_mul_of_bounded μHat hg hbdd lam
  have hZ : 0 < ∫ x, Real.exp (f x) ∂μHat := integral_exp_pos hexp
  have hac : μTilt ≪ μHat := tilted_absolutelyContinuous μHat f
  have hrn : μTilt.rnDeriv μHat =ᵐ[μHat]
      fun x ↦ ENNReal.ofReal (Real.exp (f x) / ∫ z, Real.exp (f z) ∂μHat) :=
    rnDeriv_tilted_left_self (μ := μHat) (hg.const_mul lam).aemeasurable
  have hllr : llr μTilt μHat =ᵐ[μTilt]
      fun x ↦ f x - Real.log (∫ z, Real.exp (f z) ∂μHat) := by
    filter_upwards [hac.ae_le hrn] with x hx
    change Real.log (μTilt.rnDeriv μHat x).toReal = f x - Real.log (∫ z, Real.exp (f z) ∂μHat)
    rw [hx, ENNReal.toReal_ofReal (by positivity),
      Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  have ⟨C, hC⟩ := hbdd
  have hgTilt : Integrable g μTilt :=
    Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)
  have hint : Integrable (llr μTilt μHat) μTilt :=
    (integrable_congr hllr).2 ((hgTilt.const_mul lam).sub (integrable_const _))
  have : IsProbabilityMeasure μTilt := isProbabilityMeasure_tilted hexp
  have hint_eq : ∫ x, llr μTilt μHat x ∂μTilt =
      lam * ∫ x, g x ∂μTilt - Real.log (∫ x, Real.exp (f x) ∂μHat) := by
    rw [integral_congr_ae hllr, integral_sub (hgTilt.const_mul lam) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hnonneg : 0 ≤ lam * ∫ x, g x ∂μTilt - Real.log (∫ x, Real.exp (lam * g x) ∂μHat) := by
    have h0 := integral_llr_add_sub_measure_univ_nonneg hac hint
    rwa [hint_eq, probReal_univ, probReal_univ, add_sub_cancel_right] at h0
  refine ⟨?_, hnonneg⟩
  rw [klDiv_of_ac_of_integrable hac hint, hint_eq, probReal_univ, probReal_univ,
    add_sub_cancel_right]

/-- Exact relative entropy of the Gibbs exponentially tilted probability measure with respect to
its reference probability measure `πHat`. -/
theorem klDiv_gibbsTiltProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (πHat : ProbabilityMeasure α) (g : α → ℝ) (hg : Measurable g)
    (hbdd : ∃ C, ∀ x, |g x| ≤ C) (lam : ℝ) :
    klDiv (gibbsTiltProbabilityMeasure πHat g hg hbdd lam : Measure α) πHat =
      ENNReal.ofReal (lam * ∫ x, g x ∂(gibbsTiltProbabilityMeasure πHat g hg hbdd lam) -
        Real.log (∫ x, Real.exp (lam * g x) ∂πHat)) :=
  (klDiv_gibbsTilt_aux πHat g hg hbdd lam).1

/-- The Gibbs exponentially tilted probability measure has finite relative entropy with respect
to `πHat`. -/
theorem klDiv_gibbsTiltProbabilityMeasure_ne_top {α : Type*} [MeasurableSpace α]
    (πHat : ProbabilityMeasure α) (g : α → ℝ) (hg : Measurable g)
    (hbdd : ∃ C, ∀ x, |g x| ≤ C) (lam : ℝ) :
    klDiv (gibbsTiltProbabilityMeasure πHat g hg hbdd lam : Measure α) πHat ≠ ⊤ := by
  rw [klDiv_gibbsTiltProbabilityMeasure]
  exact ENNReal.ofReal_ne_top

/-- Real-valued relative entropy of the Gibbs exponentially tilted probability measure with
respect to `πHat`. -/
theorem toReal_klDiv_gibbsTiltProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (πHat : ProbabilityMeasure α) (g : α → ℝ) (hg : Measurable g)
    (hbdd : ∃ C, ∀ x, |g x| ≤ C) (lam : ℝ) :
    (klDiv (gibbsTiltProbabilityMeasure πHat g hg hbdd lam : Measure α) πHat).toReal =
      lam * ∫ x, g x ∂(gibbsTiltProbabilityMeasure πHat g hg hbdd lam) -
        Real.log (∫ x, Real.exp (lam * g x) ∂πHat) := by
  have ⟨hkl, hnonneg⟩ := klDiv_gibbsTilt_aux πHat g hg hbdd lam
  rw [hkl, ENNReal.toReal_ofReal hnonneg]

private lemma variational_obj_le {α : Type*} [MeasurableSpace α]
    (πHat : ProbabilityMeasure α) {g : α → ℝ} (hg : Measurable g)
    (hbdd : ∃ C, ∀ x, |g x| ≤ C) {lam : ℝ} (hlam : 0 < lam)
    (π : ProbabilityMeasure α) (hkl : klDiv (π : Measure α) πHat ≠ ⊤) :
    -lam⁻¹ * (klDiv (π : Measure α) πHat).toReal + ∫ x, g x ∂π ≤
      lam⁻¹ * Real.log (∫ x, Real.exp (lam * g x) ∂πHat) := by
  have ⟨C, hC⟩ := hbdd
  have hgπ : Integrable g π := Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)
  have hexp := integrable_exp_mul_of_bounded (πHat : Measure α) hg hbdd lam
  have hub := donskerVaradhan_upper_bound π πHat hlam g hgπ hexp hkl
  linarith

private lemma variational_obj_gibbsTilt {α : Type*} [MeasurableSpace α]
    (πHat : ProbabilityMeasure α) (g : α → ℝ) (hg : Measurable g)
    (hbdd : ∃ C, ∀ x, |g x| ≤ C) {lam : ℝ} (hlam : 0 < lam) :
    -lam⁻¹ * (klDiv (gibbsTiltProbabilityMeasure πHat g hg hbdd lam : Measure α) πHat).toReal +
        ∫ x, g x ∂(gibbsTiltProbabilityMeasure πHat g hg hbdd lam) =
      lam⁻¹ * Real.log (∫ x, Real.exp (lam * g x) ∂πHat) := by
  rw [toReal_klDiv_gibbsTiltProbabilityMeasure]
  have hne : lam ≠ 0 := hlam.ne'
  field_simp
  ring

/-- The Donsker–Varadhan variational representation over all probability measures on `α`:
the scaled cumulant generating function equals the `EReal` supremum of
`-lam⁻¹ * klDiv π πHat + ∫ g dπ`. -/
theorem donskerVaradhan_eq_iSup {α : Type*} [MeasurableSpace α]
    (πHat : ProbabilityMeasure α) {lam : ℝ} (hlam : 0 < lam) (g : α → ℝ)
    (hg : Measurable g) (hbdd : ∃ C, ∀ x, |g x| ≤ C) :
    ⨆ π : ProbabilityMeasure α,
        (-((lam⁻¹ : ℝ) : EReal) * (klDiv (π : Measure α) πHat : EReal) +
          ((∫ x, g x ∂π : ℝ) : EReal)) =
      ((lam⁻¹ * Real.log (∫ x, Real.exp (lam * g x) ∂πHat) : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun π ↦ ?_) ?_
  · by_cases hkl : klDiv (π : Measure α) πHat = ⊤
    · rw [hkl, EReal.coe_ennreal_top, ← EReal.coe_neg,
        EReal.coe_mul_top_of_neg (neg_lt_zero.2 (inv_pos.2 hlam)), EReal.bot_add]
      exact bot_le
    · rw [← EReal.coe_ennreal_toReal hkl, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      exact variational_obj_le πHat hg hbdd hlam π hkl
  · let πTilt := gibbsTiltProbabilityMeasure πHat g hg hbdd lam
    refine le_trans ?_ (le_iSup _ πTilt)
    have hkl := klDiv_gibbsTiltProbabilityMeasure_ne_top πHat g hg hbdd lam
    rw [← EReal.coe_ennreal_toReal hkl, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    exact (variational_obj_gibbsTilt πHat g hg hbdd hlam).ge

/-- The Donsker–Varadhan variational representation over probability measures with finite relative
entropy with respect to `πHat`. -/
theorem donskerVaradhan_eq_iSup_subtype {α : Type*} [MeasurableSpace α]
    (πHat : ProbabilityMeasure α) {lam : ℝ} (hlam : 0 < lam) (g : α → ℝ)
    (hg : Measurable g) (hbdd : ∃ C, ∀ x, |g x| ≤ C) :
    ⨆ π : {π : ProbabilityMeasure α // klDiv (π.1 : Measure α) πHat ≠ ⊤},
        (-lam⁻¹ * (klDiv (π.1 : Measure α) πHat).toReal + ∫ x, g x ∂π.1) =
      lam⁻¹ * Real.log (∫ x, Real.exp (lam * g x) ∂πHat) := by
  have hne : Nonempty {π : ProbabilityMeasure α // klDiv (π.1 : Measure α) πHat ≠ ⊤} :=
    ⟨⟨πHat, by simp⟩⟩
  have hbddAbove : BddAbove (Set.range fun
      π : {π : ProbabilityMeasure α // klDiv (π.1 : Measure α) πHat ≠ ⊤} ↦
      -lam⁻¹ * (klDiv (π.1 : Measure α) πHat).toReal + ∫ x, g x ∂π.1) :=
    ⟨_, Set.forall_mem_range.2 fun π ↦ variational_obj_le πHat hg hbdd hlam π.1 π.2⟩
  refine le_antisymm
    (ciSup_le fun π ↦ variational_obj_le πHat hg hbdd hlam π.1 π.2) ?_
  let πTilt : {π : ProbabilityMeasure α // klDiv (π.1 : Measure α) πHat ≠ ⊤} :=
    ⟨gibbsTiltProbabilityMeasure πHat g hg hbdd lam,
      klDiv_gibbsTiltProbabilityMeasure_ne_top πHat g hg hbdd lam⟩
  exact (variational_obj_gibbsTilt πHat g hg hbdd hlam).ge.trans (le_ciSup hbddAbove πTilt)

/-! ### Generic Quotient-Minimizer Calculus Helpers -/

private lemma hasDerivAt_div_add_of_mem {D : Set ℝ} {f φ φ' : ℝ → ℝ} {R x : ℝ}
    (hU_pos : ∀ y ∈ interior D, 0 < y) (hderiv : ∀ y ∈ interior D, HasDerivAt φ (φ' y) y)
    (heq : ∀ y ∈ interior D, f y = (φ y + R) / y) (hx : x ∈ interior D) :
    HasDerivAt f (((x * φ' x - φ x) - R) / x ^ 2) x := by
  have hx0 : 0 < x := hU_pos x hx
  have h1 : HasDerivAt (fun y ↦ (φ y + R) / y) ((φ' x * x - (φ x + R) * 1) / x ^ 2) x :=
    ((hderiv x hx).add_const R).div (hasDerivAt_id x) hx0.ne'
  refine (h1.congr_of_eventuallyEq
    (eventually_of_mem (isOpen_interior.mem_nhds hx) heq)).congr_deriv ?_
  ring

private lemma existsUnique_minOn_of_num_eq {D : Set ℝ} (hD_conv : Convex ℝ D)
    {f φ φ' : ℝ → ℝ} {R lamStar : ℝ}
    (hU_pos : ∀ y ∈ interior D, 0 < y) (hderiv : ∀ y ∈ interior D, HasDerivAt φ (φ' y) y)
    (hmono : StrictMonoOn (fun y ↦ y * φ' y - φ y) D)
    (heq : ∀ y ∈ interior D, f y = (φ y + R) / y)
    (hlamStar : lamStar ∈ interior D) (hnum : lamStar * φ' lamStar - φ lamStar = R) :
    IsMinOn f (interior D) lamStar ∧
      ∀ y ∈ interior D, IsMinOn f (interior D) y → y = lamStar := by
  let num : ℝ → ℝ := fun y ↦ y * φ' y - φ y
  let D1 : Set ℝ := interior D ∩ Set.Iic lamStar
  let D2 : Set ℝ := interior D ∩ Set.Ici lamStar
  have hanti : StrictAntiOn f D1 := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (hD_conv.interior.inter (convex_Iic lamStar))
      (fun x hx ↦
        (hasDerivAt_div_add_of_mem hU_pos hderiv heq hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_div_add_of_mem hU_pos hderiv
        heq (interior_subset hx).1).hasDerivWithinAt)
      fun x hx ↦ ?_
    rw [interior_inter, interior_interior, interior_Iic] at hx
    have hlt : num x < num lamStar := hmono (interior_subset hx.1) (interior_subset hlamStar) hx.2
    rw [show num lamStar = R from hnum] at hlt
    exact div_neg_of_neg_of_pos (sub_neg.2 hlt) (sq_pos_of_pos (hU_pos x hx.1))
  have hsmono : StrictMonoOn f D2 := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (hD_conv.interior.inter (convex_Ici lamStar))
      (fun x hx ↦
        (hasDerivAt_div_add_of_mem hU_pos hderiv heq hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_div_add_of_mem hU_pos hderiv
        heq (interior_subset hx).1).hasDerivWithinAt)
      fun x hx ↦ ?_
    rw [interior_inter, interior_interior, interior_Ici] at hx
    have hlt : num lamStar < num x := hmono (interior_subset hlamStar) (interior_subset hx.1) hx.2
    rw [show num lamStar = R from hnum] at hlt
    exact div_pos (sub_pos.2 hlt) (sq_pos_of_pos (hU_pos x hx.1))
  have hstrict : ∀ x ∈ interior D, x ≠ lamStar → f lamStar < f x := by
    intro x hx hne
    rcases lt_trichotomy x lamStar with hlt | rfl | hgt
    · exact hanti ⟨hx, hlt.le⟩ ⟨hlamStar, le_rfl⟩ hlt
    · exact absurd rfl hne
    · exact hsmono ⟨hlamStar, le_rfl⟩ ⟨hx, hgt.le⟩ hgt
  refine ⟨fun x hx ↦ ?_, fun y hy hy_min ↦ ?_⟩
  · by_cases hxy : x = lamStar
    · subst hxy; exact le_rfl
    · exact (hstrict x hx hxy).le
  · by_contra hne
    have h1 := hstrict y hy hne
    have h2 : f y ≤ f lamStar := hy_min hlamStar
    linarith

private lemma num_eq_of_isMinOn {D : Set ℝ} {f φ φ' : ℝ → ℝ} {R lam : ℝ}
    (hU_pos : ∀ y ∈ interior D, 0 < y) (hderiv : ∀ y ∈ interior D, HasDerivAt φ (φ' y) y)
    (heq : ∀ y ∈ interior D, f y = (φ y + R) / y)
    (hlam : lam ∈ interior D) (hmin : IsMinOn f (interior D) lam) :
    lam * φ' lam - φ lam = R := by
  have hloc : IsLocalMin f lam := hmin.isLocalMin (isOpen_interior.mem_nhds hlam)
  have hd := hloc.deriv_eq_zero
  rw [(hasDerivAt_div_add_of_mem hU_pos hderiv heq hlam).deriv, div_eq_zero_iff] at hd
  rcases hd with hnum | hden
  · exact sub_eq_zero.1 hnum
  · exact absurd hden (sq_pos_of_pos (hU_pos lam hlam)).ne'

private lemma tendsto_zero_and_limit_of_minOn {D : Set ℝ} (h0D : (0 : ℝ) ∈ D)
    (hU_pos : ∀ y ∈ interior D, 0 < y) {φ φ' : ℝ → ℝ} (hφ0 : φ 0 = 0)
    (hderiv : ∀ y ∈ interior D, HasDerivAt φ (φ' y) y)
    (hmono : StrictMonoOn (fun y ↦ y * φ' y - φ y) D) (hcont : ContinuousAt φ' 0)
    (hsmall : ∀ ε > 0, ∃ delta ∈ interior D, delta < ε)
    {Rmax : ℝ} (hRmax : 0 < Rmax) (f : ℝ → ℝ → ℝ)
    (heq : ∀ R y, y ∈ interior D → f R y = (φ y + R) / y)
    (lamStar : ℝ → ℝ)
    (hmin : ∀ R, 0 < R → R < Rmax →
      lamStar R ∈ interior D ∧ IsMinOn (f R) (interior D) (lamStar R)) :
    Tendsto lamStar (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun R ↦ f R (lamStar R)) (𝓝[>] 0) (𝓝 (φ' 0)) := by
  let num : ℝ → ℝ := fun y ↦ y * φ' y - φ y
  have ht0 : Tendsto lamStar (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨delta, hdelta_in, hdelta_lt⟩ := hsmall ε hε
    have hdelta_pos : 0 < delta := hU_pos delta hdelta_in
    have hnum_pos : 0 < num delta := by
      have h0 : num 0 = 0 := by simp [num, hφ0]
      exact h0 ▸ hmono h0D (interior_subset hdelta_in) hdelta_pos
    refine ⟨min (num delta) Rmax, lt_min hnum_pos hRmax, fun R hR_pos hR_dist ↦ ?_⟩
    rw [Set.mem_Ioi] at hR_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hR_pos] at hR_dist
    have hR1 : R < Rmax := lt_of_lt_of_le (by exact hR_dist) (min_le_right _ _)
    obtain ⟨hlam_in, hlam_min⟩ := hmin R hR_pos hR1
    have hnum_eq : num (lamStar R) = R := num_eq_of_isMinOn hU_pos hderiv (heq R) hlam_in hlam_min
    have hnum_lt : num (lamStar R) < num delta := by
      rw [hnum_eq]
      exact lt_of_lt_of_le hR_dist (min_le_left _ _)
    have hlam_lt : lamStar R < delta := by
      by_contra! hge
      have hle := hmono.monotoneOn (interior_subset hdelta_in) (interior_subset hlam_in) hge
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_pos (hU_pos _ hlam_in)]
    exact hlam_lt.trans hdelta_lt
  refine ⟨ht0, ?_⟩
  have hcomp : Tendsto (fun R ↦ φ' (lamStar R)) (𝓝[>] 0) (𝓝 (φ' 0)) := hcont.tendsto.comp ht0
  have hev : ∀ᶠ R in 𝓝[>] (0 : ℝ), f R (lamStar R) = φ' (lamStar R) := by
    filter_upwards [Ioo_mem_nhdsGT hRmax] with R hR
    obtain ⟨hlam_in, hlam_min⟩ := hmin R hR.1 hR.2
    have hnum_eq : lamStar R * φ' (lamStar R) - φ (lamStar R) = R :=
      num_eq_of_isMinOn hU_pos hderiv (heq R) hlam_in hlam_min
    rw [heq R (lamStar R) hlam_in]
    have hadd : φ (lamStar R) + R = lamStar R * φ' (lamStar R) := by linarith
    rw [hadd, mul_div_cancel_left₀ _ (hU_pos _ hlam_in).ne']
  exact hcomp.congr' (hev.mono fun _ h ↦ h.symm)

/-! ### Chance Constraint Upper Bound and Gaussian Half-Space Specialization -/

/-- Equivalence between upper-bounding the failure probability `(π : Measure α).real Sᶜ ≤ ε` and
lower-bounding the satisfaction probability `1 - ε ≤ (π : Measure α).real S`. -/
theorem chanceConstraint_compl_le_iff {α : Type*} [MeasurableSpace α]
    (π : ProbabilityMeasure α) {S : Set α} (hS : MeasurableSet S) (ε : ℝ) :
    (π : Measure α).real Sᶜ ≤ ε ↔ 1 - ε ≤ (π : Measure α).real S := by
  rw [probReal_compl_eq_one_sub hS]
  constructor <;> intro h <;> linarith

/-- General relative-entropy upper bound on the complement probability `(π : Measure α).real Sᶜ`
in terms of the surrogate probability `(πHat : Measure α).real S` and `klDiv π πHat`. -/
theorem chanceConstraint_kl_upper_bound {α : Type*} [MeasurableSpace α]
    (π πHat : ProbabilityMeasure α) {S : Set α} (hS : MeasurableSet S)
    {lam : ℝ} (hlam : 0 < lam) (hkl : klDiv (π : Measure α) πHat ≠ ⊤) :
    (π : Measure α).real Sᶜ ≤
      1 + lam⁻¹ * (Real.log (1 - (1 - Real.exp (-lam)) * (πHat : Measure α).real S) +
        (klDiv (π : Measure α) πHat).toReal) := by
  let g : α → ℝ := Sᶜ.indicator (fun _ ↦ 1)
  have hgMeas : Measurable g := measurable_const.indicator hS.compl
  have hgBdd : ∃ C, ∀ x, |g x| ≤ C :=
    ⟨1, fun x ↦ by by_cases hx : x ∈ Sᶜ <;> simp [g, hx]⟩
  have hgInt : Integrable g π := (integrable_const (1 : ℝ)).indicator hS.compl
  have hexpInt : Integrable (fun x ↦ Real.exp (lam * g x)) πHat :=
    integrable_exp_mul_of_bounded (πHat : Measure α) hgMeas hgBdd lam
  have hub := donskerVaradhan_upper_bound π πHat hlam g hgInt hexpInt hkl
  have hgPi : ∫ x, g x ∂π = (π : Measure α).real Sᶜ := by
    simp [g, integral_indicator_const _ hS.compl]
  have hexpEq : (fun x ↦ Real.exp (lam * g x)) =
      fun x ↦ Real.exp lam - (Real.exp lam - 1) * S.indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x
    by_cases hx : x ∈ S <;> simp [g, hx]
  have hexpHat : ∫ x, Real.exp (lam * g x) ∂πHat =
      Real.exp lam * (1 - (1 - Real.exp (-lam)) * (πHat : Measure α).real S) := by
    rw [hexpEq, integral_sub (integrable_const _)
      ((integrable_const (1 : ℝ)).indicator hS |>.const_mul _)]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      integral_indicator_const _ hS, smul_eq_mul, mul_one]
    have hexpMul : Real.exp lam * Real.exp (-lam) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination -(πHat : Measure α).real S * hexpMul
  have hpos : 0 < 1 - (1 - Real.exp (-lam)) * (πHat : Measure α).real S := by
    have hp1 : (πHat : Measure α).real S ≤ 1 := measureReal_le_one
    have hexp1 : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hlam.le)
    have hmul : (1 - Real.exp (-lam)) * (πHat : Measure α).real S ≤ (1 - Real.exp (-lam)) * 1 :=
      mul_le_mul_of_nonneg_left hp1 (sub_nonneg.2 hexp1)
    linarith [Real.exp_pos (-lam)]
  rw [hgPi, hexpHat, Real.log_mul (Real.exp_pos lam).ne' hpos.ne', Real.log_exp] at hub
  have hinv : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam.ne'
  linear_combination hub + hinv

/-- Half-space `{x : EuclideanSpace ℝ (Fin n) | ⟪a, x⟫ ≤ b}` in `ℝ^n`. -/
def gaussianHalfspace {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ⟪a, x⟫ ≤ b}

@[simp]
theorem mem_gaussianHalfspace_iff {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ gaussianHalfspace a b ↔ ⟪a, x⟫ ≤ b :=
  Iff.rfl

@[measurability]
theorem measurableSet_gaussianHalfspace {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    MeasurableSet (gaussianHalfspace a b) :=
  measurableSet_Iic.preimage
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪a, x⟫).measurable

/-- Exact probability of a half-space under a multivariate Gaussian `N(xStar, P)` in terms of
the standard normal cumulative distribution function. -/
theorem gaussian_halfspace_prob_eq_cdf {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosSemidef)
    (a : EuclideanSpace ℝ (Fin n)) (ha : 0 < ⟪a, P.toEuclideanLin a⟫) (b : ℝ) :
    (multivariateGaussian xStar P).real (gaussianHalfspace a b) =
      cdf (gaussianReal 0 1) ((b - ⟪a, xStar⟫) / √⟪a, P.toEuclideanLin a⟫) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪a, x⟫) := by fun_prop
  have hpre : gaussianHalfspace a b = (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪a, x⟫) ⁻¹' Set.Iic b :=
    rfl
  rw [hpre, ← map_measureReal_apply hmeas measurableSet_Iic,
    TauCeti.Probability.map_inner_multivariateGaussian xStar a hP, ← cdf_eq_real]
  have hv : (⟪a, P.toEuclideanLin a⟫).toNNReal ≠ 0 := (Real.toNNReal_pos.2 ha).ne'
  rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one ⟪a, xStar⟫ hv b,
    Real.coe_toNNReal _ ha.le]

/-- Risk-sensitivity upper bound objective as a function of surrogate satisfaction probability `p`,
relative entropy bound `R`, and positive risk-sensitivity parameter `lam`. -/
def riskUpperBound (p R lam : ℝ) : ℝ :=
  1 + lam⁻¹ * (Real.log (1 - (1 - Real.exp (-lam)) * p) + R)

@[simp]
theorem riskUpperBound_def (p R lam : ℝ) :
    riskUpperBound p R lam = 1 + lam⁻¹ * (Real.log (1 - (1 - Real.exp (-lam)) * p) + R) :=
  rfl

/-- Relative-entropy upper bound on the half-space violation probability under a Gaussian
surrogate `N(xStar, P)`. -/
theorem gaussian_halfspace_risk_upper_bound {n : ℕ}
    (π : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosSemidef) (a : EuclideanSpace ℝ (Fin n))
    (ha : 0 < ⟪a, P.toEuclideanLin a⟫) (b : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hkl : klDiv (π : Measure (EuclideanSpace ℝ (Fin n)))
      (multivariateGaussian xStar P) ≠ ⊤) :
    (π : Measure (EuclideanSpace ℝ (Fin n))).real (gaussianHalfspace a b)ᶜ ≤
      riskUpperBound
        (cdf (gaussianReal 0 1) ((b - ⟪a, xStar⟫) / √⟪a, P.toEuclideanLin a⟫))
        (klDiv (π : Measure (EuclideanSpace ℝ (Fin n)))
          (multivariateGaussian xStar P)).toReal lam := by
  let πHat : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
    ⟨multivariateGaussian xStar P, inferInstance⟩
  have hub := chanceConstraint_kl_upper_bound π πHat (measurableSet_gaussianHalfspace a b) hlam hkl
  simpa [πHat, riskUpperBound, gaussian_halfspace_prob_eq_cdf xStar P hP a ha b] using hub

private noncomputable def riskPhi0 (p lam : ℝ) : ℝ :=
  Real.log ((1 - p) * Real.exp lam + p)

private noncomputable def riskPhi0Deriv (p lam : ℝ) : ℝ :=
  ((1 - p) * Real.exp lam) / ((1 - p) * Real.exp lam + p)

private lemma risk_denom_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (lam : ℝ) :
    0 < (1 - p) * Real.exp lam + p := by
  have hq : 0 < 1 - p := sub_pos.2 hp1
  positivity

private lemma hasDerivAt_riskPhi0 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (lam : ℝ) :
    HasDerivAt (riskPhi0 p) (riskPhi0Deriv p lam) lam :=
  (((Real.hasDerivAt_exp lam).const_mul (1 - p)).add_const p).log
    (risk_denom_pos hp0 hp1 lam).ne'

private lemma hasDerivAt_riskNum0 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (lam : ℝ) :
    HasDerivAt (fun x ↦ x * riskPhi0Deriv p x - riskPhi0 p x)
      (lam * (p * (1 - p) * Real.exp lam / ((1 - p) * Real.exp lam + p) ^ 2)) lam := by
  have hu : HasDerivAt (fun x ↦ (1 - p) * Real.exp x) ((1 - p) * Real.exp lam) lam :=
    (Real.hasDerivAt_exp lam).const_mul (1 - p)
  have hv : HasDerivAt (fun x ↦ (1 - p) * Real.exp x + p) ((1 - p) * Real.exp lam) lam :=
    hu.add_const p
  have hd : HasDerivAt (riskPhi0Deriv p)
      (p * (1 - p) * Real.exp lam / ((1 - p) * Real.exp lam + p) ^ 2) lam := by
    convert hu.div hv (risk_denom_pos hp0 hp1 lam).ne' using 1
    · ext x; simp [riskPhi0Deriv]
    · ring
  convert ((hasDerivAt_id lam).mul hd).sub (hasDerivAt_riskPhi0 hp0 hp1 lam) using 1
  · ext x; rfl
  · simp only [id_eq]; ring

private lemma strictMonoOn_riskNum0 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictMonoOn (fun x ↦ x * riskPhi0Deriv p x - riskPhi0 p x) (Set.Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (fun x _ ↦ (hasDerivAt_riskNum0 hp0 hp1 x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hasDerivAt_riskNum0 hp0 hp1 x).hasDerivWithinAt) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx0 : 0 < x := hx
  have hq : 0 < 1 - p := sub_pos.2 hp1
  have hden : 0 < (1 - p) * Real.exp x + p := risk_denom_pos hp0 hp1 x
  positivity

private lemma riskUpperBound_eq_div {p R lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlam : lam ≠ 0) :
    riskUpperBound p R lam = (riskPhi0 p lam + R) / lam := by
  have hden : 0 < (1 - p) * Real.exp lam + p := risk_denom_pos hp0 hp1 lam
  have hexp : Real.exp (-lam) * Real.exp lam = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have heq : 1 - (1 - Real.exp (-lam)) * p =
      Real.exp (-lam) * ((1 - p) * Real.exp lam + p) := by
    calc
      1 - (1 - Real.exp (-lam)) * p = 1 - p + p * Real.exp (-lam) := by ring
      _ = (1 - p) * 1 + p * Real.exp (-lam) := by ring
      _ = (1 - p) * (Real.exp (-lam) * Real.exp lam) + p * Real.exp (-lam) := by rw [hexp]
      _ = Real.exp (-lam) * ((1 - p) * Real.exp lam + p) := by ring
  rw [riskUpperBound, riskPhi0, heq, Real.log_mul (Real.exp_pos (-lam)).ne' hden.ne',
    Real.log_exp]
  calc
    1 + lam⁻¹ * (-lam + Real.log ((1 - p) * Real.exp lam + p) + R)
        = (lam + (-lam + Real.log ((1 - p) * Real.exp lam + p) + R)) / lam := by field_simp
    _ = (Real.log ((1 - p) * Real.exp lam + p) + R) / lam := by ring

private lemma exists_riskNum0_gt {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hR1 : R < -Real.log (1 - p)) :
    ∃ lam1 : ℝ, 0 < lam1 ∧ R < lam1 * riskPhi0Deriv p lam1 - riskPhi0 p lam1 := by
  set q : ℝ := 1 - p
  have hq : 0 < q := sub_pos.2 hp1
  set delta : ℝ := -Real.log q - R
  have hdelta : 0 < delta := sub_pos.2 hR1
  set lam1 : ℝ := max 1 (4 * p / (q * delta) + 1)
  have hlam1_ge : 1 ≤ lam1 := le_max_left _ _
  have hlam1_pos : 0 < lam1 := lt_of_lt_of_le zero_lt_one hlam1_ge
  refine ⟨lam1, hlam1_pos, ?_⟩
  have hden : 0 < q * Real.exp lam1 + p := risk_denom_pos hp0 hp1 lam1
  have hexp_mul : Real.exp lam1 * Real.exp (-lam1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hlog_eq : Real.log (q * Real.exp lam1 + p) =
      Real.log q + lam1 + Real.log (1 + (p / q) * Real.exp (-lam1)) := by
    have hfac : q * Real.exp lam1 + p =
        q * Real.exp lam1 * (1 + (p / q) * Real.exp (-lam1)) := by
      have hqne : q ≠ 0 := hq.ne'
      calc
        q * Real.exp lam1 + p = q * Real.exp lam1 + p * (Real.exp lam1 * Real.exp (-lam1)) := by
          rw [hexp_mul, mul_one]
        _ = q * Real.exp lam1 * (1 + (p / q) * Real.exp (-lam1)) := by field_simp
    have h1 : 0 < q * Real.exp lam1 := by positivity
    have h2 : 0 < 1 + (p / q) * Real.exp (-lam1) := by positivity
    rw [hfac, Real.log_mul h1.ne' h2.ne', Real.log_mul hq.ne' (Real.exp_pos lam1).ne',
      Real.log_exp]
  have hlog_le : Real.log (1 + (p / q) * Real.exp (-lam1)) ≤ (p / q) * Real.exp (-lam1) := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (p / q) * Real.exp (-lam1))
    linarith
  have hderiv_ge : lam1 - (p / q) * lam1 * Real.exp (-lam1) ≤
      lam1 * riskPhi0Deriv p lam1 := by
    have hsub : 1 - riskPhi0Deriv p lam1 = p / (q * Real.exp lam1 + p) := by
      rw [riskPhi0Deriv]
      change 1 - (q * Real.exp lam1) / (q * Real.exp lam1 + p) = p / (q * Real.exp lam1 + p)
      rw [one_sub_div hden.ne']
      ring
    have hle1 : p / (q * Real.exp lam1 + p) ≤ p / (q * Real.exp lam1) :=
      div_le_div_of_nonneg_left hp0.le (by positivity) (by linarith)
    have hle2 : p / (q * Real.exp lam1) = (p / q) * Real.exp (-lam1) := by
      rw [Real.exp_neg, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      ring
    have hmul : lam1 * (1 - riskPhi0Deriv p lam1) ≤ lam1 * ((p / q) * Real.exp (-lam1)) :=
      mul_le_mul_of_nonneg_left (hsub ▸ (hle1.trans_eq hle2)) hlam1_pos.le
    linarith
  have htaylor : lam1 ^ 2 / 2 ≤ Real.exp lam1 := by
    have hsum := Real.sum_le_exp_of_nonneg hlam1_pos.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hexp_bound : (lam1 + 1) * Real.exp (-lam1) ≤ 4 / lam1 := by
    have h1 : lam1 + 1 ≤ 2 * lam1 := by linarith
    have h2 : (lam1 + 1) / Real.exp lam1 ≤ (2 * lam1) / (lam1 ^ 2 / 2) :=
      div_le_div₀ (by positivity) h1 (by positivity) htaylor
    have h3 : (lam1 + 1) * Real.exp (-lam1) = (lam1 + 1) / Real.exp lam1 := by
      rw [Real.exp_neg, div_eq_mul_inv]
    have h4 : (2 * lam1) / (lam1 ^ 2 / 2) = 4 / lam1 := by
      have hne : lam1 ≠ 0 := hlam1_pos.ne'
      field_simp; ring
    linarith
  have hsmall : (p / q) * ((lam1 + 1) * Real.exp (-lam1)) < delta := by
    have hlam1_gt : 4 * p / (q * delta) < lam1 :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have h4 : (p / q) * (4 / lam1) < delta := by
      rw [div_lt_iff₀ (by positivity : 0 < q * delta)] at hlam1_gt
      have hmul_pos : 0 < q * lam1 := mul_pos hq hlam1_pos
      have h4' : 4 * p < delta * (q * lam1) := by linarith
      rw [← div_lt_iff₀ hmul_pos] at h4'
      rw [div_mul_div_comm, mul_comm p 4]
      exact h4'
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp_bound (by positivity)) h4
  change lam1 * riskPhi0Deriv p lam1 - Real.log (q * Real.exp lam1 + p) > R
  linarith

/-- For `0 < p < 1` and `0 < R < -Real.log (1 - p)`, there exists a unique positive
risk-sensitivity parameter `λ* ∈ (0, ∞)` minimizing `riskUpperBound p R` on `(0, ∞)`. -/
theorem existsUnique_riskUpperBound_minimizer {p R : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hR0 : 0 < R) (hR1 : R < -Real.log (1 - p)) :
    ∃! lamStar : ℝ, lamStar ∈ Set.Ioi (0 : ℝ) ∧
      IsMinOn (riskUpperBound p R) (Set.Ioi 0) lamStar := by
  obtain ⟨lam1, hlam1_pos, hlam1_gt⟩ := exists_riskNum0_gt hp0 hp1 hR1
  let num : ℝ → ℝ := fun x ↦ x * riskPhi0Deriv p x - riskPhi0 p x
  have hcont : ContinuousOn num (Set.Icc 0 lam1) :=
    fun x _ ↦ (hasDerivAt_riskNum0 hp0 hp1 x).continuousAt.continuousWithinAt
  have hzero : num 0 = 0 := by simp [num, riskPhi0]
  obtain ⟨lamStar, hlamStar_icc, hlamStar_eq⟩ :=
    intermediate_value_Icc hlam1_pos.le hcont ⟨by rw [hzero]; exact hR0.le, hlam1_gt.le⟩
  have hlamStar_pos : 0 < lamStar := by
    rcases hlamStar_icc.1.eq_or_lt with h0 | hpos
    · rw [← h0, hzero] at hlamStar_eq; linarith
    · exact hpos
  have hU_pos : ∀ y ∈ interior (Set.Ici (0 : ℝ)), 0 < y := fun y hy ↦ by
    rw [interior_Ici] at hy; exact hy
  obtain ⟨hmin, huniq⟩ := existsUnique_minOn_of_num_eq (convex_Ici 0) hU_pos
    (fun y _ ↦ hasDerivAt_riskPhi0 hp0 hp1 y) (strictMonoOn_riskNum0 hp0 hp1)
    (fun y hy ↦ riskUpperBound_eq_div hp0 hp1 (hU_pos y hy).ne')
    (interior_Ici (a := (0 : ℝ)) ▸ hlamStar_pos) hlamStar_eq
  rw [interior_Ici] at hmin huniq
  exact ⟨lamStar, ⟨hlamStar_pos, hmin⟩, fun y ⟨hy_pos, hy_min⟩ ↦ huniq y hy_pos hy_min⟩

private lemma riskUpperBound_limits {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (lamStar : ℝ → ℝ)
    (hmin : ∀ R, 0 < R → R < -Real.log (1 - p) →
      lamStar R ∈ Set.Ioi (0 : ℝ) ∧
        IsMinOn (riskUpperBound p R) (Set.Ioi 0) (lamStar R)) :
    Tendsto lamStar (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun R ↦ riskUpperBound p R (lamStar R)) (𝓝[>] 0) (𝓝 (1 - p)) := by
  have hU_pos : ∀ y ∈ interior (Set.Ici (0 : ℝ)), 0 < y := fun y hy ↦ by
    rw [interior_Ici] at hy; exact hy
  have hφ0 : riskPhi0 p 0 = 0 := by simp [riskPhi0]
  have hcont : ContinuousAt (riskPhi0Deriv p) 0 :=
    ((Real.continuous_exp.const_mul (1 - p)).continuousAt.div
      ((Real.continuous_exp.const_mul (1 - p)).add continuous_const).continuousAt
      (risk_denom_pos hp0 hp1 0).ne')
  have hsmall : ∀ ε > 0, ∃ delta ∈ interior (Set.Ici (0 : ℝ)), delta < ε := fun ε hε ↦ by
    rw [interior_Ici]
    exact ⟨min (ε / 2) 1, lt_min (half_pos hε) zero_lt_one,
      (min_le_left _ _).trans_lt (half_lt_self hε)⟩
  have hupper : 0 < -Real.log (1 - p) :=
    neg_pos.2 (Real.log_neg (sub_pos.2 hp1) (sub_lt_self 1 hp0))
  have hval0 : riskPhi0Deriv p 0 = 1 - p := by simp [riskPhi0Deriv]
  have hres := tendsto_zero_and_limit_of_minOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hU_pos hφ0
    (fun y _ ↦ hasDerivAt_riskPhi0 hp0 hp1 y) (strictMonoOn_riskNum0 hp0 hp1) hcont hsmall hupper
    (riskUpperBound p) (fun R y hy ↦ riskUpperBound_eq_div hp0 hp1 (hU_pos y hy).ne')
    lamStar (fun R hR0 hR1 ↦ by
      rw [interior_Ici]
      exact hmin R hR0 hR1)
  rwa [hval0] at hres

/-- As the relative entropy bound `R` approaches `0` from above, the optimal risk-sensitivity
parameter `λ*(R)` converges to `0`. -/
theorem riskUpperBound_minimizer_tendsto_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (lamStar : ℝ → ℝ)
    (hmin : ∀ R, 0 < R → R < -Real.log (1 - p) →
      lamStar R ∈ Set.Ioi (0 : ℝ) ∧
        IsMinOn (riskUpperBound p R) (Set.Ioi 0) (lamStar R)) :
    Tendsto lamStar (𝓝[>] 0) (𝓝 0) :=
  (riskUpperBound_limits hp0 hp1 lamStar hmin).1

/-- As the relative entropy bound `R` approaches `0` from above, the minimized chance-constraint
upper bound `riskUpperBound p R (λ*(R))` converges to `1 - p`. -/
theorem tendsto_riskUpperBound_minimizer {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (lamStar : ℝ → ℝ)
    (hmin : ∀ R, 0 < R → R < -Real.log (1 - p) →
      lamStar R ∈ Set.Ioi (0 : ℝ) ∧
        IsMinOn (riskUpperBound p R) (Set.Ioi 0) (lamStar R)) :
    Tendsto (fun R ↦ riskUpperBound p R (lamStar R)) (𝓝[>] 0) (𝓝 (1 - p)) :=
  (riskUpperBound_limits hp0 hp1 lamStar hmin).2

/-- Specialization of the zero-entropy chance-constraint limit to a Gaussian half-space
`{x | ⟪a, x⟫ ≤ b}` under `N(xStar, P)`. -/
theorem tendsto_gaussian_riskUpperBound_minimizer {n : ℕ}
    (xStar : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosSemidef) (a : EuclideanSpace ℝ (Fin n))
    (ha : 0 < ⟪a, P.toEuclideanLin a⟫) (b : ℝ) (lamStar : ℝ → ℝ)
    (hmin : ∀ R, 0 < R →
      R < -Real.log (1 - (multivariateGaussian xStar P).real (gaussianHalfspace a b)) →
      lamStar R ∈ Set.Ioi (0 : ℝ) ∧
        IsMinOn (riskUpperBound
          ((multivariateGaussian xStar P).real (gaussianHalfspace a b)) R)
          (Set.Ioi 0) (lamStar R)) :
    Tendsto (fun R ↦ riskUpperBound
        ((multivariateGaussian xStar P).real (gaussianHalfspace a b)) R (lamStar R))
      (𝓝[>] 0)
      (𝓝 (1 - cdf (gaussianReal 0 1) ((b - ⟪a, xStar⟫) / √⟪a, P.toEuclideanLin a⟫))) := by
  rw [gaussian_halfspace_prob_eq_cdf xStar P hP a ha b] at hmin ⊢
  exact tendsto_riskUpperBound_minimizer
    (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _)
    (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _)
    lamStar hmin

/-! ### Mean Squared Error Variational Bound, Gaussian Log-Det Formula, and Trace Limit -/

/-- General relative-entropy upper bound on the mean squared error `∫ x, ‖x - xStar‖ ^ 2 ∂π`
in terms of a surrogate probability measure `πHat` and `klDiv π πHat`. -/
theorem mse_kl_upper_bound {n : ℕ}
    (π πHat : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam)
    (hint : Integrable (fun x ↦ ‖x - xStar‖ ^ 2) π)
    (hexp : Integrable (fun x ↦ Real.exp (lam * ‖x - xStar‖ ^ 2)) πHat)
    (hkl : klDiv (π : Measure (EuclideanSpace ℝ (Fin n))) πHat ≠ ⊤) :
    ∫ x, ‖x - xStar‖ ^ 2 ∂π ≤
      lam⁻¹ * (Real.log (∫ x, Real.exp (lam * ‖x - xStar‖ ^ 2) ∂πHat) +
        (klDiv (π : Measure (EuclideanSpace ℝ (Fin n))) πHat).toReal) :=
  donskerVaradhan_upper_bound π πHat hlam (fun x ↦ ‖x - xStar‖ ^ 2) hint hexp hkl

private lemma multivariateGaussian_eq_map_add {n : ℕ}
    (xStar : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ) :
    multivariateGaussian xStar P =
      (multivariateGaussian 0 P).map (fun z ↦ xStar + z) := by
  have hcomp : (fun z : EuclideanSpace ℝ (Fin n) ↦
      xStar + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) z) =
      (fun z ↦ xStar + z) ∘ (fun z ↦ 0 + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) z) := by
    ext z; simp
  rw [multivariateGaussian, multivariateGaussian, hcomp,
    ← Measure.map_map (measurable_const_add xStar) (by fun_prop)]

private lemma inner_one_toEuclideanLin {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    ⟪z, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin z⟫ = ‖z‖ ^ 2 := by
  simp [Matrix.toLpLin_one]

/-- Exponential integrability of `x ↦ exp (lam * ‖x - xStar‖ ^ 2)` under `N(xStar, P)` is
equivalent to positive definiteness of the matrix pencil `1 - (2 * lam) • P`. -/
theorem integrable_exp_mul_norm_sq_multivariateGaussian_iff {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    Integrable (fun x ↦ Real.exp (lam * ‖x - xStar‖ ^ 2))
        (multivariateGaussian xStar P) ↔
      (1 - (2 * lam) • P).PosDef := by
  rw [multivariateGaussian_eq_map_add xStar P,
    integrable_map_measure (by fun_prop) (measurable_const_add xStar).aemeasurable]
  have hcomp : (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (lam * ‖x - xStar‖ ^ 2)) ∘
      (fun z ↦ xStar + z) =
      fun z ↦ Real.exp (lam * ⟪z, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin z⟫) := by
    ext z; simp
  rw [hcomp]
  have hmem :=
    TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_multivariateGaussian_iff
      P (Matrix.isHermitian_one (n := Fin n) (α := ℝ)) lam
  simp only [integrableExpSet, Set.mem_ofPred_eq, mul_one,
    CFC.sqrt_mul_sqrt_self P hP.nonneg] at hmem
  exact hmem

/-- Closed-form exponential moment `∫ x, exp (lam * ‖x - xStar‖ ^ 2) ∂N(xStar, P)` on the
positive-definite pencil domain `(1 - (2 * lam) • P).PosDef`. -/
theorem integral_exp_mul_norm_sq_multivariateGaussian {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin n)) {lam : ℝ}
    (hPos : (1 - (2 * lam) • P).PosDef) :
    ∫ x, Real.exp (lam * ‖x - xStar‖ ^ 2) ∂(multivariateGaussian xStar P) =
      (1 - (2 * lam) • P).det ^ (-1 / 2 : ℝ) := by
  rw [multivariateGaussian_eq_map_add xStar P,
    integral_map (measurable_const_add xStar).aemeasurable (by fun_prop)]
  simp only [add_sub_cancel_left, ← inner_one_toEuclideanLin]
  have hPos' : (1 - (2 * lam) • (CFC.sqrt P * 1 * CFC.sqrt P)).PosDef := by
    simpa [mul_one, CFC.sqrt_mul_sqrt_self P hP.nonneg] using hPos
  have hmgf := TauCeti.Probability.mgf_inner_toEuclideanLin_multivariateGaussian
    hP (Matrix.isHermitian_one (n := Fin n) (α := ℝ)) hPos'
  simpa [mgf, one_mul] using hmgf

/-- Logarithm of the exponential moment `∫ x, exp (lam * ‖x - xStar‖ ^ 2) ∂N(xStar, P)` on the
positive-definite pencil domain `(1 - (2 * lam) • P).PosDef`. -/
theorem log_integral_exp_mul_norm_sq_multivariateGaussian {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin n)) {lam : ℝ}
    (hPos : (1 - (2 * lam) • P).PosDef) :
    Real.log (∫ x, Real.exp (lam * ‖x - xStar‖ ^ 2) ∂(multivariateGaussian xStar P)) =
      -(1 / 2 : ℝ) * Real.log (1 - (2 * lam) • P).det := by
  rw [integral_exp_mul_norm_sq_multivariateGaussian hP xStar hPos, Real.log_rpow hPos.det_pos]
  ring

/-- Mean squared error upper bound objective as a function of surrogate covariance `P`, relative
entropy bound `R`, and risk-sensitivity parameter `lam`. -/
def mseUpperBound {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (R lam : ℝ) : ℝ :=
  lam⁻¹ * (-(1 / 2 : ℝ) * Real.log (1 - (2 * lam) • P).det + R)

@[simp]
theorem mseUpperBound_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (R lam : ℝ) :
    mseUpperBound P R lam = lam⁻¹ * (-(1 / 2 : ℝ) * Real.log (1 - (2 * lam) • P).det + R) :=
  rfl

/-- Relative-entropy upper bound on the mean squared error `∫ x, ‖x - xStar‖ ^ 2 ∂π` under a
Gaussian surrogate `N(xStar, P)`. -/
theorem gaussian_mse_upper_bound {n : ℕ}
    (π : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    (hPos : (1 - (2 * lam) • P).PosDef)
    (hint : Integrable (fun x ↦ ‖x - xStar‖ ^ 2) π)
    (hkl : klDiv (π : Measure (EuclideanSpace ℝ (Fin n)))
      (multivariateGaussian xStar P) ≠ ⊤) :
    ∫ x, ‖x - xStar‖ ^ 2 ∂π ≤
      mseUpperBound P
        (klDiv (π : Measure (EuclideanSpace ℝ (Fin n)))
          (multivariateGaussian xStar P)).toReal lam := by
  let πHat : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
    ⟨multivariateGaussian xStar P, inferInstance⟩
  have hexp : Integrable (fun x ↦ Real.exp (lam * ‖x - xStar‖ ^ 2)) πHat :=
    (integrable_exp_mul_norm_sq_multivariateGaussian_iff hP xStar lam).2 hPos
  have hub := mse_kl_upper_bound π πHat xStar hlam hint hexp hkl
  have hlog := log_integral_exp_mul_norm_sq_multivariateGaussian hP xStar hPos
  change ∫ x, ‖x - xStar‖ ^ 2 ∂π ≤
    lam⁻¹ * (Real.log (∫ x, Real.exp (lam * ‖x - xStar‖ ^ 2) ∂(multivariateGaussian xStar P)) +
      (klDiv (π : Measure (EuclideanSpace ℝ (Fin n)))
        (multivariateGaussian xStar P)).toReal) at hub
  rwa [hlog] at hub

private noncomputable def msePsi0 {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (lam : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : Fin n, Real.log (1 - 2 * lam * hP.1.eigenvalues i)

private noncomputable def msePsi0Deriv {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (lam : ℝ) : ℝ :=
  ∑ i : Fin n, hP.1.eigenvalues i / (1 - 2 * lam * hP.1.eigenvalues i)

private lemma exists_max_eigenvalue {n : ℕ} (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    ∃ i0 : Fin n, ∀ i : Fin n, hP.1.eigenvalues i ≤ hP.1.eigenvalues i0 := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ hP.1.eigenvalues
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact ⟨i0, fun i ↦ hi0 i (Finset.mem_univ i)⟩

private lemma posDef_pencil_iff_lt_lamMax {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {i0 : Fin n} (hi0 : ∀ i : Fin n, hP.1.eigenvalues i ≤ hP.1.eigenvalues i0)
    (lam : ℝ) :
    (0 < lam ∧ (1 - (2 * lam) • P).PosDef) ↔
      lam ∈ Set.Ioo 0 (2 * hP.1.eigenvalues i0)⁻¹ := by
  have hmax_pos : 0 < hP.1.eigenvalues i0 := hP.eigenvalues_pos i0
  rw [hP.1.posDef_one_sub_smul_iff (2 * lam), Set.mem_Ioo]
  constructor
  · rintro ⟨hlam, hall⟩
    refine ⟨hlam, ?_⟩
    rw [← one_div, lt_div_iff₀ (by positivity : 0 < 2 * hP.1.eigenvalues i0)]
    linarith [hall i0]
  · rintro ⟨hlam, hlt⟩
    refine ⟨hlam, fun i ↦ ?_⟩
    have h1 : 2 * lam * hP.1.eigenvalues i ≤ 2 * lam * hP.1.eigenvalues i0 :=
      mul_le_mul_of_nonneg_left (hi0 i) (by positivity)
    have h2 : 2 * lam * hP.1.eigenvalues i0 < 1 := by
      have h := mul_lt_mul_of_pos_right hlt (by positivity : 0 < 2 * hP.1.eigenvalues i0)
      rw [inv_mul_cancel₀ (by positivity)] at h
      linarith
    exact h1.trans_lt h2

private lemma one_sub_two_mul_eigenvalue_pos {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {i0 : Fin n} (hi0 : ∀ i : Fin n, hP.1.eigenvalues i ≤ hP.1.eigenvalues i0)
    {lam : ℝ} (hlam : lam < (2 * hP.1.eigenvalues i0)⁻¹) (i : Fin n) :
    0 < 1 - 2 * lam * hP.1.eigenvalues i := by
  have hmax_pos : 0 < hP.1.eigenvalues i0 := hP.eigenvalues_pos i0
  have hi_pos : 0 < hP.1.eigenvalues i := hP.eigenvalues_pos i
  rcases le_or_gt 0 lam with h0 | h0
  · have h1 : 2 * lam * hP.1.eigenvalues i ≤ 2 * lam * hP.1.eigenvalues i0 :=
      mul_le_mul_of_nonneg_left (hi0 i) (by positivity)
    have h2 : 2 * lam * hP.1.eigenvalues i0 < 1 := by
      have hlt := mul_lt_mul_of_pos_right hlam (by positivity : 0 < 2 * hP.1.eigenvalues i0)
      rw [inv_mul_cancel₀ (by positivity)] at hlt
      linarith
    linarith
  · have hneg : 2 * lam * hP.1.eigenvalues i < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos h0) hi_pos
    linarith

private lemma hasDerivAt_msePsi0 {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {i0 : Fin n} (hi0 : ∀ i : Fin n, hP.1.eigenvalues i ≤ hP.1.eigenvalues i0)
    {lam : ℝ} (hlam : lam < (2 * hP.1.eigenvalues i0)⁻¹) :
    HasDerivAt (msePsi0 P hP) (msePsi0Deriv P hP lam) lam := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun x ↦ Real.log (1 - 2 * x * hP.1.eigenvalues i))
        (-2 * hP.1.eigenvalues i / (1 - 2 * lam * hP.1.eigenvalues i)) lam := by
    intro i _
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x * hP.1.eigenvalues i)
        (-2 * hP.1.eigenvalues i) lam := by
      convert ((hasDerivAt_id' lam).const_mul (2 * hP.1.eigenvalues i)).const_sub 1 using 1
      · ext x; ring
      · ring
    exact hlin.log (one_sub_two_mul_eigenvalue_pos hP hi0 hlam i).ne'
  have hsum := (HasDerivAt.fun_sum hterm).const_mul (-(1 / 2 : ℝ))
  convert hsum using 1
  · ext y; simp [msePsi0]
  · simp only [msePsi0Deriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

private lemma hasDerivAt_msePsi0Deriv {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {i0 : Fin n} (hi0 : ∀ i : Fin n, hP.1.eigenvalues i ≤ hP.1.eigenvalues i0)
    {lam : ℝ} (hlam : lam < (2 * hP.1.eigenvalues i0)⁻¹) :
    HasDerivAt (msePsi0Deriv P hP)
      (∑ i : Fin n, 2 * hP.1.eigenvalues i ^ 2 /
        (1 - 2 * lam * hP.1.eigenvalues i) ^ 2) lam := by
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hne : 1 - 2 * lam * hP.1.eigenvalues i ≠ 0 :=
    (one_sub_two_mul_eigenvalue_pos hP hi0 hlam i).ne'
  have hden : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x * hP.1.eigenvalues i)
      (-2 * hP.1.eigenvalues i) lam := by
    convert ((hasDerivAt_id' lam).const_mul (2 * hP.1.eigenvalues i)).const_sub 1 using 1
    · ext x; ring
    · ring
  convert (hden.inv hne).const_mul (hP.1.eigenvalues i) using 1
  · ext x; rfl
  · ring

private lemma hasDerivAt_mseNum0 {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {i0 : Fin n} (hi0 : ∀ i : Fin n, hP.1.eigenvalues i ≤ hP.1.eigenvalues i0)
    {lam : ℝ} (hlam : lam < (2 * hP.1.eigenvalues i0)⁻¹) :
    HasDerivAt (fun x ↦ x * msePsi0Deriv P hP x - msePsi0 P hP x)
      (lam * ∑ i : Fin n, 2 * hP.1.eigenvalues i ^ 2 /
        (1 - 2 * lam * hP.1.eigenvalues i) ^ 2) lam := by
  convert ((hasDerivAt_id' lam).mul (hasDerivAt_msePsi0Deriv hP hi0 hlam)).sub
    (hasDerivAt_msePsi0 hP hi0 hlam) using 1
  ring

private lemma strictMonoOn_mseNum0 {n : ℕ} (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {i0 : Fin n}
    (hi0 : ∀ i : Fin n, hP.1.eigenvalues i ≤ hP.1.eigenvalues i0) :
    StrictMonoOn (fun x ↦ x * msePsi0Deriv P hP x - msePsi0 P hP x)
      (Set.Ico 0 (2 * hP.1.eigenvalues i0)⁻¹) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 _)
    (fun x hx ↦ (hasDerivAt_mseNum0 hP hi0 hx.2).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_mseNum0 hP hi0 (interior_subset hx).2).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ico] at hx
  obtain ⟨hx0, hx1⟩ := hx
  have hsum_pos : (0 : ℝ) < ∑ i : Fin n,
      2 * hP.1.eigenvalues i ^ 2 / (1 - 2 * x * hP.1.eigenvalues i) ^ 2 := by
    refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hμ : 0 < hP.1.eigenvalues i := hP.eigenvalues_pos i
    have hden : 0 < 1 - 2 * x * hP.1.eigenvalues i := one_sub_two_mul_eigenvalue_pos hP hi0 hx1 i
    positivity
  exact mul_pos hx0 hsum_pos

private lemma mseUpperBound_eq_div {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {i0 : Fin n} (hi0 : ∀ i : Fin n, hP.1.eigenvalues i ≤ hP.1.eigenvalues i0)
    (R : ℝ) {lam : ℝ} (hlam0 : lam ≠ 0) (hlam : lam < (2 * hP.1.eigenvalues i0)⁻¹) :
    mseUpperBound P R lam = (msePsi0 P hP lam + R) / lam := by
  have hdet := hP.1.det_one_sub_smul (2 * lam)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet
  have hlog : Real.log (1 - (2 * lam) • P).det =
      ∑ i : Fin n, Real.log (1 - 2 * lam * hP.1.eigenvalues i) := by
    rw [hdet, Real.log_prod fun i _ ↦ (one_sub_two_mul_eigenvalue_pos hP hi0 hlam i).ne']
  rw [mseUpperBound, hlog]
  change lam⁻¹ * (-(1 / 2 : ℝ) * ∑ i : Fin n, Real.log (1 - 2 * lam * hP.1.eigenvalues i) + R) =
    (-(1 / 2 : ℝ) * ∑ i : Fin n, Real.log (1 - 2 * lam * hP.1.eigenvalues i) + R) / lam
  field_simp

private lemma exists_mseNum0_gt {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {i0 : Fin n} (hi0 : ∀ i : Fin n, hP.1.eigenvalues i ≤ hP.1.eigenvalues i0)
    (R : ℝ) :
    ∃ lam1 : ℝ, 0 < lam1 ∧ lam1 < (2 * hP.1.eigenvalues i0)⁻¹ ∧
      R < lam1 * msePsi0Deriv P hP lam1 - msePsi0 P hP lam1 := by
  set lamMax : ℝ := (2 * hP.1.eigenvalues i0)⁻¹
  have hmax_pos : 0 < hP.1.eigenvalues i0 := hP.eigenvalues_pos i0
  have hlamMax_pos : 0 < lamMax := inv_pos.2 (by positivity)
  set delta : ℝ := min (1 / 2) (4 * (|R| + Real.log 2 + 1))⁻¹
  have hdelta_pos : 0 < delta := lt_min (by norm_num) (inv_pos.2 (by positivity))
  have hdelta_lt_one : delta < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set lam1 : ℝ := lamMax * (1 - delta)
  have hlam1_pos : 0 < lam1 := mul_pos hlamMax_pos (sub_pos.2 hdelta_lt_one)
  have hlam1_lt : lam1 < lamMax :=
    mul_lt_of_lt_one_right hlamMax_pos (sub_lt_self 1 hdelta_pos)
  refine ⟨lam1, hlam1_pos, hlam1_lt, ?_⟩
  have hsum_eq : lam1 * msePsi0Deriv P hP lam1 - msePsi0 P hP lam1 =
      (1 / 2 : ℝ) * ∑ i : Fin n,
        ((1 - 2 * lam1 * hP.1.eigenvalues i)⁻¹ - 1 +
          Real.log (1 - 2 * lam1 * hP.1.eigenvalues i)) := by
    rw [msePsi0Deriv, msePsi0, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : 0 < 1 - 2 * lam1 * hP.1.eigenvalues i :=
      one_sub_two_mul_eigenvalue_pos hP hi0 hlam1_lt i
    have hsne : 1 - 2 * lam1 * hP.1.eigenvalues i ≠ 0 := hs.ne'
    have h1 : (1 - 2 * lam1 * hP.1.eigenvalues i) *
        (1 - 2 * lam1 * hP.1.eigenvalues i)⁻¹ = 1 := mul_inv_cancel₀ hsne
    have halg : lam1 * (hP.1.eigenvalues i / (1 - 2 * lam1 * hP.1.eigenvalues i)) =
        (1 / 2 : ℝ) * ((1 - 2 * lam1 * hP.1.eigenvalues i)⁻¹ - 1) := by
      rw [div_eq_mul_inv]
      linear_combination -(1 / 2 : ℝ) * h1
    linarith
  have hsingle : (1 - 2 * lam1 * hP.1.eigenvalues i0)⁻¹ - 1 +
      Real.log (1 - 2 * lam1 * hP.1.eigenvalues i0) ≤
      ∑ i : Fin n,
        ((1 - 2 * lam1 * hP.1.eigenvalues i)⁻¹ - 1 +
          Real.log (1 - 2 * lam1 * hP.1.eigenvalues i)) := by
    refine Finset.single_le_sum (f := fun i : Fin n ↦
      (1 - 2 * lam1 * hP.1.eigenvalues i)⁻¹ - 1 +
        Real.log (1 - 2 * lam1 * hP.1.eigenvalues i)) (fun i _ ↦ ?_) (Finset.mem_univ i0)
    have hs := one_sub_two_mul_eigenvalue_pos hP hi0 hlam1_lt i
    have h := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
    rw [Real.log_inv] at h
    linarith
  have hs0 : 1 - 2 * lam1 * hP.1.eigenvalues i0 = delta := by
    have hmul : 2 * lamMax * hP.1.eigenvalues i0 = 1 := by
      rw [mul_assoc, mul_comm lamMax, ← mul_assoc, mul_inv_cancel₀ (by positivity)]
    calc
      1 - 2 * (lamMax * (1 - delta)) * hP.1.eigenvalues i0
          = 1 - (2 * lamMax * hP.1.eigenvalues i0) * (1 - delta) := by ring
      _ = delta := by rw [hmul]; ring
  have hlow : delta⁻¹ / 2 - Real.log 2 ≤ delta⁻¹ - 1 + Real.log delta := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < delta⁻¹ / 2)
    rw [Real.log_div (inv_pos.2 hdelta_pos).ne' two_ne_zero, Real.log_inv] at h
    linarith
  rw [hs0] at hsingle
  have hdelta_inv : 4 * (|R| + Real.log 2 + 1) ≤ delta⁻¹ := by
    have hinv := inv_anti₀ hdelta_pos (min_le_right (1 / 2) (4 * (|R| + Real.log 2 + 1))⁻¹)
    rwa [inv_inv] at hinv
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith [le_abs_self R]

/-- For positive-definite `P` in dimension `0 < n` and any `R > 0`, there exists a unique
feasible risk-sensitivity parameter `λ*` with `0 < λ*` and `(1 - (2 * λ*) • P).PosDef`
minimizing `mseUpperBound P R` on that feasible set. -/
theorem existsUnique_mseUpperBound_minimizer {n : ℕ} (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {R : ℝ} (hR : 0 < R) :
    ∃! lamStar : ℝ,
      lamStar ∈ {lam : ℝ | 0 < lam ∧ (1 - (2 * lam) • P).PosDef} ∧
        IsMinOn (mseUpperBound P R)
          {lam : ℝ | 0 < lam ∧ (1 - (2 * lam) • P).PosDef} lamStar := by
  obtain ⟨i0, hi0⟩ := exists_max_eigenvalue hn hP
  set lamMax : ℝ := (2 * hP.1.eigenvalues i0)⁻¹
  have hfeas : {lam : ℝ | 0 < lam ∧ (1 - (2 * lam) • P).PosDef} = Set.Ioo 0 lamMax := by
    ext lam; exact posDef_pencil_iff_lt_lamMax hP hi0 lam
  rw [hfeas]
  obtain ⟨lam1, hlam1_pos, hlam1_lt, hlam1_gt⟩ := exists_mseNum0_gt hP hi0 R
  have hcont : ContinuousOn (fun x ↦ x * msePsi0Deriv P hP x - msePsi0 P hP x) (Set.Icc 0 lam1) :=
    fun x hx ↦ (hasDerivAt_mseNum0 hP hi0 (hx.2.trans_lt hlam1_lt)).continuousAt.continuousWithinAt
  have hzero : (0 : ℝ) * msePsi0Deriv P hP 0 - msePsi0 P hP 0 = 0 := by simp [msePsi0]
  obtain ⟨lamStar, hlamStar_icc, hlamStar_eq⟩ :=
    intermediate_value_Icc hlam1_pos.le hcont ⟨by rw [hzero]; exact hR.le, hlam1_gt.le⟩
  have hlamStar_pos : 0 < lamStar := by
    rcases hlamStar_icc.1.eq_or_lt with h0 | hpos
    · dsimp only at hlamStar_eq
      rw [← h0, hzero] at hlamStar_eq
      linarith
    · exact hpos
  have hlamStar_lt : lamStar < lamMax := hlamStar_icc.2.trans_lt hlam1_lt
  have hU_pos : ∀ y ∈ interior (Set.Ico 0 lamMax), 0 < y := fun y hy ↦ by
    rw [interior_Ico] at hy; exact hy.1
  obtain ⟨hmin, huniq⟩ := existsUnique_minOn_of_num_eq (convex_Ico 0 lamMax) hU_pos
    (fun y hy ↦ hasDerivAt_msePsi0 hP hi0 (by rw [interior_Ico] at hy; exact hy.2))
    (strictMonoOn_mseNum0 hn hP hi0)
    (fun y hy ↦ mseUpperBound_eq_div hP hi0 R (hU_pos y hy).ne'
      (by rw [interior_Ico] at hy; exact hy.2))
    (interior_Ico (a := (0 : ℝ)) (b := lamMax) ▸ ⟨hlamStar_pos, hlamStar_lt⟩) hlamStar_eq
  rw [interior_Ico] at hmin huniq
  exact ⟨lamStar, ⟨⟨hlamStar_pos, hlamStar_lt⟩, hmin⟩,
    fun y ⟨hy_mem, hy_min⟩ ↦ huniq y hy_mem hy_min⟩

private lemma mseUpperBound_limits {n : ℕ} (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (lamStar : ℝ → ℝ)
    (hmin : ∀ R, 0 < R →
      lamStar R ∈ {lam : ℝ | 0 < lam ∧ (1 - (2 * lam) • P).PosDef} ∧
        IsMinOn (mseUpperBound P R)
          {lam : ℝ | 0 < lam ∧ (1 - (2 * lam) • P).PosDef} (lamStar R)) :
    Tendsto lamStar (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun R ↦ mseUpperBound P R (lamStar R)) (𝓝[>] 0) (𝓝 P.trace) := by
  obtain ⟨i0, hi0⟩ := exists_max_eigenvalue hn hP
  set lamMax : ℝ := (2 * hP.1.eigenvalues i0)⁻¹
  have hmax_pos : 0 < hP.1.eigenvalues i0 := hP.eigenvalues_pos i0
  have hlamMax_pos : 0 < lamMax := inv_pos.2 (by positivity)
  have hfeas : {lam : ℝ | 0 < lam ∧ (1 - (2 * lam) • P).PosDef} = Set.Ioo 0 lamMax := by
    ext lam; exact posDef_pencil_iff_lt_lamMax hP hi0 lam
  have hU_pos : ∀ y ∈ interior (Set.Ico 0 lamMax), 0 < y := fun y hy ↦ by
    rw [interior_Ico] at hy; exact hy.1
  have hφ0 : msePsi0 P hP 0 = 0 := by simp [msePsi0]
  have hval0 : msePsi0Deriv P hP 0 = P.trace := by
    have htr := hP.1.trace_pow_eq_sum_eigenvalues_pow 1
    simp only [pow_one, RCLike.ofReal_real_eq_id, id_eq] at htr
    simpa [msePsi0Deriv] using htr.symm
  have hcont : ContinuousAt (msePsi0Deriv P hP) 0 :=
    (hasDerivAt_msePsi0Deriv hP hi0 hlamMax_pos).continuousAt
  have hsmall : ∀ ε > 0, ∃ delta ∈ interior (Set.Ico 0 lamMax), delta < ε := fun ε hε ↦ by
    rw [interior_Ico]
    exact ⟨min (ε / 2) (lamMax / 2),
      ⟨lt_min (half_pos hε) (half_pos hlamMax_pos),
        (min_le_right _ _).trans_lt (half_lt_self hlamMax_pos)⟩,
      (min_le_left _ _).trans_lt (half_lt_self hε)⟩
  have h0D : (0 : ℝ) ∈ Set.Ico 0 lamMax := ⟨le_rfl, hlamMax_pos⟩
  have hres := tendsto_zero_and_limit_of_minOn h0D hU_pos hφ0
    (fun y hy ↦ hasDerivAt_msePsi0 hP hi0 (by rw [interior_Ico] at hy; exact hy.2))
    (strictMonoOn_mseNum0 hn hP hi0) hcont hsmall zero_lt_one (mseUpperBound P)
    (fun R y hy ↦ mseUpperBound_eq_div hP hi0 R (hU_pos y hy).ne'
      (by rw [interior_Ico] at hy; exact hy.2))
    lamStar (fun R hR _ ↦ by
      rw [interior_Ico]
      convert hmin R hR using 2 <;> exact hfeas.symm)
  rwa [hval0] at hres

/-- As the relative entropy bound `R` approaches `0` from above, the optimal MSE parameter
`λ*(R)` converges to `0`. -/
theorem mseUpperBound_minimizer_tendsto_zero {n : ℕ} (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (lamStar : ℝ → ℝ)
    (hmin : ∀ R, 0 < R →
      lamStar R ∈ {lam : ℝ | 0 < lam ∧ (1 - (2 * lam) • P).PosDef} ∧
        IsMinOn (mseUpperBound P R)
          {lam : ℝ | 0 < lam ∧ (1 - (2 * lam) • P).PosDef} (lamStar R)) :
    Tendsto lamStar (𝓝[>] 0) (𝓝 0) :=
  (mseUpperBound_limits hn hP lamStar hmin).1

/-- As the relative entropy bound `R` approaches `0` from above, the minimized MSE upper bound
`mseUpperBound P R (λ*(R))` converges to `P.trace`. -/
theorem tendsto_mseUpperBound_minimizer {n : ℕ} (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (lamStar : ℝ → ℝ)
    (hmin : ∀ R, 0 < R →
      lamStar R ∈ {lam : ℝ | 0 < lam ∧ (1 - (2 * lam) • P).PosDef} ∧
        IsMinOn (mseUpperBound P R)
          {lam : ℝ | 0 < lam ∧ (1 - (2 * lam) • P).PosDef} (lamStar R)) :
    Tendsto (fun R ↦ mseUpperBound P R (lamStar R)) (𝓝[>] 0) (𝓝 P.trace) :=
  (mseUpperBound_limits hn hP lamStar hmin).2

/-- Under a positive-semidefinite Gaussian surrogate `N(xStar, P)`, the mean squared error
about `xStar` equals `P.trace`. -/
theorem gaussian_surrogate_mse_eq_trace {n : ℕ}
    (xStar : EuclideanSpace ℝ (Fin n)) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) :
    ∫ x, ‖x - xStar‖ ^ 2 ∂(multivariateGaussian xStar P) = P.trace := by
  rw [TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (multivariateGaussian xStar P) IsGaussian.memLp_two_id xStar,
    integral_id_multivariateGaussian, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
    TauCeti.Probability.covMatrix_multivariateGaussian xStar hP]

/-! ### Multivariate Gaussian Relative Entropy and Joint Non-Vacuity Witness -/

/-- Closed-form relative entropy between two nondegenerate multivariate Gaussian distributions
on `EuclideanSpace ℝ (Fin n)`. -/
theorem klDiv_multivariateGaussian {n : ℕ}
    (m₁ m₂ : EuclideanSpace ℝ (Fin n)) {P₁ P₂ : Matrix (Fin n) (Fin n) ℝ}
    (hP₁ : P₁.PosDef) (hP₂ : P₂.PosDef) :
    klDiv (multivariateGaussian m₁ P₁) (multivariateGaussian m₂ P₂) =
      ENNReal.ofReal ((1 / 2 : ℝ) * ((P₂⁻¹ * P₁).trace +
        ⟪m₁ - m₂, P₂⁻¹.toEuclideanLin (m₁ - m₂)⟫ - n + Real.log (P₂.det / P₁.det))) := by
  rw [InformationTheory.klDiv_multivariateGaussian m₁ m₂ hP₁ hP₂, Fintype.card_fin]
  have hquad : ⟪m₂ - m₁, P₂⁻¹.toEuclideanLin (m₂ - m₁)⟫ =
      ⟪m₁ - m₂, P₂⁻¹.toEuclideanLin (m₁ - m₂)⟫ := by
    have hneg : m₂ - m₁ = -(m₁ - m₂) := by abel
    rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [hquad]
  congr 1
  ring

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: exhibits two
distinct nondegenerate bivariate Gaussians `π = N(m₁, P₁)` and `πHat = N(0, P₂)` satisfying all
hypotheses of `gaussian_halfspace_risk_upper_bound`, `existsUnique_riskUpperBound_minimizer`,
`gaussian_mse_upper_bound`, and `existsUnique_mseUpperBound_minimizer` simultaneously. -/
theorem exists_nontrivial_gaussian_kl_risk_and_mse_witness :
    ∃ (m₁ : EuclideanSpace ℝ (Fin 2)) (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ)
      (a : EuclideanSpace ℝ (Fin 2)) (b lam : ℝ),
      P₁.PosDef ∧ P₂.PosDef ∧
      (multivariateGaussian m₁ P₁ : Measure (EuclideanSpace ℝ (Fin 2))) ≠
        multivariateGaussian 0 P₂ ∧
      klDiv (multivariateGaussian m₁ P₁ : Measure (EuclideanSpace ℝ (Fin 2)))
        (multivariateGaussian 0 P₂) ≠ ⊤ ∧
      0 < (klDiv (multivariateGaussian m₁ P₁ : Measure (EuclideanSpace ℝ (Fin 2)))
        (multivariateGaussian 0 P₂)).toReal ∧
      (klDiv (multivariateGaussian m₁ P₁ : Measure (EuclideanSpace ℝ (Fin 2)))
        (multivariateGaussian 0 P₂)).toReal < -Real.log (1 - 1 / 2) ∧
      0 < ⟪a, P₂.toEuclideanLin a⟫ ∧
      cdf (gaussianReal 0 1) ((b - ⟪a, 0⟫) / √⟪a, P₂.toEuclideanLin a⟫) = 1 / 2 ∧
      0 < lam ∧
      (1 - (2 * lam) • P₂).PosDef ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - 0‖ ^ 2)
        (multivariateGaussian m₁ P₁) := by
  let a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let m₁ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • a
  let P₁ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let P₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hP₁ : P₁.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hP₂ : P₂.PosDef := Matrix.PosDef.one
  have ha_norm : ‖a‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 0
  have ha_inner : ⟪a, a⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, ha_norm, one_pow]
  have hm₁_ne : m₁ ≠ 0 := by
    intro h
    have h0 : ⟪m₁, a⟫ = 0 := by rw [h, inner_zero_left]
    rw [real_inner_smul_left, ha_inner, mul_one] at h0
    norm_num at h0
  have hdist : (multivariateGaussian m₁ P₁ : Measure (EuclideanSpace ℝ (Fin 2))) ≠
      multivariateGaussian 0 P₂ := by
    intro h
    have hint_eq : ∫ x, x ∂(multivariateGaussian m₁ P₁) =
        ∫ x, x ∂(multivariateGaussian 0 P₂) := by rw [h]
    rw [integral_id_multivariateGaussian, integral_id_multivariateGaussian] at hint_eq
    exact hm₁_ne hint_eq
  have hkl_eq : klDiv (multivariateGaussian m₁ P₁ : Measure (EuclideanSpace ℝ (Fin 2)))
      (multivariateGaussian 0 P₂) = ENNReal.ofReal (Real.log 2 - 3 / 8) := by
    rw [klDiv_multivariateGaussian m₁ 0 hP₁ hP₂]
    have hinv2 : P₂⁻¹ = 1 := inv_one
    have hdet1 : P₁.det = 1 / 4 := by
      simp [P₁]
      norm_num
    have hdet2 : P₂.det = 1 := Matrix.det_one
    have htr : (P₂⁻¹ * P₁).trace = 1 := by simp [P₁, hinv2]
    have hquad : ⟪m₁ - 0, P₂⁻¹.toEuclideanLin (m₁ - 0)⟫ = 1 / 4 := by
      simp only [sub_zero, hinv2, Matrix.toLpLin_one, LinearMap.id_coe, id_eq, m₁,
        real_inner_smul_left, real_inner_smul_right, ha_inner]
      norm_num
    have hlog4 : Real.log (P₂.det / P₁.det) = 2 * Real.log 2 := by
      rw [hdet2, hdet1, one_div_one_div, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    rw [htr, hquad, hlog4]
    congr 1
    ring
  have hkl_pos : 0 < Real.log 2 - 3 / 8 := by
    have hexp_pow : (Real.exp (3 / 8 : ℝ)) ^ 8 < (2 : ℝ) ^ 8 := by
      rw [← Real.exp_nat_mul]
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hpow : Real.exp 1 ^ 3 < (3 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      linarith
    have hexp_lt : Real.exp (3 / 8 : ℝ) < 2 := by
      by_contra! hge
      have hpow := pow_le_pow_left₀ (by norm_num) hge 8
      linarith
    linarith [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2) |>.2 hexp_lt]
  have hkl_ne_top : klDiv (multivariateGaussian m₁ P₁ : Measure (EuclideanSpace ℝ (Fin 2)))
      (multivariateGaussian 0 P₂) ≠ ⊤ := by
    rw [hkl_eq]
    exact ENNReal.ofReal_ne_top
  have hkl_toReal : (klDiv (multivariateGaussian m₁ P₁ : Measure (EuclideanSpace ℝ (Fin 2)))
      (multivariateGaussian 0 P₂)).toReal = Real.log 2 - 3 / 8 := by
    rw [hkl_eq, ENNReal.toReal_ofReal hkl_pos.le]
  have hkl_lt : (klDiv (multivariateGaussian m₁ P₁ : Measure (EuclideanSpace ℝ (Fin 2)))
      (multivariateGaussian 0 P₂)).toReal < -Real.log (1 - 1 / 2) := by
    rw [hkl_toReal, show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv, neg_neg]
    linarith
  have ha_pos : 0 < ⟪a, P₂.toEuclideanLin a⟫ := by
    simpa [P₂, Matrix.toLpLin_one] using zero_lt_one.trans_eq ha_inner.symm
  have hcdf : cdf (gaussianReal 0 1) ((0 - ⟪a, (0 : EuclideanSpace ℝ (Fin 2))⟫) /
      √⟪a, P₂.toEuclideanLin a⟫) = 1 / 2 := by
    simp [TauCeti.Probability.cdf_gaussianReal_self]
  have hPos_pencil : (1 - (2 * (1 / 4 : ℝ)) • P₂).PosDef := by
    have heq : (1 - (2 * (1 / 4 : ℝ)) • P₂) = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P₂] <;> norm_num
    rw [heq]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hint_mse : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - 0‖ ^ 2)
      (multivariateGaussian m₁ P₁) := by
    have hid : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
        (multivariateGaussian m₁ P₁) :=
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 IsGaussian.memLp_two_id
    simpa only [sub_zero] using hid
  exact ⟨m₁, P₁, P₂, a, 0, 1 / 4, hP₁, hP₂, hdist, hkl_ne_top, hkl_toReal ▸ hkl_pos, hkl_lt,
    ha_pos, hcdf, by norm_num, hPos_pencil, hint_mse⟩

end Papers.arxiv_2607_16914
