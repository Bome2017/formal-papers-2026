module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando E. Betancourt, Richard Clare,
   Luis R. Pericchi, "Bounds on Intrinsic Bayes Factors and Least Favorable Intrinsic Priors for
   General Statistical Hypothesis Testing", arXiv:2607.10035, https://arxiv.org/abs/2607.10035.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intrinsic Bayes Factor Bounds and Least Favorable Intrinsic Priors: General Framework

Measure-theoretic formalization under standard Lean axioms of the general statistical hypothesis
testing framework of Fernando E. Betancourt, Richard Clare, and Luis R. Pericchi
(`arXiv:2607.10035`).
Models parametric hypotheses with reference measures on parameter spaces (permitting improper
objective priors such as Lebesgue or Jeffreys measures), establishes the training-sample
conditioning factorization for Bayes factors, develops arithmetic, geometric, harmonic, and median
Intrinsic Bayes Factors alongside empirical and theoretical training-sample upper and lower bounds,
and proves the expanded-sample representation of Least Favorable Intrinsic Priors and Least
Favorable Bayes Factors together with concrete improper-prior Gaussian witnesses.

## Main declarations

* `Papers.arxiv_2607_10035.BayesianModel`, `Papers.arxiv_2607_10035.marginalLik`,
  `Papers.arxiv_2607_10035.marginalLik_def`, `Papers.arxiv_2607_10035.marginalLik_nonneg`,
  `Papers.arxiv_2607_10035.bayesFactor`, `Papers.arxiv_2607_10035.bayesFactor_def`,
  `Papers.arxiv_2607_10035.bayesFactor_nonneg`, `Papers.arxiv_2607_10035.bayesFactor_pos`,
  `Papers.arxiv_2607_10035.bayesFactor_eq_inv`, `Papers.arxiv_2607_10035.bayesFactor_mul_inv`:
  measure-theoretic Bayesian models, marginal likelihoods, and Bayes factor reciprocity.
* `Papers.arxiv_2607_10035.posteriorPrior`, `Papers.arxiv_2607_10035.posteriorPrior_def`,
  `Papers.arxiv_2607_10035.posteriorPrior_nonneg`,
  `Papers.arxiv_2607_10035.integrable_posteriorPrior`,
  `Papers.arxiv_2607_10035.integral_posteriorPrior_eq_one`,
  `Papers.arxiv_2607_10035.posteriorModel`,
  `Papers.arxiv_2607_10035.marginalLik_posteriorModel_eq_div`,
  `Papers.arxiv_2607_10035.bayesFactor_cond_eq_mul`,
  `Papers.arxiv_2607_10035.bayesFactor_cond_pos`: posterior density normalization and the
  training-sample multiplicative decomposition of conditional Bayes factors.
* `Papers.arxiv_2607_10035.arithmeticIBF`, `Papers.arxiv_2607_10035.geometricIBF`,
  `Papers.arxiv_2607_10035.harmonicIBF`, `Papers.arxiv_2607_10035.expectedIBF`,
  `Papers.arxiv_2607_10035.medianReal`, `Papers.arxiv_2607_10035.medianIBF`,
  `Papers.arxiv_2607_10035.empiricalUpperBound`, `Papers.arxiv_2607_10035.empiricalLowerBound`,
  `Papers.arxiv_2607_10035.theoreticalUpperBound`,
  `Papers.arxiv_2607_10035.theoreticalLowerBound`: Intrinsic Bayes Factor averages and empirical
  and theoretical extremal bounds.
* `Papers.arxiv_2607_10035.empiricalLowerBound_eq_inv_empiricalUpperBound`,
  `Papers.arxiv_2607_10035.theoreticalLowerBound_eq_inv_theoreticalUpperBound`,
  `Papers.arxiv_2607_10035.arithmeticIBF_le_empiricalUpperBound`,
  `Papers.arxiv_2607_10035.geometricIBF_le_empiricalUpperBound`,
  `Papers.arxiv_2607_10035.harmonicIBF_le_empiricalUpperBound`,
  `Papers.arxiv_2607_10035.expectedIBF_le_theoreticalUpperBound`,
  `Papers.arxiv_2607_10035.medianIBF_le_empiricalUpperBound`,
  `Papers.arxiv_2607_10035.geometricIBF_le_arithmeticIBF`,
  `Papers.arxiv_2607_10035.harmonicIBF_le_geometricIBF`,
  `Papers.arxiv_2607_10035.empiricalLowerBound_le_inv_arithmeticIBF`,
  `Papers.arxiv_2607_10035.empiricalUpperBound_le_theoreticalUpperBound`,
  `Papers.arxiv_2607_10035.theoreticalLowerBound_le_empiricalLowerBound`,
  `Papers.arxiv_2607_10035.ordering_upperBounds`,
  `Papers.arxiv_2607_10035.ordering_lowerBounds`: reciprocity identities and complete dominance
  orderings among Intrinsic Bayes Factor averages, empirical bounds, and theoretical bounds.
* `Papers.arxiv_2607_10035.lfPrior`, `Papers.arxiv_2607_10035.lfMarginal`,
  `Papers.arxiv_2607_10035.lfBayesFactor`,
  `Papers.arxiv_2607_10035.lfBayesFactor_eq_bayesFactor_posteriorModel`,
  `Papers.arxiv_2607_10035.lfBayesFactor_eq_expanded`,
  `Papers.arxiv_2607_10035.exists_lfBayesFactor_ne_bayesFactor_mul_witness`,
  `Papers.arxiv_2607_10035.exists_bayesianModel_strict_ordering_bounds_witness`: Least Favorable
  Intrinsic Priors, Least Favorable Bayes Factors, the expanded-sample factorization, and
  improper-prior Gaussian separation and non-vacuity witnesses.

## Source correspondence

From `sn-article.tex` (`arXiv:2607.10035`):

* Section 1, Basic Lemma 1 (line 163): `posteriorModel`, `marginalLik_posteriorModel_eq_div`,
  `bayesFactor_cond_eq_mul`.
* Section 1, eqs. (3)–(6) and lines 166–286, 349–352: `arithmeticIBF`, `geometricIBF`,
  `harmonicIBF`, `expectedIBF`, `medianReal`, `medianIBF`, `empiricalUpperBound`,
  `empiricalLowerBound`, `theoreticalUpperBound`, `theoreticalLowerBound`,
  `empiricalLowerBound_eq_inv_empiricalUpperBound`,
  `theoreticalLowerBound_eq_inv_theoreticalUpperBound`, `arithmeticIBF_le_empiricalUpperBound`,
  `geometricIBF_le_empiricalUpperBound`, `harmonicIBF_le_empiricalUpperBound`,
  `expectedIBF_le_theoreticalUpperBound`, `medianIBF_le_empiricalUpperBound`,
  `empiricalLowerBound_le_inv_arithmeticIBF`, `empiricalUpperBound_le_theoreticalUpperBound`,
  `theoreticalLowerBound_le_empiricalLowerBound`, `ordering_upperBounds`, `ordering_lowerBounds`.
* Section 3.1, eqs. at lines 827–839: `lfPrior`, `lfMarginal`, `lfBayesFactor`.
* Section 4, eqs. at lines 1422–1434 and Proposition at lines 1438–1448:
  `lfBayesFactor_eq_bayesFactor_posteriorModel`, `lfBayesFactor_eq_expanded`,
  `exists_lfBayesFactor_ne_bayesFactor_mul_witness`,
  `exists_bayesianModel_strict_ordering_bounds_witness`.
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_2607_10035

/-! ### Measure-theoretic Bayesian models, marginal likelihoods, and Bayes factors -/

/-- A parametric Bayesian statistical model with parameter space `Θ`, observation space `Y`,
reference measure `ν` on `Θ` (permitting improper priors such as Lebesgue measure), non-negative
prior density `prior`, and non-negative likelihood function `lik`. -/
structure BayesianModel (Θ Y : Type*) [MeasurableSpace Θ] where
  /-- Non-negative (possibly improper) prior density with respect to `ν`. -/
  prior : Θ → ℝ
  /-- Reference measure on the parameter space `Θ`. -/
  ν : Measure Θ
  /-- Non-negative likelihood function `f(y | θ)`. -/
  lik : Θ → Y → ℝ
  /-- Pointwise non-negativity of the prior density. -/
  prior_nonneg : ∀ θ, 0 ≤ prior θ
  /-- Pointwise non-negativity of the likelihood function. -/
  lik_nonneg : ∀ θ y, 0 ≤ lik θ y

section BasicModel

variable {Θ Θ₁ Θ₀ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Θ₁] [MeasurableSpace Θ₀]

/-- Marginal likelihood (evidence) `m(y) = ∫ f(y | θ) π(θ) dν(θ)` of observation `y` under
Bayesian model `M`. -/
noncomputable def marginalLik (M : BayesianModel Θ Y) (y : Y) : ℝ :=
  ∫ θ, M.lik θ y * M.prior θ ∂M.ν

/-- Definitional unfolding of `marginalLik` as a Bochner integral against `M.ν`. -/
lemma marginalLik_def (M : BayesianModel Θ Y) (y : Y) :
    marginalLik M y = ∫ θ, M.lik θ y * M.prior θ ∂M.ν := rfl

/-- The marginal likelihood `marginalLik M y` is non-negative for every observation `y`. -/
theorem marginalLik_nonneg (M : BayesianModel Θ Y) (y : Y) :
    0 ≤ marginalLik M y :=
  integral_nonneg fun θ ↦ mul_nonneg (M.lik_nonneg θ y) (M.prior_nonneg θ)

/-- Bayes factor `B₁₀(y) = m₁(y) / m₀(y)` comparing model `M₁` in the numerator against model
`M₀` in the denominator at observation `y`. -/
noncomputable def bayesFactor
    (M₁ : BayesianModel Θ₁ Y) (M₀ : BayesianModel Θ₀ Y) (y : Y) : ℝ :=
  marginalLik M₁ y / marginalLik M₀ y

/-- Definitional unfolding of `bayesFactor` as the ratio of marginal likelihoods. -/
lemma bayesFactor_def (M₁ : BayesianModel Θ₁ Y) (M₀ : BayesianModel Θ₀ Y) (y : Y) :
    bayesFactor M₁ M₀ y = marginalLik M₁ y / marginalLik M₀ y := rfl

/-- Every Bayes factor between `BayesianModel`s is non-negative. -/
theorem bayesFactor_nonneg (M₁ : BayesianModel Θ₁ Y) (M₀ : BayesianModel Θ₀ Y) (y : Y) :
    0 ≤ bayesFactor M₁ M₀ y :=
  div_nonneg (marginalLik_nonneg M₁ y) (marginalLik_nonneg M₀ y)

/-- Strict positivity of `bayesFactor M₁ M₀ y` when both marginal likelihoods are positive. -/
theorem bayesFactor_pos (M₁ : BayesianModel Θ₁ Y) (M₀ : BayesianModel Θ₀ Y) (y : Y)
    (hm₁ : 0 < marginalLik M₁ y) (hm₀ : 0 < marginalLik M₀ y) :
    0 < bayesFactor M₁ M₀ y :=
  div_pos hm₁ hm₀

/-- Swapping models inverts the Bayes factor: `B₀₁(y) = (B₁₀(y))⁻¹`. -/
theorem bayesFactor_eq_inv (M₁ : BayesianModel Θ₁ Y) (M₀ : BayesianModel Θ₀ Y) (y : Y) :
    bayesFactor M₀ M₁ y = (bayesFactor M₁ M₀ y)⁻¹ :=
  (inv_div (marginalLik M₁ y) (marginalLik M₀ y)).symm

/-- Reciprocity `B₁₀(y) · B₀₁(y) = 1` whenever both marginal likelihoods are strictly positive. -/
theorem bayesFactor_mul_inv (M₁ : BayesianModel Θ₁ Y) (M₀ : BayesianModel Θ₀ Y) (y : Y)
    (hm₁ : 0 < marginalLik M₁ y) (hm₀ : 0 < marginalLik M₀ y) :
    bayesFactor M₁ M₀ y * bayesFactor M₀ M₁ y = 1 := by
  rw [bayesFactor_def, bayesFactor_def, div_mul_div_cancel₀ hm₀.ne']
  exact div_self hm₁.ne'

/-- Posterior density `π(θ | y) = f(y | θ) π(θ) / m(y)` with respect to `M.ν`, used to update an
objective or improper prior via a minimal training sample `y`. -/
noncomputable def posteriorPrior (M : BayesianModel Θ Y) (y : Y) (θ : Θ) : ℝ :=
  M.lik θ y * M.prior θ / marginalLik M y

/-- Definitional unfolding of `posteriorPrior`. -/
lemma posteriorPrior_def (M : BayesianModel Θ Y) (y : Y) (θ : Θ) :
    posteriorPrior M y θ = M.lik θ y * M.prior θ / marginalLik M y := rfl

/-- Pointwise non-negativity of the posterior density `posteriorPrior M y`. -/
theorem posteriorPrior_nonneg (M : BayesianModel Θ Y) (y : Y) (θ : Θ) :
    0 ≤ posteriorPrior M y θ :=
  div_nonneg (mul_nonneg (M.lik_nonneg θ y) (M.prior_nonneg θ)) (marginalLik_nonneg M y)

/-- Strict positivity of `marginalLik M y` implies `M.ν`-integrability of the joint density
`θ ↦ f(y | θ) π(θ)`. -/
theorem integrable_of_marginalLik_pos (M : BayesianModel Θ Y) (y : Y)
    (hm : 0 < marginalLik M y) :
    Integrable (fun θ ↦ M.lik θ y * M.prior θ) M.ν := by
  by_contra hnot
  rw [marginalLik_def, integral_undef hnot] at hm
  exact lt_irrefl 0 hm

/-- Integrability of `posteriorPrior M y` whenever `θ ↦ f(y | θ) π(θ)` is `M.ν`-integrable. -/
theorem integrable_posteriorPrior (M : BayesianModel Θ Y) (y : Y)
    (hint : Integrable (fun θ ↦ M.lik θ y * M.prior θ) M.ν) :
    Integrable (posteriorPrior M y) M.ν :=
  hint.div_const (marginalLik M y)

/-- Strict positivity of `marginalLik M y` implies `M.ν`-integrability of `posteriorPrior M y`. -/
theorem integrable_posteriorPrior_of_pos (M : BayesianModel Θ Y) (y : Y)
    (hm : 0 < marginalLik M y) :
    Integrable (posteriorPrior M y) M.ν :=
  integrable_posteriorPrior M y (integrable_of_marginalLik_pos M y hm)

/-- Proper normalization `∫ π(θ | y) dν(θ) = 1` of `posteriorPrior M y` whenever the marginal
likelihood `marginalLik M y` is strictly positive. -/
theorem integral_posteriorPrior_eq_one (M : BayesianModel Θ Y) (y : Y)
    (hm : 0 < marginalLik M y) :
    ∫ θ, posteriorPrior M y θ ∂M.ν = 1 := by
  have hdiv : ∫ θ, posteriorPrior M y θ ∂M.ν =
      (∫ θ, M.lik θ y * M.prior θ ∂M.ν) / marginalLik M y :=
    integral_div (marginalLik M y) (fun θ ↦ M.lik θ y * M.prior θ)
  rw [hdiv, ← marginalLik_def]
  exact div_self hm.ne'

/-- When `marginalLik M y` is strictly positive, `posteriorPrior M y` is both `M.ν`-integrable and
integrates to `1` with respect to `M.ν` (so it defines a proper probability density). -/
theorem integrable_and_integral_posteriorPrior_eq_one (M : BayesianModel Θ Y) (y : Y)
    (hm : 0 < marginalLik M y) :
    Integrable (posteriorPrior M y) M.ν ∧ ∫ θ, posteriorPrior M y θ ∂M.ν = 1 :=
  ⟨integrable_posteriorPrior_of_pos M y hm, integral_posteriorPrior_eq_one M y hm⟩

end BasicModel

/-! ### Training-sample posterior updating and multiplicative Bayes factor factorization -/

section TrainingSampleConditioning

variable {Θ Θ₁ Θ₀ Y_rem Y_ts : Type*}
  [MeasurableSpace Θ] [MeasurableSpace Θ₁] [MeasurableSpace Θ₀]

/-- Posterior-updated Bayesian model on remaining observations `Y_rem` given training sample `y_ts`,
using `posteriorPrior M_ts y_ts` as proper prior density against `M_ts.ν` and conditional likelihood
`likRem`. -/
noncomputable def posteriorModel
    (M_ts : BayesianModel Θ Y_ts) (y_ts : Y_ts)
    (likRem : Θ → Y_rem → ℝ) (hlikRem : ∀ θ y_rem, 0 ≤ likRem θ y_rem) :
    BayesianModel Θ Y_rem where
  prior := posteriorPrior M_ts y_ts
  ν := M_ts.ν
  lik := likRem
  prior_nonneg := by intro θ; exact posteriorPrior_nonneg M_ts y_ts θ
  lik_nonneg := hlikRem

@[simp, grind =]
lemma posteriorModel_prior (M_ts : BayesianModel Θ Y_ts) (y_ts : Y_ts)
    (likRem : Θ → Y_rem → ℝ) (hlikRem : ∀ θ y_rem, 0 ≤ likRem θ y_rem) :
    (posteriorModel M_ts y_ts likRem hlikRem).prior = posteriorPrior M_ts y_ts := rfl

@[simp, grind =]
lemma posteriorModel_ν (M_ts : BayesianModel Θ Y_ts) (y_ts : Y_ts)
    (likRem : Θ → Y_rem → ℝ) (hlikRem : ∀ θ y_rem, 0 ≤ likRem θ y_rem) :
    (posteriorModel M_ts y_ts likRem hlikRem).ν = M_ts.ν := rfl

@[simp, grind =]
lemma posteriorModel_lik (M_ts : BayesianModel Θ Y_ts) (y_ts : Y_ts)
    (likRem : Θ → Y_rem → ℝ) (hlikRem : ∀ θ y_rem, 0 ≤ likRem θ y_rem) :
    (posteriorModel M_ts y_ts likRem hlikRem).lik = likRem := rfl

/-- Under likelihood factorization `f(y_rem, y_ts | θ) = f(y_rem | θ, y_ts) f(y_ts | θ)` and
shared prior and reference measure, the predictive marginal likelihood under `posteriorModel`
equals the joint marginal likelihood divided by the training-sample marginal likelihood. -/
theorem marginalLik_posteriorModel_eq_div
    (M_joint : BayesianModel Θ (Y_rem × Y_ts))
    (M_ts : BayesianModel Θ Y_ts)
    (likRem : Θ → Y_rem → ℝ) (hlikRem : ∀ θ y_rem, 0 ≤ likRem θ y_rem)
    (y_rem : Y_rem) (y_ts : Y_ts)
    (hlik : ∀ θ, M_joint.lik θ (y_rem, y_ts) = likRem θ y_rem * M_ts.lik θ y_ts)
    (hprior : M_joint.prior = M_ts.prior)
    (hν : M_joint.ν = M_ts.ν)
    (hm_ts : 0 < marginalLik M_ts y_ts) :
    marginalLik (posteriorModel M_ts y_ts likRem hlikRem) y_rem =
      marginalLik M_joint (y_rem, y_ts) / marginalLik M_ts y_ts := by
  rw [eq_div_iff hm_ts.ne', marginalLik_def (posteriorModel M_ts y_ts likRem hlikRem),
    posteriorModel_lik, posteriorModel_prior, posteriorModel_ν, ← integral_mul_const,
    marginalLik_def M_joint, hprior, hν]
  congr 1
  ext θ
  rw [posteriorPrior_def, hlik θ]
  have hmul := div_mul_cancel₀ (M_ts.lik θ y_ts * M_ts.prior θ) hm_ts.ne'
  calc
    likRem θ y_rem * (M_ts.lik θ y_ts * M_ts.prior θ / marginalLik M_ts y_ts) *
        marginalLik M_ts y_ts
      = likRem θ y_rem * ((M_ts.lik θ y_ts * M_ts.prior θ / marginalLik M_ts y_ts) *
          marginalLik M_ts y_ts) := by ring
    _ = likRem θ y_rem * (M_ts.lik θ y_ts * M_ts.prior θ) := by rw [hmul]
    _ = likRem θ y_rem * M_ts.lik θ y_ts * M_ts.prior θ := by ring

/-- Multiplicative training-sample decomposition of conditional Bayes factors (Berger and Pericchi):
when joint likelihoods factor through `likRem₁` and `likRem₀` with matching priors and reference
measures and positive marginal likelihood denominators,
`B₁₀(y_rem | y_ts) = B₁₀^N(y_rem, y_ts) · B₀₁^N(y_ts)`. -/
theorem bayesFactor_cond_eq_mul
    (M₁_joint : BayesianModel Θ₁ (Y_rem × Y_ts)) (M₁_ts : BayesianModel Θ₁ Y_ts)
    (likRem₁ : Θ₁ → Y_rem → ℝ) (hlikRem₁ : ∀ θ y_rem, 0 ≤ likRem₁ θ y_rem)
    (M₀_joint : BayesianModel Θ₀ (Y_rem × Y_ts)) (M₀_ts : BayesianModel Θ₀ Y_ts)
    (likRem₀ : Θ₀ → Y_rem → ℝ) (hlikRem₀ : ∀ θ y_rem, 0 ≤ likRem₀ θ y_rem)
    (y_rem : Y_rem) (y_ts : Y_ts)
    (hlik₁ : ∀ θ, M₁_joint.lik θ (y_rem, y_ts) = likRem₁ θ y_rem * M₁_ts.lik θ y_ts)
    (hprior₁ : M₁_joint.prior = M₁_ts.prior) (hν₁ : M₁_joint.ν = M₁_ts.ν)
    (hlik₀ : ∀ θ, M₀_joint.lik θ (y_rem, y_ts) = likRem₀ θ y_rem * M₀_ts.lik θ y_ts)
    (hprior₀ : M₀_joint.prior = M₀_ts.prior) (hν₀ : M₀_joint.ν = M₀_ts.ν)
    (hm₁_ts : 0 < marginalLik M₁_ts y_ts)
    (hm₀_ts : 0 < marginalLik M₀_ts y_ts)
    (hm₀_joint : 0 < marginalLik M₀_joint (y_rem, y_ts)) :
    bayesFactor (posteriorModel M₁_ts y_ts likRem₁ hlikRem₁)
        (posteriorModel M₀_ts y_ts likRem₀ hlikRem₀) y_rem =
      bayesFactor M₁_joint M₀_joint (y_rem, y_ts) * bayesFactor M₀_ts M₁_ts y_ts := by
  rw [bayesFactor_def,
    marginalLik_posteriorModel_eq_div M₁_joint M₁_ts likRem₁ hlikRem₁ y_rem y_ts
      hlik₁ hprior₁ hν₁ hm₁_ts,
    marginalLik_posteriorModel_eq_div M₀_joint M₀_ts likRem₀ hlikRem₀ y_rem y_ts
      hlik₀ hprior₀ hν₀ hm₀_ts,
    bayesFactor_def, bayesFactor_def]
  have hm₁_ne : marginalLik M₁_ts y_ts ≠ 0 := hm₁_ts.ne'
  have hm₀_ne : marginalLik M₀_ts y_ts ≠ 0 := hm₀_ts.ne'
  have hm₀j_ne : marginalLik M₀_joint (y_rem, y_ts) ≠ 0 := hm₀_joint.ne'
  field_simp [hm₁_ne, hm₀_ne, hm₀j_ne]

/-- Strict positivity of the conditional Bayes factor when both joint and training-sample marginal
likelihoods are strictly positive. -/
theorem bayesFactor_cond_pos
    (M₁_joint : BayesianModel Θ₁ (Y_rem × Y_ts)) (M₁_ts : BayesianModel Θ₁ Y_ts)
    (likRem₁ : Θ₁ → Y_rem → ℝ) (hlikRem₁ : ∀ θ y_rem, 0 ≤ likRem₁ θ y_rem)
    (M₀_joint : BayesianModel Θ₀ (Y_rem × Y_ts)) (M₀_ts : BayesianModel Θ₀ Y_ts)
    (likRem₀ : Θ₀ → Y_rem → ℝ) (hlikRem₀ : ∀ θ y_rem, 0 ≤ likRem₀ θ y_rem)
    (y_rem : Y_rem) (y_ts : Y_ts)
    (hlik₁ : ∀ θ, M₁_joint.lik θ (y_rem, y_ts) = likRem₁ θ y_rem * M₁_ts.lik θ y_ts)
    (hprior₁ : M₁_joint.prior = M₁_ts.prior) (hν₁ : M₁_joint.ν = M₁_ts.ν)
    (hlik₀ : ∀ θ, M₀_joint.lik θ (y_rem, y_ts) = likRem₀ θ y_rem * M₀_ts.lik θ y_ts)
    (hprior₀ : M₀_joint.prior = M₀_ts.prior) (hν₀ : M₀_joint.ν = M₀_ts.ν)
    (hm₁_ts : 0 < marginalLik M₁_ts y_ts)
    (hm₀_ts : 0 < marginalLik M₀_ts y_ts)
    (hm₁_joint : 0 < marginalLik M₁_joint (y_rem, y_ts))
    (hm₀_joint : 0 < marginalLik M₀_joint (y_rem, y_ts)) :
    0 < bayesFactor (posteriorModel M₁_ts y_ts likRem₁ hlikRem₁)
        (posteriorModel M₀_ts y_ts likRem₀ hlikRem₀) y_rem := by
  rw [bayesFactor_cond_eq_mul M₁_joint M₁_ts likRem₁ hlikRem₁ M₀_joint M₀_ts likRem₀ hlikRem₀
    y_rem y_ts hlik₁ hprior₁ hν₁ hlik₀ hprior₀ hν₀ hm₁_ts hm₀_ts hm₀_joint]
  exact mul_pos (bayesFactor_pos M₁_joint M₀_joint (y_rem, y_ts) hm₁_joint hm₀_joint)
    (bayesFactor_pos M₀_ts M₁_ts y_ts hm₀_ts hm₁_ts)

end TrainingSampleConditioning

/-! ### Intrinsic Bayes Factor averages and empirical and theoretical extremal bounds -/

section IBFAveragesAndBounds

variable {Y_ts : Type*}

/-- Arithmetic Intrinsic Bayes Factor
`B₁₀^{AI}(y) = B₁₀^N(y) · ((∑_{x ∈ samples} B₀₁^N(x)) / |samples|)` over a finite collection of
minimal training samples. -/
noncomputable def arithmeticIBF
    (b10_y : ℝ) (samples : Finset Y_ts) (b01_ts : Y_ts → ℝ) : ℝ :=
  b10_y * ((∑ x ∈ samples, b01_ts x) / (samples.card : ℝ))

/-- Definitional unfolding of `arithmeticIBF`. -/
lemma arithmeticIBF_def (b10_y : ℝ) (samples : Finset Y_ts) (b01_ts : Y_ts → ℝ) :
    arithmeticIBF b10_y samples b01_ts =
      b10_y * ((∑ x ∈ samples, b01_ts x) / (samples.card : ℝ)) := rfl

/-- Geometric Intrinsic Bayes Factor
`B₁₀^{GI}(y) = B₁₀^N(y) · (∏_{x ∈ samples} B₀₁^N(x))^{1 / |samples|}` over a finite collection
of minimal training samples. -/
noncomputable def geometricIBF
    (b10_y : ℝ) (samples : Finset Y_ts) (b01_ts : Y_ts → ℝ) : ℝ :=
  b10_y * (∏ x ∈ samples, b01_ts x) ^ ((samples.card : ℝ)⁻¹)

/-- Definitional unfolding of `geometricIBF`. -/
lemma geometricIBF_def (b10_y : ℝ) (samples : Finset Y_ts) (b01_ts : Y_ts → ℝ) :
    geometricIBF b10_y samples b01_ts =
      b10_y * (∏ x ∈ samples, b01_ts x) ^ ((samples.card : ℝ)⁻¹) := rfl

/-- Harmonic Intrinsic Bayes Factor
`B₁₀^{HI}(y) = B₁₀^N(y) · (|samples| / ∑_{x ∈ samples} (B₀₁^N(x))⁻¹)` over a finite collection
of minimal training samples. -/
noncomputable def harmonicIBF
    (b10_y : ℝ) (samples : Finset Y_ts) (b01_ts : Y_ts → ℝ) : ℝ :=
  b10_y * ((samples.card : ℝ) / ∑ x ∈ samples, (b01_ts x)⁻¹)

/-- Definitional unfolding of `harmonicIBF`. -/
lemma harmonicIBF_def (b10_y : ℝ) (samples : Finset Y_ts) (b01_ts : Y_ts → ℝ) :
    harmonicIBF b10_y samples b01_ts =
      b10_y * ((samples.card : ℝ) / ∑ x ∈ samples, (b01_ts x)⁻¹) := rfl

/-- Expected Intrinsic Bayes Factor
`B₁₀^{EI}(y) = B₁₀^N(y) · ∫ B₀₁^N(x) dP(x)` under a predictive probability measure `P` over
theoretical training samples. -/
noncomputable def expectedIBF
    [MeasurableSpace Y_ts] (b10_y : ℝ) (P : Measure Y_ts) (b01_ts : Y_ts → ℝ) : ℝ :=
  b10_y * ∫ x, b01_ts x ∂P

/-- Definitional unfolding of `expectedIBF`. -/
lemma expectedIBF_def
    [MeasurableSpace Y_ts] (b10_y : ℝ) (P : Measure Y_ts) (b01_ts : Y_ts → ℝ) :
    expectedIBF b10_y P b01_ts = b10_y * ∫ x, b01_ts x ∂P := rfl

/-- Sample median of a list of real numbers `s`: evaluates to `0` on the empty list, to the middle
entry of the nondecreasingly sorted permutation of `s` when `s.length` is odd, and to the average
of the two central entries of the nondecreasingly sorted permutation of `s` when `s.length` is
even. -/
noncomputable def medianReal (s : List ℝ) : ℝ :=
  let l := (s : Multiset ℝ).sort (· ≤ ·)
  if h0 : l.length = 0 then 0
  else if l.length % 2 = 1 then
    l[l.length / 2]'(Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide))
  else
    (l[l.length / 2 - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _)
        (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide))) +
      l[l.length / 2]'(Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide))) / 2

@[simp, grind =]
lemma medianReal_nil : medianReal [] = 0 := by
  simp [medianReal]

@[simp, grind =]
lemma medianReal_singleton (x : ℝ) : medianReal [x] = x := by
  simp [medianReal]

/-- Permutation invariance of `medianReal`: any two permutation-equivalent lists have the same
sample median. -/
theorem medianReal_perm {s₁ s₂ : List ℝ} (h : s₁.Perm s₂) :
    medianReal s₁ = medianReal s₂ := by
  have hm : (s₁ : Multiset ℝ) = (s₂ : Multiset ℝ) := Multiset.coe_eq_coe.mpr h
  simp only [medianReal, hm]

/-- On any nonempty list `s` bounded above by `B`, `medianReal s ≤ B`. -/
theorem medianReal_le {s : List ℝ} {B : ℝ} (hs : s ≠ []) (hB : ∀ x ∈ s, x ≤ B) :
    medianReal s ≤ B := by
  unfold medianReal
  dsimp only
  split_ifs with h0 hodd
  · exfalso
    have hlen : ((s : Multiset ℝ).sort (· ≤ ·)).length = s.length := by simp
    exact List.length_pos_iff.mpr hs |>.ne' (hlen ▸ h0)
  · have hm : ((s : Multiset ℝ).sort (· ≤ ·))[((s : Multiset ℝ).sort (· ≤ ·)).length / 2]'(
        Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)) ∈ (s : Multiset ℝ).sort (· ≤ ·) :=
      List.getElem_mem _
    exact hB _ ((Multiset.mem_sort (· ≤ ·)).mp hm)
  · have hm1 : ((s : Multiset ℝ).sort (· ≤ ·))[((s : Multiset ℝ).sort (· ≤ ·)).length / 2 - 1]'(
        Nat.lt_of_le_of_lt (Nat.sub_le _ _)
          (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide))) ∈
        (s : Multiset ℝ).sort (· ≤ ·) := List.getElem_mem _
    have hm2 : ((s : Multiset ℝ).sort (· ≤ ·))[((s : Multiset ℝ).sort (· ≤ ·)).length / 2]'(
        Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)) ∈ (s : Multiset ℝ).sort (· ≤ ·) :=
      List.getElem_mem _
    have ha := hB _ ((Multiset.mem_sort (· ≤ ·)).mp hm1)
    have hb := hB _ ((Multiset.mem_sort (· ≤ ·)).mp hm2)
    linarith

/-- On any nonempty list `s` bounded below by `A`, `A ≤ medianReal s`. -/
theorem le_medianReal {s : List ℝ} {A : ℝ} (hs : s ≠ []) (hA : ∀ x ∈ s, A ≤ x) :
    A ≤ medianReal s := by
  unfold medianReal
  dsimp only
  split_ifs with h0 hodd
  · exfalso
    have hlen : ((s : Multiset ℝ).sort (· ≤ ·)).length = s.length := by simp
    exact List.length_pos_iff.mpr hs |>.ne' (hlen ▸ h0)
  · have hm : ((s : Multiset ℝ).sort (· ≤ ·))[((s : Multiset ℝ).sort (· ≤ ·)).length / 2]'(
        Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)) ∈ (s : Multiset ℝ).sort (· ≤ ·) :=
      List.getElem_mem _
    exact hA _ ((Multiset.mem_sort (· ≤ ·)).mp hm)
  · have hm1 : ((s : Multiset ℝ).sort (· ≤ ·))[((s : Multiset ℝ).sort (· ≤ ·)).length / 2 - 1]'(
        Nat.lt_of_le_of_lt (Nat.sub_le _ _)
          (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide))) ∈
        (s : Multiset ℝ).sort (· ≤ ·) := List.getElem_mem _
    have hm2 : ((s : Multiset ℝ).sort (· ≤ ·))[((s : Multiset ℝ).sort (· ≤ ·)).length / 2]'(
        Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)) ∈ (s : Multiset ℝ).sort (· ≤ ·) :=
      List.getElem_mem _
    have ha := hA _ ((Multiset.mem_sort (· ≤ ·)).mp hm1)
    have hb := hA _ ((Multiset.mem_sort (· ≤ ·)).mp hm2)
    linarith

/-- Median Intrinsic Bayes Factor
`B₁₀^{MI}(y) = B₁₀^N(y) · \mathrm{median}_{x ∈ samples} B₀₁^N(x)` over a finite collection of
minimal training samples (preserving value multiplicities across distinct training samples). -/
noncomputable def medianIBF
    (b10_y : ℝ) (samples : Finset Y_ts) (b01_ts : Y_ts → ℝ) : ℝ :=
  b10_y * medianReal ((samples.val.map b01_ts).sort (· ≤ ·))

/-- Definitional unfolding of `medianIBF`. -/
lemma medianIBF_def (b10_y : ℝ) (samples : Finset Y_ts) (b01_ts : Y_ts → ℝ) :
    medianIBF b10_y samples b01_ts =
      b10_y * medianReal ((samples.val.map b01_ts).sort (· ≤ ·)) := rfl

/-- Empirical Intrinsic Bayes Factor upper bound
`UB_E = B₁₀^N(y) · \max_{x ∈ samples} B₀₁^N(x)` over observed minimal training samples. -/
noncomputable def empiricalUpperBound
    (b10_y : ℝ) (samples : Finset Y_ts) (b01_ts : Y_ts → ℝ) : ℝ :=
  b10_y * sSup (b01_ts '' (samples : Set Y_ts))

/-- Definitional unfolding of `empiricalUpperBound`. -/
lemma empiricalUpperBound_def (b10_y : ℝ) (samples : Finset Y_ts) (b01_ts : Y_ts → ℝ) :
    empiricalUpperBound b10_y samples b01_ts =
      b10_y * sSup (b01_ts '' (samples : Set Y_ts)) := rfl

/-- Empirical Intrinsic Bayes Factor lower bound
`LB_E = B₀₁^N(y) · \min_{x ∈ samples} B₁₀^N(x)` over observed minimal training samples. -/
noncomputable def empiricalLowerBound
    (b01_y : ℝ) (samples : Finset Y_ts) (b10_ts : Y_ts → ℝ) : ℝ :=
  b01_y * sInf (b10_ts '' (samples : Set Y_ts))

/-- Definitional unfolding of `empiricalLowerBound`. -/
lemma empiricalLowerBound_def (b01_y : ℝ) (samples : Finset Y_ts) (b10_ts : Y_ts → ℝ) :
    empiricalLowerBound b01_y samples b10_ts =
      b01_y * sInf (b10_ts '' (samples : Set Y_ts)) := rfl

/-- On a nonempty finite training-sample set `samples`, `empiricalUpperBound` coincides with the
finite maximum `b10_y * samples.sup' hs b01_ts`. -/
theorem empiricalUpperBound_eq_sup' (b10_y : ℝ) {samples : Finset Y_ts} (hs : samples.Nonempty)
    (b01_ts : Y_ts → ℝ) :
    empiricalUpperBound b10_y samples b01_ts = b10_y * samples.sup' hs b01_ts := by
  rw [empiricalUpperBound_def]
  congr 1
  apply le_antisymm
  · refine csSup_le (hs.to_set.image b01_ts) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.le_sup' b01_ts (Finset.mem_coe.mp hx)
  · rw [Finset.sup'_le_iff]
    intro x hx
    exact le_csSup (samples.finite_toSet.image b01_ts).bddAbove
      (Set.mem_image_of_mem b01_ts (Finset.mem_coe.mpr hx))

/-- On a nonempty finite training-sample set `samples`, `empiricalLowerBound` coincides with the
finite minimum `b01_y * samples.inf' hs b10_ts`. -/
theorem empiricalLowerBound_eq_inf' (b01_y : ℝ) {samples : Finset Y_ts} (hs : samples.Nonempty)
    (b10_ts : Y_ts → ℝ) :
    empiricalLowerBound b01_y samples b10_ts = b01_y * samples.inf' hs b10_ts := by
  rw [empiricalLowerBound_def]
  congr 1
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro x hx
    exact csInf_le (samples.finite_toSet.image b10_ts).bddBelow
      (Set.mem_image_of_mem b10_ts (Finset.mem_coe.mpr hx))
  · refine le_csInf (hs.to_set.image b10_ts) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.inf'_le b10_ts (Finset.mem_coe.mp hx)

/-- Theoretical Intrinsic Bayes Factor upper bound
`UB_T = B₁₀^N(y) · \sup_{x ∈ D^*} B₀₁^N(x)` over the theoretical training-sample space `D^*`. -/
noncomputable def theoreticalUpperBound
    (b10_y : ℝ) (D_star : Set Y_ts) (b01_ts : Y_ts → ℝ) : ℝ :=
  b10_y * sSup (b01_ts '' D_star)

/-- Definitional unfolding of `theoreticalUpperBound`. -/
lemma theoreticalUpperBound_def (b10_y : ℝ) (D_star : Set Y_ts) (b01_ts : Y_ts → ℝ) :
    theoreticalUpperBound b10_y D_star b01_ts = b10_y * sSup (b01_ts '' D_star) := rfl

/-- Theoretical Intrinsic Bayes Factor lower bound
`LB_T = B₀₁^N(y) · \inf_{x ∈ D^*} B₁₀^N(x)` over the theoretical training-sample space `D^*`. -/
noncomputable def theoreticalLowerBound
    (b01_y : ℝ) (D_star : Set Y_ts) (b10_ts : Y_ts → ℝ) : ℝ :=
  b01_y * sInf (b10_ts '' D_star)

/-- Definitional unfolding of `theoreticalLowerBound`. -/
lemma theoreticalLowerBound_def (b01_y : ℝ) (D_star : Set Y_ts) (b10_ts : Y_ts → ℝ) :
    theoreticalLowerBound b01_y D_star b10_ts = b01_y * sInf (b10_ts '' D_star) := rfl

private lemma sInf_inv_eq_inv_sSup {D_star : Set Y_ts} {b01_ts b10_ts : Y_ts → ℝ}
    (hD : D_star.Nonempty) (hbdd : BddAbove (b01_ts '' D_star))
    (hb_ts : ∀ x ∈ D_star, b10_ts x = (b01_ts x)⁻¹)
    (hpos_ts : ∀ x ∈ D_star, 0 < b01_ts x) :
    sInf (b10_ts '' D_star) = (sSup (b01_ts '' D_star))⁻¹ ∧ 0 < sSup (b01_ts '' D_star) := by
  obtain ⟨x₀, hx₀⟩ := hD
  have hne : D_star.Nonempty := ⟨x₀, hx₀⟩
  have hSup_pos : 0 < sSup (b01_ts '' D_star) :=
    lt_of_lt_of_le (hpos_ts x₀ hx₀) (le_csSup hbdd (Set.mem_image_of_mem _ hx₀))
  have hbddBelow : BddBelow (b10_ts '' D_star) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hb_ts x hx]
    exact inv_nonneg.mpr (hpos_ts x hx).le
  have hle1 : (sSup (b01_ts '' D_star))⁻¹ ≤ sInf (b10_ts '' D_star) := by
    refine le_csInf (hne.image b10_ts) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [hb_ts x hx]
    exact inv_anti₀ (hpos_ts x hx) (le_csSup hbdd (Set.mem_image_of_mem _ hx))
  have hInf_pos : 0 < sInf (b10_ts '' D_star) :=
    lt_of_lt_of_le (inv_pos.mpr hSup_pos) hle1
  have hSup_le : sSup (b01_ts '' D_star) ≤ (sInf (b10_ts '' D_star))⁻¹ := by
    refine csSup_le (hne.image b01_ts) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hinf_le : sInf (b10_ts '' D_star) ≤ (b01_ts x)⁻¹ := by
      rw [← hb_ts x hx]
      exact csInf_le hbddBelow (Set.mem_image_of_mem _ hx)
    simpa only [inv_inv] using inv_anti₀ hInf_pos hinf_le
  have hle2 : sInf (b10_ts '' D_star) ≤ (sSup (b01_ts '' D_star))⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hSup_pos hSup_le
  exact ⟨le_antisymm hle2 hle1, hSup_pos⟩

/-- Theoretical bound reciprocity `LB_T = (UB_T)⁻¹` when `B₀₁(y) = (B₁₀(y))⁻¹` with `B₁₀(y) > 0`
and `B₁₀(x) = (B₀₁(x))⁻¹` with `B₀₁(x) > 0` bounded above on nonempty `D^*`. -/
theorem theoreticalLowerBound_eq_inv_theoreticalUpperBound
    {b10_y b01_y : ℝ} {D_star : Set Y_ts} {b01_ts b10_ts : Y_ts → ℝ}
    (hb_y : b01_y = b10_y⁻¹) (hb10_y : 0 < b10_y)
    (hD : D_star.Nonempty) (hbdd : BddAbove (b01_ts '' D_star))
    (hb_ts : ∀ x ∈ D_star, b10_ts x = (b01_ts x)⁻¹)
    (hpos_ts : ∀ x ∈ D_star, 0 < b01_ts x) :
    theoreticalLowerBound b01_y D_star b10_ts =
      (theoreticalUpperBound b10_y D_star b01_ts)⁻¹ := by
  obtain ⟨hInf, hSup_pos⟩ := sInf_inv_eq_inv_sSup hD hbdd hb_ts hpos_ts
  rw [theoreticalLowerBound_def, theoreticalUpperBound_def, hb_y, hInf]
  have hprod : b10_y⁻¹ * (sSup (b01_ts '' D_star))⁻¹ * (b10_y * sSup (b01_ts '' D_star)) = 1 := by
    calc
      b10_y⁻¹ * (sSup (b01_ts '' D_star))⁻¹ * (b10_y * sSup (b01_ts '' D_star))
        = (b10_y⁻¹ * b10_y) * ((sSup (b01_ts '' D_star))⁻¹ * sSup (b01_ts '' D_star)) := by ring
      _ = 1 * 1 := by rw [inv_mul_cancel₀ hb10_y.ne', inv_mul_cancel₀ hSup_pos.ne']
      _ = 1 := mul_one 1
  exact eq_inv_of_mul_eq_one_left hprod

/-- Empirical bound reciprocity `LB_E = (UB_E)⁻¹` on a nonempty finite training-sample set
`samples` when `B₀₁(y) = (B₁₀(y))⁻¹` with `B₁₀(y) > 0` and `B₁₀(x) = (B₀₁(x))⁻¹` with
`B₀₁(x) > 0` on `samples`. -/
theorem empiricalLowerBound_eq_inv_empiricalUpperBound
    {b10_y b01_y : ℝ} {samples : Finset Y_ts} {b01_ts b10_ts : Y_ts → ℝ}
    (hs : samples.Nonempty) (hb_y : b01_y = b10_y⁻¹) (hb10_y : 0 < b10_y)
    (hb_ts : ∀ x ∈ samples, b10_ts x = (b01_ts x)⁻¹)
    (hpos_ts : ∀ x ∈ samples, 0 < b01_ts x) :
    empiricalLowerBound b01_y samples b10_ts =
      (empiricalUpperBound b10_y samples b01_ts)⁻¹ :=
  theoreticalLowerBound_eq_inv_theoreticalUpperBound hb_y hb10_y hs.to_set
    (samples.finite_toSet.image b01_ts).bddAbove
    (fun x hx ↦ hb_ts x (Finset.mem_coe.mp hx))
    (fun x hx ↦ hpos_ts x (Finset.mem_coe.mp hx))

private lemma le_sSup_samples {samples : Finset Y_ts} {b01_ts : Y_ts → ℝ} {x : Y_ts}
    (hx : x ∈ samples) :
    b01_ts x ≤ sSup (b01_ts '' (samples : Set Y_ts)) :=
  le_csSup (samples.finite_toSet.image b01_ts).bddAbove
    (Set.mem_image_of_mem b01_ts (Finset.mem_coe.mpr hx))

/-- The Arithmetic Intrinsic Bayes Factor does not exceed the empirical upper bound:
`B₁₀^{AI}(y) ≤ UB_E`. -/
theorem arithmeticIBF_le_empiricalUpperBound
    {b10_y : ℝ} {samples : Finset Y_ts} {b01_ts : Y_ts → ℝ}
    (hs : samples.Nonempty) (hb10_y : 0 ≤ b10_y) :
    arithmeticIBF b10_y samples b01_ts ≤ empiricalUpperBound b10_y samples b01_ts := by
  rw [arithmeticIBF_def, empiricalUpperBound_def]
  refine mul_le_mul_of_nonneg_left ?_ hb10_y
  have hcard : (0 : ℝ) < (samples.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  rw [div_le_iff₀ hcard]
  calc
    ∑ x ∈ samples, b01_ts x
      ≤ ∑ _x ∈ samples, sSup (b01_ts '' (samples : Set Y_ts)) :=
        Finset.sum_le_sum fun x hx ↦ le_sSup_samples hx
    _ = sSup (b01_ts '' (samples : Set Y_ts)) * (samples.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The Geometric Intrinsic Bayes Factor does not exceed the Arithmetic Intrinsic Bayes Factor
when `b10_y ≥ 0` and all training-sample factors `b01_ts x` are non-negative. -/
theorem geometricIBF_le_arithmeticIBF
    {b10_y : ℝ} {samples : Finset Y_ts} {b01_ts : Y_ts → ℝ}
    (hs : samples.Nonempty) (hb10_y : 0 ≤ b10_y)
    (hnonneg_ts : ∀ x ∈ samples, 0 ≤ b01_ts x) :
    geometricIBF b10_y samples b01_ts ≤ arithmeticIBF b10_y samples b01_ts := by
  rw [geometricIBF_def, arithmeticIBF_def]
  refine mul_le_mul_of_nonneg_left ?_ hb10_y
  have hcard : (0 : ℝ) < (samples.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hw : ∀ x ∈ samples, 0 ≤ (samples.card : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hcard.le
  have hsum_w : ∑ _x ∈ samples, (samples.card : ℝ)⁻¹ = 1 := by
    simp [mul_inv_cancel₀ hcard.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted samples (fun _ ↦ (samples.card : ℝ)⁻¹)
    b01_ts hw hsum_w hnonneg_ts
  have hprod : ∏ x ∈ samples, b01_ts x ^ ((samples.card : ℝ)⁻¹) =
      (∏ x ∈ samples, b01_ts x) ^ ((samples.card : ℝ)⁻¹) :=
    Real.finsetProd_rpow samples b01_ts hnonneg_ts ((samples.card : ℝ)⁻¹)
  have hsum : ∑ x ∈ samples, (samples.card : ℝ)⁻¹ * b01_ts x =
      (∑ x ∈ samples, b01_ts x) / (samples.card : ℝ) := by
    rw [← Finset.mul_sum, div_eq_inv_mul]
  rwa [hprod, hsum] at hamgm

/-- The Geometric Intrinsic Bayes Factor does not exceed the empirical upper bound:
`B₁₀^{GI}(y) ≤ UB_E`. -/
theorem geometricIBF_le_empiricalUpperBound
    {b10_y : ℝ} {samples : Finset Y_ts} {b01_ts : Y_ts → ℝ}
    (hs : samples.Nonempty) (hb10_y : 0 ≤ b10_y)
    (hnonneg_ts : ∀ x ∈ samples, 0 ≤ b01_ts x) :
    geometricIBF b10_y samples b01_ts ≤ empiricalUpperBound b10_y samples b01_ts :=
  (geometricIBF_le_arithmeticIBF hs hb10_y hnonneg_ts).trans
    (arithmeticIBF_le_empiricalUpperBound hs hb10_y)

/-- The Harmonic Intrinsic Bayes Factor does not exceed the Geometric Intrinsic Bayes Factor when
`b10_y ≥ 0` and all training-sample factors `b01_ts x` are strictly positive. -/
theorem harmonicIBF_le_geometricIBF
    {b10_y : ℝ} {samples : Finset Y_ts} {b01_ts : Y_ts → ℝ}
    (hs : samples.Nonempty) (hb10_y : 0 ≤ b10_y)
    (hpos_ts : ∀ x ∈ samples, 0 < b01_ts x) :
    harmonicIBF b10_y samples b01_ts ≤ geometricIBF b10_y samples b01_ts := by
  rw [harmonicIBF_def, geometricIBF_def]
  refine mul_le_mul_of_nonneg_left ?_ hb10_y
  have hcard : (0 : ℝ) < (samples.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hinv_nonneg : ∀ x ∈ samples, 0 ≤ (b01_ts x)⁻¹ := fun x hx ↦ (inv_pos.mpr (hpos_ts x hx)).le
  have hw : ∀ x ∈ samples, 0 ≤ (samples.card : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hcard.le
  have hsum_w : ∑ _x ∈ samples, (samples.card : ℝ)⁻¹ = 1 := by
    simp [mul_inv_cancel₀ hcard.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted samples (fun _ ↦ (samples.card : ℝ)⁻¹)
    (fun x ↦ (b01_ts x)⁻¹) hw hsum_w hinv_nonneg
  have hprod_pos : 0 < ∏ x ∈ samples, b01_ts x := Finset.prod_pos hpos_ts
  have hgeom_inv : ∏ x ∈ samples, ((b01_ts x)⁻¹) ^ ((samples.card : ℝ)⁻¹) =
      ((∏ x ∈ samples, b01_ts x) ^ ((samples.card : ℝ)⁻¹))⁻¹ := by
    rw [Real.finsetProd_rpow samples (fun x ↦ (b01_ts x)⁻¹) hinv_nonneg,
      Finset.prod_inv_distrib, Real.inv_rpow hprod_pos.le]
  have hsum_inv : ∑ x ∈ samples, (samples.card : ℝ)⁻¹ * (b01_ts x)⁻¹ =
      (∑ x ∈ samples, (b01_ts x)⁻¹) / (samples.card : ℝ) := by
    rw [← Finset.mul_sum, div_eq_inv_mul]
  rw [hgeom_inv, hsum_inv] at hamgm
  have hgeom_pos : 0 < (∏ x ∈ samples, b01_ts x) ^ ((samples.card : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos hprod_pos _
  have hsum_pos : 0 < ∑ x ∈ samples, (b01_ts x)⁻¹ :=
    Finset.sum_pos (fun x hx ↦ inv_pos.mpr (hpos_ts x hx)) hs
  have hdiv_pos : 0 < (∑ x ∈ samples, (b01_ts x)⁻¹) / (samples.card : ℝ) := div_pos hsum_pos hcard
  have hinv := inv_anti₀ (inv_pos.mpr hgeom_pos) hamgm
  rwa [inv_inv, inv_div] at hinv

/-- The Harmonic Intrinsic Bayes Factor does not exceed the empirical upper bound:
`B₁₀^{HI}(y) ≤ UB_E`. -/
theorem harmonicIBF_le_empiricalUpperBound
    {b10_y : ℝ} {samples : Finset Y_ts} {b01_ts : Y_ts → ℝ}
    (hs : samples.Nonempty) (hb10_y : 0 ≤ b10_y)
    (hpos_ts : ∀ x ∈ samples, 0 < b01_ts x) :
    harmonicIBF b10_y samples b01_ts ≤ empiricalUpperBound b10_y samples b01_ts :=
  (harmonicIBF_le_geometricIBF hs hb10_y hpos_ts).trans
    (geometricIBF_le_empiricalUpperBound hs hb10_y fun x hx ↦ (hpos_ts x hx).le)

/-- The Expected Intrinsic Bayes Factor does not exceed the theoretical upper bound:
`B₁₀^{EI}(y) ≤ UB_T` whenever `P` is a probability measure supported almost surely on `D^*`
and `b01_ts` is `P`-integrable and bounded above on `D^*`. -/
theorem expectedIBF_le_theoreticalUpperBound
    [MeasurableSpace Y_ts] {b10_y : ℝ} {P : Measure Y_ts} [IsProbabilityMeasure P]
    {D_star : Set Y_ts} {b01_ts : Y_ts → ℝ} (hb10_y : 0 ≤ b10_y)
    (hsupp : ∀ᵐ x ∂P, x ∈ D_star) (hint : Integrable b01_ts P)
    (hbdd : BddAbove (b01_ts '' D_star)) :
    expectedIBF b10_y P b01_ts ≤ theoreticalUpperBound b10_y D_star b01_ts := by
  rw [expectedIBF_def, theoreticalUpperBound_def]
  refine mul_le_mul_of_nonneg_left ?_ hb10_y
  calc
    ∫ x, b01_ts x ∂P
      ≤ ∫ _x, sSup (b01_ts '' D_star) ∂P := by
        refine integral_mono_ae hint (integrable_const _) ?_
        filter_upwards [hsupp] with x hx
        exact le_csSup hbdd (Set.mem_image_of_mem b01_ts hx)
    _ = sSup (b01_ts '' D_star) := by simp

/-- The Median Intrinsic Bayes Factor does not exceed the empirical upper bound:
`B₁₀^{MI}(y) ≤ UB_E`. -/
theorem medianIBF_le_empiricalUpperBound
    {b10_y : ℝ} {samples : Finset Y_ts} {b01_ts : Y_ts → ℝ}
    (hs : samples.Nonempty) (hb10_y : 0 ≤ b10_y) :
    medianIBF b10_y samples b01_ts ≤ empiricalUpperBound b10_y samples b01_ts := by
  rw [medianIBF_def, empiricalUpperBound_def]
  refine mul_le_mul_of_nonneg_left ?_ hb10_y
  set l := (samples.val.map b01_ts).sort (· ≤ ·)
  have hl_ne : l ≠ [] := by
    apply List.length_pos_iff.mp
    simpa [l] using hs.card_pos
  refine medianReal_le hl_ne ?_
  intro v hv
  have hv_mem : v ∈ samples.val.map b01_ts := (Multiset.mem_sort (· ≤ ·)).mp hv
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hv_mem
  exact le_sSup_samples (Finset.mem_def.mpr hx)

/-- The empirical lower bound is at most the reciprocal Arithmetic Intrinsic Bayes Factor
`LB_E ≤ (B₁₀^{AI}(y))⁻¹ = B₀₁^{AI}(y)` when factors are positive and reciprocal. -/
theorem empiricalLowerBound_le_inv_arithmeticIBF
    {b10_y b01_y : ℝ} {samples : Finset Y_ts} {b01_ts b10_ts : Y_ts → ℝ}
    (hs : samples.Nonempty) (hb_y : b01_y = b10_y⁻¹) (hb10_y : 0 < b10_y)
    (hb_ts : ∀ x ∈ samples, b10_ts x = (b01_ts x)⁻¹)
    (hpos_ts : ∀ x ∈ samples, 0 < b01_ts x) :
    empiricalLowerBound b01_y samples b10_ts ≤ (arithmeticIBF b10_y samples b01_ts)⁻¹ := by
  rw [empiricalLowerBound_eq_inv_empiricalUpperBound hs hb_y hb10_y hb_ts hpos_ts]
  have haibf_pos : 0 < arithmeticIBF b10_y samples b01_ts := by
    rw [arithmeticIBF_def]
    exact mul_pos hb10_y (div_pos (Finset.sum_pos hpos_ts hs) (Nat.cast_pos.mpr hs.card_pos))
  exact inv_anti₀ haibf_pos (arithmeticIBF_le_empiricalUpperBound hs hb10_y.le)

/-- Enlarging from observed minimal training samples `samples ⊆ D^*` to the theoretical
training-sample space `D^*` increases the upper bound: `UB_E ≤ UB_T`. -/
theorem empiricalUpperBound_le_theoreticalUpperBound
    {b10_y : ℝ} {samples : Finset Y_ts} {D_star : Set Y_ts} {b01_ts : Y_ts → ℝ}
    (hs : samples.Nonempty) (hb10_y : 0 ≤ b10_y)
    (hsub : (samples : Set Y_ts) ⊆ D_star)
    (hbdd : BddAbove (b01_ts '' D_star)) :
    empiricalUpperBound b10_y samples b01_ts ≤ theoreticalUpperBound b10_y D_star b01_ts := by
  rw [empiricalUpperBound_def, theoreticalUpperBound_def]
  exact mul_le_mul_of_nonneg_left
    (csSup_le_csSup hbdd (hs.to_set.image b01_ts) (Set.image_mono hsub)) hb10_y

/-- Enlarging from observed minimal training samples `samples ⊆ D^*` to the theoretical
training-sample space `D^*` tightens (decreases) the lower bound: `LB_T ≤ LB_E`. -/
theorem theoreticalLowerBound_le_empiricalLowerBound
    {b01_y : ℝ} {samples : Finset Y_ts} {D_star : Set Y_ts} {b10_ts : Y_ts → ℝ}
    (hs : samples.Nonempty) (hb01_y : 0 ≤ b01_y)
    (hsub : (samples : Set Y_ts) ⊆ D_star)
    (hbdd : BddBelow (b10_ts '' D_star)) :
    theoreticalLowerBound b01_y D_star b10_ts ≤ empiricalLowerBound b01_y samples b10_ts := by
  rw [theoreticalLowerBound_def, empiricalLowerBound_def]
  exact mul_le_mul_of_nonneg_left
    (csInf_le_csInf hbdd (hs.to_set.image b10_ts) (Set.image_mono hsub)) hb01_y

/-- Complete upper-bound chain `B₁₀^{AI}(y) ≤ UB_E ≤ UB_T` for nonempty observed training samples
`samples ⊆ D^*` with bounded-above theoretical correction factors. -/
theorem ordering_upperBounds
    {b10_y : ℝ} {samples : Finset Y_ts} {D_star : Set Y_ts} {b01_ts : Y_ts → ℝ}
    (hs : samples.Nonempty) (hb10_y : 0 ≤ b10_y)
    (hsub : (samples : Set Y_ts) ⊆ D_star)
    (hbdd : BddAbove (b01_ts '' D_star)) :
    arithmeticIBF b10_y samples b01_ts ≤ empiricalUpperBound b10_y samples b01_ts ∧
      empiricalUpperBound b10_y samples b01_ts ≤ theoreticalUpperBound b10_y D_star b01_ts :=
  ⟨arithmeticIBF_le_empiricalUpperBound hs hb10_y,
    empiricalUpperBound_le_theoreticalUpperBound hs hb10_y hsub hbdd⟩

/-- Complete lower-bound chain `LB_T ≤ LB_E ≤ (B₁₀^{AI}(y))⁻¹` for nonempty observed training
samples `samples ⊆ D^*` under reciprocal positive Bayes factors. -/
theorem ordering_lowerBounds
    {b10_y b01_y : ℝ} {samples : Finset Y_ts} {D_star : Set Y_ts} {b01_ts b10_ts : Y_ts → ℝ}
    (hs : samples.Nonempty) (hb_y : b01_y = b10_y⁻¹) (hb10_y : 0 < b10_y)
    (hsub : (samples : Set Y_ts) ⊆ D_star)
    (hb_ts : ∀ x ∈ D_star, b10_ts x = (b01_ts x)⁻¹)
    (hpos_ts : ∀ x ∈ D_star, 0 < b01_ts x) :
    theoreticalLowerBound b01_y D_star b10_ts ≤ empiricalLowerBound b01_y samples b10_ts ∧
      empiricalLowerBound b01_y samples b10_ts ≤ (arithmeticIBF b10_y samples b01_ts)⁻¹ := by
  have hbddBelow : BddBelow (b10_ts '' D_star) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hb_ts x hx]
    exact (inv_pos.mpr (hpos_ts x hx)).le
  have hb01_nonneg : 0 ≤ b01_y := by
    rw [hb_y]
    exact inv_nonneg.mpr hb10_y.le
  refine ⟨theoreticalLowerBound_le_empiricalLowerBound hs hb01_nonneg hsub hbddBelow,
    empiricalLowerBound_le_inv_arithmeticIBF hs hb_y hb10_y ?_ ?_⟩
  · exact fun x hx ↦ hb_ts x (hsub (Finset.mem_coe.mpr hx))
  · exact fun x hx ↦ hpos_ts x (hsub (Finset.mem_coe.mpr hx))

end IBFAveragesAndBounds

/-! ### Least Favorable Intrinsic Priors and expanded-sample Bayes factor identity -/

section LeastFavorablePriors

variable {Θ Θ₁ Θ₀ Y Y_ts : Type*}
  [MeasurableSpace Θ] [MeasurableSpace Θ₁] [MeasurableSpace Θ₀]

/-- Least Favorable Intrinsic Prior density `π^{LF}(θ) = π^N(θ | y_ext)` obtained as the posterior
density of `M` given an extremal (empirical or theoretical) minimal training sample `y_ext`. -/
noncomputable def lfPrior (M : BayesianModel Θ Y_ts) (y_ext : Y_ts) (θ : Θ) : ℝ :=
  posteriorPrior M y_ext θ

/-- Definitional unfolding of `lfPrior`. -/
lemma lfPrior_def (M : BayesianModel Θ Y_ts) (y_ext : Y_ts) (θ : Θ) :
    lfPrior M y_ext θ = posteriorPrior M y_ext θ := rfl

/-- Pointwise non-negativity of `lfPrior M y_ext`. -/
theorem lfPrior_nonneg (M : BayesianModel Θ Y_ts) (y_ext : Y_ts) (θ : Θ) :
    0 ≤ lfPrior M y_ext θ :=
  posteriorPrior_nonneg M y_ext θ

/-- Proper normalization `∫ π^{LF}(θ) dν(θ) = 1` of the Least Favorable Intrinsic Prior whenever
`marginalLik M y_ext > 0`. -/
theorem integral_lfPrior_eq_one (M : BayesianModel Θ Y_ts) (y_ext : Y_ts)
    (hm : 0 < marginalLik M y_ext) :
    ∫ θ, lfPrior M y_ext θ ∂M.ν = 1 :=
  integral_posteriorPrior_eq_one M y_ext hm

/-- Least Favorable marginal likelihood `m^{LF}(y) = ∫ f(y | θ) π^{LF}(θ) dν(θ)` of observed data
`y` under `M_data` equipped with `lfPrior M_ts y_ext`. -/
noncomputable def lfMarginal
    (M_data : BayesianModel Θ Y) (M_ts : BayesianModel Θ Y_ts)
    (y : Y) (y_ext : Y_ts) : ℝ :=
  ∫ θ, M_data.lik θ y * lfPrior M_ts y_ext θ ∂M_data.ν

/-- Definitional unfolding of `lfMarginal`. -/
lemma lfMarginal_def (M_data : BayesianModel Θ Y) (M_ts : BayesianModel Θ Y_ts)
    (y : Y) (y_ext : Y_ts) :
    lfMarginal M_data M_ts y y_ext =
      ∫ θ, M_data.lik θ y * lfPrior M_ts y_ext θ ∂M_data.ν := rfl

/-- Non-negativity of the Least Favorable marginal likelihood `lfMarginal`. -/
theorem lfMarginal_nonneg (M_data : BayesianModel Θ Y) (M_ts : BayesianModel Θ Y_ts)
    (y : Y) (y_ext : Y_ts) :
    0 ≤ lfMarginal M_data M_ts y y_ext :=
  integral_nonneg fun θ ↦ mul_nonneg (M_data.lik_nonneg θ y) (lfPrior_nonneg M_ts y_ext θ)

/-- When `M_data` and `M_ts` share the same reference measure `ν`, `lfMarginal` coincides with the
predictive marginal likelihood of `posteriorModel M_ts y_ext M_data.lik`. -/
theorem lfMarginal_eq_marginalLik_posteriorModel
    (M_data : BayesianModel Θ Y) (M_ts : BayesianModel Θ Y_ts)
    (y : Y) (y_ext : Y_ts) (hν : M_data.ν = M_ts.ν) :
    lfMarginal M_data M_ts y y_ext =
      marginalLik (posteriorModel M_ts y_ext M_data.lik M_data.lik_nonneg) y := by
  rw [lfMarginal_def, marginalLik_def, hν]
  rfl

/-- Least Favorable Bayes Factor `B₁₀^{LF}(y) = m₁^{LF}(y) / m₀^{LF}(y)` comparing `M₁` against
`M₀` at observed data `y` using extremal training sample `y_ext`. -/
noncomputable def lfBayesFactor
    (M₁_data : BayesianModel Θ₁ Y) (M₁_ts : BayesianModel Θ₁ Y_ts)
    (M₀_data : BayesianModel Θ₀ Y) (M₀_ts : BayesianModel Θ₀ Y_ts)
    (y : Y) (y_ext : Y_ts) : ℝ :=
  lfMarginal M₁_data M₁_ts y y_ext / lfMarginal M₀_data M₀_ts y y_ext

/-- Definitional unfolding of `lfBayesFactor`. -/
lemma lfBayesFactor_def
    (M₁_data : BayesianModel Θ₁ Y) (M₁_ts : BayesianModel Θ₁ Y_ts)
    (M₀_data : BayesianModel Θ₀ Y) (M₀_ts : BayesianModel Θ₀ Y_ts)
    (y : Y) (y_ext : Y_ts) :
    lfBayesFactor M₁_data M₁_ts M₀_data M₀_ts y y_ext =
      lfMarginal M₁_data M₁_ts y y_ext / lfMarginal M₀_data M₀_ts y y_ext := rfl

/-- Non-negativity of `lfBayesFactor`. -/
theorem lfBayesFactor_nonneg
    (M₁_data : BayesianModel Θ₁ Y) (M₁_ts : BayesianModel Θ₁ Y_ts)
    (M₀_data : BayesianModel Θ₀ Y) (M₀_ts : BayesianModel Θ₀ Y_ts)
    (y : Y) (y_ext : Y_ts) :
    0 ≤ lfBayesFactor M₁_data M₁_ts M₀_data M₀_ts y y_ext :=
  div_nonneg (lfMarginal_nonneg M₁_data M₁_ts y y_ext) (lfMarginal_nonneg M₀_data M₀_ts y y_ext)

/-- Swapping the two hypotheses inverts `lfBayesFactor`: `B₀₁^{LF}(y) = (B₁₀^{LF}(y))⁻¹`. -/
theorem lfBayesFactor_eq_inv
    (M₁_data : BayesianModel Θ₁ Y) (M₁_ts : BayesianModel Θ₁ Y_ts)
    (M₀_data : BayesianModel Θ₀ Y) (M₀_ts : BayesianModel Θ₀ Y_ts)
    (y : Y) (y_ext : Y_ts) :
    lfBayesFactor M₀_data M₀_ts M₁_data M₁_ts y y_ext =
      (lfBayesFactor M₁_data M₁_ts M₀_data M₀_ts y y_ext)⁻¹ :=
  (inv_div _ _).symm

/-- Conditional-posterior representation `B₁₀^{LF}(y) = B₁₀(y | y_ext)` when data and
training-sample models share reference measures `M₁_data.ν = M₁_ts.ν` and `M₀_data.ν = M₀_ts.ν`. -/
theorem lfBayesFactor_eq_bayesFactor_posteriorModel
    (M₁_data : BayesianModel Θ₁ Y) (M₁_ts : BayesianModel Θ₁ Y_ts)
    (M₀_data : BayesianModel Θ₀ Y) (M₀_ts : BayesianModel Θ₀ Y_ts)
    (y : Y) (y_ext : Y_ts)
    (hν₁ : M₁_data.ν = M₁_ts.ν) (hν₀ : M₀_data.ν = M₀_ts.ν) :
    lfBayesFactor M₁_data M₁_ts M₀_data M₀_ts y y_ext =
      bayesFactor (posteriorModel M₁_ts y_ext M₁_data.lik M₁_data.lik_nonneg)
        (posteriorModel M₀_ts y_ext M₀_data.lik M₀_data.lik_nonneg) y := by
  rw [lfBayesFactor_def, bayesFactor_def,
    lfMarginal_eq_marginalLik_posteriorModel M₁_data M₁_ts y y_ext hν₁,
    lfMarginal_eq_marginalLik_posteriorModel M₀_data M₀_ts y y_ext hν₀]

/-- Expanded-sample representation of the Least Favorable Bayes Factor under conditional
independence: when `f_k(y, y_ext | θ) = f_k(y | θ) f_k(y_ext | θ)` with matching priors and
reference measures and positive marginal likelihood denominators,
`B₁₀^{LF}(y) = B₁₀^N(y, y_ext) · B₀₁^N(y_ext)`. -/
theorem lfBayesFactor_eq_expanded
    (M₁_joint : BayesianModel Θ₁ (Y × Y_ts))
    (M₁_data : BayesianModel Θ₁ Y) (M₁_ts : BayesianModel Θ₁ Y_ts)
    (M₀_joint : BayesianModel Θ₀ (Y × Y_ts))
    (M₀_data : BayesianModel Θ₀ Y) (M₀_ts : BayesianModel Θ₀ Y_ts)
    (y : Y) (y_ext : Y_ts)
    (hlik₁ : ∀ θ, M₁_joint.lik θ (y, y_ext) = M₁_data.lik θ y * M₁_ts.lik θ y_ext)
    (hprior₁ : M₁_joint.prior = M₁_ts.prior)
    (hν₁_data : M₁_data.ν = M₁_ts.ν) (hν₁_joint : M₁_joint.ν = M₁_ts.ν)
    (hlik₀ : ∀ θ, M₀_joint.lik θ (y, y_ext) = M₀_data.lik θ y * M₀_ts.lik θ y_ext)
    (hprior₀ : M₀_joint.prior = M₀_ts.prior)
    (hν₀_data : M₀_data.ν = M₀_ts.ν) (hν₀_joint : M₀_joint.ν = M₀_ts.ν)
    (hm₁_ts : 0 < marginalLik M₁_ts y_ext)
    (hm₀_ts : 0 < marginalLik M₀_ts y_ext)
    (hm₀_joint : 0 < marginalLik M₀_joint (y, y_ext)) :
    lfBayesFactor M₁_data M₁_ts M₀_data M₀_ts y y_ext =
      bayesFactor M₁_joint M₀_joint (y, y_ext) * bayesFactor M₀_ts M₁_ts y_ext := by
  rw [lfBayesFactor_eq_bayesFactor_posteriorModel M₁_data M₁_ts M₀_data M₀_ts y y_ext
    hν₁_data hν₀_data]
  exact bayesFactor_cond_eq_mul M₁_joint M₁_ts M₁_data.lik M₁_data.lik_nonneg
    M₀_joint M₀_ts M₀_data.lik M₀_data.lik_nonneg y y_ext
    hlik₁ hprior₁ hν₁_joint hlik₀ hprior₀ hν₀_joint hm₁_ts hm₀_ts hm₀_joint

end LeastFavorablePriors

/-! ### Improper-prior Gaussian separation and strict bound-ordering witnesses -/

section BenchmarkWitnesses

private noncomputable def unitNormalLik (θ z : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * (θ - z) ^ 2)

private lemma unitNormalLik_pos (θ z : ℝ) : 0 < unitNormalLik θ z := by
  unfold unitNormalLik
  positivity

private lemma unitNormalLik_nonneg (θ z : ℝ) : 0 ≤ unitNormalLik θ z :=
  (unitNormalLik_pos θ z).le

private lemma integral_unitNormalLik (z : ℝ) :
    ∫ θ : ℝ, unitNormalLik θ z * 1 = 1 := by
  have hsub : ∫ θ : ℝ, Real.exp (-(1 / 2) * (θ - z) ^ 2) =
      ∫ θ : ℝ, Real.exp (-(1 / 2) * θ ^ 2) :=
    MeasureTheory.integral_sub_right_eq_self (fun θ : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * θ ^ 2)) z
  have hgauss : ∫ θ : ℝ, Real.exp (-(1 / 2) * θ ^ 2) = Real.sqrt (2 * Real.pi) := by
    have hg := integral_gaussian (1 / 2 : ℝ)
    have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rwa [hpi] at hg
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc
    ∫ θ : ℝ, unitNormalLik θ z * 1
      = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ θ : ℝ, Real.exp (-(1 / 2) * (θ - z) ^ 2) := by
          simp only [unitNormalLik, mul_one]
          exact MeasureTheory.integral_const_mul _ _
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi) := by rw [hsub, hgauss]
    _ = 1 := inv_mul_cancel₀ hsqrt_ne

private noncomputable def improperGaussianSingle : BayesianModel ℝ ℝ where
  prior := fun _ ↦ 1
  ν := (volume : Measure ℝ)
  lik := unitNormalLik
  prior_nonneg := by intro _; positivity
  lik_nonneg := unitNormalLik_nonneg

private noncomputable def pointNullGaussianSingle : BayesianModel ℝ ℝ where
  prior := fun _ ↦ 1
  ν := Measure.dirac 0
  lik := unitNormalLik
  prior_nonneg := by intro _; positivity
  lik_nonneg := unitNormalLik_nonneg

private noncomputable def improperGaussianPair : BayesianModel ℝ (ℝ × ℝ) where
  prior := fun _ ↦ 1
  ν := (volume : Measure ℝ)
  lik := fun θ p ↦ unitNormalLik θ p.1 * unitNormalLik θ p.2
  prior_nonneg := by intro _; positivity
  lik_nonneg := fun θ p ↦ mul_nonneg (unitNormalLik_nonneg θ p.1) (unitNormalLik_nonneg θ p.2)

private noncomputable def pointNullGaussianPair : BayesianModel ℝ (ℝ × ℝ) where
  prior := fun _ ↦ 1
  ν := Measure.dirac 0
  lik := fun θ p ↦ unitNormalLik θ p.1 * unitNormalLik θ p.2
  prior_nonneg := by intro _; positivity
  lik_nonneg := fun θ p ↦ mul_nonneg (unitNormalLik_nonneg θ p.1) (unitNormalLik_nonneg θ p.2)

private lemma marginalLik_improperGaussianSingle (z : ℝ) :
    marginalLik improperGaussianSingle z = 1 :=
  integral_unitNormalLik z

private lemma marginalLik_pointNullGaussianSingle (z : ℝ) :
    marginalLik pointNullGaussianSingle z =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * z ^ 2) := by
  rw [marginalLik_def]
  simp only [pointNullGaussianSingle, integral_dirac, mul_one, unitNormalLik]
  congr 2
  ring

private lemma marginalLik_pointNullGaussianPair (p : ℝ × ℝ) :
    marginalLik pointNullGaussianPair p = unitNormalLik 0 p.1 * unitNormalLik 0 p.2 := by
  rw [marginalLik_def]
  simp [pointNullGaussianPair]

private lemma marginalLik_improperGaussianPair (a b : ℝ) :
    marginalLik improperGaussianPair (a, b) =
      (2 * Real.pi)⁻¹ * Real.exp (-(a - b) ^ 2 / 4) * Real.sqrt Real.pi := by
  rw [marginalLik_def]
  have hν : improperGaussianPair.ν = (volume : Measure ℝ) := rfl
  have hfun : (fun θ : ℝ ↦ improperGaussianPair.lik θ (a, b) * improperGaussianPair.prior θ) =
      fun θ : ℝ ↦ ((2 * Real.pi)⁻¹ * Real.exp (-(a - b) ^ 2 / 4)) *
        Real.exp (-1 * (θ - (a + b) / 2) ^ 2) := by
    ext θ
    simp only [improperGaussianPair, unitNormalLik, mul_one]
    have hsq : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    have hexp : -(1 / 2 : ℝ) * (θ - a) ^ 2 + -(1 / 2 : ℝ) * (θ - b) ^ 2 =
        -(a - b) ^ 2 / 4 + -1 * (θ - (a + b) / 2) ^ 2 := by ring
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * (θ - a) ^ 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * (θ - b) ^ 2))
        = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
            (Real.exp (-(1 / 2) * (θ - a) ^ 2) * Real.exp (-(1 / 2) * (θ - b) ^ 2)) := by ring
      _ = (2 * Real.pi)⁻¹ * Real.exp (-(a - b) ^ 2 / 4 + -1 * (θ - (a + b) / 2) ^ 2) := by
            rw [hsq, ← Real.exp_add, hexp]
      _ = (2 * Real.pi)⁻¹ * Real.exp (-(a - b) ^ 2 / 4) *
            Real.exp (-1 * (θ - (a + b) / 2) ^ 2) := by
            rw [Real.exp_add]; ring
  rw [hν, hfun, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun θ : ℝ ↦ Real.exp (-1 * θ ^ 2)) ((a + b) / 2),
    integral_gaussian 1, div_one]

private lemma bayesFactor_pointNull_improper_single (x : ℝ) :
    bayesFactor pointNullGaussianSingle improperGaussianSingle x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * x ^ 2) := by
  rw [bayesFactor_def, marginalLik_pointNullGaussianSingle, marginalLik_improperGaussianSingle,
    div_one]

private lemma bddAbove_bayesFactor_pointNull_improper_univ :
    BddAbove ((bayesFactor pointNullGaussianSingle improperGaussianSingle) '' Set.univ) := by
  refine ⟨(Real.sqrt (2 * Real.pi))⁻¹, ?_⟩
  rintro _ ⟨x, -, rfl⟩
  rw [bayesFactor_pointNull_improper_single]
  have hneg : -(1 / 2 : ℝ) * x ^ 2 ≤ 0 := by nlinarith [sq_nonneg x]
  have hexp_le : Real.exp (-(1 / 2 : ℝ) * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr hneg
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * x ^ 2)
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _

private lemma bayesFactor_improper_pointNull_pair_pos (a b : ℝ) :
    0 < bayesFactor improperGaussianPair pointNullGaussianPair (a, b) := by
  apply bayesFactor_pos
  · rw [marginalLik_improperGaussianPair]; positivity
  · rw [marginalLik_pointNullGaussianPair]
    exact mul_pos (unitNormalLik_pos 0 a) (unitNormalLik_pos 0 b)

/-- Concrete witness on nontrivial continuous parameter spaces (`Θ₁ = Θ₀ = ℝ`, with improper
Lebesgue prior `M₁.ν = volume` under the alternative and point-null `Measure.dirac 0` under the
null) showing that all hypotheses of `lfBayesFactor_eq_expanded` hold while the Least Favorable
Bayes Factor `B₁₀^{LF}(y)` strictly differs from the unexpanded intrinsic-bound product
`B₁₀^N(y) · B₀₁^N(y_ext)`. -/
theorem exists_lfBayesFactor_ne_bayesFactor_mul_witness :
    ∃ (M₁_joint : BayesianModel ℝ (ℝ × ℝ))
      (M₁_data M₁_ts : BayesianModel ℝ ℝ)
      (M₀_joint : BayesianModel ℝ (ℝ × ℝ))
      (M₀_data M₀_ts : BayesianModel ℝ ℝ)
      (y y_ext : ℝ),
      M₁_data.ν = (volume : Measure ℝ) ∧
      (∀ θ, M₁_joint.lik θ (y, y_ext) = M₁_data.lik θ y * M₁_ts.lik θ y_ext) ∧
      M₁_joint.prior = M₁_ts.prior ∧ M₁_data.ν = M₁_ts.ν ∧ M₁_joint.ν = M₁_ts.ν ∧
      (∀ θ, M₀_joint.lik θ (y, y_ext) = M₀_data.lik θ y * M₀_ts.lik θ y_ext) ∧
      M₀_joint.prior = M₀_ts.prior ∧ M₀_data.ν = M₀_ts.ν ∧ M₀_joint.ν = M₀_ts.ν ∧
      0 < marginalLik M₁_ts y_ext ∧
      0 < marginalLik M₀_ts y_ext ∧
      0 < marginalLik M₀_joint (y, y_ext) ∧
      lfBayesFactor M₁_data M₁_ts M₀_data M₀_ts y y_ext ≠
        bayesFactor M₁_data M₀_data y * bayesFactor M₀_ts M₁_ts y_ext := by
  refine ⟨improperGaussianPair, improperGaussianSingle, improperGaussianSingle,
    pointNullGaussianPair, pointNullGaussianSingle, pointNullGaussianSingle, 2, 0,
    rfl, fun _ ↦ rfl, rfl, rfl, rfl, fun _ ↦ rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [marginalLik_improperGaussianSingle]; norm_num
  · rw [marginalLik_pointNullGaussianSingle]; positivity
  · rw [marginalLik_pointNullGaussianPair]
    exact mul_pos (unitNormalLik_pos 0 2) (unitNormalLik_pos 0 0)
  · have hm₁_0 : marginalLik improperGaussianSingle 0 = 1 :=
      marginalLik_improperGaussianSingle 0
    have hm₁_2 : marginalLik improperGaussianSingle 2 = 1 :=
      marginalLik_improperGaussianSingle 2
    have hm₀_0 : marginalLik pointNullGaussianSingle 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [marginalLik_pointNullGaussianSingle]; simp
    have hm₀_2 : marginalLik pointNullGaussianSingle 2 =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) := by
      rw [marginalLik_pointNullGaussianSingle]; ring_nf
    have hm₀_pair : marginalLik pointNullGaussianPair (2, 0) =
        (2 * Real.pi)⁻¹ * Real.exp (-2) := by
      rw [marginalLik_pointNullGaussianPair]
      unfold unitNormalLik
      have hsq : ((Real.sqrt (2 * Real.pi))⁻¹) * ((Real.sqrt (2 * Real.pi))⁻¹) =
          (2 * Real.pi)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      calc
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * (0 - 2) ^ 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * (0 - 0) ^ 2))
          = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp (-2) * Real.exp 0) := by
                have he1 : -(1 / 2 : ℝ) * (0 - 2) ^ 2 = -2 := by ring
                have he2 : -(1 / 2 : ℝ) * (0 - 0) ^ 2 = 0 := by ring
                rw [he1, he2]; ring
        _ = (2 * Real.pi)⁻¹ * Real.exp (-2) := by rw [hsq, Real.exp_zero, mul_one]
    have hm₁_pair : marginalLik improperGaussianPair (2, 0) =
        (2 * Real.pi)⁻¹ * Real.exp (-1) * Real.sqrt Real.pi := by
      rw [marginalLik_improperGaussianPair]
      congr 2
      norm_num
    have hlf : lfBayesFactor improperGaussianSingle improperGaussianSingle
        pointNullGaussianSingle pointNullGaussianSingle 2 0 =
        (Real.sqrt 2)⁻¹ * Real.exp 1 := by
      rw [lfBayesFactor_eq_expanded improperGaussianPair improperGaussianSingle
        improperGaussianSingle pointNullGaussianPair pointNullGaussianSingle
        pointNullGaussianSingle 2 0 (fun _ ↦ rfl) rfl rfl rfl (fun _ ↦ rfl) rfl rfl rfl
        (by rw [hm₁_0]; norm_num) (by rw [hm₀_0]; positivity) (by rw [hm₀_pair]; positivity),
        bayesFactor_def, bayesFactor_def, hm₁_pair, hm₀_pair, hm₀_0, hm₁_0]
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hexp2 : Real.exp (-2 : ℝ) ≠ 0 := (Real.exp_pos _).ne'
      have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hsqrt_2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
        Real.sqrt_mul (by norm_num) Real.pi
      have hexp_mul : Real.exp (-2 : ℝ) * Real.exp 1 = Real.exp (-1) := by
        rw [← Real.exp_add]; norm_num
      rw [hsqrt_2pi]
      field_simp [h2pi, hexp2, hsqrt_pi]
      linarith [hexp_mul]
    have hprod : bayesFactor improperGaussianSingle pointNullGaussianSingle 2 *
        bayesFactor pointNullGaussianSingle improperGaussianSingle 0 = Real.exp 2 := by
      rw [bayesFactor_def, bayesFactor_def, hm₁_2, hm₀_2, hm₀_0, hm₁_0]
      have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := by positivity
      have hexp2 : Real.exp (-2 : ℝ) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hsqrt, hexp2]
      simp [← Real.exp_add]
    rw [hlf, hprod]
    have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hinv_lt : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt2_gt
    have hlt1 : (Real.sqrt 2)⁻¹ * Real.exp 1 < Real.exp 1 := by
      calc
        (Real.sqrt 2)⁻¹ * Real.exp 1 < 1 * Real.exp 1 :=
          mul_lt_mul_of_pos_right hinv_lt (Real.exp_pos 1)
        _ = Real.exp 1 := one_mul _
    have hlt2 : Real.exp (1 : ℝ) < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
    exact (hlt1.trans hlt2).ne

/-- Concrete intended-domain witness instantiating `BayesianModel` with an improper Lebesgue prior
on `ℝ` (`M₁_data.ν = volume`, `M₁_ts.ν = volume`), a multi-sample empirical training set
`samples : Finset ℝ` of cardinality `2`, and `D_star = Set.univ` satisfying all hypotheses of
`ordering_upperBounds` and `ordering_lowerBounds` with strict inequalities
`B₁₀^{AI}(y) < UB_E < UB_T`. -/
theorem exists_bayesianModel_strict_ordering_bounds_witness :
    ∃ (M₁_data : BayesianModel ℝ (ℝ × ℝ)) (M₀_data : BayesianModel ℝ (ℝ × ℝ))
      (M₁_ts M₀_ts : BayesianModel ℝ ℝ)
      (y : ℝ × ℝ) (samples : Finset ℝ) (D_star : Set ℝ),
      M₁_data.ν = (volume : Measure ℝ) ∧
      M₁_ts.ν = (volume : Measure ℝ) ∧
      samples.card = 2 ∧
      samples.Nonempty ∧
      (samples : Set ℝ) ⊆ D_star ∧
      0 < bayesFactor M₁_data M₀_data y ∧
      BddAbove ((bayesFactor M₀_ts M₁_ts) '' D_star) ∧
      (∀ x ∈ D_star, 0 < bayesFactor M₀_ts M₁_ts x) ∧
      (∀ x ∈ D_star, bayesFactor M₁_ts M₀_ts x = (bayesFactor M₀_ts M₁_ts x)⁻¹) ∧
      arithmeticIBF (bayesFactor M₁_data M₀_data y) samples (bayesFactor M₀_ts M₁_ts) <
        empiricalUpperBound (bayesFactor M₁_data M₀_data y) samples (bayesFactor M₀_ts M₁_ts) ∧
      empiricalUpperBound (bayesFactor M₁_data M₀_data y) samples (bayesFactor M₀_ts M₁_ts) <
        theoreticalUpperBound (bayesFactor M₁_data M₀_data y) D_star (bayesFactor M₀_ts M₁_ts) := by
  have hlt31 : bayesFactor pointNullGaussianSingle improperGaussianSingle 3 <
      bayesFactor pointNullGaussianSingle improperGaussianSingle 1 := by
    rw [bayesFactor_pointNull_improper_single 3, bayesFactor_pointNull_improper_single 1]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) (by positivity)
  have hsup_emp : ({1, 3} : Finset ℝ).sup' (by simp)
      (bayesFactor pointNullGaussianSingle improperGaussianSingle) =
      bayesFactor pointNullGaussianSingle improperGaussianSingle 1 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx3
      · exact le_rfl
      · rw [Finset.mem_singleton.mp hx3]
        exact hlt31.le
    · exact Finset.le_sup' (f := bayesFactor pointNullGaussianSingle improperGaussianSingle)
        (by simp)
  refine ⟨improperGaussianPair, pointNullGaussianPair, improperGaussianSingle,
    pointNullGaussianSingle, (1, 3), ({1, 3} : Finset ℝ), Set.univ,
    rfl, rfl, Finset.card_pair (by norm_num), by simp, Set.subset_univ _,
    bayesFactor_improper_pointNull_pair_pos 1 3, bddAbove_bayesFactor_pointNull_improper_univ,
    ?_, ?_, ?_, ?_⟩
  · intro x _
    exact bayesFactor_pos pointNullGaussianSingle improperGaussianSingle x
      (by rw [marginalLik_pointNullGaussianSingle]; positivity)
      (by rw [marginalLik_improperGaussianSingle]; norm_num)
  · intro x _
    exact bayesFactor_eq_inv pointNullGaussianSingle improperGaussianSingle x
  · rw [arithmeticIBF_def, empiricalUpperBound_eq_sup' _ (by simp), hsup_emp]
    refine mul_lt_mul_of_pos_left ?_ (bayesFactor_improper_pointNull_pair_pos 1 3)
    have hcard : (({1, 3} : Finset ℝ).card : ℝ) = 2 := by
      norm_cast
      exact Finset.card_pair (by norm_num)
    have hsum : ∑ x ∈ ({1, 3} : Finset ℝ),
        bayesFactor pointNullGaussianSingle improperGaussianSingle x =
        bayesFactor pointNullGaussianSingle improperGaussianSingle 1 +
          bayesFactor pointNullGaussianSingle improperGaussianSingle 3 :=
      Finset.sum_pair (by norm_num)
    rw [hcard, hsum]
    linarith
  · have hb0_le_sup : bayesFactor pointNullGaussianSingle improperGaussianSingle 0 ≤
        sSup ((bayesFactor pointNullGaussianSingle improperGaussianSingle) '' Set.univ) :=
      le_csSup bddAbove_bayesFactor_pointNull_improper_univ
        (Set.mem_image_of_mem _ (Set.mem_univ 0))
    have hb1_lt_b0 : bayesFactor pointNullGaussianSingle improperGaussianSingle 1 <
        bayesFactor pointNullGaussianSingle improperGaussianSingle 0 := by
      rw [bayesFactor_pointNull_improper_single 1, bayesFactor_pointNull_improper_single 0]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) (by positivity)
    rw [empiricalUpperBound_eq_sup' _ (by simp), theoreticalUpperBound_def, hsup_emp]
    exact mul_lt_mul_of_pos_left (hb1_lt_b0.trans_le hb0_le_sup)
      (bayesFactor_improper_pointNull_pair_pos 1 3)

end BenchmarkWitnesses

end Papers.arxiv_2607_10035
