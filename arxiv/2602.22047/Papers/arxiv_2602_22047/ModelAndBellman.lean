module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Milz, Alexander Shapiro, Enlu
   Zhou, "Stochastic Optimal Control with Side Information and Bayesian Learning",
   arXiv:2602.22047 (v2), https://arxiv.org/abs/2602.22047. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Contextual Stochastic Optimal Control, Bayesian Posterior, and Bellman Operators

Formalization of Section 2 (`\label{soc-inf}`--`\label{optsol}`) and the value-decomposition
identity of Johannes Milz, Alexander Shapiro, and Enlu Zhou,
*Stochastic Optimal Control with Side Information and Bayesian Learning* (`arXiv:2602.22047v2`).

## Main declarations

* `Papers.arxiv_2602_22047.IsMarkovTransition`, `Papers.arxiv_2602_22047.IsStationaryDist`,
  `Papers.arxiv_2602_22047.IsCondDensity`, `Papers.arxiv_2602_22047.IsParamDensityFamily`,
  `Papers.arxiv_2602_22047.IsPriorDensity`: canonical predicates for the finite-state context
  Markov chain, stationary law, conditional densities, and prior density.
* `Papers.arxiv_2602_22047.likN`, `Papers.arxiv_2602_22047.postNormN`,
  `Papers.arxiv_2602_22047.postDensityN`, `Papers.arxiv_2602_22047.postMeasureN`,
  `Papers.arxiv_2602_22047.postPredExp`: Bayesian data likelihood, posterior density, posterior
  measure, and posterior predictive conditional expectation.
* `Papers.arxiv_2602_22047.DiscreteSpace`, `Papers.arxiv_2602_22047.bellmanOp`,
  `Papers.arxiv_2602_22047.bayesBellmanOp`, `Papers.arxiv_2602_22047.policyBellmanOp`: true,
  Bayesian, and fixed-policy Bellman operators on `DiscreteSpace (X × H) →ᵇ ℝ`.
* `Papers.arxiv_2602_22047.contractingWith_bellmanOp`,
  `Papers.arxiv_2602_22047.contractingWith_bayesBellmanOp`,
  `Papers.arxiv_2602_22047.contractingWith_policyBellmanOp`,
  `Papers.arxiv_2602_22047.optValue`, `Papers.arxiv_2602_22047.bayesOptValue`,
  `Papers.arxiv_2602_22047.policyValue`: Banach contraction proofs and unique optimal, Bayesian,
  and policy-evaluated value functions.
* `Papers.arxiv_2602_22047.dist_fixedPoint_le`,
  `Papers.arxiv_2602_22047.bayesOptValue_sub_postMean_policyValue_eq`: contraction stability
  bound and the Bayesian vs. true-policy value decomposition identity.

## Source correspondence

Corresponds to `ContextBayes-arXiv-v2.tex` (`arXiv:2602.22047v2`):
* `\label{soc-inf}` (line 145), `\label{mchain}` (line 186), `\label{bell-inf}` (line 218):
  `IsMarkovTransition`, `IsCondDensity`, `bellmanActionVal`, `bellmanOp`,
  `contractingWith_bellmanOp`, `optValue`.
* `\label{post-bayes-inf}` (line 450), `\label{bell-3}` (line 465),
  `\label{bell-bayes-inf}` (line 476), `\label{optsol}` (line 492):
  `likN`, `postNormN`, `postDensityN`, `postMeasureN`, `postPredExp`, `bayesBellmanActionVal`,
  `bayesBellmanOp`, `contractingWith_bayesBellmanOp`, `bayesOptValue`, `IsBayesOptimalPolicy`.
* `\label{eq:VNVtheta-identity}` (line 1668): `policyBellmanOp`, `policyValue`,
  `bayesOptValue_sub_postMean_policyValue_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators BoundedContinuousFunction ENNReal Matrix NNReal

namespace Papers.arxiv_2602_22047

/-! ### 1. Markov Context Chain, Densities, and Bayesian Posterior -/

section MarkovContextDefs

variable {H : Type*} [Fintype H]

/-- Row-stochasticity predicate for the transition matrix $\varpi$ of the finite-state context
Markov chain on $H$. -/
def IsMarkovTransition (varpi : Matrix H H ℝ) : Prop :=
  (∀ h h', 0 ≤ varpi h h') ∧ (∀ h, ∑ h' : H, varpi h h' = 1)

/-- Definitional unfolding of `IsMarkovTransition`. -/
lemma isMarkovTransition_def (varpi : Matrix H H ℝ) :
    IsMarkovTransition varpi =
      ((∀ h h', 0 ≤ varpi h h') ∧ (∀ h, ∑ h' : H, varpi h h' = 1)) := rfl

/-- Stationarity predicate for a probability distribution $\nu_\eta$ on $H$ with respect to the
context transition matrix $\varpi$. -/
def IsStationaryDist (varpi : Matrix H H ℝ) (nu : H → ℝ) : Prop :=
  (∀ h, 0 ≤ nu h) ∧ (∑ h : H, nu h = 1) ∧ (∀ h', ∑ h : H, nu h * varpi h h' = nu h')

/-- Definitional unfolding of `IsStationaryDist`. -/
lemma isStationaryDist_def (varpi : Matrix H H ℝ) (nu : H → ℝ) :
    IsStationaryDist varpi nu =
      ((∀ h, 0 ≤ nu h) ∧ (∑ h : H, nu h = 1) ∧ (∀ h', ∑ h : H, nu h * varpi h h' = nu h')) := rfl

end MarkovContextDefs

section DensityAndPosteriorDefs

variable {dXi dTheta : ℕ} {H : Type*}

/-- Predicate that $q(\cdot \mid h)$ is a measurable probability density on $\Xi$ with respect to
Lebesgue measure for every context $h \in H$. -/
def IsCondDensity (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ) : Prop :=
  (∀ h, Measurable (q h)) ∧ (∀ h ξ, 0 ≤ q h ξ) ∧ (∀ h, ∫ ξ in Xi, q h ξ = 1)

/-- Definitional unfolding of `IsCondDensity`. -/
lemma isCondDensity_def (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ) :
    IsCondDensity Xi q =
      ((∀ h, Measurable (q h)) ∧ (∀ h ξ, 0 ≤ q h ξ) ∧ (∀ h, ∫ ξ in Xi, q h ξ = 1)) := rfl

/-- Predicate that $\{f(\cdot \mid h, \theta) : \theta \in \Theta\}$ is a parametric family of
measurable probability densities on $\Xi$ with respect to Lebesgue measure. -/
def IsParamDensityFamily (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ) : Prop :=
  (∀ h θ, Measurable (f h θ)) ∧ (∀ h θ ξ, 0 ≤ f h θ ξ) ∧
    (∀ h θ, θ ∈ Theta → ∫ ξ in Xi, f h θ ξ = 1)

/-- Definitional unfolding of `IsParamDensityFamily`. -/
lemma isParamDensityFamily_def (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ) :
    IsParamDensityFamily Xi Theta f =
      ((∀ h θ, Measurable (f h θ)) ∧ (∀ h θ ξ, 0 ≤ f h θ ξ) ∧
        (∀ h θ, θ ∈ Theta → ∫ ξ in Xi, f h θ ξ = 1)) := rfl

/-- Predicate that $p(\theta)$ is a measurable prior probability density on $\Theta$ with respect
to Lebesgue measure. -/
def IsPriorDensity (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (p : EuclideanSpace ℝ (Fin dTheta) → ℝ) : Prop :=
  Measurable p ∧ (∀ θ, 0 ≤ p θ) ∧ ∫ θ in Theta, p θ = 1

/-- Definitional unfolding of `IsPriorDensity`. -/
lemma isPriorDensity_def (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (p : EuclideanSpace ℝ (Fin dTheta) → ℝ) :
    IsPriorDensity Theta p = (Measurable p ∧ (∀ θ, 0 ≤ p θ) ∧ ∫ θ in Theta, p θ = 1) := rfl

/-- The joint data likelihood
$\mathsf{f}_N(\theta) = \prod_{i=0}^{N-1} f(\xi_i \mid \eta_i, \theta)
\prod_{i=0}^{N-2} \varpi_{\eta_i, \eta_{i+1}}$ for observations $\{(\xi_i, \eta_i)\}_{i < N}$. -/
def likN (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H)
    (N : ℕ) (θ : EuclideanSpace ℝ (Fin dTheta)) : ℝ :=
  (∏ i ∈ Finset.range N, f (eta i) θ (xi i)) *
    ∏ i ∈ Finset.range (N - 1), varpi (eta i) (eta (i + 1))

/-- Definitional unfolding of `likN`. -/
lemma likN_def (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H)
    (N : ℕ) (θ : EuclideanSpace ℝ (Fin dTheta)) :
    likN f varpi xi eta N θ =
      (∏ i ∈ Finset.range N, f (eta i) θ (xi i)) *
        ∏ i ∈ Finset.range (N - 1), varpi (eta i) (eta (i + 1)) := rfl

/-- The posterior normalizing constant
$\int_\Theta \mathsf{f}_N(\theta) p(\theta)\,\mathrm{d}\theta$. -/
def postNormN (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ) : ℝ :=
  ∫ θ in Theta, likN f varpi xi eta N θ * p θ

/-- Definitional unfolding of `postNormN`. -/
lemma postNormN_def (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ) :
    postNormN Theta f varpi p xi eta N = ∫ θ in Theta, likN f varpi xi eta N θ * p θ := rfl

/-- The Bayesian posterior density $\mathsf{p}_N(\theta) =
\frac{\mathsf{f}_N(\theta) p(\theta)}{\int_\Theta \mathsf{f}_N(\theta')
p(\theta')\,\mathrm{d}\theta'}$ given $N$ context-randomness observations. -/
def postDensityN (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H)
    (N : ℕ) (θ : EuclideanSpace ℝ (Fin dTheta)) : ℝ :=
  (likN f varpi xi eta N θ * p θ) / postNormN Theta f varpi p xi eta N

/-- Definitional unfolding of `postDensityN`. -/
lemma postDensityN_def (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H)
    (N : ℕ) (θ : EuclideanSpace ℝ (Fin dTheta)) :
    postDensityN Theta f varpi p xi eta N θ =
      (likN f varpi xi eta N θ * p θ) / postNormN Theta f varpi p xi eta N := rfl

/-- Measurability of `postDensityN` in $\theta$ when each $f(h, \cdot, \xi)$ and $p$ are
measurable. -/
lemma measurable_postDensityN (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf_meas : ∀ h ξ, Measurable (fun θ ↦ f h θ ξ))
    (varpi : Matrix H H ℝ) {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp_meas : Measurable p)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ) :
    Measurable (postDensityN Theta f varpi p xi eta N) := by
  unfold postDensityN likN
  refine (((Finset.measurable_prod _ fun i _ ↦ hf_meas (eta i) (xi i)).mul
    measurable_const).mul hp_meas).div_const _

/-- Cancellation of the parameter-free context transition product in `postDensityN` whenever that
product is nonzero. -/
lemma postDensityN_eq_ratio_prod (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H)
    (N : ℕ) (θ : EuclideanSpace ℝ (Fin dTheta))
    (hw : ∏ i ∈ Finset.range (N - 1), varpi (eta i) (eta (i + 1)) ≠ 0) :
    postDensityN Theta f varpi p xi eta N θ =
      ((∏ i ∈ Finset.range N, f (eta i) θ (xi i)) * p θ) /
        ∫ θ' in Theta, (∏ i ∈ Finset.range N, f (eta i) θ' (xi i)) * p θ' := by
  rw [postDensityN_def, postNormN_def]
  simp only [likN_def]
  have hnum :
      ((∏ i ∈ Finset.range N, f (eta i) θ (xi i)) *
          ∏ i ∈ Finset.range (N - 1), varpi (eta i) (eta (i + 1))) * p θ =
        (∏ i ∈ Finset.range (N - 1), varpi (eta i) (eta (i + 1))) *
          ((∏ i ∈ Finset.range N, f (eta i) θ (xi i)) * p θ) := by ring
  have hden :
      (∫ θ' in Theta,
          ((∏ i ∈ Finset.range N, f (eta i) θ' (xi i)) *
              ∏ i ∈ Finset.range (N - 1), varpi (eta i) (eta (i + 1))) * p θ') =
        (∏ i ∈ Finset.range (N - 1), varpi (eta i) (eta (i + 1))) *
          ∫ θ' in Theta, (∏ i ∈ Finset.range N, f (eta i) θ' (xi i)) * p θ' := by
    rw [← integral_const_mul]
    congr 1 with θ'
    ring
  rw [hnum, hden, mul_div_mul_left _ _ hw]

/-- Nonnegativity of `postDensityN` when densities, transition weights, and prior are
nonnegative. -/
lemma postDensityN_nonneg (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H)
    (N : ℕ) (θ : EuclideanSpace ℝ (Fin dTheta))
    (hf : ∀ h θ ξ, 0 ≤ f h θ ξ) (hw : ∀ h h', 0 ≤ varpi h h') (hp : ∀ θ, 0 ≤ p θ) :
    0 ≤ postDensityN Theta f varpi p xi eta N θ := by
  rw [postDensityN_def, postNormN_def]
  have hlik : ∀ θ', 0 ≤ likN f varpi xi eta N θ' * p θ' := fun θ' ↦
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hf _ _ _)
      (Finset.prod_nonneg fun _ _ ↦ hw _ _)) (hp θ')
  exact div_nonneg (hlik θ) (setIntegral_nonneg_of_ae (ae_of_all _ hlik))

/-- The integral of `postDensityN` over `Theta` is at most `1` (being `1` when `postNormN ≠ 0`
and `0` otherwise). -/
lemma integral_postDensityN_le_one (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ) :
    ∫ θ in Theta, postDensityN Theta f varpi p xi eta N θ ≤ 1 := by
  simp only [postDensityN_def]
  rw [integral_div, ← postNormN_def]
  by_cases hnorm : postNormN Theta f varpi p xi eta N = 0
  · simp [hnorm]
  · rw [div_self hnorm]

/-- When `postNormN ≠ 0`, the integral of `postDensityN` over `Theta` equals `1`. -/
lemma integral_postDensityN_eq_one (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    (hnorm : postNormN Theta f varpi p xi eta N ≠ 0) :
    ∫ θ in Theta, postDensityN Theta f varpi p xi eta N θ = 1 := by
  simp only [postDensityN_def]
  rw [integral_div, ← postNormN_def, div_self hnorm]

/-- The Bayesian posterior probability measure
$\mathsf{P}_N(A) = \int_A \mathsf{p}_N(\theta)\,\mathrm{d}\theta$ restricted to $\Theta$. -/
def postMeasureN (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H)
    (N : ℕ) : Measure (EuclideanSpace ℝ (Fin dTheta)) :=
  (volume.restrict Theta).withDensity
    (fun θ ↦ ENNReal.ofReal (postDensityN Theta f varpi p xi eta N θ))

/-- Definitional unfolding of `postMeasureN`. -/
lemma postMeasureN_def (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ) :
    postMeasureN Theta f varpi p xi eta N =
      (volume.restrict Theta).withDensity
        (fun θ ↦ ENNReal.ofReal (postDensityN Theta f varpi p xi eta N θ)) := rfl

/-- The posterior predictive conditional expectation $\mathbb{E}_{\mathsf{p}_N \mid \eta}[Y] =
\int_\Theta \int_\Xi Y(\xi) f(\xi \mid \eta, \theta)
\mathsf{p}_N(\theta)\,\mathrm{d}\xi\,\mathrm{d}\theta$. -/
def postPredExp (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H)
    (N : ℕ) (h : H) (Y : EuclideanSpace ℝ (Fin dXi) → ℝ) : ℝ :=
  ∫ θ in Theta, (∫ ξ in Xi, Y ξ * f h θ ξ) * postDensityN Theta f varpi p xi eta N θ

/-- Definitional unfolding of `postPredExp`. -/
lemma postPredExp_def (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H)
    (N : ℕ) (h : H) (Y : EuclideanSpace ℝ (Fin dXi) → ℝ) :
    postPredExp Xi Theta f varpi p xi eta N h Y =
      ∫ θ in Theta, (∫ ξ in Xi, Y ξ * f h θ ξ) * postDensityN Theta f varpi p xi eta N θ := rfl

end DensityAndPosteriorDefs

/-! ### 2. Bellman Operators, Contractions, and Value Functions -/

section DiscreteBanachSpace

/-- Discrete-topology type synonym on `α` so that `DiscreteSpace α →ᵇ ℝ` models the Banach space
of all bounded real-valued functions on `α` with the uniform norm. -/
@[ext]
structure DiscreteSpace (α : Type*) where
  /-- Underlying point in `α`. -/
  as : α

instance {α : Type*} : TopologicalSpace (DiscreteSpace α) := ⊥

instance {α : Type*} : DiscreteTopology (DiscreteSpace α) := ⟨rfl⟩

/-- The Banach space $\mathbb{B}(\mathcal{X} \times \mathcal{H})$ of bounded real-valued functions
on $\mathcal{X} \times \mathcal{H}$ that are Borel measurable in $x \in \mathcal{X}$ for each
context $h \in \mathcal{H}$, equipped with the uniform norm. -/
abbrev BoundedContextFun (X : Type*) [MeasurableSpace X] (H : Type*) : Type _ :=
  {V : DiscreteSpace (X × H) →ᵇ ℝ // ∀ h : H, Measurable fun x : X ↦ V (DiscreteSpace.mk (x, h))}

lemma isClosed_boundedContextFun (X : Type*) [MeasurableSpace X] (H : Type*) :
    IsClosed {V : DiscreteSpace (X × H) →ᵇ ℝ |
      ∀ h : H, Measurable fun x : X ↦ V (DiscreteSpace.mk (x, h))} := by
  rw [isClosed_iff_nhds]
  intro V hV h
  have hex : ∀ n : ℕ, ∃ u : DiscreteSpace (X × H) →ᵇ ℝ,
      u ∈ Metric.ball V (1 / ((n : ℝ) + 1)) ∧
      (∀ h' : H, Measurable fun x : X ↦ u (DiscreteSpace.mk (x, h'))) :=
    fun n ↦ hV (Metric.ball V (1 / ((n : ℝ) + 1))) (Metric.ball_mem_nhds V (by positivity))
  choose u hu_ball hu_meas using hex
  refine measurable_of_tendsto_metrizable (f := fun n (x : X) ↦ u n (DiscreteSpace.mk (x, h)))
    (fun n ↦ hu_meas n h) (tendsto_pi_nhds.mpr fun x ↦ ?_)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  calc
    dist (u n (DiscreteSpace.mk (x, h))) (V (DiscreteSpace.mk (x, h)))
      ≤ dist (u n) V := BoundedContinuousFunction.dist_coe_le_dist (DiscreteSpace.mk (x, h))
    _ ≤ 1 / ((n : ℝ) + 1) := (Metric.mem_ball.mp (hu_ball n)).le

instance {X : Type*} [MeasurableSpace X] {H : Type*} :
    CompleteSpace (BoundedContextFun X H) :=
  (isClosed_boundedContextFun X H).completeSpace_coe

instance {X : Type*} [MeasurableSpace X] {H : Type*} :
    Nonempty (BoundedContextFun X H) :=
  ⟨⟨0, fun _ ↦ measurable_const⟩⟩

/-- Lift a bounded measurable function `g : X × H → ℝ` into `BoundedContextFun X H`. -/
def mkBoundedContext {X : Type*} [MeasurableSpace X] {H : Type*}
    (g : X × H → ℝ) {C : ℝ} (hC : ∀ xh, |g xh| ≤ C)
    (hmeas : ∀ h : H, Measurable fun x : X ↦ g (x, h)) :
    BoundedContextFun X H :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup
      (fun d : DiscreteSpace (X × H) ↦ g d.as) continuous_of_discreteTopology C
      (fun d ↦ by rw [Real.norm_eq_abs]; exact hC d.as),
    hmeas⟩

/-- Pointwise evaluation of `mkBoundedContext`. -/
@[simp, grind =]
lemma mkBoundedContext_apply {X : Type*} [MeasurableSpace X] {H : Type*}
    (g : X × H → ℝ) {C : ℝ} (hC : ∀ xh, |g xh| ≤ C)
    (hmeas : ∀ h : H, Measurable fun x : X ↦ g (x, h))
    (d : DiscreteSpace (X × H)) :
    (mkBoundedContext g hC hmeas).1 d = g d.as := rfl

/-- Supremum-norm distance $\|V - W\|_\infty$ on $\mathbb{B}(\mathcal{X} \times \mathcal{H})$. -/
def boundedContextDist {dX : ℕ} {X : Set (EuclideanSpace ℝ (Fin dX))} {H : Type*}
    (V W : BoundedContextFun X H) : ℝ :=
  dist V.1 W.1

end DiscreteBanachSpace

section BellmanOperators

variable {dX dU dXi dTheta : ℕ} {H : Type*} [Fintype H]
  {X : Set (EuclideanSpace ℝ (Fin dX))}
  {U : Set (EuclideanSpace ℝ (Fin dU))}
  {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
  {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}

/-- Perturbation bound between the fixed points of two `K`-contractions on a complete metric
space: `dist v₁ v₂ ≤ (1 - K)⁻¹ * dist (T₁ v₂) (T₂ v₂)`. -/
theorem dist_fixedPoint_le {α : Type*} [MetricSpace α] [CompleteSpace α] [Nonempty α]
    {K : ℝ≥0} (hK : K < 1) {T₁ T₂ : α → α}
    (hT₁ : ContractingWith K T₁) (hT₂ : ContractingWith K T₂) :
    dist (hT₁.fixedPoint T₁) (hT₂.fixedPoint T₂) ≤
      (1 - (K : ℝ))⁻¹ * dist (T₁ (hT₂.fixedPoint T₂)) (T₂ (hT₂.fixedPoint T₂)) := by
  set v₁ := hT₁.fixedPoint T₁
  set v₂ := hT₂.fixedPoint T₂
  have hv₁ : T₁ v₁ = v₁ := hT₁.fixedPoint_isFixedPt
  have hv₂ : T₂ v₂ = v₂ := hT₂.fixedPoint_isFixedPt
  have htri : dist v₁ v₂ ≤ (K : ℝ) * dist v₁ v₂ + dist (T₁ v₂) (T₂ v₂) := by
    calc
      dist v₁ v₂ = dist (T₁ v₁) (T₂ v₂) := by rw [hv₁, hv₂]
      _ ≤ dist (T₁ v₁) (T₁ v₂) + dist (T₁ v₂) (T₂ v₂) := dist_triangle _ _ _
      _ ≤ (K : ℝ) * dist v₁ v₂ + dist (T₁ v₂) (T₂ v₂) := by
        gcongr
        exact hT₁.2.dist_le_mul v₁ v₂
  have hsub : (1 - (K : ℝ)) * dist v₁ v₂ ≤ dist (T₁ v₂) (T₂ v₂) := by linarith
  have hpos : 0 < 1 - (K : ℝ) := sub_pos.mpr (NNReal.coe_lt_one.mpr hK)
  rw [inv_mul_eq_div, le_div_iff₀' hpos]
  exact hsub

/-- Totalized next-state projection onto `X` agreeing with `F x u ξ` whenever `ξ ∈ Xi`. -/
def nextState
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (x : X) (u : U) (ξ : EuclideanSpace ℝ (Fin dXi)) : X := by
  classical
  exact if hξ : ξ ∈ Xi then ⟨F x.1 u.1 ξ, hF x.1 x.2 u.1 u.2 ξ hξ⟩ else x

/-- On `Xi`, `nextState` equals `F x u ξ`. -/
@[simp, grind =]
lemma nextState_of_mem
    {F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)}
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (x : X) (u : U) {ξ : EuclideanSpace ℝ (Fin dXi)} (hξ : ξ ∈ Xi) :
    nextState (Xi := Xi) F hF x u ξ = ⟨F x.1 u.1 ξ, hF x.1 x.2 u.1 u.2 ξ hξ⟩ := by
  classical
  simp only [nextState]
  split_ifs
  rfl

/-- Definitional unfolding of `nextState`. -/
lemma nextState_def
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (x : X) (u : U) (ξ : EuclideanSpace ℝ (Fin dXi)) :
    nextState (Xi := Xi) F hF x u ξ =
      @dite _ (ξ ∈ Xi) (Classical.propDecidable _)
        (fun hξ ↦ ⟨F x.1 u.1 ξ, hF x.1 x.2 u.1 u.2 ξ hξ⟩) (fun _ ↦ x) := by
  classical
  rfl

/-- State-action continuation value $c(x, u, \xi) + \gamma \sum_{h'} \varpi_{h, h'}
V(F(x, u, \xi), h')$. -/
def stageContinuation
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (varpi : Matrix H H ℝ) (γ : ℝ) (V : BoundedContextFun X H)
    (x : X) (h : H) (u : U) (ξ : EuclideanSpace ℝ (Fin dXi)) : ℝ :=
  c x.1 u.1 ξ +
    γ * ∑ h' : H, varpi h h' * V.1 (DiscreteSpace.mk (nextState (Xi := Xi) F hF x u ξ, h'))

/-- Definitional unfolding of `stageContinuation`. -/
lemma stageContinuation_def
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (varpi : Matrix H H ℝ) (γ : ℝ) (V : BoundedContextFun X H)
    (x : X) (h : H) (u : U) (ξ : EuclideanSpace ℝ (Fin dXi)) :
    stageContinuation (Xi := Xi) c F hF varpi γ V x h u ξ =
      c x.1 u.1 ξ +
        γ * ∑ h' : H, varpi h h' * V.1 (DiscreteSpace.mk (nextState (Xi := Xi) F hF x u ξ, h')) :=
  rfl

/-- Uniform bound on `stageContinuation` for `ξ ∈ Xi`. -/
lemma abs_stageContinuation_le
    {c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)}
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {γ C : ℝ} (hγ₀ : 0 ≤ γ) (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (V : BoundedContextFun X H) (x : X) (h : H) (u : U) {ξ : EuclideanSpace ℝ (Fin dXi)}
    (hξ : ξ ∈ Xi) :
    |stageContinuation (Xi := Xi) c F hF varpi γ V x h u ξ| ≤ C + γ * ‖V.1‖ := by
  rw [stageContinuation]
  calc
    |c x.1 u.1 ξ + γ * ∑ h' : H, varpi h h' *
        V.1 (DiscreteSpace.mk (nextState (Xi := Xi) F hF x u ξ, h'))|
      ≤ |c x.1 u.1 ξ| + |γ * ∑ h' : H, varpi h h' *
        V.1 (DiscreteSpace.mk (nextState (Xi := Xi) F hF x u ξ, h'))| := abs_add_le _ _
    _ ≤ C + γ * ∑ h' : H, varpi h h' * ‖V.1‖ := by
      refine add_le_add (hC x.1 x.2 u.1 u.2 ξ hξ) ?_
      rw [abs_mul, abs_of_nonneg hγ₀]
      refine mul_le_mul_of_nonneg_left ?_ hγ₀
      calc
        |∑ h' : H, varpi h h' *
            V.1 (DiscreteSpace.mk (nextState (Xi := Xi) F hF x u ξ, h'))|
          ≤ ∑ h' : H, |varpi h h' *
            V.1 (DiscreteSpace.mk (nextState (Xi := Xi) F hF x u ξ, h'))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ h' : H, varpi h h' * ‖V.1‖ := by
          refine Finset.sum_le_sum fun h' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hw.1 h h')]
          exact mul_le_mul_of_nonneg_left
            (BoundedContinuousFunction.norm_coe_le_norm V.1 _) (hw.1 h h')
    _ = C + γ * ‖V.1‖ := by rw [← Finset.sum_mul, hw.2 h, one_mul]

/-- Lipschitz difference bound for `stageContinuation`. -/
lemma abs_stageContinuation_sub_le
    {c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)}
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (V W : BoundedContextFun X H)
    (x : X) (h : H) (u : U) (ξ : EuclideanSpace ℝ (Fin dXi)) :
    |stageContinuation (Xi := Xi) c F hF varpi γ V x h u ξ -
      stageContinuation (Xi := Xi) c F hF varpi γ W x h u ξ| ≤ γ * ‖V.1 - W.1‖ := by
  simp only [stageContinuation, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  calc
    |∑ h' : H, varpi h h' * (V.1 (DiscreteSpace.mk (nextState (Xi := Xi) F hF x u ξ, h')) -
        W.1 (DiscreteSpace.mk (nextState (Xi := Xi) F hF x u ξ, h')))|
      ≤ ∑ h' : H, |varpi h h' * (V.1 (DiscreteSpace.mk (nextState (Xi := Xi) F hF x u ξ, h')) -
        W.1 (DiscreteSpace.mk (nextState (Xi := Xi) F hF x u ξ, h')))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ h' : H, varpi h h' * ‖V.1 - W.1‖ := by
      refine Finset.sum_le_sum fun h' _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hw.1 h h')]
      have hdiff : |V.1 (DiscreteSpace.mk (nextState (Xi := Xi) F hF x u ξ, h')) -
          W.1 (DiscreteSpace.mk (nextState (Xi := Xi) F hF x u ξ, h'))| ≤ ‖V.1 - W.1‖ :=
        BoundedContinuousFunction.norm_coe_le_norm (V.1 - W.1) _
      exact mul_le_mul_of_nonneg_left hdiff (hw.1 h h')
    _ = ‖V.1 - W.1‖ := by rw [← Finset.sum_mul, hw.2 h, one_mul]

/-- Measurability of `stageContinuation` when `Xi` is measurable and `c`, `F` are measurable. -/
lemma measurable_stageContinuation
    {c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)}
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi) (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (varpi : Matrix H H ℝ) (γ : ℝ) (V : BoundedContextFun X H)
    (x : X) (h : H) (u : U) :
    Measurable (stageContinuation (Xi := Xi) c F hF varpi γ V x h u) := by
  classical
  have hnext_meas : Measurable (nextState (Xi := Xi) F hF x u) := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := hs
    have hpre : nextState (Xi := Xi) F hF x u ⁻¹' (Subtype.val ⁻¹' t) =
        (Xi ∩ ((fun ξ ↦ F x.1 u.1 ξ) ⁻¹' t)) ∪
          (Xiᶜ ∩ {ξ | (x : EuclideanSpace ℝ (Fin dX)) ∈ t}) := by
      ext ξ
      simp only [nextState, Set.mem_preimage, Set.mem_union, Set.mem_inter_iff,
        Set.mem_compl_iff, Set.mem_ofPred_eq]
      by_cases hξ : ξ ∈ Xi
      · simp [hξ]
      · simp [hξ]
    rw [hpre]
    exact (hXi.inter ((hF_meas x.1 u.1) ht)).union (hXi.compl.inter (MeasurableSet.const _))
  refine (hc_meas x.1 u.1).add (Measurable.const_mul ?_ γ)
  refine Finset.measurable_sum _ fun h' _ ↦ Measurable.const_mul ?_ _
  exact (V.2 h').comp hnext_meas

/-- Integrability of `stageContinuation * dens` on `Xi` when `dens` is nonnegative with integral
`1` on `Xi`. -/
lemma integrableOn_stageContinuation_mul_density
    {c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)}
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi) (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {γ C : ℝ} (hγ₀ : 0 ≤ γ) (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    {dens : EuclideanSpace ℝ (Fin dXi) → ℝ} (hd_meas : Measurable dens)
    (hd_nonneg : ∀ ξ, 0 ≤ dens ξ) (hd_int : ∫ ξ in Xi, dens ξ = 1)
    (V : BoundedContextFun X H) (x : X) (h : H) (u : U) :
    IntegrableOn (fun ξ ↦ stageContinuation (Xi := Xi) c F hF varpi γ V x h u ξ * dens ξ)
      Xi volume := by
  have hd_ion : IntegrableOn dens Xi volume := integrable_of_integral_eq_one hd_int
  have hmeas : AEStronglyMeasurable
      (fun ξ ↦ stageContinuation (Xi := Xi) c F hF varpi γ V x h u ξ * dens ξ)
      (volume.restrict Xi) :=
    ((measurable_stageContinuation hF hXi hc_meas hF_meas varpi γ V x h u).mul
      hd_meas).aestronglyMeasurable
  refine Integrable.mono' (hd_ion.const_mul (C + γ * ‖V.1‖)) hmeas ?_
  filter_upwards [ae_restrict_mem hXi] with ξ hξ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd_nonneg ξ)]
  exact mul_le_mul_of_nonneg_right
    (abs_stageContinuation_le hF hw hγ₀ hC V x h u hξ) (hd_nonneg ξ)

/-- State-action Bellman evaluation under the true conditional density $q(\cdot \mid \eta)$
(`\eqref{bell-inf}`). -/
def bellmanActionVal
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (varpi : Matrix H H ℝ) (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ) (γ : ℝ)
    (V : BoundedContextFun X H) (x : X) (h : H) (u : U) : ℝ :=
  ∫ ξ in Xi, stageContinuation (Xi := Xi) c F hF varpi γ V x h u ξ * q h ξ

/-- Definitional unfolding of `bellmanActionVal`. -/
lemma bellmanActionVal_def
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (varpi : Matrix H H ℝ) (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ) (γ : ℝ)
    (V : BoundedContextFun X H) (x : X) (h : H) (u : U) :
    bellmanActionVal (Xi := Xi) c F hF varpi q γ V x h u =
      ∫ ξ in Xi, stageContinuation (Xi := Xi) c F hF varpi γ V x h u ξ * q h ξ := rfl

/-- Uniform bound on `bellmanActionVal`. -/
lemma abs_bellmanActionVal_le
    {c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)}
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {γ C : ℝ} (hγ₀ : 0 ≤ γ) (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (V : BoundedContextFun X H) (x : X) (h : H) (u : U) :
    |bellmanActionVal (Xi := Xi) c F hF varpi q γ V x h u| ≤ C + γ * ‖V.1‖ := by
  rw [bellmanActionVal]
  have hint_rhs : IntegrableOn (fun ξ ↦ (C + γ * ‖V.1‖) * q h ξ) Xi volume :=
    (integrable_of_integral_eq_one (hq.2.2 h)).const_mul (C + γ * ‖V.1‖)
  calc
    |∫ ξ in Xi, stageContinuation (Xi := Xi) c F hF varpi γ V x h u ξ * q h ξ|
      ≤ ∫ ξ in Xi, |stageContinuation (Xi := Xi) c F hF varpi γ V x h u ξ * q h ξ| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ξ in Xi, (C + γ * ‖V.1‖) * q h ξ := by
        refine setIntegral_mono_of_nonneg (fun _ _ ↦ abs_nonneg _) (fun ξ hξ ↦ ?_) hint_rhs
        rw [abs_mul, abs_of_nonneg (hq.2.1 h ξ)]
        exact mul_le_mul_of_nonneg_right
          (abs_stageContinuation_le hF hw hγ₀ hC V x h u hξ) (hq.2.1 h ξ)
    _ = (C + γ * ‖V.1‖) * ∫ ξ in Xi, q h ξ := integral_const_mul _ _
    _ = C + γ * ‖V.1‖ := by rw [hq.2.2 h, mul_one]

/-- Lipschitz contraction bound for `bellmanActionVal`. -/
lemma abs_bellmanActionVal_sub_le
    {c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)}
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {γ C : ℝ} (hγ₀ : 0 ≤ γ) (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (V W : BoundedContextFun X H) (x : X) (h : H) (u : U) :
    |bellmanActionVal (Xi := Xi) c F hF varpi q γ V x h u -
      bellmanActionVal (Xi := Xi) c F hF varpi q γ W x h u| ≤ γ * ‖V.1 - W.1‖ := by
  have hintV := integrableOn_stageContinuation_mul_density hF hXi hc_meas hF_meas hw hγ₀ hC
    (hq.1 h) (hq.2.1 h) (hq.2.2 h) V x h u
  have hintW := integrableOn_stageContinuation_mul_density hF hXi hc_meas hF_meas hw hγ₀ hC
    (hq.1 h) (hq.2.1 h) (hq.2.2 h) W x h u
  have hint_rhs : IntegrableOn (fun ξ ↦ (γ * ‖V.1 - W.1‖) * q h ξ) Xi volume :=
    (integrable_of_integral_eq_one (hq.2.2 h)).const_mul (γ * ‖V.1 - W.1‖)
  rw [bellmanActionVal, bellmanActionVal, ← integral_sub hintV hintW]
  calc
    |∫ ξ in Xi, (stageContinuation (Xi := Xi) c F hF varpi γ V x h u ξ * q h ξ -
        stageContinuation (Xi := Xi) c F hF varpi γ W x h u ξ * q h ξ)|
      ≤ ∫ ξ in Xi, |stageContinuation (Xi := Xi) c F hF varpi γ V x h u ξ * q h ξ -
          stageContinuation (Xi := Xi) c F hF varpi γ W x h u ξ * q h ξ| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ξ in Xi, (γ * ‖V.1 - W.1‖) * q h ξ := by
        refine setIntegral_mono_of_nonneg (fun _ _ ↦ abs_nonneg _) (fun ξ _ ↦ ?_) hint_rhs
        rw [← sub_mul, abs_mul, abs_of_nonneg (hq.2.1 h ξ)]
        exact mul_le_mul_of_nonneg_right
          (abs_stageContinuation_sub_le hF hw hγ₀ V W x h u ξ) (hq.2.1 h ξ)
    _ = (γ * ‖V.1 - W.1‖) * ∫ ξ in Xi, q h ξ := integral_const_mul _ _
    _ = γ * ‖V.1 - W.1‖ := by rw [hq.2.2 h, mul_one]

/-- The true Bellman optimality operator $\mathcal{T}$ on $\mathbb{B}(\mathcal{X} \times
\mathcal{H})$ (`\eqref{bell-inf}`). -/
def bellmanOp
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ) (hq : IsCondDensity Xi q)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hU : U.Nonempty)
    (hT_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦ ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ V x h u)
    (V : BoundedContextFun X H) : BoundedContextFun X H :=
  mkBoundedContext
    (fun xh : X × H ↦ ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ V xh.1 xh.2 u)
    (C := C + γ * ‖V.1‖)
    (fun ⟨x, h⟩ ↦ by
      have : Nonempty U := hU.to_subtype
      have hbdd_below : BddBelow (Set.range fun u : U ↦
          bellmanActionVal (Xi := Xi) c F hF varpi q γ V x h u) :=
        ⟨-(C + γ * ‖V.1‖), by
          rintro _ ⟨u, rfl⟩
          exact (abs_le.mp (abs_bellmanActionVal_le hF hw hq hγ₀ hC V x h u)).1⟩
      rw [abs_le]
      refine ⟨le_ciInf fun u ↦ ?_,
        ciInf_le_of_le hbdd_below ⟨hU.some, hU.some_mem⟩ ?_⟩
      · exact (abs_le.mp (abs_bellmanActionVal_le hF hw hq hγ₀ hC V x h u)).1
      · exact (abs_le.mp (abs_bellmanActionVal_le hF hw hq hγ₀ hC V x h
          ⟨hU.some, hU.some_mem⟩)).2)
    (hT_meas V)

/-- Pointwise evaluation of `bellmanOp`. -/
@[simp, grind =]
lemma bellmanOp_apply
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ) (hq : IsCondDensity Xi q)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hU : U.Nonempty)
    (hT_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦ ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ V x h u)
    (V : BoundedContextFun X H) (d : DiscreteSpace (X × H)) :
    (bellmanOp (Xi := Xi) c F hF varpi hw q hq γ C hγ₀ hC hU hT_meas V).1 d =
      ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ V d.as.1 d.as.2 u := by
  simp only [bellmanOp, mkBoundedContext_apply]

private lemma ciInf_sub_ciInf_le {ι : Type*} [Nonempty ι] {f g : ι → ℝ}
    (hf : BddBelow (Set.range f))
    {C : ℝ} (hfg : ∀ i, f i ≤ g i + C) :
    (⨅ i, f i) - (⨅ i, g i) ≤ C := by
  have hle : (⨅ j, f j) - C ≤ ⨅ i, g i := by
    refine le_ciInf fun i ↦ ?_
    have hfi : (⨅ j, f j) ≤ f i := ciInf_le hf i
    linarith [hfg i]
  linarith

/-- `bellmanOp` is a $\gamma$-contraction in the uniform norm on
$\mathbb{B}(\mathcal{X} \times \mathcal{H})$. -/
theorem contractingWith_bellmanOp
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ) (hq : IsCondDensity Xi q)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hU : U.Nonempty)
    (hT_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦ ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ V x h u) :
    ContractingWith ⟨γ, hγ₀⟩
      (bellmanOp (Xi := Xi) c F hF varpi hw q hq γ C hγ₀ hC hU hT_meas) := by
  have : Nonempty U := hU.to_subtype
  refine ⟨NNReal.coe_lt_one.mp hγ₁, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  change dist (bellmanOp (Xi := Xi) c F hF varpi hw q hq γ C hγ₀ hC hU hT_meas V).1
      (bellmanOp (Xi := Xi) c F hF varpi hw q hq γ C hγ₀ hC hU hT_meas W).1 ≤
    (γ : ℝ) * dist V.1 W.1
  rw [dist_eq_norm, dist_eq_norm]
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun d ↦ ?_
  rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, bellmanOp_apply, bellmanOp_apply]
  have hbddV : BddBelow (Set.range fun u : U ↦
      bellmanActionVal (Xi := Xi) c F hF varpi q γ V d.as.1 d.as.2 u) :=
    ⟨-(C + γ * ‖V.1‖), by
      rintro _ ⟨u, rfl⟩
      exact (abs_le.mp (abs_bellmanActionVal_le hF hw hq hγ₀ hC V d.as.1 d.as.2 u)).1⟩
  have hbddW : BddBelow (Set.range fun u : U ↦
      bellmanActionVal (Xi := Xi) c F hF varpi q γ W d.as.1 d.as.2 u) :=
    ⟨-(C + γ * ‖W.1‖), by
      rintro _ ⟨u, rfl⟩
      exact (abs_le.mp (abs_bellmanActionVal_le hF hw hq hγ₀ hC W d.as.1 d.as.2 u)).1⟩
  have h1 : (⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ V d.as.1 d.as.2 u) -
      (⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ W d.as.1 d.as.2 u) ≤
      γ * ‖V.1 - W.1‖ := by
    refine ciInf_sub_ciInf_le hbddV fun u ↦ ?_
    have hd := abs_bellmanActionVal_sub_le hF hXi hw hq hγ₀ hC hc_meas hF_meas V W d.as.1 d.as.2 u
    linarith [(abs_le.mp hd).2]
  have h2 : (⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ W d.as.1 d.as.2 u) -
      (⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ V d.as.1 d.as.2 u) ≤
      γ * ‖V.1 - W.1‖ := by
    refine ciInf_sub_ciInf_le hbddW fun u ↦ ?_
    have hd := abs_bellmanActionVal_sub_le hF hXi hw hq hγ₀ hC hc_meas hF_meas V W d.as.1 d.as.2 u
    linarith [(abs_le.mp hd).1]
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- The unique true optimal value function $V^* \in \mathbb{B}(\mathcal{X} \times \mathcal{H})$
solving the Bellman equation `\eqref{bell-inf}`. -/
def optValue
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ) (hq : IsCondDensity Xi q)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hU : U.Nonempty)
    (hT_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦ ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ V x h u) :
    BoundedContextFun X H :=
  (contractingWith_bellmanOp c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU
    hT_meas).fixedPoint
    (bellmanOp c F hF varpi hw q hq γ C hγ₀ hC hU hT_meas)

/-- Fixed-point property $V^* = \mathcal{T} V^*$ (`\eqref{bell-inf}`). -/
theorem bellmanOp_optValue
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ) (hq : IsCondDensity Xi q)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hU : U.Nonempty)
    (hT_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦ ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ V x h u) :
    bellmanOp (Xi := Xi) c F hF varpi hw q hq γ C hγ₀ hC hU hT_meas
      (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas) =
      optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas :=
  (contractingWith_bellmanOp c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU
    hT_meas).fixedPoint_isFixedPt

/-- State-action Bayesian Bellman evaluation (`\eqref{bell-bayes-inf}`). -/
def bayesBellmanActionVal
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    (γ : ℝ) (V : BoundedContextFun X H) (x : X) (h : H) (u : U) : ℝ :=
  postPredExp Xi Theta f varpi p xi eta N h
    (stageContinuation (Xi := Xi) c F hF varpi γ V x h u)

/-- Definitional unfolding of `bayesBellmanActionVal`. -/
lemma bayesBellmanActionVal_def
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    (γ : ℝ) (V : BoundedContextFun X H) (x : X) (h : H) (u : U) :
    bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ V x h u =
      postPredExp Xi Theta f varpi p xi eta N h
        (stageContinuation (Xi := Xi) c F hF varpi γ V x h u) := rfl

/-- Uniform bound on `bayesBellmanActionVal`. -/
lemma abs_bayesBellmanActionVal_le
    {c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)}
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp : IsPriorDensity Theta p)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    {γ C : ℝ} (hγ₀ : 0 ≤ γ) (hC₀ : 0 ≤ C) (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (V : BoundedContextFun X H) (x : X) (h : H) (u : U) :
    |bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ V x h u| ≤
      C + γ * ‖V.1‖ := by
  have hC_nonneg : 0 ≤ C + γ * ‖V.1‖ := add_nonneg hC₀ (mul_nonneg hγ₀ (norm_nonneg V.1))
  rw [bayesBellmanActionVal, postPredExp]
  have hint_rhs : IntegrableOn
      (fun θ ↦ (C + γ * ‖V.1‖) * postDensityN Theta f varpi p xi eta N θ) Theta volume := by
    have hp_ion : IntegrableOn (postDensityN Theta f varpi p xi eta N) Theta volume := by
      by_cases hion : IntegrableOn (fun θ ↦ likN f varpi xi eta N θ * p θ) Theta volume
      · exact hion.div_const (postNormN Theta f varpi p xi eta N)
      · have hzero : postNormN Theta f varpi p xi eta N = 0 := integral_undef hion
        have hfun : postDensityN Theta f varpi p xi eta N = fun _ ↦ 0 := by
          ext θ; simp [postDensityN_def, hzero]
        rw [hfun]
        exact integrableOn_zero
    exact hp_ion.const_mul (C + γ * ‖V.1‖)
  calc
    |∫ θ in Theta,
        (∫ ξ in Xi, stageContinuation (Xi := Xi) c F hF varpi γ V x h u ξ * f h θ ξ) *
        postDensityN Theta f varpi p xi eta N θ|
      ≤ ∫ θ in Theta, |(∫ ξ in Xi,
          stageContinuation (Xi := Xi) c F hF varpi γ V x h u ξ * f h θ ξ) *
          postDensityN Theta f varpi p xi eta N θ| := abs_integral_le_integral_abs
    _ ≤ ∫ θ in Theta, (C + γ * ‖V.1‖) * postDensityN Theta f varpi p xi eta N θ := by
        refine setIntegral_mono_of_nonneg (fun _ _ ↦ abs_nonneg _) (fun θ hθ ↦ ?_) hint_rhs
        have hpd_nonneg := postDensityN_nonneg Theta f varpi p xi eta N θ hf.2.1 hw.1 hp.2.1
        rw [abs_mul, abs_of_nonneg hpd_nonneg]
        refine mul_le_mul_of_nonneg_right ?_ hpd_nonneg
        have hqθ : IsCondDensity Xi (fun h' ξ ↦ f h' θ ξ) :=
          ⟨fun h' ↦ hf.1 h' θ, fun h' ξ ↦ hf.2.1 h' θ ξ, fun h' ↦ hf.2.2 h' θ hθ⟩
        exact abs_bellmanActionVal_le hF hw hqθ hγ₀ hC V x h u
    _ = (C + γ * ‖V.1‖) * ∫ θ in Theta, postDensityN Theta f varpi p xi eta N θ :=
        integral_const_mul _ _
    _ ≤ (C + γ * ‖V.1‖) * 1 := mul_le_mul_of_nonneg_left
        (integral_postDensityN_le_one Theta f varpi p xi eta N) hC_nonneg
    _ = C + γ * ‖V.1‖ := mul_one _

/-- Lipschitz contraction bound for `bayesBellmanActionVal`. -/
lemma abs_bayesBellmanActionVal_sub_le
    {c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)}
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi) (hTheta : MeasurableSet Theta)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp : IsPriorDensity Theta p)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    {γ C : ℝ} (hγ₀ : 0 ≤ γ) (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hf_joint : ∀ h, Measurable (Function.uncurry (f h)))
    (V W : BoundedContextFun X H) (x : X) (h : H) (u : U) :
    |bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ V x h u -
      bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ W x h u| ≤
      γ * ‖V.1 - W.1‖ := by
  have hpd_ion : IntegrableOn (postDensityN Theta f varpi p xi eta N) Theta volume := by
    by_cases hion : IntegrableOn (fun θ ↦ likN f varpi xi eta N θ * p θ) Theta volume
    · exact hion.div_const (postNormN Theta f varpi p xi eta N)
    · have hzero : postNormN Theta f varpi p xi eta N = 0 := integral_undef hion
      have hfun : postDensityN Theta f varpi p xi eta N = fun _ ↦ 0 := by
        ext θ; simp [postDensityN_def, hzero]
      rw [hfun]
      exact integrableOn_zero
  have hpd_meas : Measurable (postDensityN Theta f varpi p xi eta N) :=
    measurable_postDensityN Theta
      (fun h' ξ' ↦ (hf_joint h').comp (measurable_id.prodMk measurable_const))
      varpi hp.1 xi eta N
  have hint_outer : ∀ Z : BoundedContextFun X H, IntegrableOn
      (fun θ ↦ (∫ ξ in Xi, stageContinuation (Xi := Xi) c F hF varpi γ Z x h u ξ * f h θ ξ) *
        postDensityN Theta f varpi p xi eta N θ) Theta volume := by
    intro Z
    have hmeas_inner : StronglyMeasurable
        (fun θ ↦ ∫ ξ in Xi, stageContinuation (Xi := Xi) c F hF varpi γ Z x h u ξ * f h θ ξ) :=
      StronglyMeasurable.integral_prod_right'
        (((measurable_stageContinuation hF hXi hc_meas hF_meas varpi γ Z x h u).comp
          measurable_snd).mul (hf_joint h)).stronglyMeasurable
    refine Integrable.mono' (hpd_ion.const_mul (C + γ * ‖Z.1‖))
      (hmeas_inner.aestronglyMeasurable.mul hpd_meas.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hTheta] with θ hθ
    have hpd_nonneg := postDensityN_nonneg Theta f varpi p xi eta N θ hf.2.1 hw.1 hp.2.1
    have hqθ : IsCondDensity Xi (fun h' ξ ↦ f h' θ ξ) :=
      ⟨fun h' ↦ hf.1 h' θ, fun h' ξ ↦ hf.2.1 h' θ ξ, fun h' ↦ hf.2.2 h' θ hθ⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpd_nonneg]
    exact mul_le_mul_of_nonneg_right
      (abs_bellmanActionVal_le hF hw hqθ hγ₀ hC Z x h u) hpd_nonneg
  have hint_rhs : IntegrableOn
      (fun θ ↦ (γ * ‖V.1 - W.1‖) * postDensityN Theta f varpi p xi eta N θ) Theta volume :=
    hpd_ion.const_mul (γ * ‖V.1 - W.1‖)
  rw [bayesBellmanActionVal, bayesBellmanActionVal, postPredExp, postPredExp,
    ← integral_sub (hint_outer V) (hint_outer W)]
  calc
    |∫ θ in Theta, ((∫ ξ in Xi, stageContinuation (Xi := Xi) c F hF varpi γ V x h u ξ * f h θ ξ) *
        postDensityN Theta f varpi p xi eta N θ -
        (∫ ξ in Xi, stageContinuation (Xi := Xi) c F hF varpi γ W x h u ξ * f h θ ξ) *
        postDensityN Theta f varpi p xi eta N θ)|
      ≤ ∫ θ in Theta,
          |(∫ ξ in Xi, stageContinuation (Xi := Xi) c F hF varpi γ V x h u ξ * f h θ ξ) *
              postDensityN Theta f varpi p xi eta N θ -
            (∫ ξ in Xi, stageContinuation (Xi := Xi) c F hF varpi γ W x h u ξ * f h θ ξ) *
              postDensityN Theta f varpi p xi eta N θ| := abs_integral_le_integral_abs
    _ ≤ ∫ θ in Theta, (γ * ‖V.1 - W.1‖) * postDensityN Theta f varpi p xi eta N θ := by
        refine setIntegral_mono_of_nonneg (fun _ _ ↦ abs_nonneg _) (fun θ hθ ↦ ?_) hint_rhs
        have hpd_nonneg := postDensityN_nonneg Theta f varpi p xi eta N θ hf.2.1 hw.1 hp.2.1
        have hqθ : IsCondDensity Xi (fun h' ξ ↦ f h' θ ξ) :=
          ⟨fun h' ↦ hf.1 h' θ, fun h' ξ ↦ hf.2.1 h' θ ξ, fun h' ↦ hf.2.2 h' θ hθ⟩
        rw [← sub_mul, abs_mul, abs_of_nonneg hpd_nonneg]
        exact mul_le_mul_of_nonneg_right
          (abs_bellmanActionVal_sub_le hF hXi hw hqθ hγ₀ hC hc_meas hF_meas V W x h u) hpd_nonneg
    _ = (γ * ‖V.1 - W.1‖) * ∫ θ in Theta, postDensityN Theta f varpi p xi eta N θ :=
        integral_const_mul _ _
    _ ≤ (γ * ‖V.1 - W.1‖) * 1 := mul_le_mul_of_nonneg_left
        (integral_postDensityN_le_one Theta f varpi p xi eta N) (mul_nonneg hγ₀ (norm_nonneg _))
    _ = γ * ‖V.1 - W.1‖ := mul_one _

/-- Measurability predicate for the infimum in the Bayesian Bellman operator along `(xi, eta, N)`.
-/
def IsBayesBellmanMeasurable
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ) (γ : ℝ) : Prop :=
  ∀ V : BoundedContextFun X H, ∀ h : H,
    Measurable fun x : X ↦
      ⨅ u : U, bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ V x h u

/-- The Bayesian Bellman optimality operator $\mathcal{T}_N$ on
$\mathbb{B}(\mathcal{X} \times \mathcal{H})$ (`\eqref{bell-bayes-inf}`). -/
def bayesBellmanOp
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hf : IsParamDensityFamily Xi Theta f)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (p : EuclideanSpace ℝ (Fin dTheta) → ℝ) (hp : IsPriorDensity Theta p)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hC₀ : 0 ≤ C) (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hU : U.Nonempty)
    (hTN_meas : IsBayesBellmanMeasurable (X := X) (U := U) (Xi := Xi)
      c F hF Theta f varpi p xi eta N γ)
    (V : BoundedContextFun X H) : BoundedContextFun X H :=
  mkBoundedContext
    (fun xh : X × H ↦
      ⨅ u : U, bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ V xh.1 xh.2 u)
    (C := C + γ * ‖V.1‖)
    (fun ⟨x, h⟩ ↦ by
      have : Nonempty U := hU.to_subtype
      have hbdd_below : BddBelow (Set.range fun u : U ↦
          bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ V x h u) :=
        ⟨-(C + γ * ‖V.1‖), by
          rintro _ ⟨u, rfl⟩
          exact (abs_le.mp (abs_bayesBellmanActionVal_le hF hf hw hp xi eta N
            hγ₀ hC₀ hC V x h u)).1⟩
      rw [abs_le]
      refine ⟨le_ciInf fun u ↦ ?_,
        ciInf_le_of_le hbdd_below ⟨hU.some, hU.some_mem⟩ ?_⟩
      · exact (abs_le.mp (abs_bayesBellmanActionVal_le hF hf hw hp xi eta N
          hγ₀ hC₀ hC V x h u)).1
      · exact (abs_le.mp (abs_bayesBellmanActionVal_le hF hf hw hp xi eta N
          hγ₀ hC₀ hC V x h ⟨hU.some, hU.some_mem⟩)).2)
    (hTN_meas V)

/-- Pointwise evaluation of `bayesBellmanOp`. -/
@[simp, grind =]
lemma bayesBellmanOp_apply
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hf : IsParamDensityFamily Xi Theta f)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (p : EuclideanSpace ℝ (Fin dTheta) → ℝ) (hp : IsPriorDensity Theta p)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hC₀ : 0 ≤ C) (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hU : U.Nonempty)
    (hTN_meas : IsBayesBellmanMeasurable (X := X) (U := U) (Xi := Xi)
      c F hF Theta f varpi p xi eta N γ)
    (V : BoundedContextFun X H) (d : DiscreteSpace (X × H)) :
    (bayesBellmanOp (Xi := Xi) c F hF f hf varpi hw p hp xi eta N
        γ C hγ₀ hC₀ hC hU hTN_meas V).1 d =
      ⨅ u : U, bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ V
        d.as.1 d.as.2 u := by
  simp only [bayesBellmanOp, mkBoundedContext_apply]

/-- `bayesBellmanOp` is a $\gamma$-contraction on $\mathbb{B}(\mathcal{X} \times \mathcal{H})$
for every sample size $N \in \mathbb{N}$. -/
theorem contractingWith_bayesBellmanOp
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi) (hTheta : MeasurableSet Theta)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hf : IsParamDensityFamily Xi Theta f)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (p : EuclideanSpace ℝ (Fin dTheta) → ℝ) (hp : IsPriorDensity Theta p)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC₀ : 0 ≤ C)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hf_joint : ∀ h, Measurable (Function.uncurry (f h)))
    (hU : U.Nonempty)
    (hTN_meas : IsBayesBellmanMeasurable (X := X) (U := U) (Xi := Xi)
      c F hF Theta f varpi p xi eta N γ) :
    ContractingWith ⟨γ, hγ₀⟩
      (bayesBellmanOp (Xi := Xi) c F hF f hf varpi hw p hp xi eta N
        γ C hγ₀ hC₀ hC hU hTN_meas) := by
  have : Nonempty U := hU.to_subtype
  refine ⟨NNReal.coe_lt_one.mp hγ₁, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  change dist (bayesBellmanOp (Xi := Xi) c F hF f hf varpi hw p hp xi eta N
      γ C hγ₀ hC₀ hC hU hTN_meas V).1
      (bayesBellmanOp (Xi := Xi) c F hF f hf varpi hw p hp xi eta N
        γ C hγ₀ hC₀ hC hU hTN_meas W).1 ≤
    (γ : ℝ) * dist V.1 W.1
  rw [dist_eq_norm, dist_eq_norm]
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun d ↦ ?_
  rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs,
    bayesBellmanOp_apply, bayesBellmanOp_apply]
  have hbddV : BddBelow (Set.range fun u : U ↦
      bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ V d.as.1 d.as.2 u) :=
    ⟨-(C + γ * ‖V.1‖), by
      rintro _ ⟨u, rfl⟩
      exact (abs_le.mp (abs_bayesBellmanActionVal_le hF hf hw hp xi eta N
        hγ₀ hC₀ hC V d.as.1 d.as.2 u)).1⟩
  have hbddW : BddBelow (Set.range fun u : U ↦
      bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ W d.as.1 d.as.2 u) :=
    ⟨-(C + γ * ‖W.1‖), by
      rintro _ ⟨u, rfl⟩
      exact (abs_le.mp (abs_bayesBellmanActionVal_le hF hf hw hp xi eta N
        hγ₀ hC₀ hC W d.as.1 d.as.2 u)).1⟩
  have h1 : (⨅ u : U, bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ V
      d.as.1 d.as.2 u) -
      (⨅ u : U, bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ W
      d.as.1 d.as.2 u) ≤ γ * ‖V.1 - W.1‖ := by
    refine ciInf_sub_ciInf_le hbddV fun u ↦ ?_
    have hd := abs_bayesBellmanActionVal_sub_le hF hXi hTheta hf hw hp xi eta N
      hγ₀ hC hc_meas hF_meas hf_joint V W d.as.1 d.as.2 u
    linarith [(abs_le.mp hd).2]
  have h2 : (⨅ u : U, bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ W
      d.as.1 d.as.2 u) -
      (⨅ u : U, bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ V
      d.as.1 d.as.2 u) ≤ γ * ‖V.1 - W.1‖ := by
    refine ciInf_sub_ciInf_le hbddW fun u ↦ ?_
    have hd := abs_bayesBellmanActionVal_sub_le hF hXi hTheta hf hw hp xi eta N
      hγ₀ hC hc_meas hF_meas hf_joint V W d.as.1 d.as.2 u
    linarith [(abs_le.mp hd).1]
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- The unique Bayesian optimal value function $V_N^* \in \mathbb{B}(\mathcal{X} \times
\mathcal{H})$ solving the Bayesian Bellman equation `\eqref{bell-bayes-inf}`. -/
def bayesOptValue
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi) (hTheta : MeasurableSet Theta)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hf : IsParamDensityFamily Xi Theta f)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (p : EuclideanSpace ℝ (Fin dTheta) → ℝ) (hp : IsPriorDensity Theta p)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC₀ : 0 ≤ C)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hf_joint : ∀ h, Measurable (Function.uncurry (f h)))
    (hU : U.Nonempty)
    (hTN_meas : IsBayesBellmanMeasurable (X := X) (U := U) (Xi := Xi)
      c F hF Theta f varpi p xi eta N γ) :
    BoundedContextFun X H :=
  (contractingWith_bayesBellmanOp c F hF hXi hTheta f hf varpi hw p hp xi eta N
    γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU hTN_meas).fixedPoint
    (bayesBellmanOp c F hF f hf varpi hw p hp xi eta N γ C hγ₀ hC₀ hC hU hTN_meas)

/-- Fixed-point property $V_N^* = \mathcal{T}_N V_N^*$ (`\eqref{bell-bayes-inf}`). -/
theorem bayesBellmanOp_bayesOptValue
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi) (hTheta : MeasurableSet Theta)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hf : IsParamDensityFamily Xi Theta f)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (p : EuclideanSpace ℝ (Fin dTheta) → ℝ) (hp : IsPriorDensity Theta p)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC₀ : 0 ≤ C)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hf_joint : ∀ h, Measurable (Function.uncurry (f h)))
    (hU : U.Nonempty)
    (hTN_meas : IsBayesBellmanMeasurable (X := X) (U := U) (Xi := Xi)
      c F hF Theta f varpi p xi eta N γ) :
    bayesBellmanOp (Xi := Xi) c F hF f hf varpi hw p hp xi eta N
        γ C hγ₀ hC₀ hC hU hTN_meas
      (bayesOptValue c F hF hXi hTheta f hf varpi hw p hp xi eta N
        γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU hTN_meas) =
      bayesOptValue c F hF hXi hTheta f hf varpi hw p hp xi eta N
        γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU hTN_meas :=
  (contractingWith_bayesBellmanOp c F hF hXi hTheta f hf varpi hw p hp xi eta N
    γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU hTN_meas).fixedPoint_isFixedPt

/-- Fixed-policy Bellman evaluation operator $\mathcal{T}_\theta^\pi$ for a stationary Markov
policy $\pi : \mathcal{X} \times \mathcal{H} \to \mathcal{U}$ under parameter $\theta \in
\Theta$. -/
def policyBellmanOp
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hf : IsParamDensityFamily Xi Theta f)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (pi : X → H → U) {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta)
    (hpol_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦
        bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ ξ) γ V x h (pi x h))
    (V : BoundedContextFun X H) : BoundedContextFun X H :=
  mkBoundedContext
    (fun xh : X × H ↦ bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ ξ)
      γ V xh.1 xh.2 (pi xh.1 xh.2))
    (C := C + γ * ‖V.1‖)
    (fun ⟨x, h⟩ ↦ abs_bellmanActionVal_le hF hw
      ⟨fun h' ↦ hf.1 h' θ, fun h' ξ ↦ hf.2.1 h' θ ξ, fun h' ↦ hf.2.2 h' θ hθ⟩
      hγ₀ hC V x h (pi x h))
    (hpol_meas V)

/-- Pointwise evaluation of `policyBellmanOp`. -/
@[simp, grind =]
lemma policyBellmanOp_apply
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hf : IsParamDensityFamily Xi Theta f)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (pi : X → H → U) {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta)
    (hpol_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦
        bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ ξ) γ V x h (pi x h))
    (V : BoundedContextFun X H) (d : DiscreteSpace (X × H)) :
    (policyBellmanOp (Xi := Xi) c F hF varpi hw f hf γ C hγ₀ hC pi hθ hpol_meas V).1 d =
      bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ ξ)
        γ V d.as.1 d.as.2 (pi d.as.1 d.as.2) := by
  simp only [policyBellmanOp, mkBoundedContext_apply]

/-- `policyBellmanOp` is a $\gamma$-contraction on $\mathbb{B}(\mathcal{X} \times \mathcal{H})$
for every $\theta \in \Theta$. -/
theorem contractingWith_policyBellmanOp
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hf : IsParamDensityFamily Xi Theta f)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (pi : X → H → U) {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta)
    (hpol_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦
        bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ ξ) γ V x h (pi x h)) :
    ContractingWith ⟨γ, hγ₀⟩
      (policyBellmanOp (Xi := Xi) c F hF varpi hw f hf γ C hγ₀ hC pi hθ hpol_meas) := by
  refine ⟨NNReal.coe_lt_one.mp hγ₁, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  change dist (policyBellmanOp (Xi := Xi) c F hF varpi hw f hf γ C hγ₀ hC pi hθ hpol_meas V).1
      (policyBellmanOp (Xi := Xi) c F hF varpi hw f hf γ C hγ₀ hC pi hθ hpol_meas W).1 ≤
    (γ : ℝ) * dist V.1 W.1
  rw [dist_eq_norm, dist_eq_norm]
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun d ↦ ?_
  rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs,
    policyBellmanOp_apply, policyBellmanOp_apply]
  have hqθ : IsCondDensity Xi (fun h' ξ ↦ f h' θ ξ) :=
    ⟨fun h' ↦ hf.1 h' θ, fun h' ξ ↦ hf.2.1 h' θ ξ, fun h' ↦ hf.2.2 h' θ hθ⟩
  exact abs_bellmanActionVal_sub_le hF hXi hw hqθ hγ₀ hC hc_meas hF_meas V W
    d.as.1 d.as.2 (pi d.as.1 d.as.2)

/-- The unique fixed-policy value function $V_\theta^\pi \in \mathbb{B}(\mathcal{X} \times
\mathcal{H})$ solving $V_\theta^\pi = \mathcal{T}_\theta^\pi V_\theta^\pi$. -/
def policyValue
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hf : IsParamDensityFamily Xi Theta f)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (pi : X → H → U) {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta)
    (hpol_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦
        bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ ξ) γ V x h (pi x h)) :
    BoundedContextFun X H :=
  (contractingWith_policyBellmanOp c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC
    hc_meas hF_meas pi hθ hpol_meas).fixedPoint
    (policyBellmanOp c F hF varpi hw f hf γ C hγ₀ hC pi hθ hpol_meas)

/-- Fixed-point property $V_\theta^\pi = \mathcal{T}_\theta^\pi V_\theta^\pi$. -/
theorem policyBellmanOp_policyValue
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hf : IsParamDensityFamily Xi Theta f)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (pi : X → H → U) {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta)
    (hpol_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦
        bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ ξ) γ V x h (pi x h)) :
    policyBellmanOp (Xi := Xi) c F hF varpi hw f hf γ C hγ₀ hC pi hθ hpol_meas
      (policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi hθ hpol_meas) =
      policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas pi hθ hpol_meas :=
  (contractingWith_policyBellmanOp c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC
    hc_meas hF_meas pi hθ hpol_meas).fixedPoint_isFixedPt

/-- Optimality predicate (`\eqref{optsol}`) for a stationary Markov policy $\pi_N^*$ attaining
the minimum in the Bayesian Bellman equation at $V_N^*$. -/
def IsBayesOptimalPolicy
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    (γ : ℝ) (VN : BoundedContextFun X H) (piN : X → H → U) : Prop :=
  ∀ (x : X) (h : H),
    bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ VN x h (piN x h) =
      ⨅ u : U, bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ VN x h u

/-- Decomposition identity `\eqref{eq:VNVtheta-identity}` expressing $V_N^*(x, \eta) -
\mathbb{E}_{\theta \sim \mathsf{p}_N}[V_\theta^{\pi^*}(x, \eta)]$ for any Bayesian optimal
policy $\pi_N^*$. -/
theorem bayesOptValue_sub_postMean_policyValue_eq
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hXi : MeasurableSet Xi) (hTheta : MeasurableSet Theta)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hf : IsParamDensityFamily Xi Theta f)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (p : EuclideanSpace ℝ (Fin dTheta) → ℝ) (hp : IsPriorDensity Theta p)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC₀ : 0 ≤ C)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hf_joint : ∀ h, Measurable (Function.uncurry (f h)))
    (hU : U.Nonempty)
    (hTN_meas : IsBayesBellmanMeasurable (X := X) (U := U) (Xi := Xi)
      c F hF Theta f varpi p xi eta N γ)
    (piN piStar : X → H → U)
    (hpiN : IsBayesOptimalPolicy (Xi := Xi) c F hF Theta f varpi p xi eta N γ
      (bayesOptValue c F hF hXi hTheta f hf varpi hw p hp xi eta N
        γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU hTN_meas) piN)
    (VTheta : EuclideanSpace ℝ (Fin dTheta) → BoundedContextFun X H)
    (hVTheta : ∀ θ (hθ : θ ∈ Theta),
      ∃ hpol_meas,
        VTheta θ = policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC
          hc_meas hF_meas piStar hθ hpol_meas)
    (x : X) (h : H) :
    (bayesOptValue c F hF hXi hTheta f hf varpi hw p hp xi eta N
        γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU hTN_meas).1 (DiscreteSpace.mk (x, h)) -
      ∫ θ in Theta, (VTheta θ).1 (DiscreteSpace.mk (x, h)) *
        postDensityN Theta f varpi p xi eta N θ =
    postPredExp Xi Theta f varpi p xi eta N h
        (stageContinuation (Xi := Xi) c F hF varpi γ
          (bayesOptValue c F hF hXi hTheta f hf varpi hw p hp xi eta N
            γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU hTN_meas) x h (piN x h)) -
      ∫ θ in Theta,
        (∫ ξ in Xi, stageContinuation (Xi := Xi) c F hF varpi γ (VTheta θ) x h (piStar x h) ξ *
          f h θ ξ) * postDensityN Theta f varpi p xi eta N θ := by
  set VN := bayesOptValue c F hF hXi hTheta f hf varpi hw p hp xi eta N
    γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU hTN_meas
  have hVN_lhs : VN.1 (DiscreteSpace.mk (x, h)) =
      postPredExp Xi Theta f varpi p xi eta N h
        (stageContinuation (Xi := Xi) c F hF varpi γ VN x h (piN x h)) := by
    calc
      VN.1 (DiscreteSpace.mk (x, h)) =
          (bayesBellmanOp (Xi := Xi) c F hF f hf varpi hw p hp xi eta N
            γ C hγ₀ hC₀ hC hU hTN_meas VN).1 (DiscreteSpace.mk (x, h)) := by
        rw [bayesBellmanOp_bayesOptValue]
      _ = ⨅ u : U, bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N
            γ VN x h u := by
        simp only [bayesBellmanOp, mkBoundedContext_apply]
      _ = bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N
            γ VN x h (piN x h) := (hpiN x h).symm
      _ = postPredExp Xi Theta f varpi p xi eta N h
            (stageContinuation (Xi := Xi) c F hF varpi γ VN x h (piN x h)) := rfl
  have hVTheta_rhs :
      (∫ θ in Theta, (VTheta θ).1 (DiscreteSpace.mk (x, h)) *
        postDensityN Theta f varpi p xi eta N θ) =
      ∫ θ in Theta,
        (∫ ξ in Xi, stageContinuation (Xi := Xi) c F hF varpi γ (VTheta θ) x h (piStar x h) ξ *
          f h θ ξ) * postDensityN Theta f varpi p xi eta N θ := by
    refine setIntegral_congr_fun hTheta fun θ hθ ↦ ?_
    congr 1
    obtain ⟨hpol_meas, hVθ⟩ := hVTheta θ hθ
    rw [hVθ]
    calc
      (policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas piStar hθ hpol_meas).1
          (DiscreteSpace.mk (x, h)) =
          (policyBellmanOp (Xi := Xi) c F hF varpi hw f hf γ C hγ₀ hC piStar hθ hpol_meas
            (policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC
              hc_meas hF_meas piStar hθ hpol_meas)).1
            (DiscreteSpace.mk (x, h)) := by
        rw [policyBellmanOp_policyValue]
      _ = ∫ ξ in Xi, stageContinuation (Xi := Xi) c F hF varpi γ
            (policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC
              hc_meas hF_meas piStar hθ hpol_meas)
            x h (piStar x h) ξ * f h θ ξ := by
        simp only [policyBellmanOp, mkBoundedContext_apply, bellmanActionVal]
  rw [hVN_lhs, hVTheta_rhs]

end BellmanOperators

end Papers.arxiv_2602_22047
