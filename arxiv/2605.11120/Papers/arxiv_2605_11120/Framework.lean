module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raktim Bhattacharya, "Sensor Design for
   Accuracy-Bounded Estimation via Maximum-Entropy Likelihood Synthesis", arXiv:2605.11120 (v1),
   https://arxiv.org/abs/2605.11120. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.Analysis.Convex.Function
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Topology.Order.Real
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# General Maximum-Entropy Likelihood Synthesis Framework

This module formalizes the general maximum-entropy likelihood synthesis framework, Bayesian
likelihood recovery, and discrete particle instantiation under standard Lean axioms.

Given a prior measure $\pi^-$ and a target posterior $\pi^\star$ on a measurable space
$\mathcal{X}$, together with a discrepancy functional $\mathcal{D}$ and tolerance $\varepsilon$,
the synthesis problem selects a probability measure $\pi_{\mathrm{opt}} \ll \pi^-$ minimizing
the Kullback–Leibler divergence $D_{\mathrm{KL}}(\pi \| \pi^-)$ subject to
$\mathcal{D}(\pi, \pi^\star) \le \varepsilon$. When the constraint set is convex, strict
convexity of relative entropy ensures uniqueness of $\pi_{\mathrm{opt}}$, and the Radon–Nikodym
derivative $d\pi_{\mathrm{opt}} / d\pi^-$ is the unique (up to positive scaling) nonnegative
likelihood function whose Bayesian update recovers $\pi_{\mathrm{opt}}$. Specializing to weighted
particle representations on $\mathrm{Fin}\,N$ yields the finite-dimensional simplex optimization
problem, strict convexity and continuity of the particle Kullback–Leibler objective on the
prior-supported face, existence and uniqueness under convexity and lower semicontinuity, and
discrete likelihood recovery $L_i^\star \propto w_{\mathrm{opt}, i} / w_{\mathrm{prior}, i}$.

## Main declarations

- Measure-level Bayesian update: `bayesUpdateMeasure`, `bayesUpdateMeasure_def`,
  `bayesUpdateMeasure_apply`, `isProbabilityMeasure_bayesUpdateMeasure`,
  `bayesUpdateMeasure_absolutelyContinuous`, `rnDeriv_bayesUpdateMeasure`,
  `bayesUpdateMeasure_const_mul`, `bayesUpdateMeasure_congr_ae`.
- Maximum-entropy likelihood synthesis problem: `synthesisConstraintSet`,
  `synthesisConstraintSet_def`, `mem_synthesisConstraintSet_iff`, `IsMaxEntPosterior`,
  `isMaxEntPosterior_def`, `isMaxEntPosterior_iff`, `isProbabilityMeasure_smul_add_smul`,
  `convex_synthesisConstraintSet_iff`, `convex_synthesisConstraintSet_of_max_le`,
  `convex_synthesisConstraintSet_of_convex`, `unique_isMaxEntPosterior`.
- Bayesian likelihood recovery: `optimalLikelihood`, `optimalLikelihood_def`,
  `optimalLikelihood_apply`, `measurable_optimalLikelihood`, `optimalLikelihood_nonneg`,
  `integrable_optimalLikelihood`, `integral_optimalLikelihood`,
  `bayesUpdateMeasure_optimalLikelihood`, `bayesUpdateMeasure_const_mul_optimalLikelihood`,
  `bayesUpdateMeasure_eq_iff_ae_const_mul`, `prop_likelihood_recovery`.
- Particle instantiation: `particleKL`, `particleKL_def`, `particleKL_eq_sum_klFun`,
  `particleKL_nonneg`, `particleKL_eq_zero_iff`, `strictConvexOn_particleKL`,
  `continuous_particleKL`, `continuousOn_particleKL`, `isCompact_setOf_isWeightVec`,
  `isCompact_setOf_isWeightVec_supported`, `finiteProbMeasure_absolutelyContinuous`,
  `klDiv_finiteProbMeasure_eq_particleKL_of_injective`, `klDiv_finiteProbMeasure_id`,
  `klDiv_finiteProbMeasure_le_particleKL`, `IsParticleMaxEntWeights`,
  `isParticleMaxEntWeights_def`, `isParticleMaxEntWeights_iff`,
  `existsUnique_isParticleMaxEntWeights_of_convex_lsc`, `particleBayesUpdate`,
  `particleBayesUpdate_def`, `particleBayesUpdate_apply`, `particleLikelihood`,
  `particleLikelihood_def`, `particleLikelihood_apply`, `isWeightVec_particleBayesUpdate`,
  `particleBayesUpdate_const_mul`, `particleBayesUpdate_particleLikelihood`,
  `bayesUpdateMeasure_finiteProbMeasure`, `particleBayesUpdate_eq_iff_const_mul`,
  `particleBayesUpdate_eq_iff_const_mul_of_pos`, `prop_particle_likelihood_recovery`.

## Source correspondence

- `main_v2.tex` (`arXiv:2605.11120v1`, Section 2
  `\label{sec:framework}`):
  - Eq. `\eqref{eq:bayes_update}`: `bayesUpdateMeasure`, `isProbabilityMeasure_bayesUpdateMeasure`,
    `bayesUpdateMeasure_const_mul`.
  - Eq. `\eqref{eq:generic_problem}`: `synthesisConstraintSet`, `IsMaxEntPosterior`,
    `unique_isMaxEntPosterior`.
  - Proposition `\ref{prop:likelihood_recovery}` and Eq. `\eqref{eq:rn_ratio}`:
    `optimalLikelihood`, `bayesUpdateMeasure_optimalLikelihood`,
    `bayesUpdateMeasure_eq_iff_ae_const_mul`, `prop_likelihood_recovery`.
  - Section `\ref{sec:particle_generic}`, Eq. `\eqref{eq:generic_particle_problem}`, and
    Eq. `\eqref{eq:particle_likelihood}`: `particleKL`, `strictConvexOn_particleKL`,
    `klDiv_finiteProbMeasure_le_particleKL`, `klDiv_finiteProbMeasure_eq_particleKL_of_injective`,
    `IsParticleMaxEntWeights`, `existsUnique_isParticleMaxEntWeights_of_convex_lsc`,
    `particleBayesUpdate`, `particleLikelihood`, `particleBayesUpdate_particleLikelihood`,
    `particleBayesUpdate_eq_iff_const_mul`, `prop_particle_likelihood_recovery`.

-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_11120

/-! ### 1. Measure-level Bayesian update -/

section BayesUpdate

variable {X : Type*} [MeasurableSpace X]

/-- Measure-level Bayesian update of a prior measure `π_prior` by a likelihood function
`L : X → ℝ`, defined by reweighting `π_prior` with normalized density
`x ↦ (∫ ξ, L ξ ∂π_prior)⁻¹ * L x`. Negative values of `L` are clamped to `0` by
`ENNReal.ofReal`. -/
def bayesUpdateMeasure (π_prior : Measure X) (L : X → ℝ) : Measure X :=
  π_prior.withDensity fun x ↦ ENNReal.ofReal ((∫ ξ, L ξ ∂π_prior)⁻¹ * L x)

/-- Definitional equation for `bayesUpdateMeasure`. -/
theorem bayesUpdateMeasure_def (π_prior : Measure X) (L : X → ℝ) :
    bayesUpdateMeasure π_prior L =
      π_prior.withDensity fun x ↦ ENNReal.ofReal ((∫ ξ, L ξ ∂π_prior)⁻¹ * L x) :=
  rfl

/-- Evaluation of `bayesUpdateMeasure` on a measurable set. -/
@[simp, grind =]
theorem bayesUpdateMeasure_apply (π_prior : Measure X) (L : X → ℝ) {s : Set X}
    (hs : MeasurableSet s) :
    bayesUpdateMeasure π_prior L s =
      ∫⁻ x in s, ENNReal.ofReal ((∫ ξ, L ξ ∂π_prior)⁻¹ * L x) ∂π_prior := by
  rw [bayesUpdateMeasure_def, withDensity_apply _ hs]

/-- If `L` is nonnegative, integrable against `π_prior`, and has strictly positive integral, then
`bayesUpdateMeasure π_prior L` is a probability measure. -/
theorem isProbabilityMeasure_bayesUpdateMeasure (π_prior : Measure X) {L : X → ℝ}
    (hL_nonneg : ∀ x, 0 ≤ L x) (hL_int : Integrable L π_prior)
    (hL_pos : 0 < ∫ ξ, L ξ ∂π_prior) :
    IsProbabilityMeasure (bayesUpdateMeasure π_prior L) := by
  refine ⟨?_⟩
  rw [bayesUpdateMeasure_apply _ _ MeasurableSet.univ, setLIntegral_univ]
  have h_int : Integrable (fun x ↦ (∫ ξ, L ξ ∂π_prior)⁻¹ * L x) π_prior :=
    hL_int.const_mul _
  have h_nonneg : 0 ≤ᵐ[π_prior] fun x ↦ (∫ ξ, L ξ ∂π_prior)⁻¹ * L x :=
    ae_of_all _ fun x ↦ mul_nonneg (inv_nonneg.2 hL_pos.le) (hL_nonneg x)
  rw [← ofReal_integral_eq_lintegral_ofReal h_int h_nonneg, integral_const_mul,
    inv_mul_cancel₀ hL_pos.ne', ENNReal.ofReal_one]

/-- The Bayesian posterior measure is always absolutely continuous with respect to the prior. -/
theorem bayesUpdateMeasure_absolutelyContinuous (π_prior : Measure X) (L : X → ℝ) :
    bayesUpdateMeasure π_prior L ≪ π_prior :=
  withDensity_absolutelyContinuous _ _

/-- Radon–Nikodym derivative of `bayesUpdateMeasure π_prior L` with respect to a `σ`-finite
prior `π_prior`. -/
theorem rnDeriv_bayesUpdateMeasure (π_prior : Measure X) [SigmaFinite π_prior] {L : X → ℝ}
    (hL : AEMeasurable L π_prior) :
    (bayesUpdateMeasure π_prior L).rnDeriv π_prior =ᵐ[π_prior]
      fun x ↦ ENNReal.ofReal ((∫ ξ, L ξ ∂π_prior)⁻¹ * L x) := by
  rw [bayesUpdateMeasure_def]
  exact Measure.rnDeriv_withDensity₀ π_prior (hL.const_mul _).ennreal_ofReal

/-- Multiplying the likelihood function by any positive constant leaves `bayesUpdateMeasure`
unchanged. -/
theorem bayesUpdateMeasure_const_mul (π_prior : Measure X) (L : X → ℝ) {c : ℝ} (hc : 0 < c) :
    bayesUpdateMeasure π_prior (fun x ↦ c * L x) = bayesUpdateMeasure π_prior L := by
  simp only [bayesUpdateMeasure_def]
  congr 1 with x
  congr 1
  rw [integral_const_mul, mul_inv]
  have h : c⁻¹ * (∫ ξ, L ξ ∂π_prior)⁻¹ * (c * L x) =
      (c⁻¹ * c) * ((∫ ξ, L ξ ∂π_prior)⁻¹ * L x) := by ring
  rw [h, inv_mul_cancel₀ hc.ne', one_mul]

/-- Likelihood functions that agree `π_prior`-almost everywhere induce the same Bayesian update
measure. -/
theorem bayesUpdateMeasure_congr_ae (π_prior : Measure X) {L₁ L₂ : X → ℝ}
    (h : L₁ =ᵐ[π_prior] L₂) :
    bayesUpdateMeasure π_prior L₁ = bayesUpdateMeasure π_prior L₂ := by
  have hint : ∫ ξ, L₁ ξ ∂π_prior = ∫ ξ, L₂ ξ ∂π_prior := integral_congr_ae h
  rw [bayesUpdateMeasure_def, bayesUpdateMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hint, hx]

end BayesUpdate

/-! ### 2. Maximum-entropy likelihood synthesis problem -/

section MaxEntProblem

variable {X : Type*} [MeasurableSpace X]

/-- The distributional accuracy constraint set
`{π | IsProbabilityMeasure π ∧ D π π_star ≤ ε}` around a desired posterior `π_star` with
discrepancy functional `D` and budget `ε`. -/
def synthesisConstraintSet (D : Measure X → Measure X → ℝ≥0∞)
    (π_star : Measure X) (ε : ℝ≥0∞) : Set (Measure X) :=
  {π | IsProbabilityMeasure π ∧ D π π_star ≤ ε}

/-- Definitional equation for `synthesisConstraintSet`. -/
theorem synthesisConstraintSet_def (D : Measure X → Measure X → ℝ≥0∞)
    (π_star : Measure X) (ε : ℝ≥0∞) :
    synthesisConstraintSet D π_star ε =
      {π | IsProbabilityMeasure π ∧ D π π_star ≤ ε} :=
  rfl

/-- Membership characterization for `synthesisConstraintSet`. -/
@[simp, grind =]
theorem mem_synthesisConstraintSet_iff (D : Measure X → Measure X → ℝ≥0∞)
    (π_star : Measure X) (ε : ℝ≥0∞) (π : Measure X) :
    π ∈ synthesisConstraintSet D π_star ε ↔
      IsProbabilityMeasure π ∧ D π π_star ≤ ε :=
  Iff.rfl

/-- `IsMaxEntPosterior D π_prior π_star ε π_opt` states that `π_opt` is a probability measure
satisfying `π_opt ≪ π_prior` and `D π_opt π_star ≤ ε` that minimizes
`InformationTheory.klDiv π π_prior` over all such measures `π`. -/
def IsMaxEntPosterior (D : Measure X → Measure X → ℝ≥0∞)
    (π_prior π_star : Measure X) (ε : ℝ≥0∞) (π_opt : Measure X) : Prop :=
  π_opt ∈ synthesisConstraintSet D π_star ε ∧
    π_opt ≪ π_prior ∧
    ∀ π ∈ synthesisConstraintSet D π_star ε, π ≪ π_prior →
      InformationTheory.klDiv π_opt π_prior ≤ InformationTheory.klDiv π π_prior

/-- Definitional equation for `IsMaxEntPosterior`. -/
theorem isMaxEntPosterior_def (D : Measure X → Measure X → ℝ≥0∞)
    (π_prior π_star : Measure X) (ε : ℝ≥0∞) (π_opt : Measure X) :
    IsMaxEntPosterior D π_prior π_star ε π_opt =
      (π_opt ∈ synthesisConstraintSet D π_star ε ∧
        π_opt ≪ π_prior ∧
        ∀ π ∈ synthesisConstraintSet D π_star ε, π ≪ π_prior →
          InformationTheory.klDiv π_opt π_prior ≤ InformationTheory.klDiv π π_prior) :=
  rfl

/-- Characterization of `IsMaxEntPosterior`. -/
@[simp, grind =]
theorem isMaxEntPosterior_iff (D : Measure X → Measure X → ℝ≥0∞)
    (π_prior π_star : Measure X) (ε : ℝ≥0∞) (π_opt : Measure X) :
    IsMaxEntPosterior D π_prior π_star ε π_opt ↔
      π_opt ∈ synthesisConstraintSet D π_star ε ∧
        π_opt ≪ π_prior ∧
        ∀ π ∈ synthesisConstraintSet D π_star ε, π ≪ π_prior →
          InformationTheory.klDiv π_opt π_prior ≤ InformationTheory.klDiv π π_prior :=
  Iff.rfl

/-- Any convex combination `(a : ℝ≥0) • π₁ + (b : ℝ≥0) • π₂` (`a + b = 1`) of probability
measures is a probability measure. -/
theorem isProbabilityMeasure_smul_add_smul {π₁ π₂ : Measure X}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    {a b : ℝ≥0} (hab : a + b = 1) :
    IsProbabilityMeasure (a • π₁ + b • π₂) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, measure_univ]
  rw [← add_smul, hab, one_smul]

/-- Characterization of `ℝ≥0`-convexity of `synthesisConstraintSet D π_star ε` in terms of
probability-measure mixtures `a • π₁ + b • π₂` with `a + b = 1`. -/
theorem convex_synthesisConstraintSet_iff (D : Measure X → Measure X → ℝ≥0∞)
    (π_star : Measure X) (ε : ℝ≥0∞) :
    Convex ℝ≥0 (synthesisConstraintSet D π_star ε) ↔
      ∀ {π₁ π₂ : Measure X},
        π₁ ∈ synthesisConstraintSet D π_star ε →
        π₂ ∈ synthesisConstraintSet D π_star ε →
        ∀ {a b : ℝ≥0}, a + b = 1 →
        a • π₁ + b • π₂ ∈ synthesisConstraintSet D π_star ε := by
  refine ⟨fun h {π₁ π₂} h₁ h₂ {a b} hab ↦ h h₁ h₂ zero_le zero_le hab, ?_⟩
  intro h π₁ h₁ π₂ h₂ a b _ _ hab
  exact h h₁ h₂ hab

/-- If `D · π_star` is quasiconvex on probability measures, then `synthesisConstraintSet D π_star ε`
is `ℝ≥0`-convex. -/
theorem convex_synthesisConstraintSet_of_max_le {D : Measure X → Measure X → ℝ≥0∞}
    {π_star : Measure X} {ε : ℝ≥0∞}
    (hD : ∀ {π₁ π₂ : Measure X}, IsProbabilityMeasure π₁ → IsProbabilityMeasure π₂ →
      ∀ {a b : ℝ≥0}, a + b = 1 → D (a • π₁ + b • π₂) π_star ≤ max (D π₁ π_star) (D π₂ π_star)) :
    Convex ℝ≥0 (synthesisConstraintSet D π_star ε) := by
  rw [convex_synthesisConstraintSet_iff]
  rintro π₁ π₂ h₁ h₂ a b hab
  have := h₁.1
  have := h₂.1
  exact ⟨isProbabilityMeasure_smul_add_smul hab,
    (hD h₁.1 h₂.1 hab).trans (max_le h₁.2 h₂.2)⟩

/-- If `D · π_star` is convex on probability measures, then `synthesisConstraintSet D π_star ε` is
`ℝ≥0`-convex. -/
theorem convex_synthesisConstraintSet_of_convex {D : Measure X → Measure X → ℝ≥0∞}
    {π_star : Measure X} {ε : ℝ≥0∞}
    (hD : ∀ {π₁ π₂ : Measure X}, IsProbabilityMeasure π₁ → IsProbabilityMeasure π₂ →
      ∀ {a b : ℝ≥0}, a + b = 1 → D (a • π₁ + b • π₂) π_star ≤ a * D π₁ π_star + b * D π₂ π_star) :
    Convex ℝ≥0 (synthesisConstraintSet D π_star ε) := by
  refine convex_synthesisConstraintSet_of_max_le fun {π₁ π₂} h₁ h₂ {a b} hab ↦ ?_
  calc
    D (a • π₁ + b • π₂) π_star
        ≤ a * D π₁ π_star + b * D π₂ π_star := hD h₁ h₂ hab
    _ ≤ a * max (D π₁ π_star) (D π₂ π_star) + b * max (D π₁ π_star) (D π₂ π_star) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = ((a + b : ℝ≥0) : ℝ≥0∞) * max (D π₁ π_star) (D π₂ π_star) := by
        rw [← add_mul, ENNReal.coe_add]
    _ = max (D π₁ π_star) (D π₂ π_star) := by
        rw [hab, ENNReal.coe_one, one_mul]

/-- **Uniqueness of the maximum-entropy posterior.** When the constraint set
`synthesisConstraintSet D π_star ε` is closed under convex combinations and at least one
optimal posterior has finite relative entropy with respect to the finite prior `π_prior`, the
solution to the maximum-entropy likelihood synthesis problem is unique. -/
theorem unique_isMaxEntPosterior {D : Measure X → Measure X → ℝ≥0∞}
    {π_prior π_star π₁ π₂ : Measure X} {ε : ℝ≥0∞} [IsFiniteMeasure π_prior]
    (h_conv : Convex ℝ≥0 (synthesisConstraintSet D π_star ε))
    (h₁ : IsMaxEntPosterior D π_prior π_star ε π₁)
    (h₂ : IsMaxEntPosterior D π_prior π_star ε π₂)
    (h_fin : InformationTheory.klDiv π₁ π_prior ≠ ⊤) :
    π₁ = π₂ := by
  obtain ⟨h₁_mem, h₁_ac, h₁_min⟩ := h₁
  obtain ⟨h₂_mem, h₂_ac, h₂_min⟩ := h₂
  have := h₁_mem.1
  have := h₂_mem.1
  have h_eq : InformationTheory.klDiv π₁ π_prior = InformationTheory.klDiv π₂ π_prior :=
    le_antisymm (h₁_min π₂ h₂_mem h₂_ac) (h₂_min π₁ h₁_mem h₁_ac)
  have h₂_fin : InformationTheory.klDiv π₂ π_prior ≠ ⊤ := h_eq ▸ h_fin
  by_contra h_ne
  have ha : (0 : ℝ≥0) < 2⁻¹ := by norm_num
  have hb : (0 : ℝ≥0) < 2⁻¹ := by norm_num
  have hab : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
  set π_mid : Measure X := (2⁻¹ : ℝ≥0) • π₁ + (2⁻¹ : ℝ≥0) • π₂
  have h_mid_mem : π_mid ∈ synthesisConstraintSet D π_star ε :=
    h_conv h₁_mem h₂_mem zero_le zero_le hab
  have h_mid_ac : π_mid ≪ π_prior :=
    (h₁_ac.smul_left _).add_left (h₂_ac.smul_left _)
  have h_le : InformationTheory.klDiv π₁ π_prior ≤ InformationTheory.klDiv π_mid π_prior :=
    h₁_min π_mid h_mid_mem h_mid_ac
  have h_lt : InformationTheory.klDiv π_mid π_prior <
      (2⁻¹ : ℝ≥0) * InformationTheory.klDiv π₁ π_prior +
        (2⁻¹ : ℝ≥0) * InformationTheory.klDiv π₂ π_prior :=
    TauCeti.klDiv_smul_add_smul_lt ha hb hab h_fin h₂_fin h_ne
  have h_rhs : (2⁻¹ : ℝ≥0) * InformationTheory.klDiv π₁ π_prior +
      (2⁻¹ : ℝ≥0) * InformationTheory.klDiv π₂ π_prior =
      InformationTheory.klDiv π₁ π_prior := by
    rw [← h_eq, ← add_mul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]
  exact lt_irrefl _ (h_le.trans_lt (h_lt.trans_eq h_rhs))

end MaxEntProblem

/-! ### 3. Bayesian likelihood recovery -/

section LikelihoodRecovery

variable {X : Type*} [MeasurableSpace X]

/-- The canonical likelihood function induced by a prior `π_prior` and posterior `π_opt`, given
by the real-valued Radon–Nikodym derivative `x ↦ (π_opt.rnDeriv π_prior x).toReal`. -/
def optimalLikelihood (π_prior π_opt : Measure X) : X → ℝ :=
  fun x ↦ (π_opt.rnDeriv π_prior x).toReal

/-- Definitional equation for `optimalLikelihood`. -/
theorem optimalLikelihood_def (π_prior π_opt : Measure X) :
    optimalLikelihood π_prior π_opt = fun x ↦ (π_opt.rnDeriv π_prior x).toReal :=
  rfl

/-- Pointwise evaluation of `optimalLikelihood`. -/
@[simp, grind =]
theorem optimalLikelihood_apply (π_prior π_opt : Measure X) (x : X) :
    optimalLikelihood π_prior π_opt x = (π_opt.rnDeriv π_prior x).toReal :=
  rfl

/-- `optimalLikelihood π_prior π_opt` is measurable. -/
@[fun_prop]
theorem measurable_optimalLikelihood (π_prior π_opt : Measure X) :
    Measurable (optimalLikelihood π_prior π_opt) :=
  (Measure.measurable_rnDeriv π_opt π_prior).ennreal_toReal

/-- `optimalLikelihood π_prior π_opt` is everywhere nonnegative. -/
theorem optimalLikelihood_nonneg (π_prior π_opt : Measure X) (x : X) :
    0 ≤ optimalLikelihood π_prior π_opt x :=
  ENNReal.toReal_nonneg

/-- `optimalLikelihood π_prior π_opt` is integrable with respect to `π_prior` whenever `π_opt` is
a finite measure. -/
theorem integrable_optimalLikelihood (π_prior π_opt : Measure X) [IsFiniteMeasure π_opt] :
    Integrable (optimalLikelihood π_prior π_opt) π_prior :=
  Measure.integrable_toReal_rnDeriv

/-- When `π_opt` is a probability measure absolutely continuous with respect to a `σ`-finite
prior `π_prior`, `optimalLikelihood π_prior π_opt` integrates to `1` under `π_prior`. -/
theorem integral_optimalLikelihood (π_prior π_opt : Measure X)
    [SigmaFinite π_prior] [IsProbabilityMeasure π_opt] (h_ac : π_opt ≪ π_prior) :
    ∫ x, optimalLikelihood π_prior π_opt x ∂π_prior = 1 := by
  simp only [optimalLikelihood_def]
  rw [Measure.integral_toReal_rnDeriv h_ac, probReal_univ]

/-- Applying `bayesUpdateMeasure` with `optimalLikelihood π_prior π_opt` recovers `π_opt`. -/
theorem bayesUpdateMeasure_optimalLikelihood (π_prior π_opt : Measure X)
    [SigmaFinite π_prior] [IsProbabilityMeasure π_opt] (h_ac : π_opt ≪ π_prior) :
    bayesUpdateMeasure π_prior (optimalLikelihood π_prior π_opt) = π_opt := by
  rw [bayesUpdateMeasure_def, integral_optimalLikelihood π_prior π_opt h_ac, inv_one]
  simp_rw [one_mul]
  have hae : (fun x ↦ ENNReal.ofReal (optimalLikelihood π_prior π_opt x)) =ᵐ[π_prior]
      π_opt.rnDeriv π_prior := by
    filter_upwards [Measure.rnDeriv_lt_top π_opt π_prior] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  rw [withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq π_opt π_prior h_ac]

/-- Applying `bayesUpdateMeasure` with any positive scalar multiple of
`optimalLikelihood π_prior π_opt` recovers `π_opt`. -/
theorem bayesUpdateMeasure_const_mul_optimalLikelihood (π_prior π_opt : Measure X)
    [SigmaFinite π_prior] [IsProbabilityMeasure π_opt] (h_ac : π_opt ≪ π_prior)
    {c : ℝ} (hc : 0 < c) :
    bayesUpdateMeasure π_prior (fun x ↦ c * optimalLikelihood π_prior π_opt x) = π_opt := by
  rw [bayesUpdateMeasure_const_mul π_prior _ hc,
    bayesUpdateMeasure_optimalLikelihood π_prior π_opt h_ac]

/-- **Characterization of likelihoods recovering a target posterior.** A nonnegative measurable
function `L` with positive `π_prior`-integral (which automatically ensures `π_prior`-integrability)
yields `bayesUpdateMeasure π_prior L = π_opt` if and only if `L` agrees `π_prior`-almost everywhere
with a positive scalar multiple of `optimalLikelihood π_prior π_opt`. -/
theorem bayesUpdateMeasure_eq_iff_ae_const_mul {π_prior π_opt : Measure X}
    [IsProbabilityMeasure π_prior] [IsProbabilityMeasure π_opt]
    (h_ac : π_opt ≪ π_prior) {L : X → ℝ} (hL_meas : Measurable L)
    (hL_nonneg : ∀ x, 0 ≤ L x) (hL_pos : 0 < ∫ ξ, L ξ ∂π_prior) :
    bayesUpdateMeasure π_prior L = π_opt ↔
      ∃ c > 0, ∀ᵐ x ∂π_prior, L x = c * optimalLikelihood π_prior π_opt x := by
  refine ⟨fun h_eq ↦ ?_, ?_⟩
  · refine ⟨∫ ξ, L ξ ∂π_prior, hL_pos, ?_⟩
    have hrn_eq : (bayesUpdateMeasure π_prior L).rnDeriv π_prior = π_opt.rnDeriv π_prior :=
      congr_arg (fun μ ↦ μ.rnDeriv π_prior) h_eq
    filter_upwards [rnDeriv_bayesUpdateMeasure π_prior hL_meas.aemeasurable,
      Measure.rnDeriv_lt_top π_opt π_prior] with x hx h_top
    rw [hrn_eq] at hx
    have h_toReal : ((∫ ξ, L ξ ∂π_prior)⁻¹ * L x) = (π_opt.rnDeriv π_prior x).toReal := by
      rw [← ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 hL_pos.le) (hL_nonneg x)), hx]
    rw [optimalLikelihood_apply, ← h_toReal, mul_inv_cancel_left₀ hL_pos.ne']
  · rintro ⟨c, hc, hae⟩
    rw [bayesUpdateMeasure_congr_ae π_prior hae,
      bayesUpdateMeasure_const_mul_optimalLikelihood π_prior π_opt h_ac hc]

/-- **Likelihood recovery from the optimal posterior.** If `π_opt` solves the maximum-entropy
likelihood synthesis problem for prior `π_prior`, then `optimalLikelihood π_prior π_opt`
recovers `π_opt` via `bayesUpdateMeasure` and is the unique (up to positive scaling
`π_prior`-almost everywhere) nonnegative measurable likelihood doing so. -/
theorem prop_likelihood_recovery {D : Measure X → Measure X → ℝ≥0∞}
    {π_prior π_star π_opt : Measure X} {ε : ℝ≥0∞}
    [IsProbabilityMeasure π_prior]
    (h_opt : IsMaxEntPosterior D π_prior π_star ε π_opt) :
    bayesUpdateMeasure π_prior (optimalLikelihood π_prior π_opt) = π_opt ∧
      ∀ L : X → ℝ, Measurable L → (∀ x, 0 ≤ L x) →
        (0 < ∫ ξ, L ξ ∂π_prior) →
        (bayesUpdateMeasure π_prior L = π_opt ↔
          ∃ c > 0, ∀ᵐ x ∂π_prior, L x = c * optimalLikelihood π_prior π_opt x) := by
  obtain ⟨h_mem, h_ac, _⟩ := h_opt
  have := h_mem.1
  exact ⟨bayesUpdateMeasure_optimalLikelihood π_prior π_opt h_ac,
    fun L hL_meas hL_nonneg hL_pos ↦
      bayesUpdateMeasure_eq_iff_ae_const_mul h_ac hL_meas hL_nonneg hL_pos⟩

end LikelihoodRecovery

/-! ### 4. Particle instantiation -/

section ParticleKL

/-- Discrete Kullback–Leibler divergence `∑ i, w i * Real.log (w i / w_prior i)` between weight
vectors on `Fin N`. -/
def particleKL {N : ℕ} (w w_prior : Fin N → ℝ) : ℝ :=
  ∑ i, w i * Real.log (w i / w_prior i)

/-- Definitional equation for `particleKL`. -/
theorem particleKL_def {N : ℕ} (w w_prior : Fin N → ℝ) :
    particleKL w w_prior = ∑ i, w i * Real.log (w i / w_prior i) :=
  rfl

private lemma mul_log_div_eq_mul_klFun {a b : ℝ} (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    a * Real.log (a / b) = b * InformationTheory.klFun (a / b) + a - b := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [hab rfl, InformationTheory.klFun_apply]
  · rw [InformationTheory.klFun_apply]
    have hmul : b * (a / b) = a := mul_div_cancel₀ a hb_pos.ne'
    calc
      a * Real.log (a / b)
          = (b * (a / b)) * Real.log (a / b) := by rw [hmul]
      _ = b * ((a / b) * Real.log (a / b) + 1 - a / b) + b * (a / b) - b := by ring
      _ = b * ((a / b) * Real.log (a / b) + 1 - a / b) + a - b := by rw [hmul]

/-- Expresses `particleKL w w_prior` in terms of `InformationTheory.klFun` when `w` is supported
inside the support of `w_prior` and both are normalized weight vectors. -/
theorem particleKL_eq_sum_klFun {N : ℕ} {w w_prior : Fin N → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hw_prior : MeasureTheory.IsWeightVec w_prior)
    (hac : ∀ i, w_prior i = 0 → w i = 0) :
    particleKL w w_prior =
      ∑ i, w_prior i * InformationTheory.klFun (w i / w_prior i) := by
  rw [particleKL_def]
  have hterm : ∀ i : Fin N,
      w i * Real.log (w i / w_prior i) =
        w_prior i * InformationTheory.klFun (w i / w_prior i) + w i - w_prior i :=
    fun i ↦ mul_log_div_eq_mul_klFun (hw_prior.nonneg i) (hac i)
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hw.sum_eq_one, hw_prior.sum_eq_one]
  ring

/-- Gibbs' inequality for discrete particle weights: `particleKL w w_prior ≥ 0` whenever `w` and
`w_prior` are weight vectors with `w i = 0` wherever `w_prior i = 0`. -/
theorem particleKL_nonneg {N : ℕ} {w w_prior : Fin N → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hw_prior : MeasureTheory.IsWeightVec w_prior)
    (hac : ∀ i, w_prior i = 0 → w i = 0) :
    0 ≤ particleKL w w_prior := by
  rw [particleKL_eq_sum_klFun hw hw_prior hac]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hw_prior.nonneg i)
      (InformationTheory.klFun_nonneg (div_nonneg (hw.nonneg i) (hw_prior.nonneg i)))

/-- Equality in Gibbs' inequality for discrete particle weights holds if and only if `w = w_prior`.
-/
theorem particleKL_eq_zero_iff {N : ℕ} {w w_prior : Fin N → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hw_prior : MeasureTheory.IsWeightVec w_prior)
    (hac : ∀ i, w_prior i = 0 → w i = 0) :
    particleKL w w_prior = 0 ↔ w = w_prior := by
  refine ⟨fun h0 ↦ ?_, fun h_eq ↦ ?_⟩
  · rw [particleKL_eq_sum_klFun hw hw_prior hac,
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hw_prior.nonneg i)
        (InformationTheory.klFun_nonneg (div_nonneg (hw.nonneg i) (hw_prior.nonneg i))))] at h0
    ext i
    rcases eq_or_lt_of_le (hw_prior.nonneg i) with hwi | hwi
    · rw [← hwi, hac i hwi.symm]
    · have hi := h0 i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi with h0' | hkl
      · exact absurd h0' hwi.ne'
      · have hdiv : w i / w_prior i = 1 :=
          (InformationTheory.klFun_eq_zero_iff (div_nonneg (hw.nonneg i) hwi.le)).mp hkl
        exact (div_eq_one_iff_eq hwi.ne').mp hdiv
  · subst h_eq
    rw [particleKL_eq_sum_klFun hw hw (fun _ h ↦ h)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hw.nonneg i) with hwi | hwi
    · simp [← hwi]
    · simp [div_self hwi.ne', InformationTheory.klFun_one]

/-- Convexity of the face `{w : Fin N → ℝ | IsWeightVec w ∧ ∀ i, w_prior i = 0 → w i = 0}` of the
probability simplex supported inside the support of `w_prior`. -/
theorem convex_setOf_isWeightVec_supported {N : ℕ} (w_prior : Fin N → ℝ) :
    Convex ℝ {w : Fin N → ℝ | MeasureTheory.IsWeightVec w ∧ ∀ i, w_prior i = 0 → w i = 0} := by
  rintro w₁ ⟨hw₁, hac₁⟩ w₂ ⟨hw₂, hac₂⟩ a b ha hb hab
  refine ⟨⟨fun i ↦ add_nonneg (mul_nonneg ha (hw₁.nonneg i)) (mul_nonneg hb (hw₂.nonneg i)), ?_⟩,
    fun i hi ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hw₁.sum_eq_one, hw₂.sum_eq_one, mul_one, hab]
  · simp [hac₁ i hi, hac₂ i hi]

/-- Strict convexity of `w ↦ particleKL w w_prior` on the prior-supported simplex face
`{w : Fin N → ℝ | IsWeightVec w ∧ ∀ i, w_prior i = 0 → w i = 0}`. -/
theorem strictConvexOn_particleKL {N : ℕ} {w_prior : Fin N → ℝ}
    (hw_prior : ∀ i, 0 ≤ w_prior i) :
    StrictConvexOn ℝ
      {w : Fin N → ℝ | MeasureTheory.IsWeightVec w ∧ ∀ i, w_prior i = 0 → w i = 0}
      (fun w ↦ particleKL w w_prior) := by
  let S : Set (Fin N → ℝ) :=
    {w : Fin N → ℝ | MeasureTheory.IsWeightVec w ∧ ∀ i, w_prior i = 0 → w i = 0}
  refine ⟨convex_setOf_isWeightVec_supported w_prior, ?_⟩
  rintro w₁ ⟨hw₁, hac₁⟩ w₂ ⟨hw₂, hac₂⟩ hne a b ha hb hab
  have h_sum_eq : ∀ w : Fin N → ℝ, MeasureTheory.IsWeightVec w →
      (∀ i, w_prior i = 0 → w i = 0) →
      particleKL w w_prior =
        (∑ i, w_prior i * InformationTheory.klFun (w i / w_prior i)) + 1 - ∑ i, w_prior i := by
    intro w hw hac
    rw [particleKL_def]
    have hterm : ∀ i : Fin N,
        w i * Real.log (w i / w_prior i) =
          w_prior i * InformationTheory.klFun (w i / w_prior i) + w i - w_prior i :=
      fun i ↦ mul_log_div_eq_mul_klFun (hw_prior i) (hac i)
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hw.sum_eq_one]
  obtain ⟨hw_mix, hac_mix⟩ :=
    convex_setOf_isWeightVec_supported w_prior ⟨hw₁, hac₁⟩ ⟨hw₂, hac₂⟩ ha.le hb.le hab
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, w₁ i₀ ≠ w₂ i₀ := Function.ne_iff.mp hne
  have h_pos_i₀ : 0 < w_prior i₀ := by
    rcases eq_or_lt_of_le (hw_prior i₀) with h0 | hpos
    · exact absurd ((hac₁ i₀ h0.symm).trans (hac₂ i₀ h0.symm).symm) hi₀
    · exact hpos
  let f : Fin N → (Fin N → ℝ) → ℝ :=
    fun i w ↦ w_prior i * InformationTheory.klFun (w i / w_prior i)
  have h_le : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      f i (a • w₁ + b • w₂) ≤ a * f i w₁ + b * f i w₂ := by
    intro i _
    rcases eq_or_lt_of_le (hw_prior i) with h0 | hpos
    · simp [f, ← h0]
    · have hdiv : (a • w₁ + b • w₂) i / w_prior i =
          a * (w₁ i / w_prior i) + b * (w₂ i / w_prior i) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hconv := InformationTheory.convexOn_klFun.2
        (div_nonneg (hw₁.nonneg i) hpos.le) (div_nonneg (hw₂.nonneg i) hpos.le)
        ha.le hb.le hab
      simp only [smul_eq_mul] at hconv
      calc
        f i (a • w₁ + b • w₂)
            = w_prior i * InformationTheory.klFun ((a • w₁ + b • w₂) i / w_prior i) := rfl
        _ ≤ w_prior i * (a * InformationTheory.klFun (w₁ i / w_prior i) +
              b * InformationTheory.klFun (w₂ i / w_prior i)) := by
            rw [hdiv]
            exact mul_le_mul_of_nonneg_left hconv hpos.le
        _ = a * f i w₁ + b * f i w₂ := by dsimp [f]; ring
  have h_lt_i₀ : f i₀ (a • w₁ + b • w₂) < a * f i₀ w₁ + b * f i₀ w₂ := by
    have hdiv : (a • w₁ + b • w₂) i₀ / w_prior i₀ =
        a * (w₁ i₀ / w_prior i₀) + b * (w₂ i₀ / w_prior i₀) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hdiv_ne : w₁ i₀ / w_prior i₀ ≠ w₂ i₀ / w_prior i₀ :=
      fun h ↦ hi₀ ((div_eq_div_iff h_pos_i₀.ne' h_pos_i₀.ne').mp h |> fun h' ↦
        mul_right_cancel₀ h_pos_i₀.ne' h')
    have hsc := InformationTheory.strictConvexOn_klFun.2
      (div_nonneg (hw₁.nonneg i₀) h_pos_i₀.le) (div_nonneg (hw₂.nonneg i₀) h_pos_i₀.le)
      hdiv_ne ha hb hab
    simp only [smul_eq_mul] at hsc
    calc
      f i₀ (a • w₁ + b • w₂)
          = w_prior i₀ * InformationTheory.klFun ((a • w₁ + b • w₂) i₀ / w_prior i₀) := rfl
      _ < w_prior i₀ * (a * InformationTheory.klFun (w₁ i₀ / w_prior i₀) +
            b * InformationTheory.klFun (w₂ i₀ / w_prior i₀)) := by
          rw [hdiv]
          exact mul_lt_mul_of_pos_left hsc h_pos_i₀
      _ = a * f i₀ w₁ + b * f i₀ w₂ := by dsimp [f]; ring
  have h_sum_lt :
      ∑ i, f i (a • w₁ + b • w₂) < a * (∑ i, f i w₁) + b * (∑ i, f i w₂) := by
    have hlt := Finset.sum_lt_sum h_le ⟨i₀, Finset.mem_univ i₀, h_lt_i₀⟩
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hlt
  dsimp only
  rw [h_sum_eq (a • w₁ + b • w₂) hw_mix hac_mix, h_sum_eq w₁ hw₁ hac₁, h_sum_eq w₂ hw₂ hac₂]
  simp only [smul_eq_mul]
  have hconst : (1 - ∑ i, w_prior i) = a * (1 - ∑ i, w_prior i) + b * (1 - ∑ i, w_prior i) := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- Continuity of `w ↦ particleKL w w_prior` on `Fin N → ℝ`. -/
theorem continuous_particleKL {N : ℕ} (w_prior : Fin N → ℝ) :
    Continuous (fun w : Fin N → ℝ ↦ particleKL w w_prior) := by
  simp only [particleKL_def]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  rcases eq_or_ne (w_prior i) 0 with h0 | hne
  · simp [h0, continuous_const]
  · have h_eq : (fun w : Fin N → ℝ ↦ w i * Real.log (w i / w_prior i)) =
        fun w : Fin N → ℝ ↦ w i * Real.log (w i) - w i * Real.log (w_prior i) := by
      ext w
      rcases eq_or_ne (w i) 0 with hwi | hwi
      · simp [hwi]
      · rw [Real.log_div hwi hne]
        ring
    rw [h_eq]
    exact (Real.continuous_mul_log.comp (continuous_apply i)).sub
      ((continuous_apply i).mul continuous_const)

/-- Continuity of `w ↦ particleKL w w_prior` on the prior-supported simplex face. -/
theorem continuousOn_particleKL {N : ℕ} (w_prior : Fin N → ℝ) :
    ContinuousOn (fun w : Fin N → ℝ ↦ particleKL w w_prior)
      {w : Fin N → ℝ | MeasureTheory.IsWeightVec w ∧ ∀ i, w_prior i = 0 → w i = 0} :=
  (continuous_particleKL w_prior).continuousOn

/-- Compactness of the probability simplex `{w : Fin N → ℝ | IsWeightVec w}`. -/
theorem isCompact_setOf_isWeightVec (N : ℕ) :
    IsCompact {w : Fin N → ℝ | MeasureTheory.IsWeightVec w} := by
  have hnonneg : IsClosed {w : Fin N → ℝ | ∀ i, 0 ≤ w i} := by
    rw [show {w : Fin N → ℝ | ∀ i, 0 ≤ w i} = ⋂ i, {w | 0 ≤ w i} by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have hsum : IsClosed {w : Fin N → ℝ | ∑ i, w i = 1} :=
    isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i) continuous_const
  have hclosed : IsClosed {w : Fin N → ℝ | MeasureTheory.IsWeightVec w} := by
    rw [show {w : Fin N → ℝ | MeasureTheory.IsWeightVec w} =
        {w | ∀ i, 0 ≤ w i} ∩ {w | ∑ i, w i = 1} by ext; simp]
    exact hnonneg.inter hsum
  have hbox : IsCompact (Set.univ.pi fun _ : Fin N ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hbox.of_isClosed_subset hclosed fun w hw i _ ↦ ⟨hw.nonneg i, hw.le_one i⟩

/-- Compactness of the prior-supported simplex face
`{w : Fin N → ℝ | IsWeightVec w ∧ ∀ i, w_prior i = 0 → w i = 0}`. -/
theorem isCompact_setOf_isWeightVec_supported {N : ℕ} (w_prior : Fin N → ℝ) :
    IsCompact {w : Fin N → ℝ | MeasureTheory.IsWeightVec w ∧ ∀ i, w_prior i = 0 → w i = 0} := by
  have hsupp : IsClosed {w : Fin N → ℝ | ∀ i, w_prior i = 0 → w i = 0} := by
    rw [show {w : Fin N → ℝ | ∀ i, w_prior i = 0 → w i = 0} =
        ⋂ i, {w | w_prior i = 0 → w i = 0} by ext; simp]
    refine isClosed_iInter fun i ↦ ?_
    by_cases hi : w_prior i = 0
    · have : {w : Fin N → ℝ | w_prior i = 0 → w i = 0} = {w : Fin N → ℝ | w i = 0} := by
        ext w; simp [hi]
      rw [this]
      exact isClosed_eq (continuous_apply i) continuous_const
    · have : {w : Fin N → ℝ | w_prior i = 0 → w i = 0} = Set.univ := by
        ext w; simp [hi]
      rw [this]
      exact isClosed_univ
  exact (isCompact_setOf_isWeightVec N).inter_right hsupp

end ParticleKL

section ParticleBridges

/-- Absolute continuity of `MeasureTheory.finiteProbMeasure` under support domination of weight
vectors. -/
theorem finiteProbMeasure_absolutelyContinuous {N : ℕ} {X : Type*} [MeasurableSpace X]
    (x : Fin N → X) {w w_prior : Fin N → ℝ}
    (hw_prior : ∀ i, 0 ≤ w_prior i) (hac : ∀ i, w_prior i = 0 → w i = 0) :
    MeasureTheory.finiteProbMeasure x w ≪ MeasureTheory.finiteProbMeasure x w_prior := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_
  rw [MeasureTheory.finiteProbMeasure_apply x w hs]
  rw [MeasureTheory.finiteProbMeasure_apply x w_prior hs] at hνs
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hxi : x i ∈ s
  · have hle : ENNReal.ofReal (w_prior i) ≤
        ∑ j, ENNReal.ofReal (w_prior j) * s.indicator 1 (x j) := by
      have hterm : ENNReal.ofReal (w_prior i) =
          ENNReal.ofReal (w_prior i) * s.indicator 1 (x i) := by
        simp [hxi]
      rw [hterm]
      exact Finset.single_le_sum
        (f := fun j ↦ ENNReal.ofReal (w_prior j) * s.indicator 1 (x j))
        (fun _ _ ↦ by positivity) (Finset.mem_univ i)
    rw [hνs, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    simp [hac i (le_antisymm hle (hw_prior i))]
  · simp [hxi]

/-- Exact equality between measure-level `InformationTheory.klDiv` of `finiteProbMeasure`s and
`ENNReal.ofReal (particleKL w w_prior)` when the particle locations `x : Fin N → X` are
injective. -/
theorem klDiv_finiteProbMeasure_eq_particleKL_of_injective {N : ℕ} {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (x : Fin N → X) (hinj : Function.Injective x) {w w_prior : Fin N → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hw_prior : MeasureTheory.IsWeightVec w_prior)
    (hac : ∀ i, w_prior i = 0 → w i = 0) :
    InformationTheory.klDiv (MeasureTheory.finiteProbMeasure x w)
      (MeasureTheory.finiteProbMeasure x w_prior) =
      ENNReal.ofReal (particleKL w w_prior) := by
  let μ := MeasureTheory.finiteProbMeasure x w
  let ν := MeasureTheory.finiteProbMeasure x w_prior
  have := MeasureTheory.isProbabilityMeasure_finiteProbMeasure x hw
  have := MeasureTheory.isProbabilityMeasure_finiteProbMeasure x hw_prior
  have hsing : ∀ (u : Fin N → ℝ) (i : Fin N),
      MeasureTheory.finiteProbMeasure x u {x i} = ENNReal.ofReal (u i) := by
    intro u i
    rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : x j ≠ x i := fun h ↦ hji (hinj h)
      simp [hne]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h_ac : μ ≪ ν := finiteProbMeasure_absolutelyContinuous x hw_prior.nonneg hac
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac h_ac,
    MeasureTheory.lintegral_finiteProbMeasure,
    particleKL_eq_sum_klFun hw hw_prior hac,
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (hw_prior.nonneg i)
      (InformationTheory.klFun_nonneg (div_nonneg (hw.nonneg i) (hw_prior.nonneg i))))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hw_prior.nonneg i) with hwi | hwi
  · simp [← hwi]
  · have hν_ne : ν {x i} ≠ 0 := by
      rw [hsing w_prior i]
      exact (ENNReal.ofReal_pos.2 hwi).ne'
    have hrn : (μ.rnDeriv ν (x i)).toReal = w i / w_prior i := by
      rw [Measure.rnDeriv_eq_measure_singleton_div hν_ne (measure_ne_top ν {x i}),
        hsing w i, hsing w_prior i, ENNReal.toReal_div,
        ENNReal.toReal_ofReal (hw.nonneg i), ENNReal.toReal_ofReal hwi.le]
    rw [hrn, ← ENNReal.ofReal_mul hwi.le]

/-- On `Fin N` itself, `InformationTheory.klDiv` of `finiteProbMeasure id` equals
`ENNReal.ofReal (particleKL w w_prior)`. -/
theorem klDiv_finiteProbMeasure_id {N : ℕ} {w w_prior : Fin N → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hw_prior : MeasureTheory.IsWeightVec w_prior)
    (hac : ∀ i, w_prior i = 0 → w i = 0) :
    InformationTheory.klDiv (MeasureTheory.finiteProbMeasure id w)
      (MeasureTheory.finiteProbMeasure id w_prior) =
      ENNReal.ofReal (particleKL w w_prior) :=
  klDiv_finiteProbMeasure_eq_particleKL_of_injective id Function.injective_id hw hw_prior hac

/-- Data-processing inequality bridge for arbitrary (possibly non-injective) particle clouds
`x : Fin N → X`: the measure-level KL divergence between `finiteProbMeasure x w` and
`finiteProbMeasure x w_prior` is at most `ENNReal.ofReal (particleKL w w_prior)`. -/
theorem klDiv_finiteProbMeasure_le_particleKL {N : ℕ} {X : Type*} [MeasurableSpace X]
    (x : Fin N → X) (hx : Measurable x) {w w_prior : Fin N → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hw_prior : MeasureTheory.IsWeightVec w_prior)
    (hac : ∀ i, w_prior i = 0 → w i = 0) :
    InformationTheory.klDiv (MeasureTheory.finiteProbMeasure x w)
      (MeasureTheory.finiteProbMeasure x w_prior) ≤
      ENNReal.ofReal (particleKL w w_prior) := by
  have := MeasureTheory.isProbabilityMeasure_finiteProbMeasure (id : Fin N → Fin N) hw
  have := MeasureTheory.isProbabilityMeasure_finiteProbMeasure (id : Fin N → Fin N) hw_prior
  have hmap_w : (MeasureTheory.finiteProbMeasure (id : Fin N → Fin N) w).map x =
      MeasureTheory.finiteProbMeasure x w := by
    rw [MeasureTheory.map_finiteProbMeasure id w hx]
    rfl
  have hmap_prior : (MeasureTheory.finiteProbMeasure (id : Fin N → Fin N) w_prior).map x =
      MeasureTheory.finiteProbMeasure x w_prior := by
    rw [MeasureTheory.map_finiteProbMeasure id w_prior hx]
    rfl
  rw [← hmap_w, ← hmap_prior, ← klDiv_finiteProbMeasure_id hw hw_prior hac]
  exact InformationTheory.klDiv_map_le _ _ hx

end ParticleBridges

section ParticleSynthesis

/-- `IsParticleMaxEntWeights D_N w_prior v ε w_opt` states that `w_opt` is a probability weight
vector supported inside the support of `w_prior` with `D_N w_opt v ≤ ε` that minimizes
`particleKL w w_prior` over all such weight vectors `w`. -/
def IsParticleMaxEntWeights {N M : ℕ} (D_N : (Fin N → ℝ) → (Fin M → ℝ) → ℝ)
    (w_prior : Fin N → ℝ) (v : Fin M → ℝ) (ε : ℝ) (w_opt : Fin N → ℝ) : Prop :=
  MeasureTheory.IsWeightVec w_opt ∧
    (∀ i, w_prior i = 0 → w_opt i = 0) ∧
    D_N w_opt v ≤ ε ∧
    ∀ w : Fin N → ℝ, MeasureTheory.IsWeightVec w →
      (∀ i, w_prior i = 0 → w i = 0) → D_N w v ≤ ε →
      particleKL w_opt w_prior ≤ particleKL w w_prior

/-- Definitional equation for `IsParticleMaxEntWeights`. -/
theorem isParticleMaxEntWeights_def {N M : ℕ} (D_N : (Fin N → ℝ) → (Fin M → ℝ) → ℝ)
    (w_prior : Fin N → ℝ) (v : Fin M → ℝ) (ε : ℝ) (w_opt : Fin N → ℝ) :
    IsParticleMaxEntWeights D_N w_prior v ε w_opt =
      (MeasureTheory.IsWeightVec w_opt ∧
        (∀ i, w_prior i = 0 → w_opt i = 0) ∧
        D_N w_opt v ≤ ε ∧
        ∀ w : Fin N → ℝ, MeasureTheory.IsWeightVec w →
          (∀ i, w_prior i = 0 → w i = 0) → D_N w v ≤ ε →
          particleKL w_opt w_prior ≤ particleKL w w_prior) :=
  rfl

/-- Characterization of `IsParticleMaxEntWeights`. -/
@[simp, grind =]
theorem isParticleMaxEntWeights_iff {N M : ℕ} (D_N : (Fin N → ℝ) → (Fin M → ℝ) → ℝ)
    (w_prior : Fin N → ℝ) (v : Fin M → ℝ) (ε : ℝ) (w_opt : Fin N → ℝ) :
    IsParticleMaxEntWeights D_N w_prior v ε w_opt ↔
      MeasureTheory.IsWeightVec w_opt ∧
        (∀ i, w_prior i = 0 → w_opt i = 0) ∧
        D_N w_opt v ≤ ε ∧
        ∀ w : Fin N → ℝ, MeasureTheory.IsWeightVec w →
          (∀ i, w_prior i = 0 → w i = 0) → D_N w v ≤ ε →
          particleKL w_opt w_prior ≤ particleKL w w_prior :=
  Iff.rfl

/-- Convexity of the discrete discrepancy sublevel `{w | D_N w v ≤ ε}` implies convexity of the
supported simplex feasible set. -/
theorem convex_particleFeasibleSet_of_convex_sublevel {N M : ℕ}
    {D_N : (Fin N → ℝ) → (Fin M → ℝ) → ℝ} {w_prior : Fin N → ℝ} {v : Fin M → ℝ} {ε : ℝ}
    (h_conv : Convex ℝ {w : Fin N → ℝ | D_N w v ≤ ε}) :
    Convex ℝ {w : Fin N → ℝ | MeasureTheory.IsWeightVec w ∧
      (∀ i, w_prior i = 0 → w i = 0) ∧ D_N w v ≤ ε} := by
  have heq : {w : Fin N → ℝ | MeasureTheory.IsWeightVec w ∧
      (∀ i, w_prior i = 0 → w i = 0) ∧ D_N w v ≤ ε} =
      {w : Fin N → ℝ | MeasureTheory.IsWeightVec w ∧ ∀ i, w_prior i = 0 → w i = 0} ∩
        {w : Fin N → ℝ | D_N w v ≤ ε} := by
    ext w; simp [and_assoc]
  rw [heq]
  exact (convex_setOf_isWeightVec_supported w_prior).inter h_conv

/-- Convexity of `w ↦ D_N w v` on the supported simplex face implies convexity of the supported
simplex feasible set. -/
theorem convex_particleFeasibleSet_of_convexOn {N M : ℕ}
    {D_N : (Fin N → ℝ) → (Fin M → ℝ) → ℝ} {w_prior : Fin N → ℝ} {v : Fin M → ℝ} {ε : ℝ}
    (h_conv : ConvexOn ℝ
      {w : Fin N → ℝ | MeasureTheory.IsWeightVec w ∧ ∀ i, w_prior i = 0 → w i = 0}
      (fun w ↦ D_N w v)) :
    Convex ℝ {w : Fin N → ℝ | MeasureTheory.IsWeightVec w ∧
      (∀ i, w_prior i = 0 → w i = 0) ∧ D_N w v ≤ ε} := by
  rintro w₁ ⟨hw₁, hac₁, hD₁⟩ w₂ ⟨hw₂, hac₂, hD₂⟩ a b ha hb hab
  obtain ⟨hw_mix, hac_mix⟩ :=
    convex_setOf_isWeightVec_supported w_prior ⟨hw₁, hac₁⟩ ⟨hw₂, hac₂⟩ ha hb hab
  refine ⟨hw_mix, hac_mix, ?_⟩
  calc
    D_N (a • w₁ + b • w₂) v ≤ a * D_N w₁ v + b * D_N w₂ v :=
      h_conv.2 ⟨hw₁, hac₁⟩ ⟨hw₂, hac₂⟩ ha hb hab
    _ ≤ a * ε + b * ε := add_le_add (mul_le_mul_of_nonneg_left hD₁ ha)
        (mul_le_mul_of_nonneg_left hD₂ hb)
    _ = (a + b) * ε := by ring
    _ = ε := by rw [hab, one_mul]

/-- **Existence and uniqueness of the discrete maximum-entropy weight vector.** When the
prior-supported simplex feasible set is nonempty and convex and `w ↦ D_N w v` is lower
semicontinuous on the prior-supported simplex face, there exists a unique weight vector solving
the discrete maximum-entropy synthesis problem. -/
theorem existsUnique_isParticleMaxEntWeights_of_convex_lsc {N M : ℕ}
    {D_N : (Fin N → ℝ) → (Fin M → ℝ) → ℝ}
    {w_prior : Fin N → ℝ} {v : Fin M → ℝ} {ε : ℝ}
    (hw_prior : ∀ i, 0 ≤ w_prior i)
    (h_feas : ∃ w₀ : Fin N → ℝ, MeasureTheory.IsWeightVec w₀ ∧
      (∀ i, w_prior i = 0 → w₀ i = 0) ∧ D_N w₀ v ≤ ε)
    (h_conv : Convex ℝ {w : Fin N → ℝ | MeasureTheory.IsWeightVec w ∧
      (∀ i, w_prior i = 0 → w i = 0) ∧ D_N w v ≤ ε})
    (h_lsc : LowerSemicontinuousOn (fun w ↦ D_N w v)
      {w : Fin N → ℝ | MeasureTheory.IsWeightVec w ∧ ∀ i, w_prior i = 0 → w i = 0}) :
    ∃! w_opt : Fin N → ℝ, IsParticleMaxEntWeights D_N w_prior v ε w_opt := by
  let S₀ : Set (Fin N → ℝ) :=
    {w : Fin N → ℝ | MeasureTheory.IsWeightVec w ∧ ∀ i, w_prior i = 0 → w i = 0}
  let S : Set (Fin N → ℝ) :=
    {w : Fin N → ℝ | MeasureTheory.IsWeightVec w ∧
      (∀ i, w_prior i = 0 → w i = 0) ∧ D_N w v ≤ ε}
  have hS_eq : S = S₀ ∩ (fun w ↦ D_N w v) ⁻¹' Set.Iic ε := by
    ext w; simp [S, S₀, and_assoc]
  have hS_compact : IsCompact S := by
    rw [hS_eq]
    exact h_lsc.isCompact_inter_preimage_Iic (isCompact_setOf_isWeightVec_supported w_prior) ε
  have hS_ne : S.Nonempty := h_feas
  obtain ⟨w_opt, hw_opt_mem, hw_opt_min⟩ :=
    hS_compact.exists_isMinOn hS_ne (continuous_particleKL w_prior).continuousOn
  have hw_opt_sol : IsParticleMaxEntWeights D_N w_prior v ε w_opt := by
    obtain ⟨hw_opt, hac_opt, hD_opt⟩ := hw_opt_mem
    refine ⟨hw_opt, hac_opt, hD_opt, fun w hw hac hD ↦ hw_opt_min ⟨hw, hac, hD⟩⟩
  have h_sc : StrictConvexOn ℝ S (fun w ↦ particleKL w w_prior) :=
    (strictConvexOn_particleKL hw_prior).subset (fun _ h ↦ ⟨h.1, h.2.1⟩) h_conv
  refine ⟨w_opt, hw_opt_sol, fun w' hw' ↦ ?_⟩
  obtain ⟨hw'_vec, hac', hD', hmin'⟩ := hw'
  have hw'_mem : w' ∈ S := ⟨hw'_vec, hac', hD'⟩
  have hmin'_S : IsMinOn (fun w ↦ particleKL w w_prior) S w' :=
    fun w hw ↦ hmin' w hw.1 hw.2.1 hw.2.2
  exact h_sc.eq_of_isMinOn hmin'_S hw_opt_min hw'_mem hw_opt_mem

/-- Discrete Bayesian weight update `w_i^+ = (w_prior i * L i) / ∑ j, w_prior j * L j`. -/
def particleBayesUpdate {N : ℕ} (w_prior L : Fin N → ℝ) (i : Fin N) : ℝ :=
  (w_prior i * L i) / ∑ j, w_prior j * L j

/-- Definitional equation for `particleBayesUpdate`. -/
theorem particleBayesUpdate_def {N : ℕ} (w_prior L : Fin N → ℝ) :
    particleBayesUpdate w_prior L =
      fun i ↦ (w_prior i * L i) / ∑ j, w_prior j * L j :=
  rfl

/-- Pointwise evaluation of `particleBayesUpdate`. -/
@[simp, grind =]
theorem particleBayesUpdate_apply {N : ℕ} (w_prior L : Fin N → ℝ) (i : Fin N) :
    particleBayesUpdate w_prior L i = (w_prior i * L i) / ∑ j, w_prior j * L j :=
  rfl

/-- Recovered particle likelihood `L_i^\star = w_opt i / w_prior i`. -/
def particleLikelihood {N : ℕ} (w_prior w_opt : Fin N → ℝ) (i : Fin N) : ℝ :=
  w_opt i / w_prior i

/-- Definitional equation for `particleLikelihood`. -/
theorem particleLikelihood_def {N : ℕ} (w_prior w_opt : Fin N → ℝ) :
    particleLikelihood w_prior w_opt = fun i ↦ w_opt i / w_prior i :=
  rfl

/-- Pointwise evaluation of `particleLikelihood`. -/
@[simp, grind =]
theorem particleLikelihood_apply {N : ℕ} (w_prior w_opt : Fin N → ℝ) (i : Fin N) :
    particleLikelihood w_prior w_opt i = w_opt i / w_prior i :=
  rfl

/-- When `w_prior` and `L` have nonnegative entries and `∑ j, w_prior j * L j > 0`,
`particleBayesUpdate w_prior L` is a probability weight vector. -/
theorem isWeightVec_particleBayesUpdate {N : ℕ} {w_prior L : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (hL_nonneg : ∀ i, 0 ≤ L i)
    (hL_pos : 0 < ∑ j, w_prior j * L j) :
    MeasureTheory.IsWeightVec (particleBayesUpdate w_prior L) := by
  refine ⟨fun i ↦ div_nonneg (mul_nonneg (hw_prior.nonneg i) (hL_nonneg i)) hL_pos.le, ?_⟩
  simp only [particleBayesUpdate_apply, ← Finset.sum_div]
  exact div_self hL_pos.ne'

/-- Multiplying the particle likelihood vector by any positive constant leaves
`particleBayesUpdate` unchanged. -/
theorem particleBayesUpdate_const_mul {N : ℕ} (w_prior L : Fin N → ℝ) {c : ℝ} (hc : 0 < c) :
    particleBayesUpdate w_prior (fun i ↦ c * L i) = particleBayesUpdate w_prior L := by
  ext i
  simp only [particleBayesUpdate_apply]
  have hsum : ∑ j, w_prior j * (c * L j) = c * ∑ j, w_prior j * L j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum, show w_prior i * (c * L i) = c * (w_prior i * L i) by ring,
    mul_div_mul_left _ _ hc.ne']

/-- Applying `particleBayesUpdate` with `particleLikelihood w_prior w_opt` recovers `w_opt`. -/
theorem particleBayesUpdate_particleLikelihood {N : ℕ} {w_prior w_opt : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (hw_opt : MeasureTheory.IsWeightVec w_opt)
    (hac : ∀ i, w_prior i = 0 → w_opt i = 0) :
    particleBayesUpdate w_prior (particleLikelihood w_prior w_opt) = w_opt := by
  have hmul : ∀ i : Fin N, w_prior i * particleLikelihood w_prior w_opt i = w_opt i := by
    intro i
    simp only [particleLikelihood_apply]
    rcases eq_or_lt_of_le (hw_prior.nonneg i) with hwi | hwi
    · rw [← hwi, zero_mul, hac i hwi.symm]
    · exact mul_div_cancel₀ _ hwi.ne'
  ext i
  simp only [particleBayesUpdate_apply, hmul, hw_opt.sum_eq_one, div_one]

/-- Compatibility of `bayesUpdateMeasure` and `particleBayesUpdate` on finite particle measures.
-/
theorem bayesUpdateMeasure_finiteProbMeasure {N : ℕ} {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (x : Fin N → X) {w_prior : Fin N → ℝ} (hw_prior : ∀ i, 0 ≤ w_prior i) (L : X → ℝ) :
    bayesUpdateMeasure (MeasureTheory.finiteProbMeasure x w_prior) L =
      MeasureTheory.finiteProbMeasure x (particleBayesUpdate w_prior (L ∘ x)) := by
  ext s hs
  rw [bayesUpdateMeasure_apply _ _ hs, MeasureTheory.finiteProbMeasure_apply _ _ hs,
    ← lintegral_indicator hs, MeasureTheory.lintegral_finiteProbMeasure,
    MeasureTheory.integral_finiteProbMeasure x hw_prior L]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxi : x i ∈ s
  · simp only [Set.indicator_of_mem hxi, Pi.one_apply, mul_one, particleBayesUpdate_apply,
      Function.comp_apply, div_eq_inv_mul, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (hw_prior i)]
    congr 1
    ring
  · simp [hxi]

/-- **Uniqueness of particle likelihood up to positive scaling on the prior support.** Given a
likelihood vector `L` with `0 < ∑ j, w_prior j * L j`, the discrete Bayesian update
`particleBayesUpdate w_prior L` equals `w_opt` if and only if `L` agrees with a positive scalar
multiple of `particleLikelihood w_prior w_opt` on `{i | 0 < w_prior i}`. -/
theorem particleBayesUpdate_eq_iff_const_mul {N : ℕ} {w_prior w_opt L : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (hw_opt : MeasureTheory.IsWeightVec w_opt)
    (hac : ∀ i, w_prior i = 0 → w_opt i = 0)
    (hL_pos : 0 < ∑ j, w_prior j * L j) :
    particleBayesUpdate w_prior L = w_opt ↔
      ∃ c > 0, ∀ i, 0 < w_prior i → L i = c * particleLikelihood w_prior w_opt i := by
  refine ⟨fun h_eq ↦ ?_, ?_⟩
  · refine ⟨∑ j, w_prior j * L j, hL_pos, fun i hwi ↦ ?_⟩
    have hi : (w_prior i * L i) / ∑ j, w_prior j * L j = w_opt i := congr_fun h_eq i
    have hmul : w_prior i * L i = (∑ j, w_prior j * L j) * w_opt i := by
      have := (div_eq_iff hL_pos.ne').mp hi
      linarith
    simp only [particleLikelihood_apply]
    rw [← mul_div_assoc, eq_div_iff hwi.ne', mul_comm (L i)]
    exact hmul
  · rintro ⟨c, hc, hscale⟩
    have hmul : ∀ i : Fin N, w_prior i * L i = c * w_opt i := by
      intro i
      rcases eq_or_lt_of_le (hw_prior.nonneg i) with hwi | hwi
      · rw [← hwi, zero_mul, hac i hwi.symm, mul_zero]
      · rw [hscale i hwi, particleLikelihood_apply]
        have : w_prior i * (c * (w_opt i / w_prior i)) = c * (w_prior i * (w_opt i / w_prior i)) :=
          by ring
        rw [this, mul_div_cancel₀ _ hwi.ne']
    ext i
    simp only [particleBayesUpdate_apply, hmul, ← Finset.mul_sum, hw_opt.sum_eq_one, mul_one,
      mul_div_cancel_left₀ _ hc.ne']

/-- When all prior particle weights are strictly positive, `particleBayesUpdate w_prior L = w_opt`
if and only if `L` is a global positive scalar multiple of `particleLikelihood w_prior w_opt`. -/
theorem particleBayesUpdate_eq_iff_const_mul_of_pos {N : ℕ} {w_prior w_opt L : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (hw_opt : MeasureTheory.IsWeightVec w_opt)
    (hw_pos : ∀ i, 0 < w_prior i) (hL_pos : 0 < ∑ j, w_prior j * L j) :
    particleBayesUpdate w_prior L = w_opt ↔
      ∃ c > 0, L = fun i ↦ c * particleLikelihood w_prior w_opt i := by
  have hac : ∀ i, w_prior i = 0 → w_opt i = 0 := fun i hi ↦ absurd hi (hw_pos i).ne'
  rw [particleBayesUpdate_eq_iff_const_mul hw_prior hw_opt hac hL_pos]
  refine ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc, funext fun i ↦ h i (hw_pos i)⟩,
    fun ⟨c, hc, h⟩ ↦ ⟨c, hc, fun i _ ↦ congr_fun h i⟩⟩

/-- **Particle likelihood recovery from optimal particle weights.** If `w_opt` solves the
discrete maximum-entropy problem for prior weights `w_prior`, then
`particleLikelihood w_prior w_opt` recovers `w_opt` via `particleBayesUpdate` and is unique up to
positive scaling on `{i | 0 < w_prior i}`. -/
theorem prop_particle_likelihood_recovery {N M : ℕ}
    {D_N : (Fin N → ℝ) → (Fin M → ℝ) → ℝ}
    {w_prior : Fin N → ℝ} {v : Fin M → ℝ} {ε : ℝ} {w_opt : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior)
    (h_opt : IsParticleMaxEntWeights D_N w_prior v ε w_opt) :
    particleBayesUpdate w_prior (particleLikelihood w_prior w_opt) = w_opt ∧
      ∀ L : Fin N → ℝ, (0 < ∑ j, w_prior j * L j) →
        (particleBayesUpdate w_prior L = w_opt ↔
          ∃ c > 0, ∀ i, 0 < w_prior i → L i = c * particleLikelihood w_prior w_opt i) := by
  obtain ⟨hw_opt, hac, _, _⟩ := h_opt
  exact ⟨particleBayesUpdate_particleLikelihood hw_prior hw_opt hac,
    fun L hL_pos ↦
      particleBayesUpdate_eq_iff_const_mul hw_prior hw_opt hac hL_pos⟩

end ParticleSynthesis

end Papers.arxiv_2605_11120
