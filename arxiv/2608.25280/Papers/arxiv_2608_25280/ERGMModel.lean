module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Han, Vicki Modisette, Ting Li, Akidul
   Haque, "Empirical-Bayes Elastic-Net Computation for Exponential Random Graph Models",
   arXiv:2608.25280 (v1), https://arxiv.org/abs/2608.25280. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Analysis.Convex.Coercivity

/-!
# Exponential Random Graph Models and Elastic-Net Bayesian Formulation

Formalization of the exponential random graph model (ERGM) likelihood, pseudolikelihood,
exchange-algorithm acceptance ratios, elastic-net prior normalizing constant, posterior propriety,
and maximum a posteriori (MAP) equivalence from
*Empirical-Bayes Elastic-Net Computation for Exponential Random Graph Models*
(`arXiv:2608.25280v1`).

## Main declarations

* `ergmPartition`, `ergmProb`, `ergmPMF`, `ergmMeasure`, `ergmLogLik`,
  `convexOn_log_ergmPartition`, `concaveOn_ergmLogLik` (exponential-family ERGM likelihood).
* `undirectedDyads`, `toggleOnSimpleGraph`, `toggleOffSimpleGraph`, `simpleGraphChangeStat`,
  `condDyadProbSimpleGraph`, `condDyadProbSimpleGraph_eq_logistic`,
  `log_condDyadProbSimpleGraph_odds`, `directedDyads`, `toggleOnDigraph`, `toggleOffDigraph`,
  `digraphChangeStat`, `condDyadProbDigraph`, `ergmPseudoLik`, `ergmLogPseudoLik`,
  `ergmLogPseudoLikDigraph`, `edgeCountSimpleGraph`, `nodematchSimpleGraph`
  (undirected/directed networks, change statistics, and pseudolikelihood).
* `ordinaryMHRatio`, `exchangeRatio`, `exchangeAcceptProb`, `ordinaryMHRatio_mul_aux_likelihood`,
  `log_exchangeAcceptProb_of_symm` (Metropolis–Hastings and exchange acceptance ratios).
* `elasticNetPenalty`, `elasticNetNormConst`, `elasticNetPrior1D`, `elasticNetPrior`,
  `integral_exp_neg_elasticNet1D`, `integral_elasticNetPrior1D_eq_one`,
  `integral_elasticNetPrior_eq_one`, `ergmUnnormPosterior`, `ergmMarginalLik`,
  `ergmPosteriorDensity`, `ergmPosteriorMeasure`, `isProbabilityMeasure_ergmPosteriorMeasure`,
  `isMaxOn_ergmPosteriorDensity_iff`, `ergmNegLogPost_midpoint_le`, `existsUnique_ergmMAP`
  (elastic-net prior, Lemma 1, Theorem 5, and Theorem 1).

## Source correspondence

Anchored to `main.tex` (`arXiv:2608.25280v1`):
* Sec. 2.1 (`sec:model`, `prior`, `likelihood`): `ergmPartition`, `ergmProb`, `ergmPMF`,
  `ergmMeasure`, `ergmLogLik`, `elasticNetPenalty`.
* Sec. 2.2 (`conditional log-odds`, `logit`, `likelihood of pseudolikelihood`):
  `undirectedDyads`, `toggleOnSimpleGraph`, `toggleOffSimpleGraph`, `simpleGraphChangeStat`,
  `condDyadProbSimpleGraph`, `log_condDyadProbSimpleGraph_odds`,
  `condDyadProbSimpleGraph_eq_logistic`, `directedDyads`, `toggleOnDigraph`, `toggleOffDigraph`,
  `digraphChangeStat`, `condDyadProbDigraph`, `ergmPseudoLik`, `ergmLogPseudoLik`,
  `ergmLogPseudoLikDigraph`.
* Sec. 2.3 (`posterior`, `eq:ordinary_MH_ratio`, `eq:ordinary_MH_ratio_simplified`,
  `eq:exchange_ratio`): `ordinaryMHRatio`, `exchangeRatio`, `exchangeAcceptProb`,
  `ordinaryMHRatio_mul_aux_likelihood`, `log_exchangeAcceptProb_of_symm`.
* Sec. 2.4 & App. Sec. 7.1 (`penalty`, `MAP`, `thm:map-equivalence`,
  `lemma:normalizing_constant`):
  `elasticNetNormConst`, `elasticNetPrior1D`, `elasticNetPrior`, `integral_exp_neg_elasticNet1D`,
  `integral_elasticNetPrior1D_eq_one`, `integral_elasticNetPrior_eq_one`,
  `isMaxOn_ergmPosteriorDensity_iff`, `ergmNegLogPost_midpoint_le`, `existsUnique_ergmMAP`.
* App. Sec. 7.3 (`thm:posterior-propriety`): `ergmUnnormPosterior`, `ergmMarginalLik`,
  `ergmPosteriorDensity`, `ergmPosteriorMeasure`, `integrable_ergmUnnormPosterior`,
  `ergmMarginalLik_pos`, `ergmMarginalLik_le_one`, `integral_ergmPosteriorDensity_eq_one`,
  `isProbabilityMeasure_ergmPosteriorMeasure`.
* Sec. 5.1: `edgeCountSimpleGraph`, `nodematchSimpleGraph`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_25280

private lemma continuous_sum {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {ι : Type*} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have h1 : Continuous (f i) := hf i (Finset.mem_insert_self i s)
    have h2 : Continuous (fun a ↦ ∑ j ∈ s, f j a) :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    exact h1.add h2

private lemma continuous_dotProduct_right {p : ℕ} (v : Fin p → ℝ) :
    Continuous (fun θ : Fin p → ℝ ↦ dotProduct θ v) := by
  unfold dotProduct
  exact continuous_sum Finset.univ fun i _ ↦ (continuous_apply i).mul continuous_const

private lemma dotProduct_linear_comb {p : ℕ} (a b : ℝ) (θ₁ θ₂ v : Fin p → ℝ) :
    dotProduct (a • θ₁ + b • θ₂) v = a * dotProduct θ₁ v + b * dotProduct θ₂ v := by
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]

/-! ### 1. General ERGM Exponential-Family Likelihood -/

section GeneralERGM

variable {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}

/-- The exponential-family partition function
$z(\theta) = \sum_{y' \in \mathcal{Y}} \exp\{\theta^\top s(y')\}$. -/
def ergmPartition (s : 𝒴 → Fin p → ℝ) (θ : Fin p → ℝ) : ℝ :=
  ∑ y' : 𝒴, Real.exp (dotProduct θ (s y'))
theorem ergmPartition_def (s : 𝒴 → Fin p → ℝ) (θ : Fin p → ℝ) :
    ergmPartition s θ = ∑ y' : 𝒴, Real.exp (dotProduct θ (s y')) := rfl

/-- Strict positivity of `ergmPartition` on a nonempty sample space. -/
theorem ergmPartition_pos [Nonempty 𝒴] (s : 𝒴 → Fin p → ℝ) (θ : Fin p → ℝ) :
    0 < ergmPartition s θ :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Non-vanishing of `ergmPartition` on a nonempty sample space. -/
theorem ergmPartition_ne_zero [Nonempty 𝒴] (s : 𝒴 → Fin p → ℝ) (θ : Fin p → ℝ) :
    ergmPartition s θ ≠ 0 := (ergmPartition_pos s θ).ne'

/-- Each exponential weight $\exp\{\theta^\top s(y)\}$ is at most `ergmPartition s θ`. -/
theorem exp_dotProduct_le_ergmPartition (s : 𝒴 → Fin p → ℝ) (θ : Fin p → ℝ) (y : 𝒴) :
    Real.exp (dotProduct θ (s y)) ≤ ergmPartition s θ :=
  Finset.single_le_sum (f := fun y' ↦ Real.exp (dotProduct θ (s y')))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ y)

/-- Continuity of `ergmPartition s` on $\mathbb{R}^p$. -/
@[fun_prop]
theorem continuous_ergmPartition (s : 𝒴 → Fin p → ℝ) : Continuous (ergmPartition s) :=
  continuous_sum Finset.univ fun y' _ ↦
    Real.continuous_exp.comp (continuous_dotProduct_right (s y'))

/-- Continuity of `fun θ ↦ Real.log (ergmPartition s θ)` on $\mathbb{R}^p$. -/
@[fun_prop]
theorem continuous_log_ergmPartition [Nonempty 𝒴] (s : 𝒴 → Fin p → ℝ) :
    Continuous (fun θ ↦ Real.log (ergmPartition s θ)) :=
  (continuous_ergmPartition s).log fun θ ↦ ergmPartition_ne_zero s θ

/-- Convexity of the log-partition function $\theta \mapsto \log z(\theta)$ on $\mathbb{R}^p$. -/
theorem convexOn_log_ergmPartition [Nonempty 𝒴] (s : 𝒴 → Fin p → ℝ) :
    ConvexOn ℝ Set.univ (fun θ ↦ Real.log (ergmPartition s θ)) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [add_zero] at hab; subst hab; simp
  have hZ₁ := ergmPartition_pos s θ₁; have hZ₂ := ergmPartition_pos s θ₂
  have hZ := ergmPartition_pos s (a • θ₁ + b • θ₂)
  have hterm : ∀ y : 𝒴,
      Real.exp (dotProduct (a • θ₁ + b • θ₂) (s y)) /
          (ergmPartition s θ₁ ^ a * ergmPartition s θ₂ ^ b) ≤
        a * (Real.exp (dotProduct θ₁ (s y)) / ergmPartition s θ₁) +
          b * (Real.exp (dotProduct θ₂ (s y)) / ergmPartition s θ₂) := fun y ↦ by
    have hexp : Real.exp (dotProduct (a • θ₁ + b • θ₂) (s y)) =
        Real.exp (dotProduct θ₁ (s y)) ^ a * Real.exp (dotProduct θ₂ (s y)) ^ b := by
      rw [dotProduct_linear_comb, Real.exp_add, mul_comm a, mul_comm b, Real.exp_mul, Real.exp_mul]
    rw [hexp, ← div_mul_div_comm, ← Real.div_rpow (Real.exp_pos _).le hZ₁.le,
      ← Real.div_rpow (Real.exp_pos _).le hZ₂.le]
    exact Real.geom_mean_le_arith_mean2_weighted ha hb (by positivity) (by positivity) hab
  have hsum : ergmPartition s (a • θ₁ + b • θ₂) /
      (ergmPartition s θ₁ ^ a * ergmPartition s θ₂ ^ b) ≤ 1 := by
    rw [ergmPartition_def, Finset.sum_div]
    refine (Finset.sum_le_sum fun y _ ↦ hterm y).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div,
      ← Finset.sum_div, ← ergmPartition_def, ← ergmPartition_def,
      div_self hZ₁.ne', div_self hZ₂.ne']
    linarith
  calc
    Real.log (ergmPartition s (a • θ₁ + b • θ₂))
      ≤ Real.log (ergmPartition s θ₁ ^ a * ergmPartition s θ₂ ^ b) :=
        Real.log_le_log hZ ((div_le_one (by positivity)).mp hsum)
    _ = a * Real.log (ergmPartition s θ₁) + b * Real.log (ergmPartition s θ₂) := by
        rw [Real.log_mul (Real.rpow_pos_of_pos hZ₁ a).ne' (Real.rpow_pos_of_pos hZ₂ b).ne',
          Real.log_rpow hZ₁, Real.log_rpow hZ₂]

/-- The ERGM probability mass $\pi(y \mid \theta) = \exp\{\theta^\top s(y)\} / z(\theta)$. -/
def ergmProb (s : 𝒴 → Fin p → ℝ) (θ : Fin p → ℝ) (y : 𝒴) : ℝ :=
  Real.exp (dotProduct θ (s y)) / ergmPartition s θ
theorem ergmProb_def (s : 𝒴 → Fin p → ℝ) (θ : Fin p → ℝ) (y : 𝒴) :
    ergmProb s θ y = Real.exp (dotProduct θ (s y)) / ergmPartition s θ := rfl

/-- Strict positivity of `ergmProb` on a nonempty sample space. -/
theorem ergmProb_pos [Nonempty 𝒴] (s : 𝒴 → Fin p → ℝ) (θ : Fin p → ℝ) (y : 𝒴) :
    0 < ergmProb s θ y := div_pos (Real.exp_pos _) (ergmPartition_pos s θ)

/-- Upper bound `ergmProb s θ y ≤ 1` on a nonempty sample space. -/
theorem ergmProb_le_one [Nonempty 𝒴] (s : 𝒴 → Fin p → ℝ) (θ : Fin p → ℝ) (y : 𝒴) :
    ergmProb s θ y ≤ 1 :=
  (div_le_one (ergmPartition_pos s θ)).mpr (exp_dotProduct_le_ergmPartition s θ y)

/-- Unit total probability `∑ y, ergmProb s θ y = 1`. -/
theorem sum_ergmProb [Nonempty 𝒴] (s : 𝒴 → Fin p → ℝ) (θ : Fin p → ℝ) :
    ∑ y : 𝒴, ergmProb s θ y = 1 := by
  simp_rw [ergmProb_def]
  rw [← Finset.sum_div, ← ergmPartition_def, div_self (ergmPartition_ne_zero s θ)]

/-- Continuity of `fun θ ↦ ergmProb s θ y`. -/
@[fun_prop]
theorem continuous_ergmProb [Nonempty 𝒴] (s : 𝒴 → Fin p → ℝ) (y : 𝒴) :
    Continuous (fun θ ↦ ergmProb s θ y) :=
  (Real.continuous_exp.comp (continuous_dotProduct_right (s y))).div
    (continuous_ergmPartition s) (ergmPartition_ne_zero s)

/-- The ERGM probability mass function `PMF 𝒴` at parameter `θ`. -/
def ergmPMF [Nonempty 𝒴] (s : 𝒴 → Fin p → ℝ) (θ : Fin p → ℝ) : PMF 𝒴 :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (ergmProb s θ y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ (ergmProb_pos s θ y).le), sum_ergmProb,
      ENNReal.ofReal_one])

@[simp, grind =]
theorem ergmPMF_apply [Nonempty 𝒴] (s : 𝒴 → Fin p → ℝ) (θ : Fin p → ℝ) (y : 𝒴) :
    ergmPMF s θ y = ENNReal.ofReal (ergmProb s θ y) := rfl

/-- The ERGM probability measure on a measurable finite network sample space `𝒴`. -/
def ergmMeasure [Nonempty 𝒴] [MeasurableSpace 𝒴] (s : 𝒴 → Fin p → ℝ) (θ : Fin p → ℝ) : Measure 𝒴 :=
  (ergmPMF s θ).toMeasure
theorem ergmMeasure_def [Nonempty 𝒴] [MeasurableSpace 𝒴] (s : 𝒴 → Fin p → ℝ) (θ : Fin p → ℝ) :
    ergmMeasure s θ = (ergmPMF s θ).toMeasure := rfl

/-- `ergmMeasure s θ` is a probability measure on `𝒴`. -/
instance isProbabilityMeasure_ergmMeasure [Nonempty 𝒴] [MeasurableSpace 𝒴]
    (s : 𝒴 → Fin p → ℝ) (θ : Fin p → ℝ) : IsProbabilityMeasure (ergmMeasure s θ) :=
  PMF.toMeasure.isProbabilityMeasure (ergmPMF s θ)

/-- The ERGM log-likelihood $l(\theta \mid y) = \theta^\top s(y) - \log z(\theta)$. -/
def ergmLogLik (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (θ : Fin p → ℝ) : ℝ :=
  dotProduct θ (s y) - Real.log (ergmPartition s θ)
theorem ergmLogLik_def (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (θ : Fin p → ℝ) :
    ergmLogLik s y θ = dotProduct θ (s y) - Real.log (ergmPartition s θ) := rfl

/-- Identification `ergmLogLik s y θ = Real.log (ergmProb s θ y)`. -/
theorem ergmLogLik_eq_log_ergmProb [Nonempty 𝒴] (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (θ : Fin p → ℝ) :
    ergmLogLik s y θ = Real.log (ergmProb s θ y) := by
  rw [ergmLogLik_def, ergmProb_def,
    Real.log_div (Real.exp_pos _).ne' (ergmPartition_ne_zero s θ), Real.log_exp]

/-- Continuity of `ergmLogLik s y` on $\mathbb{R}^p$. -/
@[fun_prop]
theorem continuous_ergmLogLik [Nonempty 𝒴] (s : 𝒴 → Fin p → ℝ) (y : 𝒴) :
    Continuous (ergmLogLik s y) :=
  (continuous_dotProduct_right (s y)).sub (continuous_log_ergmPartition s)

/-- Concavity of the ERGM log-likelihood $\theta \mapsto l(\theta \mid y)$ on $\mathbb{R}^p$. -/
theorem concaveOn_ergmLogLik [Nonempty 𝒴] (s : 𝒴 → Fin p → ℝ) (y : 𝒴) :
    ConcaveOn ℝ Set.univ (ergmLogLik s y) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  have hconv := (convexOn_log_ergmPartition s).2 (Set.mem_univ θ₁) (Set.mem_univ θ₂) ha hb hab
  have hlin := dotProduct_linear_comb a b θ₁ θ₂ (s y)
  simp only [ergmLogLik_def, smul_eq_mul] at hconv ⊢; linarith

end GeneralERGM

/-! ### 2. Undirected & Directed Loopless Networks, Change Statistics, and Pseudolikelihood -/

private lemma logistic_ratio_algebra {eOn eOff Z : ℝ} (hZ : 0 < Z) (heOn : 0 < eOn)
    (heOff : 0 < eOff) : (eOn / Z) / (eOn / Z + eOff / Z) = (eOn / eOff) / (1 + eOn / eOff) := by
  have h1 : 0 < 1 + eOn / eOff := by positivity
  have h2 : 0 < eOn + eOff := add_pos heOn heOff
  rw [← add_div, div_div_div_cancel_right₀ hZ.ne']
  field_simp [heOff.ne', h1.ne', h2.ne']; ring

private lemma log_odds_of_logistic {p η : ℝ} (hp : p = Real.exp η / (1 + Real.exp η)) :
    Real.log (p / (1 - p)) = η := by
  have h1E : 0 < 1 + Real.exp η := by positivity
  have hsub : 1 - Real.exp η / (1 + Real.exp η) = 1 / (1 + Real.exp η) := by
    field_simp [h1E.ne']; ring
  rw [hp, hsub, div_div_div_cancel_right₀ h1E.ne', div_one, Real.log_exp]

private lemma ite_one_zero_congr {p q : Prop} (dp : Decidable p) (dq : Decidable q) (h : p ↔ q) :
    @ite ℝ p dp 1 0 = @ite ℝ q dq 1 0 := by
  by_cases hp : p
  · rw [ite_eq_left_of_eq_true 1 0 (eq_true hp), ite_eq_left_of_eq_true 1 0 (eq_true (h.mp hp))]
  · rw [ite_eq_right_of_eq_false 1 0 (eq_false hp),
      ite_eq_right_of_eq_false 1 0 (eq_false fun hq ↦ hp (h.mpr hq))]

private lemma fiber_toggle_ratio {α : Type*} [Fintype α]
    (P Q : α → Prop) (xOn xOff : α) (hne : xOn ≠ xOff)
    (hP : ∀ x, P x ↔ x = xOn ∨ x = xOff) (hQOn : Q xOn) (hQOff : ¬ Q xOff) (w : α → ℝ) :
    (∑ x ∈ @Finset.filter α (fun x ↦ P x ∧ Q x) (Classical.decPred _) Finset.univ, w x) /
      (∑ x ∈ @Finset.filter α P (Classical.decPred _) Finset.univ, w x) =
      w xOn / (w xOn + w xOff) := by
  classical
  have hfiber : @Finset.filter α P (Classical.decPred _) Finset.univ = {xOn, xOff} := by
    ext x; simp [hP x]
  have hsub : @Finset.filter α (fun x ↦ P x ∧ Q x) (Classical.decPred _) Finset.univ = {xOn} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP x, Finset.mem_singleton]
    exact ⟨fun ⟨h, hq⟩ ↦ h.elim id (fun h' ↦ False.elim (hQOff (h' ▸ hq))),
      fun h ↦ ⟨Or.inl h, h ▸ hQOn⟩⟩
  rw [hsub, hfiber, Finset.sum_singleton, Finset.sum_pair hne]

section UndirectedNetworks

/-- The unordered dyad set $\mathcal{D} = \{(i, j) : i < j\}$ on a linearly ordered vertex set. -/
def undirectedDyads (V : Type*) [Fintype V] [LinearOrder V] : Finset (V × V) :=
  Finset.univ.filter fun e : V × V ↦ e.1 < e.2

theorem undirectedDyads_def (V : Type*) [Fintype V] [LinearOrder V] :
    undirectedDyads V = Finset.univ.filter fun e : V × V ↦ e.1 < e.2 := rfl

@[simp, grind =]
theorem mem_undirectedDyads {V : Type*} [Fintype V] [LinearOrder V] {e : V × V} :
    e ∈ undirectedDyads V ↔ e.1 < e.2 := by simp [undirectedDyads_def]

/-- The edge-present toggle $G_{ij}^{+}$ setting dyad $\{i, j\}$ ($i \neq j$) to adjacent. -/
def toggleOnSimpleGraph {V : Type*} (G : SimpleGraph V) (i j : V) (hij : i ≠ j) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∨ s(u, v) = s(i, j)
  symm := ⟨fun _ _ h ↦ h.elim (fun huv ↦ Or.inl huv.symm)
    (fun heq ↦ Or.inr (Sym2.eq_swap.trans heq))⟩
  loopless := ⟨fun u h ↦ h.elim (G.loopless.irrefl u) fun heq ↦ by
    rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hij rfl⟩

@[simp, grind =]
theorem toggleOnSimpleGraph_adj {V : Type*} (G : SimpleGraph V) (i j : V) (hij : i ≠ j) (u v : V) :
    (toggleOnSimpleGraph G i j hij).Adj u v ↔ G.Adj u v ∨ s(u, v) = s(i, j) := Iff.rfl

theorem toggleOnSimpleGraph_adj_self {V : Type*} (G : SimpleGraph V) (i j : V) (hij : i ≠ j) :
    (toggleOnSimpleGraph G i j hij).Adj i j := Or.inr rfl

/-- The edge-absent toggle $G_{ij}^{-}$ deleting dyad $\{i, j\}$ from `G`. -/
def toggleOffSimpleGraph {V : Type*} (G : SimpleGraph V) (i j : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ≠ s(i, j)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun heq ↦ h.2 (Sym2.eq_swap.trans heq)⟩⟩
  loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩

@[simp, grind =]
theorem toggleOffSimpleGraph_adj {V : Type*} (G : SimpleGraph V) (i j u v : V) :
    (toggleOffSimpleGraph G i j).Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(i, j) := Iff.rfl

theorem not_toggleOffSimpleGraph_adj_self {V : Type*} (G : SimpleGraph V) (i j : V) :
    ¬ (toggleOffSimpleGraph G i j).Adj i j := fun h ↦ h.2 rfl

/-- For `i ≠ j`, the edge-present and edge-absent toggles are distinct simple graphs. -/
theorem toggleOnSimpleGraph_ne_toggleOffSimpleGraph {V : Type*} (G : SimpleGraph V)
    (i j : V) (hij : i ≠ j) : toggleOnSimpleGraph G i j hij ≠ toggleOffSimpleGraph G i j :=
  fun h ↦ not_toggleOffSimpleGraph_adj_self G i j (h ▸ toggleOnSimpleGraph_adj_self G i j hij)

/-- The undirected ERGM change statistic
$\Delta s_{ij}(G) = s(G_{ij}^{+}) - s(G_{ij}^{-})$. -/
def simpleGraphChangeStat {V : Type*} {p : ℕ} (s : SimpleGraph V → Fin p → ℝ)
    (G : SimpleGraph V) (i j : V) (hij : i ≠ j) : Fin p → ℝ :=
  s (toggleOnSimpleGraph G i j hij) - s (toggleOffSimpleGraph G i j)
theorem simpleGraphChangeStat_def {V : Type*} {p : ℕ} (s : SimpleGraph V → Fin p → ℝ)
    (G : SimpleGraph V) (i j : V) (hij : i ≠ j) :
    simpleGraphChangeStat s G i j hij =
      s (toggleOnSimpleGraph G i j hij) - s (toggleOffSimpleGraph G i j) := rfl

/-- Two simple graphs `G` and `G'` agree off `{i, j}` if they agree on all `{u, v} ≠ {i, j}`. -/
def AgreesOffSimpleGraph {V : Type*} (G G' : SimpleGraph V) (i j : V) : Prop :=
  ∀ u v : V, s(u, v) ≠ s(i, j) → (G'.Adj u v ↔ G.Adj u v)
theorem agreesOffSimpleGraph_def {V : Type*} (G G' : SimpleGraph V) (i j : V) :
    AgreesOffSimpleGraph G G' i j =
      (∀ u v : V, s(u, v) ≠ s(i, j) → (G'.Adj u v ↔ G.Adj u v)) := rfl

/-- Two-element fiber characterization: `AgreesOffSimpleGraph G G' i j` iff `G'` is either
`toggleOnSimpleGraph G i j hij` or `toggleOffSimpleGraph G i j`. -/
theorem agreesOffSimpleGraph_iff_toggle {V : Type*} (G G' : SimpleGraph V)
    (i j : V) (hij : i ≠ j) :
    AgreesOffSimpleGraph G G' i j ↔
      G' = toggleOnSimpleGraph G i j hij ∨ G' = toggleOffSimpleGraph G i j := by
  constructor
  · intro h
    by_cases hadj : G'.Adj i j
    · left; ext u v; rw [toggleOnSimpleGraph_adj]
      by_cases heq : s(u, v) = s(i, j)
      · refine ⟨fun _ ↦ Or.inr heq, fun _ ↦ ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hadj, hadj.symm]
      · simp [heq, h u v heq]
    · right; ext u v; rw [toggleOffSimpleGraph_adj]
      by_cases heq : s(u, v) = s(i, j)
      · refine ⟨fun huv ↦ False.elim ?_, fun h' ↦ False.elim (h'.2 heq)⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hadj huv, hadj huv.symm]
      · simp [heq, h u v heq]
  · rintro (rfl | rfl) u v heq <;> simp [heq]

/-- Conditional dyad tie probability $P(Y_{ij} = 1 \mid Y_{-ij} = G_{-ij}, \theta)$ for an
undirected ERGM on `SimpleGraph V`. -/
def condDyadProbSimpleGraph {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (s : SimpleGraph V → Fin p → ℝ) (θ : Fin p → ℝ) (G : SimpleGraph V)
    (i j : V) : ℝ :=
  (∑ G' ∈ @Finset.filter (SimpleGraph V) (fun G' ↦ AgreesOffSimpleGraph G G' i j ∧ G'.Adj i j)
      (Classical.decPred _) Finset.univ, ergmProb s θ G') /
    (∑ G' ∈ @Finset.filter (SimpleGraph V) (fun G' ↦ AgreesOffSimpleGraph G G' i j)
      (Classical.decPred _) Finset.univ, ergmProb s θ G')
theorem condDyadProbSimpleGraph_def {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (s : SimpleGraph V → Fin p → ℝ) (θ : Fin p → ℝ) (G : SimpleGraph V) (i j : V) :
    condDyadProbSimpleGraph s θ G i j =
      (∑ G' ∈ @Finset.filter (SimpleGraph V)
          (fun G' ↦ AgreesOffSimpleGraph G G' i j ∧ G'.Adj i j)
          (Classical.decPred _) Finset.univ, ergmProb s θ G') /
        (∑ G' ∈ @Finset.filter (SimpleGraph V) (fun G' ↦ AgreesOffSimpleGraph G G' i j)
          (Classical.decPred _) Finset.univ, ergmProb s θ G') := rfl

/-- Reduction of `condDyadProbSimpleGraph` to the two-element toggle fiber ratio. -/
theorem condDyadProbSimpleGraph_eq_toggle_ratio {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (s : SimpleGraph V → Fin p → ℝ) (θ : Fin p → ℝ) (G : SimpleGraph V) (i j : V) (hij : i ≠ j) :
    condDyadProbSimpleGraph s θ G i j =
      ergmProb s θ (toggleOnSimpleGraph G i j hij) /
        (ergmProb s θ (toggleOnSimpleGraph G i j hij) +
          ergmProb s θ (toggleOffSimpleGraph G i j)) :=
  fiber_toggle_ratio (fun G' ↦ AgreesOffSimpleGraph G G' i j) (fun G' ↦ G'.Adj i j)
    (toggleOnSimpleGraph G i j hij) (toggleOffSimpleGraph G i j)
    (toggleOnSimpleGraph_ne_toggleOffSimpleGraph G i j hij)
    (fun G' ↦ agreesOffSimpleGraph_iff_toggle G G' i j hij)
    (toggleOnSimpleGraph_adj_self G i j hij)
    (not_toggleOffSimpleGraph_adj_self G i j) (ergmProb s θ)

/-- Logistic representation of `condDyadProbSimpleGraph` (eq. (8)). -/
theorem condDyadProbSimpleGraph_eq_logistic {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (s : SimpleGraph V → Fin p → ℝ) (θ : Fin p → ℝ) (G : SimpleGraph V) (i j : V) (hij : i ≠ j) :
    condDyadProbSimpleGraph s θ G i j =
      Real.exp (dotProduct θ (simpleGraphChangeStat s G i j hij)) /
        (1 + Real.exp (dotProduct θ (simpleGraphChangeStat s G i j hij))) := by
  rw [condDyadProbSimpleGraph_eq_toggle_ratio s θ G i j hij, ergmProb_def, ergmProb_def,
    logistic_ratio_algebra (ergmPartition_pos s θ) (Real.exp_pos _) (Real.exp_pos _),
    simpleGraphChangeStat_def, dotProduct_sub, Real.exp_sub]

/-- Strict positivity of `condDyadProbSimpleGraph`. -/
theorem condDyadProbSimpleGraph_pos {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (s : SimpleGraph V → Fin p → ℝ) (θ : Fin p → ℝ) (G : SimpleGraph V) (i j : V) (hij : i ≠ j) :
    0 < condDyadProbSimpleGraph s θ G i j := by
  rw [condDyadProbSimpleGraph_eq_logistic s θ G i j hij]; positivity

/-- Strict upper bound `condDyadProbSimpleGraph s θ G i j < 1`. -/
theorem condDyadProbSimpleGraph_lt_one {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (s : SimpleGraph V → Fin p → ℝ) (θ : Fin p → ℝ) (G : SimpleGraph V) (i j : V) (hij : i ≠ j) :
    condDyadProbSimpleGraph s θ G i j < 1 := by
  rw [condDyadProbSimpleGraph_eq_logistic s θ G i j hij, div_lt_one (by positivity)]
  linarith [Real.exp_pos (dotProduct θ (simpleGraphChangeStat s G i j hij))]

/-- Conditional dyad log-odds identity (eq. (7)). -/
theorem log_condDyadProbSimpleGraph_odds {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (s : SimpleGraph V → Fin p → ℝ) (θ : Fin p → ℝ) (G : SimpleGraph V) (i j : V) (hij : i ≠ j) :
    Real.log (condDyadProbSimpleGraph s θ G i j /
      (1 - condDyadProbSimpleGraph s θ G i j)) =
      dotProduct θ (simpleGraphChangeStat s G i j hij) :=
  log_odds_of_logistic (condDyadProbSimpleGraph_eq_logistic s θ G i j hij)

end UndirectedNetworks

section DirectedNetworks

/-- The ordered dyad set $\mathcal{D} = \{(i, j) : i \neq j\}$ for directed loopless networks. -/
def directedDyads (V : Type*) [Fintype V] [DecidableEq V] : Finset (V × V) :=
  Finset.univ.filter fun e : V × V ↦ e.1 ≠ e.2
theorem directedDyads_def (V : Type*) [Fintype V] [DecidableEq V] :
    directedDyads V = Finset.univ.filter fun e : V × V ↦ e.1 ≠ e.2 := rfl

@[simp, grind =]
theorem mem_directedDyads {V : Type*} [Fintype V] [DecidableEq V] {e : V × V} :
    e ∈ directedDyads V ↔ e.1 ≠ e.2 := by simp [directedDyads_def]

/-- The arc-present toggle $D_{ij}^{+}$ adding arc `(i, j)` (`i ≠ j`) to a loopless digraph. -/
def toggleOnDigraph {V : Type*} (D : {D : Digraph V // D.IsLoopless})
    (i j : V) (hij : i ≠ j) : {D : Digraph V // D.IsLoopless} :=
  ⟨{ Adj u v := D.1.Adj u v ∨ (u = i ∧ v = j) }, fun v h ↦ by
    rcases h with hD | ⟨rfl, rfl⟩
    · exact D.2 v hD
    · exact hij rfl⟩

@[simp, grind =]
theorem toggleOnDigraph_adj {V : Type*} (D : {D : Digraph V // D.IsLoopless})
    (i j : V) (hij : i ≠ j) (u v : V) :
    (toggleOnDigraph D i j hij).1.Adj u v ↔ D.1.Adj u v ∨ (u = i ∧ v = j) := Iff.rfl

theorem toggleOnDigraph_adj_self {V : Type*} (D : {D : Digraph V // D.IsLoopless})
    (i j : V) (hij : i ≠ j) : (toggleOnDigraph D i j hij).1.Adj i j := Or.inr ⟨rfl, rfl⟩

/-- The arc-absent toggle $D_{ij}^{-}$ deleting arc `(i, j)` from a loopless digraph. -/
def toggleOffDigraph {V : Type*} (D : {D : Digraph V // D.IsLoopless}) (i j : V) :
    {D : Digraph V // D.IsLoopless} :=
  ⟨{ Adj u v := D.1.Adj u v ∧ ¬ (u = i ∧ v = j) }, fun v h ↦ D.2 v h.1⟩

@[simp, grind =]
theorem toggleOffDigraph_adj {V : Type*} (D : {D : Digraph V // D.IsLoopless}) (i j u v : V) :
    (toggleOffDigraph D i j).1.Adj u v ↔ D.1.Adj u v ∧ ¬ (u = i ∧ v = j) := Iff.rfl

theorem not_toggleOffDigraph_adj_self {V : Type*} (D : {D : Digraph V // D.IsLoopless})
    (i j : V) : ¬ (toggleOffDigraph D i j).1.Adj i j := fun h ↦ h.2 ⟨rfl, rfl⟩

/-- For `i ≠ j`, the arc-present and arc-absent toggles are distinct loopless digraphs. -/
theorem toggleOnDigraph_ne_toggleOffDigraph {V : Type*} (D : {D : Digraph V // D.IsLoopless})
    (i j : V) (hij : i ≠ j) : toggleOnDigraph D i j hij ≠ toggleOffDigraph D i j :=
  fun h ↦ not_toggleOffDigraph_adj_self D i j
    ((congrArg (fun X : {D : Digraph V // D.IsLoopless} ↦ X.1.Adj i j) h) ▸
      toggleOnDigraph_adj_self D i j hij)

/-- The directed ERGM change statistic $\Delta s_{ij}(D) = s(D_{ij}^{+}) - s(D_{ij}^{-})$. -/
def digraphChangeStat {V : Type*} {p : ℕ}
    (s : {D : Digraph V // D.IsLoopless} → Fin p → ℝ) (D : {D : Digraph V // D.IsLoopless})
    (i j : V) (hij : i ≠ j) : Fin p → ℝ :=
  s (toggleOnDigraph D i j hij) - s (toggleOffDigraph D i j)

theorem digraphChangeStat_def {V : Type*} {p : ℕ}
    (s : {D : Digraph V // D.IsLoopless} → Fin p → ℝ) (D : {D : Digraph V // D.IsLoopless})
    (i j : V) (hij : i ≠ j) :
    digraphChangeStat s D i j hij =
      s (toggleOnDigraph D i j hij) - s (toggleOffDigraph D i j) := rfl

/-- Two loopless digraphs `D` and `D'` agree off `(i, j)` if they agree off `(i, j)`. -/
def AgreesOffDigraph {V : Type*} (D D' : {D : Digraph V // D.IsLoopless}) (i j : V) : Prop :=
  ∀ u v : V, ¬ (u = i ∧ v = j) → (D'.1.Adj u v ↔ D.1.Adj u v)

theorem agreesOffDigraph_def {V : Type*} (D D' : {D : Digraph V // D.IsLoopless}) (i j : V) :
    AgreesOffDigraph D D' i j =
      (∀ u v : V, ¬ (u = i ∧ v = j) → (D'.1.Adj u v ↔ D.1.Adj u v)) := rfl

/-- Two-element fiber characterization for directed loopless networks. -/
theorem agreesOffDigraph_iff_toggle {V : Type*} (D D' : {D : Digraph V // D.IsLoopless})
    (i j : V) (hij : i ≠ j) :
    AgreesOffDigraph D D' i j ↔ D' = toggleOnDigraph D i j hij ∨ D' = toggleOffDigraph D i j := by
  constructor
  · intro h
    by_cases hadj : D'.1.Adj i j
    · left; ext u v; rw [toggleOnDigraph_adj]
      by_cases huv : u = i ∧ v = j
      · rcases huv with ⟨rfl, rfl⟩; simp [hadj]
      · simp [huv, h u v huv]
    · right; ext u v; rw [toggleOffDigraph_adj]
      by_cases huv : u = i ∧ v = j
      · rcases huv with ⟨rfl, rfl⟩; simp [hadj]
      · simp [huv, h u v huv]
  · rintro (rfl | rfl) u v huv <;> simp [huv]

/-- Conditional directed-dyad tie probability $P(Y_{ij} = 1 \mid Y_{-ij} = D_{-ij}, \theta)$. -/
def condDyadProbDigraph {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (s : {D : Digraph V // D.IsLoopless} → Fin p → ℝ) (θ : Fin p → ℝ)
    (D : {D : Digraph V // D.IsLoopless}) (i j : V) : ℝ :=
  (∑ D' ∈ @Finset.filter {D : Digraph V // D.IsLoopless}
      (fun D' ↦ AgreesOffDigraph D D' i j ∧ D'.1.Adj i j)
      (Classical.decPred _) (@Finset.univ _ (@Subtype.fintype _ _ (Classical.decPred _) _)),
      @ergmProb {D : Digraph V // D.IsLoopless} (@Subtype.fintype _ _ (Classical.decPred _) _)
        p s θ D') /
    (∑ D' ∈ @Finset.filter {D : Digraph V // D.IsLoopless}
      (fun D' ↦ AgreesOffDigraph D D' i j)
      (Classical.decPred _) (@Finset.univ _ (@Subtype.fintype _ _ (Classical.decPred _) _)),
      @ergmProb {D : Digraph V // D.IsLoopless} (@Subtype.fintype _ _ (Classical.decPred _) _)
        p s θ D')

theorem condDyadProbDigraph_def {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (s : {D : Digraph V // D.IsLoopless} → Fin p → ℝ) (θ : Fin p → ℝ)
    (D : {D : Digraph V // D.IsLoopless}) (i j : V) :
    condDyadProbDigraph s θ D i j =
      (∑ D' ∈ @Finset.filter {D : Digraph V // D.IsLoopless}
          (fun D' ↦ AgreesOffDigraph D D' i j ∧ D'.1.Adj i j)
          (Classical.decPred _) (@Finset.univ _ (@Subtype.fintype _ _ (Classical.decPred _) _)),
          @ergmProb {D : Digraph V // D.IsLoopless} (@Subtype.fintype _ _ (Classical.decPred _) _)
            p s θ D') /
        (∑ D' ∈ @Finset.filter {D : Digraph V // D.IsLoopless}
          (fun D' ↦ AgreesOffDigraph D D' i j)
          (Classical.decPred _) (@Finset.univ _ (@Subtype.fintype _ _ (Classical.decPred _) _)),
          @ergmProb {D : Digraph V // D.IsLoopless} (@Subtype.fintype _ _ (Classical.decPred _) _)
            p s θ D') := rfl

/-- Reduction of `condDyadProbDigraph` to the two-element toggle fiber ratio. -/
theorem condDyadProbDigraph_eq_toggle_ratio {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (s : {D : Digraph V // D.IsLoopless} → Fin p → ℝ) (θ : Fin p → ℝ)
    (D : {D : Digraph V // D.IsLoopless}) (i j : V) (hij : i ≠ j) :
    condDyadProbDigraph s θ D i j =
      @ergmProb {D : Digraph V // D.IsLoopless} (@Subtype.fintype _ _ (Classical.decPred _) _)
        p s θ (toggleOnDigraph D i j hij) /
        (@ergmProb {D : Digraph V // D.IsLoopless} (@Subtype.fintype _ _ (Classical.decPred _) _)
          p s θ (toggleOnDigraph D i j hij) +
          @ergmProb {D : Digraph V // D.IsLoopless}
            (@Subtype.fintype _ _ (Classical.decPred _) _) p s θ (toggleOffDigraph D i j)) :=
  @fiber_toggle_ratio {D : Digraph V // D.IsLoopless}
    (@Subtype.fintype _ _ (Classical.decPred _) _)
    (fun D' ↦ AgreesOffDigraph D D' i j) (fun D' ↦ D'.1.Adj i j)
    (toggleOnDigraph D i j hij) (toggleOffDigraph D i j)
    (toggleOnDigraph_ne_toggleOffDigraph D i j hij)
    (fun D' ↦ agreesOffDigraph_iff_toggle D D' i j hij)
    (toggleOnDigraph_adj_self D i j hij)
    (not_toggleOffDigraph_adj_self D i j)
    (@ergmProb {D : Digraph V // D.IsLoopless}
      (@Subtype.fintype _ _ (Classical.decPred _) _) p s θ)

/-- Logistic representation of `condDyadProbDigraph` (eq. (8)). -/
theorem condDyadProbDigraph_eq_logistic {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (s : {D : Digraph V // D.IsLoopless} → Fin p → ℝ) (θ : Fin p → ℝ)
    (D : {D : Digraph V // D.IsLoopless}) (i j : V) (hij : i ≠ j) :
    condDyadProbDigraph s θ D i j =
      Real.exp (dotProduct θ (digraphChangeStat s D i j hij)) /
        (1 + Real.exp (dotProduct θ (digraphChangeStat s D i j hij))) := by
  have : Nonempty {D : Digraph V // D.IsLoopless} := ⟨⟨⊥, Digraph.isLoopless_bot⟩⟩
  classical
  rw [condDyadProbDigraph_eq_toggle_ratio s θ D i j hij, ergmProb_def, ergmProb_def,
    logistic_ratio_algebra (ergmPartition_pos s θ) (Real.exp_pos _) (Real.exp_pos _),
    digraphChangeStat_def, dotProduct_sub, Real.exp_sub]

/-- Conditional directed-dyad log-odds identity (eq. (7)). -/
theorem log_condDyadProbDigraph_odds {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (s : {D : Digraph V // D.IsLoopless} → Fin p → ℝ) (θ : Fin p → ℝ)
    (D : {D : Digraph V // D.IsLoopless}) (i j : V) (hij : i ≠ j) :
    Real.log (condDyadProbDigraph s θ D i j / (1 - condDyadProbDigraph s θ D i j)) =
      dotProduct θ (digraphChangeStat s D i j hij) :=
  log_odds_of_logistic (condDyadProbDigraph_eq_logistic s θ D i j hij)

end DirectedNetworks

section PseudolikelihoodAndStats

/-- The undirected ERGM pseudolikelihood $PL(\theta)$ (eqs. (5)–(6)). -/
def ergmPseudoLik {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (s : SimpleGraph V → Fin p → ℝ) (G : SimpleGraph V) (θ : Fin p → ℝ) : ℝ :=
  ∏ e ∈ (undirectedDyads V).attach,
    @ite ℝ (G.Adj e.1.1 e.1.2) (Classical.propDecidable _)
      (condDyadProbSimpleGraph s θ G e.1.1 e.1.2)
      (1 - condDyadProbSimpleGraph s θ G e.1.1 e.1.2)

theorem ergmPseudoLik_def {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (s : SimpleGraph V → Fin p → ℝ) (G : SimpleGraph V) (θ : Fin p → ℝ) :
    ergmPseudoLik s G θ = ∏ e ∈ (undirectedDyads V).attach,
      @ite ℝ (G.Adj e.1.1 e.1.2) (Classical.propDecidable _)
        (condDyadProbSimpleGraph s θ G e.1.1 e.1.2)
        (1 - condDyadProbSimpleGraph s θ G e.1.1 e.1.2) :=
  rfl

/-- The undirected ERGM log-pseudolikelihood (eq. (9)). -/
def ergmLogPseudoLik {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (s : SimpleGraph V → Fin p → ℝ) (G : SimpleGraph V) (θ : Fin p → ℝ) : ℝ :=
  ∑ e ∈ (undirectedDyads V).attach,
    ((@ite ℝ (G.Adj e.1.1 e.1.2) (Classical.propDecidable _) 1 0) *
        dotProduct θ (simpleGraphChangeStat s G e.1.1 e.1.2
          (ne_of_lt (mem_undirectedDyads.mp e.2))) -
      Real.log (1 + Real.exp (dotProduct θ (simpleGraphChangeStat s G e.1.1 e.1.2
        (ne_of_lt (mem_undirectedDyads.mp e.2))))))

theorem ergmLogPseudoLik_def {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (s : SimpleGraph V → Fin p → ℝ) (G : SimpleGraph V) (θ : Fin p → ℝ) :
    ergmLogPseudoLik s G θ = ∑ e ∈ (undirectedDyads V).attach,
      ((@ite ℝ (G.Adj e.1.1 e.1.2) (Classical.propDecidable _) 1 0) *
          dotProduct θ (simpleGraphChangeStat s G e.1.1 e.1.2
            (ne_of_lt (mem_undirectedDyads.mp e.2))) -
        Real.log (1 + Real.exp (dotProduct θ (simpleGraphChangeStat s G e.1.1 e.1.2
          (ne_of_lt (mem_undirectedDyads.mp e.2)))))) := rfl

/-- Strict positivity of `ergmPseudoLik`. -/
theorem ergmPseudoLik_pos {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (s : SimpleGraph V → Fin p → ℝ) (G : SimpleGraph V) (θ : Fin p → ℝ) :
    0 < ergmPseudoLik s G θ := by
  rw [ergmPseudoLik_def]
  refine Finset.prod_pos fun e _ ↦ ?_
  have hij : e.1.1 ≠ e.1.2 := ne_of_lt (mem_undirectedDyads.mp e.2)
  split_ifs
  · exact condDyadProbSimpleGraph_pos s θ G e.1.1 e.1.2 hij
  · exact sub_pos.mpr (condDyadProbSimpleGraph_lt_one s θ G e.1.1 e.1.2 hij)

/-- Identity `Real.log (ergmPseudoLik s G θ) = ergmLogPseudoLik s G θ` (eq. (9)). -/
theorem log_ergmPseudoLik_eq {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (s : SimpleGraph V → Fin p → ℝ) (G : SimpleGraph V) (θ : Fin p → ℝ) :
    Real.log (ergmPseudoLik s G θ) = ergmLogPseudoLik s G θ := by
  rw [ergmPseudoLik_def, ergmLogPseudoLik_def, Real.log_prod]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    set hij : e.1.1 ≠ e.1.2 := ne_of_lt (mem_undirectedDyads.mp e.2)
    set eta : ℝ := dotProduct θ (simpleGraphChangeStat s G e.1.1 e.1.2 hij)
    have hlog := condDyadProbSimpleGraph_eq_logistic s θ G e.1.1 e.1.2 hij
    have h1E : 0 < 1 + Real.exp eta := by positivity
    split_ifs with hadj
    · rw [hlog, Real.log_div (Real.exp_pos _).ne' h1E.ne', Real.log_exp, one_mul]
    · have hsub : 1 - Real.exp eta / (1 + Real.exp eta) = 1 / (1 + Real.exp eta) := by
        field_simp [h1E.ne']; ring
      rw [hlog, hsub, Real.log_div one_ne_zero h1E.ne', Real.log_one, zero_mul, zero_sub]
  · intro e _
    have hij : e.1.1 ≠ e.1.2 := ne_of_lt (mem_undirectedDyads.mp e.2)
    split_ifs
    · exact (condDyadProbSimpleGraph_pos s θ G e.1.1 e.1.2 hij).ne'
    · exact (sub_pos.mpr (condDyadProbSimpleGraph_lt_one s θ G e.1.1 e.1.2 hij)).ne'

/-- The directed ERGM log-pseudolikelihood over ordered dyads `(i, j)` (`i ≠ j`) (eq. (9)). -/
def ergmLogPseudoLikDigraph {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (s : {D : Digraph V // D.IsLoopless} → Fin p → ℝ)
    (D : {D : Digraph V // D.IsLoopless}) (θ : Fin p → ℝ) : ℝ :=
  ∑ e ∈ (directedDyads V).attach,
    ((@ite ℝ (D.1.Adj e.1.1 e.1.2) (Classical.propDecidable _) 1 0) *
        dotProduct θ (digraphChangeStat s D e.1.1 e.1.2 (mem_directedDyads.mp e.2)) -
      Real.log (1 + Real.exp (dotProduct θ (digraphChangeStat s D e.1.1 e.1.2
        (mem_directedDyads.mp e.2)))))

theorem ergmLogPseudoLikDigraph_def {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (s : {D : Digraph V // D.IsLoopless} → Fin p → ℝ)
    (D : {D : Digraph V // D.IsLoopless}) (θ : Fin p → ℝ) :
    ergmLogPseudoLikDigraph s D θ = ∑ e ∈ (directedDyads V).attach,
      ((@ite ℝ (D.1.Adj e.1.1 e.1.2) (Classical.propDecidable _) 1 0) *
          dotProduct θ (digraphChangeStat s D e.1.1 e.1.2 (mem_directedDyads.mp e.2)) -
        Real.log (1 + Real.exp (dotProduct θ (digraphChangeStat s D e.1.1 e.1.2
          (mem_directedDyads.mp e.2))))) := rfl

private lemma sum_undirectedDyads_toggle_sub {V : Type*} [Fintype V] [LinearOrder V]
    (f : SimpleGraph V → V → V → ℝ)
    (hsym : ∀ G u v, f G u v = f G v u)
    (hloc : ∀ G₁ G₂ u v, (G₁.Adj u v ↔ G₂.Adj u v) → f G₁ u v = f G₂ u v)
    (G : SimpleGraph V) (i j : V) (hij : i ≠ j) :
    (∑ e ∈ undirectedDyads V, f (toggleOnSimpleGraph G i j hij) e.1 e.2) -
      (∑ e ∈ undirectedDyads V, f (toggleOffSimpleGraph G i j) e.1 e.2) =
      f (toggleOnSimpleGraph G i j hij) i j - f (toggleOffSimpleGraph G i j) i j := by
  classical
  rw [← Finset.sum_sub_distrib]
  have hdiff : ∀ e : V × V, s(e.1, e.2) ≠ s(i, j) →
      f (toggleOnSimpleGraph G i j hij) e.1 e.2 - f (toggleOffSimpleGraph G i j) e.1 e.2 = 0 := by
    intro e hsym_ne
    refine sub_eq_zero.mpr (hloc _ _ e.1 e.2 ?_)
    simp [toggleOnSimpleGraph_adj, toggleOffSimpleGraph_adj, hsym_ne]
  have herase : ∀ u v : V, u < v → s(u, v) = s(i, j) →
      (∑ e ∈ (undirectedDyads V).erase (u, v),
        (f (toggleOnSimpleGraph G i j hij) e.1 e.2 -
          f (toggleOffSimpleGraph G i j) e.1 e.2)) = 0 := fun u v huv hsuv ↦ by
    refine Finset.sum_eq_zero fun e he ↦ hdiff e fun h ↦ ?_
    have he_lt : e.1 < e.2 := mem_undirectedDyads.mp (Finset.mem_of_mem_erase he)
    rcases Sym2.eq_iff.mp (h.trans hsuv.symm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Finset.ne_of_mem_erase he (Prod.ext h1 h2)
    · exact lt_asymm huv (by rw [← h2, ← h1]; exact he_lt)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [← Finset.add_sum_erase _ _ ((mem_undirectedDyads (e := (i, j))).mpr hlt),
      herase i j hlt rfl, add_zero]
  · exact absurd rfl hij
  · rw [← Finset.add_sum_erase _ _ ((mem_undirectedDyads (e := (j, i))).mpr hgt),
      herase j i hgt Sym2.eq_swap, add_zero, hsym _ j i, hsym _ j i]

/-- The undirected edge-count ERGM sufficient statistic $\sum_{i < j} y_{ij}$. -/
def edgeCountSimpleGraph {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) : ℝ :=
  ∑ e ∈ undirectedDyads V, @ite ℝ (G.Adj e.1 e.2) (Classical.propDecidable _) 1 0

theorem edgeCountSimpleGraph_def {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    edgeCountSimpleGraph G =
      ∑ e ∈ undirectedDyads V, @ite ℝ (G.Adj e.1 e.2) (Classical.propDecidable _) 1 0 := rfl

/-- Nonnegativity of `edgeCountSimpleGraph`. -/
theorem edgeCountSimpleGraph_nonneg {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    0 ≤ edgeCountSimpleGraph G :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

/-- `edgeCountSimpleGraph G` equals `(G.edgeFinset.card : ℝ)`. -/
theorem edgeCountSimpleGraph_eq_card_edgeFinset {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [Fintype G.edgeSet] : edgeCountSimpleGraph G = (G.edgeFinset.card : ℝ) := by
  classical
  have hsum : edgeCountSimpleGraph G =
      (((undirectedDyads V).filter (fun e ↦ G.Adj e.1 e.2)).card : ℝ) := by
    simp [edgeCountSimpleGraph_def, Finset.sum_boole]
  rw [hsum]; congr 1
  refine Finset.card_bij (i := fun e _ ↦ s(e.1, e.2)) ?_ ?_ ?_
  · intro e he; exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp he).2
  · intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_filter, mem_undirectedDyads] at he₁ he₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact False.elim (lt_asymm he₁.1 (by rw [h1, h2]; exact he₂.1))
  · intro z hz
    rw [SimpleGraph.mem_edgeFinset] at hz
    induction z using Sym2.ind with
    | _ u v =>
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨mem_undirectedDyads.mpr hlt, hz⟩, rfl⟩
      · exact absurd rfl (G.ne_of_adj hz)
      · exact ⟨(v, u), Finset.mem_filter.mpr ⟨mem_undirectedDyads.mpr hgt, hz.symm⟩, Sym2.eq_swap⟩

/-- Toggling dyad `{i, j}` (`i ≠ j`) changes `edgeCountSimpleGraph` by `1`. -/
theorem edgeCountSimpleGraph_toggle_diff {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (i j : V) (hij : i ≠ j) :
    edgeCountSimpleGraph (toggleOnSimpleGraph G i j hij) -
      edgeCountSimpleGraph (toggleOffSimpleGraph G i j) = 1 := by
  rw [edgeCountSimpleGraph_def, edgeCountSimpleGraph_def,
    sum_undirectedDyads_toggle_sub
      (fun H u v ↦ @ite ℝ (H.Adj u v) (Classical.propDecidable _) 1 0)
      (fun H u v ↦ ite_one_zero_congr _ _ (SimpleGraph.adj_comm H u v))
      (fun _ _ _ _ h ↦ ite_one_zero_congr _ _ h) G i j hij,
    ite_eq_left_of_eq_true 1 0 (eq_true (toggleOnSimpleGraph_adj_self G i j hij)),
    ite_eq_right_of_eq_false 1 0 (eq_false (not_toggleOffSimpleGraph_adj_self G i j))]
  norm_num

/-- The nodal-attribute matching ERGM sufficient statistic
$\sum_{i < j} y_{ij}\mathbb{I}(\mathrm{attr}_i = \mathrm{attr}_j)$. -/
def nodematchSimpleGraph {V α : Type*} [Fintype V] [LinearOrder V]
    (attr : V → α) (G : SimpleGraph V) : ℝ :=
  ∑ e ∈ undirectedDyads V,
    @ite ℝ (G.Adj e.1 e.2 ∧ attr e.1 = attr e.2) (Classical.propDecidable _) 1 0

theorem nodematchSimpleGraph_def {V α : Type*} [Fintype V] [LinearOrder V]
    (attr : V → α) (G : SimpleGraph V) :
    nodematchSimpleGraph attr G = ∑ e ∈ undirectedDyads V,
      @ite ℝ (G.Adj e.1 e.2 ∧ attr e.1 = attr e.2) (Classical.propDecidable _) 1 0 := rfl

/-- Nonnegativity of `nodematchSimpleGraph`. -/
theorem nodematchSimpleGraph_nonneg {V α : Type*} [Fintype V] [LinearOrder V]
    (attr : V → α) (G : SimpleGraph V) : 0 ≤ nodematchSimpleGraph attr G :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

/-- Toggling dyad `{i, j}` (`i ≠ j`) changes `nodematchSimpleGraph attr` by
`@ite ℝ (attr i = attr j) (Classical.propDecidable _) 1 0`. -/
theorem nodematchSimpleGraph_toggle_diff {V α : Type*} [Fintype V] [LinearOrder V]
    (attr : V → α) (G : SimpleGraph V) (i j : V) (hij : i ≠ j) :
    nodematchSimpleGraph attr (toggleOnSimpleGraph G i j hij) -
      nodematchSimpleGraph attr (toggleOffSimpleGraph G i j) =
      @ite ℝ (attr i = attr j) (Classical.propDecidable _) 1 0 := by
  classical
  rw [nodematchSimpleGraph_def, nodematchSimpleGraph_def,
    sum_undirectedDyads_toggle_sub
      (fun H u v ↦ @ite ℝ (H.Adj u v ∧ attr u = attr v) (Classical.propDecidable _) 1 0)
      (fun H u v ↦ ite_one_zero_congr _ _ (and_congr (SimpleGraph.adj_comm H u v) eq_comm))
      (fun _ _ _ _ h ↦ ite_one_zero_congr _ _ (and_congr h Iff.rfl)) G i j hij]
  have hon := toggleOnSimpleGraph_adj_self G i j hij
  have hoff := not_toggleOffSimpleGraph_adj_self G i j
  by_cases hattr : attr i = attr j
  · rw [ite_eq_left_of_eq_true 1 0 (eq_true ⟨hon, hattr⟩),
      ite_eq_right_of_eq_false 1 0 (eq_false fun h ↦ hoff h.1),
      ite_eq_left_of_eq_true 1 0 (eq_true hattr)]; norm_num
  · rw [ite_eq_right_of_eq_false 1 0 (eq_false fun h ↦ hattr h.2),
      ite_eq_right_of_eq_false 1 0 (eq_false fun h ↦ hoff h.1),
      ite_eq_right_of_eq_false 1 0 (eq_false hattr)]; norm_num

end PseudolikelihoodAndStats

/-! ### 3. Metropolis–Hastings and Exchange Acceptance Ratios -/

section ExchangeRatios

variable {𝒴 : Type*} {p : ℕ}

/-- The ordinary Metropolis–Hastings acceptance ratio $R(\theta, \theta')$ (eq. (11)). -/
def ordinaryMHRatio [Fintype 𝒴] (s : 𝒴 → Fin p → ℝ) (y : 𝒴)
    (prior : (Fin p → ℝ) → ℝ) (prop : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) (θ θ' : Fin p → ℝ) : ℝ :=
  (ergmProb s θ' y * prior θ' * prop θ' θ) / (ergmProb s θ y * prior θ * prop θ θ')
theorem ordinaryMHRatio_def [Fintype 𝒴] (s : 𝒴 → Fin p → ℝ) (y : 𝒴)
    (prior : (Fin p → ℝ) → ℝ) (prop : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) (θ θ' : Fin p → ℝ) :
    ordinaryMHRatio s y prior prop θ θ' =
      (ergmProb s θ' y * prior θ' * prop θ' θ) / (ergmProb s θ y * prior θ * prop θ θ') := rfl

/-- Simplified factored form of `ordinaryMHRatio` exhibiting $z(\theta) / z(\theta')$ (eq. (12)). -/
theorem ordinaryMHRatio_eq_simplified [Fintype 𝒴] [Nonempty 𝒴] (s : 𝒴 → Fin p → ℝ) (y : 𝒴)
    (prior : (Fin p → ℝ) → ℝ) (prop : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) (θ θ' : Fin p → ℝ) :
    ordinaryMHRatio s y prior prop θ θ' =
      Real.exp (dotProduct (θ' - θ) (s y)) * (ergmPartition s θ / ergmPartition s θ') *
        (prior θ' / prior θ) * (prop θ' θ / prop θ θ') := by
  rw [ordinaryMHRatio_def, ergmProb_def, ergmProb_def, sub_dotProduct, Real.exp_sub]
  field_simp [ergmPartition_ne_zero s θ, ergmPartition_ne_zero s θ', (Real.exp_pos _).ne']

/-- The exchange-algorithm acceptance ratio $R_{\mathrm{ex}}(\theta, \theta')$ (eq. (13)). -/
def exchangeRatio (s : 𝒴 → Fin p → ℝ) (y y' : 𝒴)
    (prior : (Fin p → ℝ) → ℝ) (prop : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) (θ θ' : Fin p → ℝ) : ℝ :=
  Real.exp (dotProduct (θ - θ') (s y' - s y)) * (prior θ' / prior θ) * (prop θ' θ / prop θ θ')
theorem exchangeRatio_def (s : 𝒴 → Fin p → ℝ) (y y' : 𝒴)
    (prior : (Fin p → ℝ) → ℝ) (prop : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) (θ θ' : Fin p → ℝ) :
    exchangeRatio s y y' prior prop θ θ' =
      Real.exp (dotProduct (θ - θ') (s y' - s y)) *
        (prior θ' / prior θ) * (prop θ' θ / prop θ θ') := rfl

/-- Exact partition-function cancellation (eq. (13)): multiplying `ordinaryMHRatio` by
$\pi(y' \mid \theta) / \pi(y' \mid \theta')$ cancels $z(\theta) / z(\theta')$ identically. -/
theorem ordinaryMHRatio_mul_aux_likelihood [Fintype 𝒴] [Nonempty 𝒴]
    (s : 𝒴 → Fin p → ℝ) (y y' : 𝒴)
    (prior : (Fin p → ℝ) → ℝ) (prop : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) (θ θ' : Fin p → ℝ) :
    ordinaryMHRatio s y prior prop θ θ' * (ergmProb s θ y' / ergmProb s θ' y') =
      exchangeRatio s y y' prior prop θ θ' := by
  rw [ordinaryMHRatio_eq_simplified, ergmProb_def, ergmProb_def, exchangeRatio_def]
  have hexp : Real.exp (dotProduct (θ' - θ) (s y)) *
      (Real.exp (dotProduct θ (s y')) / Real.exp (dotProduct θ' (s y'))) =
      Real.exp (dotProduct (θ - θ') (s y' - s y)) := by
    rw [← Real.exp_sub, ← Real.exp_add]
    congr 1; rw [sub_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_sub]; ring
  rw [← hexp]
  field_simp [ergmPartition_ne_zero s θ, ergmPartition_ne_zero s θ',
    (Real.exp_pos (dotProduct θ' (s y'))).ne']

/-- Cancellation of symmetric proposal densities in `exchangeRatio`. -/
theorem exchangeRatio_of_symm (s : 𝒴 → Fin p → ℝ) (y y' : 𝒴)
    (prior : (Fin p → ℝ) → ℝ) {prop : (Fin p → ℝ) → (Fin p → ℝ) → ℝ}
    {θ θ' : Fin p → ℝ} (hsymm : prop θ' θ = prop θ θ') (hprop : prop θ θ' ≠ 0) :
    exchangeRatio s y y' prior prop θ θ' =
      Real.exp (dotProduct (θ - θ') (s y' - s y)) * (prior θ' / prior θ) := by
  rw [exchangeRatio_def, hsymm, div_self hprop, mul_one]

/-- Positivity of `exchangeRatio` under positive prior and proposal densities. -/
theorem exchangeRatio_pos (s : 𝒴 → Fin p → ℝ) (y y' : 𝒴)
    {prior : (Fin p → ℝ) → ℝ} {prop : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} {θ θ' : Fin p → ℝ}
    (hπ : 0 < prior θ) (hπ' : 0 < prior θ') (hq : 0 < prop θ θ') (hq' : 0 < prop θ' θ) :
    0 < exchangeRatio s y y' prior prop θ θ' :=
  mul_pos (mul_pos (Real.exp_pos _) (div_pos hπ' hπ)) (div_pos hq' hq)

/-- The exchange-algorithm acceptance probability
$\alpha_{\mathrm{ex}}(\theta, \theta') = \min\{1, R_{\mathrm{ex}}(\theta, \theta')\}$. -/
def exchangeAcceptProb (s : 𝒴 → Fin p → ℝ) (y y' : 𝒴)
    (prior : (Fin p → ℝ) → ℝ) (prop : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) (θ θ' : Fin p → ℝ) : ℝ :=
  min 1 (exchangeRatio s y y' prior prop θ θ')
theorem exchangeAcceptProb_def (s : 𝒴 → Fin p → ℝ) (y y' : 𝒴)
    (prior : (Fin p → ℝ) → ℝ) (prop : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) (θ θ' : Fin p → ℝ) :
    exchangeAcceptProb s y y' prior prop θ θ' = min 1 (exchangeRatio s y y' prior prop θ θ') := rfl

/-- Upper bound `exchangeAcceptProb ≤ 1`. -/
theorem exchangeAcceptProb_le_one (s : 𝒴 → Fin p → ℝ) (y y' : 𝒴)
    (prior : (Fin p → ℝ) → ℝ) (prop : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) (θ θ' : Fin p → ℝ) :
    exchangeAcceptProb s y y' prior prop θ θ' ≤ 1 := min_le_left 1 _

/-- Nonnegativity of `exchangeAcceptProb`. -/
theorem exchangeAcceptProb_nonneg (s : 𝒴 → Fin p → ℝ) (y y' : 𝒴)
    {prior : (Fin p → ℝ) → ℝ} {prop : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} {θ θ' : Fin p → ℝ}
    (hπ : 0 ≤ prior θ) (hπ' : 0 ≤ prior θ') (hq : 0 ≤ prop θ θ') (hq' : 0 ≤ prop θ' θ) :
    0 ≤ exchangeAcceptProb s y y' prior prop θ θ' :=
  le_min zero_le_one (mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hπ' hπ))
    (div_nonneg hq' hq))

/-- Symmetric-proposal log-acceptance probability formula (Sec. 2.3). -/
theorem log_exchangeAcceptProb_of_symm (s : 𝒴 → Fin p → ℝ) (y y' : 𝒴)
    {prior : (Fin p → ℝ) → ℝ} {prop : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} {θ θ' : Fin p → ℝ}
    (hπ : 0 < prior θ) (hπ' : 0 < prior θ')
    (hsymm : prop θ' θ = prop θ θ') (hprop : prop θ θ' ≠ 0) :
    Real.log (exchangeAcceptProb s y y' prior prop θ θ') =
      min 0 (dotProduct (θ - θ') (s y' - s y) + Real.log (prior θ' / prior θ)) := by
  rw [exchangeAcceptProb_def, exchangeRatio_of_symm s y y' prior hsymm hprop]
  set r := Real.exp (dotProduct (θ - θ') (s y' - s y)) * (prior θ' / prior θ)
  have hr : 0 < r := mul_pos (Real.exp_pos _) (div_pos hπ' hπ)
  rw [show dotProduct (θ - θ') (s y' - s y) + Real.log (prior θ' / prior θ) = Real.log r from by
    rw [Real.log_mul (Real.exp_pos _).ne' (div_pos hπ' hπ).ne', Real.log_exp]]
  rcases le_total 1 r with h1r | hr1
  · rw [min_eq_left h1r, Real.log_one, min_eq_left (Real.log_nonneg h1r)]
  · rw [min_eq_right hr1, min_eq_right (Real.log_nonpos hr.le hr1)]

end ExchangeRatios

/-! ### 4. Elastic-Net Prior, Lemma 1, Posterior Propriety, and MAP Equivalence -/

section ElasticNetAndPosterior

/-- The elastic-net penalty
$P(\theta) = \lambda_1 \|\theta\|_1 + \lambda_2 \|\theta\|_2^2$. -/
def elasticNetPenalty {p : ℕ} (lam1 lam2 : ℝ) (θ : Fin p → ℝ) : ℝ :=
  lam1 * (∑ j : Fin p, |θ j|) + lam2 * (∑ j : Fin p, (θ j) ^ 2)

theorem elasticNetPenalty_def {p : ℕ} (lam1 lam2 : ℝ) (θ : Fin p → ℝ) :
    elasticNetPenalty lam1 lam2 θ =
      lam1 * (∑ j : Fin p, |θ j|) + lam2 * (∑ j : Fin p, (θ j) ^ 2) := rfl

/-- Continuity of `elasticNetPenalty lam1 lam2` on `Fin p → ℝ`. -/
@[fun_prop]
theorem continuous_elasticNetPenalty {p : ℕ} (lam1 lam2 : ℝ) :
    Continuous (elasticNetPenalty (p := p) lam1 lam2) :=
  (continuous_const.mul (continuous_sum Finset.univ fun j _ ↦
    continuous_abs.comp (continuous_apply j))).add
    (continuous_const.mul (continuous_sum Finset.univ fun j _ ↦ (continuous_apply j).pow 2))

private lemma abs_sum_convex_comb {p : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (θ₁ θ₂ : Fin p → ℝ) :
    ∑ j : Fin p, |a * θ₁ j + b * θ₂ j| ≤
      a * (∑ j : Fin p, |θ₁ j|) + b * (∑ j : Fin p, |θ₂ j|) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ (abs_add_le _ _).trans_eq ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Convexity of `elasticNetPenalty lam1 lam2` on `Fin p → ℝ` for `0 ≤ lam1` and `0 ≤ lam2`. -/
theorem convexOn_elasticNetPenalty {p : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1)
    (hlam2 : 0 ≤ lam2) : ConvexOn ℝ Set.univ (elasticNetPenalty (p := p) lam1 lam2) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [elasticNetPenalty_def, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hsq :
      ∑ j : Fin p, (a * θ₁ j + b * θ₂ j) ^ 2 ≤
        a * (∑ j : Fin p, (θ₁ j) ^ 2) + b * (∑ j : Fin p, (θ₂ j) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hid : a * (θ₁ j) ^ 2 + b * (θ₂ j) ^ 2 - (a * θ₁ j + b * θ₂ j) ^ 2 =
        a * b * (θ₁ j - θ₂ j) ^ 2 := by
      calc a * (θ₁ j) ^ 2 + b * (θ₂ j) ^ 2 - (a * θ₁ j + b * θ₂ j) ^ 2
        _ = (a + b) * (a * (θ₁ j) ^ 2 + b * (θ₂ j) ^ 2) - (a * θ₁ j + b * θ₂ j) ^ 2 := by
          rw [hab, one_mul]
        _ = a * b * (θ₁ j - θ₂ j) ^ 2 := by ring
    have hnn : 0 ≤ a * b * (θ₁ j - θ₂ j) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  have h1 := mul_le_mul_of_nonneg_left (abs_sum_convex_comb ha hb θ₁ θ₂) hlam1
  have h2 := mul_le_mul_of_nonneg_left hsq hlam2
  linarith

/-- Midpoint `2 * lam2`-strong convexity of `elasticNetPenalty lam1 lam2` in the Euclidean $\ell^2$
norm for `0 ≤ lam1`. -/
theorem elasticNetPenalty_midpoint_le {p : ℕ} {lam1 : ℝ} (hlam1 : 0 ≤ lam1) (lam2 : ℝ)
    (θ₁ θ₂ : Fin p → ℝ) :
    elasticNetPenalty lam1 lam2 ((1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂) ≤
      (1 / 2 : ℝ) * elasticNetPenalty lam1 lam2 θ₁ +
        (1 / 2 : ℝ) * elasticNetPenalty lam1 lam2 θ₂ -
        (lam2 / 4) * ∑ j : Fin p, (θ₁ j - θ₂ j) ^ 2 := by
  simp only [elasticNetPenalty_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsq :
      ∑ j : Fin p, ((1 / 2 : ℝ) * θ₁ j + (1 / 2 : ℝ) * θ₂ j) ^ 2 =
        (1 / 2 : ℝ) * (∑ j : Fin p, (θ₁ j) ^ 2) +
          (1 / 2 : ℝ) * (∑ j : Fin p, (θ₂ j) ^ 2) -
          (1 / 4 : ℝ) * (∑ j : Fin p, (θ₁ j - θ₂ j) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h1 := mul_le_mul_of_nonneg_left
    (abs_sum_convex_comb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) θ₁ θ₂)
    hlam1
  rw [hsq]; linarith

/-- The 1D elastic-net prior normalizing constant (Lemma 1):
$C(\lambda_1, \lambda_2) =
\sqrt{\lambda_2}\exp(-\lambda_1^2/(4\lambda_2))\Gamma_U^{-1}(1/2, \lambda_1^2/(4\lambda_2))$. -/
def elasticNetNormConst (lam1 lam2 : ℝ) : ℝ :=
  Real.sqrt lam2 * Real.exp (-(lam1 ^ 2 / (4 * lam2))) *
    (Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)))⁻¹

theorem elasticNetNormConst_def (lam1 lam2 : ℝ) :
    elasticNetNormConst lam1 lam2 =
      Real.sqrt lam2 * Real.exp (-(lam1 ^ 2 / (4 * lam2))) *
        (Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)))⁻¹ := rfl

/-- Strict positivity of `elasticNetNormConst lam1 lam2` for `0 < lam1` and `0 < lam2`. -/
theorem elasticNetNormConst_pos {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    0 < elasticNetNormConst lam1 lam2 :=
  mul_pos (mul_pos (Real.sqrt_pos.mpr hlam2) (Real.exp_pos _))
    (inv_pos.mpr (Real.upperIncompleteGamma_pos_of_pos_right (by positivity)))

/-- The 1D elastic-net prior density
$\pi(\theta_j \mid \lambda_1, \lambda_2) =
C(\lambda_1, \lambda_2)\exp(-\lambda_1|\theta_j| - \lambda_2\theta_j^2)$. -/
def elasticNetPrior1D (lam1 lam2 x : ℝ) : ℝ :=
  elasticNetNormConst lam1 lam2 * Real.exp (-lam1 * |x| - lam2 * x ^ 2)

theorem elasticNetPrior1D_def (lam1 lam2 x : ℝ) :
    elasticNetPrior1D lam1 lam2 x =
      elasticNetNormConst lam1 lam2 * Real.exp (-lam1 * |x| - lam2 * x ^ 2) := rfl

/-- Positivity of `elasticNetPrior1D` for `0 < lam1` and `0 < lam2`. -/
theorem elasticNetPrior1D_pos {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (x : ℝ) :
    0 < elasticNetPrior1D lam1 lam2 x :=
  mul_pos (elasticNetNormConst_pos hlam1 hlam2) (Real.exp_pos _)

/-- Continuity of `elasticNetPrior1D lam1 lam2` on `ℝ`. -/
@[fun_prop]
theorem continuous_elasticNetPrior1D (lam1 lam2 : ℝ) : Continuous (elasticNetPrior1D lam1 lam2) :=
  continuous_const.mul (Real.continuous_exp.comp
    ((continuous_const.mul continuous_abs).sub (continuous_const.mul (continuous_pow 2))))

/-- The $p$-dimensional joint elastic-net prior density (eq. (17)):
$\pi(\theta \mid \lambda_1, \lambda_2) = C(\lambda_1, \lambda_2)^p \exp(-P(\theta))$. -/
def elasticNetPrior {p : ℕ} (lam1 lam2 : ℝ) (θ : Fin p → ℝ) : ℝ :=
  (elasticNetNormConst lam1 lam2) ^ p * Real.exp (-elasticNetPenalty lam1 lam2 θ)

theorem elasticNetPrior_def {p : ℕ} (lam1 lam2 : ℝ) (θ : Fin p → ℝ) :
    elasticNetPrior lam1 lam2 θ =
      (elasticNetNormConst lam1 lam2) ^ p * Real.exp (-elasticNetPenalty lam1 lam2 θ) := rfl

/-- Positivity of `elasticNetPrior` for `0 < lam1` and `0 < lam2`. -/
theorem elasticNetPrior_pos {p : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (θ : Fin p → ℝ) : 0 < elasticNetPrior lam1 lam2 θ :=
  mul_pos (pow_pos (elasticNetNormConst_pos hlam1 hlam2) p) (Real.exp_pos _)

/-- Continuity of `elasticNetPrior lam1 lam2` on `Fin p → ℝ`. -/
@[fun_prop]
theorem continuous_elasticNetPrior {p : ℕ} (lam1 lam2 : ℝ) :
    Continuous (elasticNetPrior (p := p) lam1 lam2) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_elasticNetPenalty lam1 lam2).neg)

/-- Product factorization of `elasticNetPrior` into independent 1D marginals. -/
theorem elasticNetPrior_eq_prod {p : ℕ} (lam1 lam2 : ℝ) (θ : Fin p → ℝ) :
    elasticNetPrior lam1 lam2 θ = ∏ j : Fin p, elasticNetPrior1D lam1 lam2 (θ j) := by
  rw [elasticNetPrior_def, elasticNetPenalty_def]; simp_rw [elasticNetPrior1D_def]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
  congr 2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrableOn_and_integral_Ioi_exp_neg_elasticNet1D {lam1 lam2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-lam1 * x - lam2 * x ^ 2)) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-lam1 * x - lam2 * x ^ 2)) =
        (Real.exp (lam1 ^ 2 / (4 * lam2)) / (2 * Real.sqrt lam2)) *
          Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)) := by
  set c : ℝ := lam1 / (2 * lam2); set a : ℝ := lam1 ^ 2 / (4 * lam2)
  have hc : 0 < c := by positivity
  have ha : 0 < a := by positivity
  have hsqrt : 0 < Real.sqrt lam2 := Real.sqrt_pos.mpr hlam2
  have hac : lam2 * c ^ 2 = a := by dsimp only [a, c]; field_simp [hlam2.ne']; ring
  let f : ℝ → ℝ := fun x ↦ lam2 * (x + c) ^ 2
  let f' : ℝ → ℝ := fun x ↦ 2 * lam2 * (x + c)
  have hf' : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' x) (Ioi 0) x := fun x _ ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ (t + c) ^ 2) (2 * (x + c) ^ 1 * 1) x :=
      ((hasDerivAt_id x).add_const c).pow 2
    convert (h2.const_mul lam2).hasDerivWithinAt using 1; dsimp only [f']; ring
  have hf_inj : Set.InjOn f (Ioi 0) := fun x hx y hy hxy ↦ by
    dsimp only [f] at hxy
    have hxc : 0 < x + c := by linarith [mem_Ioi.mp hx]
    have hyc : 0 < y + c := by linarith [mem_Ioi.mp hy]
    linarith [(sq_eq_sq₀ hxc.le hyc.le).mp (mul_left_cancel₀ hlam2.ne' hxy)]
  have hf_img : f '' Ioi 0 = Ioi a := by
    ext u; simp only [mem_image, mem_Ioi]
    refine ⟨?_, fun hu ↦ ⟨Real.sqrt (u / lam2) - c, ?_, ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩; dsimp only [f]; rw [← hac]
      exact mul_lt_mul_of_pos_left
        (sq_lt_sq.mpr (by rw [abs_of_pos hc, abs_of_pos (by linarith)]; linarith)) hlam2
    · have hdiv : c ^ 2 < u / lam2 := by rw [lt_div_iff₀ hlam2]; linarith [hac]
      have hsqrt_gt : c < Real.sqrt (u / lam2) := by
        calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc.le).symm
          _ < Real.sqrt (u / lam2) := Real.sqrt_lt_sqrt (sq_nonneg c) hdiv
      linarith
    · dsimp only [f]
      rw [sub_add_cancel, Real.sq_sqrt (div_nonneg (ha.trans hu).le hlam2.le),
        mul_div_cancel₀ _ hlam2.ne']
  let g : ℝ → ℝ := fun u ↦ u ^ ((1 / 2 : ℝ) - 1) * Real.exp (-u)
  have hg_int : IntegrableOn g (f '' Ioi 0) := by
    rw [hf_img]; exact Real.integrableOn_rpow_mul_exp_neg_Ioi ha
  have hcomp_int : IntegrableOn (fun x ↦ |f' x| • g (f x)) (Ioi 0) :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hf' hf_inj g).mp hg_int
  have hcomp_eq : ∫ u in Ioi a, g u = ∫ x in Ioi (0 : ℝ), |f' x| • g (f x) := by
    rw [← hf_img]; exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hf_inj g
  have hpt : ∀ x ∈ Ioi (0 : ℝ),
      Real.exp (-lam1 * x - lam2 * x ^ 2) =
        (Real.exp a / (2 * Real.sqrt lam2)) * (|f' x| • g (f x)) := fun x hx ↦ by
    have hxc : 0 < x + c := by linarith [mem_Ioi.mp hx]
    have hfx_pos : 0 < f x := by dsimp only [f]; positivity
    have hrpow : (f x) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt lam2 * (x + c))⁻¹ := by
      have hexp_eq : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      rw [hexp_eq, Real.rpow_neg hfx_pos.le, ← Real.sqrt_eq_rpow]
      dsimp only [f]; rw [Real.sqrt_mul hlam2.le, Real.sqrt_sq hxc.le]
    have hsq_comp : -lam1 * x - lam2 * x ^ 2 = a - f x := by
      dsimp only [f, a, c]; field_simp [hlam2.ne']; ring
    have hlam2_eq : 2 * lam2 = 2 * (Real.sqrt lam2 * Real.sqrt lam2) := by
      rw [Real.mul_self_sqrt hlam2.le]
    rw [smul_eq_mul, abs_of_pos (by positivity : 0 < f' x)]
    dsimp only [g, f']
    rw [hrpow, hsq_comp, Real.exp_sub, div_eq_mul_inv, Real.exp_neg, hlam2_eq]
    field_simp [hsqrt.ne', hxc.ne']
  have hmul_int :
      IntegrableOn (fun x ↦ (Real.exp a / (2 * Real.sqrt lam2)) * (|f' x| • g (f x))) (Ioi 0) :=
    hcomp_int.const_mul _
  refine ⟨hmul_int.congr_fun (fun x hx ↦ (hpt x hx).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, ← hcomp_eq,
    Real.upperIncompleteGamma_eq_integral ha.le]

/-- **Lemma 1** (`lemma:normalizing_constant`, integrability): for `0 < lam1` and `0 < lam2`,
$x \mapsto \exp(-\lambda_1 |x| - \lambda_2 x^2)$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_exp_neg_elasticNet1D {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    Integrable (fun x : ℝ ↦ Real.exp (-lam1 * |x| - lam2 * x ^ 2)) := by
  have hint_pos := (integrableOn_and_integral_Ioi_exp_neg_elasticNet1D hlam1 hlam2).1
  have hint_Ioi : IntegrableOn (fun x : ℝ ↦ Real.exp (-lam1 * |x| - lam2 * x ^ 2)) (Ioi 0) :=
    hint_pos.congr_fun (fun x (hx : 0 < x) ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  have hint_Iic : IntegrableOn (fun x : ℝ ↦ Real.exp (-lam1 * |x| - lam2 * x ^ 2)) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    have hcomp :
        ((fun x : ℝ ↦ Real.exp (-lam1 * |x| - lam2 * x ^ 2)) ∘ fun x : ℝ ↦ -x) =
          fun x : ℝ ↦ Real.exp (-lam1 * |x| - lam2 * x ^ 2) := by ext x; simp [abs_neg]
    rw [hcomp, neg_preimage, neg_Iic, neg_zero]
    rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact hint_Iic.union hint_Ioi

/-- **Lemma 1** (`lemma:normalizing_constant`, integral evaluation): for `0 < lam1` and
`0 < lam2`,
$\int_{-\infty}^{\infty} \exp(-\lambda_1 |x| - \lambda_2 x^2)\,dx = C(\lambda_1, \lambda_2)^{-1}$.
-/
theorem integral_exp_neg_elasticNet1D {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    ∫ x : ℝ, Real.exp (-lam1 * |x| - lam2 * x ^ 2) = (elasticNetNormConst lam1 lam2)⁻¹ := by
  have heq : (fun x : ℝ ↦ Real.exp (-lam1 * |x| - lam2 * x ^ 2)) =
      fun x : ℝ ↦ Real.exp (-lam1 * |x| - lam2 * |x| ^ 2) := by ext x; rw [sq_abs]
  rw [heq, integral_comp_abs (f := fun t : ℝ ↦ Real.exp (-lam1 * t - lam2 * t ^ 2)),
    (integrableOn_and_integral_Ioi_exp_neg_elasticNet1D hlam1 hlam2).2, elasticNetNormConst_def]
  have hsqrt : 0 < Real.sqrt lam2 := Real.sqrt_pos.mpr hlam2
  have hgamma : 0 < Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)) :=
    Real.upperIncompleteGamma_pos_of_pos_right (by positivity)
  rw [mul_inv, mul_inv, inv_inv, Real.exp_neg, inv_inv]
  field_simp [hsqrt.ne', hgamma.ne']

/-- Integrability of `elasticNetPrior1D lam1 lam2` on `ℝ` for `0 < lam1` and `0 < lam2`. -/
theorem integrable_elasticNetPrior1D {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    Integrable (elasticNetPrior1D lam1 lam2) :=
  (integrable_exp_neg_elasticNet1D hlam1 hlam2).const_mul _

/-- **Lemma 1** (`lemma:normalizing_constant`, unit 1D integral): for `0 < lam1` and `0 < lam2`,
$\int_{-\infty}^{\infty} \pi(\theta_j \mid \lambda_1, \lambda_2)\,d\theta_j = 1$. -/
theorem integral_elasticNetPrior1D_eq_one {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    ∫ x : ℝ, elasticNetPrior1D lam1 lam2 x = 1 := by
  simp_rw [elasticNetPrior1D_def]
  rw [integral_const_mul, integral_exp_neg_elasticNet1D hlam1 hlam2,
    mul_inv_cancel₀ (elasticNetNormConst_pos hlam1 hlam2).ne']

/-- Integrability of `elasticNetPrior lam1 lam2` on `Fin p → ℝ` for `0 < lam1` and `0 < lam2`. -/
theorem integrable_elasticNetPrior {p : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    Integrable (elasticNetPrior (p := p) lam1 lam2) := by
  rw [funext (elasticNetPrior_eq_prod lam1 lam2)]
  exact Integrable.fintype_prod fun _ : Fin p ↦ integrable_elasticNetPrior1D hlam1 hlam2

/-- **Lemma 1** (`lemma:normalizing_constant`, unit joint prior integral): for `0 < lam1` and
`0 < lam2`, $\int_{\mathbb{R}^p} \pi(\theta \mid \lambda_1, \lambda_2)\,d\theta = 1$. -/
theorem integral_elasticNetPrior_eq_one {p : ℕ} {lam1 lam2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    ∫ θ : Fin p → ℝ, elasticNetPrior lam1 lam2 θ = 1 := by
  simp_rw [elasticNetPrior_eq_prod lam1 lam2]
  rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin p ↦ elasticNetPrior1D lam1 lam2)]
  simp [integral_elasticNetPrior1D_eq_one hlam1 hlam2]

/-- The unnormalized elastic-net ERGM posterior density
$\tilde{\pi}(\theta \mid y, \lambda_1, \lambda_2) =
\pi(y \mid \theta)\pi(\theta \mid \lambda_1, \lambda_2)$. -/
def ergmUnnormPosterior {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) (θ : Fin p → ℝ) : ℝ :=
  ergmProb s θ y * elasticNetPrior lam1 lam2 θ

theorem ergmUnnormPosterior_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) (θ : Fin p → ℝ) :
    ergmUnnormPosterior s y lam1 lam2 θ = ergmProb s θ y * elasticNetPrior lam1 lam2 θ := rfl

/-- Positivity of `ergmUnnormPosterior` for `0 < lam1` and `0 < lam2`. -/
theorem ergmUnnormPosterior_pos {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (θ : Fin p → ℝ) : 0 < ergmUnnormPosterior s y lam1 lam2 θ :=
  mul_pos (ergmProb_pos s θ y) (elasticNetPrior_pos hlam1 hlam2 θ)

/-- Pointwise bound `ergmUnnormPosterior s y lam1 lam2 θ ≤ elasticNetPrior lam1 lam2 θ`. -/
theorem ergmUnnormPosterior_le_prior {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (θ : Fin p → ℝ) : ergmUnnormPosterior s y lam1 lam2 θ ≤ elasticNetPrior lam1 lam2 θ :=
  mul_le_of_le_one_left (elasticNetPrior_pos hlam1 hlam2 θ).le (ergmProb_le_one s θ y)

/-- **Theorem 5** (`thm:posterior-propriety`, integrability): for `0 < lam1` and `0 < lam2`,
the unnormalized posterior density is Lebesgue integrable on `Fin p → ℝ`. -/
theorem integrable_ergmUnnormPosterior {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    Integrable (ergmUnnormPosterior s y lam1 lam2) := by
  refine (integrable_elasticNetPrior hlam1 hlam2).mono'
    ((continuous_ergmProb s y).mul (continuous_elasticNetPrior lam1 lam2)).aestronglyMeasurable ?_
  filter_upwards with θ
  rw [Real.norm_of_nonneg (ergmUnnormPosterior_pos s y hlam1 hlam2 θ).le]
  exact ergmUnnormPosterior_le_prior s y hlam1 hlam2 θ

/-- The marginal likelihood
$\pi(y \mid \lambda_1, \lambda_2) = \int \tilde{\pi}(\theta)\,d\theta$. -/
def ergmMarginalLik {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) : ℝ :=
  ∫ θ : Fin p → ℝ, ergmUnnormPosterior s y lam1 lam2 θ

theorem ergmMarginalLik_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) :
    ergmMarginalLik s y lam1 lam2 = ∫ θ : Fin p → ℝ, ergmUnnormPosterior s y lam1 lam2 θ := rfl

/-- **Theorem 5** (`thm:posterior-propriety`, strict positivity):
`0 < ergmMarginalLik s y lam1 lam2`. -/
theorem ergmMarginalLik_pos {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    0 < ergmMarginalLik s y lam1 lam2 := by
  rw [ergmMarginalLik_def,
    integral_pos_iff_support_of_nonneg (fun θ ↦ (ergmUnnormPosterior_pos s y hlam1 hlam2 θ).le)
      (integrable_ergmUnnormPosterior s y hlam1 hlam2)]
  have hsupp : Function.support (ergmUnnormPosterior s y lam1 lam2) = Set.univ := by
    ext θ; simp [(ergmUnnormPosterior_pos s y hlam1 hlam2 θ).ne']
  rw [hsupp, pos_iff_ne_zero]; intro h0
  have huniv : (volume : Measure (Fin p → ℝ)) (Set.pi Set.univ fun _ ↦ Set.univ) = 0 := by
    have hpi : (Set.pi Set.univ fun _ : Fin p ↦ (Set.univ : Set ℝ)) = Set.univ := by ext; simp
    rw [hpi, h0]
  rw [MeasureTheory.volume_pi_pi] at huniv
  exact Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ by simp) huniv

/-- **Theorem 5** (`thm:posterior-propriety`, upper bound): `ergmMarginalLik s y lam1 lam2 ≤ 1`. -/
theorem ergmMarginalLik_le_one {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    ergmMarginalLik s y lam1 lam2 ≤ 1 := by
  rw [ergmMarginalLik_def, ← integral_elasticNetPrior_eq_one (p := p) hlam1 hlam2]
  exact integral_mono (integrable_ergmUnnormPosterior s y hlam1 hlam2)
    (integrable_elasticNetPrior hlam1 hlam2) (ergmUnnormPosterior_le_prior s y hlam1 hlam2)

/-- The normalized elastic-net ERGM posterior density
$\pi(\theta \mid y, \lambda_1, \lambda_2) =
\tilde{\pi}(\theta) / \pi(y \mid \lambda_1, \lambda_2)$. -/
def ergmPosteriorDensity {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) (θ : Fin p → ℝ) : ℝ :=
  ergmUnnormPosterior s y lam1 lam2 θ / ergmMarginalLik s y lam1 lam2

theorem ergmPosteriorDensity_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) (θ : Fin p → ℝ) :
    ergmPosteriorDensity s y lam1 lam2 θ =
      ergmUnnormPosterior s y lam1 lam2 θ / ergmMarginalLik s y lam1 lam2 := rfl

/-- Positivity of `ergmPosteriorDensity` for `0 < lam1` and `0 < lam2`. -/
theorem ergmPosteriorDensity_pos {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (θ : Fin p → ℝ) : 0 < ergmPosteriorDensity s y lam1 lam2 θ :=
  div_pos (ergmUnnormPosterior_pos s y hlam1 hlam2 θ) (ergmMarginalLik_pos s y hlam1 hlam2)

/-- Integrability of `ergmPosteriorDensity` for `0 < lam1` and `0 < lam2`. -/
theorem integrable_ergmPosteriorDensity {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    Integrable (ergmPosteriorDensity s y lam1 lam2) :=
  (integrable_ergmUnnormPosterior s y hlam1 hlam2).div_const _

/-- **Theorem 5** (`thm:posterior-propriety`, unit posterior integral):
$\int_{\mathbb{R}^p} \pi(\theta \mid y, \lambda_1, \lambda_2)\,d\theta = 1$. -/
theorem integral_ergmPosteriorDensity_eq_one {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    ∫ θ : Fin p → ℝ, ergmPosteriorDensity s y lam1 lam2 θ = 1 := by
  simp_rw [ergmPosteriorDensity_def]
  rw [integral_div, ← ergmMarginalLik_def, div_self (ergmMarginalLik_pos s y hlam1 hlam2).ne']

/-- The elastic-net ERGM posterior measure on `Fin p → ℝ`. -/
def ergmPosteriorMeasure {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) : Measure (Fin p → ℝ) :=
  ProbabilityTheory.normalizedDensityMeasure volume
    (fun θ ↦ ENNReal.ofReal (ergmUnnormPosterior s y lam1 lam2 θ))

theorem ergmPosteriorMeasure_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) :
    ergmPosteriorMeasure s y lam1 lam2 =
      ProbabilityTheory.normalizedDensityMeasure volume
        (fun θ ↦ ENNReal.ofReal (ergmUnnormPosterior s y lam1 lam2 θ)) := rfl

private lemma lintegral_ofReal_ergmUnnormPosterior {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {p : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    (∫⁻ θ : Fin p → ℝ, ENNReal.ofReal (ergmUnnormPosterior s y lam1 lam2 θ)) =
      ENNReal.ofReal (ergmMarginalLik s y lam1 lam2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_ergmUnnormPosterior s y hlam1 hlam2)
    (Eventually.of_forall fun θ ↦ (ergmUnnormPosterior_pos s y hlam1 hlam2 θ).le),
    ergmMarginalLik_def]

/-- **Theorem 5** (`thm:posterior-propriety`, measure propriety): for `0 < lam1` and
`0 < lam2`, `ergmPosteriorMeasure s y lam1 lam2` is a probability measure on `Fin p → ℝ`. -/
theorem isProbabilityMeasure_ergmPosteriorMeasure {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {p : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    IsProbabilityMeasure (ergmPosteriorMeasure s y lam1 lam2) := by
  rw [ergmPosteriorMeasure_def]
  refine ProbabilityTheory.isProbabilityMeasure_normalizedDensityMeasure ?_ ?_ <;>
    rw [lintegral_ofReal_ergmUnnormPosterior s y hlam1 hlam2]
  · exact ENNReal.ofReal_pos.mpr (ergmMarginalLik_pos s y hlam1 hlam2)
  · exact ENNReal.ofReal_ne_top

/-- Exact identification of `ergmPosteriorMeasure` with `volume.withDensity` of
`ergmPosteriorDensity`. -/
theorem ergmPosteriorMeasure_eq_withDensity {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {p : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    ergmPosteriorMeasure s y lam1 lam2 =
      volume.withDensity (fun θ ↦ ENNReal.ofReal (ergmPosteriorDensity s y lam1 lam2 θ)) := by
  have hm_pos := ergmMarginalLik_pos s y hlam1 hlam2
  have hmeas : Measurable (fun θ ↦ ENNReal.ofReal (ergmUnnormPosterior s y lam1 lam2 θ)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_ergmProb s y).mul (continuous_elasticNetPrior lam1 lam2)).measurable
  rw [ergmPosteriorMeasure_def, ProbabilityTheory.normalizedDensityMeasure_def,
    lintegral_ofReal_ergmUnnormPosterior s y hlam1 hlam2,
    ← ENNReal.ofReal_inv_of_pos hm_pos, ← withDensity_smul _ hmeas]
  refine withDensity_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only; rw [Pi.smul_apply, smul_eq_mul, ergmPosteriorDensity_def, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le)]

/-- Exact multiplicative relationship between `ergmPosteriorDensity` and the exponential of the
elastic-net penalized ERGM log-likelihood. -/
theorem ergmPosteriorDensity_eq_const_mul_exp {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {p : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) (θ : Fin p → ℝ) :
    ergmPosteriorDensity s y lam1 lam2 θ =
      ((elasticNetNormConst lam1 lam2) ^ p / ergmMarginalLik s y lam1 lam2) *
        Real.exp (ergmLogLik s y θ - elasticNetPenalty lam1 lam2 θ) := by
  rw [ergmPosteriorDensity_def, ergmUnnormPosterior_def, ergmProb_def, elasticNetPrior_def,
    ergmLogLik_def]
  have hexp : Real.exp (dotProduct θ (s y)) / ergmPartition s θ *
      Real.exp (-elasticNetPenalty lam1 lam2 θ) =
      Real.exp (dotProduct θ (s y) - Real.log (ergmPartition s θ) -
        elasticNetPenalty lam1 lam2 θ) := by
    conv_lhs => rw [← Real.exp_log (ergmPartition_pos s θ)]
    rw [← Real.exp_sub, ← Real.exp_add, sub_eq_add_neg, sub_eq_add_neg, add_assoc]
  rw [← hexp]; ring

/-- **Theorem 1** (`thm:map-equivalence`, MAP equivalence): for `0 < lam1` and `0 < lam2`, `θhat`
maximizes `ergmPosteriorDensity s y lam1 lam2` iff it maximizes the penalized log-likelihood. -/
theorem isMaxOn_ergmPosteriorDensity_iff {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {p : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (θhat : Fin p → ℝ) :
    IsMaxOn (ergmPosteriorDensity s y lam1 lam2) Set.univ θhat ↔
      IsMaxOn (fun θ ↦ ergmLogLik s y θ - elasticNetPenalty lam1 lam2 θ) Set.univ θhat := by
  have hC : 0 < (elasticNetNormConst lam1 lam2) ^ p / ergmMarginalLik s y lam1 lam2 :=
    div_pos (pow_pos (elasticNetNormConst_pos hlam1 hlam2) p) (ergmMarginalLik_pos s y hlam1 hlam2)
  simp_rw [isMaxOn_iff, Set.mem_univ, forall_true_left,
    ergmPosteriorDensity_eq_const_mul_exp s y lam1 lam2]
  exact forall_congr' fun θ ↦ by rw [mul_le_mul_iff_right₀ hC, Real.exp_le_exp]

/-- Midpoint `2 * lam2`-strong convexity of the negative log-posterior objective
$\theta \mapsto \log z(\theta) - \theta^\top s(y) + P(\theta)$ for `0 ≤ lam1`. -/
theorem ergmNegLogPost_midpoint_le {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 : ℝ} (hlam1 : 0 ≤ lam1) (lam2 : ℝ) (θ₁ θ₂ : Fin p → ℝ) :
    (Real.log (ergmPartition s ((1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂)) -
        dotProduct ((1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂) (s y) +
        elasticNetPenalty lam1 lam2 ((1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂)) ≤
      (1 / 2 : ℝ) * (Real.log (ergmPartition s θ₁) - dotProduct θ₁ (s y) +
          elasticNetPenalty lam1 lam2 θ₁) +
        (1 / 2 : ℝ) * (Real.log (ergmPartition s θ₂) - dotProduct θ₂ (s y) +
          elasticNetPenalty lam1 lam2 θ₂) -
        (lam2 / 4) * ∑ j : Fin p, (θ₁ j - θ₂ j) ^ 2 := by
  have hlog := (convexOn_log_ergmPartition s).2 (Set.mem_univ θ₁) (Set.mem_univ θ₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlog
  have hlin := dotProduct_linear_comb (1 / 2) (1 / 2) θ₁ θ₂ (s y)
  have hpen := elasticNetPenalty_midpoint_le hlam1 lam2 θ₁ θ₂
  linarith

/-- Existence and uniqueness of the global minimizer of the negative log-posterior objective
$\theta \mapsto \log z(\theta) - \theta^\top s(y) + P(\theta)$ for `0 ≤ lam1` and `0 < lam2`. -/
theorem existsUnique_ergmNegLogPost_min {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2) :
    ∃! θhat : Fin p → ℝ,
      IsMinOn (fun θ ↦ Real.log (ergmPartition s θ) - dotProduct θ (s y) +
        elasticNetPenalty lam1 lam2 θ) Set.univ θhat := by
  let φ : (Fin p → ℝ) → ℝ := fun θ ↦
    Real.log (ergmPartition s θ) - dotProduct θ (s y) + elasticNetPenalty lam1 lam2 θ
  have hconv : ConvexOn ℝ Set.univ φ := ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ by
    have h1 := (convexOn_log_ergmPartition s).2 (Set.mem_univ θ₁) (Set.mem_univ θ₂) ha hb hab
    have h2 := dotProduct_linear_comb a b θ₁ θ₂ (s y)
    have h3 := (convexOn_elasticNetPenalty hlam1 hlam2.le).2 (Set.mem_univ θ₁) (Set.mem_univ θ₂)
      ha hb hab
    simp only [φ, smul_eq_mul] at h1 h3 ⊢; linarith⟩
  have hint_exp : Integrable (fun θ : Fin p → ℝ ↦ Real.exp (-φ θ)) := by
    refine (Integrable.fintype_prod fun _ : Fin p ↦ integrable_exp_neg_mul_sq hlam2).mono'
      (Real.continuous_exp.measurable.comp (((continuous_log_ergmPartition s).sub
        (continuous_dotProduct_right (s y))).add
          (continuous_elasticNetPenalty lam1 lam2)).neg.measurable).aestronglyMeasurable ?_
    filter_upwards with θ
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp_eq : Real.exp (-φ θ) =
        ergmProb s θ y * Real.exp (-elasticNetPenalty lam1 lam2 θ) := by
      dsimp only [φ]; rw [ergmProb_def]
      conv_rhs => rw [← Real.exp_log (ergmPartition_pos s θ)]
      rw [← Real.exp_sub, ← Real.exp_add]; congr 1; ring
    have hpen_le : Real.exp (-elasticNetPenalty lam1 lam2 θ) ≤
        ∏ j : Fin p, Real.exp (-lam2 * (θ j) ^ 2) := by
      rw [← Real.exp_sum, elasticNetPenalty_def]; refine Real.exp_le_exp.mpr ?_
      have h1 : 0 ≤ lam1 * ∑ j : Fin p, |θ j| :=
        mul_nonneg hlam1 (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
      have h2 : ∑ j : Fin p, -lam2 * (θ j) ^ 2 = -(lam2 * ∑ j : Fin p, (θ j) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ neg_mul _ _
      linarith
    rw [hexp_eq]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (ergmProb_le_one s θ y)).trans hpen_le
  obtain ⟨θhat, hmin⟩ := hconv.exists_isMinOn_of_integrable_exp_neg volume hint_exp
  refine ⟨θhat, hmin, fun θ' hmin' ↦ ?_⟩
  ext j; by_contra hne
  have hsq_pos : 0 < ∑ k : Fin p, (θhat k - θ' k) ^ 2 := Finset.sum_pos' (fun k _ ↦ sq_nonneg _)
    ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))⟩
  have hmid := ergmNegLogPost_midpoint_le s y hlam1 lam2 θhat θ'
  have hle1 : φ θhat ≤ φ ((1 / 2 : ℝ) • θhat + (1 / 2 : ℝ) • θ') := hmin (Set.mem_univ _)
  have hle2 : φ θ' ≤ φ ((1 / 2 : ℝ) • θhat + (1 / 2 : ℝ) • θ') := hmin' (Set.mem_univ _)
  have hdrop : 0 < (lam2 / 4) * ∑ k : Fin p, (θhat k - θ' k) ^ 2 := by positivity
  dsimp only [φ] at hle1 hle2; linarith

/-- Existence and uniqueness of the elastic-net penalized full-likelihood ERGM estimator
$\widehat{\theta}_{\mathrm{EN}}$ (eq. (4) & Theorem 1) for `0 ≤ lam1` and `0 < lam2`. -/
theorem existsUnique_ergmPenalizedLogLik_max {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2) :
    ∃! θhat : Fin p → ℝ,
      IsMaxOn (fun θ ↦ ergmLogLik s y θ - elasticNetPenalty lam1 lam2 θ) Set.univ θhat := by
  rw [show (fun θ ↦ ergmLogLik s y θ - elasticNetPenalty lam1 lam2 θ) =
      fun θ ↦ -(Real.log (ergmPartition s θ) - dotProduct θ (s y) +
        elasticNetPenalty lam1 lam2 θ) from by ext θ; rw [ergmLogLik_def]; ring]
  obtain ⟨θhat, hmin, huniq⟩ := existsUnique_ergmNegLogPost_min s y hlam1 hlam2
  exact ⟨θhat, fun θ hθ ↦ neg_le_neg (hmin hθ),
    fun θ' hmax' ↦ huniq θ' fun θ hθ ↦ neg_le_neg_iff.mp (hmax' hθ)⟩

/-- **Theorem 1** (`thm:map-equivalence`, existence and uniqueness of MAP estimator): for
`0 < lam1` and `0 < lam2`, there exists a unique global maximizer $\widehat{\theta}_{\mathrm{MAP}}$
of `ergmPosteriorDensity s y lam1 lam2` on `ℝ^p`. -/
theorem existsUnique_ergmMAP {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    ∃! θhat : Fin p → ℝ, IsMaxOn (ergmPosteriorDensity s y lam1 lam2) Set.univ θhat := by
  simp_rw [isMaxOn_ergmPosteriorDensity_iff s y hlam1 hlam2]
  exact existsUnique_ergmPenalizedLogLik_max s y hlam1.le hlam2

end ElasticNetAndPosterior

end Papers.arxiv_2608_25280

end
