module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Mehta, Sean Meyn, "Optimistic
   Training and Convergence of Q-Learning -- Extended Version", arXiv:2602.06146 (v1),
   https://arxiv.org/abs/2602.06146. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.BellmanDuality
public import PaperLib.Probability.MarkovChain.FundamentalMatrix
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Core Definitions for Optimistic Training and Convergence of Q-Learning

Shared definitions and foundational Markov-chain lemmas for the Lean 4 formalization of
Prashant Mehta and Sean Meyn, *Optimistic Training and Convergence of Q-Learning -- Extended
Version* (`arXiv:2602.06146v1`), stated over canonical `Mathlib` and `PaperLib` carriers
(`EuclideanSpace ℝ (Fin d)`, `ProbabilityTheory.IsMDPTransitionKernel`,
`ProbabilityTheory.IsStochasticMatrix`, `ProbabilityTheory.mdpPolicyTransitionMatrix`,
`Matrix.IsUnichain`, and `ProbabilityTheory.IsRobbinsMonroStepSize`).

## Main declarations

* `Papers.arxiv_2602_06146.linearQ`, `Papers.arxiv_2602_06146.minQ`,
  `Papers.arxiv_2602_06146.IsGreedyPolicy`, `Papers.arxiv_2602_06146.greedyPolicyChoice`,
  `Papers.arxiv_2602_06146.policyContinuityRegion`: linear $Q$-function class, greedy policies,
  and open region of policy continuity.
* `Papers.arxiv_2602_06146.obliviousPolicyMatrix`,
  `Papers.arxiv_2602_06146.jointTransitionMatrix`,
  `Papers.arxiv_2602_06146.jointStationaryOfState`,
  `Papers.arxiv_2602_06146.IsAperiodicUnichain`,
  `Papers.arxiv_2602_06146.unichainStationaryVec`: finite-state MDP joint chains, closed-class
  aperiodic unichains, and shifted-inverse stationary distribution formulas.
* `Papers.arxiv_2602_06146.tamedInvTemp`, `Papers.arxiv_2602_06146.tamedGibbsCore`,
  `Papers.arxiv_2602_06146.tamedGibbsPolicy`, `Papers.arxiv_2602_06146.tamedStateMatrix`,
  `Papers.arxiv_2602_06146.tamedJointMatrix`, `Papers.arxiv_2602_06146.tamedStateStationary`,
  `Papers.arxiv_2602_06146.tamedJointStationary`: $(\varepsilon, \kappa)$-tamed Gibbs policy,
  induced unichain Markov chains, and uniform Doeblin minorization lower bounds.
* `Papers.arxiv_2602_06146.autocorrelationMatrix`,
  `Papers.arxiv_2602_06146.bellmanResidual`, `Papers.arxiv_2602_06146.pbeMeanFlow`,
  `Papers.arxiv_2602_06146.pbePolicyJacobian`, `Papers.arxiv_2602_06146.msbeElig`,
  `Papers.arxiv_2602_06146.msbeMeanFlow`, `Papers.arxiv_2602_06146.msbeLoss`,
  `Papers.arxiv_2602_06146.tamedPbeMeanFlow`, `Papers.arxiv_2602_06146.tamedMsbeMeanFlow`,
  `Papers.arxiv_2602_06146.tamedMsbeLoss`: PBE and MSBE mean-flow vector fields, Jacobians,
  and MSBE objective.
* `Papers.arxiv_2602_06146.IsTamedQLearningProcess`: filtered Markovian Q-learning stochastic
  approximation process with controlled transitions and tamed Gibbs training policy.

## Source correspondence

Corresponds to Section 1 (`\label{s:intro}`, equations `\eqref{e:BE}`, `\eqref{e:fee_theta}`,
`\eqref{e:barfQ}`, `\eqref{e:PBEelig}`, `\eqref{e:MSBEelig}`, `\eqref{e:MSBE_loss}`,
`\eqref{e:Qgen}`, `\eqref{e:RandTraining}`, `\eqref{e:epsyGreedySoftGibbTamed}`,
`\eqref{e:tamedGibbs}`, `\eqref{e:Sunique}`, `\eqref{e:Pu}`) and Section 2.3
(`\eqref{e:AutocorrEXP}`) of `WhyQ_Feb5_arxiv.tex`
(`arXiv:2602.06146v1`).

## Formalization Notes

None in this core definitions module. (In the notation list of `arXiv:2602.06146v1`, the displayed
condition for the region of policy continuity uses the greedy policy at the evaluated parameter;
see `README.md#formalization-notes` for verified theorem-level discrepancies.)
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2602_06146

/-! ### 1. Linear Function Class, Greedy Policies, and Region of Policy Continuity -/

section LinearFunctionClass

variable {S A : Type*} {d : ℕ}

/-- Linearly parameterized $Q$-function $Q^\theta(x, u) = \langle \theta, \psi(x, u) \rangle$
for parameter $\theta \in \mathbb{R}^d$ and feature map $\psi : S \times A \to \mathbb{R}^d$. -/
noncomputable def linearQ (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) : ℝ :=
  ⟪θ, ψ (x, u)⟫_ℝ

/-- Definitional formula for `linearQ`. -/
lemma linearQ_def (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) :
    linearQ ψ θ x u = ⟪θ, ψ (x, u)⟫_ℝ :=
  rfl

/-- Evaluation of `linearQ` at parameter zero. -/
@[simp]
lemma linearQ_zero (ψ : S × A → EuclideanSpace ℝ (Fin d)) (x : S) (u : A) :
    linearQ ψ 0 x u = 0 := by
  simp [linearQ_def]

/-- Additivity of `linearQ` in the parameter $\theta$. -/
lemma linearQ_add (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) :
    linearQ ψ (θ₁ + θ₂) x u = linearQ ψ θ₁ x u + linearQ ψ θ₂ x u := by
  simp [linearQ_def, inner_add_left]

/-- Scalar homogeneity of `linearQ` in the parameter $\theta$. -/
lemma linearQ_smul (ψ : S × A → EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) :
    linearQ ψ (r • θ) x u = r * linearQ ψ θ x u := by
  simp [linearQ_def, real_inner_smul_left]

/-- Pointwise minimum over actions $\underline{Q}^\theta(x) = \min_{u \in A} Q^\theta(x, u)$ on a
nonempty finite action space $A$. -/
noncomputable def minQ [Fintype A] [Nonempty A] (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : S) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun u ↦ linearQ ψ θ x u)

/-- Definitional formula for `minQ`. -/
lemma minQ_def [Fintype A] [Nonempty A] (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : S) :
    minQ ψ θ x = Finset.univ.inf' Finset.univ_nonempty (fun u ↦ linearQ ψ θ x u) :=
  rfl

/-- `minQ ψ θ x` is a lower bound for `linearQ ψ θ x u` across all actions `u`. -/
lemma minQ_le [Fintype A] [Nonempty A] (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) :
    minQ ψ θ x ≤ linearQ ψ θ x u :=
  Finset.inf'_le _ (Finset.mem_univ u)

/-- Characterization of upper bounds on `minQ`: `c ≤ minQ ψ θ x` iff `c ≤ linearQ ψ θ x u`
for every action `u`. -/
lemma le_minQ_iff [Fintype A] [Nonempty A] (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : S) (c : ℝ) :
    c ≤ minQ ψ θ x ↔ ∀ u : A, c ≤ linearQ ψ θ x u := by
  simp [minQ_def, Finset.le_inf'_iff]

/-- Evaluation of `minQ` at parameter zero. -/
@[simp]
lemma minQ_zero [Fintype A] [Nonempty A] (ψ : S × A → EuclideanSpace ℝ (Fin d)) (x : S) :
    minQ ψ 0 x = 0 := by
  apply le_antisymm
  · obtain ⟨u⟩ := ‹Nonempty A›
    simpa using minQ_le ψ 0 x u
  · rw [le_minQ_iff]
    intro u; simp

/-- Positive homogeneity of `minQ` in the parameter $\theta$. -/
lemma minQ_smul_of_nonneg [Fintype A] [Nonempty A] (ψ : S × A → EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 ≤ r) (θ : EuclideanSpace ℝ (Fin d)) (x : S) :
    minQ ψ (r • θ) x = r * minQ ψ θ x := by
  apply le_antisymm
  · obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun u : A ↦ linearQ ψ θ x u)
    calc minQ ψ (r • θ) x ≤ linearQ ψ (r • θ) x u := minQ_le ψ (r • θ) x u
      _ = r * linearQ ψ θ x u := linearQ_smul ψ r θ x u
      _ = r * minQ ψ θ x := by rw [← hu, minQ_def]
  · rw [le_minQ_iff]
    intro u
    rw [linearQ_smul]
    exact mul_le_mul_of_nonneg_left (minQ_le ψ θ x u) hr

/-- Lipschitz continuity of `minQ ψ · x` in the parameter $\theta$. -/
lemma abs_minQ_sub_minQ_le [Fintype A] [Nonempty A] (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (x : S) :
    |minQ ψ θ₁ x - minQ ψ θ₂ x| ≤
      (Finset.univ.sup' Finset.univ_nonempty (fun u : A ↦ ‖ψ (x, u)‖)) * ‖θ₁ - θ₂‖ := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun u : A ↦ ‖ψ (x, u)‖)
  have hbound : ∀ (a b : EuclideanSpace ℝ (Fin d)),
      minQ ψ a x - minQ ψ b x ≤ M * ‖a - b‖ := by
    intro a b
    obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun u : A ↦ linearQ ψ b x u)
    have h1 : minQ ψ a x ≤ linearQ ψ a x u := minQ_le ψ a x u
    have h2 : minQ ψ b x = linearQ ψ b x u := hu
    have h3 : linearQ ψ a x u - linearQ ψ b x u ≤ ‖ψ (x, u)‖ * ‖a - b‖ := by
      rw [linearQ_def, linearQ_def, ← inner_sub_left]
      calc ⟪a - b, ψ (x, u)⟫_ℝ ≤ |⟪a - b, ψ (x, u)⟫_ℝ| := le_abs_self _
        _ ≤ ‖a - b‖ * ‖ψ (x, u)‖ := abs_real_inner_le_norm _ _
        _ = ‖ψ (x, u)‖ * ‖a - b‖ := mul_comm _ _
    have h4 : ‖ψ (x, u)‖ ≤ M := Finset.le_sup' (fun v : A ↦ ‖ψ (x, v)‖) (Finset.mem_univ u)
    calc minQ ψ a x - minQ ψ b x ≤ linearQ ψ a x u - linearQ ψ b x u := by linarith
      _ ≤ ‖ψ (x, u)‖ * ‖a - b‖ := h3
      _ ≤ M * ‖a - b‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
  rw [abs_le]
  refine ⟨?_, hbound θ₁ θ₂⟩
  have hsym := hbound θ₂ θ₁
  rw [norm_sub_rev] at hsym
  linarith

/-- Continuity of `θ ↦ minQ ψ θ x`. -/
lemma continuous_minQ [Fintype A] [Nonempty A] (ψ : S × A → EuclideanSpace ℝ (Fin d)) (x : S) :
    Continuous (fun θ ↦ minQ ψ θ x) := by
  rw [Metric.continuous_iff]
  intro θ ε hε
  set M := Finset.univ.sup' Finset.univ_nonempty (fun u : A ↦ ‖ψ (x, u)‖)
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (Finset.le_sup' (fun u : A ↦ ‖ψ (x, u)‖)
    (Finset.mem_univ (Classical.arbitrary A)))
  refine ⟨ε / (M + 1), by positivity, fun θ' hθ' ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hθ'
  calc |minQ ψ θ' x - minQ ψ θ x| ≤ M * ‖θ' - θ‖ := abs_minQ_sub_minQ_le ψ θ' θ x
    _ ≤ (M + 1) * ‖θ' - θ‖ := by nlinarith [norm_nonneg (θ' - θ)]
    _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hθ' (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- A deterministic policy $\phi : S \to A$ is $Q^\theta$-greedy if
$Q^\theta(x, \phi(x)) = \underline{Q}^\theta(x)$ for every state $x \in S$. -/
def IsGreedyPolicy [Fintype A] [Nonempty A] (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (φ : S → A) : Prop :=
  ∀ x : S, linearQ ψ θ x (φ x) = minQ ψ θ x

/-- Characterization of `IsGreedyPolicy`. -/
@[simp]
lemma isGreedyPolicy_iff [Fintype A] [Nonempty A] (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (φ : S → A) :
    IsGreedyPolicy ψ θ φ ↔ ∀ x : S, linearQ ψ θ x (φ x) = minQ ψ θ x :=
  Iff.rfl

/-- Equivalent optimality characterization of `IsGreedyPolicy`. -/
lemma isGreedyPolicy_iff_le [Fintype A] [Nonempty A] (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (φ : S → A) :
    IsGreedyPolicy ψ θ φ ↔ ∀ x u, linearQ ψ θ x (φ x) ≤ linearQ ψ θ x u := by
  constructor
  · intro hφ x u; rw [hφ x]; exact minQ_le ψ θ x u
  · intro hφ x
    exact le_antisymm ((le_minQ_iff ψ θ x _).mpr (hφ x)) (minQ_le ψ θ x (φ x))

/-- Canonical tie-breaking greedy policy selector $\phi^\theta : S \to A$ on a nonempty finite
action space. -/
noncomputable def greedyPolicyChoice [Fintype A] [Nonempty A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (x : S) : A :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun u : A ↦ linearQ ψ θ x u)).choose

/-- `greedyPolicyChoice ψ θ` is a $Q^\theta$-greedy policy. -/
lemma isGreedyPolicy_greedyPolicyChoice [Fintype A] [Nonempty A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    IsGreedyPolicy ψ θ (greedyPolicyChoice ψ θ) := fun x ↦
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun u : A ↦ linearQ ψ θ x u)).choose_spec.2.symm

/-- Region of policy continuity $\mathcal{C}^\Theta$: the set of parameters $\theta$ for which
$Q^\theta(x, \cdot)$ admits a unique minimizer at every state $x \in S$. -/
def policyContinuityRegion (ψ : S × A → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {θ | ∀ x : S, ∃ u₀ : A, ∀ u : A, u ≠ u₀ → linearQ ψ θ x u₀ < linearQ ψ θ x u}

/-- Characterization of membership in `policyContinuityRegion`. -/
lemma mem_policyContinuityRegion_iff (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    θ ∈ policyContinuityRegion ψ ↔
      ∀ x : S, ∃ u₀ : A, ∀ u : A, u ≠ u₀ → linearQ ψ θ x u₀ < linearQ ψ θ x u :=
  Iff.rfl

/-- At a parameter $\theta \in \mathcal{C}^\Theta$, any $Q^\theta$-greedy policy $\phi$ satisfies
the strict inequality $Q^\theta(x, \phi(x)) < Q^\theta(x, u)$ for all $u \neq \phi(x)$, and is
therefore uniquely determined. -/
lemma IsGreedyPolicy.strict_lt_of_mem_policyContinuityRegion [Fintype A] [Nonempty A]
    {ψ : S × A → EuclideanSpace ℝ (Fin d)} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ policyContinuityRegion ψ) {φ : S → A} (hφ : IsGreedyPolicy ψ θ φ)
    (x : S) {u : A} (hu : u ≠ φ x) :
    linearQ ψ θ x (φ x) < linearQ ψ θ x u := by
  obtain ⟨u₀, hu₀⟩ := hθ x
  have hEq : φ x = u₀ := by
    by_contra hne
    have hlt := hu₀ (φ x) hne
    have hle := minQ_le ψ θ x u₀
    rw [← hφ x] at hle
    linarith
  rw [hEq] at hu ⊢
  exact hu₀ u hu

/-- Uniqueness of the greedy policy on `policyContinuityRegion`. -/
lemma eq_of_isGreedyPolicy_of_mem_policyContinuityRegion [Fintype A] [Nonempty A]
    {ψ : S × A → EuclideanSpace ℝ (Fin d)} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ policyContinuityRegion ψ) {φ₁ φ₂ : S → A}
    (h₁ : IsGreedyPolicy ψ θ φ₁) (h₂ : IsGreedyPolicy ψ θ φ₂) :
    φ₁ = φ₂ := by
  funext x
  by_contra hne
  have hlt := h₁.strict_lt_of_mem_policyContinuityRegion hθ x (Ne.symm hne)
  rw [h₁ x, h₂ x] at hlt
  exact lt_irrefl _ hlt

/-- On finite state and action spaces, any greedy policy $\phi^\theta$ at $\theta \in
\mathcal{C}^\Theta$ remains the unique greedy policy on a closed ball around $\theta$ with a
uniform positive action gap. -/
lemma exists_ball_strict_gap_of_mem_policyContinuityRegion [Finite S] [Fintype A] [Nonempty A]
    {ψ : S × A → EuclideanSpace ℝ (Fin d)} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ policyContinuityRegion ψ) {φ : S → A} (hφ : IsGreedyPolicy ψ θ φ) :
    ∃ r > (0 : ℝ), ∃ Δ > (0 : ℝ), ∀ θ' ∈ Metric.closedBall θ r,
      ∀ x : S, ∀ u : A, u ≠ φ x → Δ ≤ linearQ ψ θ' x u - linearQ ψ θ' x (φ x) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  let offPairs : Finset (S × A) := Finset.univ.filter fun p ↦ p.2 ≠ φ p.1
  by_cases hoff : offPairs.Nonempty
  · obtain ⟨p_min, hp_min, hmin⟩ :=
      Finset.exists_min_image offPairs
        (fun p ↦ linearQ ψ θ p.1 p.2 - linearQ ψ θ p.1 (φ p.1)) hoff
    obtain ⟨p_max, hp_max, hmax⟩ :=
      Finset.exists_max_image offPairs (fun p ↦ ‖ψ p - ψ (p.1, φ p.1)‖) hoff
    set δ : ℝ := linearQ ψ θ p_min.1 p_min.2 - linearQ ψ θ p_min.1 (φ p_min.1)
    set L : ℝ := ‖ψ p_max - ψ (p_max.1, φ p_max.1)‖
    have hδ_pos : 0 < δ := by
      have hne : p_min.2 ≠ φ p_min.1 := (Finset.mem_filter.mp hp_min).2
      linarith [hφ.strict_lt_of_mem_policyContinuityRegion hθ p_min.1 hne]
    have hL_nonneg : 0 ≤ L := norm_nonneg _
    refine ⟨δ / (2 * (L + 1)), by positivity, δ / 2, by positivity, ?_⟩
    intro θ' hθ' x u hu
    have hp : (x, u) ∈ offPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    have hgap : δ ≤ linearQ ψ θ x u - linearQ ψ θ x (φ x) := hmin (x, u) hp
    have hnorm : ‖ψ (x, u) - ψ (x, φ x)‖ ≤ L := hmax (x, u) hp
    have heq : (linearQ ψ θ' x u - linearQ ψ θ' x (φ x)) -
        (linearQ ψ θ x u - linearQ ψ θ x (φ x)) =
        ⟪θ' - θ, ψ (x, u) - ψ (x, φ x)⟫_ℝ := by
      simp only [linearQ_def, inner_sub_left, inner_sub_right]
      ring
    have hdiff : |(linearQ ψ θ' x u - linearQ ψ θ' x (φ x)) -
        (linearQ ψ θ x u - linearQ ψ θ x (φ x))| ≤ L * ‖θ' - θ‖ := by
      rw [heq]
      calc |⟪θ' - θ, ψ (x, u) - ψ (x, φ x)⟫_ℝ|
          ≤ ‖θ' - θ‖ * ‖ψ (x, u) - ψ (x, φ x)‖ := abs_real_inner_le_norm _ _
        _ = ‖ψ (x, u) - ψ (x, φ x)‖ * ‖θ' - θ‖ := mul_comm _ _
        _ ≤ L * ‖θ' - θ‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    have hθ'r : ‖θ' - θ‖ ≤ δ / (2 * (L + 1)) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hθ'
    have hLip : L * ‖θ' - θ‖ ≤ δ / 2 := by
      calc L * ‖θ' - θ‖ ≤ L * (δ / (2 * (L + 1))) :=
            mul_le_mul_of_nonneg_left hθ'r hL_nonneg
        _ ≤ (L + 1) * (δ / (2 * (L + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = δ / 2 := by field_simp [show L + 1 ≠ 0 by linarith]
    linarith [(abs_le.mp hdiff).1]
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun θ' _ x u hu ↦ ?_⟩
    exfalso
    exact hoff ⟨(x, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩

/-- On finite state and action spaces, `policyContinuityRegion ψ` is open. -/
lemma isOpen_policyContinuityRegion [Finite S] [Finite A] [Nonempty A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) :
    IsOpen (policyContinuityRegion ψ) := by
  have : Fintype A := Fintype.ofFinite A
  rw [Metric.isOpen_iff]
  intro θ hθ
  obtain ⟨r, hr, Δ, hΔ, hgap⟩ :=
    exists_ball_strict_gap_of_mem_policyContinuityRegion hθ
      (isGreedyPolicy_greedyPolicyChoice ψ θ)
  refine ⟨r, hr, fun θ' hθ' x ↦ ⟨greedyPolicyChoice ψ θ x, fun u hu ↦ ?_⟩⟩
  have hle := hgap θ' (Metric.ball_subset_closedBall hθ') x u hu
  linarith

end LinearFunctionClass

/-! ### 2. Oblivious Policies, Joint Transition Chains, and Aperiodic Unichains -/

section JointChains

variable {S A : Type*}

/-- Oblivious randomized policy matrix $\pi_\nu(x, u) = \nu(u)$ induced by an action distribution
$\nu : A \to \mathbb{R}$. -/
def obliviousPolicyMatrix (ν : A → ℝ) : Matrix S A ℝ :=
  Matrix.of fun _ u ↦ ν u

/-- Entrywise evaluation of `obliviousPolicyMatrix`. -/
@[simp]
lemma obliviousPolicyMatrix_apply (ν : A → ℝ) (x : S) (u : A) :
    obliviousPolicyMatrix ν x u = ν u :=
  rfl

/-- An oblivious policy matrix is row-stochastic whenever $\nu$ is a probability distribution. -/
lemma isStochasticMatrix_obliviousPolicyMatrix [Fintype A] {ν : A → ℝ} (hν : IsProbDist ν) :
    IsStochasticMatrix (obliviousPolicyMatrix (S := S) ν) := by
  rw [isStochasticMatrix_iff]
  exact ⟨fun _ u ↦ hν.nonneg u, fun _ ↦ hν.sum_eq_one⟩

/-- Joint state-action transition matrix
$T_\pi((x, u), (x', u')) = P(x, u, x') \pi(x', u')$ on $S \times A$. -/
def jointTransitionMatrix (P : S → A → S → ℝ) (π : Matrix S A ℝ) :
    Matrix (S × A) (S × A) ℝ :=
  Matrix.of fun z z' ↦ P z.1 z.2 z'.1 * π z'.1 z'.2

/-- Entrywise evaluation of `jointTransitionMatrix`. -/
@[simp]
lemma jointTransitionMatrix_apply (P : S → A → S → ℝ) (π : Matrix S A ℝ) (z z' : S × A) :
    jointTransitionMatrix P π z z' = P z.1 z.2 z'.1 * π z'.1 z'.2 :=
  rfl

/-- Joint state-action distribution $\varpi(x, u) = \pi_s(x) \pi(x, u)$ built from a state
distribution $\pi_s$ and a stationary randomized policy $\pi$. -/
def jointStationaryOfState (πs : S → ℝ) (π : Matrix S A ℝ) : S × A → ℝ :=
  fun z ↦ πs z.1 * π z.1 z.2

/-- Pointwise evaluation of `jointStationaryOfState`. -/
@[simp]
lemma jointStationaryOfState_apply (πs : S → ℝ) (π : Matrix S A ℝ) (x : S) (u : A) :
    jointStationaryOfState πs π (x, u) = πs x * π x u :=
  rfl

/-- `jointTransitionMatrix P π` is row-stochastic whenever `P` is an MDP kernel and `π` is a
row-stochastic policy matrix. -/
lemma isStochasticMatrix_jointTransitionMatrix [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    IsStochasticMatrix (jointTransitionMatrix P π) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun z z' ↦ mul_nonneg (hP.nonneg z.1 z.2 z'.1) (hπ.nonneg z'.1 z'.2), fun z ↦ ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [jointTransitionMatrix_apply, ← Finset.mul_sum, hπ.row_sum, mul_one]
  exact hP.sum_eq_one z.1 z.2

/-- Exact power formula for the joint transition matrix:
$(T_\pi^{n+1})((x, u), (x', u')) = \left(\sum_{x_1} P(x, u, x_1) (P^\pi)^n(x_1, x')\right)
\pi(x', u')$. -/
theorem jointTransitionMatrix_pow_succ [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (π : Matrix S A ℝ) (n : ℕ) (z z' : S × A) :
    (jointTransitionMatrix P π ^ (n + 1)) z z' =
      (∑ x₁ : S, P z.1 z.2 x₁ * ((mdpPolicyTransitionMatrix P π) ^ n) x₁ z'.1) * π z'.1 z'.2 := by
  induction n generalizing z' with
  | zero =>
    simp [pow_one, pow_zero, Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [ih, jointTransitionMatrix_apply]
    have hinner (x'' : S) :
        ∑ u'' : A, ((∑ x₁ : S, P z.1 z.2 x₁ * ((mdpPolicyTransitionMatrix P π) ^ n) x₁ x'') *
            π x'' u'') * (P x'' u'' z'.1 * π z'.1 z'.2) =
          (∑ x₁ : S, P z.1 z.2 x₁ * ((mdpPolicyTransitionMatrix P π) ^ n) x₁ x'') *
            (mdpPolicyTransitionMatrix P π x'' z'.1) * π z'.1 z'.2 := by
      rw [mdpPolicyTransitionMatrix_apply]
      calc ∑ u'' : A, ((∑ x₁ : S, P z.1 z.2 x₁ * ((mdpPolicyTransitionMatrix P π) ^ n) x₁ x'') *
              π x'' u'') * (P x'' u'' z'.1 * π z'.1 z'.2)
          = ∑ u'' : A, (∑ x₁ : S, P z.1 z.2 x₁ * ((mdpPolicyTransitionMatrix P π) ^ n) x₁ x'') *
              (P x'' u'' z'.1 * π x'' u'') * π z'.1 z'.2 := by
            refine Finset.sum_congr rfl fun u'' _ ↦ by ring
        _ = (∑ x₁ : S, P z.1 z.2 x₁ * ((mdpPolicyTransitionMatrix P π) ^ n) x₁ x'') *
              (∑ u'' : A, P x'' u'' z'.1 * π x'' u'') * π z'.1 z'.2 := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp_rw [hinner, ← Finset.sum_mul]
    congr 1
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [← Finset.mul_sum, pow_succ, Matrix.mul_apply]

/-- If `πs` is a probability distribution and `π` is stochastic, then
`jointStationaryOfState πs π` is a probability distribution on $S \times A$. -/
lemma isProbDist_jointStationaryOfState [Fintype S] [Fintype A]
    {πs : S → ℝ} (hπs : IsProbDist πs) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    IsProbDist (jointStationaryOfState πs π) := by
  refine ⟨fun z ↦ mul_nonneg (hπs.nonneg z.1) (hπ.nonneg z.1 z.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [jointStationaryOfState_apply, ← Finset.mul_sum, hπ.row_sum, mul_one]
  exact hπs.sum_eq_one

/-- If `πs` is stationary for `mdpPolicyTransitionMatrix P π`, then
`jointStationaryOfState πs π` is stationary for `jointTransitionMatrix P π`. -/
lemma isStationaryMeasure_jointStationaryOfState [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} {π : Matrix S A ℝ} {πs : S → ℝ}
    (hstat : IsStationaryMeasure (mdpPolicyTransitionMatrix P π) πs) :
    IsStationaryMeasure (jointTransitionMatrix P π) (jointStationaryOfState πs π) := by
  rw [isStationaryMeasure_iff] at hstat ⊢
  funext z'
  rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
  have hrow := congr_fun hstat z'.1
  simp only [Matrix.vecMul, dotProduct, mdpPolicyTransitionMatrix_apply] at hrow
  calc ∑ x : S, ∑ u : A, jointStationaryOfState πs π (x, u) * jointTransitionMatrix P π (x, u) z'
      = ∑ x : S, ∑ u : A, (πs x * (P x u z'.1 * π x u)) * π z'.1 z'.2 := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [jointStationaryOfState_apply, jointTransitionMatrix_apply]; ring
    _ = (∑ x : S, πs x * ∑ u : A, P x u z'.1 * π x u) * π z'.1 z'.2 := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = πs z'.1 * π z'.1 z'.2 := by rw [hrow]
    _ = jointStationaryOfState πs π z' := rfl

private lemma matrix_pow_nonneg_of_nonneg [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : ∀ i j, 0 ≤ M i j) (n : ℕ) :
    ∀ i j, 0 ≤ (M ^ n) i j := by
  induction n with
  | zero =>
    intro i j
    by_cases h : i = j <;> simp [h]
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih i k) (hM k j)

/-- If the induced state transition matrix $P^\pi$ is unichain, then the joint state-action
transition matrix $T_\pi$ is also unichain. -/
theorem isUnichain_jointTransitionMatrix_of_isUnichain [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hU : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    (jointTransitionMatrix P π).IsUnichain := by
  have hT := isStochasticMatrix_jointTransitionMatrix hP hπ
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hT]
  obtain ⟨y₀, hy₀⟩ :=
    (Matrix.isUnichain_iff_exists_forall_pow_pos hU.isStochasticMatrix).mp hU
  have hex_u₀ : ∃ u₀ : A, 0 < π y₀ u₀ := by
    by_contra hall; push Not at hall
    have h0 : ∑ u : A, π y₀ u = 0 :=
      Finset.sum_eq_zero fun u _ ↦ le_antisymm (hall u) (hπ.nonneg y₀ u)
    linarith [hπ.row_sum y₀]
  obtain ⟨u₀, hu₀⟩ := hex_u₀
  refine ⟨(y₀, u₀), fun z ↦ ?_⟩
  have hex_x₁ : ∃ x₁ : S, 0 < P z.1 z.2 x₁ := by
    by_contra hall; push Not at hall
    have h0 : ∑ x₁ : S, P z.1 z.2 x₁ = 0 :=
      Finset.sum_eq_zero fun x₁ _ ↦ le_antisymm (hall x₁) (hP.nonneg z.1 z.2 x₁)
    linarith [hP.sum_eq_one z.1 z.2]
  obtain ⟨x₁, hx₁⟩ := hex_x₁
  obtain ⟨n, hn⟩ := hy₀ x₁
  refine ⟨n + 1, ?_⟩
  rw [jointTransitionMatrix_pow_succ]
  refine mul_pos ?_ hu₀
  refine Finset.sum_pos' (fun x _ ↦ mul_nonneg (hP.nonneg z.1 z.2 x) ?_) ⟨x₁, Finset.mem_univ _,
    mul_pos hx₁ hn⟩
  exact matrix_pow_nonneg_of_nonneg
    (fun i j ↦ (isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ).nonneg i j) n x y₀

/-- The unique stationary distribution of `jointTransitionMatrix P π` equals
`jointStationaryOfState hU.stationary π`. -/
lemma stationary_jointTransitionMatrix_eq [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hU : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    (isUnichain_jointTransitionMatrix_of_isUnichain hP hπ hU).stationary =
      jointStationaryOfState hU.stationary π := by
  symm
  exact (isUnichain_jointTransitionMatrix_of_isUnichain hP hπ hU).eq_stationary
    (isProbDist_jointStationaryOfState hU.isProbDist_stationary hπ)
    (isStationaryMeasure_jointStationaryOfState hU.isStationaryMeasure_stationary)

/-- A finite stochastic matrix $M$ is an **aperiodic unichain** if $M$ is unichain and every state
in its unique closed communicating class is aperiodic. -/
def IsAperiodicUnichain [Fintype S] [DecidableEq S] (M : Matrix S S ℝ) : Prop :=
  ∃ hU : M.IsUnichain, ∀ x ∈ hU.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (M ^ k) x x

/-- Every `IsAperiodicUnichain` matrix is unichain. -/
lemma IsAperiodicUnichain.isUnichain [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (h : IsAperiodicUnichain M) : M.IsUnichain :=
  h.1

/-- Closed-form stationary vector $\sum_i (I - M + \mathbf{1}\mathbf{1}^\top)^{-1}_{i, j}$ for a
finite transition matrix $M$. When $M$ is unichain, this agrees identically with
`Matrix.IsUnichain.stationary`. -/
noncomputable def unichainStationaryVec [Fintype S] [DecidableEq S] (M : Matrix S S ℝ) : S → ℝ :=
  fun j ↦ ∑ i : S, (1 - M + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ i j

/-- For any unichain matrix $M$, `unichainStationaryVec M` equals `hM.stationary`. -/
lemma unichainStationaryVec_eq_stationary [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : M.IsUnichain) :
    unichainStationaryVec M = hM.stationary := by
  funext j
  exact hM.sum_one_sub_add_ones_inv_col j

/-- Entrywise comparison of nonnegative matrix powers: if $0 \le \varepsilon M_1 \le M_2$ entrywise,
then $\varepsilon^n M_1^n \le M_2^n$ entrywise for all $n \in \mathbb{N}$. -/
lemma pow_ge_smul_pow_of_entrywise_le [Fintype S] [DecidableEq S]
    {M₁ M₂ : Matrix S S ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hM₁ : ∀ i j, 0 ≤ M₁ i j) (hle : ∀ i j, ε * M₁ i j ≤ M₂ i j) :
    ∀ n : ℕ, ∀ i j : S, ε ^ n * (M₁ ^ n) i j ≤ (M₂ ^ n) i j := by
  intro n
  induction n with
  | zero =>
    intro i j
    simp [pow_zero]
  | succ n ih =>
    intro i j
    rw [pow_succ, pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1 : 0 ≤ ε ^ n * (M₁ ^ n) i k :=
      mul_nonneg (pow_nonneg hε n) (matrix_pow_nonneg_of_nonneg hM₁ n i k)
    have h2 : 0 ≤ ε * M₁ k j := mul_nonneg hε (hM₁ k j)
    calc ε ^ n * ε * ((M₁ ^ n) i k * M₁ k j)
        = (ε ^ n * (M₁ ^ n) i k) * (ε * M₁ k j) := by ring
      _ ≤ (M₂ ^ n) i k * M₂ k j := mul_le_mul (ih i k) (hle k j) h2
          (le_trans h1 (ih i k))

/-- **Uniform Doeblin minorization for aperiodic unichains**: if $M$ is an aperiodic unichain on a
finite state space $S$, then there exists $m \ge 1$ such that $(M^m)_{i, j} \ge \frac{1}{2} \pi(j)$
for all $i, j \in S$. -/
theorem exists_doeblin_minorization_of_isAperiodicUnichain [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : IsAperiodicUnichain M) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ i j : S, (1 / 2 : ℝ) * hM.isUnichain.stationary j ≤ (M ^ m) i j := by
  obtain ⟨hU, hAp⟩ := hM
  have hEv : ∀ p : S × S, ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * hU.stationary p.2 ≤ (M ^ n) p.1 p.2 := by
    rintro ⟨i, j⟩
    by_cases hj : j ∈ hU.uniqueClosedClass
    · have hpos : 0 < hU.stationary j :=
        (hU.stationary_pos_iff_mem_uniqueClosedClass j).mpr hj
      have hlim := hU.tendsto_pow_of_isAperiodic_on_closedClass hAp i j
      have hmem : Set.Ioi ((1 / 2 : ℝ) * hU.stationary j) ∈ 𝓝 (hU.stationary j) :=
        Ioi_mem_nhds (by linarith)
      filter_upwards [hlim.eventually hmem] with n hn
      exact le_of_lt hn
    · have hzero : hU.stationary j = 0 :=
        hU.stationary_eq_zero_of_notMem_uniqueClosedClass hj
      filter_upwards with n
      rw [hzero, mul_zero]
      exact matrix_pow_nonneg_of_nonneg (fun a b ↦ hU.isStochasticMatrix.nonneg a b) n i j
  have hAll : ∀ᶠ n : ℕ in atTop,
      ∀ p : S × S, (1 / 2 : ℝ) * hU.stationary p.2 ≤ (M ^ n) p.1 p.2 :=
    Filter.eventually_all.mpr hEv
  rw [Filter.eventually_atTop] at hAll
  obtain ⟨N, hN⟩ := hAll
  exact ⟨max N 1, le_max_right N 1, fun i j ↦ hN (max N 1) (le_max_left N 1) (i, j)⟩

end JointChains

/-! ### 3. Tamed Gibbs Policy and Induced Unichain Permanence -/

section TamedGibbs

variable {S A : Type*} {d : ℕ}

/-- Tamed inverse temperature $\kappa_\theta = \kappa / \sqrt{1 + \|\theta\|^2}$. -/
noncomputable def tamedInvTemp (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  κ / Real.sqrt (1 + ‖θ‖ ^ 2)

/-- Definitional formula for `tamedInvTemp`. -/
lemma tamedInvTemp_def (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    tamedInvTemp κ θ = κ / Real.sqrt (1 + ‖θ‖ ^ 2) :=
  rfl

/-- Positivity of `tamedInvTemp` when `κ > 0`. -/
lemma tamedInvTemp_pos {κ : ℝ} (hκ : 0 < κ) (θ : EuclideanSpace ℝ (Fin d)) :
    0 < tamedInvTemp κ θ := by
  rw [tamedInvTemp_def]
  exact div_pos hκ (Real.sqrt_pos.mpr (by positivity))

/-- Core tamed Gibbs randomized policy
$\breve{\phi}_0^\theta(u \mid x) = \frac{\exp(-\kappa_\theta Q^\theta(x, u))}{\sum_{u'}
\exp(-\kappa_\theta Q^\theta(x, u'))}$. -/
noncomputable def tamedGibbsCore [Fintype A] (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) : Matrix S A ℝ :=
  Matrix.of fun x u ↦
    Real.exp (-(tamedInvTemp κ θ * linearQ ψ θ x u)) /
      ∑ u' : A, Real.exp (-(tamedInvTemp κ θ * linearQ ψ θ x u'))

/-- Entrywise evaluation of `tamedGibbsCore`. -/
@[simp]
lemma tamedGibbsCore_apply [Fintype A] (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) :
    tamedGibbsCore ψ κ θ x u =
      Real.exp (-(tamedInvTemp κ θ * linearQ ψ θ x u)) /
        ∑ u' : A, Real.exp (-(tamedInvTemp κ θ * linearQ ψ θ x u')) :=
  rfl

/-- Strict positivity of every entry of `tamedGibbsCore`. -/
lemma tamedGibbsCore_pos [Fintype A] [Nonempty A] (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) :
    0 < tamedGibbsCore ψ κ θ x u := by
  rw [tamedGibbsCore_apply]
  refine div_pos (Real.exp_pos _) ?_
  exact Finset.sum_pos (fun u' _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- `tamedGibbsCore` is a row-stochastic policy matrix. -/
lemma isStochasticMatrix_tamedGibbsCore [Fintype A] [Nonempty A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    IsStochasticMatrix (tamedGibbsCore ψ κ θ) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x u ↦ le_of_lt (tamedGibbsCore_pos ψ κ θ x u), fun x ↦ ?_⟩
  simp_rw [tamedGibbsCore_apply, ← Finset.sum_div]
  exact div_self (ne_of_gt (Finset.sum_pos (fun u' _ ↦ Real.exp_pos _) Finset.univ_nonempty))

/-- The $(\varepsilon, \kappa)$-tamed Gibbs policy
$\breve{\phi}^\theta(u \mid x) = (1 - \varepsilon)\breve{\phi}_0^\theta(u \mid x) +
\varepsilon \nu(u)$. -/
noncomputable def tamedGibbsPolicy [Fintype A] (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ν : A → ℝ) (ε κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) : Matrix S A ℝ :=
  Matrix.of fun x u ↦ (1 - ε) * tamedGibbsCore ψ κ θ x u + ε * ν u

/-- Entrywise evaluation of `tamedGibbsPolicy`. -/
@[simp]
lemma tamedGibbsPolicy_apply [Fintype A] (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ν : A → ℝ) (ε κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) :
    tamedGibbsPolicy ψ ν ε κ θ x u =
      (1 - ε) * tamedGibbsCore ψ κ θ x u + ε * ν u :=
  rfl

/-- `tamedGibbsPolicy` is row-stochastic for $\varepsilon \in [0, 1]$ and any action pmf $\nu$. -/
lemma isStochasticMatrix_tamedGibbsPolicy [Fintype A] [Nonempty A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    IsStochasticMatrix (tamedGibbsPolicy ψ ν ε κ θ) := by
  have hcore := isStochasticMatrix_tamedGibbsCore ψ κ θ
  rw [isStochasticMatrix_iff]
  refine ⟨fun x u ↦ add_nonneg (mul_nonneg (by linarith) (hcore.nonneg x u))
      (mul_nonneg hε₀ (hν.nonneg u)), fun x ↦ ?_⟩
  simp_rw [tamedGibbsPolicy_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    hcore.row_sum x, hν.sum_eq_one]
  ring

/-- Induced state transition matrix $P_\theta$ under the $(\varepsilon, \kappa)$-tamed Gibbs
policy. -/
noncomputable def tamedStateMatrix [Fintype A] (P : S → A → S → ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (ε κ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : Matrix S S ℝ :=
  mdpPolicyTransitionMatrix P (tamedGibbsPolicy ψ ν ε κ θ)

/-- Induced joint state-action transition matrix $T_\theta$ under the $(\varepsilon, \kappa)$-tamed
Gibbs policy. -/
noncomputable def tamedJointMatrix [Fintype A] (P : S → A → S → ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (ε κ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : Matrix (S × A) (S × A) ℝ :=
  jointTransitionMatrix P (tamedGibbsPolicy ψ ν ε κ θ)

/-- Entrywise lower bound $P_\theta(x, x') \ge \varepsilon P_{\mathcal{W}}(x, x')$. -/
lemma tamedStateMatrix_ge_mul_oblivious [Fintype S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ}
    {ε : ℝ} (hε₁ : ε ≤ 1) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (x x' : S) :
    ε * mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν) x x' ≤
      tamedStateMatrix P ψ ν ε κ θ x x' := by
  rw [tamedStateMatrix, mdpPolicyTransitionMatrix_apply, mdpPolicyTransitionMatrix_apply,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [tamedGibbsPolicy_apply, obliviousPolicyMatrix_apply]
  have h1 : 0 ≤ P x u x' * ((1 - ε) * tamedGibbsCore ψ κ θ x u) :=
    mul_nonneg (hP.nonneg x u x') (mul_nonneg (by linarith)
      (le_of_lt (tamedGibbsCore_pos ψ κ θ x u)))
  linarith

/-- If the oblivious exploration policy ($\varepsilon = 1$) induces a unichain state transition
matrix, then for every $\varepsilon \in (0, 1]$, $\kappa \in \mathbb{R}$, and $\theta \in
\mathbb{R}^d$, the tamed Gibbs state transition matrix $P_\theta$ is also unichain. -/
theorem isUnichain_tamedStateMatrix_of_oblivious [Fintype S] [DecidableEq S]
    [Fintype A] [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    (tamedStateMatrix P ψ ν ε κ θ).IsUnichain := by
  have hPθ : IsStochasticMatrix (tamedStateMatrix P ψ ν ε κ θ) :=
    isStochasticMatrix_mdpPolicyTransitionMatrix hP
      (isStochasticMatrix_tamedGibbsPolicy ψ hν (le_of_lt hε₀) hε₁ κ θ)
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hPθ]
  obtain ⟨y₀, hy₀⟩ :=
    (Matrix.isUnichain_iff_exists_forall_pow_pos hU.isStochasticMatrix).mp hU
  refine ⟨y₀, fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := hy₀ x
  refine ⟨n, lt_of_lt_of_le (mul_pos (pow_pos hε₀ n) hn) ?_⟩
  exact pow_ge_smul_pow_of_entrywise_le (le_of_lt hε₀)
    (fun i j ↦ hU.isStochasticMatrix.nonneg i j)
    (tamedStateMatrix_ge_mul_oblivious hP ψ hε₁ κ θ) n x y₀

/-- If the oblivious exploration policy ($\varepsilon = 1$) induces an aperiodic unichain state
transition matrix, then so does the $(\varepsilon, \kappa)$-tamed Gibbs policy for every
$\varepsilon \in (0, 1]$, $\kappa \in \mathbb{R}$, and $\theta \in \mathbb{R}^d$. -/
theorem isAperiodicUnichain_tamedStateMatrix_of_oblivious [Fintype S] [DecidableEq S]
    [Fintype A] [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    IsAperiodicUnichain (tamedStateMatrix P ψ ν ε κ θ) := by
  have hUθ := isUnichain_tamedStateMatrix_of_oblivious hP ψ hν hApU.isUnichain hε₀ hε₁ κ θ
  refine ⟨hUθ, fun x hx ↦ ?_⟩
  obtain ⟨y₀, hy₀⟩ := hApU.isUnichain.uniqueClosedClass_spec.1
  have hy₀_mem : y₀ ∈ hApU.isUnichain.uniqueClosedClass := by
    rw [hy₀]
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  obtain ⟨N₀, hN₀⟩ := hApU.2 y₀ hy₀_mem
  have hpow := pow_ge_smul_pow_of_entrywise_le (le_of_lt hε₀)
    (fun i j ↦ hApU.isUnichain.isStochasticMatrix.nonneg i j)
    (tamedStateMatrix_ge_mul_oblivious hP ψ hε₁ κ θ)
  have hxy₀ : ∃ n₁ : ℕ, 0 < ((tamedStateMatrix P ψ ν ε κ θ) ^ n₁) x y₀ := by
    obtain ⟨n₁, hn₁⟩ := hApU.isUnichain.forall_pow_pos_of_mem_uniqueClosedClass x hy₀_mem
    exact ⟨n₁, lt_of_lt_of_le (mul_pos (pow_pos hε₀ n₁) hn₁) (hpow n₁ x y₀)⟩
  obtain ⟨n₁, hn₁⟩ := hxy₀
  have hy₀_in_θ : y₀ ∈ hUθ.uniqueClosedClass := by
    by_contra hnot
    have hzero : ((tamedStateMatrix P ψ ν ε κ θ) ^ n₁) x y₀ = 0 := by
      clear hn₁
      induction n₁ generalizing x with
      | zero =>
        simp only [pow_zero, Matrix.one_apply]
        split_ifs with hxy
        · subst hxy; exact absurd hx hnot
        · rfl
      | succ n ih =>
        rw [pow_succ', Matrix.mul_apply]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        by_cases hz : z ∈ hUθ.uniqueClosedClass
        · rw [ih z hz, mul_zero]
        · rw [hUθ.eq_zero_of_mem_of_notMem hx hz, zero_mul]
    linarith
  obtain ⟨n₂, hn₂⟩ := hUθ.forall_pow_pos_of_mem_uniqueClosedClass y₀ hx
  refine ⟨n₁ + N₀ + n₂, fun k hk ↦ ?_⟩
  have hdecomp : k = n₁ + (k - n₁ - n₂) + n₂ := by omega
  have hmid_ge : N₀ ≤ k - n₁ - n₂ := by omega
  have hmid_pos : 0 < ((tamedStateMatrix P ψ ν ε κ θ) ^ (k - n₁ - n₂)) y₀ y₀ :=
    lt_of_lt_of_le (mul_pos (pow_pos hε₀ _) (hN₀ _ hmid_ge)) (hpow _ y₀ y₀)
  rw [hdecomp, pow_add, pow_add]
  have hnn : ∀ n i j, 0 ≤ ((tamedStateMatrix P ψ ν ε κ θ) ^ n) i j :=
    matrix_pow_nonneg_of_nonneg (fun a b ↦ hUθ.isStochasticMatrix.nonneg a b)
  have hstep1 : 0 < ((tamedStateMatrix P ψ ν ε κ θ) ^ n₁ *
      (tamedStateMatrix P ψ ν ε κ θ) ^ (k - n₁ - n₂)) x y₀ := by
    rw [Matrix.mul_apply]
    refine Finset.sum_pos' (fun z _ ↦ mul_nonneg (hnn _ _ _) (hnn _ _ _))
      ⟨y₀, Finset.mem_univ _, mul_pos hn₁ hmid_pos⟩
  rw [Matrix.mul_apply]
  refine Finset.sum_pos' (fun z _ ↦ mul_nonneg ?_ (hnn _ _ _))
    ⟨y₀, Finset.mem_univ _, mul_pos hstep1 hn₂⟩
  rw [← pow_add]
  exact hnn _ _ _

/-- Closed-form stationary state distribution $\pi_\theta$ under the $(\varepsilon, \kappa)$-tamed
Gibbs policy. -/
noncomputable def tamedStateStationary [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ν : A → ℝ) (ε κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) : S → ℝ :=
  unichainStationaryVec (tamedStateMatrix P ψ ν ε κ θ)

/-- Closed-form stationary joint state-action distribution
$\varpi_\theta(x, u) = \pi_\theta(x) \breve{\phi}^\theta(u \mid x)$ under the
$(\varepsilon, \kappa)$-tamed Gibbs policy. -/
noncomputable def tamedJointStationary [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ν : A → ℝ) (ε κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) : S × A → ℝ :=
  jointStationaryOfState (tamedStateStationary P ψ ν ε κ θ) (tamedGibbsPolicy ψ ν ε κ θ)

/-- Identification of `tamedStateStationary` with `IsUnichain.stationary`. -/
lemma tamedStateStationary_eq_stationary [Fintype S] [DecidableEq S]
    [Fintype A] [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    tamedStateStationary P ψ ν ε κ θ =
      (isUnichain_tamedStateMatrix_of_oblivious hP ψ hν hU hε₀ hε₁ κ θ).stationary :=
  unichainStationaryVec_eq_stationary
    (isUnichain_tamedStateMatrix_of_oblivious hP ψ hν hU hε₀ hε₁ κ θ)

/-- Identification of `tamedJointStationary` with the unique stationary distribution of
`tamedJointMatrix`. -/
lemma tamedJointStationary_eq_stationary [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    tamedJointStationary P ψ ν ε κ θ =
      (isUnichain_jointTransitionMatrix_of_isUnichain hP
        (isStochasticMatrix_tamedGibbsPolicy ψ hν (le_of_lt hε₀) hε₁ κ θ)
        (isUnichain_tamedStateMatrix_of_oblivious hP ψ hν hU hε₀ hε₁ κ θ)).stationary := by
  have h1 := stationary_jointTransitionMatrix_eq hP
    (isStochasticMatrix_tamedGibbsPolicy ψ hν (le_of_lt hε₀) hε₁ κ θ)
    (isUnichain_tamedStateMatrix_of_oblivious hP ψ hν hU hε₀ hε₁ κ θ)
  rw [tamedJointStationary, tamedStateStationary_eq_stationary hP ψ hν hU hε₀ hε₁ κ θ]
  exact h1.symm

/-- Uniform lower bound $\varpi_\theta(z) \ge \frac{\varepsilon^{m+1}}{2} \varpi_{\mathcal{W}}(z)$
holding simultaneously for all $\theta \in \mathbb{R}^d$, $\kappa \in \mathbb{R}$, and
$\varepsilon \in (0, 1]$ from a Doeblin minorization exponent $m$ of $P_{\mathcal{W}}$. -/
theorem tamedJointStationary_ge_mul_oblivious [Fintype S] [DecidableEq S]
    [Fintype A] [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {m : ℕ} (hm : ∀ i j : S, (1 / 2 : ℝ) * hU.stationary j ≤
      ((mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)) ^ m) i j)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (z : S × A) :
    (ε ^ (m + 1) / 2) * jointStationaryOfState hU.stationary (obliviousPolicyMatrix ν) z ≤
      tamedJointStationary P ψ ν ε κ θ z := by
  have hUθ := isUnichain_tamedStateMatrix_of_oblivious hP ψ hν hU hε₀ hε₁ κ θ
  have hstate_lb : (ε ^ m / 2) * hU.stationary z.1 ≤ tamedStateStationary P ψ ν ε κ θ z.1 := by
    rw [tamedStateStationary_eq_stationary hP ψ hν hU hε₀ hε₁ κ θ]
    have hstat_pow : hUθ.stationary ᵥ* (tamedStateMatrix P ψ ν ε κ θ ^ m) = hUθ.stationary := by
      have h1 : hUθ.stationaryMatrix * (tamedStateMatrix P ψ ν ε κ θ ^ m) =
          hUθ.stationaryMatrix := hUθ.stationaryMatrix_mul_pow m
      funext j
      have h2 := congr_fun (congr_fun h1 z.1) j
      simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.IsUnichain.stationaryMatrix_apply]
        using h2
    rw [← congr_fun hstat_pow z.1, Matrix.vecMul, dotProduct]
    have hpow := pow_ge_smul_pow_of_entrywise_le (le_of_lt hε₀)
      (fun i j ↦ hU.isStochasticMatrix.nonneg i j)
      (tamedStateMatrix_ge_mul_oblivious hP ψ hε₁ κ θ) m
    calc (ε ^ m / 2) * hU.stationary z.1
        = (∑ i : S, hUθ.stationary i) * ((ε ^ m / 2) * hU.stationary z.1) := by
          rw [hUθ.isProbDist_stationary.sum_eq_one, one_mul]
      _ = ∑ i : S, hUθ.stationary i * ((ε ^ m / 2) * hU.stationary z.1) := Finset.sum_mul ..
      _ ≤ ∑ i : S, hUθ.stationary i * (tamedStateMatrix P ψ ν ε κ θ ^ m) i z.1 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
            (hUθ.isProbDist_stationary.nonneg i)
          calc (ε ^ m / 2) * hU.stationary z.1
              = ε ^ m * ((1 / 2 : ℝ) * hU.stationary z.1) := by ring
            _ ≤ ε ^ m * ((mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)) ^ m) i z.1 :=
                mul_le_mul_of_nonneg_left (hm i z.1) (pow_nonneg (le_of_lt hε₀) m)
            _ ≤ (tamedStateMatrix P ψ ν ε κ θ ^ m) i z.1 := hpow i z.1
  have hpol_lb : ε * ν z.2 ≤ tamedGibbsPolicy ψ ν ε κ θ z.1 z.2 := by
    rw [tamedGibbsPolicy_apply]
    have h1 : 0 ≤ (1 - ε) * tamedGibbsCore ψ κ θ z.1 z.2 :=
      mul_nonneg (by linarith) (le_of_lt (tamedGibbsCore_pos ψ κ θ z.1 z.2))
    linarith
  rw [tamedJointStationary, jointStationaryOfState_apply, jointStationaryOfState_apply,
    obliviousPolicyMatrix_apply]
  calc (ε ^ (m + 1) / 2) * (hU.stationary z.1 * ν z.2)
      = ((ε ^ m / 2) * hU.stationary z.1) * (ε * ν z.2) := by rw [pow_succ]; ring
    _ ≤ tamedStateStationary P ψ ν ε κ θ z.1 * tamedGibbsPolicy ψ ν ε κ θ z.1 z.2 :=
        mul_le_mul hstate_lb hpol_lb (mul_nonneg (le_of_lt hε₀) (hν.nonneg z.2))
          (le_trans (mul_nonneg (by positivity) (hU.isProbDist_stationary.nonneg z.1)) hstate_lb)

end TamedGibbs

/-! ### 4. Autocorrelation Matrices, PBE/MSBE Mean Flows, and MSBE Objective -/

section MeanFlows

variable {S A : Type*} {d : ℕ}

/-- Feature autocorrelation matrix $R_\varpi = \sum_z \varpi(z) \psi(z) \psi(z)^\top$ on
`Fin d × Fin d`. -/
def autocorrelationMatrix [Fintype S] [Fintype A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ϖ : S × A → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∑ z : S × A, ϖ z * ψ z i * ψ z j

/-- Entrywise evaluation of `autocorrelationMatrix`. -/
@[simp]
lemma autocorrelationMatrix_apply [Fintype S] [Fintype A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ϖ : S × A → ℝ) (i j : Fin d) :
    autocorrelationMatrix ψ ϖ i j = ∑ z : S × A, ϖ z * ψ z i * ψ z j :=
  rfl

/-- Quadratic form identity $y^\top R_\varpi y = \sum_z \varpi(z) \langle y, \psi(z) \rangle^2$. -/
lemma dotProduct_autocorrelationMatrix_mulVec [Fintype S] [Fintype A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ϖ : S × A → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    y.ofLp ⬝ᵥ (autocorrelationMatrix ψ ϖ *ᵥ y.ofLp) =
      ∑ z : S × A, ϖ z * ⟪y, ψ z⟫_ℝ ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, autocorrelationMatrix_apply]
  have hinner (z : S × A) : ⟪y, ψ z⟫_ℝ = ∑ i : Fin d, y.ofLp i * ψ z i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  simp_rw [hinner, sq]
  have h1 : ∑ i : Fin d, y.ofLp i * ∑ j : Fin d, (∑ z : S × A, ϖ z * ψ z i * ψ z j) * y.ofLp j =
      ∑ i : Fin d, ∑ j : Fin d, ∑ z : S × A,
        ϖ z * (y.ofLp i * ψ z i) * (y.ofLp j * ψ z j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ by ring
  rw [h1]
  trans ∑ i : Fin d, ∑ z : S × A, ∑ j : Fin d,
      ϖ z * (y.ofLp i * ψ z i) * (y.ofLp j * ψ z j)
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Symmetry of `autocorrelationMatrix`. -/
lemma isHermitian_autocorrelationMatrix [Fintype S] [Fintype A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ϖ : S × A → ℝ) :
    (autocorrelationMatrix ψ ϖ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, autocorrelationMatrix_apply]
  refine Finset.sum_congr rfl fun z _ ↦ by ring

/-- Expected one-step Bellman residual
$e^\theta(x, u) = -Q^\theta(x, u) + c(x, u) + \gamma \sum_{x'} P(x, u, x') \underline{Q}^\theta(x')$
for a finite MDP. -/
noncomputable def bellmanResidual [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) : ℝ :=
  -linearQ ψ θ x u + c x u + γ * ∑ x' : S, P x u x' * minQ ψ θ x'

/-- Definitional formula for `bellmanResidual`. -/
lemma bellmanResidual_def [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) :
    bellmanResidual P c γ ψ θ x u =
      -linearQ ψ θ x u + c x u + γ * ∑ x' : S, P x u x' * minQ ψ θ x' :=
  rfl

/-- Projected Bellman equation (PBE) mean-flow vector field
$\bar{f}(\theta) = \sum_{z=(x,u)} \varpi(z) e^\theta(x, u) \psi(z)$ for a given steady-state
distribution $\varpi$. -/
noncomputable def pbeMeanFlow [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ϖ : S × A → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ z : S × A, (ϖ z * bellmanResidual P c γ ψ θ z.1 z.2) • ψ z

/-- Definitional formula for `pbeMeanFlow`. -/
lemma pbeMeanFlow_def [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ϖ : S × A → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    pbeMeanFlow P c γ ψ ϖ θ =
      ∑ z : S × A, (ϖ z * bellmanResidual P c γ ψ θ z.1 z.2) • ψ z :=
  rfl

/-- Policy Jacobian matrix
$A_\phi = -\mathbb{E}_\varpi[\psi(Z)(\psi(Z) - \gamma \psi(X', \phi(X')))^\top]$ associated with
a deterministic policy $\phi : S \to A$ and steady-state distribution $\varpi$. -/
noncomputable def pbePolicyJacobian [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ϖ : S × A → ℝ) (φ : S → A) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    -∑ z : S × A, ϖ z * ψ z i *
      (ψ z j - γ * ∑ x' : S, P z.1 z.2 x' * ψ (x', φ x') j)

/-- Entrywise evaluation of `pbePolicyJacobian`. -/
@[simp]
lemma pbePolicyJacobian_apply [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ϖ : S × A → ℝ) (φ : S → A) (i j : Fin d) :
    pbePolicyJacobian P γ ψ ϖ φ i j =
      -∑ z : S × A, ϖ z * ψ z i *
        (ψ z j - γ * ∑ x' : S, P z.1 z.2 x' * ψ (x', φ x') j) :=
  rfl

/-- MSBE-SGD eligibility vector
$\zeta^\phi(x, u) = \psi(x, u) - \gamma \sum_{x'} P(x, u, x') \psi(x', \phi(x'))$. -/
noncomputable def msbeElig [Fintype S] (P : S → A → S → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (φ : S → A) (x : S) (u : A) :
    EuclideanSpace ℝ (Fin d) :=
  ψ (x, u) - γ • ∑ x' : S, P x u x' • ψ (x', φ x')

/-- Definitional formula for `msbeElig`. -/
lemma msbeElig_def [Fintype S] (P : S → A → S → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (φ : S → A) (x : S) (u : A) :
    msbeElig P γ ψ φ x u = ψ (x, u) - γ • ∑ x' : S, P x u x' • ψ (x', φ x') :=
  rfl

/-- Inner product of $\theta$ with the greedy MSBE eligibility vector equals the linear part of the
Bellman error: $\langle \theta, \zeta^{\phi^\theta}(x, u) \rangle = Q^\theta(x, u) - \gamma
\sum_{x'} P(x, u, x') \underline{Q}^\theta(x')$. -/
lemma inner_msbeElig_of_isGreedyPolicy [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    {θ : EuclideanSpace ℝ (Fin d)} {φ : S → A} (hφ : IsGreedyPolicy ψ θ φ) (x : S) (u : A) :
    ⟪θ, msbeElig P γ ψ φ x u⟫_ℝ =
      linearQ ψ θ x u - γ * ∑ x' : S, P x u x' * minQ ψ θ x' := by
  rw [msbeElig_def, inner_sub_right, real_inner_smul_right, inner_sum]
  simp_rw [real_inner_smul_right]
  have h1 : ∀ x' : S, ⟪θ, ψ (x', φ x')⟫_ℝ = minQ ψ θ x' := fun x' ↦ hφ x'
  simp_rw [h1]
  rfl

/-- MSBE-SGD mean-flow vector field $\bar{f}_{\mathrm{MSBE}}(\theta)$ for a steady-state
distribution $\varpi$ and greedy policy $\phi$. -/
noncomputable def msbeMeanFlow [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ϖ : S × A → ℝ) (φ : S → A)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ z : S × A, (ϖ z * bellmanResidual P c γ ψ θ z.1 z.2) • msbeElig P γ ψ φ z.1 z.2

/-- Mean-square Bellman error (MSBE) objective
$\Gamma(\theta) = \sum_{z=(x,u)} \varpi(z) e^\theta(x, u)^2$. -/
noncomputable def msbeLoss [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ϖ : S × A → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ z : S × A, ϖ z * bellmanResidual P c γ ψ θ z.1 z.2 ^ 2

/-- PBE mean-flow vector field under the $(\varepsilon, \kappa)$-tamed Gibbs policy. -/
noncomputable def tamedPbeMeanFlow [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (ε κ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  pbeMeanFlow P c γ ψ (tamedJointStationary P ψ ν ε κ θ) θ

/-- MSBE-SGD mean-flow vector field under the $(\varepsilon, \kappa)$-tamed Gibbs policy and a
fixed greedy tie-breaking rule `φRule`. -/
noncomputable def tamedMsbeMeanFlow [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (ε κ : ℝ)
    (φRule : EuclideanSpace ℝ (Fin d) → S → A)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  msbeMeanFlow P c γ ψ (tamedJointStationary P ψ ν ε κ θ) (φRule θ) θ

/-- MSBE objective $\Gamma(\theta)$ under the $(\varepsilon, \kappa)$-tamed Gibbs policy. -/
noncomputable def tamedMsbeLoss [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (ε κ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  msbeLoss P c γ ψ (tamedJointStationary P ψ ν ε κ θ) θ

end MeanFlows

/-! ### 5. Filtered Markovian Q-Learning Stochastic Approximation Process -/

section StochasticRecursion

variable {Ω S A : Type*} {d : ℕ}

/-- One-step temporal difference scalar
$\mathcal{D}(\theta, x, u, x') = c(x, u) + \gamma \underline{Q}^\theta(x') - Q^\theta(x, u)$. -/
noncomputable def tdError [Fintype A] [Nonempty A]
    (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) (x' : S) : ℝ :=
  c x u + γ * minQ ψ θ x' - linearQ ψ θ x u

/-- One-step parameter update map for Q-learning with eligibility function `elig`. -/
noncomputable def qLearningStep [Fintype A] [Nonempty A]
    (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) (x' : S) :
    EuclideanSpace ℝ (Fin d) :=
  θ + α • (tdError c γ ψ θ x u x' • elig θ x u)

/-- Expected one-step temporal difference given $(X_n, U_n) = (x, u)$ equals `bellmanResidual`. -/
lemma sum_tdError_eq_bellmanResidual [Fintype S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) :
    ∑ x' : S, P x u x' * tdError c γ ψ θ x u x' = bellmanResidual P c γ ψ θ x u := by
  simp only [tdError, bellmanResidual_def]
  have h1 : ∑ x' : S, P x u x' * (c x u + γ * minQ ψ θ x' - linearQ ψ θ x u) =
      (∑ x' : S, P x u x') * (c x u - linearQ ψ θ x u) +
        γ * ∑ x' : S, P x u x' * minQ ψ θ x' := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x' _ ↦ by ring
  rw [h1, hP.sum_eq_one x u, one_mul]
  ring

/-- Filtered Markovian Q-learning process $(\theta_n, X_n, U_n)$ driven by an MDP kernel `P`,
cost `c`, discount `γ`, linear features `ψ`, eligibility map `elig`, step sizes `α`, and the
$(\varepsilon, \kappa)$-tamed Gibbs training policy with exploration distribution `ν`. -/
structure IsTamedQLearningProcess {mΩ : MeasurableSpace Ω}
    [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (ε κ : ℝ)
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (X : ℕ → Ω → S) (U : ℕ → Ω → A) : Prop where
  /-- Parameter estimates are adapted to the filtration. -/
  theta_adapted : ∀ n, StronglyMeasurable[ℱ n] (θ n)
  /-- State process is adapted to the filtration. -/
  state_adapted : ∀ n, Measurable[ℱ n] (X n)
  /-- Action process is adapted to the filtration. -/
  action_adapted : ∀ n, Measurable[ℱ n] (U n)
  /-- Sample-path Q-learning recursion. -/
  recursion : ∀ n ω,
    θ (n + 1) ω = qLearningStep c γ ψ elig (α n) (θ n ω) (X n ω) (U n ω) (X (n + 1) ω)
  /-- Controlled Markov transition and tamed Gibbs randomized action selection law. -/
  condExp_next_pair : ∀ n (x' : S) (u' : A),
    μ[Set.indicator {ω | X (n + 1) ω = x' ∧ U (n + 1) ω = u'} (fun _ ↦ (1 : ℝ)) | ℱ n] =ᵐ[μ]
      fun ω ↦ P (X n ω) (U n ω) x' *
        tamedGibbsPolicy ψ ν ε κ
          (qLearningStep c γ ψ elig (α n) (θ n ω) (X n ω) (U n ω) x') x' u'

end StochasticRecursion

end Papers.arxiv_2602_06146
