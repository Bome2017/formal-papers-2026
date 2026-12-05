module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zebin Chen, Fei Xing, Yang Chen, Hua Liu,
   Andy HF Chow, Yuhua Qian, Yu Zhang, "SIMS: Scale-Invariant Merit-Function-Based Scalarization
   for Multi-Task Learning", arXiv:2609.12599 (v1), https://arxiv.org/abs/2609.12599, DOI:
   https://doi.org/10.1145/3770855.3818042. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Task Pareto Optimality, Transformation-Induced Merit Functions, and Scale-Invariance

This module formalizes the multi-objective optimization formulation of multi-task learning (MTL),
merit functions and first-order stationarity, the transformation-induced merit function $\bar{u}$,
and the logarithmic scale-invariance characterization from *SIMS: Scale-Invariant
Merit-Function-Based Scalarization for Multi-Task Learning* (arXiv:2609.12599v1), proved under
standard Lean axioms:

1. **Multi-task learning as multi-objective optimization**:
   - Task-loss vectors `lossVec`, task-wise rescaled losses `rescaledLoss`, Pareto optimality
     `IsParetoOptimal`, Pareto sets `paretoSet`, Pareto fronts `paretoFront`, weak Pareto
     optimality `IsWeaklyParetoOptimal`, and $\epsilon$-weak Pareto optimality
     `IsEpsWeaklyParetoOptimal`, with equivalence bridges to `Multiobjective.IsEfficient`,
     `Multiobjective.IsWeaklyEfficient`, `Multiobjective.paretoSet`, and
     `Multiobjective.paretoFront`, and positive rescaling invariance.
2. **Merit functions, ideal-loss Chebyshev surrogates, and stationarity**:
   - Weak-Pareto merit function predicate `IsMeritFunction`, ideal task-loss infima `lossInf`,
     maximum-loss function `maxLossMerit`, and weighted Chebyshev function `chebyshevMerit`, with
     utopia zero-level characterizations, weak Pareto sufficiency, and a competing two-task
     quadratic counterexample (`competingTwoTaskLoss`,
     `not_isMeritFunction_maxLossMerit_competing_counterexample`,
     `not_isMeritFunction_chebyshevMerit_competing_counterexample`).
   - First-order $\epsilon$-stationary points `IsEpsStationaryPoint` and exact stationary points
     `IsStationaryPoint` on real inner product spaces.
3. **Transformation-induced merit function $\bar{u}$**:
   - Transformed task losses `transformedLoss`, pointwise minimum improvement `uBarTerm`, and
     merit function `uBar`, with automatic upper-boundedness for lower-bounded or nonnegative
     losses, universal nonnegativity `uBar_nonneg`, zero-value weak Pareto characterization
     `isWeaklyParetoOptimal_iff_uBar_eq_zero`, merit function theorems `isMeritFunction_uBar` and
     `isMeritFunction_uBar_of_nonneg`, and sharpness counterexample
     `not_isMeritFunction_uBar_const_counterexample`.
4. **Scale-invariance and logarithmic characterization**:
   - Scale-invariance predicates `IsScaleInvariantObj` and `IsScaleInvariantMethod`, forward
     logarithmic scale-invariance `uBar_rescaledLoss_log` and `isScaleInvariantMethod_uBar_log`,
     affine parameter invariance `uBar_affine_log` and `uBar_affine_log_eq_zero_iff`, Cauchy's
     functional equation on $(0, \infty)$ (`exists_pos_log_of_sub_scale_invariant`), and the
     necessary and sufficient logarithmic characterization `thm_log_characterization` and
     `isScaleInvariantMethod_uBar_iff_log`.
5. **Illustrative two-task benchmark and experimental metrics**:
   - Two-task synthetic objectives (`toyLoss10To1`, `toyLoss1To10`) under $10:1$ and $1:10$
     scaling with Pareto set invariance `paretoSet_toyLoss1To10_eq_toyLoss10To1`, relative
     multi-task improvement metric `deltaB`, and LoRA forward pass `loraForward`.

## Main declarations

- `Papers.arxiv_2609_12599.IsParetoOptimal`, `Papers.arxiv_2609_12599.paretoSet`,
  `Papers.arxiv_2609_12599.paretoFront`, `Papers.arxiv_2609_12599.IsWeaklyParetoOptimal`,
  `Papers.arxiv_2609_12599.IsEpsWeaklyParetoOptimal`.
- `Papers.arxiv_2609_12599.IsMeritFunction`, `Papers.arxiv_2609_12599.maxLossMerit`,
  `Papers.arxiv_2609_12599.chebyshevMerit`,
  `Papers.arxiv_2609_12599.not_isMeritFunction_maxLossMerit_competing_counterexample`,
  `Papers.arxiv_2609_12599.IsEpsStationaryPoint`, `Papers.arxiv_2609_12599.IsStationaryPoint`.
- `Papers.arxiv_2609_12599.transformedLoss`, `Papers.arxiv_2609_12599.uBarTerm`,
  `Papers.arxiv_2609_12599.uBar`, `Papers.arxiv_2609_12599.uBar_nonneg`,
  `Papers.arxiv_2609_12599.isWeaklyParetoOptimal_iff_uBar_eq_zero`,
  `Papers.arxiv_2609_12599.isMeritFunction_uBar`,
  `Papers.arxiv_2609_12599.isMeritFunction_uBar_of_nonneg`.
- `Papers.arxiv_2609_12599.IsScaleInvariantObj`,
  `Papers.arxiv_2609_12599.IsScaleInvariantMethod`,
  `Papers.arxiv_2609_12599.exists_pos_log_of_sub_scale_invariant`,
  `Papers.arxiv_2609_12599.thm_log_characterization`,
  `Papers.arxiv_2609_12599.thm_log_characterization_of_continuous`,
  `Papers.arxiv_2609_12599.isScaleInvariantMethod_uBar_iff_log`.
- `Papers.arxiv_2609_12599.toyLoss10To1`, `Papers.arxiv_2609_12599.toyLoss1To10`,
  `Papers.arxiv_2609_12599.paretoSet_toyLoss1To10_eq_toyLoss10To1`,
  `Papers.arxiv_2609_12599.deltaB`, `Papers.arxiv_2609_12599.loraForward`.

## Source correspondence

Anchored to `SIMS.tex`:
- Section 3.1 (Equation (1), Definitions 3.1–3.2):
  `lossVec`, `rescaledLoss`, `IsParetoOptimal`, `paretoSet`, `paretoFront`,
  `IsWeaklyParetoOptimal`, `IsEpsWeaklyParetoOptimal`, `isParetoOptimal_rescaledLoss_iff`,
  `isWeaklyParetoOptimal_rescaledLoss_iff`, `paretoSet_rescaledLoss`.
- Section 3.2 (Definitions 3.3–3.4): `IsMeritFunction`, `lossInf`, `maxLossMerit`,
  `chebyshevMerit`, `isWeaklyParetoOptimal_of_maxLossMerit_eq_zero`,
  `isMeritFunction_maxLossMerit_iff`, `not_isMeritFunction_maxLossMerit_competing_counterexample`,
  `IsEpsStationaryPoint`, `IsStationaryPoint`.
- Section 5.1 & 5.2 (Equations (2)–(3), Theorem 5.1, Definition 5.2, Theorem 5.3):
  `transformedLoss`, `uBarTerm`, `uBar`, `uBar_nonneg`, `isWeaklyParetoOptimal_iff_uBar_eq_zero`,
  `isMeritFunction_uBar`, `IsScaleInvariantObj`, `IsScaleInvariantMethod`,
  `isScaleInvariantMethod_uBar_log`, `thm_log_characterization`,
  `thm_log_characterization_of_continuous`, `isScaleInvariantMethod_uBar_iff_log`.
- Section 6.1 & Appendix B.1: `toyLoss10To1`, `toyLoss1To10`,
  `paretoSet_toyLoss1To10_eq_toyLoss10To1`, `deltaB`, `loraForward`.

## Formalization notes

1. **Section 3.2 (`SIMS.tex:485-500`)**: The prose remarks that $p_{\max}(\theta) = \max_i
   (\mathcal{L}_i(\theta) - \mathcal{L}_i^{\inf})$ and $p_{\mathrm{CH}}(\theta) = \max_i w_i
   (\mathcal{L}_i(\theta) - \mathcal{L}_i^{\inf})$ satisfy Definition 3.3.
   While nonnegativity and sufficiency of $p_{\max}(\theta) = 0$
   for weak Pareto optimality hold (`maxLossMerit_nonneg`,
   `isWeaklyParetoOptimal_of_maxLossMerit_eq_zero`), $p_{\max}(\theta) = 0$ holds if and only if
   $\mathcal{L}_i(\theta) = \mathcal{L}_i^{\inf}$ for all $i$ (`maxLossMerit_eq_zero_iff`). On
   competing objectives without a common utopia point, weakly Pareto optimal solutions have
   $p_{\max}(\theta) > 0$ (`not_isMeritFunction_maxLossMerit_competing_counterexample`).
2. **Section 5.2, Theorem 5.1 (`SIMS.tex:1171-1174, 1892`)**: The statement
   writes "monotonically increasing", whereas the proof on line 1892 explicitly uses "strictly
   increasing" (`not_isMeritFunction_uBar_const_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2609_12599

open scoped Topology RealInnerProductSpace Matrix

/-! ### Section 3.1: Multi-task learning as multi-objective optimization -/

section MultiTaskMOO

variable {ι E : Type*}

/-- The vector of task losses
$\boldsymbol{\mathcal{L}}(\theta) = (\mathcal{L}_i(\theta))_{i \in \iota}$ at parameter $\theta$. -/
def lossVec (L : ι → E → ℝ) (θ : E) : ι → ℝ := fun i ↦ L i θ
theorem lossVec_def (L : ι → E → ℝ) (θ : E) : lossVec L θ = fun i ↦ L i θ := rfl
@[simp, grind =]
theorem lossVec_apply (L : ι → E → ℝ) (θ : E) (i : ι) : lossVec L θ i = L i θ := rfl

/-- Task-wise rescaled losses $\bar{\mathcal{L}}_i(\theta) = c_i \mathcal{L}_i(\theta)$. -/
def rescaledLoss (c : ι → ℝ) (L : ι → E → ℝ) (i : ι) (θ : E) : ℝ := c i * L i θ
theorem rescaledLoss_def (c : ι → ℝ) (L : ι → E → ℝ) (i : ι) (θ : E) :
    rescaledLoss c L i θ = c i * L i θ := rfl
@[simp, grind =]
theorem rescaledLoss_apply (c : ι → ℝ) (L : ι → E → ℝ) (i : ι) (θ : E) :
    rescaledLoss c L i θ = c i * L i θ := rfl
@[simp, grind =]
theorem rescaledLoss_one (L : ι → E → ℝ) : rescaledLoss (fun _ ↦ (1 : ℝ)) L = L := by
  ext i θ; simp [rescaledLoss]
theorem rescaledLoss_mul (c₁ c₂ : ι → ℝ) (L : ι → E → ℝ) :
    rescaledLoss c₁ (rescaledLoss c₂ L) = rescaledLoss (fun i ↦ c₁ i * c₂ i) L := by
  ext i θ; simp [rescaledLoss, mul_assoc]

/-- A parameter $\theta^\star$ is Pareto optimal for task losses $L$ if no other solution
$\theta \neq \theta^\star$ satisfies $L_i(\theta) \le L_i(\theta^\star)$ for all $i$ with strict
inequality $L_j(\theta) < L_j(\theta^\star)$ for at least one task $j$. -/
def IsParetoOptimal (L : ι → E → ℝ) (θStar : E) : Prop :=
  ¬ ∃ θ ≠ θStar, (∀ i, L i θ ≤ L i θStar) ∧ ∃ j, L j θ < L j θStar
theorem isParetoOptimal_def (L : ι → E → ℝ) (θStar : E) :
    IsParetoOptimal L θStar =
      (¬ ∃ θ ≠ θStar, (∀ i, L i θ ≤ L i θStar) ∧ ∃ j, L j θ < L j θStar) := rfl
@[simp, grind =]
theorem isParetoOptimal_iff {L : ι → E → ℝ} {θStar : E} :
    IsParetoOptimal L θStar ↔
      ¬ ∃ θ ≠ θStar, (∀ i, L i θ ≤ L i θStar) ∧ ∃ j, L j θ < L j θStar := Iff.rfl

/-- Characterization of `IsParetoOptimal` omitting the redundant condition
$\theta \neq \theta^\star$. -/
theorem isParetoOptimal_iff_not_exists_le_and_lt {L : ι → E → ℝ} {θStar : E} :
    IsParetoOptimal L θStar ↔
      ¬ ∃ θ, (∀ i, L i θ ≤ L i θStar) ∧ ∃ j, L j θ < L j θStar := by
  rw [isParetoOptimal_iff]
  refine ⟨fun h ⟨θ, hle, j, hlt⟩ ↦ h ⟨θ, ?_, hle, j, hlt⟩, fun h ⟨θ, _, hle, j, hlt⟩ ↦
    h ⟨θ, hle, j, hlt⟩⟩
  rintro rfl; exact lt_irrefl _ hlt

/-- Equivalence between `IsParetoOptimal` and unconstrained `Multiobjective.IsEfficient`. -/
theorem isParetoOptimal_iff_isEfficient {L : ι → E → ℝ} {θStar : E} :
    IsParetoOptimal L θStar ↔ Multiobjective.IsEfficient Set.univ (lossVec L) θStar := by
  rw [isParetoOptimal_iff_not_exists_le_and_lt, Multiobjective.isEfficient_univ_iff]
  simp only [Pi.lt_def, Pi.le_def, lossVec_apply, not_exists, not_and]

/-- The Pareto set of all Pareto-optimal parameters for task losses $L$. -/
def paretoSet (L : ι → E → ℝ) : Set E := {θ | IsParetoOptimal L θ}
theorem paretoSet_def (L : ι → E → ℝ) : paretoSet L = {θ | IsParetoOptimal L θ} := rfl
@[simp, grind =]
theorem mem_paretoSet_iff {L : ι → E → ℝ} {θ : E} :
    θ ∈ paretoSet L ↔ IsParetoOptimal L θ := Iff.rfl

/-- Bridge identifying `paretoSet L` with `Multiobjective.paretoSet Set.univ (lossVec L)`. -/
theorem paretoSet_eq_multiobjective (L : ι → E → ℝ) :
    paretoSet L = Multiobjective.paretoSet Set.univ (lossVec L) := by
  ext θ; rw [mem_paretoSet_iff, Multiobjective.mem_paretoSet_iff, isParetoOptimal_iff_isEfficient]

/-- The Pareto front of loss vectors attained by Pareto-optimal parameters. -/
def paretoFront (L : ι → E → ℝ) : Set (ι → ℝ) := lossVec L '' paretoSet L
theorem paretoFront_def (L : ι → E → ℝ) : paretoFront L = lossVec L '' paretoSet L := rfl
@[simp, grind =]
theorem mem_paretoFront_iff {L : ι → E → ℝ} {y : ι → ℝ} :
    y ∈ paretoFront L ↔ ∃ θ, IsParetoOptimal L θ ∧ lossVec L θ = y := by simp [paretoFront_def]

/-- Bridge identifying `paretoFront L` with `Multiobjective.paretoFront Set.univ (lossVec L)`. -/
theorem paretoFront_eq_multiobjective (L : ι → E → ℝ) :
    paretoFront L = Multiobjective.paretoFront Set.univ (lossVec L) := by
  rw [paretoFront_def, Multiobjective.paretoFront_def, paretoSet_eq_multiobjective]

/-- A parameter $\theta^\star$ is weakly Pareto optimal for task losses $L$ if no parameter $\theta$
strictly improves all task losses simultaneously ($L_i(\theta) < L_i(\theta^\star)$ for all $i$). -/
def IsWeaklyParetoOptimal (L : ι → E → ℝ) (θStar : E) : Prop :=
  ¬ ∃ θ : E, ∀ i, L i θ < L i θStar
theorem isWeaklyParetoOptimal_def (L : ι → E → ℝ) (θStar : E) :
    IsWeaklyParetoOptimal L θStar = (¬ ∃ θ : E, ∀ i, L i θ < L i θStar) := rfl
@[simp, grind =]
theorem isWeaklyParetoOptimal_iff {L : ι → E → ℝ} {θStar : E} :
    IsWeaklyParetoOptimal L θStar ↔ ¬ ∃ θ : E, ∀ i, L i θ < L i θStar := Iff.rfl

/-- Quantifier-dual characterization of weak Pareto optimality: for every $\theta$, there exists a
task $i$ with $L_i(\theta^\star) \le L_i(\theta)$. -/
theorem isWeaklyParetoOptimal_iff_forall_exists_le {L : ι → E → ℝ} {θStar : E} :
    IsWeaklyParetoOptimal L θStar ↔ ∀ θ, ∃ i, L i θStar ≤ L i θ := by
  simp only [isWeaklyParetoOptimal_iff, not_exists, not_forall, not_lt]

/-- Equivalence between `IsWeaklyParetoOptimal` and unconstrained
`Multiobjective.IsWeaklyEfficient`. -/
theorem isWeaklyParetoOptimal_iff_isWeaklyEfficient {L : ι → E → ℝ} {θStar : E} :
    IsWeaklyParetoOptimal L θStar ↔
      Multiobjective.IsWeaklyEfficient Set.univ (lossVec L) θStar := by
  rw [isWeaklyParetoOptimal_iff, Multiobjective.isWeaklyEfficient_univ_iff]
  simp only [Multiobjective.stronglyDominates_iff, lossVec_apply, not_exists]

/-- When the task index set is nonempty, every Pareto-optimal solution is weakly Pareto optimal. -/
theorem IsParetoOptimal.isWeaklyParetoOptimal [Nonempty ι] {L : ι → E → ℝ} {θStar : E}
    (h : IsParetoOptimal L θStar) : IsWeaklyParetoOptimal L θStar :=
  isWeaklyParetoOptimal_iff_isWeaklyEfficient.mpr
    (isParetoOptimal_iff_isEfficient.mp h).isWeaklyEfficient

/-- The weak Pareto set of all weakly Pareto-optimal parameters for task losses $L$. -/
def weakParetoSet (L : ι → E → ℝ) : Set E := {θ | IsWeaklyParetoOptimal L θ}
theorem weakParetoSet_def (L : ι → E → ℝ) : weakParetoSet L = {θ | IsWeaklyParetoOptimal L θ} :=
  rfl
@[simp, grind =]
theorem mem_weakParetoSet_iff {L : ι → E → ℝ} {θ : E} :
    θ ∈ weakParetoSet L ↔ IsWeaklyParetoOptimal L θ := Iff.rfl

/-- On a nonempty task set, the Pareto set is contained in the weak Pareto set. -/
theorem paretoSet_subset_weakParetoSet [Nonempty ι] (L : ι → E → ℝ) :
    paretoSet L ⊆ weakParetoSet L := fun _ h ↦ h.isWeaklyParetoOptimal

/-- Approximate $\epsilon$-weak Pareto optimality: no parameter $\theta$ achieves
$L_i(\theta) < L_i(\theta^\star) - \epsilon$ simultaneously across all tasks $i$. -/
def IsEpsWeaklyParetoOptimal (ε : ℝ) (L : ι → E → ℝ) (θStar : E) : Prop :=
  ¬ ∃ θ : E, ∀ i, L i θ < L i θStar - ε
theorem isEpsWeaklyParetoOptimal_def (ε : ℝ) (L : ι → E → ℝ) (θStar : E) :
    IsEpsWeaklyParetoOptimal ε L θStar = (¬ ∃ θ : E, ∀ i, L i θ < L i θStar - ε) := rfl
@[simp, grind =]
theorem isEpsWeaklyParetoOptimal_iff {ε : ℝ} {L : ι → E → ℝ} {θStar : E} :
    IsEpsWeaklyParetoOptimal ε L θStar ↔ ¬ ∃ θ : E, ∀ i, L i θ < L i θStar - ε := Iff.rfl

/-- Quantifier-dual form of $\epsilon$-weak Pareto optimality. -/
theorem isEpsWeaklyParetoOptimal_iff_forall_exists_le {ε : ℝ} {L : ι → E → ℝ} {θStar : E} :
    IsEpsWeaklyParetoOptimal ε L θStar ↔ ∀ θ, ∃ i, L i θStar - ε ≤ L i θ := by
  simp only [isEpsWeaklyParetoOptimal_iff, not_exists, not_forall, not_lt]

theorem isEpsWeaklyParetoOptimal_zero_iff {L : ι → E → ℝ} {θStar : E} :
    IsEpsWeaklyParetoOptimal 0 L θStar ↔ IsWeaklyParetoOptimal L θStar := by
  simp [IsEpsWeaklyParetoOptimal, IsWeaklyParetoOptimal]

/-- Monotonicity of $\epsilon$-weak Pareto optimality in the tolerance $\epsilon$. -/
theorem IsEpsWeaklyParetoOptimal.mono {ε₁ ε₂ : ℝ} {L : ι → E → ℝ} {θStar : E}
    (h : IsEpsWeaklyParetoOptimal ε₁ L θStar) (hε : ε₁ ≤ ε₂) :
    IsEpsWeaklyParetoOptimal ε₂ L θStar := by
  rw [isEpsWeaklyParetoOptimal_iff_forall_exists_le] at h ⊢
  intro θ; obtain ⟨i, hi⟩ := h θ; exact ⟨i, by linarith⟩

/-- Exact weak Pareto optimality implies $\epsilon$-weak Pareto optimality for all
$\epsilon \ge 0$. -/
theorem IsWeaklyParetoOptimal.isEpsWeaklyParetoOptimal {ε : ℝ} {L : ι → E → ℝ} {θStar : E}
    (h : IsWeaklyParetoOptimal L θStar) (hε : 0 ≤ ε) :
    IsEpsWeaklyParetoOptimal ε L θStar :=
  (isEpsWeaklyParetoOptimal_zero_iff.mpr h).mono hε

/-- Positive task-wise rescaling $c_i > 0$ preserves Pareto optimality. -/
theorem isParetoOptimal_rescaledLoss_iff {c : ι → ℝ} {L : ι → E → ℝ} {θStar : E}
    (hc : ∀ i, 0 < c i) :
    IsParetoOptimal (rescaledLoss c L) θStar ↔ IsParetoOptimal L θStar := by
  simp only [isParetoOptimal_iff_not_exists_le_and_lt, rescaledLoss_apply,
    mul_le_mul_iff_right₀ (hc _), mul_lt_mul_iff_right₀ (hc _)]

/-- Positive task-wise rescaling $c_i > 0$ preserves weak Pareto optimality. -/
theorem isWeaklyParetoOptimal_rescaledLoss_iff {c : ι → ℝ} {L : ι → E → ℝ} {θStar : E}
    (hc : ∀ i, 0 < c i) :
    IsWeaklyParetoOptimal (rescaledLoss c L) θStar ↔ IsWeaklyParetoOptimal L θStar := by
  simp only [isWeaklyParetoOptimal_iff, rescaledLoss_apply, mul_lt_mul_iff_right₀ (hc _)]

/-- Positive task-wise rescaling $c_i > 0$ leaves the Pareto set invariant. -/
theorem paretoSet_rescaledLoss {c : ι → ℝ} (L : ι → E → ℝ) (hc : ∀ i, 0 < c i) :
    paretoSet (rescaledLoss c L) = paretoSet L := by
  ext θ; exact isParetoOptimal_rescaledLoss_iff hc

end MultiTaskMOO

/-! ### Section 3.2: Merit functions, ideal-loss Chebyshev surrogates, and stationarity -/

section MeritFunctions

variable {ι E : Type*}

/-- A scalar function $p : E \to \mathbb{R}$ is a merit function for multi-task losses $L$ if
$p(\theta) \ge 0$ for all $\theta$ and $p(\theta^\star) = 0$ if and only if $\theta^\star$ is
weakly Pareto optimal for $L$. -/
def IsMeritFunction (L : ι → E → ℝ) (p : E → ℝ) : Prop :=
  (∀ θ, 0 ≤ p θ) ∧ ∀ θStar, (IsWeaklyParetoOptimal L θStar ↔ p θStar = 0)
theorem isMeritFunction_def (L : ι → E → ℝ) (p : E → ℝ) :
    IsMeritFunction L p =
      ((∀ θ, 0 ≤ p θ) ∧ ∀ θStar, (IsWeaklyParetoOptimal L θStar ↔ p θStar = 0)) := rfl
@[simp, grind =]
theorem isMeritFunction_iff {L : ι → E → ℝ} {p : E → ℝ} :
    IsMeritFunction L p ↔
      (∀ θ, 0 ≤ p θ) ∧ ∀ θStar, (IsWeaklyParetoOptimal L θStar ↔ p θStar = 0) := Iff.rfl
theorem IsMeritFunction.nonneg {L : ι → E → ℝ} {p : E → ℝ}
    (h : IsMeritFunction L p) (θ : E) : 0 ≤ p θ := h.1 θ
theorem IsMeritFunction.isWeaklyParetoOptimal_iff {L : ι → E → ℝ} {p : E → ℝ}
    (h : IsMeritFunction L p) (θStar : E) :
    IsWeaklyParetoOptimal L θStar ↔ p θStar = 0 := h.2 θStar

/-- Every weakly Pareto-optimal point globally minimizes any merit function $p$ for $L$. -/
theorem IsMeritFunction.isMin_of_isWeaklyParetoOptimal {L : ι → E → ℝ} {p : E → ℝ} {θStar : E}
    (hp : IsMeritFunction L p) (hθ : IsWeaklyParetoOptimal L θStar) (θ : E) :
    p θStar ≤ p θ := by
  rw [(hp.isWeaklyParetoOptimal_iff θStar).mp hθ]; exact hp.nonneg θ

/-- The ideal (minimal attainable) loss
$\mathcal{L}_i^{\inf} = \inf_{\theta \in E} \mathcal{L}_i(\theta)$ of task $i$. -/
noncomputable def lossInf (L : ι → E → ℝ) (i : ι) : ℝ := ⨅ θ : E, L i θ
theorem lossInf_def (L : ι → E → ℝ) (i : ι) : lossInf L i = ⨅ θ : E, L i θ := rfl
theorem lossInf_le {L : ι → E → ℝ} {i : ι}
    (hbdd : BddBelow (Set.range (L i))) (θ : E) : lossInf L i ≤ L i θ :=
  ciInf_le hbdd θ

section FiniteTasks

variable [Fintype ι] [Nonempty ι]

/-- The maximum-loss deviation
$p_{\max}(\theta) = \max_{i} (\mathcal{L}_i(\theta) - \mathcal{L}_i^{\inf})$
from the ideal loss vector. -/
noncomputable def maxLossMerit (L : ι → E → ℝ) (θ : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ L i θ - lossInf L i)
theorem maxLossMerit_def (L : ι → E → ℝ) (θ : E) :
    maxLossMerit L θ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ L i θ - lossInf L i) := rfl

/-- The weighted Chebyshev deviation
$p_{\mathrm{CH}}(\theta) = \max_i w_i (\mathcal{L}_i(\theta) - \mathcal{L}_i^{\inf})$
from the ideal loss vector. -/
noncomputable def chebyshevMerit (w : ι → ℝ) (L : ι → E → ℝ) (θ : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ w i * (L i θ - lossInf L i))
theorem chebyshevMerit_def (w : ι → ℝ) (L : ι → E → ℝ) (θ : E) :
    chebyshevMerit w L θ =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ w i * (L i θ - lossInf L i)) := rfl
@[simp, grind =]
theorem chebyshevMerit_one (L : ι → E → ℝ) (θ : E) :
    chebyshevMerit (fun _ ↦ (1 : ℝ)) L θ = maxLossMerit L θ := by
  simp [chebyshevMerit, maxLossMerit]

/-- Nonnegativity of `maxLossMerit` when each task loss is bounded below. -/
theorem maxLossMerit_nonneg {L : ι → E → ℝ}
    (hbdd : ∀ i, BddBelow (Set.range (L i))) (θ : E) : 0 ≤ maxLossMerit L θ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (sub_nonneg.mpr (lossInf_le (hbdd i₀) θ)).trans
    (Finset.le_sup' (fun i ↦ L i θ - lossInf L i) (Finset.mem_univ i₀))

/-- Nonnegativity of `chebyshevMerit` for nonnegative weights when each task loss is bounded
below. -/
theorem chebyshevMerit_nonneg {w : ι → ℝ} {L : ι → E → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hbdd : ∀ i, BddBelow (Set.range (L i))) (θ : E) :
    0 ≤ chebyshevMerit w L θ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (mul_nonneg (hw i₀) (sub_nonneg.mpr (lossInf_le (hbdd i₀) θ))).trans
    (Finset.le_sup' (fun i ↦ w i * (L i θ - lossInf L i)) (Finset.mem_univ i₀))

/-- The maximum-loss function $p_{\max}(\theta)$ vanishes if and only if $\theta$ simultaneously
attains the ideal infimum $\mathcal{L}_i^{\inf}$ on every task $i$. -/
theorem maxLossMerit_eq_zero_iff {L : ι → E → ℝ} {θ : E}
    (hbdd : ∀ i, BddBelow (Set.range (L i))) :
    maxLossMerit L θ = 0 ↔ ∀ i, L i θ = lossInf L i := by
  constructor
  · intro h i
    have hle : L i θ - lossInf L i ≤ 0 := by
      rw [← h]; exact Finset.le_sup' (fun j ↦ L j θ - lossInf L j) (Finset.mem_univ i)
    have hge : 0 ≤ L i θ - lossInf L i := sub_nonneg.mpr (lossInf_le (hbdd i) θ)
    linarith
  · intro h
    refine le_antisymm ?_ (maxLossMerit_nonneg hbdd θ)
    rw [maxLossMerit, Finset.sup'_le_iff]; intro i _; simp [h i]

/-- With positive weights $w_i > 0$, the Chebyshev function $p_{\mathrm{CH}}(\theta)$ vanishes if
and only if $\theta$ simultaneously attains the ideal infimum $\mathcal{L}_i^{\inf}$ on every
task $i$. -/
theorem chebyshevMerit_eq_zero_iff {w : ι → ℝ} {L : ι → E → ℝ} {θ : E}
    (hw : ∀ i, 0 < w i) (hbdd : ∀ i, BddBelow (Set.range (L i))) :
    chebyshevMerit w L θ = 0 ↔ ∀ i, L i θ = lossInf L i := by
  constructor
  · intro h i
    have hle : w i * (L i θ - lossInf L i) ≤ 0 := by
      rw [← h]; exact Finset.le_sup' (fun j ↦ w j * (L j θ - lossInf L j)) (Finset.mem_univ i)
    have hge : 0 ≤ L i θ - lossInf L i := sub_nonneg.mpr (lossInf_le (hbdd i) θ)
    have hmul : w i * (L i θ - lossInf L i) = 0 :=
      le_antisymm hle (mul_nonneg (hw i).le hge)
    rcases mul_eq_zero.mp hmul with hwi | hsub
    · exact False.elim ((hw i).ne' hwi)
    · exact sub_eq_zero.mp hsub
  · intro h
    refine le_antisymm ?_ (chebyshevMerit_nonneg (fun i ↦ (hw i).le) hbdd θ)
    rw [chebyshevMerit, Finset.sup'_le_iff]; intro i _; simp [h i]

/-- Any point $\theta^\star$ with $p_{\max}(\theta^\star) = 0$ is weakly Pareto optimal. -/
theorem isWeaklyParetoOptimal_of_maxLossMerit_eq_zero {L : ι → E → ℝ} {θStar : E}
    (hbdd : ∀ i, BddBelow (Set.range (L i))) (h0 : maxLossMerit L θStar = 0) :
    IsWeaklyParetoOptimal L θStar := by
  have hutopia := (maxLossMerit_eq_zero_iff hbdd).mp h0
  rw [isWeaklyParetoOptimal_iff_forall_exists_le]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact fun θ ↦ ⟨i₀, by rw [hutopia i₀]; exact lossInf_le (hbdd i₀) θ⟩

/-- Any point $\theta^\star$ with $p_{\mathrm{CH}}(\theta^\star) = 0$ (under positive weights) is
weakly Pareto optimal. -/
theorem isWeaklyParetoOptimal_of_chebyshevMerit_eq_zero {w : ι → ℝ} {L : ι → E → ℝ}
    {θStar : E} (hw : ∀ i, 0 < w i) (hbdd : ∀ i, BddBelow (Set.range (L i)))
    (h0 : chebyshevMerit w L θStar = 0) :
    IsWeaklyParetoOptimal L θStar := by
  have hutopia := (chebyshevMerit_eq_zero_iff hw hbdd).mp h0
  rw [isWeaklyParetoOptimal_iff_forall_exists_le]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact fun θ ↦ ⟨i₀, by rw [hutopia i₀]; exact lossInf_le (hbdd i₀) θ⟩

/-- Exact characterization of when $p_{\max}$ satisfies `IsMeritFunction`: every weakly Pareto
optimal point must attain the ideal infimum on all tasks simultaneously. -/
theorem isMeritFunction_maxLossMerit_iff {L : ι → E → ℝ}
    (hbdd : ∀ i, BddBelow (Set.range (L i))) :
    IsMeritFunction L (maxLossMerit L) ↔
      ∀ θStar, IsWeaklyParetoOptimal L θStar → ∀ i, L i θStar = lossInf L i := by
  rw [isMeritFunction_iff]
  refine ⟨fun ⟨_, hiff⟩ θStar hθ ↦ (maxLossMerit_eq_zero_iff hbdd).mp ((hiff θStar).mp hθ),
    fun h ↦ ⟨maxLossMerit_nonneg hbdd, fun θStar ↦
      ⟨fun hθ ↦ (maxLossMerit_eq_zero_iff hbdd).mpr (h θStar hθ),
        isWeaklyParetoOptimal_of_maxLossMerit_eq_zero hbdd⟩⟩⟩

/-- Exact characterization of when $p_{\mathrm{CH}}$ with positive weights satisfies
`IsMeritFunction`: every weakly Pareto optimal point must attain the ideal infimum on all tasks
simultaneously. -/
theorem isMeritFunction_chebyshevMerit_iff {w : ι → ℝ} {L : ι → E → ℝ}
    (hw : ∀ i, 0 < w i) (hbdd : ∀ i, BddBelow (Set.range (L i))) :
    IsMeritFunction L (chebyshevMerit w L) ↔
      ∀ θStar, IsWeaklyParetoOptimal L θStar → ∀ i, L i θStar = lossInf L i := by
  rw [isMeritFunction_iff]
  refine ⟨fun ⟨_, hiff⟩ θStar hθ ↦ (chebyshevMerit_eq_zero_iff hw hbdd).mp ((hiff θStar).mp hθ),
    fun h ↦ ⟨chebyshevMerit_nonneg (fun i ↦ (hw i).le) hbdd, fun θStar ↦
      ⟨fun hθ ↦ (chebyshevMerit_eq_zero_iff hw hbdd).mpr (h θStar hθ),
        isWeaklyParetoOptimal_of_chebyshevMerit_eq_zero hw hbdd⟩⟩⟩

end FiniteTasks

/-! #### Competing two-task quadratic counterexample for $p_{\max}$ and $p_{\mathrm{CH}}$ -/

/-- Competing two-task quadratic losses $\mathcal{L}_0(\theta) = \theta^2$ and
$\mathcal{L}_1(\theta) = (\theta - 1)^2$ on $\mathbb{R}$. -/
def competingTwoTaskLoss : Fin 2 → ℝ → ℝ := ![fun θ ↦ θ ^ 2, fun θ ↦ (θ - 1) ^ 2]
@[simp, grind =]
theorem competingTwoTaskLoss_zero (θ : ℝ) : competingTwoTaskLoss 0 θ = θ ^ 2 := rfl
@[simp, grind =]
theorem competingTwoTaskLoss_one (θ : ℝ) : competingTwoTaskLoss 1 θ = (θ - 1) ^ 2 := rfl

theorem competingTwoTaskLoss_nonneg (i : Fin 2) (θ : ℝ) :
    0 ≤ competingTwoTaskLoss i θ := by fin_cases i <;> simp [sq_nonneg]

theorem bddBelow_range_competingTwoTaskLoss (i : Fin 2) :
    BddBelow (Set.range (competingTwoTaskLoss i)) :=
  ⟨0, by rintro _ ⟨θ, rfl⟩; exact competingTwoTaskLoss_nonneg i θ⟩

theorem lossInf_competingTwoTaskLoss_zero : lossInf competingTwoTaskLoss 0 = 0 :=
  le_antisymm (by simpa using lossInf_le (bddBelow_range_competingTwoTaskLoss 0) (0 : ℝ))
    (le_ciInf fun θ ↦ competingTwoTaskLoss_nonneg 0 θ)

theorem lossInf_competingTwoTaskLoss_one : lossInf competingTwoTaskLoss 1 = 0 :=
  le_antisymm (by simpa using lossInf_le (bddBelow_range_competingTwoTaskLoss 1) (1 : ℝ))
    (le_ciInf fun θ ↦ competingTwoTaskLoss_nonneg 1 θ)

theorem lossInf_competingTwoTaskLoss : ∀ i : Fin 2, lossInf competingTwoTaskLoss i = 0 :=
  Fin.forall_fin_two.mpr ⟨lossInf_competingTwoTaskLoss_zero, lossInf_competingTwoTaskLoss_one⟩

/-- The midpoint $\theta = 1/2$ is Pareto optimal for `competingTwoTaskLoss`. -/
theorem isParetoOptimal_competingTwoTaskLoss_half :
    IsParetoOptimal competingTwoTaskLoss (1 / 2 : ℝ) := by
  rw [isParetoOptimal_iff_not_exists_le_and_lt]
  rintro ⟨θ, hle, hlt_ex⟩
  have h0 := hle 0; have h1 := hle 1
  simp only [competingTwoTaskLoss_zero, competingTwoTaskLoss_one] at h0 h1
  have hsum : θ ^ 2 + (θ - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 + (1 / 2 - 1 : ℝ) ^ 2 := by
    rcases Fin.exists_fin_two.mp hlt_ex with hlt0 | hlt1
    · simp only [competingTwoTaskLoss_zero] at hlt0; linarith
    · simp only [competingTwoTaskLoss_one] at hlt1; linarith
  have hsq : 0 ≤ (θ - 1 / 2) ^ 2 := sq_nonneg (θ - 1 / 2)
  linarith

/-- The midpoint $\theta = 1/2$ is weakly Pareto optimal for `competingTwoTaskLoss`. -/
theorem isWeaklyParetoOptimal_competingTwoTaskLoss_half :
    IsWeaklyParetoOptimal competingTwoTaskLoss (1 / 2 : ℝ) :=
  isParetoOptimal_competingTwoTaskLoss_half.isWeaklyParetoOptimal

/-- At $\theta = 1/2$, the maximum-loss deviation equals $1/4 > 0$. -/
theorem maxLossMerit_competingTwoTaskLoss_half :
    maxLossMerit competingTwoTaskLoss (1 / 2 : ℝ) = 1 / 4 := by
  have hval : (fun i : Fin 2 ↦
      competingTwoTaskLoss i (1 / 2 : ℝ) - lossInf competingTwoTaskLoss i) =
      fun _ ↦ (1 / 4 : ℝ) := by
    ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [competingTwoTaskLoss_zero, lossInf_competingTwoTaskLoss_zero]; norm_num
    · rw [competingTwoTaskLoss_one, lossInf_competingTwoTaskLoss_one]; norm_num
  rw [maxLossMerit, hval, Finset.sup'_const]

/-- Counterexample showing that $p_{\max}$ does not satisfy `IsMeritFunction` on competing
nonnegative task losses: $\theta = 1/2$ is Pareto optimal (hence weakly Pareto optimal), yet
$p_{\max}(1/2) = 1/4 \neq 0$. -/
theorem not_isMeritFunction_maxLossMerit_competing_counterexample :
    ¬ IsMeritFunction competingTwoTaskLoss (maxLossMerit competingTwoTaskLoss) := by
  intro hmerit
  have h0 := (hmerit.isWeaklyParetoOptimal_iff (1 / 2 : ℝ)).mp
    isWeaklyParetoOptimal_competingTwoTaskLoss_half
  rw [maxLossMerit_competingTwoTaskLoss_half] at h0; norm_num at h0

/-- Counterexample showing that $p_{\mathrm{CH}}$ with arbitrary positive weights $w_0, w_1 > 0$
does not satisfy `IsMeritFunction` on `competingTwoTaskLoss`. -/
theorem not_isMeritFunction_chebyshevMerit_competing_counterexample {w : Fin 2 → ℝ}
    (hw : ∀ i, 0 < w i) :
    ¬ IsMeritFunction competingTwoTaskLoss (chebyshevMerit w competingTwoTaskLoss) := by
  rw [isMeritFunction_chebyshevMerit_iff hw bddBelow_range_competingTwoTaskLoss]
  intro h
  have h0 := h (1 / 2 : ℝ) isWeaklyParetoOptimal_competingTwoTaskLoss_half 0
  rw [competingTwoTaskLoss_zero, lossInf_competingTwoTaskLoss_zero] at h0; norm_num at h0

end MeritFunctions

/-! ### First-order stationarity on real inner product spaces -/

section Stationarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A parameter $\theta$ is an $\epsilon$-stationary point of a differentiable objective $p$ if
$\epsilon \ge 0$ and $\|\nabla p(\theta)\| \le \epsilon$. -/
def IsEpsStationaryPoint (ε : ℝ) (p : E → ℝ) (θ : E) : Prop :=
  0 ≤ ε ∧ DifferentiableAt ℝ p θ ∧ ‖gradient p θ‖ ≤ ε
theorem isEpsStationaryPoint_def (ε : ℝ) (p : E → ℝ) (θ : E) :
    IsEpsStationaryPoint ε p θ = (0 ≤ ε ∧ DifferentiableAt ℝ p θ ∧ ‖gradient p θ‖ ≤ ε) := rfl
@[simp, grind =]
theorem isEpsStationaryPoint_iff {ε : ℝ} {p : E → ℝ} {θ : E} :
    IsEpsStationaryPoint ε p θ ↔ 0 ≤ ε ∧ DifferentiableAt ℝ p θ ∧ ‖gradient p θ‖ ≤ ε := Iff.rfl

/-- A parameter $\theta$ is an exact stationary point of $p$ if $p$ is differentiable at $\theta$
and $\nabla p(\theta) = 0$. -/
def IsStationaryPoint (p : E → ℝ) (θ : E) : Prop :=
  DifferentiableAt ℝ p θ ∧ gradient p θ = 0
theorem isStationaryPoint_def (p : E → ℝ) (θ : E) :
    IsStationaryPoint p θ = (DifferentiableAt ℝ p θ ∧ gradient p θ = 0) := rfl
@[simp, grind =]
theorem isStationaryPoint_iff {p : E → ℝ} {θ : E} :
    IsStationaryPoint p θ ↔ DifferentiableAt ℝ p θ ∧ gradient p θ = 0 := Iff.rfl

/-- An $\epsilon$-stationary point with $\epsilon = 0$ is an exact stationary point. -/
theorem isEpsStationaryPoint_zero_iff {p : E → ℝ} {θ : E} :
    IsEpsStationaryPoint 0 p θ ↔ IsStationaryPoint p θ := by
  simp [IsEpsStationaryPoint, IsStationaryPoint]

/-- Characterization of `IsEpsStationaryPoint` when `HasGradientAt p g θ` is given. -/
theorem isEpsStationaryPoint_iff_of_hasGradientAt {ε : ℝ} {p : E → ℝ} {g : E} {θ : E}
    (hg : HasGradientAt p g θ) :
    IsEpsStationaryPoint ε p θ ↔ 0 ≤ ε ∧ ‖g‖ ≤ ε := by
  simp [IsEpsStationaryPoint, hg.differentiableAt, hg.gradient]

/-- Monotonicity of `IsEpsStationaryPoint` in the stationarity tolerance $\epsilon$. -/
theorem IsEpsStationaryPoint.mono {ε₁ ε₂ : ℝ} {p : E → ℝ} {θ : E}
    (h : IsEpsStationaryPoint ε₁ p θ) (hε : ε₁ ≤ ε₂) :
    IsEpsStationaryPoint ε₂ p θ :=
  ⟨h.1.trans hε, h.2.1, h.2.2.trans hε⟩

end Stationarity

/-! ### Section 5.1 & 5.2: Transformation-induced merit function $\bar{u}$ and Theorem 5.1 -/

section TransformationMerit

variable {ι E : Type*}

/-- Task losses transformed by a shared scalar mapping $\psi$:
$\tilde{\mathcal{L}}_i(\theta) = \psi(\mathcal{L}_i(\theta))$. -/
def transformedLoss (ψ : ℝ → ℝ) (L : ι → E → ℝ) (i : ι) (θ : E) : ℝ := ψ (L i θ)
theorem transformedLoss_def (ψ : ℝ → ℝ) (L : ι → E → ℝ) (i : ι) (θ : E) :
    transformedLoss ψ L i θ = ψ (L i θ) := rfl
@[simp, grind =]
theorem transformedLoss_apply (ψ : ℝ → ℝ) (L : ι → E → ℝ) (i : ι) (θ : E) :
    transformedLoss ψ L i θ = ψ (L i θ) := rfl

/-- A strictly increasing transformation $\psi : \mathbb{R} \to \mathbb{R}$ preserves Pareto
optimality. -/
theorem isParetoOptimal_transformedLoss_iff {ψ : ℝ → ℝ} {L : ι → E → ℝ} {θStar : E}
    (hψ : StrictMono ψ) :
    IsParetoOptimal (transformedLoss ψ L) θStar ↔ IsParetoOptimal L θStar := by
  simp only [isParetoOptimal_iff_not_exists_le_and_lt, transformedLoss_apply,
    hψ.le_iff_le, hψ.lt_iff_lt]

/-- A strictly increasing transformation $\psi : \mathbb{R} \to \mathbb{R}$ preserves weak Pareto
optimality. -/
theorem isWeaklyParetoOptimal_transformedLoss_iff {ψ : ℝ → ℝ} {L : ι → E → ℝ} {θStar : E}
    (hψ : StrictMono ψ) :
    IsWeaklyParetoOptimal (transformedLoss ψ L) θStar ↔ IsWeaklyParetoOptimal L θStar := by
  simp only [isWeaklyParetoOptimal_iff, transformedLoss_apply, hψ.lt_iff_lt]

/-- A transformation $\psi$ that is strictly increasing on a domain $D$ containing all task-loss
values preserves Pareto optimality. -/
theorem isParetoOptimal_transformedLoss_iff_of_strictMonoOn {ψ : ℝ → ℝ} {D : Set ℝ}
    {L : ι → E → ℝ} {θStar : E} (hψ : StrictMonoOn ψ D) (hL : ∀ i θ, L i θ ∈ D) :
    IsParetoOptimal (transformedLoss ψ L) θStar ↔ IsParetoOptimal L θStar := by
  simp only [isParetoOptimal_iff_not_exists_le_and_lt, transformedLoss_apply]
  exact not_congr (exists_congr fun θ ↦ and_congr
    (forall_congr' fun i ↦ hψ.le_iff_le (hL i θ) (hL i θStar))
    (exists_congr fun j ↦ hψ.lt_iff_lt (hL j θ) (hL j θStar)))

/-- A transformation $\psi$ that is strictly increasing on a domain $D$ containing all task-loss
values preserves weak Pareto optimality. -/
theorem isWeaklyParetoOptimal_transformedLoss_iff_of_strictMonoOn {ψ : ℝ → ℝ} {D : Set ℝ}
    {L : ι → E → ℝ} {θStar : E} (hψ : StrictMonoOn ψ D) (hL : ∀ i θ, L i θ ∈ D) :
    IsWeaklyParetoOptimal (transformedLoss ψ L) θStar ↔ IsWeaklyParetoOptimal L θStar := by
  simp only [isWeaklyParetoOptimal_iff, transformedLoss_apply]
  exact not_congr (exists_congr fun θ ↦ forall_congr' fun i ↦ hψ.lt_iff_lt (hL i θ) (hL i θStar))

section FiniteTasks

variable [Fintype ι] [Nonempty ι]

/-- The worst-case task-wise transformed improvement
$\min_{i \in \iota} (\psi(\mathcal{L}_i(\theta)) - \psi(\mathcal{L}_i(\theta')))$
achieved by comparing $\theta'$ against $\theta$. -/
noncomputable def uBarTerm (ψ : ℝ → ℝ) (L : ι → E → ℝ) (θ θ' : E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ψ (L i θ) - ψ (L i θ'))
theorem uBarTerm_def (ψ : ℝ → ℝ) (L : ι → E → ℝ) (θ θ' : E) :
    uBarTerm ψ L θ θ' =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ψ (L i θ) - ψ (L i θ')) := rfl
theorem uBarTerm_le (ψ : ℝ → ℝ) (L : ι → E → ℝ) (θ θ' : E) (i : ι) :
    uBarTerm ψ L θ θ' ≤ ψ (L i θ) - ψ (L i θ') :=
  Finset.inf'_le (fun j ↦ ψ (L j θ) - ψ (L j θ')) (Finset.mem_univ i)
theorem le_uBarTerm_iff {ψ : ℝ → ℝ} {L : ι → E → ℝ} {θ θ' : E} {c : ℝ} :
    c ≤ uBarTerm ψ L θ θ' ↔ ∀ i, c ≤ ψ (L i θ) - ψ (L i θ') := by simp [uBarTerm]
theorem uBarTerm_le_iff {ψ : ℝ → ℝ} {L : ι → E → ℝ} {θ θ' : E} {c : ℝ} :
    uBarTerm ψ L θ θ' ≤ c ↔ ∃ i, ψ (L i θ) - ψ (L i θ') ≤ c := by simp [uBarTerm]
theorem uBarTerm_lt_iff {ψ : ℝ → ℝ} {L : ι → E → ℝ} {θ θ' : E} {c : ℝ} :
    uBarTerm ψ L θ θ' < c ↔ ∃ i, ψ (L i θ) - ψ (L i θ') < c := by simp [uBarTerm]
theorem lt_uBarTerm_iff {ψ : ℝ → ℝ} {L : ι → E → ℝ} {θ θ' : E} {c : ℝ} :
    c < uBarTerm ψ L θ θ' ↔ ∀ i, c < ψ (L i θ) - ψ (L i θ') := by simp [uBarTerm]
@[simp, grind =]
theorem uBarTerm_self (ψ : ℝ → ℝ) (L : ι → E → ℝ) (θ : E) :
    uBarTerm ψ L θ θ = 0 := by simp [uBarTerm]

/-- The transformation-induced merit function
$\bar{u}(\theta) = \sup_{\theta' \in E} \min_{i \in \iota}
(\psi(\mathcal{L}_i(\theta)) - \psi(\mathcal{L}_i(\theta')))$. -/
noncomputable def uBar (ψ : ℝ → ℝ) (L : ι → E → ℝ) (θ : E) : ℝ :=
  ⨆ θ' : E, uBarTerm ψ L θ θ'
theorem uBar_def (ψ : ℝ → ℝ) (L : ι → E → ℝ) (θ : E) :
    uBar ψ L θ = ⨆ θ' : E, uBarTerm ψ L θ θ' := rfl

/-- If at least one transformed task loss $\theta' \mapsto \psi(\mathcal{L}_i(\theta'))$ is bounded
below, then $\theta' \mapsto \text{uBarTerm}(\psi, L, \theta, \theta')$ is bounded above. -/
theorem bddAbove_range_uBarTerm_of_bddBelow {ψ : ℝ → ℝ} {L : ι → E → ℝ} (θ : E)
    (hbdd : ∃ i, BddBelow (Set.range (fun θ' ↦ ψ (L i θ')))) :
    BddAbove (Set.range (uBarTerm ψ L θ)) := by
  rcases hbdd with ⟨i, b, hb⟩
  refine ⟨ψ (L i θ) - b, ?_⟩
  rintro _ ⟨θ', rfl⟩
  have hbi : b ≤ ψ (L i θ') := hb ⟨θ', rfl⟩
  exact (uBarTerm_le ψ L θ θ' i).trans (by linarith)

/-- When all task losses are nonnegative ($\mathcal{L}_i(\theta') \ge 0$) and $\psi$ is monotone on
$[0, \infty)$, the family $\theta' \mapsto \text{uBarTerm}(\psi, L, \theta, \theta')$ is
automatically bounded above. -/
theorem bddAbove_range_uBarTerm_of_nonneg {ψ : ℝ → ℝ} {L : ι → E → ℝ} (θ : E)
    (hL : ∀ i θ', 0 ≤ L i θ') (hψ : MonotoneOn ψ (Set.Ici 0)) :
    BddAbove (Set.range (uBarTerm ψ L θ)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine bddAbove_range_uBarTerm_of_bddBelow θ ⟨i₀, ψ 0, ?_⟩
  rintro _ ⟨θ', rfl⟩
  exact hψ (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (hL i₀ θ')) (hL i₀ θ')

/-- The transformation-induced merit function $\bar{u}(\theta)$ is nonnegative for every
$\theta$. -/
theorem uBar_nonneg (ψ : ℝ → ℝ) (L : ι → E → ℝ) (θ : E) :
    0 ≤ uBar ψ L θ := by
  by_cases hbdd : BddAbove (Set.range (uBarTerm ψ L θ))
  · have : Nonempty E := ⟨θ⟩
    exact (uBarTerm_self ψ L θ).symm.trans_le (le_ciSup hbdd θ)
  · rw [uBar, iSup, csSup_of_not_bddAbove hbdd, Real.sSup_empty]

theorem le_uBar {ψ : ℝ → ℝ} {L : ι → E → ℝ} {θ : E}
    (hbdd : BddAbove (Set.range (uBarTerm ψ L θ))) (θ' : E) :
    uBarTerm ψ L θ θ' ≤ uBar ψ L θ := by
  have : Nonempty E := ⟨θ⟩; exact le_ciSup hbdd θ'

/-- When `uBarTerm ψ L θ` is bounded above, $\bar{u}(\theta) = 0$ if and only if
$\text{uBarTerm}(\psi, L, \theta, \theta') \le 0$ for all $\theta' \in E$. -/
theorem uBar_eq_zero_iff_forall_uBarTerm_nonpos {ψ : ℝ → ℝ} {L : ι → E → ℝ} {θ : E}
    (hbdd : BddAbove (Set.range (uBarTerm ψ L θ))) :
    uBar ψ L θ = 0 ↔ ∀ θ', uBarTerm ψ L θ θ' ≤ 0 := by
  have : Nonempty E := ⟨θ⟩
  exact ⟨fun h θ' ↦ h ▸ le_ciSup hbdd θ', fun h ↦ le_antisymm (ciSup_le h) (uBar_nonneg ψ L θ)⟩

/-- Weak Pareto characterization of $\bar{u}(\theta) = 0$ for any transformation $\psi$ that is
strictly increasing on a domain $D$ containing all task-loss values. -/
theorem isWeaklyParetoOptimal_iff_uBar_eq_zero_of_strictMonoOn {ψ : ℝ → ℝ} {D : Set ℝ}
    {L : ι → E → ℝ} {θ : E} (hψ : StrictMonoOn ψ D) (hL : ∀ i θ', L i θ' ∈ D)
    (hbdd : BddAbove (Set.range (uBarTerm ψ L θ))) :
    IsWeaklyParetoOptimal L θ ↔ uBar ψ L θ = 0 := by
  rw [← isWeaklyParetoOptimal_transformedLoss_iff_of_strictMonoOn hψ hL,
    isWeaklyParetoOptimal_iff_forall_exists_le,
    uBar_eq_zero_iff_forall_uBarTerm_nonpos hbdd]
  refine forall_congr' fun θ' ↦ ?_
  rw [uBarTerm_le_iff]; exact exists_congr fun i ↦ by simp only [transformedLoss_apply, sub_nonpos]

/-- Weak Pareto characterization of $\bar{u}(\theta) = 0$ for any strictly increasing
transformation $\psi : \mathbb{R} \to \mathbb{R}$. -/
theorem isWeaklyParetoOptimal_iff_uBar_eq_zero {ψ : ℝ → ℝ} {L : ι → E → ℝ} {θ : E}
    (hψ : StrictMono ψ) (hbdd : BddAbove (Set.range (uBarTerm ψ L θ))) :
    IsWeaklyParetoOptimal L θ ↔ uBar ψ L θ = 0 :=
  isWeaklyParetoOptimal_iff_uBar_eq_zero_of_strictMonoOn
    (hψ.strictMonoOn Set.univ) (fun _ _ ↦ Set.mem_univ _) hbdd

/-- The transformation-induced function $\bar{u}$ is a valid weak-Pareto merit function whenever
$\psi$ is strictly increasing on a domain $D$ containing all loss values and the supremum is
bounded above at each $\theta$. -/
theorem isMeritFunction_uBar_of_strictMonoOn {ψ : ℝ → ℝ} {D : Set ℝ} {L : ι → E → ℝ}
    (hψ : StrictMonoOn ψ D) (hL : ∀ i θ, L i θ ∈ D)
    (hbdd : ∀ θ, BddAbove (Set.range (uBarTerm ψ L θ))) :
    IsMeritFunction L (uBar ψ L) :=
  ⟨uBar_nonneg ψ L, fun θ ↦
    isWeaklyParetoOptimal_iff_uBar_eq_zero_of_strictMonoOn hψ hL (hbdd θ)⟩

/-- The transformation-induced function $\bar{u}$ is a valid weak-Pareto merit function whenever
$\psi : \mathbb{R} \to \mathbb{R}$ is strictly increasing and the supremum is bounded above at each
$\theta$. -/
theorem isMeritFunction_uBar {ψ : ℝ → ℝ} {L : ι → E → ℝ}
    (hψ : StrictMono ψ) (hbdd : ∀ θ, BddAbove (Set.range (uBarTerm ψ L θ))) :
    IsMeritFunction L (uBar ψ L) :=
  ⟨uBar_nonneg ψ L, fun θ ↦ isWeaklyParetoOptimal_iff_uBar_eq_zero hψ (hbdd θ)⟩

/-- For nonnegative task losses $\mathcal{L}_i(\theta) \ge 0$ and any strictly increasing
$\psi : \mathbb{R} \to \mathbb{R}$, $\bar{u}$ is unconditionally a valid weak-Pareto merit
function. -/
theorem isMeritFunction_uBar_of_nonneg {ψ : ℝ → ℝ} {L : ι → E → ℝ}
    (hψ : StrictMono ψ) (hL : ∀ i θ, 0 ≤ L i θ) :
    IsMeritFunction L (uBar ψ L) :=
  isMeritFunction_uBar hψ fun θ ↦
    bddAbove_range_uBarTerm_of_nonneg θ hL (hψ.monotone.monotoneOn _)

/-- For strictly positive task losses $\mathcal{L}_i(\theta) > 0$ bounded below on $(0, \infty)$
and any $\psi$ strictly increasing on $(0, \infty)$, $\bar{u}$ is a valid weak-Pareto merit
function. -/
theorem isMeritFunction_uBar_of_pos {ψ : ℝ → ℝ} {L : ι → E → ℝ}
    (hψ : StrictMonoOn ψ (Set.Ioi 0)) (hL : ∀ i θ, 0 < L i θ)
    (hbdd : ∃ i, ∃ c > 0, ∀ θ, c ≤ L i θ) :
    IsMeritFunction L (uBar ψ L) := by
  refine isMeritFunction_uBar_of_strictMonoOn hψ hL fun θ ↦ ?_
  rcases hbdd with ⟨i, c, hc, hci⟩
  refine bddAbove_range_uBarTerm_of_bddBelow θ ⟨i, ψ c, ?_⟩
  rintro _ ⟨θ', rfl⟩; exact hψ.monotoneOn hc (hL i θ') (hci θ')

end FiniteTasks

/-- Sharpness counterexample showing that non-strict monotonicity (`Monotone ψ`) is insufficient
for $\bar{u}$ to be a merit function: for the constant transformation $\psi \equiv 0$ and loss
$\mathcal{L}_0(\theta) = \theta^2$, $\bar{u}(\theta) = 0$ for all $\theta \in \mathbb{R}$, even at
$\theta = 1$ which is not weakly Pareto optimal. -/
theorem not_isMeritFunction_uBar_const_counterexample :
    ¬ IsMeritFunction (fun (_ : Fin 1) (θ : ℝ) ↦ θ ^ 2)
        (uBar (fun _ ↦ 0) (fun (_ : Fin 1) (θ : ℝ) ↦ θ ^ 2)) := by
  intro hmerit
  have hu0 : uBar (fun _ ↦ 0) (fun (_ : Fin 1) (θ : ℝ) ↦ θ ^ 2) (1 : ℝ) = 0 := by
    simp [uBar, uBarTerm]
  have hw := (hmerit.isWeaklyParetoOptimal_iff (1 : ℝ)).mpr hu0
  rw [isWeaklyParetoOptimal_iff] at hw
  exact hw ⟨0, fun _ ↦ by norm_num⟩

end TransformationMerit

/-! ### Section 5.2: Scale-invariance and logarithmic characterization (Theorem 5.3) -/

section ScaleInvariance

variable {ι E : Type*}

/-- A scalarization operator $F : (\iota \to E \to \mathbb{R}) \to E \to \mathbb{R}$ is
scale-invariant at a multi-task loss $L$ if for every positive scaling vector $c_i > 0$, the
rescaled scalarized objective $F(\bar{L})(\theta)$ differs from $F(L)(\theta)$ by an additive
constant $K$ independent of $\theta$. -/
def IsScaleInvariantObj (F : (ι → E → ℝ) → E → ℝ) (L : ι → E → ℝ) : Prop :=
  ∀ c : ι → ℝ, (∀ i, 0 < c i) → ∃ K : ℝ, ∀ θ : E, F (rescaledLoss c L) θ = F L θ + K
theorem isScaleInvariantObj_def (F : (ι → E → ℝ) → E → ℝ) (L : ι → E → ℝ) :
    IsScaleInvariantObj F L =
      (∀ c : ι → ℝ, (∀ i, 0 < c i) →
        ∃ K : ℝ, ∀ θ : E, F (rescaledLoss c L) θ = F L θ + K) := rfl
@[simp, grind =]
theorem isScaleInvariantObj_iff {F : (ι → E → ℝ) → E → ℝ} {L : ι → E → ℝ} :
    IsScaleInvariantObj F L ↔
      ∀ c : ι → ℝ, (∀ i, 0 < c i) →
        ∃ K : ℝ, ∀ θ : E, F (rescaledLoss c L) θ = F L θ + K := Iff.rfl

/-- A scalarization method $F$ is scale-invariant if `IsScaleInvariantObj F L` holds for every
strictly positive, lower-bounded multi-task loss $L$. -/
def IsScaleInvariantMethod (F : (ι → E → ℝ) → E → ℝ) : Prop :=
  ∀ L : ι → E → ℝ, (∀ i θ, 0 < L i θ) → (∀ i, BddBelow (Set.range (L i))) →
    IsScaleInvariantObj F L
theorem isScaleInvariantMethod_def (F : (ι → E → ℝ) → E → ℝ) :
    IsScaleInvariantMethod F =
      (∀ L : ι → E → ℝ, (∀ i θ, 0 < L i θ) → (∀ i, BddBelow (Set.range (L i))) →
        IsScaleInvariantObj F L) := rfl
@[simp, grind =]
theorem isScaleInvariantMethod_iff {F : (ι → E → ℝ) → E → ℝ} :
    IsScaleInvariantMethod F ↔
      ∀ L : ι → E → ℝ, (∀ i θ, 0 < L i θ) → (∀ i, BddBelow (Set.range (L i))) →
        IsScaleInvariantObj F L := Iff.rfl

section LogarithmicForward

variable [Fintype ι] [Nonempty ι]

/-- Under any affine-logarithmic transformation $\psi(x) = a \ln x + b$, the pairwise improvement
term `uBarTerm` is strictly invariant ($K = 0$) under positive task-wise loss rescaling. -/
theorem uBarTerm_rescaledLoss_log (a b : ℝ) {c : ι → ℝ} {L : ι → E → ℝ}
    (hL : ∀ i θ, 0 < L i θ) (hc : ∀ i, 0 < c i) (θ θ' : E) :
    uBarTerm (fun x ↦ a * Real.log x + b) (rescaledLoss c L) θ θ' =
      uBarTerm (fun x ↦ a * Real.log x + b) L θ θ' := by
  simp only [uBarTerm, rescaledLoss_apply]
  congr 1; ext i
  rw [Real.log_mul (hc i).ne' (hL i θ).ne', Real.log_mul (hc i).ne' (hL i θ').ne']; ring

/-- Under any affine-logarithmic transformation $\psi(x) = a \ln x + b$, the merit function
$\bar{u}$ is strictly invariant ($K = 0$) under positive task-wise loss rescaling. -/
theorem uBar_rescaledLoss_log (a b : ℝ) {c : ι → ℝ} {L : ι → E → ℝ}
    (hL : ∀ i θ, 0 < L i θ) (hc : ∀ i, 0 < c i) (θ : E) :
    uBar (fun x ↦ a * Real.log x + b) (rescaledLoss c L) θ =
      uBar (fun x ↦ a * Real.log x + b) L θ := by
  simp only [uBar, uBarTerm_rescaledLoss_log a b hL hc]

/-- Every transformation $\psi : \mathbb{R} \to \mathbb{R}$ that agrees with $a \ln x + b$ on
$(0, \infty)$ induces a scale-invariant merit method $\bar{u}$ (with additive constant $K = 0$). -/
theorem isScaleInvariantMethod_uBar_of_eq_log {ψ : ℝ → ℝ} (a b : ℝ)
    (hψ : ∀ x > 0, ψ x = a * Real.log x + b) :
    IsScaleInvariantMethod (uBar (ι := ι) (E := E) ψ) := by
  intro L hL _ c hc
  refine ⟨0, fun θ ↦ ?_⟩
  rw [add_zero]
  have hterm : ∀ θ', uBarTerm ψ (rescaledLoss c L) θ θ' = uBarTerm ψ L θ θ' := by
    intro θ'; simp only [uBarTerm, rescaledLoss_apply]; congr 1; ext i
    rw [hψ (c i * L i θ) (mul_pos (hc i) (hL i θ)),
      hψ (c i * L i θ') (mul_pos (hc i) (hL i θ')),
      hψ (L i θ) (hL i θ), hψ (L i θ') (hL i θ'),
      Real.log_mul (hc i).ne' (hL i θ).ne', Real.log_mul (hc i).ne' (hL i θ').ne']; ring
  simp only [uBar, hterm]

/-- The affine-logarithmic transformation $\psi(x) = a \ln x + b$ induces a scale-invariant merit
method $\bar{u}$. -/
theorem isScaleInvariantMethod_uBar_log (a b : ℝ) :
    IsScaleInvariantMethod (uBar (ι := ι) (E := E) (fun x ↦ a * Real.log x + b)) :=
  isScaleInvariantMethod_uBar_of_eq_log a b (fun _ _ ↦ rfl)

/-- Positive affine rescaling of the logarithm scales `uBarTerm` by $a$ and eliminates $b$. -/
theorem uBarTerm_affine_log {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (L : ι → E → ℝ) (θ θ' : E) :
    uBarTerm (fun x ↦ a * Real.log x + b) L θ θ' = a * uBarTerm Real.log L θ θ' := by
  have hrew : (fun i ↦ (a * Real.log (L i θ) + b) - (a * Real.log (L i θ') + b)) =
      fun i ↦ a * (Real.log (L i θ) - Real.log (L i θ')) := by ext i; ring
  rw [uBarTerm, hrew]
  apply le_antisymm
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i ↦ Real.log (L i θ) - Real.log (L i θ'))
    rw [uBarTerm, hi₀]
    exact Finset.inf'_le (fun i ↦ a * (Real.log (L i θ) - Real.log (L i θ')))
      (Finset.mem_univ i₀)
  · rw [Finset.le_inf'_iff]
    exact fun i _ ↦ mul_le_mul_of_nonneg_left (uBarTerm_le Real.log L θ θ' i) ha

/-- Positive affine rescaling of the logarithm scales $\bar{u}$ by $a$ and eliminates $b$. -/
theorem uBar_affine_log {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (L : ι → E → ℝ) (θ : E) :
    uBar (fun x ↦ a * Real.log x + b) L θ = a * uBar Real.log L θ := by
  simp only [uBar, uBarTerm_affine_log ha b L θ]
  exact (Real.mul_iSup_of_nonneg ha _).symm

/-- For $a > 0$ and any $b \in \mathbb{R}$, $\bar{u}$ under $\psi(x) = a \ln x + b$ has the exact
same zero set as $\bar{u}$ under $\psi(x) = \ln x$. -/
theorem uBar_affine_log_eq_zero_iff {a : ℝ} (ha : 0 < a) (b : ℝ) (L : ι → E → ℝ) (θ : E) :
    uBar (fun x ↦ a * Real.log x + b) L θ = 0 ↔ uBar Real.log L θ = 0 := by
  rw [uBar_affine_log ha.le b L θ, mul_eq_zero, or_iff_right ha.ne']

end LogarithmicForward

/-! #### Cauchy's functional equation on $(0, \infty)$ and proof of Theorem 5.3 -/

private theorem addMonoidHom_apply_natCast (G : ℝ →+ ℝ) (n : ℕ) :
    G (n : ℝ) = (n : ℝ) * G 1 := by
  induction n with
  | zero => simp
  | succ k ih => push_cast; rw [map_add, ih]; ring

private theorem addMonoidHom_apply_intCast (G : ℝ →+ ℝ) (z : ℤ) :
    G (z : ℝ) = (z : ℝ) * G 1 := by
  cases z with
  | ofNat n => simpa using addMonoidHom_apply_natCast G n
  | negSucc n =>
    push_cast
    have h1 := addMonoidHom_apply_natCast G (n + 1)
    have hneg : G (-(n + 1 : ℝ)) = -G (n + 1 : ℝ) := by
      rw [eq_neg_iff_add_eq_zero, ← map_add, neg_add_cancel, map_zero]
    push_cast at h1; rw [hneg, h1]; ring

private theorem addMonoidHom_apply_natCast_mul (G : ℝ →+ ℝ) (n : ℕ) (x : ℝ) :
    G ((n : ℝ) * x) = (n : ℝ) * G x := by
  induction n with
  | zero => simp
  | succ k ih => push_cast; rw [add_mul, map_add, ih, one_mul]; ring

private theorem addMonoidHom_apply_ratCast (G : ℝ →+ ℝ) (q : ℚ) :
    G (q : ℝ) = (q : ℝ) * G 1 := by
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  have hmul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.den_mul_eq_num q
  have hG : (q.den : ℝ) * G (q : ℝ) = (q.num : ℝ) * G 1 := by
    rw [← addMonoidHom_apply_natCast_mul G q.den (q : ℝ), hmul,
      addMonoidHom_apply_intCast G q.num]
  apply mul_left_cancel₀ hden_pos.ne'
  rw [hG, ← mul_assoc, ← hmul]

private theorem addMonoidHom_eq_mul_one_of_strictMono (G : ℝ →+ ℝ) (hmono : StrictMono G)
    (t : ℝ) : G t = t * G 1 := by
  have hG1 : 0 < G 1 := by simpa using hmono zero_lt_one
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ((div_lt_iff₀ hG1).mpr hlt)
    have hGq_lt : G (q : ℝ) < G t := hmono hq2
    rw [addMonoidHom_apply_ratCast G q] at hGq_lt
    have hGt_lt : G t < (q : ℝ) * G 1 := (div_lt_iff₀ hG1).mp hq1
    linarith
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ((lt_div_iff₀ hG1).mpr hgt)
    have hGt_lt : G t < G (q : ℝ) := hmono hq1
    rw [addMonoidHom_apply_ratCast G q] at hGt_lt
    have hGq_lt : (q : ℝ) * G 1 < G t := (lt_div_iff₀ hG1).mp hq2
    linarith

/-- Any function $\psi : \mathbb{R} \to \mathbb{R}$ that is strictly increasing on $(0, \infty)$ and
satisfies scale-invariant differences $\psi(c x) - \psi(c y) = \psi(x) - \psi(y)$ for all
$x, y, c > 0$ has the logarithmic form $\psi(x) = a \ln x + b$ on $(0, \infty)$ with
$a = \psi(e) - \psi(1) > 0$ and $b = \psi(1)$. -/
theorem exists_pos_log_of_sub_scale_invariant {ψ : ℝ → ℝ}
    (hmono : StrictMonoOn ψ (Set.Ioi 0))
    (hscale : ∀ x > 0, ∀ y > 0, ∀ c > 0, ψ (c * x) - ψ (c * y) = ψ x - ψ y) :
    0 < ψ (Real.exp 1) - ψ 1 ∧
      ∀ x > 0, ψ x = (ψ (Real.exp 1) - ψ 1) * Real.log x + ψ 1 := by
  let G : ℝ →+ ℝ :=
    { toFun := fun t ↦ ψ (Real.exp t) - ψ 1
      map_zero' := by simp
      map_add' := fun t s ↦ by
        rw [Real.exp_add]
        have h := hscale (Real.exp s) (Real.exp_pos s) 1 zero_lt_one (Real.exp t) (Real.exp_pos t)
        rw [mul_one] at h; linarith }
  have hG_mono : StrictMono G := fun t₁ t₂ ht ↦ by
    dsimp [G]
    have hψlt := hmono (Real.exp_pos t₁) (Real.exp_pos t₂) (Real.exp_lt_exp.mpr ht)
    linarith
  have hG1_pos : 0 < ψ (Real.exp 1) - ψ 1 := by
    have h := hG_mono zero_lt_one
    change ψ (Real.exp 0) - ψ 1 < ψ (Real.exp 1) - ψ 1 at h; simpa using h
  refine ⟨hG1_pos, fun x hx ↦ ?_⟩
  have hlin := addMonoidHom_eq_mul_one_of_strictMono G hG_mono (Real.log x)
  change ψ (Real.exp (Real.log x)) - ψ 1 = Real.log x * (ψ (Real.exp 1) - ψ 1) at hlin
  rw [Real.exp_log hx] at hlin; linarith

/-- Two-value constant-across-tasks loss assigning $x$ at $\theta_1$ and $y$ everywhere else. -/
private def twoPointLoss [DecidableEq E] (θ₁ : E) (x y : ℝ) : ι → E → ℝ :=
  fun _ θ ↦ if θ = θ₁ then x else y
private theorem twoPointLoss_self [DecidableEq E] (θ₁ : E) (x y : ℝ) (i : ι) :
    twoPointLoss (ι := ι) θ₁ x y i θ₁ = x := by simp [twoPointLoss]
private theorem twoPointLoss_of_ne [DecidableEq E] {θ₀ θ₁ : E} (hne : θ₀ ≠ θ₁)
    (x y : ℝ) (i : ι) : twoPointLoss (ι := ι) θ₁ x y i θ₀ = y := by simp [twoPointLoss, hne]
private theorem twoPointLoss_pos [DecidableEq E] {θ₁ : E} {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (i : ι) (θ : E) :
    0 < twoPointLoss (ι := ι) θ₁ x y i θ := by dsimp [twoPointLoss]; split_ifs <;> assumption
private theorem bddBelow_range_twoPointLoss [DecidableEq E] {θ₁ : E} {x y : ℝ}
    (hyx : y ≤ x) (i : ι) : BddBelow (Set.range (twoPointLoss (ι := ι) θ₁ x y i)) := by
  refine ⟨y, ?_⟩; rintro _ ⟨θ, rfl⟩; dsimp [twoPointLoss]; split_ifs
  · exact hyx
  · exact le_rfl
private theorem rescaledLoss_twoPointLoss [DecidableEq E] (c : ℝ) (θ₁ : E) (x y : ℝ) :
    rescaledLoss (fun _ : ι ↦ c) (twoPointLoss (ι := ι) θ₁ x y) =
      twoPointLoss (ι := ι) θ₁ (c * x) (c * y) := by
  ext i θ; dsimp [rescaledLoss, twoPointLoss]; split_ifs <;> rfl

section TwoPointSeparation

variable [Fintype ι] [Nonempty ι]

private theorem uBar_twoPointLoss_of_ne [DecidableEq E] {ψ : ℝ → ℝ}
    (hmono : StrictMonoOn ψ (Set.Ioi 0))
    {θ₀ θ₁ : E} (hne : θ₀ ≠ θ₁) {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    uBar ψ (twoPointLoss (ι := ι) θ₁ x y) θ₀ = 0 := by
  have hx : 0 < x := hy.trans_le hyx
  have hle : ∀ θ' : E, uBarTerm ψ (twoPointLoss (ι := ι) θ₁ x y) θ₀ θ' ≤ 0 := by
    intro θ'; rw [uBarTerm_le_iff]; obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨i₀, ?_⟩; rw [twoPointLoss_of_ne hne]; dsimp [twoPointLoss]
    split_ifs
    · have hψ : ψ y ≤ ψ x := hmono.monotoneOn hy hx hyx; linarith
    · linarith
  have hbdd : BddAbove (Set.range (uBarTerm ψ (twoPointLoss (ι := ι) θ₁ x y) θ₀)) :=
    ⟨0, by rintro _ ⟨θ', rfl⟩; exact hle θ'⟩
  exact (uBar_eq_zero_iff_forall_uBarTerm_nonpos hbdd).mpr hle

private theorem uBar_twoPointLoss_self [DecidableEq E] {ψ : ℝ → ℝ}
    (hmono : StrictMonoOn ψ (Set.Ioi 0))
    {θ₀ θ₁ : E} (hne : θ₀ ≠ θ₁) {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    uBar ψ (twoPointLoss (ι := ι) θ₁ x y) θ₁ = ψ x - ψ y := by
  have : Nonempty E := ⟨θ₁⟩
  have hx : 0 < x := hy.trans_le hyx
  have hle : ∀ θ' : E, uBarTerm ψ (twoPointLoss (ι := ι) θ₁ x y) θ₁ θ' ≤ ψ x - ψ y := by
    intro θ'; obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine (uBarTerm_le ψ (twoPointLoss (ι := ι) θ₁ x y) θ₁ θ' i₀).trans ?_
    rw [twoPointLoss_self]; dsimp [twoPointLoss]
    split_ifs
    · have hψ : ψ y ≤ ψ x := hmono.monotoneOn hy hx hyx; linarith
    · exact le_rfl
  have hbdd : BddAbove (Set.range (uBarTerm ψ (twoPointLoss (ι := ι) θ₁ x y) θ₁)) :=
    ⟨ψ x - ψ y, by rintro _ ⟨θ', rfl⟩; exact hle θ'⟩
  refine le_antisymm (ciSup_le hle) ?_
  have hθ₀ : uBarTerm ψ (twoPointLoss (ι := ι) θ₁ x y) θ₁ θ₀ = ψ x - ψ y := by
    simp [uBarTerm, twoPointLoss, hne]
  rw [← hθ₀]; exact le_ciSup hbdd θ₀

/-- If $\bar{u}$ induced by a strictly increasing transformation $\psi$ on $(0, \infty)$ is a
scale-invariant method on a parameter space $E$ with at least two points, then
$\psi(c x) - \psi(c y) = \psi(x) - \psi(y)$ for all $x, y, c > 0$. -/
theorem sub_scale_invariant_of_isScaleInvariantMethod_uBar [Nontrivial E] {ψ : ℝ → ℝ}
    (hmono : StrictMonoOn ψ (Set.Ioi 0))
    (hinv : IsScaleInvariantMethod (uBar (ι := ι) (E := E) ψ)) :
    ∀ x > 0, ∀ y > 0, ∀ c > 0, ψ (c * x) - ψ (c * y) = ψ x - ψ y := by
  classical
  obtain ⟨θ₀, θ₁, hne⟩ := exists_pair_ne E
  have hge : ∀ x y c : ℝ, 0 < y → y ≤ x → 0 < c → ψ (c * x) - ψ (c * y) = ψ x - ψ y := by
    intro x y c hy hyx hc
    have hx : 0 < x := hy.trans_le hyx
    let L := twoPointLoss (ι := ι) θ₁ x y
    obtain ⟨K, hK⟩ := hinv L (twoPointLoss_pos hx hy) (bddBelow_range_twoPointLoss hyx)
      (fun _ ↦ c) (fun _ ↦ hc)
    have h0 := hK θ₀; have h1 := hK θ₁
    rw [rescaledLoss_twoPointLoss] at h0 h1
    have hcy : 0 < c * y := mul_pos hc hy
    have hcyx : c * y ≤ c * x := mul_le_mul_of_nonneg_left hyx hc.le
    rw [uBar_twoPointLoss_of_ne hmono hne hy hyx,
      uBar_twoPointLoss_of_ne hmono hne hcy hcyx] at h0
    rw [uBar_twoPointLoss_self hmono hne hy hyx,
      uBar_twoPointLoss_self hmono hne hcy hcyx] at h1
    linarith
  intro x hx y hy c hc
  rcases le_total y x with hyx | hxy
  · exact hge x y c hy hyx hc
  · have hswap := hge y x c hx hxy hc; linarith

/-- Scale-invariance characterization of logarithmic transformations: on a nontrivial parameter
space $E$, if $\psi$ is strictly increasing on $(0, \infty)$ and $\bar{u}$ is scale-invariant,
then $\psi(x) = a \ln x + b$ for all $x > 0$ with $a > 0$ and $b \in \mathbb{R}$. -/
theorem thm_log_characterization [Nontrivial E] {ψ : ℝ → ℝ}
    (hmono : StrictMonoOn ψ (Set.Ioi 0))
    (hinv : IsScaleInvariantMethod (uBar (ι := ι) (E := E) ψ)) :
    ∃ a > 0, ∃ b : ℝ, ∀ x > 0, ψ x = a * Real.log x + b := by
  have hscale := sub_scale_invariant_of_isScaleInvariantMethod_uBar (ι := ι) (E := E) hmono hinv
  obtain ⟨ha, hform⟩ := exists_pos_log_of_sub_scale_invariant hmono hscale
  exact ⟨ψ (Real.exp 1) - ψ 1, ha, ψ 1, hform⟩

/-- Necessary and sufficient characterization of scale-invariant transformation-induced merit
functions $\bar{u}$ for strictly increasing transformations $\psi$ on $(0, \infty)$. -/
theorem isScaleInvariantMethod_uBar_iff_log [Nontrivial E] {ψ : ℝ → ℝ}
    (hmono : StrictMonoOn ψ (Set.Ioi 0)) :
    IsScaleInvariantMethod (uBar (ι := ι) (E := E) ψ) ↔
      ∃ a > 0, ∃ b : ℝ, ∀ x > 0, ψ x = a * Real.log x + b :=
  ⟨thm_log_characterization hmono, fun ⟨a, _, b, hψ⟩ ↦ isScaleInvariantMethod_uBar_of_eq_log a b hψ⟩

end TwoPointSeparation

section ContinuousSeparation

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smooth oscillatory task loss $L_i(\theta) = y + (x - y) \sin^2 \langle v, \theta \rangle$
ranging over $[y, x]$ along a unit vector $v \in E$. -/
private noncomputable def smoothSinSqLoss (v : E) (x y : ℝ) : ι → E → ℝ :=
  fun _ θ ↦ y + (x - y) * Real.sin ⟪v, θ⟫ ^ 2

private theorem continuous_smoothSinSqLoss (v : E) (x y : ℝ) (i : ι) :
    Continuous (smoothSinSqLoss (ι := ι) v x y i) := by
  unfold smoothSinSqLoss
  have hinner : Continuous (fun θ : E ↦ ⟪v, θ⟫) := continuous_const.inner continuous_id
  exact continuous_const.add (continuous_const.mul ((Real.continuous_sin.comp hinner).pow 2))

private theorem smoothSinSqLoss_ge (v : E) {x y : ℝ} (hyx : y ≤ x) (i : ι) (θ : E) :
    y ≤ smoothSinSqLoss (ι := ι) v x y i θ := by
  dsimp [smoothSinSqLoss]
  nlinarith [sq_nonneg (Real.sin ⟪v, θ⟫)]

private theorem smoothSinSqLoss_zero (v : E) (x y : ℝ) (i : ι) :
    smoothSinSqLoss (ι := ι) v x y i 0 = y := by
  simp [smoothSinSqLoss]

private theorem smoothSinSqLoss_pi_div_two {v : E} (hv : ‖v‖ = 1) (x y : ℝ) (i : ι) :
    smoothSinSqLoss (ι := ι) v x y i ((Real.pi / 2) • v) = x := by
  dsimp [smoothSinSqLoss]
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one,
    Real.sin_pi_div_two, one_pow, mul_one]
  ring

private theorem rescaledLoss_smoothSinSqLoss (c : ℝ) (v : E) (x y : ℝ) :
    rescaledLoss (fun _ : ι ↦ c) (smoothSinSqLoss (ι := ι) v x y) =
      smoothSinSqLoss (ι := ι) v (c * x) (c * y) := by
  ext i θ; dsimp [rescaledLoss, smoothSinSqLoss]; ring

variable [Fintype ι] [Nonempty ι]

private theorem uBar_smoothSinSqLoss_zero {ψ : ℝ → ℝ} (hmono : StrictMonoOn ψ (Set.Ioi 0))
    (v : E) {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    uBar ψ (smoothSinSqLoss (ι := ι) v x y) 0 = 0 := by
  have hle : ∀ θ' : E, uBarTerm ψ (smoothSinSqLoss (ι := ι) v x y) 0 θ' ≤ 0 := by
    intro θ'; rw [uBarTerm_le_iff]; obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨i₀, ?_⟩
    rw [smoothSinSqLoss_zero]
    have hge := smoothSinSqLoss_ge (ι := ι) v hyx i₀ θ'
    have hψ := hmono.monotoneOn hy (hy.trans_le hge) hge
    linarith
  exact (uBar_eq_zero_iff_forall_uBarTerm_nonpos
    ⟨0, by rintro _ ⟨θ', rfl⟩; exact hle θ'⟩).mpr hle

private theorem uBar_smoothSinSqLoss_pi_div_two {ψ : ℝ → ℝ} (hmono : StrictMonoOn ψ (Set.Ioi 0))
    {v : E} (hv : ‖v‖ = 1) {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    uBar ψ (smoothSinSqLoss (ι := ι) v x y) ((Real.pi / 2) • v) = ψ x - ψ y := by
  have : Nonempty E := ⟨0⟩
  have hle : ∀ θ' : E,
      uBarTerm ψ (smoothSinSqLoss (ι := ι) v x y) ((Real.pi / 2) • v) θ' ≤ ψ x - ψ y := by
    intro θ'; obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine (uBarTerm_le ψ (smoothSinSqLoss (ι := ι) v x y) ((Real.pi / 2) • v) θ' i₀).trans ?_
    rw [smoothSinSqLoss_pi_div_two hv]
    have hge := smoothSinSqLoss_ge (ι := ι) v hyx i₀ θ'
    have hψ := hmono.monotoneOn hy (hy.trans_le hge) hge
    linarith
  have hbdd : BddAbove (Set.range (uBarTerm ψ (smoothSinSqLoss (ι := ι) v x y)
      ((Real.pi / 2) • v))) := ⟨ψ x - ψ y, by rintro _ ⟨θ', rfl⟩; exact hle θ'⟩
  refine le_antisymm (ciSup_le hle) ?_
  have h0 : uBarTerm ψ (smoothSinSqLoss (ι := ι) v x y) ((Real.pi / 2) • v) 0 = ψ x - ψ y := by
    simp [uBarTerm, smoothSinSqLoss_pi_div_two hv, smoothSinSqLoss_zero]
  rw [← h0]; exact le_ciSup hbdd 0

/-- Continuous-loss strengthening of Theorem 5.3: on any
nontrivial real inner product space $E$, even if $\bar{u}$ is only assumed scale-invariant on
continuous, strictly positive, lower-bounded task losses, any strictly increasing $\psi$ on
$(0, \infty)$ must satisfy $\psi(x) = a \ln x + b$ for all $x > 0$ with $a > 0$ and
$b \in \mathbb{R}$. -/
theorem thm_log_characterization_of_continuous [Nontrivial E] {ψ : ℝ → ℝ}
    (hmono : StrictMonoOn ψ (Set.Ioi 0))
    (hinv : ∀ L : ι → E → ℝ, (∀ i, Continuous (L i)) → (∀ i θ, 0 < L i θ) →
      (∀ i, BddBelow (Set.range (L i))) → IsScaleInvariantObj (uBar ψ) L) :
    ∃ a > 0, ∃ b : ℝ, ∀ x > 0, ψ x = a * Real.log x + b := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  set v : E := (‖w‖)⁻¹ • w
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hge : ∀ x y c : ℝ, 0 < y → y ≤ x → 0 < c → ψ (c * x) - ψ (c * y) = ψ x - ψ y := by
    intro x y c hy hyx hc
    let L := smoothSinSqLoss (ι := ι) v x y
    obtain ⟨K, hK⟩ := hinv L (continuous_smoothSinSqLoss v x y)
      (fun i θ ↦ hy.trans_le (smoothSinSqLoss_ge v hyx i θ))
      (fun i ↦ ⟨y, by rintro _ ⟨θ, rfl⟩; exact smoothSinSqLoss_ge v hyx i θ⟩)
      (fun _ ↦ c) (fun _ ↦ hc)
    have h0 := hK 0
    have h1 := hK ((Real.pi / 2) • v)
    rw [rescaledLoss_smoothSinSqLoss] at h0 h1
    have hcy : 0 < c * y := mul_pos hc hy
    have hcyx : c * y ≤ c * x := mul_le_mul_of_nonneg_left hyx hc.le
    rw [uBar_smoothSinSqLoss_zero hmono v hy hyx,
      uBar_smoothSinSqLoss_zero hmono v hcy hcyx] at h0
    rw [uBar_smoothSinSqLoss_pi_div_two hmono hv hy hyx,
      uBar_smoothSinSqLoss_pi_div_two hmono hv hcy hcyx] at h1
    linarith
  have hscale : ∀ x > 0, ∀ y > 0, ∀ c > 0, ψ (c * x) - ψ (c * y) = ψ x - ψ y := by
    intro x hx y hy c hc
    rcases le_total y x with hyx | hxy
    · exact hge x y c hy hyx hc
    · have hswap := hge y x c hx hxy hc; linarith
  obtain ⟨ha, hform⟩ := exists_pos_log_of_sub_scale_invariant hmono hscale
  exact ⟨ψ (Real.exp 1) - ψ 1, ha, ψ 1, hform⟩

end ContinuousSeparation

end ScaleInvariance

/-! ### Section 6.1 & Appendix B.1: Illustrative two-task synthetic example and metrics -/

section IllustrativeExampleAndMetrics

/-- First branch objective $f_1(\theta)$ of the two-task synthetic benchmark on $\mathbb{R}^2$. -/
noncomputable def toyF1 (θ : Fin 2 → ℝ) : ℝ :=
  Real.log (max |(1 / 2 : ℝ) * (-θ 0 - 7) - Real.tanh (-θ 1)| (5 * 10 ^ (-6 : ℤ))) + 6

/-- Second branch objective $f_2(\theta)$ of the two-task synthetic benchmark on $\mathbb{R}^2$. -/
noncomputable def toyF2 (θ : Fin 2 → ℝ) : ℝ :=
  Real.log (max |(1 / 2 : ℝ) * (-θ 0 + 3) - Real.tanh (-θ 1) + 2| (5 * 10 ^ (-6 : ℤ))) + 6

/-- First quadratic component $g_1(\theta)$ of the two-task synthetic benchmark on
$\mathbb{R}^2$. -/
noncomputable def toyG1 (θ : Fin 2 → ℝ) : ℝ :=
  ((-θ 0 + 7) ^ 2 + (1 / 10 : ℝ) * (-θ 1 - 8) ^ 2) / 10 - 20

/-- Second quadratic component $g_2(\theta)$ of the two-task synthetic benchmark on
$\mathbb{R}^2$. -/
noncomputable def toyG2 (θ : Fin 2 → ℝ) : ℝ :=
  ((-θ 0 - 7) ^ 2 + (1 / 10 : ℝ) * (-θ 1 - 8) ^ 2) / 10 - 20

/-- First gating weight $c_1(\theta) = \max(\tanh(0.5 \theta_2), 0)$. -/
noncomputable def toyC1 (θ : Fin 2 → ℝ) : ℝ := max (Real.tanh ((1 / 2 : ℝ) * θ 1)) 0

/-- Second gating weight $c_2(\theta) = \max(\tanh(-0.5 \theta_2), 0)$. -/
noncomputable def toyC2 (θ : Fin 2 → ℝ) : ℝ := max (Real.tanh (-(1 / 2 : ℝ) * θ 1)) 0

/-- Unshifted synthetic task 1 objective $\tilde{\ell}_1(\theta)$. -/
noncomputable def toyTildeL1 (θ : Fin 2 → ℝ) : ℝ := toyC1 θ * toyF1 θ + toyC2 θ * toyG1 θ

/-- Unshifted synthetic task 2 objective $\tilde{\ell}_2(\theta)$. -/
noncomputable def toyTildeL2 (θ : Fin 2 → ℝ) : ℝ := toyC1 θ * toyF2 θ + toyC2 θ * toyG2 θ

/-- Positivity-shifted synthetic task 1 objective
$\hat{\ell}_1(\theta) = \tilde{\ell}_1(\theta) + 30$. -/
noncomputable def toyHatL1 (θ : Fin 2 → ℝ) : ℝ := toyTildeL1 θ + 30

/-- Positivity-shifted synthetic task 2 objective
$\hat{\ell}_2(\theta) = \tilde{\ell}_2(\theta) + 30$. -/
noncomputable def toyHatL2 (θ : Fin 2 → ℝ) : ℝ := toyTildeL2 θ + 30

/-- First scaled synthetic two-task loss from Appendix B.1 (`SIMS.tex:2842`):
$(\ell_1(\theta), \ell_2(\theta)) = (0.1 \hat{\ell}_1(\theta), \hat{\ell}_2(\theta))$
(relative scale ratio $1:10$). -/
noncomputable def toyLoss10To1 : Fin 2 → (Fin 2 → ℝ) → ℝ :=
  ![fun θ ↦ (1 / 10 : ℝ) * toyHatL1 θ, toyHatL2]

/-- Second scaled synthetic two-task loss from Appendix B.1 (`SIMS.tex:2845`):
$(\ell_1(\theta), \ell_2(\theta)) = (\hat{\ell}_1(\theta), 0.1 \hat{\ell}_2(\theta))$
(relative scale ratio $10:1$). -/
noncomputable def toyLoss1To10 : Fin 2 → (Fin 2 → ℝ) → ℝ :=
  ![toyHatL1, fun θ ↦ (1 / 10 : ℝ) * toyHatL2 θ]

/-- The second synthetic loss is obtained from the first synthetic loss via positive task-wise
rescaling by $(10, 1/10)$. -/
theorem toyLoss1To10_eq_rescaledLoss :
    toyLoss1To10 = rescaledLoss ![10, (1 / 10 : ℝ)] toyLoss10To1 := by
  ext i θ; fin_cases i <;> simp [toyLoss1To10, toyLoss10To1, rescaledLoss]

private theorem toyScaleVec_pos (i : Fin 2) : 0 < (![10, (1 / 10 : ℝ)] : Fin 2 → ℝ) i := by
  fin_cases i <;> norm_num

/-- Pareto optimality is identical for the $1:10$ and $10:1$ scaled synthetic two-task problems. -/
theorem isParetoOptimal_toyLoss1To10_iff (θ : Fin 2 → ℝ) :
    IsParetoOptimal toyLoss1To10 θ ↔ IsParetoOptimal toyLoss10To1 θ := by
  rw [toyLoss1To10_eq_rescaledLoss]; exact isParetoOptimal_rescaledLoss_iff toyScaleVec_pos

/-- Weak Pareto optimality is identical for the $1:10$ and $10:1$ scaled synthetic two-task
problems. -/
theorem isWeaklyParetoOptimal_toyLoss1To10_iff (θ : Fin 2 → ℝ) :
    IsWeaklyParetoOptimal toyLoss1To10 θ ↔ IsWeaklyParetoOptimal toyLoss10To1 θ := by
  rw [toyLoss1To10_eq_rescaledLoss]; exact isWeaklyParetoOptimal_rescaledLoss_iff toyScaleVec_pos

/-- The Pareto solution set of the illustrative two-task benchmark is invariant between the $1:10$
and $10:1$ scaling configurations. -/
theorem paretoSet_toyLoss1To10_eq_toyLoss10To1 :
    paretoSet toyLoss1To10 = paretoSet toyLoss10To1 := by
  rw [toyLoss1To10_eq_rescaledLoss]; exact paretoSet_rescaledLoss toyLoss10To1 toyScaleVec_pos

/-- Average relative multi-task performance improvement
$\Delta_b = \frac{1}{T} \sum_{i=1}^T \frac{1}{K_i} \sum_{j=1}^{K_i}
\frac{(-1)^{s_{i,j}} (M_{i,j}^p - M_{i,j}^{\mathrm{base}})}{M_{i,j}^{\mathrm{base}}}$
over a baseline method. -/
noncomputable def deltaB {T : ℕ} (K : Fin T → ℕ) (s : ∀ i : Fin T, Fin (K i) → ℕ)
    (Mp Mbase : ∀ i : Fin T, Fin (K i) → ℝ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ i : Fin T, (K i : ℝ)⁻¹ *
    ∑ j : Fin (K i), (-1 : ℝ) ^ (s i j) * (Mp i j - Mbase i j) / Mbase i j
theorem deltaB_def {T : ℕ} (K : Fin T → ℕ) (s : ∀ i : Fin T, Fin (K i) → ℕ)
    (Mp Mbase : ∀ i : Fin T, Fin (K i) → ℝ) :
    deltaB K s Mp Mbase =
      (T : ℝ)⁻¹ * ∑ i : Fin T, (K i : ℝ)⁻¹ *
        ∑ j : Fin (K i), (-1 : ℝ) ^ (s i j) * (Mp i j - Mbase i j) / Mbase i j := rfl
@[simp, grind =]
theorem deltaB_self_eq_zero {T : ℕ} (K : Fin T → ℕ) (s : ∀ i : Fin T, Fin (K i) → ℕ)
    (Mbase : ∀ i : Fin T, Fin (K i) → ℝ) :
    deltaB K s Mbase Mbase = 0 := by simp [deltaB]

/-- Low-Rank Adaptation (LoRA) forward pass $h = W_0 x + s B A x$ for a frozen weight matrix
$W_0 \in \mathbb{R}^{d \times k}$, low-rank factors $B \in \mathbb{R}^{d \times r}$ and
$A \in \mathbb{R}^{r \times k}$, and scaling factor $s \in \mathbb{R}$. -/
def loraForward {d k r : ℕ} (W0 : Matrix (Fin d) (Fin k) ℝ)
    (B : Matrix (Fin d) (Fin r) ℝ) (A : Matrix (Fin r) (Fin k) ℝ)
    (s : ℝ) (x : Fin k → ℝ) : Fin d → ℝ :=
  W0.mulVec x + s • (B * A).mulVec x
theorem loraForward_def {d k r : ℕ} (W0 : Matrix (Fin d) (Fin k) ℝ)
    (B : Matrix (Fin d) (Fin r) ℝ) (A : Matrix (Fin r) (Fin k) ℝ)
    (s : ℝ) (x : Fin k → ℝ) :
    loraForward W0 B A s x = W0.mulVec x + s • (B * A).mulVec x := rfl
@[simp, grind =]
theorem loraForward_zero_scale {d k r : ℕ} (W0 : Matrix (Fin d) (Fin k) ℝ)
    (B : Matrix (Fin d) (Fin r) ℝ) (A : Matrix (Fin r) (Fin k) ℝ) (x : Fin k → ℝ) :
    loraForward W0 B A 0 x = W0.mulVec x := by simp [loraForward]

/-- Equivalence between `loraForward W0 B A s x` and matrix-vector multiplication by the adapted
weight matrix $W_0 + s (B A)$. -/
theorem loraForward_eq_add_mulVec {d k r : ℕ} (W0 : Matrix (Fin d) (Fin k) ℝ)
    (B : Matrix (Fin d) (Fin r) ℝ) (A : Matrix (Fin r) (Fin k) ℝ)
    (s : ℝ) (x : Fin k → ℝ) :
    loraForward W0 B A s x = (W0 + s • (B * A)).mulVec x := by
  rw [loraForward, Matrix.add_mulVec, Matrix.smul_mulVec]

end IllustrativeExampleAndMetrics

end Papers.arxiv_2609_12599
