module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikram Adhikary, Md Abu Talhamainuddin
   Ansary, "One-parameter Filled Function Method for Non-convex Multi-objective Optimization
   Problems", arXiv:2603.29338, https://arxiv.org/abs/2603.29338. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Multiobjective.LocalCriticality

import PaperLib.Optimization.Multiobjective.ProperEfficiency
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Preliminaries for One-Parameter Multi-Objective Filled Functions

This module formalizes Section 2 (`\label{sec_pre}`, lines 217–266) of Bikram Adhikary and
Md Abu Talhamainuddin Ansary, *"One-parameter Filled Function Method for Non-convex Multi-objective
Optimization Problems"* (`arXiv:2603.29338`, `3rd_paper_OMAS.tex`), reusing the multiobjective
dominance, Pareto efficiency, weighted-sum scalarization, Pareto criticality, and front machinery
of `PaperLib.Optimization.Multiobjective`:

- **Index sets and nonnegative orthants**: `idxFinset` ($\mathfrak{I}_p = \{1, \dots, p\}$) and
  `nonnegOrthant` ($\mathbb{R}_{\ge}^p$), with membership, convexity, closedness, and
  nonzero-vector positivity lemmas.
- **Ideal solutions and Pareto optimality**: `IsIdealSolution` and `IsIdealSolution.isEfficient`,
  alongside canonical `Multiobjective.IsEfficient`, `Multiobjective.IsWeaklyEfficient`,
  `Multiobjective.IsLocallyEfficient`, `Multiobjective.IsLocallyWeaklyEfficient`,
  `Multiobjective.paretoFront`, `Multiobjective.weakParetoSet`, and
  `Multiobjective.weakParetoFront`.
- **First-order necessary conditions for weak efficiency**:
  `isLocallyWeaklyEfficient_univ_of_mem_interior`, `firstOrder_necessary_localWeaklyEfficient`,
  `firstOrder_necessary_weaklyEfficient`, and their `ContDiff ℝ 1` specializations.
- **Interior critical points and convex sufficiency**: `IsInteriorCriticalPoint`,
  `isInteriorCriticalPoint_iff_exists_nonneg_ne_zero`,
  `isWeaklyEfficient_of_isInteriorCriticalPoint_convex`, and
  `isEfficient_of_isInteriorCriticalPoint_strictConvex`.
- **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: a strictly convex bi-objective quadratic
  witness on a closed ball exercising interior criticality, strict-convex Pareto efficiency, and
  first-order necessity with nonzero opposing gradients, together with a boundary witness showing
  sharpness of the interior hypothesis.

## Main declarations

- `idxFinset`, `idxFinset_def`, `mem_idxFinset_iff`, `card_idxFinset`, `idxFinset_nonempty_iff`.
- `nonnegOrthant`, `nonnegOrthant_def`, `mem_nonnegOrthant_iff`,
  `exists_pos_of_mem_nonnegOrthant_ne_zero`, `sum_pos_of_mem_nonnegOrthant_ne_zero`.
- `IsIdealSolution`, `isIdealSolution_def`, `isIdealSolution_iff`, `IsIdealSolution.isEfficient`,
  `IsIdealSolution.isWeaklyEfficient`.
- `isLocallyWeaklyEfficient_univ_of_mem_interior`,
  `isLocallyWeaklyEfficient_iff_univ_of_mem_interior`.
- `firstOrder_necessary_localWeaklyEfficient`, `firstOrder_necessary_weaklyEfficient`,
  `firstOrder_necessary_localWeaklyEfficient_of_contDiff`,
  `firstOrder_necessary_weaklyEfficient_of_contDiff`.
- `IsInteriorCriticalPoint`, `isInteriorCriticalPoint_def`, `isInteriorCriticalPoint_iff`,
  `isInteriorCriticalPoint_iff_exists_nonneg_ne_zero`,
  `isWeaklyEfficient_of_isInteriorCriticalPoint_convex`,
  `isEfficient_of_isInteriorCriticalPoint_strictConvex`.
- `euclidean_fin_two_strictConvex_critical_witness`,
  `euclidean_fin_two_boundary_sharpness_witness`.

## Source correspondence

Anchored to `3rd_paper_OMAS.tex`, Section 2 (`\label{sec_pre}`,
lines 217–266):

- Lines 218–224 ($\mathfrak{I}_p$, $\mathbb{R}_{\ge}^p$): `idxFinset`, `nonnegOrthant`.
- Lines 235–236 (ideal solution): `IsIdealSolution`, `IsIdealSolution.isEfficient`.
- Lines 238–251 (global/local (weak) efficient solutions, convex local-to-global collapse, and
  Pareto sets/fronts): reused from `PaperLib.Optimization.Multiobjective.Basic`,
  `PaperLib.Optimization.Multiobjective.Simplicial`, and
  `PaperLib.Optimization.Multiobjective.LocalCriticality` (`IsEfficient`, `IsWeaklyEfficient`,
  `IsLocallyEfficient`, `IsLocallyWeaklyEfficient`, `IsLocallyEfficient.isEfficient_of_convex`,
  `IsLocallyWeaklyEfficient.isWeaklyEfficient_of_convex`, `paretoSet`, `paretoFront`,
  `weakParetoSet`, `weakParetoFront`, `isLocallyEfficient_iff_exists_ball_pos`,
  `isLocallyWeaklyEfficient_iff_exists_ball_pos`).
- Lines 255–261 (`\label{theorem1.1}`, `\eqref{eq1.2}`):
  `isLocallyWeaklyEfficient_univ_of_mem_interior`, `firstOrder_necessary_localWeaklyEfficient`,
  `firstOrder_necessary_weaklyEfficient`, `firstOrder_necessary_localWeaklyEfficient_of_contDiff`,
  `firstOrder_necessary_weaklyEfficient_of_contDiff`.
- Lines 263–265 (critical points and convex / strict-convex sufficiency):
  `IsInteriorCriticalPoint`, `isInteriorCriticalPoint_iff_exists_nonneg_ne_zero`,
  `isWeaklyEfficient_of_isInteriorCriticalPoint_convex`,
  `isEfficient_of_isInteriorCriticalPoint_strictConvex`.
-/

public section

namespace Papers.arxiv_2603_29338

open Filter Multiobjective Topology
open scoped RealInnerProductSpace

/-! ### Index sets and nonnegative orthants -/

section IndexAndOrthant

/-- Index set `{1, 2, ..., p}` represented as `Finset.Icc 1 p`. -/
def idxFinset (p : ℕ) : Finset ℕ := Finset.Icc 1 p

/-- Definitional equality for `idxFinset`. -/
theorem idxFinset_def (p : ℕ) : idxFinset p = Finset.Icc 1 p := by rfl

/-- Membership characterization for `idxFinset`. -/
@[simp, grind =]
theorem mem_idxFinset_iff {p k : ℕ} : k ∈ idxFinset p ↔ 1 ≤ k ∧ k ≤ p := by
  exact Finset.mem_Icc

/-- Cardinality of `idxFinset p`. -/
@[simp]
theorem card_idxFinset (p : ℕ) : (idxFinset p).card = p := by
  simp [idxFinset_def]

/-- `idxFinset p` is nonempty if and only if `0 < p`. -/
theorem idxFinset_nonempty_iff {p : ℕ} : (idxFinset p).Nonempty ↔ 0 < p := by
  simp [idxFinset_def, Nat.succ_le_iff]

/-- The nonnegative orthant `{y : Fin p → ℝ | ∀ i, 0 ≤ y i}` in `ℝ^p`. -/
def nonnegOrthant (p : ℕ) : Set (Fin p → ℝ) := {y | ∀ i, 0 ≤ y i}

/-- Definitional equality for `nonnegOrthant`. -/
theorem nonnegOrthant_def (p : ℕ) : nonnegOrthant p = {y | ∀ i, 0 ≤ y i} := by rfl

/-- Membership characterization for `nonnegOrthant`. -/
@[simp, grind =]
theorem mem_nonnegOrthant_iff {p : ℕ} {y : Fin p → ℝ} :
    y ∈ nonnegOrthant p ↔ ∀ i, 0 ≤ y i := by
  rfl

/-- The zero vector belongs to `nonnegOrthant p`. -/
theorem zero_mem_nonnegOrthant (p : ℕ) : (0 : Fin p → ℝ) ∈ nonnegOrthant p := by
  intro _; exact le_rfl

/-- `nonnegOrthant p` is convex in `Fin p → ℝ`. -/
theorem convex_nonnegOrthant (p : ℕ) : Convex ℝ (nonnegOrthant p) := by
  intro x hx y hy a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- `nonnegOrthant p` is closed in `Fin p → ℝ`. -/
theorem isClosed_nonnegOrthant (p : ℕ) : IsClosed (nonnegOrthant p) := by
  rw [show nonnegOrthant p = ⋂ i : Fin p, {y : Fin p → ℝ | 0 ≤ y i} by ext y; simp]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

/-- Every nonzero vector in `nonnegOrthant p` has at least one strictly positive coordinate. -/
theorem exists_pos_of_mem_nonnegOrthant_ne_zero {p : ℕ} {η : Fin p → ℝ}
    (hη : η ∈ nonnegOrthant p) (hne : η ≠ 0) : ∃ i, 0 < η i := by
  by_contra hall
  push Not at hall
  exact hne (funext fun i ↦ le_antisymm (hall i) (hη i))

/-- Every nonzero vector in `nonnegOrthant p` has strictly positive coordinate sum. -/
theorem sum_pos_of_mem_nonnegOrthant_ne_zero {p : ℕ} {η : Fin p → ℝ}
    (hη : η ∈ nonnegOrthant p) (hne : η ≠ 0) : 0 < ∑ i, η i := by
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_mem_nonnegOrthant_ne_zero hη hne
  exact lt_of_lt_of_le hi₀
    (Finset.single_le_sum (fun i _ ↦ hη i) (Finset.mem_univ i₀))

end IndexAndOrthant

/-! ### Ideal solutions -/

section IdealSolution

/-- `y` is an ideal solution of minimizing `Φ : U → Fin m → ℝ` over `Ω : Set U` if `y ∈ Ω` and
`y` simultaneously minimizes every objective component `z ↦ Φ z j` on `Ω`. -/
def IsIdealSolution {U : Type*} {m : ℕ} (Ω : Set U) (Φ : U → Fin m → ℝ) (y : U) : Prop :=
  y ∈ Ω ∧ ∀ j, IsMinOn (fun z ↦ Φ z j) Ω y

/-- Definitional equality for `IsIdealSolution`. -/
theorem isIdealSolution_def {U : Type*} {m : ℕ} (Ω : Set U) (Φ : U → Fin m → ℝ) (y : U) :
    IsIdealSolution Ω Φ y = (y ∈ Ω ∧ ∀ j, IsMinOn (fun z ↦ Φ z j) Ω y) := by
  rfl

/-- Logical characterization of `IsIdealSolution`. -/
@[simp, grind =]
theorem isIdealSolution_iff {U : Type*} {m : ℕ} {Ω : Set U} {Φ : U → Fin m → ℝ} {y : U} :
    IsIdealSolution Ω Φ y ↔ y ∈ Ω ∧ ∀ j, IsMinOn (fun z ↦ Φ z j) Ω y := by
  rfl

/-- Feasibility projection for `IsIdealSolution`. -/
theorem IsIdealSolution.mem {U : Type*} {m : ℕ} {Ω : Set U} {Φ : U → Fin m → ℝ} {y : U}
    (h : IsIdealSolution Ω Φ y) : y ∈ Ω := by
  exact h.1

/-- Componentwise minimization projection for `IsIdealSolution`. -/
theorem IsIdealSolution.isMinOn {U : Type*} {m : ℕ} {Ω : Set U} {Φ : U → Fin m → ℝ} {y : U}
    (h : IsIdealSolution Ω Φ y) (j : Fin m) : IsMinOn (fun z ↦ Φ z j) Ω y := by
  exact h.2 j

/-- Every ideal solution is Pareto efficient on `Ω`. -/
theorem IsIdealSolution.isEfficient {U : Type*} {m : ℕ} {Ω : Set U} {Φ : U → Fin m → ℝ} {y : U}
    (h : IsIdealSolution Ω Φ y) : IsEfficient Ω Φ y := by
  exact isEfficient_of_forall_isMinOn h.1 h.2

/-- For `0 < m`, every ideal solution is weakly Pareto efficient on `Ω`. -/
theorem IsIdealSolution.isWeaklyEfficient {U : Type*} {m : ℕ} (hm : 0 < m) {Ω : Set U}
    {Φ : U → Fin m → ℝ} {y : U} (h : IsIdealSolution Ω Φ y) : IsWeaklyEfficient Ω Φ y := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact h.isEfficient.isWeaklyEfficient

end IdealSolution

/-! ### Interior local weak efficiency and first-order necessary conditions -/

section FirstOrderNecessity

/-- If `yStar` lies in `interior Ω` and is locally weakly Pareto efficient for `Φ` on `Ω`, then
`yStar` is locally weakly Pareto efficient for `Φ` on `Set.univ`. -/
theorem isLocallyWeaklyEfficient_univ_of_mem_interior {U ι α : Type*} [TopologicalSpace U]
    [LT α] {Ω : Set U} {Φ : U → ι → α} {yStar : U} (hy : yStar ∈ interior Ω)
    (hloc : IsLocallyWeaklyEfficient Ω Φ yStar) :
    IsLocallyWeaklyEfficient Set.univ Φ yStar := by
  obtain ⟨_, N, hN, hWN⟩ := isLocallyWeaklyEfficient_iff.mp hloc
  refine isLocallyWeaklyEfficient_iff.mpr
    ⟨Set.mem_univ yStar, Ω ∩ N, Filter.inter_mem (mem_interior_iff_mem_nhds.mp hy) hN, ?_⟩
  simpa only [Set.univ_inter] using hWN

/-- When `yStar ∈ interior Ω`, local weak Pareto efficiency on `Ω` coincides with unconstrained
local weak Pareto efficiency on `Set.univ`. -/
theorem isLocallyWeaklyEfficient_iff_univ_of_mem_interior {U ι α : Type*} [TopologicalSpace U]
    [LT α] {Ω : Set U} {Φ : U → ι → α} {yStar : U} (hy : yStar ∈ interior Ω) :
    IsLocallyWeaklyEfficient Ω Φ yStar ↔ IsLocallyWeaklyEfficient Set.univ Φ yStar :=
  ⟨isLocallyWeaklyEfficient_univ_of_mem_interior hy,
    fun huniv ↦ huniv.of_subset (Set.subset_univ Ω) (interior_subset hy)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **First-order necessary condition for interior local weak Pareto efficiency**: if `2 ≤ m`,
`yStar ∈ interior Ω` is locally weakly Pareto efficient for `Φ` on `Ω`, and every component
`y ↦ Φ y k` is Fréchet differentiable at `yStar`, then there exists a nonzero multiplier vector
`η ∈ nonnegOrthant m` such that `∑ k, η k • gradient (fun y ↦ Φ y k) yStar = 0`. -/
theorem firstOrder_necessary_localWeaklyEfficient {m : ℕ} (hm : 2 ≤ m) {Ω : Set E}
    {Φ : E → Fin m → ℝ} {yStar : E} (hy : yStar ∈ interior Ω)
    (hloc : IsLocallyWeaklyEfficient Ω Φ yStar)
    (hdiff : ∀ k, DifferentiableAt ℝ (fun y ↦ Φ y k) yStar) :
    ∃ η ∈ nonnegOrthant m, η ≠ 0 ∧ ∑ k, η k • gradient (fun y ↦ Φ y k) yStar = 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hm⟩⟩
  have hcrit : IsParetoCritical Φ yStar :=
    (isLocallyWeaklyEfficient_univ_of_mem_interior hy hloc).isParetoCritical hdiff
  obtain ⟨η, hη_nn, hη_sum, hη_grad⟩ := isParetoCritical_iff_gradient.mp hcrit
  refine ⟨η, hη_nn, fun h0 ↦ ?_, hη_grad⟩
  simp only [h0, Pi.zero_apply, Finset.sum_const_zero] at hη_sum
  exact zero_ne_one hη_sum

/-- **First-order necessary condition for weak Pareto efficiency**: if `2 ≤ m`, `yStar ∈ interior Ω`
is weakly Pareto efficient for `Φ` on `Ω`, and every component `y ↦ Φ y k` is Fréchet
differentiable at `yStar`, then there exists a nonzero multiplier vector `η ∈ nonnegOrthant m`
such that `∑ k, η k • gradient (fun y ↦ Φ y k) yStar = 0`. -/
theorem firstOrder_necessary_weaklyEfficient {m : ℕ} (hm : 2 ≤ m) {Ω : Set E}
    {Φ : E → Fin m → ℝ} {yStar : E} (hy : yStar ∈ interior Ω)
    (hweak : IsWeaklyEfficient Ω Φ yStar)
    (hdiff : ∀ k, DifferentiableAt ℝ (fun y ↦ Φ y k) yStar) :
    ∃ η ∈ nonnegOrthant m, η ≠ 0 ∧ ∑ k, η k • gradient (fun y ↦ Φ y k) yStar = 0 :=
  firstOrder_necessary_localWeaklyEfficient hm hy hweak.isLocallyWeaklyEfficient hdiff

/-- `C^1` version of `firstOrder_necessary_localWeaklyEfficient` assuming `ContDiff ℝ 1` on each
objective component. -/
theorem firstOrder_necessary_localWeaklyEfficient_of_contDiff {m : ℕ} (hm : 2 ≤ m) {Ω : Set E}
    {Φ : E → Fin m → ℝ} {yStar : E} (hy : yStar ∈ interior Ω)
    (hloc : IsLocallyWeaklyEfficient Ω Φ yStar)
    (hΦ : ∀ k, ContDiff ℝ 1 (fun y ↦ Φ y k)) :
    ∃ η ∈ nonnegOrthant m, η ≠ 0 ∧ ∑ k, η k • gradient (fun y ↦ Φ y k) yStar = 0 :=
  firstOrder_necessary_localWeaklyEfficient hm hy hloc
    fun k ↦ (hΦ k).differentiable (by decide) yStar

/-- `C^1` version of `firstOrder_necessary_weaklyEfficient` assuming `ContDiff ℝ 1` on each
objective component. -/
theorem firstOrder_necessary_weaklyEfficient_of_contDiff {m : ℕ} (hm : 2 ≤ m) {Ω : Set E}
    {Φ : E → Fin m → ℝ} {yStar : E} (hy : yStar ∈ interior Ω)
    (hweak : IsWeaklyEfficient Ω Φ yStar) (hΦ : ∀ k, ContDiff ℝ 1 (fun y ↦ Φ y k)) :
    ∃ η ∈ nonnegOrthant m, η ≠ 0 ∧ ∑ k, η k • gradient (fun y ↦ Φ y k) yStar = 0 :=
  firstOrder_necessary_weaklyEfficient hm hy hweak
    fun k ↦ (hΦ k).differentiable (by decide) yStar

end FirstOrderNecessity

/-! ### Interior critical points and convex / strict-convex sufficiency -/

section CriticalPointsAndConvexSufficiency

/-- `y` is an interior Pareto-critical point of `Φ` on `Ω` if `y ∈ interior Ω` and
`IsParetoCritical Φ y`. -/
def IsInteriorCriticalPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (Ω : Set E) (Φ : E → Fin m → ℝ) (y : E) : Prop :=
  y ∈ interior Ω ∧ IsParetoCritical Φ y

/-- Definitional equality for `IsInteriorCriticalPoint`. -/
theorem isInteriorCriticalPoint_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (Ω : Set E) (Φ : E → Fin m → ℝ) (y : E) :
    IsInteriorCriticalPoint Ω Φ y = (y ∈ interior Ω ∧ IsParetoCritical Φ y) := by
  rfl

/-- Logical characterization of `IsInteriorCriticalPoint`. -/
@[simp, grind =]
theorem isInteriorCriticalPoint_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {Ω : Set E} {Φ : E → Fin m → ℝ} {y : E} :
    IsInteriorCriticalPoint Ω Φ y ↔ y ∈ interior Ω ∧ IsParetoCritical Φ y := by
  rfl

/-- Interior membership projection for `IsInteriorCriticalPoint`. -/
theorem IsInteriorCriticalPoint.mem_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {Ω : Set E} {Φ : E → Fin m → ℝ} {y : E}
    (h : IsInteriorCriticalPoint Ω Φ y) : y ∈ interior Ω := by
  exact h.1

/-- Feasibility projection for `IsInteriorCriticalPoint`. -/
theorem IsInteriorCriticalPoint.mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {Ω : Set E} {Φ : E → Fin m → ℝ} {y : E} (h : IsInteriorCriticalPoint Ω Φ y) : y ∈ Ω := by
  exact interior_subset h.1

/-- Pareto-criticality projection for `IsInteriorCriticalPoint`. -/
theorem IsInteriorCriticalPoint.isParetoCritical {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {Ω : Set E} {Φ : E → Fin m → ℝ} {y : E}
    (h : IsInteriorCriticalPoint Ω Φ y) : IsParetoCritical Φ y := by
  exact h.2

/-- If a direction `s` has strictly negative inner product with every component gradient at `y`,
then `y` is not Pareto critical (and in particular not an interior critical point on `Ω`). -/
theorem not_isParetoCritical_of_forall_inner_gradient_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ} {Φ : E → Fin m → ℝ} {y s : E}
    (hdesc : ∀ k, ⟪s, gradient (fun z ↦ Φ z k) y⟫ < 0) :
    ¬ IsParetoCritical Φ y := by
  intro hcrit
  obtain ⟨w, hw_nn, hw_sum, hw_grad⟩ := isParetoCritical_iff_gradient.mp hcrit
  have hw_pos : ∃ k₀, 0 < w k₀ := by
    by_contra hall
    push Not at hall
    have h0 : ∑ k, w k = 0 := Finset.sum_eq_zero fun k _ ↦ le_antisymm (hall k) (hw_nn k)
    linarith
  obtain ⟨k₀, hk₀⟩ := hw_pos
  have hsum_neg : ∑ k, w k * ⟪s, gradient (fun z ↦ Φ z k) y⟫ < 0 := by
    have hlt : ∑ k : Fin m, w k * ⟪s, gradient (fun z ↦ Φ z k) y⟫ < ∑ _k : Fin m, (0 : ℝ) :=
      Finset.sum_lt_sum (fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw_nn k) (hdesc k).le)
        ⟨k₀, Finset.mem_univ k₀, mul_neg_of_pos_of_neg hk₀ (hdesc k₀)⟩
    simpa only [Finset.sum_const_zero] using hlt
  have hsum_zero : ∑ k, w k * ⟪s, gradient (fun z ↦ Φ z k) y⟫ = 0 := by
    have h0 : ⟪s, ∑ k, w k • gradient (fun z ↦ Φ z k) y⟫ = 0 := by
      rw [hw_grad, inner_zero_right]
    simpa [inner_sum, real_inner_smul_right] using h0
  linarith

/-- If a direction `s` has strictly negative inner product with every component gradient at `y`,
then `y` is not an interior critical point of `Φ` on `Ω`. -/
theorem not_isInteriorCriticalPoint_of_forall_inner_gradient_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ} {Ω : Set E} {Φ : E → Fin m → ℝ} {y s : E}
    (hdesc : ∀ k, ⟪s, gradient (fun z ↦ Φ z k) y⟫ < 0) :
    ¬ IsInteriorCriticalPoint Ω Φ y :=
  fun hcrit ↦ not_isParetoCritical_of_forall_inner_gradient_neg hdesc hcrit.isParetoCritical

/-- Characterization of `IsInteriorCriticalPoint` on a real Hilbert space in terms of a nonzero
nonnegative multiplier vector `η ∈ nonnegOrthant m` annihilating the weighted gradient sum. -/
theorem isInteriorCriticalPoint_iff_exists_nonneg_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ} {Ω : Set E} {Φ : E → Fin m → ℝ} {y : E} :
    IsInteriorCriticalPoint Ω Φ y ↔
      y ∈ interior Ω ∧
        ∃ η ∈ nonnegOrthant m, η ≠ 0 ∧ ∑ k, η k • gradient (fun z ↦ Φ z k) y = 0 := by
  rw [isInteriorCriticalPoint_iff, isParetoCritical_iff_gradient]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨w, hw_nn, hw_sum, hw_grad⟩
    refine ⟨w, hw_nn, fun h0 ↦ ?_, hw_grad⟩
    simp only [h0, Pi.zero_apply, Finset.sum_const_zero] at hw_sum
    exact zero_ne_one hw_sum
  · rintro ⟨η, hη_mem, hη_ne, hη_grad⟩
    set S : ℝ := ∑ k, η k
    have hS : 0 < S := sum_pos_of_mem_nonnegOrthant_ne_zero hη_mem hη_ne
    refine ⟨fun k ↦ S⁻¹ * η k, fun k ↦ mul_nonneg (inv_nonneg.mpr hS.le) (hη_mem k), ?_, ?_⟩
    · rw [← Finset.mul_sum, inv_mul_cancel₀ hS.ne']
    · calc
        ∑ k, (S⁻¹ * η k) • gradient (fun z ↦ Φ z k) y
            = ∑ k, S⁻¹ • (η k • gradient (fun z ↦ Φ z k) y) :=
          Finset.sum_congr rfl fun k _ ↦ mul_smul S⁻¹ (η k) _
        _ = S⁻¹ • ∑ k, η k • gradient (fun z ↦ Φ z k) y := Finset.smul_sum.symm
        _ = 0 := by rw [hη_grad, smul_zero]

/-- First-order tangent lower bound at a point `x` of differentiability for a function convex on
`Set.univ`. -/
private lemma add_fderiv_le_of_convexOn_univ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x : E}
    (hdiff : DifferentiableAt ℝ f x) (y : E) :
    f x + fderiv ℝ f x (y - x) ≤ f y := by
  have hγ_deriv : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) (fderiv ℝ f x (y - x)) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ_deriv (by simp)
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • (y - x)) - f x))
      (𝓝[>] 0) (𝓝 (fderiv ℝ f x (y - x))) := by
    simpa [smul_eq_mul] using hcomp.tendsto_slope_zero_right
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (f (x + t • (y - x)) - f x) ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
    have hconv : f (x + t • (y - x)) ≤ (1 - t) * f x + t * f y := by
      rw [hcomb]
      exact hf.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.mpr ht.2.le) ht.1.le
        (sub_add_cancel 1 t)
    have hsub : f (x + t • (y - x)) - f x ≤ t * (f y - f x) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr ht.1.le)
    rwa [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul] at hmul
  have hle : fderiv ℝ f x (y - x) ≤ f y - f x := le_of_tendsto hslope hbound
  linarith

/-- Strict first-order tangent lower bound at a point `x` of differentiability for a function
strictly convex on `Set.univ`. -/
private lemma add_fderiv_lt_of_strictConvexOn_univ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : StrictConvexOn ℝ Set.univ f) {x : E}
    (hdiff : DifferentiableAt ℝ f x) {y : E} (hyx : y ≠ x) :
    f x + fderiv ℝ f x (y - x) < f y := by
  let z : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have htan : f x + fderiv ℝ f x (z - x) ≤ f z :=
    add_fderiv_le_of_convexOn_univ hf.convexOn hdiff z
  have hstrict : f z < (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f y := by
    simpa only [smul_eq_mul] using hf.2 (Set.mem_univ x) (Set.mem_univ y) hyx.symm
      (by norm_num) (by norm_num) (by norm_num)
  have hzx : z - x = (1 / 2 : ℝ) • (y - x) := by
    dsimp only [z]; module
  rw [hzx, map_smul, smul_eq_mul] at htan
  linarith

/-- **Convex sufficiency for critical points**: if `2 ≤ m`, every component `y ↦ Φ y k` is
convex on `Set.univ` and Fréchet differentiable at `yStar`, and `IsInteriorCriticalPoint Ω Φ yStar`
holds, then `yStar` is weakly Pareto efficient on `Ω`. -/
theorem isWeaklyEfficient_of_isInteriorCriticalPoint_convex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (hm : 2 ≤ m) {Ω : Set E}
    {Φ : E → Fin m → ℝ} {yStar : E} (hΦ : ∀ k, ConvexOn ℝ Set.univ (fun y ↦ Φ y k))
    (hdiff : ∀ k, DifferentiableAt ℝ (fun y ↦ Φ y k) yStar)
    (hcrit : IsInteriorCriticalPoint Ω Φ yStar) :
    IsWeaklyEfficient Ω Φ yStar := by
  obtain ⟨hyInt, w, hw_nn, hw_sum, hw_fd⟩ := isInteriorCriticalPoint_iff.mp hcrit
  have : Nonempty (Fin m) := ⟨⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hm⟩⟩
  have hmin : IsMinOn (weightedObj w Φ) Set.univ yStar := by
    intro y _
    simp only [weightedObj_apply]
    have htan : ∀ k, w k * (Φ yStar k + fderiv ℝ (fun z ↦ Φ z k) yStar (y - yStar)) ≤
        w k * Φ y k := fun k ↦
      mul_le_mul_of_nonneg_left (add_fderiv_le_of_convexOn_univ (hΦ k) (hdiff k) y) (hw_nn k)
    have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun k _ ↦ htan k
    have hfd0 : ∑ k, w k * fderiv ℝ (fun z ↦ Φ z k) yStar (y - yStar) = 0 := by
      have hev := DFunLike.congr_fun hw_fd (y - yStar)
      simpa only [sum_apply, smul_apply, zero_apply, smul_eq_mul] using hev
    simp only [mul_add, Finset.sum_add_distrib, hfd0, add_zero] at hsum_le
    exact hsum_le
  have huniv : IsWeaklyEfficient Set.univ Φ yStar :=
    (isWeaklyEfficient_iff_exists_nonneg_sum_one_isMinOn convex_univ hΦ).mpr
      ⟨Set.mem_univ yStar, w, hw_nn, hw_sum, hmin⟩
  exact huniv.of_subset (Set.subset_univ Ω) (interior_subset hyInt)

/-- **Strict-convex sufficiency for critical points**: if `2 ≤ m`, every component `y ↦ Φ y k` is
strictly convex on `Set.univ` and Fréchet differentiable at `yStar`, and
`IsInteriorCriticalPoint Ω Φ yStar` holds, then `yStar` is Pareto efficient on `Ω`. -/
theorem isEfficient_of_isInteriorCriticalPoint_strictConvex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (hm : 2 ≤ m) {Ω : Set E}
    {Φ : E → Fin m → ℝ} {yStar : E} (hΦ : ∀ k, StrictConvexOn ℝ Set.univ (fun y ↦ Φ y k))
    (hdiff : ∀ k, DifferentiableAt ℝ (fun y ↦ Φ y k) yStar)
    (hcrit : IsInteriorCriticalPoint Ω Φ yStar) :
    IsEfficient Ω Φ yStar := by
  obtain ⟨hyInt, w, hw_nn, hw_sum, hw_fd⟩ := isInteriorCriticalPoint_iff.mp hcrit
  have : Nonempty (Fin m) := ⟨⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hm⟩⟩
  refine isEfficient_iff_eq_of_le.mpr ⟨interior_subset hyInt, fun y _ hle ↦ ?_⟩
  by_cases hy_eq : y = yStar
  · subst hy_eq; rfl
  · exfalso
    have hlt_fd : ∀ k, fderiv ℝ (fun z ↦ Φ z k) yStar (y - yStar) < 0 := fun k ↦ by
      have htan := add_fderiv_lt_of_strictConvexOn_univ (hΦ k) (hdiff k) hy_eq
      have hlek : Φ y k ≤ Φ yStar k := hle k
      linarith
    have hconv_fd : ∀ k, ConvexOn ℝ Set.univ
        (fun d : E ↦ fderiv ℝ (fun z ↦ Φ z k) yStar d) := fun k ↦
      ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ by simp only [map_add, map_smul, smul_eq_mul, le_rfl]⟩
    have hno : ¬ ∃ d ∈ (Set.univ : Set E), ∀ k, fderiv ℝ (fun z ↦ Φ z k) yStar d < 0 := by
      refine (not_exists_lt_iff_exists_nonneg_sum_one_nonneg convex_univ hconv_fd).mpr
        ⟨w, hw_nn, hw_sum, fun d _ ↦ ?_⟩
      have h0 := DFunLike.congr_fun hw_fd d
      simp only [sum_apply, smul_apply, zero_apply, smul_eq_mul] at h0
      exact h0.ge
    exact hno ⟨y - yStar, Set.mem_univ _, hlt_fd⟩

end CriticalPointsAndConvexSufficiency

/-! ### Concrete `EuclideanSpace ℝ (Fin 2)` witnesses -/

section Witnesses

private lemma strongConvexOn_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) :
    StrongConvexOn Set.univ (2 : ℝ) (fun x : E ↦ ‖x - c‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have hlin : ConvexOn ℝ Set.univ (fun x : E ↦ (-2 : ℝ) * ⟪x, c⟫ + ‖c‖ ^ 2) :=
    ((((-2 : ℝ) • (innerSL ℝ c)).toLinearMap.convexOn convex_univ).add
      (convexOn_const (‖c‖ ^ 2) convex_univ)).congr fun _ _ ↦ by simp [real_inner_comm]
  convert hlin using 1; ext x; rw [norm_sub_sq_real]; ring

private lemma hasGradientAt_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c x : E) :
    HasGradientAt (fun y : E ↦ ‖y - c‖ ^ 2) ((2 : ℝ) • (x - c)) x := by
  have hfd : HasFDerivAt (fun y : E ↦ ‖y - c‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - c)) x := by
    simpa [two_smul] using ((hasFDerivAt_id x).sub_const c).norm_sq
  refine hasGradientAt_iff_hasFDerivAt.mpr ?_
  have hdual : InnerProductSpace.toDual ℝ E ((2 : ℝ) • (x - c)) = (2 : ℝ) • innerSL ℝ (x - c) := by
    ext v; simp
  rwa [hdual]

/-- Concrete non-trivial witness on `EuclideanSpace ℝ (Fin 2)` with `Ω = Metric.closedBall 0 2`
and strictly convex quadratic objectives `Φ y = (‖y - (-1, 0)‖^2, ‖y - (1, 0)‖^2)`:
at `yStar = 0 ∈ interior Ω`, `IsInteriorCriticalPoint Ω Φ 0` holds with opposing nonzero
gradients, `isEfficient_of_isInteriorCriticalPoint_strictConvex` proves `IsEfficient Ω Φ 0`,
`firstOrder_necessary_weaklyEfficient` yields a nonzero multiplier vector in `nonnegOrthant 2`
annihilating the weighted gradient sum, and `0` is not an ideal solution. -/
theorem euclidean_fin_two_strictConvex_critical_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 0]
    let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let Φ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ :=
      fun y k ↦ if k = 0 then ‖y - c₀‖ ^ 2 else ‖y - c₁‖ ^ 2
    IsInteriorCriticalPoint Ω Φ 0 ∧
      IsEfficient Ω Φ 0 ∧
      (∃ η ∈ nonnegOrthant 2, η ≠ 0 ∧ ∑ k, η k • gradient (fun y ↦ Φ y k) 0 = 0) ∧
      gradient (fun y ↦ Φ y 0) 0 ≠ 0 ∧
      gradient (fun y ↦ Φ y 1) 0 ≠ 0 ∧
      ¬ IsIdealSolution Ω Φ 0 := by
  intro Ω c₀ c₁ Φ
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Ω :=
    (Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall)
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 2))
  have hsc : ∀ k : Fin 2, StrictConvexOn ℝ Set.univ (fun y ↦ Φ y k) := fun k ↦ by
    fin_cases k
    · simpa [Φ] using (strongConvexOn_norm_sub_sq c₀).strictConvexOn (by norm_num)
    · simpa [Φ] using (strongConvexOn_norm_sub_sq c₁).strictConvexOn (by norm_num)
  have hcd : ∀ k : Fin 2, ContDiff ℝ 1 (fun y ↦ Φ y k) := fun k ↦ by
    fin_cases k
    · exact (((contDiff_id.sub contDiff_const).norm_sq ℝ).of_le le_top :
        ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - c₀‖ ^ 2))
    · exact (((contDiff_id.sub contDiff_const).norm_sq ℝ).of_le le_top :
        ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - c₁‖ ^ 2))
  have hdiff : ∀ k : Fin 2, DifferentiableAt ℝ (fun y ↦ Φ y k) 0 := fun k ↦
    (hcd k).differentiable (by decide) 0
  have hg0 : HasGradientAt (fun y ↦ Φ y 0) ((-2 : ℝ) • c₀) 0 := by
    simpa [Φ, zero_sub, smul_neg, neg_smul] using hasGradientAt_norm_sq_sub c₀ 0
  have hg1 : HasGradientAt (fun y ↦ Φ y 1) ((-2 : ℝ) • c₁) 0 := by
    simpa [Φ, zero_sub, smul_neg, neg_smul] using hasGradientAt_norm_sq_sub c₁ 0
  have hgrad0 : gradient (fun y ↦ Φ y 0) 0 = (-2 : ℝ) • c₀ := hg0.gradient
  have hgrad1 : gradient (fun y ↦ Φ y 1) 0 = (-2 : ℝ) • c₁ := hg1.gradient
  have hcrit : IsInteriorCriticalPoint Ω Φ 0 := by
    rw [isInteriorCriticalPoint_iff_exists_nonneg_ne_zero]
    refine ⟨h0_int, ![1 / 2, 1 / 2], fun k ↦ by fin_cases k <;> norm_num, ?_, ?_⟩
    · intro h0
      have := congrFun h0 0
      norm_num at this
    · rw [Fin.sum_univ_two, hgrad0, hgrad1]
      ext i
      fin_cases i <;> simp [c₀, c₁]
  have hEff : IsEfficient Ω Φ 0 :=
    isEfficient_of_isInteriorCriticalPoint_strictConvex (by decide : 2 ≤ 2) hsc hdiff hcrit
  have hWeak : IsWeaklyEfficient Ω Φ 0 := hEff.isWeaklyEfficient
  have hNec := firstOrder_necessary_weaklyEfficient (by decide : 2 ≤ 2) h0_int hWeak hdiff
  refine ⟨hcrit, hEff, hNec, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hgrad0.symm.trans h0)
    simp [c₀] at this
  · intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hgrad1.symm.trans h0)
    simp [c₁] at this
  · intro hIdeal
    have hc0_mem : c₀ ∈ Ω := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖c₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [c₀, Fin.sum_univ_two]
      nlinarith [norm_nonneg c₀]
    have hmin : Φ 0 0 ≤ Φ c₀ 0 := (hIdeal.isMinOn 0) hc0_mem
    simp only [Φ, Fin.isValue, ↓reduceIte, zero_sub, norm_neg, sub_self, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hmin
    have hsq : ‖c₀‖ ^ 2 = 0 := by nlinarith [norm_nonneg c₀]
    have hc0_0 : c₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc0_0
    simp [c₀] at this

/-- Sharpness witness for the interior hypothesis `yStar ∈ interior Ω` in
`firstOrder_necessary_weaklyEfficient`: on the closed unit ball `Ω = Metric.closedBall 0 1` in
`EuclideanSpace ℝ (Fin 2)` with `Φ y = (-y 0, -y 0)`, the boundary point `yStar = (1, 0)` is
weakly Pareto efficient on `Ω` yet fails both `yStar ∈ interior Ω` and the KKT stationarity
conclusion. -/
theorem euclidean_fin_two_boundary_sharpness_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let yStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let Φ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun y _ ↦ -y 0
    IsWeaklyEfficient Ω Φ yStar ∧
      yStar ∉ interior Ω ∧
      ¬ ∃ η ∈ nonnegOrthant 2, η ≠ 0 ∧ ∑ k, η k • gradient (fun y ↦ Φ y k) yStar = 0 := by
  intro Ω yStar Φ
  have hyStar_mem : yStar ∈ Ω := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖yStar‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [yStar, Fin.sum_univ_two]
    nlinarith [norm_nonneg yStar]
  have hWeak : IsWeaklyEfficient Ω Φ yStar := by
    refine isWeaklyEfficient_iff_exists_le.mpr ⟨hyStar_mem, fun y hy ↦ ⟨0, ?_⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hy0 : y 0 ≤ 1 := by
      have hnorm : |y 0| ≤ ‖y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
      exact (le_abs_self (y 0)).trans (hnorm.trans hy)
    simp only [Φ, yStar]
    change -1 ≤ -y 0
    linarith
  have hNotInt : yStar ∉ interior Ω := by
    intro hInt
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hInt)
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 + r / 2, 0]
    have hz_ball : z ∈ Metric.ball yStar r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖z - yStar‖ ^ 2 = (r / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [z, yStar, Fin.sum_univ_two]
      have hpos : 0 < r / 2 := half_pos hr
      have hnorm : ‖z - yStar‖ = r / 2 := by nlinarith [norm_nonneg (z - yStar)]
      rw [hnorm]
      exact half_lt_self hr
    have hz_mem : z ∈ Ω := hr_sub hz_ball
    rw [Metric.mem_closedBall, dist_zero_right] at hz_mem
    have hnorm_ge : 1 + r / 2 ≤ ‖z‖ := by
      have h := PiLp.norm_apply_le z 0
      simpa [z, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + r / 2)] using h
    linarith
  have he0 : ∀ k : Fin 2, gradient (fun y ↦ Φ y k) yStar =
      -(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := fun k ↦ by
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Φ y k) (-e₀) yStar := by
      refine hasGradientAt_iff_hasFDerivAt.mpr ?_
      have hlin : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (-e₀) =
          -(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) := by
        ext v
        simp [e₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      rw [hlin]
      exact (-(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0)).hasFDerivAt
    exact hgrad.gradient
  refine ⟨hWeak, hNotInt, ?_⟩
  rintro ⟨η, hη_mem, hη_ne, hη_sum⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hη_sum
  simp only [Fin.sum_univ_two, he0, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
    PiLp.zero_apply, smul_eq_mul] at h0
  have hsingle0 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by simp
  rw [hsingle0] at h0
  have hη0 : 0 ≤ η 0 := hη_mem 0
  have hη1 : 0 ≤ η 1 := hη_mem 1
  have h00 : η 0 = 0 := by linarith
  have h10 : η 1 = 0 := by linarith
  exact hη_ne (funext fun k ↦ by fin_cases k <;> assumption)

end Witnesses

end Papers.arxiv_2603_29338
