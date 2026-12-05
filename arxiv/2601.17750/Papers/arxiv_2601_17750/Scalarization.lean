module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Schröeder, Yair Censor, Philipp Süss,
   Karl-Heinz Küfer, "Multi-Criteria Inverse Robustness in Radiotherapy Planning Using
   Semidefinite Programming", arXiv:2601.17750 (v1), https://arxiv.org/abs/2601.17750. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.Multiobjective.ApproximateProperEfficiency
public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.SetOptimization.Defs
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Multi-Criteria Scalarizations, IMRT Linear Formulations, Inverse Robustness, and Voxel Clustering

This module formalizes under standard Lean axioms the foundational multi-criteria optimization
concepts, intensity-modulated radiotherapy (IMRT) linear programming formulations, inverse-robust
uncertainty models, and super-voxel clustering constructions from `arXiv:2601.17750v1`:

- **Strict Pareto efficiency**: `IsStrictlyEfficient`, `strictParetoSet`, and `strictParetoFront`
  over general preordered and partially ordered criteria, reusing `Multiobjective.IsEfficient`,
  `Multiobjective.IsWeaklyEfficient`, `Multiobjective.paretoSet`, `Multiobjective.paretoFront`,
  `Multiobjective.weakParetoSet`, and `Multiobjective.weakParetoFront`.
- **Approximate $\varepsilon$-efficiency**: `IsEpsEfficient` and `IsWeaklyEpsEfficient` (delegated
  transparently to `Multiobjective.IsEpsWeaklyEfficient`) relative to uniform
  $\varepsilon\mathbf{1}$ shifts, exact $\varepsilon = 0$ collapses to classical Pareto and weak
  Pareto efficiency, monotonicity in $\varepsilon$, index-bijection invariance, and conic
  equivalence `isEpsEfficient_iff_isApproxEfficient_nonnegOrthant` with
  `Multiobjective.IsApproxEfficient (ProperCone.nonnegOrthant ι)`.
- **Weighted-sum and $\varepsilon$-constraint scalarizations**: strict Pareto efficiency of unique
  nonnegative weighted-sum minimizers (`isStrictlyEfficient_of_unique_isMinOn_weightedObj`), the
  $\varepsilon$-constraint feasible set `epsConstraintSet` (delegated transparently to
  `Multiobjective.epsilonConstraintSet`) and optimality predicate `IsEpsConstraintOpt`, weak
  efficiency of any $\varepsilon$-constraint optimum, strict efficiency of unique
  $\varepsilon$-constraint optima, and unconditional non-convex completeness
  (`isEfficient_iff_forall_isEpsConstraintOpt`).
- **IMRT problem, multi-criteria LP reformulation, and inverse robustness**: the TROTS-style
  voxel-wise radiotherapy feasible set `imrtFeasibleSet` and epigraph objective `imrtObj`, the
  canonical multi-criteria linear program (`mcLPFeasibleSet`, `mcLPUnboundedFeasibleSet` delegated
  transparently to `Matrix.halfspacePolyhedron`, `mcLPObj`), explicit block-matrix equivalence
  reducing `imrtFeasibleSet` and `imrtObj` to `mcLPUnboundedFeasibleSet` and `mcLPObj`, classical
  Ben-Tal–Nemirovski worst-case feasibility `IsWorstCaseFeasible`, and the inverse-robust feasible
  set `invRobFeasibleSet` with uncertainty set monotonicity.
- **Super-voxel clustering**: statistical row mean `rowMean`, row variance `rowVariance` with
  nonnegativity, two-dimensional statistical feature vectors `voxelStats`, column-averaged
  super-voxel dose-influence matrix `clusterMatrix`, exact aggregated dose evaluation
  `clusterMatrix_mulVec`, and preservation of lower and upper voxel dose bounds on nonempty
  clusters and IMRT feasible solutions (`imrtFeasibleSet_clusterMatrix`).
- **Separating and non-vacuity witnesses**: explicit witnesses on `Fin 2 → ℝ` separating strict,
  classical, weak, and $\varepsilon$-efficiency (`exists_isWeaklyEfficient_not_isEfficient`,
  `exists_isEfficient_not_isStrictlyEfficient`, `exists_isEpsEfficient_not_isEfficient`,
  `exists_isWeaklyEpsEfficient_not_isEpsEfficient`), non-convex $\varepsilon$-constraint recovery
  on a non-scalarizable three-point Pareto set, and non-vacuity of the IMRT feasible set.

## Main declarations

- `Papers.arxiv_2601_17750.IsStrictlyEfficient`,
  `Papers.arxiv_2601_17750.strictParetoSet`,
  `Papers.arxiv_2601_17750.strictParetoFront`,
  `Papers.arxiv_2601_17750.IsStrictlyEfficient.isEfficient`,
  `Papers.arxiv_2601_17750.strictParetoSet_subset_paretoSet`,
  `Papers.arxiv_2601_17750.strictParetoFront_subset_paretoFront`.
- `Papers.arxiv_2601_17750.IsEpsEfficient`,
  `Papers.arxiv_2601_17750.IsWeaklyEpsEfficient`,
  `Papers.arxiv_2601_17750.isEpsEfficient_zero_iff`,
  `Papers.arxiv_2601_17750.isWeaklyEpsEfficient_zero_iff`,
  `Papers.arxiv_2601_17750.IsEpsEfficient.mono`,
  `Papers.arxiv_2601_17750.IsWeaklyEpsEfficient.mono`,
  `Papers.arxiv_2601_17750.isEpsEfficient_iff_isApproxEfficient_nonnegOrthant`.
- `Papers.arxiv_2601_17750.isStrictlyEfficient_of_unique_isMinOn_weightedObj`,
  `Papers.arxiv_2601_17750.isWeaklyEfficient_of_isMinOn_weightedObj`,
  `Papers.arxiv_2601_17750.isEfficient_of_isMinOn_weightedObj_pos`,
  `Papers.arxiv_2601_17750.epsConstraintSet`,
  `Papers.arxiv_2601_17750.IsEpsConstraintOpt`,
  `Papers.arxiv_2601_17750.IsEpsConstraintOpt.isWeaklyEfficient`,
  `Papers.arxiv_2601_17750.isStrictlyEfficient_of_unique_isEpsConstraintOpt`,
  `Papers.arxiv_2601_17750.isEfficient_of_unique_isEpsConstraintOpt`,
  `Papers.arxiv_2601_17750.isEfficient_iff_forall_isEpsConstraintOpt`.
- `Papers.arxiv_2601_17750.imrtFeasibleSet`,
  `Papers.arxiv_2601_17750.imrtObj`,
  `Papers.arxiv_2601_17750.mcLPFeasibleSet`,
  `Papers.arxiv_2601_17750.mcLPUnboundedFeasibleSet`,
  `Papers.arxiv_2601_17750.mcLPObj`,
  `Papers.arxiv_2601_17750.mem_imrtFeasibleSet_iff_mem_mcLPUnboundedFeasibleSet`,
  `Papers.arxiv_2601_17750.IsWorstCaseFeasible`,
  `Papers.arxiv_2601_17750.invRobFeasibleSet`,
  `Papers.arxiv_2601_17750.invRobFeasibleSet_mono`.
- `Papers.arxiv_2601_17750.rowMean`,
  `Papers.arxiv_2601_17750.rowVariance`,
  `Papers.arxiv_2601_17750.rowVariance_nonneg`,
  `Papers.arxiv_2601_17750.voxelStats`,
  `Papers.arxiv_2601_17750.clusterMatrix`,
  `Papers.arxiv_2601_17750.clusterMatrix_mulVec`,
  `Papers.arxiv_2601_17750.le_clusterMatrix_mulVec`,
  `Papers.arxiv_2601_17750.clusterMatrix_mulVec_le`,
  `Papers.arxiv_2601_17750.imrtFeasibleSet_clusterMatrix`.

## Source correspondence

Anchored to `IntervalMatricesInRadiotherapyPlanning.tex`
(`arXiv:2601.17750v1`):

- `\label{imrtProblem}`, `\label{eq:imrtprob}`, `\label{eq:imrtobjepi}`: `imrtFeasibleSet`,
  `imrtObj`, `convex_imrtFeasibleSet`, `exists_nontrivial_imrtFeasibleSet`.
- `\label{scalarizations}`, `\label{eq:mco}`, `\label{eq:wsopt}`, `\label{eq:epsconstr}`:
  `IsStrictlyEfficient`, `strictParetoSet`, `strictParetoFront`, `IsEpsEfficient`,
  `IsWeaklyEpsEfficient`, `isEpsEfficient_zero_iff`, `isWeaklyEpsEfficient_zero_iff`,
  `isEpsEfficient_iff_isApproxEfficient_nonnegOrthant`,
  `isStrictlyEfficient_of_unique_isMinOn_weightedObj`,
  `isWeaklyEfficient_of_isMinOn_weightedObj`, `isEfficient_of_isMinOn_weightedObj_pos`,
  `epsConstraintSet`, `IsEpsConstraintOpt`,
  `IsEpsConstraintOpt.isWeaklyEfficient`, `isStrictlyEfficient_of_unique_isEpsConstraintOpt`,
  `isEfficient_of_unique_isEpsConstraintOpt`, `isEfficient_iff_forall_isEpsConstraintOpt`.
- `\label{uncir}`, `\label{eq:mylp}`, `\label{eq:bentalwc}`, `\label{eq:invrobconstr}`:
  `mcLPFeasibleSet`, `mcLPUnboundedFeasibleSet`, `mcLPObj`, `imrtLPMatrix`, `imrtLPRhs`,
  `imrtLPObjMatrix`, `mem_imrtFeasibleSet_iff_mem_mcLPUnboundedFeasibleSet`,
  `mcLPObj_imrtLPObjMatrix`, `isEfficient_imrt_iff_mcLP`, `IsWorstCaseFeasible`,
  `invRobFeasibleSet`, `invRobObj`, `IsWorstCaseFeasible.of_subset`, `invRobFeasibleSet_mono`.
- `\label{clustering}`: `rowMean`, `rowVariance`, `rowVariance_nonneg`, `voxelStats`,
  `clusterMatrix`, `clusterMatrix_mulVec`, `le_clusterMatrix_mulVec`, `clusterMatrix_mulVec_le`,
  `imrtFeasibleSet_clusterMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_17750

open scoped Matrix

/-! ### Strict Pareto efficiency, strict Pareto set, and strict Pareto front -/

section StrictEfficiency

section LE

variable {U ι α : Type*} [LE α]

/-- A feasible decision `xStar ∈ S` is strictly Pareto efficient for `f : U → ι → α` on `S` if no
other feasible point `x ∈ S` with `x ≠ xStar` satisfies `f x ≤ f xStar` componentwise. -/
def IsStrictlyEfficient (S : Set U) (f : U → ι → α) (xStar : U) : Prop :=
  xStar ∈ S ∧ ∀ x ∈ S, x ≠ xStar → ¬ f x ≤ f xStar

theorem isStrictlyEfficient_def (S : Set U) (f : U → ι → α) (xStar : U) :
    IsStrictlyEfficient S f xStar = (xStar ∈ S ∧ ∀ x ∈ S, x ≠ xStar → ¬ f x ≤ f xStar) := rfl

@[simp, grind =]
theorem isStrictlyEfficient_iff {S : Set U} {f : U → ι → α} {xStar : U} :
    IsStrictlyEfficient S f xStar ↔ xStar ∈ S ∧ ∀ x ∈ S, x ≠ xStar → ¬ f x ≤ f xStar := Iff.rfl

/-- Feasibility projection for `IsStrictlyEfficient`. -/
theorem IsStrictlyEfficient.mem {S : Set U} {f : U → ι → α} {xStar : U}
    (h : IsStrictlyEfficient S f xStar) : xStar ∈ S := h.1

/-- Non-dominance projection for `IsStrictlyEfficient` at any distinct feasible point. -/
theorem IsStrictlyEfficient.not_le {S : Set U} {f : U → ι → α} {xStar x : U}
    (h : IsStrictlyEfficient S f xStar) (hx : x ∈ S) (hne : x ≠ xStar) : ¬ f x ≤ f xStar :=
  h.2 x hx hne

/-- Characterization of `IsStrictlyEfficient` via decision uniqueness under componentwise
inequality: `xStar ∈ S` and every `x ∈ S` satisfying `f x ≤ f xStar` equals `xStar`. -/
theorem isStrictlyEfficient_iff_eq_of_le {S : Set U} {f : U → ι → α} {xStar : U} :
    IsStrictlyEfficient S f xStar ↔ xStar ∈ S ∧ ∀ x ∈ S, f x ≤ f xStar → x = xStar := by
  simp only [isStrictlyEfficient_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  constructor
  · intro h hle
    by_contra hne
    exact h hne hle
  · intro h hne hle
    exact hne (h hle)

/-- Under `IsStrictlyEfficient S f xStar`, any feasible `x ∈ S` with `f x ≤ f xStar` coincides
with `xStar`. -/
theorem IsStrictlyEfficient.eq_of_le {S : Set U} {f : U → ι → α} {xStar x : U}
    (h : IsStrictlyEfficient S f xStar) (hx : x ∈ S) (hle : f x ≤ f xStar) : x = xStar :=
  (isStrictlyEfficient_iff_eq_of_le.mp h).2 x hx hle

/-- Restriction of `IsStrictlyEfficient` to a subset `S ⊆ T` containing `xStar`. -/
theorem IsStrictlyEfficient.of_subset {S T : Set U} {f : U → ι → α} {xStar : U}
    (hT : IsStrictlyEfficient T f xStar) (hST : S ⊆ T) (hxStar : xStar ∈ S) :
    IsStrictlyEfficient S f xStar :=
  ⟨hxStar, fun x hx hne ↦ hT.2 x (hST hx) hne⟩

/-- Invariance of `IsStrictlyEfficient` under a criterion index bijection `e : κ ≃ ι`. -/
theorem isStrictlyEfficient_comp_right_equiv {κ : Type*} (e : κ ≃ ι) {S : Set U}
    {f : U → ι → α} {xStar : U} :
    IsStrictlyEfficient S (fun x ↦ f x ∘ e) xStar ↔ IsStrictlyEfficient S f xStar := by
  simp only [isStrictlyEfficient_iff_eq_of_le, Pi.le_def]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    ⟨fun h hle ↦ h fun k ↦ hle (e k), fun h hle ↦ h fun i ↦ by simpa using hle (e.symm i)⟩

/-- The strict Pareto set `{x | IsStrictlyEfficient S f x}` of all strictly Pareto-efficient
decisions on `S`. -/
def strictParetoSet (S : Set U) (f : U → ι → α) : Set U :=
  {x | IsStrictlyEfficient S f x}

theorem strictParetoSet_def (S : Set U) (f : U → ι → α) :
    strictParetoSet S f = {x | IsStrictlyEfficient S f x} := rfl

@[simp, grind =]
theorem mem_strictParetoSet_iff {S : Set U} {f : U → ι → α} {x : U} :
    x ∈ strictParetoSet S f ↔ IsStrictlyEfficient S f x := Iff.rfl

/-- Every element of `strictParetoSet S f` belongs to the feasible set `S`. -/
theorem strictParetoSet_subset (S : Set U) (f : U → ι → α) : strictParetoSet S f ⊆ S :=
  fun _ hx ↦ hx.mem

/-- The strict Pareto front `f '' strictParetoSet S f` of objective vectors attained by strictly
Pareto-efficient decisions on `S`. -/
def strictParetoFront (S : Set U) (f : U → ι → α) : Set (ι → α) :=
  f '' strictParetoSet S f

theorem strictParetoFront_def (S : Set U) (f : U → ι → α) :
    strictParetoFront S f = f '' strictParetoSet S f := rfl

@[simp, grind =]
theorem mem_strictParetoFront_iff {S : Set U} {f : U → ι → α} {y : ι → α} :
    y ∈ strictParetoFront S f ↔ ∃ x, IsStrictlyEfficient S f x ∧ f x = y := by
  simp only [strictParetoFront_def, Set.mem_image, mem_strictParetoSet_iff]

/-- The strict Pareto front is contained in the feasible objective image `f '' S`. -/
theorem strictParetoFront_subset_image (S : Set U) (f : U → ι → α) :
    strictParetoFront S f ⊆ f '' S :=
  Set.image_mono (strictParetoSet_subset S f)

end LE

section Preorder

variable {U ι α : Type*} [Preorder α]

/-- Every strictly Pareto-efficient decision is Pareto efficient. -/
theorem IsStrictlyEfficient.isEfficient {S : Set U} {f : U → ι → α} {xStar : U}
    (h : IsStrictlyEfficient S f xStar) : Multiobjective.IsEfficient S f xStar := by
  rw [Multiobjective.isEfficient_iff]
  refine ⟨h.mem, fun x hx hlt ↦ ?_⟩
  obtain rfl | hne := eq_or_ne x xStar
  · exact lt_irrefl _ hlt
  · exact h.not_le hx hne hlt.le

/-- On `[Nonempty ι]`, every strictly Pareto-efficient decision is weakly Pareto efficient. -/
theorem IsStrictlyEfficient.isWeaklyEfficient [Nonempty ι] {S : Set U} {f : U → ι → α}
    {xStar : U} (h : IsStrictlyEfficient S f xStar) :
    Multiobjective.IsWeaklyEfficient S f xStar :=
  h.isEfficient.isWeaklyEfficient

/-- On `[Nonempty ι]`, the strict Pareto set is contained in the weak Pareto set. -/
theorem strictParetoSet_subset_weakParetoSet [Nonempty ι] (S : Set U) (f : U → ι → α) :
    strictParetoSet S f ⊆ Multiobjective.weakParetoSet S f :=
  fun _ hx ↦ Multiobjective.mem_weakParetoSet_iff.mpr hx.isWeaklyEfficient

/-- On `[Nonempty ι]`, the strict Pareto front is contained in the weak Pareto front. -/
theorem strictParetoFront_subset_weakParetoFront [Nonempty ι] (S : Set U) (f : U → ι → α) :
    strictParetoFront S f ⊆ Multiobjective.weakParetoFront S f := by
  rw [strictParetoFront_def, Multiobjective.weakParetoFront_def]
  exact Set.image_mono (strictParetoSet_subset_weakParetoSet S f)

end Preorder

section PartialOrder

variable {U ι α : Type*} [PartialOrder α]

/-- When `f` is injective on `S`, strict Pareto efficiency and Pareto efficiency coincide. -/
theorem isStrictlyEfficient_iff_isEfficient_of_injOn {S : Set U} {f : U → ι → α} {xStar : U}
    (hinj : Set.InjOn f S) :
    IsStrictlyEfficient S f xStar ↔ Multiobjective.IsEfficient S f xStar := by
  refine ⟨fun h ↦ h.isEfficient, fun h ↦ ?_⟩
  rw [Multiobjective.isEfficient_iff_eq_of_le] at h
  exact isStrictlyEfficient_iff_eq_of_le.mpr
    ⟨h.1, fun x hx hle ↦ hinj hx h.1 (h.2 x hx hle)⟩

end PartialOrder

section RealParetoInclusions

/-- For real-valued objectives, the strict Pareto set is contained in the Pareto set. -/
theorem strictParetoSet_subset_paretoSet {U ι : Type*} (S : Set U) (f : U → ι → ℝ) :
    strictParetoSet S f ⊆ Multiobjective.paretoSet S f :=
  fun _ hx ↦ Multiobjective.mem_paretoSet_iff.mpr hx.isEfficient

/-- For real-valued objectives, the strict Pareto front is contained in the Pareto front. -/
theorem strictParetoFront_subset_paretoFront {U ι : Type*} (S : Set U) (f : U → ι → ℝ) :
    strictParetoFront S f ⊆ Multiobjective.paretoFront S f := by
  rw [strictParetoFront_def, Multiobjective.paretoFront_def]
  exact Set.image_mono (strictParetoSet_subset_paretoSet S f)

end RealParetoInclusions

end StrictEfficiency

/-! ### Approximate $\varepsilon$-efficiency and weak $\varepsilon$-efficiency -/

section EpsEfficiency

variable {U ι : Type*}

/-- A feasible decision `xStar ∈ S` is $\varepsilon$-efficient for `f : U → ι → ℝ` on `S` if no
`x ∈ S` satisfies `f x i ≤ f xStar i - ε` for all `i` with `f x ≠ fun i ↦ f xStar i - ε`. -/
def IsEpsEfficient (S : Set U) (f : U → ι → ℝ) (ε : ℝ) (xStar : U) : Prop :=
  xStar ∈ S ∧ ∀ x ∈ S, ¬ ((∀ i, f x i ≤ f xStar i - ε) ∧ f x ≠ fun i ↦ f xStar i - ε)

theorem isEpsEfficient_def (S : Set U) (f : U → ι → ℝ) (ε : ℝ) (xStar : U) :
    IsEpsEfficient S f ε xStar =
      (xStar ∈ S ∧ ∀ x ∈ S, ¬ ((∀ i, f x i ≤ f xStar i - ε) ∧ f x ≠ fun i ↦ f xStar i - ε)) := rfl

@[simp, grind =]
theorem isEpsEfficient_iff {S : Set U} {f : U → ι → ℝ} {ε : ℝ} {xStar : U} :
    IsEpsEfficient S f ε xStar ↔
      xStar ∈ S ∧ ∀ x ∈ S, ¬ ((∀ i, f x i ≤ f xStar i - ε) ∧ f x ≠ fun i ↦ f xStar i - ε) :=
  Iff.rfl

/-- Characterization of `IsEpsEfficient` via the strict product inequality
`¬ f x < fun i ↦ f xStar i - ε`. -/
theorem isEpsEfficient_iff_not_lt {S : Set U} {f : U → ι → ℝ} {ε : ℝ} {xStar : U} :
    IsEpsEfficient S f ε xStar ↔ xStar ∈ S ∧ ∀ x ∈ S, ¬ f x < fun i ↦ f xStar i - ε := by
  simp only [isEpsEfficient_iff, lt_iff_le_and_ne]
  rfl

/-- Feasibility projection for `IsEpsEfficient`. -/
theorem IsEpsEfficient.mem {S : Set U} {f : U → ι → ℝ} {ε : ℝ} {xStar : U}
    (h : IsEpsEfficient S f ε xStar) : xStar ∈ S := h.1

/-- Restriction of `IsEpsEfficient` to a subset `S ⊆ T` containing `xStar`. -/
theorem IsEpsEfficient.of_subset {S T : Set U} {f : U → ι → ℝ} {ε : ℝ} {xStar : U}
    (hT : IsEpsEfficient T f ε xStar) (hST : S ⊆ T) (hxStar : xStar ∈ S) :
    IsEpsEfficient S f ε xStar :=
  ⟨hxStar, fun x hx ↦ hT.2 x (hST hx)⟩

/-- A feasible decision `xStar ∈ S` is weakly $\varepsilon$-efficient for `f : U → ι → ℝ` on `S`
if no `x ∈ S` strongly dominates the shifted vector `fun i ↦ f xStar i - ε`, defined
transparently via `Multiobjective.IsEpsWeaklyEfficient`. -/
abbrev IsWeaklyEpsEfficient (S : Set U) (f : U → ι → ℝ) (ε : ℝ) (xStar : U) : Prop :=
  Multiobjective.IsEpsWeaklyEfficient ε S f xStar

theorem isWeaklyEpsEfficient_def (S : Set U) (f : U → ι → ℝ) (ε : ℝ) (xStar : U) :
    IsWeaklyEpsEfficient S f ε xStar =
      (xStar ∈ S ∧ ∀ x ∈ S, ¬ Multiobjective.StronglyDominates (f x) (fun i ↦ f xStar i - ε)) :=
  rfl

@[grind =]
theorem isWeaklyEpsEfficient_iff {S : Set U} {f : U → ι → ℝ} {ε : ℝ} {xStar : U} :
    IsWeaklyEpsEfficient S f ε xStar ↔
      xStar ∈ S ∧ ∀ x ∈ S, ¬ Multiobjective.StronglyDominates (f x) (fun i ↦ f xStar i - ε) :=
  Iff.rfl

/-- Feasibility projection for `IsWeaklyEpsEfficient`. -/
theorem IsWeaklyEpsEfficient.mem {S : Set U} {f : U → ι → ℝ} {ε : ℝ} {xStar : U}
    (h : IsWeaklyEpsEfficient S f ε xStar) : xStar ∈ S :=
  Multiobjective.IsEpsWeaklyEfficient.mem h

/-- Restriction of `IsWeaklyEpsEfficient` to a subset `S ⊆ T` containing `xStar`. -/
theorem IsWeaklyEpsEfficient.of_subset {S T : Set U} {f : U → ι → ℝ} {ε : ℝ} {xStar : U}
    (hT : IsWeaklyEpsEfficient T f ε xStar) (hST : S ⊆ T) (hxStar : xStar ∈ S) :
    IsWeaklyEpsEfficient S f ε xStar :=
  Multiobjective.IsEpsWeaklyEfficient.of_subset hT hST hxStar

/-- For `ε = 0`, $\varepsilon$-efficiency coincides with classical Pareto efficiency. -/
theorem isEpsEfficient_zero_iff {S : Set U} {f : U → ι → ℝ} {xStar : U} :
    IsEpsEfficient S f 0 xStar ↔ Multiobjective.IsEfficient S f xStar := by
  simp only [isEpsEfficient_iff_not_lt, sub_zero, Multiobjective.isEfficient_iff]

/-- For `ε = 0`, weak $\varepsilon$-efficiency coincides with classical weak Pareto efficiency. -/
theorem isWeaklyEpsEfficient_zero_iff {S : Set U} {f : U → ι → ℝ} {xStar : U} :
    IsWeaklyEpsEfficient S f 0 xStar ↔ Multiobjective.IsWeaklyEfficient S f xStar :=
  Multiobjective.isEpsWeaklyEfficient_zero_iff

/-- On `[Nonempty ι]`, $\varepsilon$-efficiency implies weak $\varepsilon$-efficiency. -/
theorem IsEpsEfficient.isWeaklyEpsEfficient [Nonempty ι] {S : Set U} {f : U → ι → ℝ} {ε : ℝ}
    {xStar : U} (h : IsEpsEfficient S f ε xStar) : IsWeaklyEpsEfficient S f ε xStar := by
  rw [isEpsEfficient_iff_not_lt] at h
  exact ⟨h.1, fun x hx hdom ↦ h.2 x hx hdom.lt⟩

/-- Monotonicity of `IsEpsEfficient` in the tolerance parameter `ε₁ ≤ ε₂`. -/
theorem IsEpsEfficient.mono {S : Set U} {f : U → ι → ℝ} {ε₁ ε₂ : ℝ} {xStar : U}
    (h : IsEpsEfficient S f ε₁ xStar) (hε : ε₁ ≤ ε₂) : IsEpsEfficient S f ε₂ xStar := by
  refine ⟨h.1, fun x hx ⟨hle, hne⟩ ↦ h.2 x hx ⟨fun i ↦ ?_, fun heq ↦ hne ?_⟩⟩
  · linarith [hle i]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    have hlt : f x i₀ < f xStar i₀ - ε₂ := lt_of_le_of_ne (hle i₀) hi₀
    have heq₀ : f x i₀ = f xStar i₀ - ε₁ := congr_fun heq i₀
    linarith

/-- Monotonicity of `IsWeaklyEpsEfficient` in the tolerance parameter `ε₁ ≤ ε₂`. -/
theorem IsWeaklyEpsEfficient.mono {S : Set U} {f : U → ι → ℝ} {ε₁ ε₂ : ℝ} {xStar : U}
    (h : IsWeaklyEpsEfficient S f ε₁ xStar) (hε : ε₁ ≤ ε₂) :
    IsWeaklyEpsEfficient S f ε₂ xStar :=
  Multiobjective.IsEpsWeaklyEfficient.mono h hε

/-- Every Pareto-efficient decision is $\varepsilon$-efficient for every `ε ≥ 0`. -/
theorem IsEfficient.isEpsEfficient {S : Set U} {f : U → ι → ℝ} {ε : ℝ} {xStar : U}
    (h : Multiobjective.IsEfficient S f xStar) (hε : 0 ≤ ε) : IsEpsEfficient S f ε xStar :=
  (isEpsEfficient_zero_iff.mpr h).mono hε

/-- Every weakly Pareto-efficient decision is weakly $\varepsilon$-efficient for every `ε ≥ 0`. -/
theorem IsWeaklyEfficient.isWeaklyEpsEfficient {S : Set U} {f : U → ι → ℝ} {ε : ℝ} {xStar : U}
    (h : Multiobjective.IsWeaklyEfficient S f xStar) (hε : 0 ≤ ε) :
    IsWeaklyEpsEfficient S f ε xStar :=
  Multiobjective.IsWeaklyEfficient.isEpsWeaklyEfficient h hε

/-- Invariance of `IsEpsEfficient` under a criterion index bijection `e : κ ≃ ι`. -/
theorem isEpsEfficient_comp_right_equiv {κ : Type*} (e : κ ≃ ι) {S : Set U} {f : U → ι → ℝ}
    {ε : ℝ} {xStar : U} :
    IsEpsEfficient S (fun x ↦ f x ∘ e) ε xStar ↔ IsEpsEfficient S f ε xStar := by
  simp only [isEpsEfficient_iff_not_lt, Pi.lt_def, Pi.le_def, Function.comp_apply]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ not_congr ?_
  constructor
  · rintro ⟨hle, k, hk⟩
    exact ⟨fun i ↦ by simpa using hle (e.symm i), e k, hk⟩
  · rintro ⟨hle, i, hi⟩
    exact ⟨fun k ↦ hle (e k), e.symm i, by simpa using hi⟩

/-- Invariance of `IsWeaklyEpsEfficient` under a criterion index bijection `e : κ ≃ ι`. -/
theorem isWeaklyEpsEfficient_comp_right_equiv {κ : Type*} (e : κ ≃ ι) {S : Set U}
    {f : U → ι → ℝ} {ε : ℝ} {xStar : U} :
    IsWeaklyEpsEfficient S (fun x ↦ f x ∘ e) ε xStar ↔ IsWeaklyEpsEfficient S f ε xStar :=
  Multiobjective.isEpsWeaklyEfficient_comp_right_equiv e

/-- Approximate $\varepsilon$-efficiency for `f : U → ι → ℝ` coincides with conic approximate
efficiency `Multiobjective.IsApproxEfficient (ProperCone.nonnegOrthant ι)` on
`EuclideanSpace ℝ ι` under uniform tolerance `WithLp.toLp 2 (fun _ ↦ ε)`. -/
theorem isEpsEfficient_iff_isApproxEfficient_nonnegOrthant {S : Set U}
    {f : U → ι → ℝ} {ε : ℝ} {xStar : U} :
    IsEpsEfficient S f ε xStar ↔
      Multiobjective.IsApproxEfficient (ProperCone.nonnegOrthant ι) S
        (fun x ↦ WithLp.toLp 2 (f x)) (WithLp.toLp 2 fun _ ↦ ε) xStar := by
  rw [isEpsEfficient_iff, Multiobjective.isApproxEfficient_nonnegOrthant_iff]
  simp only [not_exists, not_and]

end EpsEfficiency

/-! ### Weighted-sum and $\varepsilon$-constraint scalarizations -/

section Scalarizations

section WeightedSumStrict

variable {U ι : Type*} [Fintype ι]

/-- Any unique minimizer of the weighted-sum objective `Multiobjective.weightedObj w f` on `S`
with nonnegative weights `∀ i, 0 ≤ w i` is strictly Pareto efficient. -/
theorem isStrictlyEfficient_of_unique_isMinOn_weightedObj {S : Set U} {f : U → ι → ℝ}
    {w : ι → ℝ} {xStar : U} (hxStar : xStar ∈ S) (hw : ∀ i, 0 ≤ w i)
    (hmin : IsMinOn (Multiobjective.weightedObj w f) S xStar)
    (huniq : ∀ x ∈ S, IsMinOn (Multiobjective.weightedObj w f) S x → x = xStar) :
    IsStrictlyEfficient S f xStar := by
  refine isStrictlyEfficient_iff_eq_of_le.mpr ⟨hxStar, fun x hx hle ↦ huniq x hx fun y hy ↦ ?_⟩
  exact (Multiobjective.weightedObj_mono hw hle).trans (hmin hy)

/-- Strict weighted-sum minimizers under nonnegative weights `∀ i, 0 ≤ w i` are strictly Pareto
efficient. -/
theorem isStrictlyEfficient_of_strictMinOn_weightedObj {S : Set U} {f : U → ι → ℝ}
    {w : ι → ℝ} {xStar : U} (hxStar : xStar ∈ S) (hw : ∀ i, 0 ≤ w i)
    (hstrict : ∀ x ∈ S, x ≠ xStar →
      Multiobjective.weightedObj w f xStar < Multiobjective.weightedObj w f x) :
    IsStrictlyEfficient S f xStar := by
  refine isStrictlyEfficient_of_unique_isMinOn_weightedObj hxStar hw (fun x hx ↦ ?_)
    fun x hx hmin ↦ ?_
  · obtain rfl | hne := eq_or_ne x xStar
    · exact le_rfl
    · exact (hstrict x hx hne).le
  · by_contra hne
    exact not_lt_of_ge (hmin hxStar) (hstrict x hx hne)

end WeightedSumStrict

section WeightedSum

variable {U ι : Type*} [Fintype ι]

/-- Global weighted-sum scalarization for weakly Pareto-efficient solutions: any feasible
minimizer of `Multiobjective.weightedObj w f` on `S` with nonnegative weights `∀ i, 0 ≤ w i`
satisfying `∃ i₀, 0 < w i₀` is weakly Pareto efficient. -/
theorem isWeaklyEfficient_of_isMinOn_weightedObj {S : Set U} {f : U → ι → ℝ}
    {w : ι → ℝ} {xStar : U} (hxStar : xStar ∈ S) (hw : ∀ i, 0 ≤ w i)
    (hw_pos : ∃ i₀, 0 < w i₀) (hmin : IsMinOn (Multiobjective.weightedObj w f) S xStar) :
    Multiobjective.IsWeaklyEfficient S f xStar :=
  Multiobjective.isWeaklyEfficient_of_isMinOn_weightedObj hxStar hw hw_pos hmin

/-- Global weighted-sum scalarization for Pareto-efficient solutions: any feasible minimizer of
`Multiobjective.weightedObj w f` on `S` with strictly positive weights `∀ i, 0 < w i` is
Pareto efficient. -/
theorem isEfficient_of_isMinOn_weightedObj_pos {S : Set U} {f : U → ι → ℝ}
    {w : ι → ℝ} {xStar : U} (hxStar : xStar ∈ S) (hw : ∀ i, 0 < w i)
    (hmin : IsMinOn (Multiobjective.weightedObj w f) S xStar) :
    Multiobjective.IsEfficient S f xStar :=
  Multiobjective.isEfficient_of_isMinOn_weightedObj hxStar hw hmin

end WeightedSum

section EpsConstraint

variable {U ι : Type*}

/-- The $\varepsilon$-constraint feasible set `{x ∈ S | ∀ i, i ≠ j → f x i ≤ ε i}` imposing upper
bounds `ε i` on all criteria except the primary objective `j`. -/
def epsConstraintSet (S : Set U) (f : U → ι → ℝ) (j : ι) (ε : ι → ℝ) : Set U :=
  {x ∈ S | ∀ i, i ≠ j → f x i ≤ ε i}

theorem epsConstraintSet_def (S : Set U) (f : U → ι → ℝ) (j : ι) (ε : ι → ℝ) :
    epsConstraintSet S f j ε = {x ∈ S | ∀ i, i ≠ j → f x i ≤ ε i} := rfl

@[simp, grind =]
theorem mem_epsConstraintSet_iff {S : Set U} {f : U → ι → ℝ} {j : ι} {ε : ι → ℝ} {x : U} :
    x ∈ epsConstraintSet S f j ε ↔ x ∈ S ∧ ∀ i, i ≠ j → f x i ≤ ε i := Iff.rfl

/-- Every point of `epsConstraintSet S f j ε` belongs to `S`. -/
theorem epsConstraintSet_subset (S : Set U) (f : U → ι → ℝ) (j : ι) (ε : ι → ℝ) :
    epsConstraintSet S f j ε ⊆ S :=
  fun _ hx ↦ hx.1

/-- Monotonicity of `epsConstraintSet` in the upper-bound parameter `ε₁ ≤ ε₂`. -/
theorem epsConstraintSet_mono {S : Set U} {f : U → ι → ℝ} {j : ι} {ε₁ ε₂ : ι → ℝ}
    (hε : ε₁ ≤ ε₂) : epsConstraintSet S f j ε₁ ⊆ epsConstraintSet S f j ε₂ :=
  fun _ hx ↦ ⟨hx.1, fun i hi ↦ (hx.2 i hi).trans (hε i)⟩

/-- `xStar` is an optimal solution of the $j$-th $\varepsilon$-constraint problem with bound
vector `ε` if `xStar` belongs to `epsConstraintSet S f j ε` and minimizes `f · j` on that set. -/
def IsEpsConstraintOpt (S : Set U) (f : U → ι → ℝ) (j : ι) (ε : ι → ℝ) (xStar : U) : Prop :=
  xStar ∈ epsConstraintSet S f j ε ∧ IsMinOn (fun x ↦ f x j) (epsConstraintSet S f j ε) xStar

theorem isEpsConstraintOpt_def (S : Set U) (f : U → ι → ℝ) (j : ι) (ε : ι → ℝ) (xStar : U) :
    IsEpsConstraintOpt S f j ε xStar =
      (xStar ∈ epsConstraintSet S f j ε ∧
        IsMinOn (fun x ↦ f x j) (epsConstraintSet S f j ε) xStar) := rfl

@[simp, grind =]
theorem isEpsConstraintOpt_iff {S : Set U} {f : U → ι → ℝ} {j : ι} {ε : ι → ℝ} {xStar : U} :
    IsEpsConstraintOpt S f j ε xStar ↔
      xStar ∈ epsConstraintSet S f j ε ∧
        IsMinOn (fun x ↦ f x j) (epsConstraintSet S f j ε) xStar := Iff.rfl

/-- Constrained feasibility projection for `IsEpsConstraintOpt`. -/
theorem IsEpsConstraintOpt.mem_epsConstraintSet {S : Set U} {f : U → ι → ℝ} {j : ι} {ε : ι → ℝ}
    {xStar : U} (h : IsEpsConstraintOpt S f j ε xStar) : xStar ∈ epsConstraintSet S f j ε := h.1

/-- Underlying feasibility projection `xStar ∈ S` for `IsEpsConstraintOpt`. -/
theorem IsEpsConstraintOpt.mem {S : Set U} {f : U → ι → ℝ} {j : ι} {ε : ι → ℝ} {xStar : U}
    (h : IsEpsConstraintOpt S f j ε xStar) : xStar ∈ S := h.1.1

/-- Primary-objective minimality projection for `IsEpsConstraintOpt`. -/
theorem IsEpsConstraintOpt.isMinOn {S : Set U} {f : U → ι → ℝ} {j : ι} {ε : ι → ℝ} {xStar : U}
    (h : IsEpsConstraintOpt S f j ε xStar) :
    IsMinOn (fun x ↦ f x j) (epsConstraintSet S f j ε) xStar := h.2

/-- Every optimal solution of an $\varepsilon$-constraint problem is weakly Pareto efficient. -/
theorem IsEpsConstraintOpt.isWeaklyEfficient {S : Set U} {f : U → ι → ℝ} {j : ι} {ε : ι → ℝ}
    {xStar : U} (h : IsEpsConstraintOpt S f j ε xStar) :
    Multiobjective.IsWeaklyEfficient S f xStar := by
  refine ⟨h.mem, fun x hx hdom ↦ ?_⟩
  rw [Multiobjective.stronglyDominates_iff] at hdom
  have hx_eps : x ∈ epsConstraintSet S f j ε :=
    mem_epsConstraintSet_iff.mpr
      ⟨hx, fun i hi ↦ (hdom i).le.trans ((mem_epsConstraintSet_iff.mp h.1).2 i hi)⟩
  exact not_lt_of_ge (h.2 hx_eps) (hdom j)

/-- A unique optimal solution of an $\varepsilon$-constraint problem is strictly Pareto
efficient. -/
theorem isStrictlyEfficient_of_unique_isEpsConstraintOpt {S : Set U} {f : U → ι → ℝ} {j : ι}
    {ε : ι → ℝ} {xStar : U} (hopt : IsEpsConstraintOpt S f j ε xStar)
    (huniq : ∀ x, IsEpsConstraintOpt S f j ε x → x = xStar) :
    IsStrictlyEfficient S f xStar := by
  refine isStrictlyEfficient_iff_eq_of_le.mpr ⟨hopt.mem, fun x hx hle ↦ huniq x ?_⟩
  have hx_eps : x ∈ epsConstraintSet S f j ε :=
    mem_epsConstraintSet_iff.mpr
      ⟨hx, fun i hi ↦ (hle i).trans ((mem_epsConstraintSet_iff.mp hopt.1).2 i hi)⟩
  exact ⟨hx_eps, fun y hy ↦ (hle j).trans (hopt.2 hy)⟩

/-- A unique optimal solution of an $\varepsilon$-constraint problem is Pareto efficient. -/
theorem isEfficient_of_unique_isEpsConstraintOpt {S : Set U} {f : U → ι → ℝ} {j : ι}
    {ε : ι → ℝ} {xStar : U} (hopt : IsEpsConstraintOpt S f j ε xStar)
    (huniq : ∀ x, IsEpsConstraintOpt S f j ε x → x = xStar) :
    Multiobjective.IsEfficient S f xStar :=
  (isStrictlyEfficient_of_unique_isEpsConstraintOpt hopt huniq).isEfficient

/-- Strict minimizers of `f · j` on `epsConstraintSet S f j ε` are strictly Pareto efficient. -/
theorem isStrictlyEfficient_of_strictEpsConstraintOpt {S : Set U} {f : U → ι → ℝ} {j : ι}
    {ε : ι → ℝ} {xStar : U} (hxStar : xStar ∈ epsConstraintSet S f j ε)
    (hstrict : ∀ x ∈ epsConstraintSet S f j ε, x ≠ xStar → f xStar j < f x j) :
    IsStrictlyEfficient S f xStar := by
  have hopt : IsEpsConstraintOpt S f j ε xStar := ⟨hxStar, fun x hx ↦ by
    obtain rfl | hne := eq_or_ne x xStar
    · exact le_rfl
    · exact (hstrict x hx hne).le⟩
  refine isStrictlyEfficient_of_unique_isEpsConstraintOpt hopt fun x hx ↦ ?_
  by_contra hne
  exact not_lt_of_ge (hx.2 hxStar) (hstrict x hx.1 hne)

/-- Every Pareto-efficient decision `xStar` is optimal for the $j$-th $\varepsilon$-constraint
problem with self-bound vector `ε = f xStar`, for every criterion `j` (requiring no convexity). -/
theorem IsEfficient.isEpsConstraintOpt {S : Set U} {f : U → ι → ℝ} {xStar : U}
    (h : Multiobjective.IsEfficient S f xStar) (j : ι) :
    IsEpsConstraintOpt S f j (f xStar) xStar := by
  refine ⟨mem_epsConstraintSet_iff.mpr ⟨h.mem, fun _ _ ↦ le_rfl⟩, fun x hx ↦ ?_⟩
  rw [mem_epsConstraintSet_iff] at hx
  by_contra hle
  have hlt : f x j < f xStar j := lt_of_not_ge hle
  refine h.not_lt hx.1 (Pi.lt_def.mpr ⟨fun i ↦ ?_, j, hlt⟩)
  by_cases hij : i = j
  · subst hij; exact hlt.le
  · exact hx.2 i hij

/-- **Non-convex completeness of $\varepsilon$-constraint scalarization**: on `[Nonempty ι]`, a
decision `xStar` is Pareto efficient on `S` if and only if `xStar` solves the $j$-th
$\varepsilon$-constraint problem with bound vector `f xStar` for every criterion `j : ι`. -/
theorem isEfficient_iff_forall_isEpsConstraintOpt [Nonempty ι] {S : Set U} {f : U → ι → ℝ}
    {xStar : U} :
    Multiobjective.IsEfficient S f xStar ↔ ∀ j, IsEpsConstraintOpt S f j (f xStar) xStar := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  refine ⟨fun h j ↦ IsEfficient.isEpsConstraintOpt h j, fun h ↦ ?_⟩
  rw [Multiobjective.isEfficient_iff]
  refine ⟨(h j₀).mem, fun x hx hlt ↦ ?_⟩
  obtain ⟨hle, j, hj⟩ := Pi.lt_def.mp hlt
  have hx_eps : x ∈ epsConstraintSet S f j (f xStar) :=
    mem_epsConstraintSet_iff.mpr ⟨hx, fun i _ ↦ hle i⟩
  exact not_lt_of_ge ((h j).2 hx_eps) hj

end EpsConstraint

end Scalarizations

/-! ### IMRT problem, multi-criteria LP reformulation, and inverse robustness -/

section IMRTAndInverseRobustness

/-- Feasible set of the voxel-wise multi-criteria IMRT planning problem: pairs `(x, z)` of
nonnegative beamlet intensities `x : B → ℝ` and auxiliary structure upper-bound variables
`z : O → ℝ` satisfying lower and upper dose bounds `bLb s ≤ (D *ᵥ x) i ≤ bUb s` on constrained
structures `s ∈ C` (`i ∈ I s`) and epigraph dose bounds `(D *ᵥ x) i ≤ z o` on optimized
structures `objStruct o` (`i ∈ I (objStruct o)`). -/
def imrtFeasibleSet {V B S O : Type*} [Fintype B] (D : Matrix V B ℝ) (I : S → Set V)
    (C : Set S) (bLb bUb : S → ℝ) (objStruct : O → S) : Set ((B → ℝ) × (O → ℝ)) :=
  {xz | 0 ≤ xz.1 ∧
    (∀ s ∈ C, ∀ i ∈ I s, bLb s ≤ (D *ᵥ xz.1) i ∧ (D *ᵥ xz.1) i ≤ bUb s) ∧
    (∀ o : O, ∀ i ∈ I (objStruct o), (D *ᵥ xz.1) i ≤ xz.2 o)}

theorem imrtFeasibleSet_def {V B S O : Type*} [Fintype B] (D : Matrix V B ℝ) (I : S → Set V)
    (C : Set S) (bLb bUb : S → ℝ) (objStruct : O → S) :
    imrtFeasibleSet D I C bLb bUb objStruct =
      {xz | 0 ≤ xz.1 ∧
        (∀ s ∈ C, ∀ i ∈ I s, bLb s ≤ (D *ᵥ xz.1) i ∧ (D *ᵥ xz.1) i ≤ bUb s) ∧
        (∀ o : O, ∀ i ∈ I (objStruct o), (D *ᵥ xz.1) i ≤ xz.2 o)} := rfl

@[simp, grind =]
theorem mem_imrtFeasibleSet_iff {V B S O : Type*} [Fintype B] {D : Matrix V B ℝ}
    {I : S → Set V} {C : Set S} {bLb bUb : S → ℝ} {objStruct : O → S}
    {xz : (B → ℝ) × (O → ℝ)} :
    xz ∈ imrtFeasibleSet D I C bLb bUb objStruct ↔
      0 ≤ xz.1 ∧
      (∀ s ∈ C, ∀ i ∈ I s, bLb s ≤ (D *ᵥ xz.1) i ∧ (D *ᵥ xz.1) i ≤ bUb s) ∧
      (∀ o : O, ∀ i ∈ I (objStruct o), (D *ᵥ xz.1) i ≤ xz.2 o) := Iff.rfl

/-- Auxiliary epigraph objective `xz ↦ xz.2` of the multi-criteria IMRT planning problem. -/
def imrtObj {B O : Type*} (xz : (B → ℝ) × (O → ℝ)) : O → ℝ := xz.2

theorem imrtObj_def {B O : Type*} (xz : (B → ℝ) × (O → ℝ)) : imrtObj xz = xz.2 := rfl

@[simp, grind =]
theorem imrtObj_apply {B O : Type*} (xz : (B → ℝ) × (O → ℝ)) : imrtObj xz = xz.2 := rfl

/-- The IMRT feasible set `imrtFeasibleSet D I C bLb bUb objStruct` is convex over `ℝ`. -/
theorem convex_imrtFeasibleSet {V B S O : Type*} [Fintype B] (D : Matrix V B ℝ)
    (I : S → Set V) (C : Set S) (bLb bUb : S → ℝ) (objStruct : O → S) :
    Convex ℝ (imrtFeasibleSet D I C bLb bUb objStruct) := by
  rintro ⟨x₁, z₁⟩ hx₁ ⟨x₂, z₂⟩ hx₂ a b ha hb hab
  rw [mem_imrtFeasibleSet_iff] at hx₁ hx₂ ⊢
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd] at hx₁ hx₂ ⊢
  have hmul : ∀ i,
      (D *ᵥ (a • x₁ + b • x₂)) i = a * (D *ᵥ x₁) i + b * (D *ᵥ x₂) i := fun i ↦ by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hx₁.1 j)) (mul_nonneg hb (hx₂.1 j)),
    fun s hs i hi ↦ ⟨?_, ?_⟩, fun o i hi ↦ ?_⟩
  · rw [hmul i]
    have h₁ := mul_le_mul_of_nonneg_left (hx₁.2.1 s hs i hi).1 ha
    have h₂ := mul_le_mul_of_nonneg_left (hx₂.2.1 s hs i hi).1 hb
    have h₃ : a * bLb s + b * bLb s = bLb s := by rw [← add_mul, hab, one_mul]
    linarith
  · rw [hmul i]
    have h₁ := mul_le_mul_of_nonneg_left (hx₁.2.1 s hs i hi).2 ha
    have h₂ := mul_le_mul_of_nonneg_left (hx₂.2.1 s hs i hi).2 hb
    have h₃ : a * bUb s + b * bUb s = bUb s := by rw [← add_mul, hab, one_mul]
    linarith
  · rw [hmul i]
    change a * (D *ᵥ x₁) i + b * (D *ᵥ x₂) i ≤ a * z₁ o + b * z₂ o
    exact add_le_add (mul_le_mul_of_nonneg_left (hx₁.2.2 o i hi) ha)
      (mul_le_mul_of_nonneg_left (hx₂.2.2 o i hi) hb)

/-- Feasible set `{x | A *ᵥ x ≤ b ∧ ℓ ≤ x ∧ x ≤ u}` of the box-bounded multi-criteria linear
program. -/
def mcLPFeasibleSet {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (ℓ u : n → ℝ) :
    Set (n → ℝ) :=
  {x | A *ᵥ x ≤ b ∧ ℓ ≤ x ∧ x ≤ u}

theorem mcLPFeasibleSet_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (ℓ u : n → ℝ) : mcLPFeasibleSet A b ℓ u = {x | A *ᵥ x ≤ b ∧ ℓ ≤ x ∧ x ≤ u} := rfl

@[simp, grind =]
theorem mem_mcLPFeasibleSet_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {ℓ u x : n → ℝ} : x ∈ mcLPFeasibleSet A b ℓ u ↔ A *ᵥ x ≤ b ∧ ℓ ≤ x ∧ x ≤ u := Iff.rfl

/-- Polyhedral feasible set `{x | A *ᵥ x ≤ b}` of a multi-criteria linear program without explicit
finite box bounds, defined transparently via `Matrix.halfspacePolyhedron`. -/
abbrev mcLPUnboundedFeasibleSet {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    Set (n → ℝ) :=
  A.halfspacePolyhedron b

theorem mcLPUnboundedFeasibleSet_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    mcLPUnboundedFeasibleSet A b = {x | A *ᵥ x ≤ b} := rfl

@[grind =]
theorem mem_mcLPUnboundedFeasibleSet_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {x : n → ℝ} : x ∈ mcLPUnboundedFeasibleSet A b ↔ A *ᵥ x ≤ b := Iff.rfl

/-- Inclusion of `mcLPFeasibleSet` in `mcLPUnboundedFeasibleSet` by forgetting box bounds. -/
theorem mcLPFeasibleSet_subset_mcLPUnboundedFeasibleSet {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (ℓ u : n → ℝ) :
    mcLPFeasibleSet A b ℓ u ⊆ mcLPUnboundedFeasibleSet A b := fun _ hx ↦ hx.1

/-- Decomposition of `mcLPFeasibleSet` as the intersection of `mcLPUnboundedFeasibleSet` with the
order interval `Set.Icc ℓ u`. -/
theorem mcLPFeasibleSet_eq_inter {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (ℓ u : n → ℝ) :
    mcLPFeasibleSet A b ℓ u = mcLPUnboundedFeasibleSet A b ∩ Set.Icc ℓ u := by
  ext x
  simp only [mem_mcLPFeasibleSet_iff, Set.mem_inter_iff, mem_mcLPUnboundedFeasibleSet_iff,
    Set.mem_Icc]

/-- Linear vector objective `x ↦ G *ᵥ x` of a multi-criteria linear program. -/
def mcLPObj {k n : Type*} [Fintype n] (G : Matrix k n ℝ) (x : n → ℝ) : k → ℝ := G *ᵥ x

theorem mcLPObj_def {k n : Type*} [Fintype n] (G : Matrix k n ℝ) (x : n → ℝ) :
    mcLPObj G x = G *ᵥ x := rfl

@[simp, grind =]
theorem mcLPObj_apply {k n : Type*} [Fintype n] (G : Matrix k n ℝ) (x : n → ℝ) :
    mcLPObj G x = G *ᵥ x := rfl

/-- The polyhedral set `mcLPUnboundedFeasibleSet A b` is convex over `ℝ`. -/
theorem convex_mcLPUnboundedFeasibleSet {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) : Convex ℝ (mcLPUnboundedFeasibleSet A b) :=
  A.convex_halfspacePolyhedron b

/-- The box-bounded LP feasible set `mcLPFeasibleSet A b ℓ u` is convex over `ℝ`. -/
theorem convex_mcLPFeasibleSet {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (ℓ u : n → ℝ) : Convex ℝ (mcLPFeasibleSet A b ℓ u) := by
  rw [mcLPFeasibleSet_eq_inter]
  exact (convex_mcLPUnboundedFeasibleSet A b).inter (convex_Icc ℓ u)

/-! #### Explicit block-matrix LP reformulation of the IMRT problem -/

/-- Row index type for the block-matrix LP representation of `imrtFeasibleSet`: beamlet
nonnegativity rows `B`, lower structure-dose rows `{sv : S × V // sv.1 ∈ C ∧ sv.2 ∈ I sv.1}`,
upper structure-dose rows `{sv : S × V // sv.1 ∈ C ∧ sv.2 ∈ I sv.1}`, and epigraph objective rows
`{ov : O × V // ov.2 ∈ I (objStruct ov.1)}`. -/
abbrev ImrtConstraintIdx (V B S O : Type*) (I : S → Set V) (C : Set S) (objStruct : O → S) :
    Type _ :=
  B ⊕ {sv : S × V // sv.1 ∈ C ∧ sv.2 ∈ I sv.1} ⊕
    {sv : S × V // sv.1 ∈ C ∧ sv.2 ∈ I sv.1} ⊕ {ov : O × V // ov.2 ∈ I (objStruct ov.1)}

/-- Constraint matrix encoding `imrtFeasibleSet D I C bLb bUb objStruct` in the canonical form
`A *ᵥ Sum.elim x z ≤ b` over columns `B ⊕ O`. -/
noncomputable def imrtLPMatrix {V B S O : Type*} (D : Matrix V B ℝ) (I : S → Set V) (C : Set S)
    (objStruct : O → S) : Matrix (ImrtConstraintIdx V B S O I C objStruct) (B ⊕ O) ℝ := by
  classical
  exact Matrix.of fun r c ↦
    match r, c with
    | Sum.inl j, Sum.inl j' => if j' = j then -1 else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr (Sum.inl sv), Sum.inl j' => -D sv.1.2 j'
    | Sum.inr (Sum.inl _), Sum.inr _ => 0
    | Sum.inr (Sum.inr (Sum.inl sv)), Sum.inl j' => D sv.1.2 j'
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr _ => 0
    | Sum.inr (Sum.inr (Sum.inr ov)), Sum.inl j' => D ov.1.2 j'
    | Sum.inr (Sum.inr (Sum.inr ov)), Sum.inr o' => if o' = ov.1.1 then -1 else 0

/-- Right-hand side vector pairing with `imrtLPMatrix` to encode `imrtFeasibleSet`. -/
def imrtLPRhs {V B S O : Type*} (I : S → Set V) (C : Set S) (bLb bUb : S → ℝ)
    (objStruct : O → S) : ImrtConstraintIdx V B S O I C objStruct → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl sv) => -bLb sv.1.1
  | Sum.inr (Sum.inr (Sum.inl sv)) => bUb sv.1.1
  | Sum.inr (Sum.inr (Sum.inr _)) => 0

/-- Objective matrix `G : Matrix O (B ⊕ O) ℝ` projecting `Sum.elim x z` onto the auxiliary
structure variables `z`. -/
noncomputable def imrtLPObjMatrix (B O : Type*) : Matrix O (B ⊕ O) ℝ := by
  classical
  exact Matrix.of fun o c ↦
    match c with
    | Sum.inl _ => 0
    | Sum.inr o' => if o' = o then 1 else 0

/-- Helper evaluating `imrtLPMatrix *ᵥ Sum.elim x z` on each row block. -/
private lemma imrtLPMatrix_mulVec {V B S O : Type*} [Fintype B] [Fintype O] (D : Matrix V B ℝ)
    (I : S → Set V) (C : Set S) (objStruct : O → S) (x : B → ℝ) (z : O → ℝ) :
    (∀ j : B, (imrtLPMatrix D I C objStruct *ᵥ Sum.elim x z) (Sum.inl j) = -x j) ∧
    (∀ sv : {sv : S × V // sv.1 ∈ C ∧ sv.2 ∈ I sv.1},
      (imrtLPMatrix D I C objStruct *ᵥ Sum.elim x z) (Sum.inr (Sum.inl sv)) =
        -(D *ᵥ x) sv.1.2) ∧
    (∀ sv : {sv : S × V // sv.1 ∈ C ∧ sv.2 ∈ I sv.1},
      (imrtLPMatrix D I C objStruct *ᵥ Sum.elim x z) (Sum.inr (Sum.inr (Sum.inl sv))) =
        (D *ᵥ x) sv.1.2) ∧
    (∀ ov : {ov : O × V // ov.2 ∈ I (objStruct ov.1)},
      (imrtLPMatrix D I C objStruct *ᵥ Sum.elim x z) (Sum.inr (Sum.inr (Sum.inr ov))) =
        (D *ᵥ x) ov.1.2 - z ov.1.1) := by
  classical
  refine ⟨fun j ↦ ?_, fun sv ↦ ?_, fun sv ↦ ?_, fun ov ↦ ?_⟩
  · simp [imrtLPMatrix, Matrix.mulVec, dotProduct]
  · simp [imrtLPMatrix, Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
  · simp [imrtLPMatrix, Matrix.mulVec, dotProduct]
  · simp [imrtLPMatrix, Matrix.mulVec, dotProduct, sub_eq_add_neg]

/-- **Block-matrix LP equivalence for IMRT feasibility**: a pair `xz = (x, z)` belongs to
`imrtFeasibleSet D I C bLb bUb objStruct` if and only if `Sum.elim xz.1 xz.2` belongs to
`mcLPUnboundedFeasibleSet (imrtLPMatrix D I C objStruct) (imrtLPRhs I C bLb bUb objStruct)`. -/
theorem mem_imrtFeasibleSet_iff_mem_mcLPUnboundedFeasibleSet {V B S O : Type*} [Fintype B]
    [Fintype O] {D : Matrix V B ℝ} {I : S → Set V} {C : Set S} {bLb bUb : S → ℝ}
    {objStruct : O → S} {xz : (B → ℝ) × (O → ℝ)} :
    xz ∈ imrtFeasibleSet D I C bLb bUb objStruct ↔
      Sum.elim xz.1 xz.2 ∈
        mcLPUnboundedFeasibleSet (imrtLPMatrix D I C objStruct)
          (imrtLPRhs I C bLb bUb objStruct) := by
  obtain ⟨hB, hLb, hUb, hObj⟩ := imrtLPMatrix_mulVec D I C objStruct xz.1 xz.2
  rw [mem_imrtFeasibleSet_iff, mem_mcLPUnboundedFeasibleSet_iff]
  constructor
  · rintro ⟨hx0, hdose, hepi⟩ r
    rcases r with j | sv | sv | ov
    · rw [hB j, imrtLPRhs]; exact neg_nonpos.mpr (hx0 j)
    · rw [hLb sv, imrtLPRhs]; linarith [(hdose sv.1.1 sv.2.1 sv.1.2 sv.2.2).1]
    · rw [hUb sv, imrtLPRhs]; exact (hdose sv.1.1 sv.2.1 sv.1.2 sv.2.2).2
    · rw [hObj ov, imrtLPRhs]; linarith [hepi ov.1.1 ov.1.2 ov.2]
  · intro hlp
    refine ⟨fun j ↦ ?_, fun s hs i hi ↦ ⟨?_, ?_⟩, fun o i hi ↦ ?_⟩
    · have hj := hlp (Sum.inl j)
      rw [hB j, imrtLPRhs] at hj
      exact neg_nonpos.mp hj
    · have hsv := hlp (Sum.inr (Sum.inl ⟨(s, i), hs, hi⟩))
      rw [hLb, imrtLPRhs] at hsv; linarith
    · have hsv := hlp (Sum.inr (Sum.inr (Sum.inl ⟨(s, i), hs, hi⟩)))
      rw [hUb, imrtLPRhs] at hsv; exact hsv
    · have hov := hlp (Sum.inr (Sum.inr (Sum.inr ⟨(o, i), hi⟩)))
      rw [hObj, imrtLPRhs] at hov; linarith

/-- Under box bounds `ℓ ≤ Sum.elim xz.1 xz.2 ≤ u`, IMRT feasibility together with those bounds
is equivalent to membership in `mcLPFeasibleSet`. -/
theorem mem_imrtFeasibleSet_and_bounds_iff_mem_mcLPFeasibleSet {V B S O : Type*} [Fintype B]
    [Fintype O] {D : Matrix V B ℝ} {I : S → Set V} {C : Set S} {bLb bUb : S → ℝ}
    {objStruct : O → S} {ℓ u : B ⊕ O → ℝ} {xz : (B → ℝ) × (O → ℝ)} :
    (xz ∈ imrtFeasibleSet D I C bLb bUb objStruct ∧
      ℓ ≤ Sum.elim xz.1 xz.2 ∧ Sum.elim xz.1 xz.2 ≤ u) ↔
      Sum.elim xz.1 xz.2 ∈
        mcLPFeasibleSet (imrtLPMatrix D I C objStruct) (imrtLPRhs I C bLb bUb objStruct) ℓ u := by
  rw [mem_mcLPFeasibleSet_iff, ← mem_mcLPUnboundedFeasibleSet_iff,
    mem_imrtFeasibleSet_iff_mem_mcLPUnboundedFeasibleSet]

/-- Evaluating `mcLPObj (imrtLPObjMatrix B O)` on `Sum.elim xz.1 xz.2` recovers `imrtObj xz`. -/
theorem mcLPObj_imrtLPObjMatrix {B O : Type*} [Fintype B] [Fintype O]
    (xz : (B → ℝ) × (O → ℝ)) :
    mcLPObj (imrtLPObjMatrix B O) (Sum.elim xz.1 xz.2) = imrtObj xz := by
  classical
  ext o
  simp [mcLPObj, imrtLPObjMatrix, imrtObj, Matrix.mulVec, dotProduct]

/-- Equivalence of Pareto efficiency between the IMRT formulation `(imrtFeasibleSet, imrtObj)` and
its multi-criteria LP representation `(mcLPUnboundedFeasibleSet, mcLPObj)`. -/
theorem isEfficient_imrt_iff_mcLP {V B S O : Type*} [Fintype B] [Fintype O] (D : Matrix V B ℝ)
    (I : S → Set V) (C : Set S) (bLb bUb : S → ℝ) (objStruct : O → S)
    (xzStar : (B → ℝ) × (O → ℝ)) :
    Multiobjective.IsEfficient (imrtFeasibleSet D I C bLb bUb objStruct) imrtObj xzStar ↔
      Multiobjective.IsEfficient
        (mcLPUnboundedFeasibleSet (imrtLPMatrix D I C objStruct)
          (imrtLPRhs I C bLb bUb objStruct))
        (mcLPObj (imrtLPObjMatrix B O)) (Sum.elim xzStar.1 xzStar.2) := by
  let g : (B → ℝ) × (O → ℝ) → (B ⊕ O → ℝ) := fun xz ↦ Sum.elim xz.1 xz.2
  have hpre : g ⁻¹' mcLPUnboundedFeasibleSet (imrtLPMatrix D I C objStruct)
      (imrtLPRhs I C bLb bUb objStruct) = imrtFeasibleSet D I C bLb bUb objStruct := by
    ext xz; exact mem_imrtFeasibleSet_iff_mem_mcLPUnboundedFeasibleSet.symm
  have hsurj : Function.Surjective g := fun v ↦
    ⟨(v ∘ Sum.inl, v ∘ Sum.inr), by ext c; rcases c with j | o <;> rfl⟩
  have hobj : mcLPObj (imrtLPObjMatrix B O) ∘ g = imrtObj := by
    ext xz o; exact congr_fun (mcLPObj_imrtLPObjMatrix xz) o
  rw [← hpre, ← hobj]
  exact Multiobjective.isEfficient_preimage_iff ((Set.subset_univ _).trans hsurj.range_eq.ge)

/-! #### Classical worst-case feasibility and inverse robustness -/

/-- Classical worst-case linear inequality feasibility: `p.1 *ᵥ x ≤ p.2` for every scenario
`p = (A, b)` in the uncertainty set `U`. -/
def IsWorstCaseFeasible {m n : Type*} [Fintype n] (U : Set (Matrix m n ℝ × (m → ℝ)))
    (x : n → ℝ) : Prop :=
  ∀ p ∈ U, p.1 *ᵥ x ≤ p.2

theorem isWorstCaseFeasible_def {m n : Type*} [Fintype n] (U : Set (Matrix m n ℝ × (m → ℝ)))
    (x : n → ℝ) : IsWorstCaseFeasible U x = (∀ p ∈ U, p.1 *ᵥ x ≤ p.2) := rfl

@[simp, grind =]
theorem isWorstCaseFeasible_iff {m n : Type*} [Fintype n] {U : Set (Matrix m n ℝ × (m → ℝ))}
    {x : n → ℝ} : IsWorstCaseFeasible U x ↔ ∀ p ∈ U, p.1 *ᵥ x ≤ p.2 := Iff.rfl

/-- Every vector `x` is vacuously worst-case feasible for the empty uncertainty set. -/
theorem isWorstCaseFeasible_empty {m n : Type*} [Fintype n] (x : n → ℝ) :
    IsWorstCaseFeasible (∅ : Set (Matrix m n ℝ × (m → ℝ))) x := by
  simp only [isWorstCaseFeasible_iff, Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true]

/-- Over a singleton nominal scenario `{(A, b)}`, worst-case feasibility reduces to
`x ∈ mcLPUnboundedFeasibleSet A b`. -/
theorem isWorstCaseFeasible_singleton_iff {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (x : n → ℝ) :
    IsWorstCaseFeasible {(A, b)} x ↔ x ∈ mcLPUnboundedFeasibleSet A b := by
  simp only [isWorstCaseFeasible_iff, Set.mem_singleton_iff, forall_eq,
    mem_mcLPUnboundedFeasibleSet_iff]

/-- Worst-case feasibility over a union `U₁ ∪ U₂` splits into conjunction. -/
theorem isWorstCaseFeasible_union_iff {m n : Type*} [Fintype n]
    {U₁ U₂ : Set (Matrix m n ℝ × (m → ℝ))} {x : n → ℝ} :
    IsWorstCaseFeasible (U₁ ∪ U₂) x ↔ IsWorstCaseFeasible U₁ x ∧ IsWorstCaseFeasible U₂ x := by
  simp only [isWorstCaseFeasible_iff, Set.mem_union]
  exact ⟨fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩,
    fun h p hp ↦ hp.elim (h.1 p) (h.2 p)⟩

/-- **Antitonicity of worst-case feasibility under uncertainty-set inclusion**: shrinking an
uncertainty set from `U` to a subset `W ⊆ U` preserves worst-case feasibility. -/
theorem IsWorstCaseFeasible.of_subset {m n : Type*} [Fintype n]
    {W U : Set (Matrix m n ℝ × (m → ℝ))} {x : n → ℝ} (hU : IsWorstCaseFeasible U x)
    (hWU : W ⊆ U) : IsWorstCaseFeasible W x :=
  fun p hp ↦ hU p (hWU hp)

/-- For any uncertainty set `U`, the worst-case feasible decision set
`{x | IsWorstCaseFeasible U x}` is convex over `ℝ`. -/
theorem convex_setOf_isWorstCaseFeasible {m n : Type*} [Fintype n]
    (U : Set (Matrix m n ℝ × (m → ℝ))) : Convex ℝ {x : n → ℝ | IsWorstCaseFeasible U x} := by
  intro x₁ hx₁ x₂ hx₂ c₁ c₂ hc₁ hc₂ hsum
  simp only [Set.mem_ofPred_eq, isWorstCaseFeasible_iff] at hx₁ hx₂ ⊢
  intro p hp
  exact convex_mcLPUnboundedFeasibleSet p.1 p.2 (hx₁ p hp) (hx₂ p hp) hc₁ hc₂ hsum

/-- Joint decision-and-uncertainty feasible set of the inverse-robust multi-criteria formulation
over a family `𝒲` of candidate uncertainty sets and box bounds `ℓ ≤ x ≤ u`. -/
def invRobFeasibleSet {m n : Type*} [Fintype n] (𝒲 : Set (Set (Matrix m n ℝ × (m → ℝ))))
    (ℓ u : n → ℝ) : Set ((n → ℝ) × Set (Matrix m n ℝ × (m → ℝ))) :=
  {xW | xW.2 ∈ 𝒲 ∧ IsWorstCaseFeasible xW.2 xW.1 ∧ ℓ ≤ xW.1 ∧ xW.1 ≤ u}

theorem invRobFeasibleSet_def {m n : Type*} [Fintype n]
    (𝒲 : Set (Set (Matrix m n ℝ × (m → ℝ)))) (ℓ u : n → ℝ) :
    invRobFeasibleSet 𝒲 ℓ u =
      {xW | xW.2 ∈ 𝒲 ∧ IsWorstCaseFeasible xW.2 xW.1 ∧ ℓ ≤ xW.1 ∧ xW.1 ≤ u} := rfl

@[simp, grind =]
theorem mem_invRobFeasibleSet_iff {m n : Type*} [Fintype n]
    {𝒲 : Set (Set (Matrix m n ℝ × (m → ℝ)))} {ℓ u : n → ℝ}
    {xW : (n → ℝ) × Set (Matrix m n ℝ × (m → ℝ))} :
    xW ∈ invRobFeasibleSet 𝒲 ℓ u ↔
      xW.2 ∈ 𝒲 ∧ IsWorstCaseFeasible xW.2 xW.1 ∧ ℓ ≤ xW.1 ∧ xW.1 ≤ u := Iff.rfl

/-- **Monotonicity of `invRobFeasibleSet` under family inclusion `𝒲₁ ⊆ 𝒲₂`**. -/
theorem invRobFeasibleSet_mono {m n : Type*} [Fintype n]
    {𝒲₁ 𝒲₂ : Set (Set (Matrix m n ℝ × (m → ℝ)))} (h𝒲 : 𝒲₁ ⊆ 𝒲₂) (ℓ u : n → ℝ) :
    invRobFeasibleSet 𝒲₁ ℓ u ⊆ invRobFeasibleSet 𝒲₂ ℓ u :=
  fun _ hxW ↦ ⟨h𝒲 hxW.1, hxW.2⟩

/-- Any classical worst-case feasible vector `x` on a reference uncertainty set `U` with
`ℓ ≤ x ≤ u` yields an inverse-robust feasible pair `(x, W)` for every subset `W ∈ 𝒲` satisfying
`W ⊆ U`. -/
theorem mem_invRobFeasibleSet_of_isWorstCaseFeasible_superset {m n : Type*} [Fintype n]
    {𝒲 : Set (Set (Matrix m n ℝ × (m → ℝ)))} {W U : Set (Matrix m n ℝ × (m → ℝ))}
    {ℓ u x : n → ℝ} (hW : W ∈ 𝒲) (hWU : W ⊆ U) (hU : IsWorstCaseFeasible U x) (hℓ : ℓ ≤ x)
    (hu : x ≤ u) : (x, W) ∈ invRobFeasibleSet 𝒲 ℓ u :=
  ⟨hW, hU.of_subset hWU, hℓ, hu⟩

/-- Multi-criteria objective of the inverse-robust problem combining the linear criteria `G *ᵥ x`
with minimization of the negated uncertainty-set utility `-ϑ W` (corresponding to maximizing
`ϑ W`). -/
def invRobObj {k m n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (ϑ : Set (Matrix m n ℝ × (m → ℝ)) → ℝ)
    (xW : (n → ℝ) × Set (Matrix m n ℝ × (m → ℝ))) : k ⊕ Unit → ℝ :=
  Sum.elim (G *ᵥ xW.1) (fun _ ↦ -ϑ xW.2)

theorem invRobObj_def {k m n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (ϑ : Set (Matrix m n ℝ × (m → ℝ)) → ℝ)
    (xW : (n → ℝ) × Set (Matrix m n ℝ × (m → ℝ))) :
    invRobObj G ϑ xW = Sum.elim (G *ᵥ xW.1) (fun _ ↦ -ϑ xW.2) := rfl

@[simp, grind =]
theorem invRobObj_inl {k m n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (ϑ : Set (Matrix m n ℝ × (m → ℝ)) → ℝ)
    (xW : (n → ℝ) × Set (Matrix m n ℝ × (m → ℝ))) (i : k) :
    invRobObj G ϑ xW (Sum.inl i) = (G *ᵥ xW.1) i := rfl

@[simp, grind =]
theorem invRobObj_inr {k m n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (ϑ : Set (Matrix m n ℝ × (m → ℝ)) → ℝ)
    (xW : (n → ℝ) × Set (Matrix m n ℝ × (m → ℝ))) (u : Unit) :
    invRobObj G ϑ xW (Sum.inr u) = -ϑ xW.2 := by
  simp only [invRobObj_def, Sum.elim_inr]

end IMRTAndInverseRobustness

/-! ### Super-voxel row statistics and clustering matrix -/

section VoxelClustering

/-- Empirical mean `(∑ j, D i j) / card n` of the $i$-th voxel row of a dose-influence matrix
`D`. -/
noncomputable def rowMean {m n : Type*} [Fintype n] (D : Matrix m n ℝ) (i : m) : ℝ :=
  (∑ j : n, D i j) / (Fintype.card n : ℝ)

theorem rowMean_def {m n : Type*} [Fintype n] (D : Matrix m n ℝ) (i : m) :
    rowMean D i = (∑ j : n, D i j) / (Fintype.card n : ℝ) := rfl

@[simp, grind =]
theorem rowMean_apply {m n : Type*} [Fintype n] (D : Matrix m n ℝ) (i : m) :
    rowMean D i = (∑ j : n, D i j) / (Fintype.card n : ℝ) := rfl

/-- Centered row deviations sum to zero when `n` is nonempty. -/
theorem sum_sub_rowMean_eq_zero {m n : Type*} [Fintype n] [Nonempty n] (D : Matrix m n ℝ)
    (i : m) : ∑ j : n, (D i j - rowMean D i) = 0 := by
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, rowMean_apply,
    mul_div_cancel₀ _ hcard, sub_self]

/-- Empirical variance `(∑ j, (D i j - rowMean D i) ^ 2) / card n` of the $i$-th voxel row of
`D`. -/
noncomputable def rowVariance {m n : Type*} [Fintype n] (D : Matrix m n ℝ) (i : m) : ℝ :=
  (∑ j : n, (D i j - rowMean D i) ^ 2) / (Fintype.card n : ℝ)

theorem rowVariance_def {m n : Type*} [Fintype n] (D : Matrix m n ℝ) (i : m) :
    rowVariance D i = (∑ j : n, (D i j - rowMean D i) ^ 2) / (Fintype.card n : ℝ) := rfl

@[simp, grind =]
theorem rowVariance_apply {m n : Type*} [Fintype n] (D : Matrix m n ℝ) (i : m) :
    rowVariance D i = (∑ j : n, (D i j - rowMean D i) ^ 2) / (Fintype.card n : ℝ) := rfl

/-- The empirical row variance `rowVariance D i` is nonnegative for every voxel `i`. -/
theorem rowVariance_nonneg {m n : Type*} [Fintype n] (D : Matrix m n ℝ) (i : m) :
    0 ≤ rowVariance D i :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Two-dimensional statistical feature vector `![rowMean D i, rowVariance D i]` of voxel row `i`
in a dose-influence matrix `D` (forming the $2 \times m$ feature list used for super-voxel
clustering). -/
noncomputable def voxelStats {m n : Type*} [Fintype n] (D : Matrix m n ℝ) (i : m) : Fin 2 → ℝ :=
  ![rowMean D i, rowVariance D i]

theorem voxelStats_def {m n : Type*} [Fintype n] (D : Matrix m n ℝ) (i : m) :
    voxelStats D i = ![rowMean D i, rowVariance D i] := rfl

@[simp, grind =]
theorem voxelStats_zero {m n : Type*} [Fintype n] (D : Matrix m n ℝ) (i : m) :
    voxelStats D i 0 = rowMean D i := rfl

@[simp, grind =]
theorem voxelStats_one {m n : Type*} [Fintype n] (D : Matrix m n ℝ) (i : m) :
    voxelStats D i 1 = rowVariance D i := rfl

/-- Super-voxel dose-influence matrix obtained by averaging rows of `D` within each voxel cluster
`cluster q : Finset m`. -/
noncomputable def clusterMatrix {m n K : Type*} (D : Matrix m n ℝ) (cluster : K → Finset m) :
    Matrix K n ℝ :=
  Matrix.of fun q j ↦ (∑ i ∈ cluster q, D i j) / ((cluster q).card : ℝ)

theorem clusterMatrix_def {m n K : Type*} (D : Matrix m n ℝ) (cluster : K → Finset m) :
    clusterMatrix D cluster =
      Matrix.of fun q j ↦ (∑ i ∈ cluster q, D i j) / ((cluster q).card : ℝ) := rfl

@[simp, grind =]
theorem clusterMatrix_apply {m n K : Type*} (D : Matrix m n ℝ) (cluster : K → Finset m) (q : K)
    (j : n) : clusterMatrix D cluster q j = (∑ i ∈ cluster q, D i j) / ((cluster q).card : ℝ) :=
  rfl

/-- **Super-voxel dose aggregation**: the dose `(clusterMatrix D cluster *ᵥ x) q` delivered to
super-voxel `q` equals the arithmetic mean of the individual voxel doses `(D *ᵥ x) i` over
`i ∈ cluster q`. -/
theorem clusterMatrix_mulVec {m n K : Type*} [Fintype n] (D : Matrix m n ℝ)
    (cluster : K → Finset m) (x : n → ℝ) (q : K) :
    (clusterMatrix D cluster *ᵥ x) q =
      (∑ i ∈ cluster q, (D *ᵥ x) i) / ((cluster q).card : ℝ) := by
  simp only [Matrix.mulVec, dotProduct, clusterMatrix_apply, div_mul_eq_mul_div, ← Finset.sum_div,
    Finset.sum_mul]
  rw [Finset.sum_comm]

/-- On a nonempty voxel cluster `cluster q`, if every voxel `i ∈ cluster q` satisfies the lower
dose bound `bLb ≤ (D *ᵥ x) i`, then the super-voxel dose satisfies
`bLb ≤ (clusterMatrix D cluster *ᵥ x) q`. -/
theorem le_clusterMatrix_mulVec {m n K : Type*} [Fintype n] {D : Matrix m n ℝ}
    {cluster : K → Finset m} {x : n → ℝ} {q : K} {bLb : ℝ} (hne : (cluster q).Nonempty)
    (hlb : ∀ i ∈ cluster q, bLb ≤ (D *ᵥ x) i) :
    bLb ≤ (clusterMatrix D cluster *ᵥ x) q := by
  have hpos : (0 : ℝ) < ((cluster q).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  rw [clusterMatrix_mulVec, le_div_iff₀ hpos]
  calc
    bLb * ((cluster q).card : ℝ) = ∑ _i ∈ cluster q, bLb := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ cluster q, (D *ᵥ x) i := Finset.sum_le_sum hlb

/-- On a nonempty voxel cluster `cluster q`, if every voxel `i ∈ cluster q` satisfies the upper
dose bound `(D *ᵥ x) i ≤ bUb`, then the super-voxel dose satisfies
`(clusterMatrix D cluster *ᵥ x) q ≤ bUb`. -/
theorem clusterMatrix_mulVec_le {m n K : Type*} [Fintype n] {D : Matrix m n ℝ}
    {cluster : K → Finset m} {x : n → ℝ} {q : K} {bUb : ℝ} (hne : (cluster q).Nonempty)
    (hub : ∀ i ∈ cluster q, (D *ᵥ x) i ≤ bUb) :
    (clusterMatrix D cluster *ᵥ x) q ≤ bUb := by
  have hpos : (0 : ℝ) < ((cluster q).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  rw [clusterMatrix_mulVec, div_le_iff₀ hpos]
  calc
    ∑ i ∈ cluster q, (D *ᵥ x) i ≤ ∑ _i ∈ cluster q, bUb := Finset.sum_le_sum hub
    _ = bUb * ((cluster q).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Combined lower and upper dose-bound preservation for a nonempty super-voxel cluster. -/
theorem clusterMatrix_mulVec_mem_Icc {m n K : Type*} [Fintype n] {D : Matrix m n ℝ}
    {cluster : K → Finset m} {x : n → ℝ} {q : K} {bLb bUb : ℝ} (hne : (cluster q).Nonempty)
    (hb : ∀ i ∈ cluster q, bLb ≤ (D *ᵥ x) i ∧ (D *ᵥ x) i ≤ bUb) :
    (clusterMatrix D cluster *ᵥ x) q ∈ Set.Icc bLb bUb :=
  ⟨le_clusterMatrix_mulVec hne fun i hi ↦ (hb i hi).1,
    clusterMatrix_mulVec_le hne fun i hi ↦ (hb i hi).2⟩

/-- Any IMRT-feasible beamlet fluence vector `x` satisfies all structure-wise lower and upper
super-voxel dose bounds `bLb s ≤ (clusterMatrix D (cluster s) *ᵥ x) q ≤ bUb s` whenever each
cluster `cluster s q` is nonempty and contained in structure `I s`. -/
theorem imrtFeasibleSet_clusterMatrix {V B S O K : Type*} [Fintype B] {D : Matrix V B ℝ}
    {I : S → Set V} {C : Set S} {bLb bUb : S → ℝ} {objStruct : O → S}
    {x : B → ℝ} {z : O → ℝ} (hxz : (x, z) ∈ imrtFeasibleSet D I C bLb bUb objStruct)
    (cluster : S → K → Finset V)
    (hcluster : ∀ s ∈ C, ∀ q, (cluster s q).Nonempty ∧ (cluster s q : Set V) ⊆ I s) :
    ∀ s ∈ C, ∀ q,
      bLb s ≤ (clusterMatrix D (cluster s) *ᵥ x) q ∧
        (clusterMatrix D (cluster s) *ᵥ x) q ≤ bUb s := by
  intro s hs q
  obtain ⟨hne, hsub⟩ := hcluster s hs q
  exact clusterMatrix_mulVec_mem_Icc hne fun i hi ↦ hxz.2.1 s hs i (hsub hi)

end VoxelClustering

/-! ### Separating witnesses and non-vacuity on `Fin 2 → ℝ` -/

section SeparatingWitnesses

/-- On `{v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}`, `![1, 1]` is strictly Pareto efficient for `id`. -/
theorem isStrictlyEfficient_boxGeOne_witness :
    IsStrictlyEfficient {v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1} id ![1, 1] := by
  refine isStrictlyEfficient_iff_eq_of_le.mpr ⟨⟨by norm_num, by norm_num⟩, fun v hv hle ↦ ?_⟩
  ext i
  fin_cases i
  · exact le_antisymm (hle 0) hv.1
  · exact le_antisymm (hle 1) hv.2

/-- Explicit witness on `Fin 2 → ℝ` separating `IsStrictlyEfficient` from
`Multiobjective.IsEfficient`: two distinct feasible decisions attaining the same Pareto-optimal
objective vector `![1, 2]` are Pareto efficient without being strictly Pareto efficient. -/
theorem exists_isEfficient_not_isStrictlyEfficient :
    ∃ (S : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → Fin 2 → ℝ) (xStar : Fin 2 → ℝ),
      Multiobjective.IsEfficient S f xStar ∧ ¬ IsStrictlyEfficient S f xStar := by
  refine ⟨{![1, 0], ![0, 1]}, fun v ↦ ![v 0 + v 1, 2 * (v 0 + v 1)], ![1, 0], ?_, ?_⟩
  · rw [Multiobjective.isEfficient_iff]
    refine ⟨by simp, ?_⟩
    rintro v (rfl | rfl) hlt
    · exact lt_irrefl _ hlt
    · have h0 := (Pi.lt_def.mp hlt).2
      obtain ⟨i, hi⟩ := h0
      fin_cases i <;> norm_num at hi
  · intro hstrict
    have hne : (![0, 1] : Fin 2 → ℝ) ≠ ![1, 0] := fun heq ↦ by
      have h0 := congr_fun heq 0; norm_num at h0
    refine hstrict.not_le (x := ![0, 1]) (by simp) hne fun i ↦ ?_
    fin_cases i <;> norm_num

/-- Explicit witness on `Fin 2 → ℝ` separating `Multiobjective.IsEfficient` from
`Multiobjective.IsWeaklyEfficient`. -/
theorem exists_isWeaklyEfficient_not_isEfficient :
    ∃ (S : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → Fin 2 → ℝ) (xStar : Fin 2 → ℝ),
      Multiobjective.IsWeaklyEfficient S f xStar ∧ ¬ Multiobjective.IsEfficient S f xStar :=
  Multiobjective.exists_isWeaklyEfficient_not_isEfficient

/-- Explicit witness on `Fin 2 → ℝ` separating `IsEpsEfficient` (`ε = 1 > 0`) from
`Multiobjective.IsEfficient`: on `{v | 1 ≤ v 0 ∧ 1 ≤ v 1}`, `![3 / 2, 3 / 2]` is $1$-efficient
yet strictly dominated by `![1, 1]`. -/
theorem exists_isEpsEfficient_not_isEfficient :
    ∃ (S : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → Fin 2 → ℝ) (ε : ℝ) (xStar : Fin 2 → ℝ),
      0 < ε ∧ IsEpsEfficient S f ε xStar ∧ ¬ Multiobjective.IsEfficient S f xStar := by
  refine ⟨{v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}, id, 1, ![3 / 2, 3 / 2], by norm_num, ?_, ?_⟩
  · refine ⟨⟨by norm_num, by norm_num⟩, fun v hv ⟨hle, _⟩ ↦ ?_⟩
    have h0 := hle 0
    have hv0 := hv.1
    simp only [id_eq, Matrix.cons_val_zero] at h0
    linarith
  · rw [Multiobjective.isEfficient_iff]
    intro h
    refine h.2 ![1, 1] ⟨by norm_num, by norm_num⟩ (Pi.lt_def.mpr ⟨fun i ↦ ?_, 0, ?_⟩)
    · fin_cases i <;> norm_num
    · norm_num

/-- Explicit witness on `Fin 2 → ℝ` separating `IsEpsEfficient` from `IsWeaklyEpsEfficient` at
strictly positive tolerance `ε = 1 > 0`. -/
theorem exists_isWeaklyEpsEfficient_not_isEpsEfficient :
    ∃ (S : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → Fin 2 → ℝ) (ε : ℝ) (xStar : Fin 2 → ℝ),
      0 < ε ∧ IsWeaklyEpsEfficient S f ε xStar ∧ ¬ IsEpsEfficient S f ε xStar := by
  refine ⟨{v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}, id, 1, ![2, 3], by norm_num, ?_, ?_⟩
  · refine ⟨⟨by norm_num, by norm_num⟩, fun v hv hdom ↦ ?_⟩
    rw [Multiobjective.stronglyDominates_iff] at hdom
    have h0 := hdom 0
    have hv0 := hv.1
    simp only [id_eq, Matrix.cons_val_zero] at h0
    linarith
  · intro heps
    refine heps.2 ![1, 1] ⟨by norm_num, by norm_num⟩ ⟨fun i ↦ ?_, fun heq ↦ ?_⟩
    · fin_cases i <;> norm_num
    · have h1 := congr_fun heq 1
      norm_num at h1

/-- On the non-convex three-point set `{![1, 5], ![5, 1], ![4, 4]}`, `![4, 4]` is the unique
optimal solution of the $\varepsilon$-constraint problem with bound vector `![4, 4]` for every
criterion `j : Fin 2`, even though `![4, 4]` minimizes no nonnegative nonzero weighted sum. -/
theorem unique_isEpsConstraintOpt_nonscalarizable_fin_two (j : Fin 2) :
    IsEpsConstraintOpt ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) id j ![4, 4] ![4, 4] ∧
      ∀ x, IsEpsConstraintOpt ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) id j ![4, 4] x →
        x = ![4, 4] := by
  have hopt :
      IsEpsConstraintOpt ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) id j ![4, 4] ![4, 4] :=
    IsEfficient.isEpsConstraintOpt Multiobjective.isEfficient_nonscalarizable_fin_two j
  refine ⟨hopt, fun x hx ↦ ?_⟩
  have hxS := hx.mem
  have hmin := hx.2 hopt.1
  fin_cases j
  · rcases hxS with rfl | rfl | rfl
    · have hc := (mem_epsConstraintSet_iff.mp hx.1).2 1 (by decide); norm_num at hc
    · norm_num at hmin
    · rfl
  · rcases hxS with rfl | rfl | rfl
    · norm_num at hmin
    · have hc := (mem_epsConstraintSet_iff.mp hx.1).2 0 (by decide); norm_num at hc
    · rfl

/-- Non-convex recovery witness on `Fin 2 → ℝ`: there exist a three-point feasible set `S` and
strictly Pareto-efficient point `xStar ∈ S` that is uniquely recovered by `IsEpsConstraintOpt`
for every criterion `j : Fin 2`, yet minimizes no nonnegative nonzero weighted sum. -/
theorem exists_nonscalarizable_unique_isEpsConstraintOpt :
    ∃ (S : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → Fin 2 → ℝ) (xStar : Fin 2 → ℝ),
      IsStrictlyEfficient S f xStar ∧
      (∀ j : Fin 2, IsEpsConstraintOpt S f j (f xStar) xStar ∧
        ∀ x, IsEpsConstraintOpt S f j (f xStar) x → x = xStar) ∧
      (∀ w : Fin 2 → ℝ, (∀ i, 0 ≤ w i) → (∃ i₀, 0 < w i₀) →
        ¬ IsMinOn (Multiobjective.weightedObj w f) S xStar) := by
  refine ⟨{![1, 5], ![5, 1], ![4, 4]}, id, ![4, 4], ?_,
    unique_isEpsConstraintOpt_nonscalarizable_fin_two,
    fun _ hw hw_pos ↦ Multiobjective.not_isMinOn_weightedObj_nonscalarizable_fin_two hw hw_pos⟩
  have h0 := unique_isEpsConstraintOpt_nonscalarizable_fin_two 0
  exact isStrictlyEfficient_of_unique_isEpsConstraintOpt h0.1 h0.2

/-- Non-vacuity witness for `imrtFeasibleSet` on a two-voxel, two-beamlet, two-structure
radiotherapy instance (target structure `0` with prescribed dose `[2, 3]` and organ-at-risk
structure `1` with epigraph variable). -/
theorem exists_nontrivial_imrtFeasibleSet :
    ∃ (D : Matrix (Fin 2) (Fin 2) ℝ) (I : Fin 2 → Set (Fin 2)) (C : Set (Fin 2))
      (bLb bUb : Fin 2 → ℝ) (xz : (Fin 2 → ℝ) × (Fin 1 → ℝ)),
      0 < xz.1 0 ∧ xz ∈ imrtFeasibleSet D I C bLb bUb (fun _ ↦ 1) := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨D, fun s ↦ {s}, {0}, ![2, 0], ![3, 5], (![1, 0], ![1]), by norm_num, ?_⟩
  rw [mem_imrtFeasibleSet_iff]
  refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun s hs i hi ↦ ?_, fun o i hi ↦ ?_⟩
  · rw [Set.mem_singleton_iff] at hs hi; subst hs; subst hi
    simp only [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · fin_cases o
    rw [Set.mem_singleton_iff] at hi; subst hi
    simp only [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end SeparatingWitnesses

end Papers.arxiv_2601_17750
