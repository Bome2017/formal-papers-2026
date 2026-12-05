module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vítor Gomes Chagas, Alberto Locatelli,
   Flávio Keidi Miyazawa, Manuel Iori, "The Quadratic Bin Packing Problem: Exact Formulations
   and Algorithm", arXiv:2604.03078 (v1), https://arxiv.org/abs/2604.03078v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03078.RepresentativeSetPartitioning
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import PaperLib.Optimization.Combinatorial.FractionalKnapsack

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Column Generation, GQKP Heuristics, and Exact Branch-and-Bound Pricing

Formalization under standard Lean axioms of the column generation master/dual formulations,
the Generalized Quadratic Knapsack Problem ($\mathrm{GQKP}$) pricing subproblem, the Constructive
Heuristic (CH) and Multiple Constructive Heuristic (MCH) dynamic programs, and the exact
combinatorial Branch-and-Bound (B&B) bounding and branching scheme for $\mathrm{QBPP}$.

## Main declarations

- **MP, RMP, and LP strong duality**: `IsMPFeasible`, `IsFSPFeasible.isMPFeasible`, `IsMPOptimal`,
  `mpFeasibleObjSet`, `mpOptVal`, `IsRMPFeasible`, `rmpObj`, `IsRMPOptimal`, `singletonCols`,
  `singletonCols_subset_feasiblePatterns_iff`, `isRMPFeasible_singletonCols`, `mpDualObj`,
  `IsMPDualFeasible`, `IsRMPDualFeasible`, `IsMPDualOptimal`, `mpDualFeasibleObjSet`,
  `mpDualOptVal`, `IsRMPDualOptimal`, `rmp_weak_duality`, `mp_weak_duality`,
  `mpOptVal_le_fspOptVal`, `exists_rmp_primal_dual_optimal`, `exists_mp_primal_dual_optimal`.
- **$\mathrm{GQKP}$ pricing and CG optimality**: `reducedCost`, `patternProfit`, `gqkpObj`,
  `IsGQKPFeasible`, `gqkpFeasibleObjSet`, `gqkpOptVal`, `reducedCost_eq_sub_patternProfit`,
  `isGQKPFeasible_patternIndicator_iff`, `gqkpObj_patternIndicator`,
  `exists_mem_feasiblePatterns_patternProfit_eq_gqkpOptVal`,
  `exists_negative_reducedCost_iff_lt_gqkpOptVal`, `isMPOptimal_extend_of_gqkpOptVal_le`.
- **CH and MCH heuristics**: `marginalProfit`, `patternProfit_insert`, `gqkpSortRatio`, `chDP`,
  `chDP_sound`, `chDP_mem_feasiblePatterns`, `chDP_exact_linear`, `topHCandidates`, `mchDP`,
  `mchDP_length_le`, `mchDP_sound`, `mchDP_negative_reducedCost_of_lt`.
- **Exact $\mathrm{GQKP}$ B&B**: `GQKPNode`, `GQKPNode.IsValid`, `gqkpRootNode`,
  `isValid_gqkpRootNode`, `IsNodeFeasiblePattern`, `nodeKPFeasibleSet`, `nodeKPVal`,
  `upperContrib`, `patternProfit_le_add_sum_upperContrib`,
  `exists_counterexample_prop1_without_disjoint_excluded`, `nodeUB`, `patternProfit_le_nodeUB`,
  `nodeKPFracVal`, `upperContribFrac`, `nodeUBFrac`, `nodeKPVal_le_nodeKPFracVal`,
  `upperContrib_le_upperContribFrac`, `nodeUB_le_nodeUBFrac`, `patternProfit_le_nodeUBFrac`,
  `greedyComplete`, `nodeLB`, `isNodeFeasiblePattern_greedyComplete`,
  `patternProfit_included_le_nodeLB`, `filterCapNode`, `isNodeFeasiblePattern_filterCapNode_iff`,
  `eq_included_of_undecided_eq_empty`, `branchInclude`, `branchExclude`,
  `isNodeFeasiblePattern_branch_iff`.

## Source correspondence
Corresponds to `arXiv:2604.03078v1` Sections 3–3.1.2 (`\label{sec:branch-and-price}`,
`arxiv.tex:381–535`).

## Formalization Notes
- **Statement discrepancy in Proposition 1 (`\label{UB_QKP_part1}`, `arxiv.tex:487–489`)**: The
  statement writes "Given a node $v = (I, O, U)$ ... and a pattern $P$ such that $I \subseteq P$,
  $p(P) \le p(I) + \sum_{i \in P \cap U} \overline{p}_i$", omitting $P \cap O = \emptyset$, which
  the proof's first identity (`arxiv.tex:491`) requires. When $P \cap O \neq \emptyset$ carries
  positive profit, the inequality fails (`exists_counterexample_prop1_without_disjoint_excluded`);
  `patternProfit_le_add_sum_upperContrib` proves the bound under `Disjoint P v.excluded`.
- **Formalization note (`arxiv.tex:481`)**: In $p(P)$ on line 481, the inner sum domain $j \in N$
  is a display typo for $j \in P$ (`\label{eq:QKP_formulation}`, `arxiv.tex:405, 491`).
-/

@[expose] public section
open scoped Matrix
namespace Papers.arxiv_2604_03078

/-! ### Master Problem (MP), Restricted Master Problem (RMP), and LP Duality -/

section RMPPrimitives
/-- Feasibility predicate for a Restricted Master Problem (RMP) over a column subset `cols`. -/
def IsRMPFeasible {ι : Type*} [DecidableEq ι] (cols : Finset (Finset ι)) (lam : Finset ι → ℝ) :
    Prop := (∀ i : ι, ∑ P ∈ cols.filter (i ∈ ·), lam P = 1) ∧ (∀ P ∈ cols, 0 ≤ lam P)
/-- Definitional unfolding of `IsRMPFeasible`. -/
theorem isRMPFeasible_def {ι : Type*} [DecidableEq ι] (cols : Finset (Finset ι))
    (lam : Finset ι → ℝ) : IsRMPFeasible cols lam =
      ((∀ i : ι, ∑ P ∈ cols.filter (i ∈ ·), lam P = 1) ∧ (∀ P ∈ cols, 0 ≤ lam P)) := rfl
/-- Equivalence characterization of `IsRMPFeasible`. -/
@[simp, grind =] theorem isRMPFeasible_iff {ι : Type*} [DecidableEq ι]
    (cols : Finset (Finset ι)) (lam : Finset ι → ℝ) : IsRMPFeasible cols lam ↔
      (∀ i : ι, ∑ P ∈ cols.filter (i ∈ ·), lam P = 1) ∧ (∀ P ∈ cols, 0 ≤ lam P) := Iff.rfl
/-- Dual objective function `∑ i, pi i` of the Master Problem. -/
def mpDualObj {ι : Type*} [Fintype ι] (pi : ι → ℝ) : ℝ := ∑ i : ι, pi i
/-- Definitional unfolding of `mpDualObj`. -/
theorem mpDualObj_def {ι : Type*} [Fintype ι] (pi : ι → ℝ) : mpDualObj pi = ∑ i : ι, pi i := rfl
/-- Feasibility predicate for the binary $\mathrm{GQKP}$ pricing formulation. -/
def IsGQKPFeasible {ι : Type*} [Fintype ι] (w : ι → ℝ) (W : ℝ) (z : ι → ℝ) : Prop :=
  ∑ i : ι, w i * z i ≤ W ∧ ∀ i : ι, Optimization.IsBinary (z i)
/-- Definitional unfolding of `IsGQKPFeasible`. -/
theorem isGQKPFeasible_def {ι : Type*} [Fintype ι] (w : ι → ℝ) (W : ℝ) (z : ι → ℝ) :
    IsGQKPFeasible w W z = (∑ i : ι, w i * z i ≤ W ∧ ∀ i : ι, Optimization.IsBinary (z i)) := rfl
/-- Equivalence characterization of `IsGQKPFeasible`. -/
@[simp, grind =] theorem isGQKPFeasible_iff {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (W : ℝ) (z : ι → ℝ) :
    IsGQKPFeasible w W z ↔ ∑ i : ι, w i * z i ≤ W ∧ ∀ i : ι, Optimization.IsBinary (z i) := Iff.rfl
/-- Binary indicator vector of a pattern `P : Finset ι`. -/
def patternIndicator {ι : Type*} [DecidableEq ι] (P : Finset ι) (i : ι) : ℝ :=
  if i ∈ P then 1 else 0
/-- Evaluation of `patternIndicator`. -/
@[simp, grind =] theorem patternIndicator_apply {ι : Type*} [DecidableEq ι]
    (P : Finset ι) (i : ι) : patternIndicator P i = if i ∈ P then 1 else 0 := rfl
end RMPPrimitives

section MPFeasibility
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Feasibility predicate for the Master Problem (MP), replacing binary domains by `0 ≤ lam P`. -/
def IsMPFeasible (w : ι → ℝ) (W : ℝ) (lam : Finset ι → ℝ) : Prop :=
  (∀ i : ι, ∑ P ∈ (feasiblePatterns w W).filter (i ∈ ·), lam P = 1) ∧
  (∀ P ∈ feasiblePatterns w W, 0 ≤ lam P)
/-- Definitional unfolding of `IsMPFeasible`. -/
theorem isMPFeasible_def (w : ι → ℝ) (W : ℝ) (lam : Finset ι → ℝ) :
    IsMPFeasible w W lam = ((∀ i : ι, ∑ P ∈ (feasiblePatterns w W).filter (i ∈ ·), lam P = 1) ∧
      (∀ P ∈ feasiblePatterns w W, 0 ≤ lam P)) := rfl
/-- Equivalence characterization of `IsMPFeasible`. -/
@[simp, grind =] theorem isMPFeasible_iff (w : ι → ℝ) (W : ℝ) (lam : Finset ι → ℝ) :
    IsMPFeasible w W lam ↔ (∀ i : ι, ∑ P ∈ (feasiblePatterns w W).filter (i ∈ ·), lam P = 1) ∧
      (∀ P ∈ feasiblePatterns w W, 0 ≤ lam P) := Iff.rfl
/-- Every $\mathrm{F_{SP}}$-feasible binary pattern selection is MP-feasible. -/
theorem IsFSPFeasible.isMPFeasible {w : ι → ℝ} {W : ℝ} {lam : Finset ι → ℝ}
    (h : IsFSPFeasible w W lam) : IsMPFeasible w W lam :=
  let ⟨hp, hb⟩ := (isFSPFeasible_iff w W lam).mp h; ⟨hp, fun P hP ↦ (hb P hP).nonneg⟩
/-- Root B&P column set consisting of all single-item patterns `{i}` (`i : ι`). -/
def singletonCols : Finset (Finset ι) := Finset.univ.image ({·})
/-- Definitional unfolding of `singletonCols`. -/
theorem singletonCols_def : (singletonCols : Finset (Finset ι)) = Finset.univ.image ({·}) := rfl
/-- Membership characterization for `singletonCols`. -/
@[simp, grind =] theorem mem_singletonCols_iff {P : Finset ι} :
    P ∈ singletonCols ↔ ∃ i : ι, P = {i} := by simp [singletonCols_def, eq_comm]
/-- All single-item patterns are feasible iff every item weight is at most `W`. -/
theorem singletonCols_subset_feasiblePatterns_iff (w : ι → ℝ) (W : ℝ) :
    singletonCols ⊆ feasiblePatterns w W ↔ ∀ i : ι, w i ≤ W := by
  refine ⟨fun h i ↦ by
    simpa using mem_feasiblePatterns_iff.mp (h (mem_singletonCols_iff.mpr ⟨i, rfl⟩)),
    fun hwW P hP ↦ ?_⟩
  obtain ⟨i, rfl⟩ := mem_singletonCols_iff.mp hP
  exact mem_feasiblePatterns_iff.mpr (by simpa using hwW i)
/-- Every singleton pattern is nonempty, so `∅ ∉ singletonCols`. -/
theorem empty_notMem_singletonCols : (∅ : Finset ι) ∉ singletonCols := by
  rw [mem_singletonCols_iff]; rintro ⟨i, hi⟩; exact Finset.singleton_ne_empty i hi.symm
/-- Selecting each singleton column with unit weight is RMP-feasible on `singletonCols`. -/
theorem isRMPFeasible_singletonCols :
    IsRMPFeasible (singletonCols : Finset (Finset ι))
      (fun P ↦ if P ∈ singletonCols then 1 else 0) := by
  refine ⟨fun i ↦ ?_, fun P hP ↦ by simp [hP]⟩
  rw [Finset.sum_eq_single ({i} : Finset ι)]
  · simp [mem_singletonCols_iff]
  · intro P hP hne
    obtain ⟨j, rfl⟩ := mem_singletonCols_iff.mp (Finset.mem_filter.mp hP).1
    exact (hne (by simpa [eq_comm] using (Finset.mem_filter.mp hP).2)).elim
  · exact fun hnot ↦ (hnot (Finset.mem_filter.mpr
      ⟨mem_singletonCols_iff.mpr ⟨i, rfl⟩, Finset.mem_singleton_self i⟩)).elim
/-- Indicator bijection between `P ∈ feasiblePatterns w W` and `IsGQKPFeasible w W`. -/
theorem isGQKPFeasible_patternIndicator_iff (w : ι → ℝ) (W : ℝ) (P : Finset ι) :
    IsGQKPFeasible w W (patternIndicator P) ↔ P ∈ feasiblePatterns w W := by
  rw [isGQKPFeasible_iff, mem_feasiblePatterns_iff]
  have hsum : ∑ i : ι, w i * patternIndicator P i = ∑ i ∈ P, w i := by
    simp only [patternIndicator_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    congr 1; ext i; simp
  rw [hsum]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ Optimization.isBinary_ite _⟩⟩
/-- Every $\mathrm{GQKP}$-feasible binary vector `z` equals `patternIndicator P`. -/
theorem IsGQKPFeasible.exists_pattern_eq {w : ι → ℝ} {W : ℝ} {z : ι → ℝ}
    (hz : IsGQKPFeasible w W z) : ∃ P ∈ feasiblePatterns w W, z = patternIndicator P := by
  let P := Finset.univ.filter (fun i : ι ↦ z i = 1)
  have hz_eq : z = patternIndicator P := by
    ext i; simp only [P, patternIndicator_apply, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hz.2 i with h0 | h1 <;> [simp [h0]; simp [h1]]
  exact ⟨P, (isGQKPFeasible_patternIndicator_iff w W P).mp (hz_eq ▸ hz), hz_eq⟩
end MPFeasibility

section OrderedPatternPrimitives
variable {ι : Type*} [LinearOrder ι]

/-- Objective function of the Restricted Master Problem (RMP) over column subset `cols`. -/
def rmpObj (α : ℝ) (d : ι → ι → ℝ) (cols : Finset (Finset ι)) (lam : Finset ι → ℝ) : ℝ :=
  ∑ P ∈ cols, patternCost α d P * lam P
/-- Definitional unfolding of `rmpObj`. -/
theorem rmpObj_def (α : ℝ) (d : ι → ι → ℝ) (cols : Finset (Finset ι)) (lam : Finset ι → ℝ) :
    rmpObj α d cols lam = ∑ P ∈ cols, patternCost α d P * lam P := rfl

/-- Optimality predicate for the Restricted Master Problem (RMP) over `cols`. -/
def IsRMPOptimal (α : ℝ) (d : ι → ι → ℝ) (cols : Finset (Finset ι)) (lam : Finset ι → ℝ) : Prop :=
  IsRMPFeasible cols lam ∧
    ∀ lam', IsRMPFeasible cols lam' → rmpObj α d cols lam ≤ rmpObj α d cols lam'
/-- Definitional unfolding of `IsRMPOptimal`. -/
theorem isRMPOptimal_def (α : ℝ) (d : ι → ι → ℝ) (cols : Finset (Finset ι)) (lam : Finset ι → ℝ) :
    IsRMPOptimal α d cols lam = (IsRMPFeasible cols lam ∧
      ∀ lam', IsRMPFeasible cols lam' → rmpObj α d cols lam ≤ rmpObj α d cols lam') := rfl
/-- Equivalence characterization of `IsRMPOptimal`. -/
@[simp, grind =] theorem isRMPOptimal_iff (α : ℝ) (d : ι → ι → ℝ) (cols : Finset (Finset ι))
    (lam : Finset ι → ℝ) : IsRMPOptimal α d cols lam ↔ IsRMPFeasible cols lam ∧
      ∀ lam', IsRMPFeasible cols lam' → rmpObj α d cols lam ≤ rmpObj α d cols lam' := Iff.rfl

/-- Dual feasibility for the Restricted Master Problem over `cols`. -/
def IsRMPDualFeasible (α : ℝ) (d : ι → ι → ℝ) (cols : Finset (Finset ι)) (pi : ι → ℝ) : Prop :=
  ∀ P ∈ cols, ∑ i ∈ P, pi i ≤ patternCost α d P
/-- Definitional unfolding of `IsRMPDualFeasible`. -/
theorem isRMPDualFeasible_def (α : ℝ) (d : ι → ι → ℝ) (cols : Finset (Finset ι)) (pi : ι → ℝ) :
    IsRMPDualFeasible α d cols pi = (∀ P ∈ cols, ∑ i ∈ P, pi i ≤ patternCost α d P) := rfl
/-- Equivalence characterization of `IsRMPDualFeasible`. -/
@[simp, grind =] theorem isRMPDualFeasible_iff (α : ℝ) (d : ι → ι → ℝ) (cols : Finset (Finset ι))
    (pi : ι → ℝ) : IsRMPDualFeasible α d cols pi ↔ ∀ P ∈ cols, ∑ i ∈ P, pi i ≤ patternCost α d P :=
  Iff.rfl

/-- Reduced cost `c_P - ∑_{i ∈ P} π_i` of pattern `P` with respect to dual multipliers `pi`. -/
def reducedCost (α : ℝ) (d : ι → ι → ℝ) (pi : ι → ℝ) (P : Finset ι) : ℝ :=
  patternCost α d P - ∑ i ∈ P, pi i
/-- Definitional unfolding of `reducedCost`. -/
theorem reducedCost_def (α : ℝ) (d : ι → ι → ℝ) (pi : ι → ℝ) (P : Finset ι) :
    reducedCost α d pi P = patternCost α d P - ∑ i ∈ P, pi i := rfl

/-- Quadratic pattern profit `p(P) = ∑_{i ∈ P} π_i + ∑_{i ∈ P} ∑_{j ∈ P : i < j} p_{ij}`. -/
def patternProfit (pi : ι → ℝ) (p : ι → ι → ℝ) (P : Finset ι) : ℝ :=
  ∑ i ∈ P, pi i + ∑ i ∈ P, ∑ j ∈ P.filter (i < ·), p i j
/-- Definitional unfolding of `patternProfit`. -/
theorem patternProfit_def (pi : ι → ℝ) (p : ι → ι → ℝ) (P : Finset ι) :
    patternProfit pi p P = ∑ i ∈ P, pi i + ∑ i ∈ P, ∑ j ∈ P.filter (i < ·), p i j := rfl
/-- The profit of the empty pattern is `0`. -/
@[simp, grind =] theorem patternProfit_empty (pi : ι → ℝ) (p : ι → ι → ℝ) :
    patternProfit pi p (∅ : Finset ι) = 0 := by simp [patternProfit_def]
/-- Exact identity `reducedCost α d pi P = α - patternProfit pi (fun i j ↦ -d i j) P`. -/
theorem reducedCost_eq_sub_patternProfit (α : ℝ) (d : ι → ι → ℝ) (pi : ι → ℝ) (P : Finset ι) :
    reducedCost α d pi P = α - patternProfit pi (fun i j ↦ -d i j) P := by
  simp only [reducedCost_def, patternCost_def, patternProfit_def, Finset.sum_neg_distrib]; ring
end OrderedPatternPrimitives

section MasterDualityAndPricing
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Global optimality predicate for the Master Problem (MP). -/
def IsMPOptimal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) (lam : Finset ι → ℝ) : Prop :=
  IsMPFeasible w W lam ∧ ∀ lam', IsMPFeasible w W lam' → fspObj α w W d lam ≤ fspObj α w W d lam'
/-- Definitional unfolding of `IsMPOptimal`. -/
theorem isMPOptimal_def (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) (lam : Finset ι → ℝ) :
    IsMPOptimal α w W d lam = (IsMPFeasible w W lam ∧
      ∀ lam', IsMPFeasible w W lam' → fspObj α w W d lam ≤ fspObj α w W d lam') := rfl
/-- Equivalence characterization of `IsMPOptimal`. -/
@[simp, grind =] theorem isMPOptimal_iff (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (lam : Finset ι → ℝ) : IsMPOptimal α w W d lam ↔ IsMPFeasible w W lam ∧
      ∀ lam', IsMPFeasible w W lam' → fspObj α w W d lam ≤ fspObj α w W d lam' := Iff.rfl

/-- Set of objective values attained by MP-feasible solutions. -/
def mpFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ lam, IsMPFeasible w W lam ∧ fspObj α w W d lam = v}
/-- Membership characterization for `mpFeasibleObjSet`. -/
@[simp, grind =] theorem mem_mpFeasibleObjSet_iff (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (v : ℝ) : v ∈ mpFeasibleObjSet α w W d ↔ ∃ lam, IsMPFeasible w W lam ∧ fspObj α w W d lam = v :=
  Iff.rfl
/-- Optimal objective value of the Master Problem (MP). -/
noncomputable def mpOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sInf (mpFeasibleObjSet α w W d)
/-- Definitional unfolding of `mpOptVal`. -/
theorem mpOptVal_def (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    mpOptVal α w W d = sInf (mpFeasibleObjSet α w W d) := rfl

/-- Zero-extension of an RMP-feasible solution from `cols ⊆ feasiblePatterns w W` is MP-feasible. -/
theorem IsRMPFeasible.isMPFeasible_extend {w : ι → ℝ} {W : ℝ} {cols : Finset (Finset ι)}
    {lam : Finset ι → ℝ} (hsub : cols ⊆ feasiblePatterns w W) (hlam : IsRMPFeasible cols lam)
    (α : ℝ) (d : ι → ι → ℝ) :
    IsMPFeasible w W (fun P ↦ if P ∈ cols then lam P else 0) ∧
      fspObj α w W d (fun P ↦ if P ∈ cols then lam P else 0) = rmpObj α d cols lam := by
  refine ⟨⟨fun i ↦ ?_, fun P _ ↦
    if hP : P ∈ cols then by simp [hP, hlam.2 P hP] else by simp [hP]⟩, ?_⟩
  · rw [← hlam.1 i]
    refine (Finset.sum_subset (Finset.filter_subset_filter (i ∈ ·) hsub) ?_).symm.trans
      (Finset.sum_congr rfl fun P hP ↦ by simp [(Finset.mem_filter.mp hP).1])
    intro P hPmem hnot
    have hPcols : P ∉ cols := fun hc ↦
      hnot (Finset.mem_filter.mpr ⟨hc, (Finset.mem_filter.mp hPmem).2⟩)
    simp [hPcols]
  · rw [fspObj_def, rmpObj_def]
    exact (Finset.sum_subset hsub fun P _ hnot ↦ by simp [hnot]).symm.trans
      (Finset.sum_congr rfl fun P hP ↦ by simp [hP])

/-- Whenever `∀ i, w i ≤ W`, `singletonCols` initializes both RMP and MP feasibly. -/
theorem exists_root_rmp_and_mp_feasible {w : ι → ℝ} {W : ℝ} (hwW : ∀ i : ι, w i ≤ W) :
    singletonCols ⊆ feasiblePatterns w W ∧
      (∃ lam, IsRMPFeasible (singletonCols : Finset (Finset ι)) lam) ∧
      (∃ lam, IsMPFeasible w W lam) := by
  have hsub := (singletonCols_subset_feasiblePatterns_iff w W).mpr hwW
  exact ⟨hsub, ⟨_, isRMPFeasible_singletonCols⟩,
    ⟨_, (isRMPFeasible_singletonCols.isMPFeasible_extend hsub 0 (fun _ _ ↦ 0)).1⟩⟩

/-- Dual feasibility for the Master Problem: `∑ i ∈ P, pi i ≤ patternCost α d P`. -/
def IsMPDualFeasible (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) (pi : ι → ℝ) : Prop :=
  ∀ P ∈ feasiblePatterns w W, ∑ i ∈ P, pi i ≤ patternCost α d P
/-- Definitional unfolding of `IsMPDualFeasible`. -/
theorem isMPDualFeasible_def (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) (pi : ι → ℝ) :
    IsMPDualFeasible α w W d pi =
      (∀ P ∈ feasiblePatterns w W, ∑ i ∈ P, pi i ≤ patternCost α d P) := rfl
/-- Equivalence characterization of `IsMPDualFeasible`. -/
@[simp, grind =] theorem isMPDualFeasible_iff (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (pi : ι → ℝ) : IsMPDualFeasible α w W d pi ↔
      ∀ P ∈ feasiblePatterns w W, ∑ i ∈ P, pi i ≤ patternCost α d P := Iff.rfl

/-- Dual optimality predicate for the Master Problem. -/
def IsMPDualOptimal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) (pi : ι → ℝ) : Prop :=
  IsMPDualFeasible α w W d pi ∧ ∀ pi', IsMPDualFeasible α w W d pi' → mpDualObj pi' ≤ mpDualObj pi
/-- Definitional unfolding of `IsMPDualOptimal`. -/
theorem isMPDualOptimal_def (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) (pi : ι → ℝ) :
    IsMPDualOptimal α w W d pi = (IsMPDualFeasible α w W d pi ∧
      ∀ pi', IsMPDualFeasible α w W d pi' → mpDualObj pi' ≤ mpDualObj pi) := rfl
/-- Equivalence characterization of `IsMPDualOptimal`. -/
@[simp, grind =] theorem isMPDualOptimal_iff (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (pi : ι → ℝ) : IsMPDualOptimal α w W d pi ↔ IsMPDualFeasible α w W d pi ∧
      ∀ pi', IsMPDualFeasible α w W d pi' → mpDualObj pi' ≤ mpDualObj pi := Iff.rfl

/-- Set of objective values attained by MP-dual-feasible vectors. -/
def mpDualFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ pi, IsMPDualFeasible α w W d pi ∧ mpDualObj pi = v}
/-- Membership characterization for `mpDualFeasibleObjSet`. -/
@[simp, grind =] theorem mem_mpDualFeasibleObjSet_iff (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (v : ℝ) : v ∈ mpDualFeasibleObjSet α w W d ↔
      ∃ pi, IsMPDualFeasible α w W d pi ∧ mpDualObj pi = v := Iff.rfl
/-- Optimal objective value of the Master Problem Dual. -/
noncomputable def mpDualOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sSup (mpDualFeasibleObjSet α w W d)
/-- Definitional unfolding of `mpDualOptVal`. -/
theorem mpDualOptVal_def (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    mpDualOptVal α w W d = sSup (mpDualFeasibleObjSet α w W d) := rfl

/-- Dual optimality predicate for the Restricted Master Problem over `cols`. -/
def IsRMPDualOptimal (α : ℝ) (d : ι → ι → ℝ) (cols : Finset (Finset ι)) (pi : ι → ℝ) : Prop :=
  IsRMPDualFeasible α d cols pi ∧
    ∀ pi', IsRMPDualFeasible α d cols pi' → mpDualObj pi' ≤ mpDualObj pi
/-- Definitional unfolding of `IsRMPDualOptimal`. -/
theorem isRMPDualOptimal_def (α : ℝ) (d : ι → ι → ℝ) (cols : Finset (Finset ι)) (pi : ι → ℝ) :
    IsRMPDualOptimal α d cols pi = (IsRMPDualFeasible α d cols pi ∧
      ∀ pi', IsRMPDualFeasible α d cols pi' → mpDualObj pi' ≤ mpDualObj pi) := rfl
/-- Equivalence characterization of `IsRMPDualOptimal`. -/
@[simp, grind =] theorem isRMPDualOptimal_iff (α : ℝ) (d : ι → ι → ℝ) (cols : Finset (Finset ι))
    (pi : ι → ℝ) : IsRMPDualOptimal α d cols pi ↔ IsRMPDualFeasible α d cols pi ∧
      ∀ pi', IsRMPDualFeasible α d cols pi' → mpDualObj pi' ≤ mpDualObj pi := Iff.rfl

private def rmpMatrix {κ : Type*} [DecidableEq κ] (cols : Finset (Finset κ)) :
    Matrix κ {P // P ∈ cols} ℝ := Matrix.of fun i P ↦ if i ∈ P.1 then 1 else 0
private def rmpRHS {κ : Type*} : κ → ℝ := fun _ ↦ 1
private def rmpCostVec {κ : Type*} [LinearOrder κ] (α : ℝ) (d : κ → κ → ℝ)
    (cols : Finset (Finset κ)) : {P // P ∈ cols} → ℝ := fun P ↦ patternCost α d P.1
private def extendSubCol {κ : Type*} [DecidableEq κ] (cols : Finset (Finset κ))
    (x : {P // P ∈ cols} → ℝ) (P : Finset κ) : ℝ := if h : P ∈ cols then x ⟨P, h⟩ else 0
private theorem rmpMatrix_mulVec_sub {κ : Type*} [DecidableEq κ]
    (cols : Finset (Finset κ)) (lam : Finset κ → ℝ) (i : κ) :
    (rmpMatrix cols *ᵥ fun P : {P // P ∈ cols} ↦ lam P.1) i = ∑ P ∈ cols.filter (i ∈ ·), lam P := by
  simp only [rmpMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.univ_eq_attach, Finset.sum_attach cols (fun P ↦ if i ∈ P then lam P else 0),
    Finset.sum_filter]
private theorem rmpMatrix_transpose_mulVec (cols : Finset (Finset ι)) (pi : ι → ℝ)
    (P : {P // P ∈ cols}) : ((rmpMatrix cols)ᵀ *ᵥ pi) P = ∑ i ∈ P.1, pi i := by
  simp only [rmpMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    ite_mul, one_mul, zero_mul, ← Finset.sum_filter]; congr 1; ext i; simp
private theorem rmpCostVec_dotProduct_sub {κ : Type*} [LinearOrder κ]
    (α : ℝ) (d : κ → κ → ℝ) (cols : Finset (Finset κ)) (lam : Finset κ → ℝ) :
    rmpCostVec α d cols ⬝ᵥ (fun P : {P // P ∈ cols} ↦ lam P.1) = rmpObj α d cols lam := by
  simp only [rmpCostVec, dotProduct, rmpObj_def]
  rw [Finset.univ_eq_attach, Finset.sum_attach cols (fun P ↦ patternCost α d P * lam P)]
private theorem isRMPFeasible_iff_lp {κ : Type*} [DecidableEq κ]
    (cols : Finset (Finset κ)) (lam : Finset κ → ℝ) : IsRMPFeasible cols lam ↔
      LinearProgramming.IsPrimalFeasible (rmpMatrix cols) rmpRHS
        (fun P : {P // P ∈ cols} ↦ lam P.1) := by
  rw [isRMPFeasible_iff, LinearProgramming.isPrimalFeasible_iff]
  refine and_congr ?_ ⟨fun h P ↦ h P.1 P.2, fun h P hP ↦ h ⟨P, hP⟩⟩
  rw [funext_iff]; exact forall_congr' fun i ↦ by rw [rmpMatrix_mulVec_sub, rmpRHS]
private theorem isRMPFeasible_extendSubCol {κ : Type*} [DecidableEq κ]
    {cols : Finset (Finset κ)} {x : {P // P ∈ cols} → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible (rmpMatrix cols) rmpRHS x) :
    IsRMPFeasible cols (extendSubCol cols x) ∧
      (fun P : {P // P ∈ cols} ↦ extendSubCol cols x P.1) = x := by
  have hsub : (fun P : {P // P ∈ cols} ↦ extendSubCol cols x P.1) = x := by
    ext ⟨P, hP⟩; simp [extendSubCol, hP]
  exact ⟨(isRMPFeasible_iff_lp cols _).mpr (hsub.symm ▸ hx), hsub⟩
private theorem isRMPDualFeasible_iff_lp (α : ℝ) (d : ι → ι → ℝ) (cols : Finset (Finset ι))
    (pi : ι → ℝ) : IsRMPDualFeasible α d cols pi ↔
      LinearProgramming.IsDualFeasible (rmpMatrix cols) (rmpCostVec α d cols) pi := by
  rw [isRMPDualFeasible_iff, LinearProgramming.isDualFeasible_iff]
  refine ⟨fun h P ↦ ?_, fun h P hP ↦ ?_⟩
  · rw [rmpMatrix_transpose_mulVec, rmpCostVec]; exact h P.1 P.2
  · have hP' := h ⟨P, hP⟩; rwa [rmpMatrix_transpose_mulVec, rmpCostVec] at hP'

/-- **RMP Weak Duality**: `mpDualObj pi ≤ rmpObj α d cols lam`. -/
theorem rmp_weak_duality {α : ℝ} {d : ι → ι → ℝ} {cols : Finset (Finset ι)}
    {lam : Finset ι → ℝ} {pi : ι → ℝ}
    (hlam : IsRMPFeasible cols lam) (hpi : IsRMPDualFeasible α d cols pi) :
    mpDualObj pi ≤ rmpObj α d cols lam := by
  have hrhs : rmpRHS ⬝ᵥ pi = mpDualObj pi := by simp [rmpRHS, dotProduct, mpDualObj_def]
  rw [← hrhs, ← rmpCostVec_dotProduct_sub]
  exact LinearProgramming.weak_duality ((isRMPFeasible_iff_lp cols lam).mp hlam)
    ((isRMPDualFeasible_iff_lp α d cols pi).mp hpi)

/-- **MP Weak Duality**: `mpDualObj pi ≤ fspObj α w W d lam`. -/
theorem mp_weak_duality {α : ℝ} {w : ι → ℝ} {W : ℝ} {d : ι → ι → ℝ}
    {lam : Finset ι → ℝ} {pi : ι → ℝ}
    (hlam : IsMPFeasible w W lam) (hpi : IsMPDualFeasible α w W d pi) :
    mpDualObj pi ≤ fspObj α w W d lam := by
  rw [fspObj_def, ← rmpObj_def]; exact rmp_weak_duality hlam hpi

private theorem bddBelow_rmp_lp {κ : Type*} [LinearOrder κ]
    (α : ℝ) (d : κ → κ → ℝ) (cols : Finset (Finset κ)) (hempty : ∅ ∉ cols ∨ 0 ≤ α) :
    BddBelow ((rmpCostVec α d cols ⬝ᵥ ·) ''
      {x | LinearProgramming.IsPrimalFeasible (rmpMatrix cols) rmpRHS x}) := by
  refine ⟨∑ P ∈ cols, min 0 (patternCost α d P), ?_⟩; rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hfeas, hsub⟩ := isRMPFeasible_extendSubCol hx
  dsimp only; rw [← hsub, rmpCostVec_dotProduct_sub, rmpObj_def]
  refine Finset.sum_le_sum fun P hP ↦ ?_
  by_cases hne : P.Nonempty
  · obtain ⟨i, hi⟩ := hne
    have hle1 : extendSubCol cols x P ≤ 1 :=
      (Finset.single_le_sum (fun Q hQ ↦ hfeas.2 Q (Finset.mem_filter.mp hQ).1)
        (Finset.mem_filter.mpr ⟨hP, hi⟩)).trans_eq (hfeas.1 i)
    have hnn : 0 ≤ extendSubCol cols x P := hfeas.2 P hP
    rcases le_or_gt 0 (patternCost α d P) with hcost | hcost
    · exact (min_le_left 0 _).trans (mul_nonneg hcost hnn)
    · rw [min_eq_right hcost.le]; nlinarith
  · have hP0 := Finset.not_nonempty_iff_eq_empty.mp hne; subst hP0
    exact hempty.elim (fun hn ↦ (hn hP).elim) fun hα ↦ by
      rw [patternCost_empty]; exact (min_le_left 0 α).trans (mul_nonneg hα (hfeas.2 ∅ hP))

/-- **RMP Strong LP Duality**: for any feasible `cols` with `∅ ∉ cols ∨ 0 ≤ α`, there exist primal
and dual optimal solutions attaining `rmpObj α d cols lam = mpDualObj pi`. -/
theorem exists_rmp_primal_dual_optimal (α : ℝ) (d : ι → ι → ℝ) (cols : Finset (Finset ι))
    (hfeas : ∃ lam, IsRMPFeasible cols lam) (hempty : ∅ ∉ cols ∨ 0 ≤ α) :
    ∃ lam pi, IsRMPOptimal α d cols lam ∧ IsRMPDualOptimal α d cols pi ∧
      rmpObj α d cols lam = mpDualObj pi := by
  obtain ⟨lam₀, hlam₀⟩ := hfeas
  obtain ⟨x, pi, hx, hpi, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow
      ⟨_, (isRMPFeasible_iff_lp cols lam₀).mp hlam₀⟩ (bddBelow_rmp_lp α d cols hempty)
  obtain ⟨hlam_feas, hsub⟩ := isRMPFeasible_extendSubCol hx.isPrimalFeasible
  have hpi_feas : IsRMPDualFeasible α d cols pi :=
    (isRMPDualFeasible_iff_lp α d cols pi).mpr hpi.isDualFeasible
  have hobj_eq : rmpObj α d cols (extendSubCol cols x) = mpDualObj pi := by
    rw [← rmpCostVec_dotProduct_sub, hsub, hEq]; simp [rmpRHS, dotProduct, mpDualObj_def]
  exact ⟨extendSubCol cols x, pi,
    ⟨hlam_feas, fun _ hlam' ↦ hobj_eq.trans_le (rmp_weak_duality hlam' hpi_feas)⟩,
    ⟨hpi_feas, fun _ hpi' ↦ (rmp_weak_duality hlam_feas hpi').trans_eq hobj_eq⟩, hobj_eq⟩

/-- Under `0 ≤ α` and `∃ lam, IsFSPFeasible w W lam`, `mpOptVal α w W d ≤ fspOptVal α w W d`. -/
theorem mpOptVal_le_fspOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) (hα : 0 ≤ α)
    (hfeas : ∃ lam, IsFSPFeasible w W lam) : mpOptVal α w W d ≤ fspOptVal α w W d := by
  have hbdd_mp : BddBelow (mpFeasibleObjSet α w W d) := by
    obtain ⟨δ, hδ⟩ := bddBelow_rmp_lp α d (feasiblePatterns w W) (Or.inr hα)
    refine ⟨δ, ?_⟩; rintro _ ⟨lam, hlam, rfl⟩
    rw [fspObj_def, ← rmpObj_def, ← rmpCostVec_dotProduct_sub]
    exact hδ ⟨_, (isRMPFeasible_iff_lp (feasiblePatterns w W) lam).mp hlam, rfl⟩
  obtain ⟨lam₀, hlam₀⟩ := hfeas; rw [mpOptVal_def, fspOptVal_def]
  exact csInf_le_csInf hbdd_mp ⟨_, lam₀, hlam₀, rfl⟩ fun _ ⟨lam, hlam, hval⟩ ↦
    ⟨lam, hlam.isMPFeasible, hval⟩

/-- **MP Strong LP Duality**: under `0 ≤ α` and `∀ i, w i ≤ W`, primal and dual optima exist with
`fspObj = mpDualObj = mpOptVal = mpDualOptVal ≤ fspOptVal`. -/
theorem exists_mp_primal_dual_optimal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (hα : 0 ≤ α) (hwW : ∀ i : ι, w i ≤ W) :
    ∃ lam pi, IsMPOptimal α w W d lam ∧ IsMPDualOptimal α w W d pi ∧
      fspObj α w W d lam = mpDualObj pi ∧ fspObj α w W d lam = mpOptVal α w W d ∧
      mpDualObj pi = mpDualOptVal α w W d ∧ mpOptVal α w W d ≤ fspOptVal α w W d := by
  obtain ⟨_, _, hmp_feas⟩ := exists_root_rmp_and_mp_feasible hwW
  obtain ⟨lam, pi, hlam, hpi, hEq⟩ :=
    exists_rmp_primal_dual_optimal α d (feasiblePatterns w W) hmp_feas (Or.inr hα)
  have hlam_mp : IsMPOptimal α w W d lam := ⟨hlam.1, fun lam' hlam' ↦ by
    rw [fspObj_def, fspObj_def, ← rmpObj_def, ← rmpObj_def]; exact hlam.2 lam' hlam'⟩
  have hpi_mp : IsMPDualOptimal α w W d pi := hpi
  have hEq' : fspObj α w W d lam = mpDualObj pi := by rwa [fspObj_def, ← rmpObj_def]
  have hmin : IsLeast (mpFeasibleObjSet α w W d) (fspObj α w W d lam) :=
    ⟨⟨lam, hlam_mp.1, rfl⟩, by rintro _ ⟨lam', hlam', rfl⟩; exact hlam_mp.2 lam' hlam'⟩
  have hmax : IsGreatest (mpDualFeasibleObjSet α w W d) (mpDualObj pi) :=
    ⟨⟨pi, hpi_mp.1, rfl⟩, by rintro _ ⟨pi', hpi', rfl⟩; exact hpi_mp.2 pi' hpi'⟩
  refine ⟨lam, pi, hlam_mp, hpi_mp, hEq', ?_, ?_,
    mpOptVal_le_fspOptVal α w W d hα ⟨_, isFSPFeasible_singletons hwW⟩⟩
  · rw [mpOptVal_def, hmin.csInf_eq]
  · rw [mpDualOptVal_def, hmax.csSup_eq]

/-- Binary-vector objective function of $\mathrm{GQKP}$. -/
def gqkpObj (pi : ι → ℝ) (p : ι → ι → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ i : ι, pi i * z i + ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), p i j * z i * z j
/-- Definitional unfolding of `gqkpObj`. -/
theorem gqkpObj_def (pi : ι → ℝ) (p : ι → ι → ℝ) (z : ι → ℝ) : gqkpObj pi p z =
    ∑ i : ι, pi i * z i + ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), p i j * z i * z j := rfl
/-- Set of objective values attained by $\mathrm{GQKP}$-feasible binary vectors. -/
def gqkpFeasibleObjSet (w : ι → ℝ) (W : ℝ) (pi : ι → ℝ) (p : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ z : ι → ℝ, IsGQKPFeasible w W z ∧ gqkpObj pi p z = v}
/-- Membership characterization for `gqkpFeasibleObjSet`. -/
@[simp, grind =] theorem mem_gqkpFeasibleObjSet_iff (w : ι → ℝ) (W : ℝ) (pi : ι → ℝ)
    (p : ι → ι → ℝ) (v : ℝ) :
    v ∈ gqkpFeasibleObjSet w W pi p ↔ ∃ z : ι → ℝ, IsGQKPFeasible w W z ∧ gqkpObj pi p z = v :=
  Iff.rfl
/-- Optimal objective value `z(π*)` of the $\mathrm{GQKP}$ pricing problem. -/
noncomputable def gqkpOptVal (w : ι → ℝ) (W : ℝ) (pi : ι → ℝ) (p : ι → ι → ℝ) : ℝ :=
  sSup (gqkpFeasibleObjSet w W pi p)
/-- Definitional unfolding of `gqkpOptVal`. -/
theorem gqkpOptVal_def (w : ι → ℝ) (W : ℝ) (pi : ι → ℝ) (p : ι → ι → ℝ) :
    gqkpOptVal w W pi p = sSup (gqkpFeasibleObjSet w W pi p) := rfl

/-- Every $\mathrm{GQKP}$ binary objective value on `patternIndicator P` equals `patternProfit`. -/
theorem gqkpObj_patternIndicator (pi : ι → ℝ) (p : ι → ι → ℝ) (P : Finset ι) :
    gqkpObj pi p (patternIndicator P) = patternProfit pi p P := by
  rw [gqkpObj_def, patternProfit_def]; congr 1
  · simp only [patternIndicator_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    congr 1; ext i; simp
  · rw [← Finset.sum_subset (Finset.subset_univ P) fun i _ hi ↦
      Finset.sum_eq_zero fun j _ ↦ by simp [patternIndicator_apply, hi]]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [patternIndicator_apply, hi, ↓reduceIte, mul_one, mul_ite, mul_zero,
      ← Finset.sum_filter]
    refine Finset.sum_congr (by ext j; simp [and_comm]) fun _ _ ↦ rfl

/-- Exact characterization of `gqkpFeasibleObjSet` as the image of `patternProfit`. -/
theorem gqkpFeasibleObjSet_eq_image (w : ι → ℝ) (W : ℝ) (pi : ι → ℝ) (p : ι → ι → ℝ) :
    gqkpFeasibleObjSet w W pi p =
      (patternProfit pi p) '' (feasiblePatterns w W : Set (Finset ι)) := by
  ext v; simp only [mem_gqkpFeasibleObjSet_iff, Set.mem_image, Finset.mem_coe]
  refine ⟨fun ⟨z, hz, hv⟩ ↦ ?_, fun ⟨P, hP, hv⟩ ↦
    ⟨patternIndicator P, (isGQKPFeasible_patternIndicator_iff w W P).mpr hP,
      hv ▸ gqkpObj_patternIndicator pi p P⟩⟩
  obtain ⟨P, hP, rfl⟩ := hz.exists_pattern_eq
  exact ⟨P, hP, hv ▸ (gqkpObj_patternIndicator pi p P).symm⟩

/-- Whenever `0 ≤ W`, `gqkpOptVal` is attained by a feasible pattern `P* ∈ feasiblePatterns w W`. -/
theorem exists_mem_feasiblePatterns_patternProfit_eq_gqkpOptVal
    {w : ι → ℝ} {W : ℝ} (pi : ι → ℝ) (p : ι → ι → ℝ) (hW : 0 ≤ W) :
    ∃ P ∈ feasiblePatterns w W, patternProfit pi p P = gqkpOptVal w W pi p ∧
      ∀ Q ∈ feasiblePatterns w W, patternProfit pi p Q ≤ gqkpOptVal w W pi p := by
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image (feasiblePatterns w W) (patternProfit pi p)
    ⟨∅, mem_feasiblePatterns_iff.mpr (by simpa)⟩
  have hgreat : IsGreatest (gqkpFeasibleObjSet w W pi p) (patternProfit pi p P) := by
    rw [gqkpFeasibleObjSet_eq_image]
    exact ⟨⟨P, hP, rfl⟩, by rintro _ ⟨Q, hQ, rfl⟩; exact hmax Q hQ⟩
  have heq : gqkpOptVal w W pi p = patternProfit pi p P := by rw [gqkpOptVal_def, hgreat.csSup_eq]
  exact ⟨P, hP, heq.symm, fun Q hQ ↦ heq ▸ hmax Q hQ⟩

/-- **Column Generation Separation Criterion**: under `0 ≤ W`, a feasible pattern has strictly
negative reduced cost iff `α < gqkpOptVal w W pi (fun i j ↦ -d i j)`. -/
theorem exists_negative_reducedCost_iff_lt_gqkpOptVal
    (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) (pi : ι → ℝ) (hW : 0 ≤ W) :
    (∃ P ∈ feasiblePatterns w W, reducedCost α d pi P < 0) ↔
      α < gqkpOptVal w W pi (fun i j ↦ -d i j) := by
  obtain ⟨P_star, hP_star, hval_star, hmax⟩ :=
    exists_mem_feasiblePatterns_patternProfit_eq_gqkpOptVal pi (fun i j ↦ -d i j) hW
  refine ⟨fun ⟨P, hP, hlt⟩ ↦ ?_, fun hlt ↦ ⟨P_star, hP_star, ?_⟩⟩
  · rw [reducedCost_eq_sub_patternProfit, sub_lt_zero] at hlt; exact hlt.trans_le (hmax P hP)
  · rw [reducedCost_eq_sub_patternProfit, hval_star, sub_lt_zero]; exact hlt

/-- If `gqkpOptVal w W pi (fun i j ↦ -d i j) ≤ α` and `0 ≤ W`, then `pi` is MP-dual-feasible. -/
theorem isMPDualFeasible_of_gqkpOptVal_le {α : ℝ} {w : ι → ℝ} {W : ℝ} {d : ι → ι → ℝ} {pi : ι → ℝ}
    (hW : 0 ≤ W) (hle : gqkpOptVal w W pi (fun i j ↦ -d i j) ≤ α) :
    IsMPDualFeasible α w W d pi := by
  rw [isMPDualFeasible_iff]; intro P hP
  obtain ⟨_, _, _, hmax⟩ :=
    exists_mem_feasiblePatterns_patternProfit_eq_gqkpOptVal pi (fun i j ↦ -d i j) hW
  have hrc : 0 ≤ reducedCost α d pi P := by
    rw [reducedCost_eq_sub_patternProfit, sub_nonneg]; exact (hmax P hP).trans hle
  rwa [reducedCost_def, sub_nonneg] at hrc

/-- **Column Generation Optimality Criterion**: when `gqkpOptVal ≤ α` at zero RMP duality gap, the
zero-extension of `lam` is MP-optimal, `pi` is MP-dual-optimal, and `rmpObj ≤ fspOptVal`. -/
theorem isMPOptimal_extend_of_gqkpOptVal_le
    {α : ℝ} {w : ι → ℝ} {W : ℝ} {d : ι → ι → ℝ} {cols : Finset (Finset ι)}
    {lam : Finset ι → ℝ} {pi : ι → ℝ}
    (hW : 0 ≤ W) (hsub : cols ⊆ feasiblePatterns w W) (hlam : IsRMPFeasible cols lam)
    (hgap : rmpObj α d cols lam = mpDualObj pi)
    (hopt : gqkpOptVal w W pi (fun i j ↦ -d i j) ≤ α) :
    let lamExt : Finset ι → ℝ := fun P ↦ if P ∈ cols then lam P else 0
    IsMPOptimal α w W d lamExt ∧ IsMPDualOptimal α w W d pi ∧
      (∀ lam', IsFSPFeasible w W lam' → rmpObj α d cols lam ≤ fspObj α w W d lam') ∧
      ((∃ lam', IsFSPFeasible w W lam') → rmpObj α d cols lam ≤ fspOptVal α w W d) := by
  intro lamExt
  obtain ⟨hmp_feas, hobj_ext⟩ := hlam.isMPFeasible_extend hsub α d
  have hdual_mp : IsMPDualFeasible α w W d pi := isMPDualFeasible_of_gqkpOptVal_le hW hopt
  have hmp_opt : IsMPOptimal α w W d lamExt := ⟨hmp_feas, fun lam' hlam' ↦ by
    change fspObj α w W d (fun P ↦ if P ∈ cols then lam P else 0) ≤ fspObj α w W d lam'
    rw [hobj_ext, hgap]; exact mp_weak_duality hlam' hdual_mp⟩
  have hdual_opt : IsMPDualOptimal α w W d pi := ⟨hdual_mp, fun pi' hpi' ↦ by
    have hwd := mp_weak_duality hmp_feas hpi'; rwa [hobj_ext, hgap] at hwd⟩
  have hfsp_lb : ∀ lam', IsFSPFeasible w W lam' → rmpObj α d cols lam ≤ fspObj α w W d lam' :=
    fun lam' hlam' ↦ hobj_ext ▸ hmp_opt.2 lam' hlam'.isMPFeasible
  refine ⟨hmp_opt, hdual_opt, hfsp_lb, fun ⟨lam₀, hlam₀⟩ ↦ ?_⟩
  rw [fspOptVal_def]
  exact le_csInf ⟨_, lam₀, hlam₀, rfl⟩ fun _ ⟨lam', hlam', hval⟩ ↦ hval ▸ hfsp_lb lam' hlam'
end MasterDualityAndPricing

/-! ### Constructive Heuristic (CH) and Multiple Constructive Heuristic (MCH) for $\mathrm{GQKP}$ -/

section GQKPHeuristics
/-- Marginal quadratic profit `p(i, P) = π_i + ∑_{j ∈ P} p_{ij}` incurred by inserting item `i`. -/
def marginalProfit {ι : Type*} (pi : ι → ℝ) (p : ι → ι → ℝ) (i : ι) (P : Finset ι) : ℝ :=
  pi i + ∑ j ∈ P, p i j
/-- Definitional unfolding of `marginalProfit`. -/
theorem marginalProfit_def {ι : Type*} (pi : ι → ℝ) (p : ι → ι → ℝ) (i : ι) (P : Finset ι) :
    marginalProfit pi p i P = pi i + ∑ j ∈ P, p i j := rfl

/-- Under symmetric `p`, inserting `i ∉ P` increases `patternProfit` by `marginalProfit`. -/
theorem patternProfit_insert {ι : Type*} [LinearOrder ι]
    {pi : ι → ℝ} {p : ι → ι → ℝ} (hp : ∀ u v : ι, p u v = p v u) {i : ι} {P : Finset ι}
    (hi : i ∉ P) :
    patternProfit pi p (insert i P) = patternProfit pi p P + marginalProfit pi p i P := by
  rw [patternProfit_def, patternProfit_def, marginalProfit_def, Finset.sum_insert hi,
    Finset.sum_insert hi, Finset.filter_insert, ite_eq_right (lt_irrefl i)]
  have hfilt_u : ∀ u ∈ P, ∑ v ∈ (insert i P).filter (u < ·), p u v =
      (if ¬ i < u then p i u else 0) + ∑ v ∈ P.filter (u < ·), p u v := fun u hu ↦ by
    have hui : u ≠ i := fun h ↦ hi (h ▸ hu)
    rw [Finset.filter_insert]
    by_cases hiu : i < u
    · rw [ite_eq_right (not_lt_of_gt hiu), ite_eq_right (not_not.mpr hiu), zero_add]
    · have hi_not : i ∉ P.filter (u < ·) := fun h ↦ hi (Finset.mem_filter.mp h).1
      rw [ite_eq_left ((lt_or_gt_of_ne hui).resolve_right hiu), ite_eq_left hiu,
        Finset.sum_insert hi_not, hp u i]
  rw [Finset.sum_congr rfl hfilt_u, Finset.sum_add_distrib, ← Finset.sum_filter]
  linarith [Finset.sum_filter_add_sum_filter_not P (i < ·) (fun j ↦ p i j)]

/-- Preprocessing item-sorting density ratio `(π_i + ∑_{j ≠ i} p_{ij}) / w_i`. -/
noncomputable def gqkpSortRatio {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (pi : ι → ℝ) (p : ι → ι → ℝ) (i : ι) : ℝ :=
  (pi i + ∑ j ∈ Finset.univ.erase i, p i j) / w i
/-- Definitional unfolding of `gqkpSortRatio`. -/
theorem gqkpSortRatio_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (pi : ι → ℝ) (p : ι → ι → ℝ) (i : ι) :
    gqkpSortRatio w pi p i = (pi i + ∑ j ∈ Finset.univ.erase i, p i j) / w i := rfl

/-- Helper choosing the higher-profit candidate between `keep` and `cand`. -/
noncomputable def chSelectBest {n : ℕ} (keep : Option (Finset (Fin n) × ℝ))
    (cand : Finset (Fin n) × ℝ) : Option (Finset (Fin n) × ℝ) :=
  match keep with
  | none => some cand
  | some (P₀, val₀) =>
    @ite _ (val₀ < cand.2) (Classical.propDecidable _) (some cand) (some (P₀, val₀))
private theorem chSelectBest_eq_or {n : ℕ} {keep : Option (Finset (Fin n) × ℝ)}
    {cand res : Finset (Fin n) × ℝ} (h : chSelectBest keep cand = some res) :
    res = cand ∨ keep = some res := by
  unfold chSelectBest at h; cases keep with
  | none => injection h with h'; exact Or.inl h'.symm
  | some pv₀ =>
    rcases pv₀ with ⟨P₀, val₀⟩; dsimp only at h
    by_cases hlt : val₀ < cand.2
    · rw [ite_eq_left hlt] at h; injection h with h'; exact Or.inl h'.symm
    · rw [ite_eq_right hlt] at h; injection h with h'; exact Or.inr (congrArg some h')
private theorem chSelectBest_exists_ge {n : ℕ} (keep : Option (Finset (Fin n) × ℝ))
    (cand : Finset (Fin n) × ℝ) :
    ∃ P val, chSelectBest keep cand = some (P, val) ∧ cand.2 ≤ val ∧
      ∀ P₀ val₀, keep = some (P₀, val₀) → val₀ ≤ val := by
  unfold chSelectBest; cases keep with
  | none => exact ⟨cand.1, cand.2, rfl, le_rfl, fun _ _ h ↦ by cases h⟩
  | some pv₀ =>
    rcases pv₀ with ⟨P₀, val₀⟩; dsimp only
    by_cases hlt : val₀ < cand.2
    · rw [ite_eq_left hlt]; exact ⟨cand.1, cand.2, rfl, le_rfl, fun _ _ h ↦ by
        injection h with h'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'; exact hlt.le⟩
    · rw [ite_eq_right hlt]; exact ⟨P₀, val₀, rfl, not_lt.mp hlt, fun _ _ h ↦ by
        injection h with h'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'; exact le_rfl⟩

/-- Constructive Heuristic (CH) dynamic programming recursion over `Fin n`. -/
noncomputable def chDP {n : ℕ} (wNat : Fin n → ℕ) (pi : Fin n → ℝ) (p : Fin n → Fin n → ℝ) :
    ℕ → ℕ → Option (Finset (Fin n) × ℝ)
  | 0, w => if w = 0 then some (∅, 0) else none
  | stage + 1, w =>
    if hs : stage < n then
      let item : Fin n := ⟨stage, hs⟩
      let keep := chDP wNat pi p stage w
      if wNat item ≤ w then
        match chDP wNat pi p stage (w - wNat item) with
        | none => keep
        | some (P, val) => chSelectBest keep (insert item P, val + marginalProfit pi p item P)
      else keep
    else chDP wNat pi p stage w

/-- **CH Soundness**: every state `chDP wNat pi p stage w = some (P, val)` under symmetric `p`
produces `P ⊆ {0, ..., stage - 1}` of exact integer weight `w` and `val = patternProfit pi p P`. -/
theorem chDP_sound {n : ℕ} {wNat : Fin n → ℕ} {pi : Fin n → ℝ} {p : Fin n → Fin n → ℝ}
    (hp : ∀ u v : Fin n, p u v = p v u) :
    ∀ {stage w : ℕ} {P : Finset (Fin n)} {val : ℝ},
      chDP wNat pi p stage w = some (P, val) →
        (∀ j ∈ P, j.1 < stage) ∧ ∑ j ∈ P, wNat j = w ∧ val = patternProfit pi p P
  | 0, w, P, val, h => by
    simp only [chDP] at h; by_cases hw0 : w = 0
    · rw [ite_eq_left hw0] at h; injection h with hp'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp'
      exact ⟨fun _ hj ↦ by simp at hj, by simp [hw0], by simp⟩
    · rw [ite_eq_right hw0] at h; cases h
  | stage + 1, w, P, val, h => by
    have hkeep_lift : ∀ {P₀ val₀}, chDP wNat pi p stage w = some (P₀, val₀) →
        (∀ j ∈ P₀, j.1 < stage + 1) ∧ ∑ j ∈ P₀, wNat j = w ∧ val₀ = patternProfit pi p P₀ :=
      fun hk ↦ let ⟨hi, hw, hp'⟩ := chDP_sound hp hk
        ⟨fun j hj ↦ Nat.lt_succ_of_lt (hi j hj), hw, hp'⟩
    by_cases hs : stage < n
    · simp only [chDP, hs, ↓reduceDIte] at h; set item : Fin n := ⟨stage, hs⟩
      by_cases hwle : wNat item ≤ w
      · simp only [hwle, ↓reduceIte] at h
        cases hsub : chDP wNat pi p stage (w - wNat item) with
        | none => rw [hsub] at h; exact hkeep_lift h
        | some pv₁ =>
          rcases pv₁ with ⟨P₁, val₁⟩; rw [hsub] at h
          rcases chSelectBest_eq_or h with hcand_eq | hkeep_eq
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcand_eq
            obtain ⟨hidx₁, hwt₁, hpr₁⟩ := chDP_sound hp hsub
            have hnot_mem : item ∉ P₁ := fun hm ↦ Nat.lt_irrefl stage (hidx₁ item hm)
            refine ⟨fun j hj ↦ (Finset.mem_insert.mp hj).elim (fun e ↦ e ▸ Nat.lt_succ_self _)
              fun hjP ↦ Nat.lt_succ_of_lt (hidx₁ j hjP), ?_, ?_⟩
            · rw [Finset.sum_insert hnot_mem, hwt₁, Nat.add_sub_of_le hwle]
            · rw [hpr₁, patternProfit_insert hp hnot_mem]
          · exact hkeep_lift hkeep_eq
      · simp only [hwle, ↓reduceIte] at h; exact hkeep_lift h
    · simp only [chDP, hs, ↓reduceDIte] at h; exact hkeep_lift h

/-- Every pattern returned by `chDP` at state `w ≤ WNat` belongs to `feasiblePatterns`. -/
theorem chDP_mem_feasiblePatterns {n : ℕ} {wNat : Fin n → ℕ} {WNat : ℕ}
    {pi : Fin n → ℝ} {p : Fin n → Fin n → ℝ} (hp : ∀ u v : Fin n, p u v = p v u)
    {stage w : ℕ} {P : Finset (Fin n)} {val : ℝ}
    (h : chDP wNat pi p stage w = some (P, val)) (hw : w ≤ WNat) :
    P ∈ feasiblePatterns (fun j : Fin n ↦ (wNat j : ℝ)) (WNat : ℝ) := by
  obtain ⟨_, hwt, _⟩ := chDP_sound hp h
  rw [mem_feasiblePatterns_iff, ← Nat.cast_sum, hwt]; exact Nat.cast_le.mpr hw

/-- **CH Exactness for Linear KP01**: when `p = 0`, `chDP` is exact at every `(stage, w)` with
`stage ≤ n`, maximizing linear profit `∑ j ∈ Q, pi j` over subsets `Q` of exact weight `w`. -/
theorem chDP_exact_linear {n : ℕ} (wNat : Fin n → ℕ) (pi : Fin n → ℝ) :
    ∀ {stage : ℕ}, stage ≤ n → ∀ {w : ℕ} {Q : Finset (Fin n)},
      (∀ j ∈ Q, j.1 < stage) → ∑ j ∈ Q, wNat j = w →
        ∃ P val, chDP wNat pi (fun _ _ ↦ 0) stage w = some (P, val) ∧ ∑ j ∈ Q, pi j ≤ val := by
  intro stage; induction stage with
  | zero =>
    intro _ w Q hQ hwt
    have hQ0 : Q = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦ by have := hQ j hj; omega
    subst hQ0; simp only [Finset.sum_empty] at hwt ⊢; subst hwt
    exact ⟨∅, 0, by simp [chDP], le_rfl⟩
  | succ stage ih =>
    intro hsn w Q hQ hwt
    have hs : stage < n := Nat.lt_of_succ_le hsn; let item : Fin n := ⟨stage, hs⟩
    by_cases hmem : item ∈ Q
    · let Q' := Q.erase item
      have hQ'_idx : ∀ j ∈ Q', j.1 < stage := fun j hj ↦ by
        obtain ⟨hne, hjQ⟩ := Finset.mem_erase.mp hj; have hlt := hQ j hjQ
        have : j.1 ≠ stage := fun heq ↦ hne (Fin.ext (show j.1 = item.1 from heq)); omega
      have hsum_split : wNat item + ∑ j ∈ Q', wNat j = w := by
        rw [Finset.add_sum_erase Q wNat hmem, hwt]
      have hwle : wNat item ≤ w := by omega
      have hQ'_wt : ∑ j ∈ Q', wNat j = w - wNat item := by omega
      obtain ⟨P₁, val₁, hsub, hle₁⟩ := ih (Nat.le_of_lt hs) hQ'_idx hQ'_wt
      have hQ_pi : ∑ j ∈ Q, pi j ≤ val₁ + marginalProfit pi (fun _ _ ↦ 0) item P₁ := by
        rw [← Finset.add_sum_erase Q pi hmem, marginalProfit_def]
        simp only [Finset.sum_const_zero, add_zero]; linarith
      simp only [chDP, hs, ↓reduceDIte]; rw [ite_eq_left hwle, hsub]
      obtain ⟨P, val, hsel, hcand_le, _⟩ :=
        chSelectBest_exists_ge (chDP wNat pi (fun _ _ ↦ 0) stage w)
          (insert item P₁, val₁ + marginalProfit pi (fun _ _ ↦ 0) item P₁)
      exact ⟨P, val, hsel, hQ_pi.trans hcand_le⟩
    · have hQ_idx : ∀ j ∈ Q, j.1 < stage := fun j hj ↦ by
        have hlt := hQ j hj
        have : j.1 ≠ stage := fun heq ↦ hmem ((Fin.ext (show j.1 = item.1 from heq)) ▸ hj); omega
      obtain ⟨P₀, val₀, hkeep, hle₀⟩ := ih (Nat.le_of_lt hs) hQ_idx hwt
      simp only [chDP, hs, ↓reduceDIte]; by_cases hwle : wNat item ≤ w
      · rw [ite_eq_left hwle]
        cases hsub : chDP wNat pi (fun _ _ ↦ 0) stage (w - wNat item) with
        | none => exact ⟨P₀, val₀, hkeep, hle₀⟩
        | some pv₁ =>
          obtain ⟨P, val, hsel, _, hkeep_le⟩ :=
            chSelectBest_exists_ge (chDP wNat pi (fun _ _ ↦ 0) stage w)
              (insert item pv₁.1, pv₁.2 + marginalProfit pi (fun _ _ ↦ 0) item pv₁.1)
          exact ⟨P, val, hsel, hle₀.trans (hkeep_le P₀ val₀ hkeep)⟩
      · rw [ite_eq_right hwle]; exact ⟨P₀, val₀, hkeep, hle₀⟩

/-- Operator `top^h` retaining up to `h` candidate `(pattern, profit)` pairs sorted descending. -/
noncomputable def topHCandidates {n : ℕ} (h : ℕ) (L : List (Finset (Fin n) × ℝ)) :
    List (Finset (Fin n) × ℝ) :=
  (L.mergeSort (fun a b ↦ @decide (b.2 ≤ a.2) (Classical.propDecidable _))).take h
/-- Definitional unfolding of `topHCandidates`. -/
theorem topHCandidates_def {n : ℕ} (h : ℕ) (L : List (Finset (Fin n) × ℝ)) : topHCandidates h L =
    (L.mergeSort (fun a b ↦ @decide (b.2 ≤ a.2) (Classical.propDecidable _))).take h := rfl
/-- `topHCandidates h L` contains at most `h` candidates. -/
theorem topHCandidates_length_le {n : ℕ} (h : ℕ) (L : List (Finset (Fin n) × ℝ)) :
    (topHCandidates h L).length ≤ h := List.length_take_le h _
/-- Every element of `topHCandidates h L` comes from `L`. -/
theorem mem_of_mem_topHCandidates {n : ℕ} {h : ℕ} {L : List (Finset (Fin n) × ℝ)}
    {x : Finset (Fin n) × ℝ} (hx : x ∈ topHCandidates h L) : x ∈ L :=
  (List.mergeSort_perm L _).subset (List.mem_of_mem_take hx)
/-- `topHCandidates h L` is sorted in nonincreasing order of profit. -/
theorem pairwise_topHCandidates {n : ℕ} (h : ℕ) (L : List (Finset (Fin n) × ℝ)) :
    (topHCandidates h L).Pairwise (fun a b ↦ b.2 ≤ a.2) := by
  classical
  have hsort := List.pairwise_mergeSort
    (le := fun a b : Finset (Fin n) × ℝ ↦ @decide (b.2 ≤ a.2) (Classical.propDecidable _))
    (fun _ _ _ hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hbc.trans hab)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total b.2 a.2) L
  exact (hsort.imp fun hab ↦ by simpa [decide_eq_true_eq] using hab).take

/-- Multiple Constructive Heuristic (MCH) dynamic programming recursion retaining top `h` states. -/
noncomputable def mchDP {n : ℕ} (h : ℕ) (wNat : Fin n → ℕ) (pi : Fin n → ℝ)
    (p : Fin n → Fin n → ℝ) : ℕ → ℕ → List (Finset (Fin n) × ℝ)
  | 0, w => if w = 0 then topHCandidates h [(∅, 0)] else []
  | stage + 1, w =>
    if hs : stage < n then
      let item : Fin n := ⟨stage, hs⟩; let prev := mchDP h wNat pi p stage w
      if wNat item ≤ w then
        topHCandidates h (prev ++ (mchDP h wNat pi p stage (w - wNat item)).map
          (fun pv ↦ (insert item pv.1, pv.2 + marginalProfit pi p item pv.1)))
      else prev
    else mchDP h wNat pi p stage w
/-- Every state list `mchDP h wNat pi p stage w` contains at most `h` candidates. -/
theorem mchDP_length_le {n : ℕ} (h : ℕ) (wNat : Fin n → ℕ) (pi : Fin n → ℝ)
    (p : Fin n → Fin n → ℝ) : ∀ stage w : ℕ, (mchDP h wNat pi p stage w).length ≤ h
  | 0, w => if hw0 : w = 0 then by simp [mchDP, hw0, topHCandidates_length_le]
            else by simp [mchDP, hw0]
  | stage + 1, w => by
    simp only [mchDP]; split_ifs
    · exact topHCandidates_length_le h _
    · exact mchDP_length_le h wNat pi p stage w
    · exact mchDP_length_le h wNat pi p stage w

/-- **MCH Soundness**: under symmetric `p`, every `(P, val) ∈ mchDP h wNat pi p stage w` satisfies
`P ⊆ {0, ..., stage - 1}`, `∑ j ∈ P, wNat j = w`, and `val = patternProfit pi p P`. -/
theorem mchDP_sound {n : ℕ} {h : ℕ} {wNat : Fin n → ℕ} {pi : Fin n → ℝ}
    {p : Fin n → Fin n → ℝ} (hp : ∀ u v : Fin n, p u v = p v u) :
    ∀ {stage w : ℕ} {P : Finset (Fin n)} {val : ℝ},
      (P, val) ∈ mchDP h wNat pi p stage w →
        (∀ j ∈ P, j.1 < stage) ∧ ∑ j ∈ P, wNat j = w ∧ val = patternProfit pi p P
  | 0, w, P, val, hmem => by
    simp only [mchDP] at hmem; split_ifs at hmem with hw0
    · have hmem' := mem_of_mem_topHCandidates hmem
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem'; obtain ⟨rfl, rfl⟩ := hmem'
      exact ⟨fun _ hj ↦ by simp at hj, by simp [hw0], by simp⟩
    · simp at hmem
  | stage + 1, w, P, val, hmem => by
    have hlift : ∀ {P₀ val₀}, (P₀, val₀) ∈ mchDP h wNat pi p stage w →
        (∀ j ∈ P₀, j.1 < stage + 1) ∧ ∑ j ∈ P₀, wNat j = w ∧ val₀ = patternProfit pi p P₀ :=
      fun hm ↦ let ⟨hi, hw, hp'⟩ := mchDP_sound hp hm
        ⟨fun j hj ↦ Nat.lt_succ_of_lt (hi j hj), hw, hp'⟩
    simp only [mchDP] at hmem; split_ifs at hmem with hs hwle
    · rcases List.mem_append.mp (mem_of_mem_topHCandidates hmem) with hprev | hins
      · exact hlift hprev
      · obtain ⟨⟨P₁, val₁⟩, hsub, hpair⟩ := List.mem_map.mp hins
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        obtain ⟨hidx₁, hwt₁, hpr₁⟩ := mchDP_sound hp hsub
        have hnot_mem : (⟨stage, hs⟩ : Fin n) ∉ P₁ :=
          fun hm ↦ Nat.lt_irrefl stage (hidx₁ ⟨stage, hs⟩ hm)
        refine ⟨fun j hj ↦ (Finset.mem_insert.mp hj).elim (fun e ↦ e ▸ Nat.lt_succ_self _)
          fun hjP ↦ Nat.lt_succ_of_lt (hidx₁ j hjP), ?_, ?_⟩
        · rw [Finset.sum_insert hnot_mem, hwt₁, Nat.add_sub_of_le hwle]
        · rw [hpr₁, patternProfit_insert hp hnot_mem]
    · exact hlift hmem
    · exact hlift hmem

/-- **MCH Multi-Column Pricing Soundness**: under symmetric `d`, for `w ≤ WNat`, any `(P, val)` in
`mchDP` with `α < val` is a feasible pattern with strictly negative reduced cost. -/
theorem mchDP_negative_reducedCost_of_lt {n : ℕ} {h : ℕ} {wNat : Fin n → ℕ} {WNat : ℕ}
    {α : ℝ} {d : Fin n → Fin n → ℝ} {pi : Fin n → ℝ}
    (hd : ∀ u v : Fin n, d u v = d v u) {w : ℕ} (hw : w ≤ WNat) {P : Finset (Fin n)} {val : ℝ}
    (hmem : (P, val) ∈ mchDP h wNat pi (fun i j ↦ -d i j) n w) (hlt : α < val) :
    P ∈ feasiblePatterns (fun j : Fin n ↦ (wNat j : ℝ)) (WNat : ℝ) ∧ reducedCost α d pi P < 0 := by
  obtain ⟨_, hwt, hpr⟩ := mchDP_sound (fun u v ↦ by simp [hd u v]) hmem
  exact ⟨mem_feasiblePatterns_iff.mpr (by rw [← Nat.cast_sum, hwt]; exact Nat.cast_le.mpr hw),
    by rw [reducedCost_eq_sub_patternProfit, ← hpr, sub_lt_zero]; exact hlt⟩
end GQKPHeuristics

/-! ### Exact Branch-and-Bound Algorithm for $\mathrm{GQKP}$ -/

/-- Node `v = (I, O, U)` of the exact $\mathrm{GQKP}$ B&B search tree. -/
@[ext] structure GQKPNode (ι : Type*) where
  /-- Items fixed inside the knapsack (`I`). -/
  included : Finset ι
  /-- Items excluded from the knapsack (`O`). -/
  excluded : Finset ι
  /-- Undecided items remaining available for packing (`U`). -/
  undecided : Finset ι
/-- Root node `(∅, ∅, N)` of the $\mathrm{GQKP}$ B&B tree. -/
def gqkpRootNode {ι : Type*} [Fintype ι] : GQKPNode ι := ⟨∅, ∅, Finset.univ⟩

/-- Undecided items in `U` fitting within residual capacity with positive marginal profit. -/
noncomputable def greedyEligible {ι : Type*}
    (w : ι → ℝ) (W : ℝ) (pi : ι → ℝ) (p : ι → ι → ℝ) (I U : Finset ι) : Finset ι := by
  classical exact U.filter (fun i ↦ w i ≤ W - ∑ j ∈ I, w j ∧ 0 < marginalProfit pi p i I)
/-- Membership characterization for `greedyEligible`. -/
@[simp, grind =] theorem mem_greedyEligible_iff {ι : Type*}
    {w : ι → ℝ} {W : ℝ} {pi : ι → ℝ} {p : ι → ι → ℝ} {I U : Finset ι} {i : ι} :
    i ∈ greedyEligible w W pi p I U ↔
      i ∈ U ∧ w i ≤ W - ∑ j ∈ I, w j ∧ 0 < marginalProfit pi p i I := by
  classical simp [greedyEligible]
/-- Item selector maximizing `marginalProfit pi p i I / w i` over a nonempty candidate set. -/
noncomputable def selectGreedyItem {ι : Type*}
    (w : ι → ℝ) (pi : ι → ℝ) (p : ι → ι → ℝ) (I cands : Finset ι) (hc : cands.Nonempty) : ι :=
  Classical.choose (Finset.exists_max_image cands (fun i ↦ marginalProfit pi p i I / w i) hc)
/-- `selectGreedyItem` belongs to `cands` and maximizes `marginalProfit pi p · I / w ·`. -/
theorem selectGreedyItem_spec {ι : Type*}
    (w : ι → ℝ) (pi : ι → ℝ) (p : ι → ι → ℝ) (I cands : Finset ι) (hc : cands.Nonempty) :
    selectGreedyItem w pi p I cands hc ∈ cands ∧
      ∀ j ∈ cands, marginalProfit pi p j I / w j ≤
        marginalProfit pi p (selectGreedyItem w pi p I cands hc) I /
          w (selectGreedyItem w pi p I cands hc) :=
  Classical.choose_spec (Finset.exists_max_image cands (fun i ↦ marginalProfit pi p i I / w i) hc)
/-- Subset of undecided items at node `v` whose insertion into `v.included` exceeds capacity `W`. -/
noncomputable def overCapItems {ι : Type*} (w : ι → ℝ) (W : ℝ) (v : GQKPNode ι) : Finset ι := by
  classical exact v.undecided.filter (fun j ↦ W < ∑ u ∈ v.included, w u + w j)
/-- Membership characterization for `overCapItems`. -/
@[simp, grind =] theorem mem_overCapItems_iff {ι : Type*}
    {w : ι → ℝ} {W : ℝ} {v : GQKPNode ι} {j : ι} :
    j ∈ overCapItems w W v ↔ j ∈ v.undecided ∧ W < ∑ u ∈ v.included, w u + w j := by
  classical simp [overCapItems]

section NodeDecidableOps
open PaperLib
variable {ι : Type*} [DecidableEq ι]
/-- Left child node `(I ∪ {j}, O, U \ {j})` branching on including item `j`. -/
def branchInclude (v : GQKPNode ι) (j : ι) : GQKPNode ι :=
  ⟨insert j v.included, v.excluded, v.undecided.erase j⟩
/-- Right child node `(I, O ∪ {j}, U \ {j})` branching on excluding item `j`. -/
def branchExclude (v : GQKPNode ι) (j : ι) : GQKPNode ι :=
  ⟨v.included, insert j v.excluded, v.undecided.erase j⟩
/-- Capacity-filtering operator moving undecided items violating capacity into `excluded`. -/
noncomputable def filterCapNode (w : ι → ℝ) (W : ℝ) (v : GQKPNode ι) : GQKPNode ι :=
  let over := overCapItems w W v; ⟨v.included, v.excluded ∪ over, v.undecided \ over⟩
/-- Feasible subset family of the auxiliary binary knapsack subproblem $\mathrm{KP}_{v,i}$. -/
def nodeKPFeasibleSet (w : ι → ℝ) (W : ℝ) (v : GQKPNode ι) (i : ι) : Set (Finset ι) :=
  {S : Finset ι | S ⊆ v.undecided.erase i ∧ ∑ j ∈ S, w j ≤ W - ∑ j ∈ v.included, w j - w i}
/-- Membership characterization for `nodeKPFeasibleSet`. -/
@[simp, grind =] theorem mem_nodeKPFeasibleSet_iff
    (w : ι → ℝ) (W : ℝ) (v : GQKPNode ι) (i : ι) (S : Finset ι) : S ∈ nodeKPFeasibleSet w W v i ↔
      S ⊆ v.undecided.erase i ∧ ∑ j ∈ S, w j ≤ W - ∑ j ∈ v.included, w j - w i := Iff.rfl
/-- Optimal objective value `z(KP_{v,i})` of the auxiliary binary knapsack $\mathrm{KP}_{v,i}$. -/
noncomputable def nodeKPVal (w : ι → ℝ) (W : ℝ) (p : ι → ι → ℝ) (v : GQKPNode ι) (i : ι) : ℝ :=
  sSup ((fun S : Finset ι ↦ ∑ j ∈ S, max 0 (p i j)) '' nodeKPFeasibleSet w W v i)
/-- Definitional unfolding of `nodeKPVal`. -/
theorem nodeKPVal_def (w : ι → ℝ) (W : ℝ) (p : ι → ι → ℝ) (v : GQKPNode ι) (i : ι) :
    nodeKPVal w W p v i =
      sSup ((fun S : Finset ι ↦ ∑ j ∈ S, max 0 (p i j)) '' nodeKPFeasibleSet w W v i) := rfl
/-- Item contribution upper bound `p̄_i = π_i + ∑_{j ∈ I} p_{ij} + (1/2) z(KP_{v,i})`. -/
noncomputable def upperContrib
    (w : ι → ℝ) (W : ℝ) (pi : ι → ℝ) (p : ι → ι → ℝ) (v : GQKPNode ι) (i : ι) : ℝ :=
  pi i + ∑ j ∈ v.included, p i j + (1 / 2 : ℝ) * nodeKPVal w W p v i
/-- Definitional unfolding of `upperContrib`. -/
theorem upperContrib_def
    (w : ι → ℝ) (W : ℝ) (pi : ι → ℝ) (p : ι → ι → ℝ) (v : GQKPNode ι) (i : ι) :
    upperContrib w W pi p v i =
      pi i + ∑ j ∈ v.included, p i j + (1 / 2 : ℝ) * nodeKPVal w W p v i := rfl
/-- Fractional knapsack relaxation value of $\mathrm{KP}_{v,i}$. -/
noncomputable def nodeKPFracVal (w : ι → ℝ) (W : ℝ) (p : ι → ι → ℝ) (v : GQKPNode ι) (i : ι) : ℝ :=
  let s := v.undecided.erase i; let prof := fun j ↦ max 0 (p i j)
  let cap := max 0 (W - ∑ j ∈ v.included, w j - w i)
  ∑ j ∈ s, prof j * Optimization.greedyFractionalKnapsack s prof w (fun _ ↦ 1) cap j
/-- Definitional unfolding of `nodeKPFracVal`. -/
theorem nodeKPFracVal_def (w : ι → ℝ) (W : ℝ) (p : ι → ι → ℝ) (v : GQKPNode ι) (i : ι) :
    nodeKPFracVal w W p v i = ∑ j ∈ v.undecided.erase i, max 0 (p i j) *
      Optimization.greedyFractionalKnapsack (v.undecided.erase i)
        (fun j ↦ max 0 (p i j)) w (fun _ ↦ 1) (max 0 (W - ∑ j ∈ v.included, w j - w i)) j := rfl
/-- Fractional-relaxation item contribution bound `p̄_i^{frac}`. -/
noncomputable def upperContribFrac
    (w : ι → ℝ) (W : ℝ) (pi : ι → ℝ) (p : ι → ι → ℝ) (v : GQKPNode ι) (i : ι) : ℝ :=
  pi i + ∑ j ∈ v.included, p i j + (1 / 2 : ℝ) * nodeKPFracVal w W p v i
/-- Definitional unfolding of `upperContribFrac`. -/
theorem upperContribFrac_def
    (w : ι → ℝ) (W : ℝ) (pi : ι → ℝ) (p : ι → ι → ℝ) (v : GQKPNode ι) (i : ι) :
    upperContribFrac w W pi p v i =
      pi i + ∑ j ∈ v.included, p i j + (1 / 2 : ℝ) * nodeKPFracVal w W p v i := rfl

/-- Under positive weights `0 < w j`, the fractional knapsack value upper bounds `nodeKPVal`. -/
theorem nodeKPVal_le_nodeKPFracVal {w : ι → ℝ} (W : ℝ) (p : ι → ι → ℝ) (v : GQKPNode ι) (i : ι)
    (hw : ∀ j : ι, 0 < w j) : nodeKPVal w W p v i ≤ nodeKPFracVal w W p v i := by
  let s := v.undecided.erase i; let prof := fun j : ι ↦ max 0 (p i j)
  let cap := max 0 (W - ∑ j ∈ v.included, w j - w i)
  have hfeas_greedy := Optimization.greedyFractionalKnapsack_feasible
    (s := s) (v := prof) (w := w) (u := fun _ ↦ 1) (B := cap)
    (fun j _ ↦ hw j) (fun _ _ ↦ zero_le_one) (le_max_left 0 _)
  have hfrac_nonneg : 0 ≤ nodeKPFracVal w W p v i :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (le_max_left 0 _) (hfeas_greedy.nonneg hj)
  by_cases hne : (nodeKPFeasibleSet w W v i).Nonempty
  · rw [nodeKPVal_def]; refine csSup_le (hne.image _) ?_; rintro _ ⟨S, hS, rfl⟩
    obtain ⟨hS_sub, hS_wt⟩ := (mem_nodeKPFeasibleSet_iff w W v i S).mp hS
    let b' : ι → ℝ := fun j ↦ if j ∈ S then 1 else 0
    have hsum_ind (f : ι → ℝ) : ∑ j ∈ s, f j * b' j = ∑ j ∈ S, f j := by
      simp only [b', mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      congr 1; ext j; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS_sub h, h⟩⟩
    have hb'_feas : Optimization.IsFracKnapsackFeasible s w (fun _ ↦ 1) cap b' :=
      (Optimization.isFracKnapsackFeasible_iff s w (fun _ ↦ 1) cap b').mpr
        ⟨fun j _ ↦ if hj : j ∈ S then by simp [b', hj] else by simp [b', hj],
          (hsum_ind w).trans_le (hS_wt.trans (le_max_right 0 _))⟩
    dsimp only; change ∑ j ∈ S, prof j ≤ nodeKPFracVal w W p v i
    rw [← hsum_ind prof, nodeKPFracVal_def]
    exact Optimization.sum_mul_le_greedyFractionalKnapsack
      (fun j _ ↦ hw j) (fun _ _ ↦ zero_le_one) (le_max_left 0 _) hb'_feas
  · rw [nodeKPVal_def, Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]
    exact hfrac_nonneg

/-- Under positive weights `0 < w j`, `upperContrib ≤ upperContribFrac`. -/
theorem upperContrib_le_upperContribFrac {w : ι → ℝ} (W : ℝ) (pi : ι → ℝ) (p : ι → ι → ℝ)
    (v : GQKPNode ι) (i : ι) (hw : ∀ j : ι, 0 < w j) :
    upperContrib w W pi p v i ≤ upperContribFrac w W pi p v i := by
  rw [upperContrib_def, upperContribFrac_def]; linarith [nodeKPVal_le_nodeKPFracVal W p v i hw]

/-- Constructive greedy completion of partial knapsack `I` from undecided items `U`. -/
noncomputable def greedyComplete
    (w : ι → ℝ) (W : ℝ) (pi : ι → ℝ) (p : ι → ι → ℝ) (I U : Finset ι) : Finset ι :=
  let cands := greedyEligible w W pi p I U
  if hc : cands.Nonempty then
    greedyComplete w W pi p (insert (selectGreedyItem w pi p I cands hc) I)
      (U.erase (selectGreedyItem w pi p I cands hc))
  else I
termination_by U.card
decreasing_by
  exact Finset.card_erase_lt_of_mem
    (mem_greedyEligible_iff.mp (selectGreedyItem_spec w pi p I cands hc).1).1
end NodeDecidableOps

/-- Feasibility of a pattern `P` for the subproblem at node `v = (I, O, U)`. -/
def IsNodeFeasiblePattern {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (W : ℝ) (v : GQKPNode ι) (P : Finset ι) : Prop :=
  P ∈ feasiblePatterns w W ∧ v.included ⊆ P ∧ Disjoint P v.excluded
/-- Definitional unfolding of `IsNodeFeasiblePattern`. -/
theorem isNodeFeasiblePattern_def {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (W : ℝ) (v : GQKPNode ι) (P : Finset ι) : IsNodeFeasiblePattern w W v P =
      (P ∈ feasiblePatterns w W ∧ v.included ⊆ P ∧ Disjoint P v.excluded) := rfl
/-- Equivalence characterization of `IsNodeFeasiblePattern`. -/
@[simp, grind =] theorem isNodeFeasiblePattern_iff {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (W : ℝ) (v : GQKPNode ι) (P : Finset ι) : IsNodeFeasiblePattern w W v P ↔
      P ∈ feasiblePatterns w W ∧ v.included ⊆ P ∧ Disjoint P v.excluded := Iff.rfl

section NodeFintypePartition
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Partition validity of a B&B node `v = (I, O, U)`. -/
def GQKPNode.IsValid (v : GQKPNode ι) : Prop :=
  Disjoint v.included v.excluded ∧ Disjoint v.included v.undecided ∧
    Disjoint v.excluded v.undecided ∧ v.included ∪ v.excluded ∪ v.undecided = Finset.univ
/-- Definitional unfolding of `GQKPNode.IsValid`. -/
theorem GQKPNode.isValid_def (v : GQKPNode ι) :
    v.IsValid = (Disjoint v.included v.excluded ∧ Disjoint v.included v.undecided ∧
      Disjoint v.excluded v.undecided ∧ v.included ∪ v.excluded ∪ v.undecided = Finset.univ) := rfl
/-- Equivalence characterization of `GQKPNode.IsValid`. -/
@[simp, grind =] theorem GQKPNode.isValid_iff (v : GQKPNode ι) :
    v.IsValid ↔ Disjoint v.included v.excluded ∧ Disjoint v.included v.undecided ∧
      Disjoint v.excluded v.undecided ∧ v.included ∪ v.excluded ∪ v.undecided = Finset.univ :=
  Iff.rfl
/-- The root node `gqkpRootNode` is valid. -/
theorem isValid_gqkpRootNode : (gqkpRootNode : GQKPNode ι).IsValid := by simp [gqkpRootNode]

/-- Including an undecided item `j ∈ v.undecided` preserves `GQKPNode.IsValid`. -/
theorem isValid_branchInclude {v : GQKPNode ι} (hv : v.IsValid) {j : ι} (hj : j ∈ v.undecided) :
    (branchInclude v j).IsValid := by
  obtain ⟨hIO, hIU, hOU, huniv⟩ := hv
  refine ⟨Finset.disjoint_insert_left.mpr ⟨Finset.disjoint_right.mp hOU hj, hIO⟩,
    Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase j _,
      hIU.mono_right (Finset.erase_subset j _)⟩, hOU.mono_right (Finset.erase_subset j _), ?_⟩
  ext x; simp only [branchInclude, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
  rw [← huniv]; simp only [Finset.mem_union]
  by_cases hxj : x = j <;> [subst hxj; skip] <;> tauto

/-- Excluding an undecided item `j ∈ v.undecided` preserves `GQKPNode.IsValid`. -/
theorem isValid_branchExclude {v : GQKPNode ι} (hv : v.IsValid) {j : ι} (hj : j ∈ v.undecided) :
    (branchExclude v j).IsValid := by
  obtain ⟨hIO, hIU, hOU, huniv⟩ := hv
  refine ⟨Finset.disjoint_insert_right.mpr ⟨Finset.disjoint_right.mp hIU hj, hIO⟩,
    hIU.mono_right (Finset.erase_subset j _),
    Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase j _,
      hOU.mono_right (Finset.erase_subset j _)⟩, ?_⟩
  ext x; simp only [branchExclude, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
  rw [← huniv]; simp only [Finset.mem_union]
  by_cases hxj : x = j <;> [subst hxj; skip] <;> tauto

private theorem eq_included_union_inter_undecided {v : GQKPNode ι} (hv : v.IsValid)
    {P : Finset ι} (hIP : v.included ⊆ P) (hPO : Disjoint P v.excluded) :
    P = v.included ∪ (P ∩ v.undecided) ∧ Disjoint v.included (P ∩ v.undecided) := by
  refine ⟨Finset.Subset.antisymm (fun x hxP ↦ ?_)
    (Finset.union_subset hIP Finset.inter_subset_left), hv.2.1.mono_right Finset.inter_subset_right⟩
  have hx : x ∈ v.included ∪ v.excluded ∪ v.undecided := hv.2.2.2.symm ▸ Finset.mem_univ x
  rcases Finset.mem_union.mp hx with hxIO | hxU
  · exact (Finset.mem_union.mp hxIO).elim (Finset.mem_union_left _)
      fun hxO ↦ (Finset.disjoint_left.mp hPO hxP hxO).elim
  · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxP, hxU⟩)

/-- `filterCapNode` preserves `GQKPNode.IsValid`. -/
theorem isValid_filterCapNode (w : ι → ℝ) (W : ℝ) {v : GQKPNode ι} (hv : v.IsValid) :
    (filterCapNode w W v).IsValid := by
  obtain ⟨hIO, hIU, hOU, huniv⟩ := hv
  let over := overCapItems w W v
  have hover_sub : over ⊆ v.undecided := fun _ hj ↦ (mem_overCapItems_iff.mp hj).1
  refine ⟨Finset.disjoint_union_right.mpr ⟨hIO, hIU.mono_right hover_sub⟩,
    hIU.mono_right Finset.sdiff_subset,
    Finset.disjoint_union_left.mpr ⟨hOU.mono_right Finset.sdiff_subset,
      Finset.disjoint_left.mpr fun _ hxo hxs ↦ (Finset.mem_sdiff.mp hxs).2 hxo⟩, ?_⟩
  ext x; simp only [filterCapNode, Finset.mem_union, Finset.mem_sdiff]
  rw [← huniv]; simp only [Finset.mem_union]
  by_cases hxo : x ∈ over
  · exact ⟨fun _ ↦ Or.inr (hover_sub hxo), fun _ ↦ Or.inl (Or.inr (Or.inr hxo))⟩
  · tauto

/-- **Capacity-Filtering Equivalence**: under `0 ≤ w i` and valid `v`, `filterCapNode` preserves
the exact set of node-feasible patterns. -/
theorem isNodeFeasiblePattern_filterCapNode_iff {w : ι → ℝ} {W : ℝ} {v : GQKPNode ι}
    {P : Finset ι} (hv : v.IsValid) (hw : ∀ i : ι, 0 ≤ w i) :
    IsNodeFeasiblePattern w W (filterCapNode w W v) P ↔ IsNodeFeasiblePattern w W v P := by
  simp only [isNodeFeasiblePattern_iff, filterCapNode]
  refine and_congr_right fun hPf ↦ and_congr_right fun hIP ↦ ?_
  rw [Finset.disjoint_union_right]
  refine ⟨fun h ↦ h.1, fun hPO ↦ ⟨hPO, Finset.disjoint_left.mpr fun j hjP hjover ↦ ?_⟩⟩
  obtain ⟨hjU, hgt⟩ := mem_overCapItems_iff.mp hjover
  have hjI : j ∉ v.included := Finset.disjoint_right.mp hv.2.1 hjU
  have hle_P : ∑ u ∈ insert j v.included, w u ≤ W :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset_iff.mpr ⟨hjP, hIP⟩)
      fun u _ _ ↦ hw u).trans (mem_feasiblePatterns_iff.mp hPf)
  rw [Finset.sum_insert hjI] at hle_P; linarith

/-- **Leaf Exactness**: when `v.undecided = ∅`, any node-feasible pattern equals `v.included`. -/
theorem eq_included_of_undecided_eq_empty {w : ι → ℝ} {W : ℝ} {v : GQKPNode ι} {P : Finset ι}
    (hv : v.IsValid) (hU : v.undecided = ∅) (hP : IsNodeFeasiblePattern w W v P) :
    P = v.included := by
  obtain ⟨_, hIP, hPO⟩ := (isNodeFeasiblePattern_iff w W v P).mp hP
  obtain ⟨hP_eq, _⟩ := eq_included_union_inter_undecided hv hIP hPO; rw [hP_eq, hU]; simp

/-- **Binary Branching Partition**: `P` is feasible at `v` iff feasible at `branchInclude` or
`branchExclude`, and the two child subproblems are mutually exclusive. -/
theorem isNodeFeasiblePattern_branch_iff
    (w : ι → ℝ) (W : ℝ) (v : GQKPNode ι) (j : ι) (P : Finset ι) :
    (IsNodeFeasiblePattern w W v P ↔
      IsNodeFeasiblePattern w W (branchInclude v j) P ∨
        IsNodeFeasiblePattern w W (branchExclude v j) P) ∧
    ¬ (IsNodeFeasiblePattern w W (branchInclude v j) P ∧
        IsNodeFeasiblePattern w W (branchExclude v j) P) := by
  simp only [isNodeFeasiblePattern_iff, branchInclude, branchExclude, Finset.insert_subset_iff,
    Finset.disjoint_insert_right]
  refine ⟨⟨fun ⟨hPf, hIP, hPO⟩ ↦ ?_, ?_⟩, fun ⟨⟨_, ⟨hjP, _⟩, _⟩, ⟨_, _, hjnot, _⟩⟩ ↦ hjnot hjP⟩
  · by_cases hjP : j ∈ P
    · exact Or.inl ⟨hPf, ⟨hjP, hIP⟩, hPO⟩
    · exact Or.inr ⟨hPf, hIP, ⟨hjP, hPO⟩⟩
  · rintro (⟨hPf, ⟨_, hIP⟩, hPO⟩ | ⟨hPf, hIP, ⟨_, hPO⟩⟩) <;> exact ⟨hPf, hIP, hPO⟩
end NodeFintypePartition

section NodeOrderedBounds
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Node lower bound `LB(v) = p(greedyComplete w W pi p v.included v.undecided)`. -/
noncomputable def nodeLB {κ : Type*} [LinearOrder κ]
    (w : κ → ℝ) (W : ℝ) (pi : κ → ℝ) (p : κ → κ → ℝ) (v : GQKPNode κ) : ℝ :=
  patternProfit pi p (greedyComplete w W pi p v.included v.undecided)
/-- Definitional unfolding of `nodeLB`. -/
theorem nodeLB_def {κ : Type*} [LinearOrder κ]
    (w : κ → ℝ) (W : ℝ) (pi : κ → ℝ) (p : κ → κ → ℝ) (v : GQKPNode κ) :
    nodeLB w W pi p v = patternProfit pi p (greedyComplete w W pi p v.included v.undecided) := rfl

private theorem patternProfit_disjoint_union {κ : Type*} [LinearOrder κ]
    {pi : κ → ℝ} {p : κ → κ → ℝ} (hp : ∀ u v : κ, p u v = p v u)
    (I K : Finset κ) (hdisj : Disjoint I K) : patternProfit pi p (I ∪ K) =
      patternProfit pi p I + patternProfit pi p K + ∑ i ∈ K, ∑ j ∈ I, p i j := by
  induction K using Finset.induction with
  | empty => simp
  | insert a K ha ih =>
    have haI : a ∉ I := fun h ↦ Finset.disjoint_right.mp hdisj (Finset.mem_insert_self a K) h
    have hdisj' : Disjoint I K := hdisj.mono_right (Finset.subset_insert a K)
    rw [Finset.union_insert, patternProfit_insert hp (Finset.notMem_union.mpr ⟨haI, ha⟩), ih hdisj',
      patternProfit_insert hp ha, marginalProfit_def, marginalProfit_def, Finset.sum_union hdisj',
      Finset.sum_insert ha]; ring

private theorem patternProfit_eq_sum_add_half {κ : Type*} [LinearOrder κ]
    {pi : κ → ℝ} {p : κ → κ → ℝ} (hp : ∀ u v : κ, p u v = p v u) (K : Finset κ) :
    patternProfit pi p K = ∑ i ∈ K, (pi i + (1 / 2 : ℝ) * ∑ j ∈ K.erase i, p i j) := by
  induction K using Finset.induction with
  | empty => simp
  | insert a K ha ih =>
    have hrest : ∑ u ∈ K, (pi u + (1 / 2 : ℝ) * ∑ j ∈ (insert a K).erase u, p u j) =
        ∑ u ∈ K, ((1 / 2 : ℝ) * p a u + (pi u + (1 / 2 : ℝ) * ∑ j ∈ K.erase u, p u j)) :=
      Finset.sum_congr rfl fun u hu ↦ by
        have hua : u ≠ a := fun h ↦ ha (h ▸ hu)
        have ha_not : a ∉ K.erase u := fun h ↦ ha (Finset.mem_erase.mp h).2
        rw [Finset.erase_insert_of_ne hua.symm, Finset.sum_insert ha_not, hp u a]; ring
    have hsum2 : ∑ u ∈ K, ((1 / 2 : ℝ) * p a u + (pi u + (1 / 2 : ℝ) * ∑ j ∈ K.erase u, p u j)) =
        (1 / 2 : ℝ) * (∑ u ∈ K, p a u) +
          ∑ u ∈ K, (pi u + (1 / 2 : ℝ) * ∑ j ∈ K.erase u, p u j) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [patternProfit_insert hp ha, ih, marginalProfit_def, Finset.sum_insert ha,
      Finset.erase_insert ha, hrest, hsum2]; ring

/-- **Node Contribution Upper Bound**: for valid `v = (I, O, U)` under symmetric `p`, every
feasible `P` with `I ⊆ P` and `Disjoint P O` satisfies `p(P) ≤ p(I) + ∑_{i ∈ P ∩ U} p̄_i`. -/
theorem patternProfit_le_add_sum_upperContrib {w : ι → ℝ} {W : ℝ} {pi : ι → ℝ} {p : ι → ι → ℝ}
    {v : GQKPNode ι} {P : Finset ι} (hv : v.IsValid) (hp : ∀ i j : ι, p i j = p j i)
    (hP : P ∈ feasiblePatterns w W) (hIP : v.included ⊆ P) (hPO : Disjoint P v.excluded) :
    patternProfit pi p P ≤
      patternProfit pi p v.included + ∑ i ∈ P ∩ v.undecided, upperContrib w W pi p v i := by
  let K := P ∩ v.undecided
  obtain ⟨hP_eq, hdisj_IK⟩ := eq_included_union_inter_undecided hv hIP hPO
  have hdecomp : patternProfit pi p P = patternProfit pi p v.included +
      ∑ i ∈ K, (pi i + ∑ j ∈ v.included, p i j + (1 / 2 : ℝ) * ∑ j ∈ K.erase i, p i j) := by
    conv_lhs => rw [hP_eq]
    rw [patternProfit_disjoint_union hp v.included K hdisj_IK, patternProfit_eq_sum_add_half hp K,
      add_assoc, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hdecomp]; refine add_le_add_right (Finset.sum_le_sum fun i hiK ↦ ?_) _; rw [upperContrib_def]
  have hmem_kp : K.erase i ∈ nodeKPFeasibleSet w W v i := by
    refine ⟨Finset.erase_subset_erase i Finset.inter_subset_right, ?_⟩
    have hPW : ∑ u ∈ P, w u ≤ W := mem_feasiblePatterns_iff.mp hP
    rw [hP_eq, Finset.sum_union hdisj_IK, ← Finset.add_sum_erase K w hiK] at hPW; linarith
  have hfin : ((fun S : Finset ι ↦ ∑ j ∈ S, max 0 (p i j)) '' nodeKPFeasibleSet w W v i).Finite :=
    ((v.undecided.erase i).powerset.finite_toSet.subset
      fun S (hS : S ∈ nodeKPFeasibleSet w W v i) ↦
        Finset.mem_coe.mpr (Finset.mem_powerset.mpr hS.1)).image _
  have hle_kp : ∑ j ∈ K.erase i, p i j ≤ nodeKPVal w W p v i := by
    rw [nodeKPVal_def]
    exact (Finset.sum_le_sum fun j _ ↦ le_max_right 0 (p i j)).trans
      (le_csSup hfin.bddAbove ⟨K.erase i, hmem_kp, rfl⟩)
  linarith

/-- Exact node upper bound `UB(v) = p(I) + max_{P' ∈ 𝒫 : I ⊆ P'} ∑_{j ∈ P' ∩ U} p̄_j`. -/
noncomputable def nodeUB (w : ι → ℝ) (W : ℝ) (pi : ι → ℝ) (p : ι → ι → ℝ) (v : GQKPNode ι) : ℝ :=
  patternProfit pi p v.included + sSup {val : ℝ | ∃ P' ∈ feasiblePatterns w W, v.included ⊆ P' ∧
    (∑ j ∈ P' ∩ v.undecided, upperContrib w W pi p v j) = val}
/-- Definitional unfolding of `nodeUB`. -/
theorem nodeUB_def (w : ι → ℝ) (W : ℝ) (pi : ι → ℝ) (p : ι → ι → ℝ) (v : GQKPNode ι) :
    nodeUB w W pi p v = patternProfit pi p v.included +
      sSup {val : ℝ | ∃ P' ∈ feasiblePatterns w W, v.included ⊆ P' ∧
        (∑ j ∈ P' ∩ v.undecided, upperContrib w W pi p v j) = val} := rfl
private theorem nodeUB_auxSet_finite (w : ι → ℝ) (W : ℝ) (v : GQKPNode ι) (f : ι → ℝ) :
    {val : ℝ | ∃ P' ∈ feasiblePatterns w W, v.included ⊆ P' ∧
      (∑ j ∈ P' ∩ v.undecided, f j) = val}.Finite :=
  ((feasiblePatterns w W).finite_toSet.image
    (fun P' : Finset ι ↦ ∑ j ∈ P' ∩ v.undecided, f j)).subset
    fun _ ⟨P', hP', _, hval⟩ ↦ ⟨P', hP', hval⟩
/-- **Node Subproblem Upper Bound Validity**: `nodeUB` upper bounds `patternProfit pi p P` for
every node-feasible pattern `P` on a valid node `v`. -/
theorem patternProfit_le_nodeUB {w : ι → ℝ} {W : ℝ} {pi : ι → ℝ} {p : ι → ι → ℝ}
    {v : GQKPNode ι} {P : Finset ι} (hv : v.IsValid) (hp : ∀ i j : ι, p i j = p j i)
    (hP : IsNodeFeasiblePattern w W v P) : patternProfit pi p P ≤ nodeUB w W pi p v := by
  obtain ⟨hPf, hIP, hPO⟩ := (isNodeFeasiblePattern_iff w W v P).mp hP; rw [nodeUB_def]
  refine (patternProfit_le_add_sum_upperContrib hv hp hPf hIP hPO).trans (add_le_add_right ?_ _)
  exact le_csSup (nodeUB_auxSet_finite w W v (upperContrib w W pi p v)).bddAbove ⟨P, hPf, hIP, rfl⟩
/-- Fractional-relaxation node upper bound `UB^{frac}(v)`. -/
noncomputable def nodeUBFrac
    (w : ι → ℝ) (W : ℝ) (pi : ι → ℝ) (p : ι → ι → ℝ) (v : GQKPNode ι) : ℝ :=
  patternProfit pi p v.included + sSup {val : ℝ | ∃ P' ∈ feasiblePatterns w W, v.included ⊆ P' ∧
    (∑ j ∈ P' ∩ v.undecided, upperContribFrac w W pi p v j) = val}
/-- Definitional unfolding of `nodeUBFrac`. -/
theorem nodeUBFrac_def (w : ι → ℝ) (W : ℝ) (pi : ι → ℝ) (p : ι → ι → ℝ) (v : GQKPNode ι) :
    nodeUBFrac w W pi p v = patternProfit pi p v.included +
      sSup {val : ℝ | ∃ P' ∈ feasiblePatterns w W, v.included ⊆ P' ∧
        (∑ j ∈ P' ∩ v.undecided, upperContribFrac w W pi p v j) = val} := rfl
/-- Under positive weights `0 < w j`, `nodeUB ≤ nodeUBFrac`. -/
theorem nodeUB_le_nodeUBFrac {w : ι → ℝ} (W : ℝ) (pi : ι → ℝ) (p : ι → ι → ℝ) (v : GQKPNode ι)
    (hw : ∀ j : ι, 0 < w j) : nodeUB w W pi p v ≤ nodeUBFrac w W pi p v := by
  rw [nodeUB_def, nodeUBFrac_def]; refine add_le_add_right ?_ _
  by_cases hne : ∃ P' ∈ feasiblePatterns w W, v.included ⊆ P'
  · obtain ⟨P₀, hP₀, hI₀⟩ := hne
    refine csSup_le ⟨_, P₀, hP₀, hI₀, rfl⟩ ?_; rintro _ ⟨P', hP', hIP', rfl⟩
    refine (Finset.sum_le_sum fun j _ ↦ upperContrib_le_upperContribFrac W pi p v j hw).trans ?_
    exact le_csSup (nodeUB_auxSet_finite w W v (upperContribFrac w W pi p v)).bddAbove
      ⟨P', hP', hIP', rfl⟩
  · push Not at hne
    have hemp : ∀ f : ι → ℝ, {val : ℝ | ∃ P' ∈ feasiblePatterns w W, v.included ⊆ P' ∧
        (∑ j ∈ P' ∩ v.undecided, f j) = val} = ∅ := fun _ ↦
      Set.eq_empty_of_forall_notMem fun _ ⟨P', hP', hIP', _⟩ ↦ hne P' hP' hIP'
    rw [hemp _, hemp _]
/-- Under valid `v`, symmetric `p`, and positive weights `0 < w j`, `nodeUBFrac` validly upper
bounds `patternProfit pi p P` for every node-feasible pattern `P`. -/
theorem patternProfit_le_nodeUBFrac {w : ι → ℝ} {W : ℝ} {pi : ι → ℝ} {p : ι → ι → ℝ}
    {v : GQKPNode ι} {P : Finset ι} (hv : v.IsValid) (hp : ∀ i j : ι, p i j = p j i)
    (hw : ∀ j : ι, 0 < w j) (hP : IsNodeFeasiblePattern w W v P) :
    patternProfit pi p P ≤ nodeUBFrac w W pi p v :=
  (patternProfit_le_nodeUB hv hp hP).trans (nodeUB_le_nodeUBFrac W pi p v hw)

private theorem greedyComplete_props {κ : Type*} [LinearOrder κ]
    (w : κ → ℝ) (W : ℝ) (pi : κ → ℝ) (p : κ → κ → ℝ) (hp : ∀ u v : κ, p u v = p v u) :
    ∀ (k : ℕ) (I U : Finset κ), U.card = k → Disjoint I U → ∑ j ∈ I, w j ≤ W →
      I ⊆ greedyComplete w W pi p I U ∧ greedyComplete w W pi p I U ⊆ I ∪ U ∧
      ∑ j ∈ greedyComplete w W pi p I U, w j ≤ W ∧
      patternProfit pi p I ≤ patternProfit pi p (greedyComplete w W pi p I U) := by
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro I U hcard hdisj hcap
    unfold greedyComplete; dsimp only; split_ifs with hc
    · set cands := greedyEligible w W pi p I U
      let i := selectGreedyItem w pi p I cands hc
      obtain ⟨hiU, hi_wt, hi_gain⟩ :=
        mem_greedyEligible_iff.mp (selectGreedyItem_spec w pi p I cands hc).1
      have hiI : i ∉ I := Finset.disjoint_right.mp hdisj hiU
      have hdisj' : Disjoint (insert i I) (U.erase i) :=
        Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase i U,
          hdisj.mono_right (Finset.erase_subset i U)⟩
      have hcap' : ∑ j ∈ insert i I, w j ≤ W := by rw [Finset.sum_insert hiI]; linarith
      obtain ⟨hsub1, hsub2, hwt, hprof⟩ :=
        ih _ (hcard ▸ Finset.card_erase_lt_of_mem hiU) (insert i I) (U.erase i) rfl hdisj' hcap'
      have hu_sub : insert i I ∪ U.erase i ⊆ I ∪ U := fun x hx ↦
        (Finset.mem_union.mp hx).elim
          (fun hxI ↦ (Finset.mem_insert.mp hxI).elim (fun e ↦ e ▸ Finset.mem_union_right _ hiU)
            (Finset.mem_union_left _))
          fun hxU ↦ Finset.mem_union_right _ (Finset.erase_subset i U hxU)
      have hprof_step : patternProfit pi p I ≤ patternProfit pi p (insert i I) := by
        rw [patternProfit_insert hp hiI]; linarith
      exact ⟨(Finset.subset_insert i I).trans hsub1, hsub2.trans hu_sub, hwt,
        hprof_step.trans hprof⟩
    · exact ⟨Finset.Subset.rfl, Finset.subset_union_left, hcap, le_rfl⟩
/-- **Greedy Completion Node Feasibility**: for valid `v` with `∑_{j ∈ I} w_j ≤ W` and symmetric
`p`, `greedyComplete` produces a node-feasible pattern. -/
theorem isNodeFeasiblePattern_greedyComplete {w : ι → ℝ} {W : ℝ} (pi : ι → ℝ) {p : ι → ι → ℝ}
    {v : GQKPNode ι} (hv : v.IsValid) (hp : ∀ u v : ι, p u v = p v u)
    (hcap : ∑ j ∈ v.included, w j ≤ W) :
    IsNodeFeasiblePattern w W v (greedyComplete w W pi p v.included v.undecided) := by
  obtain ⟨hIO, hIU, hOU, _⟩ := hv
  obtain ⟨hsubI, hsubIU, hwt, _⟩ :=
    greedyComplete_props w W pi p hp v.undecided.card v.included v.undecided rfl hIU hcap
  exact ⟨mem_feasiblePatterns_iff.mpr hwt, hsubI,
    (Finset.disjoint_union_left.mpr ⟨hIO, hOU.symm⟩).mono_left hsubIU⟩
/-- **Greedy Lower Bound Monotonicity and Validity**: `patternProfit pi p v.included ≤ nodeLB`
and `nodeLB ≤ nodeUB` on any valid capacity-feasible node `v`. -/
theorem patternProfit_included_le_nodeLB {w : ι → ℝ} {W : ℝ} (pi : ι → ℝ) {p : ι → ι → ℝ}
    {v : GQKPNode ι} (hv : v.IsValid) (hp : ∀ u v : ι, p u v = p v u)
    (hcap : ∑ j ∈ v.included, w j ≤ W) :
    patternProfit pi p v.included ≤ nodeLB w W pi p v ∧
      nodeLB w W pi p v ≤ nodeUB w W pi p v := by
  obtain ⟨_, _, _, hprof⟩ :=
    greedyComplete_props w W pi p hp v.undecided.card v.included v.undecided rfl hv.2.1 hcap
  rw [nodeLB_def]
  exact ⟨hprof, patternProfit_le_nodeUB hv hp (isNodeFeasiblePattern_greedyComplete pi hv hp hcap)⟩
end NodeOrderedBounds

/-- **Counterexample without `Disjoint P v.excluded`**: on `Fin 2` with positive unit weights,
capacity `W = 2`, bin cost `α = 2`, zero dissimilarities `d = 0`, MP-dual-feasible multipliers
`pi = 1`, valid right-child node `v = branchExclude gqkpRootNode 0 = (∅, {0}, {1})`, and feasible
pattern `P = {0}` with `v.included ⊆ P`, the bound fails strictly (`0 < 1`). -/
theorem exists_counterexample_prop1_without_disjoint_excluded :
    ∃ (α : ℝ) (w : Fin 2 → ℝ) (W : ℝ) (d p : Fin 2 → Fin 2 → ℝ) (pi : Fin 2 → ℝ)
      (v : GQKPNode (Fin 2)) (P : Finset (Fin 2)),
      0 < α ∧ (∀ i, 0 < w i) ∧ (∀ i, w i ≤ W) ∧
      (∀ i j, d i j = d j i) ∧ p = (fun i j ↦ -d i j) ∧ IsMPDualFeasible α w W d pi ∧
      v = branchExclude gqkpRootNode 0 ∧ v.IsValid ∧ P ∈ feasiblePatterns w W ∧ v.included ⊆ P ∧
      patternProfit pi p v.included + ∑ i ∈ P ∩ v.undecided, upperContrib w W pi p v i <
        patternProfit pi p P := by
  refine ⟨2, fun _ ↦ 1, 2, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 1,
    branchExclude gqkpRootNode 0, {0}, by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ _ ↦ rfl, by ext; simp, ?_, rfl,
    isValid_branchExclude isValid_gqkpRootNode (Finset.mem_univ 0),
    mem_feasiblePatterns_iff.mpr (by norm_num), Finset.empty_subset _, ?_⟩
  · rw [isMPDualFeasible_iff]; intro Q _
    have hcard : ∑ _i ∈ Q, (1 : ℝ) ≤ ∑ _i : Fin 2, (1 : ℝ) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le_one
    rw [patternCost_def]; simp only [Finset.sum_const_zero, add_zero]
    exact hcard.trans (by norm_num [Fin.sum_univ_two])
  · have hinc : (branchExclude (gqkpRootNode : GQKPNode (Fin 2)) 0).included = ∅ := rfl
    have hinter : ({0} : Finset (Fin 2)) ∩
        (branchExclude (gqkpRootNode : GQKPNode (Fin 2)) 0).undecided = ∅ := by decide
    rw [hinc, hinter, patternProfit_empty, Finset.sum_empty, add_zero, patternProfit_def]; norm_num
end Papers.arxiv_2604_03078
