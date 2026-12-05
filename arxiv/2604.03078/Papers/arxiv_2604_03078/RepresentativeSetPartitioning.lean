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

public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_2604_03078.QuadraticFormulation

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Representative, Extended Representative, and Set-Partitioning Formulations

Formalization under standard Lean axioms of the Representative Formulation ($\mathrm{F_R}$),
the Extended Representative Formulation ($\mathrm{F_{ER}}$), and the Set-Partitioning Formulation
($\mathrm{F_{SP}}$) together with its nonnegative-dissimilarity set-covering reduction for the
Quadratic Bin Packing Problem ($\mathrm{QBPP}$).

## Main declarations

- **Representative model $\mathrm{F_R}$**: `frObj`, `IsFRFeasible`, `IsFROptimal`,
  `frFeasibleObjSet`, `frOptVal`, `IsFRLPFeasible`, `frLPFeasibleObjSet`, `frLPOptVal`,
  `sameBinRel`, `IsFRFeasible.equivalence_sameBinRel`, `IsFRFeasible.repr_eq_one_iff`,
  `IsFRFeasible.existsUnique_repr_sameBinRel`, `frToAssign`,
  `IsFRFeasible.isFQPSymmFeasible_frToAssign`, `IsFRFeasible.fqpObj_frToAssign_eq_frObj`,
  `IsFQPSymmFeasible.isFRFeasible`, `frOptVal_eq_fqpOptVal`.
- **Extended Representative model $\mathrm{F_{ER}}$ and variable correspondence**:
  `IsFRFeasible.repr_add_sum_mul_eq_one`, `IsFERFeasible`, `IsFEROptimal`, `ferFeasibleObjSet`,
  `ferOptVal`, `IsFERLPFeasible`, `ferLPFeasibleObjSet`, `ferLPOptVal`, `ferOptVal_eq_frOptVal`,
  `ferOptVal_eq_fqpOptVal`, `frLPOptVal_le_ferLPOptVal`, `ferLPOptVal_le_frOptVal`,
  `IsFQPSymmFeasible.isFERFeasible`, `ferBench_frLPOptVal_lt_ferLPOptVal`.
- **Set-Partitioning model $\mathrm{F_{SP}}$ and set-covering equivalence**:
  `IsFeasiblePattern`, `feasiblePatterns`, `nonemptyPatterns`, `patternCost`, `fspObj`,
  `IsFSPFeasible`, `IsFSPOptimal`, `fspFeasibleObjSet`, `fspOptVal`, `symmToPatternSel`,
  `fspToSymmAssign`, `fspOptVal_eq_fqpOptVal`, `IsFSPSetCoverFeasible`, `IsFSPSetCoverOptimal`,
  `fspSetCoverFeasibleObjSet`, `fspSetCoverOptVal`,
  `exists_isFSPFeasible_le_of_isFSPSetCoverFeasible`, `fspSetCoverOptVal_eq_fspOptVal`.

## Source correspondence

Corresponds to `arXiv:2604.03078v1`:
- Section 2.5 (`\label{sec:edge-representative_formulation}`, lines 317–343): $\mathrm{F_R}$
  (`\label{fer_obj}`–`\label{eq:fer_constr_int_z}`), triangle transitivity, and minimum-index bin
  representatives.
- Section 2.6 (`\label{sec:representative_reformulation_linearization}`, lines 344–366):
  representative quadratic identity, $\mathrm{F_{ER}}$
  (`\label{eq:constr_rrl_linear_2}`–`\label{fer_rl_constr_bounds}`), continuous relaxation
  tightening, and the variable-role correspondence with symmetry-broken assignment variables.
- Section 2.7 (`\label{sec:set_partitioning_formulation}`, lines 367–380): $\mathrm{F_{SP}}$
  (`\label{eq:fbp_obj}`–`\label{eq:fbp_constr_int_lambda}`) and set-covering equivalence under
  nonnegative dissimilarities.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_03078

/-! ### Binary sum and assignment utilities -/

section BinarySumHelpers

private theorem sum_mul_binary_eq_sum_filter {α : Type*} (s : Finset α)
    (g f : α → ℝ) (hf : ∀ a ∈ s, Optimization.IsBinary (f a)) :
    ∑ a ∈ s, g a * f a = ∑ a ∈ s.filter (fun a ↦ f a = 1), g a := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun a ↦ f a = 1)]
  have hzero : ∑ a ∈ s.filter (fun a ↦ ¬ f a = 1), g a * f a = 0 := Finset.sum_eq_zero fun a ha ↦ by
    obtain ⟨has, hne⟩ := Finset.mem_filter.mp ha; rw [(hf a has).eq_zero_of_ne_one hne, mul_zero]
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2, mul_one]

private theorem exists_mem_of_one_le_sum_binary {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, Optimization.IsBinary (f a)) (hsum : 1 ≤ ∑ a ∈ s, f a) :
    ∃ a ∈ s, f a = 1 := by
  by_contra hno; push Not at hno
  linarith [Finset.sum_eq_zero fun a ha ↦ (hf a ha).eq_zero_of_ne_one (hno a ha)]

private theorem existsUnique_mem_of_sum_binary_eq_one {α : Type*}
    (s : Finset α) {f : α → ℝ} (hf : ∀ a ∈ s, Optimization.IsBinary (f a))
    (hsum : ∑ a ∈ s, f a = 1) : ∃! a : α, a ∈ s ∧ f a = 1 := by
  classical
  obtain ⟨a, has, ha1⟩ := exists_mem_of_one_le_sum_binary s hf (by linarith)
  refine ⟨a, ⟨has, ha1⟩, fun b ⟨hbs, hb1⟩ ↦ by_contra fun hne ↦ ?_⟩
  have hpair : f a + f b ≤ ∑ u ∈ s, f u := by
    rw [← Finset.sum_pair (Ne.symm hne)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ ?_) fun u hu _ ↦ (hf u hu).nonneg
    rcases Finset.mem_insert.mp hu with rfl | hu' <;>
      [exact has; exact Finset.mem_singleton.mp hu' ▸ hbs]
  linarith

private theorem binary_triangle_le_one {a b c : ℝ}
    (ha : Optimization.IsBinary a) (hb : Optimization.IsBinary b) (hc : Optimization.IsBinary c)
    (himp : a = 1 → b = 1 → c = 1) : a + b - c ≤ 1 := by
  rcases ha with rfl | rfl
  · linarith [hb.le_one, hc.nonneg]
  · rcases hb with rfl | rfl <;> [linarith [hc.nonneg]; linarith [himp rfl rfl]]

private theorem symm_col_eq_zero {ι : Type*} [LinearOrder ι] {x : ι → ι → ℝ} {k : ι}
    (hs1 : ∀ i k : ι, i < k → x i k = 0) (hs2 : ∀ k i : ι, k < i → x i k ≤ x k k)
    (hb : ∀ i : ι, Optimization.IsBinary (x i k)) (hk0 : x k k = 0) (i : ι) : x i k = 0 := by
  rcases lt_trichotomy i k with hlt | rfl | hgt
  · exact hs1 i k hlt
  · exact hk0
  · linarith [hs2 k i hgt, (hb i).nonneg]

private theorem sum_pairs_binary_eq_filter {ι : Type*} [Fintype ι] [LinearOrder ι]
    (d : ι → ι → ℝ) {v : ι → ℝ} (hv : ∀ i : ι, Optimization.IsBinary (v i)) :
    (∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * v i * v j) =
      ∑ i ∈ Finset.univ.filter (fun u ↦ v u = 1),
        ∑ j ∈ (Finset.univ.filter (fun u ↦ v u = 1)).filter (i < ·), d i j := by
  let B := Finset.univ.filter (fun u : ι ↦ v u = 1)
  have houter : (∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * v i * v j) =
      ∑ i ∈ B, ∑ j ∈ Finset.univ.filter (i < ·), d i j * v i * v j := by
    refine (Finset.sum_subset (Finset.subset_univ B) fun i _ hiB ↦ ?_).symm
    have hvi := (hv i).eq_zero_of_ne_one fun h1 ↦
      hiB (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hvi, mul_zero, zero_mul]
  rw [houter]; refine Finset.sum_congr rfl fun i hiB ↦ ?_
  rw [← Finset.sum_subset (Finset.filter_subset_filter (i < ·) (Finset.subset_univ B))]
  · exact Finset.sum_congr rfl fun j hj ↦ by
      rw [(Finset.mem_filter.mp hiB).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2,
        mul_one, mul_one]
  · intro j hjUniv hjNot
    have hjB : j ∉ B := fun h ↦ hjNot (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hjUniv).2⟩)
    rw [(hv j).eq_zero_of_ne_one fun h1 ↦ hjB (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩),
      mul_zero]

private theorem coPacked_eq_col {ι : Type*} [Fintype ι] {w : ι → ℝ} {W : ℝ}
    {x : ι → ι → ℝ} {y : ι → ℝ} (h : IsFQPFeasible w W x y) {i k₀ : ι}
    (hxik₀ : x i k₀ = 1) (j : ι) : (∑ k : ι, x i k * x j k) = x j k₀ := by
  rw [Finset.sum_eq_single k₀]
  · rw [hxik₀, one_mul]
  · exact fun k _ hne ↦ by rw [assign_eq_zero_of_ne h hxik₀ hne, zero_mul]
  · exact fun hmem ↦ (hmem (Finset.mem_univ k₀)).elim

private theorem coPacked_isBinary {ι : Type*} [Fintype ι] {w : ι → ℝ} {W : ℝ}
    {x : ι → ι → ℝ} {y : ι → ℝ} (h : IsFQPFeasible w W x y) (i j : ι) :
    Optimization.IsBinary (∑ k : ι, x i k * x j k) := by
  obtain ⟨k₀, hk₀, -⟩ := existsUnique_bin_of_isFQPFeasible h i
  rw [coPacked_eq_col h hk₀ j]; exact h.assign_isBinary j k₀

private theorem coPacked_eq_one_iff {ι : Type*} [Fintype ι] {w : ι → ℝ} {W : ℝ}
    {x : ι → ι → ℝ} {y : ι → ℝ} (h : IsFQPFeasible w W x y) (i j : ι) :
    (∑ k : ι, x i k * x j k) = 1 ↔ ∃ k : ι, x i k = 1 ∧ x j k = 1 := by
  obtain ⟨k₀, hk₀, huniq⟩ := existsUnique_bin_of_isFQPFeasible h i
  rw [coPacked_eq_col h hk₀ j]
  exact ⟨fun hjk₀ ↦ ⟨k₀, hk₀, hjk₀⟩, fun ⟨k, hik, hjk⟩ ↦ huniq k hik ▸ hjk⟩

end BinarySumHelpers

/-! ### Representative formulation $\mathrm{F_R}$ -/

section RepresentativeFormulation
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Objective function of the Representative Formulation $\mathrm{F_R}$. -/
def frObj (α : ℝ) (d : ι → ι → ℝ) (r : ι → ℝ) (z : ι → ι → ℝ) : ℝ :=
  α * ∑ k : ι, r k + ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * z i j

/-- Definitional unfolding of `frObj`. -/
theorem frObj_def (α : ℝ) (d : ι → ι → ℝ) (r : ι → ℝ) (z : ι → ι → ℝ) :
    frObj α d r z =
      α * ∑ k : ι, r k + ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * z i j := rfl

/-- Feasibility predicate for the Representative Formulation $\mathrm{F_R}$: capacity, triangle
inequalities, representative upper and lower bounds, and binary variable domains. -/
def IsFRFeasible (w : ι → ℝ) (W : ℝ) (r : ι → ℝ) (z : ι → ι → ℝ) : Prop :=
  (∀ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), w j * z i j ≤ W - w i) ∧
  (∀ i j k : ι, i < j → j < k →
    z i j + z i k - z j k ≤ 1 ∧ z i j + z j k - z i k ≤ 1 ∧ z i k + z j k - z i j ≤ 1) ∧
  (∀ i j : ι, i < j → r j + z i j ≤ 1) ∧
  (∀ j : ι, 1 ≤ r j + ∑ i ∈ Finset.univ.filter (· < j), z i j) ∧
  (∀ j : ι, Optimization.IsBinary (r j)) ∧ (∀ i j : ι, i < j → Optimization.IsBinary (z i j))

/-- Definitional unfolding of `IsFRFeasible`. -/
theorem isFRFeasible_def (w : ι → ℝ) (W : ℝ) (r : ι → ℝ) (z : ι → ι → ℝ) :
    IsFRFeasible w W r z =
      ((∀ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), w j * z i j ≤ W - w i) ∧
       (∀ i j k : ι, i < j → j < k →
         z i j + z i k - z j k ≤ 1 ∧ z i j + z j k - z i k ≤ 1 ∧ z i k + z j k - z i j ≤ 1) ∧
       (∀ i j : ι, i < j → r j + z i j ≤ 1) ∧
       (∀ j : ι, 1 ≤ r j + ∑ i ∈ Finset.univ.filter (· < j), z i j) ∧
       (∀ j : ι, Optimization.IsBinary (r j)) ∧
       (∀ i j : ι, i < j → Optimization.IsBinary (z i j))) := rfl

/-- Equivalence characterization of `IsFRFeasible`. -/
@[simp, grind =]
theorem isFRFeasible_iff (w : ι → ℝ) (W : ℝ) (r : ι → ℝ) (z : ι → ι → ℝ) :
    IsFRFeasible w W r z ↔
      (∀ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), w j * z i j ≤ W - w i) ∧
      (∀ i j k : ι, i < j → j < k →
        z i j + z i k - z j k ≤ 1 ∧ z i j + z j k - z i k ≤ 1 ∧ z i k + z j k - z i j ≤ 1) ∧
      (∀ i j : ι, i < j → r j + z i j ≤ 1) ∧
      (∀ j : ι, 1 ≤ r j + ∑ i ∈ Finset.univ.filter (· < j), z i j) ∧
      (∀ j : ι, Optimization.IsBinary (r j)) ∧
      (∀ i j : ι, i < j → Optimization.IsBinary (z i j)) := Iff.rfl

/-- Global optimality predicate for $\mathrm{F_R}$. -/
def IsFROptimal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) (r : ι → ℝ) (z : ι → ι → ℝ) : Prop :=
  IsFRFeasible w W r z ∧ ∀ r' z', IsFRFeasible w W r' z' → frObj α d r z ≤ frObj α d r' z'

/-- Set of objective values attained by feasible solutions of $\mathrm{F_R}$. -/
def frFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ r z, IsFRFeasible w W r z ∧ frObj α d r z = v}

/-- Membership characterization for `frFeasibleObjSet`. -/
@[simp, grind =]
theorem mem_frFeasibleObjSet_iff (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) (v : ℝ) :
    v ∈ frFeasibleObjSet α w W d ↔ ∃ r z, IsFRFeasible w W r z ∧ frObj α d r z = v := Iff.rfl

/-- Optimal objective value of $\mathrm{F_R}$. -/
noncomputable def frOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sInf (frFeasibleObjSet α w W d)

/-- Definitional unfolding of `frOptVal`. -/
theorem frOptVal_def (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    frOptVal α w W d = sInf (frFeasibleObjSet α w W d) := rfl

/-- `frFeasibleObjSet` is finite because `r` and strictly ordered `z` entries are binary on a
finite index type. -/
theorem frFeasibleObjSet_finite (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    (frFeasibleObjSet α w W d).Finite := by
  classical
  let decode : ((ι → Bool) × (ι × ι → Bool)) → ℝ := fun p ↦
    frObj α d (fun k ↦ if p.1 k then 1 else 0) (fun i j ↦ if p.2 (i, j) then 1 else 0)
  refine (Set.finite_range decode).subset ?_; rintro _ ⟨r, z, hfeas, rfl⟩
  refine ⟨(fun k ↦ decide (r k = 1), fun ij ↦ decide (z ij.1 ij.2 = 1)), ?_⟩
  simp only [decode, frObj_def, decide_eq_true_eq]; congr 1
  · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases hfeas.2.2.2.2.1 k with h0 | h1 <;> [rw [h0]; rw [h1]] <;> simp
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rcases hfeas.2.2.2.2.2 i j (Finset.mem_filter.mp hj).2 with h0 | h1 <;> [rw [h0]; rw [h1]] <;>
      simp

/-- The feasible objective value set of $\mathrm{F_R}$ is bounded below. -/
theorem bddBelow_frFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    BddBelow (frFeasibleObjSet α w W d) := (frFeasibleObjSet_finite α w W d).bddBelow

/-- Continuous LP relaxation feasibility predicate for $\mathrm{F_R}$. -/
def IsFRLPFeasible (w : ι → ℝ) (W : ℝ) (r : ι → ℝ) (z : ι → ι → ℝ) : Prop :=
  (∀ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), w j * z i j ≤ W - w i) ∧
  (∀ i j k : ι, i < j → j < k →
    z i j + z i k - z j k ≤ 1 ∧ z i j + z j k - z i k ≤ 1 ∧ z i k + z j k - z i j ≤ 1) ∧
  (∀ i j : ι, i < j → r j + z i j ≤ 1) ∧
  (∀ j : ι, 1 ≤ r j + ∑ i ∈ Finset.univ.filter (· < j), z i j) ∧
  (∀ j : ι, 0 ≤ r j ∧ r j ≤ 1) ∧ (∀ i j : ι, i < j → 0 ≤ z i j ∧ z i j ≤ 1)

/-- Equivalence characterization of `IsFRLPFeasible`. -/
@[simp, grind =]
theorem isFRLPFeasible_iff (w : ι → ℝ) (W : ℝ) (r : ι → ℝ) (z : ι → ι → ℝ) :
    IsFRLPFeasible w W r z ↔
      (∀ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), w j * z i j ≤ W - w i) ∧
      (∀ i j k : ι, i < j → j < k →
        z i j + z i k - z j k ≤ 1 ∧ z i j + z j k - z i k ≤ 1 ∧ z i k + z j k - z i j ≤ 1) ∧
      (∀ i j : ι, i < j → r j + z i j ≤ 1) ∧
      (∀ j : ι, 1 ≤ r j + ∑ i ∈ Finset.univ.filter (· < j), z i j) ∧
      (∀ j : ι, 0 ≤ r j ∧ r j ≤ 1) ∧ (∀ i j : ι, i < j → 0 ≤ z i j ∧ z i j ≤ 1) := Iff.rfl

/-- Every integer-feasible $\mathrm{F_R}$ solution satisfies `IsFRLPFeasible`. -/
theorem IsFRFeasible.isFRLPFeasible {w : ι → ℝ} {W : ℝ} {r : ι → ℝ} {z : ι → ι → ℝ}
    (h : IsFRFeasible w W r z) : IsFRLPFeasible w W r z :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun j ↦ ⟨(h.2.2.2.2.1 j).nonneg, (h.2.2.2.2.1 j).le_one⟩,
    fun i j hij ↦ ⟨(h.2.2.2.2.2 i j hij).nonneg, (h.2.2.2.2.2 i j hij).le_one⟩⟩

/-- Set of objective values attained by the continuous relaxation of $\mathrm{F_R}$. -/
def frLPFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ r z, IsFRLPFeasible w W r z ∧ frObj α d r z = v}

/-- Membership characterization for `frLPFeasibleObjSet`. -/
@[simp, grind =]
theorem mem_frLPFeasibleObjSet_iff (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) (v : ℝ) :
    v ∈ frLPFeasibleObjSet α w W d ↔ ∃ r z, IsFRLPFeasible w W r z ∧ frObj α d r z = v := Iff.rfl

/-- Optimal objective value of the continuous relaxation of $\mathrm{F_R}$. -/
noncomputable def frLPOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sInf (frLPFeasibleObjSet α w W d)

/-- Definitional unfolding of `frLPOptVal`. -/
theorem frLPOptVal_def (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    frLPOptVal α w W d = sInf (frLPFeasibleObjSet α w W d) := rfl

/-- `frLPFeasibleObjSet` is bounded below. -/
theorem bddBelow_frLPFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    BddBelow (frLPFeasibleObjSet α w W d) := by
  refine ⟨min 0 (α * (Fintype.card ι : ℝ)) -
    ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), |d i j|, ?_⟩
  rintro _ ⟨r, z, h, rfl⟩
  have hr0 : 0 ≤ ∑ k : ι, r k := Finset.sum_nonneg fun k _ ↦ (h.2.2.2.2.1 k).1
  have hrle : ∑ k : ι, r k ≤ (Fintype.card ι : ℝ) :=
    (Finset.sum_le_sum fun k _ ↦ (h.2.2.2.2.1 k).2).trans_eq (by simp)
  have hlin : min 0 (α * (Fintype.card ι : ℝ)) ≤ α * ∑ k : ι, r k := by
    rcases le_or_gt 0 α with hα | hα
    · exact (min_le_left _ _).trans (mul_nonneg hα hr0)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hrle (le_of_lt hα))
  have hquad : -(∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), |d i j|) ≤
      ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * z i j := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hz := h.2.2.2.2.2 i j (Finset.mem_filter.mp hj).2
    nlinarith [abs_nonneg (d i j), neg_abs_le (d i j), hz.1, hz.2]
  rw [frObj_def]; linarith

end RepresentativeFormulation

/-! ### Co-packing equivalence relation and exactness of $\mathrm{F_R}$ -/

section SameBinEquivalence
variable {ι : Type*} [LinearOrder ι]

/-- Symmetric relation induced by strictly upper-triangular pair variables `z`: items `u` and `v`
share a bin if `u = v`, or `u < v` and `z u v = 1`, or `v < u` and `z v u = 1`. -/
def sameBinRel (z : ι → ι → ℝ) (u v : ι) : Prop :=
  u = v ∨ (u < v ∧ z u v = 1) ∨ (v < u ∧ z v u = 1)

/-- Definitional unfolding of `sameBinRel`. -/
theorem sameBinRel_def (z : ι → ι → ℝ) (u v : ι) :
    sameBinRel z u v = (u = v ∨ (u < v ∧ z u v = 1) ∨ (v < u ∧ z v u = 1)) := rfl

/-- Equivalence characterization of `sameBinRel`. -/
@[simp, grind =]
theorem sameBinRel_iff (z : ι → ι → ℝ) (u v : ι) :
    sameBinRel z u v ↔ u = v ∨ (u < v ∧ z u v = 1) ∨ (v < u ∧ z v u = 1) := Iff.rfl

/-- Reflexivity of `sameBinRel z`. -/
theorem sameBinRel_refl (z : ι → ι → ℝ) (u : ι) : sameBinRel z u u := Or.inl rfl

/-- Symmetry of `sameBinRel z`. -/
theorem sameBinRel_symm {z : ι → ι → ℝ} {u v : ι} (h : sameBinRel z u v) : sameBinRel z v u := by
  rcases h with rfl | h1 | h2; exacts [Or.inl rfl, Or.inr (Or.inr h1), Or.inr (Or.inl h2)]

/-- For `u < v`, `sameBinRel z u v` holds if and only if `z u v = 1`. -/
theorem sameBinRel_of_lt {z : ι → ι → ℝ} {u v : ι} (huv : u < v) :
    sameBinRel z u v ↔ z u v = 1 := by
  rw [sameBinRel_iff]; refine ⟨?_, fun hz ↦ Or.inr (Or.inl ⟨huv, hz⟩)⟩
  rintro (rfl | ⟨-, hz⟩ | ⟨hvu, -⟩)
  · exact (lt_irrefl u huv).elim
  · exact hz
  · exact (lt_asymm huv hvu).elim

/-- Item-to-bin assignment induced by an $\mathrm{F_R}$ solution `(r, z)`, placing item `u` in bin
`k` iff `k` is a representative (`r k = 1`) in `u`'s `sameBinRel z`-class. -/
noncomputable def frToAssign (r : ι → ℝ) (z : ι → ι → ℝ) (u k : ι) : ℝ := by
  classical exact if r k = 1 ∧ sameBinRel z k u then 1 else 0

/-- `frToAssign r z u k = 1` iff `r k = 1` and `sameBinRel z k u`. -/
theorem frToAssign_eq_one_iff (r : ι → ℝ) (z : ι → ι → ℝ) (u k : ι) :
    frToAssign r z u k = 1 ↔ r k = 1 ∧ sameBinRel z k u := by
  classical unfold frToAssign
  split_ifs with h <;> [exact iff_of_true rfl h; exact iff_of_false zero_ne_one h]

/-- Every entry of `frToAssign r z` is binary. -/
theorem frToAssign_isBinary (r : ι → ℝ) (z : ι → ι → ℝ) (u k : ι) :
    Optimization.IsBinary (frToAssign r z u k) := by
  classical unfold frToAssign; exact Optimization.isBinary_ite _

/-- Diagonal entries of `frToAssign r z` recover `r` whenever `r` is binary. -/
theorem frToAssign_diag {r : ι → ℝ} (z : ι → ι → ℝ) {k : ι}
    (hr : Optimization.IsBinary (r k)) : frToAssign r z k k = r k := by
  classical unfold frToAssign; rcases hr with h0 | h1 <;> [simp [h0]; simp [h1]]

end SameBinEquivalence

section RepresentativeExactness
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Every $\mathrm{F_R}$-feasible solution induces an equivalence relation via `sameBinRel z`. -/
theorem IsFRFeasible.equivalence_sameBinRel {w : ι → ℝ} {W : ℝ} {r : ι → ℝ} {z : ι → ι → ℝ}
    (h : IsFRFeasible w W r z) : Equivalence (sameBinRel z) := by
  have aux : ∀ {a b c : ι}, a < c → sameBinRel z a b → sameBinRel z b c → sameBinRel z a c :=
    fun {a b c} hac hab hbc ↦ by
      rcases lt_trichotomy b a with hba | rfl | hab_lt
      · have h1 := (sameBinRel_of_lt hba).mp (sameBinRel_symm hab)
        have h2 := (sameBinRel_of_lt (hba.trans hac)).mp hbc
        exact (sameBinRel_of_lt hac).mpr
          (by linarith [(h.2.1 b a c hba hac).1, (h.2.2.2.2.2 a c hac).le_one])
      · exact hbc
      · rcases lt_trichotomy b c with hbc_lt | rfl | hcb
        · have h1 := (sameBinRel_of_lt hab_lt).mp hab
          have h2 := (sameBinRel_of_lt hbc_lt).mp hbc
          exact (sameBinRel_of_lt hac).mpr
            (by linarith [(h.2.1 a b c hab_lt hbc_lt).2.1, (h.2.2.2.2.2 a c hac).le_one])
        · exact hab
        · have h1 := (sameBinRel_of_lt hab_lt).mp hab
          have h2 := (sameBinRel_of_lt hcb).mp (sameBinRel_symm hbc)
          exact (sameBinRel_of_lt hac).mpr
            (by linarith [(h.2.1 a c b hac hcb).2.2, (h.2.2.2.2.2 a c hac).le_one])
  refine ⟨sameBinRel_refl z, fun huv ↦ sameBinRel_symm huv, fun {u v q} huv hvq ↦ ?_⟩
  rcases lt_trichotomy u q with huq | rfl | hqu
  · exact aux huq huv hvq
  · exact sameBinRel_refl z u
  · exact sameBinRel_symm (aux hqu (sameBinRel_symm hvq) (sameBinRel_symm huv))

/-- For any $\mathrm{F_R}$-feasible solution, `r j = 1` iff no smaller-indexed item is co-packed
with `j`. -/
theorem IsFRFeasible.repr_eq_one_iff {w : ι → ℝ} {W : ℝ} {r : ι → ℝ} {z : ι → ι → ℝ}
    (h : IsFRFeasible w W r z) (j : ι) : r j = 1 ↔ ∀ i : ι, i < j → z i j = 0 := by
  refine ⟨fun hr i hij ↦ by linarith [h.2.2.1 i j hij, (h.2.2.2.2.2 i j hij).nonneg], fun hall ↦ ?_⟩
  have hzero : ∑ i ∈ Finset.univ.filter (· < j), z i j = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hall i (Finset.mem_filter.mp hi).2
  linarith [h.2.2.2.1 j, (h.2.2.2.2.1 j).le_one]

/-- Every item `j` has a unique representative `k` with `r k = 1` and `sameBinRel z k j`, given by
the minimum element of `j`'s `sameBinRel z`-class. -/
theorem IsFRFeasible.existsUnique_repr_sameBinRel {w : ι → ℝ} {W : ℝ} {r : ι → ℝ} {z : ι → ι → ℝ}
    (h : IsFRFeasible w W r z) (j : ι) : ∃! k : ι, r k = 1 ∧ sameBinRel z k j := by
  classical
  have heq := h.equivalence_sameBinRel
  let C : Finset ι := Finset.univ.filter (fun u : ι ↦ sameBinRel z u j)
  have hC : C.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.refl j⟩⟩
  let k := C.min' hC
  have hkj : sameBinRel z k j := (Finset.mem_filter.mp (Finset.min'_mem C hC)).2
  have hrk : r k = 1 := (h.repr_eq_one_iff k).mpr fun i hik ↦ by
    rcases h.2.2.2.2.2 i k hik with h0 | h1
    · exact h0
    · exact absurd (Finset.min'_le C i (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, heq.trans ((sameBinRel_of_lt hik).mpr h1) hkj⟩)) (not_le_of_gt hik)
  refine ⟨k, ⟨hrk, hkj⟩, fun k' ⟨hrk', hk'j⟩ ↦ le_antisymm (by_contra fun hlt ↦ ?_)
    (Finset.min'_le C k' (Finset.mem_filter.mpr ⟨Finset.mem_univ k', hk'j⟩))⟩
  have hlt' : k < k' := lt_of_not_ge hlt
  linarith [(sameBinRel_of_lt hlt').mp (heq.trans hkj (heq.symm hk'j)),
    (h.repr_eq_one_iff k').mp hrk' k hlt']

/-- Every $\mathrm{F_R}$-feasible solution `(r, z)` induces a symmetry-broken $\mathrm{F_{QP}}$
solution `frToAssign r z`. -/
theorem IsFRFeasible.isFQPSymmFeasible_frToAssign {w : ι → ℝ} {W : ℝ} {r : ι → ℝ} {z : ι → ι → ℝ}
    (h : IsFRFeasible w W r z) : IsFQPSymmFeasible w W (frToAssign r z) := by
  rw [isFQPSymmFeasible_iff]
  have hsymm1 : ∀ u k : ι, u < k → frToAssign r z u k = 0 := fun u k huk ↦ by
    rcases frToAssign_isBinary r z u k with h0 | h1
    · exact h0
    · obtain ⟨hrk, hku⟩ := (frToAssign_eq_one_iff r z u k).mp h1
      linarith [(sameBinRel_of_lt huk).mp (sameBinRel_symm hku), (h.repr_eq_one_iff k).mp hrk u huk]
  have hsymm2 : ∀ k u : ι, k < u → frToAssign r z u k ≤ frToAssign r z k k := fun k u _ ↦ by
    rw [frToAssign_diag z (h.2.2.2.2.1 k)]
    rcases frToAssign_isBinary r z u k with h0 | h1
    · rw [h0]; exact (h.2.2.2.2.1 k).nonneg
    · rw [h1, ((frToAssign_eq_one_iff r z u k).mp h1).1]
  refine ⟨fun u ↦ ?_, fun k ↦ ?_, frToAssign_isBinary r z,
    (isSymmetryBroken_iff _).mpr ⟨hsymm1, hsymm2⟩⟩
  · obtain ⟨k₀, hk₀, huniq⟩ := h.existsUnique_repr_sameBinRel u
    rw [Finset.sum_eq_single k₀]
    · exact (frToAssign_eq_one_iff r z u k₀).mpr hk₀
    · intro k _ hne; rcases frToAssign_isBinary r z u k with h0 | h1
      · exact h0
      · exact (hne (huniq k ((frToAssign_eq_one_iff r z u k).mp h1))).elim
    · exact fun hmem ↦ (hmem (Finset.mem_univ k₀)).elim
  · rcases h.2.2.2.2.1 k with hr0 | hr1
    · have hkk0 : frToAssign r z k k = 0 := by rw [frToAssign_diag z (Or.inl hr0), hr0]
      simp [symm_col_eq_zero hsymm1 hsymm2 (fun u ↦ frToAssign_isBinary r z u k) hkk0]
    · have hkk1 : frToAssign r z k k = 1 := by rw [frToAssign_diag z (Or.inr hr1), hr1]
      rw [hkk1, mul_one, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hkk1, mul_one]
      have hsub : Finset.univ.filter (k < ·) ⊆ Finset.univ.erase k := fun u hu ↦
        Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_filter.mp hu).2, Finset.mem_univ u⟩
      have herase : ∑ u ∈ Finset.univ.erase k, w u * frToAssign r z u k =
          ∑ u ∈ Finset.univ.filter (k < ·), w u * z k u := by
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hku : k < u := (Finset.mem_filter.mp hu).2; congr 1
          rcases frToAssign_isBinary r z u k with h0 | h1
          · rcases h.2.2.2.2.2 k u hku with hz0 | hz1
            · exact h0.trans hz0.symm
            · linarith [(frToAssign_eq_one_iff r z u k).mpr ⟨hr1, (sameBinRel_of_lt hku).mpr hz1⟩]
          · rw [h1, (sameBinRel_of_lt hku).mp ((frToAssign_eq_one_iff r z u k).mp h1).2]
        · intro u hu hnot
          have hnlt : ¬ k < u := fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)
          rw [hsymm1 u k (lt_of_le_of_ne (not_lt.mp hnlt) (Finset.mem_erase.mp hu).1), mul_zero]
      rw [herase]; linarith [h.1 k]

/-- The induced assignment `frToAssign r z` preserves the objective value: `fqpObj = frObj`. -/
theorem IsFRFeasible.fqpObj_frToAssign_eq_frObj {w : ι → ℝ} {W : ℝ} {r : ι → ℝ} {z : ι → ι → ℝ}
    (h : IsFRFeasible w W r z) (α : ℝ) (d : ι → ι → ℝ) :
    fqpObj α d (frToAssign r z) (fun k ↦ frToAssign r z k k) = frObj α d r z := by
  rw [fqpObj_eq_sum_pairs, frObj_def]; congr 1
  · congr 1; exact Finset.sum_congr rfl fun k _ ↦ frToAssign_diag z (h.2.2.2.2.1 k)
  · have heq := h.equivalence_sameBinRel
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    obtain ⟨k₀, ⟨hrk₀, hk₀i⟩, huniq⟩ := h.existsUnique_repr_sameBinRel i
    have hsum : ∑ k : ι, frToAssign r z i k * frToAssign r z j k = frToAssign r z j k₀ := by
      rw [Finset.sum_eq_single k₀]
      · rw [(frToAssign_eq_one_iff r z i k₀).mpr ⟨hrk₀, hk₀i⟩, one_mul]
      · intro k _ hne; rcases frToAssign_isBinary r z i k with h0 | h1
        · rw [h0, zero_mul]
        · exact (hne (huniq k ((frToAssign_eq_one_iff r z i k).mp h1))).elim
      · exact fun hmem ↦ (hmem (Finset.mem_univ k₀)).elim
    rw [hsum]; congr 1; rcases frToAssign_isBinary r z j k₀ with h0 | h1
    · rcases h.2.2.2.2.2 i j hij with hz0 | hz1
      · exact h0.trans hz0.symm
      · linarith [(frToAssign_eq_one_iff r z j k₀).mpr
          ⟨hrk₀, heq.trans hk₀i ((sameBinRel_of_lt hij).mpr hz1)⟩]
    · rw [h1, (sameBinRel_of_lt hij).mp
        (heq.trans (heq.symm hk₀i) ((frToAssign_eq_one_iff r z j k₀).mp h1).2)]

/-- Under nonnegative item weights `0 ≤ w i`, every symmetry-broken $\mathrm{F_{QP}}$ solution `x`
maps via `r j := x j j` and `z i j := ∑ k, x i k * x j k` to an $\mathrm{F_R}$-feasible pair. -/
theorem IsFQPSymmFeasible.isFRFeasible {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ}
    (h : IsFQPSymmFeasible w W x) (hw : ∀ i : ι, 0 ≤ w i) :
    IsFRFeasible w W (fun j ↦ x j j) (fun i j ↦ ∑ k : ι, x i k * x j k) := by
  have hfqp := h.isFQPFeasible
  obtain ⟨_, hcap, hbin, hsymm⟩ := (isFQPSymmFeasible_iff w W x).mp h
  obtain ⟨hsymm1, _⟩ := (isSymmetryBroken_iff x).mp hsymm
  have hco_trans : ∀ {a b c : ι}, (∑ k, x a k * x b k) = 1 → (∑ k, x b k * x c k) = 1 →
      (∑ k, x a k * x c k) = 1 := fun {a b c} hab hbc ↦ by
    obtain ⟨k₁, hak₁, hbk₁⟩ := (coPacked_eq_one_iff hfqp a b).mp hab
    obtain ⟨k₂, hbk₂, hck₂⟩ := (coPacked_eq_one_iff hfqp b c).mp hbc
    obtain ⟨_, -, huniq⟩ := existsUnique_bin_of_isFQPFeasible hfqp b
    exact (coPacked_eq_one_iff hfqp a c).mpr
      ⟨k₁, hak₁, ((huniq k₁ hbk₁).trans (huniq k₂ hbk₂).symm) ▸ hck₂⟩
  have hco_comm : ∀ a b : ι, (∑ k, x a k * x b k) = ∑ k, x b k * x a k := fun a b ↦
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  refine ⟨fun i ↦ ?_, fun i j u _ _ ↦ ?_, fun i j hij ↦ ?_, fun j ↦ ?_,
    fun j ↦ hbin j j, fun i j _ ↦ coPacked_isBinary hfqp i j⟩
  · obtain ⟨k₀, hk₀, -⟩ := existsUnique_bin_of_isFQPFeasible hfqp i
    let s : Finset ι := insert i (Finset.univ.filter (i < ·))
    have hs_eq : ∑ v ∈ s, w v * x v k₀ =
        w i + ∑ j ∈ Finset.univ.filter (i < ·), w j * ∑ k : ι, x i k * x j k := by
      rw [Finset.sum_insert (by simp), hk₀, mul_one]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [coPacked_eq_col hfqp hk₀ j]
    have hs_le := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      fun v _ _ ↦ mul_nonneg (hw v) (hbin v k₀).nonneg
    have hcap_k₀ := hcap k₀
    rw [(h.le_and_diag_eq_one_of_assign_eq_one hk₀).2, mul_one] at hcap_k₀; linarith
  · exact ⟨binary_triangle_le_one (coPacked_isBinary hfqp i j) (coPacked_isBinary hfqp i u)
        (coPacked_isBinary hfqp j u) fun h1 h2 ↦ hco_trans (hco_comm i j ▸ h1) h2,
      binary_triangle_le_one (coPacked_isBinary hfqp i j) (coPacked_isBinary hfqp j u)
        (coPacked_isBinary hfqp i u) fun h1 h2 ↦ hco_trans h1 h2,
      binary_triangle_le_one (coPacked_isBinary hfqp i u) (coPacked_isBinary hfqp j u)
        (coPacked_isBinary hfqp i j) fun h1 h2 ↦ hco_trans h1 (hco_comm j u ▸ h2)⟩
  · rcases hbin j j with h0 | h1
    · linarith [(coPacked_isBinary hfqp i j).le_one]
    · rcases coPacked_isBinary hfqp i j with hz0 | hz1
      · linarith
      · obtain ⟨k, hik, hjk⟩ := (coPacked_eq_one_iff hfqp i j).mp hz1
        obtain ⟨_, -, huniq⟩ := existsUnique_bin_of_isFQPFeasible hfqp j
        linarith [((huniq k hjk).trans (huniq j h1).symm) ▸ hik, hsymm1 i j hij]
  · obtain ⟨m, hjm, -⟩ := existsUnique_bin_of_isFQPFeasible hfqp j
    obtain ⟨hm_le, hmm⟩ := h.le_and_diag_eq_one_of_assign_eq_one hjm
    rcases lt_or_eq_of_le hm_le with hlt | rfl
    · have hzmj := (coPacked_eq_one_iff hfqp m j).mpr ⟨m, hmm, hjm⟩
      have hmem : m ∈ Finset.univ.filter (· < j) := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hlt⟩
      linarith [Finset.single_le_sum (f := fun i ↦ ∑ k : ι, x i k * x j k)
        (fun i _ ↦ (coPacked_isBinary hfqp i j).nonneg) hmem, (hbin j j).nonneg]
    · linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ.filter (· < m)) ↦
        (coPacked_isBinary hfqp i m).nonneg]

/-- Mapping a symmetry-broken assignment `x` to `(fun j ↦ x j j, fun i j ↦ ∑ k, x i k * x j k)`
preserves the objective value identically. -/
theorem frObj_of_assign (α : ℝ) (d : ι → ι → ℝ) (x : ι → ι → ℝ) :
    frObj α d (fun j ↦ x j j) (fun i j ↦ ∑ k : ι, x i k * x j k) =
      fqpObj α d x (fun k ↦ x k k) := by rw [frObj_def, fqpObj_eq_sum_pairs]

/-- Whenever `∀ i, w i ≤ W`, setting `r = 1` and `z = 0` is $\mathrm{F_R}$-feasible. -/
theorem isFRFeasible_diag {w : ι → ℝ} {W : ℝ} (hwW : ∀ i : ι, w i ≤ W) :
    IsFRFeasible w W (fun _ ↦ 1) (fun _ _ ↦ 0) :=
  ⟨fun i ↦ by simp; linarith [hwW i], fun _ _ _ _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num,
    fun _ ↦ by simp, fun _ ↦ Optimization.isBinary_one, fun _ _ _ ↦ Optimization.isBinary_zero⟩

/-- Under `0 < w i` and `0 ≤ α`, the Representative Formulation $\mathrm{F_R}$ has the exact same
optimal objective value as $\mathrm{F_{QP}}$. -/
theorem frOptVal_eq_fqpOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (hw : ∀ i : ι, 0 < w i) (hα : 0 ≤ α) : frOptVal α w W d = fqpOptVal α w W d := by
  have hsub : frFeasibleObjSet α w W d ⊆ fqpFeasibleObjSet α w W d := fun _ ⟨r, z, hfr, hval⟩ ↦
    (mem_fqpFeasibleObjSet_iff α w W d _).mpr ⟨frToAssign r z, fun k ↦ frToAssign r z k k,
      hfr.isFQPSymmFeasible_frToAssign.isFQPFeasible,
      (hfr.fqpObj_frToAssign_eq_frObj α d).trans hval⟩
  classical
  by_cases hfeas : ∃ x : ι → ι → ℝ, ∃ y : ι → ℝ, IsFQPFeasible w W x y
  · obtain ⟨x, y, hopt, hval⟩ := exists_isFQPOptimal α w W d hfeas
    let x' := canonicalSymmAssign x
    have hfr := (isFQPSymmFeasible_canonicalSymmAssign hw hopt.1).isFRFeasible
      fun i ↦ le_of_lt (hw i)
    have hv'_mem : fqpObj α d x' (fun k ↦ x' k k) ∈ frFeasibleObjSet α w W d :=
      ⟨_, _, hfr, frObj_of_assign α d x'⟩
    have hv'_le := (fqpObj_canonicalSymmAssign_le d hw hα hopt.1).trans (le_of_eq hval)
    refine le_antisymm ((csInf_le (bddBelow_frFeasibleObjSet α w W d) hv'_mem).trans hv'_le) ?_
    rw [fqpOptVal_def]; exact csInf_le_csInf (bddBelow_fqpFeasibleObjSet α w W d) ⟨_, hv'_mem⟩ hsub
  · have hemp1 : fqpFeasibleObjSet α w W d = ∅ := Set.eq_empty_of_forall_notMem fun _ hmem ↦
      let ⟨x, y, hxy, _⟩ := (mem_fqpFeasibleObjSet_iff α w W d _).mp hmem; hfeas ⟨x, y, hxy⟩
    rw [frOptVal_def, fqpOptVal_def, hemp1, Set.eq_empty_of_subset hsub hemp1]

/-- Whenever `∀ i, w i ≤ W`, `frLPOptVal α w W d ≤ frOptVal α w W d`. -/
theorem frLPOptVal_le_frOptVal (α : ℝ) {w : ι → ℝ} {W : ℝ} (d : ι → ι → ℝ)
    (hwW : ∀ i : ι, w i ≤ W) : frLPOptVal α w W d ≤ frOptVal α w W d :=
  csInf_le_csInf (bddBelow_frLPFeasibleObjSet α w W d) ⟨_, _, _, isFRFeasible_diag hwW, rfl⟩
    fun _ ⟨r, z, hfr, hval⟩ ↦ ⟨r, z, hfr.isFRLPFeasible, hval⟩

end RepresentativeExactness

/-! ### Extended Representative formulation $\mathrm{F_{ER}}$ and variable correspondence -/

section ExtendedRepresentative
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Representative quadratic identity: in any $\mathrm{F_R}$-feasible solution, every item `j` is
either its own bin's representative (`r j = 1`) or co-packed with a unique smaller representative
`i < j` (`r i * z i j = 1`). -/
theorem IsFRFeasible.repr_add_sum_mul_eq_one {w : ι → ℝ} {W : ℝ} {r : ι → ℝ} {z : ι → ι → ℝ}
    (h : IsFRFeasible w W r z) (j : ι) :
    r j + ∑ i ∈ Finset.univ.filter (· < j), r i * z i j = 1 := by
  obtain ⟨k, ⟨hrk, hkj⟩, huniq⟩ := h.existsUnique_repr_sameBinRel j
  have hk_le_j : k ≤ j := by_contra fun hlt ↦ by
    have hjk : j < k := lt_of_not_ge hlt
    linarith [(sameBinRel_of_lt hjk).mp (sameBinRel_symm hkj), (h.repr_eq_one_iff k).mp hrk j hjk]
  rcases lt_or_eq_of_le hk_le_j with hkj_lt | rfl
  · have hz_kj : z k j = 1 := (sameBinRel_of_lt hkj_lt).mp hkj
    have hrj : r j = 0 := by linarith [h.2.2.1 k j hkj_lt, (h.2.2.2.2.1 j).nonneg]
    rw [hrj, zero_add, Finset.sum_eq_single k]
    · rw [hrk, hz_kj, mul_one]
    · intro i hi hne; have hij : i < j := (Finset.mem_filter.mp hi).2
      rcases (h.2.2.2.2.1 i).mul (h.2.2.2.2.2 i j hij) with h0 | h1
      · exact h0
      · obtain ⟨hri, hzij⟩ := ((h.2.2.2.2.1 i).mul_eq_one_iff (h.2.2.2.2.2 i j hij)).mp h1
        exact (hne (huniq i ⟨hri, (sameBinRel_of_lt hij).mpr hzij⟩)).elim
    · exact fun hnot ↦ (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkj_lt⟩)).elim
  · rw [hrk, Finset.sum_eq_zero fun i hi ↦ by
      rw [(h.repr_eq_one_iff k).mp hrk i (Finset.mem_filter.mp hi).2, mul_zero], add_zero]

/-- Feasibility predicate for the Extended Representative Formulation $\mathrm{F_{ER}}$. -/
def IsFERFeasible (w : ι → ℝ) (W : ℝ) (r : ι → ℝ) (z zHat : ι → ι → ℝ) : Prop :=
  IsFRFeasible w W r z ∧ (∀ j : ι, r j + ∑ i ∈ Finset.univ.filter (· < j), zHat i j = 1) ∧
  (∀ i j : ι, i < j → zHat i j ≤ r i) ∧ (∀ i j : ι, i < j → zHat i j ≤ z i j) ∧
  (∀ i j : ι, i < j → r i + z i j - zHat i j ≤ 1) ∧ (∀ i j : ι, i < j → 0 ≤ zHat i j ∧ zHat i j ≤ 1)

/-- Definitional unfolding of `IsFERFeasible`. -/
theorem isFERFeasible_def (w : ι → ℝ) (W : ℝ) (r : ι → ℝ) (z zHat : ι → ι → ℝ) :
    IsFERFeasible w W r z zHat =
      (IsFRFeasible w W r z ∧ (∀ j : ι, r j + ∑ i ∈ Finset.univ.filter (· < j), zHat i j = 1) ∧
       (∀ i j : ι, i < j → zHat i j ≤ r i) ∧ (∀ i j : ι, i < j → zHat i j ≤ z i j) ∧
       (∀ i j : ι, i < j → r i + z i j - zHat i j ≤ 1) ∧
       (∀ i j : ι, i < j → 0 ≤ zHat i j ∧ zHat i j ≤ 1)) := rfl

/-- Equivalence characterization of `IsFERFeasible`. -/
@[simp, grind =]
theorem isFERFeasible_iff (w : ι → ℝ) (W : ℝ) (r : ι → ℝ) (z zHat : ι → ι → ℝ) :
    IsFERFeasible w W r z zHat ↔
      IsFRFeasible w W r z ∧ (∀ j : ι, r j + ∑ i ∈ Finset.univ.filter (· < j), zHat i j = 1) ∧
      (∀ i j : ι, i < j → zHat i j ≤ r i) ∧ (∀ i j : ι, i < j → zHat i j ≤ z i j) ∧
      (∀ i j : ι, i < j → r i + z i j - zHat i j ≤ 1) ∧
      (∀ i j : ι, i < j → 0 ≤ zHat i j ∧ zHat i j ≤ 1) := Iff.rfl

/-- Every $\mathrm{F_{ER}}$-feasible triple forces `zHat i j = r i * z i j` and binary `zHat i j`
for all `i < j`. -/
theorem IsFERFeasible.zHat_eq_mul_and_isBinary {w : ι → ℝ} {W : ℝ} {r : ι → ℝ}
    {z zHat : ι → ι → ℝ} (h : IsFERFeasible w W r z zHat) {i j : ι} (hij : i < j) :
    zHat i j = r i * z i j ∧ Optimization.IsBinary (zHat i j) :=
  ffgw_aux_eq_mul_of_isBinary (h.1.2.2.2.2.1 i) (h.1.2.2.2.2.2 i j hij)
    (h.2.2.1 i j hij) (h.2.2.2.1 i j hij) (h.2.2.2.2.1 i j hij) (h.2.2.2.2.2 i j hij).1

/-- Lifting `(r, z)` via `zHat i j := r i * z i j` yields an $\mathrm{F_{ER}}$-feasible triple. -/
theorem IsFRFeasible.isFERFeasible_mul {w : ι → ℝ} {W : ℝ} {r : ι → ℝ} {z : ι → ι → ℝ}
    (h : IsFRFeasible w W r z) : IsFERFeasible w W r z (fun i j ↦ r i * z i j) := by
  refine ⟨h, h.repr_add_sum_mul_eq_one,
    fun i j hij ↦ mul_le_of_le_one_right (h.2.2.2.2.1 i).nonneg (h.2.2.2.2.2 i j hij).le_one,
    fun i j hij ↦ mul_le_of_le_one_left (h.2.2.2.2.2 i j hij).nonneg (h.2.2.2.2.1 i).le_one,
    fun i j hij ↦ ?_, fun i j hij ↦ ⟨((h.2.2.2.2.1 i).mul (h.2.2.2.2.2 i j hij)).nonneg,
      ((h.2.2.2.2.1 i).mul (h.2.2.2.2.2 i j hij)).le_one⟩⟩
  rcases h.2.2.2.2.1 i with hi | hi <;> rcases h.2.2.2.2.2 i j hij with hj | hj <;> simp [hi, hj]

private theorem IsFERFeasible.congr_zHat {w : ι → ℝ} {W : ℝ} {r : ι → ℝ}
    {z zHat₁ zHat₂ : ι → ι → ℝ} (h : IsFERFeasible w W r z zHat₁)
    (heq : ∀ i j : ι, i < j → zHat₁ i j = zHat₂ i j) : IsFERFeasible w W r z zHat₂ :=
  ⟨h.1, fun j ↦ by rw [← h.2.1 j]; congr 1; exact Finset.sum_congr rfl fun i hi ↦
      (heq i j (Finset.mem_filter.mp hi).2).symm,
    fun i j hij ↦ heq i j hij ▸ h.2.2.1 i j hij, fun i j hij ↦ heq i j hij ▸ h.2.2.2.1 i j hij,
    fun i j hij ↦ heq i j hij ▸ h.2.2.2.2.1 i j hij,
    fun i j hij ↦ heq i j hij ▸ h.2.2.2.2.2 i j hij⟩

/-- Global optimality predicate for $\mathrm{F_{ER}}$. -/
def IsFEROptimal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (r : ι → ℝ) (z zHat : ι → ι → ℝ) : Prop :=
  IsFERFeasible w W r z zHat ∧
    ∀ r' z' zHat', IsFERFeasible w W r' z' zHat' → frObj α d r z ≤ frObj α d r' z'

/-- Set of objective values attained by feasible solutions of $\mathrm{F_{ER}}$. -/
def ferFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ r z zHat, IsFERFeasible w W r z zHat ∧ frObj α d r z = v}

/-- Membership characterization for `ferFeasibleObjSet`. -/
@[simp, grind =]
theorem mem_ferFeasibleObjSet_iff (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) (v : ℝ) :
    v ∈ ferFeasibleObjSet α w W d ↔
      ∃ r z zHat, IsFERFeasible w W r z zHat ∧ frObj α d r z = v := Iff.rfl

/-- Optimal objective value of $\mathrm{F_{ER}}$. -/
noncomputable def ferOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sInf (ferFeasibleObjSet α w W d)

/-- Definitional unfolding of `ferOptVal`. -/
theorem ferOptVal_def (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    ferOptVal α w W d = sInf (ferFeasibleObjSet α w W d) := rfl

/-- Exactness between $\mathrm{F_R}$ and $\mathrm{F_{ER}}$: `(r, z)` is $\mathrm{F_R}$-optimal iff
its product lift `(r, z, fun i j ↦ r i * z i j)` is $\mathrm{F_{ER}}$-optimal. -/
theorem isFROptimal_iff_isFEROptimal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (r : ι → ℝ) (z : ι → ι → ℝ) :
    IsFROptimal α w W d r z ↔ IsFEROptimal α w W d r z (fun i j ↦ r i * z i j) :=
  ⟨fun ⟨hf, ho⟩ ↦ ⟨hf.isFERFeasible_mul, fun r' z' _ hf' ↦ ho r' z' hf'.1⟩,
   fun ⟨hf, ho⟩ ↦ ⟨hf.1, fun r' z' hf' ↦ ho r' z' _ hf'.isFERFeasible_mul⟩⟩

/-- The optimal objective values of $\mathrm{F_{ER}}$ and $\mathrm{F_R}$ coincide. -/
theorem ferOptVal_eq_frOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    ferOptVal α w W d = frOptVal α w W d := by
  have heq : ferFeasibleObjSet α w W d = frFeasibleObjSet α w W d :=
    Set.ext fun _ ↦ ⟨fun ⟨r, z, _, hfer, hv⟩ ↦ ⟨r, z, hfer.1, hv⟩,
      fun ⟨r, z, hfr, hv⟩ ↦ ⟨r, z, _, hfr.isFERFeasible_mul, hv⟩⟩
  rw [ferOptVal_def, frOptVal_def, heq]

/-- Under `0 < w i` and `0 ≤ α`, `ferOptVal α w W d = fqpOptVal α w W d`. -/
theorem ferOptVal_eq_fqpOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (hw : ∀ i : ι, 0 < w i) (hα : 0 ≤ α) : ferOptVal α w W d = fqpOptVal α w W d := by
  rw [ferOptVal_eq_frOptVal, frOptVal_eq_fqpOptVal α w W d hw hα]

/-- Continuous LP relaxation feasibility predicate for $\mathrm{F_{ER}}$. -/
def IsFERLPFeasible (w : ι → ℝ) (W : ℝ) (r : ι → ℝ) (z zHat : ι → ι → ℝ) : Prop :=
  IsFRLPFeasible w W r z ∧ (∀ j : ι, r j + ∑ i ∈ Finset.univ.filter (· < j), zHat i j = 1) ∧
  (∀ i j : ι, i < j → zHat i j ≤ r i) ∧ (∀ i j : ι, i < j → zHat i j ≤ z i j) ∧
  (∀ i j : ι, i < j → r i + z i j - zHat i j ≤ 1) ∧
  (∀ i j : ι, i < j → 0 ≤ zHat i j ∧ zHat i j ≤ 1)

/-- Equivalence characterization of `IsFERLPFeasible`. -/
@[simp, grind =]
theorem isFERLPFeasible_iff (w : ι → ℝ) (W : ℝ) (r : ι → ℝ) (z zHat : ι → ι → ℝ) :
    IsFERLPFeasible w W r z zHat ↔
      IsFRLPFeasible w W r z ∧ (∀ j : ι, r j + ∑ i ∈ Finset.univ.filter (· < j), zHat i j = 1) ∧
      (∀ i j : ι, i < j → zHat i j ≤ r i) ∧ (∀ i j : ι, i < j → zHat i j ≤ z i j) ∧
      (∀ i j : ι, i < j → r i + z i j - zHat i j ≤ 1) ∧
      (∀ i j : ι, i < j → 0 ≤ zHat i j ∧ zHat i j ≤ 1) := Iff.rfl

/-- Every integer-feasible $\mathrm{F_{ER}}$ triple satisfies `IsFERLPFeasible`. -/
theorem IsFERFeasible.isFERLPFeasible {w : ι → ℝ} {W : ℝ} {r : ι → ℝ} {z zHat : ι → ι → ℝ}
    (h : IsFERFeasible w W r z zHat) : IsFERLPFeasible w W r z zHat :=
  ⟨h.1.isFRLPFeasible, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Set of objective values attained by the continuous relaxation of $\mathrm{F_{ER}}$. -/
def ferLPFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ r z zHat, IsFERLPFeasible w W r z zHat ∧ frObj α d r z = v}

/-- Membership characterization for `ferLPFeasibleObjSet`. -/
@[simp, grind =]
theorem mem_ferLPFeasibleObjSet_iff (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) (v : ℝ) :
    v ∈ ferLPFeasibleObjSet α w W d ↔
      ∃ r z zHat, IsFERLPFeasible w W r z zHat ∧ frObj α d r z = v := Iff.rfl

/-- Optimal objective value of the continuous relaxation of $\mathrm{F_{ER}}$. -/
noncomputable def ferLPOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sInf (ferLPFeasibleObjSet α w W d)

/-- Definitional unfolding of `ferLPOptVal`. -/
theorem ferLPOptVal_def (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    ferLPOptVal α w W d = sInf (ferLPFeasibleObjSet α w W d) := rfl

/-- `ferLPFeasibleObjSet` is bounded below. -/
theorem bddBelow_ferLPFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    BddBelow (ferLPFeasibleObjSet α w W d) := by
  refine (bddBelow_frLPFeasibleObjSet α w W d).mono ?_
  rintro _ ⟨r, z, _, hlp, hval⟩; exact ⟨r, z, hlp.1, hval⟩

/-- Whenever `∀ i, w i ≤ W`, `frLPOptVal α w W d ≤ ferLPOptVal α w W d`. -/
theorem frLPOptVal_le_ferLPOptVal (α : ℝ) {w : ι → ℝ} {W : ℝ} (d : ι → ι → ℝ)
    (hwW : ∀ i : ι, w i ≤ W) : frLPOptVal α w W d ≤ ferLPOptVal α w W d :=
  csInf_le_csInf (bddBelow_frLPFeasibleObjSet α w W d)
    ⟨_, _, _, _, (isFRFeasible_diag hwW).isFERFeasible_mul.isFERLPFeasible, rfl⟩
    fun _ ⟨r, z, _, hlp, hval⟩ ↦ ⟨r, z, hlp.1, hval⟩

/-- Whenever `∀ i, w i ≤ W`, `ferLPOptVal α w W d ≤ frOptVal α w W d`. -/
theorem ferLPOptVal_le_frOptVal (α : ℝ) {w : ι → ℝ} {W : ℝ} (d : ι → ι → ℝ)
    (hwW : ∀ i : ι, w i ≤ W) : ferLPOptVal α w W d ≤ frOptVal α w W d := by
  rw [← ferOptVal_eq_frOptVal]
  exact csInf_le_csInf (bddBelow_ferLPFeasibleObjSet α w W d)
    ⟨_, _, _, _, (isFRFeasible_diag hwW).isFERFeasible_mul, rfl⟩
    fun _ ⟨r, z, zHat, hfer, hval⟩ ↦ ⟨r, z, zHat, hfer.isFERLPFeasible, hval⟩

/-- Variable-role identity on symmetry-broken assignments: `x i i * x j i = x j i`. -/
theorem IsFQPSymmFeasible.diag_mul_assign_eq {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ}
    (h : IsFQPSymmFeasible w W x) (i j : ι) : x i i * x j i = x j i := by
  rcases ((isFQPSymmFeasible_iff w W x).mp h).2.2.1 j i with h0 | h1
  · rw [h0, mul_zero]
  · rw [(h.le_and_diag_eq_one_of_assign_eq_one h1).2, one_mul]

/-- Variable-role identity linking `r_i z_{ij}` and `x_i^i x_j^i`: for any symmetry-broken
$\mathrm{F_{QP}}$-feasible assignment `x`, `x i i * (∑ k, x i k * x j k) = x i i * x j i`. -/
theorem IsFQPSymmFeasible.diag_mul_sum_eq {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ}
    (h : IsFQPSymmFeasible w W x) (i j : ι) :
    x i i * (∑ k : ι, x i k * x j k) = x i i * x j i := by
  rcases ((isFQPSymmFeasible_iff w W x).mp h).2.2.1 i i with h0 | h1
  · rw [h0, zero_mul, zero_mul]
  · rw [coPacked_eq_col h.isFQPFeasible h1 j]

/-- Explicit correspondence from symmetry-broken $\mathrm{F_{QP}}$ solutions to $\mathrm{F_{ER}}$:
under `0 ≤ w i`, setting `r j := x j j`, `z i j := ∑ k, x i k * x j k`, and
`zHat i j := x i i * x j i` satisfies `IsFERFeasible`. -/
theorem IsFQPSymmFeasible.isFERFeasible {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ}
    (h : IsFQPSymmFeasible w W x) (hw : ∀ i : ι, 0 ≤ w i) :
    IsFERFeasible w W (fun j ↦ x j j) (fun i j ↦ ∑ k : ι, x i k * x j k)
      (fun i j ↦ x i i * x j i) :=
  (h.isFRFeasible hw).isFERFeasible_mul.congr_zHat fun i j _ ↦ h.diag_mul_sum_eq i j

/-- Equivalent variable-role correspondence using `zHat i j := x j i` directly (`i < j`). -/
theorem IsFQPSymmFeasible.isFERFeasible_assign {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ}
    (h : IsFQPSymmFeasible w W x) (hw : ∀ i : ι, 0 ≤ w i) :
    IsFERFeasible w W (fun j ↦ x j j) (fun i j ↦ ∑ k : ι, x i k * x j k) (fun i j ↦ x j i) :=
  (h.isFERFeasible hw).congr_zHat fun i j _ ↦ h.diag_mul_assign_eq i j

end ExtendedRepresentative

/-! ### Strict continuous relaxation tightening witness (`frLPOptVal < ferLPOptVal`) on `Fin 3` -/

section FERBenchFin3

/-- Positive item weights `(2, 2, 2)` on `Fin 3` for the $\mathrm{F_{ER}}$ tightening witness. -/
def ferBenchWeight (_i : Fin 3) : ℝ := 2

/-- Bin capacity `W = 5` on `Fin 3` allowing at most two items per bin. -/
def ferBenchCap : ℝ := 5

/-- Bin usage cost `α = 4`. -/
def ferBenchAlpha : ℝ := 4

/-- Mixed-sign dissimilarity matrix on `Fin 3`: `d 0 1 = -1`, `d 0 2 = 2`, `d 1 2 = 2`. -/
def ferBenchDissim (i j : Fin 3) : ℝ :=
  if i = 0 ∧ j = 1 then -1 else if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) then 2 else 0

/-- Fractional `LP(F_R)` representative vector `r = (1, 0, 0)` on `Fin 3`. -/
def ferBenchFracRepr (j : Fin 3) : ℝ := if j = 0 then 1 else 0

/-- Fractional `LP(F_R)` pair vector setting `z 0 1 = 1` and `z 0 2 = z 1 2 = 1 / 2`. -/
noncomputable def ferBenchFracPair (i j : Fin 3) : ℝ :=
  if i = 0 ∧ j = 1 then 1 else if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) then 1 / 2 else 0

private theorem ferBench_sum_fin3 (f : Fin 3 → ℝ) : ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem ferBench_sum_gt (i : Fin 3) (f : Fin 3 → ℝ) :
    ∑ j ∈ Finset.univ.filter (i < ·), f j =
      if i = 0 then f 1 + f 2 else if i = 1 then f 2 else 0 := by
  rw [Finset.sum_filter, ferBench_sum_fin3]; fin_cases i <;> simp

private theorem ferBench_sum_lt (j : Fin 3) (f : Fin 3 → ℝ) :
    ∑ i ∈ Finset.univ.filter (· < j), f i =
      if j = 0 then 0 else if j = 1 then f 0 else f 0 + f 1 := by
  rw [Finset.sum_filter, ferBench_sum_fin3]; fin_cases j <;> simp

/-- `(ferBenchFracRepr, ferBenchFracPair)` is `LP(F_R)`-feasible with objective value `5` and
admits no lifting `zHat` satisfying `IsFERLPFeasible`. -/
theorem ferBenchFrac_isFRLPFeasible_and_cut_off :
    IsFRLPFeasible ferBenchWeight ferBenchCap ferBenchFracRepr ferBenchFracPair ∧
    frObj ferBenchAlpha ferBenchDissim ferBenchFracRepr ferBenchFracPair = 5 ∧
    ¬ ∃ zHat : Fin 3 → Fin 3 → ℝ,
        IsFERLPFeasible ferBenchWeight ferBenchCap ferBenchFracRepr ferBenchFracPair zHat := by
  refine ⟨⟨fun i ↦ by rw [ferBench_sum_gt]; fin_cases i <;>
        norm_num [ferBenchWeight, ferBenchCap, ferBenchFracPair],
      fun i j k hij hjk ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [ferBenchFracPair]; norm_num,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
        simp_all [ferBenchFracRepr, ferBenchFracPair] <;> norm_num,
      fun j ↦ by rw [ferBench_sum_lt]; fin_cases j <;>
        norm_num [ferBenchFracRepr, ferBenchFracPair],
      fun j ↦ by fin_cases j <;> norm_num [ferBenchFracRepr],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
        simp_all [ferBenchFracPair] <;> norm_num⟩, ?_, ?_⟩
  · rw [frObj_def, ferBench_sum_fin3, ferBench_sum_fin3]; simp only [ferBench_sum_gt]
    norm_num [ferBenchAlpha, ferBenchDissim, ferBenchFracRepr, ferBenchFracPair]
  · rintro ⟨zHat, hfer⟩
    have her2 := hfer.2.1 2; rw [ferBench_sum_lt] at her2
    have hl02 := hfer.2.2.2.1 0 2 (by decide); have hl12 := hfer.2.2.1 1 2 (by decide)
    norm_num [ferBenchFracRepr, ferBenchFracPair] at her2 hl02 hl12; linarith

/-- Every `LP(F_{ER})`-feasible solution on the `Fin 3` witness has objective at least `11 / 2`. -/
theorem eleven_halves_le_frObj_of_ferBench_isFERLPFeasible
    {r : Fin 3 → ℝ} {z zHat : Fin 3 → Fin 3 → ℝ}
    (h : IsFERLPFeasible ferBenchWeight ferBenchCap r z zHat) :
    11 / 2 ≤ frObj ferBenchAlpha ferBenchDissim r z := by
  have her0 := h.2.1 0; rw [ferBench_sum_lt] at her0; norm_num at her0
  have her2 := h.2.1 2; rw [ferBench_sum_lt] at her2; norm_num at her2
  have hcap0 := h.1.1 0; rw [ferBench_sum_gt] at hcap0
  norm_num [ferBenchWeight, ferBenchCap] at hcap0
  have hobj : frObj ferBenchAlpha ferBenchDissim r z =
      4 * (r 0 + r 1 + r 2) + (-z 0 1 + 2 * z 0 2 + 2 * z 1 2) := by
    rw [frObj_def, ferBench_sum_fin3, ferBench_sum_fin3]; simp only [ferBench_sum_gt]
    norm_num [ferBenchAlpha, ferBenchDissim]
  rw [hobj]
  linarith [h.2.2.2.1 0 2 (by decide), h.2.2.1 1 2 (by decide),
    (h.1.2.2.2.2.1 1).1, (h.1.2.2.2.2.1 2).1, (h.1.2.2.2.2.2 1 2 (by decide)).1]

/-- Strict relaxation strengthening: on `(ferBenchWeight, ferBenchCap, ferBenchAlpha,
ferBenchDissim)`, `frLPOptVal < ferLPOptVal`. -/
theorem ferBench_frLPOptVal_lt_ferLPOptVal :
    frLPOptVal ferBenchAlpha ferBenchWeight ferBenchCap ferBenchDissim <
      ferLPOptVal ferBenchAlpha ferBenchWeight ferBenchCap ferBenchDissim := by
  obtain ⟨hlp, hval, -⟩ := ferBenchFrac_isFRLPFeasible_and_cut_off
  have hfr_le : frLPOptVal ferBenchAlpha ferBenchWeight ferBenchCap ferBenchDissim ≤ 5 :=
    csInf_le (bddBelow_frLPFeasibleObjSet _ _ _ _) ⟨_, _, hlp, hval⟩
  have hwW : ∀ i : Fin 3, ferBenchWeight i ≤ ferBenchCap := fun _ ↦ by
    norm_num [ferBenchWeight, ferBenchCap]
  have hfer_ge : 11 / 2 ≤ ferLPOptVal ferBenchAlpha ferBenchWeight ferBenchCap ferBenchDissim :=
    le_csInf ⟨_, _, _, _, (isFRFeasible_diag hwW).isFERFeasible_mul.isFERLPFeasible, rfl⟩
      fun _ ⟨_, _, _, hfer, hv⟩ ↦ hv ▸ eleven_halves_le_frObj_of_ferBench_isFERLPFeasible hfer
  linarith

end FERBenchFin3

/-! ### Set-Partitioning formulation $\mathrm{F_{SP}}$ and set-covering equivalence -/

section PatternPrimitives

/-- A subset of items `P : Finset ι` is a feasible pattern if its total weight is at most `W`. -/
def IsFeasiblePattern {ι : Type*} (w : ι → ℝ) (W : ℝ) (P : Finset ι) : Prop := ∑ i ∈ P, w i ≤ W

/-- Definitional unfolding of `IsFeasiblePattern`. -/
theorem isFeasiblePattern_def {ι : Type*} (w : ι → ℝ) (W : ℝ) (P : Finset ι) :
    IsFeasiblePattern w W P = (∑ i ∈ P, w i ≤ W) := rfl

/-- Equivalence characterization of `IsFeasiblePattern`. -/
@[simp, grind =]
theorem isFeasiblePattern_iff {ι : Type*} (w : ι → ℝ) (W : ℝ) (P : Finset ι) :
    IsFeasiblePattern w W P ↔ ∑ i ∈ P, w i ≤ W := Iff.rfl

/-- Under nonnegative weights, pattern feasibility is downward closed under subset inclusion. -/
theorem IsFeasiblePattern.subset {ι : Type*} {w : ι → ℝ} {W : ℝ} {P Q : Finset ι}
    (hw : ∀ i : ι, 0 ≤ w i) (hQ : IsFeasiblePattern w W Q) (hsub : P ⊆ Q) :
    IsFeasiblePattern w W P :=
  (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hw i).trans hQ

/-- Finite set `𝒫` of all feasible item patterns `P ⊆ N` with `∑ i ∈ P, w i ≤ W`. -/
noncomputable def feasiblePatterns {ι : Type*} [Fintype ι] (w : ι → ℝ) (W : ℝ) :
    Finset (Finset ι) := by
  classical exact Finset.univ.filter (fun P : Finset ι ↦ ∑ i ∈ P, w i ≤ W)

/-- Membership characterization for `feasiblePatterns`. -/
@[simp, grind =]
theorem mem_feasiblePatterns_iff {ι : Type*} [Fintype ι] {w : ι → ℝ} {W : ℝ} {P : Finset ι} :
    P ∈ feasiblePatterns w W ↔ ∑ i ∈ P, w i ≤ W := by classical simp [feasiblePatterns]

/-- Finite set of all nonempty feasible patterns `P ∈ feasiblePatterns w W`. -/
noncomputable def nonemptyPatterns {ι : Type*} [Fintype ι] (w : ι → ℝ) (W : ℝ) :
    Finset (Finset ι) := by classical exact (feasiblePatterns w W).filter Finset.Nonempty

/-- Membership characterization for `nonemptyPatterns`. -/
@[simp, grind =]
theorem mem_nonemptyPatterns_iff {ι : Type*} [Fintype ι] {w : ι → ℝ} {W : ℝ} {P : Finset ι} :
    P ∈ nonemptyPatterns w W ↔ P.Nonempty ∧ ∑ i ∈ P, w i ≤ W := by
  classical simp [nonemptyPatterns, and_comm]

/-- Every nonempty feasible pattern belongs to `feasiblePatterns w W`. -/
theorem nonemptyPatterns_subset_feasiblePatterns {ι : Type*} [Fintype ι] (w : ι → ℝ) (W : ℝ) :
    nonemptyPatterns w W ⊆ feasiblePatterns w W := fun _ hP ↦
  mem_feasiblePatterns_iff.mpr (mem_nonemptyPatterns_iff.mp hP).2

/-- Cost `c_P = α + ∑_{i ∈ P} ∑_{j ∈ P : i < j} d_{ij}` of selecting pattern `P`. -/
def patternCost {ι : Type*} [LinearOrder ι] (α : ℝ) (d : ι → ι → ℝ) (P : Finset ι) : ℝ :=
  α + ∑ i ∈ P, ∑ j ∈ P.filter (i < ·), d i j

/-- Definitional unfolding of `patternCost`. -/
theorem patternCost_def {ι : Type*} [LinearOrder ι] (α : ℝ) (d : ι → ι → ℝ) (P : Finset ι) :
    patternCost α d P = α + ∑ i ∈ P, ∑ j ∈ P.filter (i < ·), d i j := rfl

/-- The cost of the empty pattern equals `α`. -/
@[simp, grind =]
theorem patternCost_empty {ι : Type*} [LinearOrder ι] (α : ℝ) (d : ι → ι → ℝ) :
    patternCost α d (∅ : Finset ι) = α := by simp [patternCost_def]

/-- The cost of a singleton pattern `{i}` equals `α`. -/
@[simp, grind =]
theorem patternCost_singleton {ι : Type*} [LinearOrder ι] (α : ℝ) (d : ι → ι → ℝ) (i : ι) :
    patternCost α d ({i} : Finset ι) = α := by
  rw [patternCost_def, Finset.sum_singleton]
  have hemp : ({i} : Finset ι).filter (i < ·) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
      not_and]; rintro rfl; exact lt_irrefl _
  rw [hemp, Finset.sum_empty, add_zero]

/-- Under nonnegative dissimilarities `0 ≤ d i j` (`i < j`), `patternCost` is monotone wrt `⊆`. -/
theorem patternCost_mono {ι : Type*} [LinearOrder ι] {α : ℝ} {d : ι → ι → ℝ} {P Q : Finset ι}
    (hd : ∀ i j : ι, i < j → 0 ≤ d i j) (hsub : P ⊆ Q) :
    patternCost α d P ≤ patternCost α d Q := by
  rw [patternCost_def, patternCost_def]
  refine add_le_add_right ((Finset.sum_le_sum fun i _ ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
      Finset.sum_nonneg fun j hj ↦ hd i j (Finset.mem_filter.mp hj).2)) α
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
    fun j hj _ ↦ hd i j (Finset.mem_filter.mp hj).2

/-- When `0 ≤ α` and `0 ≤ d i j` (`i < j`), every pattern has nonnegative cost. -/
theorem patternCost_nonneg {ι : Type*} [LinearOrder ι] {α : ℝ} {d : ι → ι → ℝ} (P : Finset ι)
    (hα : 0 ≤ α) (hd : ∀ i j : ι, i < j → 0 ≤ d i j) : 0 ≤ patternCost α d P :=
  calc 0 ≤ α := hα
    _ = patternCost α d ∅ := (patternCost_empty α d).symm
    _ ≤ patternCost α d P := patternCost_mono hd (Finset.empty_subset P)

end PatternPrimitives

section SetPartitioningFeasibility
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Feasibility predicate for the Set-Partitioning Formulation $\mathrm{F_{SP}}$: every item lies in
exactly one selected feasible pattern, and pattern selection variables are binary on
`feasiblePatterns w W`. -/
def IsFSPFeasible (w : ι → ℝ) (W : ℝ) (lam : Finset ι → ℝ) : Prop :=
  (∀ i : ι, ∑ P ∈ (feasiblePatterns w W).filter (i ∈ ·), lam P = 1) ∧
  (∀ P ∈ feasiblePatterns w W, Optimization.IsBinary (lam P))

/-- Definitional unfolding of `IsFSPFeasible`. -/
theorem isFSPFeasible_def (w : ι → ℝ) (W : ℝ) (lam : Finset ι → ℝ) :
    IsFSPFeasible w W lam =
      ((∀ i : ι, ∑ P ∈ (feasiblePatterns w W).filter (i ∈ ·), lam P = 1) ∧
       (∀ P ∈ feasiblePatterns w W, Optimization.IsBinary (lam P))) := rfl

/-- Equivalence characterization of `IsFSPFeasible`. -/
@[simp, grind =]
theorem isFSPFeasible_iff (w : ι → ℝ) (W : ℝ) (lam : Finset ι → ℝ) :
    IsFSPFeasible w W lam ↔
      (∀ i : ι, ∑ P ∈ (feasiblePatterns w W).filter (i ∈ ·), lam P = 1) ∧
      (∀ P ∈ feasiblePatterns w W, Optimization.IsBinary (lam P)) := Iff.rfl

/-- Every $\mathrm{F_{SP}}$-feasible solution selects, for each item `i`, a unique feasible pattern
`P` containing `i`. -/
theorem IsFSPFeasible.existsUnique_pattern {w : ι → ℝ} {W : ℝ} {lam : Finset ι → ℝ}
    (h : IsFSPFeasible w W lam) (i : ι) :
    ∃! P : Finset ι, P ∈ feasiblePatterns w W ∧ i ∈ P ∧ lam P = 1 := by
  obtain ⟨P, ⟨hP_mem, hlam1⟩, huniq⟩ := existsUnique_mem_of_sum_binary_eq_one
    ((feasiblePatterns w W).filter (i ∈ ·))
    (fun Q hQ ↦ h.2 Q (Finset.mem_filter.mp hQ).1) (h.1 i)
  obtain ⟨hP_feas, hiP⟩ := Finset.mem_filter.mp hP_mem
  exact ⟨P, ⟨hP_feas, hiP, hlam1⟩, fun Q ⟨hQ_feas, hiQ, hlamQ⟩ ↦
    huniq Q ⟨Finset.mem_filter.mpr ⟨hQ_feas, hiQ⟩, hlamQ⟩⟩

/-- Feasibility predicate for the set-covering relaxation of $\mathrm{F_{SP}}$, replacing `= 1` by
`≥ 1` for each item. -/
def IsFSPSetCoverFeasible (w : ι → ℝ) (W : ℝ) (lam : Finset ι → ℝ) : Prop :=
  (∀ i : ι, 1 ≤ ∑ P ∈ (feasiblePatterns w W).filter (i ∈ ·), lam P) ∧
  (∀ P ∈ feasiblePatterns w W, Optimization.IsBinary (lam P))

/-- Definitional unfolding of `IsFSPSetCoverFeasible`. -/
theorem isFSPSetCoverFeasible_def (w : ι → ℝ) (W : ℝ) (lam : Finset ι → ℝ) :
    IsFSPSetCoverFeasible w W lam =
      ((∀ i : ι, 1 ≤ ∑ P ∈ (feasiblePatterns w W).filter (i ∈ ·), lam P) ∧
       (∀ P ∈ feasiblePatterns w W, Optimization.IsBinary (lam P))) := rfl

/-- Equivalence characterization of `IsFSPSetCoverFeasible`. -/
@[simp, grind =]
theorem isFSPSetCoverFeasible_iff (w : ι → ℝ) (W : ℝ) (lam : Finset ι → ℝ) :
    IsFSPSetCoverFeasible w W lam ↔
      (∀ i : ι, 1 ≤ ∑ P ∈ (feasiblePatterns w W).filter (i ∈ ·), lam P) ∧
      (∀ P ∈ feasiblePatterns w W, Optimization.IsBinary (lam P)) := Iff.rfl

/-- Every $\mathrm{F_{SP}}$-feasible solution is set-covering feasible. -/
theorem IsFSPFeasible.isFSPSetCoverFeasible {w : ι → ℝ} {W : ℝ} {lam : Finset ι → ℝ}
    (h : IsFSPFeasible w W lam) : IsFSPSetCoverFeasible w W lam :=
  ⟨fun i ↦ le_of_eq (h.1 i).symm, h.2⟩

/-- Whenever `∀ i, w i ≤ W`, selecting all singleton patterns `{i}` is
$\mathrm{F_{SP}}$-feasible. -/
theorem isFSPFeasible_singletons {w : ι → ℝ} {W : ℝ} (hwW : ∀ i : ι, w i ≤ W) :
    IsFSPFeasible w W (fun P ↦ if ∃ i : ι, P = {i} then 1 else 0) := by
  classical
  refine ⟨fun i ↦ ?_, fun _ _ ↦ Optimization.isBinary_ite _⟩
  rw [Finset.sum_eq_single ({i} : Finset ι)]
  · simp
  · intro P hP hne; split_ifs with hex
    · rcases hex with ⟨j, rfl⟩
      exact (hne (Finset.mem_singleton.mp (Finset.mem_filter.mp hP).2 ▸ rfl)).elim
    · rfl
  · exact fun hnot ↦ (hnot (Finset.mem_filter.mpr
      ⟨mem_feasiblePatterns_iff.mpr (by simpa using hwW i), Finset.mem_singleton_self i⟩)).elim

end SetPartitioningFeasibility

section SetPartitioningObjective
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Objective function of the Set-Partitioning Formulation $\mathrm{F_{SP}}$. -/
noncomputable def fspObj (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) (lam : Finset ι → ℝ) : ℝ :=
  ∑ P ∈ feasiblePatterns w W, patternCost α d P * lam P

/-- Definitional unfolding of `fspObj`. -/
theorem fspObj_def (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) (lam : Finset ι → ℝ) :
    fspObj α w W d lam = ∑ P ∈ feasiblePatterns w W, patternCost α d P * lam P := rfl

/-- Global optimality predicate for $\mathrm{F_{SP}}$. -/
def IsFSPOptimal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) (lam : Finset ι → ℝ) : Prop :=
  IsFSPFeasible w W lam ∧
    ∀ lam', IsFSPFeasible w W lam' → fspObj α w W d lam ≤ fspObj α w W d lam'

/-- Set of objective values attained by feasible solutions of $\mathrm{F_{SP}}$. -/
def fspFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ lam, IsFSPFeasible w W lam ∧ fspObj α w W d lam = v}

/-- Membership characterization for `fspFeasibleObjSet`. -/
@[simp, grind =]
theorem mem_fspFeasibleObjSet_iff (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) (v : ℝ) :
    v ∈ fspFeasibleObjSet α w W d ↔ ∃ lam, IsFSPFeasible w W lam ∧ fspObj α w W d lam = v := Iff.rfl

/-- Optimal objective value of $\mathrm{F_{SP}}$. -/
noncomputable def fspOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sInf (fspFeasibleObjSet α w W d)

/-- Definitional unfolding of `fspOptVal`. -/
theorem fspOptVal_def (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    fspOptVal α w W d = sInf (fspFeasibleObjSet α w W d) := rfl

/-- Global optimality predicate for the set-covering formulation. -/
def IsFSPSetCoverOptimal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (lam : Finset ι → ℝ) : Prop :=
  IsFSPSetCoverFeasible w W lam ∧
    ∀ lam', IsFSPSetCoverFeasible w W lam' → fspObj α w W d lam ≤ fspObj α w W d lam'

/-- Set of objective values attained by feasible solutions of the set-covering formulation. -/
def fspSetCoverFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ lam, IsFSPSetCoverFeasible w W lam ∧ fspObj α w W d lam = v}

/-- Membership characterization for `fspSetCoverFeasibleObjSet`. -/
@[simp, grind =]
theorem mem_fspSetCoverFeasibleObjSet_iff (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) (v : ℝ) :
    v ∈ fspSetCoverFeasibleObjSet α w W d ↔
      ∃ lam, IsFSPSetCoverFeasible w W lam ∧ fspObj α w W d lam = v := Iff.rfl

/-- Optimal objective value of the set-covering formulation. -/
noncomputable def fspSetCoverOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sInf (fspSetCoverFeasibleObjSet α w W d)

/-- Definitional unfolding of `fspSetCoverOptVal`. -/
theorem fspSetCoverOptVal_def (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    fspSetCoverOptVal α w W d = sInf (fspSetCoverFeasibleObjSet α w W d) := rfl

private theorem binary_pattern_objSet_finite (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    {v : ℝ | ∃ lam : Finset ι → ℝ,
      (∀ P ∈ feasiblePatterns w W, Optimization.IsBinary (lam P)) ∧
        fspObj α w W d lam = v}.Finite := by
  classical
  let decode : (Finset ι → Bool) → ℝ := fun b ↦
    ∑ P ∈ feasiblePatterns w W, patternCost α d P * (if b P then 1 else 0)
  refine (Set.finite_range decode).subset ?_; rintro _ ⟨lam, hbin, rfl⟩
  refine ⟨fun P ↦ decide (lam P = 1), ?_⟩; simp only [decode, fspObj_def, decide_eq_true_eq]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  rcases hbin P hP with h0 | h1 <;> [rw [h0]; rw [h1]] <;> simp

/-- `fspSetCoverFeasibleObjSet` is finite. -/
theorem fspSetCoverFeasibleObjSet_finite (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    (fspSetCoverFeasibleObjSet α w W d).Finite :=
  (binary_pattern_objSet_finite α w W d).subset fun _ ⟨lam, hsc, hval⟩ ↦ ⟨lam, hsc.2, hval⟩

/-- `fspSetCoverFeasibleObjSet` is bounded below. -/
theorem bddBelow_fspSetCoverFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    BddBelow (fspSetCoverFeasibleObjSet α w W d) :=
  (fspSetCoverFeasibleObjSet_finite α w W d).bddBelow

/-- `fspFeasibleObjSet` is finite. -/
theorem fspFeasibleObjSet_finite (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    (fspFeasibleObjSet α w W d).Finite :=
  (fspSetCoverFeasibleObjSet_finite α w W d).subset fun _ ⟨lam, hfsp, hval⟩ ↦
    ⟨lam, hfsp.isFSPSetCoverFeasible, hval⟩

/-- `fspFeasibleObjSet` is bounded below. -/
theorem bddBelow_fspFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    BddBelow (fspFeasibleObjSet α w W d) := (fspFeasibleObjSet_finite α w W d).bddBelow

private theorem fqpObj_eq_sum_used_binPatterns {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ}
    (h : IsFQPSymmFeasible w W x) (α : ℝ) (d : ι → ι → ℝ) :
    fqpObj α d x (fun k ↦ x k k) =
      ∑ P ∈ (Finset.univ.filter (fun k : ι ↦ x k k = 1)).image
        (fun k ↦ Finset.univ.filter (fun i : ι ↦ x i k = 1)), patternCost α d P := by
  obtain ⟨_, _, hbin, hsymm⟩ := (isFQPSymmFeasible_iff w W x).mp h
  obtain ⟨hsymm1, hsymm2⟩ := (isSymmetryBroken_iff x).mp hsymm
  let used := Finset.univ.filter (fun k : ι ↦ x k k = 1)
  let binPat : ι → Finset ι := fun k ↦ Finset.univ.filter (fun i : ι ↦ x i k = 1)
  have hinj : Set.InjOn binPat used := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    have hk₁_in_2 : k₁ ∈ binPat k₂ :=
      heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, (Finset.mem_filter.mp hk₁).2⟩
    have hk₂_in_1 : k₂ ∈ binPat k₁ :=
      heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k₂, (Finset.mem_filter.mp hk₂).2⟩
    exact le_antisymm (h.le_and_diag_eq_one_of_assign_eq_one (Finset.mem_filter.mp hk₂_in_1).2).1
      (h.le_and_diag_eq_one_of_assign_eq_one (Finset.mem_filter.mp hk₁_in_2).2).1
  rw [Finset.sum_image fun k₁ hk₁ k₂ hk₂ heq ↦ hinj hk₁ hk₂ heq]
  simp only [patternCost_def]; rw [Finset.sum_add_distrib, fqpObj_def]; congr 1
  · rw [← sum_mul_binary_eq_sum_filter Finset.univ (fun _ ↦ α) (fun k ↦ x k k)
      fun k _ ↦ hbin k k, Finset.mul_sum]
  · have hquad_split : (∑ k : ι, ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * x i k * x j k) =
        ∑ k ∈ used, ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * x i k * x j k := by
      refine (Finset.sum_subset (Finset.subset_univ used) fun k _ hk_not ↦ ?_).symm
      have hkk0 := (hbin k k).eq_zero_of_ne_one fun h1 ↦
        hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩)
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        simp [symm_col_eq_zero hsymm1 hsymm2 (fun u ↦ hbin u k) hkk0]
    rw [hquad_split]
    exact Finset.sum_congr rfl fun k _ ↦ sum_pairs_binary_eq_filter d fun i ↦ hbin i k

/-- Pattern selection indicator induced by a symmetry-broken $\mathrm{F_{QP}}$ assignment `x`,
selecting the nonempty used bin patterns `{i | x i k = 1}` (`x k k = 1`). -/
noncomputable def symmToPatternSel (x : ι → ι → ℝ) (P : Finset ι) : ℝ := by
  classical
  exact if ∃ k : ι, x k k = 1 ∧ P = Finset.univ.filter (fun i : ι ↦ x i k = 1) then 1 else 0

/-- Every symmetry-broken $\mathrm{F_{QP}}$-feasible assignment `x` induces an
$\mathrm{F_{SP}}$-feasible pattern selection `symmToPatternSel x` with equal objective value. -/
theorem IsFQPSymmFeasible.isFSPFeasible_and_fspObj_eq (α : ℝ) (d : ι → ι → ℝ)
    {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ} (h : IsFQPSymmFeasible w W x) :
    IsFSPFeasible w W (symmToPatternSel x) ∧
      fspObj α w W d (symmToPatternSel x) = fqpObj α d x (fun k ↦ x k k) := by
  classical
  obtain ⟨_, hcap, hbin, _⟩ := (isFQPSymmFeasible_iff w W x).mp h
  let binPat : ι → Finset ι := fun k ↦ Finset.univ.filter (fun i : ι ↦ x i k = 1)
  let used : Finset ι := Finset.univ.filter (fun k : ι ↦ x k k = 1)
  have hpat_feas : ∀ k ∈ used, binPat k ∈ feasiblePatterns w W := fun k hk ↦ by
    rw [mem_feasiblePatterns_iff,
      ← sum_mul_binary_eq_sum_filter Finset.univ w (fun i ↦ x i k) fun i _ ↦ hbin i k]
    have hc := hcap k; rwa [(Finset.mem_filter.mp hk).2, mul_one] at hc
  have hsel_iff : ∀ P : Finset ι, symmToPatternSel x P = 1 ↔ P ∈ used.image binPat := fun P ↦ by
    unfold symmToPatternSel; split_ifs with hex
    · rcases hex with ⟨k, hkk, rfl⟩
      exact ⟨fun _ ↦ Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkk⟩, rfl⟩,
        fun _ ↦ rfl⟩
    · refine ⟨fun h1 ↦ absurd h1 zero_ne_one, fun hmem ↦ ?_⟩
      obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hmem
      exact (hex ⟨k, (Finset.mem_filter.mp hk).2, heq.symm⟩).elim
  have hsel_bin : ∀ P : Finset ι, Optimization.IsBinary (symmToPatternSel x P) := fun P ↦ by
    unfold symmToPatternSel; exact Optimization.isBinary_ite _
  refine ⟨⟨fun i ↦ ?_, fun P _ ↦ hsel_bin P⟩, ?_⟩
  · obtain ⟨k₀, hk₀, huniq⟩ := existsUnique_bin_of_isFQPFeasible h.isFQPFeasible i
    have hk₀_used : k₀ ∈ used :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, (h.le_and_diag_eq_one_of_assign_eq_one hk₀).2⟩
    rw [Finset.sum_eq_single (binPat k₀)]
    · exact (hsel_iff (binPat k₀)).mpr (Finset.mem_image_of_mem binPat hk₀_used)
    · intro P hP hne; rcases hsel_bin P with h0 | h1
      · exact h0
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ((hsel_iff P).mp h1)
        exact (hne (congrArg binPat
          (huniq k (Finset.mem_filter.mp (Finset.mem_filter.mp hP).2).2))).elim
    · exact fun hnot ↦ (hnot (Finset.mem_filter.mpr
        ⟨hpat_feas k₀ hk₀_used, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hk₀⟩⟩)).elim
  · rw [fspObj_def, sum_mul_binary_eq_sum_filter (feasiblePatterns w W) (patternCost α d)
      (symmToPatternSel x) fun P _ ↦ hsel_bin P, fqpObj_eq_sum_used_binPatterns h α d]
    congr 1; ext P; rw [Finset.mem_filter, hsel_iff]
    exact ⟨fun hP ↦ hP.2, fun hP ↦
      ⟨let ⟨k, hk, heq⟩ := Finset.mem_image.mp hP; heq ▸ hpat_feas k hk, hP⟩⟩

/-- Symmetry-broken item-to-bin assignment reconstructed from an $\mathrm{F_{SP}}$ solution `lam`,
assigning each item of an active pattern `P` (`lam P = 1`) to its minimum-index item `k ∈ P`. -/
noncomputable def fspToSymmAssign (w : ι → ℝ) (W : ℝ) (lam : Finset ι → ℝ) (i k : ι) : ℝ := by
  classical
  exact if ∃ P ∈ feasiblePatterns w W, lam P = 1 ∧ i ∈ P ∧ k ∈ P ∧ ∀ u ∈ P, k ≤ u then 1 else 0

/-- `fspToSymmAssign` equals `1` iff an active feasible pattern `P` contains `i` and has minimum
element `k`. -/
theorem fspToSymmAssign_eq_one_iff (w : ι → ℝ) (W : ℝ) (lam : Finset ι → ℝ) (i k : ι) :
    fspToSymmAssign w W lam i k = 1 ↔
      ∃ P ∈ feasiblePatterns w W, lam P = 1 ∧ i ∈ P ∧ k ∈ P ∧ ∀ u ∈ P, k ≤ u := by
  classical unfold fspToSymmAssign
  split_ifs with h <;> [exact iff_of_true rfl h; exact iff_of_false zero_ne_one h]

/-- Every entry of `fspToSymmAssign w W lam` is binary. -/
theorem fspToSymmAssign_isBinary (w : ι → ℝ) (W : ℝ) (lam : Finset ι → ℝ) (i k : ι) :
    Optimization.IsBinary (fspToSymmAssign w W lam i k) := by
  classical unfold fspToSymmAssign; exact Optimization.isBinary_ite _

/-- Under `0 ≤ α`, every $\mathrm{F_{SP}}$-feasible solution `lam` induces a symmetry-broken
$\mathrm{F_{QP}}$-feasible assignment `fspToSymmAssign w W lam` with `fqpObj ≤ fspObj`. -/
theorem IsFSPFeasible.isFQPSymmFeasible_and_fqpObj_le {α : ℝ} (d : ι → ι → ℝ)
    {w : ι → ℝ} {W : ℝ} {lam : Finset ι → ℝ} (h : IsFSPFeasible w W lam) (hα : 0 ≤ α) :
    IsFQPSymmFeasible w W (fspToSymmAssign w W lam) ∧
      fqpObj α d (fspToSymmAssign w W lam) (fun k ↦ fspToSymmAssign w W lam k k) ≤
        fspObj α w W d lam := by
  classical
  let x := fspToSymmAssign w W lam
  have hx_bin : ∀ i k : ι, Optimization.IsBinary (x i k) := fspToSymmAssign_isBinary w W lam
  have hx_iff := fspToSymmAssign_eq_one_iff w W lam
  have hsymm1 : ∀ i k : ι, i < k → x i k = 0 := fun i k hik ↦ by
    rcases hx_bin i k with h0 | h1
    · exact h0
    · obtain ⟨P, -, -, hiP, -, hmin⟩ := (hx_iff i k).mp h1
      exact absurd (hmin i hiP) (not_le_of_gt hik)
  have hsymm2 : ∀ k j : ι, k < j → x j k ≤ x k k := fun k j _ ↦ by
    rcases hx_bin j k with h0 | h1
    · rw [h0]; exact (hx_bin k k).nonneg
    · obtain ⟨P, hPf, hlamP, -, hkP, hmin⟩ := (hx_iff j k).mp h1
      linarith [(hx_iff k k).mpr ⟨P, hPf, hlamP, hkP, hkP, hmin⟩]
  have hcol_filter : ∀ k : ι, ∀ P ∈ feasiblePatterns w W, lam P = 1 → k ∈ P →
      (∀ u ∈ P, k ≤ u) → Finset.univ.filter (fun i : ι ↦ x i k = 1) = P :=
    fun k P hPf hlamP hkP hmin ↦ by
      ext i; rw [Finset.mem_filter, and_iff_right (Finset.mem_univ i), hx_iff]
      refine ⟨fun ⟨Q, hQf, hlamQ, hiQ, hkQ, _⟩ ↦ ?_, fun hiP ↦ ⟨P, hPf, hlamP, hiP, hkP, hmin⟩⟩
      obtain ⟨_, -, huniq⟩ := h.existsUnique_pattern k
      exact ((huniq Q ⟨hQf, hkQ, hlamQ⟩).trans (huniq P ⟨hPf, hkP, hlamP⟩).symm) ▸ hiQ
  have hsymm_feas : IsFQPSymmFeasible w W x := by
    rw [isFQPSymmFeasible_iff]
    refine ⟨fun i ↦ ?_, fun k ↦ ?_, hx_bin, (isSymmetryBroken_iff x).mpr ⟨hsymm1, hsymm2⟩⟩
    · obtain ⟨P₀, ⟨hP₀f, hiP₀, hlam₀⟩, huniq⟩ := h.existsUnique_pattern i
      let k₀ := P₀.min' ⟨i, hiP₀⟩; have hk₀P₀ : k₀ ∈ P₀ := Finset.min'_mem P₀ ⟨i, hiP₀⟩
      rw [Finset.sum_eq_single k₀]
      · exact (hx_iff i k₀).mpr ⟨P₀, hP₀f, hlam₀, hiP₀, hk₀P₀, fun u hu ↦ Finset.min'_le P₀ u hu⟩
      · intro k _ hne_k; rcases hx_bin i k with h0 | h1
        · exact h0
        · obtain ⟨Q, hQf, hlamQ, hiQ, hkQ, hminQ⟩ := (hx_iff i k).mp h1
          have hQP₀ : Q = P₀ := huniq Q ⟨hQf, hiQ, hlamQ⟩; subst hQP₀
          exact (hne_k (le_antisymm (hminQ k₀ hk₀P₀) (Finset.min'_le Q k hkQ))).elim
      · exact fun hnot ↦ (hnot (Finset.mem_univ k₀)).elim
    · rcases hx_bin k k with hk0 | hk1
      · simp [symm_col_eq_zero hsymm1 hsymm2 (fun u ↦ hx_bin u k) hk0]
      · obtain ⟨P₀, hP₀f, hlam₀, hkP₀, -, hmin₀⟩ := (hx_iff k k).mp hk1
        rw [hk1, mul_one, sum_mul_binary_eq_sum_filter Finset.univ w (fun i ↦ x i k)
          fun i _ ↦ hx_bin i k, hcol_filter k P₀ hP₀f hlam₀ hkP₀ hmin₀]
        exact mem_feasiblePatterns_iff.mp hP₀f
  refine ⟨hsymm_feas, ?_⟩
  let actNE := (feasiblePatterns w W).filter (fun P ↦ P.Nonempty ∧ lam P = 1)
  have hact_eq : (Finset.univ.filter (fun k : ι ↦ x k k = 1)).image
      (fun k ↦ Finset.univ.filter (fun i : ι ↦ x i k = 1)) = actNE := by
    ext P; rw [Finset.mem_image]; constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨P₀, hP₀f, hlam₀, hkP₀, -, hmin₀⟩ := (hx_iff k k).mp (Finset.mem_filter.mp hk).2
      rw [hcol_filter k P₀ hP₀f hlam₀ hkP₀ hmin₀]
      exact Finset.mem_filter.mpr ⟨hP₀f, ⟨k, hkP₀⟩, hlam₀⟩
    · intro hP; obtain ⟨hPf, hne, hlamP⟩ := Finset.mem_filter.mp hP
      let k := P.min' hne; have hkP : k ∈ P := Finset.min'_mem P hne
      have hmin : ∀ u ∈ P, k ≤ u := fun u hu ↦ Finset.min'_le P u hu
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k,
          (hx_iff k k).mpr ⟨P, hPf, hlamP, hkP, hkP, hmin⟩⟩,
        hcol_filter k P hPf hlamP hkP hmin⟩
  rw [fqpObj_eq_sum_used_binPatterns hsymm_feas α d, hact_eq, fspObj_def,
    sum_mul_binary_eq_sum_filter (feasiblePatterns w W) (patternCost α d) lam h.2]
  have hsub : actNE ⊆ (feasiblePatterns w W).filter (fun P ↦ lam P = 1) := fun P hP ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hP).1, (Finset.mem_filter.mp hP).2.2⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun P hP hnot ↦ ?_
  obtain ⟨hPf, hlamP⟩ := Finset.mem_filter.mp hP
  have hemp : P = ∅ := by_contra fun hne ↦
    hnot (Finset.mem_filter.mpr ⟨hPf, Finset.nonempty_iff_ne_empty.mpr hne, hlamP⟩)
  rw [hemp, patternCost_empty]; exact hα

/-- Under `0 < w i` and `0 ≤ α`, the Set-Partitioning Formulation $\mathrm{F_{SP}}$ has the exact
same optimal objective value as $\mathrm{F_{QP}}$. -/
theorem fspOptVal_eq_fqpOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (hw : ∀ i : ι, 0 < w i) (hα : 0 ≤ α) : fspOptVal α w W d = fqpOptVal α w W d := by
  classical
  by_cases hfeas : ∃ x : ι → ι → ℝ, ∃ y : ι → ℝ, IsFQPFeasible w W x y
  · obtain ⟨x, y, hopt, hval⟩ := exists_isFQPOptimal α w W d hfeas
    let x' := canonicalSymmAssign x
    obtain ⟨hfsp, heq⟩ :=
      (isFQPSymmFeasible_canonicalSymmAssign hw hopt.1).isFSPFeasible_and_fspObj_eq α d
    have hfsp_mem : fqpObj α d x' (fun k ↦ x' k k) ∈ fspFeasibleObjSet α w W d :=
      ⟨symmToPatternSel x', hfsp, heq⟩
    have hv'_le := (fqpObj_canonicalSymmAssign_le d hw hα hopt.1).trans (le_of_eq hval)
    refine le_antisymm ((csInf_le (bddBelow_fspFeasibleObjSet α w W d) hfsp_mem).trans hv'_le)
      (le_csInf ⟨_, hfsp_mem⟩ fun _ ⟨lam, hlam, hlam_eq⟩ ↦ ?_)
    obtain ⟨hsymm_lam, hle_lam⟩ := hlam.isFQPSymmFeasible_and_fqpObj_le d hα
    rw [← hlam_eq, fqpOptVal_def]
    exact (csInf_le (bddBelow_fqpFeasibleObjSet α w W d)
      ((mem_fqpFeasibleObjSet_iff α w W d _).mpr ⟨_, _, hsymm_lam.isFQPFeasible, rfl⟩)).trans
      hle_lam
  · have hemp1 : fqpFeasibleObjSet α w W d = ∅ := Set.eq_empty_of_forall_notMem fun _ hmem ↦
      let ⟨x, y, hxy, _⟩ := (mem_fqpFeasibleObjSet_iff α w W d _).mp hmem; hfeas ⟨x, y, hxy⟩
    have hemp2 : fspFeasibleObjSet α w W d = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨_, hl, _⟩ ↦
      let ⟨hsymm_lam, _⟩ := hl.isFQPSymmFeasible_and_fqpObj_le d hα
      hfeas ⟨_, _, hsymm_lam.isFQPFeasible⟩
    rw [fspOptVal_def, fqpOptVal_def, hemp1, hemp2]

/-- Disjointification of set covers: under nonnegative weights `0 ≤ w i`, nonnegative bin cost
`0 ≤ α`, and nonnegative dissimilarities `0 ≤ d i j` (`i < j`), every feasible set-covering
solution `lam` can be transformed into a set-partitioning solution `lam'` with `fspObj lam' ≤
fspObj lam`. -/
theorem exists_isFSPFeasible_le_of_isFSPSetCoverFeasible
    {α : ℝ} {w : ι → ℝ} {W : ℝ} {d : ι → ι → ℝ} {lam : Finset ι → ℝ}
    (h : IsFSPSetCoverFeasible w W lam)
    (hw : ∀ i : ι, 0 ≤ w i) (hα : 0 ≤ α) (hd : ∀ i j : ι, i < j → 0 ≤ d i j) :
    ∃ lam' : Finset ι → ℝ, IsFSPFeasible w W lam' ∧
      fspObj α w W d lam' ≤ fspObj α w W d lam := by
  classical
  let S : Finset (Finset ι) := (feasiblePatterns w W).filter (fun P ↦ lam P = 1)
  let m := Fintype.card {P // P ∈ S}
  let e : Fin m ≃ {P // P ∈ S} := (Fintype.equivFin {P // P ∈ S}).symm
  let P : Fin m → Finset ι := fun r ↦ (e r).1
  let P' : Fin m → Finset ι := fun r ↦ P r \ (Finset.univ.filter (· < r)).biUnion P
  have hP'_feas : ∀ r : Fin m, P' r ∈ feasiblePatterns w W := fun r ↦
    mem_feasiblePatterns_iff.mpr ((IsFeasiblePattern.subset hw
      (mem_feasiblePatterns_iff.mp (Finset.mem_filter.mp (e r).2).1) Finset.sdiff_subset))
  have hdisj : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → Disjoint (P' r₁) (P' r₂) := fun r₁ r₂ hne ↦ by
    rw [Finset.disjoint_left]; intro i hi1 hi2; rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exact (Finset.mem_sdiff.mp hi2).2 (Finset.mem_biUnion.mpr
        ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_univ r₁, hlt⟩, Finset.sdiff_subset hi1⟩)
    · exact hne rfl
    · exact (Finset.mem_sdiff.mp hi1).2 (Finset.mem_biUnion.mpr
        ⟨r₂, Finset.mem_filter.mpr ⟨Finset.mem_univ r₂, hgt⟩, Finset.sdiff_subset hi2⟩)
  let act : Finset (Fin m) := Finset.univ.filter (fun r : Fin m ↦ (P' r).Nonempty)
  have hinj : Set.InjOn P' act := fun r₁ hr₁ r₂ _ heq ↦ by_contra fun hne ↦ by
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hr₁).2
    exact Finset.disjoint_left.mp (hdisj r₁ r₂ hne) hi (heq ▸ hi)
  let lam' : Finset ι → ℝ := fun Q ↦ if Q ∈ act.image P' then 1 else 0
  have hlam'_bin : ∀ Q : Finset ι, Optimization.IsBinary (lam' Q) := fun _ ↦
    Optimization.isBinary_ite _
  refine ⟨lam', ⟨fun i ↦ ?_, fun Q _ ↦ hlam'_bin Q⟩, ?_⟩
  · obtain ⟨Q₀, hQ₀_filt, hlamQ₀⟩ := exists_mem_of_one_le_sum_binary
      ((feasiblePatterns w W).filter (i ∈ ·))
      (fun Q hQ ↦ h.2 Q (Finset.mem_filter.mp hQ).1) (h.1 i)
    obtain ⟨hQ₀_feas, hiQ₀⟩ := Finset.mem_filter.mp hQ₀_filt
    let r_init : Fin m := e.symm ⟨Q₀, Finset.mem_filter.mpr ⟨hQ₀_feas, hlamQ₀⟩⟩
    have hi_init : i ∈ P r_init := by change i ∈ (e _).1; simpa [r_init] using hiQ₀
    let R_i : Finset (Fin m) := Finset.univ.filter (fun r : Fin m ↦ i ∈ P r)
    have hRi : R_i.Nonempty := ⟨r_init, Finset.mem_filter.mpr ⟨Finset.mem_univ r_init, hi_init⟩⟩
    let r₀ := R_i.min' hRi
    have hi_P'r₀ : i ∈ P' r₀ := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_filter.mp (Finset.min'_mem R_i hRi)).2, fun hmem ↦ by
        obtain ⟨s, hs_lt, hi_Ps⟩ := Finset.mem_biUnion.mp hmem
        exact not_le_of_gt (Finset.mem_filter.mp hs_lt).2
          (Finset.min'_le R_i s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hi_Ps⟩))⟩
    have hmem_im : P' r₀ ∈ act.image P' :=
      Finset.mem_image_of_mem P' (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, ⟨i, hi_P'r₀⟩⟩)
    rw [Finset.sum_eq_single (P' r₀)]
    · exact ite_eq_left_iff.mpr fun hn ↦ (hn hmem_im).elim
    · intro Q hQ hne; simp only [lam']; split_ifs with hmem
      · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hmem
        exact (Finset.disjoint_left.mp (hdisj r₀ r fun heq ↦ hne (congrArg P' heq.symm))
          hi_P'r₀ (Finset.mem_filter.mp hQ).2).elim
      · rfl
    · exact fun hnot ↦ (hnot (Finset.mem_filter.mpr ⟨hP'_feas r₀, hi_P'r₀⟩)).elim
  · rw [fspObj_def, fspObj_def,
      sum_mul_binary_eq_sum_filter (feasiblePatterns w W) (patternCost α d) lam'
        (fun Q _ ↦ hlam'_bin Q),
      sum_mul_binary_eq_sum_filter (feasiblePatterns w W) (patternCost α d) lam h.2]
    have hfilt' : (feasiblePatterns w W).filter (fun Q ↦ lam' Q = 1) = act.image P' := by
      ext Q; rw [Finset.mem_filter]
      refine ⟨fun ⟨_, h1⟩ ↦ by_contra fun hn ↦ ?_, fun hmem ↦
        ⟨let ⟨r, _, hr⟩ := Finset.mem_image.mp hmem; hr ▸ hP'_feas r,
          ite_eq_left_iff.mpr fun hn ↦ (hn hmem).elim⟩⟩
      have h0 : lam' Q = 0 := ite_eq_right_iff.mpr fun h ↦ (hn h).elim; linarith
    have hS_sum : ∑ Q ∈ S, patternCost α d Q = ∑ r : Fin m, patternCost α d (P r) := by
      rw [← Finset.sum_attach S]
      exact (Equiv.sum_comp e (fun x : {Q // Q ∈ S} ↦ patternCost α d x.1)).symm
    rw [hfilt', Finset.sum_image fun r₁ hr₁ r₂ hr₂ heq ↦ hinj hr₁ hr₂ heq]
    change ∑ r ∈ act, patternCost α d (P' r) ≤ ∑ Q ∈ S, patternCost α d Q; rw [hS_sum]
    exact (Finset.sum_le_sum fun r _ ↦ patternCost_mono hd Finset.sdiff_subset).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ act)
        fun r _ _ ↦ patternCost_nonneg (P r) hα hd)

/-- Nonnegative-dissimilarity set-covering equivalence: when `0 ≤ w i`, `0 ≤ α`, and
`0 ≤ d i j` (`i < j`), the set-covering relaxation has the exact same optimal objective value as
$\mathrm{F_{SP}}$. -/
theorem fspSetCoverOptVal_eq_fspOptVal {α : ℝ} {w : ι → ℝ} (W : ℝ) {d : ι → ι → ℝ}
    (hw : ∀ i : ι, 0 ≤ w i) (hα : 0 ≤ α) (hd : ∀ i j : ι, i < j → 0 ≤ d i j) :
    fspSetCoverOptVal α w W d = fspOptVal α w W d := by
  have hsub : fspFeasibleObjSet α w W d ⊆ fspSetCoverFeasibleObjSet α w W d :=
    fun _ ⟨lam, hfsp, hval⟩ ↦ ⟨lam, hfsp.isFSPSetCoverFeasible, hval⟩
  classical
  by_cases hsc : ∃ lam : Finset ι → ℝ, IsFSPSetCoverFeasible w W lam
  · rcases hsc with ⟨lam₀, h₀⟩
    obtain ⟨lam₀', hfsp₀, -⟩ := exists_isFSPFeasible_le_of_isFSPSetCoverFeasible h₀ hw hα hd
    refine le_antisymm
      (le_csInf ⟨_, lam₀', hfsp₀, rfl⟩ fun _ ⟨lam, hfsp, hval⟩ ↦ hval ▸
        csInf_le (bddBelow_fspSetCoverFeasibleObjSet α w W d)
          ⟨lam, hfsp.isFSPSetCoverFeasible, rfl⟩)
      (le_csInf ⟨_, lam₀, h₀, rfl⟩ fun _ ⟨lam, hlam, hval⟩ ↦ ?_)
    obtain ⟨lam', hfsp', hle'⟩ := exists_isFSPFeasible_le_of_isFSPSetCoverFeasible hlam hw hα hd
    exact hval ▸ (csInf_le (bddBelow_fspFeasibleObjSet α w W d) ⟨lam', hfsp', rfl⟩).trans hle'
  · have hemp1 : fspSetCoverFeasibleObjSet α w W d = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨lam, hlam, _⟩ ↦ hsc ⟨lam, hlam⟩
    rw [fspSetCoverOptVal_def, fspOptVal_def, hemp1, Set.eq_empty_of_subset hsub hemp1]

/-- Under `0 < w i`, `0 ≤ α`, and `0 ≤ d i j` (`i < j`), `fspSetCoverOptVal` equals `fqpOptVal`. -/
theorem fspSetCoverOptVal_eq_fqpOptVal {α : ℝ} {w : ι → ℝ} (W : ℝ) {d : ι → ι → ℝ}
    (hw : ∀ i : ι, 0 < w i) (hα : 0 ≤ α) (hd : ∀ i j : ι, i < j → 0 ≤ d i j) :
    fspSetCoverOptVal α w W d = fqpOptVal α w W d := by
  rw [fspSetCoverOptVal_eq_fspOptVal W (fun i ↦ le_of_lt (hw i)) hα hd,
    fspOptVal_eq_fqpOptVal α w W d hw hα]

end SetPartitioningObjective

end Papers.arxiv_2604_03078
