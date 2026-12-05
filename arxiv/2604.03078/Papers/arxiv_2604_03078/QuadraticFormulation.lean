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

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Basic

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
# Quadratic Bin Packing Problem: Quadratic and Fortet–Glover–Woolsey Formulations

Formalization under standard Lean axioms of the Quadratic Bin Packing Problem ($\mathrm{QBPP}$),
its binary quadratic formulation $\mathrm{F_{QP}}$, classical optimization special cases, the
Fortet–Glover–Woolsey ($\mathrm{F_{FGW}}$) three-index linearization with sign-based reductions,
and the Delorme–Iori–Martello symmetry-breaking inequalities defining $\mathrm{FGW^{+SB}}$.

## Main declarations

- **Binary quadratic model $\mathrm{F_{QP}}$**: `fqpObj`, `IsFQPFeasible`, `assign_eq_zero_of_ne`,
  `existsUnique_bin_of_isFQPFeasible`, `IsFQPOptimal`, `fqpFeasibleObjSet`, `fqpOptVal`,
  `fqpFeasibleObjSet_finite`, `bddBelow_fqpFeasibleObjSet`, `exists_isFQPFeasible_iff`,
  `exists_isFQPOptimal`, `IsFQPOptimal.fqpObj_eq_fqpOptVal`, `IsFQPFeasible.permBins`,
  `fqpObj_permBins`.
- **Special cases**: classical bin packing (`fqpObj_bpp`, `isFQPOptimal_bpp_iff`), bin packing with
  conflicts (`conflictDissim`, `IsConflictFree`, `fqpObj_conflictDissim_le_iff`,
  `fqpObj_one_conflictDissim_eq_sum_of_isConflictFree`), and capacitated clustering
  (`fqpObj_clustering`).
- **Fortet–Glover–Woolsey model $\mathrm{F_{FGW}}$ and reductions**: `ffgwObj`, `IsFFGWFeasible`,
  `IsFFGWOptimal`, `ffgwFeasibleObjSet`, `ffgwOptVal`, `IsFFGWLPFeasible`, `ffgwLPFeasibleObjSet`,
  `ffgwLPOptVal`, `ffgw_aux_eq_mul_of_isBinary`, `isFQPOptimal_iff_isFFGWOptimal`,
  `ffgwOptVal_eq_fqpOptVal`, `IsFFGWReducedFeasible`, `IsFFGWReducedOptimal`, `ffgwReducedOptVal`,
  `fqpObj_le_ffgwObj_of_isFFGWReducedFeasible`, `ffgwReducedOptVal_eq_fqpOptVal`.
- **Symmetry breaking and $\mathrm{FGW^{+SB}}$**: `IsSymmetryBroken`, `IsFQPSymmFeasible`,
  `IsFFGWSBFeasible`, `IsFFGWSBOptimal`, `ffgwSBOptVal`, `IsFFGWSBLPFeasible`, `ffgwSBLPOptVal`,
  `canonicalSymmAssign`, `isFQPSymmFeasible_canonicalSymmAssign`, `fqpObj_canonicalSymmAssign_le`,
  `ffgwSBOptVal_eq_fqpOptVal`, `ffgwLPOptVal_le_ffgwSBLPOptVal`, `ffgwSBLPOptVal_le_fqpOptVal`.
- **Three-item benchmark**: `benchWeight`, `benchCap`, `benchAlpha`, `benchDissim`, `benchAssign`,
  `benchFracAssign`, `benchOptVal_eq_three`, `benchLPOptVal_lt_benchSBLPOptVal`.

## Source correspondence

Corresponds to `arXiv:2604.03078v1`:
- Section 1 (`\label{sec:Intro}`, lines 172–202): $\mathrm{F_{QP}}$
  (`\label{fqp_obj}`–`\label{fqp_constr_binary_y}`) and special cases.
- Section 2.1 (`\label{sec:classical_linear_formulation}`, lines 214–239) and Section 4.1
  (`\label{sec:algorithms_tested}`, lines 568–570): $\mathrm{F_{FGW}}$
  (`\label{ffgw_obj}`–`\label{ffgw_constr_bounds}`), sign-based reductions, symmetry-breaking
  constraints (`\label{eq:constr_x_symm1}`–`\label{eq:constr_x_symm2}`), and $\mathrm{FGW^{+SB}}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_03078

/-! ### Binary quadratic formulation $\mathrm{F_{QP}}$ -/

section QuadraticFeasibility
variable {ι : Type*} [Fintype ι]

/-- Feasibility predicate for $\mathrm{F_{QP}}$: partition, capacity, and binary domains. -/
def IsFQPFeasible (w : ι → ℝ) (W : ℝ) (x : ι → ι → ℝ) (y : ι → ℝ) : Prop :=
  (∀ i : ι, ∑ k : ι, x i k = 1) ∧ (∀ k : ι, ∑ i : ι, w i * x i k ≤ W * y k) ∧
  (∀ i k : ι, Optimization.IsBinary (x i k)) ∧ (∀ k : ι, Optimization.IsBinary (y k))

/-- Definitional unfolding of `IsFQPFeasible`. -/
theorem isFQPFeasible_def (w : ι → ℝ) (W : ℝ) (x : ι → ι → ℝ) (y : ι → ℝ) :
    IsFQPFeasible w W x y =
      ((∀ i : ι, ∑ k : ι, x i k = 1) ∧ (∀ k : ι, ∑ i : ι, w i * x i k ≤ W * y k) ∧
       (∀ i k : ι, Optimization.IsBinary (x i k)) ∧ (∀ k : ι, Optimization.IsBinary (y k))) := rfl

/-- Equivalence characterization of `IsFQPFeasible`. -/
@[simp, grind =]
theorem isFQPFeasible_iff (w : ι → ℝ) (W : ℝ) (x : ι → ι → ℝ) (y : ι → ℝ) :
    IsFQPFeasible w W x y ↔
      (∀ i : ι, ∑ k : ι, x i k = 1) ∧ (∀ k : ι, ∑ i : ι, w i * x i k ≤ W * y k) ∧
      (∀ i k : ι, Optimization.IsBinary (x i k)) ∧ (∀ k : ι, Optimization.IsBinary (y k)) := Iff.rfl

/-- Partition constraint projection from `IsFQPFeasible`. -/
theorem IsFQPFeasible.sum_assign_eq_one {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ} {y : ι → ℝ}
    (h : IsFQPFeasible w W x y) (i : ι) : ∑ k : ι, x i k = 1 := h.1 i

/-- Capacity constraint projection from `IsFQPFeasible`. -/
theorem IsFQPFeasible.capacity_le {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ} {y : ι → ℝ}
    (h : IsFQPFeasible w W x y) (k : ι) : ∑ i : ι, w i * x i k ≤ W * y k := h.2.1 k

/-- Binary item-assignment projection from `IsFQPFeasible`. -/
theorem IsFQPFeasible.assign_isBinary {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ} {y : ι → ℝ}
    (h : IsFQPFeasible w W x y) (i k : ι) : Optimization.IsBinary (x i k) := h.2.2.1 i k

/-- Binary bin-usage projection from `IsFQPFeasible`. -/
theorem IsFQPFeasible.bin_isBinary {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ} {y : ι → ℝ}
    (h : IsFQPFeasible w W x y) (k : ι) : Optimization.IsBinary (y k) := h.2.2.2 k

/-- Placing item `i` in bin `k` forces `x i k' = 0` in every distinct bin `k' ≠ k`. -/
theorem assign_eq_zero_of_ne {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ} {y : ι → ℝ}
    (h : IsFQPFeasible w W x y) {i k k' : ι} (hx : x i k = 1) (hne : k' ≠ k) : x i k' = 0 := by
  classical
  have hle : x i k + x i k' ≤ ∑ u : ι, x i u := by
    rw [← Finset.sum_pair hne.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun u _ _ ↦ (h.assign_isBinary i u).nonneg
  linarith [h.sum_assign_eq_one i, (h.assign_isBinary i k').nonneg]

/-- Every $\mathrm{F_{QP}}$-feasible solution assigns each item `i` to a unique bin `k`. -/
theorem existsUnique_bin_of_isFQPFeasible {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ} {y : ι → ℝ}
    (h : IsFQPFeasible w W x y) (i : ι) : ∃! k : ι, x i k = 1 := by
  have hex : ∃ k : ι, x i k = 1 := by
    by_contra hno; push Not at hno
    have hzero : ∑ k : ι, x i k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ (h.assign_isBinary i k).eq_zero_of_ne_one (hno k)
    linarith [h.sum_assign_eq_one i]
  rcases hex with ⟨k, hk⟩
  exact ⟨k, hk, fun k' hk' ↦ by_contra fun hne ↦ by linarith [assign_eq_zero_of_ne h hk hne]⟩

/-- Under positive item weights, any bin receiving an item must be marked used (`y k = 1`). -/
theorem IsFQPFeasible.bin_eq_one_of_assign_eq_one {w : ι → ℝ} {W : ℝ}
    {x : ι → ι → ℝ} {y : ι → ℝ} (h : IsFQPFeasible w W x y) (hw : ∀ j : ι, 0 < w j)
    {i k : ι} (hx : x i k = 1) : y k = 1 := by
  have hle := Finset.single_le_sum
    (fun j _ ↦ mul_nonneg (le_of_lt (hw j)) (h.assign_isBinary j k).nonneg) (Finset.mem_univ i)
  have hcap := h.capacity_le k
  rcases h.bin_isBinary k with hy0 | hy1
  · exfalso; rw [hx, mul_one] at hle; rw [hy0, mul_zero] at hcap; linarith [hw i]
  · exact hy1

private theorem sum_diag_ite_one [DecidableEq ι] (i : ι) :
    (∑ k : ι, if i = k then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hne
    split_ifs with h
    · exact (hne h.symm).elim
    · rfl
  · intro h; exact (h (Finset.mem_univ i)).elim

private theorem sum_weight_diag_ite [DecidableEq ι] (w : ι → ℝ) (k : ι) :
    (∑ i : ι, w i * if i = k then (1 : ℝ) else 0) = w k := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hne
    split_ifs with h
    · exact (hne h).elim
    · simp
  · intro h; exact (h (Finset.mem_univ k)).elim

/-- Under `0 < w i` and `0 ≤ W`, $\mathrm{F_{QP}}$ is feasible iff `∀ i, w i ≤ W`. -/
theorem exists_isFQPFeasible_iff {w : ι → ℝ} {W : ℝ}
    (hw : ∀ i : ι, 0 < w i) (hW : 0 ≤ W) :
    (∃ x : ι → ι → ℝ, ∃ y : ι → ℝ, IsFQPFeasible w W x y) ↔ ∀ i : ι, w i ≤ W := by
  classical
  constructor
  · rintro ⟨x, y, hfeas⟩ i
    obtain ⟨k, hk, -⟩ := existsUnique_bin_of_isFQPFeasible hfeas i
    have hle := Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (le_of_lt (hw j)) (hfeas.assign_isBinary j k).nonneg)
      (Finset.mem_univ i)
    have hy : W * y k ≤ W * 1 := mul_le_mul_of_nonneg_left (hfeas.bin_isBinary k).le_one hW
    rw [hk, mul_one] at hle; linarith [hfeas.capacity_le k]
  · intro hwW
    exact ⟨fun i k ↦ if i = k then 1 else 0, fun _ ↦ 1, sum_diag_ite_one,
      fun k ↦ by rw [sum_weight_diag_ite, mul_one]; exact hwW k,
      fun _ _ ↦ Optimization.isBinary_ite _, fun _ ↦ Optimization.isBinary_one⟩

/-- Permuting bin indices via `σ : Equiv.Perm ι` preserves $\mathrm{F_{QP}}$ feasibility. -/
theorem IsFQPFeasible.permBins {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ} {y : ι → ℝ}
    (h : IsFQPFeasible w W x y) (σ : Equiv.Perm ι) :
    IsFQPFeasible w W (fun i k ↦ x i (σ k)) (fun k ↦ y (σ k)) :=
  ⟨fun i ↦ by rw [Equiv.sum_comp σ (fun k ↦ x i k)]; exact h.sum_assign_eq_one i,
   fun k ↦ h.capacity_le (σ k), fun i k ↦ h.assign_isBinary i (σ k), fun k ↦ h.bin_isBinary (σ k)⟩

/-- Bin-index permutation invariance of `IsFQPFeasible`. -/
theorem isFQPFeasible_permBins_iff (w : ι → ℝ) (W : ℝ)
    (x : ι → ι → ℝ) (y : ι → ℝ) (σ : Equiv.Perm ι) :
    IsFQPFeasible w W (fun i k ↦ x i (σ k)) (fun k ↦ y (σ k)) ↔ IsFQPFeasible w W x y :=
  ⟨fun h ↦ by simpa using h.permBins σ.symm, fun h ↦ h.permBins σ⟩

end QuadraticFeasibility

section QuadraticObjective
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Objective function of the binary quadratic formulation $\mathrm{F_{QP}}$. -/
def fqpObj (α : ℝ) (d : ι → ι → ℝ) (x : ι → ι → ℝ) (y : ι → ℝ) : ℝ :=
  α * ∑ k : ι, y k + ∑ k : ι, ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * x i k * x j k

/-- Definitional unfolding of `fqpObj`. -/
theorem fqpObj_def (α : ℝ) (d : ι → ι → ℝ) (x : ι → ι → ℝ) (y : ι → ℝ) :
    fqpObj α d x y =
      α * ∑ k : ι, y k +
        ∑ k : ι, ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * x i k * x j k := rfl

/-- Rearranges `fqpObj` by summing over ordered item pairs `i < j` outside the bin sum. -/
theorem fqpObj_eq_sum_pairs (α : ℝ) (d : ι → ι → ℝ) (x : ι → ι → ℝ) (y : ι → ℝ) :
    fqpObj α d x y =
      α * ∑ k : ι, y k +
        ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * ∑ k : ι, x i k * x j k := by
  rw [fqpObj_def, Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Global optimality predicate for $\mathrm{F_{QP}}$. -/
def IsFQPOptimal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (x : ι → ι → ℝ) (y : ι → ℝ) : Prop :=
  IsFQPFeasible w W x y ∧ ∀ x' y', IsFQPFeasible w W x' y' → fqpObj α d x y ≤ fqpObj α d x' y'

/-- Definitional unfolding of `IsFQPOptimal`. -/
theorem isFQPOptimal_def (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (x : ι → ι → ℝ) (y : ι → ℝ) :
    IsFQPOptimal α w W d x y =
      (IsFQPFeasible w W x y ∧
        ∀ x' y', IsFQPFeasible w W x' y' → fqpObj α d x y ≤ fqpObj α d x' y') := rfl

/-- Set of objective values attained by feasible solutions of $\mathrm{F_{QP}}$. -/
def fqpFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ x y, IsFQPFeasible w W x y ∧ fqpObj α d x y = v}

/-- Membership characterization for `fqpFeasibleObjSet`. -/
@[simp, grind =]
theorem mem_fqpFeasibleObjSet_iff (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) (v : ℝ) :
    v ∈ fqpFeasibleObjSet α w W d ↔ ∃ x y, IsFQPFeasible w W x y ∧ fqpObj α d x y = v := Iff.rfl

/-- Optimal objective value of $\mathrm{F_{QP}}$. -/
noncomputable def fqpOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sInf (fqpFeasibleObjSet α w W d)

/-- Definitional unfolding of `fqpOptVal`. -/
theorem fqpOptVal_def (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    fqpOptVal α w W d = sInf (fqpFeasibleObjSet α w W d) := rfl

/-- `fqpFeasibleObjSet` is finite because `x` and `y` take binary values on finite index types. -/
theorem fqpFeasibleObjSet_finite (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    (fqpFeasibleObjSet α w W d).Finite := by
  classical
  let decode : ((ι × ι → Bool) × (ι → Bool)) → ℝ := fun p ↦
    fqpObj α d (fun i k ↦ if p.1 (i, k) then 1 else 0) (fun k ↦ if p.2 k then 1 else 0)
  refine (Set.finite_range decode).subset ?_
  rintro v ⟨x, y, hfeas, rfl⟩
  refine ⟨(fun ik ↦ decide (x ik.1 ik.2 = 1), fun k ↦ decide (y k = 1)), ?_⟩
  simp only [decode, decide_eq_true_eq]; congr 1
  · ext i k; rcases hfeas.assign_isBinary i k with h0 | h1 <;> [rw [h0]; rw [h1]] <;> simp
  · ext k; rcases hfeas.bin_isBinary k with h0 | h1 <;> [rw [h0]; rw [h1]] <;> simp

/-- The feasible objective value set of $\mathrm{F_{QP}}$ is bounded below. -/
theorem bddBelow_fqpFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    BddBelow (fqpFeasibleObjSet α w W d) := (fqpFeasibleObjSet_finite α w W d).bddBelow

/-- Every optimal solution of $\mathrm{F_{QP}}$ attains `fqpOptVal`. -/
theorem IsFQPOptimal.fqpObj_eq_fqpOptVal {α : ℝ} {w : ι → ℝ} {W : ℝ} {d : ι → ι → ℝ}
    {x : ι → ι → ℝ} {y : ι → ℝ} (h : IsFQPOptimal α w W d x y) :
    fqpObj α d x y = fqpOptVal α w W d := by
  rw [fqpOptVal_def]
  refine le_antisymm (le_csInf ⟨fqpObj α d x y, x, y, h.1, rfl⟩ ?_)
    (csInf_le (bddBelow_fqpFeasibleObjSet α w W d) ⟨x, y, h.1, rfl⟩)
  rintro v ⟨x', y', hf, rfl⟩; exact h.2 x' y' hf

/-- Whenever $\mathrm{F_{QP}}$ is feasible, a global optimal solution exists and attains
`fqpOptVal`. -/
theorem exists_isFQPOptimal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (hfeas : ∃ x : ι → ι → ℝ, ∃ y : ι → ℝ, IsFQPFeasible w W x y) :
    ∃ x y, IsFQPOptimal α w W d x y ∧ fqpObj α d x y = fqpOptVal α w W d := by
  rcases hfeas with ⟨x₀, y₀, h₀⟩
  have hne : (fqpFeasibleObjSet α w W d).Nonempty := ⟨fqpObj α d x₀ y₀, x₀, y₀, h₀, rfl⟩
  rcases hne.csInf_mem (fqpFeasibleObjSet_finite α w W d) with ⟨x, y, hxy, hv⟩
  exact ⟨x, y, ⟨hxy, fun x' y' hxy' ↦ hv ▸ csInf_le (bddBelow_fqpFeasibleObjSet α w W d)
    ⟨x', y', hxy', rfl⟩⟩, hv⟩

/-- Permuting bin indices via `σ : Equiv.Perm ι` leaves `fqpObj` unchanged. -/
theorem fqpObj_permBins (α : ℝ) (d : ι → ι → ℝ) (x : ι → ι → ℝ) (y : ι → ℝ)
    (σ : Equiv.Perm ι) :
    fqpObj α d (fun i k ↦ x i (σ k)) (fun k ↦ y (σ k)) = fqpObj α d x y := by
  rw [fqpObj_def, fqpObj_def]
  congr 1
  · rw [Equiv.sum_comp σ y]
  · exact Equiv.sum_comp σ fun k ↦ ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * x i k * x j k

end QuadraticObjective

/-! ### Classical optimization special cases -/

section ConflictPrimitives
variable {ι : Type*}

/-- Dissimilarity function assigning penalty `M` to conflicting pairs in `G` and `0` otherwise. -/
noncomputable def conflictDissim (G : SimpleGraph ι) (M : ℝ) (i j : ι) : ℝ :=
  @ite ℝ (G.Adj i j) (Classical.propDecidable (G.Adj i j)) M 0

/-- On adjacent vertices in `G`, `conflictDissim G M` evaluates to `M`. -/
@[simp, grind =]
theorem conflictDissim_of_adj {G : SimpleGraph ι} {M : ℝ} {i j : ι} (h : G.Adj i j) :
    conflictDissim G M i j = M := by
  unfold conflictDissim; split_ifs; rfl

/-- On non-adjacent vertices in `G`, `conflictDissim G M` evaluates to `0`. -/
@[simp, grind =]
theorem conflictDissim_of_not_adj {G : SimpleGraph ι} {M : ℝ} {i j : ι} (h : ¬ G.Adj i j) :
    conflictDissim G M i j = 0 := by
  unfold conflictDissim; split_ifs; rfl

/-- An assignment `x` is conflict-free wrt `G` if no bin contains adjacent items. -/
def IsConflictFree (G : SimpleGraph ι) (x : ι → ι → ℝ) : Prop :=
  ∀ k i j : ι, G.Adj i j → x i k * x j k = 0

/-- Definitional unfolding of `IsConflictFree`. -/
theorem isConflictFree_def (G : SimpleGraph ι) (x : ι → ι → ℝ) :
    IsConflictFree G x = (∀ k i j : ι, G.Adj i j → x i k * x j k = 0) := rfl

/-- Equivalence characterization of `IsConflictFree`. -/
@[simp, grind =]
theorem isConflictFree_iff (G : SimpleGraph ι) (x : ι → ι → ℝ) :
    IsConflictFree G x ↔ ∀ k i j : ι, G.Adj i j → x i k * x j k = 0 := Iff.rfl

end ConflictPrimitives

section SpecialCases
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Classical Bin Packing (`α = 1`, `d = 0`): `fqpObj` equals the used-bin count `∑ k, y k`. -/
@[simp, grind =]
theorem fqpObj_bpp (x : ι → ι → ℝ) (y : ι → ℝ) :
    fqpObj 1 (0 : ι → ι → ℝ) x y = ∑ k : ι, y k := by simp [fqpObj_def]

/-- For `α = 1` and `d = 0`, `IsFQPOptimal` minimizes the number of used bins. -/
theorem isFQPOptimal_bpp_iff (w : ι → ℝ) (W : ℝ) (x : ι → ι → ℝ) (y : ι → ℝ) :
    IsFQPOptimal 1 w W 0 x y ↔
      IsFQPFeasible w W x y ∧ ∀ x' y', IsFQPFeasible w W x' y' → ∑ k : ι, y k ≤ ∑ k : ι, y' k := by
  simp [isFQPOptimal_def]

/-- On conflict-free assignments, `fqpObj α (conflictDissim G M) x y = α * ∑ k, y k`. -/
theorem fqpObj_conflictDissim_eq_of_isConflictFree (α : ℝ) (G : SimpleGraph ι) (M : ℝ)
    {x : ι → ι → ℝ} (y : ι → ℝ) (hcf : IsConflictFree G x) :
    fqpObj α (conflictDissim G M) x y = α * ∑ k : ι, y k := by
  rw [fqpObj_def]
  suffices hzero : (∑ k : ι, ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·),
      conflictDissim G M i j * x i k * x j k) = 0 by linarith
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  classical
  by_cases hadj : G.Adj i j
  · rw [conflictDissim_of_adj hadj, mul_assoc, hcf k i j hadj, mul_zero]
  · rw [conflictDissim_of_not_adj hadj, zero_mul, zero_mul]

/-- On conflict-free assignments with `α = 1`, `fqpObj` equals `∑ k, y k`. -/
theorem fqpObj_one_conflictDissim_eq_sum_of_isConflictFree (G : SimpleGraph ι) (M : ℝ)
    {x : ι → ι → ℝ} (y : ι → ℝ) (hcf : IsConflictFree G x) :
    fqpObj 1 (conflictDissim G M) x y = ∑ k : ι, y k := by
  rw [fqpObj_conflictDissim_eq_of_isConflictFree 1 G M y hcf, one_mul]

/-- When `0 ≤ α` and `α * card ι < M`, a feasible `(x, y)` satisfies
`fqpObj α (conflictDissim G M) x y ≤ α * card ι` if and only if `(x, y)` is conflict-free. -/
theorem fqpObj_conflictDissim_le_iff {α : ℝ} {w : ι → ℝ} {W : ℝ}
    (G : SimpleGraph ι) {M : ℝ} {x : ι → ι → ℝ} {y : ι → ℝ}
    (hfeas : IsFQPFeasible w W x y) (hα : 0 ≤ α) (hM : α * (Fintype.card ι : ℝ) < M) :
    fqpObj α (conflictDissim G M) x y ≤ α * (Fintype.card ι : ℝ) ↔
      ∀ k i j : ι, G.Adj i j → x i k * x j k = 0 := by
  have hM0 : 0 ≤ M := by
    linarith [mul_nonneg hα (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)]
  constructor
  · intro hobj k₀ i₀ j₀ hadj
    by_contra hprod
    have hone : x i₀ k₀ * x j₀ k₀ = 1 :=
      ((hfeas.assign_isBinary i₀ k₀).mul (hfeas.assign_isBinary j₀ k₀)).eq_one_of_ne_zero hprod
    obtain ⟨u, v, huv, hadj_uv, hone_uv⟩ : ∃ u v, u < v ∧ G.Adj u v ∧ x u k₀ * x v k₀ = 1 := by
      rcases lt_trichotomy i₀ j₀ with hlt | rfl | hgt
      · exact ⟨i₀, j₀, hlt, hadj, hone⟩
      · exact (G.ne_of_adj hadj rfl).elim
      · exact ⟨j₀, i₀, hgt, hadj.symm, by rw [mul_comm, hone]⟩
    have hterm : ∀ k i j : ι, 0 ≤ conflictDissim G M i j * x i k * x j k := fun k i j ↦ by
      classical
      have hd : 0 ≤ conflictDissim G M i j := by
        by_cases h : G.Adj i j <;> [rw [conflictDissim_of_adj h]; rw [conflictDissim_of_not_adj h]]
        exact hM0
      exact mul_nonneg (mul_nonneg hd (hfeas.assign_isBinary i k).nonneg)
        (hfeas.assign_isBinary j k).nonneg
    have hinner :
        M ≤ ∑ j ∈ Finset.univ.filter (u < ·), conflictDissim G M u j * x u k₀ * x j k₀ := by
      have hle := Finset.single_le_sum (f := fun j ↦ conflictDissim G M u j * x u k₀ * x j k₀)
        (fun j _ ↦ hterm k₀ u j) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩)
      rwa [conflictDissim_of_adj hadj_uv, mul_assoc, hone_uv, mul_one] at hle
    have houter : M ≤ ∑ k : ι, ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·),
        conflictDissim G M i j * x i k * x j k :=
      (hinner.trans (Finset.single_le_sum
        (f := fun i ↦ ∑ j ∈ Finset.univ.filter (i < ·), conflictDissim G M i j * x i k₀ * x j k₀)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm k₀ i j) (Finset.mem_univ u))).trans
        (Finset.single_le_sum
          (f := fun k ↦ ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·),
            conflictDissim G M i j * x i k * x j k)
          (fun k _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm k i j)
          (Finset.mem_univ k₀))
    have hy0 : 0 ≤ α * ∑ k : ι, y k :=
      mul_nonneg hα (Finset.sum_nonneg fun k _ ↦ (hfeas.bin_isBinary k).nonneg)
    rw [fqpObj_def] at hobj; linarith
  · intro hcf
    rw [fqpObj_conflictDissim_eq_of_isConflictFree α G M y hcf]
    exact mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum fun k _ ↦ (hfeas.bin_isBinary k).le_one).trans_eq (by simp)) hα

/-- Unit-cost BPPC specialization (`α = 1`, `card ι < M`). -/
theorem fqpObj_one_conflictDissim_le_iff {w : ι → ℝ} {W : ℝ}
    (G : SimpleGraph ι) {M : ℝ} {x : ι → ι → ℝ} {y : ι → ℝ}
    (hfeas : IsFQPFeasible w W x y) (hM : (Fintype.card ι : ℝ) < M) :
    fqpObj 1 (conflictDissim G M) x y ≤ (Fintype.card ι : ℝ) ↔ IsConflictFree G x := by
  simpa [isConflictFree_iff] using
    fqpObj_conflictDissim_le_iff G hfeas (by norm_num : (0 : ℝ) ≤ 1) (by linarith)

/-- Capacitated clustering (`α = 0`): `fqpObj` equals the pure within-bin dissimilarity sum. -/
@[simp, grind =]
theorem fqpObj_clustering (d : ι → ι → ℝ) (x : ι → ι → ℝ) (y : ι → ℝ) :
    fqpObj 0 d x y =
      ∑ k : ι, ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * x i k * x j k := by
  simp [fqpObj_def]

end SpecialCases

/-! ### Fortet–Glover–Woolsey formulation $\mathrm{F_{FGW}}$ and sign-based reductions -/

section FGWFormulation
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Linearized objective function of $\mathrm{F_{FGW}}$. -/
def ffgwObj (α : ℝ) (d : ι → ι → ℝ) (y : ι → ℝ) (xHat : ι → ι → ι → ℝ) : ℝ :=
  α * ∑ k : ι, y k + ∑ k : ι, ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * xHat i j k

/-- Definitional unfolding of `ffgwObj`. -/
theorem ffgwObj_def (α : ℝ) (d : ι → ι → ℝ) (y : ι → ℝ) (xHat : ι → ι → ι → ℝ) :
    ffgwObj α d y xHat =
      α * ∑ k : ι, y k +
        ∑ k : ι, ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * xHat i j k := rfl

/-- Feasibility predicate for the Fortet–Glover–Woolsey formulation $\mathrm{F_{FGW}}$. -/
def IsFFGWFeasible (w : ι → ℝ) (W : ℝ)
    (x : ι → ι → ℝ) (y : ι → ℝ) (xHat : ι → ι → ι → ℝ) : Prop :=
  IsFQPFeasible w W x y ∧
  (∀ i j k : ι, i < j → xHat i j k ≤ x i k) ∧ (∀ i j k : ι, i < j → xHat i j k ≤ x j k) ∧
  (∀ i j k : ι, i < j → x i k + x j k - xHat i j k ≤ 1) ∧
  (∀ i j k : ι, i < j → Optimization.IsBinary (xHat i j k))

/-- Definitional unfolding of `IsFFGWFeasible`. -/
theorem isFFGWFeasible_def (w : ι → ℝ) (W : ℝ)
    (x : ι → ι → ℝ) (y : ι → ℝ) (xHat : ι → ι → ι → ℝ) :
    IsFFGWFeasible w W x y xHat =
      (IsFQPFeasible w W x y ∧
       (∀ i j k : ι, i < j → xHat i j k ≤ x i k) ∧ (∀ i j k : ι, i < j → xHat i j k ≤ x j k) ∧
       (∀ i j k : ι, i < j → x i k + x j k - xHat i j k ≤ 1) ∧
       (∀ i j k : ι, i < j → Optimization.IsBinary (xHat i j k))) := rfl

/-- Equivalence characterization of `IsFFGWFeasible`. -/
@[simp, grind =]
theorem isFFGWFeasible_iff (w : ι → ℝ) (W : ℝ)
    (x : ι → ι → ℝ) (y : ι → ℝ) (xHat : ι → ι → ι → ℝ) :
    IsFFGWFeasible w W x y xHat ↔
      IsFQPFeasible w W x y ∧
      (∀ i j k : ι, i < j → xHat i j k ≤ x i k) ∧ (∀ i j k : ι, i < j → xHat i j k ≤ x j k) ∧
      (∀ i j k : ι, i < j → x i k + x j k - xHat i j k ≤ 1) ∧
      (∀ i j k : ι, i < j → Optimization.IsBinary (xHat i j k)) := Iff.rfl

/-- Global optimality predicate for $\mathrm{F_{FGW}}$. -/
def IsFFGWOptimal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (x : ι → ι → ℝ) (y : ι → ℝ) (xHat : ι → ι → ι → ℝ) : Prop :=
  IsFFGWFeasible w W x y xHat ∧
    ∀ x' y' xHat', IsFFGWFeasible w W x' y' xHat' → ffgwObj α d y xHat ≤ ffgwObj α d y' xHat'

/-- Set of objective values attained by feasible solutions of $\mathrm{F_{FGW}}$. -/
def ffgwFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ x y xHat, IsFFGWFeasible w W x y xHat ∧ ffgwObj α d y xHat = v}

/-- Optimal objective value of $\mathrm{F_{FGW}}$. -/
noncomputable def ffgwOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sInf (ffgwFeasibleObjSet α w W d)

/-- Continuous LP relaxation feasibility predicate for $\mathrm{F_{FGW}}$. -/
def IsFFGWLPFeasible (w : ι → ℝ) (W : ℝ)
    (x : ι → ι → ℝ) (y : ι → ℝ) (xHat : ι → ι → ι → ℝ) : Prop :=
  (∀ i : ι, ∑ k : ι, x i k = 1) ∧ (∀ k : ι, ∑ i : ι, w i * x i k ≤ W * y k) ∧
  (∀ i k : ι, 0 ≤ x i k ∧ x i k ≤ 1) ∧ (∀ k : ι, 0 ≤ y k ∧ y k ≤ 1) ∧
  (∀ i j k : ι, i < j → xHat i j k ≤ x i k) ∧ (∀ i j k : ι, i < j → xHat i j k ≤ x j k) ∧
  (∀ i j k : ι, i < j → x i k + x j k - xHat i j k ≤ 1) ∧
  (∀ i j k : ι, i < j → 0 ≤ xHat i j k ∧ xHat i j k ≤ 1)

/-- Equivalence characterization of `IsFFGWLPFeasible`. -/
@[simp, grind =]
theorem isFFGWLPFeasible_iff (w : ι → ℝ) (W : ℝ)
    (x : ι → ι → ℝ) (y : ι → ℝ) (xHat : ι → ι → ι → ℝ) :
    IsFFGWLPFeasible w W x y xHat ↔
      (∀ i : ι, ∑ k : ι, x i k = 1) ∧ (∀ k : ι, ∑ i : ι, w i * x i k ≤ W * y k) ∧
      (∀ i k : ι, 0 ≤ x i k ∧ x i k ≤ 1) ∧ (∀ k : ι, 0 ≤ y k ∧ y k ≤ 1) ∧
      (∀ i j k : ι, i < j → xHat i j k ≤ x i k) ∧ (∀ i j k : ι, i < j → xHat i j k ≤ x j k) ∧
      (∀ i j k : ι, i < j → x i k + x j k - xHat i j k ≤ 1) ∧
      (∀ i j k : ι, i < j → 0 ≤ xHat i j k ∧ xHat i j k ≤ 1) := Iff.rfl

/-- Set of objective values attained by the continuous relaxation of $\mathrm{F_{FGW}}$. -/
def ffgwLPFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ x y xHat, IsFFGWLPFeasible w W x y xHat ∧ ffgwObj α d y xHat = v}

/-- Optimal objective value of the continuous relaxation of $\mathrm{F_{FGW}}$. -/
noncomputable def ffgwLPOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sInf (ffgwLPFeasibleObjSet α w W d)

/-- Every integer-feasible $\mathrm{F_{FGW}}$ solution is LP-feasible. -/
theorem IsFFGWFeasible.isFFGWLPFeasible {w : ι → ℝ} {W : ℝ}
    {x : ι → ι → ℝ} {y : ι → ℝ} {xHat : ι → ι → ι → ℝ}
    (h : IsFFGWFeasible w W x y xHat) : IsFFGWLPFeasible w W x y xHat :=
  ⟨h.1.sum_assign_eq_one, h.1.capacity_le,
    fun i k ↦ ⟨(h.1.assign_isBinary i k).nonneg, (h.1.assign_isBinary i k).le_one⟩,
    fun k ↦ ⟨(h.1.bin_isBinary k).nonneg, (h.1.bin_isBinary k).le_one⟩,
    h.2.1, h.2.2.1, h.2.2.2.1,
    fun i j k hij ↦ ⟨(h.2.2.2.2 i j k hij).nonneg, (h.2.2.2.2 i j k hij).le_one⟩⟩

/-- For binary `u, v`, the FGW linking inequalities plus `0 ≤ z` uniquely force `z = u * v`. -/
theorem ffgw_aux_eq_mul_of_isBinary {u v z : ℝ}
    (hu : Optimization.IsBinary u) (hv : Optimization.IsBinary v)
    (h1 : z ≤ u) (h2 : z ≤ v) (h3 : u + v - z ≤ 1) (h0 : 0 ≤ z) :
    z = u * v ∧ Optimization.IsBinary z := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact ⟨by linarith, Or.inl (by linarith)⟩
  · exact ⟨by linarith, Or.inl (by linarith)⟩
  · exact ⟨by linarith, Or.inl (by linarith)⟩
  · exact ⟨by linarith, Or.inr (by linarith)⟩

/-- On binary `u, v`, both `min u v` and `max 0 (u + v - 1)` equal `u * v`. -/
theorem binary_min_eq_max_eq_mul {u v : ℝ}
    (hu : Optimization.IsBinary u) (hv : Optimization.IsBinary v) :
    min u v = u * v ∧ max 0 (u + v - 1) = u * v := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num

/-- Every $\mathrm{F_{FGW}}$-feasible solution satisfies `xHat i j k = x i k * x j k` (`i < j`). -/
theorem IsFFGWFeasible.xHat_eq_mul {w : ι → ℝ} {W : ℝ}
    {x : ι → ι → ℝ} {y : ι → ℝ} {xHat : ι → ι → ι → ℝ}
    (h : IsFFGWFeasible w W x y xHat) {i j : ι} (hij : i < j) (k : ι) :
    xHat i j k = x i k * x j k :=
  (ffgw_aux_eq_mul_of_isBinary (h.1.assign_isBinary i k) (h.1.assign_isBinary j k)
    (h.2.1 i j k hij) (h.2.2.1 i j k hij) (h.2.2.2.1 i j k hij)
    (h.2.2.2.2 i j k hij).nonneg).1

/-- On any $\mathrm{F_{FGW}}$-feasible triple, `ffgwObj` equals `fqpObj`. -/
theorem IsFFGWFeasible.ffgwObj_eq_fqpObj {w : ι → ℝ} {W : ℝ}
    {x : ι → ι → ℝ} {y : ι → ℝ} {xHat : ι → ι → ι → ℝ}
    (h : IsFFGWFeasible w W x y xHat) (α : ℝ) (d : ι → ι → ℝ) :
    ffgwObj α d y xHat = fqpObj α d x y := by
  rw [ffgwObj_def, fqpObj_def]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j hj ↦ ?_
  rw [h.xHat_eq_mul (Finset.mem_filter.mp hj).2 k, mul_assoc]

/-- Lifting `(x, y)` via `xHat i j k := x i k * x j k` yields an $\mathrm{F_{FGW}}$-feasible
triple. -/
theorem IsFQPFeasible.isFFGWFeasible_mul {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ} {y : ι → ℝ}
    (h : IsFQPFeasible w W x y) :
    IsFFGWFeasible w W x y (fun i j k ↦ x i k * x j k) := by
  refine ⟨h, fun i j k _ ↦ ?_, fun i j k _ ↦ ?_, fun i j k _ ↦ ?_,
    fun i j k _ ↦ (h.assign_isBinary i k).mul (h.assign_isBinary j k)⟩
  · exact mul_le_of_le_one_right (h.assign_isBinary i k).nonneg (h.assign_isBinary j k).le_one
  · exact mul_le_of_le_one_left (h.assign_isBinary j k).nonneg (h.assign_isBinary i k).le_one
  · rcases h.assign_isBinary i k with hi | hi <;>
      rcases h.assign_isBinary j k with hj | hj <;> simp [hi, hj]

/-- Exactness of $\mathrm{F_{FGW}}$: `(x, y)` is $\mathrm{F_{QP}}$-optimal iff its product lift is
$\mathrm{F_{FGW}}$-optimal. -/
theorem isFQPOptimal_iff_isFFGWOptimal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (x : ι → ι → ℝ) (y : ι → ℝ) :
    IsFQPOptimal α w W d x y ↔ IsFFGWOptimal α w W d x y (fun i j k ↦ x i k * x j k) :=
  ⟨fun ⟨hf, ho⟩ ↦ ⟨hf.isFFGWFeasible_mul, fun x' y' _ hf' ↦ by
     rw [hf.isFFGWFeasible_mul.ffgwObj_eq_fqpObj, hf'.ffgwObj_eq_fqpObj]; exact ho x' y' hf'.1⟩,
   fun ⟨hf, ho⟩ ↦ ⟨hf.1, fun x' y' hf' ↦ by
     have hle := ho x' y' _ hf'.isFFGWFeasible_mul
     rwa [hf.ffgwObj_eq_fqpObj, hf'.isFFGWFeasible_mul.ffgwObj_eq_fqpObj] at hle⟩⟩

/-- The feasible objective value sets of $\mathrm{F_{FGW}}$ and $\mathrm{F_{QP}}$ coincide. -/
theorem ffgwFeasibleObjSet_eq_fqpFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    ffgwFeasibleObjSet α w W d = fqpFeasibleObjSet α w W d := by
  ext v; constructor
  · rintro ⟨x, y, _, hf, rfl⟩; exact ⟨x, y, hf.1, (hf.ffgwObj_eq_fqpObj α d).symm⟩
  · rintro ⟨x, y, hf, rfl⟩
    exact ⟨x, y, _, hf.isFFGWFeasible_mul, hf.isFFGWFeasible_mul.ffgwObj_eq_fqpObj α d⟩

/-- The optimal objective values of $\mathrm{F_{FGW}}$ and $\mathrm{F_{QP}}$ are equal. -/
theorem ffgwOptVal_eq_fqpOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    ffgwOptVal α w W d = fqpOptVal α w W d := by
  rw [ffgwOptVal, fqpOptVal, ffgwFeasibleObjSet_eq_fqpFeasibleObjSet]

/-- Sign-reduced $\mathrm{F_{FGW}}$ feasibility predicate eliminating redundant constraints by the
sign of `d i j`. -/
def IsFFGWReducedFeasible (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (x : ι → ι → ℝ) (y : ι → ℝ) (xHat : ι → ι → ι → ℝ) : Prop :=
  IsFQPFeasible w W x y ∧
  (∀ i j k : ι, i < j → d i j < 0 → xHat i j k ≤ x i k ∧ xHat i j k ≤ x j k) ∧
  (∀ i j k : ι, i < j → 0 < d i j → x i k + x j k - xHat i j k ≤ 1) ∧
  (∀ i j k : ι, i < j → d i j ≠ 0 → 0 ≤ xHat i j k)

/-- Equivalence characterization of `IsFFGWReducedFeasible`. -/
@[simp, grind =]
theorem isFFGWReducedFeasible_iff (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (x : ι → ι → ℝ) (y : ι → ℝ) (xHat : ι → ι → ι → ℝ) :
    IsFFGWReducedFeasible w W d x y xHat ↔
      IsFQPFeasible w W x y ∧
      (∀ i j k : ι, i < j → d i j < 0 → xHat i j k ≤ x i k ∧ xHat i j k ≤ x j k) ∧
      (∀ i j k : ι, i < j → 0 < d i j → x i k + x j k - xHat i j k ≤ 1) ∧
      (∀ i j k : ι, i < j → d i j ≠ 0 → 0 ≤ xHat i j k) := Iff.rfl

/-- Global optimality predicate for the sign-reduced $\mathrm{F_{FGW}}$ formulation. -/
def IsFFGWReducedOptimal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (x : ι → ι → ℝ) (y : ι → ℝ) (xHat : ι → ι → ι → ℝ) : Prop :=
  IsFFGWReducedFeasible w W d x y xHat ∧
    ∀ x' y' xHat', IsFFGWReducedFeasible w W d x' y' xHat' →
      ffgwObj α d y xHat ≤ ffgwObj α d y' xHat'

/-- Set of objective values attained by the sign-reduced $\mathrm{F_{FGW}}$ formulation. -/
def ffgwReducedFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ x y xHat, IsFFGWReducedFeasible w W d x y xHat ∧ ffgwObj α d y xHat = v}

/-- Optimal objective value of the sign-reduced $\mathrm{F_{FGW}}$ formulation. -/
noncomputable def ffgwReducedOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sInf (ffgwReducedFeasibleObjSet α w W d)

/-- Every reduced-feasible triple `(x, y, xHat)` satisfies `fqpObj α d x y ≤ ffgwObj α d y xHat`. -/
theorem fqpObj_le_ffgwObj_of_isFFGWReducedFeasible (α : ℝ) {w : ι → ℝ} {W : ℝ} {d : ι → ι → ℝ}
    {x : ι → ι → ℝ} {y : ι → ℝ} {xHat : ι → ι → ι → ℝ}
    (h : IsFFGWReducedFeasible w W d x y xHat) :
    fqpObj α d x y ≤ ffgwObj α d y xHat := by
  rw [fqpObj_def, ffgwObj_def]
  refine add_le_add_right
    (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_) _
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have hbm := binary_min_eq_max_eq_mul (h.1.assign_isBinary i k) (h.1.assign_isBinary j k)
  rcases lt_trichotomy (d i j) 0 with hneg | hzero | hpos
  · have hup := h.2.1 i j k hij hneg
    have hle : xHat i j k ≤ x i k * x j k := by rw [← hbm.1]; exact le_min hup.1 hup.2
    rw [mul_assoc]; exact mul_le_mul_of_nonpos_left hle (le_of_lt hneg)
  · rw [hzero]; simp
  · have hlow : x i k + x j k - 1 ≤ xHat i j k := by linarith [h.2.2.1 i j k hij hpos]
    have hge : x i k * x j k ≤ xHat i j k := by
      rw [← hbm.2]; exact max_le (h.2.2.2 i j k hij (ne_of_gt hpos)) hlow
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hge (le_of_lt hpos)

/-- Choosing `xHat* i j k := min (x i k) (x j k)` is reduced-feasible and achieves `fqpObj`. -/
theorem isFFGWReducedFeasible_min {w : ι → ℝ} {W : ℝ} (d : ι → ι → ℝ) (α : ℝ)
    {x : ι → ι → ℝ} {y : ι → ℝ} (h : IsFQPFeasible w W x y) :
    IsFFGWReducedFeasible w W d x y (fun i j k ↦ min (x i k) (x j k)) ∧
      ffgwObj α d y (fun i j k ↦ min (x i k) (x j k)) = fqpObj α d x y := by
  refine ⟨⟨h, fun _ _ _ _ _ ↦ ⟨min_le_left _ _, min_le_right _ _⟩, fun i j k _ _ ↦ ?_,
    fun i j k _ _ ↦ le_min (h.assign_isBinary i k).nonneg (h.assign_isBinary j k).nonneg⟩, ?_⟩
  · have hbm := binary_min_eq_max_eq_mul (h.assign_isBinary i k) (h.assign_isBinary j k)
    have hge : x i k + x j k - 1 ≤ min (x i k) (x j k) := by
      rw [hbm.1, ← hbm.2]; exact le_max_right _ _
    linarith
  · rw [ffgwObj_def, fqpObj_def]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(binary_min_eq_max_eq_mul (h.assign_isBinary i k) (h.assign_isBinary j k)).1, mul_assoc]

/-- `ffgwReducedFeasibleObjSet` is bounded below. -/
theorem bddBelow_ffgwReducedFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    BddBelow (ffgwReducedFeasibleObjSet α w W d) := by
  obtain ⟨lb, hlb⟩ := bddBelow_fqpFeasibleObjSet α w W d
  refine ⟨lb, ?_⟩
  rintro _ ⟨x, y, _, hred, rfl⟩
  exact (hlb ⟨x, y, hred.1, rfl⟩).trans (fqpObj_le_ffgwObj_of_isFFGWReducedFeasible α hred)

/-- The sign-reduced $\mathrm{F_{FGW}}$ model has the exact same optimal value as
$\mathrm{F_{QP}}$. -/
theorem ffgwReducedOptVal_eq_fqpOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    ffgwReducedOptVal α w W d = fqpOptVal α w W d := by
  classical
  by_cases hfeas : ∃ x : ι → ι → ℝ, ∃ y : ι → ℝ, IsFQPFeasible w W x y
  · rcases hfeas with ⟨x₀, y₀, h₀⟩
    obtain ⟨hred₀, heq₀⟩ := isFFGWReducedFeasible_min d α h₀
    refine le_antisymm
      (csInf_le_csInf (bddBelow_ffgwReducedFeasibleObjSet α w W d)
        ⟨fqpObj α d x₀ y₀, x₀, y₀, h₀, rfl⟩ ?_)
      (le_csInf ⟨fqpObj α d x₀ y₀, x₀, y₀, _, hred₀, heq₀⟩ ?_)
    · rintro _ ⟨x, y, hxy, rfl⟩
      obtain ⟨hred, heq⟩ := isFFGWReducedFeasible_min d α hxy
      exact ⟨x, y, _, hred, heq⟩
    · rintro _ ⟨x, y, _, hred, rfl⟩
      exact (csInf_le (bddBelow_fqpFeasibleObjSet α w W d) ⟨x, y, hred.1, rfl⟩).trans
        (fqpObj_le_ffgwObj_of_isFFGWReducedFeasible α hred)
  · have hemp1 : fqpFeasibleObjSet α w W d = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨x, y, hxy, _⟩ ↦ hfeas ⟨x, y, hxy⟩
    have hemp2 : ffgwReducedFeasibleObjSet α w W d = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨x, y, _, hred, _⟩ ↦ hfeas ⟨x, y, hred.1⟩
    rw [ffgwReducedOptVal, fqpOptVal, hemp1, hemp2]

end FGWFormulation

/-! ### Symmetry-breaking inequalities and $\mathrm{FGW^{+SB}}$ -/

section SymmetryPredicate
variable {ι : Type*} [LinearOrder ι]

/-- Delorme–Iori–Martello symmetry-breaking inequalities (`x i k = 0` for `i < k` and
`x j i ≤ x i i` for `i < j`). -/
def IsSymmetryBroken (x : ι → ι → ℝ) : Prop :=
  (∀ i k : ι, i < k → x i k = 0) ∧ (∀ i j : ι, i < j → x j i ≤ x i i)

/-- Definitional unfolding of `IsSymmetryBroken`. -/
theorem isSymmetryBroken_def (x : ι → ι → ℝ) :
    IsSymmetryBroken x =
      ((∀ i k : ι, i < k → x i k = 0) ∧ (∀ i j : ι, i < j → x j i ≤ x i i)) := rfl

/-- Equivalence characterization of `IsSymmetryBroken`. -/
@[simp, grind =]
theorem isSymmetryBroken_iff (x : ι → ι → ℝ) :
    IsSymmetryBroken x ↔
      (∀ i k : ι, i < k → x i k = 0) ∧ (∀ i j : ι, i < j → x j i ≤ x i i) := Iff.rfl

end SymmetryPredicate

section SymmetryBreaking
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Feasibility predicate for $\mathrm{F_{QP}}$ with `y k = x k k` and `IsSymmetryBroken x`. -/
def IsFQPSymmFeasible (w : ι → ℝ) (W : ℝ) (x : ι → ι → ℝ) : Prop :=
  (∀ i : ι, ∑ k : ι, x i k = 1) ∧ (∀ k : ι, ∑ i : ι, w i * x i k ≤ W * x k k) ∧
  (∀ i k : ι, Optimization.IsBinary (x i k)) ∧ IsSymmetryBroken x

/-- Definitional unfolding of `IsFQPSymmFeasible`. -/
theorem isFQPSymmFeasible_def (w : ι → ℝ) (W : ℝ) (x : ι → ι → ℝ) :
    IsFQPSymmFeasible w W x =
      ((∀ i : ι, ∑ k : ι, x i k = 1) ∧ (∀ k : ι, ∑ i : ι, w i * x i k ≤ W * x k k) ∧
       (∀ i k : ι, Optimization.IsBinary (x i k)) ∧ IsSymmetryBroken x) := rfl

/-- Equivalence characterization of `IsFQPSymmFeasible`. -/
@[simp, grind =]
theorem isFQPSymmFeasible_iff (w : ι → ℝ) (W : ℝ) (x : ι → ι → ℝ) :
    IsFQPSymmFeasible w W x ↔
      (∀ i : ι, ∑ k : ι, x i k = 1) ∧ (∀ k : ι, ∑ i : ι, w i * x i k ≤ W * x k k) ∧
      (∀ i k : ι, Optimization.IsBinary (x i k)) ∧ IsSymmetryBroken x := Iff.rfl

/-- Every symmetry-broken feasible assignment `x` induces an $\mathrm{F_{QP}}$-feasible pair. -/
theorem IsFQPSymmFeasible.isFQPFeasible {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ}
    (h : IsFQPSymmFeasible w W x) : IsFQPFeasible w W x (fun k ↦ x k k) :=
  ⟨h.1, h.2.1, h.2.2.1, fun k ↦ h.2.2.1 k k⟩

/-- In a symmetry-broken feasible assignment, `x j k = 1` implies `k ≤ j` and `x k k = 1`. -/
theorem IsFQPSymmFeasible.le_and_diag_eq_one_of_assign_eq_one {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ}
    (h : IsFQPSymmFeasible w W x) {j k : ι} (hx : x j k = 1) : k ≤ j ∧ x k k = 1 := by
  have hle : k ≤ j := by_contra fun hlt ↦ by linarith [h.2.2.2.1 j k (lt_of_not_ge hlt)]
  refine ⟨hle, ?_⟩
  rcases lt_or_eq_of_le hle with hlt | rfl
  · linarith [h.2.2.2.2 k j hlt, (h.2.2.1 k k).le_one]
  · exact hx

/-- Feasibility predicate for $\mathrm{FGW^{+SB}}$. -/
def IsFFGWSBFeasible (w : ι → ℝ) (W : ℝ)
    (x : ι → ι → ℝ) (xHat : ι → ι → ι → ℝ) : Prop :=
  IsFQPSymmFeasible w W x ∧
  (∀ i j k : ι, i < j → xHat i j k ≤ x i k) ∧ (∀ i j k : ι, i < j → xHat i j k ≤ x j k) ∧
  (∀ i j k : ι, i < j → x i k + x j k - xHat i j k ≤ 1) ∧
  (∀ i j k : ι, i < j → Optimization.IsBinary (xHat i j k))

/-- Equivalence characterization of `IsFFGWSBFeasible`. -/
@[simp, grind =]
theorem isFFGWSBFeasible_iff (w : ι → ℝ) (W : ℝ)
    (x : ι → ι → ℝ) (xHat : ι → ι → ι → ℝ) :
    IsFFGWSBFeasible w W x xHat ↔
      IsFQPSymmFeasible w W x ∧
      (∀ i j k : ι, i < j → xHat i j k ≤ x i k) ∧ (∀ i j k : ι, i < j → xHat i j k ≤ x j k) ∧
      (∀ i j k : ι, i < j → x i k + x j k - xHat i j k ≤ 1) ∧
      (∀ i j k : ι, i < j → Optimization.IsBinary (xHat i j k)) := Iff.rfl

/-- Every $\mathrm{FGW^{+SB}}$-feasible pair `(x, xHat)` is $\mathrm{F_{FGW}}$-feasible with
`y k = x k k`. -/
theorem IsFFGWSBFeasible.isFFGWFeasible {w : ι → ℝ} {W : ℝ}
    {x : ι → ι → ℝ} {xHat : ι → ι → ι → ℝ} (h : IsFFGWSBFeasible w W x xHat) :
    IsFFGWFeasible w W x (fun k ↦ x k k) xHat :=
  ⟨h.1.isFQPFeasible, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Global optimality predicate for $\mathrm{FGW^{+SB}}$. -/
def IsFFGWSBOptimal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (x : ι → ι → ℝ) (xHat : ι → ι → ι → ℝ) : Prop :=
  IsFFGWSBFeasible w W x xHat ∧
    ∀ x' xHat', IsFFGWSBFeasible w W x' xHat' →
      ffgwObj α d (fun k ↦ x k k) xHat ≤ ffgwObj α d (fun k ↦ x' k k) xHat'

/-- Set of objective values attained by feasible solutions of $\mathrm{FGW^{+SB}}$. -/
def ffgwSBFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ x xHat, IsFFGWSBFeasible w W x xHat ∧ ffgwObj α d (fun k ↦ x k k) xHat = v}

/-- Optimal objective value of $\mathrm{FGW^{+SB}}$. -/
noncomputable def ffgwSBOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sInf (ffgwSBFeasibleObjSet α w W d)

/-- Continuous LP relaxation feasibility predicate for $\mathrm{FGW^{+SB}}$. -/
def IsFFGWSBLPFeasible (w : ι → ℝ) (W : ℝ)
    (x : ι → ι → ℝ) (xHat : ι → ι → ι → ℝ) : Prop :=
  (∀ i : ι, ∑ k : ι, x i k = 1) ∧ (∀ k : ι, ∑ i : ι, w i * x i k ≤ W * x k k) ∧
  (∀ i k : ι, 0 ≤ x i k ∧ x i k ≤ 1) ∧ IsSymmetryBroken x ∧
  (∀ i j k : ι, i < j → xHat i j k ≤ x i k) ∧ (∀ i j k : ι, i < j → xHat i j k ≤ x j k) ∧
  (∀ i j k : ι, i < j → x i k + x j k - xHat i j k ≤ 1) ∧
  (∀ i j k : ι, i < j → 0 ≤ xHat i j k ∧ xHat i j k ≤ 1)

/-- Equivalence characterization of `IsFFGWSBLPFeasible`. -/
@[simp, grind =]
theorem isFFGWSBLPFeasible_iff (w : ι → ℝ) (W : ℝ)
    (x : ι → ι → ℝ) (xHat : ι → ι → ι → ℝ) :
    IsFFGWSBLPFeasible w W x xHat ↔
      (∀ i : ι, ∑ k : ι, x i k = 1) ∧ (∀ k : ι, ∑ i : ι, w i * x i k ≤ W * x k k) ∧
      (∀ i k : ι, 0 ≤ x i k ∧ x i k ≤ 1) ∧ IsSymmetryBroken x ∧
      (∀ i j k : ι, i < j → xHat i j k ≤ x i k) ∧ (∀ i j k : ι, i < j → xHat i j k ≤ x j k) ∧
      (∀ i j k : ι, i < j → x i k + x j k - xHat i j k ≤ 1) ∧
      (∀ i j k : ι, i < j → 0 ≤ xHat i j k ∧ xHat i j k ≤ 1) := Iff.rfl

/-- Set of objective values attained by the continuous relaxation of $\mathrm{FGW^{+SB}}$. -/
def ffgwSBLPFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ x xHat, IsFFGWSBLPFeasible w W x xHat ∧ ffgwObj α d (fun k ↦ x k k) xHat = v}

/-- Optimal objective value of the continuous relaxation of $\mathrm{FGW^{+SB}}$. -/
noncomputable def ffgwSBLPOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sInf (ffgwSBLPFeasibleObjSet α w W d)

/-- Every integer-feasible $\mathrm{FGW^{+SB}}$ solution is LP-feasible. -/
theorem IsFFGWSBFeasible.isFFGWSBLPFeasible {w : ι → ℝ} {W : ℝ}
    {x : ι → ι → ℝ} {xHat : ι → ι → ι → ℝ}
    (h : IsFFGWSBFeasible w W x xHat) : IsFFGWSBLPFeasible w W x xHat :=
  ⟨h.1.1, h.1.2.1, fun i k ↦ ⟨(h.1.2.2.1 i k).nonneg, (h.1.2.2.1 i k).le_one⟩, h.1.2.2.2,
    h.2.1, h.2.2.1, h.2.2.2.1,
    fun i j k hij ↦ ⟨(h.2.2.2.2 i j k hij).nonneg, (h.2.2.2.2 i j k hij).le_one⟩⟩

/-- Every `LP(FGW^{+SB})` solution induces an `LP(F_{FGW})` solution with `y k = x k k`. -/
theorem IsFFGWSBLPFeasible.isFFGWLPFeasible {w : ι → ℝ} {W : ℝ}
    {x : ι → ι → ℝ} {xHat : ι → ι → ι → ℝ}
    (h : IsFFGWSBLPFeasible w W x xHat) : IsFFGWLPFeasible w W x (fun k ↦ x k k) xHat :=
  ⟨h.1, h.2.1, h.2.2.1, fun k ↦ h.2.2.1 k k,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- Explicit lower bound on `ffgwObj` over `IsFFGWLPFeasible`. -/
theorem ffgwObj_ge_of_isFFGWLPFeasible (α : ℝ) (d : ι → ι → ℝ)
    {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ} {y : ι → ℝ} {xHat : ι → ι → ι → ℝ}
    (h : IsFFGWLPFeasible w W x y xHat) :
    min 0 (α * (Fintype.card ι : ℝ)) -
        ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), |d i j| ≤ ffgwObj α d y xHat := by
  have hy0 : 0 ≤ ∑ k : ι, y k := Finset.sum_nonneg fun k _ ↦ (h.2.2.2.1 k).1
  have hyle : ∑ k : ι, y k ≤ (Fintype.card ι : ℝ) :=
    (Finset.sum_le_sum fun k _ ↦ (h.2.2.2.1 k).2).trans_eq (by simp)
  have hlin : min 0 (α * (Fintype.card ι : ℝ)) ≤ α * ∑ k : ι, y k := by
    rcases le_or_gt 0 α with hα | hα
    · exact (min_le_left _ _).trans (mul_nonneg hα hy0)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hyle (le_of_lt hα))
  have hrearr : (∑ k : ι, ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * xHat i j k) =
      ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * ∑ k : ι, xHat i j k := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  have hquad : -(∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), |d i j|) ≤
      ∑ k : ι, ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * xHat i j k := by
    rw [hrearr, ← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hs0 : 0 ≤ ∑ k : ι, xHat i j k :=
      Finset.sum_nonneg fun k _ ↦ (h.2.2.2.2.2.2.2 i j k hij).1
    have hs1 : ∑ k : ι, xHat i j k ≤ 1 :=
      (Finset.sum_le_sum fun k _ ↦ h.2.2.2.2.1 i j k hij).trans_eq (h.1 i)
    nlinarith [abs_nonneg (d i j), neg_abs_le (d i j)]
  rw [ffgwObj_def]; linarith

/-- When `0 ≤ α` and `0 ≤ d i j` (`i < j`), every `LP(F_{FGW})` point has `0 ≤ ffgwObj`. -/
theorem ffgwObj_nonneg_of_isFFGWLPFeasible {α : ℝ} {d : ι → ι → ℝ}
    {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ} {y : ι → ℝ} {xHat : ι → ι → ι → ℝ}
    (h : IsFFGWLPFeasible w W x y xHat) (hα : 0 ≤ α) (hd : ∀ i j : ι, i < j → 0 ≤ d i j) :
    0 ≤ ffgwObj α d y xHat := by
  rw [ffgwObj_def]
  refine add_nonneg (mul_nonneg hα (Finset.sum_nonneg fun k _ ↦ (h.2.2.2.1 k).1))
    (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_)
  exact mul_nonneg (hd i j (Finset.mem_filter.mp hj).2)
    (h.2.2.2.2.2.2.2 i j k (Finset.mem_filter.mp hj).2).1

/-- `ffgwLPFeasibleObjSet` is bounded below. -/
theorem bddBelow_ffgwLPFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    BddBelow (ffgwLPFeasibleObjSet α w W d) := by
  refine ⟨min 0 (α * (Fintype.card ι : ℝ)) -
    ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), |d i j|, ?_⟩
  rintro _ ⟨_, _, _, hlp, rfl⟩; exact ffgwObj_ge_of_isFFGWLPFeasible α d hlp

/-- `ffgwSBLPFeasibleObjSet` is bounded below. -/
theorem bddBelow_ffgwSBLPFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    BddBelow (ffgwSBLPFeasibleObjSet α w W d) := by
  refine (bddBelow_ffgwLPFeasibleObjSet α w W d).mono ?_
  rintro _ ⟨x, xHat, hlp, rfl⟩; exact ⟨x, fun k ↦ x k k, xHat, hlp.isFFGWLPFeasible, rfl⟩

/-- Canonical symmetry-broken reassignment mapping each item in nonempty bin `B = {u | x u k = 1}`
to bin `B.min'`. -/
noncomputable def canonicalSymmAssign (x : ι → ι → ℝ) (j m : ι) : ℝ := by
  classical
  exact if ∃ k : ι, ∃ hk : (Finset.univ.filter (fun u : ι ↦ x u k = 1)).Nonempty,
      x j k = 1 ∧ (Finset.univ.filter (fun u : ι ↦ x u k = 1)).min' hk = m then 1 else 0

/-- `canonicalSymmAssign x j m = 1` iff `j` and `m` share a bin of `x` with minimum element `m`. -/
theorem canonicalSymmAssign_eq_one_iff (x : ι → ι → ℝ) (j m : ι) :
    canonicalSymmAssign x j m = 1 ↔
      ∃ k : ι, x j k = 1 ∧ x m k = 1 ∧ ∀ u : ι, x u k = 1 → m ≤ u := by
  classical
  unfold canonicalSymmAssign; constructor
  · intro h; split_ifs at h with hex
    · rcases hex with ⟨k, hk, hjk, hmin⟩
      let p : ι → Prop := fun u ↦ x u k = 1
      have hm_mem : m ∈ Finset.univ.filter p := hmin ▸ Finset.min'_mem (Finset.univ.filter p) hk
      exact ⟨k, hjk, (Finset.mem_filter.mp hm_mem).2, fun u hu ↦
        hmin ▸ Finset.min'_le (Finset.univ.filter p) u
          (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)⟩
    · norm_num at h
  · rintro ⟨k, hjk, hmk, hle⟩
    let p : ι → Prop := fun u ↦ x u k = 1
    have hk : (Finset.univ.filter p).Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩⟩
    have hmin_eq : (Finset.univ.filter p).min' hk = m :=
      le_antisymm (Finset.min'_le _ m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmk⟩))
        (hle _ (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter p) hk)).2)
    split_ifs with hex
    · rfl
    · exact (hex ⟨k, hk, hjk, hmin_eq⟩).elim

/-- Every entry of `canonicalSymmAssign x` is binary. -/
theorem canonicalSymmAssign_isBinary (x : ι → ι → ℝ) (j m : ι) :
    Optimization.IsBinary (canonicalSymmAssign x j m) := by
  classical unfold canonicalSymmAssign; exact Optimization.isBinary_ite _

private theorem canonicalSymmAssign_col_eq_of_diag_eq_one {w : ι → ℝ} {W : ℝ}
    {x : ι → ι → ℝ} {y : ι → ℝ} (hfeas : IsFQPFeasible w W x y)
    {m k : ι} (hdiag : canonicalSymmAssign x m m = 1) (hmk : x m k = 1) (j : ι) :
    canonicalSymmAssign x j m = x j k := by
  obtain ⟨k', -, hmk', hmin'⟩ := (canonicalSymmAssign_eq_one_iff x m m).mp hdiag
  obtain ⟨_, -, huniq⟩ := existsUnique_bin_of_isFQPFeasible hfeas m
  have hk_eq : k' = k := (huniq k' hmk').trans (huniq k hmk).symm
  subst hk_eq
  rcases canonicalSymmAssign_isBinary x j m with h0 | h1
  · rcases hfeas.assign_isBinary j k' with hx0 | hx1
    · exact h0.trans hx0.symm
    · linarith [(canonicalSymmAssign_eq_one_iff x j m).mpr ⟨k', hx1, hmk', hmin'⟩]
  · obtain ⟨k'', hjk'', hmk'', -⟩ := (canonicalSymmAssign_eq_one_iff x j m).mp h1
    rw [h1, ← (huniq k'' hmk'').trans (huniq k' hmk').symm, hjk'']

/-- Under `0 < w i`, canonicalizing any $\mathrm{F_{QP}}$-feasible solution yields a
symmetry-broken feasible assignment. -/
theorem isFQPSymmFeasible_canonicalSymmAssign {w : ι → ℝ} {W : ℝ}
    {x : ι → ι → ℝ} {y : ι → ℝ} (hw : ∀ i : ι, 0 < w i) (hfeas : IsFQPFeasible w W x y) :
    IsFQPSymmFeasible w W (canonicalSymmAssign x) := by
  have hsymm1 : ∀ j m : ι, j < m → canonicalSymmAssign x j m = 0 := fun j m hjm ↦ by
    rcases canonicalSymmAssign_isBinary x j m with h0 | h1
    · exact h0
    · obtain ⟨k, hjk, -, hle⟩ := (canonicalSymmAssign_eq_one_iff x j m).mp h1
      exact absurd (hle j hjk) (not_le_of_gt hjm)
  have hsymm2 : ∀ m j : ι, m < j → canonicalSymmAssign x j m ≤ canonicalSymmAssign x m m :=
    fun m j _ ↦ by
      rcases canonicalSymmAssign_isBinary x j m with h0 | h1
      · rw [h0]; exact (canonicalSymmAssign_isBinary x m m).nonneg
      · obtain ⟨k, -, hmk, hle⟩ := (canonicalSymmAssign_eq_one_iff x j m).mp h1
        linarith [(canonicalSymmAssign_eq_one_iff x m m).mpr ⟨k, hmk, hmk, hle⟩]
  refine ⟨fun j ↦ ?_, fun m ↦ ?_, canonicalSymmAssign_isBinary x, hsymm1, hsymm2⟩
  · classical
    obtain ⟨k, hjk, huniq⟩ := existsUnique_bin_of_isFQPFeasible hfeas j
    let p : ι → Prop := fun u ↦ x u k = 1
    let B := Finset.univ.filter p
    have hk : B.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩⟩
    let m₀ := B.min' hk
    have hm₀_mem : m₀ ∈ B := Finset.min'_mem B hk
    rw [Finset.sum_eq_single m₀]
    · exact (canonicalSymmAssign_eq_one_iff x j m₀).mpr ⟨k, hjk, (Finset.mem_filter.mp hm₀_mem).2,
        fun u hu ↦ Finset.min'_le B u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)⟩
    · intro m _ hm_ne
      rcases canonicalSymmAssign_isBinary x j m with h0 | hm1
      · exact h0
      · obtain ⟨k', hjk', hmk', hle'⟩ := (canonicalSymmAssign_eq_one_iff x j m).mp hm1
        have hk' : k' = k := huniq k' hjk'
        subst hk'
        exact (hm_ne (le_antisymm (hle' m₀ (Finset.mem_filter.mp hm₀_mem).2)
          (Finset.min'_le B m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmk'⟩)))).elim
    · intro hmem; exact (hmem (Finset.mem_univ m₀)).elim
  · rcases canonicalSymmAssign_isBinary x m m with hm0 | hm1
    · have hall : ∀ j : ι, canonicalSymmAssign x j m = 0 := fun j ↦ by
        rcases lt_trichotomy j m with hlt | rfl | hgt
        · exact hsymm1 j m hlt
        · exact hm0
        · linarith [hsymm2 m j hgt, (canonicalSymmAssign_isBinary x j m).nonneg]
      simp [hall]
    · obtain ⟨k, hmk, -, -⟩ := (canonicalSymmAssign_eq_one_iff x m m).mp hm1
      rw [hm1]; simp_rw [canonicalSymmAssign_col_eq_of_diag_eq_one hfeas hm1 hmk]
      have hcap := hfeas.capacity_le k
      rwa [hfeas.bin_eq_one_of_assign_eq_one hw hmk] at hcap

/-- Under `0 < w i` and `0 ≤ α`, canonicalizing an $\mathrm{F_{QP}}$-feasible solution never
increases `fqpObj`. -/
theorem fqpObj_canonicalSymmAssign_le {α : ℝ} {w : ι → ℝ} {W : ℝ} (d : ι → ι → ℝ)
    {x : ι → ι → ℝ} {y : ι → ℝ}
    (hw : ∀ i : ι, 0 < w i) (hα : 0 ≤ α) (hfeas : IsFQPFeasible w W x y) :
    fqpObj α d (canonicalSymmAssign x) (fun k ↦ canonicalSymmAssign x k k) ≤
      fqpObj α d x y := by
  classical
  let x' := canonicalSymmAssign x
  have hsymm := isFQPSymmFeasible_canonicalSymmAssign hw hfeas
  let φ : ι → ι := fun m ↦ (existsUnique_bin_of_isFQPFeasible hfeas m).choose
  have hφ : ∀ m : ι, x m (φ m) = 1 := fun m ↦
    (existsUnique_bin_of_isFQPFeasible hfeas m).choose_spec.1
  have hφ_uniq : ∀ m k : ι, x m k = 1 → k = φ m := fun m k hmk ↦
    (existsUnique_bin_of_isFQPFeasible hfeas m).choose_spec.2 k hmk
  let M_used : Finset ι := Finset.univ.filter (fun m : ι ↦ x' m m = 1)
  have hinj : Set.InjOn φ M_used := fun m₁ hm₁ m₂ hm₂ heq ↦ by
    obtain ⟨k₁, hm₁k₁, -, hle₁⟩ :=
      (canonicalSymmAssign_eq_one_iff x m₁ m₁).mp (Finset.mem_filter.mp hm₁).2
    obtain ⟨k₂, hm₂k₂, -, hle₂⟩ :=
      (canonicalSymmAssign_eq_one_iff x m₂ m₂).mp (Finset.mem_filter.mp hm₂).2
    have hk12 : k₁ = k₂ := by rw [hφ_uniq m₁ k₁ hm₁k₁, hφ_uniq m₂ k₂ hm₂k₂, heq]
    subst hk12; exact le_antisymm (hle₁ m₂ hm₂k₂) (hle₂ m₁ hm₁k₁)
  have hbins : ∑ m : ι, x' m m ≤ ∑ k : ι, y k := by
    have hsum_x' : ∑ m : ι, x' m m = ∑ _m ∈ M_used, (1 : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : ι ↦ x' m m = 1)]
      have hzero : ∑ m ∈ Finset.univ.filter (fun m : ι ↦ ¬ x' m m = 1), x' m m = 0 :=
        Finset.sum_eq_zero fun m hm ↦
          (canonicalSymmAssign_isBinary x m m).eq_zero_of_ne_one (Finset.mem_filter.mp hm).2
      rw [hzero, add_zero]; exact Finset.sum_congr rfl fun _ hm ↦ (Finset.mem_filter.mp hm).2
    rw [hsum_x', ← Finset.sum_image (f := fun _ : ι ↦ (1 : ℝ)) fun m₁ hm₁ m₂ hm₂ h ↦
      hinj hm₁ hm₂ h]
    exact (Finset.sum_congr rfl fun k hk ↦ by
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hk
      exact (hfeas.bin_eq_one_of_assign_eq_one hw (hφ m)).symm).trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun k _ _ ↦ (hfeas.bin_isBinary k).nonneg)
  let quadCol : (ι → ι → ℝ) → ι → ℝ := fun z k ↦
    ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * z i k * z j k
  have hquad_eq : ∑ m : ι, quadCol x' m = ∑ k : ι, quadCol x k := by
    have hx'_split : ∑ m : ι, quadCol x' m = ∑ m ∈ M_used, quadCol x' m := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : ι ↦ x' m m = 1)]
      have hzero : ∑ m ∈ Finset.univ.filter (fun m : ι ↦ ¬ x' m m = 1), quadCol x' m = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hm0 : x' m m = 0 :=
          (canonicalSymmAssign_isBinary x m m).eq_zero_of_ne_one (Finset.mem_filter.mp hm).2
        have hall : ∀ i : ι, x' i m = 0 := fun i ↦ by
          rcases lt_trichotomy i m with hlt | rfl | hgt
          · exact hsymm.2.2.2.1 i m hlt
          · exact hm0
          · linarith [hsymm.2.2.2.2 m i hgt, (canonicalSymmAssign_isBinary x i m).nonneg]
        exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hall]
      rw [hzero, add_zero]
    have hx_split : ∑ k : ι, quadCol x k = ∑ k ∈ M_used.image φ, quadCol x k := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (M_used.image φ))]
      have hzero : ∑ k ∈ Finset.univ \ M_used.image φ, quadCol x k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hall : ∀ i : ι, x i k = 0 := fun i ↦ by
          rcases hfeas.assign_isBinary i k with h0 | h1
          · exact h0
          · exfalso
            let p : ι → Prop := fun u ↦ x u k = 1
            let B := Finset.univ.filter p
            have hB : B.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩⟩
            let m := B.min' hB
            have hmk : x m k = 1 := (Finset.mem_filter.mp (Finset.min'_mem B hB)).2
            have hmm : x' m m = 1 := (canonicalSymmAssign_eq_one_iff x m m).mpr
              ⟨k, hmk, hmk, fun u hu ↦
                Finset.min'_le B u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)⟩
            exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_image.mpr
              ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmm⟩, (hφ_uniq m k hmk).symm⟩)
        exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hall]
      rw [hzero, zero_add]
    rw [hx'_split, hx_split, Finset.sum_image fun m₁ hm₁ m₂ hm₂ h ↦ hinj hm₁ hm₂ h]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hcol := canonicalSymmAssign_col_eq_of_diag_eq_one hfeas (Finset.mem_filter.mp hm).2 (hφ m)
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      change d i j * canonicalSymmAssign x i m * canonicalSymmAssign x j m = _
      rw [hcol i, hcol j]
  rw [fqpObj_def, fqpObj_def]
  have hmul : α * ∑ m : ι, x' m m ≤ α * ∑ k : ι, y k := mul_le_mul_of_nonneg_left hbins hα
  change α * ∑ m : ι, x' m m + ∑ m : ι, quadCol x' m ≤ α * ∑ k : ι, y k + ∑ k : ι, quadCol x k
  linarith

/-- Whenever `∀ i, w i ≤ W`, the diagonal assignment is symmetry-broken feasible. -/
theorem isFQPSymmFeasible_diag {w : ι → ℝ} {W : ℝ} (hwW : ∀ i : ι, w i ≤ W) :
    IsFQPSymmFeasible w W (fun i k : ι ↦ if i = k then 1 else 0) :=
  ⟨sum_diag_ite_one, fun k ↦ by rw [sum_weight_diag_ite]; simpa using hwW k,
   fun _ _ ↦ Optimization.isBinary_ite _,
   fun _ _ hik ↦ by simp [ne_of_lt hik],
   fun _ _ hij ↦ by simp [ne_of_gt hij]⟩

/-- Under `0 < w i` and `0 ≤ α`, `ffgwSBOptVal α w W d = fqpOptVal α w W d`. -/
theorem ffgwSBOptVal_eq_fqpOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (hw : ∀ i : ι, 0 < w i) (hα : 0 ≤ α) :
    ffgwSBOptVal α w W d = fqpOptVal α w W d := by
  have hsub : ffgwSBFeasibleObjSet α w W d ⊆ fqpFeasibleObjSet α w W d := by
    rintro _ ⟨x, _, hsb, rfl⟩
    exact ⟨x, fun k ↦ x k k, hsb.1.isFQPFeasible, (hsb.isFFGWFeasible.ffgwObj_eq_fqpObj α d).symm⟩
  classical
  by_cases hfeas : ∃ x : ι → ι → ℝ, ∃ y : ι → ℝ, IsFQPFeasible w W x y
  · obtain ⟨x, y, hopt, hval⟩ := exists_isFQPOptimal α w W d hfeas
    let x' := canonicalSymmAssign x
    have hsymm : IsFQPSymmFeasible w W x' := isFQPSymmFeasible_canonicalSymmAssign hw hopt.1
    have hfgw := hsymm.isFQPFeasible.isFFGWFeasible_mul
    have hfgwsb : IsFFGWSBFeasible w W x' (fun i j k ↦ x' i k * x' j k) :=
      ⟨hsymm, hfgw.2.1, hfgw.2.2.1, hfgw.2.2.2.1, hfgw.2.2.2.2⟩
    have hv'_mem : fqpObj α d x' (fun k ↦ x' k k) ∈ ffgwSBFeasibleObjSet α w W d :=
      ⟨x', fun i j k ↦ x' i k * x' j k, hfgwsb, hfgwsb.isFFGWFeasible.ffgwObj_eq_fqpObj α d⟩
    have hv'_le : fqpObj α d x' (fun k ↦ x' k k) ≤ fqpOptVal α w W d :=
      (fqpObj_canonicalSymmAssign_le d hw hα hopt.1).trans (le_of_eq hval)
    exact le_antisymm
      ((csInf_le ((bddBelow_fqpFeasibleObjSet α w W d).mono hsub) hv'_mem).trans hv'_le)
      (csInf_le_csInf (bddBelow_fqpFeasibleObjSet α w W d) ⟨_, hv'_mem⟩ hsub)
  · have hemp1 : fqpFeasibleObjSet α w W d = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨x, y, hxy, _⟩ ↦ hfeas ⟨x, y, hxy⟩
    rw [ffgwSBOptVal, fqpOptVal, hemp1, Set.eq_empty_of_subset hsub hemp1]

private theorem exists_ffgwSB_diag {w : ι → ℝ} {W : ℝ} (hwW : ∀ i : ι, w i ≤ W) :
    IsFFGWSBFeasible w W (fun i k : ι ↦ if i = k then 1 else 0)
      (fun i j k : ι ↦ (if i = k then 1 else 0) * (if j = k then 1 else 0)) := by
  have hsymm := isFQPSymmFeasible_diag hwW
  have hfgw := hsymm.isFQPFeasible.isFFGWFeasible_mul
  exact ⟨hsymm, hfgw.2.1, hfgw.2.2.1, hfgw.2.2.2.1, hfgw.2.2.2.2⟩

/-- Whenever `∀ i, w i ≤ W`, `ffgwLPOptVal α w W d ≤ ffgwSBLPOptVal α w W d`. -/
theorem ffgwLPOptVal_le_ffgwSBLPOptVal (α : ℝ) {w : ι → ℝ} {W : ℝ} (d : ι → ι → ℝ)
    (hwW : ∀ i : ι, w i ≤ W) :
    ffgwLPOptVal α w W d ≤ ffgwSBLPOptVal α w W d := by
  refine csInf_le_csInf (bddBelow_ffgwLPFeasibleObjSet α w W d)
    ⟨_, _, _, (exists_ffgwSB_diag hwW).isFFGWSBLPFeasible, rfl⟩ ?_
  rintro _ ⟨x, xHat, hlp, rfl⟩; exact ⟨x, fun k ↦ x k k, xHat, hlp.isFFGWLPFeasible, rfl⟩

/-- Under `0 < w i`, `w i ≤ W`, and `0 ≤ α`, `ffgwSBLPOptVal α w W d ≤ fqpOptVal α w W d`. -/
theorem ffgwSBLPOptVal_le_fqpOptVal (α : ℝ) {w : ι → ℝ} {W : ℝ} (d : ι → ι → ℝ)
    (hw : ∀ i : ι, 0 < w i) (hwW : ∀ i : ι, w i ≤ W) (hα : 0 ≤ α) :
    ffgwSBLPOptVal α w W d ≤ fqpOptVal α w W d := by
  rw [← ffgwSBOptVal_eq_fqpOptVal α w W d hw hα]
  refine csInf_le_csInf (bddBelow_ffgwSBLPFeasibleObjSet α w W d)
    ⟨_, _, _, exists_ffgwSB_diag hwW, rfl⟩ ?_
  rintro _ ⟨x, xHat, hfeas, rfl⟩; exact ⟨x, xHat, hfeas.isFFGWSBLPFeasible, rfl⟩

end SymmetryBreaking

/-! ### Non-degenerate three-item benchmark on `Fin 3` -/

section BenchmarkFin3

/-- Three-item benchmark weights `(2, 2, 1)` on `Fin 3`. -/
def benchWeight (i : Fin 3) : ℝ := if i = 0 then 2 else if i = 1 then 2 else 1

/-- Benchmark bin capacity `W = 3`. -/
def benchCap : ℝ := 3

/-- Benchmark bin usage cost `α = 2`. -/
def benchAlpha : ℝ := 2

/-- Mixed-sign pairwise dissimilarity matrix on `Fin 3`: `d 0 1 = 4`, `d 0 2 = -1`, `d 1 2 = 3`. -/
def benchDissim (i j : Fin 3) : ℝ :=
  if i = 0 ∧ j = 1 then 4 else if i = 0 ∧ j = 2 then -1 else if i = 1 ∧ j = 2 then 3 else 0

/-- Optimal symmetry-broken integer assignment packing `{0, 2}` in bin `0` and `{1}` in bin `1`. -/
def benchAssign (i k : Fin 3) : ℝ :=
  if (i = 0 ∧ k = 0) ∨ (i = 2 ∧ k = 0) ∨ (i = 1 ∧ k = 1) then 1 else 0

/-- Symmetric fractional `LP(F_{FGW})` item assignment `x i k = 1 / 3` on `Fin 3`. -/
noncomputable def benchFracAssign (_i _k : Fin 3) : ℝ := 1 / 3

/-- Fractional `LP(F_{FGW})` bin-usage vector `y k = 5 / 9`. -/
noncomputable def benchFracBin (_k : Fin 3) : ℝ := 5 / 9

/-- Fractional `LP(F_{FGW})` auxiliary vector setting `xHat 0 2 k = 1 / 3` and `0` elsewhere. -/
noncomputable def benchFracAux (i j _k : Fin 3) : ℝ := if i = 0 ∧ j = 2 then 1 / 3 else 0

private theorem sum_fin3 (f : Fin 3 → ℝ) : ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem sum_filter_gt_fin3 (f : Fin 3 → Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·), f i j) = f 0 1 + f 0 2 + f 1 2 := by
  rw [sum_fin3]
  have h0 : Finset.univ.filter ((0 : Fin 3) < ·) = {1, 2} := by decide
  have h1 : Finset.univ.filter ((1 : Fin 3) < ·) = {2} := by decide
  have h2 : Finset.univ.filter ((2 : Fin 3) < ·) = ∅ := by decide
  rw [h0, h1, h2, Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_empty]; ring

/-- `benchAssign` satisfies `IsFQPSymmFeasible` on the three-item benchmark instance. -/
theorem isFQPSymmFeasible_benchAssign : IsFQPSymmFeasible benchWeight benchCap benchAssign :=
  ⟨fun i ↦ by rw [sum_fin3]; fin_cases i <;> norm_num [benchAssign],
   fun k ↦ by rw [sum_fin3]; fin_cases k <;> norm_num [benchWeight, benchCap, benchAssign],
   fun i k ↦ by fin_cases i <;> fin_cases k <;> simp [benchAssign, Optimization.isBinary_iff],
   fun i k hik ↦ by fin_cases i <;> fin_cases k <;> simp_all [benchAssign],
   fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [benchAssign]⟩

/-- Objective value of `benchAssign` equals `3`. -/
theorem fqpObj_benchAssign :
    fqpObj benchAlpha benchDissim benchAssign (fun k ↦ benchAssign k k) = 3 := by
  rw [fqpObj_def, sum_fin3, sum_fin3, sum_filter_gt_fin3, sum_filter_gt_fin3, sum_filter_gt_fin3]
  norm_num [benchAlpha, benchDissim, benchAssign]

/-- Every solution of `LP(FGW^{+SB})` on the three-item benchmark has objective at least `3`. -/
theorem three_le_ffgwObj_of_bench_isFFGWSBLPFeasible
    {x : Fin 3 → Fin 3 → ℝ} {xHat : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (h : IsFFGWSBLPFeasible benchWeight benchCap x xHat) :
    3 ≤ ffgwObj benchAlpha benchDissim (fun k ↦ x k k) xHat := by
  have hx01 : x 0 1 = 0 := h.2.2.2.1.1 0 1 (by decide)
  have hx02 : x 0 2 = 0 := h.2.2.2.1.1 0 2 (by decide)
  have hx12 : x 1 2 = 0 := h.2.2.2.1.1 1 2 (by decide)
  have hpart0 : x 0 0 + x 0 1 + x 0 2 = 1 := by rw [← sum_fin3]; exact h.1 0
  have hpart1 : x 1 0 + x 1 1 + x 1 2 = 1 := by rw [← sum_fin3]; exact h.1 1
  have hx10 : 0 ≤ x 1 0 := (h.2.2.1 1 0).1
  have hx20 : x 2 0 ≤ 1 := (h.2.2.1 2 0).2
  have hx22 : 0 ≤ x 2 2 := (h.2.2.1 2 2).1
  have hl010 : x 0 0 + x 1 0 - xHat 0 1 0 ≤ 1 := h.2.2.2.2.2.2.1 0 1 0 (by decide)
  have hu020 : xHat 0 2 0 ≤ x 2 0 := h.2.2.2.2.2.1 0 2 0 (by decide)
  have hu021 : xHat 0 2 1 ≤ x 0 1 := h.2.2.2.2.1 0 2 1 (by decide)
  have hu022 : xHat 0 2 2 ≤ x 0 2 := h.2.2.2.2.1 0 2 2 (by decide)
  have hb011 : 0 ≤ xHat 0 1 1 := (h.2.2.2.2.2.2.2 0 1 1 (by decide)).1
  have hb012 : 0 ≤ xHat 0 1 2 := (h.2.2.2.2.2.2.2 0 1 2 (by decide)).1
  have hb120 : 0 ≤ xHat 1 2 0 := (h.2.2.2.2.2.2.2 1 2 0 (by decide)).1
  have hb121 : 0 ≤ xHat 1 2 1 := (h.2.2.2.2.2.2.2 1 2 1 (by decide)).1
  have hb122 : 0 ≤ xHat 1 2 2 := (h.2.2.2.2.2.2.2 1 2 2 (by decide)).1
  have hobj : ffgwObj benchAlpha benchDissim (fun k ↦ x k k) xHat =
      2 * (x 0 0 + x 1 1 + x 2 2) +
        (4 * xHat 0 1 0 - xHat 0 2 0 + 3 * xHat 1 2 0 + 4 * xHat 0 1 1 - xHat 0 2 1 +
         3 * xHat 1 2 1 + 4 * xHat 0 1 2 - xHat 0 2 2 + 3 * xHat 1 2 2) := by
    rw [ffgwObj_def, sum_fin3 (fun k ↦ x k k), sum_fin3, sum_filter_gt_fin3, sum_filter_gt_fin3,
      sum_filter_gt_fin3]
    norm_num [benchAlpha, benchDissim]; ring
  rw [hobj]; linarith

/-- On the three-item benchmark, `fqpOptVal`, `ffgwOptVal`, `ffgwSBOptVal`, and `ffgwSBLPOptVal`
all equal `3`. -/
theorem benchOptVal_eq_three :
    fqpOptVal benchAlpha benchWeight benchCap benchDissim = 3 ∧
    ffgwOptVal benchAlpha benchWeight benchCap benchDissim = 3 ∧
    ffgwSBOptVal benchAlpha benchWeight benchCap benchDissim = 3 ∧
    ffgwSBLPOptVal benchAlpha benchWeight benchCap benchDissim = 3 := by
  have hw : ∀ i : Fin 3, 0 < benchWeight i := fun i ↦ by fin_cases i <;> norm_num [benchWeight]
  have hwW : ∀ i : Fin 3, benchWeight i ≤ benchCap := fun i ↦ by
    fin_cases i <;> norm_num [benchWeight, benchCap]
  have hα : 0 ≤ benchAlpha := by norm_num [benchAlpha]
  have hfqp_le : fqpOptVal benchAlpha benchWeight benchCap benchDissim ≤ 3 := by
    rw [← fqpObj_benchAssign]
    exact csInf_le (bddBelow_fqpFeasibleObjSet _ _ _ _)
      ⟨benchAssign, fun k ↦ benchAssign k k, isFQPSymmFeasible_benchAssign.isFQPFeasible, rfl⟩
  have hsblp_le := ffgwSBLPOptVal_le_fqpOptVal benchAlpha benchDissim hw hwW hα
  have hfgw := isFQPSymmFeasible_benchAssign.isFQPFeasible.isFFGWFeasible_mul
  have hsb : IsFFGWSBFeasible benchWeight benchCap benchAssign
      (fun i j k ↦ benchAssign i k * benchAssign j k) :=
    ⟨isFQPSymmFeasible_benchAssign, hfgw.2.1, hfgw.2.2.1, hfgw.2.2.2.1, hfgw.2.2.2.2⟩
  have hthree_le_sblp : 3 ≤ ffgwSBLPOptVal benchAlpha benchWeight benchCap benchDissim := by
    refine le_csInf ⟨_, benchAssign, _, hsb.isFFGWSBLPFeasible, rfl⟩ ?_
    rintro _ ⟨_, _, hlp, rfl⟩; exact three_le_ffgwObj_of_bench_isFFGWSBLPFeasible hlp
  have hfqp : fqpOptVal benchAlpha benchWeight benchCap benchDissim = 3 :=
    le_antisymm hfqp_le (hthree_le_sblp.trans hsblp_le)
  exact ⟨hfqp, by rw [ffgwOptVal_eq_fqpOptVal, hfqp],
    by rw [ffgwSBOptVal_eq_fqpOptVal _ _ _ _ hw hα, hfqp],
    le_antisymm (hsblp_le.trans hfqp_le) hthree_le_sblp⟩

/-- `(benchFracAssign, benchFracBin, benchFracAux)` is `LP(F_{FGW})`-feasible with objective
`7 / 3` and is cut off by `IsSymmetryBroken`. -/
theorem benchFracAssign_lpFeasible_and_cut_off :
    IsFFGWLPFeasible benchWeight benchCap benchFracAssign benchFracBin benchFracAux ∧
    ffgwObj benchAlpha benchDissim benchFracBin benchFracAux = 7 / 3 ∧
    ¬ IsSymmetryBroken benchFracAssign := by
  refine ⟨⟨fun _ ↦ by rw [sum_fin3]; norm_num [benchFracAssign],
    fun _ ↦ by rw [sum_fin3]; norm_num [benchWeight, benchCap, benchFracAssign, benchFracBin],
    fun _ _ ↦ by norm_num [benchFracAssign], fun _ ↦ by norm_num [benchFracBin],
    fun i j _ _ ↦ by fin_cases i <;> fin_cases j <;> norm_num [benchFracAux, benchFracAssign],
    fun i j _ _ ↦ by fin_cases i <;> fin_cases j <;> norm_num [benchFracAux, benchFracAssign],
    fun i j _ _ ↦ by fin_cases i <;> fin_cases j <;> norm_num [benchFracAux, benchFracAssign],
    fun i j _ _ ↦ by fin_cases i <;> fin_cases j <;> norm_num [benchFracAux]⟩, ?_, ?_⟩
  · rw [ffgwObj_def, sum_fin3 benchFracBin, sum_fin3, sum_filter_gt_fin3, sum_filter_gt_fin3,
      sum_filter_gt_fin3]
    norm_num [benchAlpha, benchDissim, benchFracBin, benchFracAux]
  · intro hsymm; have h01 := hsymm.1 0 1 (by decide); norm_num [benchFracAssign] at h01

/-- Symmetry breaking strictly strengthens the continuous relaxation on the three-item benchmark:
`ffgwLPOptVal < ffgwSBLPOptVal`. -/
theorem benchLPOptVal_lt_benchSBLPOptVal :
    ffgwLPOptVal benchAlpha benchWeight benchCap benchDissim <
      ffgwSBLPOptVal benchAlpha benchWeight benchCap benchDissim := by
  obtain ⟨hlp, hval, -⟩ := benchFracAssign_lpFeasible_and_cut_off
  have hle : ffgwLPOptVal benchAlpha benchWeight benchCap benchDissim ≤ 7 / 3 :=
    csInf_le (bddBelow_ffgwLPFeasibleObjSet _ _ _ _)
      ⟨benchFracAssign, benchFracBin, benchFracAux, hlp, hval⟩
  rw [benchOptVal_eq_three.2.2.2]; linarith

end BenchmarkFin3

end Papers.arxiv_2604_03078
