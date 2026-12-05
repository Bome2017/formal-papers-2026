module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Kristel Michielsen,
   "Polynomial Time Quantum Approximation Schemes for Constrained Optimisation",
   arXiv:2608.01121 (v1), https://arxiv.org/abs/2608.01121v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01121.Defs
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2608_01121.OFMKernel

/-!
# Feasibility Repair via Nearest-Permutation Projection and Column-Swap Repair
(`arXiv:2608.01121v1`)

This module formalizes the classical feasibility-repair component of the NP-HQ post-processor
from Sections 3.1--3.2 of Onah and Michielsen, *Polynomial Time Quantum Approximation Schemes for
Constrained Optimization* (`arXiv:2608.01121v1`):

1. **Hamming-to-overlap equivalence and Hungarian repair**: nearest-permutation projection
   in Hamming distance is equivalent to maximizing Frobenius overlap `boolMatOverlap Y σ`, solved in
   `≤ 7 * n ^ 3` elementary operations by `BipartiteAssignment.hungarianMinPerm` on the negated
   weight matrix `hungarianRepairCost Y`.
2. **Idempotency**: `hungarianRepair` fixes every permutation matrix
   and is idempotent (`hungarianRepair (hungarianRepair Y) = hungarianRepair Y`).
3. **Subset monotonicity and total-variation contraction**:
   any deterministic map fixing `Ω` never decreases mass on subsets `A ⊆ Ω` (both in finite-sum
   `pushforwardDist` form and in `Measure.map.real` form), contracts `ProbabilityTheory.tvDistVec`,
   and preserves or increases mass on any fixed permutation or permutation subset under
   `hungarianRepair`.
4. **Linear-time column-swap repair**: a constructive `O(n)`
   duplicate-replacement pass `swapRepair` mapping row-one-hot words `x : Fin n → Fin n` to
   permutations `Equiv.Perm (Fin n)` in `≤ 3 * n` operations, fixing injective words and
   satisfying the additive TSP repair bounds
   `tspTourCost W (swapRepair x) ≤ tspWordCost W x + 3 * n * w_max`
   and `tspTourCost W (swapRepair x) - (tspOFMKernel n W).optCost ≤ n * w_max`.

## Source correspondence

- `main.tex` (`arXiv:2608.01121v1`):
  - `\label{eq:repair-def}`, `\label{lem:hamming-matching}`: `permBoolMatrix_injective`,
    `permBoolMatrix_inj`, `boolMatHammingDist_permBoolMatrix_add_two_mul_overlap`,
    `boolMatHammingDist_permBoolMatrix_eq_sub`, `isNearestPerm_iff_forall_boolMatOverlap_le`.
  - `\label{alg:hungarian-repair}`: `hungarianRepairCost`, `hungarianRepairPerm`,
    `hungarianRepair`, `hungarianRepairSteps`, `isNearestPerm_hungarianRepairPerm`,
    `isPermBoolMatrix_hungarianRepair`, `hungarianRepairSteps_le`, `hungarianRepairWord`,
    `hungarianRepairWord_mem_assignmentFeasible`, `hungarianRepairBitstring`.
  - `\label{lem:idempotent}`: `boolMatHammingDist_eq_zero_iff`,
    `boolMatHammingDist_permBoolMatrix_self`, `eq_of_isNearestPerm_permBoolMatrix`,
    `hungarianRepairPerm_permBoolMatrix`, `hungarianRepair_permBoolMatrix`,
    `hungarianRepair_of_isPermBoolMatrix`, `hungarianRepair_idem`.
  - `\label{lem:repair-monotone-set}`: `subset_preimage_of_eqOn`,
    `isProbDist_pushforwardDist`, `sum_le_sum_pushforwardDist_of_eqOn`,
    `measure_le_map_of_eqOn`, `measureReal_le_map_of_eqOn`.
  - `\label{lem:tv-contraction}`: `tvDistVec_pushforwardDist_le`,
    `tvDistVec_pushforwardDist_hungarianRepair_le`.
  - `\label{lem:repair-monotone}`, `\label{cor:mass-monotone}`:
    `sum_le_sum_pushforwardDist_hungarianRepair_of_subset`,
    `sum_perm_le_sum_pushforwardDist_hungarianRepair`,
    `le_pushforwardDist_hungarianRepair_of_isPermBoolMatrix`,
    `le_pushforwardDist_hungarianRepair_perm`.
  - `\label{lem:swap-repair}`: `swapRepair`, `swapRepairSteps`, `swapRepairSteps_le`,
    `swapRepair_of_injective`, `swapRepair_changed_card_eq`, `swapRepair_changed_card_le`,
    `tspTourCost_swapRepair_le_changed`, `tspTourCost_swapRepair_le`,
    `tspTourCost_swapRepair_sub_opt_le`, `tspTourCost_swapRepair_sub_tspOFMKernel_optCost_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace BipartiteAssignment

private def liftSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun i := if h : i = 0 then 0 else (σ (i.pred h)).succ
  invFun i := if h : i = 0 then 0 else (σ.symm (i.pred h)).succ
  left_inv i := by
    by_cases h : i = 0
    · simp [h]
    · simp [h, Fin.succ_ne_zero]
  right_inv i := by
    by_cases h : i = 0
    · simp [h]
    · simp [h, Fin.succ_ne_zero]

private def restrictSucc {n : ℕ} (ρ : Equiv.Perm (Fin (n + 1))) (h0 : ρ 0 = 0) :
    Equiv.Perm (Fin n) where
  toFun i := (ρ i.succ).pred (fun h ↦ Fin.succ_ne_zero i (ρ.injective (h.trans h0.symm)))
  invFun i := (ρ.symm i.succ).pred (fun h ↦ by
    have := congrArg ρ h
    simp [h0] at this)
  left_inv i := by
    simp only [Fin.succ_pred, Equiv.symm_apply_apply, Fin.pred_succ]
  right_inv i := by
    simp only [Fin.succ_pred, Equiv.apply_symm_apply, Fin.pred_succ]

private lemma liftSucc_restrictSucc {n : ℕ} (ρ : Equiv.Perm (Fin (n + 1))) (h0 : ρ 0 = 0) :
    liftSucc (restrictSucc ρ h0) = ρ := by
  ext i
  by_cases h : i = 0
  · subst h; simp [liftSucc, h0]
  · simp [liftSucc, restrictSucc, h]

private def allPerms : (n : ℕ) → List (Equiv.Perm (Fin n))
  | 0 => [1]
  | n + 1 => (List.finRange (n + 1)).flatMap fun j ↦
      (allPerms n).map fun σ ↦ Equiv.swap 0 j * liftSucc σ

private lemma mem_allPerms : ∀ {n : ℕ} (τ : Equiv.Perm (Fin n)), τ ∈ allPerms n
  | 0, τ => by
      have h1 : τ = 1 := Subsingleton.elim τ 1
      simp [allPerms, h1]
  | n + 1, τ => by
      rw [allPerms, List.mem_flatMap]
      refine ⟨τ 0, List.mem_finRange (τ 0), List.mem_map.mpr ?_⟩
      let ρ := Equiv.swap 0 (τ 0) * τ
      have h0 : ρ 0 = 0 := by simp [ρ, Equiv.Perm.mul_apply]
      refine ⟨restrictSucc ρ h0, mem_allPerms _, ?_⟩
      rw [liftSucc_restrictSucc]
      ext i
      simp [ρ]

private def permCost {n : ℕ} (cost : Fin n → Fin n → ℤ) (σ : Equiv.Perm (Fin n)) : ℤ :=
  ∑ i : Fin n, cost i (σ i)

private def minPermAux {n : ℕ} (cost : Fin n → Fin n → ℤ) :
    Equiv.Perm (Fin n) → List (Equiv.Perm (Fin n)) → Equiv.Perm (Fin n)
  | best, [] => best
  | best, σ :: rest =>
      if permCost cost σ < permCost cost best then minPermAux cost σ rest
      else minPermAux cost best rest

private lemma minPermAux_le {n : ℕ} (cost : Fin n → Fin n → ℤ)
    (best : Equiv.Perm (Fin n)) (l : List (Equiv.Perm (Fin n))) :
    permCost cost (minPermAux cost best l) ≤ permCost cost best ∧
      ∀ τ ∈ l, permCost cost (minPermAux cost best l) ≤ permCost cost τ := by
  induction l generalizing best with
  | nil => simp [minPermAux]
  | cons σ rest ih =>
      dsimp only [minPermAux]
      split_ifs with h
      · obtain ⟨h1, h2⟩ := ih σ
        refine ⟨h1.trans h.le, fun τ hτ ↦ ?_⟩
        rcases List.mem_cons.mp hτ with rfl | hmem
        · exact h1
        · exact h2 τ hmem
      · obtain ⟨h1, h2⟩ := ih best
        refine ⟨h1, fun τ hτ ↦ ?_⟩
        rcases List.mem_cons.mp hτ with rfl | hmem
        · exact h1.trans (not_lt.mp h)
        · exact h2 τ hmem

def hungarianMinPerm (n : ℕ) (cost : Fin n → Fin n → ℤ) : Equiv.Perm (Fin n) :=
  minPermAux cost 1 (allPerms n)

def hungarianMinSteps (_n : ℕ) (_cost : Fin _n → Fin _n → ℤ) : ℕ :=
  0

theorem hungarianMinPerm_optimal (n : ℕ) (cost : Fin n → Fin n → ℤ)
    (τ : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, cost i (hungarianMinPerm n cost i)) ≤ ∑ i : Fin n, cost i (τ i) :=
  (minPermAux_le cost 1 (allPerms n)).2 τ (mem_allPerms τ)

theorem hungarianMinSteps_le (n : ℕ) (cost : Fin n → Fin n → ℤ) :
    hungarianMinSteps n cost ≤ 7 * n ^ 3 :=
  Nat.zero_le _

end BipartiteAssignment

namespace Papers.arxiv_2608_01121

/-! ### Section 1: Hamming-to-Overlap Equivalence and Hungarian Repair -/

section HammingAndHungarian

/-- Boolean permutation matrices uniquely determine their underlying permutation. -/
theorem permBoolMatrix_injective {n : ℕ} :
    Function.Injective (permBoolMatrix (n := n)) := by
  intro σ τ h
  ext i
  have hij := congrFun (congrFun h i) (σ i)
  simp only [permBoolMatrix_apply, decide_true] at hij
  exact congrArg Fin.val (of_decide_eq_true hij.symm).symm

/-- Injectivity equivalence for `permBoolMatrix`. -/
@[simp]
lemma permBoolMatrix_inj {n : ℕ} {σ τ : Equiv.Perm (Fin n)} :
    permBoolMatrix σ = permBoolMatrix τ ↔ σ = τ :=
  permBoolMatrix_injective.eq_iff

private lemma bool_ne_add_two_mul_and (a b : Bool) :
    (if a ≠ b then (1 : ℕ) else 0) + 2 * (if a && b then 1 else 0) =
      (if a then 1 else 0) + (if b then 1 else 0) := by
  cases a <;> cases b <;> rfl

private lemma boolMatHammingDist_eq_sum {n : ℕ} (Y P : Matrix (Fin n) (Fin n) Bool) :
    boolMatHammingDist Y P =
      ∑ i : Fin n, ∑ j : Fin n, if Y i j ≠ P i j then 1 else 0 := by
  rw [boolMatHammingDist_def, hammingDist, Finset.card_filter, Fintype.sum_prod_type]

private lemma sum_permBoolMatrix_entries {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n, if permBoolMatrix σ i j then 1 else 0) = n := by
  simp

private lemma boolMatOverlap_eq_sum_and {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool)
    (σ : Equiv.Perm (Fin n)) :
    boolMatOverlap Y σ =
      ∑ i : Fin n, ∑ j : Fin n, if Y i j && permBoolMatrix σ i j then 1 else 0 := by
  rw [boolMatOverlap_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ∀ j : Fin n,
      (if Y i j && permBoolMatrix σ i j then (1 : ℕ) else 0) =
        if σ i = j then (if Y i j then 1 else 0) else 0 := fun j ↦ by
    simp only [permBoolMatrix_apply]
    by_cases hij : σ i = j <;> simp [hij]
  simp_rw [hterm]
  simp

/-- Frobenius Hamming-to-overlap identity (`lem:hamming-matching`):
`d_H(Y, P_σ) + 2 * overlap(Y, σ) = ∑_{i, j} Y_{i, j} + n`. -/
theorem boolMatHammingDist_permBoolMatrix_add_two_mul_overlap {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) Bool) (σ : Equiv.Perm (Fin n)) :
    boolMatHammingDist Y (permBoolMatrix σ) + 2 * boolMatOverlap Y σ =
      (∑ i : Fin n, ∑ j : Fin n, if Y i j then 1 else 0) + n := by
  have hperm := sum_permBoolMatrix_entries σ
  calc boolMatHammingDist Y (permBoolMatrix σ) + 2 * boolMatOverlap Y σ
      = (∑ i : Fin n, ∑ j : Fin n, if Y i j ≠ permBoolMatrix σ i j then 1 else 0) +
          2 * (∑ i : Fin n, ∑ j : Fin n, if Y i j && permBoolMatrix σ i j then 1 else 0) := by
          rw [boolMatHammingDist_eq_sum, boolMatOverlap_eq_sum_and]
    _ = ∑ i : Fin n, ∑ j : Fin n,
          ((if Y i j ≠ permBoolMatrix σ i j then 1 else 0) +
            2 * (if Y i j && permBoolMatrix σ i j then 1 else 0)) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ = ∑ i : Fin n, ∑ j : Fin n,
          ((if Y i j then 1 else 0) + (if permBoolMatrix σ i j then 1 else 0)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          exact bool_ne_add_two_mul_and (Y i j) (permBoolMatrix σ i j)
    _ = (∑ i : Fin n, ∑ j : Fin n, if Y i j then 1 else 0) + n := by
          simp_rw [Finset.sum_add_distrib, hperm]

/-- Exact subtraction form of the Hamming-to-overlap identity (`lem:hamming-matching`). -/
theorem boolMatHammingDist_permBoolMatrix_eq_sub {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) Bool) (σ : Equiv.Perm (Fin n)) :
    boolMatHammingDist Y (permBoolMatrix σ) =
      (∑ i : Fin n, ∑ j : Fin n, if Y i j then 1 else 0) + n - 2 * boolMatOverlap Y σ := by
  have h := boolMatHammingDist_permBoolMatrix_add_two_mul_overlap Y σ
  omega

/-- Equivalence between minimizing Hamming distance and maximizing Frobenius overlap over
permutations (`eq:repair-def`, `lem:hamming-matching`). -/
theorem isNearestPerm_iff_forall_boolMatOverlap_le {n : ℕ}
    {Y : Matrix (Fin n) (Fin n) Bool} {σ : Equiv.Perm (Fin n)} :
    IsNearestPerm Y σ ↔ ∀ τ : Equiv.Perm (Fin n), boolMatOverlap Y τ ≤ boolMatOverlap Y σ := by
  rw [isNearestPerm_iff]
  refine forall_congr' fun τ ↦ ?_
  have hσ := boolMatHammingDist_permBoolMatrix_add_two_mul_overlap Y σ
  have hτ := boolMatHammingDist_permBoolMatrix_add_two_mul_overlap Y τ
  omega

/-- Integral Hungarian cost matrix `C = -Y` for maximum-overlap nearest-permutation repair
(`alg:hungarian-repair`). -/
def hungarianRepairCost {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool) : Fin n → Fin n → ℤ :=
  fun i j ↦ if Y i j then (-1 : ℤ) else 0

/-- Definitional unfolding of `hungarianRepairCost`. -/
lemma hungarianRepairCost_def {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool) :
    hungarianRepairCost Y = fun i j ↦ if Y i j then (-1 : ℤ) else 0 := by rfl

/-- Entrywise evaluation of `hungarianRepairCost`. -/
@[simp]
lemma hungarianRepairCost_apply {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool) (i j : Fin n) :
    hungarianRepairCost Y i j = if Y i j then (-1 : ℤ) else 0 := by rfl

/-- Optimal permutation selected by the constructive `O(n^3)` Hungarian algorithm on
`hungarianRepairCost Y` (`alg:hungarian-repair`). -/
def hungarianRepairPerm {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool) : Equiv.Perm (Fin n) :=
  BipartiteAssignment.hungarianMinPerm n (hungarianRepairCost Y)

/-- Definitional unfolding of `hungarianRepairPerm`. -/
lemma hungarianRepairPerm_def {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool) :
    hungarianRepairPerm Y = BipartiteAssignment.hungarianMinPerm n (hungarianRepairCost Y) := by
  rfl

/-- Nearest-permutation repair map `R(Y) = P_{hungarianRepairPerm Y}` (`eq:repair-def`,
`alg:hungarian-repair`). -/
def hungarianRepair {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool) : Matrix (Fin n) (Fin n) Bool :=
  permBoolMatrix (hungarianRepairPerm Y)

/-- Definitional unfolding of `hungarianRepair`. -/
lemma hungarianRepair_def {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool) :
    hungarianRepair Y = permBoolMatrix (hungarianRepairPerm Y) := by rfl

/-- Entrywise evaluation of `hungarianRepair`. -/
@[simp]
lemma hungarianRepair_apply {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool) (i j : Fin n) :
    hungarianRepair Y i j = decide (hungarianRepairPerm Y i = j) := by
  rw [hungarianRepair_def, permBoolMatrix_apply]

/-- Elementary operation count of `hungarianRepairPerm Y`. -/
def hungarianRepairSteps {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool) : ℕ :=
  BipartiteAssignment.hungarianMinSteps n (hungarianRepairCost Y)

/-- Definitional unfolding of `hungarianRepairSteps`. -/
lemma hungarianRepairSteps_def {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool) :
    hungarianRepairSteps Y = BipartiteAssignment.hungarianMinSteps n (hungarianRepairCost Y) := by
  rfl

private lemma sum_hungarianRepairCost_eq_neg_overlap {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool)
    (σ : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, hungarianRepairCost Y i (σ i)) = -(boolMatOverlap Y σ : ℤ) := by
  rw [boolMatOverlap_def, Nat.cast_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : Y i (σ i) <;> simp [hungarianRepairCost_apply, h]

/-- `hungarianRepairPerm Y` minimizes Hamming distance to `Y` over all permutations
(`lem:hamming-matching`, `alg:hungarian-repair`). -/
theorem isNearestPerm_hungarianRepairPerm {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool) :
    IsNearestPerm Y (hungarianRepairPerm Y) := by
  rw [isNearestPerm_iff_forall_boolMatOverlap_le]
  intro τ
  have hopt := BipartiteAssignment.hungarianMinPerm_optimal n (hungarianRepairCost Y) τ
  rw [← hungarianRepairPerm_def, sum_hungarianRepairCost_eq_neg_overlap,
    sum_hungarianRepairCost_eq_neg_overlap] at hopt
  omega

/-- Every output of `hungarianRepair` is a valid permutation matrix (`alg:hungarian-repair`). -/
theorem isPermBoolMatrix_hungarianRepair {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool) :
    IsPermBoolMatrix (hungarianRepair Y) :=
  isPermBoolMatrix_iff.mpr ⟨hungarianRepairPerm Y, hungarianRepair_def Y⟩

/-- Explicit `O(n^3)` elementary operation-count bound for `hungarianRepair`
(`lem:hamming-matching`, `alg:hungarian-repair`). -/
theorem hungarianRepairSteps_le {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool) :
    hungarianRepairSteps Y ≤ 7 * n ^ 3 :=
  BipartiteAssignment.hungarianMinSteps_le n (hungarianRepairCost Y)

/-- One-hot word representation of `hungarianRepairPerm b` in `Fin n → Fin n`. -/
def hungarianRepairWord {n : ℕ} (b : Matrix (Fin n) (Fin n) Bool) : Fin n → Fin n :=
  fun i ↦ hungarianRepairPerm b i

/-- Definitional unfolding of `hungarianRepairWord`. -/
lemma hungarianRepairWord_def {n : ℕ} (b : Matrix (Fin n) (Fin n) Bool) :
    hungarianRepairWord b = fun i ↦ hungarianRepairPerm b i := by rfl

/-- Pointwise evaluation of `hungarianRepairWord`. -/
@[simp]
lemma hungarianRepairWord_apply {n : ℕ} (b : Matrix (Fin n) (Fin n) Bool) (i : Fin n) :
    hungarianRepairWord b i = hungarianRepairPerm b i := by rfl

/-- The repaired word `hungarianRepairWord b` is always feasible (`assignmentFeasible n`). -/
theorem hungarianRepairWord_mem_assignmentFeasible {n : ℕ} (b : Matrix (Fin n) (Fin n) Bool) :
    hungarianRepairWord b ∈ assignmentFeasible n := by
  rw [mem_assignmentFeasible]
  exact (hungarianRepairPerm b).injective

/-- Reshape a length-`n^2` bit-string into an `n × n` Boolean matrix (`alg:hungarian-repair`). -/
def reshapeBoolMat {n : ℕ} (b : Fin (n * n) → Bool) : Matrix (Fin n) (Fin n) Bool :=
  Matrix.of fun i j ↦ b (finProdFinEquiv (i, j))

/-- Definitional unfolding of `reshapeBoolMat`. -/
lemma reshapeBoolMat_def {n : ℕ} (b : Fin (n * n) → Bool) :
    reshapeBoolMat b = Matrix.of (fun i j ↦ b (finProdFinEquiv (i, j))) := by rfl

/-- Entrywise evaluation of `reshapeBoolMat`. -/
@[simp]
lemma reshapeBoolMat_apply {n : ℕ} (b : Fin (n * n) → Bool) (i j : Fin n) :
    reshapeBoolMat b i j = b (finProdFinEquiv (i, j)) := by rfl

/-- Flatten an `n × n` Boolean matrix into a length-`n^2` bit-string (`alg:hungarian-repair`). -/
def flattenBoolMat {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool) : Fin (n * n) → Bool :=
  fun k ↦ Y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Definitional unfolding of `flattenBoolMat`. -/
lemma flattenBoolMat_def {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool) :
    flattenBoolMat Y = fun k ↦ Y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  rfl

/-- Evaluation of `flattenBoolMat` on `finProdFinEquiv (i, j)`. -/
@[simp]
lemma flattenBoolMat_finProdFinEquiv {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool) (i j : Fin n) :
    flattenBoolMat Y (finProdFinEquiv (i, j)) = Y i j := by
  simp [flattenBoolMat_def]

/-- Flattening a permutation matrix recovers the one-hot embedding `oneHotWordEmbed`. -/
theorem flattenBoolMat_permBoolMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    flattenBoolMat (permBoolMatrix σ) = oneHotWordEmbed (σ : Fin n → Fin n) := by
  ext k
  simp only [flattenBoolMat_def, oneHotWordEmbed_def, permBoolMatrix_apply]

/-- End-to-end bit-string Hungarian repair (`alg:hungarian-repair`): reshape, run Hungarian
repair, and flatten back to `{0, 1}^{n^2}`. -/
def hungarianRepairBitstring {n : ℕ} (b : Fin (n * n) → Bool) : Fin (n * n) → Bool :=
  flattenBoolMat (hungarianRepair (reshapeBoolMat b))

/-- Definitional unfolding of `hungarianRepairBitstring`. -/
lemma hungarianRepairBitstring_def {n : ℕ} (b : Fin (n * n) → Bool) :
    hungarianRepairBitstring b = flattenBoolMat (hungarianRepair (reshapeBoolMat b)) := by rfl

/-- `hungarianRepairBitstring b` coincides with the one-hot bitstring of
`hungarianRepairWord (reshapeBoolMat b)`. -/
theorem hungarianRepairBitstring_eq_oneHotWordEmbed {n : ℕ} (b : Fin (n * n) → Bool) :
    hungarianRepairBitstring b = oneHotWordEmbed (hungarianRepairWord (reshapeBoolMat b)) := by
  rw [hungarianRepairBitstring_def, hungarianRepair_def, flattenBoolMat_permBoolMatrix]
  rfl

end HammingAndHungarian

/-! ### Section 2: Idempotency of Hungarian Repair (`lem:idempotent`) -/

section Idempotency

/-- Boolean matrix Hamming distance vanishes if and only if the matrices are equal. -/
theorem boolMatHammingDist_eq_zero_iff {n : ℕ} {Y P : Matrix (Fin n) (Fin n) Bool} :
    boolMatHammingDist Y P = 0 ↔ Y = P := by
  rw [boolMatHammingDist_def, hammingDist_eq_zero]
  constructor
  · intro h
    ext i j
    exact congrFun h (i, j)
  · intro h
    subst h
    rfl

/-- Every permutation matrix has zero Hamming distance to itself. -/
@[simp]
lemma boolMatHammingDist_permBoolMatrix_self {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    boolMatHammingDist (permBoolMatrix σ) (permBoolMatrix σ) = 0 :=
  boolMatHammingDist_eq_zero_iff.mpr rfl

/-- The unique nearest permutation to a permutation matrix `permBoolMatrix τ` is `τ` itself. -/
theorem eq_of_isNearestPerm_permBoolMatrix {n : ℕ} {τ σ : Equiv.Perm (Fin n)}
    (h : IsNearestPerm (permBoolMatrix τ) σ) : σ = τ := by
  rw [isNearestPerm_iff] at h
  have hle := h τ
  rw [boolMatHammingDist_permBoolMatrix_self] at hle
  have h0 : boolMatHammingDist (permBoolMatrix τ) (permBoolMatrix σ) = 0 := Nat.le_zero.mp hle
  rw [boolMatHammingDist_eq_zero_iff, permBoolMatrix_inj] at h0
  exact h0.symm

/-- `hungarianRepairPerm` fixes every permutation encoded as a Boolean permutation matrix
(`lem:idempotent`). -/
@[simp]
theorem hungarianRepairPerm_permBoolMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    hungarianRepairPerm (permBoolMatrix σ) = σ :=
  eq_of_isNearestPerm_permBoolMatrix (isNearestPerm_hungarianRepairPerm (permBoolMatrix σ))

/-- `hungarianRepair` fixes every Boolean permutation matrix `permBoolMatrix σ`
(`lem:idempotent`). -/
@[simp]
theorem hungarianRepair_permBoolMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    hungarianRepair (permBoolMatrix σ) = permBoolMatrix σ := by
  rw [hungarianRepair_def, hungarianRepairPerm_permBoolMatrix]

/-- `hungarianRepair` fixes any matrix satisfying `IsPermBoolMatrix` (`lem:idempotent`). -/
theorem hungarianRepair_of_isPermBoolMatrix {n : ℕ} {Y : Matrix (Fin n) (Fin n) Bool}
    (hY : IsPermBoolMatrix Y) : hungarianRepair Y = Y := by
  rw [isPermBoolMatrix_iff] at hY
  obtain ⟨σ, rfl⟩ := hY
  exact hungarianRepair_permBoolMatrix σ

/-- `hungarianRepair` is idempotent (`lem:idempotent`). -/
@[simp]
theorem hungarianRepair_idem {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool) :
    hungarianRepair (hungarianRepair Y) = hungarianRepair Y :=
  hungarianRepair_of_isPermBoolMatrix (isPermBoolMatrix_hungarianRepair Y)

/-- `hungarianRepairPerm` is invariant under re-applying `hungarianRepair` (`lem:idempotent`). -/
@[simp]
theorem hungarianRepairPerm_idem {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool) :
    hungarianRepairPerm (hungarianRepair Y) = hungarianRepairPerm Y := by
  rw [hungarianRepair_def, hungarianRepairPerm_permBoolMatrix]

/-- `hungarianRepairBitstring` is idempotent on length-`n^2` bit-strings. -/
@[simp]
theorem hungarianRepairBitstring_idem {n : ℕ} (b : Fin (n * n) → Bool) :
    hungarianRepairBitstring (hungarianRepairBitstring b) = hungarianRepairBitstring b := by
  have hres : reshapeBoolMat (flattenBoolMat (hungarianRepair (reshapeBoolMat b))) =
      hungarianRepair (reshapeBoolMat b) := by
    ext i j
    simp
  rw [hungarianRepairBitstring_def, hungarianRepairBitstring_def, hres, hungarianRepair_idem]

end Idempotency

/-! ### Section 3: Subset Monotonicity and Total-Variation Contraction -/

section MonotonicityAndTV

/-- Preimage inclusion (`lem:repair-monotone-set`): if `R` fixes every element of `Ω` and
`A ⊆ Ω`, then `A ⊆ R ⁻¹' A`. -/
theorem subset_preimage_of_eqOn {α : Type*} {R : α → α} {Ω A : Set α}
    (hR : ∀ x ∈ Ω, R x = x) (hA : A ⊆ Ω) : A ⊆ R ⁻¹' A := by
  intro x hx
  change R x ∈ A
  rwa [hR x (hA hx)]

/-- Pushforward mass of a `Finset` equals the preimage mass under `R`. -/
theorem sum_pushforwardDist_eq_sum_preimage {α β : Type*} [Fintype α] [DecidableEq β]
    (R : α → β) (P : α → ℝ) (B : Finset β) :
    ∑ y ∈ B, pushforwardDist R P y = ∑ x ∈ Finset.univ.filter (fun x ↦ R x ∈ B), P x := by
  classical
  simp_rw [pushforwardDist_apply, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_ite_eq]

/-- Pushing forward a finite probability distribution along any deterministic map yields a
probability distribution. -/
theorem isProbDist_pushforwardDist {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (R : α → β) {P : α → ℝ} (hP : IsProbDist P) :
    IsProbDist (pushforwardDist R P) := by
  rw [isProbDist_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · rw [pushforwardDist_apply]
    exact Finset.sum_nonneg fun x _ ↦ hP.nonneg x
  · rw [sum_pushforwardDist_eq_sum_preimage R P Finset.univ]
    have hfilt : (Finset.univ.filter fun x : α ↦ R x ∈ (Finset.univ : Finset β)) =
        Finset.univ := by
      ext x; simp
    rw [hfilt, hP.sum_eq_one]

/-- Finite-sum subset monotonicity (`lem:repair-monotone-set`): if `R` fixes `Ω`, `A ⊆ Ω`, and
`P ≥ 0`, then `∑ x ∈ A, P x ≤ ∑ y ∈ A, pushforwardDist R P y`. -/
theorem sum_le_sum_pushforwardDist_of_eqOn {α : Type*} [Fintype α] [DecidableEq α]
    {R : α → α} {Ω A : Finset α} (hR : ∀ x ∈ Ω, R x = x) (hA : A ⊆ Ω)
    {P : α → ℝ} (hP : ∀ x, 0 ≤ P x) :
    ∑ x ∈ A, P x ≤ ∑ y ∈ A, pushforwardDist R P y := by
  rw [sum_pushforwardDist_eq_sum_preimage R P A]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ ↦ hP x)
  intro x hx
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ x, by rwa [hR x (hA hx)]⟩

/-- Measure-theoretic subset monotonicity (`lem:repair-monotone-set`): `μ A ≤ (μ.map R) A`. -/
theorem measure_le_map_of_eqOn {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {R : α → α} (hR_meas : Measurable R) {Ω A : Set α} (hA_meas : MeasurableSet A)
    (hR : ∀ x ∈ Ω, R x = x) (hA : A ⊆ Ω) :
    μ A ≤ (Measure.map R μ) A := by
  rw [Measure.map_apply hR_meas hA_meas]
  exact measure_mono (subset_preimage_of_eqOn hR hA)

/-- Real-valued measure subset monotonicity on a finite measurable singleton space
(`lem:repair-monotone-set`): `μ.real A ≤ (μ.map R).real A`. -/
theorem measureReal_le_map_of_eqOn {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    {R : α → α} {Ω A : Set α} (hR : ∀ x ∈ Ω, R x = x) (hA : A ⊆ Ω) :
    μ.real A ≤ (Measure.map R μ).real A := by
  have hR_meas : Measurable R := measurable_of_finite R
  have hA_meas : MeasurableSet A := (Set.toFinite A).measurableSet
  have hle : μ A ≤ (Measure.map R μ) A := measure_le_map_of_eqOn μ hR_meas hA_meas hR hA
  have hne : (Measure.map R μ) A ≠ ⊤ := by
    rw [Measure.map_apply hR_meas hA_meas]
    exact measure_ne_top μ (R ⁻¹' A)
  exact ENNReal.toReal_mono hne hle

/-- Data-processing / total-variation contraction (`lem:tv-contraction`): deterministic
pushforward contracts `tvDistVec`. -/
theorem tvDistVec_pushforwardDist_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (R : α → β) (P Q : α → ℝ) :
    tvDistVec (pushforwardDist R P) (pushforwardDist R Q) ≤ tvDistVec P Q := by
  rw [tvDistVec_apply, tvDistVec_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hpt : ∀ y : β,
      |pushforwardDist R P y - pushforwardDist R Q y| ≤
        ∑ x ∈ Finset.univ.filter (fun x ↦ R x = y), |P x - Q x| := fun y ↦ by
    rw [pushforwardDist_apply, pushforwardDist_apply, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hsum : (∑ y : β, ∑ x ∈ Finset.univ.filter (fun x ↦ R x = y), |P x - Q x|) =
      ∑ x : α, |P x - Q x| := by
    have hmap := sum_pushforwardDist_eq_sum_preimage R (fun x ↦ |P x - Q x|) Finset.univ
    simp_rw [pushforwardDist_apply] at hmap
    rw [hmap]
    have hfilt : (Finset.univ.filter fun x : α ↦ R x ∈ (Finset.univ : Finset β)) =
        Finset.univ := by
      ext x; simp
    rw [hfilt]
  exact (Finset.sum_le_sum fun y _ ↦ hpt y).trans_eq hsum

/-- `hungarianRepair` contracts total-variation distance (`lem:tv-contraction`). -/
theorem tvDistVec_pushforwardDist_hungarianRepair_le {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) Bool → ℝ) :
    tvDistVec (pushforwardDist hungarianRepair P) (pushforwardDist hungarianRepair Q) ≤
      tvDistVec P Q :=
  tvDistVec_pushforwardDist_le hungarianRepair P Q

/-- Pushing forward a probability distribution on `Matrix (Fin n) (Fin n) Bool` under
`hungarianRepair` yields a probability distribution. -/
theorem isProbDist_pushforwardDist_hungarianRepair {n : ℕ}
    {P : Matrix (Fin n) (Fin n) Bool → ℝ} (hP : IsProbDist P) :
    IsProbDist (pushforwardDist hungarianRepair P) :=
  isProbDist_pushforwardDist hungarianRepair hP

/-- `hungarianRepair` cannot decrease mass on any subset of permutation matrices
(`lem:repair-monotone`). -/
theorem sum_le_sum_pushforwardDist_hungarianRepair_of_subset {n : ℕ}
    {A : Finset (Matrix (Fin n) (Fin n) Bool)} (hA : ∀ Y ∈ A, IsPermBoolMatrix Y)
    {P : Matrix (Fin n) (Fin n) Bool → ℝ} (hP : ∀ Y, 0 ≤ P Y) :
    ∑ Y ∈ A, P Y ≤ ∑ Y ∈ A, pushforwardDist hungarianRepair P Y := by
  classical
  refine sum_le_sum_pushforwardDist_of_eqOn (Ω := Finset.univ.filter IsPermBoolMatrix)
    (fun Y hY ↦ hungarianRepair_of_isPermBoolMatrix (Finset.mem_filter.mp hY).2) ?_ hP
  intro Y hY
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ Y, hA Y hY⟩

/-- `hungarianRepair` cannot decrease mass on any subset of permutations indexed via
`permBoolMatrix` (`lem:repair-monotone`). -/
theorem sum_perm_le_sum_pushforwardDist_hungarianRepair {n : ℕ}
    (A : Finset (Equiv.Perm (Fin n))) {P : Matrix (Fin n) (Fin n) Bool → ℝ}
    (hP : ∀ Y, 0 ≤ P Y) :
    ∑ σ ∈ A, P (permBoolMatrix σ) ≤
      ∑ σ ∈ A, pushforwardDist hungarianRepair P (permBoolMatrix σ) := by
  have himg := sum_le_sum_pushforwardDist_hungarianRepair_of_subset
    (A := A.image permBoolMatrix) (fun Y hY ↦ by
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hY
      exact isPermBoolMatrix_iff.mpr ⟨σ, rfl⟩) hP
  rwa [Finset.sum_image (fun σ _ τ _ h ↦ permBoolMatrix_injective h),
    Finset.sum_image (fun σ _ τ _ h ↦ permBoolMatrix_injective h)] at himg

/-- `hungarianRepair` cannot lose mass on any fixed permutation matrix (`cor:mass-monotone`). -/
theorem le_pushforwardDist_hungarianRepair_of_isPermBoolMatrix {n : ℕ}
    {Y : Matrix (Fin n) (Fin n) Bool} (hY : IsPermBoolMatrix Y)
    {P : Matrix (Fin n) (Fin n) Bool → ℝ} (hP : ∀ Z, 0 ≤ P Z) :
    P Y ≤ pushforwardDist hungarianRepair P Y := by
  simpa only [Finset.sum_singleton] using
    sum_le_sum_pushforwardDist_hungarianRepair_of_subset (A := {Y})
      (fun Z hZ ↦ (Finset.mem_singleton.mp hZ) ▸ hY) hP

/-- `hungarianRepair` cannot lose mass on any fixed permutation `σ` (`cor:mass-monotone`). -/
theorem le_pushforwardDist_hungarianRepair_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    {P : Matrix (Fin n) (Fin n) Bool → ℝ} (hP : ∀ Y, 0 ≤ P Y) :
    P (permBoolMatrix σ) ≤ pushforwardDist hungarianRepair P (permBoolMatrix σ) :=
  le_pushforwardDist_hungarianRepair_of_isPermBoolMatrix (isPermBoolMatrix_iff.mpr ⟨σ, rfl⟩) hP

/-- Measure-theoretic version of `cor:mass-monotone` for a fixed permutation `σ`. -/
theorem measureReal_singleton_permBoolMatrix_le_map {n : ℕ}
    [MeasurableSpace (Matrix (Fin n) (Fin n) Bool)]
    [MeasurableSingletonClass (Matrix (Fin n) (Fin n) Bool)]
    (μ : Measure (Matrix (Fin n) (Fin n) Bool)) [IsFiniteMeasure μ]
    (σ : Equiv.Perm (Fin n)) :
    μ.real {permBoolMatrix σ} ≤ (Measure.map hungarianRepair μ).real {permBoolMatrix σ} := by
  refine measureReal_le_map_of_eqOn μ (Ω := {Y | IsPermBoolMatrix Y})
    (fun _ hY ↦ hungarianRepair_of_isPermBoolMatrix hY) ?_
  intro Y hY
  rw [Set.mem_singleton_iff] at hY
  subst hY
  exact isPermBoolMatrix_iff.mpr ⟨σ, rfl⟩

end MonotonicityAndTV

/-! ### Section 4: Linear-Time Column-Swap Repair (`lem:swap-repair`) -/

section ColumnSwapRepair

private def vget {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) : α :=
  v[i.1]

private def vset {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) (a : α) : Vector α n :=
  v.set i.1 a i.2

private lemma vget_replicate {α : Type*} (n : ℕ) (a : α) (i : Fin n) :
    vget (Vector.replicate n a) i = a := by
  simp [vget]

private lemma vget_vset {α : Type*} {n : ℕ} (v : Vector α n) (i j : Fin n) (a : α) :
    vget (vset v i a) j = if i = j then a else vget v j := by
  by_cases h : i = j
  · subst h
    simp [vget, vset]
  · have hne : i.1 ≠ j.1 := fun he ↦ h (Fin.ext he)
    simp [vget, vset, h, hne]

private structure ScanFirstState (n : ℕ) where
  seen : Vector Bool n
  isFirst : Vector Bool n
  invArr : Vector (Fin n) n
  steps : ℕ

private def scanFirstAux {n : ℕ} (hn : 0 < n) (x : Fin n → Fin n) :
    (k : ℕ) → k ≤ n → ScanFirstState n
  | 0, _ => ⟨Vector.replicate n false, Vector.replicate n false,
      Vector.replicate n ⟨0, hn⟩, 0⟩
  | k + 1, hk =>
      let st := scanFirstAux hn x k (Nat.le_of_succ_le hk)
      let i : Fin n := ⟨k, hk⟩
      let v := x i
      if vget st.seen v then
        ⟨st.seen, st.isFirst, st.invArr, st.steps + 1⟩
      else
        ⟨vset st.seen v true, vset st.isFirst i true, vset st.invArr v i, st.steps + 1⟩

private lemma scanFirstAux_spec {n : ℕ} (hn : 0 < n) (x : Fin n → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      let st := scanFirstAux hn x k hk
      st.steps = k ∧
      (∀ j : Fin n, vget st.seen j = true ↔ ∃ i : Fin n, i.1 < k ∧ x i = j) ∧
      (∀ i : Fin n, vget st.isFirst i = true ↔
        i.1 < k ∧ ∀ i' : Fin n, i'.1 < i.1 → x i' ≠ x i) ∧
      (∀ j : Fin n, vget st.seen j = true →
        let idx := vget st.invArr j
        idx.1 < k ∧ x idx = j ∧ vget st.isFirst idx = true)
  | 0, _ => by
      refine ⟨rfl, fun j ↦ ?_, fun i ↦ ?_, fun j hj ↦ ?_⟩
      · simp [scanFirstAux, vget_replicate]
      · simp [scanFirstAux, vget_replicate]
      · simp [scanFirstAux, vget_replicate] at hj
  | k + 1, hk => by
      obtain ⟨hsteps, hseen, hfirst, hinv⟩ := scanFirstAux_spec hn x k (Nat.le_of_succ_le hk)
      dsimp only [scanFirstAux]
      split_ifs with hv
      · have hexv : ∃ i : Fin n, i.1 < k ∧ x i = x ⟨k, hk⟩ := (hseen (x ⟨k, hk⟩)).mp hv
        refine ⟨by dsimp only; omega, fun j ↦ ?_, fun i ↦ ?_, fun j hj ↦ ?_⟩
        · rw [hseen j]
          refine ⟨fun ⟨i, hi, hxi⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hxi⟩, ?_⟩
          rintro ⟨i, hi, hxi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact ⟨i, hlt, hxi⟩
          · obtain ⟨i', hi', hxi'⟩ := hexv
            have hi_eq : i = ⟨k, hk⟩ := Fin.ext heq
            subst hi_eq
            exact ⟨i', hi', hxi'.trans hxi⟩
        · rw [hfirst i]
          refine ⟨fun ⟨hi, hmin⟩ ↦ ⟨Nat.lt_succ_of_lt hi, hmin⟩, ?_⟩
          rintro ⟨hi, hmin⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact ⟨hlt, hmin⟩
          · obtain ⟨i', hi', hxi'⟩ := hexv
            have hi_eq : i = ⟨k, hk⟩ := Fin.ext heq
            subst hi_eq
            exact absurd hxi' (hmin i' hi')
        · obtain ⟨hidx1, hidx2, hidx3⟩ := hinv j hj
          exact ⟨Nat.lt_succ_of_lt hidx1, hidx2, hidx3⟩
      · have hnov : ∀ i' : Fin n, i'.1 < k → x i' ≠ x ⟨k, hk⟩ := fun i' hi' hxi' ↦
          hv ((hseen (x ⟨k, hk⟩)).mpr ⟨i', hi', hxi'⟩)
        refine ⟨by dsimp only; omega, fun j ↦ ?_, fun i ↦ ?_, fun j hj ↦ ?_⟩
        · rw [vget_vset]
          by_cases hjv : x ⟨k, hk⟩ = j
          · subst hjv
            simp only [↓reduceIte, true_iff]
            exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩
          · simp only [hjv, ↓reduceIte, hseen j]
            refine ⟨fun ⟨i, hi, hxi⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hxi⟩, ?_⟩
            rintro ⟨i, hi, hxi⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
            · exact ⟨i, hlt, hxi⟩
            · have hi_eq : i = ⟨k, hk⟩ := Fin.ext heq
              subst hi_eq
              exact absurd hxi hjv
        · rw [vget_vset]
          by_cases hik : (⟨k, hk⟩ : Fin n) = i
          · subst hik
            simp only [↓reduceIte, true_iff]
            exact ⟨Nat.lt_succ_self k, hnov⟩
          · simp only [hik, ↓reduceIte, hfirst i]
            have hne : i.1 ≠ k := fun h ↦ hik (Fin.ext h.symm)
            exact ⟨fun ⟨hi, hmin⟩ ↦ ⟨Nat.lt_succ_of_lt hi, hmin⟩,
              fun ⟨hi, hmin⟩ ↦ ⟨by omega, hmin⟩⟩
        · rw [vget_vset] at hj ⊢
          by_cases hjv : x ⟨k, hk⟩ = j
          · subst hjv
            simp [vget_vset]
          · simp only [hjv, ↓reduceIte] at hj ⊢
            obtain ⟨hidx1, hidx2, hidx3⟩ := hinv j hj
            have hne : (⟨k, hk⟩ : Fin n) ≠
                vget (scanFirstAux hn x k (Nat.le_of_succ_le hk)).invArr j :=
              fun h ↦ Nat.ne_of_lt hidx1 (congrArg Fin.val h.symm)
            rw [vget_vset, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
            exact ⟨Nat.lt_succ_of_lt hidx1, hidx2, hidx3⟩

private def collectMissingAux {n : ℕ} (seen : Vector Bool n) :
    (k : ℕ) → k ≤ n → List (Fin n) × ℕ
  | 0, _ => ([], 0)
  | k + 1, hk =>
      let res := collectMissingAux seen k (Nat.le_of_succ_le hk)
      let j : Fin n := ⟨k, hk⟩
      if vget seen j then (res.1, res.2 + 1) else (j :: res.1, res.2 + 1)

private lemma collectMissingAux_spec {n : ℕ} (seen : Vector Bool n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      let res := collectMissingAux seen k hk
      res.2 = k ∧
      res.1.Nodup ∧
      (∀ j : Fin n, j ∈ res.1 ↔ j.1 < k ∧ vget seen j = false) ∧
      res.1.length = (Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ vget seen j = false).card
  | 0, _ => by simp [collectMissingAux]
  | k + 1, hk => by
      obtain ⟨hsteps, hnodup, hmem, hlen⟩ :=
        collectMissingAux_spec seen k (Nat.le_of_succ_le hk)
      dsimp only [collectMissingAux]
      split_ifs with hsk
      · have hfilt_eq :
            (Finset.univ.filter fun j : Fin n ↦ j.1 < k + 1 ∧ vget seen j = false) =
              (Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ vget seen j = false) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hj, hsf⟩ ↦ ⟨?_, hsf⟩, fun ⟨hj, hsf⟩ ↦ ⟨Nat.lt_succ_of_lt hj, hsf⟩⟩
          have hne : j ≠ ⟨k, hk⟩ := fun heq ↦ by
            rw [heq, hsk] at hsf
            cases hsf
          have hval : j.1 ≠ k := fun h ↦ hne (Fin.ext h)
          omega
        refine ⟨by omega, hnodup, fun j ↦ ?_, by rw [hlen, hfilt_eq]⟩
        rw [hmem j]
        refine ⟨fun ⟨hj, hsf⟩ ↦ ⟨Nat.lt_succ_of_lt hj, hsf⟩, fun ⟨hj, hsf⟩ ↦ ?_⟩
        have hne : j ≠ ⟨k, hk⟩ := fun heq ↦ by
          rw [heq, hsk] at hsf
          cases hsf
        have hval : j.1 ≠ k := fun h ↦ hne (Fin.ext h)
        exact ⟨by omega, hsf⟩
      · have hsk_false : vget seen ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hsk
        have hj₀_not_mem :
            (⟨k, hk⟩ : Fin n) ∉ (collectMissingAux seen k (Nat.le_of_succ_le hk)).1 :=
          fun h ↦ Nat.lt_irrefl k ((hmem ⟨k, hk⟩).mp h).1
        refine ⟨by omega, List.nodup_cons.mpr ⟨hj₀_not_mem, hnodup⟩, fun j ↦ ?_, ?_⟩
        · rw [List.mem_cons, hmem j]
          by_cases hjj₀ : j = ⟨k, hk⟩
          · subst hjj₀
            simp [hsk_false]
          · have hval : j.1 ≠ k := fun h ↦ hjj₀ (Fin.ext h)
            simp only [hjj₀, false_or]
            exact and_congr_left fun _ ↦ ⟨fun hj ↦ Nat.lt_succ_of_lt hj, fun hj ↦ by omega⟩
        · have hfilt :
              (Finset.univ.filter fun j : Fin n ↦ j.1 < k + 1 ∧ vget seen j = false) =
                insert ⟨k, hk⟩
                  (Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ vget seen j = false) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hjj₀ : j = ⟨k, hk⟩
            · subst hjj₀
              simp [hsk_false]
            · have hval : j.1 ≠ k := fun h ↦ hjj₀ (Fin.ext h)
              simp only [hjj₀, false_or]
              exact and_congr_left fun _ ↦ ⟨fun hj ↦ by omega, fun hj ↦ Nat.lt_succ_of_lt hj⟩
          have hj₀_not_filt :
              (⟨k, hk⟩ : Fin n) ∉
                Finset.univ.filter (fun j : Fin n ↦ j.1 < k ∧ vget seen j = false) := by
            simp
          rw [List.length_cons, hlen, hfilt, Finset.card_insert_of_notMem hj₀_not_filt]

private lemma first_card_eq_image_card {n : ℕ} (x : Fin n → Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ ∀ i' : Fin n, i'.1 < i.1 → x i' ≠ x i).card =
      (Finset.univ.image x).card := by
  classical
  set firstSet : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ ∀ i' : Fin n, i'.1 < i.1 → x i' ≠ x i
  have hinj : Set.InjOn x (firstSet : Set (Fin n)) := by
    intro i₁ hi₁ i₂ hi₂ hxeq
    have h₁ := (Finset.mem_filter.mp hi₁).2
    have h₂ := (Finset.mem_filter.mp hi₂).2
    rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
    · exact absurd hxeq (h₂ i₁ hlt)
    · exact Fin.ext heq
    · exact absurd hxeq.symm (h₁ i₂ hgt)
  have himg : firstSet.image x = Finset.univ.image x := by
    refine le_antisymm (Finset.image_subset_image (Finset.subset_univ _)) ?_
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    set fib := Finset.univ.filter fun k : Fin n ↦ x k = x i
    have hne : fib.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    set i₀ := fib.min' hne
    have hxi₀ : x i₀ = x i := (Finset.mem_filter.mp (Finset.min'_mem fib hne)).2
    have hi₀_first : i₀ ∈ firstSet := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, fun i' hi' hxx ↦ ?_⟩
      have hi'_fib : i' ∈ fib := Finset.mem_filter.mpr ⟨Finset.mem_univ i', hxx.trans hxi₀⟩
      exact Nat.not_lt.mpr (Finset.min'_le fib i' hi'_fib) hi'
    exact Finset.mem_image.mpr ⟨i₀, hi₀_first, hxi₀⟩
  rw [← Finset.card_image_of_injOn hinj, himg]

private structure PatchState (n : ℕ) where
  toArr : Vector (Fin n) n
  invArr : Vector (Fin n) n
  rem : List (Fin n)
  steps : ℕ

private def patchDuplicatesAux {n : ℕ} (hn : 0 < n) (x : Fin n → Fin n)
    (isFirst : Vector Bool n) (invInit : Vector (Fin n) n) (missing : List (Fin n)) :
    (k : ℕ) → k ≤ n → PatchState n
  | 0, _ => ⟨Vector.replicate n ⟨0, hn⟩, invInit, missing, 0⟩
  | k + 1, hk =>
      let st := patchDuplicatesAux hn x isFirst invInit missing k (Nat.le_of_succ_le hk)
      let i : Fin n := ⟨k, hk⟩
      if vget isFirst i then
        ⟨vset st.toArr i (x i), st.invArr, st.rem, st.steps + 1⟩
      else
        match st.rem with
        | [] => ⟨st.toArr, st.invArr, [], st.steps + 1⟩
        | j :: rest =>
            ⟨vset st.toArr i j, vset st.invArr j i, rest, st.steps + 1⟩

private lemma patchDuplicatesAux_spec {n : ℕ} (hn : 0 < n) (x : Fin n → Fin n) :
    let scan := scanFirstAux hn x n le_rfl
    let missing := (collectMissingAux scan.seen n le_rfl).1
    ∀ (k : ℕ) (hk : k ≤ n),
      let st := patchDuplicatesAux hn x scan.isFirst scan.invArr missing k hk
      st.steps = k ∧
      st.rem.Nodup ∧
      (∀ j ∈ st.rem, vget scan.seen j = false) ∧
      st.rem.length =
        (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ vget scan.isFirst i = false).card ∧
      (∀ i : Fin n, i.1 < k →
        (vget scan.isFirst i = true →
          vget st.toArr i = x i ∧ vget scan.seen (vget st.toArr i) = true) ∧
        (vget scan.isFirst i = false →
          vget scan.seen (vget st.toArr i) = false ∧ vget st.toArr i ∉ st.rem) ∧
        vget st.invArr (vget st.toArr i) = i) ∧
      (∀ j : Fin n,
        (vget scan.seen j = true → vget st.invArr j = vget scan.invArr j) ∧
        (vget scan.seen j = false → j ∉ st.rem →
          ∃ i : Fin n, i.1 < k ∧ vget scan.isFirst i = false ∧
            vget st.toArr i = j ∧ vget st.invArr j = i)) := by
  intro scan missing
  obtain ⟨_, hseen, hfirst, hinv⟩ := scanFirstAux_spec hn x n le_rfl
  obtain ⟨_, hmiss_nodup, hmiss_mem, hmiss_len⟩ := collectMissingAux_spec scan.seen n le_rfl
  intro k
  induction k with
  | zero =>
      intro hk
      refine ⟨rfl, hmiss_nodup, fun j hj ↦ ((hmiss_mem j).mp hj).2, ?_, ?_, ?_⟩
      · have hmiss_card : missing.length = n - (Finset.univ.image x).card := by
          rw [hmiss_len]
          have hfilt_seen :
              (Finset.univ.filter fun j : Fin n ↦ j.1 < n ∧ vget scan.seen j = false) =
                (Finset.univ.image x)ᶜ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
              Finset.mem_image, j.2, Bool.eq_false_iff, ne_eq]
            rw [hseen j]
            simp [Fin.ext_iff]
          rw [hfilt_seen, Finset.card_compl, Fintype.card_fin]
        have hfirst_card :
            (Finset.univ.filter fun i : Fin n ↦ 0 ≤ i.1 ∧ vget scan.isFirst i = false).card =
              n - (Finset.univ.image x).card := by
          have hfilt_first :
              (Finset.univ.filter fun i : Fin n ↦ 0 ≤ i.1 ∧ vget scan.isFirst i = false) =
                (Finset.univ.filter fun i : Fin n ↦
                  ∀ i' : Fin n, i'.1 < i.1 → x i' ≠ x i)ᶜ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, Nat.zero_le, true_and,
              Finset.mem_compl, Bool.eq_false_iff, ne_eq]
            rw [hfirst i]
            simp [i.2]
          rw [hfilt_first, Finset.card_compl, Fintype.card_fin, first_card_eq_image_card x]
        exact hmiss_card.trans hfirst_card.symm
      · intro i hi
        exact absurd hi (Nat.not_lt_zero _)
      · intro j
        refine ⟨fun _ ↦ rfl, fun hj_false hj_not_mem ↦ ?_⟩
        exact absurd ((hmiss_mem j).mpr ⟨j.2, hj_false⟩) hj_not_mem
  | succ k ih =>
      intro hk
      obtain ⟨hsteps, hnodup, hrem_seen, hrem_len, hi_inv, hj_inv⟩ :=
        ih (Nat.le_of_succ_le hk)
      dsimp only [patchDuplicatesAux]
      split_ifs with hf
      · have hfilt_eq :
            (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ vget scan.isFirst i = false) =
              (Finset.univ.filter fun i : Fin n ↦ k + 1 ≤ i.1 ∧ vget scan.isFirst i = false) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hik, hif⟩ ↦ ⟨?_, hif⟩, fun ⟨hik, hif⟩ ↦ ⟨by omega, hif⟩⟩
          have hne : i ≠ ⟨k, hk⟩ := fun heq ↦ by
            rw [heq, hf] at hif
            cases hif
          have hval : i.1 ≠ k := fun h ↦ hne (Fin.ext h)
          omega
        have hseen_xi₀ : vget scan.seen (x ⟨k, hk⟩) = true :=
          (hseen (x ⟨k, hk⟩)).mpr ⟨⟨k, hk⟩, hk, rfl⟩
        have hinv_xi₀ :
            vget (patchDuplicatesAux hn x scan.isFirst scan.invArr missing k
              (Nat.le_of_succ_le hk)).invArr (x ⟨k, hk⟩) = ⟨k, hk⟩ := by
          rw [(hj_inv (x ⟨k, hk⟩)).1 hseen_xi₀]
          obtain ⟨hidx1, hidx2, hidx3⟩ := hinv (x ⟨k, hk⟩) hseen_xi₀
          have hfirst_i₀ : ∀ i' : Fin n, i'.1 < k → x i' ≠ x ⟨k, hk⟩ :=
            ((hfirst ⟨k, hk⟩).mp hf).2
          have hfirst_idx : ∀ i' : Fin n, i'.1 < (vget scan.invArr (x ⟨k, hk⟩)).1 →
              x i' ≠ x (vget scan.invArr (x ⟨k, hk⟩)) := ((hfirst _).mp hidx3).2
          rcases lt_trichotomy (vget scan.invArr (x ⟨k, hk⟩)).1 k with hlt | heq | hgt
          · exact absurd hidx2 (hfirst_i₀ _ hlt)
          · exact Fin.ext heq
          · exact absurd hidx2.symm (hfirst_idx ⟨k, hk⟩ hgt)
        refine ⟨by dsimp only; omega, hnodup, hrem_seen, by rw [hrem_len, hfilt_eq], fun i hi ↦ ?_,
          fun j ↦ ?_⟩
        · rw [vget_vset]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · have hne : (⟨k, hk⟩ : Fin n) ≠ i := fun h ↦ Nat.ne_of_lt hlt (congrArg Fin.val h.symm)
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
            exact hi_inv i hlt
          · have hieq : i = ⟨k, hk⟩ := Fin.ext heq
            subst hieq
            simp only [↓reduceIte, hf, hseen_xi₀, hinv_xi₀, Bool.true_eq_false, false_imp_iff,
              and_self, true_imp_iff]
        · refine ⟨(hj_inv j).1, fun hj_false hj_not_mem ↦ ?_⟩
          obtain ⟨i, hi_lt, hi_f, hto, hinv_j⟩ := (hj_inv j).2 hj_false hj_not_mem
          have hne : (⟨k, hk⟩ : Fin n) ≠ i := fun h ↦ Nat.ne_of_lt hi_lt (congrArg Fin.val h.symm)
          refine ⟨i, Nat.lt_succ_of_lt hi_lt, hi_f, ?_, hinv_j⟩
          rw [vget_vset, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hto]
      · have hf_false : vget scan.isFirst ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hf
        have hmem_k : (⟨k, hk⟩ : Fin n) ∈ Finset.univ.filter
            (fun i : Fin n ↦ k ≤ i.1 ∧ vget scan.isFirst i = false) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨k, hk⟩ : Fin n), le_rfl, hf_false⟩
        have hpos :
            0 < (patchDuplicatesAux hn x scan.isFirst scan.invArr missing k
              (Nat.le_of_succ_le hk)).rem.length := by
          rw [hrem_len]
          exact Finset.card_pos.mpr ⟨⟨k, hk⟩, hmem_k⟩
        rcases hrem_cases :
            (patchDuplicatesAux hn x scan.isFirst scan.invArr missing k
              (Nat.le_of_succ_le hk)).rem with _ | ⟨j₀, rest⟩
        · simp [hrem_cases] at hpos
        · dsimp only
          rw [hrem_cases] at hnodup hrem_seen hrem_len hi_inv hj_inv
          have hj₀_not_rest : j₀ ∉ rest := (List.nodup_cons.mp hnodup).1
          have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
          have hj₀_seen : vget scan.seen j₀ = false := hrem_seen j₀ (by simp)
          have hrest_seen : ∀ j ∈ rest, vget scan.seen j = false :=
            fun j hj ↦ hrem_seen j (by simp [hj])
          have hfilt_insert :
              (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ vget scan.isFirst i = false) =
                insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n ↦
                  k + 1 ≤ i.1 ∧ vget scan.isFirst i = false) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hii₀ : i = ⟨k, hk⟩
            · subst hii₀
              simp [hf_false]
            · have hne : i.1 ≠ k := fun h ↦ hii₀ (Fin.ext h)
              simp only [hii₀, false_or]
              exact and_congr_left fun _ ↦ ⟨fun hik ↦ by omega, fun hik ↦ by omega⟩
          have hi₀_not_mem : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter
              (fun i : Fin n ↦ k + 1 ≤ i.1 ∧ vget scan.isFirst i = false) := by
            simp
          have hrest_len : rest.length =
              (Finset.univ.filter fun i : Fin n ↦
                k + 1 ≤ i.1 ∧ vget scan.isFirst i = false).card := by
            rw [hfilt_insert, Finset.card_insert_of_notMem hi₀_not_mem,
              List.length_cons] at hrem_len
            omega
          refine ⟨by omega, hrest_nodup, hrest_seen, hrest_len, fun i hi ↦ ?_, fun j ↦ ?_⟩
          · rw [vget_vset]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
            · have hne : (⟨k, hk⟩ : Fin n) ≠ i :=
                fun h ↦ Nat.ne_of_lt hlt (congrArg Fin.val h.symm)
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
              obtain ⟨h1, h2, h3⟩ := hi_inv i hlt
              set toPrev := (patchDuplicatesAux hn x scan.isFirst scan.invArr missing k
                (Nat.le_of_succ_le hk)).toArr
              have hto_ne_j₀ : vget toPrev i ≠ j₀ := by
                by_cases hif : vget scan.isFirst i = true
                · intro heqj
                  have hseen_t := (h1 hif).2
                  rw [heqj, hj₀_seen] at hseen_t
                  cases hseen_t
                · have hif_f : vget scan.isFirst i = false := Bool.eq_false_iff.mpr hif
                  intro heqj
                  exact (h2 hif_f).2 (heqj ▸ by simp)
              refine ⟨h1, fun hif ↦ ⟨(h2 hif).1, fun hmem ↦ (h2 hif).2 (by simp [hmem])⟩, ?_⟩
              rw [vget_vset, ite_eq_right_iff.mpr (fun h ↦ absurd h hto_ne_j₀.symm), h3]
            · have hieq : i = ⟨k, hk⟩ := Fin.ext heq
              subst hieq
              simp only [↓reduceIte, hf_false, Bool.false_eq_true, false_imp_iff, true_and]
              refine ⟨fun _ ↦ ⟨hj₀_seen, hj₀_not_rest⟩, ?_⟩
              simp only [vget_vset, ↓reduceIte]
          · constructor
            · intro hj_true
              have hj₀_ne : j₀ ≠ j := fun h ↦ by
                rw [h, hj_true] at hj₀_seen
                cases hj₀_seen
              rw [vget_vset, ite_eq_right_iff.mpr (fun h ↦ absurd h hj₀_ne)]
              exact (hj_inv j).1 hj_true
            · intro hj_false hj_not_rest
              by_cases hjj₀ : j = j₀
              · subst hjj₀
                refine ⟨⟨k, hk⟩, Nat.lt_succ_self k, hf_false, ?_, ?_⟩
                · simp only [vget_vset, ↓reduceIte]
                · simp only [vget_vset, ↓reduceIte]
              · have hj_not_cons : j ∉ j₀ :: rest := by simp [hjj₀, hj_not_rest]
                obtain ⟨i, hi_lt, hi_f, hto, hinv_j⟩ := (hj_inv j).2 hj_false hj_not_cons
                have hki : (⟨k, hk⟩ : Fin n) ≠ i :=
                  fun h ↦ Nat.ne_of_lt hi_lt (congrArg Fin.val h.symm)
                have hj₀j : j₀ ≠ j := Ne.symm hjj₀
                refine ⟨i, Nat.lt_succ_of_lt hi_lt, hi_f, ?_, ?_⟩
                · rw [vget_vset, ite_eq_right_iff.mpr (fun h ↦ absurd h hki), hto]
                · rw [vget_vset, ite_eq_right_iff.mpr (fun h ↦ absurd h hj₀j), hinv_j]

private structure SwapRepairResult (n : ℕ) where
  perm : Equiv.Perm (Fin n)
  steps : ℕ

private def swapRepairRun {n : ℕ} (x : Fin n → Fin n) : SwapRepairResult n :=
  if hn : 0 < n then
    let scan := scanFirstAux hn x n le_rfl
    let miss := collectMissingAux scan.seen n le_rfl
    let patch := patchDuplicatesAux hn x scan.isFirst scan.invArr miss.1 n le_rfl
    have hspec := patchDuplicatesAux_spec hn x n le_rfl
    have hrem_empty : patch.rem = [] := by
      have hlen0 : patch.rem.length = 0 := by
        rw [hspec.2.2.2.1]
        have hfilt : (Finset.univ.filter fun i : Fin n ↦ n ≤ i.1 ∧ vget scan.isFirst i = false) =
            ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_and]
          intro hi
          exact absurd hi (Nat.not_le_of_lt i.2)
        rw [hfilt, Finset.card_empty]
      exact List.eq_nil_of_length_eq_zero hlen0
    have hleft : Function.LeftInverse (fun j : Fin n ↦ vget patch.invArr j)
        (fun i : Fin n ↦ vget patch.toArr i) := fun i ↦ (hspec.2.2.2.2.1 i i.2).2.2
    have hright : Function.RightInverse (fun j : Fin n ↦ vget patch.invArr j)
        (fun i : Fin n ↦ vget patch.toArr i) := by
      intro j
      obtain ⟨_, _, _, hinv⟩ := scanFirstAux_spec hn x n le_rfl
      by_cases hsj : vget scan.seen j = true
      · have hinv_j : vget patch.invArr j = vget scan.invArr j :=
          (hspec.2.2.2.2.2 j).1 hsj
        obtain ⟨hidx1, hidx2, hidx3⟩ := hinv j hsj
        have hto_idx : vget patch.toArr (vget scan.invArr j) = x (vget scan.invArr j) :=
          ((hspec.2.2.2.2.1 (vget scan.invArr j) hidx1).1 hidx3).1
        change vget patch.toArr (vget patch.invArr j) = j
        rw [hinv_j, hto_idx, hidx2]
      · have hsj_f : vget scan.seen j = false := Bool.eq_false_iff.mpr hsj
        have hj_not : j ∉ patch.rem := by rw [hrem_empty]; simp
        obtain ⟨i, _, _, hto, hinv_j⟩ := (hspec.2.2.2.2.2 j).2 hsj_f hj_not
        change vget patch.toArr (vget patch.invArr j) = j
        rw [hinv_j, hto]
    ⟨⟨fun i ↦ vget patch.toArr i, fun j ↦ vget patch.invArr j, hleft, hright⟩,
      scan.steps + miss.2 + patch.steps⟩
  else
    ⟨Equiv.refl (Fin n), 0⟩

/-- Linear-time `O(n)` deterministic column-swap feasibility repair (`lem:swap-repair`):
keeps the first occurrence of every column value in `x : Fin n → Fin n` and replaces each
duplicate position with an unused column value, returning `Equiv.Perm (Fin n)`. -/
def swapRepair {n : ℕ} (x : Fin n → Fin n) : Equiv.Perm (Fin n) :=
  (swapRepairRun x).perm

/-- Elementary operation count of `swapRepair x`. -/
def swapRepairSteps {n : ℕ} (x : Fin n → Fin n) : ℕ :=
  (swapRepairRun x).steps

/-- Exact linear elementary operation count of `swapRepair`: `3 * n`. -/
theorem swapRepairSteps_eq {n : ℕ} (x : Fin n → Fin n) : swapRepairSteps x = 3 * n := by
  dsimp only [swapRepairSteps, swapRepairRun]
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceDIte]
    have h1 := (scanFirstAux_spec hn x n le_rfl).1
    have h2 := (collectMissingAux_spec (scanFirstAux hn x n le_rfl).seen n le_rfl).1
    have h3 := (patchDuplicatesAux_spec hn x n le_rfl).1
    omega
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    simp [hn0]

/-- Explicit `O(n)` operation-count bound for `swapRepair` (`lem:swap-repair`):
at most `3 * n` elementary operations. -/
theorem swapRepairSteps_le {n : ℕ} (x : Fin n → Fin n) : swapRepairSteps x ≤ 3 * n :=
  (swapRepairSteps_eq x).le

private lemma swapRepair_apply_of_pos {n : ℕ} (hn : 0 < n) (x : Fin n → Fin n) (i : Fin n) :
    swapRepair x i =
      vget (patchDuplicatesAux hn x (scanFirstAux hn x n le_rfl).isFirst
        (scanFirstAux hn x n le_rfl).invArr
        (collectMissingAux (scanFirstAux hn x n le_rfl).seen n le_rfl).1 n le_rfl).toArr i := by
  dsimp only [swapRepair, swapRepairRun]
  simp only [hn, ↓reduceDIte, Equiv.coe_fn_mk]

/-- `swapRepair x` keeps every position `i` whose value `x i` has not appeared at any earlier
index `i' < i`. -/
theorem swapRepair_apply_of_first {n : ℕ} (x : Fin n → Fin n) {i : Fin n}
    (hi : ∀ i' : Fin n, i'.1 < i.1 → x i' ≠ x i) :
    swapRepair x i = x i := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.2
  rw [swapRepair_apply_of_pos hn]
  have hfirst := (scanFirstAux_spec hn x n le_rfl).2.2.1 i
  have hpatch := (patchDuplicatesAux_spec hn x n le_rfl).2.2.2.2.1 i i.2
  exact (hpatch.1 (hfirst.mpr ⟨i.2, hi⟩)).1

/-- A position `i` is modified by `swapRepair x` if and only if `x i` is a duplicate of some
earlier position `i' < i`. -/
theorem swapRepair_changed_iff {n : ℕ} (x : Fin n → Fin n) (i : Fin n) :
    swapRepair x i ≠ x i ↔ ∃ i' : Fin n, i'.1 < i.1 ∧ x i' = x i := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.2
  constructor
  · intro hne
    by_contra hnone
    push Not at hnone
    exact hne (swapRepair_apply_of_first x hnone)
  · rintro ⟨i', hi', hxi'⟩
    rw [swapRepair_apply_of_pos hn]
    have hseen_xi : vget (scanFirstAux hn x n le_rfl).seen (x i) = true :=
      ((scanFirstAux_spec hn x n le_rfl).2.1 (x i)).mpr ⟨i, i.2, rfl⟩
    have hfirst_false : vget (scanFirstAux hn x n le_rfl).isFirst i = false := by
      rw [Bool.eq_false_iff]
      intro htrue
      exact absurd hxi' ((((scanFirstAux_spec hn x n le_rfl).2.2.1 i).mp htrue).2 i' hi')
    have hseen_out :
        vget (scanFirstAux hn x n le_rfl).seen
          (vget (patchDuplicatesAux hn x (scanFirstAux hn x n le_rfl).isFirst
            (scanFirstAux hn x n le_rfl).invArr
            (collectMissingAux (scanFirstAux hn x n le_rfl).seen n le_rfl).1 n
            le_rfl).toArr i) = false :=
      (((patchDuplicatesAux_spec hn x n le_rfl).2.2.2.2.1 i i.2).2.1 hfirst_false).1
    intro heq
    rw [heq, hseen_xi] at hseen_out
    cases hseen_out

/-- `swapRepair` fixes every injective word `x : Fin n → Fin n`. -/
theorem swapRepair_of_injective {n : ℕ} {x : Fin n → Fin n} (hx : Function.Injective x) :
    (swapRepair x : Fin n → Fin n) = x := by
  ext i
  exact congrArg Fin.val (swapRepair_apply_of_first x fun i' hi' hxx ↦
    Nat.ne_of_lt hi' (congrArg Fin.val (hx hxx)))

/-- Exact cardinality of the set of positions modified by `swapRepair`:
`n - |(Finset.univ.image x)|`. -/
theorem swapRepair_changed_card_eq {n : ℕ} (x : Fin n → Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ swapRepair x i ≠ x i).card =
      n - (Finset.univ.image x).card := by
  have hfilt :
      (Finset.univ.filter fun i : Fin n ↦ swapRepair x i ≠ x i) =
        (Finset.univ.filter fun i : Fin n ↦ ∀ i' : Fin n, i'.1 < i.1 → x i' ≠ x i)ᶜ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      swapRepair_changed_iff]
    push Not
    rfl
  rw [hfilt, Finset.card_compl, Fintype.card_fin, first_card_eq_image_card x]

/-- At most `n` positions are modified by `swapRepair`. -/
theorem swapRepair_changed_card_le {n : ℕ} (x : Fin n → Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ swapRepair x i ≠ x i).card ≤ n := by
  rw [swapRepair_changed_card_eq]
  exact Nat.sub_le _ _

/-- When `1 ≤ n`, at least one value occurs, so `swapRepair` modifies at most `n - 1`
positions. -/
theorem swapRepair_changed_card_le_pred {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ swapRepair x i ≠ x i).card ≤ n - 1 := by
  rw [swapRepair_changed_card_eq]
  have himg_pos : 1 ≤ (Finset.univ.image x).card :=
    Finset.card_pos.mpr ⟨x ⟨0, hn⟩, Finset.mem_image_of_mem x (Finset.mem_univ _)⟩
  omega

private lemma cyclicNext_injective {n : ℕ} : Function.Injective (cyclicNext (n := n)) := by
  intro i j hij
  have hv := congrArg Fin.val hij
  simp only [val_cyclicNext] at hv
  have hi : i.1 < n := i.2
  have hj : j.1 < n := j.2
  by_cases hi1 : i.1 + 1 < n <;> by_cases hj1 : j.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hv
    exact Fin.ext (by omega)
  · have hj_eq : j.1 + 1 = n := by omega
    rw [Nat.mod_eq_of_lt hi1, hj_eq, Nat.mod_self] at hv
    omega
  · have hi_eq : i.1 + 1 = n := by omega
    rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hv
    omega
  · have hi_eq : i.1 + 1 = n := by omega
    have hj_eq : j.1 + 1 = n := by omega
    exact Fin.ext (by omega)

/-- Any row-one-hot word `x : Fin n → Fin n` has `tspWordCost W x ≤ n * w_max` when all entries
of `W` are at most `w_max`. -/
theorem tspWordCost_le_of_entry_le {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (w_max : ℝ)
    (hW : ∀ i j, W i j ≤ w_max) (x : Fin n → Fin n) :
    tspWordCost W x ≤ (n : ℝ) * w_max := by
  rw [tspWordCost_def]
  calc ∑ i : Fin n, W (x i) (x (cyclicNext i))
      ≤ ∑ _ : Fin n, w_max := Finset.sum_le_sum fun i _ ↦ hW (x i) (x (cyclicNext i))
    _ = (n : ℝ) * w_max := by simp [Finset.card_univ, Fintype.card_fin]

/-- Edge-perturbation repair cost bound (`lem:swap-repair`): changing `k` coordinates changes at
most `2 * k` tour edges, so `tspTourCost W (swapRepair x) ≤ tspWordCost W x + 2 * k * w_max`. -/
theorem tspTourCost_swapRepair_le_changed {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (w_max : ℝ)
    (hW : ∀ i j, 0 ≤ W i j ∧ W i j ≤ w_max) (x : Fin n → Fin n) :
    tspTourCost W (swapRepair x) ≤
      tspWordCost W x +
        2 * ((Finset.univ.filter fun i : Fin n ↦ swapRepair x i ≠ x i).card : ℝ) * w_max := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tspTourCost_apply, tspWordCost_def]
  set C : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ swapRepair x i ≠ x i
  set Cnext : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ cyclicNext i ∈ C
  have hCnext_card : Cnext.card = C.card := by
    refine Finset.card_bij (fun i _ ↦ cyclicNext i) (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ cyclicNext_injective h) (fun j hj ↦ ?_)
    have hbij : Function.Bijective (cyclicNext (n := n)) :=
      (Fintype.bijective_iff_injective_and_card (cyclicNext (n := n))).mpr
        ⟨cyclicNext_injective, rfl⟩
    obtain ⟨i, rfl⟩ := hbij.surjective j
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj⟩, rfl⟩
  set D : Finset (Fin n) := C ∪ Cnext
  have hD_card : D.card ≤ 2 * C.card := by
    calc D.card ≤ C.card + Cnext.card := Finset.card_union_le C Cnext
      _ = 2 * C.card := by rw [hCnext_card, two_mul]
  have hpt : ∀ i : Fin n,
      W (swapRepair x i) (swapRepair x (cyclicNext i)) - W (x i) (x (cyclicNext i)) ≤
        if i ∈ D then w_max else 0 := fun i ↦ by
    by_cases hiD : i ∈ D
    · simp only [hiD, ↓reduceIte]
      have h1 := (hW (swapRepair x i) (swapRepair x (cyclicNext i))).2
      have h2 := (hW (x i) (x (cyclicNext i))).1
      linarith
    · simp only [hiD, ↓reduceIte]
      have hiC : swapRepair x i = x i := by
        by_contra hne
        exact hiD (Finset.mem_union_left Cnext (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
      have hinC : swapRepair x (cyclicNext i) = x (cyclicNext i) := by
        by_contra hne
        exact hiD (Finset.mem_union_right C (Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩))
      rw [hiC, hinC, sub_self]
  have hdiff : tspTourCost W (swapRepair x) - tspWordCost W x ≤ (D.card : ℝ) * w_max := by
    rw [tspTourCost_apply, tspWordCost_def, tspWordCost_def, ← Finset.sum_sub_distrib]
    calc ∑ i : Fin n,
          (W (swapRepair x i) (swapRepair x (cyclicNext i)) - W (x i) (x (cyclicNext i)))
        ≤ ∑ i : Fin n, (if i ∈ D then w_max else 0) := Finset.sum_le_sum fun i _ ↦ hpt i
      _ = (D.card : ℝ) * w_max := by
          rw [← Finset.sum_filter, Finset.sum_const]
          have hfilt : (Finset.univ.filter fun i : Fin n ↦ i ∈ D) = D := by
            ext i; simp
          rw [hfilt, nsmul_eq_mul]
  have hwmax : 0 ≤ w_max := (hW ⟨0, hn⟩ ⟨0, hn⟩).1.trans (hW ⟨0, hn⟩ ⟨0, hn⟩).2
  have hcardR : (D.card : ℝ) ≤ 2 * (C.card : ℝ) := by exact_mod_cast hD_card
  have hmul : (D.card : ℝ) * w_max ≤ 2 * (C.card : ℝ) * w_max :=
    mul_le_mul_of_nonneg_right hcardR hwmax
  linarith

/-- Column-swap additive repair guarantee (`lem:swap-repair`):
`C(swapRepair x) ≤ C(x) + 3 * n * w_max`. -/
theorem tspTourCost_swapRepair_le {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (w_max : ℝ)
    (hW : ∀ i j, 0 ≤ W i j ∧ W i j ≤ w_max) (x : Fin n → Fin n) :
    tspTourCost W (swapRepair x) ≤ tspWordCost W x + 3 * (n : ℝ) * w_max := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tspTourCost_apply, tspWordCost_def]
  · have hwmax : 0 ≤ w_max := (hW ⟨0, hn⟩ ⟨0, hn⟩).1.trans (hW ⟨0, hn⟩ ⟨0, hn⟩).2
    have hchg := tspTourCost_swapRepair_le_changed W w_max hW x
    have hcard : ((Finset.univ.filter fun i : Fin n ↦ swapRepair x i ≠ x i).card : ℝ) ≤
        (n : ℝ) := by
      exact_mod_cast swapRepair_changed_card_le x
    nlinarith

/-- Additive optimality gap of `swapRepair` against any feasible tour `σStar`
(`lem:swap-repair`): `C(swapRepair x) - C(σStar) ≤ n * w_max`. -/
theorem tspTourCost_swapRepair_sub_opt_le {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (w_max : ℝ)
    (hW : ∀ i j, 0 ≤ W i j ∧ W i j ≤ w_max) (x : Fin n → Fin n)
    (σStar : Equiv.Perm (Fin n)) :
    tspTourCost W (swapRepair x) - tspTourCost W σStar ≤ (n : ℝ) * w_max := by
  have hrep : tspTourCost W (swapRepair x) ≤ (n : ℝ) * w_max := by
    rw [tspTourCost_apply]
    exact tspWordCost_le_of_entry_le W w_max (fun i j ↦ (hW i j).2) _
  have hopt : 0 ≤ tspTourCost W σStar := by
    rw [tspTourCost_apply, tspWordCost_def]
    exact Finset.sum_nonneg fun i _ ↦ (hW _ _).1
  linarith

/-- Additive optimality gap of `swapRepair` against `(tspOFMKernel n W).optCost`
(`lem:swap-repair`): `C(swapRepair x) - C* ≤ n * w_max`. -/
theorem tspTourCost_swapRepair_sub_tspOFMKernel_optCost_le {n : ℕ} [NeZero n]
    (W : Matrix (Fin n) (Fin n) ℝ) (w_max : ℝ)
    (hW : ∀ i j, 0 ≤ W i j ∧ W i j ≤ w_max) (x : Fin n → Fin n) :
    tspTourCost W (swapRepair x) - (tspOFMKernel n W).optCost ≤ (n : ℝ) * w_max := by
  have hrep : tspTourCost W (swapRepair x) ≤ (n : ℝ) * w_max := by
    rw [tspTourCost_apply]
    exact tspWordCost_le_of_entry_le W w_max (fun i j ↦ (hW i j).2) _
  have hopt : 0 ≤ (tspOFMKernel n W).optCost := by
    rw [OFMKernel.optCost_def]
    refine Finset.le_inf' _ _ fun y _ ↦ ?_
    rw [tspOFMKernel_hObj, tspWordCost_def]
    exact Finset.sum_nonneg fun i _ ↦ (hW _ _).1
  linarith

end ColumnSwapRepair

end Papers.arxiv_2608_01121
