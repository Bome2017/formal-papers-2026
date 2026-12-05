module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Salil Parth Tripathi, Bertrand Chapron,
Fabrice Collard, Nicolas Courty, and Ronan Fablet, "Take It or Leave It: Intent-Controlled
Partial Optimal Transport", arXiv:2605.20030 (v1), https://arxiv.org/abs/2605.20030.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2605_20030.DualAndDominated

/-!
# Strict Separation from Constant-Cost Partial OT and Sparse Solver Equivalence

This module formalizes the two-source, one-target strict separation counterexample showing that no
constant-cost partial optimal transport model can reproduce the unique IC-POT optimum (Section 3.2
and Appendix D), together with the exact equivalence and uniform-cap cardinality bound for the
admissible-support sparse LP solver (Appendix E, Proposition 7 `\label{prop:sparse-eq}`) from
`arXiv:2605.20030v1`, proved under standard Lean axioms.

## Main declarations

- **Strict Separation from Constant-Cost Partial OT** (Section 3.2, Appendix D):
  `Papers.arxiv_2605_20030.sepSourceMass`, `Papers.arxiv_2605_20030.sepTargetMass`,
  `Papers.arxiv_2605_20030.sepCostMatrix`, `Papers.arxiv_2605_20030.sepSourceUnmatchedCost`,
  `Papers.arxiv_2605_20030.sepTargetUnmatchedCost`,
  `Papers.arxiv_2605_20030.sepFirstMatchedPlan`,
  `Papers.arxiv_2605_20030.sepSecondMatchedPlan`,
  `Papers.arxiv_2605_20030.sepAllUnmatchedPlan`,
  `Papers.arxiv_2605_20030.icpotSlackObj_sepFirstMatched`,
  `Papers.arxiv_2605_20030.icpotSlackObj_sepSecondMatched`,
  `Papers.arxiv_2605_20030.icpotSlackObj_sepAllUnmatched`,
  `Papers.arxiv_2605_20030.isICPOTSlackOptimal_sepInstance_iff`,
  `Papers.arxiv_2605_20030.not_unique_constant_cost_optimum_sepFirstMatched`,
  `Papers.arxiv_2605_20030.not_exists_constant_cost_unique_optimum_sepInstance`.
- **Sparse Solver Equivalence and Admissible-Set Cardinality Bound** (Appendix E
  `\label{app:optimization}`, Proposition 7 `\label{prop:sparse-eq}`):
  `Papers.arxiv_2605_20030.admissibleEdges`, `Papers.arxiv_2605_20030.IsICPOTSparseFeasible`,
  `Papers.arxiv_2605_20030.sum_admissibleEdges_row_add_eq`,
  `Papers.arxiv_2605_20030.sum_admissibleEdges_col_add_eq`,
  `Papers.arxiv_2605_20030.isICPOTSparseFeasible_iff_restricted_sums`,
  `Papers.arxiv_2605_20030.icpotSparseObj`, `Papers.arxiv_2605_20030.IsICPOTSparseOptimal`,
  `Papers.arxiv_2605_20030.icpotSparseOptValue`,
  `Papers.arxiv_2605_20030.isICPOTSparseFeasible_of_isICPOTSlackOptimal`,
  `Papers.arxiv_2605_20030.isICPOTSparseOptimal_iff_isICPOTSlackOptimal`,
  `Papers.arxiv_2605_20030.exists_isICPOTSlackOptimal_and_isICPOTSparseFeasible`,
  `Papers.arxiv_2605_20030.icpotSparseOptValue_eq_icpotSlackOptValue`,
  `Papers.arxiv_2605_20030.card_admissibleEdges_le_of_le`.

## Source correspondence

- `main.tex` (`arXiv:2605.20030v1`):
  - Section 3.2 (line 194) and Appendix D (`\label{app:dual-structure-proofs}`, lines 867–892):
    two-source, one-target strict separation counterexample against constant-cost partial OT.
  - Appendix E (`\label{app:optimization}`, Proposition 7 `\label{prop:sparse-eq}`, lines
    895–946): admissible edge set, sparse LP formulation, optimality and optimal-value equivalence,
    and uniform-cap cardinality bound.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2605_20030

/-! ### Strict Separation from Constant-Cost Partial OT (Section 3.2, Appendix D) -/

section StrictSeparationCounterexample

/-- Source marginal `μ = (1, 1)` for the two-source, one-target separation instance (Appendix D).
-/
def sepSourceMass : Fin 2 → ℝ := fun _ ↦ 1

/-- Definitional unfolding lemma for `sepSourceMass`. -/
theorem sepSourceMass_def : sepSourceMass = fun _ : Fin 2 ↦ (1 : ℝ) := by rfl

/-- Coordinatewise evaluation of `sepSourceMass`. -/
@[simp, grind =]
theorem sepSourceMass_apply (i : Fin 2) : sepSourceMass i = 1 := by rfl

/-- Target marginal `ν = (1)` for the two-source, one-target separation instance (Appendix D). -/
def sepTargetMass : Fin 1 → ℝ := fun _ ↦ 1

/-- Definitional unfolding lemma for `sepTargetMass`. -/
theorem sepTargetMass_def : sepTargetMass = fun _ : Fin 1 ↦ (1 : ℝ) := by rfl

/-- Coordinatewise evaluation of `sepTargetMass`. -/
@[simp, grind =]
theorem sepTargetMass_apply (j : Fin 1) : sepTargetMass j = 1 := by rfl

/-- Transport cost matrix `C = [0.3; 0.3]` for the separation instance (Appendix D). -/
noncomputable def sepCostMatrix : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (3 : ℝ) / 10

/-- Definitional unfolding lemma for `sepCostMatrix`. -/
theorem sepCostMatrix_def :
    sepCostMatrix = Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (3 : ℝ) / 10 := by rfl

/-- Entrywise evaluation of `sepCostMatrix`. -/
@[simp, grind =]
theorem sepCostMatrix_apply (i : Fin 2) (j : Fin 1) : sepCostMatrix i j = (3 : ℝ) / 10 := by rfl

/-- Asymmetric source unmatched cost profile `c_s = (1, 0)` for the separation instance
(Appendix D). -/
def sepSourceUnmatchedCost : Fin 2 → ℝ := ![1, 0]

/-- Definitional unfolding lemma for `sepSourceUnmatchedCost`. -/
theorem sepSourceUnmatchedCost_def : sepSourceUnmatchedCost = ![(1 : ℝ), 0] := by rfl

/-- First coordinate of `sepSourceUnmatchedCost`. -/
@[simp, grind =]
theorem sepSourceUnmatchedCost_zero : sepSourceUnmatchedCost 0 = 1 := by rfl

/-- Second coordinate of `sepSourceUnmatchedCost`. -/
@[simp, grind =]
theorem sepSourceUnmatchedCost_one : sepSourceUnmatchedCost 1 = 0 := by rfl

/-- Target unmatched cost profile `c_t = (1)` for the separation instance (Appendix D). -/
def sepTargetUnmatchedCost : Fin 1 → ℝ := fun _ ↦ 1

/-- Definitional unfolding lemma for `sepTargetUnmatchedCost`. -/
theorem sepTargetUnmatchedCost_def : sepTargetUnmatchedCost = fun _ : Fin 1 ↦ (1 : ℝ) := by rfl

/-- Coordinatewise evaluation of `sepTargetUnmatchedCost`. -/
@[simp, grind =]
theorem sepTargetUnmatchedCost_apply (j : Fin 1) : sepTargetUnmatchedCost j = 1 := by rfl

/-- Candidate transport plan matching the first source point (`P 0 0 = 1`, `P 1 0 = 0`,
Appendix D). -/
def sepFirstMatchedPlan : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Definitional unfolding lemma for `sepFirstMatchedPlan`. -/
theorem sepFirstMatchedPlan_def :
    sepFirstMatchedPlan = Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 0 :=
  by rfl

/-- Entrywise evaluation of `sepFirstMatchedPlan`. -/
@[simp, grind =]
theorem sepFirstMatchedPlan_apply (i : Fin 2) (j : Fin 1) :
    sepFirstMatchedPlan i j = if i = 0 then 1 else 0 := by rfl

/-- Source slack `u = (0, 1)` when the first source point is matched. -/
def sepFirstMatchedSourceSlack : Fin 2 → ℝ := ![0, 1]

/-- Definitional unfolding lemma for `sepFirstMatchedSourceSlack`. -/
theorem sepFirstMatchedSourceSlack_def : sepFirstMatchedSourceSlack = ![(0 : ℝ), 1] := by rfl

/-- First coordinate of `sepFirstMatchedSourceSlack`. -/
@[simp, grind =]
theorem sepFirstMatchedSourceSlack_zero : sepFirstMatchedSourceSlack 0 = 0 := by rfl

/-- Second coordinate of `sepFirstMatchedSourceSlack`. -/
@[simp, grind =]
theorem sepFirstMatchedSourceSlack_one : sepFirstMatchedSourceSlack 1 = 1 := by rfl

/-- Target slack `v = (0)` when the first source point is matched. -/
def sepFirstMatchedTargetSlack : Fin 1 → ℝ := fun _ ↦ 0

/-- Definitional unfolding lemma for `sepFirstMatchedTargetSlack`. -/
theorem sepFirstMatchedTargetSlack_def :
    sepFirstMatchedTargetSlack = fun _ : Fin 1 ↦ (0 : ℝ) := by rfl

/-- Coordinatewise evaluation of `sepFirstMatchedTargetSlack`. -/
@[simp, grind =]
theorem sepFirstMatchedTargetSlack_apply (j : Fin 1) : sepFirstMatchedTargetSlack j = 0 := by rfl

/-- Candidate transport plan matching the second source point (`P 0 0 = 0`, `P 1 0 = 1`,
Appendix D). -/
def sepSecondMatchedPlan : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

/-- Definitional unfolding lemma for `sepSecondMatchedPlan`. -/
theorem sepSecondMatchedPlan_def :
    sepSecondMatchedPlan = Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 1 then (1 : ℝ) else 0 :=
  by rfl

/-- Entrywise evaluation of `sepSecondMatchedPlan`. -/
@[simp, grind =]
theorem sepSecondMatchedPlan_apply (i : Fin 2) (j : Fin 1) :
    sepSecondMatchedPlan i j = if i = 1 then 1 else 0 := by rfl

/-- Source slack `u = (1, 0)` when the second source point is matched. -/
def sepSecondMatchedSourceSlack : Fin 2 → ℝ := ![1, 0]

/-- Definitional unfolding lemma for `sepSecondMatchedSourceSlack`. -/
theorem sepSecondMatchedSourceSlack_def : sepSecondMatchedSourceSlack = ![(1 : ℝ), 0] := by rfl

/-- First coordinate of `sepSecondMatchedSourceSlack`. -/
@[simp, grind =]
theorem sepSecondMatchedSourceSlack_zero : sepSecondMatchedSourceSlack 0 = 1 := by rfl

/-- Second coordinate of `sepSecondMatchedSourceSlack`. -/
@[simp, grind =]
theorem sepSecondMatchedSourceSlack_one : sepSecondMatchedSourceSlack 1 = 0 := by rfl

/-- Target slack `v = (0)` when the second source point is matched. -/
def sepSecondMatchedTargetSlack : Fin 1 → ℝ := fun _ ↦ 0

/-- Definitional unfolding lemma for `sepSecondMatchedTargetSlack`. -/
theorem sepSecondMatchedTargetSlack_def :
    sepSecondMatchedTargetSlack = fun _ : Fin 1 ↦ (0 : ℝ) := by rfl

/-- Coordinatewise evaluation of `sepSecondMatchedTargetSlack`. -/
@[simp, grind =]
theorem sepSecondMatchedTargetSlack_apply (j : Fin 1) : sepSecondMatchedTargetSlack j = 0 := by rfl

/-- Candidate transport plan leaving all points unmatched (`P = 0`, Appendix D). -/
def sepAllUnmatchedPlan : Matrix (Fin 2) (Fin 1) ℝ := 0

/-- Definitional unfolding lemma for `sepAllUnmatchedPlan`. -/
theorem sepAllUnmatchedPlan_def : sepAllUnmatchedPlan = (0 : Matrix (Fin 2) (Fin 1) ℝ) := by rfl

/-- Entrywise evaluation of `sepAllUnmatchedPlan`. -/
@[simp, grind =]
theorem sepAllUnmatchedPlan_apply (i : Fin 2) (j : Fin 1) : sepAllUnmatchedPlan i j = 0 := by rfl

/-- Source slack `u = (1, 1)` when all points are left unmatched. -/
def sepAllUnmatchedSourceSlack : Fin 2 → ℝ := ![1, 1]

/-- Definitional unfolding lemma for `sepAllUnmatchedSourceSlack`. -/
theorem sepAllUnmatchedSourceSlack_def : sepAllUnmatchedSourceSlack = ![(1 : ℝ), 1] := by rfl

/-- First coordinate of `sepAllUnmatchedSourceSlack`. -/
@[simp, grind =]
theorem sepAllUnmatchedSourceSlack_zero : sepAllUnmatchedSourceSlack 0 = 1 := by rfl

/-- Second coordinate of `sepAllUnmatchedSourceSlack`. -/
@[simp, grind =]
theorem sepAllUnmatchedSourceSlack_one : sepAllUnmatchedSourceSlack 1 = 1 := by rfl

/-- Target slack `v = (1)` when all points are left unmatched. -/
def sepAllUnmatchedTargetSlack : Fin 1 → ℝ := fun _ ↦ 1

/-- Definitional unfolding lemma for `sepAllUnmatchedTargetSlack`. -/
theorem sepAllUnmatchedTargetSlack_def :
    sepAllUnmatchedTargetSlack = fun _ : Fin 1 ↦ (1 : ℝ) := by rfl

/-- Coordinatewise evaluation of `sepAllUnmatchedTargetSlack`. -/
@[simp, grind =]
theorem sepAllUnmatchedTargetSlack_apply (j : Fin 1) : sepAllUnmatchedTargetSlack j = 1 := by rfl

/-- Feasibility of the first-source-matched triplet `(sepFirstMatchedPlan, ...)`. -/
theorem isICPOTSlackFeasible_sepFirstMatched :
    IsICPOTSlackFeasible sepSourceMass sepTargetMass sepFirstMatchedPlan
      sepFirstMatchedSourceSlack sepFirstMatchedTargetSlack := by
  rw [isICPOTSlackFeasible_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> simp
  · fin_cases j; simp
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num
  · fin_cases j; norm_num

/-- Feasibility of the second-source-matched triplet `(sepSecondMatchedPlan, ...)`. -/
theorem isICPOTSlackFeasible_sepSecondMatched :
    IsICPOTSlackFeasible sepSourceMass sepTargetMass sepSecondMatchedPlan
      sepSecondMatchedSourceSlack sepSecondMatchedTargetSlack := by
  rw [isICPOTSlackFeasible_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> simp
  · fin_cases j; simp
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num
  · fin_cases j; norm_num

/-- Feasibility of the all-unmatched triplet `(sepAllUnmatchedPlan, ...)`. -/
theorem isICPOTSlackFeasible_sepAllUnmatched :
    IsICPOTSlackFeasible sepSourceMass sepTargetMass sepAllUnmatchedPlan
      sepAllUnmatchedSourceSlack sepAllUnmatchedTargetSlack := by
  rw [isICPOTSlackFeasible_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> simp
  · fin_cases j; simp
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> norm_num
  · fin_cases j; norm_num

/-- Matching the first source point and leaving the second unmatched yields IC-POT objective
`0.3 + 0 = 3 / 10` (Appendix D). -/
theorem icpotSlackObj_sepFirstMatched :
    icpotSlackObj sepCostMatrix sepSourceUnmatchedCost sepTargetUnmatchedCost
      sepFirstMatchedPlan sepFirstMatchedSourceSlack sepFirstMatchedTargetSlack = 3 / 10 := by
  rw [icpotSlackObj_def]; simp [Fin.sum_univ_two]

/-- Matching the second source point and leaving the first unmatched yields IC-POT objective
`0.3 + 1 = 13 / 10` (Appendix D). -/
theorem icpotSlackObj_sepSecondMatched :
    icpotSlackObj sepCostMatrix sepSourceUnmatchedCost sepTargetUnmatchedCost
      sepSecondMatchedPlan sepSecondMatchedSourceSlack sepSecondMatchedTargetSlack = 13 / 10 := by
  rw [icpotSlackObj_def]; simp [Fin.sum_univ_two]; norm_num

/-- Leaving everything unmatched yields IC-POT objective `1 + 0 + 1 = 2` (Appendix D). -/
theorem icpotSlackObj_sepAllUnmatched :
    icpotSlackObj sepCostMatrix sepSourceUnmatchedCost sepTargetUnmatchedCost
      sepAllUnmatchedPlan sepAllUnmatchedSourceSlack sepAllUnmatchedTargetSlack = 2 := by
  rw [icpotSlackObj_def]; simp [Fin.sum_univ_two]; norm_num

private lemma icpotSlackObj_sepInstance_eq_of_feasible
    {P : Matrix (Fin 2) (Fin 1) ℝ} {u : Fin 2 → ℝ} {v : Fin 1 → ℝ}
    (h : IsICPOTSlackFeasible sepSourceMass sepTargetMass P u v) :
    icpotSlackObj sepCostMatrix sepSourceUnmatchedCost sepTargetUnmatchedCost P u v =
      3 / 10 + (17 / 10) * v 0 + P 1 0 := by
  have hr0 := h.row_eq 0; have hr1 := h.row_eq 1; have hc0 := h.col_eq 0
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, sepSourceMass_apply,
    sepTargetMass_apply] at hr0 hr1 hc0
  rw [icpotSlackObj_def]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, sepCostMatrix_apply,
    sepSourceUnmatchedCost_zero, sepSourceUnmatchedCost_one, sepTargetUnmatchedCost_apply]
  linarith

/-- **Unique IC-POT Optimum on the Separation Instance** (Appendix D): `(P, u, v)` is optimal for
the IC-POT separation instance if and only if it equals the first-source-matched plan
`(sepFirstMatchedPlan, sepFirstMatchedSourceSlack, sepFirstMatchedTargetSlack)`. -/
theorem isICPOTSlackOptimal_sepInstance_iff
    (P : Matrix (Fin 2) (Fin 1) ℝ) (u : Fin 2 → ℝ) (v : Fin 1 → ℝ) :
    IsICPOTSlackOptimal sepCostMatrix sepSourceUnmatchedCost sepTargetUnmatchedCost
      sepSourceMass sepTargetMass P u v ↔
      P = sepFirstMatchedPlan ∧
        u = sepFirstMatchedSourceSlack ∧
        v = sepFirstMatchedTargetSlack := by
  rw [isICPOTSlackOptimal_iff]
  constructor
  · rintro ⟨hfeas, hmin⟩
    have hle := hmin _ _ _ isICPOTSlackFeasible_sepFirstMatched
    rw [icpotSlackObj_sepFirstMatched, icpotSlackObj_sepInstance_eq_of_feasible hfeas] at hle
    have hv0_nonneg : 0 ≤ v 0 := hfeas.targetSlack_nonneg 0
    have hP10_nonneg : 0 ≤ P 1 0 := hfeas.plan_nonneg 1 0
    have hv0 : v 0 = 0 := by linarith
    have hP10 : P 1 0 = 0 := by linarith
    have hr0 := hfeas.row_eq 0; have hr1 := hfeas.row_eq 1; have hc0 := hfeas.col_eq 0
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, sepSourceMass_apply,
      sepTargetMass_apply] at hr0 hr1 hc0
    have hP00 : P 0 0 = 1 := by linarith
    have hu0 : u 0 = 0 := by linarith
    have hu1 : u 1 = 1 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hP00, hP10]
    · ext i; fin_cases i <;> simp [hu0, hu1]
    · ext j; fin_cases j; simp [hv0]
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨isICPOTSlackFeasible_sepFirstMatched, fun P' u' v' hfeas' ↦ ?_⟩
    rw [icpotSlackObj_sepFirstMatched, icpotSlackObj_sepInstance_eq_of_feasible hfeas']
    have hv0 : 0 ≤ v' 0 := hfeas'.targetSlack_nonneg 0
    have hP10 : 0 ≤ P' 1 0 := hfeas'.plan_nonneg 1 0
    linarith

/-- **Strict Separation from Constant-Cost Partial OT (Symmetry Swapping)** (Appendix D): for any
constant unmatched penalties `α, β : ℝ`, whenever the first-source-matched plan is optimal under
uniform unmatched costs `(fun _ ↦ α)` and `(fun _ ↦ β)`, the swapped second-source-matched plan is
also optimal and distinct from it. -/
theorem not_unique_constant_cost_optimum_sepFirstMatched (α β : ℝ)
    (hopt : IsICPOTSlackOptimal sepCostMatrix (fun _ ↦ α) (fun _ ↦ β)
      sepSourceMass sepTargetMass sepFirstMatchedPlan sepFirstMatchedSourceSlack
      sepFirstMatchedTargetSlack) :
    IsICPOTSlackOptimal sepCostMatrix (fun _ ↦ α) (fun _ ↦ β)
      sepSourceMass sepTargetMass sepSecondMatchedPlan sepSecondMatchedSourceSlack
      sepSecondMatchedTargetSlack ∧ sepSecondMatchedPlan ≠ sepFirstMatchedPlan := by
  rw [isICPOTSlackOptimal_iff] at hopt ⊢
  have hEq :
      icpotSlackObj sepCostMatrix (fun _ ↦ α) (fun _ ↦ β)
        sepSecondMatchedPlan sepSecondMatchedSourceSlack sepSecondMatchedTargetSlack =
      icpotSlackObj sepCostMatrix (fun _ ↦ α) (fun _ ↦ β)
        sepFirstMatchedPlan sepFirstMatchedSourceSlack sepFirstMatchedTargetSlack := by
    rw [icpotSlackObj_def, icpotSlackObj_def]; simp [Fin.sum_univ_two]
  refine ⟨⟨isICPOTSlackFeasible_sepSecondMatched, fun P' u' v' hfeas' ↦ ?_⟩, ?_⟩
  · rw [hEq]; exact hopt.2 P' u' v' hfeas'
  · intro hplan
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 0 0) hplan
    simp at h00

/-- **Strict Separation from Constant-Cost Partial OT** (Section 3.2, Appendix D): no constant-cost
partial OT model `(α, β)` can reproduce the unique IC-POT optimum `(sepFirstMatchedPlan,
sepFirstMatchedSourceSlack, sepFirstMatchedTargetSlack)` on the separation instance. -/
theorem not_exists_constant_cost_unique_optimum_sepInstance :
    ¬ ∃ α β : ℝ, ∀ P u v,
      IsICPOTSlackOptimal sepCostMatrix (fun _ ↦ α) (fun _ ↦ β)
        sepSourceMass sepTargetMass P u v ↔
        P = sepFirstMatchedPlan ∧
          u = sepFirstMatchedSourceSlack ∧
          v = sepFirstMatchedTargetSlack := by
  rintro ⟨α, β, hiff⟩
  have hfirst : IsICPOTSlackOptimal sepCostMatrix (fun _ ↦ α) (fun _ ↦ β)
      sepSourceMass sepTargetMass sepFirstMatchedPlan sepFirstMatchedSourceSlack
      sepFirstMatchedTargetSlack := (hiff _ _ _).mpr ⟨rfl, rfl, rfl⟩
  obtain ⟨hsecond, hne⟩ := not_unique_constant_cost_optimum_sepFirstMatched α β hfirst
  exact hne ((hiff _ _ _).mp hsecond).1

end StrictSeparationCounterexample

/-! ### Appendix E (Proposition 7): Sparse Solver Equivalence and Admissible-Set Bound -/

section SparseSolver

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The admissible edge set `E = {(i, j) : C i j ≤ c_s i + c_t j}` (Appendix E). -/
noncomputable def admissibleEdges (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) :
    Finset (ι × κ) :=
  by classical exact Finset.univ.filter fun p ↦ C p.1 p.2 ≤ c_s p.1 + c_t p.2

/-- Definitional unfolding lemma for `admissibleEdges`. -/
theorem admissibleEdges_def (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) :
    admissibleEdges C c_s c_t =
      by classical exact Finset.univ.filter fun p ↦ C p.1 p.2 ≤ c_s p.1 + c_t p.2 := by rfl

/-- Membership characterization for `admissibleEdges`. -/
@[simp, grind =]
theorem mem_admissibleEdges_iff (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) (p : ι × κ) :
    p ∈ admissibleEdges C c_s c_t ↔ C p.1 p.2 ≤ c_s p.1 + c_t p.2 := by
  classical simp [admissibleEdges_def]

/-- A triplet `(P, u, v)` is feasible for the sparse IC-POT solver on `admissibleEdges C c_s c_t` if
it is slack-feasible and vanishes on all edges outside `admissibleEdges C c_s c_t` (Appendix E). -/
def IsICPOTSparseFeasible (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) : Prop :=
  IsICPOTSlackFeasible μ ν P u v ∧
    ∀ i j, (i, j) ∉ admissibleEdges C c_s c_t → P i j = 0

/-- Definitional unfolding lemma for `IsICPOTSparseFeasible`. -/
theorem isICPOTSparseFeasible_def (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    IsICPOTSparseFeasible C c_s c_t μ ν P u v =
      (IsICPOTSlackFeasible μ ν P u v ∧
        ∀ i j, (i, j) ∉ admissibleEdges C c_s c_t → P i j = 0) := by rfl

/-- Characterization of `IsICPOTSparseFeasible`. -/
@[simp, grind =]
theorem isICPOTSparseFeasible_iff (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    IsICPOTSparseFeasible C c_s c_t μ ν P u v ↔
      IsICPOTSlackFeasible μ ν P u v ∧
        ∀ i j, (i, j) ∉ admissibleEdges C c_s c_t → P i j = 0 := Iff.rfl

/-- Every sparse-feasible triplet is slack-feasible for the full IC-POT problem. -/
theorem IsICPOTSparseFeasible.isICPOTSlackFeasible
    {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ} {c_t ν : κ → ℝ}
    {P : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (h : IsICPOTSparseFeasible C c_s c_t μ ν P u v) :
    IsICPOTSlackFeasible μ ν P u v := h.1

/-- Every sparse-feasible plan vanishes outside `admissibleEdges C c_s c_t`. -/
theorem IsICPOTSparseFeasible.apply_eq_zero_of_not_mem
    {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ} {c_t ν : κ → ℝ}
    {P : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (h : IsICPOTSparseFeasible C c_s c_t μ ν P u v) {i : ι} {j : κ}
    (hij : (i, j) ∉ admissibleEdges C c_s c_t) : P i j = 0 := h.2 i j hij

/-- Restricted source row balance `(∑_{j : (i, j) ∈ E} P i j) + u i = μ i` for a sparse-feasible
triplet (Appendix E). -/
theorem sum_admissibleEdges_row_add_eq
    {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ} {c_t ν : κ → ℝ}
    {P : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (h : IsICPOTSparseFeasible C c_s c_t μ ν P u v) (i : ι) :
    (∑ j ∈ (by classical exact Finset.univ.filter fun j ↦ (i, j) ∈ admissibleEdges C c_s c_t),
      P i j) + u i = μ i := by
  classical
  have hsum :
      (∑ j ∈ Finset.univ.filter (fun j ↦ (i, j) ∈ admissibleEdges C c_s c_t), P i j) =
        ∑ j, P i j := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact h.2 i j hj
  rw [hsum]; exact h.1.row_eq i

/-- Restricted target column balance `(∑_{i : (i, j) ∈ E} P i j) + v j = ν j` for a sparse-feasible
triplet (Appendix E). -/
theorem sum_admissibleEdges_col_add_eq
    {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ} {c_t ν : κ → ℝ}
    {P : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (h : IsICPOTSparseFeasible C c_s c_t μ ν P u v) (j : κ) :
    (∑ i ∈ (by classical exact Finset.univ.filter fun i ↦ (i, j) ∈ admissibleEdges C c_s c_t),
      P i j) + v j = ν j := by
  classical
  have hsum :
      (∑ i ∈ Finset.univ.filter (fun i ↦ (i, j) ∈ admissibleEdges C c_s c_t), P i j) =
        ∑ i, P i j := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact h.2 i j hi
  rw [hsum]; exact h.1.col_eq j

/-- Equivalence between `IsICPOTSparseFeasible` and the restricted-sum formulation of Appendix E.
-/
theorem isICPOTSparseFeasible_iff_restricted_sums
    (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    IsICPOTSparseFeasible C c_s c_t μ ν P u v ↔
      (∀ i,
        (∑ j ∈ (by classical exact Finset.univ.filter fun j ↦ (i, j) ∈ admissibleEdges C c_s c_t),
          P i j) + u i = μ i) ∧
        (∀ j,
          (∑ i ∈ (by classical exact Finset.univ.filter fun i ↦ (i, j) ∈ admissibleEdges C c_s c_t),
            P i j) + v j = ν j) ∧
        (∀ i j, 0 ≤ P i j) ∧ (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧
        (∀ i j, (i, j) ∉ admissibleEdges C c_s c_t → P i j = 0) := by
  classical
  constructor
  · intro h
    exact ⟨sum_admissibleEdges_row_add_eq h, sum_admissibleEdges_col_add_eq h,
      h.1.plan_nonneg, h.1.sourceSlack_nonneg, h.1.targetSlack_nonneg, h.2⟩
  · rintro ⟨hrow, hcol, hP0, hu0, hv0, hzero⟩
    rw [isICPOTSparseFeasible_iff, isICPOTSlackFeasible_iff]
    refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_, hP0, hu0, hv0⟩, hzero⟩
    · have hsum :
          (∑ j ∈ Finset.univ.filter (fun j ↦ (i, j) ∈ admissibleEdges C c_s c_t), P i j) =
            ∑ j, P i j := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hzero i j hj
      rw [← hsum]; exact hrow i
    · have hsum :
          (∑ i ∈ Finset.univ.filter (fun i ↦ (i, j) ∈ admissibleEdges C c_s c_t), P i j) =
            ∑ i, P i j := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hzero i j hi
      rw [← hsum]; exact hcol j

/-- The sparse IC-POT objective `(∑ p ∈ admissibleEdges C c_s c_t, C p.1 p.2 * P p.1 p.2) +
(∑ i, c_s i * u i) + (∑ j, c_t j * v j)` (Appendix E). -/
noncomputable def icpotSparseObj (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) : ℝ :=
  (∑ p ∈ admissibleEdges C c_s c_t, C p.1 p.2 * P p.1 p.2) +
    (∑ i, c_s i * u i) + (∑ j, c_t j * v j)

/-- Definitional unfolding lemma for `icpotSparseObj`. -/
theorem icpotSparseObj_def (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    icpotSparseObj C c_s c_t P u v =
      (∑ p ∈ admissibleEdges C c_s c_t, C p.1 p.2 * P p.1 p.2) +
        (∑ i, c_s i * u i) + (∑ j, c_t j * v j) := by rfl

/-- Evaluating `icpotSparseObj` at the zero plan drops the transport sum. -/
@[simp, grind =]
theorem icpotSparseObj_zero (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (u : ι → ℝ) (v : κ → ℝ) :
    icpotSparseObj C c_s c_t 0 u v = (∑ i, c_s i * u i) + (∑ j, c_t j * v j) := by
  simp [icpotSparseObj_def]

/-- On any sparse-feasible triplet `(P, u, v)`, the sparse objective `icpotSparseObj` equals the
full slack objective `icpotSlackObj`. -/
theorem icpotSparseObj_eq_icpotSlackObj_of_isICPOTSparseFeasible
    {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ} {c_t ν : κ → ℝ}
    {P : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (h : IsICPOTSparseFeasible C c_s c_t μ ν P u v) :
    icpotSparseObj C c_s c_t P u v = icpotSlackObj C c_s c_t P u v := by
  rw [icpotSparseObj_def, icpotSlackObj_def,
    ← Fintype.sum_prod_type (fun p : ι × κ ↦ C p.1 p.2 * P p.1 p.2)]
  congr 2
  refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
  rw [h.2 p.1 p.2 hp, mul_zero]

/-- A triplet `(P, u, v)` is optimal for the sparse IC-POT LP on `admissibleEdges C c_s c_t` if it
is sparse-feasible and minimizes `icpotSparseObj C c_s c_t` over all sparse-feasible triplets. -/
def IsICPOTSparseOptimal (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) : Prop :=
  IsICPOTSparseFeasible C c_s c_t μ ν P u v ∧
    ∀ P' u' v', IsICPOTSparseFeasible C c_s c_t μ ν P' u' v' →
      icpotSparseObj C c_s c_t P u v ≤ icpotSparseObj C c_s c_t P' u' v'

/-- Definitional unfolding lemma for `IsICPOTSparseOptimal`. -/
theorem isICPOTSparseOptimal_def (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    IsICPOTSparseOptimal C c_s c_t μ ν P u v =
      (IsICPOTSparseFeasible C c_s c_t μ ν P u v ∧
        ∀ P' u' v', IsICPOTSparseFeasible C c_s c_t μ ν P' u' v' →
          icpotSparseObj C c_s c_t P u v ≤ icpotSparseObj C c_s c_t P' u' v') := by rfl

/-- Characterization of `IsICPOTSparseOptimal`. -/
@[simp, grind =]
theorem isICPOTSparseOptimal_iff (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    IsICPOTSparseOptimal C c_s c_t μ ν P u v ↔
      IsICPOTSparseFeasible C c_s c_t μ ν P u v ∧
        ∀ P' u' v', IsICPOTSparseFeasible C c_s c_t μ ν P' u' v' →
          icpotSparseObj C c_s c_t P u v ≤ icpotSparseObj C c_s c_t P' u' v' := Iff.rfl

/-- The optimal value of the sparse IC-POT LP on `admissibleEdges C c_s c_t`. -/
noncomputable def icpotSparseOptValue (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) : ℝ :=
  sInf ((fun q : Matrix ι κ ℝ × (ι → ℝ) × (κ → ℝ) ↦
    icpotSparseObj C c_s c_t q.1 q.2.1 q.2.2) ''
      {q | IsICPOTSparseFeasible C c_s c_t μ ν q.1 q.2.1 q.2.2})

/-- Definitional unfolding lemma for `icpotSparseOptValue`. -/
theorem icpotSparseOptValue_def (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) :
    icpotSparseOptValue C c_s c_t μ ν =
      sInf ((fun q : Matrix ι κ ℝ × (ι → ℝ) × (κ → ℝ) ↦
        icpotSparseObj C c_s c_t q.1 q.2.1 q.2.2) ''
          {q | IsICPOTSparseFeasible C c_s c_t μ ν q.1 q.2.1 q.2.2}) := by rfl

/-- At any sparse-optimal triplet `(P, u, v)`, the sparse objective equals `icpotSparseOptValue`. -/
theorem IsICPOTSparseOptimal.icpotSparseObj_eq_optValue
    {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ} {c_t ν : κ → ℝ}
    {P : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (h : IsICPOTSparseOptimal C c_s c_t μ ν P u v) :
    icpotSparseObj C c_s c_t P u v = icpotSparseOptValue C c_s c_t μ ν := by
  symm
  rw [icpotSparseOptValue_def]
  refine IsLeast.csInf_eq ⟨⟨(P, u, v), h.1, rfl⟩, ?_⟩
  rintro _ ⟨⟨P', u', v'⟩, hfeas, rfl⟩
  exact h.2 P' u' v' hfeas

/-- **Proposition 7, Part 1**: every optimal solution of the full IC-POT
slack problem is already feasible for the sparse LP on `admissibleEdges C c_s c_t`. -/
theorem isICPOTSparseFeasible_of_isICPOTSlackOptimal
    {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ} {c_t ν : κ → ℝ}
    {P : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (hP : IsICPOTSlackOptimal C c_s c_t μ ν P u v) :
    IsICPOTSparseFeasible C c_s c_t μ ν P u v := by
  refine ⟨((isICPOTSlackOptimal_iff _ _ _ _ _ _ _ _).mp hP).1, fun i j hij ↦ ?_⟩
  rw [mem_admissibleEdges_iff, not_le] at hij
  exact apply_eq_zero_of_isICPOTSlackOptimal_of_gt hP hij

/-- **Proposition 7, Part 2**: a triplet `(P, u, v)` is optimal for the
sparse IC-POT LP if and only if it is optimal for the full IC-POT slack LP. -/
theorem isICPOTSparseOptimal_iff_isICPOTSlackOptimal
    (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    IsICPOTSparseOptimal C c_s c_t μ ν P u v ↔
      IsICPOTSlackOptimal C c_s c_t μ ν P u v := by
  constructor
  · rintro ⟨hsparse, hmin⟩
    obtain ⟨P₀, u₀, v₀, hopt₀⟩ :=
      exists_isICPOTSlackOptimal C c_s c_t hsparse.1.source_nonneg hsparse.1.target_nonneg
    have hsparse₀ := isICPOTSparseFeasible_of_isICPOTSlackOptimal hopt₀
    have hle₀ := hmin P₀ u₀ v₀ hsparse₀
    rw [icpotSparseObj_eq_icpotSlackObj_of_isICPOTSparseFeasible hsparse,
      icpotSparseObj_eq_icpotSlackObj_of_isICPOTSparseFeasible hsparse₀] at hle₀
    rw [isICPOTSlackOptimal_iff] at hopt₀ ⊢
    exact ⟨hsparse.1, fun P' u' v' hfeas' ↦ hle₀.trans (hopt₀.2 P' u' v' hfeas')⟩
  · intro hopt
    have hsparse := isICPOTSparseFeasible_of_isICPOTSlackOptimal hopt
    refine ⟨hsparse, fun P' u' v' hsparse' ↦ ?_⟩
    rw [icpotSparseObj_eq_icpotSlackObj_of_isICPOTSparseFeasible hsparse,
      icpotSparseObj_eq_icpotSlackObj_of_isICPOTSparseFeasible hsparse']
    exact ((isICPOTSlackOptimal_iff _ _ _ _ _ _ _ _).mp hopt).2 P' u' v' hsparse'.1

/-- **Proposition 7, Part 3**: for nonnegative marginals `μ` and `ν`,
there exists a full IC-POT slack optimal solution that is feasible for the sparse LP. -/
theorem exists_isICPOTSlackOptimal_and_isICPOTSparseFeasible
    (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) :
    ∃ P u v, IsICPOTSlackOptimal C c_s c_t μ ν P u v ∧
      IsICPOTSparseFeasible C c_s c_t μ ν P u v := by
  obtain ⟨P, u, v, hP⟩ := exists_isICPOTSlackOptimal C c_s c_t hμ hν
  exact ⟨P, u, v, hP, isICPOTSparseFeasible_of_isICPOTSlackOptimal hP⟩

/-- **Proposition 7, Part 4**: the sparse LP on
`admissibleEdges C c_s c_t` has the same optimal value as the full IC-POT slack LP. -/
theorem icpotSparseOptValue_eq_icpotSlackOptValue
    (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ) :
    icpotSparseOptValue C c_s c_t μ ν = icpotSlackOptValue C c_s c_t μ ν := by
  by_cases hμν : (∀ i, 0 ≤ μ i) ∧ (∀ j, 0 ≤ ν j)
  · obtain ⟨P, u, v, hP⟩ := exists_isICPOTSlackOptimal C c_s c_t hμν.1 hμν.2
    have hS : IsICPOTSparseOptimal C c_s c_t μ ν P u v :=
      (isICPOTSparseOptimal_iff_isICPOTSlackOptimal C c_s c_t μ ν P u v).mpr hP
    rw [← hS.icpotSparseObj_eq_optValue, ← hP.icpotSlackObj_eq_optValue,
      icpotSparseObj_eq_icpotSlackObj_of_isICPOTSparseFeasible hS.1]
  · have hempty_slack :
        {q : Matrix ι κ ℝ × (ι → ℝ) × (κ → ℝ) |
          IsICPOTSlackFeasible μ ν q.1 q.2.1 q.2.2} = ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hfeas ↦ hμν ⟨hfeas.source_nonneg, hfeas.target_nonneg⟩
    have hempty_sparse :
        {q : Matrix ι κ ℝ × (ι → ℝ) × (κ → ℝ) |
          IsICPOTSparseFeasible C c_s c_t μ ν q.1 q.2.1 q.2.2} = ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hfeas ↦ hμν ⟨hfeas.1.source_nonneg, hfeas.1.target_nonneg⟩
    rw [icpotSparseOptValue_def, icpotSlackOptValue_def, hempty_sparse, hempty_slack,
      Set.image_empty, Set.image_empty]

/-- **Uniform-Cap Sparsity Cardinality Bound** (Appendix E): if `c_s i ≤ K_s` for all `i` and
`c_t j ≤ K_t` for all `j`, then the cardinality of `admissibleEdges C c_s c_t` is bounded by the
number of pairs `(i, j)` with `C i j ≤ K_s + K_t`. -/
theorem card_admissibleEdges_le_of_le
    (C : Matrix ι κ ℝ) {c_s : ι → ℝ} {c_t : κ → ℝ} {K_s K_t : ℝ}
    (hs : ∀ i, c_s i ≤ K_s) (ht : ∀ j, c_t j ≤ K_t) :
    (admissibleEdges C c_s c_t).card ≤
      ((by classical exact Finset.univ.filter fun p : ι × κ ↦ C p.1 p.2 ≤ K_s + K_t) :
        Finset (ι × κ)).card := by
  classical
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [mem_admissibleEdges_iff] at hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  linarith [hs p.1, ht p.2]

end SparseSolver

end Papers.arxiv_2605_20030
