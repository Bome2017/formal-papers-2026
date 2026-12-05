module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daisuke Shibatani, Yutaro Yamaguchi,
   "Envy-Free School Redistricting Between Two Groups", arXiv:2603.19701,
   https://arxiv.org/abs/2603.19701. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19701.PolyTime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Papers.arxiv_2603_19701.Adjustment
import Papers.arxiv_2603_19701.EasyAndSwapped
import Papers.arxiv_2603_19701.NetworkCirculation

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

Constructs concrete, non-degenerate finite two-group school redistricting instances (with
non-trivial bipartite accessibility graphs, distinct school values, and genuine envy under the
initial allocation `B`) witnessing the joint satisfiability and non-vacuity of the main definitions
and theorems in `Papers.arxiv_2603_19701`:

* `witnessEqualInst` (`Fin 4`, `Fin 2`): 4-student, 2-school equal-group instance
  (`|N_0| = |N_1| = 2`, capacities `(1, 3)`, values `(10, 0)`) where `B` is balanced with
  `Φ_B = 2`, admits a perfectly-swapped allocation `B'`, no amount-preserving allocation is
  1-relaxed envy-free (showing the capacity relaxation of `1` is necessary), and a 1-relaxed
  envy-free allocation with `maxCapacityDev = 1` exists.
* `witnessUnequalInst` (`Fin 5`, `Fin 3`): 5-student, 3-school unequal-group instance
  (`|N_0| = 2 < 3 = |N_1|`) where `B` is not 1-relaxed envy-free and Lemma 1 produces an
  amount-preserving 1-relaxed envy-free allocation.
* `witnessUnbalancedInst` (`Fin 6`, `Fin 3`): 6-student, 3-school equal-group instance
  (`|N_0| = |N_1| = 3`, `|Δ_{B, 0}| = 3 > 1`) where `¬ B.IsBalanced` and `B'` is
  perfectly-swapped with respect to `B`, witnessing the non-vacuity of Lemma 3 (`lem:d`).
* `witnessEqualConcrete`: `ConcreteInstance` realization witnessing `redistrictTwoGroups_spec`.
-/

public section

namespace Papers.arxiv_2603_19701

private theorem forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ k : Fin 3, P k := by
  rintro ⟨_ | _ | _ | _, hk⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

/-! ### Witness 1: Equal-group 4-student, 2-school instance requiring capacity relaxation 1 -/

/-- Non-degenerate 4-student, 2-school equal-group instance (`|N_0| = |N_1| = 2`, capacities
`(1, 3)`, values `(10, 0)`, non-complete accessibility graph). -/
def witnessEqualInst : SchoolRedistrictingInstance (Fin 4) (Fin 2) (Fin 2) ℤ where
  group := fun j ↦ if j.1 < 2 then 0 else 1
  value := fun k ↦ if k.1 = 0 then 10 else 0
  accessible := fun j k ↦ if k.1 = 0 then decide (j.1 = 0 ∨ j.1 = 2) else true
  initial := fun j ↦ if j.1 = 0 then 0 else 1
  initial_accessible := fun j ↦ by fin_cases j <;> decide

/-- `ConcreteInstance` realization of `witnessEqualInst` for polynomial-time witnesses. -/
def witnessEqualConcrete : ConcreteInstance where
  n := 4
  m := 2
  group := witnessEqualInst.group
  value := witnessEqualInst.value
  accessible := fun j k ↦ if k.1 = 0 then decide (j.1 = 0 ∨ j.1 = 2) else true
  initial := witnessEqualInst.initial
  initial_accessible := fun j ↦ by fin_cases j <;> decide

/-- A perfectly-swapped allocation `B'` for `witnessEqualInst.initialAllocation`. -/
def witnessEqualSwapped : Allocation witnessEqualInst where
  toFun := fun j ↦ if j.1 = 2 then 0 else 1
  accessible := fun j ↦ by simp only [witnessEqualInst]; fin_cases j <;> decide

/-- A 1-relaxed envy-free allocation `X` for `witnessEqualInst` with `maxCapacityDev = 1`. -/
def witnessEqualRelaxed : Allocation witnessEqualInst where
  toFun := fun j ↦ if j.1 = 0 ∨ j.1 = 2 then 0 else 1
  accessible := fun j ↦ by simp only [witnessEqualInst]; fin_cases j <;> decide

/-- Joint non-vacuity witness for Definition 1, Lemma 2, Lemmas 4–7, and Theorem 1: on
`witnessEqualInst`, group sizes are equal (`2 = 2`), the initial allocation `B` is balanced with
positive potential (`Φ_B = 2`) and has a perfectly-swapped allocation `B'`, `B` is NOT 1-relaxed
envy-free (in fact NO amount-preserving allocation is 1-relaxed envy-free), while
`witnessEqualRelaxed` has `maxCapacityDev = 1` and IS 1-relaxed envy-free. -/
theorem witnessEqual_nonvacuous :
    (witnessEqualInst.groupStudents 0).card = 2 ∧
    (witnessEqualInst.groupStudents 1).card = 2 ∧
    witnessEqualInst.initialAllocation.IsBalanced ∧
    witnessEqualInst.initialAllocation.potential = 2 ∧
    witnessEqualInst.initialAllocation.IsPerfectlySwapped witnessEqualSwapped ∧
    ¬ witnessEqualInst.initialAllocation.IsOneRelaxedEnvyFree ∧
    (∀ A : Allocation witnessEqualInst, A.IsAmountPreserving → ¬ A.IsOneRelaxedEnvyFree) ∧
    witnessEqualRelaxed.maxCapacityDev = 1 ∧
    witnessEqualRelaxed.IsOneRelaxedEnvyFree := by
  have hgrp0 : witnessEqualInst.groupStudents 0 = {0, 1} := by
    ext j; rw [SchoolRedistrictingInstance.mem_groupStudents]; fin_cases j <;> decide
  have hgrp1 : witnessEqualInst.groupStudents 1 = {2, 3} := by
    ext j; rw [SchoolRedistrictingInstance.mem_groupStudents]; fin_cases j <;> decide
  have hc0 : (witnessEqualInst.groupStudents 0).card = 2 := by rw [hgrp0]; decide
  have hc1 : (witnessEqualInst.groupStudents 1).card = 2 := by rw [hgrp1]; decide
  have hB00 : witnessEqualInst.initialAllocation.groupSchoolStudents 0 0 = {0} := by
    ext j
    rw [Allocation.mem_groupSchoolStudents, SchoolRedistrictingInstance.initialAllocation_apply]
    fin_cases j <;> decide
  have hB01 : witnessEqualInst.initialAllocation.groupSchoolStudents 0 1 = {1} := by
    ext j
    rw [Allocation.mem_groupSchoolStudents, SchoolRedistrictingInstance.initialAllocation_apply]
    fin_cases j <;> decide
  have hB10 : witnessEqualInst.initialAllocation.groupSchoolStudents 1 0 = ∅ := by
    ext j
    rw [Allocation.mem_groupSchoolStudents, SchoolRedistrictingInstance.initialAllocation_apply]
    fin_cases j <;> decide
  have hB11 : witnessEqualInst.initialAllocation.groupSchoolStudents 1 1 = {2, 3} := by
    ext j
    rw [Allocation.mem_groupSchoolStudents, SchoolRedistrictingInstance.initialAllocation_apply]
    fin_cases j <;> decide
  have hS00 : witnessEqualSwapped.groupSchoolStudents 0 0 = ∅ := by
    ext j; rw [Allocation.mem_groupSchoolStudents]; fin_cases j <;> decide
  have hS01 : witnessEqualSwapped.groupSchoolStudents 0 1 = {0, 1} := by
    ext j; rw [Allocation.mem_groupSchoolStudents]; fin_cases j <;> decide
  have hS10 : witnessEqualSwapped.groupSchoolStudents 1 0 = {2} := by
    ext j; rw [Allocation.mem_groupSchoolStudents]; fin_cases j <;> decide
  have hS11 : witnessEqualSwapped.groupSchoolStudents 1 1 = {3} := by
    ext j; rw [Allocation.mem_groupSchoolStudents]; fin_cases j <;> decide
  have hbal : witnessEqualInst.initialAllocation.IsBalanced := by
    rw [Allocation.isBalanced_iff, Fin.forall_fin_two]
    constructor
    · rw [Allocation.discrepancy_eq_sub, hB00, hB10]; decide
    · rw [Allocation.discrepancy_eq_sub, hB01, hB11]; decide
  have hpot : witnessEqualInst.initialAllocation.potential = 2 := by
    rw [Allocation.potential_eq_sum, Fin.sum_univ_two, Allocation.discrepancy_eq_sub,
      Allocation.discrepancy_eq_sub, hB00, hB10, hB01, hB11]
    decide
  have hswap : witnessEqualInst.initialAllocation.IsPerfectlySwapped witnessEqualSwapped := by
    rw [Allocation.isPerfectlySwapped_iff, Fin.forall_fin_two]
    constructor
    · rw [hS00, hB10, hS10, hB00]; decide
    · rw [hS01, hB11, hS11, hB01]; decide
  have hS_AP : witnessEqualSwapped.IsAmountPreserving := by
    rw [Allocation.isAmountPreserving_iff, Fin.forall_fin_two]
    constructor
    · rw [Allocation.card_schoolStudents_two, ← Allocation.card_initial_schoolStudents,
        Allocation.card_schoolStudents_two, hS00, hS10, hB00, hB10]
      decide
    · rw [Allocation.card_schoolStudents_two, ← Allocation.card_initial_schoolStudents,
        Allocation.card_schoolStudents_two, hS01, hS11, hB01, hB11]
      decide
  have hnoAP : ∀ A : Allocation witnessEqualInst,
      A.IsAmountPreserving → ¬ A.IsOneRelaxedEnvyFree := by
    intro A hAP hEF
    have hcap0 : witnessEqualInst.capacity 0 = 1 := by
      rw [← Allocation.card_initial_schoolStudents, Allocation.card_schoolStudents_two, hB00, hB10]
      decide
    have hcap1 : witnessEqualInst.capacity 1 = 3 := by
      rw [← Allocation.card_initial_schoolStudents, Allocation.card_schoolStudents_two, hB01, hB11]
      decide
    have hA_c0 : (A.groupSchoolStudents 0 0).card + (A.groupSchoolStudents 1 0).card = 1 := by
      rw [← A.card_schoolStudents_two, (Allocation.isAmountPreserving_iff).mp hAP 0, hcap0]
    have hA_c1 : (A.groupSchoolStudents 0 1).card + (A.groupSchoolStudents 1 1).card = 3 := by
      rw [← A.card_schoolStudents_two, (Allocation.isAmountPreserving_iff).mp hAP 1, hcap1]
    have hsum0 : (A.groupSchoolStudents 0 0).card + (A.groupSchoolStudents 0 1).card = 2 := by
      simpa [Fin.sum_univ_two, hc0] using A.sum_card_groupSchoolStudents 0
    have hsum1 : (A.groupSchoolStudents 1 0).card + (A.groupSchoolStudents 1 1).card = 2 := by
      simpa [Fin.sum_univ_two, hc1] using A.sum_card_groupSchoolStudents 1
    have hval0 : witnessEqualInst.value 0 = 10 := rfl
    have hval1 : witnessEqualInst.value 1 = 0 := rfl
    have hu0 : A.utility 0 = (A.groupSchoolStudents 0 0).card * 10 := by
      rw [A.utility_eq_sum_card_nsmul, Fin.sum_univ_two, hval0, hval1]; simp
    have hu1 : A.utility 1 = (A.groupSchoolStudents 1 0).card * 10 := by
      rw [A.utility_eq_sum_card_nsmul, Fin.sum_univ_two, hval0, hval1]; simp
    have hnotEnv := ((Allocation.isOneRelaxedEnvyFree_iff).mp hEF).2
    by_cases h00 : (A.groupSchoolStudents 0 0).card = 1
    · have h10 : (A.groupSchoolStudents 1 0).card = 0 := by omega
      have h01 : (A.groupSchoolStudents 0 1).card = 1 := by omega
      have h11 : (A.groupSchoolStudents 1 1).card = 2 := by omega
      apply hnotEnv 1 0
      rw [Allocation.envies_iff]
      refine ⟨witnessEqualSwapped, ?_, ?_, ?_⟩
      · rw [witnessEqualSwapped.maxCapacityDev_of_isAmountPreserving hS_AP]; exact Nat.zero_le _
      · rw [hu1, witnessEqualSwapped.utility_eq_sum_card_nsmul, Fin.sum_univ_two,
          hS10, hS11, hval0, hval1, h10]
        decide
      · rw [Fin.forall_fin_two]
        constructor
        · rw [hS10, h00]; decide
        · rw [hS11, h01]; decide
    · have h00' : (A.groupSchoolStudents 0 0).card = 0 := by omega
      have h10 : (A.groupSchoolStudents 1 0).card = 1 := by omega
      have h01 : (A.groupSchoolStudents 0 1).card = 2 := by omega
      have h11 : (A.groupSchoolStudents 1 1).card = 1 := by omega
      apply hnotEnv 0 1
      rw [Allocation.envies_iff]
      refine ⟨witnessEqualInst.initialAllocation, ?_, ?_, ?_⟩
      · rw [witnessEqualInst.initialAllocation.maxCapacityDev_of_isAmountPreserving
          Allocation.isAmountPreserving_initial]
        exact Nat.zero_le _
      · rw [hu0, witnessEqualInst.initialAllocation.utility_eq_sum_card_nsmul,
          Fin.sum_univ_two, hB00, hB01, hval0, hval1, h00']
        decide
      · rw [Fin.forall_fin_two]
        constructor
        · rw [hB00, h10]; decide
        · rw [hB01, h11]; decide
  have hX00 : witnessEqualRelaxed.groupSchoolStudents 0 0 = {0} := by
    ext j; rw [Allocation.mem_groupSchoolStudents]; fin_cases j <;> decide
  have hX01 : witnessEqualRelaxed.groupSchoolStudents 0 1 = {1} := by
    ext j; rw [Allocation.mem_groupSchoolStudents]; fin_cases j <;> decide
  have hX10 : witnessEqualRelaxed.groupSchoolStudents 1 0 = {2} := by
    ext j; rw [Allocation.mem_groupSchoolStudents]; fin_cases j <;> decide
  have hX11 : witnessEqualRelaxed.groupSchoolStudents 1 1 = {3} := by
    ext j; rw [Allocation.mem_groupSchoolStudents]; fin_cases j <;> decide
  have hXdev : witnessEqualRelaxed.maxCapacityDev = 1 := by
    have hdev0 : witnessEqualRelaxed.capacityDevAt 0 = 1 := by
      rw [Allocation.capacityDevAt_eq_natAbs, Allocation.card_schoolStudents_two,
        ← Allocation.card_initial_schoolStudents, Allocation.card_schoolStudents_two,
        hX00, hX10, hB00, hB10]
      decide
    have hdev1 : witnessEqualRelaxed.capacityDevAt 1 = 1 := by
      rw [Allocation.capacityDevAt_eq_natAbs, Allocation.card_schoolStudents_two,
        ← Allocation.card_initial_schoolStudents, Allocation.card_schoolStudents_two,
        hX01, hX11, hB01, hB11]
      decide
    apply le_antisymm
    · rw [Allocation.maxCapacityDev_le_iff, Fin.forall_fin_two]
      exact ⟨le_of_eq hdev0, le_of_eq hdev1⟩
    · exact hdev0 ▸ witnessEqualRelaxed.capacityDevAt_le_maxCapacityDev 0
  have hXef : witnessEqualRelaxed.IsOneRelaxedEnvyFree := by
    refine isOneRelaxedEnvyFree_of_equal_group_counts (fun k ↦ by
      have hk := witnessEqualRelaxed.capacityDevAt_le_maxCapacityDev k
      omega) ?_
    rw [Fin.forall_fin_two]
    constructor
    · rw [hX00, hX10]; decide
    · rw [hX01, hX11]; decide
  exact ⟨hc0, hc1, hbal, hpot, hswap, hnoAP _ Allocation.isAmountPreserving_initial,
    hnoAP, hXdev, hXef⟩

/-- End-to-end witness applying `redistrictTwoGroups_spec` to `witnessEqualConcrete`. -/
theorem witnessEqualConcrete_solved :
    witnessEqualConcrete.n = 4 ∧
    witnessEqualConcrete.m = 2 ∧
    ∃ hval : witnessEqualConcrete.IsValidAllocList (redistrictTwoGroups witnessEqualConcrete),
      (witnessEqualConcrete.toAllocation (redistrictTwoGroups witnessEqualConcrete)
        hval).IsOneRelaxedEnvyFree :=
  ⟨rfl, rfl, redistrictTwoGroups_spec witnessEqualConcrete⟩

/-! ### Witness 2: Unequal-group 5-student, 3-school instance (Lemma 1) -/

/-- Non-degenerate 5-student, 3-school unequal-group instance (`|N_0| = 2 < 3 = |N_1|`, values
`(10, 5, 0)`, capacities `(1, 1, 3)`). -/
def witnessUnequalInst : SchoolRedistrictingInstance (Fin 5) (Fin 3) (Fin 2) ℤ where
  group := fun j ↦ if j.1 < 2 then 0 else 1
  value := fun k ↦ if k.1 = 0 then 10 else if k.1 = 1 then 5 else 0
  accessible := fun j k ↦
    if k.1 = 2 then true
    else if k.1 = 0 then decide (j.1 = 0 ∨ j.1 = 2)
    else decide (j.1 = 1 ∨ j.1 = 3)
  initial := fun j ↦ if j.1 = 2 then 0 else if j.1 = 3 then 1 else 2
  initial_accessible := fun j ↦ by fin_cases j <;> decide

/-- Optimal amount-preserving allocation for the smaller group on `witnessUnequalInst`. -/
def witnessUnequalOpt : Allocation witnessUnequalInst where
  toFun := fun j ↦ if j.1 = 0 then 0 else if j.1 = 1 then 1 else 2
  accessible := fun j ↦ by simp only [witnessUnequalInst]; fin_cases j <;> decide

/-- Joint non-vacuity witness for Lemma 1 (`lem:a`): on `witnessUnequalInst`,
`|N_0| = 2 < 3 = |N_1|`, the initial allocation `B` is NOT 1-relaxed envy-free (`0` envies `1`),
while Lemma 1's optimal allocation `witnessUnequalOpt` is amount-preserving and 1-relaxed
envy-free. -/
theorem witnessUnequal_nonvacuous :
    (witnessUnequalInst.groupStudents 0).card = 2 ∧
    (witnessUnequalInst.groupStudents 1).card = 3 ∧
    ¬ witnessUnequalInst.initialAllocation.IsOneRelaxedEnvyFree ∧
    witnessUnequalOpt.IsAmountPreserving ∧
    witnessUnequalOpt.IsOneRelaxedEnvyFree := by
  have hgrp0 : witnessUnequalInst.groupStudents 0 = {0, 1} := by
    ext j; rw [SchoolRedistrictingInstance.mem_groupStudents]; fin_cases j <;> decide
  have hgrp1 : witnessUnequalInst.groupStudents 1 = {2, 3, 4} := by
    ext j; rw [SchoolRedistrictingInstance.mem_groupStudents]; fin_cases j <;> decide
  have hc0 : (witnessUnequalInst.groupStudents 0).card = 2 := by rw [hgrp0]; decide
  have hc1 : (witnessUnequalInst.groupStudents 1).card = 3 := by rw [hgrp1]; decide
  have hB00 : witnessUnequalInst.initialAllocation.groupSchoolStudents 0 0 = ∅ := by
    ext j
    rw [Allocation.mem_groupSchoolStudents, SchoolRedistrictingInstance.initialAllocation_apply]
    fin_cases j <;> decide
  have hB01 : witnessUnequalInst.initialAllocation.groupSchoolStudents 0 1 = ∅ := by
    ext j
    rw [Allocation.mem_groupSchoolStudents, SchoolRedistrictingInstance.initialAllocation_apply]
    fin_cases j <;> decide
  have hB02 : witnessUnequalInst.initialAllocation.groupSchoolStudents 0 2 = {0, 1} := by
    ext j
    rw [Allocation.mem_groupSchoolStudents, SchoolRedistrictingInstance.initialAllocation_apply]
    fin_cases j <;> decide
  have hB10 : witnessUnequalInst.initialAllocation.groupSchoolStudents 1 0 = {2} := by
    ext j
    rw [Allocation.mem_groupSchoolStudents, SchoolRedistrictingInstance.initialAllocation_apply]
    fin_cases j <;> decide
  have hB11 : witnessUnequalInst.initialAllocation.groupSchoolStudents 1 1 = {3} := by
    ext j
    rw [Allocation.mem_groupSchoolStudents, SchoolRedistrictingInstance.initialAllocation_apply]
    fin_cases j <;> decide
  have hB12 : witnessUnequalInst.initialAllocation.groupSchoolStudents 1 2 = {4} := by
    ext j
    rw [Allocation.mem_groupSchoolStudents, SchoolRedistrictingInstance.initialAllocation_apply]
    fin_cases j <;> decide
  have hO00 : witnessUnequalOpt.groupSchoolStudents 0 0 = {0} := by
    ext j; rw [Allocation.mem_groupSchoolStudents]; fin_cases j <;> decide
  have hO01 : witnessUnequalOpt.groupSchoolStudents 0 1 = {1} := by
    ext j; rw [Allocation.mem_groupSchoolStudents]; fin_cases j <;> decide
  have hO02 : witnessUnequalOpt.groupSchoolStudents 0 2 = ∅ := by
    ext j; rw [Allocation.mem_groupSchoolStudents]; fin_cases j <;> decide
  have hO10 : witnessUnequalOpt.groupSchoolStudents 1 0 = ∅ := by
    ext j; rw [Allocation.mem_groupSchoolStudents]; fin_cases j <;> decide
  have hO11 : witnessUnequalOpt.groupSchoolStudents 1 1 = ∅ := by
    ext j; rw [Allocation.mem_groupSchoolStudents]; fin_cases j <;> decide
  have hO12 : witnessUnequalOpt.groupSchoolStudents 1 2 = {2, 3, 4} := by
    ext j; rw [Allocation.mem_groupSchoolStudents]; fin_cases j <;> decide
  have hval0 : witnessUnequalInst.value 0 = 10 := rfl
  have hval1 : witnessUnequalInst.value 1 = 5 := rfl
  have hval2 : witnessUnequalInst.value 2 = 0 := rfl
  have hAP : witnessUnequalOpt.IsAmountPreserving := by
    rw [Allocation.isAmountPreserving_iff]
    refine forall_fin_three ?_ ?_ ?_
    · rw [Allocation.card_schoolStudents_two, ← Allocation.card_initial_schoolStudents,
        Allocation.card_schoolStudents_two, hO00, hO10, hB00, hB10]
      decide
    · rw [Allocation.card_schoolStudents_two, ← Allocation.card_initial_schoolStudents,
        Allocation.card_schoolStudents_two, hO01, hO11, hB01, hB11]
      decide
    · rw [Allocation.card_schoolStudents_two, ← Allocation.card_initial_schoolStudents,
        Allocation.card_schoolStudents_two, hO02, hO12, hB02, hB12]
      decide
  have hnotEF : ¬ witnessUnequalInst.initialAllocation.IsOneRelaxedEnvyFree := by
    intro hEF
    apply ((Allocation.isOneRelaxedEnvyFree_iff).mp hEF).2 0 1
    rw [Allocation.envies_iff]
    refine ⟨witnessUnequalOpt, ?_, ?_, ?_⟩
    · rw [witnessUnequalOpt.maxCapacityDev_of_isAmountPreserving hAP]; exact Nat.zero_le _
    · rw [witnessUnequalInst.initialAllocation.utility_eq_sum_card_nsmul,
        witnessUnequalOpt.utility_eq_sum_card_nsmul, Fin.sum_univ_three, Fin.sum_univ_three,
        hB00, hB01, hB02, hO00, hO01, hO02, hval0, hval1, hval2]
      decide
    · refine forall_fin_three ?_ ?_ ?_
      · rw [hO00, hB10]; decide
      · rw [hO01, hB11]; decide
      · rw [hO02, hB12]; decide
  have hmax : ∀ A' : Allocation witnessUnequalInst, A'.IsAmountPreserving →
      A'.utility 0 ≤ witnessUnequalOpt.utility 0 := by
    intro A' hA'
    have hcap0 : witnessUnequalInst.capacity 0 = 1 := by
      rw [← Allocation.card_initial_schoolStudents, Allocation.card_schoolStudents_two, hB00, hB10]
      decide
    have hcap1 : witnessUnequalInst.capacity 1 = 1 := by
      rw [← Allocation.card_initial_schoolStudents, Allocation.card_schoolStudents_two, hB01, hB11]
      decide
    have hcA0 : (A'.groupSchoolStudents 0 0).card ≤ 1 := by
      have := (Allocation.isAmountPreserving_iff).mp hA' 0
      rw [Allocation.card_schoolStudents_two, hcap0] at this; omega
    have hcA1 : (A'.groupSchoolStudents 0 1).card ≤ 1 := by
      have := (Allocation.isAmountPreserving_iff).mp hA' 1
      rw [Allocation.card_schoolStudents_two, hcap1] at this; omega
    rw [A'.utility_eq_sum_card_nsmul, witnessUnequalOpt.utility_eq_sum_card_nsmul,
      Fin.sum_univ_three, Fin.sum_univ_three, hO00, hO01, hO02, hval0, hval1, hval2]
    simp only [nsmul_eq_mul, Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero,
      one_mul, mul_zero, add_zero]
    omega
  exact ⟨hc0, hc1, hnotEF, hAP,
    isOneRelaxedEnvyFree_of_maximizes_smaller_group (i₂ := 1) (by omega) hAP hmax⟩

/-! ### Witness 3: Unbalanced equal-group 6-student, 3-school instance (Lemma 3) -/

/-- Non-degenerate 6-student, 3-school unbalanced equal-group instance (`|N_0| = |N_1| = 3`,
capacities `(3, 2, 1)`, `Δ_{B, 0} = 3`, non-complete accessibility graph). -/
def witnessUnbalancedInst : SchoolRedistrictingInstance (Fin 6) (Fin 3) (Fin 2) ℤ where
  group := fun j ↦ if j.1 < 3 then 0 else 1
  value := fun k ↦ if k.1 = 0 then 20 else if k.1 = 1 then 10 else 0
  accessible := fun j k ↦
    if j.1 < 2 then decide (k.1 = 0 ∨ k.1 = 1)
    else if j.1 = 2 then decide (k.1 = 0 ∨ k.1 = 2)
    else if j.1 < 5 then decide (k.1 = 0 ∨ k.1 = 1)
    else decide (k.1 = 0 ∨ k.1 = 2)
  initial := fun j ↦ if j.1 < 3 then 0 else if j.1 < 5 then 1 else 2
  initial_accessible := fun j ↦ by fin_cases j <;> decide

/-- A perfectly-swapped allocation `B'` for `witnessUnbalancedInst.initialAllocation`. -/
def witnessUnbalancedSwapped : Allocation witnessUnbalancedInst where
  toFun := fun j ↦ if j.1 < 2 then 1 else if j.1 = 2 then 2 else 0
  accessible := fun j ↦ by simp only [witnessUnbalancedInst]; fin_cases j <;> decide

/-- Joint non-vacuity witness for Lemma 3 (`lem:d`): on `witnessUnbalancedInst`,
`|N_0| = |N_1| = 3`, the initial allocation `B` is strictly unbalanced (`|Δ_{B, 0}| = 3 > 1`)
and admits a perfectly-swapped allocation `B'`, and Lemma 3 yields a balanced amount-preserving
allocation `A`. -/
theorem witnessUnbalanced_nonvacuous :
    ¬ witnessUnbalancedInst.initialAllocation.IsBalanced ∧
    witnessUnbalancedInst.initialAllocation.IsPerfectlySwapped witnessUnbalancedSwapped ∧
    ∃ A : Allocation witnessUnbalancedInst, A.IsAmountPreserving ∧ A.IsBalanced := by
  have hB00 : witnessUnbalancedInst.initialAllocation.groupSchoolStudents 0 0 = {0, 1, 2} := by
    ext j
    rw [Allocation.mem_groupSchoolStudents, SchoolRedistrictingInstance.initialAllocation_apply]
    fin_cases j <;> decide
  have hB01 : witnessUnbalancedInst.initialAllocation.groupSchoolStudents 0 1 = ∅ := by
    ext j
    rw [Allocation.mem_groupSchoolStudents, SchoolRedistrictingInstance.initialAllocation_apply]
    fin_cases j <;> decide
  have hB02 : witnessUnbalancedInst.initialAllocation.groupSchoolStudents 0 2 = ∅ := by
    ext j
    rw [Allocation.mem_groupSchoolStudents, SchoolRedistrictingInstance.initialAllocation_apply]
    fin_cases j <;> decide
  have hB10 : witnessUnbalancedInst.initialAllocation.groupSchoolStudents 1 0 = ∅ := by
    ext j
    rw [Allocation.mem_groupSchoolStudents, SchoolRedistrictingInstance.initialAllocation_apply]
    fin_cases j <;> decide
  have hB11 : witnessUnbalancedInst.initialAllocation.groupSchoolStudents 1 1 = {3, 4} := by
    ext j
    rw [Allocation.mem_groupSchoolStudents, SchoolRedistrictingInstance.initialAllocation_apply]
    fin_cases j <;> decide
  have hB12 : witnessUnbalancedInst.initialAllocation.groupSchoolStudents 1 2 = {5} := by
    ext j
    rw [Allocation.mem_groupSchoolStudents, SchoolRedistrictingInstance.initialAllocation_apply]
    fin_cases j <;> decide
  have hS00 : witnessUnbalancedSwapped.groupSchoolStudents 0 0 = ∅ := by
    ext j; rw [Allocation.mem_groupSchoolStudents]; fin_cases j <;> decide
  have hS01 : witnessUnbalancedSwapped.groupSchoolStudents 0 1 = {0, 1} := by
    ext j; rw [Allocation.mem_groupSchoolStudents]; fin_cases j <;> decide
  have hS02 : witnessUnbalancedSwapped.groupSchoolStudents 0 2 = {2} := by
    ext j; rw [Allocation.mem_groupSchoolStudents]; fin_cases j <;> decide
  have hS10 : witnessUnbalancedSwapped.groupSchoolStudents 1 0 = {3, 4, 5} := by
    ext j; rw [Allocation.mem_groupSchoolStudents]; fin_cases j <;> decide
  have hS11 : witnessUnbalancedSwapped.groupSchoolStudents 1 1 = ∅ := by
    ext j; rw [Allocation.mem_groupSchoolStudents]; fin_cases j <;> decide
  have hS12 : witnessUnbalancedSwapped.groupSchoolStudents 1 2 = ∅ := by
    ext j; rw [Allocation.mem_groupSchoolStudents]; fin_cases j <;> decide
  have hnotBal : ¬ witnessUnbalancedInst.initialAllocation.IsBalanced := by
    intro hbal
    have h0 := (Allocation.isBalanced_iff).mp hbal 0
    rw [Allocation.discrepancy_eq_sub, hB00, hB10] at h0
    revert h0; decide
  have hswap :
      witnessUnbalancedInst.initialAllocation.IsPerfectlySwapped witnessUnbalancedSwapped := by
    rw [Allocation.isPerfectlySwapped_iff]
    refine forall_fin_three ?_ ?_ ?_
    · rw [hS00, hB10, hS10, hB00]; decide
    · rw [hS01, hB11, hS11, hB01]; decide
    · rw [hS02, hB12, hS12, hB02]; decide
  obtain ⟨A, hAP, hBal, _⟩ := exists_balanced_amountPreserving_of_perfectlySwapped hswap
  exact ⟨hnotBal, hswap, A, hAP, hBal⟩

end Papers.arxiv_2603_19701
