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

public import Papers.arxiv_2603_19701.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Easy Case (Unequal Group Sizes) and No-Perfect-Swap Criterion

Formalizes Lemma 1 (`lem:a`, Section 3.1, `main.tex:151-187`) and Lemma 2 (`lem:b`,
Section 3.2, `main.tex:194-222`) of Daisuke Shibatani and Yutaro Yamaguchi,
*"Envy-Free School Redistricting Between Two Groups"* (`arXiv:2603.19701`).

## Main results

* `Papers.arxiv_2603_19701.isOneRelaxedEnvyFree_of_maximizes_smaller_group`: Lemma 1 (`lem:a`),
  showing that when two groups have different sizes, any amount-preserving allocation maximizing
  the utility of the smaller group is 1-relaxed envy-free.
* `Papers.arxiv_2603_19701.exists_max_utility_amountPreserving`: existence of a
  utility-maximizing amount-preserving allocation over finite student and school sets.
* `Papers.arxiv_2603_19701.exists_oneRelaxedEnvyFree_of_ne_card`: immediate corollary of
  Lemma 1 proving existence whenever `|N_1| ≠ |N_2|`.
* `Papers.arxiv_2603_19701.isOneRelaxedEnvyFree_of_no_perfectlySwapped`: Lemma 2 (`lem:b`),
  showing that when `|N_1| = |N_2|`, an amount-preserving allocation with no perfectly-swapped
  allocation is 1-relaxed envy-free.
-/

public section

namespace Papers.arxiv_2603_19701

section UnequalSizes

variable {N M R : Type*} [Fintype N] [DecidableEq M] [AddCommMonoid R] [LinearOrder R]

/-- **Lemma 1 (`lem:a`, `main.tex:154-187`)**: when two groups have different sizes
`|N_{i₁}| < |N_{i₂}|`, any amount-preserving allocation `A` maximizing the utility of the
smaller group `i₁` over all amount-preserving allocations is 1-relaxed envy-free. -/
theorem isOneRelaxedEnvyFree_of_maximizes_smaller_group [Fintype M]
    {I : SchoolRedistrictingInstance N M (Fin 2) R}
    {i₁ i₂ : Fin 2} (hlt : (I.groupStudents i₁).card < (I.groupStudents i₂).card)
    {A : Allocation I} (hA : A.IsAmountPreserving)
    (hmax : ∀ A' : Allocation I, A'.IsAmountPreserving → A'.utility i₁ ≤ A.utility i₁) :
    A.IsOneRelaxedEnvyFree := by
  have hdev : A.maxCapacityDev = 0 := A.maxCapacityDev_of_isAmountPreserving hA
  rw [Allocation.isOneRelaxedEnvyFree_iff]
  refine ⟨by omega, fun j₁ j₂ henv ↦ ?_⟩
  have hne : j₁ ≠ j₂ := fun h ↦ A.not_envies_self j₁ (h ▸ henv)
  have hi_ne : i₁ ≠ i₂ := fun h ↦ by subst h; exact lt_irrefl _ hlt
  have hcases : (j₁ = i₁ ∧ j₂ = i₂) ∨ (j₁ = i₂ ∧ j₂ = i₁) := by
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Smaller group `i₁` cannot envy larger group `i₂` by optimality of `A`.
    rcases (Allocation.envies_iff).mp henv with ⟨A', hcap', hutil', _⟩
    rw [hdev, mul_zero, Nat.le_zero] at hcap'
    have hA' : A'.IsAmountPreserving := (A'.maxCapacityDev_eq_zero_iff).mp hcap'
    exact (not_lt_of_ge (hmax A' hA')) hutil'
  · -- Larger group `i₂` cannot envy smaller group `i₁` by summing `(d)` over all schools.
    rcases (Allocation.envies_iff).mp henv with ⟨A', _, _, hle⟩
    have hsum : (I.groupStudents j₁).card ≤ (I.groupStudents j₂).card := by
      rw [← A'.sum_card_groupSchoolStudents j₁, ← A.sum_card_groupSchoolStudents j₂]
      exact Finset.sum_le_sum fun k _ ↦ hle k
    omega

/-- Over finite student and school sets, there always exists an amount-preserving allocation
maximizing the utility of any chosen group `i` (`main.tex:161-163`). -/
theorem exists_max_utility_amountPreserving [Finite M] {G : Type*} [DecidableEq G]
    (I : SchoolRedistrictingInstance N M G R) (i : G) :
    ∃ A : Allocation I, A.IsAmountPreserving ∧
      ∀ A' : Allocation I, A'.IsAmountPreserving → A'.utility i ≤ A.utility i := by
  classical
  have : Fintype (Allocation I) := Fintype.ofFinite (Allocation I)
  let S : Finset (Allocation I) := Finset.univ.filter fun A ↦ A.IsAmountPreserving
  have hS : S.Nonempty := ⟨I.initialAllocation, by simp [S, Allocation.isAmountPreserving_initial]⟩
  obtain ⟨A, hAS, hmax⟩ := S.exists_max_image (fun A ↦ A.utility i) hS
  refine ⟨A, (Finset.mem_filter.mp hAS).2, fun A' hA' ↦ ?_⟩
  exact hmax A' (Finset.mem_filter.mpr ⟨Finset.mem_univ A', hA'⟩)

/-- Corollary of Lemma 1 (`lem:a`, `main.tex:152-157`): whenever the two groups have different
sizes, an amount-preserving 1-relaxed envy-free allocation exists. -/
theorem exists_oneRelaxedEnvyFree_of_ne_card [Fintype M]
    (I : SchoolRedistrictingInstance N M (Fin 2) R)
    (hne : (I.groupStudents 0).card ≠ (I.groupStudents 1).card) :
    ∃ A : Allocation I, A.IsAmountPreserving ∧ A.IsOneRelaxedEnvyFree := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨A, hA, hmax⟩ := exists_max_utility_amountPreserving I 0
    exact ⟨A, hA, isOneRelaxedEnvyFree_of_maximizes_smaller_group hlt hA hmax⟩
  · obtain ⟨A, hA, hmax⟩ := exists_max_utility_amountPreserving I 1
    exact ⟨A, hA, isOneRelaxedEnvyFree_of_maximizes_smaller_group hgt hA hmax⟩

end UnequalSizes

section EqualSizesNoSwap

variable {N M R : Type*} [Fintype N] [Fintype M] [DecidableEq M]
  [AddCommMonoid R] [LinearOrder R]

/-- **Lemma 2 (`lem:b`, `main.tex:194-222`)**: assuming `|N_1| = |N_2|`, if an amount-preserving
allocation `A` admits no perfectly-swapped allocation `A'`, then `A` is 1-relaxed envy-free. -/
theorem isOneRelaxedEnvyFree_of_no_perfectlySwapped
    {I : SchoolRedistrictingInstance N M (Fin 2) R}
    (heq : (I.groupStudents 0).card = (I.groupStudents 1).card)
    {A : Allocation I} (hA : A.IsAmountPreserving)
    (hno : ¬ ∃ A' : Allocation I, A.IsPerfectlySwapped A') :
    A.IsOneRelaxedEnvyFree := by
  have hdev : A.maxCapacityDev = 0 := A.maxCapacityDev_of_isAmountPreserving hA
  rw [Allocation.isOneRelaxedEnvyFree_iff]
  refine ⟨by omega, fun i₁ i₂ henv ↦ ?_⟩
  have hne : i₁ ≠ i₂ := fun h ↦ A.not_envies_self i₁ (h ▸ henv)
  rcases (Allocation.envies_iff).mp henv with ⟨A', hcap', _, hle⟩
  rw [hdev, mul_zero, Nat.le_zero] at hcap'
  have hA' : A'.IsAmountPreserving := (A'.maxCapacityDev_eq_zero_iff).mp hcap'
  have hgroup_eq : (I.groupStudents i₁).card = (I.groupStudents i₂).card := by
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  have hsum : ∑ k : M, (A'.groupSchoolStudents i₁ k).card =
      ∑ k : M, (A.groupSchoolStudents i₂ k).card := by
    rw [A'.sum_card_groupSchoolStudents, A.sum_card_groupSchoolStudents, hgroup_eq]
  have hpt : ∀ k : M, (A'.groupSchoolStudents i₁ k).card = (A.groupSchoolStudents i₂ k).card :=
    Allocation.eq_of_le_of_sum_eq hle hsum
  apply hno
  refine ⟨A', (Allocation.isPerfectlySwapped_iff).mpr fun k ↦ ?_⟩
  have htot : (A.groupSchoolStudents 0 k).card + (A.groupSchoolStudents 1 k).card =
      (A'.groupSchoolStudents 0 k).card + (A'.groupSchoolStudents 1 k).card := by
    rw [← A.card_schoolStudents_two, ← A'.card_schoolStudents_two,
      (Allocation.isAmountPreserving_iff).mp hA k, (Allocation.isAmountPreserving_iff).mp hA' k]
  have hptk := hpt k
  have hcases : (i₁ = 0 ∧ i₂ = 1) ∨ (i₁ = 1 ∧ i₂ = 0) := by
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hptk, by omega⟩
  · exact ⟨by omega, hptk⟩

end EqualSizesNoSwap

end Papers.arxiv_2603_19701
