module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaobo Jing, Leiyi Dong, Jia Zhao,
   "High-Order Variable-Scaled Energetic Variational Neural Networks for Phase-Field Gradient
   Flows", arXiv:2609.25489, https://arxiv.org/abs/2609.25489. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-Stage Order Conditions and Coefficient Matrix Verification

This module formalizes the stage Taylor order-condition recursions and concrete coefficient-matrix
verifications from Section 3.2 (*High-order multi-stage schemes*) of `arXiv:2609.25489`
(*High-Order Variable-Scaled Energetic Variational Neural Networks for Phase-Field Gradient Flows*
by Xiaobo Jing, Leiyi Dong, and Jia Zhao).

Specifically, it formalizes:
- The row sums `orderStageRowSum` and the stage Taylor coefficient recursions `orderBeta1`,
  `orderBeta2`, `orderBeta3`, and `orderBeta4` (`β_{1,m}, …, β_{4,m}`).
- The first-, second-, and third-order coefficient predicates `IsFirstOrderCoeffs`,
  `IsSecondOrderCoeffs`, and `IsThirdOrderCoeffs`.
- Exact order verification for the 1-stage first-order matrix `firstOrderGamma` and the 3-stage
  second-order matrix `secondOrderGamma` (`firstOrderGamma_isFirstOrder`,
  `secondOrderGamma_isSecondOrder`), plus exact rational error bounds (`< 10⁻⁶` for `β_{1,6}`,
  `β_{2,6}` and `< 10⁻⁵` for `β_{3,6}`, `β_{4,6}`) for the single-precision 6-stage decimal
  matrix `thirdOrderApproxGamma` of Eq. (24).

## Main declarations

- **Order recursions and predicates**:
  `orderStageRowSum`, `orderBeta1`, `orderBeta1_zero`, `orderBeta1_succ`,
  `orderBeta2`, `orderBeta2_zero`, `orderBeta2_succ`,
  `orderBeta3`, `orderBeta3_zero`, `orderBeta3_succ`,
  `orderBeta4`, `orderBeta4_zero`, `orderBeta4_succ`,
  `IsFirstOrderCoeffs`, `IsSecondOrderCoeffs`, `IsThirdOrderCoeffs`.
- **Concrete 1-, 3-, and 6-stage coefficient matrices**:
  `firstOrderGamma`, `firstOrderGamma_isFirstOrder`,
  `secondOrderGamma`, `secondOrderGamma_isSecondOrder`,
  `thirdOrderApproxGamma`, `thirdOrderApproxGamma_beta1_bound`,
  `thirdOrderApproxGamma_beta2_bound`, `thirdOrderApproxGamma_beta3_bound`,
  `thirdOrderApproxGamma_beta4_bound`.

## Source correspondence

From `arXiv:2609.25489` (Section 3.2):

- `\eqref{eq:row-sum}`, `\eqref{eq:order-recursion}`, `\eqref{eq:order-recursion-a}`,
  `\eqref{eq:order-recursion-b}`:
  `orderStageRowSum`, `orderBeta1`, `orderBeta2`, `orderBeta3`, `orderBeta4`,
  `IsFirstOrderCoeffs`, `IsSecondOrderCoeffs`, `IsThirdOrderCoeffs`.
- , `\eqref{eq:gamma_decimal}`:
  `firstOrderGamma`, `firstOrderGamma_isFirstOrder`, `secondOrderGamma`,
  `secondOrderGamma_isSecondOrder`, `thirdOrderApproxGamma`,
  `thirdOrderApproxGamma_beta1_bound`, `thirdOrderApproxGamma_beta2_bound`,
  `thirdOrderApproxGamma_beta3_bound`, `thirdOrderApproxGamma_beta4_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25489

/-! ### Order Recursion and Order-Condition Predicates -/

section OrderConditions

/-- Row sum `S_m = ∑_{i=0}^{m-1} γ_{m,i}` of the lower-triangular stage matrix `γ`. -/
def orderStageRowSum (γ : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, γ m i

/-- Definitional expansion of `orderStageRowSum`. -/
lemma orderStageRowSum_def (γ : ℕ → ℕ → ℝ) (m : ℕ) :
    orderStageRowSum γ m = ∑ i ∈ Finset.range m, γ m i := by
  unfold orderStageRowSum; rfl

/-- First-order Taylor coefficient `β_{1,m}` defined recursively by `β_{1,0} = 0` and
`β_{1,m} = (1 + ∑_{i=1}^{m-1} γ_{m,i} β_{1,i}) / S_m`. -/
noncomputable def orderBeta1 (γ : ℕ → ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    (1 + ∑ i ∈ (Finset.Ico 1 (m + 1)).attach, γ (m + 1) i.1 * orderBeta1 γ i.1) /
      orderStageRowSum γ (m + 1)
termination_by m => m
decreasing_by exact (Finset.mem_Ico.mp i.2).2

/-- Base value `orderBeta1 γ 0 = 0`. -/
@[simp]
lemma orderBeta1_zero (γ : ℕ → ℕ → ℝ) : orderBeta1 γ 0 = 0 := by
  simp [orderBeta1]

/-- Recursive step formula for `orderBeta1` at stage `m + 1`. -/
lemma orderBeta1_succ (γ : ℕ → ℕ → ℝ) (m : ℕ) :
    orderBeta1 γ (m + 1) =
      (1 + ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i * orderBeta1 γ i) /
        orderStageRowSum γ (m + 1) := by
  rw [orderBeta1, Finset.sum_attach (Finset.Ico 1 (m + 1))
    (fun i ↦ γ (m + 1) i * orderBeta1 γ i)]

/-- Second-order Taylor coefficient `β_{2,m}` defined recursively by `β_{2,0} = 0` and
`β_{2,m} = (β_{1,m} + ∑_{i=1}^{m-1} γ_{m,i} β_{2,i}) / S_m`. -/
noncomputable def orderBeta2 (γ : ℕ → ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    (orderBeta1 γ (m + 1) +
      ∑ i ∈ (Finset.Ico 1 (m + 1)).attach, γ (m + 1) i.1 * orderBeta2 γ i.1) /
      orderStageRowSum γ (m + 1)
termination_by m => m
decreasing_by exact (Finset.mem_Ico.mp i.2).2

/-- Base value `orderBeta2 γ 0 = 0`. -/
@[simp]
lemma orderBeta2_zero (γ : ℕ → ℕ → ℝ) : orderBeta2 γ 0 = 0 := by
  simp [orderBeta2]

/-- Recursive step formula for `orderBeta2` at stage `m + 1`. -/
lemma orderBeta2_succ (γ : ℕ → ℕ → ℝ) (m : ℕ) :
    orderBeta2 γ (m + 1) =
      (orderBeta1 γ (m + 1) + ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i * orderBeta2 γ i) /
        orderStageRowSum γ (m + 1) := by
  rw [orderBeta2, Finset.sum_attach (Finset.Ico 1 (m + 1))
    (fun i ↦ γ (m + 1) i * orderBeta2 γ i)]

/-- Third-order linear Taylor coefficient `β_{3,m}` defined recursively by `β_{3,0} = 0` and
`β_{3,m} = (β_{2,m} + ∑_{i=1}^{m-1} γ_{m,i} β_{3,i}) / S_m`. -/
noncomputable def orderBeta3 (γ : ℕ → ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    (orderBeta2 γ (m + 1) +
      ∑ i ∈ (Finset.Ico 1 (m + 1)).attach, γ (m + 1) i.1 * orderBeta3 γ i.1) /
      orderStageRowSum γ (m + 1)
termination_by m => m
decreasing_by exact (Finset.mem_Ico.mp i.2).2

/-- Base value `orderBeta3 γ 0 = 0`. -/
@[simp]
lemma orderBeta3_zero (γ : ℕ → ℕ → ℝ) : orderBeta3 γ 0 = 0 := by
  simp [orderBeta3]

/-- Recursive step formula for `orderBeta3` at stage `m + 1`. -/
lemma orderBeta3_succ (γ : ℕ → ℕ → ℝ) (m : ℕ) :
    orderBeta3 γ (m + 1) =
      (orderBeta2 γ (m + 1) + ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i * orderBeta3 γ i) /
        orderStageRowSum γ (m + 1) := by
  rw [orderBeta3, Finset.sum_attach (Finset.Ico 1 (m + 1))
    (fun i ↦ γ (m + 1) i * orderBeta3 γ i)]

/-- Third-order quadratic Taylor coefficient `β_{4,m}` defined recursively by `β_{4,0} = 0` and
`β_{4,m} = (β_{1,m}^2 / 2 + ∑_{i=1}^{m-1} γ_{m,i} β_{4,i}) / S_m`. -/
noncomputable def orderBeta4 (γ : ℕ → ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    (orderBeta1 γ (m + 1) ^ 2 / 2 +
      ∑ i ∈ (Finset.Ico 1 (m + 1)).attach, γ (m + 1) i.1 * orderBeta4 γ i.1) /
      orderStageRowSum γ (m + 1)
termination_by m => m
decreasing_by exact (Finset.mem_Ico.mp i.2).2

/-- Base value `orderBeta4 γ 0 = 0`. -/
@[simp]
lemma orderBeta4_zero (γ : ℕ → ℕ → ℝ) : orderBeta4 γ 0 = 0 := by
  simp [orderBeta4]

/-- Recursive step formula for `orderBeta4` at stage `m + 1`. -/
lemma orderBeta4_succ (γ : ℕ → ℕ → ℝ) (m : ℕ) :
    orderBeta4 γ (m + 1) =
      (orderBeta1 γ (m + 1) ^ 2 / 2 +
        ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i * orderBeta4 γ i) /
        orderStageRowSum γ (m + 1) := by
  rw [orderBeta4, Finset.sum_attach (Finset.Ico 1 (m + 1))
    (fun i ↦ γ (m + 1) i * orderBeta4 γ i)]

/-- First-order accuracy condition `β_{1,k} = 1` for a `k`-stage scheme. -/
def IsFirstOrderCoeffs (γ : ℕ → ℕ → ℝ) (k : ℕ) : Prop :=
  orderBeta1 γ k = 1

/-- Definitional expansion of `IsFirstOrderCoeffs`. -/
lemma isFirstOrderCoeffs_def (γ : ℕ → ℕ → ℝ) (k : ℕ) :
    IsFirstOrderCoeffs γ k ↔ orderBeta1 γ k = 1 := by
  unfold IsFirstOrderCoeffs; rfl

/-- Second-order accuracy conditions `β_{1,k} = 1` and `β_{2,k} = 1/2` for a `k`-stage scheme. -/
def IsSecondOrderCoeffs (γ : ℕ → ℕ → ℝ) (k : ℕ) : Prop :=
  orderBeta1 γ k = 1 ∧ orderBeta2 γ k = 1 / 2

/-- Definitional expansion of `IsSecondOrderCoeffs`. -/
lemma isSecondOrderCoeffs_def (γ : ℕ → ℕ → ℝ) (k : ℕ) :
    IsSecondOrderCoeffs γ k ↔ orderBeta1 γ k = 1 ∧ orderBeta2 γ k = 1 / 2 := by
  unfold IsSecondOrderCoeffs; rfl

/-- Third-order accuracy conditions `β_{1,k} = 1`, `β_{2,k} = 1/2`, `β_{3,k} = 1/6`, and
`β_{4,k} = 1/6` for a `k`-stage scheme. -/
def IsThirdOrderCoeffs (γ : ℕ → ℕ → ℝ) (k : ℕ) : Prop :=
  orderBeta1 γ k = 1 ∧ orderBeta2 γ k = 1 / 2 ∧
    orderBeta3 γ k = 1 / 6 ∧ orderBeta4 γ k = 1 / 6

/-- Definitional expansion of `IsThirdOrderCoeffs`. -/
lemma isThirdOrderCoeffs_def (γ : ℕ → ℕ → ℝ) (k : ℕ) :
    IsThirdOrderCoeffs γ k ↔
      orderBeta1 γ k = 1 ∧ orderBeta2 γ k = 1 / 2 ∧
        orderBeta3 γ k = 1 / 6 ∧ orderBeta4 γ k = 1 / 6 := by
  unfold IsThirdOrderCoeffs; rfl

end OrderConditions

/-! ### Concrete 1-, 3-, and 6-Stage Coefficient Matrices -/

section ConcreteOrderMatrices

/-- One-stage first-order coefficient matrix `[1]`. -/
def firstOrderGamma (m i : ℕ) : ℝ :=
  if m = 1 ∧ i = 0 then 1 else 0

/-- The one-stage matrix `firstOrderGamma` satisfies `IsFirstOrderCoeffs _ 1`. -/
theorem firstOrderGamma_isFirstOrder : IsFirstOrderCoeffs firstOrderGamma 1 := by
  unfold IsFirstOrderCoeffs
  rw [orderBeta1_succ, orderStageRowSum, Finset.sum_range_one]
  simp [firstOrderGamma]

/-- Three-stage second-order coefficient matrix `[[5, 0, 0], [-2, 6, 0], [-2, 3/14, 44/7]]`. -/
noncomputable def secondOrderGamma (m i : ℕ) : ℝ :=
  match m, i with
  | 1, 0 => 5
  | 2, 0 => -2
  | 2, 1 => 6
  | 3, 0 => -2
  | 3, 1 => 3 / 14
  | 3, 2 => 44 / 7
  | _, _ => 0

/-- Definitional expansion of `secondOrderGamma`. -/
lemma secondOrderGamma_def (m i : ℕ) :
    secondOrderGamma m i =
      match m, i with
      | 1, 0 => 5
      | 2, 0 => -2
      | 2, 1 => 6
      | 3, 0 => -2
      | 3, 1 => 3 / 14
      | 3, 2 => 44 / 7
      | _, _ => 0 := by
  unfold secondOrderGamma; rfl

/-- The three-stage matrix `secondOrderGamma` satisfies `IsSecondOrderCoeffs _ 3`. -/
theorem secondOrderGamma_isSecondOrder : IsSecondOrderCoeffs secondOrderGamma 3 := by
  have hS1 : orderStageRowSum secondOrderGamma 1 = 5 := by
    simp [orderStageRowSum, secondOrderGamma]
  have hS2 : orderStageRowSum secondOrderGamma 2 = 4 := by
    simp [orderStageRowSum, Finset.sum_range_succ, secondOrderGamma]
    norm_num
  have hS3 : orderStageRowSum secondOrderGamma 3 = 9 / 2 := by
    simp [orderStageRowSum, Finset.sum_range_succ, secondOrderGamma]
    norm_num
  have hb1_1 : orderBeta1 secondOrderGamma 1 = 1 / 5 := by
    rw [orderBeta1_succ, hS1]; simp
  have hb1_2 : orderBeta1 secondOrderGamma 2 = 11 / 20 := by
    rw [orderBeta1_succ, hS2, show Finset.Ico 1 2 = {1} by decide]
    simp [secondOrderGamma, hb1_1]; norm_num
  have hb1_3 : orderBeta1 secondOrderGamma 3 = 1 := by
    rw [orderBeta1_succ, hS3, show Finset.Ico 1 3 = {1, 2} by decide]
    rw [Finset.sum_pair (by decide)]
    simp [secondOrderGamma, hb1_1, hb1_2]; norm_num
  have hb2_1 : orderBeta2 secondOrderGamma 1 = 1 / 25 := by
    rw [orderBeta2_succ, hS1, hb1_1]; simp; norm_num
  have hb2_2 : orderBeta2 secondOrderGamma 2 = 79 / 400 := by
    rw [orderBeta2_succ, hS2, hb1_2, show Finset.Ico 1 2 = {1} by decide]
    simp [secondOrderGamma, hb2_1]; norm_num
  have hb2_3 : orderBeta2 secondOrderGamma 3 = 1 / 2 := by
    rw [orderBeta2_succ, hS3, hb1_3, show Finset.Ico 1 3 = {1, 2} by decide]
    rw [Finset.sum_pair (by decide)]
    simp [secondOrderGamma, hb2_1, hb2_2]; norm_num
  exact ⟨hb1_3, hb2_3⟩

/-- Six-stage third-order decimal coefficient matrix reported in single-precision form. -/
noncomputable def thirdOrderApproxGamma (m i : ℕ) : ℝ :=
  match m, i with
  | 1, 0 => 11.1666667
  | 2, 0 => -7.5
  | 2, 1 => 19.4285714
  | 3, 0 => -1.05
  | 3, 1 => -4.75
  | 3, 2 => 13.9761905
  | 4, 0 => 1.8
  | 4, 1 => 0.047619
  | 4, 2 => -7.8333333
  | 4, 3 => 13.8
  | 5, 0 => 6.2
  | 5, 1 => -7.1666667
  | 5, 2 => -1.3333333
  | 5, 3 => 1.625
  | 5, 4 => 11.5238095
  | 6, 0 => -2.8333333
  | 6, 1 => 4.6875
  | 6, 2 => 2.4577341
  | 6, 3 => -11.551686
  | 6, 4 => 6.6801207
  | 6, 5 => 11.9455237
  | _, _ => 0

private lemma sum_Ico_one_succ (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.Ico 1 (m + 1), f i = ∑ j ∈ Finset.range m, f (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih, Finset.sum_range_succ]

private lemma orderStageRowSum_thirdOrderApproxGamma :
    orderStageRowSum thirdOrderApproxGamma 1 = 111666667 / 10000000 ∧
    orderStageRowSum thirdOrderApproxGamma 2 = 119285714 / 10000000 ∧
    orderStageRowSum thirdOrderApproxGamma 3 = 81761905 / 10000000 ∧
    orderStageRowSum thirdOrderApproxGamma 4 = 78142857 / 10000000 ∧
    orderStageRowSum thirdOrderApproxGamma 5 = 108488095 / 10000000 ∧
    orderStageRowSum thirdOrderApproxGamma 6 = 113858592 / 10000000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp [orderStageRowSum, Finset.sum_range_succ, thirdOrderApproxGamma]
      norm_num

private lemma thirdOrderApproxGamma_beta_bounds :
    |orderBeta1 thirdOrderApproxGamma 6 - 1| < 10 ^ (-6 : ℤ) ∧
    |orderBeta2 thirdOrderApproxGamma 6 - 1 / 2| < 10 ^ (-6 : ℤ) ∧
    |orderBeta3 thirdOrderApproxGamma 6 - 1 / 6| < 10 ^ (-5 : ℤ) ∧
    |orderBeta4 thirdOrderApproxGamma 6 - 1 / 6| < 10 ^ (-5 : ℤ) := by
  obtain ⟨hS1, hS2, hS3, hS4, hS5, hS6⟩ := orderStageRowSum_thirdOrderApproxGamma
  have h1_1 : orderBeta1 thirdOrderApproxGamma 1 = 10000000 / 111666667 := by
    rw [orderBeta1_succ, sum_Ico_one_succ, hS1]; simp
  have h1_2 : orderBeta1 thirdOrderApproxGamma 2 =
      (1 + 194285714 / 10000000 * orderBeta1 thirdOrderApproxGamma 1) /
        (119285714 / 10000000) := by
    rw [orderBeta1_succ, sum_Ico_one_succ, hS2]
    simp [thirdOrderApproxGamma]; norm_num
  have h1_3 : orderBeta1 thirdOrderApproxGamma 3 =
      (1 + (-475 / 100) * orderBeta1 thirdOrderApproxGamma 1 +
        139761905 / 10000000 * orderBeta1 thirdOrderApproxGamma 2) /
        (81761905 / 10000000) := by
    rw [orderBeta1_succ, sum_Ico_one_succ, hS3]
    simp [Finset.sum_range_succ, thirdOrderApproxGamma]; ring
  have h1_4 : orderBeta1 thirdOrderApproxGamma 4 =
      (1 + 47619 / 1000000 * orderBeta1 thirdOrderApproxGamma 1 +
        (-78333333 / 10000000) * orderBeta1 thirdOrderApproxGamma 2 +
        (138 / 10) * orderBeta1 thirdOrderApproxGamma 3) /
        (78142857 / 10000000) := by
    rw [orderBeta1_succ, sum_Ico_one_succ, hS4]
    simp [Finset.sum_range_succ, thirdOrderApproxGamma]; ring
  have h1_5 : orderBeta1 thirdOrderApproxGamma 5 =
      (1 + (-71666667 / 10000000) * orderBeta1 thirdOrderApproxGamma 1 +
        (-13333333 / 10000000) * orderBeta1 thirdOrderApproxGamma 2 +
        (1625 / 1000) * orderBeta1 thirdOrderApproxGamma 3 +
        (115238095 / 10000000) * orderBeta1 thirdOrderApproxGamma 4) /
        (108488095 / 10000000) := by
    rw [orderBeta1_succ, sum_Ico_one_succ, hS5]
    simp [Finset.sum_range_succ, thirdOrderApproxGamma]; ring
  have h1_6 : orderBeta1 thirdOrderApproxGamma 6 =
      (1 + (46875 / 10000) * orderBeta1 thirdOrderApproxGamma 1 +
        (24577341 / 10000000) * orderBeta1 thirdOrderApproxGamma 2 +
        (-11551686 / 1000000) * orderBeta1 thirdOrderApproxGamma 3 +
        (66801207 / 10000000) * orderBeta1 thirdOrderApproxGamma 4 +
        (119455237 / 10000000) * orderBeta1 thirdOrderApproxGamma 5) /
        (113858592 / 10000000) := by
    rw [orderBeta1_succ, sum_Ico_one_succ, hS6]
    simp [Finset.sum_range_succ, thirdOrderApproxGamma]; ring
  have h2_1 : orderBeta2 thirdOrderApproxGamma 1 =
      orderBeta1 thirdOrderApproxGamma 1 / (111666667 / 10000000) := by
    rw [orderBeta2_succ, sum_Ico_one_succ, hS1]; simp
  have h2_2 : orderBeta2 thirdOrderApproxGamma 2 =
      (orderBeta1 thirdOrderApproxGamma 2 +
        (194285714 / 10000000) * orderBeta2 thirdOrderApproxGamma 1) /
        (119285714 / 10000000) := by
    rw [orderBeta2_succ, sum_Ico_one_succ, hS2]
    simp [thirdOrderApproxGamma]; norm_num
  have h2_3 : orderBeta2 thirdOrderApproxGamma 3 =
      (orderBeta1 thirdOrderApproxGamma 3 +
        (-475 / 100) * orderBeta2 thirdOrderApproxGamma 1 +
        (139761905 / 10000000) * orderBeta2 thirdOrderApproxGamma 2) /
        (81761905 / 10000000) := by
    rw [orderBeta2_succ, sum_Ico_one_succ, hS3]
    simp [Finset.sum_range_succ, thirdOrderApproxGamma]; ring
  have h2_4 : orderBeta2 thirdOrderApproxGamma 4 =
      (orderBeta1 thirdOrderApproxGamma 4 +
        (47619 / 1000000) * orderBeta2 thirdOrderApproxGamma 1 +
        (-78333333 / 10000000) * orderBeta2 thirdOrderApproxGamma 2 +
        (138 / 10) * orderBeta2 thirdOrderApproxGamma 3) /
        (78142857 / 10000000) := by
    rw [orderBeta2_succ, sum_Ico_one_succ, hS4]
    simp [Finset.sum_range_succ, thirdOrderApproxGamma]; ring
  have h2_5 : orderBeta2 thirdOrderApproxGamma 5 =
      (orderBeta1 thirdOrderApproxGamma 5 +
        (-71666667 / 10000000) * orderBeta2 thirdOrderApproxGamma 1 +
        (-13333333 / 10000000) * orderBeta2 thirdOrderApproxGamma 2 +
        (1625 / 1000) * orderBeta2 thirdOrderApproxGamma 3 +
        (115238095 / 10000000) * orderBeta2 thirdOrderApproxGamma 4) /
        (108488095 / 10000000) := by
    rw [orderBeta2_succ, sum_Ico_one_succ, hS5]
    simp [Finset.sum_range_succ, thirdOrderApproxGamma]; ring
  have h2_6 : orderBeta2 thirdOrderApproxGamma 6 =
      (orderBeta1 thirdOrderApproxGamma 6 +
        (46875 / 10000) * orderBeta2 thirdOrderApproxGamma 1 +
        (24577341 / 10000000) * orderBeta2 thirdOrderApproxGamma 2 +
        (-11551686 / 1000000) * orderBeta2 thirdOrderApproxGamma 3 +
        (66801207 / 10000000) * orderBeta2 thirdOrderApproxGamma 4 +
        (119455237 / 10000000) * orderBeta2 thirdOrderApproxGamma 5) /
        (113858592 / 10000000) := by
    rw [orderBeta2_succ, sum_Ico_one_succ, hS6]
    simp [Finset.sum_range_succ, thirdOrderApproxGamma]; ring
  have h3_1 : orderBeta3 thirdOrderApproxGamma 1 =
      orderBeta2 thirdOrderApproxGamma 1 / (111666667 / 10000000) := by
    rw [orderBeta3_succ, sum_Ico_one_succ, hS1]; simp
  have h3_2 : orderBeta3 thirdOrderApproxGamma 2 =
      (orderBeta2 thirdOrderApproxGamma 2 +
        (194285714 / 10000000) * orderBeta3 thirdOrderApproxGamma 1) /
        (119285714 / 10000000) := by
    rw [orderBeta3_succ, sum_Ico_one_succ, hS2]
    simp [thirdOrderApproxGamma]; norm_num
  have h3_3 : orderBeta3 thirdOrderApproxGamma 3 =
      (orderBeta2 thirdOrderApproxGamma 3 +
        (-475 / 100) * orderBeta3 thirdOrderApproxGamma 1 +
        (139761905 / 10000000) * orderBeta3 thirdOrderApproxGamma 2) /
        (81761905 / 10000000) := by
    rw [orderBeta3_succ, sum_Ico_one_succ, hS3]
    simp [Finset.sum_range_succ, thirdOrderApproxGamma]; ring
  have h3_4 : orderBeta3 thirdOrderApproxGamma 4 =
      (orderBeta2 thirdOrderApproxGamma 4 +
        (47619 / 1000000) * orderBeta3 thirdOrderApproxGamma 1 +
        (-78333333 / 10000000) * orderBeta3 thirdOrderApproxGamma 2 +
        (138 / 10) * orderBeta3 thirdOrderApproxGamma 3) /
        (78142857 / 10000000) := by
    rw [orderBeta3_succ, sum_Ico_one_succ, hS4]
    simp [Finset.sum_range_succ, thirdOrderApproxGamma]; ring
  have h3_5 : orderBeta3 thirdOrderApproxGamma 5 =
      (orderBeta2 thirdOrderApproxGamma 5 +
        (-71666667 / 10000000) * orderBeta3 thirdOrderApproxGamma 1 +
        (-13333333 / 10000000) * orderBeta3 thirdOrderApproxGamma 2 +
        (1625 / 1000) * orderBeta3 thirdOrderApproxGamma 3 +
        (115238095 / 10000000) * orderBeta3 thirdOrderApproxGamma 4) /
        (108488095 / 10000000) := by
    rw [orderBeta3_succ, sum_Ico_one_succ, hS5]
    simp [Finset.sum_range_succ, thirdOrderApproxGamma]; ring
  have h3_6 : orderBeta3 thirdOrderApproxGamma 6 =
      (orderBeta2 thirdOrderApproxGamma 6 +
        (46875 / 10000) * orderBeta3 thirdOrderApproxGamma 1 +
        (24577341 / 10000000) * orderBeta3 thirdOrderApproxGamma 2 +
        (-11551686 / 1000000) * orderBeta3 thirdOrderApproxGamma 3 +
        (66801207 / 10000000) * orderBeta3 thirdOrderApproxGamma 4 +
        (119455237 / 10000000) * orderBeta3 thirdOrderApproxGamma 5) /
        (113858592 / 10000000) := by
    rw [orderBeta3_succ, sum_Ico_one_succ, hS6]
    simp [Finset.sum_range_succ, thirdOrderApproxGamma]; ring
  have h4_1 : orderBeta4 thirdOrderApproxGamma 1 =
      (orderBeta1 thirdOrderApproxGamma 1 ^ 2 / 2) / (111666667 / 10000000) := by
    rw [orderBeta4_succ, sum_Ico_one_succ, hS1]; simp
  have h4_2 : orderBeta4 thirdOrderApproxGamma 2 =
      (orderBeta1 thirdOrderApproxGamma 2 ^ 2 / 2 +
        (194285714 / 10000000) * orderBeta4 thirdOrderApproxGamma 1) /
        (119285714 / 10000000) := by
    rw [orderBeta4_succ, sum_Ico_one_succ, hS2]
    simp [thirdOrderApproxGamma]; norm_num
  have h4_3 : orderBeta4 thirdOrderApproxGamma 3 =
      (orderBeta1 thirdOrderApproxGamma 3 ^ 2 / 2 +
        (-475 / 100) * orderBeta4 thirdOrderApproxGamma 1 +
        (139761905 / 10000000) * orderBeta4 thirdOrderApproxGamma 2) /
        (81761905 / 10000000) := by
    rw [orderBeta4_succ, sum_Ico_one_succ, hS3]
    simp [Finset.sum_range_succ, thirdOrderApproxGamma]; ring
  have h4_4 : orderBeta4 thirdOrderApproxGamma 4 =
      (orderBeta1 thirdOrderApproxGamma 4 ^ 2 / 2 +
        (47619 / 1000000) * orderBeta4 thirdOrderApproxGamma 1 +
        (-78333333 / 10000000) * orderBeta4 thirdOrderApproxGamma 2 +
        (138 / 10) * orderBeta4 thirdOrderApproxGamma 3) /
        (78142857 / 10000000) := by
    rw [orderBeta4_succ, sum_Ico_one_succ, hS4]
    simp [Finset.sum_range_succ, thirdOrderApproxGamma]; ring
  have h4_5 : orderBeta4 thirdOrderApproxGamma 5 =
      (orderBeta1 thirdOrderApproxGamma 5 ^ 2 / 2 +
        (-71666667 / 10000000) * orderBeta4 thirdOrderApproxGamma 1 +
        (-13333333 / 10000000) * orderBeta4 thirdOrderApproxGamma 2 +
        (1625 / 1000) * orderBeta4 thirdOrderApproxGamma 3 +
        (115238095 / 10000000) * orderBeta4 thirdOrderApproxGamma 4) /
        (108488095 / 10000000) := by
    rw [orderBeta4_succ, sum_Ico_one_succ, hS5]
    simp [Finset.sum_range_succ, thirdOrderApproxGamma]; ring
  have h4_6 : orderBeta4 thirdOrderApproxGamma 6 =
      (orderBeta1 thirdOrderApproxGamma 6 ^ 2 / 2 +
        (46875 / 10000) * orderBeta4 thirdOrderApproxGamma 1 +
        (24577341 / 10000000) * orderBeta4 thirdOrderApproxGamma 2 +
        (-11551686 / 1000000) * orderBeta4 thirdOrderApproxGamma 3 +
        (66801207 / 10000000) * orderBeta4 thirdOrderApproxGamma 4 +
        (119455237 / 10000000) * orderBeta4 thirdOrderApproxGamma 5) /
        (113858592 / 10000000) := by
    rw [orderBeta4_succ, sum_Ico_one_succ, hS6]
    simp [Finset.sum_range_succ, thirdOrderApproxGamma]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1_6, h1_5, h1_4, h1_3, h1_2, h1_1]; norm_num
  · rw [h2_6, h2_5, h2_4, h2_3, h2_2, h2_1, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1]; norm_num
  · rw [h3_6, h3_5, h3_4, h3_3, h3_2, h3_1,
      h2_6, h2_5, h2_4, h2_3, h2_2, h2_1,
      h1_6, h1_5, h1_4, h1_3, h1_2, h1_1]; norm_num
  · rw [h4_6, h4_5, h4_4, h4_3, h4_2, h4_1,
      h1_6, h1_5, h1_4, h1_3, h1_2, h1_1]; norm_num

/-- Verification that `β_{1,6}` for the six-stage decimal matrix is within `10⁻⁶` of `1`. -/
theorem thirdOrderApproxGamma_beta1_bound :
    |orderBeta1 thirdOrderApproxGamma 6 - 1| < 10 ^ (-6 : ℤ) :=
  thirdOrderApproxGamma_beta_bounds.1

/-- Verification that `β_{2,6}` for the six-stage decimal matrix is within `10⁻⁶` of `1/2`. -/
theorem thirdOrderApproxGamma_beta2_bound :
    |orderBeta2 thirdOrderApproxGamma 6 - 1 / 2| < 10 ^ (-6 : ℤ) :=
  thirdOrderApproxGamma_beta_bounds.2.1

/-- Verification that `β_{3,6}` for the six-stage decimal matrix is within `10⁻⁵` of `1/6`. -/
theorem thirdOrderApproxGamma_beta3_bound :
    |orderBeta3 thirdOrderApproxGamma 6 - 1 / 6| < 10 ^ (-5 : ℤ) :=
  thirdOrderApproxGamma_beta_bounds.2.2.1

/-- Verification that `β_{4,6}` for the six-stage decimal matrix is within `10⁻⁵` of `1/6`. -/
theorem thirdOrderApproxGamma_beta4_bound :
    |orderBeta4 thirdOrderApproxGamma 6 - 1 / 6| < 10 ^ (-5 : ℤ) :=
  thirdOrderApproxGamma_beta_bounds.2.2.2

end ConcreteOrderMatrices

end Papers.arxiv_2609_25489
