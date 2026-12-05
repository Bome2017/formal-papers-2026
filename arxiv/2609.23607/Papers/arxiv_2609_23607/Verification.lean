module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asma Recioui, Hacène Belbachir,
   Abdelhakim AitZai, "Circular s-choice parking functions: an exact closed formula via rotational
   symmetry", arXiv:2609.23607, https://arxiv.org/abs/2609.23607. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_23607/README.md.
-/

public import Papers.arxiv_2609_23607.RefinedEquidistribution

/-!
# Numerical Verification and Concrete Parking Witnesses

Formal verification of all nine parameter configurations in the numerical table of *Circular
$s$-choice parking functions: an exact closed formula via rotational symmetry* (`arXiv:2609.23607`),
the increment-class count erratum and repair for `(m, d, s) = (5, 1, 4)`, and concrete
intended-domain parking and clockwise-sweep examples, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_23607.rem_verif_row1` through `Papers.arxiv_2609_23607.rem_verif_row9`:
  exact counts of admissible tuples, empty-spot fibers, admissible increment matrices, and
  increment-class empty-spot fibers across all nine table rows.
* `Papers.arxiv_2609_23607.row9ConstOne`, `Papers.arxiv_2609_23607.row9ConstTwoOneOne`,
  `Papers.arxiv_2609_23607.rem_verif_row9_counterexample`,
  `Papers.arxiv_2609_23607.rem_verif_row9_repaired`: concrete counterexample and repaired
  increment-matrix count `256` for `(m, d, s) = (5, 1, 4)`.
* `Papers.arxiv_2609_23607.examplePref3`, `Papers.arxiv_2609_23607.parking_example_3_2_2_1`,
  `Papers.arxiv_2609_23607.examplePref4`, `Papers.arxiv_2609_23607.parking_sweep_4_3_2_1`:
  concrete non-vacuity and clockwise-sweep parking witnesses.

## Source correspondence

* Source preprint: `ARXIV_Papier3.tex` (`arXiv:2609.23607`),
  Section 4, Remark `\label{rem:verif}` (nine-row numerical verification
  table and `(5, 1, 4)` erratum), and Section 2
  parking rule with clockwise sweep.

## Formalization Notes

* For the parameter tuple `(m, d, s) = (5, 1, 4)` (`n = 4`), the table in `ARXIV_Papier3.tex`
  prints `1` in the increment-classes column (`\kappa`), whereas the exact count
  `((5 - 4 * 1 + 4 - 1).choose 3) ^ 4` is `256` (consistent with `32000 = 256 * 125` in the
  empty-spot fiber column). Formalized in `rem_verif_row9_counterexample` and
  `rem_verif_row9_repaired`.
-/

public section

namespace Papers.arxiv_2609_23607

open Combinatorics
open scoped Finset

/-! ### 1. Exhaustive table verification -/

section TableVerification

private theorem verif_row_counts (m d s : ℕ) [NeZero m] (hs : 1 ≤ s) (hd : 1 ≤ d)
    (hmsd : s * d ≤ m) {t c k f : ℕ}
    (ht : m * (m - s * d + s - 1).choose (s - 1) = t)
    (hc : m ^ (m - 1 - 1) * ((m - s * d + s - 1).choose (s - 1)) ^ (m - 1) = c)
    (hk : ((m - s * d + s - 1).choose (s - 1)) ^ (m - 1) = k)
    (hf : m ^ (m - 1 - 1) = f) :
    (circularGapTuples m s d).card = t ∧
    (∀ j : Fin m,
      ((circularPreferences m (m - 1) s d).filter fun A ↦ emptySpot hs A = j).card = c) ∧
    (circularIncrementMatrices m (m - 1) s d).card = k ∧
    (∀ κ ∈ circularIncrementMatrices m (m - 1) s d, ∀ j : Fin m,
      ((incrementClass m (m - 1) s d κ).filter fun A ↦ emptySpot hs A = j).card = f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_admissibleTuples_of_le hs hd hmsd, ht]
  · intro j
    rw [card_circularPreferences_emptySpot_eq hs hd hmsd rfl j, hc]
  · rw [card_circularIncrementMatrices_of_le hs hd hmsd, hk]
  · intro κ hκ j
    rw [card_incrementClass_emptySpot_eq hs hd rfl hκ j, hf]

/-- Verification of all four table counts for `(m, d, s) = (3, 1, 2)` and `n = 2`. -/
theorem rem_verif_row1 :
    (circularGapTuples 3 2 1).card = 6 ∧
    (∀ j : Fin 3,
      ((circularPreferences 3 2 2 1).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 2) A = j).card = 12) ∧
    (circularIncrementMatrices 3 2 2 1).card = 4 ∧
    (∀ κ ∈ circularIncrementMatrices 3 2 2 1, ∀ j : Fin 3,
      ((incrementClass 3 2 2 1 κ).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 2) A = j).card = 3) :=
  verif_row_counts 3 1 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Verification of all four table counts for `(m, d, s) = (4, 1, 2)` and `n = 3`. -/
theorem rem_verif_row2 :
    (circularGapTuples 4 2 1).card = 12 ∧
    (∀ j : Fin 4,
      ((circularPreferences 4 3 2 1).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 2) A = j).card = 432) ∧
    (circularIncrementMatrices 4 3 2 1).card = 27 ∧
    (∀ κ ∈ circularIncrementMatrices 4 3 2 1, ∀ j : Fin 4,
      ((incrementClass 4 3 2 1 κ).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 2) A = j).card = 16) :=
  verif_row_counts 4 1 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Verification of all four table counts for `(m, d, s) = (4, 2, 2)` and `n = 3`. -/
theorem rem_verif_row3 :
    (circularGapTuples 4 2 2).card = 4 ∧
    (∀ j : Fin 4,
      ((circularPreferences 4 3 2 2).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 2) A = j).card = 16) ∧
    (circularIncrementMatrices 4 3 2 2).card = 1 ∧
    (∀ κ ∈ circularIncrementMatrices 4 3 2 2, ∀ j : Fin 4,
      ((incrementClass 4 3 2 2 κ).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 2) A = j).card = 16) :=
  verif_row_counts 4 2 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Verification of all four table counts for `(m, d, s) = (5, 1, 2)` and `n = 4`. -/
theorem rem_verif_row4 :
    (circularGapTuples 5 2 1).card = 20 ∧
    (∀ j : Fin 5,
      ((circularPreferences 5 4 2 1).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 2) A = j).card = 32000) ∧
    (circularIncrementMatrices 5 4 2 1).card = 256 ∧
    (∀ κ ∈ circularIncrementMatrices 5 4 2 1, ∀ j : Fin 5,
      ((incrementClass 5 4 2 1 κ).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 2) A = j).card = 125) :=
  verif_row_counts 5 1 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Verification of all four table counts for `(m, d, s) = (5, 2, 2)` and `n = 4`. -/
theorem rem_verif_row5 :
    (circularGapTuples 5 2 2).card = 10 ∧
    (∀ j : Fin 5,
      ((circularPreferences 5 4 2 2).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 2) A = j).card = 2000) ∧
    (circularIncrementMatrices 5 4 2 2).card = 16 ∧
    (∀ κ ∈ circularIncrementMatrices 5 4 2 2, ∀ j : Fin 5,
      ((incrementClass 5 4 2 2 κ).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 2) A = j).card = 125) :=
  verif_row_counts 5 2 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Verification of all four table counts for `(m, d, s) = (4, 1, 3)` and `n = 3`. -/
theorem rem_verif_row6 :
    (circularGapTuples 4 3 1).card = 12 ∧
    (∀ j : Fin 4,
      ((circularPreferences 4 3 3 1).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 3) A = j).card = 432) ∧
    (circularIncrementMatrices 4 3 3 1).card = 27 ∧
    (∀ κ ∈ circularIncrementMatrices 4 3 3 1, ∀ j : Fin 4,
      ((incrementClass 4 3 3 1 κ).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 3) A = j).card = 16) :=
  verif_row_counts 4 1 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Verification of all four table counts for `(m, d, s) = (5, 1, 3)` and `n = 4`. -/
theorem rem_verif_row7 :
    (circularGapTuples 5 3 1).card = 30 ∧
    (∀ j : Fin 5,
      ((circularPreferences 5 4 3 1).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 3) A = j).card = 162000) ∧
    (circularIncrementMatrices 5 4 3 1).card = 1296 ∧
    (∀ κ ∈ circularIncrementMatrices 5 4 3 1, ∀ j : Fin 5,
      ((incrementClass 5 4 3 1 κ).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 3) A = j).card = 125) :=
  verif_row_counts 5 1 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Verification of all four table counts for `(m, d, s) = (6, 2, 3)` and `n = 5`. -/
theorem rem_verif_row8 :
    (circularGapTuples 6 3 2).card = 6 ∧
    (∀ j : Fin 6,
      ((circularPreferences 6 5 3 2).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 3) A = j).card = 1296) ∧
    (circularIncrementMatrices 6 5 3 2).card = 1 ∧
    (∀ κ ∈ circularIncrementMatrices 6 5 3 2, ∀ j : Fin 6,
      ((incrementClass 6 5 3 2 κ).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 3) A = j).card = 1296) :=
  verif_row_counts 6 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Verification of all four corrected table counts for `(m, d, s) = (5, 1, 4)` and `n = 4`. -/
theorem rem_verif_row9 :
    (circularGapTuples 5 4 1).card = 20 ∧
    (∀ j : Fin 5,
      ((circularPreferences 5 4 4 1).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 4) A = j).card = 32000) ∧
    (circularIncrementMatrices 5 4 4 1).card = 256 ∧
    (∀ κ ∈ circularIncrementMatrices 5 4 4 1, ∀ j : Fin 5,
      ((incrementClass 5 4 4 1 κ).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 4) A = j).card = 125) :=
  verif_row_counts 5 1 4 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

end TableVerification

/-! ### 2. Increment-count counterexample and repair for (5, 1, 4) -/

section Row9Erratum

/-- Constant increment matrix assigning `(1, 1, 1)` to each of the four cars for `m = 5, s = 4`. -/
def row9ConstOne : Fin 4 → Fin 3 → ℕ :=
  fun _ ↦ ![1, 1, 1]

/-- Definitional unfolding of `row9ConstOne`. -/
theorem row9ConstOne_def :
    row9ConstOne = fun _ : Fin 4 ↦ ![1, 1, 1] := by
  rfl

/-- Rowwise evaluation of `row9ConstOne`. -/
@[simp, grind =]
theorem row9ConstOne_apply (c : Fin 4) :
    row9ConstOne c = ![1, 1, 1] := by
  rfl

/-- Constant increment matrix assigning `(2, 1, 1)` to each of the four cars for `m = 5, s = 4`. -/
def row9ConstTwoOneOne : Fin 4 → Fin 3 → ℕ :=
  fun _ ↦ ![2, 1, 1]

/-- Definitional unfolding of `row9ConstTwoOneOne`. -/
theorem row9ConstTwoOneOne_def :
    row9ConstTwoOneOne = fun _ : Fin 4 ↦ ![2, 1, 1] := by
  rfl

/-- Rowwise evaluation of `row9ConstTwoOneOne`. -/
@[simp, grind =]
theorem row9ConstTwoOneOne_apply (c : Fin 4) :
    row9ConstTwoOneOne c = ![2, 1, 1] := by
  rfl

/-- `row9ConstOne` is an admissible increment matrix in `circularIncrementMatrices 5 4 4 1`. -/
theorem row9ConstOne_mem : row9ConstOne ∈ circularIncrementMatrices 5 4 4 1 := by
  rw [mem_circularIncrementMatrices_iff]
  constructor <;> decide

/-- `row9ConstTwoOneOne` lies in `circularIncrementMatrices 5 4 4 1`. -/
theorem row9ConstTwoOneOne_mem :
    row9ConstTwoOneOne ∈ circularIncrementMatrices 5 4 4 1 := by
  rw [mem_circularIncrementMatrices_iff]
  constructor <;> decide

/-- `row9ConstOne` and `row9ConstTwoOneOne` are distinct increment matrices. -/
theorem row9ConstOne_ne_row9ConstTwoOneOne :
    row9ConstOne ≠ row9ConstTwoOneOne := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00

/-- Counterexample showing that `circularIncrementMatrices 5 4 4 1` does not have cardinality `1`,
explicitly witnessing two distinct admissible increment matrices `row9ConstOne` and
`row9ConstTwoOneOne`. -/
theorem rem_verif_row9_counterexample :
    (circularIncrementMatrices 5 4 4 1).card ≠ 1 ∧
      row9ConstOne ∈ circularIncrementMatrices 5 4 4 1 ∧
      row9ConstTwoOneOne ∈ circularIncrementMatrices 5 4 4 1 ∧
      row9ConstOne ≠ row9ConstTwoOneOne := by
  have hgt : 1 < (circularIncrementMatrices 5 4 4 1).card :=
    Finset.one_lt_card.mpr
      ⟨row9ConstOne, row9ConstOne_mem, row9ConstTwoOneOne, row9ConstTwoOneOne_mem,
        row9ConstOne_ne_row9ConstTwoOneOne⟩
  exact ⟨Nat.ne_of_gt hgt, row9ConstOne_mem, row9ConstTwoOneOne_mem,
    row9ConstOne_ne_row9ConstTwoOneOne⟩

/-- Repaired exact cardinality of `circularIncrementMatrices 5 4 4 1`: equals `256`. -/
theorem rem_verif_row9_repaired :
    (circularIncrementMatrices 5 4 4 1).card = 256 :=
  rem_verif_row9.2.2.1

end Row9Erratum

/-! ### 3. Concrete parking and clockwise-sweep witnesses -/

section ConcreteExamples

/-- Concrete anchor vector `![0, 0]` for `m = 3, n = 2`. -/
def exampleAnchor3 : Fin 2 → Fin 3 :=
  ![0, 0]

/-- Definitional unfolding of `exampleAnchor3`. -/
theorem exampleAnchor3_def :
    exampleAnchor3 = ![0, 0] := by
  rfl

/-- Concrete admissible increment matrix `![ ![1], ![2] ]` for `m = 3, n = 2, s = 2, d = 1`. -/
def exampleInc3 : Fin 2 → Fin 1 → ℕ :=
  ![ ![1], ![2] ]

/-- Definitional unfolding of `exampleInc3`. -/
theorem exampleInc3_def :
    exampleInc3 = ![ ![1], ![2] ] := by
  rfl

/-- Concrete circular preference `![ ![0, 1], ![0, 2] ]` for `m = 3, n = 2, s = 2, d = 1`. -/
def examplePref3 : Fin 2 → Fin 2 → Fin 3 :=
  ![ ![0, 1], ![0, 2] ]

/-- Definitional unfolding of `examplePref3`. -/
theorem examplePref3_def :
    examplePref3 = ![ ![0, 1], ![0, 2] ] := by
  rfl

/-- `exampleInc3` belongs to `circularIncrementMatrices 3 2 2 1`. -/
theorem exampleInc3_mem : exampleInc3 ∈ circularIncrementMatrices 3 2 2 1 := by
  rw [mem_circularIncrementMatrices_iff]
  constructor <;> decide

/-- `examplePref3` arises from anchors `exampleAnchor3` and increments `exampleInc3`. -/
theorem examplePref3_eq_prefFromAnchors :
    examplePref3 = prefFromAnchors exampleAnchor3 exampleInc3 := by
  ext c i
  rw [examplePref3_def, prefFromAnchors_apply, exampleAnchor3_def, exampleInc3_def]
  revert c i
  decide

/-- `examplePref3` lies in `incrementClass 3 2 2 1 exampleInc3`. -/
theorem examplePref3_mem_incrementClass :
    examplePref3 ∈ incrementClass 3 2 2 1 exampleInc3 := by
  rw [mem_incrementClass_iff (by decide : 1 ≤ 1) exampleInc3_mem]
  exact ⟨exampleAnchor3, examplePref3_eq_prefFromAnchors⟩

/-- `examplePref3` is a valid circular preference in `circularPreferences 3 2 2 1`. -/
theorem examplePref3_mem_circularPreferences :
    examplePref3 ∈ circularPreferences 3 2 2 1 :=
  incrementClass_subset_circularPreferences 3 2 2 1 exampleInc3 examplePref3_mem_incrementClass

/-- After car `0` parks under `examplePref3`, the occupied spot set is `{0}`. -/
theorem examplePref3_occupiedAfter_one :
    occupiedAfter (by decide : 1 ≤ 2) examplePref3 1 (by decide) = {0} := by
  rw [occupiedAfter_succ, occupiedAfter_zero]
  have hex : ∃ i : Fin 2, examplePref3 ⟨0, by decide⟩ i ∉ (∅ : Finset (Fin 3)) :=
    ⟨0, Finset.notMem_empty _⟩
  obtain ⟨i₀, _, hprev, heq⟩ :=
    parkStep_eq_of_exists (by decide : 1 ≤ 2) ∅ (examplePref3 ⟨0, by decide⟩) hex
  have hi₀ : i₀ = 0 := by
    rcases i₀ with ⟨_ | _ | k, hk⟩
    · rfl
    · exact False.elim (Finset.notMem_empty _ (hprev 0 Nat.zero_lt_one))
    · omega
  have hval : examplePref3 ⟨0, by decide⟩ 0 = 0 := by
    rw [examplePref3_def]
    decide
  rw [heq, hi₀, hval]
  rfl

/-- After both cars park under `examplePref3`, the occupied set is `{2, 0}`. -/
theorem examplePref3_occupiedSet :
    occupiedSet (by decide : 1 ≤ 2) examplePref3 = {2, 0} := by
  rw [occupiedSet_def, occupiedAfter_succ, examplePref3_occupiedAfter_one]
  have hfree : examplePref3 ⟨1, by decide⟩ 1 ∉ ({0} : Finset (Fin 3)) := by
    rw [examplePref3_def]
    decide
  obtain ⟨i₀, hi₀_not, _, heq⟩ :=
    parkStep_eq_of_exists (by decide : 1 ≤ 2) {0} (examplePref3 ⟨1, by decide⟩) ⟨1, hfree⟩
  have hocc0 : examplePref3 ⟨1, by decide⟩ 0 ∈ ({0} : Finset (Fin 3)) := by
    rw [examplePref3_def]
    decide
  have hi₀ : i₀ = 1 := by
    rcases i₀ with ⟨_ | _ | k, hk⟩
    · exact False.elim (hi₀_not hocc0)
    · rfl
    · omega
  have hval : examplePref3 ⟨1, by decide⟩ 1 = 2 := by
    rw [examplePref3_def]
    decide
  rw [heq, hi₀, hval]

/-- For `examplePref3`, the unique empty spot left after both cars park is `1`. -/
theorem examplePref3_emptySpot :
    emptySpot (by decide : 1 ≤ 2) examplePref3 = 1 := by
  rw [emptySpot_eq_iff (by decide : 1 ≤ 2) examplePref3 rfl 1, examplePref3_occupiedSet]
  decide

/-- Bundled non-vacuity witness for `m = 3, n = 2, s = 2, d = 1`. -/
theorem parking_example_3_2_2_1 :
    examplePref3 ∈ circularPreferences 3 2 2 1 ∧
      examplePref3 ∈ incrementClass 3 2 2 1 exampleInc3 ∧
      occupiedSet (by decide : 1 ≤ 2) examplePref3 = {2, 0} ∧
      emptySpot (by decide : 1 ≤ 2) examplePref3 = 1 :=
  ⟨examplePref3_mem_circularPreferences, examplePref3_mem_incrementClass,
    examplePref3_occupiedSet, examplePref3_emptySpot⟩

/-- Concrete anchor vector `![0, 1, 1]` for `m = 4, n = 3`. -/
def exampleAnchor4 : Fin 3 → Fin 4 :=
  ![0, 1, 1]

/-- Definitional unfolding of `exampleAnchor4`. -/
theorem exampleAnchor4_def :
    exampleAnchor4 = ![0, 1, 1] := by
  rfl

/-- Concrete admissible increment matrix `![ ![1], ![1], ![3] ]` for
`m = 4, n = 3, s = 2, d = 1`. -/
def exampleInc4 : Fin 3 → Fin 1 → ℕ :=
  ![ ![1], ![1], ![3] ]

/-- Definitional unfolding of `exampleInc4`. -/
theorem exampleInc4_def :
    exampleInc4 = ![ ![1], ![1], ![3] ] := by
  rfl

/-- Concrete circular preference `![ ![0, 1], ![1, 2], ![1, 0] ]` for
`m = 4, n = 3, s = 2, d = 1`, where car `2` triggers a two-step clockwise sweep. -/
def examplePref4 : Fin 3 → Fin 2 → Fin 4 :=
  ![ ![0, 1], ![1, 2], ![1, 0] ]

/-- Definitional unfolding of `examplePref4`. -/
theorem examplePref4_def :
    examplePref4 = ![ ![0, 1], ![1, 2], ![1, 0] ] := by
  rfl

/-- `exampleInc4` belongs to `circularIncrementMatrices 4 3 2 1`. -/
theorem exampleInc4_mem : exampleInc4 ∈ circularIncrementMatrices 4 3 2 1 := by
  rw [mem_circularIncrementMatrices_iff]
  constructor <;> decide

/-- `examplePref4` arises from anchors `exampleAnchor4` and increments `exampleInc4`. -/
theorem examplePref4_eq_prefFromAnchors :
    examplePref4 = prefFromAnchors exampleAnchor4 exampleInc4 := by
  ext c i
  rw [examplePref4_def, prefFromAnchors_apply, exampleAnchor4_def, exampleInc4_def]
  revert c i
  decide

/-- `examplePref4` lies in `incrementClass 4 3 2 1 exampleInc4`. -/
theorem examplePref4_mem_incrementClass :
    examplePref4 ∈ incrementClass 4 3 2 1 exampleInc4 := by
  rw [mem_incrementClass_iff (by decide : 1 ≤ 1) exampleInc4_mem]
  exact ⟨exampleAnchor4, examplePref4_eq_prefFromAnchors⟩

/-- `examplePref4` is a valid circular preference in `circularPreferences 4 3 2 1`. -/
theorem examplePref4_mem_circularPreferences :
    examplePref4 ∈ circularPreferences 4 3 2 1 :=
  incrementClass_subset_circularPreferences 4 3 2 1 exampleInc4 examplePref4_mem_incrementClass

/-- After car `0` parks under `examplePref4`, the occupied spot set is `{0}`. -/
theorem examplePref4_occupiedAfter_one :
    occupiedAfter (by decide : 1 ≤ 2) examplePref4 1 (by decide) = {0} := by
  rw [occupiedAfter_succ, occupiedAfter_zero]
  have hex : ∃ i : Fin 2, examplePref4 ⟨0, by decide⟩ i ∉ (∅ : Finset (Fin 4)) :=
    ⟨0, Finset.notMem_empty _⟩
  obtain ⟨i₀, _, hprev, heq⟩ :=
    parkStep_eq_of_exists (by decide : 1 ≤ 2) ∅ (examplePref4 ⟨0, by decide⟩) hex
  have hi₀ : i₀ = 0 := by
    rcases i₀ with ⟨_ | _ | k, hk⟩
    · rfl
    · exact False.elim (Finset.notMem_empty _ (hprev 0 Nat.zero_lt_one))
    · omega
  have hval : examplePref4 ⟨0, by decide⟩ 0 = 0 := by
    rw [examplePref4_def]
    decide
  rw [heq, hi₀, hval]
  rfl

/-- After cars `0` and `1` park under `examplePref4`, the occupied spot set is `{1, 0}`. -/
theorem examplePref4_occupiedAfter_two :
    occupiedAfter (by decide : 1 ≤ 2) examplePref4 2 (by decide) = {1, 0} := by
  rw [occupiedAfter_succ, examplePref4_occupiedAfter_one]
  have hfree : examplePref4 ⟨1, by decide⟩ 0 ∉ ({0} : Finset (Fin 4)) := by
    rw [examplePref4_def]
    decide
  obtain ⟨i₀, _, hprev, heq⟩ :=
    parkStep_eq_of_exists (by decide : 1 ≤ 2) {0} (examplePref4 ⟨1, by decide⟩) ⟨0, hfree⟩
  have hi₀ : i₀ = 0 := by
    rcases i₀ with ⟨_ | _ | k, hk⟩
    · rfl
    · exact False.elim (hfree (hprev 0 Nat.zero_lt_one))
    · omega
  have hval : examplePref4 ⟨1, by decide⟩ 0 = 1 := by
    rw [examplePref4_def]
    decide
  rw [heq, hi₀, hval]

/-- When car `2` arrives under `examplePref4`, both of its choices (`1` and `0`) are already
occupied. -/
theorem examplePref4_car2_all_occupied :
    ∀ i : Fin 2,
      examplePref4 2 i ∈ occupiedAfter (by decide : 1 ≤ 2) examplePref4 2 (by decide) := by
  rw [examplePref4_occupiedAfter_two, examplePref4_def]
  decide

/-- Car `2` under `examplePref4` exercises the clockwise sweep from its last choice `0`,
skipping occupied spot `1` and parking at `2`. -/
theorem examplePref4_car2_sweep :
    parkStep (by decide : 1 ≤ 2)
        (occupiedAfter (by decide : 1 ≤ 2) examplePref4 2 (by decide)) (examplePref4 2) = 2 := by
  have hcard :
      (occupiedAfter (by decide : 1 ≤ 2) examplePref4 2 (by decide)).card < 4 := by
    rw [examplePref4_occupiedAfter_two]
    decide
  obtain ⟨k₀, hk₀_pos, hk₀_not, hk₀_prev, heq⟩ :=
    parkStep_eq_sweep (by decide : 1 ≤ 2)
      (occupiedAfter (by decide : 1 ≤ 2) examplePref4 2 (by decide))
      (examplePref4 2) hcard examplePref4_car2_all_occupied
  have hlast :
      examplePref4 2 ⟨2 - 1, Nat.sub_lt (by decide : 1 ≤ 2) Nat.zero_lt_one⟩ = 0 := by
    rw [examplePref4_def]
    decide
  rw [examplePref4_occupiedAfter_two, hlast] at hk₀_not hk₀_prev
  rw [hlast] at heq
  have hk₀ : k₀ = 2 := by
    rcases k₀ with ⟨_ | _ | _ | _ | k, hk⟩
    · simp at hk₀_pos
    · exact False.elim
        (hk₀_not (by change (0 + (1 : Fin 4)) ∈ ({1, 0} : Finset (Fin 4)); decide))
    · rfl
    · exact False.elim
        ((by decide : (0 + (2 : Fin 4)) ∉ ({1, 0} : Finset (Fin 4)))
          (hk₀_prev ⟨2, by decide⟩ (Fin.mk_lt_mk.mpr (by decide : 2 < 3))))
    · omega
  rw [heq, hk₀]
  decide

/-- After all three cars park under `examplePref4`, the occupied spot set is `{2, 1, 0}`. -/
theorem examplePref4_occupiedSet :
    occupiedSet (by decide : 1 ≤ 2) examplePref4 = {2, 1, 0} := by
  rw [occupiedSet_def, occupiedAfter_succ]
  change insert
      (parkStep (by decide : 1 ≤ 2)
        (occupiedAfter (by decide : 1 ≤ 2) examplePref4 2 (by decide)) (examplePref4 2))
      (occupiedAfter (by decide : 1 ≤ 2) examplePref4 2 (by decide)) = {2, 1, 0}
  rw [examplePref4_car2_sweep, examplePref4_occupiedAfter_two]

/-- For `examplePref4`, the unique empty spot left after all three cars park is `3`. -/
theorem examplePref4_emptySpot :
    emptySpot (by decide : 1 ≤ 2) examplePref4 = 3 := by
  rw [emptySpot_eq_iff (by decide : 1 ≤ 2) examplePref4 rfl 3, examplePref4_occupiedSet]
  decide

/-- Bundled clockwise-sweep witness for `m = 4, n = 3, s = 2, d = 1`. -/
theorem parking_sweep_4_3_2_1 :
    examplePref4 ∈ circularPreferences 4 3 2 1 ∧
      examplePref4 ∈ incrementClass 4 3 2 1 exampleInc4 ∧
      (∀ i : Fin 2,
        examplePref4 2 i ∈ occupiedAfter (by decide : 1 ≤ 2) examplePref4 2 (by decide)) ∧
      parkStep (by decide : 1 ≤ 2)
        (occupiedAfter (by decide : 1 ≤ 2) examplePref4 2 (by decide)) (examplePref4 2) = 2 ∧
      emptySpot (by decide : 1 ≤ 2) examplePref4 = 3 :=
  ⟨examplePref4_mem_circularPreferences, examplePref4_mem_incrementClass,
    examplePref4_car2_all_occupied, examplePref4_car2_sweep, examplePref4_emptySpot⟩

end ConcreteExamples

end Papers.arxiv_2609_23607
