module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yimeng Wang, "The weighted union-set
   conjecture is false", arXiv:2609.25101, https://arxiv.org/abs/2609.25101. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25101.Basic
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Admissible Set Weights, Coordinate Marginals, and Nested-Family Mixtures

This module formalizes admissible nonnegative set weights, normalized coordinate marginals, the
Weighted Union-Set Conjecture, its indicator-weight specialization to Frankl's Union-Closed Sets
Conjecture, and the reduction of admissible weights with small maximum coordinate marginal to chains
of nested union-closed set families with generation labelings, under standard Lean axioms
(`arXiv:2609.25101v1`, Sections 1 and 2).

## Main declarations

* **Admissible set weights and superlevel characterization**:
  `IsAdmissibleWeight`, `isAdmissibleWeight_def`, `isAdmissibleWeight_iff`,
  `IsAdmissibleWeight.nonneg`, `IsAdmissibleWeight.exists_ne_zero`,
  `IsAdmissibleWeight.exists_pos`, `IsAdmissibleWeight.map_empty`,
  `IsAdmissibleWeight.min_le_union`, `IsAdmissibleWeight.nonempty_ground`,
  `not_isAdmissibleWeight_of_isEmpty`, `min_le_union_iff_supClosed_superlevel`.
* **Indicator weights, total weight, coordinate marginals, and positive scalar invariance**:
  `indicatorWeight`, `indicatorWeight_def`, `indicatorWeight_apply`,
  `isAdmissibleWeight_indicatorWeight_iff`, `totalWeight`, `totalWeight_def`,
  `IsAdmissibleWeight.totalWeight_pos`, `totalWeight_indicatorWeight`,
  `weightCoordFreq`, `weightCoordFreq_def`,
  `IsAdmissibleWeight.weightCoordFreq_nonneg`,
  `IsAdmissibleWeight.weightCoordFreq_le_one`,
  `weightCoordFreq_eq_sum_of_totalWeight_eq_one`, `weightCoordFreq_indicatorWeight`,
  `maxWeightCoordFreq`, `maxWeightCoordFreq_def`,
  `IsAdmissibleWeight.weightCoordFreq_le_maxWeightCoordFreq`,
  `IsAdmissibleWeight.exists_eq_maxWeightCoordFreq`,
  `IsAdmissibleWeight.maxWeightCoordFreq_le_iff`,
  `IsAdmissibleWeight.maxWeightCoordFreq_lt_iff`,
  `IsAdmissibleWeight.maxWeightCoordFreq_pos`,
  `IsAdmissibleWeight.const_mul`, `totalWeight_const_mul`,
  `weightCoordFreq_const_mul`, `maxWeightCoordFreq_const_mul`.
* **Weighted Union-Set Conjecture and reduction to Frankl's Conjecture**:
  `HasWeightedUnionSetBound`, `hasWeightedUnionSetBound_def`,
  `hasWeightedUnionSetBound_iff`, `WeightedUnionSetConjecture`,
  `weightedUnionSetConjecture_def`, `weightedUnionSetConjecture_iff`,
  `HasWeightedUnionSetBound.mono`, `hasWeightedUnionSetBound_iff_fin`,
  `HasWeightedUnionSetBound.le_maxWeightCoordFreq`,
  `not_hasWeightedUnionSetBound_of_lt`,
  `not_weightedUnionSetConjecture_of_forall_pos_exists_lt`,
  `hasUnionClosedAbundance_of_hasWeightedUnionSetBound`,
  `franklUnionClosedConjecture_of_hasWeightedUnionSetBound_half`.
* **Mixture weights on nested union-closed families and generation-label bounds**:
  `nestedMixtureWeight`, `nestedMixtureWeight_def`,
  `nestedMixtureWeight_nonneg`, `isAdmissibleWeight_nestedMixtureWeight`,
  `totalWeight_nestedMixtureWeight`, `weightCoordFreq_nestedMixtureWeight`,
  `nestedMixtureWeight_admissible_and_total_and_freq`,
  `IsGenerationLabeling`, `isGenerationLabeling_def`,
  `isGenerationLabeling_iff`,
  `IsGenerationLabeling.coordFreq_eq_zero_of_lt`,
  `IsGenerationLabeling.coordFreq_le_of_gt`,
  `weightCoordFreq_nestedMixtureWeight_le_of_isGenerationLabeling`,
  `maxWeightCoordFreq_nestedMixtureWeight_le`.

## Source correspondence

`main.tex`:

* Section 1: `IsAdmissibleWeight`,
  `min_le_union_iff_supClosed_superlevel`, `indicatorWeight`,
  `isAdmissibleWeight_indicatorWeight_iff`, `totalWeight`,
  `weightCoordFreq`, `maxWeightCoordFreq`, `IsAdmissibleWeight.const_mul`,
  `weightCoordFreq_const_mul`, `maxWeightCoordFreq_const_mul`,
  `weightCoordFreq_indicatorWeight`.
* Section 1, Question 1.2 & : `HasWeightedUnionSetBound`,
  `WeightedUnionSetConjecture`, `hasWeightedUnionSetBound_iff_fin`,
  `HasWeightedUnionSetBound.le_maxWeightCoordFreq`,
  `hasUnionClosedAbundance_of_hasWeightedUnionSetBound`,
  `franklUnionClosedConjecture_of_hasWeightedUnionSetBound_half`.
* Section 2: `nestedMixtureWeight`,
  `isAdmissibleWeight_nestedMixtureWeight`, `totalWeight_nestedMixtureWeight`,
  `weightCoordFreq_nestedMixtureWeight`,
  `nestedMixtureWeight_admissible_and_total_and_freq`.
* Section 2 & Section 6: `IsGenerationLabeling`,
  `weightCoordFreq_nestedMixtureWeight_le_of_isGenerationLabeling`,
  `maxWeightCoordFreq_nestedMixtureWeight_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2609_25101

/-! ### 1. Admissible set weights, superlevel closure, and indicator weights -/

section AdmissibleWeight

/-- A real-valued weight `w : Finset V → ℝ` on finite subsets of `V` is *admissible* if it is
pointwise nonnegative, not identically zero, vanishes at `∅`, and satisfies
`min (w A) (w B) ≤ w (A ∪ B)` for all `A, B : Finset V`. -/
def IsAdmissibleWeight {V : Type*} [DecidableEq V] (w : Finset V → ℝ) : Prop :=
  (∀ A, 0 ≤ w A) ∧ (∃ A, w A ≠ 0) ∧ w ∅ = 0 ∧ ∀ A B, min (w A) (w B) ≤ w (A ∪ B)

/-- Definitional unfolding of `IsAdmissibleWeight`. -/
theorem isAdmissibleWeight_def {V : Type*} [DecidableEq V] (w : Finset V → ℝ) :
    IsAdmissibleWeight w =
      ((∀ A, 0 ≤ w A) ∧ (∃ A, w A ≠ 0) ∧ w ∅ = 0 ∧ ∀ A B, min (w A) (w B) ≤ w (A ∪ B)) := rfl

/-- Logical characterization of `IsAdmissibleWeight`. -/
@[grind =]
theorem isAdmissibleWeight_iff {V : Type*} [DecidableEq V] {w : Finset V → ℝ} :
    IsAdmissibleWeight w ↔
      (∀ A, 0 ≤ w A) ∧ (∃ A, w A ≠ 0) ∧ w ∅ = 0 ∧ ∀ A B, min (w A) (w B) ≤ w (A ∪ B) :=
  Iff.rfl

/-- An admissible weight is pointwise nonnegative. -/
theorem IsAdmissibleWeight.nonneg {V : Type*} [DecidableEq V] {w : Finset V → ℝ}
    (hw : IsAdmissibleWeight w) (A : Finset V) : 0 ≤ w A := hw.1 A

/-- An admissible weight takes a nonzero value at some finite subset `A`. -/
theorem IsAdmissibleWeight.exists_ne_zero {V : Type*} [DecidableEq V]
    {w : Finset V → ℝ} (hw : IsAdmissibleWeight w) : ∃ A, w A ≠ 0 := hw.2.1

/-- An admissible weight takes a strictly positive value at some finite subset `A`. -/
theorem IsAdmissibleWeight.exists_pos {V : Type*} [DecidableEq V] {w : Finset V → ℝ}
    (hw : IsAdmissibleWeight w) : ∃ A, 0 < w A := by
  obtain ⟨A, hA⟩ := hw.exists_ne_zero
  exact ⟨A, lt_of_le_of_ne (hw.nonneg A) hA.symm⟩

/-- An admissible weight vanishes on the empty set `∅`. -/
theorem IsAdmissibleWeight.map_empty {V : Type*} [DecidableEq V] {w : Finset V → ℝ}
    (hw : IsAdmissibleWeight w) : w ∅ = 0 := hw.2.2.1

/-- Under an admissible weight, the weight of a binary union is at least the minimum of the two
input weights. -/
theorem IsAdmissibleWeight.min_le_union {V : Type*} [DecidableEq V]
    {w : Finset V → ℝ} (hw : IsAdmissibleWeight w) (A B : Finset V) :
    min (w A) (w B) ≤ w (A ∪ B) := hw.2.2.2 A B

/-- Any ground type `V` admitting an admissible weight is nonempty. -/
theorem IsAdmissibleWeight.nonempty_ground {V : Type*} [DecidableEq V]
    {w : Finset V → ℝ} (hw : IsAdmissibleWeight w) : Nonempty V := by
  obtain ⟨A, hA⟩ := hw.exists_ne_zero
  have hAne : A.Nonempty := nonempty_iff_ne_empty.mpr fun hEq ↦ hA (hEq ▸ hw.map_empty)
  obtain ⟨x, -⟩ := hAne
  exact ⟨x⟩

/-- No weight on an empty ground type `V` is admissible. -/
theorem not_isAdmissibleWeight_of_isEmpty {V : Type*} [DecidableEq V] [IsEmpty V]
    (w : Finset V → ℝ) : ¬ IsAdmissibleWeight w := fun hw ↦ by
  obtain ⟨v⟩ := hw.nonempty_ground
  exact isEmptyElim v

/-- Superlevel characterization of the minimum-union inequality: for a pointwise nonnegative
weight `w : Finset V → ℝ`, `min (w A) (w B) ≤ w (A ∪ B)` holds for all `A, B` if and only if
every positive superlevel set `{A | t ≤ w A}` (`0 < t`) is closed under binary union. -/
theorem min_le_union_iff_supClosed_superlevel {V : Type*} [DecidableEq V] {w : Finset V → ℝ}
    (hnonneg : ∀ A, 0 ≤ w A) :
    (∀ A B, min (w A) (w B) ≤ w (A ∪ B)) ↔
      ∀ t : ℝ, 0 < t → SupClosed {A : Finset V | t ≤ w A} := by
  refine ⟨fun hmin t _ A hA B hB ↦ (le_min hA hB).trans (hmin A B), fun hsup A B ↦ ?_⟩
  set t := min (w A) (w B)
  have ht_nonneg : 0 ≤ t := le_min (hnonneg A) (hnonneg B)
  rcases eq_or_lt_of_le ht_nonneg with hzero | hpos
  · rw [← hzero]
    exact hnonneg (A ∪ B)
  · exact hsup t hpos (min_le_left (w A) (w B)) (min_le_right (w A) (w B))

/-- The `{0, 1}`-valued *indicator weight* `1_ℱ` of a set family `ℱ : Finset (Finset V)`. -/
def indicatorWeight {V : Type*} [DecidableEq V] (ℱ : Finset (Finset V)) (A : Finset V) : ℝ :=
  if A ∈ ℱ then 1 else 0

/-- Definitional unfolding of `indicatorWeight`. -/
theorem indicatorWeight_def {V : Type*} [DecidableEq V] (ℱ : Finset (Finset V)) :
    indicatorWeight ℱ = fun A ↦ if A ∈ ℱ then 1 else 0 := rfl

@[simp, grind =]
theorem indicatorWeight_apply {V : Type*} [DecidableEq V] (ℱ : Finset (Finset V))
    (A : Finset V) : indicatorWeight ℱ A = if A ∈ ℱ then 1 else 0 := rfl

/-- The indicator weight `indicatorWeight ℱ` is admissible if and only if `ℱ` is nonempty,
empty-free (`∅ ∉ ℱ`), and union-closed (`SupClosed ↑ℱ`). -/
theorem isAdmissibleWeight_indicatorWeight_iff {V : Type*} [DecidableEq V]
    {ℱ : Finset (Finset V)} :
    IsAdmissibleWeight (indicatorWeight ℱ) ↔
      ℱ.Nonempty ∧ ∅ ∉ ℱ ∧ SupClosed (ℱ : Set (Finset V)) := by
  refine ⟨fun hw ↦ ?_, fun ⟨hne, hempty, huc⟩ ↦ ?_⟩
  · refine ⟨?_, ?_, supClosed_coe_iff.mpr fun A hA B hB ↦ ?_⟩
    · obtain ⟨A, hA⟩ := hw.exists_ne_zero
      by_contra hnot
      rw [not_nonempty_iff_eq_empty] at hnot
      subst hnot
      simp at hA
    · intro h0
      have hm := hw.map_empty
      simp [h0] at hm
    · have hle := hw.min_le_union A B
      by_contra hAB
      simp only [indicatorWeight_apply, hA, hB, hAB, ↓reduceIte, min_self] at hle
      linarith
  · refine ⟨fun A ↦ by by_cases hA : A ∈ ℱ <;> simp [hA], ?_, by simp [hempty], fun A B ↦ ?_⟩
    · obtain ⟨A, hA⟩ := hne
      exact ⟨A, by simp [hA]⟩
    · by_cases hA : A ∈ ℱ
      · by_cases hB : B ∈ ℱ
        · have hAB : A ∪ B ∈ ℱ := supClosed_coe_iff.mp huc hA hB
          simp [hA, hB, hAB]
        · by_cases hAB : A ∪ B ∈ ℱ <;> simp [hA, hB, hAB]
      · by_cases hB : B ∈ ℱ <;> by_cases hAB : A ∪ B ∈ ℱ <;> simp [hA, hB, hAB]

end AdmissibleWeight

/-! ### 2. Total weight, coordinate marginals, maximum marginal, and positive scaling -/

section WeightMarginals

/-- The *total weight* `∑ A : Finset V, w A` of `w : Finset V → ℝ` over all subsets of `V`. -/
def totalWeight {V : Type*} [Fintype V] (w : Finset V → ℝ) : ℝ :=
  ∑ A : Finset V, w A

/-- Definitional unfolding of `totalWeight`. -/
theorem totalWeight_def {V : Type*} [Fintype V] (w : Finset V → ℝ) :
    totalWeight w = ∑ A : Finset V, w A := rfl

/-- Every admissible weight has strictly positive total weight. -/
theorem IsAdmissibleWeight.totalWeight_pos {V : Type*} [Fintype V] [DecidableEq V]
    {w : Finset V → ℝ} (hw : IsAdmissibleWeight w) : 0 < totalWeight w := by
  obtain ⟨A, hA⟩ := hw.exists_pos
  rw [totalWeight_def]
  exact sum_pos' (fun B _ ↦ hw.nonneg B) ⟨A, mem_univ A, hA⟩

/-- The total weight of `indicatorWeight ℱ` equals `#ℱ`. -/
@[simp]
theorem totalWeight_indicatorWeight {V : Type*} [Fintype V] [DecidableEq V]
    (ℱ : Finset (Finset V)) : totalWeight (indicatorWeight ℱ) = (#ℱ : ℝ) := by
  rw [totalWeight_def]
  simp only [indicatorWeight_apply, sum_boole, filter_mem_eq_inter, univ_inter]

/-- The *normalized weighted coordinate marginal* `p_x(w) = (∑_{A ∋ x} w A) / totalWeight w` of a
coordinate `x : V` under `w : Finset V → ℝ`. -/
noncomputable def weightCoordFreq {V : Type*} [Fintype V] [DecidableEq V]
    (w : Finset V → ℝ) (x : V) : ℝ :=
  (∑ A : Finset V with x ∈ A, w A) / totalWeight w

/-- Definitional unfolding of `weightCoordFreq`. -/
theorem weightCoordFreq_def {V : Type*} [Fintype V] [DecidableEq V]
    (w : Finset V → ℝ) (x : V) :
    weightCoordFreq w x = (∑ A : Finset V with x ∈ A, w A) / totalWeight w := rfl

/-- Under an admissible weight, every normalized coordinate marginal is nonnegative. -/
theorem IsAdmissibleWeight.weightCoordFreq_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {w : Finset V → ℝ} (hw : IsAdmissibleWeight w) (x : V) : 0 ≤ weightCoordFreq w x := by
  rw [weightCoordFreq_def]
  exact div_nonneg (sum_nonneg fun A _ ↦ hw.nonneg A) hw.totalWeight_pos.le

/-- Under an admissible weight, every normalized coordinate marginal is at most `1`. -/
theorem IsAdmissibleWeight.weightCoordFreq_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {w : Finset V → ℝ} (hw : IsAdmissibleWeight w) (x : V) : weightCoordFreq w x ≤ 1 := by
  rw [weightCoordFreq_def]
  refine div_le_one_of_le₀ ?_ hw.totalWeight_pos.le
  rw [totalWeight_def]
  exact sum_le_univ_sum_of_nonneg hw.nonneg

/-- When `totalWeight w = 1`, `weightCoordFreq w x` equals the unnormalized slice sum
`∑ A : Finset V with x ∈ A, w A`. -/
theorem weightCoordFreq_eq_sum_of_totalWeight_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {w : Finset V → ℝ} (htot : totalWeight w = 1) (x : V) :
    weightCoordFreq w x = ∑ A : Finset V with x ∈ A, w A := by
  rw [weightCoordFreq_def, htot, div_one]

/-- For a nonempty set family `ℱ`, the weighted coordinate marginal of `indicatorWeight ℱ` at `x`
agrees with `coordFreq ℱ x`. -/
theorem weightCoordFreq_indicatorWeight {V : Type*} [Fintype V] [DecidableEq V]
    {ℱ : Finset (Finset V)} (hℱ : ℱ.Nonempty) (x : V) :
    weightCoordFreq (indicatorWeight ℱ) x = coordFreq ℱ x := by
  have hne : (#ℱ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hℱ).ne'
  rw [weightCoordFreq_def, totalWeight_indicatorWeight, coordFreq_def, div_eq_div_iff hne hne]
  congr 1
  have hfilter : ((univ.filter (x ∈ ·)).filter (· ∈ ℱ)) = coordSlice ℱ x := by
    ext A
    simp [mem_coordSlice, and_comm]
  simp only [indicatorWeight_apply, sum_boole, hfilter]

/-- The *maximum normalized weighted coordinate marginal* `δ(w) = max_{x ∈ V} p_x(w)` of
`w : Finset V → ℝ` (equal to `0` if `V` is empty). -/
noncomputable def maxWeightCoordFreq {V : Type*} [Fintype V] [DecidableEq V]
    (w : Finset V → ℝ) : ℝ :=
  if h : (univ : Finset V).Nonempty then univ.sup' h (weightCoordFreq w) else 0

/-- Definitional unfolding of `maxWeightCoordFreq`. -/
theorem maxWeightCoordFreq_def {V : Type*} [Fintype V] [DecidableEq V] (w : Finset V → ℝ) :
    maxWeightCoordFreq w =
      if h : (univ : Finset V).Nonempty then univ.sup' h (weightCoordFreq w) else 0 := rfl

private lemma IsAdmissibleWeight.univ_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {w : Finset V → ℝ} (hw : IsAdmissibleWeight w) : (univ : Finset V).Nonempty := by
  have := hw.nonempty_ground
  exact Finset.univ_nonempty

/-- Under an admissible weight `w`, every coordinate marginal is bounded above by
`maxWeightCoordFreq w`. -/
theorem IsAdmissibleWeight.weightCoordFreq_le_maxWeightCoordFreq {V : Type*} [Fintype V]
    [DecidableEq V] {w : Finset V → ℝ} (hw : IsAdmissibleWeight w) (x : V) :
    weightCoordFreq w x ≤ maxWeightCoordFreq w := by
  rw [maxWeightCoordFreq_def]
  simp only [hw.univ_nonempty, ↓reduceDIte]
  exact le_sup' (weightCoordFreq w) (mem_univ x)

/-- Under an admissible weight `w`, some coordinate `x : V` attains `maxWeightCoordFreq w`. -/
theorem IsAdmissibleWeight.exists_eq_maxWeightCoordFreq {V : Type*} [Fintype V] [DecidableEq V]
    {w : Finset V → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ x : V, weightCoordFreq w x = maxWeightCoordFreq w := by
  rw [maxWeightCoordFreq_def]
  simp only [hw.univ_nonempty, ↓reduceDIte]
  obtain ⟨x, -, hx⟩ := exists_mem_eq_sup' hw.univ_nonempty (weightCoordFreq w)
  exact ⟨x, hx.symm⟩

/-- Upper-bound characterization of `maxWeightCoordFreq w` for an admissible weight `w`. -/
theorem IsAdmissibleWeight.maxWeightCoordFreq_le_iff {V : Type*} [Fintype V] [DecidableEq V]
    {w : Finset V → ℝ} (hw : IsAdmissibleWeight w) {B : ℝ} :
    maxWeightCoordFreq w ≤ B ↔ ∀ x : V, weightCoordFreq w x ≤ B := by
  rw [maxWeightCoordFreq_def]
  simp only [hw.univ_nonempty, ↓reduceDIte, sup'_le_iff]
  exact ⟨fun h x ↦ h x (mem_univ x), fun h x _ ↦ h x⟩

/-- Strict upper-bound characterization of `maxWeightCoordFreq w` for an admissible weight `w`. -/
theorem IsAdmissibleWeight.maxWeightCoordFreq_lt_iff {V : Type*} [Fintype V] [DecidableEq V]
    {w : Finset V → ℝ} (hw : IsAdmissibleWeight w) {B : ℝ} :
    maxWeightCoordFreq w < B ↔ ∀ x : V, weightCoordFreq w x < B := by
  rw [maxWeightCoordFreq_def]
  simp only [hw.univ_nonempty, ↓reduceDIte, sup'_lt_iff]
  exact ⟨fun h x ↦ h x (mem_univ x), fun h x _ ↦ h x⟩

/-- Every admissible weight `w` has strictly positive maximum coordinate marginal
`0 < maxWeightCoordFreq w`. -/
theorem IsAdmissibleWeight.maxWeightCoordFreq_pos {V : Type*} [Fintype V] [DecidableEq V]
    {w : Finset V → ℝ} (hw : IsAdmissibleWeight w) : 0 < maxWeightCoordFreq w := by
  obtain ⟨A, hA⟩ := hw.exists_pos
  have hAne : A.Nonempty := nonempty_iff_ne_empty.mpr fun hEq ↦ hA.ne' (hEq ▸ hw.map_empty)
  obtain ⟨x, hxA⟩ := hAne
  have hnum_pos : 0 < ∑ B : Finset V with x ∈ B, w B := by
    refine lt_of_lt_of_le hA ?_
    exact single_le_sum (fun B _ ↦ hw.nonneg B) (mem_filter.mpr ⟨mem_univ A, hxA⟩)
  have hfreq_pos : 0 < weightCoordFreq w x := by
    rw [weightCoordFreq_def]
    exact div_pos hnum_pos hw.totalWeight_pos
  exact hfreq_pos.trans_le (hw.weightCoordFreq_le_maxWeightCoordFreq x)

/-- Admissibility of a weight is preserved under multiplication by a strictly positive constant. -/
theorem IsAdmissibleWeight.const_mul {V : Type*} [DecidableEq V]
    {w : Finset V → ℝ} (hw : IsAdmissibleWeight w) {c : ℝ} (hc : 0 < c) :
    IsAdmissibleWeight (fun A ↦ c * w A) := by
  refine ⟨fun A ↦ mul_nonneg hc.le (hw.nonneg A), ?_, ?_, fun A B ↦ ?_⟩
  · obtain ⟨A, hA⟩ := hw.exists_ne_zero
    exact ⟨A, mul_ne_zero hc.ne' hA⟩
  · dsimp only
    rw [hw.map_empty, mul_zero]
  · rw [← mul_min_of_nonneg (w A) (w B) hc.le]
    exact mul_le_mul_of_nonneg_left (hw.min_le_union A B) hc.le

/-- Total weight scales linearly under scalar multiplication. -/
theorem totalWeight_const_mul {V : Type*} [Fintype V] (c : ℝ) (w : Finset V → ℝ) :
    totalWeight (fun A ↦ c * w A) = c * totalWeight w := by
  rw [totalWeight_def, totalWeight_def, mul_sum]

/-- Normalized coordinate marginals are invariant under multiplication by a strictly positive
scalar `0 < c`. -/
theorem weightCoordFreq_const_mul {V : Type*} [Fintype V] [DecidableEq V]
    {c : ℝ} (hc : 0 < c) (w : Finset V → ℝ) (x : V) :
    weightCoordFreq (fun A ↦ c * w A) x = weightCoordFreq w x := by
  rw [weightCoordFreq_def, weightCoordFreq_def, totalWeight_const_mul, ← mul_sum,
    mul_div_mul_left _ _ hc.ne']

/-- Maximum normalized coordinate marginal is invariant under multiplication by a strictly positive
scalar `0 < c`. -/
theorem maxWeightCoordFreq_const_mul {V : Type*} [Fintype V] [DecidableEq V]
    {c : ℝ} (hc : 0 < c) (w : Finset V → ℝ) :
    maxWeightCoordFreq (fun A ↦ c * w A) = maxWeightCoordFreq w := by
  have heq : weightCoordFreq (fun A ↦ c * w A) = weightCoordFreq w :=
    funext (weightCoordFreq_const_mul hc w)
  rw [maxWeightCoordFreq_def, maxWeightCoordFreq_def, heq]

end WeightMarginals

/-! ### 3. Weighted Union-Set Conjecture and reduction to Frankl's Conjecture -/

section WeightedUnionSetConjecture

private def mapWeight {α β : Type*} (e : α ≃ β) (w : Finset α → ℝ) (B : Finset β) : ℝ :=
  w (B.map e.symm.toEmbedding)

private lemma map_symm_map {α β : Type*} (e : α ≃ β) (A : Finset α) :
    (A.map e.toEmbedding).map e.symm.toEmbedding = A := by
  ext x
  simp

private lemma map_map_symm {α β : Type*} (e : α ≃ β) (B : Finset β) :
    (B.map e.symm.toEmbedding).map e.toEmbedding = B := by
  ext y
  simp

private def finsetEquiv {α β : Type*} (e : α ≃ β) : Finset α ≃ Finset β where
  toFun A := A.map e.toEmbedding
  invFun B := B.map e.symm.toEmbedding
  left_inv := map_symm_map e
  right_inv := map_map_symm e

private lemma isAdmissibleWeight_mapWeight {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {w : Finset α → ℝ} (hw : IsAdmissibleWeight w) :
    IsAdmissibleWeight (mapWeight e w) := by
  refine ⟨fun B ↦ hw.nonneg _, ?_, ?_, fun B₁ B₂ ↦ ?_⟩
  · obtain ⟨A, hA⟩ := hw.exists_ne_zero
    exact ⟨A.map e.toEmbedding, by simpa [mapWeight, map_symm_map] using hA⟩
  · simpa [mapWeight] using hw.map_empty
  · simpa [mapWeight, map_union] using hw.min_le_union (B₁.map e.symm.toEmbedding)
      (B₂.map e.symm.toEmbedding)

private lemma totalWeight_mapWeight {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (w : Finset α → ℝ) :
    totalWeight (mapWeight e w) = totalWeight w := by
  rw [totalWeight_def, totalWeight_def]
  exact Fintype.sum_equiv (finsetEquiv e).symm (mapWeight e w) w fun B ↦ rfl

private lemma weightCoordFreq_mapWeight {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (w : Finset α → ℝ) (x : α) :
    weightCoordFreq (mapWeight e w) (e x) = weightCoordFreq w x := by
  rw [weightCoordFreq_def, weightCoordFreq_def, totalWeight_mapWeight]
  congr 1
  refine sum_bij (fun B _ ↦ B.map e.symm.toEmbedding) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro B hB
    rw [mem_filter] at hB ⊢
    refine ⟨mem_univ _, ?_⟩
    have hx : e.symm.toEmbedding (e x) = x := e.symm_apply_apply x
    rw [← hx]
    exact (mem_map' e.symm.toEmbedding).mpr hB.2
  · intro B₁ _ B₂ _ hEq
    exact (finsetEquiv e).symm.injective hEq
  · intro A hA
    rw [mem_filter] at hA
    refine ⟨A.map e.toEmbedding, mem_filter.mpr ⟨mem_univ _, ?_⟩, map_symm_map e A⟩
    exact (mem_map' e.toEmbedding).mpr hA.2

private lemma maxWeightCoordFreq_mapWeight {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) {w : Finset α → ℝ} (hw : IsAdmissibleWeight w) :
    maxWeightCoordFreq (mapWeight e w) = maxWeightCoordFreq w := by
  have hw' := isAdmissibleWeight_mapWeight e hw
  refine le_antisymm ?_ ?_
  · rw [hw'.maxWeightCoordFreq_le_iff]
    intro y
    have hy : y = e (e.symm y) := (e.apply_symm_apply y).symm
    rw [hy, weightCoordFreq_mapWeight]
    exact hw.weightCoordFreq_le_maxWeightCoordFreq (e.symm y)
  · rw [hw.maxWeightCoordFreq_le_iff]
    intro x
    rw [← weightCoordFreq_mapWeight e w x]
    exact hw'.weightCoordFreq_le_maxWeightCoordFreq (e x)

/-- **Parameterized Weighted Union-Set Bound** at `c : ℝ`: every admissible weight `w` on a finite
ground type `V : Type` satisfies `c ≤ maxWeightCoordFreq w`. -/
def HasWeightedUnionSetBound (c : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : Finset V → ℝ),
    IsAdmissibleWeight w → c ≤ maxWeightCoordFreq w

/-- Definitional unfolding of `HasWeightedUnionSetBound`. -/
theorem hasWeightedUnionSetBound_def (c : ℝ) :
    HasWeightedUnionSetBound c =
      (∀ (V : Type) [Fintype V] [DecidableEq V] (w : Finset V → ℝ),
        IsAdmissibleWeight w → c ≤ maxWeightCoordFreq w) := rfl

/-- Characterization of `HasWeightedUnionSetBound`. -/
theorem hasWeightedUnionSetBound_iff {c : ℝ} :
    HasWeightedUnionSetBound c ↔
      ∀ (V : Type) [Fintype V] [DecidableEq V] (w : Finset V → ℝ),
        IsAdmissibleWeight w → c ≤ maxWeightCoordFreq w := Iff.rfl

/-- **Weighted Union-Set Conjecture**: there exists an absolute constant `c > 0` such that
`HasWeightedUnionSetBound c` holds across all finite ground sets and admissible weights. -/
def WeightedUnionSetConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ HasWeightedUnionSetBound c

/-- Definitional unfolding of `WeightedUnionSetConjecture`. -/
theorem weightedUnionSetConjecture_def :
    WeightedUnionSetConjecture = (∃ c : ℝ, 0 < c ∧ HasWeightedUnionSetBound c) := rfl

/-- Characterization of `WeightedUnionSetConjecture`. -/
theorem weightedUnionSetConjecture_iff :
    WeightedUnionSetConjecture ↔ ∃ c : ℝ, 0 < c ∧ HasWeightedUnionSetBound c := Iff.rfl

/-- Downward monotonicity of `HasWeightedUnionSetBound` in the lower-bound constant `c`. -/
theorem HasWeightedUnionSetBound.mono {c₁ c₂ : ℝ} (hle : c₁ ≤ c₂)
    (h : HasWeightedUnionSetBound c₂) : HasWeightedUnionSetBound c₁ :=
  fun V _ _ w hw ↦ hle.trans (h V w hw)

/-- Equivalence between `HasWeightedUnionSetBound c` over all `V : Type` and over canonical finite
ground sets `Fin n` (`n : ℕ`). -/
theorem hasWeightedUnionSetBound_iff_fin {c : ℝ} :
    HasWeightedUnionSetBound c ↔
      ∀ (n : ℕ) (w : Finset (Fin n) → ℝ), IsAdmissibleWeight w → c ≤ maxWeightCoordFreq w := by
  refine ⟨fun h n w hw ↦ h (Fin n) w hw, fun h V _ _ w hw ↦ ?_⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hle := h (Fintype.card V) (mapWeight e w) (isAdmissibleWeight_mapWeight e hw)
  rwa [maxWeightCoordFreq_mapWeight e hw] at hle

/-- Universe-polymorphic transfer of `HasWeightedUnionSetBound c` to any finite type `V : Type*`. -/
theorem HasWeightedUnionSetBound.le_maxWeightCoordFreq {c : ℝ}
    (hc : HasWeightedUnionSetBound c) {V : Type*} [Fintype V] [DecidableEq V]
    {w : Finset V → ℝ} (hw : IsAdmissibleWeight w) :
    c ≤ maxWeightCoordFreq w := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hle := hasWeightedUnionSetBound_iff_fin.mp hc (Fintype.card V) (mapWeight e w)
    (isAdmissibleWeight_mapWeight e hw)
  rwa [maxWeightCoordFreq_mapWeight e hw] at hle

/-- An admissible weight `w` on any finite type `V : Type*` with `maxWeightCoordFreq w < c`
refutes `HasWeightedUnionSetBound c`. -/
theorem not_hasWeightedUnionSetBound_of_lt {c : ℝ} {V : Type*} [Fintype V] [DecidableEq V]
    {w : Finset V → ℝ} (hw : IsAdmissibleWeight w) (hlt : maxWeightCoordFreq w < c) :
    ¬ HasWeightedUnionSetBound c :=
  fun hc ↦ (hc.le_maxWeightCoordFreq hw).not_gt hlt

/-- Exhibiting admissible weights with arbitrarily small `maxWeightCoordFreq` refutes
`WeightedUnionSetConjecture`. -/
theorem not_weightedUnionSetConjecture_of_forall_pos_exists_lt
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (w : Finset (Fin n) → ℝ), IsAdmissibleWeight w ∧ maxWeightCoordFreq w < ε) :
    ¬ WeightedUnionSetConjecture := by
  rintro ⟨c, hc_pos, hc⟩
  obtain ⟨n, w, hw, hlt⟩ := h c hc_pos
  exact not_hasWeightedUnionSetBound_of_lt hw hlt hc

/-- Any weighted union-set lower bound `HasWeightedUnionSetBound c` implies the corresponding
unweighted union-closed abundance bound `HasUnionClosedAbundance c` (for all union-closed families
containing a nonempty set, including those containing `∅`). -/
theorem hasUnionClosedAbundance_of_hasWeightedUnionSetBound {c : ℝ}
    (h : HasWeightedUnionSetBound c) : HasUnionClosedAbundance c := by
  rw [hasUnionClosedAbundance_iff_emptyFree]
  intro V _ _ ℱ hℱne hempty huc
  have hw : IsAdmissibleWeight (indicatorWeight ℱ) :=
    isAdmissibleWeight_indicatorWeight_iff.mpr ⟨hℱne, hempty, huc⟩
  obtain ⟨i, hi⟩ := hw.exists_eq_maxWeightCoordFreq
  refine ⟨i, ?_⟩
  rw [← weightCoordFreq_indicatorWeight hℱne i, hi]
  exact h V (indicatorWeight ℱ) hw

/-- Establishing `HasWeightedUnionSetBound (1 / 2)` implies `Finset.FranklUnionClosedConjecture`. -/
theorem franklUnionClosedConjecture_of_hasWeightedUnionSetBound_half
    (h : HasWeightedUnionSetBound (1 / 2)) : Finset.FranklUnionClosedConjecture :=
  franklUnionClosedConjecture_iff_half.mpr (hasUnionClosedAbundance_of_hasWeightedUnionSetBound h)

end WeightedUnionSetConjecture

/-! ### 4. Mixture weights on nested union-closed families and generation-label bounds -/

section NestedMixture

/-- The *nested-family mixture weight* `w(A) = (1 / m) * ∑_{j : Fin m} 1_{ℱ j}(A) / #(ℱ j)`
associated to an `m`-stage family `(ℱ j)_{j : Fin m}` of finite set families on `V`. -/
noncomputable def nestedMixtureWeight {V : Type*} [DecidableEq V] {m : ℕ}
    (ℱ : Fin m → Finset (Finset V)) (A : Finset V) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin m, if A ∈ ℱ j then 1 / (#(ℱ j) : ℝ) else 0

/-- Definitional unfolding of `nestedMixtureWeight`. -/
theorem nestedMixtureWeight_def {V : Type*} [DecidableEq V] {m : ℕ}
    (ℱ : Fin m → Finset (Finset V)) (A : Finset V) :
    nestedMixtureWeight ℱ A =
      (1 / (m : ℝ)) * ∑ j : Fin m, if A ∈ ℱ j then 1 / (#(ℱ j) : ℝ) else 0 := rfl

/-- The mixture weight `nestedMixtureWeight ℱ` is pointwise nonnegative. -/
theorem nestedMixtureWeight_nonneg {V : Type*} [DecidableEq V] {m : ℕ}
    (ℱ : Fin m → Finset (Finset V)) (A : Finset V) :
    0 ≤ nestedMixtureWeight ℱ A := by
  rw [nestedMixtureWeight_def]
  refine mul_nonneg (by positivity) (sum_nonneg fun j _ ↦ ?_)
  split_ifs <;> positivity

/-- For `1 ≤ m` and a monotone chain `ℱ : Fin m → Finset (Finset V)` of nonempty, empty-free,
union-closed set families on `V`, `nestedMixtureWeight ℱ` is admissible. -/
theorem isAdmissibleWeight_nestedMixtureWeight {V : Type*} [DecidableEq V]
    {m : ℕ} (hm : 1 ≤ m) {ℱ : Fin m → Finset (Finset V)} (hmono : Monotone ℱ)
    (hne : ∀ j, (ℱ j).Nonempty) (hempty : ∀ j, ∅ ∉ ℱ j)
    (huc : ∀ j, SupClosed (ℱ j : Set (Finset V))) :
    IsAdmissibleWeight (nestedMixtureWeight ℱ) := by
  refine ⟨nestedMixtureWeight_nonneg ℱ, ?_, ?_, fun A B ↦ ?_⟩
  · let j₀ : Fin m := ⟨0, hm⟩
    obtain ⟨A, hA⟩ := hne j₀
    refine ⟨A, (?_ : 0 < nestedMixtureWeight ℱ A).ne'⟩
    rw [nestedMixtureWeight_def]
    have hm_pos : (0 : ℝ) < 1 / (m : ℝ) := by positivity
    refine mul_pos hm_pos (sum_pos' (fun j _ ↦ by split_ifs <;> positivity) ⟨j₀, mem_univ j₀, ?_⟩)
    simp only [hA, ↓reduceIte]
    have hcard_pos : (0 : ℝ) < (#(ℱ j₀) : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hne j₀))
    exact one_div_pos.mpr hcard_pos
  · rw [nestedMixtureWeight_def]
    have hsum : (∑ j : Fin m, if (∅ : Finset V) ∈ ℱ j then 1 / (#(ℱ j) : ℝ) else 0) = 0 :=
      sum_eq_zero fun j _ ↦ by simp only [hempty j, ↓reduceIte]
    rw [hsum, mul_zero]
  · by_cases hsub : ∀ j : Fin m, A ∈ ℱ j → B ∈ ℱ j
    · refine (min_le_left _ _).trans ?_
      rw [nestedMixtureWeight_def, nestedMixtureWeight_def]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ ?_) (by positivity)
      by_cases hAj : A ∈ ℱ j
      · have hAB : A ∪ B ∈ ℱ j := supClosed_coe_iff.mp (huc j) hAj (hsub j hAj)
        simp only [hAj, hAB, ↓reduceIte, le_rfl]
      · simp only [hAj, ↓reduceIte]
        split_ifs <;> positivity
    · push Not at hsub
      obtain ⟨j₁, hAj₁, hBj₁⟩ := hsub
      have hsub' : ∀ j : Fin m, B ∈ ℱ j → A ∈ ℱ j := by
        intro j₂ hBj₂
        have hlt : j₁ < j₂ := by
          by_contra hge
          exact hBj₁ (hmono (not_lt.mp hge) hBj₂)
        exact hmono hlt.le hAj₁
      refine (min_le_right _ _).trans ?_
      rw [nestedMixtureWeight_def, nestedMixtureWeight_def]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ ?_) (by positivity)
      by_cases hBj : B ∈ ℱ j
      · have hAB : A ∪ B ∈ ℱ j := supClosed_coe_iff.mp (huc j) (hsub' j hBj) hBj
        simp only [hBj, hAB, ↓reduceIte, le_rfl]
      · simp only [hBj, ↓reduceIte]
        split_ifs <;> positivity

/-- For `1 ≤ m` and nonempty families `ℱ j` (`j : Fin m`), the mixture weight
`nestedMixtureWeight ℱ` is normalized to total weight `1`. -/
theorem totalWeight_nestedMixtureWeight {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 1 ≤ m) {ℱ : Fin m → Finset (Finset V)} (hne : ∀ j, (ℱ j).Nonempty) :
    totalWeight (nestedMixtureWeight ℱ) = 1 := by
  rw [totalWeight_def]
  simp only [nestedMixtureWeight_def]
  rw [← mul_sum, sum_comm]
  have hinner : ∀ j : Fin m,
      (∑ A : Finset V, if A ∈ ℱ j then 1 / (#(ℱ j) : ℝ) else 0) = 1 := by
    intro j
    have hfilter : (univ.filter fun A : Finset V ↦ A ∈ ℱ j) = ℱ j := by
      rw [filter_mem_eq_inter, univ_inter]
    rw [← sum_filter, hfilter, sum_const, nsmul_eq_mul]
    have hcard_ne : (#(ℱ j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr (hne j)).ne'
    exact mul_one_div_cancel hcard_ne
  simp only [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact one_div_mul_cancel hm_ne

/-- For `1 ≤ m` and nonempty families `ℱ j` (`j : Fin m`), the weighted coordinate marginal of
`nestedMixtureWeight ℱ` at `x` equals the stage average `(1 / m) * ∑ j, coordFreq (ℱ j) x`. -/
theorem weightCoordFreq_nestedMixtureWeight {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 1 ≤ m) {ℱ : Fin m → Finset (Finset V)} (hne : ∀ j, (ℱ j).Nonempty) (x : V) :
    weightCoordFreq (nestedMixtureWeight ℱ) x =
      (1 / (m : ℝ)) * ∑ j : Fin m, coordFreq (ℱ j) x := by
  rw [weightCoordFreq_eq_sum_of_totalWeight_eq_one (totalWeight_nestedMixtureWeight hm hne)]
  simp only [nestedMixtureWeight_def]
  rw [← mul_sum, sum_comm]
  congr 1
  refine Fintype.sum_congr _ _ fun j ↦ ?_
  have hfilter : ((univ.filter (x ∈ ·)).filter (· ∈ ℱ j)) = coordSlice (ℱ j) x := by
    ext A
    simp [mem_coordSlice, and_comm]
  rw [← sum_filter, hfilter, sum_const, nsmul_eq_mul, mul_one_div, ← coordFreq_def]

/-- Combined admissibility, unit normalization, and coordinate-frequency averaging identity for
the mixture weight `nestedMixtureWeight ℱ` over a chain of nonempty, empty-free, union-closed
families. -/
theorem nestedMixtureWeight_admissible_and_total_and_freq {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 1 ≤ m) {ℱ : Fin m → Finset (Finset V)} (hmono : Monotone ℱ)
    (hne : ∀ j, (ℱ j).Nonempty) (hempty : ∀ j, ∅ ∉ ℱ j)
    (huc : ∀ j, SupClosed (ℱ j : Set (Finset V))) :
    IsAdmissibleWeight (nestedMixtureWeight ℱ) ∧
      totalWeight (nestedMixtureWeight ℱ) = 1 ∧
      ∀ x : V, weightCoordFreq (nestedMixtureWeight ℱ) x =
        (1 / (m : ℝ)) * ∑ j : Fin m, coordFreq (ℱ j) x :=
  ⟨isAdmissibleWeight_nestedMixtureWeight hm hmono hne hempty huc,
    totalWeight_nestedMixtureWeight hm hne,
    weightCoordFreq_nestedMixtureWeight hm hne⟩

/-- A *generation labeling* `b : V → Fin m` of parameter `r` for a stage-indexed family
`ℱ : Fin m → Finset (Finset V)` assigns each coordinate `x : V` a birth stage `b x` such that
`x` has zero coordinate frequency at all stages `j < b x` and coordinate frequency at most
`1 / r` at all later stages `b x < j`. -/
def IsGenerationLabeling {V : Type*} [DecidableEq V] (r : ℕ) {m : ℕ}
    (ℱ : Fin m → Finset (Finset V)) (b : V → Fin m) : Prop :=
  ∀ x : V,
    (∀ j : Fin m, j < b x → coordFreq (ℱ j) x = 0) ∧
    (∀ j : Fin m, b x < j → coordFreq (ℱ j) x ≤ 1 / (r : ℝ))

/-- Definitional unfolding of `IsGenerationLabeling`. -/
theorem isGenerationLabeling_def {V : Type*} [DecidableEq V] (r : ℕ) {m : ℕ}
    (ℱ : Fin m → Finset (Finset V)) (b : V → Fin m) :
    IsGenerationLabeling r ℱ b =
      (∀ x : V,
        (∀ j : Fin m, j < b x → coordFreq (ℱ j) x = 0) ∧
        (∀ j : Fin m, b x < j → coordFreq (ℱ j) x ≤ 1 / (r : ℝ))) := rfl

/-- Logical characterization of `IsGenerationLabeling`. -/
@[grind =]
theorem isGenerationLabeling_iff {V : Type*} [DecidableEq V] {r m : ℕ}
    {ℱ : Fin m → Finset (Finset V)} {b : V → Fin m} :
    IsGenerationLabeling r ℱ b ↔
      ∀ x : V,
        (∀ j : Fin m, j < b x → coordFreq (ℱ j) x = 0) ∧
        (∀ j : Fin m, b x < j → coordFreq (ℱ j) x ≤ 1 / (r : ℝ)) := Iff.rfl

/-- Under `IsGenerationLabeling r ℱ b`, coordinate `x` has frequency `0` at every stage before
`b x`. -/
theorem IsGenerationLabeling.coordFreq_eq_zero_of_lt {V : Type*} [DecidableEq V] {r m : ℕ}
    {ℱ : Fin m → Finset (Finset V)} {b : V → Fin m} (hb : IsGenerationLabeling r ℱ b)
    {x : V} {j : Fin m} (hj : j < b x) : coordFreq (ℱ j) x = 0 :=
  (hb x).1 j hj

/-- Under `IsGenerationLabeling r ℱ b`, coordinate `x` has frequency at most `1 / r` at every
stage strictly after `b x`. -/
theorem IsGenerationLabeling.coordFreq_le_of_gt {V : Type*} [DecidableEq V] {r m : ℕ}
    {ℱ : Fin m → Finset (Finset V)} {b : V → Fin m} (hb : IsGenerationLabeling r ℱ b)
    {x : V} {j : Fin m} (hj : b x < j) : coordFreq (ℱ j) x ≤ 1 / (r : ℝ) :=
  (hb x).2 j hj

/-- Pointwise coordinate-marginal bound under a generation labeling: if `1 ≤ m`, `2 ≤ r`, every
stage `ℱ j` is nonempty, and `b : V → Fin m` satisfies `IsGenerationLabeling r ℱ b`, then every
coordinate `x : V` has weighted marginal at most `1 / m + (m - 1) / (m * r)` under
`nestedMixtureWeight ℱ`. -/
theorem weightCoordFreq_nestedMixtureWeight_le_of_isGenerationLabeling
    {V : Type*} [Fintype V] [DecidableEq V] {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r)
    {ℱ : Fin m → Finset (Finset V)} (hne : ∀ j, (ℱ j).Nonempty)
    {b : V → Fin m} (hb : IsGenerationLabeling r ℱ b) (x : V) :
    weightCoordFreq (nestedMixtureWeight ℱ) x ≤
      1 / (m : ℝ) + ((m : ℝ) - 1) / ((m : ℝ) * (r : ℝ)) := by
  rw [weightCoordFreq_nestedMixtureWeight hm hne x]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_two hr)
  have hsum_le : (∑ j : Fin m, coordFreq (ℱ j) x) ≤ 1 + ((m : ℝ) - 1) * (1 / (r : ℝ)) := by
    rw [← add_sum_erase univ _ (mem_univ (b x))]
    have hbx : coordFreq (ℱ (b x)) x ≤ 1 := coordFreq_le_one (ℱ (b x)) x
    have herase : (∑ j ∈ univ.erase (b x), coordFreq (ℱ j) x) ≤
        ∑ _j ∈ univ.erase (b x), (1 / (r : ℝ)) := by
      refine sum_le_sum fun j hj ↦ ?_
      have hjne : j ≠ b x := ne_of_mem_erase hj
      rcases lt_or_gt_of_ne hjne with hlt | hgt
      · rw [hb.coordFreq_eq_zero_of_lt hlt]
        exact (one_div_pos.mpr hr_pos).le
      · exact hb.coordFreq_le_of_gt hgt
    have hcard : (#(univ.erase (b x)) : ℝ) = (m : ℝ) - 1 := by
      rw [card_erase_of_mem (mem_univ (b x)), card_univ, Fintype.card_fin, Nat.cast_sub hm,
        Nat.cast_one]
    rw [sum_const, nsmul_eq_mul, hcard] at herase
    linarith
  have hmul : (1 / (m : ℝ)) * (∑ j : Fin m, coordFreq (ℱ j) x) ≤
      (1 / (m : ℝ)) * (1 + ((m : ℝ) - 1) * (1 / (r : ℝ))) :=
    mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hring : (1 / (m : ℝ)) * (1 + ((m : ℝ) - 1) * (1 / (r : ℝ))) =
      1 / (m : ℝ) + ((m : ℝ) - 1) / ((m : ℝ) * (r : ℝ)) := by ring
  exact hmul.trans_eq hring

/-- Maximum coordinate-marginal bound under a generation labeling: if `1 ≤ m`, `2 ≤ r`, and
`ℱ : Fin m → Finset (Finset V)` is a monotone chain of nonempty, empty-free, union-closed set
families admitting `b : V → Fin m` with `IsGenerationLabeling r ℱ b`, then
`maxWeightCoordFreq (nestedMixtureWeight ℱ) ≤ 1 / m + (m - 1) / (m * r)`. -/
theorem maxWeightCoordFreq_nestedMixtureWeight_le
    {V : Type*} [Fintype V] [DecidableEq V] {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r)
    {ℱ : Fin m → Finset (Finset V)} (hmono : Monotone ℱ) (hne : ∀ j, (ℱ j).Nonempty)
    (hempty : ∀ j, ∅ ∉ ℱ j) (huc : ∀ j, SupClosed (ℱ j : Set (Finset V)))
    {b : V → Fin m} (hb : IsGenerationLabeling r ℱ b) :
    maxWeightCoordFreq (nestedMixtureWeight ℱ) ≤
      1 / (m : ℝ) + ((m : ℝ) - 1) / ((m : ℝ) * (r : ℝ)) :=
  (isAdmissibleWeight_nestedMixtureWeight hm hmono hne hempty huc).maxWeightCoordFreq_le_iff.mpr
    (weightCoordFreq_nestedMixtureWeight_le_of_isGenerationLabeling hm hr hne hb)

end NestedMixture

end Papers.arxiv_2609_25101
