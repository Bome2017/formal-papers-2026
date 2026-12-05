module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Gupta, "Stability of Shifted
   Complexes via the Second-Moment Defect of the Up-Laplacian", arXiv:2608.15358,
   https://arxiv.org/abs/2608.15358v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Families, Shifting Defect, and the Closed Defect Formula

Combinatorial foundations for `r`-uniform set families on `Fin n`, elementary `(i, j)`-shifts,
shiftedness, the shifting defect `shdef`, ridge-adjacency counts `adjCount`, symmetric-difference
distance to shiftedness `distShifted`, the active-vertex-shrinking example, and the closed-form
defect identity in terms of weighted vertex degrees, binomial coefficients, and adjacency counts.

## Main declarations

- `IsUniform`, `isUniform_def`, `isUniform_iff`, `isUniform_iff_subset_powersetCard`,
  `vertexDegree`, `vertexDegree_def`, `vertexDegree_eq_card_filter`, `vertexDegree_le_card`,
  `sum_vertexDegree_eq_mul_card`: uniform families, vertex degrees, and degree-sum double counting.
- `elementaryShift`, `elementaryShift_def`, `elementaryShift_apply`,
  `elementaryShift_eq_map_swap`, `card_elementaryShift`, `mem_elementaryShift_self`,
  `notMem_elementaryShift_of_ne`, `elementaryShift_invol`, `card_inter_elementaryShift`,
  `IsShifted`, `isShifted_def`, `isShifted_iff`: elementary coordinate shifts and shiftedness.
- `orderedPairsLt`, `orderedPairsLt_def`, `mem_orderedPairsLt_iff`,
  `admissibleCount`, `admissibleCount_def`, `admissibleCount_eq_card_filter`,
  `successfulCount`, `successfulCount_def`, `successfulCount_eq_card_filter`,
  `successfulCount_le_admissibleCount`, `shdef`, `shdef_def`, `shdef_eq_zero_iff_isShifted`:
  admissible and successful shifts, shifting defect, and zero-defect characterization.
- `adjCount`, `adjCount_def`, `orderedAdjPairs`, `orderedAdjPairs_def`,
  `mem_orderedAdjPairs_iff`, `card_orderedAdjPairs_eq_two_mul_adjCount`: unordered and ordered
  adjacent pairs of `r`-sets intersecting in `r - 1` elements.
- `halfSymmDiff`, `halfSymmDiff_def`, `card_symmDiff_eq_two_mul_card_sdiff`,
  `halfSymmDiff_eq_card_sdiff`, `two_mul_halfSymmDiff`, `halfSymmDiff_comm`,
  `halfSymmDiff_self`, `halfSymmDiff_eq_zero_iff`, `halfSymmDiff_triangle`,
  `distShifted`, `distShifted_def`, `distShifted_le`, `distShifted_eq_zero_of_isShifted`:
  exchange distance and distance to shiftedness.
- `vanishingExample`, `vanishingExampleShifted`, `vanishingExampleCompressed`, and their
  degree, cardinality, defect, and distance witnesses.
- `weightedDegreeSum`, `weightedDegreeSum_def`, `sum_admissibleCount_add_choose`,
  `sum_successfulCount_eq_adjCount`, `shdef_add_choose_add_adjCount`, `shdef_eq_nat`,
  `shdef_eq_int`, `shdef_eq_real`: closed defect formula.

## Source correspondence

From `stability_1_.tex` (arXiv:2608.15358v1):

- Section 2:
  - Vertex degrees and double counting: `IsUniform`, `vertexDegree`, `vertexDegree_le_card`,
    `sum_vertexDegree_eq_mul_card`.
  - `\label{def:shift}`: `elementaryShift`, `elementaryShift_eq_map_swap`, `card_elementaryShift`,
    `mem_elementaryShift_self`, `notMem_elementaryShift_of_ne`, `elementaryShift_invol`,
    `card_inter_elementaryShift`, `IsShifted`.
  - `\label{def:NR}` and `\eqref{eq:defzero}`: `orderedPairsLt`, `admissibleCount`,
    `successfulCount`, `successfulCount_le_admissibleCount`, `shdef`,
    `shdef_eq_zero_iff_isShifted`.
  - `\label{def:A}`: `adjCount`, `orderedAdjPairs`, `card_orderedAdjPairs_eq_two_mul_adjCount`.
  - `\label{def:dist}`: `halfSymmDiff`, `distShifted`, `distShifted_le`,
    `distShifted_eq_zero_of_isShifted`.
  - `\label{ex:vanishing}`: `vanishingExample`, `vanishingExampleShifted`,
    `vanishingExampleCompressed`.
- Section 3:
  - `\label{lem:formula}`: `weightedDegreeSum`, `sum_admissibleCount_add_choose`,
    `sum_successfulCount_eq_adjCount`, `shdef_add_choose_add_adjCount`, `shdef_eq_nat`,
    `shdef_eq_int`, `shdef_eq_real`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15358

/-! ### 1. Uniform families and vertex degrees -/

/-- A finite family `F` of subsets of `Fin n` is `r`-uniform if every member has cardinality `r`.
-/
def IsUniform {n : ℕ} (r : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, A.card = r

/-- Definitional unfolding of `IsUniform`. -/
theorem isUniform_def {n : ℕ} (r : ℕ) (F : Finset (Finset (Fin n))) :
    IsUniform r F = (∀ A ∈ F, A.card = r) := rfl

/-- Membership characterization of `IsUniform`. -/
@[simp, grind =]
theorem isUniform_iff {n : ℕ} (r : ℕ) (F : Finset (Finset (Fin n))) :
    IsUniform r F ↔ ∀ A ∈ F, A.card = r := Iff.rfl

/-- Decidability of `IsUniform` for finite set families on `Fin n`. -/
instance instDecidableIsUniform {n : ℕ} (r : ℕ) (F : Finset (Finset (Fin n))) :
    Decidable (IsUniform r F) :=
  decidable_of_iff (∀ A ∈ F, A.card = r) (isUniform_iff r F).symm

/-- A family `F` of subsets of `Fin n` is `r`-uniform if and only if it is a subset of the
`r`-element subsets of `Finset.univ`. -/
theorem isUniform_iff_subset_powersetCard {n : ℕ} (r : ℕ) (F : Finset (Finset (Fin n))) :
    IsUniform r F ↔ F ⊆ Finset.univ.powersetCard r := by
  rw [isUniform_iff, Finset.subset_iff]
  refine forall₂_congr fun A _ ↦ ?_
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]

/-- The degree of a vertex `v : Fin n` in a set family `F`, counting the members of `F` that
contain `v`. -/
def vertexDegree {n : ℕ} (F : Finset (Finset (Fin n))) (v : Fin n) : ℕ :=
  (F.filter (v ∈ ·)).card

/-- Definitional unfolding of `vertexDegree`. -/
theorem vertexDegree_def {n : ℕ} (F : Finset (Finset (Fin n))) (v : Fin n) :
    vertexDegree F v = (F.filter (v ∈ ·)).card := rfl

/-- Evaluation of `vertexDegree` as the cardinality of the filtered family. -/
@[simp, grind =]
theorem vertexDegree_eq_card_filter {n : ℕ} (F : Finset (Finset (Fin n))) (v : Fin n) :
    vertexDegree F v = (F.filter (v ∈ ·)).card := rfl

/-- The degree of any vertex in `F` is at most the cardinality of `F`. -/
theorem vertexDegree_le_card {n : ℕ} (F : Finset (Finset (Fin n))) (v : Fin n) :
    vertexDegree F v ≤ F.card :=
  Finset.card_filter_le F (v ∈ ·)

/-- Double counting of vertex-member incidences: for an `r`-uniform family `F`, the sum of vertex
degrees equals `r * F.card`. -/
theorem sum_vertexDegree_eq_mul_card {n r : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsUniform r F) :
    ∑ v : Fin n, vertexDegree F v = r * F.card := by
  simp only [vertexDegree_eq_card_filter, Finset.card_filter]
  rw [Finset.sum_comm]
  have hmem : ∀ A : Finset (Fin n),
      (∑ v : Fin n, if v ∈ A then 1 else 0) = A.card := by
    intro A
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  calc
    ∑ A ∈ F, ∑ v : Fin n, (if v ∈ A then 1 else 0)
      = ∑ A ∈ F, A.card := Finset.sum_congr rfl fun A _ ↦ hmem A
    _ = ∑ _A ∈ F, r := Finset.sum_congr rfl fun A hA ↦ hF A hA
    _ = r * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### 2. Elementary shifts and shiftedness -/

/-- The elementary shift replacing vertex `j` by vertex `i` in a finite set `A`, defined as
`insert i (A.erase j)`. -/
def elementaryShift {n : ℕ} (i j : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  insert i (A.erase j)

/-- Definitional unfolding of `elementaryShift`. -/
theorem elementaryShift_def {n : ℕ} (i j : Fin n) (A : Finset (Fin n)) :
    elementaryShift i j A = insert i (A.erase j) := rfl

/-- Evaluation of `elementaryShift`. -/
@[simp, grind =]
theorem elementaryShift_apply {n : ℕ} (i j : Fin n) (A : Finset (Fin n)) :
    elementaryShift i j A = insert i (A.erase j) := rfl

/-- When `j ∈ A` and `i ∉ A`, the elementary shift `elementaryShift i j A` agrees with the image
of `A` under the transposition `Equiv.swap i j`. -/
theorem elementaryShift_eq_map_swap {n : ℕ} {i j : Fin n} {A : Finset (Fin n)}
    (hj : j ∈ A) (hi : i ∉ A) :
    elementaryShift i j A = A.map (Equiv.swap i j).toEmbedding := by
  ext x
  simp only [elementaryShift_apply, Finset.mem_insert, Finset.mem_erase,
    Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro (hxi | ⟨hxj, hxA⟩)
    · rw [hxi]
      exact ⟨j, hj, Equiv.swap_apply_right i j⟩
    · have hxi : x ≠ i := fun h ↦ hi (h ▸ hxA)
      exact ⟨x, hxA, Equiv.swap_apply_of_ne_of_ne hxi hxj⟩
  · rintro ⟨y, hyA, rfl⟩
    by_cases hyj : y = j
    · rw [hyj]
      exact Or.inl (Equiv.swap_apply_right i j)
    · have hyi : y ≠ i := fun h ↦ hi (h ▸ hyA)
      rw [Equiv.swap_apply_of_ne_of_ne hyi hyj]
      exact Or.inr ⟨hyj, hyA⟩

/-- An admissible elementary shift preserves cardinality. -/
theorem card_elementaryShift {n : ℕ} {i j : Fin n} {A : Finset (Fin n)}
    (hj : j ∈ A) (hi : i ∉ A) :
    (elementaryShift i j A).card = A.card := by
  rw [elementaryShift_eq_map_swap hj hi, Finset.card_map]

/-- The target vertex `i` belongs to `elementaryShift i j A`. -/
theorem mem_elementaryShift_self {n : ℕ} (i j : Fin n) (A : Finset (Fin n)) :
    i ∈ elementaryShift i j A :=
  Finset.mem_insert_self i (A.erase j)

/-- When `i ≠ j`, the removed vertex `j` does not belong to `elementaryShift i j A`. -/
theorem notMem_elementaryShift_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A : Finset (Fin n)) :
    j ∉ elementaryShift i j A := by
  rw [elementaryShift_apply, Finset.mem_insert]
  rintro (rfl | h)
  · exact hij rfl
  · exact Finset.notMem_erase j A h

/-- Involution property of admissible elementary shifts: shifting `j` to `i` and then `i` back to
`j` recovers `A`. -/
theorem elementaryShift_invol {n : ℕ} {i j : Fin n} {A : Finset (Fin n)}
    (hj : j ∈ A) (hi : i ∉ A) :
    elementaryShift j i (elementaryShift i j A) = A := by
  have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
  have hi' : i ∈ elementaryShift i j A := mem_elementaryShift_self i j A
  have hj' : j ∉ elementaryShift i j A := notMem_elementaryShift_of_ne hij A
  rw [elementaryShift_eq_map_swap hi' hj', elementaryShift_eq_map_swap hj hi, Finset.map_map]
  ext x
  simp [Equiv.swap_comm]

/-- Applying the same admissible elementary shift to two sets preserves the cardinality of their
intersection. -/
theorem card_inter_elementaryShift {n : ℕ} {i j : Fin n} {A B : Finset (Fin n)}
    (hjA : j ∈ A) (hiA : i ∉ A) (hjB : j ∈ B) (hiB : i ∉ B) :
    (elementaryShift i j A ∩ elementaryShift i j B).card = (A ∩ B).card := by
  rw [elementaryShift_eq_map_swap hjA hiA, elementaryShift_eq_map_swap hjB hiB]
  have hinter :
      A.map (Equiv.swap i j).toEmbedding ∩ B.map (Equiv.swap i j).toEmbedding =
        (A ∩ B).map (Equiv.swap i j).toEmbedding := by
    ext x
    simp
  rw [hinter, Finset.card_map]

/-- A set family `F` on `Fin n` is shifted if every admissible elementary shift `j ↦ i` with
`i < j` produces a member of `F`. -/
def IsShifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ i j : Fin n, i < j → j ∈ A → i ∉ A → elementaryShift i j A ∈ F

/-- Definitional unfolding of `IsShifted`. -/
theorem isShifted_def {n : ℕ} (F : Finset (Finset (Fin n))) :
    IsShifted F =
      (∀ A ∈ F, ∀ i j : Fin n, i < j → j ∈ A → i ∉ A → elementaryShift i j A ∈ F) :=
  rfl

/-- Characterization of `IsShifted`. -/
@[simp, grind =]
theorem isShifted_iff {n : ℕ} (F : Finset (Finset (Fin n))) :
    IsShifted F ↔
      ∀ A ∈ F, ∀ i j : Fin n, i < j → j ∈ A → i ∉ A → elementaryShift i j A ∈ F :=
  Iff.rfl

/-- Decidability of `IsShifted` for finite set families on `Fin n`. -/
instance instDecidableIsShifted {n : ℕ} (F : Finset (Finset (Fin n))) :
    Decidable (IsShifted F) :=
  decidable_of_iff
    (∀ A ∈ F, ∀ i j : Fin n, i < j → j ∈ A → i ∉ A → elementaryShift i j A ∈ F)
    (isShifted_iff F).symm

/-! ### 3. Admissible shifts, successful shifts, and the shifting defect -/

/-- The finset of strictly ordered vertex pairs `(i, j)` in `Fin n × Fin n` with `i < j`. -/
def orderedPairsLt (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 < p.2

/-- Definitional unfolding of `orderedPairsLt`. -/
theorem orderedPairsLt_def (n : ℕ) :
    orderedPairsLt n = (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 < p.2 := rfl

/-- Membership characterization for `orderedPairsLt`. -/
@[simp, grind =]
theorem mem_orderedPairsLt_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ orderedPairsLt n ↔ p.1 < p.2 := by
  simp [orderedPairsLt_def]

/-- The number of members `A ∈ F` that admit the elementary shift `j ↦ i`, i.e., satisfy
`j ∈ A` and `i ∉ A`. -/
def admissibleCount {n : ℕ} (F : Finset (Finset (Fin n))) (i j : Fin n) : ℕ :=
  (F.filter fun A ↦ j ∈ A ∧ i ∉ A).card

/-- Definitional unfolding of `admissibleCount`. -/
theorem admissibleCount_def {n : ℕ} (F : Finset (Finset (Fin n))) (i j : Fin n) :
    admissibleCount F i j = (F.filter fun A ↦ j ∈ A ∧ i ∉ A).card := rfl

/-- Evaluation of `admissibleCount` as the cardinality of the filtered family. -/
@[simp, grind =]
theorem admissibleCount_eq_card_filter {n : ℕ} (F : Finset (Finset (Fin n))) (i j : Fin n) :
    admissibleCount F i j = (F.filter fun A ↦ j ∈ A ∧ i ∉ A).card := rfl

/-- The number of members `A ∈ F` for which the elementary shift `j ↦ i` is admissible and
succeeds (`elementaryShift i j A ∈ F`). -/
def successfulCount {n : ℕ} (F : Finset (Finset (Fin n))) (i j : Fin n) : ℕ :=
  (F.filter fun A ↦ j ∈ A ∧ i ∉ A ∧ elementaryShift i j A ∈ F).card

/-- Definitional unfolding of `successfulCount`. -/
theorem successfulCount_def {n : ℕ} (F : Finset (Finset (Fin n))) (i j : Fin n) :
    successfulCount F i j =
      (F.filter fun A ↦ j ∈ A ∧ i ∉ A ∧ elementaryShift i j A ∈ F).card := rfl

/-- Evaluation of `successfulCount` as the cardinality of the filtered family. -/
@[simp, grind =]
theorem successfulCount_eq_card_filter {n : ℕ} (F : Finset (Finset (Fin n))) (i j : Fin n) :
    successfulCount F i j =
      (F.filter fun A ↦ j ∈ A ∧ i ∉ A ∧ elementaryShift i j A ∈ F).card := rfl

/-- Every successful shift is admissible, so `successfulCount F i j ≤ admissibleCount F i j`. -/
theorem successfulCount_le_admissibleCount {n : ℕ} (F : Finset (Finset (Fin n)))
    (i j : Fin n) :
    successfulCount F i j ≤ admissibleCount F i j := by
  rw [successfulCount_eq_card_filter, admissibleCount_eq_card_filter]
  refine Finset.card_le_card fun A hA ↦ ?_
  simp only [Finset.mem_filter] at hA ⊢
  exact ⟨hA.1, hA.2.1, hA.2.2.1⟩

/-- The shifting defect `shdef F`, defined as the total number of failed elementary shifts
`admissibleCount F i j - successfulCount F i j` summed over all pairs `i < j`. -/
def shdef {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ :=
  ∑ p ∈ orderedPairsLt n, (admissibleCount F p.1 p.2 - successfulCount F p.1 p.2)

/-- Definitional unfolding of `shdef`. -/
theorem shdef_def {n : ℕ} (F : Finset (Finset (Fin n))) :
    shdef F =
      ∑ p ∈ orderedPairsLt n, (admissibleCount F p.1 p.2 - successfulCount F p.1 p.2) :=
  rfl

/-- A set family has zero shifting defect if and only if it is shifted. -/
theorem shdef_eq_zero_iff_isShifted {n : ℕ} {F : Finset (Finset (Fin n))} :
    shdef F = 0 ↔ IsShifted F := by
  rw [shdef_def, Finset.sum_eq_zero_iff]
  simp only [mem_orderedPairsLt_iff, Nat.sub_eq_zero_iff_le, Prod.forall]
  rw [isShifted_iff]
  refine ⟨fun h A hA i j hij hj hi ↦ ?_, fun h i j hij ↦ ?_⟩
  · have hle : admissibleCount F i j ≤ successfulCount F i j := h i j hij
    rw [admissibleCount_eq_card_filter, successfulCount_eq_card_filter] at hle
    have hsub :
        (F.filter fun B ↦ j ∈ B ∧ i ∉ B ∧ elementaryShift i j B ∈ F) ⊆
          (F.filter fun B ↦ j ∈ B ∧ i ∉ B) := by
      intro B hB
      simp only [Finset.mem_filter] at hB ⊢
      exact ⟨hB.1, hB.2.1, hB.2.2.1⟩
    have heq := Finset.eq_of_subset_of_card_le hsub hle
    have hmem : A ∈ F.filter fun B ↦ j ∈ B ∧ i ∉ B ∧ elementaryShift i j B ∈ F := by
      rw [heq]
      exact Finset.mem_filter.mpr ⟨hA, hj, hi⟩
    exact (Finset.mem_filter.mp hmem).2.2.2
  · rw [admissibleCount_eq_card_filter, successfulCount_eq_card_filter]
    refine Finset.card_le_card fun A hA ↦ ?_
    obtain ⟨hAF, hj, hi⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_filter.mpr ⟨hAF, hj, hi, h A hAF i j hij hj hi⟩

/-! ### 4. Adjacency count -/

/-- The adjacency count `adjCount r F`, counting unordered pairs `{A, B}` of distinct members of
`F` whose intersection has cardinality `r - 1`. -/
def adjCount {n : ℕ} (r : ℕ) (F : Finset (Finset (Fin n))) : ℕ :=
  ((F.powersetCard 2).filter fun P ↦ ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ (A ∩ B).card = r - 1).card

/-- Definitional unfolding of `adjCount`. -/
theorem adjCount_def {n : ℕ} (r : ℕ) (F : Finset (Finset (Fin n))) :
    adjCount r F =
      ((F.powersetCard 2).filter fun P ↦
        ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ (A ∩ B).card = r - 1).card :=
  rfl

/-- The finset of ordered pairs `(A, B)` of distinct members of `F` with `(A ∩ B).card = r - 1`.
-/
def orderedAdjPairs {n : ℕ} (r : ℕ) (F : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n) × Finset (Fin n)) :=
  (F ×ˢ F).filter fun p ↦ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = r - 1

/-- Definitional unfolding of `orderedAdjPairs`. -/
theorem orderedAdjPairs_def {n : ℕ} (r : ℕ) (F : Finset (Finset (Fin n))) :
    orderedAdjPairs r F = (F ×ˢ F).filter fun p ↦ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = r - 1 :=
  rfl

/-- Membership characterization for `orderedAdjPairs`. -/
@[simp, grind =]
theorem mem_orderedAdjPairs_iff {n : ℕ} {r : ℕ} {F : Finset (Finset (Fin n))}
    {p : Finset (Fin n) × Finset (Fin n)} :
    p ∈ orderedAdjPairs r F ↔ p.1 ∈ F ∧ p.2 ∈ F ∧ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = r - 1 := by
  simp [orderedAdjPairs_def, and_assoc]

/-- Each unordered adjacent pair corresponds to two ordered adjacent pairs, so
`(orderedAdjPairs r F).card = 2 * adjCount r F`. -/
theorem card_orderedAdjPairs_eq_two_mul_adjCount {n : ℕ} (r : ℕ)
    (F : Finset (Finset (Fin n))) :
    (orderedAdjPairs r F).card = 2 * adjCount r F := by
  let U : Finset (Finset (Finset (Fin n))) :=
    (F.powersetCard 2).filter fun P ↦ ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ (A ∩ B).card = r - 1
  have hU : adjCount r F = U.card := rfl
  rw [hU]
  let f : Finset (Fin n) × Finset (Fin n) → Finset (Finset (Fin n)) := fun p ↦ {p.1, p.2}
  have hmaps : ∀ p ∈ orderedAdjPairs r F, f p ∈ U := by
    intro p hp
    rw [mem_orderedAdjPairs_iff] at hp
    obtain ⟨hp1, hp2, hne, hinter⟩ := hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩,
      p.1, Finset.mem_insert_self _ _, p.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      hne, hinter⟩
    exact Finset.insert_subset_iff.mpr ⟨hp1, Finset.singleton_subset_iff.mpr hp2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ P ∈ U, ((orderedAdjPairs r F).filter fun p ↦ f p = P).card = 2 := by
    intro P hP
    obtain ⟨hPpow, A', hA'P, B', hB'P, hAB', hinter'⟩ := Finset.mem_filter.mp hP
    obtain ⟨hPF, hP2⟩ := Finset.mem_powersetCard.mp hPpow
    obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp hP2
    have hAF : A ∈ F := hPF (Finset.mem_insert_self A {B})
    have hBF : B ∈ F := hPF (Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
    have hinter : (A ∩ B).card = r - 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA'P hB'P
      rcases hA'P with rfl | rfl <;> rcases hB'P with rfl | rfl
      · exact absurd rfl hAB'
      · exact hinter'
      · rw [Finset.inter_comm]; exact hinter'
      · exact absurd rfl hAB'
    have hset : (orderedAdjPairs r F).filter (fun p ↦ f p = {A, B}) = {(A, B), (B, A)} := by
      ext ⟨X, Y⟩
      simp only [Finset.mem_filter, mem_orderedAdjPairs_iff, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, f]
      constructor
      · rintro ⟨⟨_, _, hXY, _⟩, hpair⟩
        have hX : X = A ∨ X = B := by
          have : X ∈ ({X, Y} : Finset (Finset (Fin n))) := Finset.mem_insert_self X {Y}
          rw [hpair] at this
          simpa using this
        have hY : Y = A ∨ Y = B := by
          have : Y ∈ ({X, Y} : Finset (Finset (Fin n))) :=
            Finset.mem_insert_of_mem (Finset.mem_singleton_self Y)
          rw [hpair] at this
          simpa using this
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        · exact absurd rfl hXY
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hXY
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨hAF, hBF, hAB, hinter⟩, rfl⟩
        · refine ⟨⟨hBF, hAF, hAB.symm, ?_⟩, Finset.pair_comm _ _⟩
          rw [Finset.inter_comm]
          exact hinter
    have hpair_ne : (A, B) ≠ (B, A) := fun h ↦ hAB (Prod.ext_iff.mp h).1
    rw [hset, Finset.card_pair hpair_ne]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### 5. Exchange distance and distance to shiftedness -/

/-- Half the cardinality of the symmetric difference between two finite set families `F` and `H`.
-/
def halfSymmDiff {n : ℕ} (F H : Finset (Finset (Fin n))) : ℕ :=
  (symmDiff F H).card / 2

/-- Definitional unfolding of `halfSymmDiff`. -/
theorem halfSymmDiff_def {n : ℕ} (F H : Finset (Finset (Fin n))) :
    halfSymmDiff F H = (symmDiff F H).card / 2 := rfl

/-- When `F` and `H` have the same cardinality, `(symmDiff F H).card = 2 * (F \ H).card`. -/
theorem card_symmDiff_eq_two_mul_card_sdiff {n : ℕ} {F H : Finset (Finset (Fin n))}
    (hcard : F.card = H.card) :
    (symmDiff F H).card = 2 * (F \ H).card := by
  have h1 : (F \ H).card + (F ∩ H).card = F.card := Finset.card_sdiff_add_card_inter F H
  have h2 : (H \ F).card + (H ∩ F).card = H.card := Finset.card_sdiff_add_card_inter H F
  rw [Finset.inter_comm H F] at h2
  have hsdiff : (H \ F).card = (F \ H).card := by omega
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff, hsdiff, two_mul]

/-- When `F` and `H` have the same cardinality, `halfSymmDiff F H = (F \ H).card`. -/
theorem halfSymmDiff_eq_card_sdiff {n : ℕ} {F H : Finset (Finset (Fin n))}
    (hcard : F.card = H.card) :
    halfSymmDiff F H = (F \ H).card := by
  rw [halfSymmDiff_def, card_symmDiff_eq_two_mul_card_sdiff hcard,
    Nat.mul_div_cancel_left _ (by decide)]

/-- When `F` and `H` have the same cardinality, `2 * halfSymmDiff F H = (symmDiff F H).card`. -/
theorem two_mul_halfSymmDiff {n : ℕ} {F H : Finset (Finset (Fin n))}
    (hcard : F.card = H.card) :
    2 * halfSymmDiff F H = (symmDiff F H).card := by
  rw [halfSymmDiff_eq_card_sdiff hcard, card_symmDiff_eq_two_mul_card_sdiff hcard]

/-- Symmetry of `halfSymmDiff`. -/
theorem halfSymmDiff_comm {n : ℕ} (F H : Finset (Finset (Fin n))) :
    halfSymmDiff F H = halfSymmDiff H F := by
  rw [halfSymmDiff_def, halfSymmDiff_def, symmDiff_comm]

/-- Self-distance under `halfSymmDiff` is zero. -/
theorem halfSymmDiff_self {n : ℕ} (F : Finset (Finset (Fin n))) :
    halfSymmDiff F F = 0 := by
  simp [halfSymmDiff_def]

/-- For equal-cardinality families, `halfSymmDiff F H = 0` if and only if `F = H`. -/
theorem halfSymmDiff_eq_zero_iff {n : ℕ} {F H : Finset (Finset (Fin n))}
    (hcard : F.card = H.card) :
    halfSymmDiff F H = 0 ↔ F = H := by
  rw [halfSymmDiff_eq_card_sdiff hcard, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun hsub ↦ Finset.eq_of_subset_of_card_le hsub hcard.ge, fun heq ↦ heq ▸ Finset.Subset.rfl⟩

/-- Triangle inequality for `halfSymmDiff` on equal-cardinality families. -/
theorem halfSymmDiff_triangle {n : ℕ} {F G H : Finset (Finset (Fin n))}
    (hFG : F.card = G.card) (hGH : G.card = H.card) :
    halfSymmDiff F H ≤ halfSymmDiff F G + halfSymmDiff G H := by
  rw [halfSymmDiff_eq_card_sdiff (hFG.trans hGH), halfSymmDiff_eq_card_sdiff hFG,
    halfSymmDiff_eq_card_sdiff hGH]
  have hsub : F \ H ⊆ (F \ G) ∪ (G \ H) := by
    intro A hA
    rw [Finset.mem_sdiff] at hA
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
    by_cases hAG : A ∈ G
    · exact Or.inr ⟨hAG, hA.2⟩
    · exact Or.inl ⟨hA.1, hAG⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le (F \ G) (G \ H))

/-- The distance to shiftedness `distShifted r F`, defined as the minimum of `halfSymmDiff F H`
over all `r`-uniform shifted families `H` on `Fin n` having the same cardinality as `F`. -/
noncomputable def distShifted {n : ℕ} (r : ℕ) (F : Finset (Finset (Fin n))) : ℕ :=
  sInf {d : ℕ | ∃ H : Finset (Finset (Fin n)),
    IsUniform r H ∧ IsShifted H ∧ H.card = F.card ∧ d = halfSymmDiff F H}

/-- Definitional unfolding of `distShifted`. -/
theorem distShifted_def {n : ℕ} (r : ℕ) (F : Finset (Finset (Fin n))) :
    distShifted r F = sInf {d : ℕ | ∃ H : Finset (Finset (Fin n)),
      IsUniform r H ∧ IsShifted H ∧ H.card = F.card ∧ d = halfSymmDiff F H} :=
  rfl

/-- Any `r`-uniform shifted family `H` of the same cardinality as `F` witnesses an upper bound
`distShifted r F ≤ halfSymmDiff F H`. -/
theorem distShifted_le {n r : ℕ} {F H : Finset (Finset (Fin n))}
    (hHu : IsUniform r H) (hHs : IsShifted H) (hcard : H.card = F.card) :
    distShifted r F ≤ halfSymmDiff F H :=
  Nat.sInf_le ⟨H, hHu, hHs, hcard, rfl⟩

/-- If `F` is already `r`-uniform and shifted, then `distShifted r F = 0`. -/
theorem distShifted_eq_zero_of_isShifted {n r : ℕ} {F : Finset (Finset (Fin n))}
    (hFu : IsUniform r F) (hFs : IsShifted F) :
    distShifted r F = 0 :=
  Nat.eq_zero_of_le_zero ((distShifted_le hFu hFs rfl).trans_eq (halfSymmDiff_self F))

/-! ### 6. Active-vertex-shrinking example -/

/-- Three-uniform family `{{1, 2, 3}, {1, 2, 4}}` on `Fin 5` illustrating active-vertex
shrinking under elementary shifts. -/
def vanishingExample : Finset (Finset (Fin 5)) :=
  {{1, 2, 3}, {1, 2, 4}}

/-- Family `{{0, 2, 3}, {0, 2, 4}}` on `Fin 5` obtained by shifting vertex `1` to `0` in every
member of `vanishingExample`. -/
def vanishingExampleShifted : Finset (Finset (Fin 5)) :=
  {{0, 2, 3}, {0, 2, 4}}

/-- Fully shifted three-uniform family `{{0, 1, 2}, {0, 1, 3}}` on `Fin 5` obtained by
completing compressions on `vanishingExample`. -/
def vanishingExampleCompressed : Finset (Finset (Fin 5)) :=
  {{0, 1, 2}, {0, 1, 3}}

/-- `vanishingExample` is `3`-uniform. -/
theorem isUniform_vanishingExample : IsUniform 3 vanishingExample := by
  decide

/-- `vanishingExample` has cardinality `2`. -/
theorem card_vanishingExample : vanishingExample.card = 2 := by
  decide

/-- Both members of `vanishingExample` admit the elementary shift `1 ↦ 0`. -/
theorem admissibleCount_vanishingExample_zero_one :
    admissibleCount vanishingExample 0 1 = 2 := by
  decide

/-- Neither member of `vanishingExample` has a successful elementary shift `1 ↦ 0`. -/
theorem successfulCount_vanishingExample_zero_one :
    successfulCount vanishingExample 0 1 = 0 := by
  decide

/-- Total shifting defect of `vanishingExample` across all pairs `i < j`. -/
theorem shdef_vanishingExample : shdef vanishingExample = 6 := by
  decide

/-- `vanishingExampleShifted` is `3`-uniform. -/
theorem isUniform_vanishingExampleShifted : IsUniform 3 vanishingExampleShifted := by
  decide

/-- The intermediate one-step compressed family `vanishingExampleShifted` is not yet shifted
because `{0, 2, 3}` admits the failed shift `2 ↦ 1`. -/
theorem not_isShifted_vanishingExampleShifted : ¬ IsShifted vanishingExampleShifted := by
  decide

/-- `vanishingExampleShifted` has cardinality `2`. -/
theorem card_vanishingExampleShifted : vanishingExampleShifted.card = 2 := by
  decide

/-- The exchange distance between `vanishingExample` and `vanishingExampleShifted` is `2`. -/
theorem halfSymmDiff_vanishingExample :
    halfSymmDiff vanishingExample vanishingExampleShifted = 2 := by
  decide

/-- Vertex `1` has degree `2` in `vanishingExample`. -/
theorem vertexDegree_vanishingExample_one : vertexDegree vanishingExample 1 = 2 := by
  decide

/-- Vertex `1` disappears from the active vertex set of `vanishingExampleShifted`. -/
theorem vertexDegree_vanishingExampleShifted_one :
    vertexDegree vanishingExampleShifted 1 = 0 := by
  decide

/-- `vanishingExampleCompressed` is `3`-uniform. -/
theorem isUniform_vanishingExampleCompressed : IsUniform 3 vanishingExampleCompressed := by
  decide

/-- `vanishingExampleCompressed` is shifted. -/
theorem isShifted_vanishingExampleCompressed : IsShifted vanishingExampleCompressed := by
  decide

/-- `vanishingExampleCompressed` has cardinality `2`. -/
theorem card_vanishingExampleCompressed : vanishingExampleCompressed.card = 2 := by
  decide

/-- The exchange distance between `vanishingExample` and `vanishingExampleCompressed` is `2`. -/
theorem halfSymmDiff_vanishingExampleCompressed :
    halfSymmDiff vanishingExample vanishingExampleCompressed = 2 := by
  decide

/-- Vertex `4` has degree `1` in `vanishingExample`. -/
theorem vertexDegree_vanishingExample_four : vertexDegree vanishingExample 4 = 1 := by
  decide

/-- Vertex `4` disappears from the active vertex set of `vanishingExampleCompressed`. -/
theorem vertexDegree_vanishingExampleCompressed_four :
    vertexDegree vanishingExampleCompressed 4 = 0 := by
  decide

/-! ### 7. The closed defect formula -/

/-- The weighted vertex-degree sum `∑ v : Fin n, v.1 * vertexDegree F v` of a set family `F`.
-/
def weightedDegreeSum {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ :=
  ∑ v : Fin n, v.1 * vertexDegree F v

/-- Definitional unfolding of `weightedDegreeSum`. -/
theorem weightedDegreeSum_def {n : ℕ} (F : Finset (Finset (Fin n))) :
    weightedDegreeSum F = ∑ v : Fin n, v.1 * vertexDegree F v := rfl

private lemma card_lt_eq_val {n : ℕ} (j : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ i < j).card = j.1 := by
  rw [← Fintype.card_fin j.1, ← Finset.card_univ]
  refine Finset.card_bij (fun (i : Fin n) (hi : i ∈ Finset.univ.filter (· < j)) ↦
      (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin j.1))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro a _ b _ hab
    exact Fin.ext (Fin.mk.inj hab)
  · intro k _
    exact ⟨⟨k.1, k.2.trans j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩

private lemma card_orderedPairsLt_snd_mem_eq_sum {n : ℕ} (A : Finset (Fin n))
    (P : Fin n → Prop) [DecidablePred P] :
    ((orderedPairsLt n).filter fun p ↦ p.2 ∈ A ∧ P p.1).card =
      ∑ j ∈ A, ((Finset.univ.filter fun i : Fin n ↦ i < j).filter P).card := by
  have hdisj : (A : Set (Fin n)).PairwiseDisjoint fun j ↦
      ((Finset.univ.filter fun i : Fin n ↦ i < j).filter P).map
        ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp hp₁
    obtain ⟨i₂, _, heq⟩ := Finset.mem_map.mp hp₂
    exact hne (Prod.ext_iff.mp heq).2.symm
  have hunion :
      (orderedPairsLt n).filter (fun p ↦ p.2 ∈ A ∧ P p.1) =
        A.biUnion fun j ↦
          ((Finset.univ.filter fun i : Fin n ↦ i < j).filter P).map
            ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, mem_orderedPairsLt_iff, Finset.mem_biUnion, Finset.mem_map,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hij, hjA, hiP⟩
      exact ⟨j, hjA, i, ⟨hij, hiP⟩, rfl⟩
    · rintro ⟨j', hj'A, i', ⟨hij', hi'P⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
      exact ⟨hij', hj'A, hi'P⟩
  rw [hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.card_map _

private lemma card_orderedPairsLt_mem_mem_eq_choose {n : ℕ} (A : Finset (Fin n)) :
    ((orderedPairsLt n).filter fun p ↦ p.1 ∈ A ∧ p.2 ∈ A).card = Nat.choose A.card 2 := by
  rw [← Finset.card_powersetCard 2 A]
  refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, mem_orderedPairsLt_iff] at hp
    obtain ⟨hp12, hp1A, hp2A⟩ := hp
    refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hp12.ne⟩
    exact Finset.insert_subset_iff.mpr ⟨hp1A, Finset.singleton_subset_iff.mpr hp2A⟩
  · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
    rw [Finset.mem_filter, mem_orderedPairsLt_iff] at h₁ h₂
    have hij₁ : i₁ < j₁ := h₁.1
    have hij₂ : i₂ < j₂ := h₂.1
    have hi₁ : i₁ ∈ ({i₂, j₂} : Finset (Fin n)) := by
      rw [← heq]
      exact Finset.mem_insert_self i₁ {j₁}
    have hj₁ : j₁ ∈ ({i₂, j₂} : Finset (Fin n)) := by
      rw [← heq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁ hj₁
    rcases hi₁ with rfl | rfl <;> rcases hj₁ with rfl | rfl
    · exact absurd rfl hij₁.ne
    · rfl
    · exact absurd (hij₂.trans hij₁) (lt_irrefl _)
    · exact absurd rfl hij₁.ne
  · intro P hP
    obtain ⟨hPA, hP2⟩ := Finset.mem_powersetCard.mp hP
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP2
    have hxA : x ∈ A := hPA (Finset.mem_insert_self x {y})
    have hyA : y ∈ A := hPA (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact ⟨(x, y), Finset.mem_filter.mpr ⟨mem_orderedPairsLt_iff.mpr hlt, hxA, hyA⟩, rfl⟩
    · exact absurd rfl hxy
    · refine ⟨(y, x), Finset.mem_filter.mpr ⟨mem_orderedPairsLt_iff.mpr hgt, hyA, hxA⟩, ?_⟩
      exact Finset.pair_comm y x

private lemma card_admissible_add_choose {n : ℕ} (A : Finset (Fin n)) :
    ((orderedPairsLt n).filter fun p ↦ p.2 ∈ A ∧ p.1 ∉ A).card + Nat.choose A.card 2 =
      ∑ j ∈ A, j.1 := by
  have h1 := card_orderedPairsLt_snd_mem_eq_sum A (fun i ↦ i ∉ A)
  have h2 : ((orderedPairsLt n).filter fun p ↦ p.1 ∈ A ∧ p.2 ∈ A).card =
      ∑ j ∈ A, ((Finset.univ.filter fun i : Fin n ↦ i < j).filter (· ∈ A)).card := by
    have heq : ((orderedPairsLt n).filter fun p ↦ p.1 ∈ A ∧ p.2 ∈ A) =
        ((orderedPairsLt n).filter fun p ↦ p.2 ∈ A ∧ p.1 ∈ A) := by
      ext p
      simp only [Finset.mem_filter, and_comm]
    rw [heq, card_orderedPairsLt_snd_mem_eq_sum A (fun i ↦ i ∈ A)]
  rw [h1, ← card_orderedPairsLt_mem_mem_eq_choose A, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [add_comm, Finset.card_filter_add_card_filter_not, card_lt_eq_val]

/-- Double counting of admissible shifts: for any `r`-uniform family `F`, the total number of
admissible shifts plus `Nat.choose r 2 * F.card` equals `weightedDegreeSum F`. -/
theorem sum_admissibleCount_add_choose {n r : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsUniform r F) :
    (∑ p ∈ orderedPairsLt n, admissibleCount F p.1 p.2) + Nat.choose r 2 * F.card =
      weightedDegreeSum F := by
  have hadm :
      (∑ p ∈ orderedPairsLt n, admissibleCount F p.1 p.2) =
        ∑ A ∈ F, ((orderedPairsLt n).filter fun p ↦ p.2 ∈ A ∧ p.1 ∉ A).card := by
    simp only [admissibleCount_eq_card_filter, Finset.card_filter]
    rw [Finset.sum_comm]
  have hchoose : Nat.choose r 2 * F.card = ∑ A ∈ F, Nat.choose A.card 2 := by
    calc
      Nat.choose r 2 * F.card
        = ∑ _A ∈ F, Nat.choose r 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ A ∈ F, Nat.choose A.card 2 :=
          Finset.sum_congr rfl fun A hA ↦ by rw [hF A hA]
  have hwdeg : weightedDegreeSum F = ∑ A ∈ F, ∑ j ∈ A, j.1 := by
    rw [weightedDegreeSum_def]
    have hdeg : ∀ j : Fin n, j.1 * vertexDegree F j = ∑ A ∈ F, if j ∈ A then j.1 else 0 := by
      intro j
      rw [vertexDegree_eq_card_filter, Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      split_ifs <;> simp
    simp_rw [hdeg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hadm, hchoose, hwdeg, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun A _ ↦ card_admissible_add_choose A

private lemma sdiff_elementaryShift_left {n : ℕ} {i j : Fin n} {A : Finset (Fin n)}
    (hj : j ∈ A) (hi : i ∉ A) :
    A \ elementaryShift i j A = {j} := by
  ext x
  simp only [elementaryShift_apply, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hxA, hnot⟩
    by_cases hxj : x = j
    · exact hxj
    · exact absurd (Or.inr ⟨hxj, hxA⟩) hnot
  · rintro rfl
    exact ⟨hj, fun h ↦ h.elim (fun hji ↦ hi (hji ▸ hj)) fun ⟨hjj, _⟩ ↦ hjj rfl⟩

private lemma sdiff_elementaryShift_right {n : ℕ} {i j : Fin n} {A : Finset (Fin n)}
    (hi : i ∉ A) :
    elementaryShift i j A \ A = {i} := by
  ext x
  simp only [elementaryShift_apply, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
    Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | ⟨_, hxA⟩, hxnotA⟩
    · rfl
    · exact absurd hxA hxnotA
  · rintro rfl
    exact ⟨Or.inl rfl, hi⟩

private lemma inter_elementaryShift_self {n : ℕ} {i j : Fin n} {A : Finset (Fin n)}
    (hi : i ∉ A) :
    A ∩ elementaryShift i j A = A.erase j := by
  ext x
  simp only [elementaryShift_apply, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨hxA, rfl | ⟨hxj, _⟩⟩
    · exact absurd hxA hi
    · exact ⟨hxj, hxA⟩
  · rintro ⟨hxj, hxA⟩
    exact ⟨hxA, Or.inr ⟨hxj, hxA⟩⟩

/-- Bijection between successful elementary shifts and ridge-adjacent unordered pairs: for any
`r`-uniform family `F` with `2 ≤ r`, the sum of `successfulCount F p.1 p.2` over `p` with
`p.1 < p.2` equals `adjCount r F`. -/
theorem sum_successfulCount_eq_adjCount {n r : ℕ} (hr : 2 ≤ r) {F : Finset (Finset (Fin n))}
    (hF : IsUniform r F) :
    (∑ p ∈ orderedPairsLt n, successfulCount F p.1 p.2) = adjCount r F := by
  let S : Finset (Σ _p : Fin n × Fin n, Finset (Fin n)) :=
    (orderedPairsLt n).sigma fun p ↦
      F.filter fun A ↦ p.2 ∈ A ∧ p.1 ∉ A ∧ elementaryShift p.1 p.2 A ∈ F
  have hS : (∑ p ∈ orderedPairsLt n, successfulCount F p.1 p.2) = S.card := by
    rw [Finset.card_sigma]
    rfl
  let U : Finset (Finset (Finset (Fin n))) :=
    (F.powersetCard 2).filter fun P ↦ ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ (A ∩ B).card = r - 1
  have hU : adjCount r F = U.card := rfl
  rw [hS, hU]
  refine Finset.card_bij (fun x _ ↦ {x.2, elementaryShift x.1.1 x.1.2 x.2}) ?_ ?_ ?_
  · rintro ⟨⟨i, j⟩, A⟩ hx
    simp only [Finset.mem_sigma, mem_orderedPairsLt_iff, Finset.mem_filter, S] at hx
    obtain ⟨_, hAF, hj, hi, hBF⟩ := hx
    set B := elementaryShift i j A
    have hne : A ≠ B := fun h ↦ hi (h ▸ mem_elementaryShift_self i j A)
    have hsub : ({A, B} : Finset (Finset (Fin n))) ⊆ F :=
      Finset.insert_subset_iff.mpr ⟨hAF, Finset.singleton_subset_iff.mpr hBF⟩
    have hinter : (A ∩ B).card = r - 1 := by
      rw [inter_elementaryShift_self hi, Finset.card_erase_of_mem hj, hF A hAF]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hsub, Finset.card_pair hne⟩,
        A, Finset.mem_insert_self A {B}, B, Finset.mem_insert_of_mem (Finset.mem_singleton_self B),
        hne, hinter⟩
  · rintro ⟨⟨i₁, j₁⟩, A₁⟩ hx₁ ⟨⟨i₂, j₂⟩, A₂⟩ hx₂ heq
    simp only [Finset.mem_sigma, mem_orderedPairsLt_iff, Finset.mem_filter, S] at hx₁ hx₂
    obtain ⟨hij₁, _, hj₁, hi₁, _⟩ := hx₁
    obtain ⟨hij₂, _, hj₂, hi₂, _⟩ := hx₂
    let B₁ := elementaryShift i₁ j₁ A₁
    let B₂ := elementaryShift i₂ j₂ A₂
    have hB₁ : elementaryShift i₁ j₁ A₁ = B₁ := rfl
    have hB₂ : elementaryShift i₂ j₂ A₂ = B₂ := rfl
    change ({A₁, B₁} : Finset (Finset (Fin n))) = {A₂, B₂} at heq
    have hne₁ : A₁ ≠ B₁ := fun h ↦ hi₁ (h ▸ mem_elementaryShift_self i₁ j₁ A₁)
    have hne₂ : A₂ ≠ B₂ := fun h ↦ hi₂ (h ▸ mem_elementaryShift_self i₂ j₂ A₂)
    have hA₁mem : A₁ ∈ ({A₂, B₂} : Finset (Finset (Fin n))) := by
      rw [← heq]
      exact Finset.mem_insert_self A₁ {B₁}
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA₁mem
    rcases hA₁mem with hAA | hAB
    · have hBB : B₁ = B₂ := by
        have hB₁mem : B₁ ∈ ({A₂, B₂} : Finset (Finset (Fin n))) := by
          rw [← heq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self B₁)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hB₁mem
        exact hB₁mem.resolve_left (fun h ↦ hne₁ (hAA.trans h.symm))
      have hj_eq : ({j₁} : Finset (Fin n)) = {j₂} := by
        rw [← sdiff_elementaryShift_left hj₁ hi₁, ← sdiff_elementaryShift_left hj₂ hi₂,
          hB₁, hB₂, hAA, hBB]
      have hi_eq : ({i₁} : Finset (Fin n)) = {i₂} := by
        rw [← sdiff_elementaryShift_right hi₁, ← sdiff_elementaryShift_right hi₂,
          hB₁, hB₂, hAA, hBB]
      have hj' : j₁ = j₂ := Finset.singleton_injective hj_eq
      have hi' : i₁ = i₂ := Finset.singleton_injective hi_eq
      subst hAA hi' hj'
      rfl
    · have hBA : B₁ = A₂ := by
        have hB₁mem : B₁ ∈ ({A₂, B₂} : Finset (Finset (Fin n))) := by
          rw [← heq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self B₁)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hB₁mem
        exact hB₁mem.resolve_right (fun h ↦ hne₁ (hAB.trans h.symm))
      have hji : ({j₁} : Finset (Fin n)) = {i₂} := by
        rw [← sdiff_elementaryShift_left hj₁ hi₁, ← sdiff_elementaryShift_right hi₂,
          hB₁, hB₂, hAB, hBA]
      have hij : ({i₁} : Finset (Fin n)) = {j₂} := by
        rw [← sdiff_elementaryShift_right hi₁, ← sdiff_elementaryShift_left hj₂ hi₂,
          hB₁, hB₂, hAB, hBA]
      have h1 : j₁ = i₂ := Finset.singleton_injective hji
      have h2 : i₁ = j₂ := Finset.singleton_injective hij
      exact absurd (hij₁.trans (h1 ▸ hij₂)) (h2 ▸ lt_irrefl i₁)
  · intro P hP
    obtain ⟨hPpow, A', hA'P, B', hB'P, hAB', hinter'⟩ := Finset.mem_filter.mp hP
    obtain ⟨hPF, hP2⟩ := Finset.mem_powersetCard.mp hPpow
    obtain ⟨X, Y, hXY, rfl⟩ := Finset.card_eq_two.mp hP2
    have hXF : X ∈ F := hPF (Finset.mem_insert_self X {Y})
    have hYF : Y ∈ F := hPF (Finset.mem_insert_of_mem (Finset.mem_singleton_self Y))
    have hinter : (X ∩ Y).card = r - 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA'P hB'P
      rcases hA'P with rfl | rfl <;> rcases hB'P with rfl | rfl
      · exact absurd rfl hAB'
      · exact hinter'
      · rw [Finset.inter_comm]; exact hinter'
      · exact absurd rfl hAB'
    have hXcard : X.card = r := hF X hXF
    have hYcard : Y.card = r := hF Y hYF
    have h1 : (X \ Y).card = 1 := by
      have hsum := Finset.card_sdiff_add_card_inter X Y
      omega
    have h2 : (Y \ X).card = 1 := by
      have hsum := Finset.card_sdiff_add_card_inter Y X
      rw [Finset.inter_comm] at hsum
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h2
    have hxXY : x ∈ X \ Y := hx ▸ Finset.mem_singleton_self x
    have hyYX : y ∈ Y \ X := hy ▸ Finset.mem_singleton_self y
    obtain ⟨hxX, hxY⟩ := Finset.mem_sdiff.mp hxXY
    obtain ⟨hyY, hyX⟩ := Finset.mem_sdiff.mp hyYX
    have hxy_ne : x ≠ y := fun h ↦ hyX (h ▸ hxX)
    have hshift_y : elementaryShift y x X = Y := by
      ext z
      simp only [elementaryShift_apply, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hzx, hzX⟩)
        · exact hyY
        · by_contra hzY
          have hzXY : z ∈ X \ Y := Finset.mem_sdiff.mpr ⟨hzX, hzY⟩
          rw [hx, Finset.mem_singleton] at hzXY
          exact hzx hzXY
      · intro hzY
        by_cases hzX : z ∈ X
        · exact Or.inr ⟨fun hzx ↦ hxY (hzx ▸ hzY), hzX⟩
        · have hzYX : z ∈ Y \ X := Finset.mem_sdiff.mpr ⟨hzY, hzX⟩
          rw [hy, Finset.mem_singleton] at hzYX
          exact Or.inl hzYX
    have hshift_x : elementaryShift x y Y = X := by
      ext z
      simp only [elementaryShift_apply, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hzy, hzY⟩)
        · exact hxX
        · by_contra hzX
          have hzYX : z ∈ Y \ X := Finset.mem_sdiff.mpr ⟨hzY, hzX⟩
          rw [hy, Finset.mem_singleton] at hzYX
          exact hzy hzYX
      · intro hzX
        by_cases hzY : z ∈ Y
        · exact Or.inr ⟨fun hzy ↦ hyX (hzy ▸ hzX), hzY⟩
        · have hzXY : z ∈ X \ Y := Finset.mem_sdiff.mpr ⟨hzX, hzY⟩
          rw [hx, Finset.mem_singleton] at hzXY
          exact Or.inl hzXY
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · refine ⟨⟨(x, y), Y⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, mem_orderedPairsLt_iff, Finset.mem_filter, S]
        exact ⟨hlt, hYF, hyY, hxY, hshift_x ▸ hXF⟩
      · dsimp only
        rw [hshift_x, Finset.pair_comm Y X]
    · exact absurd rfl hxy_ne
    · refine ⟨⟨(y, x), X⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, mem_orderedPairsLt_iff, Finset.mem_filter, S]
        exact ⟨hgt, hXF, hxX, hyX, hshift_y ▸ hYF⟩
      · dsimp only
        rw [hshift_y]

/-- Additive form of the closed defect formula: for any `r`-uniform family `F` with `2 ≤ r`,
`shdef F + Nat.choose r 2 * F.card + adjCount r F = weightedDegreeSum F`. -/
theorem shdef_add_choose_add_adjCount {n r : ℕ} (hr : 2 ≤ r) {F : Finset (Finset (Fin n))}
    (hF : IsUniform r F) :
    shdef F + Nat.choose r 2 * F.card + adjCount r F = weightedDegreeSum F := by
  have hsum :
      shdef F + ∑ p ∈ orderedPairsLt n, successfulCount F p.1 p.2 =
        ∑ p ∈ orderedPairsLt n, admissibleCount F p.1 p.2 := by
    rw [shdef_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact Nat.sub_add_cancel (successfulCount_le_admissibleCount F p.1 p.2)
  rw [sum_successfulCount_eq_adjCount hr hF] at hsum
  have hadm := sum_admissibleCount_add_choose hF
  omega

/-- Natural-number subtraction form of the closed defect formula for `r`-uniform families with
`2 ≤ r`. -/
theorem shdef_eq_nat {n r : ℕ} (hr : 2 ≤ r) {F : Finset (Finset (Fin n))}
    (hF : IsUniform r F) :
    shdef F = weightedDegreeSum F - Nat.choose r 2 * F.card - adjCount r F := by
  have h := shdef_add_choose_add_adjCount hr hF
  omega

/-- Integer form of the closed defect formula for `r`-uniform families with `2 ≤ r`. -/
theorem shdef_eq_int {n r : ℕ} (hr : 2 ≤ r) {F : Finset (Finset (Fin n))}
    (hF : IsUniform r F) :
    (shdef F : ℤ) =
      (weightedDegreeSum F : ℤ) - (Nat.choose r 2 * F.card : ℤ) - (adjCount r F : ℤ) := by
  have h :
      (shdef F : ℤ) + (Nat.choose r 2 * F.card : ℤ) + (adjCount r F : ℤ) =
        (weightedDegreeSum F : ℤ) := by
    exact_mod_cast shdef_add_choose_add_adjCount hr hF
  omega

/-- Real-number form of the closed defect formula for `r`-uniform families with `2 ≤ r`. -/
theorem shdef_eq_real {n r : ℕ} (hr : 2 ≤ r) {F : Finset (Finset (Fin n))}
    (hF : IsUniform r F) :
    (shdef F : ℝ) =
      (weightedDegreeSum F : ℝ) - (Nat.choose r 2 * F.card : ℝ) - (adjCount r F : ℝ) := by
  have h :
      (shdef F : ℝ) + (Nat.choose r 2 * F.card : ℝ) + (adjCount r F : ℝ) =
        (weightedDegreeSum F : ℝ) := by
    exact_mod_cast shdef_add_choose_add_adjCount hr hF
  linarith

end Papers.arxiv_2608_15358
