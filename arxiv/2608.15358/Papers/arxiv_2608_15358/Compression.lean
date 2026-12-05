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

public import Papers.arxiv_2608_15358.Defect
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Full Compression and Quantitative Stability of Shifted Families

Full `(i, j)`-compression of uniform set families on `Fin n`, preservation of cardinality and
uniformity, degree and symmetric-difference identities, monotonicity of the ridge-adjacency count
`adjCount`, decrease of the shifting defect `shdef` and vertex weight `weight`, termination of
nontrivial compression sequences, the quantitative stability bound `distShifted r F ≤ shdef F`,
sharpness examples on `Fin 3` and `Fin 5`, and unbounded singleton gap witnesses.

## Main declarations

- `movedSet`, `movedSet_def`, `mem_movedSet_iff`, `keptSet`, `keptSet_def`, `mem_keptSet_iff`,
  `compression`, `compression_def`, `compression_empty`, `isUniform_compression`: full
  `(i, j)`-compression and uniformity preservation.
- `card_movedSet_eq`, `disjoint_image_movedSet_self`, `disjoint_keptSet_image_movedSet`,
  `card_compression`, `vertexDegree_compression_left`, `card_movedSet_le_vertexDegree_right`,
  `vertexDegree_compression_right`, `vertexDegree_compression_of_ne`,
  `halfSymmDiff_self_compression`: cardinality, disjointness, vertex degrees, and exchange
  distance under compression.
- `adjCount_le_adjCount_compression`: monotonicity of `adjCount` under compression for `i < j`.
- `weightedDegreeSum_compression_add`, `shdef_compression_add_le`,
  `shdef_compression_add_card_le`: defect drop under compression.
- `weight`, `weight_def`, `weight_empty`, `weight_singleton`, `weight_compression_add`,
  `weight_compression_lt`, `isShifted_iff_forall_movedSet_empty`,
  `not_exists_infinite_nontrivial_compression`: vertex weight and termination of nontrivial
  compressions.
- `exists_shifted_stability_nat`, `exists_shifted_stability`,
  `exists_shifted_halfSymmDiff_le_shdef`, `exists_shifted_halfSymmDiff_le_shdef_real`,
  `distShifted_le_shdef`, `distShifted_le_shdef_real`, `exists_eq_distShifted`,
  `distShifted_eq_zero_iff`: quantitative stability theorem and exact attainment of distance to
  shiftedness.
- `compression_vanishingExample_zero_one`, `sharpExampleTwo`, `sharpExampleThree`,
  `shdef_singleton_eq`, `distShifted_singleton_le_one`, `exists_singleton_gap_ge`: compression and
  sharpness witnesses and unbounded singleton gap.

## Source correspondence

From `stability_1_.tex` (arXiv:2608.15358v1):

- Section 2: `compression_vanishingExample_zero_one`.
- Section 4:
  - `\label{def:compression}`: `movedSet`, `keptSet`, `compression`, `isUniform_compression`.
  - `\label{lem:basic}`: `card_movedSet_eq`, `disjoint_image_movedSet_self`,
    `disjoint_keptSet_image_movedSet`, `card_compression`, `vertexDegree_compression_left`,
    `card_movedSet_le_vertexDegree_right`, `vertexDegree_compression_right`,
    `vertexDegree_compression_of_ne`, `halfSymmDiff_self_compression`.
  - `\label{lem:Amonotone}`: `adjCount_le_adjCount_compression`.
  - `\label{prop:drop}`: `weightedDegreeSum_compression_add`, `shdef_compression_add_le`,
    `shdef_compression_add_card_le`.
  - `\label{def:weight}` and `\label{lem:termination}`: `weight`, `weight_compression_add`,
    `weight_compression_lt`, `isShifted_iff_forall_movedSet_empty`,
    `not_exists_infinite_nontrivial_compression`.
- Section 5:
  - `\label{thm:stability}` and `\label{thm:introA}`: `exists_shifted_stability_nat`,
    `exists_shifted_stability`, `exists_shifted_halfSymmDiff_le_shdef`,
    `exists_shifted_halfSymmDiff_le_shdef_real`, `distShifted_le_shdef`,
    `distShifted_le_shdef_real`, `exists_eq_distShifted`, `distShifted_eq_zero_iff`.
  - `\label{rmk:sharp}`: `sharpExampleTwo`, `isUniform_sharpExampleTwo`,
    `shdef_sharpExampleTwo`, `distShifted_sharpExampleTwo`, `sharpExampleThree`,
    `isUniform_sharpExampleThree`, `shdef_sharpExampleThree`, `distShifted_sharpExampleThree`.
  - `\label{rmk:gap}`: `shdef_singleton_eq`, `distShifted_singleton_le_one`,
    `exists_singleton_gap_ge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15358

/-! ### 1. Full compression -/

/-- The sub-family of members of `F` on which the elementary shift `j ↦ i` is admissible and
fails, i.e., `j ∈ A`, `i ∉ A`, and `elementaryShift i j A ∉ F`. -/
def movedSet {n : ℕ} (F : Finset (Finset (Fin n))) (i j : Fin n) : Finset (Finset (Fin n)) :=
  F.filter fun A ↦ j ∈ A ∧ i ∉ A ∧ elementaryShift i j A ∉ F

/-- Definitional unfolding of `movedSet`. -/
theorem movedSet_def {n : ℕ} (F : Finset (Finset (Fin n))) (i j : Fin n) :
    movedSet F i j = F.filter fun A ↦ j ∈ A ∧ i ∉ A ∧ elementaryShift i j A ∉ F :=
  rfl

/-- Membership characterization for `movedSet`. -/
@[simp, grind =]
theorem mem_movedSet_iff {n : ℕ} {F : Finset (Finset (Fin n))} {i j : Fin n}
    {A : Finset (Fin n)} :
    A ∈ movedSet F i j ↔ A ∈ F ∧ j ∈ A ∧ i ∉ A ∧ elementaryShift i j A ∉ F := by
  rw [movedSet_def, Finset.mem_filter]

/-- The sub-family of members of `F` left fixed by the `(i, j)`-compression, defined as
`F \ movedSet F i j`. -/
def keptSet {n : ℕ} (F : Finset (Finset (Fin n))) (i j : Fin n) : Finset (Finset (Fin n)) :=
  F \ movedSet F i j

/-- Definitional unfolding of `keptSet`. -/
theorem keptSet_def {n : ℕ} (F : Finset (Finset (Fin n))) (i j : Fin n) :
    keptSet F i j = F \ movedSet F i j :=
  rfl

/-- Membership characterization for `keptSet`. -/
@[simp, grind =]
theorem mem_keptSet_iff {n : ℕ} {F : Finset (Finset (Fin n))} {i j : Fin n}
    {A : Finset (Fin n)} :
    A ∈ keptSet F i j ↔ A ∈ F ∧ (j ∈ A → i ∉ A → elementaryShift i j A ∈ F) := by
  rw [keptSet_def, Finset.mem_sdiff, mem_movedSet_iff]
  tauto

/-- The full `(i, j)`-compression of `F`, replacing every member of `movedSet F i j` by its
elementary shift `elementaryShift i j A` while keeping `keptSet F i j` fixed. -/
def compression {n : ℕ} (F : Finset (Finset (Fin n))) (i j : Fin n) :
    Finset (Finset (Fin n)) :=
  keptSet F i j ∪ (movedSet F i j).image (elementaryShift i j)

/-- Definitional unfolding of `compression`. -/
theorem compression_def {n : ℕ} (F : Finset (Finset (Fin n))) (i j : Fin n) :
    compression F i j = keptSet F i j ∪ (movedSet F i j).image (elementaryShift i j) :=
  rfl

/-- Full compression of the empty family is empty. -/
@[simp, grind =]
theorem compression_empty {n : ℕ} (i j : Fin n) :
    compression (∅ : Finset (Finset (Fin n))) i j = ∅ := by
  simp [compression_def, keptSet_def, movedSet_def]

/-- Full compression preserves `r`-uniformity. -/
theorem isUniform_compression {n r : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsUniform r F) (i j : Fin n) :
    IsUniform r (compression F i j) := by
  rw [isUniform_iff]
  intro B hB
  rw [compression_def, Finset.mem_union, Finset.mem_image] at hB
  rcases hB with hBkept | ⟨A, hAmov, rfl⟩
  · rw [mem_keptSet_iff] at hBkept
    exact hF B hBkept.1
  · rw [mem_movedSet_iff] at hAmov
    obtain ⟨hAF, hjA, hiA, _⟩ := hAmov
    rw [card_elementaryShift hjA hiA]
    exact hF A hAF

/-! ### 2. Basic properties of compression -/

private lemma movedSet_subset {n : ℕ} (F : Finset (Finset (Fin n))) (i j : Fin n) :
    movedSet F i j ⊆ F := by
  rw [movedSet_def]
  exact Finset.filter_subset _ F

private lemma injOn_elementaryShift_movedSet {n : ℕ} (F : Finset (Finset (Fin n)))
    (i j : Fin n) :
    Set.InjOn (elementaryShift i j) (movedSet F i j) := by
  intro A hA B hB hab
  rw [Finset.mem_coe, mem_movedSet_iff] at hA hB
  have hA' := elementaryShift_invol hA.2.1 hA.2.2.1
  have hB' := elementaryShift_invol hB.2.1 hB.2.2.1
  rw [hab, hB'] at hA'
  exact hA'.symm

/-- The number of members moved by full `(i, j)`-compression equals the difference between the
admissible shift count and the successful shift count. -/
theorem card_movedSet_eq {n : ℕ} (F : Finset (Finset (Fin n))) (i j : Fin n) :
    (movedSet F i j).card = admissibleCount F i j - successfulCount F i j := by
  let S := F.filter fun A ↦ j ∈ A ∧ i ∉ A
  have hS : S.card = admissibleCount F i j := (admissibleCount_eq_card_filter F i j).symm
  have hsuc : (S.filter fun A ↦ elementaryShift i j A ∈ F).card = successfulCount F i j := by
    rw [successfulCount_eq_card_filter]
    congr 1
    ext A
    simp only [Finset.mem_filter, S]
    tauto
  have hmov : (S.filter fun A ↦ ¬ (elementaryShift i j A ∈ F)).card = (movedSet F i j).card := by
    rw [movedSet_def]
    congr 1
    ext A
    simp only [Finset.mem_filter, S]
    tauto
  have hpart :
      (S.filter fun A ↦ elementaryShift i j A ∈ F).card +
          (S.filter fun A ↦ ¬ (elementaryShift i j A ∈ F)).card =
        S.card :=
    Finset.card_filter_add_card_filter_not (fun A ↦ elementaryShift i j A ∈ F)
  rw [hsuc, hmov, hS] at hpart
  omega

/-- The shifted images of moved sets are disjoint from the original family `F`. -/
theorem disjoint_image_movedSet_self {n : ℕ} (F : Finset (Finset (Fin n))) (i j : Fin n) :
    Disjoint ((movedSet F i j).image (elementaryShift i j)) F := by
  rw [Finset.disjoint_left]
  intro B hB hBF
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
  rw [mem_movedSet_iff] at hA
  exact hA.2.2.2 hBF

/-- The kept sub-family and the shifted image of the moved sub-family are disjoint. -/
theorem disjoint_keptSet_image_movedSet {n : ℕ} (F : Finset (Finset (Fin n))) (i j : Fin n) :
    Disjoint (keptSet F i j) ((movedSet F i j).image (elementaryShift i j)) := by
  rw [keptSet_def]
  exact (disjoint_image_movedSet_self F i j).symm.mono_left Finset.sdiff_subset

/-- Full `(i, j)`-compression preserves the cardinality of `F`. -/
theorem card_compression {n : ℕ} (F : Finset (Finset (Fin n))) (i j : Fin n) :
    (compression F i j).card = F.card := by
  rw [compression_def, Finset.card_union_of_disjoint (disjoint_keptSet_image_movedSet F i j),
    Finset.card_image_of_injOn (injOn_elementaryShift_movedSet F i j), keptSet_def]
  have hinter : F ∩ movedSet F i j = movedSet F i j :=
    Finset.inter_eq_right.mpr (movedSet_subset F i j)
  have hsum := Finset.card_sdiff_add_card_inter F (movedSet F i j)
  rw [hinter] at hsum
  exact hsum

/-- The number of moved sets is at most the degree of vertex `j` in `F`. -/
theorem card_movedSet_le_vertexDegree_right {n : ℕ} (F : Finset (Finset (Fin n)))
    (i j : Fin n) :
    (movedSet F i j).card ≤ vertexDegree F j := by
  rw [vertexDegree_eq_card_filter]
  refine Finset.card_le_card fun A hA ↦ ?_
  rw [mem_movedSet_iff] at hA
  exact Finset.mem_filter.mpr ⟨hA.1, hA.2.1⟩

/-- For `i < j`, full `(i, j)`-compression decreases the degree of `j` by `(movedSet F i j).card`.
-/
theorem vertexDegree_compression_right {n : ℕ} (F : Finset (Finset (Fin n))) {i j : Fin n}
    (hij : i < j) :
    vertexDegree (compression F i j) j = vertexDegree F j - (movedSet F i j).card := by
  rw [vertexDegree_eq_card_filter, compression_def, Finset.filter_union]
  have himg : ((movedSet F i j).image (elementaryShift i j)).filter (j ∈ ·) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro B hB
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hB
    exact notMem_elementaryShift_of_ne hij.ne A
  have hkept : (keptSet F i j).filter (j ∈ ·) = (F.filter (j ∈ ·)) \ movedSet F i j := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_sdiff, mem_keptSet_iff, mem_movedSet_iff]
    tauto
  have hsub : movedSet F i j ⊆ F.filter (j ∈ ·) := by
    intro A hA
    rw [mem_movedSet_iff] at hA
    exact Finset.mem_filter.mpr ⟨hA.1, hA.2.1⟩
  have hsum := Finset.card_sdiff_add_card_inter (F.filter (j ∈ ·)) (movedSet F i j)
  rw [Finset.inter_eq_right.mpr hsub, ← vertexDegree_eq_card_filter] at hsum
  rw [himg, Finset.union_empty, hkept]
  omega

/-- Full `(i, j)`-compression leaves the degree of every vertex `v ∉ {i, j}` unchanged. -/
theorem vertexDegree_compression_of_ne {n : ℕ} (F : Finset (Finset (Fin n)))
    {i j v : Fin n} (hvi : v ≠ i) (hvj : v ≠ j) :
    vertexDegree (compression F i j) v = vertexDegree F v := by
  have hv_shift : ∀ A : Finset (Fin n), v ∈ elementaryShift i j A ↔ v ∈ A := by
    intro A
    rw [elementaryShift_apply, Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [vertexDegree_eq_card_filter, compression_def, Finset.filter_union]
  have hdisj :
      Disjoint ((keptSet F i j).filter (v ∈ ·))
        (((movedSet F i j).image (elementaryShift i j)).filter (v ∈ ·)) :=
    Finset.disjoint_filter_filter (disjoint_keptSet_image_movedSet F i j)
  have himg :
      ((movedSet F i j).image (elementaryShift i j)).filter (v ∈ ·) =
        ((movedSet F i j).filter (v ∈ ·)).image (elementaryShift i j) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨A, hA, rfl⟩, hvB⟩
      exact ⟨A, ⟨hA, (hv_shift A).mp hvB⟩, rfl⟩
    · rintro ⟨A, ⟨hA, hvA⟩, rfl⟩
      exact ⟨⟨A, hA, rfl⟩, (hv_shift A).mpr hvA⟩
  have hinj : Set.InjOn (elementaryShift i j) ((movedSet F i j).filter (v ∈ ·)) :=
    (injOn_elementaryShift_movedSet F i j).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hkept :
      (keptSet F i j).filter (v ∈ ·) =
        (F.filter (v ∈ ·)) \ ((movedSet F i j).filter (v ∈ ·)) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_sdiff, mem_keptSet_iff, mem_movedSet_iff]
    tauto
  have hsub : (movedSet F i j).filter (v ∈ ·) ⊆ F.filter (v ∈ ·) :=
    Finset.filter_subset_filter _ (movedSet_subset F i j)
  have hsum := Finset.card_sdiff_add_card_inter (F.filter (v ∈ ·)) ((movedSet F i j).filter (v ∈ ·))
  rw [Finset.inter_eq_right.mpr hsub, ← vertexDegree_eq_card_filter] at hsum
  rw [Finset.card_union_of_disjoint hdisj, himg, Finset.card_image_of_injOn hinj, hkept]
  exact hsum

private lemma sum_vertexDegree_eq_sum_card {n : ℕ} (G : Finset (Finset (Fin n))) :
    ∑ v : Fin n, vertexDegree G v = ∑ A ∈ G, A.card := by
  simp only [vertexDegree_eq_card_filter, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma sum_card_compression {n : ℕ} (F : Finset (Finset (Fin n))) (i j : Fin n) :
    ∑ A ∈ compression F i j, A.card = ∑ A ∈ F, A.card := by
  rw [compression_def, Finset.sum_union (disjoint_keptSet_image_movedSet F i j),
    Finset.sum_image (injOn_elementaryShift_movedSet F i j)]
  have himg :
      ∑ A ∈ movedSet F i j, (elementaryShift i j A).card = ∑ A ∈ movedSet F i j, A.card := by
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [mem_movedSet_iff] at hA
    exact card_elementaryShift hA.2.1 hA.2.2.1
  rw [himg, keptSet_def, ← Finset.sum_sdiff (movedSet_subset F i j), add_comm]

/-- For `i < j`, full `(i, j)`-compression increases the degree of `i` by `(movedSet F i j).card`.
-/
theorem vertexDegree_compression_left {n : ℕ} (F : Finset (Finset (Fin n))) {i j : Fin n}
    (hij : i < j) :
    vertexDegree (compression F i j) i = vertexDegree F i + (movedSet F i j).card := by
  have hsum :
      ∑ v : Fin n, vertexDegree (compression F i j) v = ∑ v : Fin n, vertexDegree F v := by
    rw [sum_vertexDegree_eq_sum_card, sum_vertexDegree_eq_sum_card, sum_card_compression]
  have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨hij.ne.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase Finset.univ (vertexDegree (compression F i j)) (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) (vertexDegree (compression F i j)) hj_mem,
    ← Finset.add_sum_erase Finset.univ (vertexDegree F) (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) (vertexDegree F) hj_mem] at hsum
  have hrest :
      ∑ v ∈ (Finset.univ.erase i).erase j, vertexDegree (compression F i j) v =
        ∑ v ∈ (Finset.univ.erase i).erase j, vertexDegree F v := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    obtain ⟨hvj, hvi⟩ := Finset.mem_erase.mp hv
    exact vertexDegree_compression_of_ne F (Finset.mem_erase.mp hvi).1 hvj
  rw [hrest, vertexDegree_compression_right F hij] at hsum
  have hle := card_movedSet_le_vertexDegree_right F i j
  omega

/-- For `i < j`, the exchange distance between `F` and `compression F i j` equals
`(movedSet F i j).card`. -/
theorem halfSymmDiff_self_compression {n : ℕ} (F : Finset (Finset (Fin n))) {i j : Fin n}
    (hij : i < j) :
    halfSymmDiff F (compression F i j) = (movedSet F i j).card := by
  have hsdiff1 : F \ compression F i j = movedSet F i j := by
    ext A
    rw [Finset.mem_sdiff, compression_def, Finset.mem_union, mem_keptSet_iff, mem_movedSet_iff]
    constructor
    · rintro ⟨hAF, hnot⟩
      refine ⟨hAF, ?_⟩
      by_contra hnot_mov
      exact hnot (Or.inl ⟨hAF, fun hj hi ↦ by
        by_contra hshift
        exact hnot_mov ⟨hj, hi, hshift⟩⟩)
    · rintro ⟨hAF, hj, hi, hshift⟩
      refine ⟨hAF, ?_⟩
      rintro (⟨_, himp⟩ | himg)
      · exact hshift (himp hj hi)
      · exact (Finset.disjoint_left.mp (disjoint_image_movedSet_self F i j) himg) hAF
  have hsdiff2 : compression F i j \ F = (movedSet F i j).image (elementaryShift i j) := by
    ext B
    rw [Finset.mem_sdiff, compression_def, Finset.mem_union, mem_keptSet_iff]
    constructor
    · rintro ⟨hkept | himg, hBF⟩
      · exact absurd hkept.1 hBF
      · exact himg
    · intro himg
      exact ⟨Or.inr himg, Finset.disjoint_left.mp (disjoint_image_movedSet_self F i j) himg⟩
  have hdisj : Disjoint (movedSet F i j) ((movedSet F i j).image (elementaryShift i j)) := by
    rw [Finset.disjoint_left]
    intro B hBmov hBimg
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hBimg
    exact notMem_elementaryShift_of_ne hij.ne A (mem_movedSet_iff.mp hBmov).2.1
  rw [halfSymmDiff_def, Finset.symmDiff_def, hsdiff1, hsdiff2,
    Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn (injOn_elementaryShift_movedSet F i j), ← two_mul,
    Nat.mul_div_cancel_left _ (by decide)]

/-! ### 3. Adjacency monotonicity -/

private lemma map_swap_invol {n : ℕ} (i j : Fin n) (X : Finset (Fin n)) :
    (X.map (Equiv.swap i j).toEmbedding).map (Equiv.swap i j).toEmbedding = X := by
  rw [Finset.map_map]
  ext x
  simp

private lemma card_inter_map_swap {n : ℕ} (i j : Fin n) (X Y : Finset (Fin n)) :
    (X.map (Equiv.swap i j).toEmbedding ∩ Y.map (Equiv.swap i j).toEmbedding).card =
      (X ∩ Y).card := by
  have hinter :
      X.map (Equiv.swap i j).toEmbedding ∩ Y.map (Equiv.swap i j).toEmbedding =
        (X ∩ Y).map (Equiv.swap i j).toEmbedding := by
    ext x
    simp
  rw [hinter, Finset.card_map]

private lemma map_swap_eq_self_of_iff {n : ℕ} {i j : Fin n} {X : Finset (Fin n)}
    (hiff : i ∈ X ↔ j ∈ X) :
    X.map (Equiv.swap i j).toEmbedding = X := by
  ext x
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y, hyX, rfl⟩
    by_cases hyi : y = i
    · rw [hyi, Equiv.swap_apply_left]
      exact hiff.mp (hyi ▸ hyX)
    · by_cases hyj : y = j
      · rw [hyj, Equiv.swap_apply_right]
        exact hiff.mpr (hyj ▸ hyX)
      · rw [Equiv.swap_apply_of_ne_of_ne hyi hyj]
        exact hyX
  · intro hxX
    refine ⟨Equiv.swap i j x, ?_, Equiv.swap_apply_self i j x⟩
    by_cases hxi : x = i
    · rw [hxi, Equiv.swap_apply_left]
      exact hiff.mp (hxi ▸ hxX)
    · by_cases hxj : x = j
      · rw [hxj, Equiv.swap_apply_right]
        exact hiff.mpr (hxj ▸ hxX)
      · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
        exact hxX

private lemma not_mem_notMem_of_movedSet_adj {n r : ℕ} (hr : 2 ≤ r)
    {F : Finset (Finset (Fin n))} {i j : Fin n} {A B : Finset (Fin n)}
    (hA : A ∈ movedSet F i j) (hB : B ∈ F) (hAc : A.card = r) (hBc : B.card = r)
    (hinter : (A ∩ B).card = r - 1) :
    ¬ (i ∈ B ∧ j ∉ B) := by
  rintro ⟨hiB, hjB⟩
  rw [mem_movedSet_iff] at hA
  obtain ⟨_, hjA, hiA, hnotF⟩ := hA
  have hr1 : 1 ≤ r := Nat.le_trans (by decide) hr
  have hAB1 : (A \ B).card = 1 := by
    have hsum := Finset.card_sdiff_add_card_inter A B
    omega
  have hBA1 : (B \ A).card = 1 := by
    have hsum := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at hsum
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hAB1
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hBA1
  have hj_eq : j = x := by
    have hjAB : j ∈ A \ B := Finset.mem_sdiff.mpr ⟨hjA, hjB⟩
    rw [hx, Finset.mem_singleton] at hjAB
    exact hjAB
  have hi_eq : i = y := by
    have hiBA : i ∈ B \ A := Finset.mem_sdiff.mpr ⟨hiB, hiA⟩
    rw [hy, Finset.mem_singleton] at hiBA
    exact hiBA
  subst hj_eq hi_eq
  have hshift : elementaryShift i j A = B := by
    ext z
    simp only [elementaryShift_apply, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨hzj, hzA⟩)
      · exact hiB
      · by_contra hzB
        have hzAB : z ∈ A \ B := Finset.mem_sdiff.mpr ⟨hzA, hzB⟩
        rw [hx, Finset.mem_singleton] at hzAB
        exact hzj hzAB
    · intro hzB
      by_cases hzA : z ∈ A
      · exact Or.inr ⟨fun hzj ↦ hjB (hzj ▸ hzB), hzA⟩
      · have hzBA : z ∈ B \ A := Finset.mem_sdiff.mpr ⟨hzB, hzA⟩
        rw [hy, Finset.mem_singleton] at hzBA
        exact Or.inl hzBA
  exact hnotF (hshift ▸ hB)

private lemma map_swap_mem_compression {n : ℕ} {F : Finset (Finset (Fin n))} {i j : Fin n}
    (hij : i < j) {X : Finset (Fin n)} (hXF : X ∈ F) (hnot : ¬ (i ∈ X ∧ j ∉ X)) :
    X.map (Equiv.swap i j).toEmbedding ∈ compression F i j := by
  by_cases hmov : X ∈ movedSet F i j
  · have hmov' := mem_movedSet_iff.mp hmov
    rw [← elementaryShift_eq_map_swap hmov'.2.1 hmov'.2.2.1, compression_def]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmov)
  · by_cases hji : j ∈ X ∧ i ∉ X
    · have hshiftF : elementaryShift i j X ∈ F := by
        by_contra hnotF
        exact hmov (mem_movedSet_iff.mpr ⟨hXF, hji.1, hji.2, hnotF⟩)
      have hshift_eq : X.map (Equiv.swap i j).toEmbedding = elementaryShift i j X :=
        (elementaryShift_eq_map_swap hji.1 hji.2).symm
      have hnot_mov : elementaryShift i j X ∉ movedSet F i j := by
        intro hm
        exact notMem_elementaryShift_of_ne hij.ne X (mem_movedSet_iff.mp hm).2.1
      rw [hshift_eq, compression_def]
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hshiftF, hnot_mov⟩)
    · have hiff : i ∈ X ↔ j ∈ X := by tauto
      rw [map_swap_eq_self_of_iff hiff, compression_def]
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hXF, hmov⟩)

/-- For `i < j` and any `r`-uniform family `F` with `2 ≤ r`, full `(i, j)`-compression does not
decrease the ridge-adjacency count `adjCount r F`. -/
theorem adjCount_le_adjCount_compression {n r : ℕ} (hr : 2 ≤ r)
    {F : Finset (Finset (Fin n))} (hF : IsUniform r F) {i j : Fin n} (hij : i < j) :
    adjCount r F ≤ adjCount r (compression F i j) := by
  let τ := (Equiv.swap i j).toEmbedding
  let Φ : Finset (Fin n) × Finset (Fin n) → Finset (Fin n) × Finset (Fin n) := fun p ↦
    if p.1 ∈ keptSet F i j ∧ p.2 ∈ keptSet F i j then p else (p.1.map τ, p.2.map τ)
  have hmaps :
      ∀ p ∈ orderedAdjPairs r F, Φ p ∈ orderedAdjPairs r (compression F i j) := by
    rintro ⟨A, B⟩ hp
    rw [mem_orderedAdjPairs_iff] at hp
    obtain ⟨hAF, hBF, hAB, hinter⟩ := hp
    dsimp only [Φ]
    split_ifs with hkept
    · rw [mem_orderedAdjPairs_iff]
      refine ⟨?_, ?_, hAB, hinter⟩
      · rw [compression_def]
        exact Finset.mem_union_left _ hkept.1
      · rw [compression_def]
        exact Finset.mem_union_left _ hkept.2
    · have hmov : A ∈ movedSet F i j ∨ B ∈ movedSet F i j := by
        by_cases hA : A ∈ movedSet F i j
        · exact Or.inl hA
        · by_cases hB : B ∈ movedSet F i j
          · exact Or.inr hB
          · exact absurd ⟨Finset.mem_sdiff.mpr ⟨hAF, hA⟩, Finset.mem_sdiff.mpr ⟨hBF, hB⟩⟩ hkept
      have hnotA : ¬ (i ∈ A ∧ j ∉ A) := by
        rcases hmov with hAmov | hBmov
        · obtain ⟨_, hjA, hiA, _⟩ := mem_movedSet_iff.mp hAmov
          tauto
        · exact not_mem_notMem_of_movedSet_adj hr hBmov hAF (hF B hBF) (hF A hAF)
            (Finset.inter_comm A B ▸ hinter)
      have hnotB : ¬ (i ∈ B ∧ j ∉ B) := by
        rcases hmov with hAmov | hBmov
        · exact not_mem_notMem_of_movedSet_adj hr hAmov hBF (hF A hAF) (hF B hBF) hinter
        · obtain ⟨_, hjB, hiB, _⟩ := mem_movedSet_iff.mp hBmov
          tauto
      rw [mem_orderedAdjPairs_iff]
      refine ⟨map_swap_mem_compression hij hAF hnotA, map_swap_mem_compression hij hBF hnotB,
        ?_, ?_⟩
      · intro heq
        dsimp only at heq
        apply hAB
        rw [← map_swap_invol i j A, heq, map_swap_invol]
      · dsimp only
        rw [card_inter_map_swap, hinter]
  have hinj : Set.InjOn Φ (orderedAdjPairs r F) := by
    rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ hΦ
    rw [Finset.mem_coe, mem_orderedAdjPairs_iff] at hp₁ hp₂
    dsimp only [Φ] at hΦ
    by_cases h₁ : A₁ ∈ keptSet F i j ∧ B₁ ∈ keptSet F i j <;>
      by_cases h₂ : A₂ ∈ keptSet F i j ∧ B₂ ∈ keptSet F i j
    · simp only [h₁, h₂, and_self, ↓reduceIte] at hΦ
      exact hΦ
    · simp only [h₁, h₂, and_self, ↓reduceIte] at hΦ
      obtain ⟨hA₁eq, hB₁eq⟩ := Prod.ext_iff.mp hΦ
      dsimp only [τ] at hA₁eq hB₁eq
      have hmov₂ : A₂ ∈ movedSet F i j ∨ B₂ ∈ movedSet F i j := by
        by_cases hA₂ : A₂ ∈ movedSet F i j
        · exact Or.inl hA₂
        · by_cases hB₂ : B₂ ∈ movedSet F i j
          · exact Or.inr hB₂
          · exact absurd
              ⟨Finset.mem_sdiff.mpr ⟨hp₂.1, hA₂⟩, Finset.mem_sdiff.mpr ⟨hp₂.2.1, hB₂⟩⟩ h₂
      rcases hmov₂ with hA₂ | hB₂
      · obtain ⟨_, hj₂, hi₂, hnotF₂⟩ := mem_movedSet_iff.mp hA₂
        rw [elementaryShift_eq_map_swap hj₂ hi₂, ← hA₁eq] at hnotF₂
        exact absurd hp₁.1 hnotF₂
      · obtain ⟨_, hj₂, hi₂, hnotF₂⟩ := mem_movedSet_iff.mp hB₂
        rw [elementaryShift_eq_map_swap hj₂ hi₂, ← hB₁eq] at hnotF₂
        exact absurd hp₁.2.1 hnotF₂
    · simp only [h₁, h₂, and_self, ↓reduceIte] at hΦ
      obtain ⟨hA₁eq, hB₁eq⟩ := Prod.ext_iff.mp hΦ
      dsimp only [τ] at hA₁eq hB₁eq
      have hmov₁ : A₁ ∈ movedSet F i j ∨ B₁ ∈ movedSet F i j := by
        by_cases hA₁ : A₁ ∈ movedSet F i j
        · exact Or.inl hA₁
        · by_cases hB₁ : B₁ ∈ movedSet F i j
          · exact Or.inr hB₁
          · exact absurd
              ⟨Finset.mem_sdiff.mpr ⟨hp₁.1, hA₁⟩, Finset.mem_sdiff.mpr ⟨hp₁.2.1, hB₁⟩⟩ h₁
      rcases hmov₁ with hA₁ | hB₁
      · obtain ⟨_, hj₁, hi₁, hnotF₁⟩ := mem_movedSet_iff.mp hA₁
        rw [elementaryShift_eq_map_swap hj₁ hi₁, hA₁eq] at hnotF₁
        exact absurd hp₂.1 hnotF₁
      · obtain ⟨_, hj₁, hi₁, hnotF₁⟩ := mem_movedSet_iff.mp hB₁
        rw [elementaryShift_eq_map_swap hj₁ hi₁, hB₁eq] at hnotF₁
        exact absurd hp₂.2.1 hnotF₁
    · simp only [h₁, h₂, ↓reduceIte] at hΦ
      obtain ⟨hAeq, hBeq⟩ := Prod.ext_iff.mp hΦ
      dsimp only [τ] at hAeq hBeq
      refine Prod.ext ?_ ?_
      · rw [← map_swap_invol i j A₁, hAeq, map_swap_invol]
      · rw [← map_swap_invol i j B₁, hBeq, map_swap_invol]
  have hcard := Finset.card_le_card_of_injOn Φ hmaps hinj
  rw [card_orderedAdjPairs_eq_two_mul_adjCount r F,
    card_orderedAdjPairs_eq_two_mul_adjCount r (compression F i j)] at hcard
  omega

/-! ### 4. Defect drop under compression -/

/-- For `i < j`, full `(i, j)`-compression decreases `weightedDegreeSum F` by
`(j.1 - i.1) * (movedSet F i j).card`. -/
theorem weightedDegreeSum_compression_add {n : ℕ} (F : Finset (Finset (Fin n))) {i j : Fin n}
    (hij : i < j) :
    weightedDegreeSum (compression F i j) + (j.1 - i.1) * (movedSet F i j).card =
      weightedDegreeSum F := by
  rw [weightedDegreeSum_def, weightedDegreeSum_def]
  have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨hij.ne.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase Finset.univ (fun v ↦ v.1 * vertexDegree (compression F i j) v)
    (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase (Finset.univ.erase i)
    (fun v ↦ v.1 * vertexDegree (compression F i j) v) hj_mem]
  rw [← Finset.add_sum_erase Finset.univ (fun v ↦ v.1 * vertexDegree F v) (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase (Finset.univ.erase i) (fun v ↦ v.1 * vertexDegree F v) hj_mem]
  have hrest :
      ∑ v ∈ (Finset.univ.erase i).erase j, v.1 * vertexDegree (compression F i j) v =
        ∑ v ∈ (Finset.univ.erase i).erase j, v.1 * vertexDegree F v := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    obtain ⟨hvj, hvi⟩ := Finset.mem_erase.mp hv
    rw [vertexDegree_compression_of_ne F (Finset.mem_erase.mp hvi).1 hvj]
  rw [hrest, vertexDegree_compression_left F hij, vertexDegree_compression_right F hij]
  set t := (movedSet F i j).card
  have hle : t ≤ vertexDegree F j := card_movedSet_le_vertexDegree_right F i j
  have hij_le : i.1 ≤ j.1 := hij.le
  have hj1 : j.1 * (vertexDegree F j - t) + j.1 * t = j.1 * vertexDegree F j := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  have hij1 : i.1 * t + (j.1 - i.1) * t = j.1 * t := by
    rw [← Nat.add_mul, Nat.add_comm, Nat.sub_add_cancel hij_le]
  rw [Nat.mul_add]
  omega

/-- For `i < j` and `2 ≤ r`, full `(i, j)`-compression decreases the shifting defect by at least
`(j.1 - i.1) * (movedSet F i j).card`. -/
theorem shdef_compression_add_le {n r : ℕ} (hr : 2 ≤ r) {F : Finset (Finset (Fin n))}
    (hF : IsUniform r F) {i j : Fin n} (hij : i < j) :
    shdef (compression F i j) + (j.1 - i.1) * (movedSet F i j).card ≤ shdef F := by
  have h1 := shdef_add_choose_add_adjCount hr hF
  have h2 := shdef_add_choose_add_adjCount hr (isUniform_compression hF i j)
  have hcard := card_compression F i j
  have hadj := adjCount_le_adjCount_compression hr hF hij
  have hw := weightedDegreeSum_compression_add F hij
  rw [hcard] at h2
  omega

/-- For `i < j` and `2 ≤ r`, full `(i, j)`-compression decreases the shifting defect by at least
`(movedSet F i j).card`. -/
theorem shdef_compression_add_card_le {n r : ℕ} (hr : 2 ≤ r) {F : Finset (Finset (Fin n))}
    (hF : IsUniform r F) {i j : Fin n} (hij : i < j) :
    shdef (compression F i j) + (movedSet F i j).card ≤ shdef F := by
  have hdrop := shdef_compression_add_le hr hF hij
  have hmul : (movedSet F i j).card ≤ (j.1 - i.1) * (movedSet F i j).card :=
    Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hij)
  omega

/-! ### 5. Weight and termination -/

/-- The vertex weight `∑ A ∈ F, ∑ v ∈ A, (v.1 + 1)` of a set family `F` on `Fin n`. -/
def weight {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ :=
  ∑ A ∈ F, ∑ v ∈ A, (v.1 + 1)

/-- Definitional unfolding of `weight`. -/
theorem weight_def {n : ℕ} (F : Finset (Finset (Fin n))) :
    weight F = ∑ A ∈ F, ∑ v ∈ A, (v.1 + 1) :=
  rfl

/-- The weight of the empty family is zero. -/
@[simp, grind =]
theorem weight_empty {n : ℕ} :
    weight (∅ : Finset (Finset (Fin n))) = 0 := by
  simp [weight_def]

/-- The weight of a singleton family `{A}` is `∑ v ∈ A, (v.1 + 1)`. -/
@[simp, grind =]
theorem weight_singleton {n : ℕ} (A : Finset (Fin n)) :
    weight ({A} : Finset (Finset (Fin n))) = ∑ v ∈ A, (v.1 + 1) := by
  simp [weight_def]

private lemma weight_elementaryShift_add {n : ℕ} {i j : Fin n} (hij : i < j)
    {A : Finset (Fin n)} (hj : j ∈ A) (hi : i ∉ A) :
    (∑ v ∈ elementaryShift i j A, (v.1 + 1)) + (j.1 - i.1) = ∑ v ∈ A, (v.1 + 1) := by
  rw [elementaryShift_apply]
  have hi_erase : i ∉ A.erase j := fun h ↦ hi (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert hi_erase, ← Finset.add_sum_erase A (fun v : Fin n ↦ v.1 + 1) hj]
  omega

/-- For `i < j`, full `(i, j)`-compression decreases `weight F` by exactly
`(j.1 - i.1) * (movedSet F i j).card`. -/
theorem weight_compression_add {n : ℕ} (F : Finset (Finset (Fin n))) {i j : Fin n}
    (hij : i < j) :
    weight (compression F i j) + (j.1 - i.1) * (movedSet F i j).card = weight F := by
  rw [weight_def, weight_def, compression_def,
    Finset.sum_union (disjoint_keptSet_image_movedSet F i j),
    Finset.sum_image (injOn_elementaryShift_movedSet F i j)]
  have hmov :
      (∑ A ∈ movedSet F i j, ∑ v ∈ elementaryShift i j A, (v.1 + 1)) +
          (j.1 - i.1) * (movedSet F i j).card =
        ∑ A ∈ movedSet F i j, ∑ v ∈ A, (v.1 + 1) := by
    have hmul :
        (j.1 - i.1) * (movedSet F i j).card = ∑ _A ∈ movedSet F i j, (j.1 - i.1) := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hmul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [mem_movedSet_iff] at hA
    exact weight_elementaryShift_add hij hA.2.1 hA.2.2.1
  have hpart :
      (∑ A ∈ keptSet F i j, ∑ v ∈ A, (v.1 + 1)) +
          ∑ A ∈ movedSet F i j, ∑ v ∈ A, (v.1 + 1) =
        ∑ A ∈ F, ∑ v ∈ A, (v.1 + 1) := by
    rw [keptSet_def, ← Finset.sum_sdiff (movedSet_subset F i j), add_comm]
  omega

/-- For `i < j`, any nontrivial `(i, j)`-compression strictly decreases `weight F`. -/
theorem weight_compression_lt {n : ℕ} (F : Finset (Finset (Fin n))) {i j : Fin n}
    (hij : i < j) (hne : (movedSet F i j).Nonempty) :
    weight (compression F i j) < weight F := by
  have hw := weight_compression_add F hij
  have hpos : 0 < (j.1 - i.1) * (movedSet F i j).card :=
    Nat.mul_pos (Nat.sub_pos_of_lt hij) hne.card_pos
  omega

/-- A set family `F` is shifted if and only if `movedSet F i j = ∅` for all `i < j`. -/
theorem isShifted_iff_forall_movedSet_empty {n : ℕ} {F : Finset (Finset (Fin n))} :
    IsShifted F ↔ ∀ i j : Fin n, i < j → movedSet F i j = ∅ := by
  rw [isShifted_iff]
  simp only [Finset.eq_empty_iff_forall_notMem, mem_movedSet_iff]
  constructor
  · intro h i j hij A ⟨hAF, hjA, hiA, hnotF⟩
    exact hnotF (h A hAF i j hij hjA hiA)
  · intro h A hAF i j hij hjA hiA
    by_contra hnotF
    exact h i j hij A ⟨hAF, hjA, hiA, hnotF⟩

/-- No infinite sequence of nontrivial full compressions exists on `Fin n`. -/
theorem not_exists_infinite_nontrivial_compression {n : ℕ} :
    ¬ ∃ (F : ℕ → Finset (Finset (Fin n))) (i j : ℕ → Fin n),
      ∀ q : ℕ, i q < j q ∧ (movedSet (F q) (i q) (j q)).Nonempty ∧
        F (q + 1) = compression (F q) (i q) (j q) := by
  rintro ⟨F, i, j, h⟩
  have hbound : ∀ q : ℕ, weight (F q) + q ≤ weight (F 0) := by
    intro q
    induction q with
    | zero => exact le_rfl
    | succ q ih =>
      obtain ⟨hij, hne, hnext⟩ := h q
      have hlt : weight (F (q + 1)) < weight (F q) := by
        rw [hnext]
        exact weight_compression_lt (F q) hij hne
      omega
  have hcontra := hbound (weight (F 0) + 1)
  omega

/-! ### 6. Quantitative stability theorem -/

/-- Natural-number form of the quantitative stability theorem: every `r`-uniform family `F`
with `2 ≤ r` can be compressed to an `r`-uniform shifted family `H` of the same cardinality
satisfying `halfSymmDiff F H ≤ weight F - weight H ≤ shdef F`. -/
theorem exists_shifted_stability_nat {n r : ℕ} (hr : 2 ≤ r) {F : Finset (Finset (Fin n))}
    (hF : IsUniform r F) :
    ∃ H : Finset (Finset (Fin n)),
      IsUniform r H ∧ IsShifted H ∧ H.card = F.card ∧
        weight H ≤ weight F ∧ halfSymmDiff F H ≤ weight F - weight H ∧
        weight F - weight H ≤ shdef F := by
  suffices hmain :
      ∀ w : ℕ, ∀ F : Finset (Finset (Fin n)), weight F = w → IsUniform r F →
        ∃ H : Finset (Finset (Fin n)),
          IsUniform r H ∧ IsShifted H ∧ H.card = F.card ∧
            weight H ≤ weight F ∧ halfSymmDiff F H ≤ weight F - weight H ∧
            weight F - weight H ≤ shdef F from
    hmain (weight F) F rfl hF
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro F hw hFu
    by_cases hFs : IsShifted F
    · refine ⟨F, hFu, hFs, rfl, le_rfl, ?_, ?_⟩
      · rw [halfSymmDiff_self, Nat.sub_self]
      · rw [Nat.sub_self]
        exact Nat.zero_le _
    · rw [isShifted_iff_forall_movedSet_empty] at hFs
      push Not at hFs
      obtain ⟨i, j, hij, hne⟩ := hFs
      let F' := compression F i j
      have hF'u : IsUniform r F' := isUniform_compression hFu i j
      have hw_lt : weight F' < w := hw ▸ weight_compression_lt F hij hne
      obtain ⟨H, hHu, hHs, hHcard, hHw, hHdist, hHdef⟩ := ih (weight F') hw_lt F' rfl hF'u
      have hcard' : H.card = F.card := hHcard.trans (card_compression F i j)
      have htri : halfSymmDiff F H ≤ halfSymmDiff F F' + halfSymmDiff F' H :=
        halfSymmDiff_triangle (card_compression F i j).symm hHcard.symm
      have hstep_dist : halfSymmDiff F F' = (movedSet F i j).card :=
        halfSymmDiff_self_compression F hij
      have hmul : (movedSet F i j).card ≤ (j.1 - i.1) * (movedSet F i j).card :=
        Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hij)
      have hw_add : weight F' + (j.1 - i.1) * (movedSet F i j).card = weight F :=
        weight_compression_add F hij
      have hsh_add : shdef F' + (j.1 - i.1) * (movedSet F i j).card ≤ shdef F :=
        shdef_compression_add_le hr hFu hij
      refine ⟨H, hHu, hHs, hcard', ?_, ?_, ?_⟩
      · omega
      · omega
      · omega

/-- Real-number form of the quantitative stability theorem: for `2 ≤ r` and every `r`-uniform
family `F` on `Fin n`, there exists an `r`-uniform shifted family `H` of the same cardinality
satisfying `((symmDiff F H).card : ℝ) / 2 ≤ (weight F : ℝ) - (weight H : ℝ) ≤ (shdef F : ℝ)`. -/
theorem exists_shifted_stability {n r : ℕ} (hr : 2 ≤ r) {F : Finset (Finset (Fin n))}
    (hF : IsUniform r F) :
    ∃ H : Finset (Finset (Fin n)),
      IsUniform r H ∧ IsShifted H ∧ H.card = F.card ∧
        ((symmDiff F H).card : ℝ) / 2 ≤ (weight F : ℝ) - (weight H : ℝ) ∧
        (weight F : ℝ) - (weight H : ℝ) ≤ (shdef F : ℝ) := by
  obtain ⟨H, hHu, hHs, hcard, hw, h1, h2⟩ := exists_shifted_stability_nat hr hF
  refine ⟨H, hHu, hHs, hcard, ?_, ?_⟩
  · have hsymm : ((symmDiff F H).card : ℝ) / 2 = (halfSymmDiff F H : ℝ) := by
      have htwo : (symmDiff F H).card = 2 * halfSymmDiff F H :=
        (two_mul_halfSymmDiff hcard.symm).symm
      rw [htwo, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hsub : ((weight F - weight H : ℕ) : ℝ) = (weight F : ℝ) - (weight H : ℝ) :=
      Nat.cast_sub hw
    rw [hsymm, ← hsub]
    exact_mod_cast h1
  · have hsub : ((weight F - weight H : ℕ) : ℝ) = (weight F : ℝ) - (weight H : ℝ) :=
      Nat.cast_sub hw
    rw [← hsub]
    exact_mod_cast h2

/-- The distance to shiftedness `distShifted r F` is bounded above by `shdef F` for every
`r`-uniform family `F` with `2 ≤ r`. -/
theorem distShifted_le_shdef {n r : ℕ} (hr : 2 ≤ r) {F : Finset (Finset (Fin n))}
    (hF : IsUniform r F) :
    distShifted r F ≤ shdef F := by
  obtain ⟨H, hHu, hHs, hcard, _, h1, h2⟩ := exists_shifted_stability_nat hr hF
  exact (distShifted_le hHu hHs hcard).trans (h1.trans h2)

/-- Real-valued version of `distShifted_le_shdef`. -/
theorem distShifted_le_shdef_real {n r : ℕ} (hr : 2 ≤ r) {F : Finset (Finset (Fin n))}
    (hF : IsUniform r F) :
    (distShifted r F : ℝ) ≤ (shdef F : ℝ) := by
  exact_mod_cast distShifted_le_shdef hr hF

/-- The infimum defining `distShifted r F` is attained by an `r`-uniform shifted family `H` of the
same cardinality as `F`. -/
theorem exists_eq_distShifted {n r : ℕ} (hr : 2 ≤ r) {F : Finset (Finset (Fin n))}
    (hF : IsUniform r F) :
    ∃ H : Finset (Finset (Fin n)),
      IsUniform r H ∧ IsShifted H ∧ H.card = F.card ∧ distShifted r F = halfSymmDiff F H := by
  obtain ⟨H₀, hHu₀, hHs₀, hcard₀, _⟩ := exists_shifted_stability_nat hr hF
  have hne :
      {d : ℕ | ∃ H : Finset (Finset (Fin n)),
        IsUniform r H ∧ IsShifted H ∧ H.card = F.card ∧ d = halfSymmDiff F H}.Nonempty :=
    ⟨halfSymmDiff F H₀, H₀, hHu₀, hHs₀, hcard₀, rfl⟩
  rw [distShifted_def]
  exact Nat.sInf_mem hne

/-- For an `r`-uniform family `F` with `2 ≤ r`, `distShifted r F = 0` if and only if `F` is
shifted. -/
theorem distShifted_eq_zero_iff {n r : ℕ} (hr : 2 ≤ r) {F : Finset (Finset (Fin n))}
    (hF : IsUniform r F) :
    distShifted r F = 0 ↔ IsShifted F := by
  refine ⟨fun hzero ↦ ?_, distShifted_eq_zero_of_isShifted hF⟩
  obtain ⟨H, _, hHs, hcard, hdist⟩ := exists_eq_distShifted hr hF
  have hhalf : halfSymmDiff F H = 0 := hdist.symm.trans hzero
  have heq : F = H := (halfSymmDiff_eq_zero_iff hcard.symm).mp hhalf
  exact heq ▸ hHs

/-- Combined quantitative stability bound: for `2 ≤ r` and every `r`-uniform family `F` on
`Fin n`, there exists an `r`-uniform shifted family `H` of the same cardinality satisfying
`halfSymmDiff F H ≤ shdef F` and `distShifted r F ≤ shdef F`. -/
theorem exists_shifted_halfSymmDiff_le_shdef {n r : ℕ} (hr : 2 ≤ r)
    {F : Finset (Finset (Fin n))} (hF : IsUniform r F) :
    ∃ H : Finset (Finset (Fin n)),
      IsUniform r H ∧ IsShifted H ∧ H.card = F.card ∧
        halfSymmDiff F H ≤ shdef F ∧ distShifted r F ≤ shdef F := by
  obtain ⟨H, hHu, hHs, hcard, _, h1, h2⟩ := exists_shifted_stability_nat hr hF
  exact ⟨H, hHu, hHs, hcard, h1.trans h2, distShifted_le_shdef hr hF⟩

/-- Real-number combined quantitative stability bound: for `2 ≤ r` and every `r`-uniform family
`F` on `Fin n`, there exists an `r`-uniform shifted family `H` of the same cardinality
satisfying `((symmDiff F H).card : ℝ) / 2 ≤ (shdef F : ℝ)` and
`(distShifted r F : ℝ) ≤ (shdef F : ℝ)`. -/
theorem exists_shifted_halfSymmDiff_le_shdef_real {n r : ℕ} (hr : 2 ≤ r)
    {F : Finset (Finset (Fin n))} (hF : IsUniform r F) :
    ∃ H : Finset (Finset (Fin n)),
      IsUniform r H ∧ IsShifted H ∧ H.card = F.card ∧
        ((symmDiff F H).card : ℝ) / 2 ≤ (shdef F : ℝ) ∧
        (distShifted r F : ℝ) ≤ (shdef F : ℝ) := by
  obtain ⟨H, hHu, hHs, hcard, h1, h2⟩ := exists_shifted_stability hr hF
  exact ⟨H, hHu, hHs, hcard, h1.trans h2, distShifted_le_shdef_real hr hF⟩

/-! ### 7. Sharpness and unbounded gap witnesses -/

/-- Full `(0, 1)`-compression of `vanishingExample` equals `vanishingExampleShifted`, removing
vertex `1` from all members in one step. -/
theorem compression_vanishingExample_zero_one :
    compression vanishingExample 0 1 = vanishingExampleShifted := by
  decide

/-- The `2`-uniform family `{{0, 2}}` on `Fin 3` witnessing sharpness of
`distShifted 2 F ≤ shdef F`. -/
def sharpExampleTwo : Finset (Finset (Fin 3)) :=
  {{0, 2}}

/-- Definitional unfolding of `sharpExampleTwo`. -/
theorem sharpExampleTwo_def :
    sharpExampleTwo = ({{0, 2}} : Finset (Finset (Fin 3))) :=
  rfl

/-- Membership characterization for `sharpExampleTwo`. -/
@[simp, grind =]
theorem mem_sharpExampleTwo_iff {A : Finset (Fin 3)} :
    A ∈ sharpExampleTwo ↔ A = {0, 2} := by
  simp [sharpExampleTwo_def]

/-- `sharpExampleTwo` is `2`-uniform. -/
theorem isUniform_sharpExampleTwo : IsUniform 2 sharpExampleTwo := by
  decide

/-- `sharpExampleTwo` has shifting defect `1`. -/
theorem shdef_sharpExampleTwo : shdef sharpExampleTwo = 1 := by
  decide

/-- `sharpExampleTwo` has distance `1` to shiftedness. -/
theorem distShifted_sharpExampleTwo : distShifted 2 sharpExampleTwo = 1 := by
  have hle : distShifted 2 sharpExampleTwo ≤ 1 :=
    (distShifted_le_shdef (by decide) isUniform_sharpExampleTwo).trans_eq shdef_sharpExampleTwo
  have hnot : ¬ IsShifted sharpExampleTwo := by decide
  have hne : distShifted 2 sharpExampleTwo ≠ 0 :=
    fun h ↦ hnot ((distShifted_eq_zero_iff (by decide) isUniform_sharpExampleTwo).mp h)
  omega

/-- The `3`-uniform family `{{0, 1, 3}}` on `Fin 5` witnessing sharpness of
`distShifted 3 F ≤ shdef F`. -/
def sharpExampleThree : Finset (Finset (Fin 5)) :=
  {{0, 1, 3}}

/-- Definitional unfolding of `sharpExampleThree`. -/
theorem sharpExampleThree_def :
    sharpExampleThree = ({{0, 1, 3}} : Finset (Finset (Fin 5))) :=
  rfl

/-- Membership characterization for `sharpExampleThree`. -/
@[simp, grind =]
theorem mem_sharpExampleThree_iff {A : Finset (Fin 5)} :
    A ∈ sharpExampleThree ↔ A = {0, 1, 3} := by
  simp [sharpExampleThree_def]

/-- `sharpExampleThree` is `3`-uniform. -/
theorem isUniform_sharpExampleThree : IsUniform 3 sharpExampleThree := by
  decide

/-- `sharpExampleThree` has shifting defect `1`. -/
theorem shdef_sharpExampleThree : shdef sharpExampleThree = 1 := by
  decide

/-- `sharpExampleThree` has distance `1` to shiftedness. -/
theorem distShifted_sharpExampleThree : distShifted 3 sharpExampleThree = 1 := by
  have hle : distShifted 3 sharpExampleThree ≤ 1 :=
    (distShifted_le_shdef (by decide) isUniform_sharpExampleThree).trans_eq
      shdef_sharpExampleThree
  have hnot : ¬ IsShifted sharpExampleThree := by decide
  have hne : distShifted 3 sharpExampleThree ≠ 0 :=
    fun h ↦ hnot ((distShifted_eq_zero_iff (by decide) isUniform_sharpExampleThree).mp h)
  omega

private lemma card_lt_fin_eq_val {n : ℕ} (j : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ i < j).card = j.1 := by
  rw [← Fintype.card_fin j.1, ← Finset.card_univ]
  refine Finset.card_bij (fun (i : Fin n) (hi : i ∈ Finset.univ.filter (· < j)) ↦
      (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin j.1))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro a _ b _ hab
    exact Fin.ext (Fin.mk.inj hab)
  · intro k _
    exact ⟨⟨k.1, k.2.trans j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩

/-- Exact shifting defect of a singleton family `{A}` with `A.card = r`, expressed via the order
embedding `A.orderEmbOfFin hA`. -/
theorem shdef_singleton_eq {n r : ℕ} {A : Finset (Fin n)} (hA : A.card = r) :
    shdef ({A} : Finset (Finset (Fin n))) = ∑ t : Fin r, ((A.orderEmbOfFin hA t).1 - t.1) := by
  let e := A.orderEmbOfFin hA
  have hrange : (Finset.univ : Finset (Fin r)).image e = A := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.orderEmbOfFin_mem A hA t
    · rw [Finset.card_image_of_injective Finset.univ e.injective, Finset.card_fin, hA]
  have hshdef :
      shdef ({A} : Finset (Finset (Fin n))) =
        ((orderedPairsLt n).filter fun p ↦ p.2 ∈ A ∧ p.1 ∉ A).card := by
    rw [shdef_def]
    have hterm :
        ∀ p : Fin n × Fin n,
          admissibleCount ({A} : Finset (Finset (Fin n))) p.1 p.2 -
              successfulCount ({A} : Finset (Finset (Fin n))) p.1 p.2 =
            if p.2 ∈ A ∧ p.1 ∉ A then 1 else 0 := by
      rintro ⟨i, j⟩
      rw [admissibleCount_eq_card_filter, successfulCount_eq_card_filter]
      have hsuc :
          (({A} : Finset (Finset (Fin n))).filter fun B ↦
            j ∈ B ∧ i ∉ B ∧ elementaryShift i j B ∈ ({A} : Finset (Finset (Fin n)))).card =
            0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro B hB
        rw [Finset.mem_singleton] at hB
        rcases hB with rfl
        rintro ⟨_, hiA, heq⟩
        rw [Finset.mem_singleton] at heq
        exact hiA (heq ▸ mem_elementaryShift_self i j B)
      rw [hsuc, Nat.sub_zero]
      split_ifs with h
      · have hflt :
            ({A} : Finset (Finset (Fin n))).filter (fun B ↦ j ∈ B ∧ i ∉ B) = {A} := by
          rw [Finset.filter_eq_self]
          intro B hB
          rw [Finset.mem_singleton] at hB
          exact hB ▸ h
        rw [hflt, Finset.card_singleton]
      · have hflt :
            ({A} : Finset (Finset (Fin n))).filter (fun B ↦ j ∈ B ∧ i ∉ B) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro B hB
          rw [Finset.mem_singleton] at hB
          exact hB ▸ h
        rw [hflt, Finset.card_empty]
    rw [Finset.sum_congr rfl fun p _ ↦ hterm p, ← Finset.card_filter]
  have hfiber :
      ∀ t : Fin r,
        ((Finset.univ.filter fun i : Fin n ↦ i < e t).filter (· ∉ A)).card =
          (e t).1 - t.1 := by
    intro t
    have hin :
        ((Finset.univ.filter fun i : Fin n ↦ i < e t).filter (· ∈ A)).card = t.1 := by
      have heq :
          (Finset.univ.filter fun i : Fin n ↦ i < e t).filter (· ∈ A) =
            ((Finset.univ : Finset (Fin r)).filter (· < t)).image e := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hlt, hiA⟩
          have hi_im : i ∈ (Finset.univ : Finset (Fin r)).image e := hrange ▸ hiA
          obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hi_im
          exact ⟨s, e.lt_iff_lt.mp hlt, rfl⟩
        · rintro ⟨s, hlt, rfl⟩
          exact ⟨e.lt_iff_lt.mpr hlt, Finset.orderEmbOfFin_mem A hA s⟩
      rw [heq, Finset.card_image_of_injective _ e.injective, card_lt_fin_eq_val t]
    have hsum :
        ((Finset.univ.filter fun i : Fin n ↦ i < e t).filter (· ∈ A)).card +
            ((Finset.univ.filter fun i : Fin n ↦ i < e t).filter (· ∉ A)).card =
          (Finset.univ.filter fun i : Fin n ↦ i < e t).card :=
      Finset.card_filter_add_card_filter_not (· ∈ A)
    rw [hin, card_lt_fin_eq_val (e t)] at hsum
    omega
  have hsig :
      ((Finset.univ : Finset (Fin r)).sigma fun t ↦
          (Finset.univ.filter fun i : Fin n ↦ i < e t).filter (· ∉ A)).card =
        ((orderedPairsLt n).filter fun p ↦ p.2 ∈ A ∧ p.1 ∉ A).card := by
    refine Finset.card_bij (fun x _ ↦ (x.2, e x.1)) ?_ ?_ ?_
    · rintro ⟨t, i⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
      rw [Finset.mem_filter, mem_orderedPairsLt_iff]
      exact ⟨hx.1, Finset.orderEmbOfFin_mem A hA t, hx.2⟩
    · rintro ⟨t₁, i₁⟩ _ ⟨t₂, i₂⟩ _ heq
      obtain ⟨hieq, hteq⟩ := Prod.ext_iff.mp heq
      have ht : t₁ = t₂ := e.injective hteq
      subst ht hieq
      rfl
    · rintro ⟨i, j⟩ hp
      rw [Finset.mem_filter, mem_orderedPairsLt_iff] at hp
      obtain ⟨hij, hjA, hiA⟩ := hp
      have hj_im : j ∈ (Finset.univ : Finset (Fin r)).image e := hrange ▸ hjA
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj_im
      refine ⟨⟨t, i⟩, ?_, rfl⟩
      simp [hij, hiA]
  rw [hshdef, ← hsig, Finset.card_sigma]
  exact Finset.sum_congr rfl fun t _ ↦ hfiber t

/-- Every singleton `r`-element family has distance at most `1` to shiftedness. -/
theorem distShifted_singleton_le_one {n r : ℕ} {A : Finset (Fin n)} (hA : A.card = r) :
    distShifted r ({A} : Finset (Finset (Fin n))) ≤ 1 := by
  have hrn : r ≤ n := by
    calc
      r = A.card := hA.symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ A)
      _ = n := Fintype.card_fin n
  let H₀ : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ x.1 < r
  have hH₀card : H₀.card = r := by
    rw [← Fintype.card_fin r, ← Finset.card_univ]
    refine Finset.card_bij
      (fun x hx ↦ (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : Fin r))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro a _ b _ hab
      exact Fin.ext (Fin.mk.inj hab)
    · intro k _
      exact ⟨⟨k.1, k.2.trans_le hrn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
  let H : Finset (Finset (Fin n)) := {H₀}
  have hHu : IsUniform r H := by
    rw [isUniform_iff]
    intro B hB
    rw [Finset.mem_singleton] at hB
    exact hB ▸ hH₀card
  have hHs : IsShifted H := by
    rw [isShifted_iff]
    intro B hB i j hij hj hi
    rw [Finset.mem_singleton] at hB
    subst hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, H₀] at hj hi
    exact absurd ((Fin.lt_def.mp hij).trans hj) hi
  have hcard : H.card = ({A} : Finset (Finset (Fin n))).card := by
    rw [Finset.card_singleton, Finset.card_singleton]
  have hdist : distShifted r ({A} : Finset (Finset (Fin n))) ≤ halfSymmDiff {A} H :=
    distShifted_le hHu hHs hcard
  have hhalf : halfSymmDiff {A} H ≤ 1 := by
    rw [halfSymmDiff_eq_card_sdiff hcard.symm]
    exact (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_singleton A)
  exact hdist.trans hhalf

/-- For every `r ≥ 2` and every `M : ℕ`, there exists an `r`-uniform family `F` on some `Fin n`
with `distShifted r F ≤ 1` and `M ≤ shdef F`. -/
theorem exists_singleton_gap_ge (r : ℕ) (hr : 2 ≤ r) (M : ℕ) :
    ∃ (n : ℕ) (F : Finset (Finset (Fin n))),
      IsUniform r F ∧ distShifted r F ≤ 1 ∧ M ≤ shdef F := by
  let n := r + M
  let f : Fin r → Fin n := fun t ↦ ⟨t.1 + M, by omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact Fin.ext (by have := Fin.mk.inj hab; omega)
  let A : Finset (Fin n) := Finset.univ.image f
  have hA : A.card = r := by
    rw [Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_fin]
  refine ⟨n, {A}, ?_, distShifted_singleton_le_one hA, ?_⟩
  · rw [isUniform_iff]
    intro B hB
    rw [Finset.mem_singleton] at hB
    exact hB ▸ hA
  · rw [shdef_singleton_eq hA]
    let e := A.orderEmbOfFin hA
    have he_ge : ∀ t : Fin r, t.1 + M ≤ (e t).1 := by
      intro t
      obtain ⟨k, hk⟩ := t
      induction k with
      | zero =>
        have hmem : e ⟨0, hk⟩ ∈ A := Finset.orderEmbOfFin_mem A hA ⟨0, hk⟩
        obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hmem
        have hval : (e ⟨0, hk⟩).1 = s.1 + M := (Fin.mk.inj hs).symm
        change 0 + M ≤ (e ⟨0, hk⟩).1
        rw [hval]
        omega
      | succ k ih =>
        have hlt : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin r) < ⟨k + 1, hk⟩ := Nat.lt_succ_self k
        have hel : (e ⟨k, Nat.lt_of_succ_lt hk⟩).1 < (e ⟨k + 1, hk⟩).1 :=
          Fin.lt_def.mp (e.lt_iff_lt.mpr hlt)
        have ihk := ih (Nat.lt_of_succ_lt hk)
        change k + M ≤ (e ⟨k, Nat.lt_of_succ_lt hk⟩).1 at ihk
        change k + 1 + M ≤ (e ⟨k + 1, hk⟩).1
        omega
    let t₀ : Fin r := ⟨0, by omega⟩
    have hge := he_ge t₀
    have ht0 : t₀.1 = 0 := rfl
    have h0 : M ≤ (e t₀).1 - t₀.1 := by omega
    exact h0.trans
      (Finset.single_le_sum (fun t _ ↦ Nat.zero_le ((e t).1 - t.1)) (Finset.mem_univ t₀))

end Papers.arxiv_2608_15358
