module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Korotov, "The longest-edge bisection
   algorithm may produce degenerating tetrahedra", arXiv:2608.23139,
   https://arxiv.org/abs/2608.23139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23139.ConformingPartition
public import Papers.arxiv_2608_23139.Degeneration

import Mathlib.Geometry.Euclidean.Volume.Basic

/-!
# Partition-Level Mesh Degeneration for Global Longest-Edge Bisection

Formalizes the partition-level failure result from Section 4 of Sergey Korotov,
*"The longest-edge bisection algorithm may produce degenerating tetrahedra"*
(`arXiv:2608.23139`): repeating the waiting-phase global longest-edge bisection produces a
sequence of conforming face-to-face tetrahedral partitions `partitionSeq n` of `E(1)` containing
every orbit tetrahedron `bisectOrbit n` (in particular congruent copies of `E_k` and `O_k`), and
consequently violates partition-level shape regularity, the tetrahedral minimum-angle condition,
and the tetrahedral maximum-angle condition simultaneously.

## Main declarations

* **Partition-level mesh quality predicates**:
  `Papers.arxiv_2608_23139.IsShapeRegularPartitions`,
  `Papers.arxiv_2608_23139.HasPartitionMinAngleBound`,
  `Papers.arxiv_2608_23139.HasPartitionMaxAngleBound`.
* **Positive non-vacuity witnesses**:
  `Papers.arxiv_2608_23139.const_complexOfSimplex_isShapeRegularPartitions`,
  `Papers.arxiv_2608_23139.const_complexOfSimplex_hasPartitionMinAngleBound`,
  `Papers.arxiv_2608_23139.const_complexOfSimplex_hasPartitionMaxAngleBound`,
  `Papers.arxiv_2608_23139.const_familyE_partition_satisfies_quality_conditions`.
* **Partition-level degeneration of `partitionSeq`**:
  `Papers.arxiv_2608_23139.not_isShapeRegularPartitions_partitionSeq`,
  `Papers.arxiv_2608_23139.not_hasPartitionMinAngleBound_partitionSeq`,
  `Papers.arxiv_2608_23139.not_hasPartitionMaxAngleBound_partitionSeq`,
  `Papers.arxiv_2608_23139.partitionSeq_three_simultaneous_failures`.

## Source correspondence

* Section 4 (`main.tex`):
  - Partition-level quality conditions: `IsShapeRegularPartitions`,
    `HasPartitionMinAngleBound`, `HasPartitionMaxAngleBound`
  - Conforming partition degeneration: `not_isShapeRegularPartitions_partitionSeq`,
    `not_hasPartitionMinAngleBound_partitionSeq`, `not_hasPartitionMaxAngleBound_partitionSeq`,
    `partitionSeq_three_simultaneous_failures`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_23139

open scoped EuclideanGeometry

local notation "Euc3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Partition-Level Mesh Quality Predicates -/

section PartitionQuality

/-- Shape regularity of a sequence of tetrahedral simplicial partitions `K : ℕ → ...`: there
exists `c > 0` such that every `3`-simplex realizing a facet at any refinement level `n` satisfies
`|T| ≥ c · diam(T)³`. -/
def IsShapeRegularPartitions (K : ℕ → Geometry.SimplicialComplex ℝ Euc3) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (T : Affine.Simplex ℝ Euc3 3),
    Finset.univ.image T.points ∈ (K n).facets →
      c * Metric.diam T.closedSimplex ^ 3 ≤ T.volume

theorem isShapeRegularPartitions_def (K : ℕ → Geometry.SimplicialComplex ℝ Euc3) :
    IsShapeRegularPartitions K =
      (∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (T : Affine.Simplex ℝ Euc3 3),
        Finset.univ.image T.points ∈ (K n).facets →
          c * Metric.diam T.closedSimplex ^ 3 ≤ T.volume) := rfl

theorem isShapeRegularPartitions_iff (K : ℕ → Geometry.SimplicialComplex ℝ Euc3) :
    IsShapeRegularPartitions K ↔
      ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (T : Affine.Simplex ℝ Euc3 3),
        Finset.univ.image T.points ∈ (K n).facets →
          c * Metric.diam T.closedSimplex ^ 3 ≤ T.volume :=
  Iff.rfl

/-- Partition-level tetrahedral minimum-angle condition: there exists `α₀ > 0` bounding all
triangular face angles and all interior dihedral angles of every facet tetrahedron from below
across all refinement levels `n`. -/
def HasPartitionMinAngleBound (K : ℕ → Geometry.SimplicialComplex ℝ Euc3) : Prop :=
  ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ (n : ℕ) (T : Affine.Simplex ℝ Euc3 3),
    Finset.univ.image T.points ∈ (K n).facets →
      (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
        α₀ ≤ ∠ (T.points i) (T.points j) (T.points l)) ∧
      (∀ i j : Fin 4, i ≠ j → α₀ ≤ T.dihedralAngle i j)

theorem hasPartitionMinAngleBound_def (K : ℕ → Geometry.SimplicialComplex ℝ Euc3) :
    HasPartitionMinAngleBound K =
      (∃ α₀ : ℝ, 0 < α₀ ∧ ∀ (n : ℕ) (T : Affine.Simplex ℝ Euc3 3),
        Finset.univ.image T.points ∈ (K n).facets →
          (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
            α₀ ≤ ∠ (T.points i) (T.points j) (T.points l)) ∧
          (∀ i j : Fin 4, i ≠ j → α₀ ≤ T.dihedralAngle i j)) := rfl

theorem hasPartitionMinAngleBound_iff (K : ℕ → Geometry.SimplicialComplex ℝ Euc3) :
    HasPartitionMinAngleBound K ↔
      ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ (n : ℕ) (T : Affine.Simplex ℝ Euc3 3),
        Finset.univ.image T.points ∈ (K n).facets →
          (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
            α₀ ≤ ∠ (T.points i) (T.points j) (T.points l)) ∧
          (∀ i j : Fin 4, i ≠ j → α₀ ≤ T.dihedralAngle i j) :=
  Iff.rfl

/-- Partition-level tetrahedral maximum-angle condition: there exists `α₁ < π` bounding all
triangular face angles and all interior dihedral angles of every facet tetrahedron from above
across all refinement levels `n`. -/
def HasPartitionMaxAngleBound (K : ℕ → Geometry.SimplicialComplex ℝ Euc3) : Prop :=
  ∃ α₁ : ℝ, α₁ < Real.pi ∧ ∀ (n : ℕ) (T : Affine.Simplex ℝ Euc3 3),
    Finset.univ.image T.points ∈ (K n).facets →
      (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
        ∠ (T.points i) (T.points j) (T.points l) ≤ α₁) ∧
      (∀ i j : Fin 4, i ≠ j → T.dihedralAngle i j ≤ α₁)

theorem hasPartitionMaxAngleBound_def (K : ℕ → Geometry.SimplicialComplex ℝ Euc3) :
    HasPartitionMaxAngleBound K =
      (∃ α₁ : ℝ, α₁ < Real.pi ∧ ∀ (n : ℕ) (T : Affine.Simplex ℝ Euc3 3),
        Finset.univ.image T.points ∈ (K n).facets →
          (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
            ∠ (T.points i) (T.points j) (T.points l) ≤ α₁) ∧
          (∀ i j : Fin 4, i ≠ j → T.dihedralAngle i j ≤ α₁)) := rfl

theorem hasPartitionMaxAngleBound_iff (K : ℕ → Geometry.SimplicialComplex ℝ Euc3) :
    HasPartitionMaxAngleBound K ↔
      ∃ α₁ : ℝ, α₁ < Real.pi ∧ ∀ (n : ℕ) (T : Affine.Simplex ℝ Euc3 3),
        Finset.univ.image T.points ∈ (K n).facets →
          (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
            ∠ (T.points i) (T.points j) (T.points l) ≤ α₁) ∧
          (∀ i j : Fin 4, i ≠ j → T.dihedralAngle i j ≤ α₁) :=
  Iff.rfl

end PartitionQuality

/-! ### 2. Positive Non-Vacuity Witnesses for Partition-Level Quality -/

section NonVacuity

private lemma exists_reindex_of_image_eq {T₀ T : Affine.Simplex ℝ Euc3 3}
    (himg : Finset.univ.image T.points = Finset.univ.image T₀.points) :
    ∃ σ : Fin 4 ≃ Fin 4, T = T₀.reindex σ := by
  classical
  have hmem : ∀ i : Fin 4, ∃ j : Fin 4, T₀.points j = T.points i := fun i ↦ by
    have hi : T.points i ∈ Finset.univ.image T₀.points := by
      rw [← himg]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact Finset.mem_image.mp hi |>.imp fun j ⟨_, hj⟩ ↦ hj
  choose f hf using hmem
  have hinj : Function.Injective f := fun i₁ i₂ h ↦ by
    apply T.independent.injective
    rw [← hf i₁, ← hf i₂, h]
  let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, rfl⟩)
  refine ⟨e.symm, Affine.Simplex.ext fun i ↦ ?_⟩
  simp only [Affine.Simplex.reindex_points, Function.comp_apply, Equiv.symm_symm]
  exact (hf i).symm

/-- Non-vacuity witness: the constant single-simplex partition of any tetrahedron `T₀` is
shape regular. -/
theorem const_complexOfSimplex_isShapeRegularPartitions (T₀ : Affine.Simplex ℝ Euc3 3) :
    IsShapeRegularPartitions (fun _ ↦ complexOfSimplex T₀) := by
  rw [isShapeRegularPartitions_iff]
  obtain ⟨c, hc, hbound⟩ := (isShapeRegularFamily_iff (fun _ ↦ T₀)).mp
    (const_simplex_isShapeRegular T₀)
  refine ⟨c, hc, fun _ T hT ↦ ?_⟩
  rw [complexOfSimplex_facets, Set.mem_singleton_iff] at hT
  obtain ⟨σ, rfl⟩ := exists_reindex_of_image_eq hT
  have hdiam : Metric.diam (T₀.reindex σ).closedSimplex = Metric.diam T₀.closedSimplex := by
    rw [Affine.Simplex.closedSimplex_def, Affine.Simplex.closedSimplex_def,
      Affine.Simplex.reindex_range_points]
  rw [hdiam, Affine.Simplex.volume_reindex]
  exact hbound 0

/-- Non-vacuity witness: the constant single-simplex partition of any tetrahedron `T₀` satisfies
the partition-level minimum-angle condition. -/
theorem const_complexOfSimplex_hasPartitionMinAngleBound (T₀ : Affine.Simplex ℝ Euc3 3) :
    HasPartitionMinAngleBound (fun _ ↦ complexOfSimplex T₀) := by
  rw [hasPartitionMinAngleBound_iff]
  obtain ⟨α₀, hα₀, hbound⟩ := (hasMinAngleBound_iff (fun _ ↦ T₀)).mp
    (const_simplex_hasMinAngleBound T₀)
  refine ⟨α₀, hα₀, fun _ T hT ↦ ?_⟩
  rw [complexOfSimplex_facets, Set.mem_singleton_iff] at hT
  obtain ⟨σ, rfl⟩ := exists_reindex_of_image_eq hT
  refine ⟨fun i j l hij hil hjl ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [Affine.Simplex.reindex_points, Function.comp_apply]
    exact (hbound 0).1 _ _ _ (σ.symm.injective.ne hij) (σ.symm.injective.ne hil)
      (σ.symm.injective.ne hjl)
  · rw [Affine.Simplex.dihedralAngle_reindex]
    exact (hbound 0).2 _ _ (σ.symm.injective.ne hij)

/-- Non-vacuity witness: the constant single-simplex partition of any tetrahedron `T₀` satisfies
the partition-level maximum-angle condition. -/
theorem const_complexOfSimplex_hasPartitionMaxAngleBound (T₀ : Affine.Simplex ℝ Euc3 3) :
    HasPartitionMaxAngleBound (fun _ ↦ complexOfSimplex T₀) := by
  rw [hasPartitionMaxAngleBound_iff]
  obtain ⟨α₁, hα₁, hbound⟩ := (hasMaxAngleBound_iff (fun _ ↦ T₀)).mp
    (const_simplex_hasMaxAngleBound T₀)
  refine ⟨α₁, hα₁, fun _ T hT ↦ ?_⟩
  rw [complexOfSimplex_facets, Set.mem_singleton_iff] at hT
  obtain ⟨σ, rfl⟩ := exists_reindex_of_image_eq hT
  refine ⟨fun i j l hij hil hjl ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [Affine.Simplex.reindex_points, Function.comp_apply]
    exact (hbound 0).1 _ _ _ (σ.symm.injective.ne hij) (σ.symm.injective.ne hil)
      (σ.symm.injective.ne hjl)
  · rw [Affine.Simplex.dihedralAngle_reindex]
    exact (hbound 0).2 _ _ (σ.symm.injective.ne hij)

/-- The constant partition sequence at `E(1)` satisfies all three partition-level mesh quality
conditions simultaneously. -/
theorem const_familyE_partition_satisfies_quality_conditions :
    IsShapeRegularPartitions (fun _ ↦ complexOfSimplex (familyE zero_lt_one)) ∧
      HasPartitionMinAngleBound (fun _ ↦ complexOfSimplex (familyE zero_lt_one)) ∧
      HasPartitionMaxAngleBound (fun _ ↦ complexOfSimplex (familyE zero_lt_one)) :=
  ⟨const_complexOfSimplex_isShapeRegularPartitions (familyE zero_lt_one),
   const_complexOfSimplex_hasPartitionMinAngleBound (familyE zero_lt_one),
   const_complexOfSimplex_hasPartitionMaxAngleBound (familyE zero_lt_one)⟩

end NonVacuity

/-! ### 3. Partition-Level Degeneration of `partitionSeq` -/

section PartitionDegeneration

/-- The conforming partition sequence `partitionSeq` of `E(1)` violates partition-level shape
regularity. -/
theorem not_isShapeRegularPartitions_partitionSeq :
    ¬ IsShapeRegularPartitions partitionSeq := by
  rw [isShapeRegularPartitions_iff]
  rintro ⟨c, hc, hbound⟩
  apply not_isShapeRegularFamily_bisectOrbit
  rw [isShapeRegularFamily_iff]
  exact ⟨c, hc, fun n ↦ hbound n (bisectOrbit n) (bisectOrbit_mem_facets_partitionSeq n)⟩

/-- The conforming partition sequence `partitionSeq` of `E(1)` violates the partition-level
tetrahedral minimum-angle condition. -/
theorem not_hasPartitionMinAngleBound_partitionSeq :
    ¬ HasPartitionMinAngleBound partitionSeq := by
  rw [hasPartitionMinAngleBound_iff]
  rintro ⟨α₀, hα₀, hbound⟩
  apply not_hasMinAngleBound_bisectOrbit
  rw [hasMinAngleBound_iff]
  exact ⟨α₀, hα₀, fun n ↦ hbound n (bisectOrbit n) (bisectOrbit_mem_facets_partitionSeq n)⟩

/-- The conforming partition sequence `partitionSeq` of `E(1)` violates the partition-level
tetrahedral maximum-angle condition. -/
theorem not_hasPartitionMaxAngleBound_partitionSeq :
    ¬ HasPartitionMaxAngleBound partitionSeq := by
  rw [hasPartitionMaxAngleBound_iff]
  rintro ⟨α₁, hα₁, hbound⟩
  apply not_hasMaxAngleBound_bisectOrbit
  rw [hasMaxAngleBound_iff]
  exact ⟨α₁, hα₁, fun n ↦ hbound n (bisectOrbit n) (bisectOrbit_mem_facets_partitionSeq n)⟩

/-- **Partition-level simultaneous failures**: the sequence `partitionSeq` of conforming
face-to-face tetrahedral subdivisions of `E(1)` generated by the global longest-edge bisection
algorithm simultaneously violates partition-level shape regularity, the tetrahedral minimum-angle
condition, and the tetrahedral maximum-angle condition. -/
theorem partitionSeq_three_simultaneous_failures :
    ¬ IsShapeRegularPartitions partitionSeq ∧
      ¬ HasPartitionMinAngleBound partitionSeq ∧
      ¬ HasPartitionMaxAngleBound partitionSeq :=
  ⟨not_isShapeRegularPartitions_partitionSeq,
   not_hasPartitionMinAngleBound_partitionSeq,
   not_hasPartitionMaxAngleBound_partitionSeq⟩

end PartitionDegeneration

end Papers.arxiv_2608_23139
