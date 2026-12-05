module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad ja'afari kalvan, Ehsan Shahoseini,
   "One-Point Metrizable Coarsenings: Gauges and Local Metric Preservation", arXiv:2609.13827,
   https://arxiv.org/abs/2609.13827v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Topology.MetricSpace.Completion
import TauCeti.Topology.MetricSpace.Polish.GDelta

/-!
# Preservation Properties under One-Point Subspace Agreement and Group-Topology Rigidity

This module establishes topological and Borel-measurable invariance results for pairs of topologies
that induce the same subspace topology on the complement of a single point, with no inclusion
assumed between the two ambient topologies:

1. For any two metrizable topologies `τ` and `σ` on `X` whose restrictions to `X \ {a}` coincide,
   their Borel `σ`-algebras agree, complete metrizability of `(X, τ)` is equivalent to complete
   metrizability of `(X, σ)`, and Polishness of `(X, τ)` is equivalent to Polishness of `(X, σ)`.
2. For any two Hausdorff group topologies `τ` and `σ` on a nontrivial group `G` (or additive group)
   whose restrictions to the complement of a point (in particular `G \ {1}` or `G \ {0}`) coincide,
   the two topologies are equal (`τ = σ`). Consequently, no strict one-point localized coarsening
   can preserve a Hausdorff group topology on a nontrivial group.

## Main declarations

* `Papers.arxiv_2609_13827.borel_eq_of_induced_compl_singleton_eq`: agreement of two metrizable
  topologies off a single point implies equality of their Borel `σ`-algebras.
* `Papers.arxiv_2609_13827.isCompletelyMetrizableSpace_iff_of_induced_compl_singleton_eq`:
  agreement of two metrizable topologies off a single point preserves complete metrizability in
  both directions.
* `Papers.arxiv_2609_13827.polishSpace_iff_of_induced_compl_singleton_eq`: agreement of two
  metrizable topologies off a single point preserves Polishness in both directions.
* `Papers.arxiv_2609_13827.preservation_of_induced_compl_singleton_eq`: combined Borel, complete
  metrizability, and Polishness preservation statement for metrizable topologies agreeing off one
  point.
* `Papers.arxiv_2609_13827.eq_of_isTopologicalGroup_induced_compl_singleton_eq`,
  `Papers.arxiv_2609_13827.eq_of_isTopologicalAddGroup_induced_compl_singleton_eq`: two Hausdorff
  group (or additive group) topologies on a nontrivial group agreeing off `{a}` are equal.
* `Papers.arxiv_2609_13827.eq_of_isTopologicalGroup_induced_compl_one_eq`,
  `Papers.arxiv_2609_13827.eq_of_isTopologicalAddGroup_induced_compl_zero_eq`: two Hausdorff group
  (or additive group) topologies on a nontrivial group agreeing off the identity element are equal.

## Source correspondence

* Proposition 4.5 —
  `Papers.arxiv_2609_13827.borel_eq_of_induced_compl_singleton_eq` (part (i)),
  `Papers.arxiv_2609_13827.isCompletelyMetrizableSpace_iff_of_induced_compl_singleton_eq`
  (part (ii)),
  `Papers.arxiv_2609_13827.polishSpace_iff_of_induced_compl_singleton_eq` (part (iii)), and
  `Papers.arxiv_2609_13827.preservation_of_induced_compl_singleton_eq` (combined statement).
* Remark 5.3 —
  `Papers.arxiv_2609_13827.eq_of_isTopologicalGroup_induced_compl_one_eq`,
  `Papers.arxiv_2609_13827.eq_of_isTopologicalAddGroup_induced_compl_zero_eq`,
  `Papers.arxiv_2609_13827.eq_of_isTopologicalGroup_induced_compl_singleton_eq`, and
  `Papers.arxiv_2609_13827.eq_of_isTopologicalAddGroup_induced_compl_singleton_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_13827

open Filter Set Topology TopologicalSpace

/-! ### Preservation under Agreement off One Point -/

private lemma borel_le_of_induced_compl_singleton_eq {X : Type*} {τ σ : TopologicalSpace X}
    [@T1Space X σ] {a : X}
    (hagree : τ.induced ((↑) : ({a}ᶜ : Set X) → X) = σ.induced ((↑) : ({a}ᶜ : Set X) → X)) :
    @borel X τ ≤ @borel X σ := by
  refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
  have hUY_tau : @IsOpen ({a}ᶜ : Set X) (τ.induced (↑)) (((↑) : ({a}ᶜ : Set X) → X) ⁻¹' U) := by
    let : TopologicalSpace X := τ
    exact hU.preimage continuous_subtype_val
  have hUY_sigma : @IsOpen ({a}ᶜ : Set X) (σ.induced (↑)) (((↑) : ({a}ᶜ : Set X) → X) ⁻¹' U) :=
    hagree ▸ hUY_tau
  let : TopologicalSpace X := σ
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨V, hVo, hVU⟩ := isOpen_induced_iff.mp hUY_sigma
  have hUV : U ∩ {a}ᶜ = V ∩ {a}ᶜ := by
    ext x
    by_cases hx : x = a
    · simp [hx]
    · have hx' : (⟨x, hx⟩ : ({a}ᶜ : Set X)) ∈ ((↑) : ({a}ᶜ : Set X) → X) ⁻¹' V ↔
          (⟨x, hx⟩ : ({a}ᶜ : Set X)) ∈ ((↑) : ({a}ᶜ : Set X) → X) ⁻¹' U := by
        rw [hVU]
      simpa [hx] using hx'.symm
  have hUY_meas : MeasurableSet (U ∩ {a}ᶜ) := by
    rw [hUV]
    exact (hVo.inter isOpen_compl_singleton).measurableSet
  by_cases ha : a ∈ U
  · have hU_eq : U = U ∩ {a}ᶜ ∪ {a} := by
      ext x
      by_cases hx : x = a <;> simp [hx, ha]
    rw [hU_eq]
    exact hUY_meas.union isClosed_singleton.measurableSet
  · have hU_eq : U = U ∩ {a}ᶜ := by
      ext x
      by_cases hx : x = a <;> simp [hx, ha]
    rwa [hU_eq]

/-- If two metrizable topologies `τ` and `σ` on `X` induce the same subspace topology on `X \ {a}`,
then they generate the same Borel `σ`-algebra on `X`. -/
theorem borel_eq_of_induced_compl_singleton_eq {X : Type*} {τ σ : TopologicalSpace X}
    [@MetrizableSpace X τ] [@MetrizableSpace X σ] {a : X}
    (hagree : τ.induced ((↑) : ({a}ᶜ : Set X) → X) = σ.induced ((↑) : ({a}ᶜ : Set X) → X)) :
    @borel X τ = @borel X σ := by
  have : @T1Space X τ := by
    let : TopologicalSpace X := τ
    infer_instance
  have : @T1Space X σ := by
    let : TopologicalSpace X := σ
    infer_instance
  exact le_antisymm (borel_le_of_induced_compl_singleton_eq hagree)
    (borel_le_of_induced_compl_singleton_eq hagree.symm)

private lemma isCompletelyMetrizableSpace_of_induced_compl_singleton_eq {X : Type*}
    {τ σ : TopologicalSpace X} [@IsCompletelyMetrizableSpace X τ] [@MetrizableSpace X σ] {a : X}
    (hagree : τ.induced ((↑) : ({a}ᶜ : Set X) → X) = σ.induced ((↑) : ({a}ᶜ : Set X) → X)) :
    @IsCompletelyMetrizableSpace X σ := by
  have hY : @IsCompletelyMetrizableSpace ({a}ᶜ : Set X)
      (σ.induced ((↑) : ({a}ᶜ : Set X) → X)) := by
    rw [← hagree]
    let : TopologicalSpace X := τ
    exact isOpen_compl_singleton.isCompletelyMetrizableSpace
  let m : MetricSpace X := @metrizableSpaceMetric X σ ‹_›
  change @IsCompletelyMetrizableSpace X m.toUniformSpace.toTopologicalSpace
  let ι : X → UniformSpace.Completion X := UniformSpace.Completion.coe'
  have hemb : IsEmbedding ι := UniformSpace.Completion.coe_isometry.isEmbedding
  have hY_img : IsCompletelyMetrizableSpace (ι '' ({a}ᶜ : Set X)) :=
    (hemb.homeomorphImage ({a}ᶜ : Set X)).symm.isClosedEmbedding.IsCompletelyMetrizableSpace
  have hGδ_Y : IsGδ (ι '' ({a}ᶜ : Set X)) :=
    TauCeti.isGδ_of_isCompletelyMetrizableSpace isClosed_closure.isGδ
  have hGδ_range : IsGδ (Set.range ι) := by
    have hrange : Set.range ι = ι '' ({a}ᶜ : Set X) ∪ {ι a} := by
      rw [← image_singleton, ← image_union, compl_union_self, image_univ]
    rw [hrange]
    exact hGδ_Y.union isClosed_singleton.isGδ
  have : IsCompletelyMetrizableSpace (Set.range ι) := hGδ_range.isCompletelyMetrizableSpace
  exact hemb.toHomeomorph.isClosedEmbedding.IsCompletelyMetrizableSpace

/-- If two metrizable topologies `τ` and `σ` on `X` induce the same subspace topology on `X \ {a}`,
then `(X, τ)` is completely metrizable if and only if `(X, σ)` is completely metrizable. -/
theorem isCompletelyMetrizableSpace_iff_of_induced_compl_singleton_eq {X : Type*}
    {τ σ : TopologicalSpace X} [@MetrizableSpace X τ] [@MetrizableSpace X σ] {a : X}
    (hagree : τ.induced ((↑) : ({a}ᶜ : Set X) → X) = σ.induced ((↑) : ({a}ᶜ : Set X) → X)) :
    @IsCompletelyMetrizableSpace X τ ↔ @IsCompletelyMetrizableSpace X σ :=
  ⟨fun _ ↦ isCompletelyMetrizableSpace_of_induced_compl_singleton_eq hagree,
    fun _ ↦ isCompletelyMetrizableSpace_of_induced_compl_singleton_eq hagree.symm⟩

private lemma polishSpace_of_induced_compl_singleton_eq {X : Type*} {τ σ : TopologicalSpace X}
    [@PolishSpace X τ] [@MetrizableSpace X σ] {a : X}
    (hagree : τ.induced ((↑) : ({a}ᶜ : Set X) → X) = σ.induced ((↑) : ({a}ᶜ : Set X) → X)) :
    @PolishSpace X σ := by
  have hcm_tau : @IsCompletelyMetrizableSpace X τ := by
    let : TopologicalSpace X := τ
    infer_instance
  have hcm_sigma : @IsCompletelyMetrizableSpace X σ :=
    isCompletelyMetrizableSpace_of_induced_compl_singleton_eq hagree
  have hsep_Y : @SeparableSpace ({a}ᶜ : Set X) (σ.induced ((↑) : ({a}ᶜ : Set X) → X)) := by
    rw [← hagree]
    let : TopologicalSpace X := τ
    infer_instance
  let : TopologicalSpace X := σ
  obtain ⟨S, hSc, hSd⟩ := exists_countable_dense ({a}ᶜ : Set X)
  have : SeparableSpace X := by
    refine ⟨⟨((↑) : ({a}ᶜ : Set X) → X) '' S ∪ {a},
      (hSc.image _).union (countable_singleton a), fun x ↦ ?_⟩⟩
    by_cases hx : x = a
    · exact subset_closure (Or.inr (mem_singleton_iff.mpr hx))
    · have hxS : x ∈ ((↑) : ({a}ᶜ : Set X) → X) '' closure S :=
        ⟨⟨x, hx⟩, hSd ⟨x, hx⟩, rfl⟩
      exact closure_mono subset_union_left
        (image_closure_subset_closure_image continuous_subtype_val hxS)
  infer_instance

/-- If two metrizable topologies `τ` and `σ` on `X` induce the same subspace topology on `X \ {a}`,
then `(X, τ)` is Polish if and only if `(X, σ)` is Polish. -/
theorem polishSpace_iff_of_induced_compl_singleton_eq {X : Type*} {τ σ : TopologicalSpace X}
    [@MetrizableSpace X τ] [@MetrizableSpace X σ] {a : X}
    (hagree : τ.induced ((↑) : ({a}ᶜ : Set X) → X) = σ.induced ((↑) : ({a}ᶜ : Set X) → X)) :
    @PolishSpace X τ ↔ @PolishSpace X σ :=
  ⟨fun _ ↦ polishSpace_of_induced_compl_singleton_eq hagree,
    fun _ ↦ polishSpace_of_induced_compl_singleton_eq hagree.symm⟩

/-- If two metrizable topologies `τ` and `σ` on `X` induce the same subspace topology on `X \ {a}`
(with no inclusion assumed between `τ` and `σ`), then they have the same Borel `σ`-algebra, `(X, τ)`
is completely metrizable if and only if `(X, σ)` is completely metrizable, and `(X, τ)` is Polish
if and only if `(X, σ)` is Polish. -/
theorem preservation_of_induced_compl_singleton_eq {X : Type*} {τ σ : TopologicalSpace X}
    [@MetrizableSpace X τ] [@MetrizableSpace X σ] {a : X}
    (hagree : τ.induced ((↑) : ({a}ᶜ : Set X) → X) = σ.induced ((↑) : ({a}ᶜ : Set X) → X)) :
    (@borel X τ = @borel X σ) ∧
      (@IsCompletelyMetrizableSpace X τ ↔ @IsCompletelyMetrizableSpace X σ) ∧
      (@PolishSpace X τ ↔ @PolishSpace X σ) :=
  ⟨borel_eq_of_induced_compl_singleton_eq hagree,
    isCompletelyMetrizableSpace_iff_of_induced_compl_singleton_eq hagree,
    polishSpace_iff_of_induced_compl_singleton_eq hagree⟩

/-! ### Group-Topology Rigidity -/

/-- If `G` is a nontrivial group and `τ` and `σ` are Hausdorff group topologies on `G` inducing the
same subspace topology on `G \ {a}`, then `τ = σ`. -/
@[to_additive
/-- If `G` is a nontrivial additive group and `τ` and `σ` are Hausdorff additive group topologies
on `G` inducing the same subspace topology on `G \ {a}`, then `τ = σ`. -/]
theorem eq_of_isTopologicalGroup_induced_compl_singleton_eq {G : Type*} [Group G] [Nontrivial G]
    {τ σ : TopologicalSpace G} [@IsTopologicalGroup G τ _] [@T2Space G τ]
    [@IsTopologicalGroup G σ _] [@T2Space G σ] {a : G}
    (hagree : τ.induced ((↑) : ({a}ᶜ : Set G) → G) = σ.induced ((↑) : ({a}ᶜ : Set G) → G)) :
    τ = σ := by
  obtain ⟨g, hg⟩ := exists_ne a
  let y : ({a}ᶜ : Set G) := ⟨g, hg⟩
  have hnhds_g : @nhds G τ g = @nhds G σ g := by
    have hτ : map ((↑) : ({a}ᶜ : Set G) → G) (@nhds ({a}ᶜ : Set G) (τ.induced (↑)) y) =
        @nhds G τ g := by
      let : TopologicalSpace G := τ
      exact isOpen_compl_singleton.isOpenEmbedding_subtypeVal.map_nhds_eq y
    have hσ : map ((↑) : ({a}ᶜ : Set G) → G) (@nhds ({a}ᶜ : Set G) (σ.induced (↑)) y) =
        @nhds G σ g := by
      let : TopologicalSpace G := σ
      exact isOpen_compl_singleton.isOpenEmbedding_subtypeVal.map_nhds_eq y
    rw [← hτ, ← hσ, hagree]
  have hnhds_one : @nhds G τ 1 = @nhds G σ 1 := by
    have hτ1 : map (g⁻¹ * ·) (@nhds G τ g) = @nhds G τ 1 := by
      let : TopologicalSpace G := τ
      simp
    have hσ1 : map (g⁻¹ * ·) (@nhds G σ g) = @nhds G σ 1 := by
      let : TopologicalSpace G := σ
      simp
    rw [← hτ1, ← hσ1, hnhds_g]
  exact ‹@IsTopologicalGroup G τ _›.ext ‹@IsTopologicalGroup G σ _› hnhds_one

/-- If `G` is a nontrivial group and `τ` and `σ` are Hausdorff group topologies on `G` inducing the
same subspace topology on `G \ {1}`, then `τ = σ`. -/
@[to_additive
/-- If `G` is a nontrivial additive group and `τ` and `σ` are Hausdorff additive group topologies
on `G` inducing the same subspace topology on `G \ {0}`, then `τ = σ`. -/]
theorem eq_of_isTopologicalGroup_induced_compl_one_eq {G : Type*} [Group G] [Nontrivial G]
    {τ σ : TopologicalSpace G} [@IsTopologicalGroup G τ _] [@T2Space G τ]
    [@IsTopologicalGroup G σ _] [@T2Space G σ]
    (hagree : τ.induced ((↑) : ({(1 : G)}ᶜ : Set G) → G) =
      σ.induced ((↑) : ({(1 : G)}ᶜ : Set G) → G)) :
    τ = σ :=
  eq_of_isTopologicalGroup_induced_compl_singleton_eq hagree

end Papers.arxiv_2609_13827
