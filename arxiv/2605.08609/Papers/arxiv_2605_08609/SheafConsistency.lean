module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Gibson, "Sheaves as a Means of
   Maintaining Consistency in Model-based Systems Engineering", arXiv:2605.08609 (v1),
   https://arxiv.org/abs/2605.08609. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Topology.Sheaves.SheafCondition.PairwiseIntersections
public import Papers.arxiv_2605_08609.ArchitecturalSite

/-!
# Sheaf Consistency Theorem and Compositionality

This module formalizes the Sheaf Consistency Theorem, its equivalent categorical formulations,
and functorial compositionality for design presheaves on architectural sites, following
Sections 1 and 4 of Josh Gibson, *"Sheaves as a Means of Maintaining Consistency in Model-based
Systems Engineering"* (`arXiv:2605.08609v1`).

## Main declarations

* `sheaf_consistency`: equivalence between the sheaf condition `F.IsSheaf` and the pairwise
  intersection condition `F.IsSheafPairwiseIntersections` for any design presheaf `F`.
* `sheaf_consistency_preserves_limits`: equivalence between `F.IsSheaf` and preservation of limits
  of pairwise intersection diagrams `F.IsSheafPreservesLimitPairwiseIntersections`.
* `sheaf_consistency_opens_le_cover`: equivalence between `F.IsSheaf` and the opens-le-cover
  sheaf condition `F.IsSheafOpensLeCover`.
* `sheaf_consistency_tfae`: four-way equivalence (`List.TFAE`) relating `F.IsSheaf`,
  `F.IsSheafPairwiseIntersections`, `F.IsSheafPreservesLimitPairwiseIntersections`, and
  `F.IsSheafOpensLeCover`.
* `compositionality_sheaf`: postcomposition `F ⋙ P` of a sheaf `F` with a limit-preserving
  functor `P` is again a sheaf.
* `compositionality_sheaf_of_preservesLimits`: specialization of `compositionality_sheaf` when
  `P` preserves small limits and the architectural site lives in the morphism universe of `D`.
* `compositionality_pairwise`: postcomposition `F ⋙ P` with a limit-preserving functor `P`
  satisfies `IsSheafPairwiseIntersections`.
* `compositionalitySheaf`: bundled composition sending a sheaf `F : TopCat.Sheaf C X` and a
  limit-preserving functor `P : C ⥤ D` to `TopCat.Sheaf D X`, with `@[simp]` projection lemma
  `compositionalitySheaf_val`.

## Source correspondence

* `sheaf_consistency` formalizes the Sheaf Consistency Theorem (`thm:sheaf-consistency-intro` in
  Section 1 and `thm:sheaf-consistency` in Section 4.1).
* `sheaf_consistency_preserves_limits`, `sheaf_consistency_opens_le_cover`, and
  `sheaf_consistency_tfae` formalize the equivalent formulations of Section 4.4.
* `compositionality_sheaf`, `compositionality_sheaf_of_preservesLimits`,
  `compositionality_pairwise`, and `compositionalitySheaf` formalize functorial compositionality
  along limit-preserving property functors (`rem:compositionality` in Section 4.4).
-/

@[expose] public section

namespace Papers.arxiv_2605_08609

open CategoryTheory TopologicalSpace Opposite

universe u u' v v' w

/-- A design presheaf `F` on an architectural site `X` satisfies the sheaf condition if and only
if it satisfies the pairwise intersection condition. -/
theorem sheaf_consistency
    {C : Type u} [Category.{v} C] {X : ArchitecturalSite.{w}} (F : DesignPresheaf X C) :
    F.IsSheaf ↔ F.IsSheafPairwiseIntersections :=
  F.isSheaf_iff_isSheafPairwiseIntersections

/-- A design presheaf `F` on an architectural site `X` satisfies the sheaf condition if and only
if it preserves the limit of every pairwise intersection diagram. -/
theorem sheaf_consistency_preserves_limits
    {C : Type u} [Category.{v} C] {X : ArchitecturalSite.{w}} (F : DesignPresheaf X C) :
    F.IsSheaf ↔ F.IsSheafPreservesLimitPairwiseIntersections :=
  F.isSheaf_iff_isSheafPreservesLimitPairwiseIntersections

/-- A design presheaf `F` on an architectural site `X` satisfies the sheaf condition if and only
if it satisfies the opens-le-cover sheaf condition. -/
theorem sheaf_consistency_opens_le_cover
    {C : Type u} [Category.{v} C] {X : ArchitecturalSite.{w}} (F : DesignPresheaf X C) :
    F.IsSheaf ↔ F.IsSheafOpensLeCover :=
  F.isSheaf_iff_isSheafOpensLeCover

/-- The four formulations of global design consistency for a design presheaf `F`---the Grothendieck
sheaf condition, the pairwise intersection condition, limit preservation on pairwise intersection
diagrams, and the opens-le-cover condition---are mutually equivalent. -/
theorem sheaf_consistency_tfae
    {C : Type u} [Category.{v} C] {X : ArchitecturalSite.{w}} (F : DesignPresheaf X C) :
    List.TFAE
      [F.IsSheaf,
       F.IsSheafPairwiseIntersections,
       F.IsSheafPreservesLimitPairwiseIntersections,
       F.IsSheafOpensLeCover] := by
  tfae_have 1 ↔ 2 := sheaf_consistency F
  tfae_have 1 ↔ 3 := sheaf_consistency_preserves_limits F
  tfae_have 1 ↔ 4 := sheaf_consistency_opens_le_cover F
  tfae_finish

/-- Postcomposing a design sheaf `F` on an architectural site `X` with a functor `P : C ⥤ D`
that preserves limits of size `(w, w)` yields a design sheaf `F ⋙ P`. -/
theorem compositionality_sheaf
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {X : ArchitecturalSite.{w}} (F : DesignPresheaf X C) (hF : F.IsSheaf)
    (P : C ⥤ D) [Limits.PreservesLimitsOfSize.{w, w} P] :
    TopCat.Presheaf.IsSheaf (F ⋙ P) := by
  have hP : Limits.PreservesLimitsOfSize.{0, w} P :=
    Limits.preservesLimitsOfSize_shrink P
  exact CategoryTheory.Presheaf.isSheaf_comp_of_isSheaf
    (Opens.grothendieckTopology X) F P hF

/-- Specialization of `compositionality_sheaf` when the architectural site lives in the morphism
universe `v'` of `D` and `P : C ⥤ D` preserves small limits. -/
theorem compositionality_sheaf_of_preservesLimits
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {X : ArchitecturalSite.{v'}} (F : DesignPresheaf X C) (hF : F.IsSheaf)
    (P : C ⥤ D) [Limits.PreservesLimits P] :
    TopCat.Presheaf.IsSheaf (F ⋙ P) :=
  compositionality_sheaf F hF P

/-- Postcomposing a design sheaf `F` on an architectural site `X` with a limit-preserving functor
`P : C ⥤ D` yields a design presheaf satisfying the pairwise intersection condition. -/
theorem compositionality_pairwise
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {X : ArchitecturalSite.{w}} (F : DesignPresheaf X C) (hF : F.IsSheaf)
    (P : C ⥤ D) [Limits.PreservesLimitsOfSize.{w, w} P] :
    TopCat.Presheaf.IsSheafPairwiseIntersections (F ⋙ P) :=
  (sheaf_consistency (F ⋙ P)).mp (compositionality_sheaf F hF P)

/-- Bundled functorial postcomposition sending a `C`-valued sheaf `F` on an architectural site
`X` and a limit-preserving functor `P : C ⥤ D` to a `D`-valued sheaf on `X`. -/
def compositionalitySheaf
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {X : ArchitecturalSite.{w}} (F : TopCat.Sheaf C X) (P : C ⥤ D)
    [Limits.PreservesLimitsOfSize.{w, w} P] :
    TopCat.Sheaf D X :=
  ⟨F.1 ⋙ P, compositionality_sheaf F.1 F.2 P⟩

/-- The underlying presheaf of `compositionalitySheaf F P` is `F.1 ⋙ P`. -/
@[simp]
theorem compositionalitySheaf_val
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {X : ArchitecturalSite.{w}} (F : TopCat.Sheaf C X) (P : C ⥤ D)
    [Limits.PreservesLimitsOfSize.{w, w} P] :
    (compositionalitySheaf F P).1 = F.1 ⋙ P :=
  rfl

end Papers.arxiv_2605_08609
