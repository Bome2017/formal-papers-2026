module

/- Source paper attribution (adapted work):
   Adapted from S. Bardyla, L. Elliott, and Y. Péresse, "Maximal subgroups of homeomorphism
   groups", arXiv:2608.28211 (v1), https://arxiv.org/abs/2608.28211. Copyright © 2026 S. Bardyla,
   L. Elliott, and Y. Péresse, licensed under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode (subject to the Section 5 disclaimer of
   warranties: provided without warranties of any kind). This file is an AI-generated Lean 4
   adaptation of the source preprint and does not imply endorsement by the authors or licensor.
-/

public import Mathlib.Order.Setoid.Partition
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Order.Filter.Ultrafilter.Cardinality
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Topological Moieties, Homeoclastic Spaces, and TM Ultrafilters

This module develops the topological foundations of topological moieties, homeoclastic spaces,
$\kappa$-homeoclastic spaces, and topological moiety filters and ultrafilters from Sections 2 and 3
of S. Bardyla, L. Elliott, and Y. Péresse, *Maximal subgroups of homeomorphism groups*
(`arXiv:2608.28211v1`), proved under standard Lean axioms.

## Main declarations

- **Topological moieties**:
  - `TopologicalSpace.IsTopologicalMoiety`, `TopologicalSpace.isTopologicalMoiety_def`,
    `TopologicalSpace.isTopologicalMoiety_iff`, `TopologicalSpace.isTopologicalMoiety_compl`.
  - `TopologicalSpace.nonempty_sum_homeomorph_of_isTopologicalMoiety`,
    `Homeomorph.isTopologicalMoiety_image`, `Homeomorph.isTopologicalMoiety_preimage`.
  - `TopologicalSpace.IsTopologicalMoiety.image_val`,
    `TopologicalSpace.IsTopologicalMoiety.of_preimage_val`.
- **Homeoclastic spaces**:
  - `TopologicalSpace.IsHomeoclastic`,
    `TopologicalSpace.IsHomeoclastic.homeomorph_or_compl_homeomorph_of_isClopen`,
    `TopologicalSpace.clopen_partition_dichotomy_iff_isPartition`,
    `TopologicalSpace.IsHomeoclastic.exists_mem_homeomorph_of_isPartition_two`.
  - `Homeomorph.isHomeoclastic`, `Homeomorph.isHomeoclastic_iff`,
    `TopologicalSpace.IsTopologicalMoiety.isHomeoclastic`,
    `TopologicalSpace.IsHomeoclastic.exists_isTopologicalMoiety`.
  - `TopologicalSpace.IsHomeoclastic.infinite`,
    `TopologicalSpace.IsHomeoclastic.exists_fin_moiety_partition`,
    `TopologicalSpace.IsHomeoclastic.exists_fin_moiety_partition_iff`.
- **$\kappa$-homeoclastic spaces**:
  - `TopologicalSpace.IsKappaHomeoclastic`, `TopologicalSpace.isKappaHomeoclastic_def`,
    `Homeomorph.isKappaHomeoclastic_iff`, `TopologicalSpace.isKappaHomeoclastic_iff_indexed`.
  - `TopologicalSpace.isTopologicalMoiety_biUnion_of_indexed_partition`,
    `TopologicalSpace.IsKappaHomeoclastic.mono`.
- **Topological moiety filters and ultrafilters**:
  - `TopologicalSpace.IsTMFilter`, `TopologicalSpace.IsTMUltrafilter`,
    `TopologicalSpace.TMFilter`, `TopologicalSpace.TMUltrafilter`.
  - `TopologicalSpace.isTMUltrafilter_iff_maximal`,
    `TopologicalSpace.TMFilter.isMax_iff_isTMUltrafilter`,
    `TopologicalSpace.two_pow_two_pow_le_card_tmUltrafilter`.
- **Discrete and product constructions**:
  - `TopologicalSpace.isKappaHomeoclastic_of_discreteTopology`,
    `TopologicalSpace.isKappaHomeoclastic_prod_of_discrete`.

## Source correspondence

- Section 2:
  - Unlabeled Definition (`Moieties.tex`, lines 192–196): `TopologicalSpace.IsTopologicalMoiety`,
    `TopologicalSpace.isTopologicalMoiety_compl`.
  - Definition 2.2 (`Moieties.tex`, lines 198–208): `TopologicalSpace.IsHomeoclastic`,
    `TopologicalSpace.IsHomeoclastic.infinite`,
    `TopologicalSpace.IsHomeoclastic.exists_fin_moiety_partition` (for $2 \le n$, since a single
    topological moiety on a nonempty space has nonempty complement and cannot cover the whole
    space; see `TopologicalSpace.not_exists_fin_moiety_partition_of_le_one`).
  - Definition 2.3 (`Moieties.tex`, lines 210–214):
    `TopologicalSpace.IsKappaHomeoclastic`, `TopologicalSpace.IsKappaHomeoclastic.mono`.
  - Example 2.4(i) (`Moieties.tex`, lines 220–221):
    `TopologicalSpace.isKappaHomeoclastic_of_discreteTopology`.
- Section 3:
  - Lemma 3.1 (`Moieties.tex`, lines 346–348):
    `TopologicalSpace.IsTopologicalMoiety.image_val`,
    `TopologicalSpace.IsTopologicalMoiety.of_preimage_val`.
  - Unlabeled definitions of TM filters and TM ultrafilters (`Moieties.tex`, lines 357–362):
    `TopologicalSpace.IsTMFilter`, `TopologicalSpace.IsTMUltrafilter`,
    `TopologicalSpace.TMFilter`, `TopologicalSpace.TMUltrafilter`.
  - Lemma 3.3 (`Moieties.tex`, lines 365–377):
    `TopologicalSpace.isTMUltrafilter_iff_maximal`,
    `TopologicalSpace.TMFilter.isMax_iff_isTMUltrafilter`.
  - Lemma 3.4 (`Moieties.tex`, lines 382–396):
    `TopologicalSpace.two_pow_two_pow_le_card_tmUltrafilter`.
  - Proposition 3.5 (`Moieties.tex`, lines 400–435):
    `TopologicalSpace.isKappaHomeoclastic_prod_of_discrete`.

## Formalization Notes

None.
-/

public section

open scoped Cardinal Filter Topology
open Function Set

universe u v

namespace Papers.arxiv_2608_28211

/-! ### Private topological disjoint-union helpers -/

section PrivateHelpers

private noncomputable def homeomorphDisjointOpenUnion {X : Type u} [TopologicalSpace X]
    {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (hdj : Disjoint A B) :
    A ⊕ B ≃ₜ ↥(A ∪ B) := by
  let f : A ⊕ B → ↥(A ∪ B) :=
    Sum.elim (Set.inclusion subset_union_left) (Set.inclusion subset_union_right)
  have hbij : Bijective f := by
    refine ⟨?_, fun ⟨x, hx⟩ ↦ hx.elim (fun h ↦ ⟨.inl ⟨x, h⟩, rfl⟩) (fun h ↦ ⟨.inr ⟨x, h⟩, rfl⟩)⟩
    rintro (a | a) (b | b) hab
    · have hval : (a : X) = (b : X) := congrArg (Subtype.val : ↥(A ∪ B) → X) hab
      exact congrArg Sum.inl (Subtype.ext hval)
    · have hval : (a : X) = (b : X) := congrArg (Subtype.val : ↥(A ∪ B) → X) hab
      exact False.elim (hdj.le_bot ⟨a.2, hval ▸ b.2⟩)
    · have hval : (a : X) = (b : X) := congrArg (Subtype.val : ↥(A ∪ B) → X) hab
      exact False.elim (hdj.le_bot ⟨b.2, hval ▸ a.2⟩)
    · have hval : (a : X) = (b : X) := congrArg (Subtype.val : ↥(A ∪ B) → X) hab
      exact congrArg Sum.inr (Subtype.ext hval)
  exact (Equiv.ofBijective f hbij).toHomeomorphOfContinuousOpen
    ((continuous_inclusion subset_union_left).sumElim (continuous_inclusion subset_union_right))
    ((hA.isOpenMap_inclusion subset_union_left).sumElim (hB.isOpenMap_inclusion subset_union_right))

private noncomputable def homeomorphSumComplOfIsClopen {X : Type u} [TopologicalSpace X]
    {A : Set X} (hA : IsClopen A) : A ⊕ ↥Aᶜ ≃ₜ X :=
  (homeomorphDisjointOpenUnion hA.isOpen hA.compl.isOpen disjoint_compl_right).trans
    ((Homeomorph.setCongr (union_compl_self A)).trans (Homeomorph.Set.univ X))

private noncomputable def homeomorphSigmaOfDisjointOpen {ι : Type v} {X : Type u}
    [TopologicalSpace X] {A : ι → Set X} (hA : ∀ i, IsOpen (A i))
    (hdj : Pairwise (Disjoint on A)) : (Σ i, A i) ≃ₜ ↥(⋃ i, A i) := by
  let f : (Σ i, A i) → ↥(⋃ i, A i) := fun p ↦ Set.inclusion (subset_iUnion A p.1) p.2
  have hbij : Bijective f := by
    refine ⟨?_, fun ⟨x, hx⟩ ↦ let ⟨i, hxi⟩ := mem_iUnion.mp hx; ⟨⟨i, ⟨x, hxi⟩⟩, rfl⟩⟩
    rintro ⟨i, x⟩ ⟨j, y⟩ hxy
    have hval : (x : X) = (y : X) := congrArg Subtype.val hxy
    by_cases hij : i = j
    · subst hij; exact congrArg (Sigma.mk i) (Subtype.ext hval)
    · exact False.elim ((hdj hij).le_bot ⟨x.2, hval ▸ y.2⟩)
  exact (Equiv.ofBijective f hbij).toHomeomorphOfContinuousOpen
    (continuous_sigma fun i ↦ continuous_inclusion (subset_iUnion A i))
    (isOpenMap_sigma.mpr fun i ↦ (hA i).isOpenMap_inclusion (subset_iUnion A i))

private def homeomorphSigmaCongrRight {ι : Type v} {Y₁ Y₂ : ι → Type u}
    [∀ i, TopologicalSpace (Y₁ i)] [∀ i, TopologicalSpace (Y₂ i)]
    (e : ∀ i, Y₁ i ≃ₜ Y₂ i) : (Σ i, Y₁ i) ≃ₜ Σ i, Y₂ i where
  toEquiv := Equiv.sigmaCongrRight fun i ↦ (e i).toEquiv
  continuous_toFun := Continuous.sigma_map fun i ↦ (e i).continuous
  continuous_invFun := Continuous.sigma_map fun i ↦ (e i).symm.continuous

private def homeomorphSigmaEquivProd (I : Type v) (X : Type u)
    [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace X] : (Σ _ : I, X) ≃ₜ I × X where
  toEquiv := Equiv.sigmaEquivProd I X
  continuous_toFun := continuous_sigma fun i ↦ Continuous.prodMk_right i
  continuous_invFun := continuous_def.mpr fun S hS ↦ by
    rw [isOpen_sigma_iff] at hS
    have hpre : (Equiv.sigmaEquivProd I X).invFun ⁻¹' S =
        ⋃ i : I, ({i} : Set I) ×ˢ (Sigma.mk i ⁻¹' S) := by ext ⟨i, x⟩; simp
    rw [hpre]
    exact isOpen_iUnion fun i ↦ (isOpen_discrete {i}).prod (hS i)

private def homeomorphSliceSigma {I : Type v} {X : Type u}
    [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace X] (W : Set (I × X)) :
    ↥W ≃ₜ Σ i : I, ↥(Prod.mk i ⁻¹' W) where
  toFun w := ⟨w.1.1, ⟨w.1.2, w.2⟩⟩
  invFun p := ⟨(p.1, p.2.1), p.2.2⟩
  left_inv w := by cases w; rfl
  right_inv p := by rcases p with ⟨i, x, hx⟩; rfl
  continuous_toFun := continuous_def.mpr fun S hS ↦ by
    rw [isOpen_sigma_iff] at hS
    choose O hOopen hOeq using fun i ↦ isOpen_induced_iff.mp (hS i)
    have hpre : (fun w : ↥W ↦ (⟨w.1.1, ⟨w.1.2, w.2⟩⟩ : Σ i : I, ↥(Prod.mk i ⁻¹' W))) ⁻¹' S =
        (Subtype.val : ↥W → I × X) ⁻¹' (⋃ i : I, ({i} : Set I) ×ˢ O i) := by
      ext ⟨⟨i, x⟩, hw⟩
      have hmem : (⟨x, hw⟩ : ↥(Prod.mk i ⁻¹' W)) ∈ Sigma.mk i ⁻¹' S ↔ x ∈ O i := by
        rw [← hOeq i]; rfl
      simpa [mem_iUnion] using hmem
    rw [hpre]
    exact (isOpen_iUnion fun i ↦ (isOpen_discrete {i}).prod (hOopen i)).preimage
      continuous_subtype_val
  continuous_invFun := continuous_sigma fun i ↦
    ((Continuous.prodMk_right i).comp continuous_subtype_val).subtype_mk _

private lemma pairwise_disjoint_range_prod {α β γ : Type*} (e : α × β ≃ γ) :
    Pairwise (Disjoint on fun i : α ↦ Set.range fun j : β ↦ e (i, j)) := by
  intro i₁ i₂ hi
  change Disjoint (Set.range fun j : β ↦ e (i₁, j)) (Set.range fun j : β ↦ e (i₂, j))
  rw [disjoint_iff_inter_eq_empty]
  ext x
  simp only [mem_inter_iff, mem_range, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨j₁, rfl⟩ ⟨j₂, h⟩
  exact hi (congrArg Prod.fst (e.injective h.symm))

private lemma iUnion_range_prod_eq_univ {α β γ : Type*} (e : α × β ≃ γ) :
    (⋃ i : α, Set.range fun j : β ↦ e (i, j)) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_range, mem_univ, iff_true]
  exact ⟨(e.symm x).1, (e.symm x).2, e.apply_symm_apply x⟩

end PrivateHelpers

/-! ### 1. Topological moieties -/

namespace TopologicalSpace

section Moiety

variable {X : Type u} [TopologicalSpace X]

/-- A subset `M` of a topological space `X` is a topological moiety of `X` if `M` is clopen and
the spaces `M`, `Mᶜ`, and `X` are pairwise homeomorphic. -/
def IsTopologicalMoiety (M : Set X) : Prop :=
  IsClopen M ∧ Nonempty (M ≃ₜ X) ∧ Nonempty (↥Mᶜ ≃ₜ X) ∧ Nonempty (M ≃ₜ ↥Mᶜ)

/-- Definitional unfolding of `IsTopologicalMoiety`. -/
theorem isTopologicalMoiety_def (M : Set X) :
    IsTopologicalMoiety M ↔
      IsClopen M ∧ Nonempty (M ≃ₜ X) ∧ Nonempty (↥Mᶜ ≃ₜ X) ∧ Nonempty (M ≃ₜ ↥Mᶜ) :=
  Iff.rfl

/-- A subset `M` is a topological moiety of `X` if and only if `M` is clopen and both `M` and `Mᶜ`
are homeomorphic to `X`. -/
@[grind =]
theorem isTopologicalMoiety_iff {M : Set X} :
    IsTopologicalMoiety M ↔ IsClopen M ∧ Nonempty (M ≃ₜ X) ∧ Nonempty (↥Mᶜ ≃ₜ X) :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩,
    fun ⟨hcl, ⟨e₁⟩, ⟨e₂⟩⟩ ↦ ⟨hcl, ⟨e₁⟩, ⟨e₂⟩, ⟨e₁.trans e₂.symm⟩⟩⟩

/-- The complement of `M` is a topological moiety of `X` if and only if `M` is. -/
@[simp]
theorem isTopologicalMoiety_compl {M : Set X} :
    IsTopologicalMoiety Mᶜ ↔ IsTopologicalMoiety M := by
  simp only [isTopologicalMoiety_iff, isClopen_compl_iff]
  refine ⟨fun ⟨hcl, ⟨e₁⟩, ⟨e₂⟩⟩ ↦
      ⟨hcl, ⟨(Homeomorph.setCongr (compl_compl M)).symm.trans e₂⟩, ⟨e₁⟩⟩,
    fun ⟨hcl, ⟨e₁⟩, ⟨e₂⟩⟩ ↦
      ⟨hcl, ⟨e₂⟩, ⟨(Homeomorph.setCongr (compl_compl M)).trans e₁⟩⟩⟩

namespace IsTopologicalMoiety

variable {M : Set X}

/-- A topological moiety is clopen. -/
theorem isClopen (h : IsTopologicalMoiety M) : IsClopen M := h.1

/-- A topological moiety is homeomorphic to the ambient space. -/
theorem nonempty_homeomorph (h : IsTopologicalMoiety M) : Nonempty (M ≃ₜ X) := h.2.1

/-- The complement of a topological moiety is homeomorphic to the ambient space. -/
theorem nonempty_compl_homeomorph (h : IsTopologicalMoiety M) : Nonempty (↥Mᶜ ≃ₜ X) := h.2.2.1

/-- A topological moiety is homeomorphic to its complement. -/
theorem nonempty_homeomorph_compl (h : IsTopologicalMoiety M) : Nonempty (M ≃ₜ ↥Mᶜ) := h.2.2.2

/-- The complement of a topological moiety is a topological moiety. -/
theorem compl (h : IsTopologicalMoiety M) : IsTopologicalMoiety Mᶜ :=
  isTopologicalMoiety_compl.mpr h

/-- In a nonempty topological space, every topological moiety is nonempty. -/
theorem nonempty_of_nonempty [Nonempty X] (h : IsTopologicalMoiety M) : M.Nonempty := by
  obtain ⟨e⟩ := h.nonempty_homeomorph
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨(e.symm x : X), (e.symm x).2⟩

/-- In a nonempty topological space, the complement of every topological moiety is nonempty. -/
theorem compl_nonempty_of_nonempty [Nonempty X] (h : IsTopologicalMoiety M) : Mᶜ.Nonempty :=
  h.compl.nonempty_of_nonempty

/-- In a nonempty topological space, no topological moiety is empty. -/
theorem ne_empty_of_nonempty [Nonempty X] (h : IsTopologicalMoiety M) : M ≠ ∅ :=
  h.nonempty_of_nonempty.ne_empty

/-- In a nonempty topological space, no topological moiety equals the whole space. -/
theorem ne_univ_of_nonempty [Nonempty X] (h : IsTopologicalMoiety M) : M ≠ Set.univ := by
  intro hM
  exact h.compl_nonempty_of_nonempty.ne_empty (by simp [hM])

end IsTopologicalMoiety

/-- Any space `X` possessing a topological moiety is homeomorphic to `X ⊕ X`. -/
theorem nonempty_sum_homeomorph_of_isTopologicalMoiety {M : Set X}
    (hM : IsTopologicalMoiety M) : Nonempty (X ⊕ X ≃ₜ X) := by
  obtain ⟨e₁⟩ := hM.nonempty_homeomorph
  obtain ⟨e₂⟩ := hM.nonempty_compl_homeomorph
  exact ⟨(e₁.symm.sumCongr e₂.symm).trans (homeomorphSumComplOfIsClopen hM.isClopen)⟩

end Moiety

end TopologicalSpace

namespace Homeomorph

section MoietyTransport

open Papers.arxiv_2608_28211.TopologicalSpace

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homeomorphisms preserve and reflect topological moieties under direct image. -/
@[simp]
theorem isTopologicalMoiety_image (e : X ≃ₜ Y) {M : Set X} :
    IsTopologicalMoiety (e '' M) ↔ IsTopologicalMoiety M := by
  simp only [isTopologicalMoiety_iff]
  have hcl : IsClopen (e '' M) ↔ IsClopen M :=
    ⟨fun h ↦ ⟨e.isClosed_image.mp h.1, e.isOpen_image.mp h.2⟩,
      fun h ↦ ⟨e.isClosed_image.mpr h.1, e.isOpen_image.mpr h.2⟩⟩
  have hsub : Nonempty (↥(e '' M) ≃ₜ Y) ↔ Nonempty (M ≃ₜ X) :=
    ⟨fun ⟨f⟩ ↦ ⟨(e.image M).trans (f.trans e.symm)⟩,
      fun ⟨f⟩ ↦ ⟨(e.image M).symm.trans (f.trans e)⟩⟩
  have hcompl : Nonempty (↥(e '' M)ᶜ ≃ₜ Y) ↔ Nonempty (↥Mᶜ ≃ₜ X) := by
    have heq : (e '' M)ᶜ = e '' Mᶜ := (e.image_compl M).symm
    refine ⟨fun ⟨f⟩ ↦
        ⟨(e.image Mᶜ).trans ((_root_.Homeomorph.setCongr heq).symm.trans (f.trans e.symm))⟩,
      fun ⟨f⟩ ↦ ⟨(_root_.Homeomorph.setCongr heq).trans ((e.image Mᶜ).symm.trans (f.trans e))⟩⟩
  exact and_congr hcl (and_congr hsub hcompl)

/-- Homeomorphisms preserve and reflect topological moieties under preimage. -/
@[simp]
theorem isTopologicalMoiety_preimage (e : X ≃ₜ Y) {M : Set Y} :
    IsTopologicalMoiety (e ⁻¹' M) ↔ IsTopologicalMoiety M := by
  rw [← e.image_symm, isTopologicalMoiety_image e.symm]

end MoietyTransport

end Homeomorph

namespace TopologicalSpace

section MoietyTransitivity

variable {X : Type u} [TopologicalSpace X]

/-- Transitivity of topological moieties: if `A` is a topological moiety of `X` and `B` is a
topological moiety of the subspace `A`, then the image `(↑) '' B` is a topological moiety of `X`. -/
theorem IsTopologicalMoiety.image_val {A : Set X} (hA : IsTopologicalMoiety A)
    {B : Set A} (hB : IsTopologicalMoiety B) : IsTopologicalMoiety ((↑) '' B : Set X) := by
  rw [isTopologicalMoiety_iff]
  have hBcl : IsClopen ((↑) '' B : Set X) :=
    ⟨hB.isClopen.1.trans hA.isClopen.1, hB.isClopen.2.trans hA.isClopen.2⟩
  obtain ⟨eA⟩ := hA.nonempty_homeomorph
  obtain ⟨eAc⟩ := hA.nonempty_compl_homeomorph
  obtain ⟨eB⟩ := hB.nonempty_homeomorph
  obtain ⟨eBc⟩ := hB.nonempty_compl_homeomorph
  obtain ⟨eSum⟩ := nonempty_sum_homeomorph_of_isTopologicalMoiety hA
  refine ⟨hBcl,
    ⟨(Topology.IsEmbedding.subtypeVal.homeomorphImage B).symm.trans (eB.trans eA)⟩, ?_⟩
  have hsub : ((↑) '' B : Set X) ⊆ A := Subtype.coe_image_subset A B
  have hcompl_eq : ((↑) '' B : Set X)ᶜ = Aᶜ ∪ (A \ ((↑) '' B : Set X)) := by
    ext x
    simp only [mem_compl_iff, mem_union, mem_sdiff]
    exact ⟨fun hx ↦ by by_cases hxA : x ∈ A <;> [exact Or.inr ⟨hxA, hx⟩; exact Or.inl hxA],
      fun hx ↦ hx.elim (fun hxA hB' ↦ hxA (hsub hB')) And.right⟩
  have hdiff_eq : ((↑) '' Bᶜ : Set X) = A \ ((↑) '' B : Set X) := by
    ext x
    refine ⟨?_, fun ⟨hxA, hxB⟩ ↦ ⟨⟨x, hxA⟩, fun h ↦ hxB ⟨⟨x, hxA⟩, h, rfl⟩, rfl⟩⟩
    rintro ⟨⟨y, hyA⟩, hyBc, rfl⟩
    exact ⟨hyA, fun ⟨⟨z, _⟩, hzB, hz⟩ ↦ hyBc (by cases hz; exact hzB)⟩
  have hdj : Disjoint Aᶜ (A \ ((↑) '' B : Set X)) := disjoint_compl_left.mono_right sdiff_subset
  have eDiff : ↥(A \ ((↑) '' B : Set X)) ≃ₜ X :=
    (Homeomorph.setCongr hdiff_eq).symm.trans
      ((Topology.IsEmbedding.subtypeVal.homeomorphImage Bᶜ).symm.trans (eBc.trans eA))
  have eUnion : ↥(Aᶜ ∪ (A \ ((↑) '' B : Set X))) ≃ₜ X :=
    (homeomorphDisjointOpenUnion hA.isClopen.compl.isOpen
      (hA.isClopen.diff hBcl).isOpen hdj).symm.trans ((eAc.sumCongr eDiff).trans eSum)
  exact ⟨(Homeomorph.setCongr hcompl_eq).trans eUnion⟩

/-- If `B ⊆ A`, `A` is a topological moiety of `X`, and `(↑) ⁻¹' B` is a topological moiety of `A`,
then `B` is a topological moiety of `X`. -/
theorem IsTopologicalMoiety.of_preimage_val {A B : Set X} (hBA : B ⊆ A)
    (hA : IsTopologicalMoiety A) (hB : IsTopologicalMoiety ((↑) ⁻¹' B : Set A)) :
    IsTopologicalMoiety B := by
  have himg : ((↑) '' ((↑) ⁻¹' B : Set A) : Set X) = B := by
    rw [Subtype.image_preimage_coe, inter_eq_self_of_subset_right hBA]
  exact himg ▸ hA.image_val hB

end MoietyTransitivity

/-! ### 2. Homeoclastic spaces -/

/-- A nonempty topological space `X` is homeoclastic if it is Hausdorff, its topological moieties
form a subbasis for its topology, every binary clopen partition has at least one piece homeomorphic
to `X`, and a clopen subspace is homeomorphic to `X` if and only if it contains a topological
moiety of `X`. -/
class IsHomeoclastic (X : Type u) [TopologicalSpace X] : Prop where
  /-- A homeoclastic space is nonempty. -/
  nonempty : Nonempty X
  /-- A homeoclastic space is Hausdorff. -/
  t2Space : T2Space X
  /-- The topological moieties of `X` form a subbasis for the topology of `X`. -/
  eq_generateFrom_moieties :
    ‹TopologicalSpace X› = _root_.TopologicalSpace.generateFrom {M : Set X | IsTopologicalMoiety M}
  /-- Whenever `X` is partitioned into two clopen sets `A` and `B`, at least one of `A` or `B` is
  homeomorphic to `X`. -/
  homeomorph_or_homeomorph_of_clopen_partition :
    ∀ ⦃A B : Set X⦄, IsClopen A → IsClopen B → Disjoint A B → A ∪ B = Set.univ →
      Nonempty (A ≃ₜ X) ∨ Nonempty (B ≃ₜ X)
  /-- A clopen subspace of `X` is homeomorphic to `X` if and only if it contains a topological
  moiety of `X`. -/
  clopen_homeomorph_iff_exists_moiety :
    ∀ ⦃U : Set X⦄, IsClopen U → (Nonempty (U ≃ₜ X) ↔ ∃ M ⊆ U, IsTopologicalMoiety M)

attribute [instance] IsHomeoclastic.nonempty IsHomeoclastic.t2Space

section Homeoclastic

variable {X : Type u} [TopologicalSpace X]

/-- In a homeoclastic space, for every clopen set `A`, either `A` or `Aᶜ` is homeomorphic to `X`. -/
theorem IsHomeoclastic.homeomorph_or_compl_homeomorph_of_isClopen [IsHomeoclastic X]
    {A : Set X} (hA : IsClopen A) :
    Nonempty (A ≃ₜ X) ∨ Nonempty (↥Aᶜ ≃ₜ X) :=
  IsHomeoclastic.homeomorph_or_homeomorph_of_clopen_partition hA hA.compl
    disjoint_compl_right (union_compl_self A)

/-- On any topological space, the binary clopen disjoint-cover dichotomy is equivalent to the
condition that every 2-element clopen `Setoid.IsPartition` has a piece homeomorphic to `X`. -/
theorem clopen_partition_dichotomy_iff_isPartition :
    (∀ ⦃A B : Set X⦄, IsClopen A → IsClopen B → Disjoint A B → A ∪ B = Set.univ →
      Nonempty (A ≃ₜ X) ∨ Nonempty (B ≃ₜ X)) ↔
    (∀ ⦃P : Set (Set X)⦄, Setoid.IsPartition P → #P = 2 → (∀ A ∈ P, IsClopen A) →
      ∃ A ∈ P, Nonempty (A ≃ₜ X)) := by
  refine ⟨fun h P hP hcard hcl ↦ ?_, fun h A B hA hB hdj hunion ↦ ?_⟩
  · have hfin2 : #(ULift.{u} (Fin 2)) = #P := by simpa using hcard.symm
    obtain ⟨e⟩ := Cardinal.eq.mp hfin2
    let A : Set X := (e ⟨0⟩).1
    let B : Set X := (e ⟨1⟩).1
    have hAP : A ∈ P := (e ⟨0⟩).2
    have hBP : B ∈ P := (e ⟨1⟩).2
    have hAB : A ≠ B := fun heq ↦ by
      have h01 : (⟨0⟩ : ULift.{u} (Fin 2)) = ⟨1⟩ := e.injective (Subtype.ext heq)
      exact Fin.zero_ne_one (congrArg ULift.down h01)
    have hPeq : P = {A, B} := by
      ext C
      refine ⟨fun hC ↦ ?_, fun hC ↦ by rcases hC with rfl | rfl <;> assumption⟩
      obtain ⟨⟨i⟩, hi⟩ := e.surjective ⟨C, hC⟩
      fin_cases i
      · exact Or.inl (congrArg Subtype.val hi).symm
      · exact Or.inr (congrArg Subtype.val hi).symm
    have hdj : Disjoint A B := hP.pairwiseDisjoint hAP hBP hAB
    have hunion : A ∪ B = Set.univ := by
      have hsU := hP.sUnion_eq_univ
      rwa [hPeq, sUnion_pair] at hsU
    exact (h (hcl A hAP) (hcl B hBP) hdj hunion).elim
      (fun hAX ↦ ⟨A, hAP, hAX⟩) (fun hBX ↦ ⟨B, hBP, hBX⟩)
  · by_cases hA0 : A = ∅
    · subst hA0; rw [empty_union] at hunion
      exact Or.inr ⟨(Homeomorph.setCongr hunion).trans (Homeomorph.Set.univ X)⟩
    · by_cases hB0 : B = ∅
      · subst hB0; rw [union_empty] at hunion
        exact Or.inl ⟨(Homeomorph.setCongr hunion).trans (Homeomorph.Set.univ X)⟩
      · have hAB : A ≠ B := fun heq ↦ hA0 (hdj.eq_bot_of_le heq.le)
        let P : Set (Set X) := {A, B}
        have hpd : P.PairwiseDisjoint id := by
          rintro C (rfl | rfl) D (rfl | rfl) hCD
          · exact (hCD rfl).elim
          · exact hdj
          · exact hdj.symm
          · exact (hCD rfl).elim
        have hcov : ∀ x : X, ∃ C ∈ P, x ∈ C := fun x ↦
          (hunion ▸ mem_univ x).elim (fun hxA ↦ ⟨A, Or.inl rfl, hxA⟩)
            (fun hxB ↦ ⟨B, Or.inr rfl, hxB⟩)
        have hemp : ∅ ∉ P := by rintro (h1 | h2) <;> [exact hA0 h1.symm; exact hB0 h2.symm]
        have hP : Setoid.IsPartition P := hpd.isPartition_of_exists_of_ne_empty hcov hemp
        have hcard : #P = 2 := by
          let f : ULift.{u} (Fin 2) → ↥P := fun i ↦
            if i.down = 0 then ⟨A, Or.inl rfl⟩ else ⟨B, Or.inr rfl⟩
          have hf : Bijective f := by
            refine ⟨fun ⟨i⟩ ⟨j⟩ hij ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
            · fin_cases i <;> fin_cases j
              · rfl
              · exact False.elim (hAB (congrArg Subtype.val hij))
              · exact False.elim (hAB (congrArg Subtype.val hij).symm)
              · rfl
            · rcases hC with rfl | rfl
              · exact ⟨⟨0⟩, rfl⟩
              · exact ⟨⟨1⟩, rfl⟩
          have heq : #P = #(ULift.{u} (Fin 2)) := Cardinal.mk_congr (Equiv.ofBijective f hf).symm
          simpa using heq
        obtain ⟨C, rfl | rfl, hCX⟩ := h hP hcard (by rintro C (rfl | rfl) <;> assumption)
        · exact Or.inl hCX
        · exact Or.inr hCX

/-- Every 2-element clopen partition of a homeoclastic space has a piece homeomorphic to `X`. -/
theorem IsHomeoclastic.exists_mem_homeomorph_of_isPartition_two [IsHomeoclastic X]
    {P : Set (Set X)} (hP : Setoid.IsPartition P) (hcard : #P = 2)
    (hclopen : ∀ A ∈ P, IsClopen A) :
    ∃ A ∈ P, Nonempty (A ≃ₜ X) :=
  (clopen_partition_dichotomy_iff_isPartition.mp
    IsHomeoclastic.homeomorph_or_homeomorph_of_clopen_partition) hP hcard hclopen

/-- Every homeoclastic space possesses at least one topological moiety. -/
theorem IsHomeoclastic.exists_isTopologicalMoiety [IsHomeoclastic X] :
    ∃ M : Set X, IsTopologicalMoiety M := by
  obtain ⟨M, _, hM⟩ :=
    (IsHomeoclastic.clopen_homeomorph_iff_exists_moiety isClopen_univ).mp
      ⟨Homeomorph.Set.univ X⟩
  exact ⟨M, hM⟩

end Homeoclastic

end TopologicalSpace

namespace Homeomorph

section HomeoclasticTransport

open Papers.arxiv_2608_28211.TopologicalSpace

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Any topological space homeomorphic to a homeoclastic space is homeoclastic. -/
theorem isHomeoclastic (e : X ≃ₜ Y) [IsHomeoclastic X] : IsHomeoclastic Y where
  nonempty := e.toEquiv.nonempty_congr.mp IsHomeoclastic.nonempty
  t2Space := e.symm.isEmbedding.t2Space
  eq_generateFrom_moieties := by
    let g : Y → X := e.symm
    calc
      ‹TopologicalSpace Y› = _root_.TopologicalSpace.induced g ‹TopologicalSpace X› :=
        e.symm.induced_eq.symm
      _ = _root_.TopologicalSpace.induced g
            (_root_.TopologicalSpace.generateFrom {M : Set X | IsTopologicalMoiety M}) :=
          congrArg (_root_.TopologicalSpace.induced g)
            (IsHomeoclastic.eq_generateFrom_moieties (X := X))
      _ = _root_.TopologicalSpace.generateFrom
            (preimage g '' {M : Set X | IsTopologicalMoiety M}) := induced_generateFrom_eq
      _ = _root_.TopologicalSpace.generateFrom {N : Set Y | IsTopologicalMoiety N} := by
          congr 1
          ext N
          simp only [mem_image, Set.mem_ofPred_eq]
          refine ⟨fun ⟨M, hM, hMN⟩ ↦ ?_,
            fun hN ↦ ⟨e ⁻¹' N, (isTopologicalMoiety_preimage e).mpr hN, ?_⟩⟩
          · rw [← hMN]
            exact (isTopologicalMoiety_preimage e.symm).mpr hM
          · change e.symm ⁻¹' (e ⁻¹' N) = N
            rw [← e.image_eq_preimage_symm, e.image_preimage]
  homeomorph_or_homeomorph_of_clopen_partition := by
    intro A B hA hB hdj hunion
    have hA' : IsClopen (e ⁻¹' A) := hA.preimage e.continuous
    have hB' : IsClopen (e ⁻¹' B) := hB.preimage e.continuous
    have hdj' : Disjoint (e ⁻¹' A) (e ⁻¹' B) := hdj.preimage e
    have hunion' : e ⁻¹' A ∪ e ⁻¹' B = _root_.Set.univ := by
      rw [← preimage_union, hunion, preimage_univ]
    rcases IsHomeoclastic.homeomorph_or_homeomorph_of_clopen_partition hA' hB' hdj' hunion' with
      hAX | hBX
    · obtain ⟨f⟩ := hAX
      exact Or.inl ⟨(_root_.Homeomorph.setCongr (e.image_preimage A)).symm.trans
        ((e.image (e ⁻¹' A)).symm.trans (f.trans e))⟩
    · obtain ⟨f⟩ := hBX
      exact Or.inr ⟨(_root_.Homeomorph.setCongr (e.image_preimage B)).symm.trans
        ((e.image (e ⁻¹' B)).symm.trans (f.trans e))⟩
  clopen_homeomorph_iff_exists_moiety := by
    intro U hU
    have hU' : IsClopen (e ⁻¹' U) := hU.preimage e.continuous
    have hequiv : Nonempty (U ≃ₜ Y) ↔ Nonempty (↥(e ⁻¹' U) ≃ₜ X) :=
      ⟨fun ⟨f⟩ ↦ ⟨(e.image (e ⁻¹' U)).trans
          ((_root_.Homeomorph.setCongr (e.image_preimage U)).trans (f.trans e.symm))⟩,
        fun ⟨f⟩ ↦ ⟨(_root_.Homeomorph.setCongr (e.image_preimage U)).symm.trans
          ((e.image (e ⁻¹' U)).symm.trans (f.trans e))⟩⟩
    rw [hequiv, IsHomeoclastic.clopen_homeomorph_iff_exists_moiety hU']
    exact ⟨fun ⟨M, hMU, hM⟩ ↦ ⟨e '' M, image_subset_iff.mpr hMU,
        (isTopologicalMoiety_image e).mpr hM⟩,
      fun ⟨N, hNU, hN⟩ ↦ ⟨e ⁻¹' N, preimage_mono hNU, (isTopologicalMoiety_preimage e).mpr hN⟩⟩

/-- Homeomorphic spaces are simultaneously homeoclastic. -/
theorem isHomeoclastic_iff (e : X ≃ₜ Y) : IsHomeoclastic X ↔ IsHomeoclastic Y :=
  ⟨fun _ ↦ isHomeoclastic e, fun _ ↦ isHomeoclastic e.symm⟩

end HomeoclasticTransport

end Homeomorph

namespace TopologicalSpace

section HomeoclasticProperties

variable {X : Type u} [TopologicalSpace X]

/-- Every topological moiety of a homeoclastic space is itself a homeoclastic space. -/
theorem IsTopologicalMoiety.isHomeoclastic [IsHomeoclastic X] {M : Set X}
    (hM : IsTopologicalMoiety M) : IsHomeoclastic M := by
  obtain ⟨e⟩ := hM.nonempty_homeomorph
  exact Homeomorph.isHomeoclastic e.symm

/-- Every homeoclastic space is infinite. -/
instance IsHomeoclastic.infinite [IsHomeoclastic X] : Infinite X := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  obtain ⟨M, hM⟩ := IsHomeoclastic.exists_isTopologicalMoiety (X := X)
  obtain ⟨e⟩ := nonempty_sum_homeomorph_of_isTopologicalMoiety hM
  obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp (Cardinal.mk_lt_aleph0_iff.mpr hfin)
  have hk0 : k ≠ 0 := fun h0 ↦ Cardinal.mk_ne_zero X (by simp [hk, h0])
  have hsum : #(X ⊕ X) = #X + #X := by simp [Cardinal.mk_sum]
  have hcongr : #(X ⊕ X) = #X := Cardinal.mk_congr e.toEquiv
  have hkk : k + k = k :=
    Nat.cast_injective (R := Cardinal.{u}) (by push_cast; rw [← hk, ← hsum, hcongr])
  omega

/-- A nonempty space admits no partition into `0` or `1` topological moieties. -/
theorem not_exists_fin_moiety_partition_of_le_one [Nonempty X] {n : ℕ} (hn : n ≤ 1) :
    ¬ ∃ P : Fin n → Set X,
      Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ ∧ ∀ i, IsTopologicalMoiety (P i) := by
  rintro ⟨P, _, hcov, hM⟩
  match n, hn with
  | 0, _ =>
    simp only [iUnion_of_empty] at hcov
    exact univ_nonempty.ne_empty hcov.symm
  | 1, _ =>
    have hP0 : P 0 = Set.univ := by rw [← hcov]; ext x; simp
    exact (hM 0).ne_univ_of_nonempty hP0

/-- Every homeoclastic space can be partitioned into `n` pairwise disjoint topological moieties
for every finite `n ≥ 2`. -/
theorem IsHomeoclastic.exists_fin_moiety_partition [IsHomeoclastic X] {n : ℕ} (hn : 2 ≤ n) :
    ∃ P : Fin n → Set X,
      Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ ∧ ∀ i, IsTopologicalMoiety (P i) := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨M, hM⟩ := IsHomeoclastic.exists_isTopologicalMoiety (X := X)
    refine ⟨![M, Mᶜ], fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact disjoint_compl_right
      · exact disjoint_compl_left
      · exact (hij rfl).elim
    · ext x; simp [Fin.exists_fin_two, em]
    · fin_cases i <;> [exact hM; exact hM.compl]
  | succ k hk ih =>
    obtain ⟨P, hdj, hcov, hM⟩ := ih
    let i₀ : Fin k := ⟨0, by omega⟩
    have hP0_cl : IsHomeoclastic (P i₀) := (hM i₀).isHomeoclastic
    obtain ⟨B, hB⟩ := IsHomeoclastic.exists_isTopologicalMoiety (X := P i₀)
    let B₁ : Set X := (↑) '' B
    let B₂ : Set X := (↑) '' Bᶜ
    have hB₁ : IsTopologicalMoiety B₁ := (hM i₀).image_val hB
    have hB₂ : IsTopologicalMoiety B₂ := (hM i₀).image_val hB.compl
    have hdjB : Disjoint B₁ B₂ := by
      rw [disjoint_iff_inter_eq_empty]
      ext x
      simp only [B₁, B₂, mem_inter_iff, mem_image, mem_compl_iff, mem_empty_iff_false, iff_false,
        not_and]
      rintro ⟨a, haB, rfl⟩ ⟨b, hbBc, hab⟩
      exact hbBc (Subtype.ext hab ▸ haB)
    have hunionB : B₁ ∪ B₂ = P i₀ := by
      classical
      ext x
      refine ⟨?_, fun hx ↦ if hxB : (⟨x, hx⟩ : P i₀) ∈ B then Or.inl ⟨⟨x, hx⟩, hxB, rfl⟩
        else Or.inr ⟨⟨x, hx⟩, hxB, rfl⟩⟩
      rintro (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) <;> exact a.2
    let Q : Fin (k + 1) → Set X := Fin.cons B₁ (fun j : Fin k ↦ if j = i₀ then B₂ else P j)
    refine ⟨Q, fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j' =>
          simp only [Q, onFun, Fin.cons_zero, Fin.cons_succ]
          split_ifs with hj' <;>
            [exact hdjB; exact (hdj (Ne.symm hj')).mono_left (hunionB ▸ subset_union_left)]
      | succ i' =>
        induction j using Fin.cases with
        | zero =>
          simp only [Q, onFun, Fin.cons_zero, Fin.cons_succ]
          split_ifs with hi' <;>
            [exact hdjB.symm; exact (hdj hi').mono_right (hunionB ▸ subset_union_left)]
        | succ j' =>
          have hij' : i' ≠ j' := fun h ↦ hij (congrArg Fin.succ h)
          simp only [Q, onFun, Fin.cons_succ]
          split_ifs with hi' hj' hj'
          · exact (hij' (hi'.trans hj'.symm)).elim
          · subst hi'; exact (hdj hij').mono_left (hunionB ▸ subset_union_right)
          · subst hj'; exact (hdj hij').mono_right (hunionB ▸ subset_union_right)
          · exact hdj hij'
    · ext x; simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨j, hxj⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
      by_cases hj : j = i₀
      · subst hj
        exact (hunionB ▸ hxj).elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨i₀.succ, by simp [Q, h]⟩)
      · exact ⟨j.succ, by simp [Q, hj, hxj]⟩
    · induction i using Fin.cases with
      | zero => exact hB₁
      | succ j => simp only [Q, Fin.cons_succ]; split_ifs <;> [exact hB₂; exact hM j]

/-- A homeoclastic space admits a partition into `n` topological moieties if and only if `2 ≤ n`. -/
theorem IsHomeoclastic.exists_fin_moiety_partition_iff [IsHomeoclastic X] {n : ℕ} :
    (∃ P : Fin n → Set X,
      Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ ∧ ∀ i, IsTopologicalMoiety (P i)) ↔
      2 ≤ n :=
  ⟨fun h ↦ by by_contra hn; exact not_exists_fin_moiety_partition_of_le_one (by omega) h,
    IsHomeoclastic.exists_fin_moiety_partition⟩

end HomeoclasticProperties

/-! ### 3. $\kappa$-homeoclastic spaces -/

/-- For an infinite cardinal `κ`, a topological space `X` is `κ`-homeoclastic if `X` is homeoclastic
and can be partitioned into `κ` topological moieties. -/
def IsKappaHomeoclastic (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] : Prop :=
  ℵ₀ ≤ κ ∧ IsHomeoclastic X ∧
    ∃ P : Set (Set X), Setoid.IsPartition P ∧ #P = κ ∧ ∀ A ∈ P, IsTopologicalMoiety A

/-- Definitional unfolding of `IsKappaHomeoclastic`. -/
theorem isKappaHomeoclastic_def (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] :
    IsKappaHomeoclastic κ X ↔
      ℵ₀ ≤ κ ∧ IsHomeoclastic X ∧
        ∃ P : Set (Set X), Setoid.IsPartition P ∧ #P = κ ∧ ∀ A ∈ P, IsTopologicalMoiety A :=
  Iff.rfl

namespace IsKappaHomeoclastic

variable {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]

/-- If `X` is `κ`-homeoclastic, then `κ` is infinite (`ℵ₀ ≤ κ`). -/
theorem aleph0_le (h : IsKappaHomeoclastic κ X) : ℵ₀ ≤ κ := h.1

/-- Every `κ`-homeoclastic space is homeoclastic. -/
theorem isHomeoclastic (h : IsKappaHomeoclastic κ X) : IsHomeoclastic X := h.2.1

/-- Extraction of a partition of `X` into `κ` topological moieties. -/
theorem exists_partition (h : IsKappaHomeoclastic κ X) :
    ∃ P : Set (Set X), Setoid.IsPartition P ∧ #P = κ ∧ ∀ A ∈ P, IsTopologicalMoiety A :=
  h.2.2

end IsKappaHomeoclastic

end TopologicalSpace

namespace Homeomorph

section KappaHomeoclasticTransport

open Papers.arxiv_2608_28211.TopologicalSpace

variable {κ : Cardinal.{u}} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private theorem isKappaHomeoclastic_imp (e : X ≃ₜ Y) (h : IsKappaHomeoclastic κ X) :
    IsKappaHomeoclastic κ Y := by
  have hX : IsHomeoclastic X := h.isHomeoclastic
  obtain ⟨P, hP, hcard, hM⟩ := h.exists_partition
  refine ⟨h.aleph0_le, isHomeoclastic e, ⟨(Set.image e) '' P, ?_, ?_, ?_⟩⟩
  · have hpd : ((Set.image e) '' P).PairwiseDisjoint id := by
      rintro _ ⟨A, hAP, rfl⟩ _ ⟨B, hBP, rfl⟩ hne
      have hAB : A ≠ B := fun hEq ↦ hne (congrArg (Set.image e) hEq)
      exact (hP.pairwiseDisjoint hAP hBP hAB).image
        e.injective.injOn (subset_univ _) (subset_univ _)
    have hcov : ∀ y : Y, ∃ B ∈ (Set.image e) '' P, y ∈ B := fun y ↦ by
      obtain ⟨A, ⟨hAP, hxA⟩, _⟩ := hP.2 (e.symm y)
      exact ⟨e '' A, ⟨A, hAP, rfl⟩, ⟨e.symm y, hxA, e.apply_symm_apply y⟩⟩
    have hemp : ∅ ∉ (Set.image e) '' P := by
      rintro ⟨A, hAP, hA0⟩
      exact hP.1 (image_eq_empty.mp hA0 ▸ hAP)
    exact hpd.isPartition_of_exists_of_ne_empty hcov hemp
  · rw [Cardinal.mk_image_eq (image_injective.mpr e.injective), hcard]
  · rintro _ ⟨A, hAP, rfl⟩
    exact (isTopologicalMoiety_image e).mpr (hM A hAP)

/-- Homeomorphic spaces in the same universe are simultaneously `κ`-homeoclastic. -/
theorem isKappaHomeoclastic_iff (e : X ≃ₜ Y) :
    IsKappaHomeoclastic κ X ↔ IsKappaHomeoclastic κ Y :=
  ⟨isKappaHomeoclastic_imp e, isKappaHomeoclastic_imp e.symm⟩

end KappaHomeoclasticTransport

end Homeomorph

namespace TopologicalSpace

section KappaHomeoclastic

/-- Indexed-family characterization of `κ`-homeoclastic spaces via a `κ.out`-indexed pairwise
disjoint cover by topological moieties. -/
theorem isKappaHomeoclastic_iff_indexed {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X] :
    IsKappaHomeoclastic κ X ↔
      ℵ₀ ≤ κ ∧ IsHomeoclastic X ∧
        ∃ f : κ.out → Set X,
          Pairwise (Disjoint on f) ∧ (⋃ i, f i) = Set.univ ∧ ∀ i, IsTopologicalMoiety (f i) := by
  refine ⟨fun ⟨hκ, hX, P, hP, hcard, hM⟩ ↦ ⟨hκ, hX, ?_⟩,
    fun ⟨hκ, hX, f, hdj, hcov, hM⟩ ↦ ⟨hκ, hX, ?_⟩⟩
  · have hout : #κ.out = #P := (Cardinal.mk_out κ).trans hcard.symm
    obtain ⟨e⟩ := Cardinal.eq.mp hout
    refine ⟨fun i ↦ (e i).1, fun i j hij ↦ ?_, ?_, fun i ↦ hM (e i).1 (e i).2⟩
    · exact hP.pairwiseDisjoint (e i).2 (e j).2 fun hEq ↦ hij (e.injective (Subtype.ext hEq))
    · ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨A, ⟨hAP, hxA⟩, _⟩ := hP.2 x
      obtain ⟨i, hi⟩ := e.surjective ⟨A, hAP⟩
      exact ⟨i, congrArg Subtype.val hi ▸ hxA⟩
  · have hneX : Nonempty X := hX.nonempty
    have hinj : Injective f := fun i j hij ↦ by
      by_contra hne
      exact (hM i).ne_empty_of_nonempty ((hdj hne).eq_bot_of_le hij.le)
    refine ⟨Set.range f, ?_, ?_, ?_⟩
    · have hpd : (Set.range f).PairwiseDisjoint id := by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
        exact hdj fun hEq ↦ hne (congrArg f hEq)
      have hcov' : ∀ x : X, ∃ A ∈ Set.range f, x ∈ A := fun x ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
        exact ⟨f i, ⟨i, rfl⟩, hi⟩
      have hemp : ∅ ∉ Set.range f := by rintro ⟨i, hi⟩; exact (hM i).ne_empty_of_nonempty hi
      exact hpd.isPartition_of_exists_of_ne_empty hcov' hemp
    · have hr : #(Set.range f) = #κ.out := by
        simpa using Cardinal.mk_range_eq_of_injective hinj
      rw [hr, Cardinal.mk_out]
    · rintro _ ⟨i, rfl⟩; exact hM i

private theorem nonempty_biUnion_homeomorph_of_indexed_partition_discrete {I : Type v}
    {X : Type u} [TopologicalSpace I] [DiscreteTopology I] [Infinite I] [TopologicalSpace X]
    {A : I → Set X} (hdj : Pairwise (Disjoint on A)) (hcov : (⋃ i, A i) = Set.univ)
    (hM : ∀ i, IsTopologicalMoiety (A i)) {U : Set I} (hU : U.Nonempty) :
    Nonempty (↥(⋃ i ∈ U, A i) ≃ₜ X) := by
  let eA : ∀ i, A i ≃ₜ X := fun i ↦ Classical.choice (hM i).nonempty_homeomorph
  have eIX : I × X ≃ₜ X :=
    (homeomorphSigmaEquivProd I X).symm.trans
      ((homeomorphSigmaCongrRight fun i ↦ (eA i).symm).trans
        ((homeomorphSigmaOfDisjointOpen (fun i ↦ (hM i).isClopen.isOpen) hdj).trans
          ((Homeomorph.setCongr hcov).trans (Homeomorph.Set.univ X))))
  have hdjU : Pairwise (Disjoint on fun i : U ↦ A i.1) :=
    fun i j hij ↦ hdj (Subtype.coe_ne_coe.mpr hij)
  have hUeq : (⋃ i : U, A i.1) = ⋃ i ∈ U, A i := by ext x; simp
  have eUX : ↥(⋃ i ∈ U, A i) ≃ₜ U × X :=
    (Homeomorph.setCongr hUeq.symm).trans
      ((homeomorphSigmaOfDisjointOpen (fun i : U ↦ (hM i.1).isClopen.isOpen) hdjU).symm.trans
        ((homeomorphSigmaCongrRight fun i : U ↦ eA i.1).trans (homeomorphSigmaEquivProd U X)))
  have hUne : Nonempty U := hU.to_subtype
  have hcard : #(U × I) = #I := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, mul_comm]
    exact Cardinal.mul_eq_left (Cardinal.aleph0_le_mk I) (Cardinal.mk_subtype_le _)
      (Cardinal.mk_ne_zero U)
  obtain ⟨φ⟩ := Cardinal.eq.mp hcard
  exact ⟨eUX.trans ((Homeomorph.prodCongr (.refl U) eIX.symm).trans
    ((Homeomorph.prodAssoc U I X).symm.trans
      ((Homeomorph.prodCongr φ.toHomeomorphOfDiscrete (.refl X)).trans eIX)))⟩

/-- Given a partition of a topological space `X` indexed by an infinite type `I` into pairwise
disjoint topological moieties `A i`, the union `⋃ i ∈ U, A i` over any nonempty proper subset `U`
of `I` is a topological moiety of `X`. -/
theorem isTopologicalMoiety_biUnion_of_indexed_partition {I : Type v} {X : Type u}
    [Infinite I] [TopologicalSpace X] {A : I → Set X}
    (hdj : Pairwise (Disjoint on A)) (hcov : (⋃ i, A i) = Set.univ)
    (hM : ∀ i, IsTopologicalMoiety (A i)) {U : Set I}
    (hU : U.Nonempty) (hUc : Uᶜ.Nonempty) :
    IsTopologicalMoiety (⋃ i ∈ U, A i) := by
  let τI : TopologicalSpace I := ⊥
  have hdiscI : @DiscreteTopology I τI := ⟨rfl⟩
  have hcompl_eq : (⋃ i ∈ U, A i)ᶜ = ⋃ i ∈ Uᶜ, A i := by
    ext x
    obtain ⟨j, hxj⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
    have huniq : ∀ i, x ∈ A i ↔ i = j := fun i ↦
      ⟨fun hxi ↦ by by_contra hij; exact (hdj hij).le_bot ⟨hxi, hxj⟩, fun hij ↦ hij ▸ hxj⟩
    simp only [mem_compl_iff, mem_iUnion, exists_prop, huniq]
    exact ⟨fun h ↦ ⟨j, fun hjU ↦ h ⟨j, hjU, rfl⟩, rfl⟩,
      fun ⟨i, hiUc, hij⟩ ⟨k, hkU, hkj⟩ ↦ hiUc (hij.symm ▸ hkj ▸ hkU)⟩
  have hopenU : IsOpen (⋃ i ∈ U, A i) := isOpen_biUnion fun i _ ↦ (hM i).isClopen.isOpen
  have hopenUc : IsOpen (⋃ i ∈ Uᶜ, A i) := isOpen_biUnion fun i _ ↦ (hM i).isClopen.isOpen
  have hcl : IsClopen (⋃ i ∈ U, A i) := ⟨isOpen_compl_iff.mp (hcompl_eq ▸ hopenUc), hopenU⟩
  obtain ⟨eU⟩ := @nonempty_biUnion_homeomorph_of_indexed_partition_discrete I X τI hdiscI _ _
    A hdj hcov hM U hU
  obtain ⟨eUc⟩ := @nonempty_biUnion_homeomorph_of_indexed_partition_discrete I X τI hdiscI _ _
    A hdj hcov hM Uᶜ hUc
  exact isTopologicalMoiety_iff.mpr ⟨hcl, ⟨eU⟩, ⟨(Homeomorph.setCongr hcompl_eq).trans eUc⟩⟩

/-- Every `κ`-homeoclastic space is `μ`-homeoclastic for every infinite cardinal `μ ≤ κ`. -/
theorem IsKappaHomeoclastic.mono {κ μ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    (hμ : ℵ₀ ≤ μ) (hμκ : μ ≤ κ) (hX : IsKappaHomeoclastic κ X) :
    IsKappaHomeoclastic μ X := by
  rw [isKappaHomeoclastic_iff_indexed] at hX ⊢
  obtain ⟨hκ, hclast, f, hdj, hcov, hM⟩ := hX
  refine ⟨hμ, hclast, ?_⟩
  have hinfκ : Infinite κ.out := Cardinal.aleph0_le_mk_iff.mp (by rwa [Cardinal.mk_out])
  have hinfμ : Infinite μ.out := Cardinal.aleph0_le_mk_iff.mp (by rwa [Cardinal.mk_out])
  have hprod : #(μ.out × κ.out) = #κ.out := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_out, Cardinal.mk_out,
      mul_comm]
    exact Cardinal.mul_eq_left hκ hμκ (by rw [← Cardinal.mk_out μ]; exact Cardinal.mk_ne_zero _)
  obtain ⟨e⟩ := Cardinal.eq.mp hprod
  let U : μ.out → Set κ.out := fun j ↦ Set.range fun k : κ.out ↦ e (j, k)
  have hUdj : Pairwise (Disjoint on U) := pairwise_disjoint_range_prod e
  have hUcov : (⋃ j, U j) = Set.univ := iUnion_range_prod_eq_univ e
  let k₀ : κ.out := Classical.arbitrary κ.out
  have hUne : ∀ j, (U j).Nonempty := fun j ↦ ⟨e (j, k₀), k₀, rfl⟩
  have hUcne : ∀ j, (U j)ᶜ.Nonempty := fun j ↦
    let ⟨j', hj'⟩ := exists_ne j; (hUne j').mono (hUdj hj').subset_compl_right
  refine ⟨fun j ↦ ⋃ k ∈ U j, f k, ?_, ?_, fun j ↦
    isTopologicalMoiety_biUnion_of_indexed_partition hdj hcov hM (hUne j) (hUcne j)⟩
  · intro j₁ j₂ hj
    change Disjoint (⋃ k ∈ U j₁, f k) (⋃ k ∈ U j₂, f k)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨k₁, hk₁, hxk₁⟩ := mem_iUnion₂.mp hx₁
    obtain ⟨k₂, hk₂, hxk₂⟩ := mem_iUnion₂.mp hx₂
    have hk : k₁ ≠ k₂ := fun hEq ↦ (hUdj hj).le_bot ⟨hk₁, hEq ▸ hk₂⟩
    exact (hdj hk).le_bot ⟨hxk₁, hxk₂⟩
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
    obtain ⟨j, hjk⟩ := mem_iUnion.mp (hUcov ▸ mem_univ k)
    exact ⟨j, k, hjk, hxk⟩

end KappaHomeoclastic

/-! ### 4. Topological moiety filters and ultrafilters -/

section TMFilterPredicates

variable {X : Type u} [TopologicalSpace X]

/-- A filter `F` on `X` is a topological moiety filter (TM filter) if `F` is proper (`F.NeBot`) and
is generated by a subbase consisting of topological moieties of `X`. -/
def IsTMFilter (F : Filter X) : Prop :=
  F.NeBot ∧ ∃ B ⊆ {M : Set X | IsTopologicalMoiety M}, F = Filter.generate B

/-- Definitional unfolding of `IsTMFilter`. -/
theorem isTMFilter_def (F : Filter X) :
    IsTMFilter F ↔ F.NeBot ∧ ∃ B ⊆ {M : Set X | IsTopologicalMoiety M}, F = Filter.generate B :=
  Iff.rfl

/-- Every TM filter is proper (`NeBot`). -/
theorem IsTMFilter.neBot {F : Filter X} (h : IsTMFilter F) : F.NeBot := h.1

/-- Every TM filter admits a generating subbase of topological moieties. -/
theorem IsTMFilter.exists_subbase {F : Filter X} (h : IsTMFilter F) :
    ∃ B ⊆ {M : Set X | IsTopologicalMoiety M}, F = Filter.generate B := h.2

/-- Every TM filter is generated by the family of all topological moieties belonging to it. -/
theorem IsTMFilter.eq_generate_moieties {F : Filter X} (h : IsTMFilter F) :
    F = Filter.generate {M : Set X | IsTopologicalMoiety M ∧ M ∈ F} := by
  obtain ⟨B, hBM, hFB⟩ := h.exists_subbase
  apply le_antisymm
  · exact Filter.le_generate_iff.mpr fun M hM ↦ hM.2
  · rw [hFB, Filter.le_generate_iff]
    exact fun M hMB ↦ Filter.mem_generate_of_mem ⟨hBM hMB, Filter.mem_generate_of_mem hMB⟩

/-- A filter `F` on `X` is a topological moiety ultrafilter (TM ultrafilter) if `F` is a TM filter
and for every topological moiety `A` of `X`, either `A ∈ F` or `Aᶜ ∈ F`. -/
def IsTMUltrafilter (F : Filter X) : Prop :=
  IsTMFilter F ∧ ∀ A : Set X, IsTopologicalMoiety A → A ∈ F ∨ Aᶜ ∈ F

/-- Definitional unfolding of `IsTMUltrafilter`. -/
theorem isTMUltrafilter_def (F : Filter X) :
    IsTMUltrafilter F ↔ IsTMFilter F ∧ ∀ A : Set X, IsTopologicalMoiety A → A ∈ F ∨ Aᶜ ∈ F :=
  Iff.rfl

/-- Every TM ultrafilter is a TM filter. -/
theorem IsTMUltrafilter.isTMFilter {F : Filter X} (h : IsTMUltrafilter F) : IsTMFilter F := h.1

/-- For a TM ultrafilter `F` and any topological moiety `A`, either `A ∈ F` or `Aᶜ ∈ F`. -/
theorem IsTMUltrafilter.mem_or_compl_mem {F : Filter X} (h : IsTMUltrafilter F) {A : Set X}
    (hA : IsTopologicalMoiety A) : A ∈ F ∨ Aᶜ ∈ F :=
  h.2 A hA

end TMFilterPredicates

/-- Bundled topological moiety filter on a topological space `X`, ordered by set inclusion. -/
structure TMFilter (X : Type u) [TopologicalSpace X] where
  /-- The underlying filter on `X`. -/
  toFilter : Filter X
  /-- Proof that `toFilter` is a topological moiety filter. -/
  isTMFilter : IsTMFilter toFilter

namespace TMFilter

variable {X : Type u} [TopologicalSpace X]

/-- `SetLike` instance viewing a `TMFilter X` as a collection of subsets of `X`. -/
instance instSetLike : SetLike (TMFilter X) (Set X) where
  coe F := F.toFilter.sets
  coe_injective F₁ F₂ h := by cases F₁; cases F₂; congr; exact Filter.sets_injective h

/-- Partial order on `TMFilter X` given by set inclusion (`s ∈ F₁ → s ∈ F₂`). -/
instance instPartialOrder : PartialOrder (TMFilter X) := .ofSetLike (TMFilter X)

/-- Membership in the underlying `Filter X` coincides with `SetLike` membership in `TMFilter X`. -/
@[simp]
theorem mem_toFilter {F : TMFilter X} {s : Set X} : s ∈ F.toFilter ↔ s ∈ F := Iff.rfl

/-- The set collection of `F.toFilter` coincides with the `SetLike` coercion of `F`. -/
@[simp]
theorem coe_sets (F : TMFilter X) : F.toFilter.sets = (F : Set (Set X)) := rfl

/-- Membership in a constructed `TMFilter` reduces to membership in the underlying filter. -/
@[simp]
theorem mem_mk {F : Filter X} {hF : IsTMFilter F} {s : Set X} :
    s ∈ (⟨F, hF⟩ : TMFilter X) ↔ s ∈ F := Iff.rfl

/-- Two TM filters are equal if and only if they contain the same subsets of `X`. -/
@[ext]
theorem ext {F₁ F₂ : TMFilter X} (h : ∀ s, s ∈ F₁ ↔ s ∈ F₂) : F₁ = F₂ := SetLike.ext h

/-- The projection `TMFilter.toFilter` is injective. -/
theorem toFilter_injective : Injective (TMFilter.toFilter (X := X)) :=
  fun _ _ h ↦ ext fun s ↦ Filter.ext_iff.mp h s

/-- Two TM filters have equal underlying filters if and only if they are equal. -/
@[simp]
theorem toFilter_inj {F₁ F₂ : TMFilter X} : F₁.toFilter = F₂.toFilter ↔ F₁ = F₂ :=
  toFilter_injective.eq_iff

/-- Every bundled TM filter is proper (`NeBot`). -/
instance neBot (F : TMFilter X) : F.toFilter.NeBot := F.isTMFilter.neBot

/-- Set-inclusion order on `TMFilter X`: `F₁ ≤ F₂` iff every set in `F₁` belongs to `F₂`. -/
theorem le_iff {F₁ F₂ : TMFilter X} : F₁ ≤ F₂ ↔ ∀ ⦃s⦄, s ∈ F₁ → s ∈ F₂ := Iff.rfl

end TMFilter

/-- Bundled topological moiety ultrafilter on a topological space `X`, ordered by set inclusion. -/
structure TMUltrafilter (X : Type u) [TopologicalSpace X] extends TMFilter X where
  /-- Every topological moiety or its complement belongs to `toFilter`. -/
  mem_or_compl_mem : ∀ {A : Set X}, IsTopologicalMoiety A → A ∈ toFilter ∨ Aᶜ ∈ toFilter

namespace TMUltrafilter

variable {X : Type u} [TopologicalSpace X]

/-- `SetLike` instance viewing a `TMUltrafilter X` as a collection of subsets of `X`. -/
instance instSetLike : SetLike (TMUltrafilter X) (Set X) where
  coe U := U.toFilter.sets
  coe_injective U₁ U₂ h := by
    rcases U₁ with ⟨⟨F₁, h₁⟩, hm₁⟩; rcases U₂ with ⟨⟨F₂, h₂⟩, hm₂⟩
    congr; exact Filter.sets_injective h

/-- Partial order on `TMUltrafilter X` given by set inclusion. -/
instance instPartialOrder : PartialOrder (TMUltrafilter X) := .ofSetLike (TMUltrafilter X)

/-- Membership in `U.toTMFilter` coincides with membership in `U`. -/
@[simp]
theorem mem_toTMFilter {U : TMUltrafilter X} {s : Set X} : s ∈ U.toTMFilter ↔ s ∈ U := Iff.rfl

/-- Membership in `U.toFilter` coincides with membership in `U`. -/
theorem mem_toFilter {U : TMUltrafilter X} {s : Set X} : s ∈ U.toFilter ↔ s ∈ U := Iff.rfl

/-- Two TM ultrafilters are equal if and only if they contain the same subsets of `X`. -/
@[ext]
theorem ext {U₁ U₂ : TMUltrafilter X} (h : ∀ s, s ∈ U₁ ↔ s ∈ U₂) : U₁ = U₂ := SetLike.ext h

/-- The underlying filter of a `TMUltrafilter` satisfies `IsTMUltrafilter`. -/
theorem isTMUltrafilter (U : TMUltrafilter X) : IsTMUltrafilter U.toFilter :=
  ⟨U.isTMFilter, fun _ hA ↦ U.mem_or_compl_mem hA⟩

/-- Every bundled TM ultrafilter is proper (`NeBot`). -/
instance neBot (U : TMUltrafilter X) : U.toFilter.NeBot := U.toTMFilter.neBot

/-- The projection `TMUltrafilter.toTMFilter` is injective. -/
theorem toTMFilter_injective : Injective (TMUltrafilter.toTMFilter (X := X)) :=
  fun _ _ h ↦ ext fun s ↦ SetLike.ext_iff.mp h s

/-- The projection `TMUltrafilter.toFilter` is injective. -/
theorem toFilter_injective : Injective (fun U : TMUltrafilter X ↦ U.toFilter) :=
  TMFilter.toFilter_injective.comp toTMFilter_injective

end TMUltrafilter

section TMUltrafilterTheorems

variable {X : Type u} [TopologicalSpace X]

/-- A TM filter `F` is a TM ultrafilter if and only if `F` is maximal with respect to set
containment among all TM filters on `X`. -/
theorem isTMUltrafilter_iff_maximal {F : Filter X} (hF : IsTMFilter F) :
    IsTMUltrafilter F ↔ ∀ F' : Filter X, IsTMFilter F' → F.sets ⊆ F'.sets → F = F' := by
  refine ⟨fun hU F' hF' hsub ↦ ?_, fun hmax ↦ ⟨hF, fun A hA ↦ ?_⟩⟩
  · rw [hF.eq_generate_moieties, hF'.eq_generate_moieties]
    congr 1
    ext M
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hM, hMF⟩ ↦ ⟨hM, hsub hMF⟩, fun ⟨hM, hMF'⟩ ↦ ⟨hM, ?_⟩⟩
    rcases hU.mem_or_compl_mem hM with hMF | hMcF
    · exact hMF
    · exfalso
      have hne' : F'.NeBot := hF'.neBot
      have hemp : (∅ : Set X) ∈ F' := inter_compl_self M ▸ Filter.inter_mem hMF' (hsub hMcF)
      exact Filter.empty_notMem F' hemp
  · by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hAF, hAcF⟩
    obtain ⟨B, hBM, hFB⟩ := hF.exists_subbase
    let F' : Filter X := Filter.generate (insert A B)
    have hF'eq : F' = 𝓟 A ⊓ F := by
      rw [show F' = Filter.generate ({A} ∪ B) by simp [F'], Filter.generate_union,
        Filter.generate_singleton, ← hFB]
    have hF'ne : F'.NeBot := by
      rw [hF'eq, inf_comm, Filter.inf_principal_neBot_iff]
      intro U hUF
      by_contra hUA
      rw [not_nonempty_iff_eq_empty] at hUA
      exact hAcF (Filter.mem_of_superset hUF
        (disjoint_iff_inter_eq_empty.mpr hUA).subset_compl_right)
    have hF'tm : IsTMFilter F' := ⟨hF'ne, ⟨insert A B,
      fun M hM ↦ hM.elim (fun hMA ↦ hMA ▸ hA) (fun hMB ↦ hBM hMB), rfl⟩⟩
    have hsub : F.sets ⊆ F'.sets := by
      rw [hF'eq]
      exact (inf_le_right : 𝓟 A ⊓ F ≤ F)
    have heq : F = F' := hmax F' hF'tm hsub
    exact hAF (heq ▸ Filter.mem_generate_of_mem (mem_insert A B))

/-- A bundled `TMFilter` is maximal in the set-inclusion order if and only if its underlying filter
is a `TMUltrafilter`. -/
theorem TMFilter.isMax_iff_isTMUltrafilter {F : TMFilter X} :
    IsMax F ↔ IsTMUltrafilter F.toFilter := by
  rw [isTMUltrafilter_iff_maximal F.isTMFilter]
  refine ⟨fun hmax F' hF' hsub ↦ ?_, fun hmax G hFG ↦ ?_⟩
  · have hle : F ≤ (⟨F', hF'⟩ : TMFilter X) := hsub
    exact congrArg TMFilter.toFilter (le_antisymm hle (hmax hle))
  · exact (TMFilter.toFilter_inj.mp (hmax G.toFilter G.isTMFilter hFG)).ge

end TMUltrafilterTheorems

/-- Every `κ`-homeoclastic space possesses at least `2 ^ (2 ^ κ)` distinct TM ultrafilters. -/
theorem two_pow_two_pow_le_card_tmUltrafilter {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    (hX : IsKappaHomeoclastic κ X) :
    (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ κ) ≤ #(TMUltrafilter X) := by
  obtain ⟨hκ, hclast, A, hdj, hcov, hM⟩ := isKappaHomeoclastic_iff_indexed.mp hX
  have hneX : Nonempty X := hclast.nonempty
  have hinf : Infinite κ.out := Cardinal.aleph0_le_mk_iff.mp (by rwa [Cardinal.mk_out])
  choose a ha using fun i ↦ (hM i).nonempty_of_nonempty
  have hpre : ∀ U : Set κ.out, a ⁻¹' (⋃ i ∈ U, A i) = U := fun U ↦ by
    ext j
    simp only [mem_preimage, mem_iUnion, exists_prop]
    refine ⟨fun ⟨i, hiU, hji⟩ ↦ ?_, fun hjU ↦ ⟨j, hjU, ha j⟩⟩
    have hij : i = j := by
      by_contra hne
      exact (hdj hne).le_bot ⟨hji, ha j⟩
    exact hij ▸ hiU
  let mkTMU : Ultrafilter κ.out → TMUltrafilter X := fun u ↦ by
    let B : Set (Set X) := {W : Set X | IsTopologicalMoiety W ∧ a ⁻¹' W ∈ u}
    have hne : (Filter.generate B).NeBot := by
      rw [Filter.generate_neBot_iff]
      intro t htB htfin
      have hmem : (⋂ W ∈ t, a ⁻¹' W) ∈ (u : Filter κ.out) :=
        (Filter.biInter_mem htfin).mpr fun W hW ↦ (htB hW).2
      obtain ⟨i, hi⟩ := Filter.nonempty_of_mem hmem
      exact ⟨a i, mem_sInter.mpr fun W hW ↦ mem_iInter₂.mp hi W hW⟩
    refine ⟨⟨Filter.generate B, ⟨hne, B, fun W hW ↦ hW.1, rfl⟩⟩, fun {M} hM' ↦ ?_⟩
    rcases Ultrafilter.mem_or_compl_mem u (a ⁻¹' M) with hMu | hMcu
    · exact Or.inl (Filter.mem_generate_of_mem ⟨hM', hMu⟩)
    · exact Or.inr (Filter.mem_generate_of_mem ⟨hM'.compl, hMcu⟩)
  have hinj : Injective mkTMU := by
    intro u v huv
    by_contra hne
    have hdj_uv : Disjoint (u : Filter κ.out) (v : Filter κ.out) :=
      Ultrafilter.disjoint_iff_not_le.mpr fun hle ↦ hne (Ultrafilter.eq_of_le hle)
    obtain ⟨U, hUu, V, hVv, hUV⟩ := Filter.disjoint_iff.mp hdj_uv
    have hUne : U.Nonempty := Filter.nonempty_of_mem hUu
    have hVne : V.Nonempty := Filter.nonempty_of_mem hVv
    have hUcne : Uᶜ.Nonempty := hVne.mono hUV.subset_compl_left
    have hVcne : Vᶜ.Nonempty := hUne.mono hUV.subset_compl_right
    let WU : Set X := ⋃ i ∈ U, A i
    let WV : Set X := ⋃ i ∈ V, A i
    have hWU_moiety : IsTopologicalMoiety WU :=
      isTopologicalMoiety_biUnion_of_indexed_partition hdj hcov hM hUne hUcne
    have hWV_moiety : IsTopologicalMoiety WV :=
      isTopologicalMoiety_biUnion_of_indexed_partition hdj hcov hM hVne hVcne
    have hWUm : WU ∈ (mkTMU u).toFilter :=
      Filter.mem_generate_of_mem ⟨hWU_moiety, by simpa [WU, hpre U] using hUu⟩
    have hWVm : WV ∈ (mkTMU v).toFilter :=
      Filter.mem_generate_of_mem ⟨hWV_moiety, by simpa [WV, hpre V] using hVv⟩
    have hWVm' : WV ∈ (mkTMU u).toFilter := by rwa [huv]
    have hdjW : Disjoint WU WV := by
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨i, hiU, hxi⟩ := mem_iUnion₂.mp hx₁
      obtain ⟨j, hjV, hxj⟩ := mem_iUnion₂.mp hx₂
      have hij : i ≠ j := fun hEq ↦ hUV.le_bot ⟨hiU, hEq ▸ hjV⟩
      exact (hdj hij).le_bot ⟨hxi, hxj⟩
    have hemp : (∅ : Set X) ∈ (mkTMU u).toFilter :=
      hdjW.inter_eq ▸ Filter.inter_mem hWUm hWVm'
    exact (mkTMU u).neBot.ne (Filter.empty_mem_iff_bot.mp hemp)
  calc
    (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ κ)
      = 2 ^ (2 ^ #κ.out : Cardinal.{u}) := by rw [Cardinal.mk_out]
    _ = #(Ultrafilter κ.out) := Cardinal.mk_ultrafilter_of_infinite.symm
    _ ≤ #(TMUltrafilter X) := Cardinal.mk_le_of_injective hinj

/-! ### 5. Discrete spaces and products with discrete cardinals -/

section DiscreteAndProducts

private theorem discrete_isTopologicalMoiety_iff {X : Type u} [TopologicalSpace X]
    [DiscreteTopology X] {M : Set X} :
    IsTopologicalMoiety M ↔ #M = #X ∧ #↥Mᶜ = #X := by
  rw [isTopologicalMoiety_iff]
  have hsub : ∀ S : Set X, Nonempty (S ≃ₜ X) ↔ #S = #X := fun S ↦ by
    rw [Cardinal.eq]
    exact ⟨fun ⟨e⟩ ↦ ⟨e.toEquiv⟩, fun ⟨e⟩ ↦ ⟨e.toHomeomorphOfDiscrete⟩⟩
  simp [isClopen_discrete, hsub]

private theorem exists_disjoint_card_moieties {X : Type u} [Infinite X] {U : Set X}
    (hU : #U = #X) :
    ∃ A B : Set X, A ⊆ U ∧ B ⊆ U ∧ Disjoint A B ∧ A ∪ B = U ∧ #A = #X ∧ #B = #X := by
  have hinfX : ℵ₀ ≤ #X := Cardinal.aleph0_le_mk X
  have hprod : #(Bool × U) = #U := by
    simp only [Cardinal.mk_prod, Cardinal.mk_bool, Cardinal.lift_uzero, Cardinal.lift_ofNat]
    rw [mul_comm, hU]
    exact Cardinal.mul_eq_left hinfX
      ((Cardinal.natCast_le_aleph0 (n := 2)).trans hinfX) two_ne_zero
  obtain ⟨e⟩ := Cardinal.eq.mp hprod
  let A : Set X := Set.range fun u : U ↦ ((e (true, u) : U) : X)
  let B : Set X := Set.range fun u : U ↦ ((e (false, u) : U) : X)
  have hinjA : Injective (fun u : U ↦ ((e (true, u) : U) : X)) :=
    Subtype.val_injective.comp fun _ _ h ↦ congrArg Prod.snd (e.injective h)
  have hinjB : Injective (fun u : U ↦ ((e (false, u) : U) : X)) :=
    Subtype.val_injective.comp fun _ _ h ↦ congrArg Prod.snd (e.injective h)
  have hAU : A ⊆ U := by rintro _ ⟨u, rfl⟩; exact (e (true, u)).2
  have hBU : B ⊆ U := by rintro _ ⟨u, rfl⟩; exact (e (false, u)).2
  refine ⟨A, B, hAU, hBU, ?_, ?_, ?_, ?_⟩
  · rw [disjoint_iff_inter_eq_empty]
    ext x
    simp only [A, B, mem_inter_iff, mem_range, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨u₁, rfl⟩ ⟨u₂, h⟩
    exact Bool.noConfusion (congrArg Prod.fst (e.injective (Subtype.ext h.symm)))
  · ext x
    refine ⟨fun hx ↦ hx.elim (fun h ↦ hAU h) (fun h ↦ hBU h), fun hxU ↦ ?_⟩
    obtain ⟨⟨b, u⟩, hbu⟩ := e.surjective ⟨x, hxU⟩
    cases b
    · exact Or.inr ⟨u, congrArg Subtype.val hbu⟩
    · exact Or.inl ⟨u, congrArg Subtype.val hbu⟩
  · have hAcard : #A = #U := by simpa [A] using Cardinal.mk_range_eq_of_injective hinjA
    exact hAcard.trans hU
  · have hBcard : #B = #U := by simpa [B] using Cardinal.mk_range_eq_of_injective hinjB
    exact hBcard.trans hU

private theorem card_compl_singleton_eq {X : Type u} [Infinite X] (x : X) :
    #↥({x}ᶜ : Set X) = #X := by
  have hsum : #↥({x} : Set X) + #↥({x}ᶜ : Set X) = #X := Cardinal.mk_sum_compl {x}
  rw [Cardinal.mk_singleton, add_comm] at hsum
  by_contra hne
  have hlt : #↥({x}ᶜ : Set X) < #X := lt_of_le_of_ne (Cardinal.mk_subtype_le _) hne
  exact (ne_of_lt (Cardinal.add_one_lt_of_lt (Cardinal.aleph0_le_mk X) hlt)) hsum

/-- Every infinite discrete topological space `X` is `#X`-homeoclastic. -/
theorem isKappaHomeoclastic_of_discreteTopology (X : Type u) [TopologicalSpace X]
    [DiscreteTopology X] [Infinite X] :
    IsKappaHomeoclastic (#X) X := by
  have hinfX : ℵ₀ ≤ #X := Cardinal.aleph0_le_mk X
  have hclast : IsHomeoclastic X := by
    refine ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩
    · apply le_antisymm (le_generateFrom fun M _ ↦ isOpen_discrete M)
      intro s _
      rw [← biUnion_of_singleton s]
      refine @isOpen_biUnion _ _
        (_root_.TopologicalSpace.generateFrom {M : Set X | IsTopologicalMoiety M}) _ _
        fun x _ ↦ ?_
      obtain ⟨A, B, hAU, hBU, hdj, _, hAcard, hBcard⟩ :=
        exists_disjoint_card_moieties (card_compl_singleton_eq x)
      have hins : ∀ (C D : Set X), x ∉ D → Disjoint C D → #C = #X → #D = #X →
          IsTopologicalMoiety (insert x C) := fun C D hxD hCD hCc hDc ↦ by
        rw [discrete_isTopologicalMoiety_iff]
        refine ⟨le_antisymm (Cardinal.mk_subtype_le _)
            (hCc ▸ Cardinal.mk_subtype_mono (subset_insert x C)),
          le_antisymm (Cardinal.mk_subtype_le _) (hDc ▸ Cardinal.mk_subtype_mono ?_)⟩
        rintro y hyD (rfl | hyC)
        · exact hxD hyD
        · exact hCD.le_bot ⟨hyC, hyD⟩
      have hM₁ := hins A B (fun hx ↦ hBU hx rfl) hdj hAcard hBcard
      have hM₂ := hins B A (fun hx ↦ hAU hx rfl) hdj.symm hBcard hAcard
      have hinter : insert x A ∩ insert x B = ({x} : Set X) := by
        ext y
        simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hy ↦ ⟨Or.inl hy, Or.inl hy⟩⟩
        rcases h1 with rfl | hyA
        · rfl
        · exact h2.resolve_right fun hyB ↦ hdj.le_bot ⟨hyA, hyB⟩
      rw [← hinter]
      exact @IsOpen.inter _
        (_root_.TopologicalSpace.generateFrom {M : Set X | IsTopologicalMoiety M}) _ _
        (_root_.TopologicalSpace.GenerateOpen.basic _ hM₁)
        (_root_.TopologicalSpace.GenerateOpen.basic _ hM₂)
    · intro A B _ _ hdj hunion
      have hBeq : B = Aᶜ := by
        ext x
        exact ⟨fun hxB hxA ↦ hdj.le_bot ⟨hxA, hxB⟩,
          fun hxAc ↦ (hunion ▸ mem_univ x).resolve_left hxAc⟩
      have hsum : #A + #B = #X := hBeq ▸ Cardinal.mk_sum_compl A
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hnotA, hnotB⟩
      have hAlt : #A < #X := lt_of_le_of_ne (Cardinal.mk_subtype_le _) fun hEq ↦
        let ⟨e⟩ := Cardinal.eq.mp hEq; hnotA.false e.toHomeomorphOfDiscrete
      have hBlt : #B < #X := lt_of_le_of_ne (Cardinal.mk_subtype_le _) fun hEq ↦
        let ⟨e⟩ := Cardinal.eq.mp hEq; hnotB.false e.toHomeomorphOfDiscrete
      exact (ne_of_lt (Cardinal.add_lt_of_lt hinfX hAlt hBlt)) hsum
    · intro U _
      have hUiff : Nonempty (U ≃ₜ X) ↔ #U = #X := by
        rw [Cardinal.eq]
        exact ⟨fun ⟨e⟩ ↦ ⟨e.toEquiv⟩, fun ⟨e⟩ ↦ ⟨e.toHomeomorphOfDiscrete⟩⟩
      rw [hUiff]
      refine ⟨fun hUcard ↦ ?_, fun ⟨M, hMU, hM⟩ ↦ ?_⟩
      · obtain ⟨A, B, hAU, _, hdj, _, hAcard, hBcard⟩ := exists_disjoint_card_moieties hUcard
        refine ⟨A, hAU, discrete_isTopologicalMoiety_iff.mpr ⟨hAcard, ?_⟩⟩
        exact le_antisymm (Cardinal.mk_subtype_le _)
          (hBcard ▸ Cardinal.mk_subtype_mono hdj.subset_compl_left)
      · exact le_antisymm (Cardinal.mk_subtype_le _)
          ((discrete_isTopologicalMoiety_iff.mp hM).1 ▸ Cardinal.mk_subtype_mono hMU)
  have hprod : #(X × X) = #X := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact Cardinal.mul_eq_left hinfX le_rfl (Cardinal.mk_ne_zero X)
  obtain ⟨e⟩ := Cardinal.eq.mp hprod
  let f : X → Set X := fun i ↦ Set.range fun j : X ↦ e (i, j)
  have hinjf_pt : ∀ i, Injective (fun j : X ↦ e (i, j)) :=
    fun i _ _ h ↦ congrArg Prod.snd (e.injective h)
  have hfdj : Pairwise (Disjoint on f) := pairwise_disjoint_range_prod e
  have hfcov : (⋃ i, f i) = Set.univ := iUnion_range_prod_eq_univ e
  have hfM : ∀ i, IsTopologicalMoiety (f i) := fun i ↦ by
    rw [discrete_isTopologicalMoiety_iff]
    obtain ⟨i', hi'⟩ := exists_ne i
    have hcard_fi : #(f i) = #X := by
      simpa [f] using Cardinal.mk_range_eq_of_injective (hinjf_pt i)
    have hcard_fi' : #(f i') = #X := by
      simpa [f] using Cardinal.mk_range_eq_of_injective (hinjf_pt i')
    exact ⟨hcard_fi, le_antisymm (Cardinal.mk_subtype_le _)
      (hcard_fi' ▸ Cardinal.mk_subtype_mono (hfdj hi').subset_compl_right)⟩
  obtain ⟨eOut⟩ := Cardinal.eq.mp (Cardinal.mk_out (#X))
  refine isKappaHomeoclastic_iff_indexed.mpr
    ⟨hinfX, hclast, fun k ↦ f (eOut k), fun k₁ k₂ hk ↦ hfdj (eOut.injective.ne hk), ?_,
      fun k ↦ hfM (eOut k)⟩
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hfcov ▸ mem_univ x)
  exact ⟨eOut.symm i, by simpa using hxi⟩

private lemma continuous_sigmaDropEmpty_aux {I : Type v} {Y : I → Type u}
    [∀ i, TopologicalSpace (Y i)] (i : I) :
    Continuous (fun y : Y i ↦ (⟨⟨i, ⟨y⟩⟩, y⟩ : Σ j : {j : I // Nonempty (Y j)}, Y j.1)) := by
  by_cases h : Nonempty (Y i)
  · exact @continuous_sigmaMk {j : I // Nonempty (Y j)} (fun j ↦ Y j.1) _ ⟨i, h⟩
  · exact continuous_of_const fun y₁ _ ↦ False.elim (h ⟨y₁⟩)

private noncomputable def homeomorphSigmaDropEmpty {I : Type v} {Y : I → Type u}
    [∀ i, TopologicalSpace (Y i)] :
    (Σ i : I, Y i) ≃ₜ Σ i : {i : I // Nonempty (Y i)}, Y i.1 where
  toFun p := ⟨⟨p.1, ⟨p.2⟩⟩, p.2⟩
  invFun q := ⟨q.1.1, q.2⟩
  left_inv p := by cases p; rfl
  right_inv q := by rcases q with ⟨⟨i, hi⟩, y⟩; rfl
  continuous_toFun := continuous_sigma continuous_sigmaDropEmpty_aux
  continuous_invFun := continuous_sigma fun _ ↦ continuous_sigmaMk

private theorem nonempty_clopen_slice_prod {I X : Type u} [TopologicalSpace I]
    [DiscreteTopology I] [TopologicalSpace X]
    (hclopen : ∀ U : Set X, IsClopen U → U.Nonempty → Nonempty (U ≃ₜ X))
    {W : Set (I × X)} (hW : IsClopen W) :
    Nonempty (↥W ≃ₜ ↥{i : I | (Prod.mk i ⁻¹' W).Nonempty} × X) := by
  let S : Set I := {i : I | (Prod.mk i ⁻¹' W).Nonempty}
  let eSlice : ∀ i : ↥S, ↥(Prod.mk i.1 ⁻¹' W) ≃ₜ X := fun i ↦
    Classical.choice (hclopen _ (hW.preimage (Continuous.prodMk_right i.1)) i.2)
  let eSigmaSub : (Σ i : {j : I // Nonempty ↥(Prod.mk j ⁻¹' W)}, ↥(Prod.mk i.1 ⁻¹' W)) ≃ₜ
      Σ i : ↥S, ↥(Prod.mk i.1 ⁻¹' W) :=
    { toFun := fun p ↦ ⟨⟨p.1.1, nonempty_coe_sort.mp p.1.2⟩, p.2⟩
      invFun := fun q ↦ ⟨⟨q.1.1, nonempty_coe_sort.mpr q.1.2⟩, q.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      continuous_toFun := continuous_sigma fun i ↦
        @continuous_sigmaMk ↥S (fun k ↦ ↥(Prod.mk k.1 ⁻¹' W)) _ ⟨i.1, nonempty_coe_sort.mp i.2⟩
      continuous_invFun := continuous_sigma fun i ↦
        @continuous_sigmaMk {j : I // Nonempty ↥(Prod.mk j ⁻¹' W)}
          (fun k ↦ ↥(Prod.mk k.1 ⁻¹' W)) _ ⟨i.1, nonempty_coe_sort.mpr i.2⟩ }
  exact ⟨(homeomorphSliceSigma W).trans (homeomorphSigmaDropEmpty.trans
    (eSigmaSub.trans ((homeomorphSigmaCongrRight eSlice).trans
      (homeomorphSigmaEquivProd ↥S X))))⟩

/-- If `I` is an infinite discrete space, `X` is an infinite Hausdorff space with a basis of clopen
sets in which every nonempty clopen subspace is homeomorphic to `X`, and `S × X` is not homeomorphic
to `I × X` for any discrete subspace `S : Set I` of cardinality strictly less than `#I`, then
`I × X` is `#I`-homeoclastic. -/
theorem isKappaHomeoclastic_prod_of_discrete {I X : Type u} [TopologicalSpace I]
    [DiscreteTopology I] [Infinite I] [TopologicalSpace X] [Infinite X] [T2Space X]
    (hbasis : _root_.TopologicalSpace.IsTopologicalBasis {U : Set X | IsClopen U})
    (hclopen : ∀ U : Set X, IsClopen U → U.Nonempty → Nonempty (U ≃ₜ X))
    (hnot : ∀ S : Set I, #S < #I → IsEmpty (S × X ≃ₜ I × X)) :
    IsKappaHomeoclastic (#I) (I × X) := by
  let supp : Set (I × X) → Set I := fun W ↦ {i : I | (Prod.mk i ⁻¹' W).Nonempty}
  have hhomeo_iff : ∀ {W : Set (I × X)}, IsClopen W →
      (Nonempty (↥W ≃ₜ I × X) ↔ #(supp W) = #I) := fun {W} hW ↦ by
    obtain ⟨eW⟩ := nonempty_clopen_slice_prod hclopen hW
    refine ⟨fun ⟨e⟩ ↦ by_contra fun hne ↦
      (hnot (supp W) (lt_of_le_of_ne (Cardinal.mk_subtype_le _) hne)).false (eW.symm.trans e),
      fun hcard ↦ let ⟨φ⟩ := Cardinal.eq.mp hcard
        ⟨eW.trans (Homeomorph.prodCongr φ.toHomeomorphOfDiscrete (.refl X))⟩⟩
  have hmoiety_iff : ∀ {W : Set (I × X)}, IsClopen W →
      (IsTopologicalMoiety W ↔ #(supp W) = #I ∧ #(supp Wᶜ) = #I) := fun hW ↦ by
    rw [isTopologicalMoiety_iff, hhomeo_iff hW, hhomeo_iff hW.compl]; exact and_iff_right hW
  have hinfI : ℵ₀ ≤ #I := Cardinal.aleph0_le_mk I
  let x₀ : X := Classical.arbitrary X
  have hclast : IsHomeoclastic (I × X) := by
    refine ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩
    · apply le_antisymm
        (le_generateFrom fun W hW ↦ (show IsTopologicalMoiety W from hW).isClopen.isOpen)
      intro O hO
      rw [@isOpen_iff_forall_mem_open _
        (_root_.TopologicalSpace.generateFrom {W : Set (I × X) | IsTopologicalMoiety W})]
      rintro ⟨i, x⟩ hix
      obtain ⟨V₁, V₂, _, hV₂open, hiV₁, hxV₂, hVsub⟩ := isOpen_prod_iff.mp hO i x hix
      obtain ⟨U, hUcl, hxU, hUV₂⟩ := hbasis.exists_subset_of_mem_open hxV₂ hV₂open
      have hrect_sub : ({i} : Set I) ×ˢ U ⊆ O := by
        rintro ⟨j, y⟩ ⟨hj, hy⟩; rw [mem_singleton_iff] at hj; subst hj; exact hVsub ⟨hiV₁, hUV₂ hy⟩
      obtain ⟨A, B, hAi, hBi, hdjAB, _, hAcard, hBcard⟩ :=
        exists_disjoint_card_moieties (card_compl_singleton_eq i)
      have hrectM : ∀ (C D : Set I), i ∉ D → Disjoint C D → #C = #I → #D = #I →
          IsTopologicalMoiety (({i} ×ˢ U) ∪ (C ×ˢ Set.univ)) := fun C D hiD hCD hCc hDc ↦ by
        have hclW : IsClopen (({i} ×ˢ U) ∪ (C ×ˢ Set.univ)) :=
          ((isClopen_discrete {i}).prod hUcl).union ((isClopen_discrete C).prod isClopen_univ)
        rw [hmoiety_iff hclW]
        refine ⟨le_antisymm (Cardinal.mk_subtype_le _)
            (hCc ▸ Cardinal.mk_subtype_mono fun j hjC ↦ ⟨x₀, Or.inr ⟨hjC, mem_univ x₀⟩⟩),
          le_antisymm (Cardinal.mk_subtype_le _) (hDc ▸ Cardinal.mk_subtype_mono fun j hjD ↦
            ⟨x₀, fun h ↦ h.elim (fun ⟨hji, _⟩ ↦ hiD (mem_singleton_iff.mp hji ▸ hjD))
              (fun ⟨hjC, _⟩ ↦ hCD.le_bot ⟨hjC, hjD⟩)⟩)⟩
      have hW₁M := hrectM A B (fun h ↦ hBi h rfl) hdjAB hAcard hBcard
      have hW₂M := hrectM B A (fun h ↦ hAi h rfl) hdjAB.symm hBcard hAcard
      have hinter : (({i} ×ˢ U) ∪ (A ×ˢ Set.univ)) ∩ (({i} ×ˢ U) ∪ (B ×ˢ Set.univ)) =
          ({i} : Set I) ×ˢ U := by
        ext ⟨j, y⟩
        simp only [mem_inter_iff, mem_union, mem_prod, mem_singleton_iff, mem_univ, and_true]
        refine ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun hjA ↦ h2.elim
            (fun ⟨rfl, _⟩ ↦ False.elim (hAi hjA rfl))
            (fun hjB ↦ False.elim (hdjAB.le_bot ⟨hjA, hjB⟩)),
          fun h ↦ ⟨Or.inl h, Or.inl h⟩⟩
      refine ⟨({i} : Set I) ×ˢ U, hrect_sub, hinter ▸ ?_, ⟨rfl, hxU⟩⟩
      exact @IsOpen.inter _
        (_root_.TopologicalSpace.generateFrom {W : Set (I × X) | IsTopologicalMoiety W}) _ _
        (_root_.TopologicalSpace.GenerateOpen.basic _ hW₁M)
        (_root_.TopologicalSpace.GenerateOpen.basic _ hW₂M)
    · intro A B hA hB _ hunion
      rw [hhomeo_iff hA, hhomeo_iff hB]
      have hcov_supp : supp A ∪ supp B = Set.univ := by
        ext i; simp only [supp, mem_union, Set.mem_ofPred_eq, mem_univ, iff_true]
        exact (hunion ▸ mem_univ (i, x₀)).elim (fun h ↦ Or.inl ⟨x₀, h⟩) (fun h ↦ Or.inr ⟨x₀, h⟩)
      have hcard_le : #I ≤ #(supp A) + #(supp B) := by
        rw [← Cardinal.mk_univ, ← hcov_supp]; exact Cardinal.mk_union_le _ _
      by_contra hneither; push Not at hneither
      exact not_lt_of_ge hcard_le (Cardinal.add_lt_of_lt hinfI
        (lt_of_le_of_ne (Cardinal.mk_subtype_le _) hneither.1)
        (lt_of_le_of_ne (Cardinal.mk_subtype_le _) hneither.2))
    · intro U hU
      rw [hhomeo_iff hU]
      refine ⟨fun hUcard ↦ ?_, fun ⟨M, hMU, hM⟩ ↦ le_antisymm (Cardinal.mk_subtype_le _)
        (((hmoiety_iff hM.isClopen).mp hM).1 ▸
          Cardinal.mk_subtype_mono fun i ⟨x, hxM⟩ ↦ ⟨x, hMU hxM⟩)⟩
      obtain ⟨M₁, M₂, hM₁U, hM₂U, hdjM, _, hM₁card, hM₂card⟩ :=
        exists_disjoint_card_moieties hUcard
      let M : Set (I × X) := U ∩ Prod.fst ⁻¹' M₁
      have hMcl : IsClopen M := hU.inter ((isClopen_discrete M₁).preimage continuous_fst)
      refine ⟨M, inter_subset_left, (hmoiety_iff hMcl).mpr ⟨?_, ?_⟩⟩
      · exact le_antisymm (Cardinal.mk_subtype_le _)
          (hM₁card ▸ Cardinal.mk_subtype_mono fun i hiM₁ ↦
            let ⟨x, hx⟩ := hM₁U hiM₁; ⟨x, hx, hiM₁⟩)
      · exact le_antisymm (Cardinal.mk_subtype_le _)
          (hM₂card ▸ Cardinal.mk_subtype_mono fun i hiM₂ ↦
            let ⟨x, hx⟩ := hM₂U hiM₂; ⟨x, fun ⟨_, hiM₁⟩ ↦ hdjM.le_bot ⟨hiM₁, hiM₂⟩⟩)
  obtain ⟨_, _, M, hMdj, hMcov, hMM⟩ :=
    isKappaHomeoclastic_iff_indexed.mp (isKappaHomeoclastic_of_discreteTopology I)
  refine isKappaHomeoclastic_iff_indexed.mpr
    ⟨hinfI, hclast, fun k ↦ Prod.fst ⁻¹' (M k), fun _ _ hk ↦ (hMdj hk).preimage Prod.fst,
      by rw [← preimage_iUnion, hMcov, preimage_univ], fun k ↦ ?_⟩
  have hcl_k : IsClopen (Prod.fst ⁻¹' M k : Set (I × X)) :=
    (isClopen_discrete (M k)).preimage continuous_fst
  rw [hmoiety_iff hcl_k]
  have hsupp_pre : ∀ S : Set I, supp (Prod.fst ⁻¹' S) = S := fun S ↦ by
    ext i; simp only [supp, Set.mem_ofPred_eq]; exact ⟨fun ⟨_, hi⟩ ↦ hi, fun hi ↦ ⟨x₀, hi⟩⟩
  rw [hsupp_pre (M k), show (Prod.fst ⁻¹' M k : Set (I × X))ᶜ = Prod.fst ⁻¹' (M k)ᶜ from rfl,
    hsupp_pre (M k)ᶜ]
  exact discrete_isTopologicalMoiety_iff.mp (hMM k)

end DiscreteAndProducts

end TopologicalSpace

end Papers.arxiv_2608_28211
