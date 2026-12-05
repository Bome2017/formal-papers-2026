module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Patrick Cégielski and Irène Guessarian,
"Preorder Preservation versus Congruence Preservation", arXiv:2608.22424 (v1),
https://arxiv.org/abs/2608.22424. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2608_22424.Defs

import Mathlib.Basic.Finite.Set
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Finite.Basic

/-!
# Disjunctive Normal Forms, Recognizability Finiteness, and General Hull Theorems

This module formalizes Sections 2.5, 3.1, and 3.3 of Patrick Cégielski and Irène Guessarian,
*Preorder Preservation versus Congruence Preservation*, `arXiv:2608.22424v1`, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2608_22424.mem_preimageCompleteLattice_iff_dnf`,
  `Papers.arxiv_2608_22424.mem_preimageLattice_iff_dnf`,
  `Papers.arxiv_2608_22424.mem_preimageCompleteBoolAlg_iff_dnf`,
  `Papers.arxiv_2608_22424.mem_preimageBoolAlg_iff_dnf`:
  disjunctive normal form characterizations of the four preimage hulls.
- `Papers.arxiv_2608_22424.isRelSaturated_of_mem_preimageCompleteBoolAlg`,
  `Papers.arxiv_2608_22424.isRelSaturated_of_mem_preimageBoolAlg`,
  `Papers.arxiv_2608_22424.isPreorderInitialSeg_of_mem_preimageCompleteLattice`,
  `Papers.arxiv_2608_22424.isPreorderInitialSeg_of_mem_preimageLattice`:
  preservation of congruence saturation and stable-preorder initial segments.
- `Papers.arxiv_2608_22424.IsRecognizable.of_mem_preimageCompleteBoolAlg`,
  `Papers.arxiv_2608_22424.IsRecognizable.of_mem_preimageBoolAlg`,
  `Papers.arxiv_2608_22424.IsRecognizable.of_mem_preimageCompleteLattice`,
  `Papers.arxiv_2608_22424.IsRecognizable.of_mem_preimageLattice`,
  `Papers.arxiv_2608_22424.IsRecognizable.preimageCompleteBoolAlg_finite`,
  `Papers.arxiv_2608_22424.IsRecognizable.preimageBoolAlg_finite`,
  `Papers.arxiv_2608_22424.IsRecognizable.preimageCompleteLattice_finite`,
  `Papers.arxiv_2608_22424.IsRecognizable.preimageLattice_finite`,
  `Papers.arxiv_2608_22424.IsRecognizable.preimageLattice_eq_preimageCompleteLattice`,
  `Papers.arxiv_2608_22424.IsRecognizable.preimageBoolAlg_eq_preimageCompleteBoolAlg`:
  finiteness and collapse of preimage hulls for recognizable sets.
- `Papers.arxiv_2608_22424.preimage_eq_biUnion_biInter_of_preserves_syntacticPreorder`,
  `Papers.arxiv_2608_22424.preimage_mem_preimageCompleteLattice_of_preserves_syntacticPreorder`,
  `isUnaryStablePreorderPreserving_iff_forall_preimageCompleteLattice`,
  `isUnaryStablePreorderPreserving_iff_forall_preimageCompleteLattice_isClosedPreimage`,
  `preserves_finiteIndex_stablePreorder_iff_forall_preimageLattice`,
  `preserves_finiteIndex_stablePreorder_iff_forall_preimageLattice_isClosedPreimage`:
  syntactic preorder preimage formula and general lattice
  characterization of stable preorder preservation.
- `Papers.arxiv_2608_22424.preimage_eq_biUnion_biInter_of_preserves_syntacticCong`,
  `Papers.arxiv_2608_22424.preimage_mem_preimageCompleteBoolAlg_of_preserves_syntacticCong`,
  `isUnaryCongPreserving_iff_forall_preimageCompleteBoolAlg`,
  `isUnaryCongPreserving_iff_forall_preimageCompleteBoolAlg_isClosedPreimage`,
  `preserves_finiteIndex_congruence_iff_forall_preimageBoolAlg`,
  `preserves_finiteIndex_congruence_iff_forall_preimageBoolAlg_isClosedPreimage`:
  syntactic congruence preimage formula and Boolean algebra
  characterization of congruence preservation.
- `Papers.arxiv_2608_22424.preimageLattice_subset_preimageBoolAlg` and the horizontal and
  vertical cube implications of Figure `\label{figSerge}`.

## Source correspondence

- Lemma `\label{l:normal LAL}` (`FuturTCSrevArxiv.tex`, lines 698–716):
  `mem_preimageCompleteLattice_iff_dnf`, `mem_preimageLattice_iff_dnf`,
  `mem_preimageCompleteBoolAlg_iff_dnf`, `mem_preimageBoolAlg_iff_dnf`.
- Lemma `\label{bool:saturated}` (`FuturTCSrevArxiv.tex`, lines 719–744):
  `isRelSaturated_of_mem_preimageCompleteBoolAlg`, `isRelSaturated_of_mem_preimageBoolAlg`,
  `isPreorderInitialSeg_of_mem_preimageCompleteLattice`,
  `isPreorderInitialSeg_of_mem_preimageLattice`.
- Lemma `\label{l;recFinite}` (`FuturTCSrevArxiv.tex`, lines 780–789):
  `IsRecognizable.preimageCompleteBoolAlg_finite`, `IsRecognizable.preimageBoolAlg_finite`,
  `IsRecognizable.preimageCompleteLattice_finite`, `IsRecognizable.preimageLattice_finite`,
  `IsRecognizable.preimageLattice_eq_preimageCompleteLattice`,
  `IsRecognizable.preimageBoolAlg_eq_preimageCompleteBoolAlg`.
- Lemma `\label{f^-1-dansTreillis}` and `\eqref{eq:f-1L}` (`FuturTCSrevArxiv.tex`,
  lines 862–900): `preimage_eq_biUnion_biInter_of_preserves_syntacticPreorder`,
  `preimage_mem_preimageCompleteLattice_of_preserves_syntacticPreorder`.
- Theorem `\label{th:LatticeGen}` (`FuturTCSrevArxiv.tex`, lines 929–982):
  `isUnaryStablePreorderPreserving_iff_forall_preimageCompleteLattice`,
  `isUnaryStablePreorderPreserving_iff_forall_preimageCompleteLattice_isClosedPreimage`,
  `preserves_finiteIndex_stablePreorder_iff_forall_preimageLattice`,
  `preserves_finiteIndex_stablePreorder_iff_forall_preimageLattice_isClosedPreimage`.
- Lemma `\label{f^-1-dansBA}` and `\eqref{eq:f-1L BA}` (`FuturTCSrevArxiv.tex`,
  lines 1042–1068): `preimage_eq_biUnion_biInter_of_preserves_syntacticCong`,
  `preimage_mem_preimageCompleteBoolAlg_of_preserves_syntacticCong`.
- Theorem `\label{thm:cp bhull}` (`FuturTCSrevArxiv.tex`, lines 1071–1129):
  `isUnaryCongPreserving_iff_forall_preimageCompleteBoolAlg`,
  `isUnaryCongPreserving_iff_forall_preimageCompleteBoolAlg_isClosedPreimage`,
  `preserves_finiteIndex_congruence_iff_forall_preimageBoolAlg`,
  `preserves_finiteIndex_congruence_iff_forall_preimageBoolAlg_isClosedPreimage`.
- Figure `\label{figSerge}` (`FuturTCSrevArxiv.tex`, lines 1133–1205):
  `IsUnaryStablePreorderPreserving.preserves_finiteIndex_stablePreorder`,
  `forall_preimageLattice_of_forall_preimageCompleteLattice`,
  `forall_preimageBoolAlg_of_forall_preimageCompleteBoolAlg`,
  `IsUnaryCongPreserving.preserves_finiteIndex_congruence`,
  `forall_preimageCompleteBoolAlg_of_forall_preimageCompleteLattice`,
  `forall_preimageBoolAlg_of_forall_preimageLattice`,
  `preserves_finiteIndex_congruence_of_preserves_finiteIndex_stablePreorder`.

## Formalization Notes

None.
-/

public section

universe u v w

namespace Papers.arxiv_2608_22424

open FirstOrder FirstOrder.Language

/-! ### Section 2.5 (Lemma `l:normal LAL`): Disjunctive normal forms -/

section DisjunctiveNormalForm

private def dnfCompleteLatticeCarrier (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (S : Set A) : Set (Set A) :=
  { X : Set A | ∃ F : Set (Set (A → A)),
    (∀ Γ ∈ F, Γ ⊆ algFreezeClosure L A) ∧ X = ⋃ Γ ∈ F, ⋂ γ ∈ Γ, γ ⁻¹' S }

private noncomputable def dnfCompleteLattice (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (S : Set A) : CompleteSublattice (Set A) :=
  CompleteSublattice.mk' (dnfCompleteLatticeCarrier L S)
    (fun s hs ↦ by
      classical
      have hex : ∀ X ∈ s, ∃ F : Set (Set (A → A)),
          (∀ Γ ∈ F, Γ ⊆ algFreezeClosure L A) ∧ X = ⋃ Γ ∈ F, ⋂ γ ∈ Γ, γ ⁻¹' S :=
        fun _ hX ↦ hs hX
      choose F hF_sub hF_eq using hex
      refine ⟨⋃ X : s, F X.1 X.2, fun Γ hΓ ↦ ?_, ?_⟩
      · rcases Set.mem_iUnion.mp hΓ with ⟨X, hX⟩
        exact hF_sub X.1 X.2 Γ hX
      · rw [Set.sSup_eq_sUnion]
        ext x
        simp only [Set.mem_sUnion, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
          Subtype.exists]
        constructor
        · rintro ⟨X, hXs, hx⟩
          rw [hF_eq X hXs] at hx
          simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage] at hx
          rcases hx with ⟨Γ, hΓ, hγ⟩
          exact ⟨Γ, ⟨X, hXs, hΓ⟩, hγ⟩
        · rintro ⟨Γ, ⟨X, hXs, hΓ⟩, hγ⟩
          refine ⟨X, hXs, ?_⟩
          rw [hF_eq X hXs]
          simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage]
          exact ⟨Γ, hΓ, hγ⟩)
    (fun s hs ↦ by
      classical
      have hex : ∀ X ∈ s, ∃ F : Set (Set (A → A)),
          (∀ Γ ∈ F, Γ ⊆ algFreezeClosure L A) ∧ X = ⋃ Γ ∈ F, ⋂ γ ∈ Γ, γ ⁻¹' S :=
        fun _ hX ↦ hs hX
      choose F hF_sub hF_eq using hex
      let F' : Set (Set (A → A)) :=
        { Γ | ∃ g : s → Set (A → A), (∀ X : s, g X ∈ F X.1 X.2) ∧ Γ = ⋃ X : s, g X }
      refine ⟨F', fun Γ hΓ ↦ ?_, ?_⟩
      · rcases hΓ with ⟨g, hg, rfl⟩
        intro γ hγ
        rcases Set.mem_iUnion.mp hγ with ⟨X, hγX⟩
        exact hF_sub X.1 X.2 (g X) (hg X) hγX
      · rw [Set.sInf_eq_sInter]
        ext x
        simp only [Set.mem_sInter, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage]
        constructor
        · intro hx
          have hchoice : ∀ X : s, ∃ Γ ∈ F X.1 X.2, ∀ γ ∈ Γ, γ x ∈ S := by
            intro X
            have hxX : x ∈ X.1 := hx X.1 X.2
            rw [hF_eq X.1 X.2] at hxX
            simpa only [Set.mem_iUnion, exists_prop, Set.mem_iInter, Set.mem_preimage] using hxX
          choose g hgF hgx using hchoice
          refine ⟨⋃ X : s, g X, ⟨g, hgF, rfl⟩, fun γ hγ ↦ ?_⟩
          rcases Set.mem_iUnion.mp hγ with ⟨X, hγX⟩
          exact hgx X γ hγX
        · rintro ⟨Γ, ⟨g, hgF, rfl⟩, hx⟩ X hXs
          rw [hF_eq X hXs]
          simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage]
          exact ⟨g ⟨X, hXs⟩, hgF ⟨X, hXs⟩, fun γ hγ ↦ hx γ (Set.mem_iUnion.mpr ⟨⟨X, hXs⟩, hγ⟩)⟩)

/-- Disjunctive normal form characterization of `preimageCompleteLattice L S`
(`\label{l:normal LAL}` (1)). -/
theorem mem_preimageCompleteLattice_iff_dnf {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {S X : Set A} :
    X ∈ preimageCompleteLattice L S ↔
      ∃ F : Set (Set (A → A)),
        (∀ Γ ∈ F, Γ ⊆ algFreezeClosure L A) ∧ X = ⋃ Γ ∈ F, ⋂ γ ∈ Γ, γ ⁻¹' S := by
  constructor
  · intro hX
    have hS : S ∈ dnfCompleteLattice L S := by
      refine ⟨{ {id} }, fun Γ hΓ ↦ ?_, ?_⟩
      · rw [Set.mem_singleton_iff] at hΓ
        subst hΓ
        exact Set.singleton_subset_iff.mpr id_mem_algFreezeClosure
      · simp
    have hcl : ∀ δ ∈ algFreezeClosure L A,
        IsClosedPreimage δ (dnfCompleteLattice L S : Set (Set A)) := by
      intro δ hδ
      rw [isClosedPreimage_iff]
      rintro Y ⟨F, hF_sub, hY⟩
      refine ⟨(fun Γ ↦ (· ∘ δ) '' Γ) '' F, fun Γ' hΓ' ↦ ?_, ?_⟩
      · rcases hΓ' with ⟨Γ, hΓF, rfl⟩
        rintro _ ⟨γ, hγΓ, rfl⟩
        exact comp_mem_algFreezeClosure (hF_sub Γ hΓF hγΓ) hδ
      · rw [hY]
        ext x
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter, Set.mem_image, exists_prop]
        constructor
        · rintro ⟨Γ, hΓF, hγ⟩
          refine ⟨(· ∘ δ) '' Γ, ⟨Γ, hΓF, rfl⟩, fun γ' ⟨γ, hγΓ, hcomp⟩ ↦ ?_⟩
          subst hcomp
          exact hγ γ hγΓ
        · rintro ⟨Γ', ⟨Γ, hΓF, rfl⟩, hγ'⟩
          exact ⟨Γ, hΓF, fun γ hγΓ ↦ hγ' (γ ∘ δ) ⟨γ, hγΓ, rfl⟩⟩
    exact preimageCompleteLattice_le hS hcl hX
  · rintro ⟨F, hF_sub, rfl⟩
    refine (preimageCompleteLattice L S).sSupClosed ?_
    rintro _ ⟨Γ, rfl⟩
    refine (preimageCompleteLattice L S).sSupClosed ?_
    rintro _ ⟨hΓ, rfl⟩
    refine (preimageCompleteLattice L S).sInfClosed ?_
    rintro _ ⟨γ, rfl⟩
    refine (preimageCompleteLattice L S).sInfClosed ?_
    rintro _ ⟨hγ, rfl⟩
    exact preimage_mem_preimageCompleteLattice (hF_sub Γ hΓ hγ)
      (self_mem_preimageCompleteLattice L S)

private def dnfLatticeCarrier (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (S : Set A) : Set (Set A) :=
  { X : Set A | ∃ F : Finset (Finset (A → A)),
    (∀ Γ ∈ F, ∀ γ ∈ Γ, γ ∈ algFreezeClosure L A) ∧ X = ⋃ Γ ∈ F, ⋂ γ ∈ Γ, γ ⁻¹' S }

private def dnfBoundedSublattice (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (S : Set A) : BoundedSublattice (Set A) where
  carrier := dnfLatticeCarrier L S
  supClosed' X hX Y hY := by
    classical
    rcases hX with ⟨F₁, hF₁, rfl⟩
    rcases hY with ⟨F₂, hF₂, rfl⟩
    refine ⟨F₁ ∪ F₂, fun Γ hΓ γ hγ ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp hΓ with h | h
      · exact hF₁ Γ h γ hγ
      · exact hF₂ Γ h γ hγ
    · ext x
      simp [Finset.mem_union, or_and_right, exists_or]
  infClosed' X hX Y hY := by
    classical
    rcases hX with ⟨F₁, hF₁, rfl⟩
    rcases hY with ⟨F₂, hF₂, rfl⟩
    refine ⟨(F₁ ×ˢ F₂).image (fun p ↦ p.1 ∪ p.2), fun Γ hΓ γ hγ ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hΓ with ⟨⟨Γ₁, Γ₂⟩, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨h₁, h₂⟩
      rcases Finset.mem_union.mp hγ with h | h
      · exact hF₁ Γ₁ h₁ γ h
      · exact hF₂ Γ₂ h₂ γ h
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
        Finset.mem_image, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨⟨Γ₁, hΓ₁, h₁⟩, ⟨Γ₂, hΓ₂, h₂⟩⟩
        refine ⟨Γ₁ ∪ Γ₂, ⟨Γ₁, Γ₂, ⟨hΓ₁, hΓ₂⟩, rfl⟩, fun γ hγ ↦ ?_⟩
        rcases Finset.mem_union.mp hγ with h | h
        · exact h₁ γ h
        · exact h₂ γ h
      · rintro ⟨Γ, ⟨Γ₁, Γ₂, ⟨hΓ₁, hΓ₂⟩, rfl⟩, h⟩
        exact ⟨⟨Γ₁, hΓ₁, fun γ hγ ↦ h γ (Finset.mem_union.mpr (Or.inl hγ))⟩,
          ⟨Γ₂, hΓ₂, fun γ hγ ↦ h γ (Finset.mem_union.mpr (Or.inr hγ))⟩⟩
  bot_mem' := ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩
  top_mem' := ⟨{∅}, fun Γ hΓ γ hγ ↦ by
    rw [Finset.mem_singleton] at hΓ
    subst hΓ
    exact (Finset.notMem_empty _ hγ).elim, by simp⟩

/-- Disjunctive normal form characterization of `preimageLattice L S`
(`\label{l:normal LAL}` (1)). -/
theorem mem_preimageLattice_iff_dnf {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {S X : Set A} :
    X ∈ preimageLattice L S ↔
      ∃ F : Finset (Finset (A → A)),
        (∀ Γ ∈ F, ∀ γ ∈ Γ, γ ∈ algFreezeClosure L A) ∧ X = ⋃ Γ ∈ F, ⋂ γ ∈ Γ, γ ⁻¹' S := by
  classical
  constructor
  · intro hX
    have hS : S ∈ dnfBoundedSublattice L S := by
      refine ⟨{ {id} }, fun Γ hΓ γ hγ ↦ ?_, by simp⟩
      rw [Finset.mem_singleton] at hΓ
      subst hΓ
      rw [Finset.mem_singleton] at hγ
      subst hγ
      exact id_mem_algFreezeClosure
    have hcl : ∀ δ ∈ algFreezeClosure L A,
        IsClosedPreimage δ (dnfBoundedSublattice L S : Set (Set A)) := by
      intro δ hδ
      rw [isClosedPreimage_iff]
      rintro Y ⟨F, hF, hY⟩
      refine ⟨F.image (fun Γ ↦ Γ.image (· ∘ δ)), fun Γ' hΓ' γ' hγ' ↦ ?_, ?_⟩
      · rcases Finset.mem_image.mp hΓ' with ⟨Γ, hΓ, rfl⟩
        rcases Finset.mem_image.mp hγ' with ⟨γ, hγ, rfl⟩
        exact comp_mem_algFreezeClosure (hF Γ hΓ γ hγ) hδ
      · rw [hY]
        ext x
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter, Finset.mem_image]
        constructor
        · rintro ⟨Γ, hΓ, h⟩
          refine ⟨Γ.image (· ∘ δ), ⟨Γ, hΓ, rfl⟩, fun γ' hγ' ↦ ?_⟩
          rcases Finset.mem_image.mp hγ' with ⟨γ, hγ, rfl⟩
          exact h γ hγ
        · rintro ⟨Γ', ⟨Γ, hΓ, rfl⟩, h⟩
          exact ⟨Γ, hΓ, fun γ hγ ↦ h (γ ∘ δ) (Finset.mem_image_of_mem _ hγ)⟩
    exact preimageLattice_le hS hcl hX
  · rintro ⟨F, hF, rfl⟩
    have hconj : ∀ Γ : Finset (A → A), (∀ γ ∈ Γ, γ ∈ algFreezeClosure L A) →
        (⋂ γ ∈ Γ, γ ⁻¹' S) ∈ preimageLattice L S := by
      intro Γ
      induction Γ using Finset.induction with
      | empty =>
        intro _
        simpa using (preimageLattice L S).top_mem
      | @insert γ Γ hγ ih =>
        intro hsub
        have hhead : γ ⁻¹' S ∈ preimageLattice L S :=
          preimage_mem_preimageLattice (hsub γ (Finset.mem_insert_self γ Γ))
            (self_mem_preimageLattice L S)
        have htail : (⋂ γ' ∈ Γ, γ' ⁻¹' S) ∈ preimageLattice L S :=
          ih fun γ' hγ' ↦ hsub γ' (Finset.mem_insert_of_mem hγ')
        have heq : (⋂ γ' ∈ insert γ Γ, γ' ⁻¹' S) = (γ ⁻¹' S) ∩ (⋂ γ' ∈ Γ, γ' ⁻¹' S) := by
          ext x; simp
        rw [heq]
        exact (preimageLattice L S).inf_mem hhead htail
    induction F using Finset.induction with
    | empty =>
      simpa using (preimageLattice L S).bot_mem
    | @insert Γ F hΓ ih =>
      have hhead : (⋂ γ ∈ Γ, γ ⁻¹' S) ∈ preimageLattice L S :=
        hconj Γ (hF Γ (Finset.mem_insert_self Γ F))
      have htail : (⋃ Γ' ∈ F, ⋂ γ ∈ Γ', γ ⁻¹' S) ∈ preimageLattice L S :=
        ih fun Γ' hΓ' ↦ hF Γ' (Finset.mem_insert_of_mem hΓ')
      have heq : (⋃ Γ' ∈ insert Γ F, ⋂ γ ∈ Γ', γ ⁻¹' S) =
          (⋂ γ ∈ Γ, γ ⁻¹' S) ∪ (⋃ Γ' ∈ F, ⋂ γ ∈ Γ', γ ⁻¹' S) := by
        ext x; simp
      rw [heq]
      exact (preimageLattice L S).sup_mem hhead htail

private def dnfBoolAlgCarrier (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (S : Set A) : Set (Set A) :=
  { X : Set A | ∃ F : Set (Set ((A → A) × Bool)),
    (∀ Γ ∈ F, ∀ p ∈ Γ, p.1 ∈ algFreezeClosure L A) ∧
      X = ⋃ Γ ∈ F, ⋂ p ∈ Γ, if p.2 then p.1 ⁻¹' S else (p.1 ⁻¹' S)ᶜ }

private noncomputable def dnfCompleteBoolAlg (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (S : Set A) : CompleteBooleanSubalgebra (Set A) where
  toCompleteSublattice := CompleteSublattice.mk' (dnfBoolAlgCarrier L S)
    (fun s hs ↦ by
      classical
      have hex : ∀ X ∈ s, ∃ F : Set (Set ((A → A) × Bool)),
          (∀ Γ ∈ F, ∀ p ∈ Γ, p.1 ∈ algFreezeClosure L A) ∧
            X = ⋃ Γ ∈ F, ⋂ p ∈ Γ, if p.2 then p.1 ⁻¹' S else (p.1 ⁻¹' S)ᶜ :=
        fun _ hX ↦ hs hX
      choose F hF_sub hF_eq using hex
      refine ⟨⋃ X : s, F X.1 X.2, fun Γ hΓ p hp ↦ ?_, ?_⟩
      · rcases Set.mem_iUnion.mp hΓ with ⟨X, hX⟩
        exact hF_sub X.1 X.2 Γ hX p hp
      · rw [Set.sSup_eq_sUnion]
        ext x
        simp only [Set.mem_sUnion, Set.mem_iUnion, Set.mem_iInter, Subtype.exists]
        constructor
        · rintro ⟨X, hXs, hx⟩
          rw [hF_eq X hXs] at hx
          simp only [Set.mem_iUnion, Set.mem_iInter] at hx
          rcases hx with ⟨Γ, hΓ, hp⟩
          exact ⟨Γ, ⟨X, hXs, hΓ⟩, hp⟩
        · rintro ⟨Γ, ⟨X, hXs, hΓ⟩, hp⟩
          refine ⟨X, hXs, ?_⟩
          rw [hF_eq X hXs]
          simp only [Set.mem_iUnion, Set.mem_iInter]
          exact ⟨Γ, hΓ, hp⟩)
    (fun s hs ↦ by
      classical
      have hex : ∀ X ∈ s, ∃ F : Set (Set ((A → A) × Bool)),
          (∀ Γ ∈ F, ∀ p ∈ Γ, p.1 ∈ algFreezeClosure L A) ∧
            X = ⋃ Γ ∈ F, ⋂ p ∈ Γ, if p.2 then p.1 ⁻¹' S else (p.1 ⁻¹' S)ᶜ :=
        fun _ hX ↦ hs hX
      choose F hF_sub hF_eq using hex
      let F' : Set (Set ((A → A) × Bool)) :=
        { Γ | ∃ g : s → Set ((A → A) × Bool), (∀ X : s, g X ∈ F X.1 X.2) ∧ Γ = ⋃ X : s, g X }
      refine ⟨F', fun Γ hΓ p hp ↦ ?_, ?_⟩
      · rcases hΓ with ⟨g, hg, rfl⟩
        rcases Set.mem_iUnion.mp hp with ⟨X, hpX⟩
        exact hF_sub X.1 X.2 (g X) (hg X) p hpX
      · rw [Set.sInf_eq_sInter]
        ext x
        simp only [Set.mem_sInter, Set.mem_iUnion, Set.mem_iInter]
        constructor
        · intro hx
          have hchoice : ∀ X : s, ∃ Γ ∈ F X.1 X.2,
              ∀ p ∈ Γ, x ∈ if p.2 then p.1 ⁻¹' S else (p.1 ⁻¹' S)ᶜ := by
            intro X
            have hxX : x ∈ X.1 := hx X.1 X.2
            rw [hF_eq X.1 X.2] at hxX
            simpa only [Set.mem_iUnion, exists_prop, Set.mem_iInter] using hxX
          choose g hgF hgx using hchoice
          refine ⟨⋃ X : s, g X, ⟨g, hgF, rfl⟩, fun p hp ↦ ?_⟩
          rcases Set.mem_iUnion.mp hp with ⟨X, hpX⟩
          exact hgx X p hpX
        · rintro ⟨Γ, ⟨g, hgF, rfl⟩, hx⟩ X hXs
          rw [hF_eq X hXs]
          simp only [Set.mem_iUnion, Set.mem_iInter]
          exact ⟨g ⟨X, hXs⟩, hgF ⟨X, hXs⟩, fun p hp ↦ hx p (Set.mem_iUnion.mpr ⟨⟨X, hXs⟩, hp⟩)⟩)
  compl_mem' X hX := by
    classical
    rcases hX with ⟨F, hF_sub, rfl⟩
    let flip : (A → A) × Bool → (A → A) × Bool := fun p ↦ (p.1, !p.2)
    let F' : Set (Set ((A → A) × Bool)) :=
      { Δ | ∃ g : F → (A → A) × Bool, (∀ Γ : F, g Γ ∈ Γ.1) ∧
        Δ = Set.range (fun Γ ↦ flip (g Γ)) }
    refine ⟨F', fun Δ hΔ q hq ↦ ?_, ?_⟩
    · rcases hΔ with ⟨g, hg, rfl⟩
      rcases hq with ⟨Γ, rfl⟩
      exact hF_sub Γ.1 Γ.2 (g Γ) (hg Γ)
    · ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_iInter, not_exists, not_forall]
      constructor
      · intro hx
        have hchoice : ∀ Γ : F, ∃ p ∈ Γ.1,
            x ∈ if (flip p).2 then (flip p).1 ⁻¹' S else ((flip p).1 ⁻¹' S)ᶜ := by
          intro Γ
          rcases hx Γ.1 Γ.2 with ⟨p, hp, hxp⟩
          refine ⟨p, hp, ?_⟩
          cases hpb : p.2 <;> simpa [flip, hpb] using hxp
        choose g hg hgx using hchoice
        refine ⟨Set.range (fun Γ ↦ flip (g Γ)), ⟨g, hg, rfl⟩, fun q ⟨Γ, hq⟩ ↦ ?_⟩
        subst hq
        exact hgx Γ
      · rintro ⟨Δ, ⟨g, hg, rfl⟩, hq⟩ Γ hΓ
        have hx := hq (flip (g ⟨Γ, hΓ⟩)) ⟨⟨Γ, hΓ⟩, rfl⟩
        refine ⟨g ⟨Γ, hΓ⟩, hg ⟨Γ, hΓ⟩, ?_⟩
        cases hpb : (g ⟨Γ, hΓ⟩).2 <;> simpa [flip, hpb] using hx

/-- Disjunctive normal form characterization of `preimageCompleteBoolAlg L S`
(`\label{l:normal LAL}` (2)). -/
theorem mem_preimageCompleteBoolAlg_iff_dnf {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {S X : Set A} :
    X ∈ preimageCompleteBoolAlg L S ↔
      ∃ F : Set (Set ((A → A) × Bool)),
        (∀ Γ ∈ F, ∀ p ∈ Γ, p.1 ∈ algFreezeClosure L A) ∧
          X = ⋃ Γ ∈ F, ⋂ p ∈ Γ, if p.2 then p.1 ⁻¹' S else (p.1 ⁻¹' S)ᶜ := by
  constructor
  · intro hX
    have hS : S ∈ dnfCompleteBoolAlg L S := by
      refine ⟨{ {(id, true)} }, fun Γ hΓ p hp ↦ ?_, ?_⟩
      · rw [Set.mem_singleton_iff] at hΓ
        subst hΓ
        rw [Set.mem_singleton_iff] at hp
        subst hp
        exact id_mem_algFreezeClosure
      · simp
    have hcl : ∀ δ ∈ algFreezeClosure L A,
        IsClosedPreimage δ (dnfCompleteBoolAlg L S : Set (Set A)) := by
      intro δ hδ
      rw [isClosedPreimage_iff]
      rintro Y ⟨F, hF_sub, hY⟩
      refine ⟨(fun Γ ↦ (fun p ↦ (p.1 ∘ δ, p.2)) '' Γ) '' F, fun Γ' hΓ' p' hp' ↦ ?_, ?_⟩
      · rcases hΓ' with ⟨Γ, hΓF, rfl⟩
        rcases hp' with ⟨p, hpΓ, hpeq⟩
        rw [← hpeq]
        dsimp only
        exact comp_mem_algFreezeClosure (hF_sub Γ hΓF p hpΓ) hδ
      · rw [hY]
        ext x
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter, Set.mem_image, exists_prop]
        constructor
        · rintro ⟨Γ, hΓF, hp⟩
          refine ⟨(fun p ↦ (p.1 ∘ δ, p.2)) '' Γ, ⟨Γ, hΓF, rfl⟩, fun p' h' ↦ ?_⟩
          rcases h' with ⟨p, hpΓ, rfl⟩
          cases hpb : p.2 <;> simpa [hpb] using hp p hpΓ
        · rintro ⟨Γ', ⟨Γ, hΓF, rfl⟩, hp'⟩
          refine ⟨Γ, hΓF, fun p hpΓ ↦ ?_⟩
          have h := hp' (p.1 ∘ δ, p.2) ⟨p, hpΓ, rfl⟩
          cases hpb : p.2 <;> simpa [hpb] using h
    exact preimageCompleteBoolAlg_le hS hcl hX
  · rintro ⟨F, hF_sub, rfl⟩
    refine (preimageCompleteBoolAlg L S).sSup_mem ?_
    rintro _ ⟨Γ, rfl⟩
    refine (preimageCompleteBoolAlg L S).sSup_mem ?_
    rintro _ ⟨hΓ, rfl⟩
    refine (preimageCompleteBoolAlg L S).sInf_mem ?_
    rintro _ ⟨p, rfl⟩
    refine (preimageCompleteBoolAlg L S).sInf_mem ?_
    rintro _ ⟨hp, rfl⟩
    have hpre : p.1 ⁻¹' S ∈ preimageCompleteBoolAlg L S :=
      preimage_mem_preimageCompleteBoolAlg (hF_sub Γ hΓ p hp)
        (self_mem_preimageCompleteBoolAlg L S)
    cases p.2
    · simpa using (preimageCompleteBoolAlg L S).compl_mem hpre
    · simpa using hpre

private def dnfBoolAlgFinCarrier (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (S : Set A) : Set (Set A) :=
  { X : Set A | ∃ F : Finset (Finset ((A → A) × Bool)),
    (∀ Γ ∈ F, ∀ p ∈ Γ, p.1 ∈ algFreezeClosure L A) ∧
      X = ⋃ Γ ∈ F, ⋂ p ∈ Γ, if p.2 then p.1 ⁻¹' S else (p.1 ⁻¹' S)ᶜ }

private lemma dnfBoolAlgFinCarrier_inf {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {S X Y : Set A} (hX : X ∈ dnfBoolAlgFinCarrier L S) (hY : Y ∈ dnfBoolAlgFinCarrier L S) :
    X ∩ Y ∈ dnfBoolAlgFinCarrier L S := by
  classical
  rcases hX with ⟨F₁, hF₁, rfl⟩
  rcases hY with ⟨F₂, hF₂, rfl⟩
  refine ⟨(F₁ ×ˢ F₂).image (fun p ↦ p.1 ∪ p.2), fun Γ hΓ q hq ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hΓ with ⟨⟨Γ₁, Γ₂⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨h₁, h₂⟩
    rcases Finset.mem_union.mp hq with h | h
    · exact hF₁ Γ₁ h₁ q h
    · exact hF₂ Γ₂ h₂ q h
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Finset.mem_image,
      Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨⟨Γ₁, hΓ₁, h₁⟩, ⟨Γ₂, hΓ₂, h₂⟩⟩
      refine ⟨Γ₁ ∪ Γ₂, ⟨Γ₁, Γ₂, ⟨hΓ₁, hΓ₂⟩, rfl⟩, fun q hq ↦ ?_⟩
      rcases Finset.mem_union.mp hq with h | h
      · exact h₁ q h
      · exact h₂ q h
    · rintro ⟨Γ, ⟨Γ₁, Γ₂, ⟨hΓ₁, hΓ₂⟩, rfl⟩, h⟩
      exact ⟨⟨Γ₁, hΓ₁, fun q hq ↦ h q (Finset.mem_union.mpr (Or.inl hq))⟩,
        ⟨Γ₂, hΓ₂, fun q hq ↦ h q (Finset.mem_union.mpr (Or.inr hq))⟩⟩

private def dnfBoolAlg (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (S : Set A) : BooleanSubalgebra (Set A) where
  carrier := dnfBoolAlgFinCarrier L S
  supClosed' X hX Y hY := by
    classical
    rcases hX with ⟨F₁, hF₁, rfl⟩
    rcases hY with ⟨F₂, hF₂, rfl⟩
    refine ⟨F₁ ∪ F₂, fun Γ hΓ p hp ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp hΓ with h | h
      · exact hF₁ Γ h p hp
      · exact hF₂ Γ h p hp
    · ext x
      simp [Finset.mem_union, or_and_right, exists_or]
  infClosed' _ hX _ hY := dnfBoolAlgFinCarrier_inf hX hY
  bot_mem' := ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩
  compl_mem' {X} hX := by
    classical
    rcases hX with ⟨F, hF, rfl⟩
    induction F using Finset.induction with
    | empty =>
      refine ⟨{∅}, fun Γ hΓ p hp ↦ ?_, by simp⟩
      rw [Finset.mem_singleton] at hΓ
      subst hΓ
      exact (Finset.notMem_empty _ hp).elim
    | @insert Γ F hΓ ih =>
      have hhead : (⋂ p ∈ Γ, if p.2 then p.1 ⁻¹' S else (p.1 ⁻¹' S)ᶜ)ᶜ ∈
          dnfBoolAlgFinCarrier L S := by
        refine ⟨Γ.image (fun p ↦ {(p.1, !p.2)}), fun Δ hΔ q hq ↦ ?_, ?_⟩
        · rcases Finset.mem_image.mp hΔ with ⟨p, hp, rfl⟩
          rw [Finset.mem_singleton] at hq
          subst hq
          exact hF Γ (Finset.mem_insert_self Γ F) p hp
        · ext x
          simp only [Set.mem_compl_iff, Set.mem_iInter, not_forall, Set.mem_iUnion,
            Finset.mem_image]
          constructor
          · rintro ⟨p, hp, hxp⟩
            refine ⟨{(p.1, !p.2)}, ⟨p, hp, rfl⟩, fun q hq ↦ ?_⟩
            rw [Finset.mem_singleton] at hq
            subst hq
            cases hpb : p.2 <;> simpa [hpb] using hxp
          · rintro ⟨Δ, ⟨p, hp, rfl⟩, h⟩
            refine ⟨p, hp, ?_⟩
            have h' := h (p.1, !p.2) (Finset.mem_singleton_self _)
            cases hpb : p.2 <;> simpa [hpb] using h'
      have htail : (⋃ Γ' ∈ F, ⋂ p ∈ Γ', if p.2 then p.1 ⁻¹' S else (p.1 ⁻¹' S)ᶜ)ᶜ ∈
          dnfBoolAlgFinCarrier L S :=
        ih fun Γ' hΓ' ↦ hF Γ' (Finset.mem_insert_of_mem hΓ')
      have heq : (⋃ Γ' ∈ insert Γ F, ⋂ p ∈ Γ', if p.2 then p.1 ⁻¹' S else (p.1 ⁻¹' S)ᶜ)ᶜ =
          (⋂ p ∈ Γ, if p.2 then p.1 ⁻¹' S else (p.1 ⁻¹' S)ᶜ)ᶜ ∩
            (⋃ Γ' ∈ F, ⋂ p ∈ Γ', if p.2 then p.1 ⁻¹' S else (p.1 ⁻¹' S)ᶜ)ᶜ := by
        ext x; simp
      rw [heq]
      exact dnfBoolAlgFinCarrier_inf hhead htail

/-- Disjunctive normal form characterization of `preimageBoolAlg L S`
(`\label{l:normal LAL}` (2)). -/
theorem mem_preimageBoolAlg_iff_dnf {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {S X : Set A} :
    X ∈ preimageBoolAlg L S ↔
      ∃ F : Finset (Finset ((A → A) × Bool)),
        (∀ Γ ∈ F, ∀ p ∈ Γ, p.1 ∈ algFreezeClosure L A) ∧
          X = ⋃ Γ ∈ F, ⋂ p ∈ Γ, if p.2 then p.1 ⁻¹' S else (p.1 ⁻¹' S)ᶜ := by
  classical
  constructor
  · intro hX
    have hS : S ∈ dnfBoolAlg L S := by
      refine ⟨{ {(id, true)} }, fun Γ hΓ p hp ↦ ?_, by simp⟩
      rw [Finset.mem_singleton] at hΓ
      subst hΓ
      rw [Finset.mem_singleton] at hp
      subst hp
      exact id_mem_algFreezeClosure
    have hcl : ∀ δ ∈ algFreezeClosure L A,
        IsClosedPreimage δ (dnfBoolAlg L S : Set (Set A)) := by
      intro δ hδ
      rw [isClosedPreimage_iff]
      rintro Y ⟨F, hF, hY⟩
      refine ⟨F.image (fun Γ ↦ Γ.image (fun p ↦ (p.1 ∘ δ, p.2))), fun Γ' hΓ' p' hp' ↦ ?_, ?_⟩
      · rcases Finset.mem_image.mp hΓ' with ⟨Γ, hΓ, rfl⟩
        rcases Finset.mem_image.mp hp' with ⟨p, hp, hpeq⟩
        rw [← hpeq]
        dsimp only
        exact comp_mem_algFreezeClosure (hF Γ hΓ p hp) hδ
      · rw [hY]
        ext x
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter, Finset.mem_image]
        constructor
        · rintro ⟨Γ, hΓ, hp⟩
          refine ⟨Γ.image (fun p ↦ (p.1 ∘ δ, p.2)), ⟨Γ, hΓ, rfl⟩, fun p' hp' ↦ ?_⟩
          rcases Finset.mem_image.mp hp' with ⟨p, hpΓ, rfl⟩
          cases hpb : p.2 <;> simpa [hpb] using hp p hpΓ
        · rintro ⟨Γ', ⟨Γ, hΓ, rfl⟩, hp'⟩
          refine ⟨Γ, hΓ, fun p hpΓ ↦ ?_⟩
          have h := hp' (p.1 ∘ δ, p.2) (Finset.mem_image_of_mem _ hpΓ)
          cases hpb : p.2 <;> simpa [hpb] using h
    exact preimageBoolAlg_le hS hcl hX
  · rintro ⟨F, hF, rfl⟩
    have hconj : ∀ Γ : Finset ((A → A) × Bool), (∀ p ∈ Γ, p.1 ∈ algFreezeClosure L A) →
        (⋂ p ∈ Γ, if p.2 then p.1 ⁻¹' S else (p.1 ⁻¹' S)ᶜ) ∈ preimageBoolAlg L S := by
      intro Γ
      induction Γ using Finset.induction with
      | empty =>
        intro _
        simpa using (preimageBoolAlg L S).top_mem
      | @insert p Γ hp ih =>
        intro hsub
        have hpre : p.1 ⁻¹' S ∈ preimageBoolAlg L S :=
          preimage_mem_preimageBoolAlg (hsub p (Finset.mem_insert_self p Γ))
            (self_mem_preimageBoolAlg L S)
        have hhead : (if p.2 then p.1 ⁻¹' S else (p.1 ⁻¹' S)ᶜ) ∈ preimageBoolAlg L S := by
          cases p.2
          · simpa using (preimageBoolAlg L S).compl_mem hpre
          · simpa using hpre
        have htail : (⋂ p' ∈ Γ, if p'.2 then p'.1 ⁻¹' S else (p'.1 ⁻¹' S)ᶜ) ∈
            preimageBoolAlg L S :=
          ih fun p' hp' ↦ hsub p' (Finset.mem_insert_of_mem hp')
        have heq : (⋂ p' ∈ insert p Γ, if p'.2 then p'.1 ⁻¹' S else (p'.1 ⁻¹' S)ᶜ) =
            (if p.2 then p.1 ⁻¹' S else (p.1 ⁻¹' S)ᶜ) ∩
              (⋂ p' ∈ Γ, if p'.2 then p'.1 ⁻¹' S else (p'.1 ⁻¹' S)ᶜ) := by
          ext x; simp
        rw [heq]
        exact (preimageBoolAlg L S).inf_mem hhead htail
    induction F using Finset.induction with
    | empty =>
      simpa using (preimageBoolAlg L S).bot_mem
    | @insert Γ F hΓ ih =>
      have hhead : (⋂ p ∈ Γ, if p.2 then p.1 ⁻¹' S else (p.1 ⁻¹' S)ᶜ) ∈ preimageBoolAlg L S :=
        hconj Γ (hF Γ (Finset.mem_insert_self Γ F))
      have htail : (⋃ Γ' ∈ F, ⋂ p ∈ Γ', if p.2 then p.1 ⁻¹' S else (p.1 ⁻¹' S)ᶜ) ∈
          preimageBoolAlg L S :=
        ih fun Γ' hΓ' ↦ hF Γ' (Finset.mem_insert_of_mem hΓ')
      have heq : (⋃ Γ' ∈ insert Γ F, ⋂ p ∈ Γ', if p.2 then p.1 ⁻¹' S else (p.1 ⁻¹' S)ᶜ) =
          (⋂ p ∈ Γ, if p.2 then p.1 ⁻¹' S else (p.1 ⁻¹' S)ᶜ) ∪
            (⋃ Γ' ∈ F, ⋂ p ∈ Γ', if p.2 then p.1 ⁻¹' S else (p.1 ⁻¹' S)ᶜ) := by
        ext x; simp
      rw [heq]
      exact (preimageBoolAlg L S).sup_mem hhead htail

end DisjunctiveNormalForm

/-! ### Section 2.5 (Lemma `bool:saturated`): Saturation and initial segment preservation -/

section SaturationAndInitialSegments

/-- Every set in `preimageCompleteBoolAlg L S` is `c`-saturated whenever `S` is `c`-saturated
(`\label{bool:saturated}` (1)). -/
theorem isRelSaturated_of_mem_preimageCompleteBoolAlg {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {c : L.Congruence A} {S X : Set A}
    (hsat : IsRelSaturated (fun x y ↦ c x y) S) (hX : X ∈ preimageCompleteBoolAlg L S) :
    IsRelSaturated (fun x y ↦ c x y) X := by
  let B : CompleteBooleanSubalgebra (Set A) :=
    { toCompleteSublattice := CompleteSublattice.mk'
        { Y : Set A | IsRelSaturated (fun x y ↦ c x y) Y }
        (fun s hs ↦ by
          rw [Set.mem_ofPred_eq, isRelSaturated_iff]
          intro x y hx hxy
          rw [Set.sSup_eq_sUnion] at hx ⊢
          rcases Set.mem_sUnion.mp hx with ⟨Y, hYs, hxY⟩
          exact Set.mem_sUnion.mpr ⟨Y, hYs, isRelSaturated_iff.mp (hs hYs) hxY hxy⟩)
        (fun s hs ↦ by
          rw [Set.mem_ofPred_eq, isRelSaturated_iff]
          intro x y hx hxy
          rw [Set.sInf_eq_sInter] at hx ⊢
          intro Y hYs
          exact isRelSaturated_iff.mp (hs hYs) (hx Y hYs) hxy)
      compl_mem' := fun {Y} hY ↦ by
        change IsRelSaturated (fun x y ↦ c x y) Y at hY
        change IsRelSaturated (fun x y ↦ c x y) Yᶜ
        rw [isRelSaturated_iff] at hY ⊢
        intro x y hx hxy hy
        exact hx (hY hy (c.symm hxy)) }
  have hcl : ∀ γ ∈ algFreezeClosure L A, IsClosedPreimage γ (B : Set (Set A)) := by
    intro γ hγ
    rw [isClosedPreimage_iff]
    intro Y hY
    change IsRelSaturated (fun x y ↦ c x y) Y at hY
    change IsRelSaturated (fun x y ↦ c x y) (γ ⁻¹' Y)
    rw [isRelSaturated_iff] at hY ⊢
    intro x y hx hxy
    exact hY hx (congruence_map_mem_algFreezeClosure c hγ hxy)
  exact preimageCompleteBoolAlg_le (B := B) hsat hcl hX

/-- Every set in `preimageBoolAlg L S` is `c`-saturated whenever `S` is `c`-saturated
(`\label{bool:saturated}` (1)). -/
theorem isRelSaturated_of_mem_preimageBoolAlg {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {c : L.Congruence A} {S X : Set A}
    (hsat : IsRelSaturated (fun x y ↦ c x y) S) (hX : X ∈ preimageBoolAlg L S) :
    IsRelSaturated (fun x y ↦ c x y) X :=
  isRelSaturated_of_mem_preimageCompleteBoolAlg hsat
    (preimageBoolAlg_subset_preimageCompleteBoolAlg L S hX)

/-- Every set in `preimageCompleteLattice L S` is an `r`-initial segment whenever `r` is an
`L`-stable preorder and `S` is an `r`-initial segment (`\label{bool:saturated}` (2)). -/
theorem isPreorderInitialSeg_of_mem_preimageCompleteLattice {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {r : A → A → Prop} (hr : IsStablePreorder L r) {S X : Set A}
    (hinit : IsPreorderInitialSeg r S) (hX : X ∈ preimageCompleteLattice L S) :
    IsPreorderInitialSeg r X := by
  let C : CompleteSublattice (Set A) := CompleteSublattice.mk'
    { Y : Set A | IsPreorderInitialSeg r Y }
    (fun s hs ↦ by
      rw [Set.mem_ofPred_eq, isPreorderInitialSeg_iff]
      intro x b hb hxb
      rw [Set.sSup_eq_sUnion] at hb ⊢
      rcases Set.mem_sUnion.mp hb with ⟨Y, hYs, hbY⟩
      exact Set.mem_sUnion.mpr ⟨Y, hYs, isPreorderInitialSeg_iff.mp (hs hYs) hbY hxb⟩)
    (fun s hs ↦ by
      rw [Set.mem_ofPred_eq, isPreorderInitialSeg_iff]
      intro x b hb hxb
      rw [Set.sInf_eq_sInter] at hb ⊢
      intro Y hYs
      exact isPreorderInitialSeg_iff.mp (hs hYs) (hb Y hYs) hxb)
  have hcl : ∀ γ ∈ algFreezeClosure L A, IsClosedPreimage γ (C : Set (Set A)) := by
    intro γ hγ
    rw [isClosedPreimage_iff]
    intro Y hY
    change IsPreorderInitialSeg r Y at hY
    change IsPreorderInitialSeg r (γ ⁻¹' Y)
    rw [isPreorderInitialSeg_iff] at hY ⊢
    intro x b hb hxb
    exact hY hb (hr.map_mem_algFreezeClosure hγ hxb)
  exact preimageCompleteLattice_le (C := C) hinit hcl hX

/-- Every set in `preimageLattice L S` is an `r`-initial segment whenever `r` is an
`L`-stable preorder and `S` is an `r`-initial segment (`\label{bool:saturated}` (2)). -/
theorem isPreorderInitialSeg_of_mem_preimageLattice {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {r : A → A → Prop} (hr : IsStablePreorder L r) {S X : Set A}
    (hinit : IsPreorderInitialSeg r S) (hX : X ∈ preimageLattice L S) :
    IsPreorderInitialSeg r X :=
  isPreorderInitialSeg_of_mem_preimageCompleteLattice hr hinit
    (preimageLattice_subset_preimageCompleteLattice L S hX)

end SaturationAndInitialSegments

/-! ### Section 2.5 (Lemma `l;recFinite`): Finiteness under recognizability -/

section RecognizabilityFiniteness

/-- Every element of `preimageCompleteBoolAlg L S` is `L`-recognizable when `S` is
`L`-recognizable. -/
theorem IsRecognizable.of_mem_preimageCompleteBoolAlg {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {S X : Set A} (hrec : IsRecognizable L S)
    (hX : X ∈ preimageCompleteBoolAlg L S) : IsRecognizable L X := by
  have hfin : HasFiniteIndex L (syntacticCong L S) :=
    isRecognizable_iff_hasFiniteIndex_syntacticCong.mp hrec
  have hsat : IsRelSaturated (fun x y ↦ syntacticCong L S x y) X :=
    isRelSaturated_of_mem_preimageCompleteBoolAlg (isRelSaturated_syntacticCong L S) hX
  exact isRecognizable_iff_exists_finiteIndex_saturated.mpr ⟨syntacticCong L S, hfin, hsat⟩

/-- Every element of `preimageBoolAlg L S` is `L`-recognizable when `S` is `L`-recognizable. -/
theorem IsRecognizable.of_mem_preimageBoolAlg {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {S X : Set A} (hrec : IsRecognizable L S) (hX : X ∈ preimageBoolAlg L S) :
    IsRecognizable L X :=
  hrec.of_mem_preimageCompleteBoolAlg (preimageBoolAlg_subset_preimageCompleteBoolAlg L S hX)

/-- Every element of `preimageCompleteLattice L S` is `L`-recognizable when `S` is
`L`-recognizable. -/
theorem IsRecognizable.of_mem_preimageCompleteLattice {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {S X : Set A} (hrec : IsRecognizable L S)
    (hX : X ∈ preimageCompleteLattice L S) : IsRecognizable L X :=
  hrec.of_mem_preimageCompleteBoolAlg
    (preimageCompleteLattice_subset_preimageCompleteBoolAlg L S hX)

/-- Every element of `preimageLattice L S` is `L`-recognizable when `S` is `L`-recognizable. -/
theorem IsRecognizable.of_mem_preimageLattice {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {S X : Set A} (hrec : IsRecognizable L S) (hX : X ∈ preimageLattice L S) :
    IsRecognizable L X :=
  hrec.of_mem_preimageCompleteLattice (preimageLattice_subset_preimageCompleteLattice L S hX)

/-- If `S` is `L`-recognizable, then `preimageCompleteBoolAlg L S` is finite. -/
theorem IsRecognizable.preimageCompleteBoolAlg_finite {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {S : Set A} (hrec : IsRecognizable L S) :
    (preimageCompleteBoolAlg L S : Set (Set A)).Finite := by
  let cs := syntacticCong L S
  have hfinQ : Finite cs.Quotient :=
    (hasFiniteIndex_iff.mp (isRecognizable_iff_hasFiniteIndex_syntacticCong.mp hrec))
  have hfinRange : (Set.range (fun T : Set cs.Quotient ↦ cs.quotMk ⁻¹' T)).Finite :=
    Set.finite_range _
  refine hfinRange.subset fun X hX ↦ ?_
  have hsat : IsRelSaturated (fun x y ↦ cs x y) X :=
    isRelSaturated_of_mem_preimageCompleteBoolAlg (isRelSaturated_syntacticCong L S) hX
  rw [isRelSaturated_iff] at hsat
  refine ⟨cs.quotMk '' X, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_image]
  refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, hyx⟩
  have hrel : cs y x := Congruence.quotMk_eq_iff.mp hyx
  exact hsat hy hrel

/-- If `S` is `L`-recognizable, then `preimageBoolAlg L S` is finite. -/
theorem IsRecognizable.preimageBoolAlg_finite {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {S : Set A} (hrec : IsRecognizable L S) : (preimageBoolAlg L S : Set (Set A)).Finite :=
  hrec.preimageCompleteBoolAlg_finite.subset (preimageBoolAlg_subset_preimageCompleteBoolAlg L S)

/-- If `S` is `L`-recognizable, then `preimageCompleteLattice L S` is finite. -/
theorem IsRecognizable.preimageCompleteLattice_finite {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {S : Set A} (hrec : IsRecognizable L S) :
    (preimageCompleteLattice L S : Set (Set A)).Finite :=
  hrec.preimageCompleteBoolAlg_finite.subset
    (preimageCompleteLattice_subset_preimageCompleteBoolAlg L S)

/-- If `S` is `L`-recognizable, then `preimageLattice L S` is finite. -/
theorem IsRecognizable.preimageLattice_finite {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {S : Set A} (hrec : IsRecognizable L S) : (preimageLattice L S : Set (Set A)).Finite :=
  hrec.preimageCompleteLattice_finite.subset (preimageLattice_subset_preimageCompleteLattice L S)

/-- If `S` is `L`-recognizable, then `preimageLattice L S` coincides with
`preimageCompleteLattice L S`. -/
theorem IsRecognizable.preimageLattice_eq_preimageCompleteLattice {L : Language.{u, v}}
    {A : Type w} [L.Structure A] {S : Set A} (hrec : IsRecognizable L S) :
    (preimageLattice L S : Set (Set A)) = preimageCompleteLattice L S := by
  classical
  refine Set.Subset.antisymm (preimageLattice_subset_preimageCompleteLattice L S) ?_
  let C : CompleteSublattice (Set A) := CompleteSublattice.mk'
    (preimageLattice L S : Set (Set A))
    (fun s hs ↦ by
      have hsfin : s.Finite := hrec.preimageLattice_finite.subset hs
      rw [Set.sSup_eq_sUnion, Set.sUnion_eq_biUnion]
      have hsub : (⋃ X ∈ hsfin.toFinset, X) ∈ preimageLattice L S := by
        have : ∀ F : Finset (Set A), (∀ X ∈ F, X ∈ preimageLattice L S) →
            (⋃ X ∈ F, X) ∈ preimageLattice L S := by
          intro F
          induction F using Finset.induction with
          | empty =>
            intro _
            simpa using (preimageLattice L S).bot_mem
          | @insert X F hXF ih =>
            intro hmem
            have hhead : X ∈ preimageLattice L S := hmem X (Finset.mem_insert_self X F)
            have htail : (⋃ Y ∈ F, Y) ∈ preimageLattice L S :=
              ih fun Y hY ↦ hmem Y (Finset.mem_insert_of_mem hY)
            have heq : (⋃ Y ∈ insert X F, Y) = X ∪ ⋃ Y ∈ F, Y := by ext z; simp
            rw [heq]
            exact (preimageLattice L S).sup_mem hhead htail
        exact this hsfin.toFinset fun X hX ↦ hs (hsfin.mem_toFinset.mp hX)
      have heq : (⋃ X ∈ s, X) = ⋃ X ∈ hsfin.toFinset, X := by
        ext x
        simp [hsfin.mem_toFinset]
      rw [heq]
      exact hsub)
    (fun s hs ↦ by
      have hsfin : s.Finite := hrec.preimageLattice_finite.subset hs
      rw [Set.sInf_eq_sInter, Set.sInter_eq_biInter]
      have hsub : (⋂ X ∈ hsfin.toFinset, X) ∈ preimageLattice L S := by
        have : ∀ F : Finset (Set A), (∀ X ∈ F, X ∈ preimageLattice L S) →
            (⋂ X ∈ F, X) ∈ preimageLattice L S := by
          intro F
          induction F using Finset.induction with
          | empty =>
            intro _
            simpa using (preimageLattice L S).top_mem
          | @insert X F hXF ih =>
            intro hmem
            have hhead : X ∈ preimageLattice L S := hmem X (Finset.mem_insert_self X F)
            have htail : (⋂ Y ∈ F, Y) ∈ preimageLattice L S :=
              ih fun Y hY ↦ hmem Y (Finset.mem_insert_of_mem hY)
            have heq : (⋂ Y ∈ insert X F, Y) = X ∩ ⋂ Y ∈ F, Y := by ext z; simp
            rw [heq]
            exact (preimageLattice L S).inf_mem hhead htail
        exact this hsfin.toFinset fun X hX ↦ hs (hsfin.mem_toFinset.mp hX)
      have heq : (⋂ X ∈ s, X) = ⋂ X ∈ hsfin.toFinset, X := by
        ext x
        simp [hsfin.mem_toFinset]
      rw [heq]
      exact hsub)
  exact preimageCompleteLattice_le (C := C) (self_mem_preimageLattice L S)
    fun _ hγ ↦ isClosedPreimage_preimageLattice L S hγ

/-- If `S` is `L`-recognizable, then `preimageBoolAlg L S` coincides with
`preimageCompleteBoolAlg L S`. -/
theorem IsRecognizable.preimageBoolAlg_eq_preimageCompleteBoolAlg {L : Language.{u, v}}
    {A : Type w} [L.Structure A] {S : Set A} (hrec : IsRecognizable L S) :
    (preimageBoolAlg L S : Set (Set A)) = preimageCompleteBoolAlg L S := by
  classical
  refine Set.Subset.antisymm (preimageBoolAlg_subset_preimageCompleteBoolAlg L S) ?_
  let B : CompleteBooleanSubalgebra (Set A) :=
    { toCompleteSublattice := CompleteSublattice.mk' (preimageBoolAlg L S : Set (Set A))
        (fun s hs ↦ by
          have hsfin : s.Finite := hrec.preimageBoolAlg_finite.subset hs
          rw [Set.sSup_eq_sUnion, Set.sUnion_eq_biUnion]
          have hsub : (⋃ X ∈ hsfin.toFinset, X) ∈ preimageBoolAlg L S := by
            have : ∀ F : Finset (Set A), (∀ X ∈ F, X ∈ preimageBoolAlg L S) →
                (⋃ X ∈ F, X) ∈ preimageBoolAlg L S := by
              intro F
              induction F using Finset.induction with
              | empty =>
                intro _
                simpa using (preimageBoolAlg L S).bot_mem
              | @insert X F hXF ih =>
                intro hmem
                have hhead : X ∈ preimageBoolAlg L S := hmem X (Finset.mem_insert_self X F)
                have htail : (⋃ Y ∈ F, Y) ∈ preimageBoolAlg L S :=
                  ih fun Y hY ↦ hmem Y (Finset.mem_insert_of_mem hY)
                have heq : (⋃ Y ∈ insert X F, Y) = X ∪ ⋃ Y ∈ F, Y := by ext z; simp
                rw [heq]
                exact (preimageBoolAlg L S).sup_mem hhead htail
            exact this hsfin.toFinset fun X hX ↦ hs (hsfin.mem_toFinset.mp hX)
          have heq : (⋃ X ∈ s, X) = ⋃ X ∈ hsfin.toFinset, X := by
            ext x
            simp [hsfin.mem_toFinset]
          rw [heq]
          exact hsub)
        (fun s hs ↦ by
          have hsfin : s.Finite := hrec.preimageBoolAlg_finite.subset hs
          rw [Set.sInf_eq_sInter, Set.sInter_eq_biInter]
          have hsub : (⋂ X ∈ hsfin.toFinset, X) ∈ preimageBoolAlg L S := by
            have : ∀ F : Finset (Set A), (∀ X ∈ F, X ∈ preimageBoolAlg L S) →
                (⋂ X ∈ F, X) ∈ preimageBoolAlg L S := by
              intro F
              induction F using Finset.induction with
              | empty =>
                intro _
                simpa using (preimageBoolAlg L S).top_mem
              | @insert X F hXF ih =>
                intro hmem
                have hhead : X ∈ preimageBoolAlg L S := hmem X (Finset.mem_insert_self X F)
                have htail : (⋂ Y ∈ F, Y) ∈ preimageBoolAlg L S :=
                  ih fun Y hY ↦ hmem Y (Finset.mem_insert_of_mem hY)
                have heq : (⋂ Y ∈ insert X F, Y) = X ∩ ⋂ Y ∈ F, Y := by ext z; simp
                rw [heq]
                exact (preimageBoolAlg L S).inf_mem hhead htail
            exact this hsfin.toFinset fun X hX ↦ hs (hsfin.mem_toFinset.mp hX)
          have heq : (⋂ X ∈ s, X) = ⋂ X ∈ hsfin.toFinset, X := by
            ext x
            simp [hsfin.mem_toFinset]
          rw [heq]
          exact hsub)
      compl_mem' := fun _ hX ↦ (preimageBoolAlg L S).compl_mem hX }
  exact preimageCompleteBoolAlg_le (B := B) (self_mem_preimageBoolAlg L S)
    fun _ hγ ↦ isClosedPreimage_preimageBoolAlg L S hγ

end RecognizabilityFiniteness

/-! ### Section 3.1: Stable preorder preservation and complete/bounded lattices -/

section StablePreorderLattices

/-- Explicit preimage formula `\eqref{eq:f-1L}` when `f` preserves the syntactic preorder
`syntacticPreorder L S`. -/
theorem preimage_eq_biUnion_biInter_of_preserves_syntacticPreorder {L : Language.{u, v}}
    {A : Type w} [L.Structure A] {S : Set A} {f : A → A}
    (hf : ∀ ⦃x y : A⦄, syntacticPreorder L S x y → syntacticPreorder L S (f x) (f y)) :
    f ⁻¹' S = ⋃ a ∈ f ⁻¹' S, ⋂ γ ∈ { γ ∈ algFreezeClosure L A | γ a ∈ S }, γ ⁻¹' S := by
  ext c
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro hc
    exact ⟨c, hc, fun γ hγ ↦ hγ.2⟩
  · rintro ⟨a, ha, h⟩
    have hac : syntacticPreorder L S a c :=
      syntacticPreorder_iff.mpr fun γ hγ hγa ↦ h γ ⟨hγ, hγa⟩
    exact (syntacticPreorder_iff.mp (hf hac)) id id_mem_algFreezeClosure ha

/-- If `f` preserves `syntacticPreorder L S`, then `f ⁻¹' S ∈ preimageCompleteLattice L S`. -/
theorem preimage_mem_preimageCompleteLattice_of_preserves_syntacticPreorder {L : Language.{u, v}}
    {A : Type w} [L.Structure A] {S : Set A} {f : A → A}
    (hf : ∀ ⦃x y : A⦄, syntacticPreorder L S x y → syntacticPreorder L S (f x) (f y)) :
    f ⁻¹' S ∈ preimageCompleteLattice L S := by
  rw [mem_preimageCompleteLattice_iff_dnf]
  refine ⟨{ Γ | ∃ a ∈ f ⁻¹' S, Γ = { γ ∈ algFreezeClosure L A | γ a ∈ S } }, ?_, ?_⟩
  · rintro Γ ⟨a, _, rfl⟩ γ hγ
    exact hγ.1
  · conv_lhs => rw [preimage_eq_biUnion_biInter_of_preserves_syntacticPreorder hf]
    ext c
    simp only [Set.mem_iUnion, exists_prop, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨a, ha, h⟩
      exact ⟨{ γ ∈ algFreezeClosure L A | γ a ∈ S }, ⟨a, ha, rfl⟩, h⟩
    · rintro ⟨Γ, ⟨a, ha, rfl⟩, h⟩
      exact ⟨a, ha, h⟩

/-- Equivalence `(P) ↔ (P̃)` of Theorem `\label{th:LatticeGen}` (1): `f` is `L`-stable preorder
preserving iff `f ⁻¹' S ∈ preimageCompleteLattice L S` for every subset `S : Set A`. -/
theorem isUnaryStablePreorderPreserving_iff_forall_preimageCompleteLattice
    (L : Language.{u, v}) {A : Type w} [L.Structure A] (f : A → A) :
    IsUnaryStablePreorderPreserving L f ↔
      ∀ S : Set A, f ⁻¹' S ∈ preimageCompleteLattice L S := by
  rw [isUnaryStablePreorderPreserving_iff]
  constructor
  · intro hf S
    exact preimage_mem_preimageCompleteLattice_of_preserves_syntacticPreorder
      (hf (isStablePreorder_syntacticPreorder L S))
  · intro h r hr x y hxy
    have hr' := isStablePreorder_iff.mp hr
    let S : Set A := { z : A | r z (f y) }
    have hinit : IsPreorderInitialSeg r S :=
      isPreorderInitialSeg_iff.mpr fun u b hb hub ↦ hr'.2.1 hub hb
    have hpre_init : IsPreorderInitialSeg r (f ⁻¹' S) :=
      isPreorderInitialSeg_of_mem_preimageCompleteLattice hr hinit (h S)
    have hy : y ∈ f ⁻¹' S := hr'.1 (f y)
    exact isPreorderInitialSeg_iff.mp hpre_init hy hxy

/-- Equivalence `(P) ↔ (P̃)` of Theorem `\label{th:LatticeGen}` (1) in preimage-closure form. -/
theorem isUnaryStablePreorderPreserving_iff_forall_preimageCompleteLattice_isClosedPreimage
    (L : Language.{u, v}) {A : Type w} [L.Structure A] (f : A → A) :
    IsUnaryStablePreorderPreserving L f ↔
      ∀ S : Set A, IsClosedPreimage f (preimageCompleteLattice L S : Set (Set A)) := by
  rw [isUnaryStablePreorderPreserving_iff_forall_preimageCompleteLattice]
  constructor
  · intro h S
    rw [isClosedPreimage_iff]
    intro X hX
    have hsub : (preimageCompleteLattice L X : Set (Set A)) ⊆ preimageCompleteLattice L S :=
      preimageCompleteLattice_le hX fun _ hγ ↦ isClosedPreimage_preimageCompleteLattice L S hγ
    exact hsub (h X)
  · intro h S
    exact isClosedPreimage_iff.mp (h S) (self_mem_preimageCompleteLattice L S)

/-- Equivalence `(P_fi) ↔ (P̃_fi)` of Theorem `\label{th:LatticeGen}` (2): `f` preserves all
finite-index `L`-stable preorders iff `f ⁻¹' S ∈ preimageLattice L S` for every `L`-recognizable
subset `S : Set A`. -/
theorem preserves_finiteIndex_stablePreorder_iff_forall_preimageLattice
    (L : Language.{u, v}) {A : Type w} [L.Structure A] (f : A → A) :
    (∀ ⦃r : A → A → Prop⦄ (hr : IsStablePreorder L r),
      HasFiniteIndexPreorder L hr → ∀ ⦃x y : A⦄, r x y → r (f x) (f y)) ↔
      ∀ S : Set A, IsRecognizable L S → f ⁻¹' S ∈ preimageLattice L S := by
  constructor
  · intro hf S hrec
    have hfinS : HasFiniteIndexPreorder L (isStablePreorder_syntacticPreorder L S) := by
      rw [hasFiniteIndexPreorder_iff, assocCong_syntacticPreorder, ← hasFiniteIndex_iff]
      exact isRecognizable_iff_hasFiniteIndex_syntacticCong.mp hrec
    have hmem : f ⁻¹' S ∈ preimageCompleteLattice L S :=
      preimage_mem_preimageCompleteLattice_of_preserves_syntacticPreorder
        (hf (isStablePreorder_syntacticPreorder L S) hfinS)
    rw [← SetLike.mem_coe, hrec.preimageLattice_eq_preimageCompleteLattice]
    exact hmem
  · intro h r hr hfin x y hxy
    have hr' := isStablePreorder_iff.mp hr
    let S : Set A := { z : A | r z (f y) }
    have hsat : IsRelSaturated (fun u v ↦ assocCong L hr u v) S := by
      rw [isRelSaturated_iff]
      intro u v hu huv
      rw [assocCong_rel] at huv
      exact hr'.2.1 huv.2 hu
    have hfin_assoc : HasFiniteIndex L (assocCong L hr) :=
      hasFiniteIndex_iff.mpr (hasFiniteIndexPreorder_iff.mp hfin)
    have hrecS : IsRecognizable L S :=
      isRecognizable_iff_exists_finiteIndex_saturated.mpr ⟨assocCong L hr, hfin_assoc, hsat⟩
    have hinit : IsPreorderInitialSeg r S :=
      isPreorderInitialSeg_iff.mpr fun u b hb hub ↦ hr'.2.1 hub hb
    have hpre_init : IsPreorderInitialSeg r (f ⁻¹' S) :=
      isPreorderInitialSeg_of_mem_preimageLattice hr hinit (h S hrecS)
    have hy : y ∈ f ⁻¹' S := hr'.1 (f y)
    exact isPreorderInitialSeg_iff.mp hpre_init hy hxy

/-- Equivalence `(P_fi) ↔ (P̃_fi)` of Theorem `\label{th:LatticeGen}` (2) in preimage-closure
form. -/
theorem preserves_finiteIndex_stablePreorder_iff_forall_preimageLattice_isClosedPreimage
    (L : Language.{u, v}) {A : Type w} [L.Structure A] (f : A → A) :
    (∀ ⦃r : A → A → Prop⦄ (hr : IsStablePreorder L r),
      HasFiniteIndexPreorder L hr → ∀ ⦃x y : A⦄, r x y → r (f x) (f y)) ↔
      ∀ S : Set A, IsRecognizable L S →
        IsClosedPreimage f (preimageLattice L S : Set (Set A)) := by
  rw [preserves_finiteIndex_stablePreorder_iff_forall_preimageLattice]
  constructor
  · intro h S hrec
    rw [isClosedPreimage_iff]
    intro X hX
    have hrecX : IsRecognizable L X := hrec.of_mem_preimageLattice hX
    have hsub : (preimageLattice L X : Set (Set A)) ⊆ preimageLattice L S :=
      preimageLattice_le hX fun _ hγ ↦ isClosedPreimage_preimageLattice L S hγ
    exact hsub (h X hrecX)
  · intro h S hrec
    exact isClosedPreimage_iff.mp (h S hrec) (self_mem_preimageLattice L S)

end StablePreorderLattices

/-! ### Section 3.3: Congruence preservation, Boolean algebras, and Figure `figSerge` -/

section CongruenceBooleanAlgebras

/-- Explicit preimage formula `\eqref{eq:f-1L BA}` when `f` preserves the syntactic congruence
`syntacticCong L S`. -/
theorem preimage_eq_biUnion_biInter_of_preserves_syntacticCong {L : Language.{u, v}}
    {A : Type w} [L.Structure A] {S : Set A} {f : A → A}
    (hf : ∀ ⦃x y : A⦄, syntacticCong L S x y → syntacticCong L S (f x) (f y)) :
    f ⁻¹' S =
      ⋃ a ∈ f ⁻¹' S,
        (⋂ γ ∈ { γ ∈ algFreezeClosure L A | γ a ∈ S }, γ ⁻¹' S) ∩
        (⋂ γ ∈ { γ ∈ algFreezeClosure L A | γ a ∉ S }, (γ ⁻¹' S)ᶜ) := by
  ext c
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_ofPred_eq, Set.mem_compl_iff]
  constructor
  · intro hc
    exact ⟨c, hc, ⟨fun γ hγ ↦ hγ.2, fun γ hγ ↦ hγ.2⟩⟩
  · rintro ⟨a, ha, ⟨hpos, hneg⟩⟩
    have hac : syntacticCong L S a c := by
      rw [syntacticCong_rel]
      intro γ hγ
      constructor
      · intro hγa
        exact hpos γ ⟨hγ, hγa⟩
      · intro hγc
        by_contra hγa
        exact hneg γ ⟨hγ, hγa⟩ hγc
    exact ((syntacticCong_rel (L := L)).mp (hf hac) id id_mem_algFreezeClosure).mp ha

/-- If `f` preserves `syntacticCong L S`, then `f ⁻¹' S ∈ preimageCompleteBoolAlg L S`. -/
theorem preimage_mem_preimageCompleteBoolAlg_of_preserves_syntacticCong {L : Language.{u, v}}
    {A : Type w} [L.Structure A] {S : Set A} {f : A → A}
    (hf : ∀ ⦃x y : A⦄, syntacticCong L S x y → syntacticCong L S (f x) (f y)) :
    f ⁻¹' S ∈ preimageCompleteBoolAlg L S := by
  rw [preimage_eq_biUnion_biInter_of_preserves_syntacticCong hf]
  refine (preimageCompleteBoolAlg L S).sSup_mem ?_
  rintro _ ⟨a, rfl⟩
  refine (preimageCompleteBoolAlg L S).sSup_mem ?_
  rintro _ ⟨_, rfl⟩
  refine (preimageCompleteBoolAlg L S).inf_mem ?_ ?_
  · refine (preimageCompleteBoolAlg L S).sInf_mem ?_
    rintro _ ⟨γ, rfl⟩
    refine (preimageCompleteBoolAlg L S).sInf_mem ?_
    rintro _ ⟨hγ, rfl⟩
    exact preimage_mem_preimageCompleteBoolAlg hγ.1 (self_mem_preimageCompleteBoolAlg L S)
  · refine (preimageCompleteBoolAlg L S).sInf_mem ?_
    rintro _ ⟨γ, rfl⟩
    refine (preimageCompleteBoolAlg L S).sInf_mem ?_
    rintro _ ⟨hγ, rfl⟩
    exact (preimageCompleteBoolAlg L S).compl_mem
      (preimage_mem_preimageCompleteBoolAlg hγ.1 (self_mem_preimageCompleteBoolAlg L S))

/-- Equivalence `(C) ↔ (C̃)` of Theorem `\label{thm:cp bhull}` (1): `f` is `L`-congruence
preserving iff `f ⁻¹' S ∈ preimageCompleteBoolAlg L S` for every subset `S : Set A`. -/
theorem isUnaryCongPreserving_iff_forall_preimageCompleteBoolAlg
    (L : Language.{u, v}) {A : Type w} [L.Structure A] (f : A → A) :
    IsUnaryCongPreserving L f ↔
      ∀ S : Set A, f ⁻¹' S ∈ preimageCompleteBoolAlg L S := by
  rw [isUnaryCongPreserving_iff]
  constructor
  · intro hf S
    exact preimage_mem_preimageCompleteBoolAlg_of_preserves_syntacticCong (hf (syntacticCong L S))
  · intro h c x y hxy
    let S : Set A := { z : A | c (f x) z }
    have hsat : IsRelSaturated (fun u v ↦ c u v) S :=
      isRelSaturated_iff.mpr fun _ _ hu huv ↦ c.trans hu huv
    have hpre_sat : IsRelSaturated (fun u v ↦ c u v) (f ⁻¹' S) :=
      isRelSaturated_of_mem_preimageCompleteBoolAlg hsat (h S)
    have hx : x ∈ f ⁻¹' S := c.refl (f x)
    exact isRelSaturated_iff.mp hpre_sat hx hxy

/-- Equivalence `(C) ↔ (C̃)` of Theorem `\label{thm:cp bhull}` (1) in preimage-closure form. -/
theorem isUnaryCongPreserving_iff_forall_preimageCompleteBoolAlg_isClosedPreimage
    (L : Language.{u, v}) {A : Type w} [L.Structure A] (f : A → A) :
    IsUnaryCongPreserving L f ↔
      ∀ S : Set A, IsClosedPreimage f (preimageCompleteBoolAlg L S : Set (Set A)) := by
  rw [isUnaryCongPreserving_iff_forall_preimageCompleteBoolAlg]
  constructor
  · intro h S
    rw [isClosedPreimage_iff]
    intro X hX
    have hsub : (preimageCompleteBoolAlg L X : Set (Set A)) ⊆ preimageCompleteBoolAlg L S :=
      preimageCompleteBoolAlg_le hX fun _ hγ ↦ isClosedPreimage_preimageCompleteBoolAlg L S hγ
    exact hsub (h X)
  · intro h S
    exact isClosedPreimage_iff.mp (h S) (self_mem_preimageCompleteBoolAlg L S)

/-- Equivalence `(C_fi) ↔ (C̃_fi)` of Theorem `\label{thm:cp bhull}` (2): `f` preserves all
finite-index `L`-congruences iff `f ⁻¹' S ∈ preimageBoolAlg L S` for every `L`-recognizable
subset `S : Set A`. -/
theorem preserves_finiteIndex_congruence_iff_forall_preimageBoolAlg
    (L : Language.{u, v}) {A : Type w} [L.Structure A] (f : A → A) :
    (∀ (c : L.Congruence A), HasFiniteIndex L c → ∀ ⦃x y : A⦄, c x y → c (f x) (f y)) ↔
      ∀ S : Set A, IsRecognizable L S → f ⁻¹' S ∈ preimageBoolAlg L S := by
  constructor
  · intro hf S hrec
    have hfinS : HasFiniteIndex L (syntacticCong L S) :=
      isRecognizable_iff_hasFiniteIndex_syntacticCong.mp hrec
    have hmem : f ⁻¹' S ∈ preimageCompleteBoolAlg L S :=
      preimage_mem_preimageCompleteBoolAlg_of_preserves_syntacticCong (hf (syntacticCong L S) hfinS)
    rw [← SetLike.mem_coe, hrec.preimageBoolAlg_eq_preimageCompleteBoolAlg]
    exact hmem
  · intro h c hfin x y hxy
    let S : Set A := { z : A | c (f x) z }
    have hsat : IsRelSaturated (fun u v ↦ c u v) S :=
      isRelSaturated_iff.mpr fun _ _ hu huv ↦ c.trans hu huv
    have hrecS : IsRecognizable L S :=
      isRecognizable_iff_exists_finiteIndex_saturated.mpr ⟨c, hfin, hsat⟩
    have hpre_sat : IsRelSaturated (fun u v ↦ c u v) (f ⁻¹' S) :=
      isRelSaturated_of_mem_preimageBoolAlg hsat (h S hrecS)
    have hx : x ∈ f ⁻¹' S := c.refl (f x)
    exact isRelSaturated_iff.mp hpre_sat hx hxy

/-- Equivalence `(C_fi) ↔ (C̃_fi)` of Theorem `\label{thm:cp bhull}` (2) in preimage-closure
form. -/
theorem preserves_finiteIndex_congruence_iff_forall_preimageBoolAlg_isClosedPreimage
    (L : Language.{u, v}) {A : Type w} [L.Structure A] (f : A → A) :
    (∀ (c : L.Congruence A), HasFiniteIndex L c → ∀ ⦃x y : A⦄, c x y → c (f x) (f y)) ↔
      ∀ S : Set A, IsRecognizable L S →
        IsClosedPreimage f (preimageBoolAlg L S : Set (Set A)) := by
  rw [preserves_finiteIndex_congruence_iff_forall_preimageBoolAlg]
  constructor
  · intro h S hrec
    rw [isClosedPreimage_iff]
    intro X hX
    have hrecX : IsRecognizable L X := hrec.of_mem_preimageBoolAlg hX
    have hsub : (preimageBoolAlg L X : Set (Set A)) ⊆ preimageBoolAlg L S :=
      preimageBoolAlg_le hX fun _ hγ ↦ isClosedPreimage_preimageBoolAlg L S hγ
    exact hsub (h X hrecX)
  · intro h S hrec
    exact isClosedPreimage_iff.mp (h S hrec) (self_mem_preimageBoolAlg L S)

/-- Inclusion `preimageLattice L S ⊆ preimageBoolAlg L S`. -/
theorem preimageLattice_subset_preimageBoolAlg (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (S : Set A) : (preimageLattice L S : Set (Set A)) ⊆ preimageBoolAlg L S := by
  let M : BoundedSublattice (Set A) :=
    { toSublattice := (preimageBoolAlg L S).toSublattice
      bot_mem' := (preimageBoolAlg L S).bot_mem
      top_mem' := (preimageBoolAlg L S).top_mem }
  exact preimageLattice_le (M := M) (self_mem_preimageBoolAlg L S)
    fun _ hγ ↦ isClosedPreimage_preimageBoolAlg L S hγ

/-- Horizontal arrow `(P) → (P_fi)` of Figure `\label{figSerge}`. -/
theorem IsUnaryStablePreorderPreserving.preserves_finiteIndex_stablePreorder {L : Language.{u, v}}
    {A : Type w} [L.Structure A] {f : A → A} (hf : IsUnaryStablePreorderPreserving L f) :
    ∀ ⦃r : A → A → Prop⦄ (hr : IsStablePreorder L r),
      HasFiniteIndexPreorder L hr → ∀ ⦃x y : A⦄, r x y → r (f x) (f y) :=
  fun _ hr _ _ _ hxy ↦ isUnaryStablePreorderPreserving_iff.mp hf hr hxy

/-- Horizontal arrow `(P̃) → (P̃_fi)` of Figure `\label{figSerge}`. -/
theorem forall_preimageLattice_of_forall_preimageCompleteLattice {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {f : A → A} (hf : ∀ S : Set A, f ⁻¹' S ∈ preimageCompleteLattice L S) :
    ∀ S : Set A, IsRecognizable L S → f ⁻¹' S ∈ preimageLattice L S := by
  intro S hrec
  rw [← SetLike.mem_coe, hrec.preimageLattice_eq_preimageCompleteLattice]
  exact hf S

/-- Horizontal arrow `(C̃) → (C̃_fi)` of Figure `\label{figSerge}`. -/
theorem forall_preimageBoolAlg_of_forall_preimageCompleteBoolAlg {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {f : A → A} (hf : ∀ S : Set A, f ⁻¹' S ∈ preimageCompleteBoolAlg L S) :
    ∀ S : Set A, IsRecognizable L S → f ⁻¹' S ∈ preimageBoolAlg L S := by
  intro S hrec
  rw [← SetLike.mem_coe, hrec.preimageBoolAlg_eq_preimageCompleteBoolAlg]
  exact hf S

/-- Horizontal arrow `(C) → (C_fi)` of Figure `\label{figSerge}`. -/
theorem IsUnaryCongPreserving.preserves_finiteIndex_congruence {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {f : A → A} (hf : IsUnaryCongPreserving L f) :
    ∀ (c : L.Congruence A), HasFiniteIndex L c → ∀ ⦃x y : A⦄, c x y → c (f x) (f y) :=
  fun c _ _ _ hxy ↦ isUnaryCongPreserving_iff.mp hf c hxy

/-- Vertical arrow `(P̃) → (C̃)` of Figure `\label{figSerge}`. -/
theorem forall_preimageCompleteBoolAlg_of_forall_preimageCompleteLattice {L : Language.{u, v}}
    {A : Type w} [L.Structure A] {f : A → A}
    (hf : ∀ S : Set A, f ⁻¹' S ∈ preimageCompleteLattice L S) :
    ∀ S : Set A, f ⁻¹' S ∈ preimageCompleteBoolAlg L S :=
  fun S ↦ preimageCompleteLattice_subset_preimageCompleteBoolAlg L S (hf S)

/-- Vertical arrow `(P̃_fi) → (C̃_fi)` of Figure `\label{figSerge}`. -/
theorem forall_preimageBoolAlg_of_forall_preimageLattice {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {f : A → A}
    (hf : ∀ S : Set A, IsRecognizable L S → f ⁻¹' S ∈ preimageLattice L S) :
    ∀ S : Set A, IsRecognizable L S → f ⁻¹' S ∈ preimageBoolAlg L S :=
  fun S hrec ↦ preimageLattice_subset_preimageBoolAlg L S (hf S hrec)

/-- Vertical arrow `(P_fi) → (C_fi)` of Figure `\label{figSerge}` (the parallel arrow
`(P) → (C)` is `IsUnaryStablePreorderPreserving.isUnaryCongPreserving`). -/
theorem preserves_finiteIndex_congruence_of_preserves_finiteIndex_stablePreorder
    {L : Language.{u, v}} {A : Type w} [L.Structure A] {f : A → A}
    (hf : ∀ ⦃r : A → A → Prop⦄ (hr : IsStablePreorder L r),
      HasFiniteIndexPreorder L hr → ∀ ⦃x y : A⦄, r x y → r (f x) (f y)) :
    ∀ (c : L.Congruence A), HasFiniteIndex L c → ∀ ⦃x y : A⦄, c x y → c (f x) (f y) := by
  intro c hfin x y hxy
  let hr : IsStablePreorder L (fun u v ↦ c u v) := isStablePreorder_congruence c
  have hassoc : assocCong L hr = c := by
    ext u v
    rw [assocCong_rel]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, c.symm h⟩⟩
  have hfin_pre : HasFiniteIndexPreorder L hr := by
    rw [hasFiniteIndexPreorder_iff, hassoc, ← hasFiniteIndex_iff]
    exact hfin
  exact hf hr hfin_pre hxy

end CongruenceBooleanAlgebras

end Papers.arxiv_2608_22424
