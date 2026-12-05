module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Reggio, "On implicit operations and
   balanced categories", arXiv:2609.15626 (v1), https://arxiv.org/abs/2609.15626v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Balanced
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Generator.StrongGenerator
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import Mathlib.CategoryTheory.Subobject.FactorThru
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Subobject.WellPowered
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Data.List.TFAE

import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
import Mathlib.CategoryTheory.Types.Basic

/-!
# Preliminaries: Category Theory and Balancedness-Type Properties

This module formalizes Section 2 of Luca Reggio's *On implicit operations and balanced
categories* (`arXiv:2609.15626v1`).

## Main declarations

* `WellCopowered`: well-copoweredness of a locally small category `C` (`WellPowered.{v} Cᵒᵖ`).
* `ExtremalMono`: extremal monomorphisms, dual to `CategoryTheory.ExtremalEpi`, together with
  opposite equivalences and the instance from `IsRegularMono`.
* `HasSmallCopowersOf`, `canonicalCopowerArrow`, `IsExtremalGenerator`: small copowers of an
  object `G` and extremal generators, with subobject and monomorphism characterisations and the
  bridge to `CategoryTheory.ObjectProperty.IsStrongGenerator`.
* `IsExtremalProjective`, `IsExtremalProjectiveGenerator`: extremal projective objects and
  extremal projective generators.
* `wellPowered_of_isExtremalGenerator`, `exists_extremalEpi_mono_factorisation`,
  `hasColimits_of_isExtremalGenerator`: well-poweredness, `(extremal epi, mono)` factorisations,
  and cocompleteness consequences for complete categories admitting an extremal generator.
* `HasESProperty`, `HasSESProperty`, `balanced_tfae`, `hasESProperty_iff_balanced`,
  `HasSESProperty.hasESProperty`: balancedness-type properties `ES` and `SES` and their
  equivalences, together with concrete instances on `Type v`
  (`isExtremalProjectiveGenerator_punit`, `hasSESProperty_type`, `hasESProperty_type`,
  `wellCopowered_type`).
* `NoEqualizerCat`, `noEqualizerGen`, `hasSmallCopowersOf_noEqualizerGen`,
  `noEqualizerGen_exists_not_factors`, `noEqualizerGen_exists_not_comp_eq`,
  `not_isExtremalGenerator_noEqualizerGen`: concrete locally small category witnessing that
  `[HasEqualizers C]` cannot be omitted in `isExtremalGenerator_iff_subobject`.

## Source correspondence

* Section 2.1 (unnumbered definitions & prose): `WellCopowered`, `ExtremalMono`,
  `extremalMono_iff_extremalEpi_op`, `extremalEpi_iff_extremalMono_op`, `wellCopowered_type`.
* Definition 2.1: `HasSmallCopowersOf`, `canonicalCopowerArrow`, `IsExtremalGenerator`,
  `isExtremalGenerator_iff_subobject`, `isExtremalGenerator_iff_mono`, `NoEqualizerCat`,
  `noEqualizerGen`, `not_isExtremalGenerator_noEqualizerGen`.
* Definition 2.2: `IsExtremalProjective`, `isExtremalProjective_iff_preservesExtremalEpi`.
* Definition 2.3: `IsExtremalProjectiveGenerator`, `isExtremalProjectiveGenerator_punit`.
* Lemma 2.4(i)–(ii): `wellPowered_of_isExtremalGenerator`,
  `exists_extremalEpi_mono_factorisation`.
* Remark 2.5: `hasColimits_of_isExtremalGenerator`.
* Section 2.2, Definition 2.6: `balanced_tfae`, `hasESProperty_iff_balanced`, `HasESProperty`,
  `HasSESProperty`, `HasSESProperty.hasESProperty`, `hasSESProperty_type`, `hasESProperty_type`.

## Formalization Notes

* Section 2.1 (`implicit_operations_v1.tex`, lines 190–195 in `arXiv:2609.15626v1`): under the
  standing assumption that `C` is locally small (line 176), the unnumbered remark after
  Definition 2.1 states that for an object `G` admitting set-indexed copowers, `G` being an
  extremal generator is equivalent to the property that for every object `X` and every proper
  subobject `m : S ↣ X`, there exists a morphism `G ⟶ X` not factoring through `m`. Without
  equalizers (so parallel arrows need not be separated by an equalizer subobject), this converse
  implication needs an additional hypothesis: in the locally small category `NoEqualizerCat`,
  `noEqualizerGen` admits all small copowers (`hasSmallCopowersOf_noEqualizerGen`) and satisfies
  the proper-subobject condition (`noEqualizerGen_exists_not_factors`), whereas
  `not_isExtremalGenerator_noEqualizerGen` establishes `¬ IsExtremalGenerator noEqualizerGen`.
  Adding `[HasEqualizers C]` gives `isExtremalGenerator_iff_subobject` and
  `isExtremalGenerator_iff_mono`.
-/

@[expose] public section

universe v u

namespace Papers.arxiv_2609_15626

open CategoryTheory CategoryTheory.Limits Opposite

/-! ### Well-copoweredness and extremal monomorphisms -/

/-- A locally small category `C` is *well-copowered* if `Cᵒᵖ` is well-powered. -/
abbrev WellCopowered (C : Type u) [Category.{v} C] : Prop :=
  WellPowered.{v} Cᵒᵖ

/-- Unfolding equivalence for `WellCopowered`. -/
theorem wellCopowered_def (C : Type u) [Category.{v} C] :
    WellCopowered.{v} C ↔ WellPowered.{v} Cᵒᵖ :=
  Iff.rfl

section ExtremalMono

variable {C : Type u} [Category.{v} C]

/-- A monomorphism `m : X ⟶ Y` is an *extremal monomorphism* if in any factorisation
`m = p ≫ i` with `p` an epimorphism, `p` is an isomorphism. -/
class ExtremalMono {X Y : C} (m : X ⟶ Y) : Prop extends Mono m where
  /-- Any epimorphic left factor of `m` is an isomorphism. -/
  isIso (m) {Z : C} (p : X ⟶ Z) (i : Z ⟶ Y) (fac : p ≫ i = m) [Epi p] : IsIso p

/-- A morphism in `C` is an extremal monomorphism if and only if its opposite in `Cᵒᵖ` is an
extremal epimorphism. -/
theorem extremalMono_iff_extremalEpi_op {X Y : C} (m : X ⟶ Y) :
    ExtremalMono m ↔ ExtremalEpi m.op := by
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · have := hm.toMono
    refine
      { toEpi := inferInstance
        isIso := fun {Z} p i fac _ ↦ ?_ }
    have : Epi i.unop := ⟨fun {W} g h hgh ↦ Quiver.Hom.op_inj
      ((cancel_mono i).mp (by simpa using congr_arg Quiver.Hom.op hgh))⟩
    have hfac : i.unop ≫ p.unop = m := Quiver.Hom.op_inj (by simpa using fac)
    have : IsIso i.unop := hm.isIso i.unop p.unop hfac
    exact (isIso_unop_iff i).mp inferInstance
  · have := hm.toEpi
    refine
      { toMono := ⟨fun {W} g h hgh ↦ Quiver.Hom.op_inj
          ((cancel_epi m.op).mp (congr_arg Quiver.Hom.op hgh))⟩
        isIso := fun {Z} p i fac _ ↦ ?_ }
    have hfac : i.op ≫ p.op = m.op := by rw [← op_comp, fac]
    have : IsIso p.op := hm.isIso i.op p.op hfac
    exact isIso_of_op p

/-- A morphism in `C` is an extremal epimorphism if and only if its opposite in `Cᵒᵖ` is an
extremal monomorphism. -/
theorem extremalEpi_iff_extremalMono_op {X Y : C} (e : X ⟶ Y) :
    ExtremalEpi e ↔ ExtremalMono e.op := by
  refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · have := he.toEpi
    refine
      { toMono := inferInstance
        isIso := fun {Z} p i fac _ ↦ ?_ }
    have : Mono p.unop := ⟨fun {W} g h hgh ↦ Quiver.Hom.op_inj
      ((cancel_epi p).mp (by simpa using congr_arg Quiver.Hom.op hgh))⟩
    have hfac : i.unop ≫ p.unop = e := Quiver.Hom.op_inj (by simpa using fac)
    have : IsIso p.unop := he.isIso i.unop p.unop hfac
    exact (isIso_unop_iff p).mp inferInstance
  · have := he.toMono
    refine
      { toEpi := ⟨fun {W} g h hgh ↦ Quiver.Hom.op_inj
          ((cancel_mono e.op).mp (congr_arg Quiver.Hom.op hgh))⟩
        isIso := fun {Z} p i fac _ ↦ ?_ }
    have hfac : i.op ≫ p.op = e.op := by rw [← op_comp, fac]
    have : IsIso i.op := he.isIso i.op p.op hfac
    exact isIso_of_op i

@[simp]
theorem extremalMono_op_iff {X Y : C} (e : X ⟶ Y) :
    ExtremalMono e.op ↔ ExtremalEpi e :=
  (extremalEpi_iff_extremalMono_op e).symm

/-- A morphism whose opposite is an extremal epimorphism is an extremal monomorphism. -/
theorem extremalMono_of_extremalEpi_op {X Y : C} (m : X ⟶ Y) [ExtremalEpi m.op] :
    ExtremalMono m :=
  (extremalMono_iff_extremalEpi_op m).mpr inferInstance

/-- A morphism whose opposite is an extremal monomorphism is an extremal epimorphism. -/
theorem extremalEpi_of_extremalMono_op {X Y : C} (e : X ⟶ Y) [ExtremalMono e.op] :
    ExtremalEpi e :=
  (extremalEpi_iff_extremalMono_op e).mpr inferInstance

/-- Every regular monomorphism is an extremal monomorphism. -/
instance extremalMono_of_isRegularMono {X Y : C} (m : X ⟶ Y) [IsRegularMono m] :
    ExtremalMono m :=
  (extremalMono_iff_extremalEpi_op m).mpr inferInstance

/-- Every isomorphism is an extremal monomorphism. -/
instance extremalMono_of_isIso {X Y : C} (m : X ⟶ Y) [IsIso m] : ExtremalMono m :=
  (extremalMono_iff_extremalEpi_op m).mpr inferInstance

/-- An extremal monomorphism that is also an epimorphism is an isomorphism. -/
theorem isIso_of_epi_of_extremalMono {X Y : C} (m : X ⟶ Y) [Epi m] [ExtremalMono m] : IsIso m :=
  ExtremalMono.isIso m m (𝟙 Y) (Category.comp_id m)

end ExtremalMono

/-! ### Extremal generators and extremal projectives -/

section GeneratorsAndProjectives

variable {C : Type u} [Category.{v} C]

/-- An object `G` admits all small copowers if the `I`-fold copower `∐ (_ : I), G` exists in `C`
for every small index type `I : Type v`. -/
class HasSmallCopowersOf (G : C) : Prop where
  /-- Existence of the `I`-fold copower of `G` for each small index type `I : Type v`. -/
  hasCopower : ∀ (I : Type v), HasCoproduct (fun _ : I ↦ G)

/-- Scoped `HasCoproduct` instance for small copowers of `G` derived from `HasSmallCopowersOf`. -/
scoped instance hasCopower_of_hasSmallCopowersOf (G : C) [HasSmallCopowersOf G] (I : Type v) :
    HasCoproduct (fun _ : I ↦ G) :=
  HasSmallCopowersOf.hasCopower I

/-- Every object in a category with all small coproducts admits all small copowers. -/
instance hasSmallCopowersOf_of_hasCoproducts [HasCoproducts.{v} C] (G : C) :
    HasSmallCopowersOf G where
  hasCopower _ := inferInstance

/-- The canonical morphism `∐_{f : G ⟶ X} G ⟶ X` induced by all morphisms `f : G ⟶ X`. -/
noncomputable def canonicalCopowerArrow (G X : C) [HasSmallCopowersOf G] :
    (∐ fun _ : (G ⟶ X) ↦ G) ⟶ X :=
  Sigma.desc (fun f ↦ f)

@[simp]
theorem ι_canonicalCopowerArrow (G X : C) [HasSmallCopowersOf G] (f : G ⟶ X) :
    Sigma.ι (fun _ : (G ⟶ X) ↦ G) f ≫ canonicalCopowerArrow G X = f :=
  Sigma.ι_comp_desc _ _

/-- An object `G` of `C` is an *extremal generator* if `G` admits all small copowers and the
canonical arrow `∐_{G ⟶ X} G ⟶ X` is an extremal epimorphism for every object `X` of `C`. -/
class IsExtremalGenerator (G : C) : Prop extends HasSmallCopowersOf G where
  /-- For every object `X`, the canonical arrow `∐_{G ⟶ X} G ⟶ X` is an extremal epimorphism. -/
  extremalEpi_canonical (X : C) : ExtremalEpi (canonicalCopowerArrow G X)

attribute [local instance] IsExtremalGenerator.extremalEpi_canonical

/-- Every extremal generator `G` induces a strong generator `{G}` in the sense of
`CategoryTheory.ObjectProperty.IsStrongGenerator`. -/
theorem IsExtremalGenerator.isStrongGenerator {G : C} [IsExtremalGenerator G] :
    (ObjectProperty.singleton G).IsStrongGenerator := by
  refine ObjectProperty.IsStrongGenerator.mk_of_exists_extremalEpi.{v} (fun X ↦ ?_)
  refine ⟨G ⟶ X, fun _ ↦ G, fun _ ↦ (ObjectProperty.singleton_iff _ _).mpr rfl,
    Cofan.mk (∐ fun _ : (G ⟶ X) ↦ G) (Sigma.ι (fun _ : (G ⟶ X) ↦ G)),
    colimit.isColimit _, canonicalCopowerArrow G X, inferInstance⟩

/-- Every extremal generator is a separator. -/
theorem IsExtremalGenerator.isSeparator {G : C} [IsExtremalGenerator G] : IsSeparator G :=
  (IsExtremalGenerator.isStrongGenerator (G := G)).isSeparating

/-- For any proper subobject `A` of `X`, an extremal generator `G` admits a morphism `G ⟶ X`
that does not factor through `A`. -/
theorem IsExtremalGenerator.exists_not_factors {G : C} [IsExtremalGenerator G]
    ⦃X : C⦄ (A : Subobject X) (hA : A ≠ ⊤) :
    ∃ f : G ⟶ X, ¬ A.Factors f := by
  obtain ⟨G', hG', f, hf⟩ :=
    (IsExtremalGenerator.isStrongGenerator (G := G)).exists_of_subobject_ne_top hA
  cases (ObjectProperty.singleton_iff _ _).mp hG'
  exact ⟨f, hf⟩

/-- For any non-isomorphic monomorphism `m : X ⟶ Y`, an extremal generator `G` admits a morphism
`G ⟶ Y` that does not factor through `m`. -/
theorem IsExtremalGenerator.exists_not_comp_eq {G : C} [IsExtremalGenerator G]
    ⦃X Y : C⦄ (m : X ⟶ Y) [Mono m] (hm : ¬ IsIso m) :
    ∃ f : G ⟶ Y, ∀ g : G ⟶ X, g ≫ m ≠ f := by
  obtain ⟨G', hG', f, hf⟩ :=
    (IsExtremalGenerator.isStrongGenerator (G := G)).exists_of_mono_not_isIso m hm
  cases (ObjectProperty.singleton_iff _ _).mp hG'
  exact ⟨f, hf⟩

/-- Assuming `G` admits small copowers and `C` has equalizers, `G` is an extremal generator if
and only if for every object `X` and every proper subobject `A` of `X`, there exists a morphism
`G ⟶ X` not factoring through `A`. -/
theorem isExtremalGenerator_iff_subobject (G : C) [HasSmallCopowersOf G] [HasEqualizers C] :
    IsExtremalGenerator G ↔
      ∀ ⦃X : C⦄ (A : Subobject X), A ≠ ⊤ → ∃ f : G ⟶ X, ¬ A.Factors f := by
  refine ⟨fun hG X A hA ↦ @IsExtremalGenerator.exists_not_factors C _ G hG X A hA, fun h ↦ ?_⟩
  have hSep : IsSeparator G := by
    rw [isSeparator_def]
    intro X Y u v huv
    have heq : Subobject.mk (equalizer.ι u v) = ⊤ := by
      by_contra hne
      obtain ⟨f, hf⟩ := h (Subobject.mk (equalizer.ι u v)) hne
      exact hf ((Subobject.mk_factors_iff _ _).mpr ⟨equalizer.lift f (huv f), by simp⟩)
    have : IsIso (equalizer.ι u v) := (Subobject.isIso_iff_mk_eq_top _).mpr heq
    exact eq_of_epi_equalizer
  have hEpi : ∀ X : C, Epi (canonicalCopowerArrow G X) := (isSeparator_iff_epi G).mp hSep
  refine { extremalEpi_canonical := fun X ↦ ?_ }
  have := hEpi X
  refine
    { toEpi := inferInstance
      isIso := fun {Z} p i fac _ ↦ ?_ }
  rw [Subobject.isIso_iff_mk_eq_top]
  by_contra hne
  obtain ⟨f, hf⟩ := h (Subobject.mk i) hne
  apply hf
  rw [Subobject.mk_factors_iff]
  exact ⟨Sigma.ι (fun _ : (G ⟶ X) ↦ G) f ≫ p, by simp [fac]⟩

/-- Monomorphism formulation of `isExtremalGenerator_iff_subobject`. -/
theorem isExtremalGenerator_iff_mono (G : C) [HasSmallCopowersOf G] [HasEqualizers C] :
    IsExtremalGenerator G ↔
      ∀ ⦃X Y : C⦄ (m : X ⟶ Y) [Mono m], ¬ IsIso m → ∃ f : G ⟶ Y, ∀ g : G ⟶ X, g ≫ m ≠ f := by
  rw [isExtremalGenerator_iff_subobject]
  refine ⟨fun h X Y m _ hm ↦ ?_, fun h X A hA ↦ ?_⟩
  · have hne : Subobject.mk m ≠ ⊤ := fun heq ↦ hm ((Subobject.isIso_iff_mk_eq_top m).mpr heq)
    obtain ⟨f, hf⟩ := h (Subobject.mk m) hne
    refine ⟨f, fun g hg ↦ hf ?_⟩
    rw [Subobject.mk_factors_iff]
    exact ⟨g, hg⟩
  · have hne : ¬ IsIso A.arrow := fun hiso ↦ hA ((Subobject.isIso_arrow_iff_eq_top A).mp hiso)
    obtain ⟨f, hf⟩ := h A.arrow hne
    refine ⟨f, fun hfac ↦ ?_⟩
    rw [Subobject.factors_iff] at hfac
    obtain ⟨g, hg⟩ := hfac
    exact hf g hg

/-- An object `A` of `C` is *extremal projective* if every morphism `A ⟶ X` lifts along every
extremal epimorphism `Y ⟶ X`. -/
class IsExtremalProjective (A : C) : Prop where
  /-- Every morphism `A ⟶ X` lifts across any extremal epimorphism `Y ⟶ X`. -/
  hasLifting : ∀ ⦃Y X : C⦄ (e : Y ⟶ X) [ExtremalEpi e] (f : A ⟶ X), ∃ g : A ⟶ Y, g ≫ e = f

/-- In `Type v`, extremal epimorphisms coincide with surjective functions. -/
theorem extremalEpi_type_iff_surjective {α β : Type v} (φ : α ⟶ β) :
    ExtremalEpi φ ↔ Function.Surjective φ := by
  refine ⟨fun _ ↦ (epi_iff_surjective φ).mp inferInstance, fun hφ ↦ ?_⟩
  have : Epi φ := (epi_iff_surjective φ).mpr hφ
  have : IsSplitEpi φ := isSplitEpi_of_epi φ
  infer_instance

/-- An object `A` of `C` is extremal projective if and only if the covariant hom-functor
`coyoneda.obj (op A) : C ⥤ Type v` preserves extremal epimorphisms. -/
theorem isExtremalProjective_iff_preservesExtremalEpi (A : C) :
    IsExtremalProjective A ↔
      ∀ ⦃Y X : C⦄ (e : Y ⟶ X) [ExtremalEpi e], ExtremalEpi ((coyoneda.obj (op A)).map e) := by
  refine ⟨fun hA Y X e _ ↦ ?_, fun hA ↦ ⟨fun {Y X} e _ f ↦ ?_⟩⟩
  · rw [extremalEpi_type_iff_surjective]
    intro f
    exact hA.hasLifting e f
  · have hsurj := (extremalEpi_type_iff_surjective ((coyoneda.obj (op A)).map e)).mp (hA e)
    exact hsurj f

/-- An object `G` of `C` is an *extremal projective generator* if it is both extremal projective
and an extremal generator. -/
class IsExtremalProjectiveGenerator (G : C) : Prop extends
  IsExtremalProjective G, IsExtremalGenerator G

end GeneratorsAndProjectives
attribute [local instance] IsExtremalGenerator.extremalEpi_canonical

/-! ### Completeness consequences -/

section CompletenessConsequences

variable {C : Type u} [Category.{v} C]

/-- Any complete category `C` admitting an extremal generator `G` is well-powered. -/
theorem wellPowered_of_isExtremalGenerator [HasLimitsOfSize.{v, v} C] (G : C)
    [IsExtremalGenerator G] : WellPowered.{v} C := by
  have := hasFiniteLimits_of_hasLimitsOfSize C
  have hDet : IsDetector G := by
    rw [isDetector_def]
    intro X Y f hf
    have hMono : Mono f := by
      refine ⟨fun {Z} g₁ g₂ hg ↦ (IsExtremalGenerator.isSeparator (G := G)).def _ _ fun k ↦ ?_⟩
      exact (hf (k ≫ g₁ ≫ f)).unique (by simp)
        (by rw [Category.assoc, hg, ← Category.assoc])
    by_contra hNotIso
    obtain ⟨h, hh⟩ := IsExtremalGenerator.exists_not_comp_eq (G := G) f hNotIso
    obtain ⟨h', hh', -⟩ := hf h
    exact hh h' hh'
  exact wellPowered_of_isDetector G hDet

/-- Any complete category `C` admitting an extremal generator `G` has `(extremal epi, mono)`
factorisations. -/
theorem exists_extremalEpi_mono_factorisation [HasLimitsOfSize.{v, v} C] (G : C)
    [IsExtremalGenerator G] ⦃A B : C⦄ (f : A ⟶ B) :
    ∃ (M : C) (e : A ⟶ M) (m : M ⟶ B), ExtremalEpi e ∧ Mono m ∧ e ≫ m = f := by
  have := hasFiniteLimits_of_hasLimitsOfSize C
  have : WellPowered.{v} C := wellPowered_of_isExtremalGenerator G
  let S : Set (Subobject B) := { P : Subobject B | P.Factors f }
  let P₀ : Subobject B := Subobject.sInf.{v, v, u} S
  have hCone : ∀ j : equivShrink.{v} (Subobject B) '' S,
      ((equivShrink.{v} (Subobject B)).symm j).Factors f := by
    rintro ⟨_, Q, hQ, rfl⟩
    simpa [Equiv.symm_apply_apply, S] using hQ
  let c : Cone (Subobject.wideCospan.{v, v, u} S) :=
    WidePullbackShape.mkCone f
      (fun j ↦ ((equivShrink.{v} (Subobject B)).symm j).factorThru f (hCone j))
      (fun j ↦ Subobject.factorThru_arrow _ _ (hCone j))
  have hP₀ : P₀.Factors f := by
    dsimp [P₀, Subobject.sInf]
    rw [Subobject.mk_factors_iff]
    refine ⟨limit.lift (Subobject.wideCospan.{v, v, u} S) c, ?_⟩
    change limit.lift (Subobject.wideCospan.{v, v, u} S) c ≫
      limit.π (Subobject.wideCospan.{v, v, u} S) none = f
    rw [limit.lift_π]
    rfl
  let e : A ⟶ (P₀ : C) := P₀.factorThru f hP₀
  have hfac : e ≫ P₀.arrow = f := P₀.factorThru_arrow f hP₀
  refine ⟨(P₀ : C), e, P₀.arrow, ?_, inferInstance, hfac⟩
  refine ExtremalEpi.mk_of_hasEqualizers e fun {Z} p i hpi _ ↦ ?_
  have hQmem : Subobject.mk (i ≫ P₀.arrow) ∈ S := by
    dsimp [S]
    rw [Subobject.mk_factors_iff]
    exact ⟨p, by simp [← Category.assoc, hpi, hfac]⟩
  have hle₁ : P₀ ≤ Subobject.mk (i ≫ P₀.arrow) := Subobject.sInf_le.{v, v, u} S _ hQmem
  have hle₂ : Subobject.mk (i ≫ P₀.arrow) ≤ P₀ :=
    Subobject.le_of_comm ((Subobject.underlyingIso (i ≫ P₀.arrow)).hom ≫ i) (by simp)
  have heq : Subobject.mk (i ≫ P₀.arrow) = Subobject.mk P₀.arrow :=
    le_antisymm (by simpa [Subobject.mk_arrow] using hle₂)
      (by simpa [Subobject.mk_arrow] using hle₁)
  let iso : Z ≅ (P₀ : C) := Subobject.isoOfMkEqMk (i ≫ P₀.arrow) P₀.arrow heq
  have hi_eq : i = iso.hom := by
    rw [← cancel_mono P₀.arrow]
    exact (Subobject.ofMkLEMk_comp heq.le).symm
  rw [hi_eq]
  infer_instance

/-- Any well-copowered complete category `C` admitting an extremal generator `G` is
cocomplete. -/
theorem hasColimits_of_isExtremalGenerator [HasLimitsOfSize.{v, v} C]
    [WellCopowered.{v} C] (G : C) [IsExtremalGenerator G] :
    HasColimitsOfSize.{v, v} C := by
  have := hasFiniteLimits_of_hasLimitsOfSize C
  refine ⟨fun J _ ↦ ?_⟩
  have hAdj : (Functor.const J : C ⥤ (J ⥤ C)).IsRightAdjoint := by
    refine isRightAdjoint_of_preservesLimits_of_solutionSetCondition.{v} (Functor.const J) ?_
    intro F
    let I : Type v := Σ j : J, (G ⟶ F.obj j)
    let X₀ : C := ∐ fun _ : I ↦ G
    let QuotObj (q : Shrink.{v} (Subobject (op X₀))) : C :=
      (((equivShrink.{v} (Subobject (op X₀))).symm q : Subobject (op X₀)) : Cᵒᵖ).unop
    let Idx : Type v :=
      Σ q : Shrink.{v} (Subobject (op X₀)),
        { ι : ∀ j : J, F.obj j ⟶ QuotObj q //
          ∀ {j j' : J} (u : j ⟶ j'), F.map u ≫ ι j' = ι j }
    refine ⟨Idx, fun idx ↦ QuotObj idx.1,
      fun idx ↦ { app := idx.2.1, naturality := fun _ _ u ↦ by simpa using idx.2.2 u }, ?_⟩
    intro X h
    let φ : X₀ ⟶ X := Sigma.desc (fun p : I ↦ p.2 ≫ h.app p.1)
    obtain ⟨M, e, m, he, hm, hfac⟩ := exists_extremalEpi_mono_factorisation G φ
    have : Epi e := he.toEpi
    let S : Subobject (op X₀) := Subobject.mk e.op
    let q : Shrink.{v} (Subobject (op X₀)) := equivShrink.{v} (Subobject (op X₀)) S
    let S_q : Subobject (op X₀) := (equivShrink.{v} (Subobject (op X₀))).symm q
    have hSq : S_q = S := Equiv.symm_apply_apply _ _
    have heq_sub : Subobject.mk S_q.arrow = Subobject.mk e.op := by
      rw [Subobject.mk_arrow, hSq]
    let iso : (S_q : Cᵒᵖ) ≅ op M := Subobject.isoOfMkEqMk S_q.arrow e.op heq_sub
    have hiso_unop : e ≫ iso.hom.unop = S_q.arrow.unop := by
      refine Quiver.Hom.op_inj ?_
      exact Subobject.ofMkLEMk_comp heq_sub.le
    let e' : X₀ ⟶ QuotObj q := e ≫ iso.hom.unop
    let m' : QuotObj q ⟶ X := iso.inv.unop ≫ m
    have hm'_mono : Mono m' := inferInstance
    have hfac' : e' ≫ m' = φ := by
      dsimp [e', m']
      rw [Category.assoc, ← Category.assoc iso.hom.unop, ← unop_comp, Iso.inv_hom_id,
        unop_id, Category.id_comp, hfac]
    have hfst_iso : ∀ j : J, IsIso (pullback.fst (h.app j) m') := by
      intro j
      by_contra hnot
      obtain ⟨f, hf⟩ := IsExtremalGenerator.exists_not_comp_eq (G := G)
        (pullback.fst (h.app j) m') hnot
      have hcomm : f ≫ h.app j = (Sigma.ι (fun _ : I ↦ G) ⟨j, f⟩ ≫ e') ≫ m' := by
        rw [Category.assoc, hfac']
        simp [φ]
      exact hf (pullback.lift f (Sigma.ι (fun _ : I ↦ G) ⟨j, f⟩ ≫ e') hcomm)
        (pullback.lift_fst _ _ _)
    let ι' : ∀ j : J, F.obj j ⟶ QuotObj q := fun j ↦
      have := hfst_iso j
      inv (pullback.fst (h.app j) m') ≫ pullback.snd (h.app j) m'
    have hι'_comp : ∀ j : J, ι' j ≫ m' = h.app j := by
      intro j
      have := hfst_iso j
      dsimp [ι']
      rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
    refine ⟨⟨q, ⟨ι', fun {j j'} u ↦ ?_⟩⟩, m', ?_⟩
    · rw [← cancel_mono m', Category.assoc, hι'_comp, hι'_comp]
      simp
    · ext j
      exact hι'_comp j
  let adj := Adjunction.ofIsRightAdjoint (Functor.const J : C ⥤ (J ⥤ C))
  refine ⟨fun F ↦ ⟨⟨⟨(Functor.const J).leftAdjoint.obj F, adj.unit.app F⟩, ?_⟩⟩⟩
  refine
    { desc := fun s ↦ (adj.homEquiv F s.pt).symm s.ι
      fac := fun s j ↦ ?_
      uniq := fun s m hm ↦ ?_ }
  · have hunit := (adj.homEquiv_unit F s.pt ((adj.homEquiv F s.pt).symm s.ι)).symm
    rw [Equiv.apply_symm_apply] at hunit
    exact NatTrans.congr_app hunit j
  · refine (adj.homEquiv F s.pt).injective ?_
    rw [Equiv.apply_symm_apply, adj.homEquiv_unit]
    ext j
    exact hm j

end CompletenessConsequences

/-! ### Balancedness-type properties -/

section BalancednessProperties

variable {C : Type u} [Category.{v} C]

/-- A category `C` has the *ES property* if every epimorphism in `C` is an extremal
epimorphism. -/
class HasESProperty (C : Type u) [Category.{v} C] : Prop where
  extremalEpi_of_epi : ∀ ⦃X Y : C⦄ (e : X ⟶ Y) [Epi e], ExtremalEpi e

theorem extremalEpi_of_epi [HasESProperty C] {X Y : C} (e : X ⟶ Y) [Epi e] : ExtremalEpi e :=
  HasESProperty.extremalEpi_of_epi e

/-- A category `C` has the *strong ES property* (`SES`) if every monomorphism in `C` is a regular
monomorphism. -/
class HasSESProperty (C : Type u) [Category.{v} C] : Prop where
  isRegularMono_of_mono : ∀ ⦃X Y : C⦄ (m : X ⟶ Y) [Mono m], IsRegularMono m

theorem isRegularMono_of_mono [HasSESProperty C] {X Y : C} (m : X ⟶ Y) [Mono m] :
    IsRegularMono m :=
  HasSESProperty.isRegularMono_of_mono m

/-- For any category `C`, the following are equivalent:
1. `C` is balanced;
2. every monomorphism in `C` is an extremal monomorphism;
3. `C` has the `ES` property (every epimorphism in `C` is an extremal epimorphism). -/
theorem balanced_tfae (C : Type u) [Category.{v} C] :
    [Balanced C,
      ∀ ⦃X Y : C⦄ (m : X ⟶ Y) [Mono m], ExtremalMono m,
      HasESProperty C].TFAE := by
  tfae_have 1 → 2 := fun _ X Y m _ ↦
    { toMono := inferInstance
      isIso := fun {Z} p i fac _ ↦
        have : Mono p := mono_of_mono_fac fac
        isIso_of_mono_of_epi p }
  tfae_have 2 → 3 := fun h ↦
    ⟨fun {X Y} e _ ↦
      { toEpi := inferInstance
        isIso := fun {Z} p i fac _ ↦ by
          have : Epi i := epi_of_epi_fac fac
          have := h i
          exact ExtremalMono.isIso i i (𝟙 Y) (Category.comp_id i) }⟩
  tfae_have 3 → 1 := fun h ↦
    ⟨fun {X Y} f _ _ ↦ by
      have := h.extremalEpi_of_epi f
      exact ExtremalEpi.isIso f (𝟙 X) f (Category.id_comp f)⟩
  tfae_finish

/-- A category `C` has the `ES` property if and only if `C` is balanced. -/
theorem hasESProperty_iff_balanced (C : Type u) [Category.{v} C] :
    HasESProperty C ↔ Balanced C :=
  (balanced_tfae C).out 3 1

/-- A category `C` has the `SES` property if and only if every monomorphism in `C` is regular. -/
theorem hasSESProperty_iff_isRegularMonoCategory (C : Type u) [Category.{v} C] :
    HasSESProperty C ↔ IsRegularMonoCategory C :=
  ⟨fun ⟨h⟩ ↦ ⟨fun f _ ↦ h f⟩, fun ⟨h⟩ ↦ ⟨fun {_ _} f _ ↦ h f⟩⟩

/-- Every category satisfying the strong ES property (`SES`) also satisfies the `ES` property. -/
theorem HasSESProperty.hasESProperty [HasSESProperty C] : HasESProperty C :=
  ((balanced_tfae C).out 2 3).mp fun {_ _} m hm ↦
    @extremalMono_of_isRegularMono C _ _ _ m
      (@HasSESProperty.isRegularMono_of_mono C _ _ _ _ m hm)

end BalancednessProperties

/-! ### Counterexample to the subobject characterisation without equalizers -/

section NoEqualizerCounterexample

/-- Locally small category whose objects are either sets without singleton components (`some S`,
so `S` is empty or has at least two elements) or a formal object `none` whose endomorphism monoid
is `Bool` under `Bool.xor`, with a unique morphism `some S ⟶ none` and no morphisms
`none ⟶ some T`. -/
def NoEqualizerCat : Type 1 :=
  Option { S : Type // ∀ x : S, ∃ y : S, y ≠ x }

/-- Morphisms between objects of `NoEqualizerCat`. -/
def NoEqualizerCat.Hom : NoEqualizerCat → NoEqualizerCat → Type
  | some S, some T => S.1 → T.1
  | some _, none => PUnit
  | none, some _ => PEmpty
  | none, none => Bool

/-- Identity morphism on an object of `NoEqualizerCat`. -/
def NoEqualizerCat.id : (X : NoEqualizerCat) → NoEqualizerCat.Hom X X
  | some _ => _root_.id
  | none => false

/-- Composition of morphisms in `NoEqualizerCat`. -/
def NoEqualizerCat.comp : {X Y Z : NoEqualizerCat} →
    NoEqualizerCat.Hom X Y → NoEqualizerCat.Hom Y Z → NoEqualizerCat.Hom X Z
  | some _, some _, some _, f, g => g ∘ f
  | some _, some _, none, _, _ => PUnit.unit
  | some _, none, some _, _, g => g.elim
  | some _, none, none, _, _ => PUnit.unit
  | none, some _, _, f, _ => f.elim
  | none, none, some _, _, g => g.elim
  | none, none, none, f, g => Bool.xor f g

/-- Locally small category structure on `NoEqualizerCat`. -/
instance instCategoryNoEqualizerCat : Category.{0} NoEqualizerCat where
  Hom := NoEqualizerCat.Hom
  id := NoEqualizerCat.id
  comp := NoEqualizerCat.comp
  id_comp {X Y} f :=
    match X, Y, f with
    | some _, some _, _ => rfl
    | some _, none, PUnit.unit => rfl
    | none, some _, f => f.elim
    | none, none, false => rfl
    | none, none, true => rfl
  comp_id {X Y} f :=
    match X, Y, f with
    | some _, some _, _ => rfl
    | some _, none, PUnit.unit => rfl
    | none, some _, f => f.elim
    | none, none, false => rfl
    | none, none, true => rfl
  assoc {W X Y Z} f g h :=
    match W, X, Y, Z, f, g, h with
    | some _, some _, some _, some _, _, _, _ => rfl
    | some _, some _, some _, none, _, _, _ => rfl
    | some _, some _, none, some _, _, _, h => h.elim
    | some _, some _, none, none, _, _, _ => rfl
    | some _, none, some _, _, _, g, _ => g.elim
    | some _, none, none, some _, _, _, h => h.elim
    | some _, none, none, none, _, _, _ => rfl
    | none, some _, _, _, f, _, _ => f.elim
    | none, none, some _, _, _, g, _ => g.elim
    | none, none, none, some _, _, _, h => h.elim
    | none, none, none, none, f, g, h => by cases f <;> cases g <;> cases h <;> rfl

/-- Distinguished formal object `none` of `NoEqualizerCat`. -/
def noEqualizerStar : NoEqualizerCat :=
  Option.none

/-- Embedding of a non-singleton set into `NoEqualizerCat`. -/
def noEqualizerSet (S : { S : Type // ∀ x : S, ∃ y : S, y ≠ x }) : NoEqualizerCat :=
  Option.some S

/-- Distinguished two-element object `Bool` in `NoEqualizerCat`. -/
def noEqualizerGen : NoEqualizerCat :=
  some ⟨Bool, fun b ↦ ⟨!b, by cases b <;> decide⟩⟩

/-- Explicit `I`-fold copower object `I × Bool` of `noEqualizerGen` in `NoEqualizerCat`. -/
def noEqualizerCopowerObj (I : Type) : NoEqualizerCat :=
  some ⟨I × Bool, fun p ↦ ⟨(p.1, !p.2), by
    intro h
    cases hp : p.2 <;> simpa [hp] using congr_arg Prod.snd h⟩⟩

/-- `noEqualizerGen` admits all small copowers in `NoEqualizerCat`. -/
instance hasSmallCopowersOf_noEqualizerGen : HasSmallCopowersOf noEqualizerGen where
  hasCopower I := by
    refine ⟨⟨Cofan.mk (noEqualizerCopowerObj I)
      (fun i : I ↦ ((fun b : Bool ↦ (i, b)) : noEqualizerGen ⟶ noEqualizerCopowerObj I)), ?_⟩⟩
    refine Cofan.IsColimit.mk _
      (fun s ↦ match s with
        | ⟨some T, π⟩ =>
          (fun p : I × Bool ↦ π.app ⟨p.1⟩ p.2 : noEqualizerCopowerObj I ⟶ noEqualizerSet T)
        | ⟨none, _⟩ => (PUnit.unit : noEqualizerCopowerObj I ⟶ noEqualizerStar))
      (fun s i ↦ ?_)
      (fun s m hm ↦ ?_)
    · obtain ⟨pt, π⟩ := s
      cases pt
      · cases π.app ⟨i⟩
        rfl
      · rfl
    · obtain ⟨pt, π⟩ := s
      cases pt
      · cases m
        rfl
      · funext ⟨i, b⟩
        exact congr_fun (hm i) b

/-- Every non-isomorphic monomorphism `m : X ⟶ Y` in `NoEqualizerCat` admits a morphism
`noEqualizerGen ⟶ Y` that does not factor through `m`. -/
theorem noEqualizerGen_exists_not_comp_eq ⦃X Y : NoEqualizerCat⦄ (m : X ⟶ Y) [hMono : Mono m]
    (hm : ¬ IsIso m) :
    ∃ f : noEqualizerGen ⟶ Y, ∀ g : noEqualizerGen ⟶ X, g ≫ m ≠ f := by
  revert m
  cases X with
  | none =>
    cases Y with
    | none =>
      intro m _ hm
      change Bool at m
      cases m with
      | false => exact absurd (inferInstance : IsIso (𝟙 noEqualizerStar)) hm
      | true =>
        exact absurd ⟨⟨(true : noEqualizerStar ⟶ noEqualizerStar), ⟨rfl, rfl⟩⟩⟩ hm
    | some T =>
      intro m _ _
      exact PEmpty.elim m
  | some S =>
    cases Y with
    | none =>
      intro m hMono _
      refine ⟨PUnit.unit, fun g _ ↦ ?_⟩
      let x₀ : S.1 := g true
      obtain ⟨y₀, hy₀⟩ := S.2 x₀
      let g₁ : noEqualizerGen ⟶ noEqualizerSet S := fun _ ↦ x₀
      let g₂ : noEqualizerGen ⟶ noEqualizerSet S := fun _ ↦ y₀
      have hcomp : g₁ ≫ m = g₂ ≫ m := rfl
      have hg12 : g₁ = g₂ := hMono.right_cancellation g₁ g₂ hcomp
      exact hy₀ (congr_fun hg12 true).symm
    | some T =>
      intro m hMono hm
      have hinj : Function.Injective m := by
        intro x₁ x₂ hx
        let g₁ : noEqualizerGen ⟶ noEqualizerSet S := fun _ ↦ x₁
        let g₂ : noEqualizerGen ⟶ noEqualizerSet S := fun _ ↦ x₂
        have hcomp : g₁ ≫ m = g₂ ≫ m := funext fun _ ↦ hx
        exact congr_fun (hMono.right_cancellation g₁ g₂ hcomp) true
      have hnot_surj : ¬ Function.Surjective m := by
        intro hsurj
        let e := Equiv.ofBijective m ⟨hinj, hsurj⟩
        have hiso : IsIso (m : noEqualizerSet S ⟶ noEqualizerSet T) :=
          ⟨⟨(e.symm : T.1 → S.1), ⟨funext e.left_inv, funext e.right_inv⟩⟩⟩
        exact hm hiso
      have hex : ∃ t₀ : T.1, ∀ x : S.1, m x ≠ t₀ := by
        by_contra! hall
        exact hnot_surj hall
      obtain ⟨t₀, ht₀⟩ := hex
      refine ⟨(fun _ : Bool ↦ t₀), fun g hg ↦ ht₀ (g true) (congr_fun hg true)⟩

/-- For every object `X` of `NoEqualizerCat` and every proper subobject `A` of `X`, there exists
a morphism `noEqualizerGen ⟶ X` that does not factor through `A`. -/
theorem noEqualizerGen_exists_not_factors ⦃X : NoEqualizerCat⦄ (A : Subobject X) (hA : A ≠ ⊤) :
    ∃ f : noEqualizerGen ⟶ X, ¬ A.Factors f := by
  have hne : ¬ IsIso A.arrow := fun hiso ↦ hA ((Subobject.isIso_arrow_iff_eq_top A).mp hiso)
  obtain ⟨f, hf⟩ := noEqualizerGen_exists_not_comp_eq A.arrow hne
  refine ⟨f, fun hfac ↦ ?_⟩
  rw [Subobject.factors_iff] at hfac
  obtain ⟨g, hg⟩ := hfac
  exact hf g hg

/-- `noEqualizerGen` is not an extremal generator of `NoEqualizerCat`, because its canonical
copower arrow into `none` fails to be an epimorphism. -/
theorem not_isExtremalGenerator_noEqualizerGen : ¬ IsExtremalGenerator noEqualizerGen := by
  intro hG
  have hepi : Epi (canonicalCopowerArrow noEqualizerGen noEqualizerStar) :=
    (hG.extremalEpi_canonical noEqualizerStar).toEpi
  let u : noEqualizerStar ⟶ noEqualizerStar := false
  let v : noEqualizerStar ⟶ noEqualizerStar := true
  have huv : canonicalCopowerArrow noEqualizerGen noEqualizerStar ≫ u =
      canonicalCopowerArrow noEqualizerGen noEqualizerStar ≫ v := by
    apply Sigma.hom_ext
    intro f
    let fam : (noEqualizerGen ⟶ noEqualizerStar) → NoEqualizerCat := fun _ ↦ noEqualizerGen
    have h₁ : noEqualizerGen ⟶ noEqualizerStar :=
      Sigma.ι fam f ≫ canonicalCopowerArrow noEqualizerGen noEqualizerStar ≫ u
    have h₂ : noEqualizerGen ⟶ noEqualizerStar :=
      Sigma.ι fam f ≫ canonicalCopowerArrow noEqualizerGen noEqualizerStar ≫ v
    change h₁ = h₂
    cases h₁
    cases h₂
    rfl
  have heq : u = v := (cancel_epi (canonicalCopowerArrow noEqualizerGen noEqualizerStar)).mp huv
  exact Bool.false_ne_true heq

/-- `NoEqualizerCat` does not admit all equalizers. -/
theorem not_hasEqualizers_noEqualizerCat : ¬ HasEqualizers NoEqualizerCat := by
  intro _
  exact not_isExtremalGenerator_noEqualizerGen
    ((isExtremalGenerator_iff_subobject noEqualizerGen).mpr noEqualizerGen_exists_not_factors)

end NoEqualizerCounterexample

/-! ### Concrete instances on `Type v` -/

section TypeInstances

/-- The singleton type `PUnit.{v + 1}` is extremal projective in `Type v`. -/
instance isExtremalProjective_punit : IsExtremalProjective PUnit.{v + 1} where
  hasLifting {_ _} e _ f := by
    obtain ⟨y, hy⟩ := (extremalEpi_type_iff_surjective e).mp inferInstance (f PUnit.unit)
    refine ⟨TypeCat.ofHom (fun _ ↦ y), ?_⟩
    ext u
    cases u
    exact hy

/-- The singleton type `PUnit.{v + 1}` is an extremal generator of `Type v`. -/
instance isExtremalGenerator_punit : IsExtremalGenerator PUnit.{v + 1} where
  extremalEpi_canonical X := (extremalEpi_type_iff_surjective _).mpr fun x ↦ by
    let f : PUnit.{v + 1} ⟶ X := TypeCat.ofHom fun _ ↦ x
    exact ⟨Sigma.ι (fun _ : (PUnit.{v + 1} ⟶ X) ↦ PUnit.{v + 1}) f PUnit.unit,
      ConcreteCategory.congr_hom (ι_canonicalCopowerArrow PUnit.{v + 1} X f) PUnit.unit⟩

/-- The singleton type `PUnit.{v + 1}` is an extremal projective generator of `Type v`. -/
instance isExtremalProjectiveGenerator_punit : IsExtremalProjectiveGenerator PUnit.{v + 1} where

/-- Every monomorphism in `Type v` is a regular monomorphism, so `Type v` satisfies `SES`. -/
instance hasSESProperty_type : HasSESProperty (Type v) where
  isRegularMono_of_mono {X Y} m _ := by
    classical
    have hm : Function.Injective m := (mono_iff_injective m).mp inferInstance
    let left : Y ⟶ ULift.{v} Bool := TypeCat.ofHom fun _ ↦ ULift.up true
    let right : Y ⟶ ULift.{v} Bool :=
      TypeCat.ofHom fun y ↦ ULift.up (decide (y ∈ Set.range m))
    have hw : m ≫ left = m ≫ right := by
      ext x
      simp [left, right]
    refine ⟨⟨RegularMono.mk (ULift.{v} Bool) left right hw ?_⟩⟩
    refine Fork.IsLimit.mk (Fork.ofι m hw)
      (fun s ↦ TypeCat.ofHom fun w ↦ by
        have hcond : ULift.up true = ULift.up (decide (s.ι w ∈ Set.range m)) :=
          ConcreteCategory.congr_hom s.condition w
        have hmem : s.ι w ∈ Set.range m := of_decide_eq_true (ULift.up.inj hcond).symm
        exact Classical.choose hmem)
      (fun s ↦ ?_)
      (fun s g hg ↦ ?_)
    · ext w
      have hcond : ULift.up true = ULift.up (decide (s.ι w ∈ Set.range m)) :=
        ConcreteCategory.congr_hom s.condition w
      have hmem : s.ι w ∈ Set.range m := of_decide_eq_true (ULift.up.inj hcond).symm
      exact Classical.choose_spec hmem
    · ext w
      apply hm
      have hcond : ULift.up true = ULift.up (decide (s.ι w ∈ Set.range m)) :=
        ConcreteCategory.congr_hom s.condition w
      have hmem : s.ι w ∈ Set.range m := of_decide_eq_true (ULift.up.inj hcond).symm
      exact (ConcreteCategory.congr_hom hg w).trans (Classical.choose_spec hmem).symm

/-- `Type v` satisfies the `ES` property (every epimorphism is extremal). -/
instance hasESProperty_type : HasESProperty (Type v) :=
  HasSESProperty.hasESProperty

/-- `Type v` is well-copowered: quotient objects of `Y : Type v` embed into equivalence relations
`Y → Y → Prop`. -/
scoped instance wellCopowered_type : WellCopowered.{v} (Type v) := by
  refine ⟨fun X ↦ ?_⟩
  let Y : Type v := unop X
  let rel : Subobject X → (Y → Y → Prop) :=
    fun S y₁ y₂ ↦ S.arrow.unop y₁ = S.arrow.unop y₂
  have hle : ∀ (A B : Subobject X),
      (∀ y₁ y₂ : Y, A.arrow.unop y₁ = A.arrow.unop y₂ → B.arrow.unop y₁ = B.arrow.unop y₂) →
      B ≤ A := by
    intro A B hAB
    have hsurj : Function.Surjective A.arrow.unop :=
      (epi_iff_surjective A.arrow.unop).mp inferInstance
    let g : unop (A : (Type v)ᵒᵖ) ⟶ unop (B : (Type v)ᵒᵖ) :=
      TypeCat.ofHom fun z ↦ B.arrow.unop (Classical.choose (hsurj z))
    have hcomm : g.op ≫ A.arrow = B.arrow := by
      apply Quiver.Hom.unop_inj
      ext y
      exact hAB _ _ (Classical.choose_spec (hsurj (A.arrow.unop y)))
    exact Subobject.le_of_comm g.op hcomm
  refine small_of_injective (f := rel) fun S₁ S₂ hrel ↦ le_antisymm ?_ ?_
  · refine hle S₂ S₁ fun y₁ y₂ h₂ ↦ ?_
    exact (congr_fun (congr_fun hrel y₁) y₂).mpr h₂
  · refine hle S₁ S₂ fun y₁ y₂ h₁ ↦ ?_
    exact (congr_fun (congr_fun hrel y₁) y₂).mp h₁

end TypeInstances

end Papers.arxiv_2609_15626
