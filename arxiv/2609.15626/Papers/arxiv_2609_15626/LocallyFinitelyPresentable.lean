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

public import PaperLib.CategoryTheory.Presentable.FinitelyGenerated
public import PaperLib.CategoryTheory.Presentable.WellCopowered
public import Papers.arxiv_2609_15626.AmalgamationCoregular
public import Papers.arxiv_2609_15626.Preliminaries

import PaperLib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# Locally Finitely Presentable Categories with the Amalgamation Property

This module formalizes the second half of Section 6 of Luca Reggio's *On implicit operations and
balanced categories* (`arXiv:2609.15626v1`): completeness and well-(co)poweredness of locally
finitely presentable (`lfp`) categories, the weak `ES` property (`WES`) and its epi-mono
isomorphism characterisation in `lfp` categories, the reduction of `SES` to monomorphisms between
finitely generated objects, and the equivalence of `WES`, `ES`, `SES`, and balancedness in `lfp`
categories satisfying the amalgamation property (`AP`). All results are proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2609_15626.isLocallyPresentable_of_isLocallyFinitelyPresentable`,
  `Papers.arxiv_2609_15626.hasLimits_of_lfp`, `Papers.arxiv_2609_15626.wellCopowered_of_lfp`,
  and `Papers.arxiv_2609_15626.wellPowered_of_lfp`: local presentability, completeness,
  well-copoweredness, and well-poweredness of locally finitely presentable categories.
* `Papers.arxiv_2609_15626.extremalImageSubobject` and
  `Papers.arxiv_2609_15626.factorThruExtremalImageSubobject`: smallest subobject through which
  a morphism factors in a complete well-powered category, together with its extremal epimorphism
  factorisation.
* `Papers.arxiv_2609_15626.HasWESProperty`, `Papers.arxiv_2609_15626.hasWESProperty_iff`,
  `Papers.arxiv_2609_15626.HasESProperty.hasWESProperty`,
  `Papers.arxiv_2609_15626.HasSESProperty.hasWESProperty`, and
  `Papers.arxiv_2609_15626.hasWESProperty_iff_isIso_of_epi_mono`: the weak `ES` property and
  its characterisation via epi-monomorphisms between finitely generated objects in `lfp`
  categories.
* `Papers.arxiv_2609_15626.isRegularMono_of_isFinitelyGenerated_dom` and
  `Papers.arxiv_2609_15626.hasSESProperty_iff_isRegularMono_finitelyGenerated`: reduction of
  `SES` in an `lfp` category to regularity of monomorphisms between finitely generated objects.
* `Papers.arxiv_2609_15626.isIso_of_forall_finitelyGenerated_factorisation`,
  `Papers.arxiv_2609_15626.hasSESProperty_of_hasWESProperty`, and
  `Papers.arxiv_2609_15626.wes_es_ses_tfae`: maximality criterion for monomorphisms out of
  finitely generated objects and equivalence of `WES`, `ES`, `SES`, and `Balanced` in `lfp`
  categories with the amalgamation property.

## Source correspondence

* Section 6, prose on `lfp` categories & Definition 6.2 (lines 515–521):
  `isLocallyPresentable_of_isLocallyFinitelyPresentable`, `hasLimits_of_lfp`,
  `wellCopowered_of_lfp`, `wellPowered_of_lfp`.
* Section 6, Definition 6.3 (`\label{d:WES}`, lines 524–529) and prose (line 535):
  `HasWESProperty`, `extremalEpi_of_epi_finitelyGenerated`, `hasWESProperty_iff`,
  `HasESProperty.hasWESProperty`, `HasSESProperty.hasWESProperty`.
* Section 6, Remark 6.4 (`\label{rm:WES-in-lfp}`, lines 531–533):
  `hasWESProperty_iff_isIso_of_epi_mono`.
* Section 6, Claim 6.8 (`\label{claim:fg-mono-reg}`, lines 594–599) and Lemma 6.7
  (`\label{l:SES-to-finitely-generated-objects}`, lines 587–602):
  `isRegularMono_of_isFinitelyGenerated_dom`,
  `hasSESProperty_iff_isRegularMono_finitelyGenerated`.
* Section 6, Claim 6.9 (lines 612–618) and Theorem 6.5 (`\label{t:WES-to-SES}`, lines 539–541
  and 606–642): `isIso_of_forall_finitelyGenerated_factorisation`,
  `hasSESProperty_of_hasWESProperty`, `wes_es_ses_tfae`.

## Formalization Notes

None.
-/

public section

universe v u

namespace Papers.arxiv_2609_15626

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory

attribute [local instance] IsExtremalGenerator.extremalEpi_canonical
/-! ### Completeness, well-(co)poweredness, and extremal image subobjects in lfp categories -/

/-- Every locally finitely presentable category is locally presentable (at `ℵ₀`). -/
theorem isLocallyPresentable_of_isLocallyFinitelyPresentable (C : Type u) [Category.{v} C]
    [IsLocallyFinitelyPresentable.{v} C] : IsLocallyPresentable.{v} C :=
  ⟨⟨Cardinal.aleph0.{v}, Cardinal.fact_isRegular_aleph0, inferInstance⟩⟩

/-- Every locally finitely presentable category is complete. -/
theorem hasLimits_of_lfp (C : Type u) [Category.{v} C] [IsLocallyFinitelyPresentable.{v} C] :
    HasLimitsOfSize.{v, v} C :=
  hasLimits_of_isLocallyFinitelyPresentable' C

/-- Every locally finitely presentable category is well-copowered. -/
theorem wellCopowered_of_lfp (C : Type u) [Category.{v} C] [IsLocallyFinitelyPresentable.{v} C] :
    WellCopowered.{v} C := by
  have : IsLocallyPresentable.{v} C := isLocallyPresentable_of_isLocallyFinitelyPresentable C
  exact wellCopowered_of_isLocallyPresentable C

/-- Every locally finitely presentable category is well-powered. -/
theorem wellPowered_of_lfp (C : Type u) [Category.{v} C] [IsLocallyFinitelyPresentable.{v} C] :
    WellPowered.{v} C := by
  have : IsLocallyPresentable.{v} C := isLocallyPresentable_of_isLocallyFinitelyPresentable C
  exact wellPowered_of_isLocallyPresentable C

section ExtremalImage

variable {C : Type u} [Category.{v} C]

/-- In a complete, well-powered category, the smallest subobject of `X` through which `f : A ⟶ X`
factors. -/
noncomputable def extremalImageSubobject [HasLimitsOfSize.{v, v} C] [WellPowered.{v} C]
    {A X : C} (f : A ⟶ X) : Subobject X :=
  Subobject.sInf.{v, v, u} { S : Subobject X | S.Factors f }

/-- Explicit infimum formula for `extremalImageSubobject`. -/
theorem extremalImageSubobject_def [HasLimitsOfSize.{v, v} C] [WellPowered.{v} C]
    {A X : C} (f : A ⟶ X) :
    extremalImageSubobject f = Subobject.sInf.{v, v, u} { S : Subobject X | S.Factors f } := by
  rfl

/-- Any morphism `f : A ⟶ X` factors through its extremal image subobject. -/
theorem extremalImageSubobject_factors [HasLimitsOfSize.{v, v} C] [WellPowered.{v} C]
    {A X : C} (f : A ⟶ X) :
    (extremalImageSubobject f).Factors f := by
  let s : Set (Subobject X) := { S : Subobject X | S.Factors f }
  have hCone : ∀ j : equivShrink.{v} (Subobject X) '' s,
      ((equivShrink.{v} (Subobject X)).symm j).Factors f := by
    rintro ⟨_, Q, hQ, rfl⟩
    simpa [Equiv.symm_apply_apply, s] using hQ
  let cone : Cone (Subobject.wideCospan.{v, v, u} s) :=
    WidePullbackShape.mkCone f
      (fun j ↦ ((equivShrink.{v} (Subobject X)).symm j).factorThru f (hCone j))
      (fun j ↦ Subobject.factorThru_arrow _ _ (hCone j))
  dsimp [extremalImageSubobject, Subobject.sInf]
  rw [Subobject.mk_factors_iff]
  refine ⟨limit.lift (Subobject.wideCospan.{v, v, u} s) cone, ?_⟩
  change limit.lift (Subobject.wideCospan.{v, v, u} s) cone ≫
    limit.π (Subobject.wideCospan.{v, v, u} s) none = f
  rw [limit.lift_π]
  rfl

/-- Canonical morphism `A ⟶ (extremalImageSubobject f : C)` factoring `f` through its extremal
image subobject. -/
noncomputable def factorThruExtremalImageSubobject [HasLimitsOfSize.{v, v} C] [WellPowered.{v} C]
    {A X : C} (f : A ⟶ X) : A ⟶ (extremalImageSubobject f : C) :=
  (extremalImageSubobject f).factorThru f (extremalImageSubobject_factors f)

/-- Explicit definition of `factorThruExtremalImageSubobject`. -/
theorem factorThruExtremalImageSubobject_def [HasLimitsOfSize.{v, v} C] [WellPowered.{v} C]
    {A X : C} (f : A ⟶ X) :
    factorThruExtremalImageSubobject f =
      (extremalImageSubobject f).factorThru f (extremalImageSubobject_factors f) := by
  rfl

/-- Factorisation identity
`factorThruExtremalImageSubobject f ≫ (extremalImageSubobject f).arrow = f`. -/
@[reassoc (attr := simp)]
theorem factorThruExtremalImageSubobject_arrow [HasLimitsOfSize.{v, v} C] [WellPowered.{v} C]
    {A X : C} (f : A ⟶ X) :
    factorThruExtremalImageSubobject f ≫ (extremalImageSubobject f).arrow = f :=
  (extremalImageSubobject f).factorThru_arrow f (extremalImageSubobject_factors f)

/-- `extremalImageSubobject f` is less than or equal to every subobject through which `f`
factors. -/
theorem extremalImageSubobject_le_of_factors [HasLimitsOfSize.{v, v} C] [WellPowered.{v} C]
    {A X : C} (f : A ⟶ X) {S : Subobject X} (hS : S.Factors f) :
    extremalImageSubobject f ≤ S :=
  Subobject.sInf_le.{v, v, u} { T : Subobject X | T.Factors f } S hS

/-- The factorisation morphism `factorThruExtremalImageSubobject f` is an extremal epimorphism. -/
theorem extremalEpi_factorThruExtremalImageSubobject [HasLimitsOfSize.{v, v} C]
    [WellPowered.{v} C] {A X : C} (f : A ⟶ X) :
    ExtremalEpi (factorThruExtremalImageSubobject f) := by
  have : HasFiniteLimits C := hasFiniteLimits_of_hasLimitsOfSize C
  let P₀ : Subobject X := extremalImageSubobject f
  refine ExtremalEpi.mk_of_hasEqualizers (factorThruExtremalImageSubobject f) fun {Z} p i hpi _ ↦
    ?_
  have hT_factors : (Subobject.mk (i ≫ P₀.arrow)).Factors f := by
    rw [Subobject.mk_factors_iff]
    exact ⟨p, by simp [P₀, ← Category.assoc, hpi]⟩
  have hle₁ : P₀ ≤ Subobject.mk (i ≫ P₀.arrow) :=
    extremalImageSubobject_le_of_factors f hT_factors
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

/-- Postcomposing an extremal epimorphism with an isomorphism yields an extremal epimorphism. -/
theorem extremalEpi_comp_isIso {X Y Z : C} (p : X ⟶ Y) (i : Y ⟶ Z) [ExtremalEpi p] [IsIso i] :
    ExtremalEpi (p ≫ i) := by
  refine
    { toEpi := epi_comp p i
      isIso := fun {W} q m hqm _ ↦ ?_ }
  have hfac : q ≫ (m ≫ inv i) = p := by
    rw [← Category.assoc, hqm, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have : Mono (m ≫ inv i) := mono_comp m (inv i)
  have : IsIso (m ≫ inv i) := ExtremalEpi.isIso p q (m ≫ inv i) hfac
  have hm_eq : m = (m ≫ inv i) ≫ i := by simp
  rw [hm_eq]
  infer_instance

end ExtremalImage

/-! ### The weak ES property (`WES`) and its characterisation in lfp categories -/

/-- A category `C` satisfies the *weak ES property* (`WES`) if every epimorphism between finitely
generated objects of `C` is an extremal epimorphism. -/
class HasWESProperty (C : Type u) [Category.{v} C] : Prop where
  /-- Every epimorphism between finitely generated objects is an extremal epimorphism. -/
  extremalEpi_of_epi_finitelyGenerated :
    ∀ ⦃X Y : C⦄ [IsFinitelyGenerated.{v} X] [IsFinitelyGenerated.{v} Y] (e : X ⟶ Y) [Epi e],
      ExtremalEpi e

section WESProperties

variable {C : Type u} [Category.{v} C]

/-- In a category with `HasWESProperty`, every epimorphism between finitely generated objects is
an extremal epimorphism. -/
theorem extremalEpi_of_epi_finitelyGenerated [HasWESProperty C] {X Y : C}
    [IsFinitelyGenerated.{v} X] [IsFinitelyGenerated.{v} Y] (e : X ⟶ Y) [Epi e] :
    ExtremalEpi e :=
  HasWESProperty.extremalEpi_of_epi_finitelyGenerated e

/-- Unfolding equivalence for `HasWESProperty`. -/
theorem hasWESProperty_iff (C : Type u) [Category.{v} C] :
    HasWESProperty C ↔
      ∀ ⦃X Y : C⦄ [IsFinitelyGenerated.{v} X] [IsFinitelyGenerated.{v} Y] (e : X ⟶ Y) [Epi e],
        ExtremalEpi e :=
  ⟨fun h ↦ h.extremalEpi_of_epi_finitelyGenerated, fun h ↦ ⟨h⟩⟩

/-- Every category satisfying `ES` satisfies `WES`. -/
theorem HasESProperty.hasWESProperty [HasESProperty C] : HasWESProperty C where
  extremalEpi_of_epi_finitelyGenerated {_ _} _ _ e _ := extremalEpi_of_epi e

/-- Every category satisfying `SES` satisfies `WES`. -/
theorem HasSESProperty.hasWESProperty [HasSESProperty C] : HasWESProperty C :=
  (HasSESProperty.hasESProperty (C := C)).hasWESProperty

/-- In a locally finitely presentable category, `WES` holds if and only if every morphism between
finitely generated objects that is both an epimorphism and a monomorphism is an isomorphism. -/
theorem hasWESProperty_iff_isIso_of_epi_mono (C : Type u) [Category.{v} C]
    [IsLocallyFinitelyPresentable.{v} C] :
    HasWESProperty C ↔
      ∀ ⦃X Y : C⦄ [IsFinitelyGenerated.{v} X] [IsFinitelyGenerated.{v} Y] (f : X ⟶ Y)
        [Epi f] [Mono f], IsIso f := by
  refine ⟨fun h X Y _ _ f _ _ ↦ ?_, fun h ↦ ⟨fun {X Y} _ _ e _ ↦ ?_⟩⟩
  · have : ExtremalEpi f := h.extremalEpi_of_epi_finitelyGenerated f
    exact ExtremalEpi.isIso f (𝟙 X) f (Category.id_comp f)
  · have : HasLimitsOfSize.{v, v} C := hasLimits_of_lfp C
    have : WellPowered.{v} C := wellPowered_of_lfp C
    let S₀ : Subobject Y := extremalImageSubobject e
    let p : X ⟶ (S₀ : C) := factorThruExtremalImageSubobject e
    have hp : ExtremalEpi p := extremalEpi_factorThruExtremalImageSubobject e
    have hfac : p ≫ S₀.arrow = e := factorThruExtremalImageSubobject_arrow e
    have : IsFinitelyGenerated.{v} (S₀ : C) := isFinitelyGenerated_of_extremalEpi p
    have : Epi S₀.arrow := epi_of_epi_fac hfac
    have : IsIso S₀.arrow := h S₀.arrow
    rw [← hfac]
    exact extremalEpi_comp_isIso p S₀.arrow

end WESProperties

/-! ### Reduction of `SES` to finitely generated objects and proof of `WES ⇒ SES` -/

section SESReductionAndMainTheorem

variable {C : Type u} [Category.{v} C]

/-- If every monomorphism between finitely generated objects in a locally finitely presentable
category `C` is regular, then every monomorphism in `C` with finitely generated domain is
regular. -/
theorem isRegularMono_of_isFinitelyGenerated_dom [IsLocallyFinitelyPresentable.{v} C]
    (hfg : ∀ ⦃A B : C⦄ [IsFinitelyGenerated.{v} A] [IsFinitelyGenerated.{v} B]
      (m : A ⟶ B) [Mono m], IsRegularMono m)
    ⦃W X : C⦄ [IsFinitelyGenerated.{v} W] (m : W ⟶ X) [Mono m] :
    IsRegularMono m := by
  have : WellPowered.{v} C := wellPowered_of_lfp C
  let I := { S : Subobject X // IsFinitelyGenerated.{v} (S : C) }
  have : Small.{v} I := inferInstance
  let J : Type v := Shrink.{v} I
  let eI : J ≃ I := (equivShrink.{v} I).symm
  let _ : Preorder J := Preorder.lift eI
  let eIso : J ≃o I := { toEquiv := eI, map_rel_iff' := Iff.rfl }
  have : IsFiltered J := IsFiltered.of_equivalence eIso.equivalence.symm
  let F : J ⥤ I := eIso.equivalence.functor
  let D : J ⥤ C := F ⋙ finitelyGeneratedSubobjectDiagram X
  let c : Cocone D := Cocone.whisker F (finitelyGeneratedSubobjectCocone X)
  have hc : IsColimit c :=
    (Functor.Final.isColimitWhiskerEquiv F (finitelyGeneratedSubobjectCocone X)).2
      (isColimitFinitelyGeneratedSubobjectCocone X)
  have hD_reg : ∀ {i j : J} (f : i ⟶ j), IsRegularMono (D.map f) := by
    intro i j f
    have : IsFinitelyGenerated.{v} (D.obj i) := (eI i).2
    have : IsFinitelyGenerated.{v} (D.obj j) := (eI j).2
    let Si : Subobject X := (eI i).1
    let Sj : Subobject X := (eI j).1
    have hfac_map : Subobject.ofLE Si Sj (leOfHom (F.map f)) ≫ Sj.arrow = Si.arrow :=
      Subobject.ofLE_arrow (leOfHom (F.map f))
    have : Mono (D.map f) := by
      change Mono (Subobject.ofLE Si Sj (leOfHom (F.map f)))
      exact mono_of_mono_fac hfac_map
    exact hfg (D.map f)
  have hW_fg : IsFinitelyGenerated.{v} (Subobject.mk m : C) :=
    isFinitelyGenerated_of_iso (Subobject.underlyingIso m).symm
  let s₀ : I := ⟨Subobject.mk m, hW_fg⟩
  let j₀ : J := equivShrink.{v} I s₀
  have hreg_j₀ : IsRegularMono (c.ι.app j₀) := isRegularMono_iota_of_isColimit D hc j₀
  have heq_sub : Subobject.mk (eI j₀).1.arrow = Subobject.mk m := by
    rw [Subobject.mk_arrow]
    exact congr_arg Subtype.val (Equiv.symm_apply_apply (equivShrink.{v} I) s₀)
  let iso : ((eI j₀).1 : C) ≅ W := Subobject.isoOfMkEqMk (eI j₀).1.arrow m heq_sub
  have hiso_comp : iso.hom ≫ m = (eI j₀).1.arrow := Subobject.ofMkLEMk_comp heq_sub.le
  let arrowIso : Arrow.mk (c.ι.app j₀) ≅ Arrow.mk m :=
    Arrow.isoMk iso (Iso.refl X) (by
      change iso.hom ≫ m = (eI j₀).1.arrow ≫ 𝟙 X
      rw [Category.comp_id, hiso_comp])
  exact isRegularMono_of_regularMono
    (RegularMono.ofArrowIso arrowIso (IsRegularMono.getStruct (c.ι.app j₀)))

/-- In a locally finitely presentable category `C`, `SES` holds if and only if every monomorphism
between finitely generated objects of `C` is a regular monomorphism. -/
theorem hasSESProperty_iff_isRegularMono_finitelyGenerated (C : Type u) [Category.{v} C]
    [IsLocallyFinitelyPresentable.{v} C] :
    HasSESProperty C ↔
      ∀ ⦃A B : C⦄ [IsFinitelyGenerated.{v} A] [IsFinitelyGenerated.{v} B]
        (m : A ⟶ B) [Mono m], IsRegularMono m := by
  refine ⟨fun h _ _ _ _ m _ ↦ @isRegularMono_of_mono C _ h _ _ m _,
    fun hfg ↦ ⟨fun {X Y} f hfMono ↦ ?_⟩⟩
  have : Mono f := hfMono
  have : WellPowered.{v} C := wellPowered_of_lfp C
  let I := { S : Subobject X // IsFinitelyGenerated.{v} (S : C) }
  have : Small.{v} I := inferInstance
  let J : Type v := Shrink.{v} I
  let eI : J ≃ I := (equivShrink.{v} I).symm
  let _ : Preorder J := Preorder.lift eI
  let eIso : J ≃o I := { toEquiv := eI, map_rel_iff' := Iff.rfl }
  have : IsFiltered J := IsFiltered.of_equivalence eIso.equivalence.symm
  let F : J ⥤ I := eIso.equivalence.functor
  let D : J ⥤ C := F ⋙ finitelyGeneratedSubobjectDiagram X
  let c : Cocone D := Cocone.whisker F (finitelyGeneratedSubobjectCocone X)
  have hc : IsColimit c :=
    (Functor.Final.isColimitWhiskerEquiv F (finitelyGeneratedSubobjectCocone X)).2
      (isColimitFinitelyGeneratedSubobjectCocone X)
  let s : Cocone D :=
    { pt := Y
      ι :=
        { app j := (eI j).1.arrow ≫ f
          naturality j₁ j₂ u := by
            change Subobject.ofLE (eI j₁).1 (eI j₂).1 (leOfHom (F.map u)) ≫
              ((eI j₂).1.arrow ≫ f) = ((eI j₁).1.arrow ≫ f) ≫ 𝟙 Y
            rw [Category.comp_id, ← Category.assoc, Subobject.ofLE_arrow] } }
  have hs_reg : ∀ j : J, IsRegularMono (s.ι.app j) := by
    intro j
    have : IsFinitelyGenerated.{v} (D.obj j) := (eI j).2
    have : Mono (s.ι.app j) := mono_comp (eI j).1.arrow f
    exact isRegularMono_of_isFinitelyGenerated_dom hfg (s.ι.app j)
  have hdesc_reg : IsRegularMono (hc.desc s) := isRegularMono_desc_of_isColimit D hc s
  have hdesc_eq : hc.desc s = f := (hc.uniq s f fun _ ↦ rfl).symm
  rwa [hdesc_eq] at hdesc_reg

/-- In a locally finitely presentable category `C`, if `s : A ⟶ C_mid` is a monomorphism with `A`
finitely generated such that in every factorisation `s = n ≫ k` through a monomorphism
`k : D ⟶ C_mid` with `D` finitely generated the first factor `n` is an isomorphism, then `s` is
an isomorphism. -/
theorem isIso_of_forall_finitelyGenerated_factorisation [IsLocallyFinitelyPresentable.{v} C]
    {A C_mid : C} [IsFinitelyGenerated.{v} A] (s : A ⟶ C_mid) [Mono s]
    (hmax : ∀ ⦃D : C⦄ [IsFinitelyGenerated.{v} D] (n : A ⟶ D) (k : D ⟶ C_mid) [Mono k],
      n ≫ k = s → IsIso n) :
    IsIso s := by
  let S_s : Subobject C_mid := Subobject.mk s
  have hS_fg : IsFinitelyGenerated.{v} (S_s : C) :=
    isFinitelyGenerated_of_iso (Subobject.underlyingIso s).symm
  let p_s : { S : Subobject C_mid // IsFinitelyGenerated.{v} (S : C) } := ⟨S_s, hS_fg⟩
  have hmaximal : ∀ q : { S : Subobject C_mid // IsFinitelyGenerated.{v} (S : C) },
      S_s ≤ q.1 → q.1 = S_s := by
    intro q hle
    have : IsFinitelyGenerated.{v} (q.1 : C) := q.2
    let n : A ⟶ (q.1 : C) := (Subobject.underlyingIso s).inv ≫ Subobject.ofLE S_s q.1 hle
    have hn_fac : n ≫ q.1.arrow = s := by
      dsimp [n, S_s]
      rw [Category.assoc, Subobject.ofLE_arrow, Subobject.underlyingIso_arrow]
    have : IsIso n := hmax n q.1.arrow hn_fac
    have hofLE_iso : IsIso (Subobject.ofLE S_s q.1 hle) := by
      have heq : Subobject.ofLE S_s q.1 hle = (Subobject.underlyingIso s).hom ≫ n := by
        simp [n]
      rw [heq]
      infer_instance
    have hge : q.1 ≤ S_s :=
      Subobject.le_of_comm (inv (Subobject.ofLE S_s q.1 hle)) (by simp)
    exact le_antisymm hge hle
  have htop : ∀ q : { S : Subobject C_mid // IsFinitelyGenerated.{v} (S : C) }, q.1 ≤ S_s := by
    intro q
    let r := IsFiltered.max p_s q
    have hr_ge_s : S_s ≤ r.1 := leOfHom (IsFiltered.leftToMax p_s q)
    have hr_ge_q : q.1 ≤ r.1 := leOfHom (IsFiltered.rightToMax p_s q)
    have hr_eq : r.1 = S_s := hmaximal r hr_ge_s
    exact hr_eq ▸ hr_ge_q
  let hc := isColimitFinitelyGeneratedSubobjectCocone C_mid
  let t : Cocone (finitelyGeneratedSubobjectDiagram C_mid) :=
    { pt := A
      ι :=
        { app q := Subobject.ofLE q.1 S_s (htop q) ≫ (Subobject.underlyingIso s).hom
          naturality q₁ q₂ u := by
            change Subobject.ofLE q₁.1 q₂.1 (leOfHom u) ≫
              (Subobject.ofLE q₂.1 S_s (htop q₂) ≫ (Subobject.underlyingIso s).hom) =
              (Subobject.ofLE q₁.1 S_s (htop q₁) ≫ (Subobject.underlyingIso s).hom) ≫ 𝟙 A
            rw [Category.comp_id, ← Category.assoc]
            congr 1
            exact (cancel_mono S_s.arrow).mp (by simp) } }
  let invS : C_mid ⟶ A := hc.desc t
  have hinv_s : invS ≫ s = 𝟙 C_mid := by
    refine hc.hom_ext fun q ↦ ?_
    have hfac_q : q.1.arrow ≫ invS = t.ι.app q := hc.fac t q
    change q.1.arrow ≫ (invS ≫ s) = q.1.arrow ≫ 𝟙 C_mid
    rw [← Category.assoc, hfac_q, Category.comp_id]
    dsimp [t, S_s]
    rw [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk, Subobject.ofLE_arrow]
  have hs_inv : s ≫ invS = 𝟙 A := by
    rw [← cancel_mono s, Category.assoc, hinv_s, Category.comp_id, Category.id_comp]
  exact ⟨⟨invS, hs_inv, hinv_s⟩⟩

/-- In any locally finitely presentable category satisfying the amalgamation property, the weak
`ES` property implies the strong `ES` property (`WES ⇒ SES`). -/
theorem hasSESProperty_of_hasWESProperty [IsLocallyFinitelyPresentable.{v} C]
    [HasAmalgamationProperty C] [HasWESProperty C] :
    HasSESProperty C := by
  let _ : Fact Cardinal.aleph0.{v}.IsRegular := Cardinal.fact_isRegular_aleph0
  have : HasLimitsOfSize.{v, v} C := hasLimits_of_lfp C
  have : HasFiniteLimits C := hasFiniteLimits_of_hasLimitsOfSize C
  have : HasColimitsOfSize.{v, v} C := inferInstance
  have : HasFiniteColimits C := hasFiniteColimits_of_hasColimitsOfSize C
  rw [hasSESProperty_iff_isRegularMono_finitelyGenerated C]
  intro A B _ _ f _
  obtain ⟨C_mid, s, e, hs_epi, he_reg, hfac⟩ := exists_epi_isRegularMono_factorisation f
  have hs_mono : Mono s := mono_of_mono_fac hfac
  have hs_iso : IsIso s := by
    refine isIso_of_forall_finitelyGenerated_factorisation s fun {D} _ n k _ hnk ↦ ?_
    have hn_mono : Mono n := mono_of_mono_fac hnk
    have hnk_epi : Epi (n ≫ k) := hnk ▸ hs_epi
    have hn_epi : Epi n := epi_of_epi_comp_mono_of_amalgamation n k
    exact (hasWESProperty_iff_isIso_of_epi_mono C).mp inferInstance n
  let arrowIso : Arrow.mk e ≅ Arrow.mk f :=
    Arrow.isoMk (asIso s).symm (Iso.refl B) (by simp [← hfac])
  exact isRegularMono_of_regularMono
    (RegularMono.ofArrowIso arrowIso (IsRegularMono.getStruct e))

/-- In any locally finitely presentable category `C` satisfying the amalgamation property, the
following are equivalent:
1. `C` has the weak `ES` property (`WES`);
2. `C` has the `ES` property;
3. `C` has the strong `ES` property (`SES`);
4. `C` is balanced. -/
theorem wes_es_ses_tfae (C : Type u) [Category.{v} C] [IsLocallyFinitelyPresentable.{v} C]
    [HasAmalgamationProperty C] :
    List.TFAE [HasWESProperty C, HasESProperty C, HasSESProperty C, Balanced C] := by
  tfae_have 1 → 3 := fun _ ↦ hasSESProperty_of_hasWESProperty
  tfae_have 3 → 2 := fun _ ↦ HasSESProperty.hasESProperty
  tfae_have 2 → 1 := fun _ ↦ HasESProperty.hasWESProperty
  tfae_have 2 ↔ 4 := hasESProperty_iff_balanced C
  tfae_finish

end SESReductionAndMainTheorem

end Papers.arxiv_2609_15626
