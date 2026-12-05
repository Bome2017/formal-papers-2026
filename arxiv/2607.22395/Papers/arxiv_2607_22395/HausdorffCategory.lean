module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili, "Effective codescent
   morphisms of Hausdorff topological spaces", arXiv:2607.22395,
   https://arxiv.org/abs/2607.22395. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Papers.arxiv_2607_22395.Codescent
public import Papers.arxiv_2607_22395.Pushouts

import Mathlib.Topology.Category.TopCat.EpiMono

/-!
# The Category of Hausdorff Spaces, Reflection, and Effective Codescent

Constructs the bundled category `HausCat` of Hausdorff (`T₂`) topological spaces as a full
reflective subcategory of `TopCat` via the largest Hausdorff quotient `T2Quotient`, characterizes
monomorphisms, epimorphisms, regular monomorphisms, and pushouts in `HausCat`, and proves under
standard Lean axioms that every codescent morphism of Hausdorff topological spaces is an effective
codescent morphism.

## Main declarations

- `Papers.arxiv_2607_22395.HausCat`: bundled category of Hausdorff (`T2Space`) topological
  spaces induced from `TopCat`, with concrete-category coercions, `HausCat.of`, `HausCat.ofHom`,
  `HausCat.isoOfHomeo`, `HausCat.homeoOfIso`, `HausCat.isIso_iff_isHomeomorph`, and
  `HausCat.isIso_of_bijective_isEmbedding`.
- `Papers.arxiv_2607_22395.hausToTop`, `Papers.arxiv_2607_22395.topToHaus`,
  `Papers.arxiv_2607_22395.hausReflectionUnit`, `Papers.arxiv_2607_22395.hausReflectionCounit`,
  `Papers.arxiv_2607_22395.hausReflectorAdj`,
  `Papers.arxiv_2607_22395.isIso_hausReflectionUnit_iff_t2Space`: fully faithful inclusion
  `HausCat ⥤ TopCat`, left-adjoint Hausdorff reflector `TopCat ⥤ HausCat` built via `T2Quotient`,
  surjective reflection unit, counit, reflective subcategory instance, creation of limits, and
  completeness/cocompleteness of `HausCat`.
- `Papers.arxiv_2607_22395.isPushout_hausCat_of_isPushout_topCat`,
  `Papers.arxiv_2607_22395.isPushout_topToHaus_of_isPushout_topCat`,
  `Papers.arxiv_2607_22395.isPushout_of_isPushout_hausToTop`,
  `Papers.arxiv_2607_22395.isPushout_hausCat_of_t2Space_topCat`,
  `Papers.arxiv_2607_22395.eq_inl_or_eq_inr_of_isPushout_hausCat`,
  `Papers.arxiv_2607_22395.pushout_inl_or_inr_hausCat`: construction of pushouts in `HausCat`
  from pushouts in `TopCat` followed by the Hausdorff reflection unit, reflection of `TopCat`
  pushouts with Hausdorff apex, and joint surjectivity of pushout legs in `HausCat`.
- `Papers.arxiv_2607_22395.HausCat.mono_iff_injective`,
  `Papers.arxiv_2607_22395.HausCat.epi_iff_denseRange`,
  `Papers.arxiv_2607_22395.HausCat.isRegularMono_iff_isClosedEmbedding`: characterizations of
  monomorphisms as injective continuous maps, epimorphisms as continuous maps with dense range,
  and regular monomorphisms as closed embeddings in `HausCat`.
- `Papers.arxiv_2607_22395.HausCat.isEffectiveCodescent_of_isCodescent`,
  `Papers.arxiv_2607_22395.HausCat.isEffectiveCodescent_iff_isCodescent`,
  `Papers.arxiv_2607_22395.HausCat.isEffectiveCodescent_iff_isUniversalRegularMono`: every
  codescent morphism in `HausCat` is effective, and effective codescent morphisms in `HausCat`
  coincide with codescent morphisms and with universal regular monomorphisms.

## Source correspondence

- `Hausdorff_spaces.tex` (`arXiv:2607.22395`), Section 1
  (line 68): identification of regular monomorphisms in `HausCat` with closed embeddings
  (`HausCat.isRegularMono_iff_isClosedEmbedding`).
- `Hausdorff_spaces.tex` (`arXiv:2607.22395`), Section 2,
  Theorem 2.1 (lines 80–85): `HausCat.isEffectiveCodescent_of_isCodescent`,
  `HausCat.isEffectiveCodescent_iff_isCodescent`, and
  `HausCat.isEffectiveCodescent_iff_isUniversalRegularMono`.
- `Hausdorff_spaces.tex` (`arXiv:2607.22395`), Section 2,
  Diagram (2.2) and Hausdorff reflection (lines 152–161): `hausToTop`, `topToHaus`,
  `hausReflectionUnit`, `hausReflectorAdj`, `isPushout_hausCat_of_isPushout_topCat`,
  `isPushout_hausCat_of_t2Space_topCat`, and `eq_inl_or_eq_inr_of_isPushout_hausCat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_22395

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Topology

universe w v u

/-! ### 1. The category `HausCat` of Hausdorff topological spaces -/

/-- Bundled Hausdorff (`T₂`) topological spaces, forming a full subcategory of `TopCat`. -/
structure HausCat : Type (u + 1) where
  /-- The underlying object in `TopCat.{u}`. -/
  toTop : TopCat.{u}
  /-- The underlying topological space is Hausdorff (`T2Space`). -/
  [isHausdorff : T2Space toTop]

namespace HausCat

attribute [instance] isHausdorff

instance : CoeSort HausCat.{u} (Type u) :=
  ⟨fun X ↦ X.toTop⟩

instance (X : HausCat.{u}) : T2Space X :=
  X.isHausdorff

instance : Category.{u, u + 1} HausCat.{u} :=
  inferInstanceAs <| Category (InducedCategory TopCat.{u} toTop)

instance : ConcreteCategory.{u} HausCat.{u} (C(·, ·)) :=
  inferInstanceAs <| ConcreteCategory (InducedCategory TopCat.{u} toTop) _

instance : HasForget₂ HausCat.{u} TopCat.{u} :=
  inferInstanceAs <| HasForget₂ (InducedCategory TopCat.{u} toTop) _

instance : Inhabited HausCat.{u} :=
  ⟨⟨TopCat.of PEmpty.{u + 1}⟩⟩

/-- Bundle a Hausdorff topological space `X` as an object of `HausCat`. -/
abbrev of (X : Type u) [TopologicalSpace X] [T2Space X] : HausCat.{u} :=
  ⟨TopCat.of X⟩

/-- Coercing `HausCat.of X` back to `Type u` recovers `X`. -/
theorem coe_of (X : Type u) [TopologicalSpace X] [T2Space X] :
    (of X : Type u) = X :=
  rfl

/-- Rebundling the underlying `TopCat` carrier of `X : HausCat` recovers `X`. -/
theorem of_toTop (X : HausCat.{u}) : of X = X :=
  rfl

/-- View a continuous map between Hausdorff spaces as a morphism in `HausCat`. -/
abbrev ofHom {X Y : Type u} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] (f : C(X, Y)) : of X ⟶ of Y :=
  ConcreteCategory.ofHom f

/-- The identity morphism in `HausCat` coerces to `id`. -/
@[simp, grind =]
theorem coe_id (X : HausCat.{u}) : (𝟙 X : X → X) = id :=
  rfl

/-- Composition of morphisms in `HausCat` coerces to function composition. -/
@[simp, grind =]
theorem coe_comp {X Y Z : HausCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : X → Z) = g ∘ f :=
  rfl

/-- Extracting the underlying `ContinuousMap` from `ofHom f` recovers `f`. -/
@[simp, grind =]
theorem hom_ofHom {X Y : Type u} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] (f : C(X, Y)) :
    ConcreteCategory.hom (ofHom f) = f :=
  rfl

/-- Pointwise evaluation of `HausCat.ofHom f`. -/
@[simp, grind =]
theorem ofHom_apply {X Y : Type u} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] (f : C(X, Y)) (x : X) :
    ofHom f x = f x :=
  rfl

/-- `HausCat.ofHom` sends `ContinuousMap.id` to the categorical identity. -/
@[simp, grind =]
theorem ofHom_id (X : Type u) [TopologicalSpace X] [T2Space X] :
    ofHom (ContinuousMap.id X) = 𝟙 (of X) :=
  rfl

/-- `HausCat.ofHom` sends composition of continuous maps to categorical composition. -/
@[simp, grind =]
theorem ofHom_comp {X Y Z : Type u} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
    (f : C(X, Y)) (g : C(Y, Z)) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g :=
  rfl

/-- Two morphisms in `HausCat` are equal whenever they agree pointwise. -/
@[ext]
theorem hom_ext {X Y : HausCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext f g h

/-- Underlying map of any morphism in `HausCat` is continuous. -/
@[continuity, fun_prop]
theorem continuous {X Y : HausCat.{u}} (f : X ⟶ Y) : Continuous f :=
  f.hom.hom.continuous

/-- Construct an isomorphism in `HausCat` from a homeomorphism. -/
@[simps!]
def isoOfHomeo {X Y : HausCat.{u}} (e : X ≃ₜ Y) : X ≅ Y :=
  InducedCategory.isoMk (TopCat.isoOfHomeo e)

/-- Construct a homeomorphism from an isomorphism in `HausCat`. -/
@[simps!]
def homeoOfIso {X Y : HausCat.{u}} (e : X ≅ Y) : X ≃ₜ Y :=
  TopCat.homeoOfIso ((inducedFunctor toTop).mapIso e)

/-- Converting a homeomorphism to an isomorphism in `HausCat` and back is the identity. -/
@[simp, grind =]
theorem homeoOfIso_isoOfHomeo {X Y : HausCat.{u}} (e : X ≃ₜ Y) :
    homeoOfIso (isoOfHomeo e) = e := by
  ext x
  rfl

/-- Converting an isomorphism in `HausCat` to a homeomorphism and back is the identity. -/
@[simp, grind =]
theorem isoOfHomeo_homeoOfIso {X Y : HausCat.{u}} (e : X ≅ Y) :
    isoOfHomeo (homeoOfIso e) = e := by
  ext x
  rfl

/-- Equivalence between categorical isomorphisms in `HausCat` and homeomorphisms. -/
@[simps]
def isoEquivHomeo {X Y : HausCat.{u}} : (X ≅ Y) ≃ (X ≃ₜ Y) where
  toFun := homeoOfIso
  invFun := isoOfHomeo
  left_inv := isoOfHomeo_homeoOfIso
  right_inv := homeoOfIso_isoOfHomeo

/-- A morphism in `HausCat` is an isomorphism if and only if its underlying map is a
homeomorphism. -/
theorem isIso_iff_isHomeomorph {X Y : HausCat.{u}} (f : X ⟶ Y) :
    IsIso f ↔ IsHomeomorph f := by
  refine ⟨fun _ ↦ (homeoOfIso (asIso f)).isHomeomorph, fun hf ↦ ?_⟩
  have : IsIso ((inducedFunctor toTop).map f) :=
    (TopCat.isIso_iff_isHomeomorph f.hom).mpr hf
  exact (fullyFaithfulInducedFunctor toTop).isIso_of_isIso_map f

/-- Any surjective topological embedding in `HausCat` is an isomorphism. -/
theorem isIso_of_bijective_isEmbedding {X Y : HausCat.{u}} (f : X ⟶ Y)
    (hemb : IsEmbedding f) (hsurj : Function.Surjective f) :
    IsIso f := by
  let e : X ≃ₜ Y :=
    (Equiv.ofBijective f ⟨hemb.injective, hsurj⟩).toHomeomorphOfIsInducing hemb.isInducing
  have hf : (isoOfHomeo e).hom = f := by
    ext x
    rfl
  rw [← hf]
  infer_instance

end HausCat

/-! ### 2. Reflective inclusion `hausToTop` and reflector `topToHaus` -/

/-- The fully faithful inclusion functor `HausCat ⥤ TopCat`. -/
def hausToTop : HausCat.{u} ⥤ TopCat.{u} :=
  inducedFunctor HausCat.toTop

/-- Definitional unfolding of `hausToTop`. -/
theorem hausToTop_def : hausToTop.{u} = inducedFunctor HausCat.toTop :=
  rfl

/-- `hausToTop` sends `X : HausCat` to `X.toTop`. -/
theorem hausToTop_obj (X : HausCat.{u}) : hausToTop.obj X = X.toTop :=
  rfl

/-- `hausToTop` sends a morphism `f : X ⟶ Y` in `HausCat` to `f.hom` in `TopCat`. -/
@[simp, grind =]
theorem hausToTop_map {X Y : HausCat.{u}} (f : X ⟶ Y) : hausToTop.map f = f.hom :=
  rfl

/-- Full faithfulness witness for `hausToTop : HausCat ⥤ TopCat`. -/
def fullyFaithfulHausToTop : hausToTop.{u}.FullyFaithful :=
  fullyFaithfulInducedFunctor HausCat.toTop

instance : hausToTop.{u}.Full :=
  fullyFaithfulHausToTop.full

instance : hausToTop.{u}.Faithful :=
  fullyFaithfulHausToTop.faithful

instance (X : HausCat.{u}) : T2Space (hausToTop.obj X) :=
  X.isHausdorff

/-- The Hausdorff reflection functor `TopCat ⥤ HausCat` sending a topological space `X` to its
largest Hausdorff quotient `T2Quotient X`. -/
def topToHaus : TopCat.{u} ⥤ HausCat.{u} where
  obj X := HausCat.of (T2Quotient X)
  map {X Y} f := HausCat.ofHom
    ⟨T2Quotient.lift ((T2Quotient.continuous_mk Y).comp f.hom.continuous),
      T2Quotient.continuous_lift _⟩
  map_id X := by
    ext q
    induction q using T2Quotient.inductionOn with
    | h x => exact T2Quotient.lift_mk ((T2Quotient.continuous_mk X).comp continuous_id) x
  map_comp {X Y Z} f g := by
    ext q
    induction q using T2Quotient.inductionOn with
    | h x =>
      have h₁ := T2Quotient.lift_mk ((T2Quotient.continuous_mk Z).comp (f ≫ g).hom.continuous) x
      have h₂ := T2Quotient.lift_mk ((T2Quotient.continuous_mk Y).comp f.hom.continuous) x
      have h₃ := T2Quotient.lift_mk ((T2Quotient.continuous_mk Z).comp g.hom.continuous) (f x)
      exact h₁.trans (h₃.symm.trans (congrArg _ h₂.symm))

/-- Carrier of `topToHaus.obj X` is `T2Quotient X`. -/
theorem topToHaus_obj_coe (X : TopCat.{u}) :
    (topToHaus.obj X : Type u) = T2Quotient X :=
  rfl

/-- Action of `topToHaus.map f` on quotient classes `T2Quotient.mk x`. -/
@[simp, grind =]
theorem topToHaus_map_mk {X Y : TopCat.{u}} (f : X ⟶ Y) (x : X) :
    topToHaus.map f (T2Quotient.mk x) = T2Quotient.mk (f x) :=
  T2Quotient.lift_mk ((T2Quotient.continuous_mk Y).comp f.hom.continuous) x

/-- The canonical Hausdorff reflection unit map `X ⟶ hausToTop.obj (topToHaus.obj X)` given by
`T2Quotient.mk`. -/
def hausReflectionUnit (X : TopCat.{u}) : X ⟶ hausToTop.obj (topToHaus.obj X) :=
  TopCat.ofHom ⟨T2Quotient.mk, T2Quotient.continuous_mk X⟩

/-- Definitional unfolding of `hausReflectionUnit`. -/
theorem hausReflectionUnit_def (X : TopCat.{u}) :
    hausReflectionUnit X = TopCat.ofHom ⟨T2Quotient.mk, T2Quotient.continuous_mk X⟩ :=
  rfl

/-- Pointwise evaluation of `hausReflectionUnit X` is `T2Quotient.mk`. -/
@[simp, grind =]
theorem hausReflectionUnit_apply (X : TopCat.{u}) (x : X) :
    hausReflectionUnit X x = T2Quotient.mk x :=
  rfl

/-- The Hausdorff reflection unit `hausReflectionUnit X` is surjective for every `X : TopCat`. -/
theorem surjective_hausReflectionUnit (X : TopCat.{u}) :
    Function.Surjective (hausReflectionUnit X) :=
  T2Quotient.surjective_mk X

/-- Every Hausdorff reflection unit `hausReflectionUnit X` is an epimorphism in `TopCat`. -/
instance epi_hausReflectionUnit (X : TopCat.{u}) : Epi (hausReflectionUnit X) :=
  (TopCat.epi_iff_surjective (hausReflectionUnit X)).mpr (surjective_hausReflectionUnit X)

/-- Naturality of `hausReflectionUnit` with respect to morphisms in `TopCat`. -/
@[reassoc]
theorem hausReflectionUnit_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) :
    f ≫ hausReflectionUnit Y = hausReflectionUnit X ≫ hausToTop.map (topToHaus.map f) := by
  ext x
  exact (topToHaus_map_mk f x).symm

/-- Counit morphism `topToHaus.obj (hausToTop.obj Y) ⟶ Y` lifting the identity on a Hausdorff
space `Y`. -/
def hausReflectionCounit (Y : HausCat.{u}) :
    topToHaus.obj (hausToTop.obj Y) ⟶ Y :=
  ConcreteCategory.ofHom
    ⟨T2Quotient.lift (X := Y.toTop) (Y := Y.toTop) continuous_id,
      T2Quotient.continuous_lift _⟩

/-- Pointwise evaluation of `hausReflectionCounit Y` on `T2Quotient.mk y`. -/
@[simp, grind =]
theorem hausReflectionCounit_mk (Y : HausCat.{u}) (y : Y) :
    hausReflectionCounit Y (T2Quotient.mk y) = y :=
  T2Quotient.lift_mk continuous_id y

/-- The Hausdorff reflector adjunction `topToHaus ⊣ hausToTop`, whose unit at `X : TopCat` is
definitionally `hausReflectionUnit X`. -/
def hausReflectorAdj : topToHaus.{u} ⊣ hausToTop.{u} :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := hausReflectionUnit
          naturality := fun _ _ f ↦ hausReflectionUnit_naturality f }
      counit :=
        { app := hausReflectionCounit
          naturality := fun Y Z g ↦ by
            ext q
            induction q using T2Quotient.inductionOn with
            | h y =>
              have h₁ : topToHaus.map (hausToTop.map g) (T2Quotient.mk y) =
                  T2Quotient.mk (g y) :=
                topToHaus_map_mk (hausToTop.map g) y
              exact (congrArg (hausReflectionCounit Z) h₁).trans
                ((hausReflectionCounit_mk Z (g y)).trans
                  (congrArg g (hausReflectionCounit_mk Y y)).symm) }
      left_triangle := by
        ext X q
        induction q using T2Quotient.inductionOn with
        | h x =>
          have h₁ : topToHaus.map (hausReflectionUnit X) (T2Quotient.mk x) =
              T2Quotient.mk (hausReflectionUnit X x) :=
            topToHaus_map_mk (hausReflectionUnit X) x
          exact (congrArg (hausReflectionCounit (topToHaus.obj X)) h₁).trans
            (hausReflectionCounit_mk (topToHaus.obj X) (T2Quotient.mk x))
      right_triangle := by
        ext Y y
        exact hausReflectionCounit_mk Y y }

/-- The unit component of `hausReflectorAdj` at `X` is definitionally `hausReflectionUnit X`. -/
@[simp, grind =]
theorem hausReflectorAdj_unit_app (X : TopCat.{u}) :
    hausReflectorAdj.unit.app X = hausReflectionUnit X :=
  rfl

/-- The counit component of `hausReflectorAdj` at `Y` is definitionally
`hausReflectionCounit Y`. -/
@[simp, grind =]
theorem hausReflectorAdj_counit_app (Y : HausCat.{u}) :
    hausReflectorAdj.counit.app Y = hausReflectionCounit Y :=
  rfl

/-- `HausCat` is a reflective subcategory of `TopCat` with reflector `topToHaus`. -/
instance : Reflective hausToTop.{u} where
  L := topToHaus
  adj := hausReflectorAdj

noncomputable instance : CreatesLimitsOfSize.{w, v} hausToTop.{u} :=
  monadicCreatesLimits hausToTop

noncomputable instance : CreatesLimits hausToTop.{u} :=
  monadicCreatesLimits hausToTop

instance [UnivLE.{v, u}] : Limits.HasLimitsOfSize.{w, v} HausCat.{u} :=
  hasLimits_of_reflective hausToTop

instance : Limits.HasLimits HausCat.{u} :=
  hasLimits_of_hasLimits_createsLimits hausToTop

instance [UnivLE.{v, u}] : Limits.HasColimitsOfSize.{w, v} HausCat.{u} :=
  hasColimits_of_reflective hausToTop

instance : Limits.HasColimits HausCat.{u} :=
  hasColimits_of_reflective hausToTop

/-- The reflection unit `hausReflectionUnit D` is an isomorphism in `TopCat` if and only if `D`
is Hausdorff. -/
theorem isIso_hausReflectionUnit_iff_t2Space (D : TopCat.{u}) :
    IsIso (hausReflectionUnit D) ↔ T2Space D := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · let e : D ≃ₜ T2Quotient D := TopCat.homeoOfIso (asIso (hausReflectionUnit D))
    exact e.symm.t2Space
  · let invHom : hausToTop.obj (topToHaus.obj D) ⟶ D :=
      TopCat.ofHom ⟨T2Quotient.lift (X := D) (Y := D) continuous_id,
        T2Quotient.continuous_lift _⟩
    refine ⟨⟨invHom, ?_, ?_⟩⟩
    · ext x
      exact T2Quotient.lift_mk continuous_id x
    · ext q
      induction q using T2Quotient.inductionOn with
      | h x => exact congrArg T2Quotient.mk (T2Quotient.lift_mk continuous_id x)

/-! ### 3. Pushouts in `HausCat` via `TopCat` pushouts and Hausdorff reflection -/

/-- Given a pushout square `IsPushout (hausToTop.map p) (hausToTop.map f) f' p'` in `TopCat` for
morphisms `p : B ⟶ E` and `f : B ⟶ A` in `HausCat`, postcomposing `f'` and `p'` with the Hausdorff
reflection unit `hausReflectionUnit D` yields a pushout square in `HausCat` with apex
`topToHaus.obj D`. -/
theorem isPushout_hausCat_of_isPushout_topCat {B E A : HausCat.{u}} {p : B ⟶ E} {f : B ⟶ A}
    {D : TopCat.{u}} {f' : hausToTop.obj E ⟶ D} {p' : hausToTop.obj A ⟶ D}
    (sq : IsPushout (hausToTop.map p) (hausToTop.map f) f' p')
    {f'' : E ⟶ topToHaus.obj D} {p'' : A ⟶ topToHaus.obj D}
    (hf'' : hausToTop.map f'' = f' ≫ hausReflectionUnit D)
    (hp'' : hausToTop.map p'' = p' ≫ hausReflectionUnit D) :
    IsPushout p f f'' p'' := by
  have hw : p ≫ f'' = f ≫ p'' := by
    apply hausToTop.map_injective
    rw [hausToTop.map_comp, hausToTop.map_comp, hf'', hp'', ← assoc, sq.w, assoc]
  let descTop (s : PushoutCocone p f) : D ⟶ hausToTop.obj s.pt :=
    sq.desc (hausToTop.map s.inl) (hausToTop.map s.inr)
      (by rw [← hausToTop.map_comp, s.condition, hausToTop.map_comp])
  have hdesc (s : PushoutCocone p f) :
      hausReflectionUnit D ≫
        hausToTop.map ((hausReflectorAdj.homEquiv D s.pt).symm (descTop s)) =
        descTop s := by
    rw [← hausReflectorAdj_unit_app, ← Adjunction.homEquiv_unit, Equiv.apply_symm_apply]
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hw
    (fun s ↦ (hausReflectorAdj.homEquiv D s.pt).symm (descTop s))
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_))
  · apply hausToTop.map_injective
    rw [hausToTop.map_comp, hf'', assoc, hdesc s, sq.inl_desc]
  · apply hausToTop.map_injective
    rw [hausToTop.map_comp, hp'', assoc, hdesc s, sq.inr_desc]
  · apply (hausReflectorAdj.homEquiv D s.pt).injective
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, hausReflectorAdj_unit_app]
    apply sq.hom_ext
    · rw [← assoc, ← hf'', ← hausToTop.map_comp, sq.inl_desc]
      exact congrArg hausToTop.map hm₁
    · rw [← assoc, ← hp'', ← hausToTop.map_comp, sq.inr_desc]
      exact congrArg hausToTop.map hm₂

/-- Specialization of `isPushout_hausCat_of_isPushout_topCat` with canonical `InducedCategory.homMk`
legs into `topToHaus.obj D`. -/
theorem isPushout_topToHaus_of_isPushout_topCat {B E A : HausCat.{u}} {p : B ⟶ E} {f : B ⟶ A}
    {D : TopCat.{u}} {f' : hausToTop.obj E ⟶ D} {p' : hausToTop.obj A ⟶ D}
    (sq : IsPushout (hausToTop.map p) (hausToTop.map f) f' p') :
    IsPushout p f (InducedCategory.homMk (f' ≫ hausReflectionUnit D))
      (InducedCategory.homMk (p' ≫ hausReflectionUnit D)) :=
  isPushout_hausCat_of_isPushout_topCat sq rfl rfl

/-- Any square in `HausCat` whose image under `hausToTop` is a pushout in `TopCat` is already a
pushout in `HausCat`. -/
theorem isPushout_of_isPushout_hausToTop {B E A D' : HausCat.{u}}
    {p : B ⟶ E} {f : B ⟶ A} {f' : E ⟶ D'} {p' : A ⟶ D'}
    (sq : IsPushout (hausToTop.map p) (hausToTop.map f) (hausToTop.map f') (hausToTop.map p')) :
    IsPushout p f f' p' :=
  sq.of_map_of_faithful hausToTop

/-- If a pushout square `IsPushout (hausToTop.map p) (hausToTop.map f) f' p'` in `TopCat` has a
Hausdorff apex `D`, then `(⟨D⟩, f', p')` is directly a pushout square in `HausCat`. -/
theorem isPushout_hausCat_of_t2Space_topCat {B E A : HausCat.{u}} {p : B ⟶ E} {f : B ⟶ A}
    {D : TopCat.{u}} [T2Space D] {f' : hausToTop.obj E ⟶ D} {p' : hausToTop.obj A ⟶ D}
    (sq : IsPushout (hausToTop.map p) (hausToTop.map f) f' p') :
    IsPushout p f (InducedCategory.homMk f' : E ⟶ ⟨D⟩)
      (InducedCategory.homMk p' : A ⟶ ⟨D⟩) :=
  sq.of_map_of_faithful hausToTop

/-- The two legs of any pushout square `IsPushout p f f' p'` in `HausCat` are jointly surjective:
every point of the pushout apex lies in the range of `f'` or in the range of `p'`. -/
theorem eq_inl_or_eq_inr_of_isPushout_hausCat {B E A D' : HausCat.{u}}
    {p : B ⟶ E} {f : B ⟶ A} {f' : E ⟶ D'} {p' : A ⟶ D'}
    (sq : IsPushout p f f' p') (z : D') :
    (∃ e : E, f' e = z) ∨ ∃ a : A, p' a = z := by
  let D_T : TopCat.{u} := pushout (hausToTop.map p) (hausToTop.map f)
  let inl_T : hausToTop.obj E ⟶ D_T := pushout.inl (hausToTop.map p) (hausToTop.map f)
  let inr_T : hausToTop.obj A ⟶ D_T := pushout.inr (hausToTop.map p) (hausToTop.map f)
  have sq_T : IsPushout (hausToTop.map p) (hausToTop.map f) inl_T inr_T :=
    IsPushout.of_hasPushout (hausToTop.map p) (hausToTop.map f)
  have sq_H : IsPushout p f (InducedCategory.homMk (inl_T ≫ hausReflectionUnit D_T))
      (InducedCategory.homMk (inr_T ≫ hausReflectionUnit D_T)) :=
    isPushout_topToHaus_of_isPushout_topCat sq_T
  let isoD : topToHaus.obj D_T ≅ D' := sq_H.isoIsPushout E A sq
  obtain ⟨d, hd⟩ := surjective_hausReflectionUnit D_T (isoD.inv z)
  have hiso : isoD.hom (hausReflectionUnit D_T d) = z := by
    rw [hd]
    exact ConcreteCategory.congr_hom isoD.inv_hom_id z
  obtain ⟨e, rfl⟩ | ⟨a, rfl⟩ :=
      Types.eq_or_eq_of_isPushout ((forget TopCat).map_isPushout sq_T) d
  · refine Or.inl ⟨e, ?_⟩
    have hf' := ConcreteCategory.congr_hom (sq_H.inl_isoIsPushout_hom E A sq) e
    exact hf'.symm.trans hiso
  · refine Or.inr ⟨a, ?_⟩
    have hp' := ConcreteCategory.congr_hom (sq_H.inr_isoIsPushout_hom E A sq) a
    exact hp'.symm.trans hiso

/-- Every element of `pushout f g` in `HausCat` lies in the range of `pushout.inl f g` or
`pushout.inr f g`. -/
theorem pushout_inl_or_inr_hausCat {B X Y : HausCat.{u}} (f : B ⟶ X) (g : B ⟶ Y)
    (z : (pushout f g : HausCat.{u})) :
    (∃ x : X, pushout.inl f g x = z) ∨ ∃ y : Y, pushout.inr f g y = z :=
  eq_inl_or_eq_inr_of_isPushout_hausCat (IsPushout.of_hasPushout f g) z

/-! ### 4. Monomorphisms, epimorphisms, and regular monomorphisms in `HausCat` -/

namespace HausCat

/-- A morphism in `HausCat` is a monomorphism if and only if its underlying function is
injective. -/
theorem mono_iff_injective {X Y : HausCat.{u}} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f := by
  refine ⟨fun _ x₁ x₂ hx ↦ ?_, fun h ↦ ?_⟩
  · let g₁ : X ⟶ X := ConcreteCategory.ofHom (ContinuousMap.const X x₁)
    let g₂ : X ⟶ X := ConcreteCategory.ofHom (ContinuousMap.const X x₂)
    have hg : g₁ ≫ f = g₂ ≫ f := by
      ext _
      exact hx
    exact ConcreteCategory.congr_hom ((cancel_mono f).mp hg) x₁
  · have h' : Mono ((forget HausCat).map f) := (CategoryTheory.mono_iff_injective _).mpr h
    exact (forget HausCat).mono_of_mono_map h'

/-- A morphism in `HausCat` is an epimorphism if and only if its range is dense in the codomain. -/
theorem epi_iff_denseRange {X Y : HausCat.{u}} (f : X ⟶ Y) :
    Epi f ↔ DenseRange f := by
  refine ⟨fun _ y ↦ ?_, fun hf ↦ ⟨fun {Z} g₁ g₂ hfg ↦ ?_⟩⟩
  · let C : Set Y := closure (Set.range f)
    let ι_T : TopCat.of C ⟶ Y.toTop := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    have hι : IsClosedEmbedding ι_T := isClosed_closure.isClosedEmbedding_subtypeVal
    let P_T : TopCat.{u} := pushout ι_T ι_T
    have sq_T : IsPushout ι_T ι_T (pushout.inl ι_T ι_T) (pushout.inr ι_T ι_T) :=
      IsPushout.of_hasPushout ι_T ι_T
    have : T2Space P_T := t2Space_of_isPushout_of_isClosedEmbedding sq_T hι hι
    let Z : HausCat.{u} := ⟨P_T⟩
    let g₁ : Y ⟶ Z := InducedCategory.homMk (pushout.inl ι_T ι_T)
    let g₂ : Y ⟶ Z := InducedCategory.homMk (pushout.inr ι_T ι_T)
    have hfg : f ≫ g₁ = f ≫ g₂ := by
      ext x
      let c : C := ⟨f x, subset_closure ⟨x, rfl⟩⟩
      exact ConcreteCategory.congr_hom (pushout.condition (f := ι_T) (g := ι_T)) c
    have hg_eq : pushout.inl ι_T ι_T y = pushout.inr ι_T ι_T y :=
      ConcreteCategory.congr_hom ((cancel_epi f).mp hfg) y
    obtain ⟨c, rfl, _⟩ :=
      (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit
        ((forget TopCat).map_isPushout sq_T).isColimit Subtype.val_injective y y).mp hg_eq
    exact c.2
  · have heq : (g₁ : Y → Z) = (g₂ : Y → Z) :=
      Continuous.ext_on hf (continuous g₁) (continuous g₂) fun _ hy ↦ by
        obtain ⟨x, rfl⟩ := hy
        exact ConcreteCategory.congr_hom hfg x
    ext y
    exact congrFun heq y

/-- A morphism in `HausCat` is a regular monomorphism if and only if it is a closed embedding. -/
theorem isRegularMono_iff_isClosedEmbedding {X Y : HausCat.{u}} (m : X ⟶ Y) :
    IsRegularMono m ↔ IsClosedEmbedding m := by
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · let r : RegularMono m := hm.getStruct
    let S : Set Y := {y : Y | r.left y = r.right y}
    have hS : IsClosed S := isClosed_eq (continuous r.left) (continuous r.right)
    let S_H : HausCat.{u} := of S
    let ι : S_H ⟶ Y := ofHom ⟨Subtype.val, continuous_subtype_val⟩
    have hι : ι ≫ r.left = ι ≫ r.right := by
      ext s
      exact s.2
    let u : S_H ⟶ X := (r.lift' ι hι).1
    have hu : u ≫ m = ι := (r.lift' ι hι).2
    have hm_mem (x : X) : m x ∈ S := ConcreteCategory.congr_hom r.w x
    let v : X ⟶ S_H :=
      ConcreteCategory.ofHom ⟨fun x ↦ ⟨m x, hm_mem x⟩, (continuous m).subtype_mk hm_mem⟩
    have hv : v ≫ ι = m := by
      ext x
      rfl
    have hvu : v ≫ u = 𝟙 X := by
      have : Mono m := r.mono
      rw [← cancel_mono m, assoc, hu, hv, id_comp]
    have huv : u ≫ v = 𝟙 S_H := by
      ext s
      exact ConcreteCategory.congr_hom hu s
    let e : X ≅ S_H :=
      { hom := v
        inv := u
        hom_inv_id := hvu
        inv_hom_id := huv }
    have hm_comp : (m : X → Y) = Subtype.val ∘ homeoOfIso e := by
      funext x
      rfl
    rw [hm_comp]
    exact hS.isClosedEmbedding_subtypeVal.comp (homeoOfIso e).isClosedEmbedding
  · let m_T : X.toTop ⟶ Y.toTop := hausToTop.map m
    let P_T : TopCat.{u} := pushout m_T m_T
    let inl_T : Y.toTop ⟶ P_T := pushout.inl m_T m_T
    let inr_T : Y.toTop ⟶ P_T := pushout.inr m_T m_T
    have sq_T : IsPushout m_T m_T inl_T inr_T := IsPushout.of_hasPushout m_T m_T
    have : T2Space P_T := t2Space_of_isPushout_of_isClosedEmbedding sq_T hm hm
    let Z : HausCat.{u} := ⟨P_T⟩
    let g₁ : Y ⟶ Z := InducedCategory.homMk inl_T
    let g₂ : Y ⟶ Z := InducedCategory.homMk inr_T
    have hw : m ≫ g₁ = m ≫ g₂ :=
      InducedCategory.hom_ext (pushout.condition (f := m_T) (g := m_T))
    classical
    have hk (s : Fork g₁ g₂) (w : s.pt) : ∃ x : X, m x = s.ι w := by
      have heq : inl_T (s.ι w) = inr_T (s.ι w) :=
        ConcreteCategory.congr_hom s.condition w
      obtain ⟨x, hx, _⟩ :=
        (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit
          ((forget TopCat).map_isPushout sq_T).isColimit hm.injective (s.ι w) (s.ι w)).mp heq
      exact ⟨x, hx⟩
    refine ⟨⟨{
      Z := Z
      left := g₁
      right := g₂
      w := hw
      isLimit := Fork.IsLimit.mk (Fork.ofι m hw)
        (fun s ↦
          let lFun : s.pt → X := fun w ↦ Classical.choose (hk s w)
          have hlFun : m ∘ lFun = s.ι := funext fun w ↦ Classical.choose_spec (hk s w)
          ConcreteCategory.ofHom
            ⟨lFun, hm.isInducing.continuous_iff.mpr (hlFun.symm ▸ continuous s.ι)⟩)
        (fun s ↦ by
          ext w
          exact Classical.choose_spec (hk s w))
        (fun s n hn ↦ by
          ext w
          exact hm.injective
            ((ConcreteCategory.congr_hom hn w).trans (Classical.choose_spec (hk s w)).symm)) }⟩⟩

/-- In `HausCat`, `p : B ⟶ E` is a universal regular monomorphism if and only if `p` is a closed
embedding and every pushout of `p` in `HausCat` is a closed embedding. -/
theorem isUniversalRegularMono_iff_isClosedEmbedding {B E : HausCat.{u}} (p : B ⟶ E) :
    IsUniversalRegularMono p ↔
      IsClosedEmbedding p ∧
        ∀ ⦃A D : HausCat.{u}⦄ (f : B ⟶ A) (p' : A ⟶ D) (f' : E ⟶ D),
          IsPushout p f f' p' → IsClosedEmbedding p' := by
  rw [isUniversalRegularMono_iff, isRegularMono_iff_isClosedEmbedding]
  refine and_congr_right' (forall_congr' fun A ↦ forall_congr' fun D ↦
    forall_congr' fun f ↦ forall_congr' fun p' ↦ forall_congr' fun f' ↦
      imp_congr_right fun _ ↦ isRegularMono_iff_isClosedEmbedding p')

/-- In `HausCat`, `p : B ⟶ E` is a universal regular monomorphism if and only if for every
morphism `f : B ⟶ A` in `HausCat`, the canonical pushout leg `pushout.inl f p` is a closed
embedding. -/
theorem isUniversalRegularMono_iff_pushout_inl_isClosedEmbedding {B E : HausCat.{u}} (p : B ⟶ E) :
    IsUniversalRegularMono p ↔
      ∀ ⦃A : HausCat.{u}⦄ (f : B ⟶ A), IsClosedEmbedding (pushout.inl f p) := by
  rw [isUniversalRegularMono_iff_pushout_inl]
  exact forall_congr' fun _ ↦ forall_congr' fun f ↦
    isRegularMono_iff_isClosedEmbedding (pushout.inl f p)

/-- In `HausCat`, `p : B ⟶ E` is a universal regular monomorphism if and only if for every
morphism `f : B ⟶ A` in `HausCat`, the canonical pushout leg `pushout.inr p f` is a closed
embedding. -/
theorem isUniversalRegularMono_iff_pushout_inr_isClosedEmbedding {B E : HausCat.{u}} (p : B ⟶ E) :
    IsUniversalRegularMono p ↔
      ∀ ⦃A : HausCat.{u}⦄ (f : B ⟶ A), IsClosedEmbedding (pushout.inr p f) := by
  rw [isUniversalRegularMono_iff_pushout_inr]
  exact forall_congr' fun _ ↦ forall_congr' fun f ↦
    isRegularMono_iff_isClosedEmbedding (pushout.inr p f)

/-! ### 5. Every codescent morphism of Hausdorff spaces is effective -/

/-- Every codescent morphism in the category `HausCat` of Hausdorff topological spaces is an
effective codescent morphism. -/
theorem isEffectiveCodescent_of_isCodescent {B E : HausCat.{u}} {p : B ⟶ E}
    (hp : IsCodescent p) :
    IsEffectiveCodescent p := by
  refine isEffectiveCodescent_of_isCodescent_of_forall_isIso_coalgebraDesc hp fun X ↦ ?_
  let W : HausCat.{u} := X.A.right
  let g : E ⟶ W := X.A.hom
  let P : HausCat.{u} := pushout (p ≫ g) p
  let α : W ⟶ P := coalgebraCoaction p X
  let ε : P ⟶ W := coalgebraCounitRight p X
  let A₀ : HausCat.{u} := equalizer α (pushout.inl (p ≫ g) p)
  let i : A₀ ⟶ W := coalgebraEqualizerHom p X
  let f₀ : B ⟶ A₀ := coalgebraEqualizerLift p X
  let D₀ : HausCat.{u} := pushout f₀ p
  let p' : A₀ ⟶ D₀ := pushout.inl f₀ p
  let f' : E ⟶ D₀ := pushout.inr f₀ p
  let ψ : D₀ ⟶ W := coalgebraCanonicalDesc p X
  -- Step 1: `ψ` is a topological embedding.
  have hi_ce : IsClosedEmbedding i :=
    (isRegularMono_iff_isClosedEmbedding i).mp (isRegularMono_coalgebraEqualizerHom p X)
  have hp'_ce : IsClosedEmbedding p' :=
    (isRegularMono_iff_isClosedEmbedding p').mp
      (hp.isUniversalRegularMono.isRegularMono_of_isPushout (IsPushout.of_hasPushout f₀ p).flip)
  let j : D₀ ⟶ P := ψ ≫ α
  have hj_po : IsPushout i p' (pushout.inl (p ≫ g) p) j :=
    isPushout_coalgebraCanonicalDesc_comp_coaction p X
  let P_T : TopCat.{u} := pushout (hausToTop.map i) (hausToTop.map p')
  let inl_T : hausToTop.obj W ⟶ P_T := pushout.inl (hausToTop.map i) (hausToTop.map p')
  let inr_T : hausToTop.obj D₀ ⟶ P_T := pushout.inr (hausToTop.map i) (hausToTop.map p')
  have sq_T : IsPushout (hausToTop.map i) (hausToTop.map p') inl_T inr_T :=
    IsPushout.of_hasPushout (hausToTop.map i) (hausToTop.map p')
  obtain ⟨hP_T, hinr_T_ce, _⟩ := t2Space_and_isClosedEmbedding_of_isPushout sq_T hi_ce hp'_ce
  have : T2Space P_T := hP_T
  have sq_H : IsPushout i p' (InducedCategory.homMk inl_T : W ⟶ ⟨P_T⟩)
      (InducedCategory.homMk inr_T : D₀ ⟶ ⟨P_T⟩) :=
    isPushout_hausCat_of_t2Space_topCat sq_T
  let isoP : (⟨P_T⟩ : HausCat.{u}) ≅ P := sq_H.isoIsPushout W D₀ hj_po
  have hj_eq : (j : D₀ → P) = homeoOfIso isoP ∘ inr_T := by
    funext d
    exact (ConcreteCategory.congr_hom (sq_H.inr_isoIsPushout_hom W D₀ hj_po) d).symm
  have hj_ce : IsClosedEmbedding j := by
    rw [hj_eq]
    exact (homeoOfIso isoP).isClosedEmbedding.comp hinr_T_ce
  have hψ_emb : IsEmbedding ψ :=
    Topology.IsEmbedding.of_comp (continuous ψ) (continuous α) hj_ce.isEmbedding
  -- Step 2: `ψ` is surjective.
  have hψ_surj : Function.Surjective ψ := by
    intro w
    obtain ⟨w', hw'⟩ | ⟨e, he⟩ := pushout_inl_or_inr_hausCat (p ≫ g) p (α w)
    · have hw'_eq : w' = w := by
        have h₁ : ε (pushout.inl (p ≫ g) p w') = w' :=
          ConcreteCategory.congr_hom (inl_coalgebraCounitRight p X) w'
        have h₂ : ε (α w) = w :=
          ConcreteCategory.congr_hom (coalgebra_coaction_comp_counitRight p X) w
        rw [← h₁, hw', h₂]
      subst hw'_eq
      let c : W ⟶ W := ConcreteCategory.ofHom (ContinuousMap.const W w')
      have hc : c ≫ α = c ≫ pushout.inl (p ≫ g) p := by
        ext _
        exact hw'.symm
      let l : W ⟶ A₀ := equalizer.lift c hc
      refine ⟨p' (l w'), ?_⟩
      calc
        ψ (p' (l w')) = i (l w') :=
          ConcreteCategory.congr_hom (inl_coalgebraCanonicalDesc p X) (l w')
        _ = c w' :=
          ConcreteCategory.congr_hom (equalizer.lift_ι c hc) w'
        _ = w' := rfl
    · have hge : g e = w := by
        have h₁ : ε (pushout.inr (p ≫ g) p e) = g e :=
          ConcreteCategory.congr_hom (inr_coalgebraCounitRight p X) e
        have h₂ : ε (α w) = w :=
          ConcreteCategory.congr_hom (coalgebra_coaction_comp_counitRight p X) w
        rw [← h₁, he, h₂]
      refine ⟨f' e, ?_⟩
      calc
        ψ (f' e) = g e := ConcreteCategory.congr_hom (inr_coalgebraCanonicalDesc p X) e
        _ = w := hge
  -- Step 3: An embedding surjection in `HausCat` is an isomorphism.
  exact isIso_of_bijective_isEmbedding ψ hψ_emb hψ_surj

/-- A morphism in `HausCat` is an effective codescent morphism if and only if it is a codescent
morphism. -/
theorem isEffectiveCodescent_iff_isCodescent {B E : HausCat.{u}} (p : B ⟶ E) :
    IsEffectiveCodescent p ↔ IsCodescent p :=
  ⟨IsEffectiveCodescent.isCodescent, isEffectiveCodescent_of_isCodescent⟩

/-- A morphism in `HausCat` is an effective codescent morphism if and only if it is a universal
regular monomorphism. -/
theorem isEffectiveCodescent_iff_isUniversalRegularMono {B E : HausCat.{u}} (p : B ⟶ E) :
    IsEffectiveCodescent p ↔ IsUniversalRegularMono p :=
  (isEffectiveCodescent_iff_isCodescent p).trans (isCodescent_iff_isUniversalRegularMono p)

end HausCat

end Papers.arxiv_2607_22395
