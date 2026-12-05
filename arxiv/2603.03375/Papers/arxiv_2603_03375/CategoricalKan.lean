module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Wegmann, "The Theory behind UMAP?",
   arXiv:2603.03375 (v1), https://arxiv.org/abs/2603.03375v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Categorical Preliminaries and Kan Extensions (Sections 2.1–2.3)

Formalization of Sections 2.1–2.3 of David Wegmann, *"The Theory behind UMAP?"*
(`arXiv:2603.03375v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `restrictedCurrying`: restricted currying isomorphism between a full subcategory of
  `𝒜 × ℬ ⥤ 𝒞` and `𝒜 ⥤ S.FullSubcategory` (`Lem:Curry`).
* `coconeFunctorIsoUliftCoyoneda`, `coconeFunctorIsoCoyoneda`,
  `isColimitLiftCoconeFullSubcategory`, `hasColimit_fullSubcategory_of_mem`: cocone functor
  corepresentation and lifting of colimits into full subcategories (`Lem:ColimitSubcat`).
* `commaProj_obj`, `commaProj_map`, `pointwiseLeftKanExtension_obj_eq_colimit`,
  `uliftYoneda_obj_apply`, `uliftYoneda_map_apply`,
  `colimitCostructuredArrowYonedaIsoCoequalizer`, `pointwiseLeftKanExtension_map_coeq_comm`,
  `kanExtYonedaAdjunction`, `kanExtYonedaSubcatAdjunction`: comma projections, Yoneda embedding,
  pointwise left Kan extension colimit and coequalizer formulas, and Yoneda subcategory
  Kan-extension adjunctions.

## Source correspondence

* `Lem:Curry` (`sections/Preliminaries.tex:26–55`)
* `Lem:ColimitSubcat` (`sections/Preliminaries.tex:81–95`)
* `Def:Comma`, `Thm:ColimitFormula`, `Cor:ColimitFormula`, `Def:Yoneda`,
  `Lem:CoequalizerFormula`, `Rem:CoequalizerFormula`, `Prop:KanExtYoneda`,
  `Prop:KanExtYonedaSubcat` (`sections/Preliminaries.tex:101–279`)

## Formalization Notes

* `Lem:CoequalizerFormula` (`sections/Preliminaries.tex:143–175`): swaps `D(C)`/`F(C')` with
  `D(C')`/`F(C)` in the left coproduct of the coequalizer diagram; repaired in `CoeqDomIdx`,
  `colimitCostructuredArrowYonedaIsoCoequalizer`, and `pointwiseLeftKanExtension_map_coeq_comm`
  (`ErrataWitnesses.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2603_03375

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.Prod

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ## Section 2.1: Currying of Functors (`Lem:Curry`) -/

section Currying

variable (𝒜 : Type u₁) [Category.{v₁} 𝒜]
  {ℬ : Type u₂} [Category.{v₂} ℬ] {𝒞 : Type u₃} [Category.{v₃} 𝒞]
  (S : ObjectProperty (ℬ ⥤ 𝒞))

/-- The object property on `𝒜 × ℬ ⥤ 𝒞` picking out functors `F` such that `F(A, -)` lies in
`S` for every `A : 𝒜` (corresponding to `𝒯` in `Lem:Curry`). -/
def curriedObjProp : ObjectProperty (𝒜 × ℬ ⥤ 𝒞) :=
  fun F ↦ ∀ A : 𝒜, S ((Functor.curry.obj F).obj A)

@[simp]
lemma curriedObjProp_iff (F : 𝒜 × ℬ ⥤ 𝒞) :
    curriedObjProp 𝒜 S F ↔ ∀ A : 𝒜, S ((Functor.curry.obj F).obj A) := Iff.rfl

/-- The restricted currying functor `(curriedObjProp 𝒜 S).FullSubcategory ⥤ (𝒜 ⥤ S.FullSubcategory)`
from `Lem:Curry`. -/
@[implicit_reducible]
def restrictedCurry :
    (curriedObjProp 𝒜 S).FullSubcategory ⥤ (𝒜 ⥤ S.FullSubcategory) where
  obj F :=
    { obj := fun A ↦ ⟨(Functor.curry.obj F.obj).obj A, F.property A⟩
      map := fun {_ _} a ↦ ObjectProperty.homMk ((Functor.curry.obj F.obj).map a)
      map_id := fun A ↦ ObjectProperty.hom_ext S ((Functor.curry.obj F.obj).map_id A)
      map_comp := fun a b ↦ ObjectProperty.hom_ext S ((Functor.curry.obj F.obj).map_comp a b) }
  map {_ _} α :=
    { app := fun A ↦ ObjectProperty.homMk ((Functor.curry.map α.hom).app A)
      naturality := fun {_ _} a ↦ ObjectProperty.hom_ext S (by simp) }
  map_id _ := by ext A B; simp
  map_comp _ _ := by ext A B; simp

@[simp]
lemma restrictedCurry_obj_obj_obj (F : (curriedObjProp 𝒜 S).FullSubcategory) (A : 𝒜) (B : ℬ) :
    (((restrictedCurry 𝒜 S).obj F).obj A).obj.obj B = F.obj.obj (A, B) := rfl

@[simp]
lemma restrictedCurry_obj_obj_map (F : (curriedObjProp 𝒜 S).FullSubcategory)
    (A : 𝒜) {B B' : ℬ} (b : B ⟶ B') :
    (((restrictedCurry 𝒜 S).obj F).obj A).obj.map b = F.obj.map (𝟙 A ×ₘ b) := rfl

@[simp]
lemma restrictedCurry_obj_map_hom_app (F : (curriedObjProp 𝒜 S).FullSubcategory)
    {A A' : 𝒜} (a : A ⟶ A') (B : ℬ) :
    (((restrictedCurry 𝒜 S).obj F).map a).hom.app B = F.obj.map (a ×ₘ 𝟙 B) := rfl

@[simp]
lemma restrictedCurry_map_app_hom_app {F G : (curriedObjProp 𝒜 S).FullSubcategory}
    (α : F ⟶ G) (A : 𝒜) (B : ℬ) :
    (((restrictedCurry 𝒜 S).map α).app A).hom.app B = α.hom.app (A, B) := rfl

/-- The restricted uncurrying functor
`(𝒜 ⥤ S.FullSubcategory) ⥤ (curriedObjProp 𝒜 S).FullSubcategory` from `Lem:Curry`. -/
@[implicit_reducible]
def restrictedUncurry :
    (𝒜 ⥤ S.FullSubcategory) ⥤ (curriedObjProp 𝒜 S).FullSubcategory where
  obj G :=
    ⟨Functor.uncurry.obj (G ⋙ S.ι), fun A ↦ by
      change S ((Functor.curry.obj (Functor.uncurry.obj (G ⋙ S.ι))).obj A)
      rw [Functor.curry_obj_uncurry_obj (G ⋙ S.ι)]
      exact (G.obj A).property⟩
  map {_ _} α :=
    ObjectProperty.homMk (Functor.uncurry.map (Functor.whiskerRight α S.ι))
  map_id _ := ObjectProperty.hom_ext (curriedObjProp 𝒜 S) (by ext ⟨A, B⟩; simp)
  map_comp _ _ := ObjectProperty.hom_ext (curriedObjProp 𝒜 S) (by ext ⟨A, B⟩; simp)

@[simp]
lemma restrictedUncurry_obj_obj_obj (G : 𝒜 ⥤ S.FullSubcategory) (A : 𝒜) (B : ℬ) :
    ((restrictedUncurry 𝒜 S).obj G).obj.obj (A, B) = (G.obj A).obj.obj B := rfl

@[simp]
lemma restrictedUncurry_obj_obj_map (G : 𝒜 ⥤ S.FullSubcategory)
    {A A' : 𝒜} {B B' : ℬ} (a : A ⟶ A') (b : B ⟶ B') :
    ((restrictedUncurry 𝒜 S).obj G).obj.map (a ×ₘ b) =
      (G.map a).hom.app B ≫ (G.obj A').obj.map b := rfl

lemma restrictedUncurry_obj_obj_map_eq (G : 𝒜 ⥤ S.FullSubcategory)
    {A A' : 𝒜} {B B' : ℬ} (a : A ⟶ A') (b : B ⟶ B') :
    ((restrictedUncurry 𝒜 S).obj G).obj.map (a ×ₘ b) =
      (G.obj A).obj.map b ≫ (G.map a).hom.app B' := by simp

@[simp]
lemma restrictedUncurry_map_hom_app {G H : 𝒜 ⥤ S.FullSubcategory}
    (α : G ⟶ H) (A : 𝒜) (B : ℬ) :
    ((restrictedUncurry 𝒜 S).map α).hom.app (A, B) = (α.app A).hom.app B := rfl

theorem restrictedCurry_comp_restrictedUncurry :
    restrictedCurry 𝒜 S ⋙ restrictedUncurry 𝒜 S = 𝟭 _ :=
  CategoryTheory.Functor.ext
    (fun F ↦ ObjectProperty.FullSubcategory.ext (Functor.uncurry_obj_curry_obj F.obj))
    (fun F G α ↦ ObjectProperty.hom_ext (curriedObjProp 𝒜 S) (by
      ext ⟨A, B⟩; simp [ObjectProperty.eqToHom_hom]))

theorem restrictedUncurry_comp_restrictedCurry :
    restrictedUncurry 𝒜 S ⋙ restrictedCurry 𝒜 S = 𝟭 _ :=
  CategoryTheory.Functor.ext
    (fun G ↦ CategoryTheory.Functor.ext
      (fun A ↦ ObjectProperty.FullSubcategory.ext
        (congrArg (fun K : 𝒜 ⥤ ℬ ⥤ 𝒞 ↦ K.obj A)
          (Functor.curry_obj_uncurry_obj (G ⋙ S.ι))))
      (fun A A' a ↦ ObjectProperty.hom_ext S (by ext B; simp [ObjectProperty.eqToHom_hom])))
    (fun G H α ↦ by ext A B; simp [ObjectProperty.eqToHom_hom])

/-- Equivalence of categories between `(curriedObjProp 𝒜 S).FullSubcategory` and
`𝒜 ⥤ S.FullSubcategory` (`Lem:Curry`). -/
@[implicit_reducible]
def restrictedCurrying :
    (curriedObjProp 𝒜 S).FullSubcategory ≌ (𝒜 ⥤ S.FullSubcategory) where
  functor := restrictedCurry 𝒜 S
  inverse := restrictedUncurry 𝒜 S
  unitIso := eqToIso (restrictedCurry_comp_restrictedUncurry 𝒜 S).symm
  counitIso := eqToIso (restrictedUncurry_comp_restrictedCurry 𝒜 S)
  functor_unitIso_comp X := by ext A B; simp [ObjectProperty.eqToHom_hom]

/-- Isomorphism of categories in `Cat` witnessing `Lem:Curry`. -/
def restrictedCurryingCatIso :
    Cat.of (curriedObjProp 𝒜 S).FullSubcategory ≅ Cat.of (𝒜 ⥤ S.FullSubcategory) where
  hom := (restrictedCurry 𝒜 S).toCatHom
  inv := (restrictedUncurry 𝒜 S).toCatHom
  hom_inv_id := congrArg Functor.toCatHom (restrictedCurry_comp_restrictedUncurry 𝒜 S)
  inv_hom_id := congrArg Functor.toCatHom (restrictedUncurry_comp_restrictedCurry 𝒜 S)

end Currying

/-! ## Section 2.2: Colimits and Full Subcategories (`Def 2.2.1`, `Lem:ColimitSubcat`) -/

section ColimitSubcat

variable {𝒥 : Type u₁} [Category.{v₁} 𝒥] {𝒞 : Type u₂} [Category.{v₂} 𝒞]

/-- The cocone functor `Cocone(F, -) : 𝒞 ⥤ Type (max u₁ v₂)` from `Def 2.2.1`,
sending `C` to natural transformations `F ⟶ Δ(C)` (`F.cocones` in Mathlib). -/
abbrev coconeFunctor (F : 𝒥 ⥤ 𝒞) : 𝒞 ⥤ Type (max u₁ v₂) := F.cocones

lemma coconeFunctor_obj (F : 𝒥 ⥤ 𝒞) (C : 𝒞) :
    (coconeFunctor F).obj C = (F ⟶ (Functor.const 𝒥).obj C) := rfl

lemma coconeFunctor_map_apply (F : 𝒥 ⥤ 𝒞) {C C' : 𝒞} (f : C ⟶ C')
    (c : F ⟶ (Functor.const 𝒥).obj C) :
    (coconeFunctor F).map f c = c ≫ (Functor.const 𝒥).map f := rfl

/-- `c : Cocone F` is a colimit cocone if and only if `c.extensions` is an isomorphism
(natural corepresentation of `coconeFunctor F` by `c.pt`, `Def 2.2.1`). -/
theorem nonempty_isColimit_iff_isIso_extensions {F : 𝒥 ⥤ 𝒞} (c : Cocone F) :
    Nonempty (IsColimit c) ↔ IsIso c.extensions := by
  constructor
  · rintro ⟨hc⟩; exact (IsColimit.natIso hc).isIso_hom
  · intro _
    let e := asIso c.extensions
    let hCorepr : (coconeFunctor F).CorepresentableBy c.pt :=
      { homEquiv := fun {_} ↦ Equiv.ulift.symm.trans (equivEquivIso.symm (e.app _))
        homEquiv_comp := fun {_ _} g f ↦ congr($(e.hom.naturality g) ⟨f⟩) }
    refine ⟨IsColimit.ofIsoColimit (IsColimit.ofCorepresentableBy hCorepr)
      (Cocone.ext (Iso.refl _) fun j ↦ ?_)⟩
    dsimp [IsColimit.OfNatIso.colimitCocone, IsColimit.OfNatIso.coconeOfHom, hCorepr]; simp [e]

/-- `c : Cocone F` is a colimit cocone if and only if `coconeFunctor F` is corepresented by
`c.pt` with universal cocone `c.ι`. -/
theorem nonempty_isColimit_iff_corepresentableBy {F : 𝒥 ⥤ 𝒞} (c : Cocone F) :
    Nonempty (IsColimit c) ↔
      ∃ h : (coconeFunctor F).CorepresentableBy c.pt, h.homEquiv (𝟙 c.pt) = c.ι := by
  constructor
  · rintro ⟨hc⟩
    refine ⟨hc.corepresentableBy, NatTrans.ext (funext fun j ↦ ?_)⟩
    simp [IsColimit.corepresentableBy]
  · rintro ⟨h, hι⟩
    refine ⟨IsColimit.ofIsoColimit (IsColimit.ofCorepresentableBy h)
      (Cocone.ext (Iso.refl _) fun j ↦ ?_)⟩
    dsimp [IsColimit.OfNatIso.colimitCocone, IsColimit.OfNatIso.coconeOfHom]
    rw [hι, Category.comp_id]

/-- Universe-polymorphic corepresentation isomorphism
`uliftCoyoneda.obj (op c.pt) ≅ coconeFunctor F` induced by a colimit cocone `c`. -/
def coconeFunctorIsoUliftCoyoneda {F : 𝒥 ⥤ 𝒞} {c : Cocone F} (hc : IsColimit c) :
    uliftCoyoneda.{u₁}.obj (op c.pt) ≅ coconeFunctor F :=
  (Functor.CorepresentableBy.equivUliftCoyonedaIso _ _).toFun hc.corepresentableBy

/-- Exact `coyoneda.obj (op c.pt) ≅ coconeFunctor F` isomorphism when `𝒥 : Type v₂`
(`Def 2.2.1`). -/
def coconeFunctorIsoCoyoneda {𝒥' : Type v₂} [Category.{v₁} 𝒥']
    {F : 𝒥' ⥤ 𝒞} {c : Cocone F} (hc : IsColimit c) :
    coyoneda.obj (op c.pt) ≅ coconeFunctor F :=
  Functor.corepresentableByEquiv hc.corepresentableBy

/-- `F : 𝒥 ⥤ 𝒞` has a colimit if and only if `coconeFunctor F` is corepresentable
(`Def 2.2.1`). -/
theorem hasColimit_iff_isCorepresentable (F : 𝒥 ⥤ 𝒞) :
    HasColimit F ↔ (coconeFunctor F).IsCorepresentable := by
  constructor
  · intro _; exact (colimit.isColimit F).corepresentableBy.isCorepresentable
  · rintro ⟨X, ⟨h⟩⟩; exact HasColimit.mk ⟨_, IsColimit.ofCorepresentableBy h⟩

/-- Restricting the cocone functor `(F ⋙ S.ι).cocones` along `S.ι` gives `F.cocones`
(used in the proof of `Lem:ColimitSubcat`). -/
def coconesRestrictionIso (S : ObjectProperty 𝒞) (F : 𝒥 ⥤ S.FullSubcategory) :
    coconeFunctor F ≅ S.ι ⋙ coconeFunctor (F ⋙ S.ι) :=
  NatIso.ofComponents
    (fun X ↦ Equiv.toIso
      { toFun := fun η ↦ Functor.whiskerRight η S.ι
        invFun := fun μ ↦
          { app := fun j ↦ ObjectProperty.homMk (μ.app j)
            naturality := fun _ _ f ↦ ObjectProperty.hom_ext S (by simpa using μ.naturality f) }
        left_inv := fun _ ↦ NatTrans.ext (funext fun _ ↦ rfl)
        right_inv := fun _ ↦ NatTrans.ext (funext fun _ ↦ rfl) })
    (fun {X Y} f ↦ by ext η; exact NatTrans.ext (funext fun j ↦ rfl))

/-- Lift a cocone of `F ⋙ S.ι` in `𝒞` whose nadir lies in `S` to a cocone of `F` in
`S.FullSubcategory` (`Lem:ColimitSubcat`). -/
@[simps!]
def liftCoconeFullSubcategory (S : ObjectProperty 𝒞) (F : 𝒥 ⥤ S.FullSubcategory)
    (c : Cocone (F ⋙ S.ι)) (h : S c.pt) : Cocone F where
  pt := ⟨c.pt, h⟩
  ι :=
    { app := fun j ↦ ObjectProperty.homMk (c.ι.app j)
      naturality := fun _ _ f ↦ ObjectProperty.hom_ext S (by simpa using c.w f) }

/-- `Lem:ColimitSubcat` (via corepresentation restriction): if `c` is a colimit of `F ⋙ S.ι` in
`𝒞` with `S c.pt`, then `coconeFunctor F` is corepresented by `⟨c.pt, h⟩`. -/
def corepresentableByFullSubcategoryOfIsColimit (S : ObjectProperty 𝒞)
    (F : 𝒥 ⥤ S.FullSubcategory) {c : Cocone (F ⋙ S.ι)} (hc : IsColimit c) (h : S c.pt) :
    (coconeFunctor F).CorepresentableBy ⟨c.pt, h⟩ where
  homEquiv {X} :=
    { toFun := fun f ↦ (coconesRestrictionIso S F).inv.app X (hc.corepresentableBy.homEquiv f.hom)
      invFun := fun η ↦
        ObjectProperty.homMk (hc.corepresentableBy.homEquiv.symm
          ((coconesRestrictionIso S F).hom.app X η))
      left_inv := fun f ↦ ObjectProperty.hom_ext S (by simp)
      right_inv := fun η ↦ NatTrans.ext (funext fun j ↦
        ObjectProperty.hom_ext S (by simp [coconesRestrictionIso])) }
  homEquiv_comp {Y Y'} g f := by
    apply NatTrans.ext; funext j; apply ObjectProperty.hom_ext S
    have hcomp := hc.corepresentableBy.homEquiv_comp g.hom f.hom
    simpa [coconesRestrictionIso, Functor.whiskerRight] using congr_arg
      (fun η : F ⋙ S.ι ⟶ (Functor.const 𝒥).obj _ ↦ η.app j) hcomp

/-- `Lem:ColimitSubcat`: if `c` is a colimit cocone of `F ⋙ S.ι` in `𝒞` and `S c.pt`, then the
lifted cocone in `S.FullSubcategory` is a colimit cocone (connected to Mathlib's
`createsColimitFullSubcategoryInclusion'`). -/
noncomputable def isColimitLiftCoconeFullSubcategory (S : ObjectProperty 𝒞)
    (F : 𝒥 ⥤ S.FullSubcategory) {c : Cocone (F ⋙ S.ι)} (hc : IsColimit c) (h : S c.pt) :
    IsColimit (liftCoconeFullSubcategory S F c h) :=
  let _ : CreatesColimit F S.ι := createsColimitFullSubcategoryInclusion' F hc h
  isColimitOfReflects S.ι (IsColimit.ofIsoColimit hc (Cocone.ext (Iso.refl _)
    (fun j ↦ by dsimp; simp only [liftCoconeFullSubcategory_ι_app_hom]; exact Category.comp_id _)))

lemma hasColimit_fullSubcategory_of_mem (S : ObjectProperty 𝒞) (F : 𝒥 ⥤ S.FullSubcategory)
    [HasColimit (F ⋙ S.ι)] (h : S (colimit (F ⋙ S.ι))) : HasColimit F :=
  HasColimit.mk ⟨_, isColimitLiftCoconeFullSubcategory S F (colimit.isColimit _) h⟩

/-- Canonical isomorphism between the colimit of `F` in `S.FullSubcategory` and the colimit of
`F ⋙ S.ι` in `𝒞` when `S (colimit (F ⋙ S.ι))`. -/
noncomputable def colimitFullSubcategoryIso (S : ObjectProperty 𝒞) (F : 𝒥 ⥤ S.FullSubcategory)
    [HasColimit (F ⋙ S.ι)] (h : S (colimit (F ⋙ S.ι))) :
    S.ι.obj (@colimit _ _ _ _ F (hasColimit_fullSubcategory_of_mem S F h)) ≅
      colimit (F ⋙ S.ι) :=
  let _ := hasColimit_fullSubcategory_of_mem S F h
  S.ι.mapIso (colimit.isoColimitCocone
    ⟨liftCoconeFullSubcategory S F (colimit.cocone (F ⋙ S.ι)) h,
      isColimitLiftCoconeFullSubcategory S F (colimit.isColimit (F ⋙ S.ι)) h⟩)

end ColimitSubcat

/-! ## Section 2.3: Left Kan Extensions Along the (Restricted) Yoneda Embedding -/

section KanColimitFormula

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
  {ℰ : Type u₃} [Category.{v₃} ℰ]

/-- `Def:Comma`: `CostructuredArrow K D` models the comma category `K ↓ D` and
`CostructuredArrow.proj K D` models the projection functor `P^D : K ↓ D ⥤ 𝒞`. -/
lemma commaProj_obj (K : 𝒞 ⥤ 𝒟) (D : 𝒟) (X : CostructuredArrow K D) :
    (CostructuredArrow.proj K D).obj X = X.left := rfl

lemma commaProj_map (K : 𝒞 ⥤ 𝒟) (D : 𝒟) {X Y : CostructuredArrow K D} (f : X ⟶ Y) :
    (CostructuredArrow.proj K D).map f = f.left := rfl

/-- `Thm:ColimitFormula`: if `CostructuredArrow.proj K D ⋙ F` has a colimit for every `D : 𝒟`,
then `F` has a pointwise left Kan extension along `K` given on objects by
`Lan_K F(D) = colimit (CostructuredArrow.proj K D ⋙ F)`. -/
theorem hasLeftKanExtension_of_hasColimit_costructuredArrow (K : 𝒞 ⥤ 𝒟) (F : 𝒞 ⥤ ℰ)
    (h : ∀ D : 𝒟, HasColimit (CostructuredArrow.proj K D ⋙ F)) :
    Functor.HasLeftKanExtension K F :=
  have : K.HasPointwiseLeftKanExtension F := h
  inferInstance

theorem isLeftKanExtension_pointwiseLeftKanExtension (K : 𝒞 ⥤ 𝒟) (F : 𝒞 ⥤ ℰ)
    [K.HasPointwiseLeftKanExtension F] :
    (K.pointwiseLeftKanExtension F).IsLeftKanExtension
      (K.pointwiseLeftKanExtensionUnit F) := inferInstance

lemma pointwiseLeftKanExtension_obj_eq_colimit (K : 𝒞 ⥤ 𝒟) (F : 𝒞 ⥤ ℰ)
    [K.HasPointwiseLeftKanExtension F] (D : 𝒟) :
    (K.pointwiseLeftKanExtension F).obj D = colimit (CostructuredArrow.proj K D ⋙ F) := rfl

/-- `Cor:ColimitFormula`: when `𝒞` is `w`-essentially small (in particular `w`-small and
`w`-locally small), `𝒟` is locally `w`-small, and `ℰ` is `w`-cocomplete, left Kan extensions
along `K : 𝒞 ⥤ 𝒟` exist for all `F : 𝒞 ⥤ ℰ`. -/
theorem hasPointwiseLeftKanExtension_of_hasColimits (K : 𝒞 ⥤ 𝒟) (F : 𝒞 ⥤ ℰ)
    [EssentiallySmall.{w} 𝒞] [LocallySmall.{w} 𝒟] [HasColimitsOfSize.{w, w} ℰ] :
    K.HasPointwiseLeftKanExtension F := fun D ↦
  have : HasColimitsOfShape (CostructuredArrow K D) ℰ :=
    hasColimitsOfShape_of_essentiallySmall.{w} (CostructuredArrow K D) ℰ
  inferInstance

theorem hasLeftKanExtension_of_hasColimits (K : 𝒞 ⥤ 𝒟) (F : 𝒞 ⥤ ℰ)
    [EssentiallySmall.{w} 𝒞] [LocallySmall.{w} 𝒟] [HasColimitsOfSize.{w, w} ℰ] :
    Functor.HasLeftKanExtension K F :=
  hasLeftKanExtension_of_hasColimit_costructuredArrow K F
    (hasPointwiseLeftKanExtension_of_hasColimits.{w} K F)

end KanColimitFormula

/-! ### Yoneda Embedding and Coequalizer Formula (`Def:Yoneda`, `Lem:CoequalizerFormula`) -/

section CoequalizerFormula

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] {ℰ : Type u₂} [Category.{v₂} ℰ]

/-- `Def:Yoneda` (`sections/Preliminaries.tex:134–139`): on objects `C : 𝒞`, the covariant Yoneda
embedding `y : 𝒞 ⥤ 𝒞ᵒᵖ ⥤ Type (max w v₁)` sends `C` to `Hom(-, C)` (up to universe lift). -/
lemma uliftYoneda_obj_apply (C C' : 𝒞) :
    (uliftYoneda.{w}.obj C).obj (op C') = ULift.{w} (C' ⟶ C) := rfl

/-- `Def:Yoneda` (`sections/Preliminaries.tex:134–139`): on morphisms `f : C ⟶ C''`, the covariant
Yoneda embedding `y(f)` acts by postcomposition `g ↦ f ∘ g` (`g ≫ f` in diagram order). -/
lemma uliftYoneda_map_apply {C C'' : 𝒞} (f : C ⟶ C'') (C' : 𝒞) (g : C' ⟶ C) :
    (uliftYoneda.{w}.map f).app (op C') ⟨g⟩ = ⟨g ≫ f⟩ := rfl

/-- Indexing type for the left object of the coequalizer in `Lem:CoequalizerFormula` (repaired):
tuples `⟨C₁, C₂, f, s⟩` with `f : C₁ ⟶ C₂` and `s : D.obj (op C₂)`. -/
abbrev CoeqDomIdx (D : 𝒞ᵒᵖ ⥤ Type (max w v₁)) : Type (max u₁ w v₁) :=
  Σ (C₁ C₂ : 𝒞) (_ : C₁ ⟶ C₂), D.obj (op C₂)

/-- Indexing type for the middle coproduct in `Lem:CoequalizerFormula`:
pairs `⟨C', s⟩` with `C' : 𝒞` and `s : D.obj (op C')`. -/
abbrev CoeqCodIdx (D : 𝒞ᵒᵖ ⥤ Type (max w v₁)) : Type (max u₁ w v₁) :=
  Σ C' : 𝒞, D.obj (op C')

/-- Left morphism `φ` of the coequalizer pair in `Lem:CoequalizerFormula` (repaired), sending
component `⟨C₁, C₂, f, s⟩` via `F.map f ≫ ι_{C₂, s}`. -/
noncomputable def coeqLeft (F : 𝒞 ⥤ ℰ) (D : 𝒞ᵒᵖ ⥤ Type (max w v₁))
    [HasCoproducts.{max u₁ w v₁} ℰ] :
    (∐ fun p : CoeqDomIdx.{w} D ↦ F.obj p.1) ⟶
      (∐ fun q : CoeqCodIdx.{w} D ↦ F.obj q.1) :=
  Sigma.desc fun p ↦ F.map p.2.2.1 ≫ Sigma.ι (fun q : CoeqCodIdx.{w} D ↦ F.obj q.1)
    ⟨p.2.1, p.2.2.2⟩

/-- Right morphism `ψ` of the coequalizer pair in `Lem:CoequalizerFormula` (repaired), sending
component `⟨C₁, C₂, f, s⟩` via `ι_{C₁, D.map f.op s}`. -/
noncomputable def coeqRight (F : 𝒞 ⥤ ℰ) (D : 𝒞ᵒᵖ ⥤ Type (max w v₁))
    [HasCoproducts.{max u₁ w v₁} ℰ] :
    (∐ fun p : CoeqDomIdx.{w} D ↦ F.obj p.1) ⟶
      (∐ fun q : CoeqCodIdx.{w} D ↦ F.obj q.1) :=
  Sigma.desc fun p ↦ Sigma.ι (fun q : CoeqCodIdx.{w} D ↦ F.obj q.1)
    ⟨p.1, D.map p.2.2.1.op p.2.2.2⟩

@[reassoc (attr := simp)]
lemma iota_coeqLeft (F : 𝒞 ⥤ ℰ) (D : 𝒞ᵒᵖ ⥤ Type (max w v₁)) [HasCoproducts.{max u₁ w v₁} ℰ]
    (C₁ C₂ : 𝒞) (f : C₁ ⟶ C₂) (s : D.obj (op C₂)) :
    Sigma.ι (fun p : CoeqDomIdx.{w} D ↦ F.obj p.1) ⟨C₁, C₂, f, s⟩ ≫ coeqLeft F D =
      F.map f ≫ Sigma.ι (fun q : CoeqCodIdx.{w} D ↦ F.obj q.1) ⟨C₂, s⟩ := by simp [coeqLeft]

@[reassoc (attr := simp)]
lemma iota_coeqRight (F : 𝒞 ⥤ ℰ) (D : 𝒞ᵒᵖ ⥤ Type (max w v₁)) [HasCoproducts.{max u₁ w v₁} ℰ]
    (C₁ C₂ : 𝒞) (f : C₁ ⟶ C₂) (s : D.obj (op C₂)) :
    Sigma.ι (fun p : CoeqDomIdx.{w} D ↦ F.obj p.1) ⟨C₁, C₂, f, s⟩ ≫ coeqRight F D =
      Sigma.ι (fun q : CoeqCodIdx.{w} D ↦ F.obj q.1) ⟨C₁, D.map f.op s⟩ := by simp [coeqRight]

/-- The cocone over `CostructuredArrow.proj uliftYoneda.{w} D ⋙ F` whose vertex is the
coequalizer `coequalizer (coeqLeft F D) (coeqRight F D)`. -/
@[simps]
noncomputable def coequalizerCocone (F : 𝒞 ⥤ ℰ) (D : 𝒞ᵒᵖ ⥤ Type (max w v₁))
    [HasCoproducts.{max u₁ w v₁} ℰ] [HasCoequalizers ℰ] :
    Cocone (CostructuredArrow.proj uliftYoneda.{w} D ⋙ F) where
  pt := coequalizer (coeqLeft F D) (coeqRight F D)
  ι :=
    { app := fun X ↦
        Sigma.ι (fun q : CoeqCodIdx.{w} D ↦ F.obj q.1)
          ⟨X.left, uliftYonedaEquiv.{w} X.hom⟩ ≫
          coequalizer.π (coeqLeft F D) (coeqRight F D)
      naturality := fun X Y g ↦ by
        dsimp
        rw [Category.comp_id, ← iota_coeqLeft_assoc F D X.left Y.left g.left
          (uliftYonedaEquiv.{w} Y.hom), coequalizer.condition, iota_coeqRight_assoc]
        congr 2
        have hw : uliftYoneda.{w}.map g.left ≫ Y.hom = X.hom := CostructuredArrow.w g
        rw [uliftYonedaEquiv_naturality.{w} Y.hom g.left.op, Quiver.Hom.unop_op, hw] }

/-- `Lem:CoequalizerFormula`: the coequalizer cocone `coequalizerCocone F D` is a colimit cocone
for `CostructuredArrow.proj uliftYoneda.{w} D ⋙ F`. -/
noncomputable def isColimitCoequalizerCocone (F : 𝒞 ⥤ ℰ) (D : 𝒞ᵒᵖ ⥤ Type (max w v₁))
    [HasCoproducts.{max u₁ w v₁} ℰ] [HasCoequalizers ℰ] :
    IsColimit (coequalizerCocone F D) where
  desc t := coequalizer.desc
    (Sigma.desc fun q : CoeqCodIdx.{w} D ↦
      t.ι.app (CostructuredArrow.mk (uliftYonedaEquiv.{w}.symm q.2)))
    (Sigma.hom_ext _ _ fun ⟨C₁, C₂, f, s⟩ ↦ by
      simp only [iota_coeqLeft_assoc, iota_coeqRight_assoc, Sigma.ι_comp_desc]
      let φ : CostructuredArrow.mk (uliftYonedaEquiv.{w}.symm (D.map f.op s)) ⟶
          CostructuredArrow.mk (uliftYonedaEquiv.{w}.symm s) :=
        CostructuredArrow.homMk f (uliftYonedaEquiv_symm_naturality_left f D s)
      simpa [φ] using t.w φ)
  fac t X := by
    dsimp [coequalizerCocone]
    rw [Category.assoc, coequalizer.π_desc, Sigma.ι_comp_desc,
      Equiv.symm_apply_apply (uliftYonedaEquiv.{w}) X.hom]; rfl
  uniq t m hm := by
    let m' : coequalizer (coeqLeft F D) (coeqRight F D) ⟶ t.pt := m
    change m' = _
    refine coequalizer.hom_ext (Sigma.hom_ext _ _ fun ⟨C', s⟩ ↦ ?_)
    rw [coequalizer.π_desc, Sigma.ι_comp_desc]
    have hX := hm (CostructuredArrow.mk (uliftYonedaEquiv.{w}.symm s))
    change (Sigma.ι (fun q : CoeqCodIdx.{w} D ↦ F.obj q.1)
        ⟨C', uliftYonedaEquiv.{w} (uliftYonedaEquiv.{w}.symm s)⟩ ≫
        coequalizer.π (coeqLeft F D) (coeqRight F D)) ≫ m' = _ at hX
    rw [Equiv.apply_symm_apply, Category.assoc] at hX; exact hX

/-- Explicit isomorphism between `colimit (CostructuredArrow.proj uliftYoneda.{w} D ⋙ F)` and
`coequalizer (coeqLeft F D) (coeqRight F D)` (`Lem:CoequalizerFormula`). -/
noncomputable def colimitCostructuredArrowYonedaIsoCoequalizer (F : 𝒞 ⥤ ℰ)
    (D : 𝒞ᵒᵖ ⥤ Type (max w v₁)) [HasCoproducts.{max u₁ w v₁} ℰ] [HasCoequalizers ℰ]
    [HasColimit (CostructuredArrow.proj uliftYoneda.{w} D ⋙ F)] :
    colimit (CostructuredArrow.proj uliftYoneda.{w} D ⋙ F) ≅
      coequalizer (coeqLeft F D) (coeqRight F D) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (isColimitCoequalizerCocone F D)

/-- Induced morphism between coequalizers associated to a natural transformation `α : D ⟶ D'`
(`Lem:CoequalizerFormula`). -/
noncomputable def coeqMap (F : 𝒞 ⥤ ℰ) {D D' : 𝒞ᵒᵖ ⥤ Type (max w v₁)} (α : D ⟶ D')
    [HasCoproducts.{max u₁ w v₁} ℰ] [HasCoequalizers ℰ] :
    coequalizer (coeqLeft F D) (coeqRight F D) ⟶
      coequalizer (coeqLeft F D') (coeqRight F D') :=
  let hMap : (∐ fun q : CoeqCodIdx.{w} D ↦ F.obj q.1) ⟶
      (∐ fun q : CoeqCodIdx.{w} D' ↦ F.obj q.1) :=
    Sigma.desc fun q ↦ Sigma.ι (fun r : CoeqCodIdx.{w} D' ↦ F.obj r.1) ⟨q.1, α.app (op q.1) q.2⟩
  let kMap : (∐ fun p : CoeqDomIdx.{w} D ↦ F.obj p.1) ⟶
      (∐ fun p : CoeqDomIdx.{w} D' ↦ F.obj p.1) :=
    Sigma.desc fun p ↦ Sigma.ι (fun r : CoeqDomIdx.{w} D' ↦ F.obj r.1)
      ⟨p.1, p.2.1, p.2.2.1, α.app (op p.2.1) p.2.2.2⟩
  have hL : coeqLeft F D ≫ hMap = kMap ≫ coeqLeft F D' :=
    Sigma.hom_ext _ _ fun ⟨C₁, C₂, f, s⟩ ↦ by simp [hMap, kMap]
  have hR : coeqRight F D ≫ hMap = kMap ≫ coeqRight F D' :=
    Sigma.hom_ext _ _ fun ⟨C₁, C₂, f, s⟩ ↦ by
      simp only [iota_coeqRight_assoc, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc,
        iota_coeqRight, hMap, kMap]
      have hnat := ConcreteCategory.congr_hom (α.naturality f.op) s; dsimp at hnat; rw [hnat]
  coequalizer.desc (hMap ≫ coequalizer.π (coeqLeft F D') (coeqRight F D')) (by
    rw [reassoc_of% hL, reassoc_of% hR, coequalizer.condition])

/-- Morphism action formula `e ∘ π ∘ ι_{C, s} = π' ∘ ι_{C, α_C(s)}` in `Lem:CoequalizerFormula`. -/
@[reassoc (attr := simp)]
theorem coeqMap_ι_π (F : 𝒞 ⥤ ℰ) {D D' : 𝒞ᵒᵖ ⥤ Type (max w v₁)} (α : D ⟶ D')
    [HasCoproducts.{max u₁ w v₁} ℰ] [HasCoequalizers ℰ] (C' : 𝒞) (s : D.obj (op C')) :
    Sigma.ι (fun q : CoeqCodIdx.{w} D ↦ F.obj q.1) ⟨C', s⟩ ≫
        coequalizer.π (coeqLeft F D) (coeqRight F D) ≫ coeqMap F α =
      Sigma.ι (fun q : CoeqCodIdx.{w} D' ↦ F.obj q.1) ⟨C', α.app (op C') s⟩ ≫
        coequalizer.π (coeqLeft F D') (coeqRight F D') := by simp [coeqMap]

theorem pointwiseLeftKanExtension_map_coeq_comm (F : 𝒞 ⥤ ℰ)
    [HasCoproducts.{max u₁ w v₁} ℰ] [HasCoequalizers ℰ]
    [uliftYoneda.{w}.HasPointwiseLeftKanExtension F]
    {D D' : 𝒞ᵒᵖ ⥤ Type (max w v₁)} (α : D ⟶ D') :
    (colimitCostructuredArrowYonedaIsoCoequalizer F D).inv ≫
        (uliftYoneda.{w}.pointwiseLeftKanExtension F).map α ≫
        (colimitCostructuredArrowYonedaIsoCoequalizer F D').hom =
      coeqMap F α := by
  refine coequalizer.hom_ext (Sigma.hom_ext _ _ fun ⟨C', s⟩ ↦ ?_)
  rw [coeqMap_ι_π]
  let x : CostructuredArrow uliftYoneda.{w} D :=
    CostructuredArrow.mk (uliftYonedaEquiv.{w}.symm s)
  let y : CostructuredArrow uliftYoneda.{w} D' :=
    CostructuredArrow.mk (uliftYonedaEquiv.{w}.symm (α.app (op C') s))
  have h12 : (Sigma.ι (fun q : CoeqCodIdx.{w} D ↦ F.obj q.1) ⟨C', s⟩ ≫
      coequalizer.π (coeqLeft F D) (coeqRight F D)) ≫
      (colimitCostructuredArrowYonedaIsoCoequalizer F D).inv =
      colimit.ι (CostructuredArrow.proj uliftYoneda.{w} D ⋙ F) x := by
    have hb := IsColimit.comp_coconePointUniqueUpToIso_inv (colimit.isColimit _)
      (isColimitCoequalizerCocone F D) x
    change _ = colimit.ι (CostructuredArrow.proj uliftYoneda.{w} D ⋙ F) x at hb
    refine Eq.trans ?_ hb; dsimp [x, coequalizerCocone]; rw [Equiv.apply_symm_apply]; rfl
  have h3 : colimit.ι (CostructuredArrow.proj uliftYoneda.{w} D ⋙ F) x ≫
      (uliftYoneda.{w}.pointwiseLeftKanExtension F).map α =
      colimit.ι (CostructuredArrow.proj uliftYoneda.{w} D' ⋙ F) y := by
    let φ : (CostructuredArrow.map α).obj x ⟶ y := CostructuredArrow.homMk (𝟙 C') (by
      dsimp [x, y]; rw [CategoryTheory.Functor.map_id, Category.id_comp]
      exact (uliftYonedaEquiv_symm_comp s α).symm)
    have hw := (colimit.w (CostructuredArrow.proj uliftYoneda.{w} D' ⋙ F) φ).symm
    change _ = F.map (𝟙 C') ≫ _ at hw
    rw [F.map_id, Category.id_comp] at hw
    exact (colimit.ι_desc _ x).trans hw
  have h5 : colimit.ι (CostructuredArrow.proj uliftYoneda.{w} D' ⋙ F) y ≫
      (colimitCostructuredArrowYonedaIsoCoequalizer F D').hom =
      Sigma.ι (fun q : CoeqCodIdx.{w} D' ↦ F.obj q.1) ⟨C', α.app (op C') s⟩ ≫
        coequalizer.π (coeqLeft F D') (coeqRight F D') := by
    have hc := IsColimit.comp_coconePointUniqueUpToIso_hom
      (colimit.isColimit _) (isColimitCoequalizerCocone F D') y
    dsimp [y, coequalizerCocone] at hc; rwa [Equiv.apply_symm_apply] at hc
  let i₀ := Sigma.ι (fun q : CoeqCodIdx.{w} D ↦ F.obj q.1) ⟨C', s⟩
  let p₀ := coequalizer.π (coeqLeft F D) (coeqRight F D)
  let f₂ := (colimitCostructuredArrowYonedaIsoCoequalizer F D).inv
  let f₃ := (uliftYoneda.{w}.pointwiseLeftKanExtension F).map α
  let f₄ := (colimitCostructuredArrowYonedaIsoCoequalizer F D').hom
  exact (Category.assoc i₀ p₀ (f₂ ≫ f₃ ≫ f₄)).symm.trans
    ((Category.assoc (i₀ ≫ p₀) f₂ (f₃ ≫ f₄)).symm.trans ((congrArg (· ≫ (f₃ ≫ f₄)) h12).trans
      ((Category.assoc (colimit.ι _ x) f₃ f₄).symm.trans ((congrArg (· ≫ f₄) h3).trans h5))))

@[reassoc]
theorem pointwiseLeftKanExtension_map_ι_π (F : 𝒞 ⥤ ℰ)
    [HasCoproducts.{max u₁ w v₁} ℰ] [HasCoequalizers ℰ]
    [uliftYoneda.{w}.HasPointwiseLeftKanExtension F]
    {D D' : 𝒞ᵒᵖ ⥤ Type (max w v₁)} (α : D ⟶ D') (C' : 𝒞) (s : D.obj (op C')) :
    Sigma.ι (fun q : CoeqCodIdx.{w} D ↦ F.obj q.1) ⟨C', s⟩ ≫
        coequalizer.π (coeqLeft F D) (coeqRight F D) ≫
        (colimitCostructuredArrowYonedaIsoCoequalizer F D).inv ≫
        (uliftYoneda.{w}.pointwiseLeftKanExtension F).map α ≫
        (colimitCostructuredArrowYonedaIsoCoequalizer F D').hom =
      Sigma.ι (fun q : CoeqCodIdx.{w} D' ↦ F.obj q.1) ⟨C', α.app (op C') s⟩ ≫
        coequalizer.π (coeqLeft F D') (coeqRight F D') := by
  rw [pointwiseLeftKanExtension_map_coeq_comm, coeqMap_ι_π]

/-! ### Restriction to a Full Subcategory (`Rem:CoequalizerFormula`) -/

section SubcatYoneda

variable (S : ObjectProperty (𝒞ᵒᵖ ⥤ Type (max w v₁)))
  (hY : ∀ X : 𝒞, S (uliftYoneda.{w}.obj X))

/-- Restricted Yoneda embedding `y_S : 𝒞 ⥤ S.FullSubcategory` when `S` contains the Yoneda
image (`Rem:CoequalizerFormula`, `Prop:KanExtYonedaSubcat`). -/
@[implicit_reducible]
def subcatYoneda : 𝒞 ⥤ S.FullSubcategory := S.lift uliftYoneda.{w} hY

@[simp]
lemma subcatYoneda_obj_obj (X : 𝒞) :
    ((subcatYoneda S hY).obj X).obj = uliftYoneda.{w}.obj X := rfl

@[simp]
lemma subcatYoneda_map_hom {X Y : 𝒞} (f : X ⟶ Y) :
    ((subcatYoneda S hY).map f).hom = uliftYoneda.{w}.map f := rfl

/-- Canonical equivalence
`CostructuredArrow (subcatYoneda S hY) D ≌ CostructuredArrow uliftYoneda D.obj`
coming from fullness and faithfulness of `S.ι` (`Rem:CoequalizerFormula`). -/
@[implicit_reducible]
def costructuredArrowSubcatYonedaEquiv (D : S.FullSubcategory) :
    CostructuredArrow (subcatYoneda S hY) D ≌ CostructuredArrow uliftYoneda.{w} D.obj where
  functor :=
    { obj := fun X ↦ CostructuredArrow.mk X.hom.hom
      map := fun f ↦ CostructuredArrow.homMk f.left
        (congrArg InducedCategory.Hom.hom (CostructuredArrow.w f)) }
  inverse :=
    { obj := fun Y ↦ CostructuredArrow.mk (ObjectProperty.homMk Y.hom)
      map := fun g ↦ CostructuredArrow.homMk g.left
        (ObjectProperty.hom_ext S (CostructuredArrow.w g)) }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The coequalizer cocone over `CostructuredArrow.proj (subcatYoneda S hY) D ⋙ F`
(`Rem:CoequalizerFormula`). -/
@[simps]
noncomputable def subcatCoequalizerCocone (F : 𝒞 ⥤ ℰ) (D : S.FullSubcategory)
    [HasCoproducts.{max u₁ w v₁} ℰ] [HasCoequalizers ℰ] :
    Cocone (CostructuredArrow.proj (subcatYoneda S hY) D ⋙ F) where
  pt := coequalizer (coeqLeft F D.obj) (coeqRight F D.obj)
  ι :=
    { app := fun X ↦ Sigma.ι (fun q : CoeqCodIdx.{w} D.obj ↦ F.obj q.1)
          ⟨X.left, uliftYonedaEquiv.{w} X.hom.hom⟩ ≫
          coequalizer.π (coeqLeft F D.obj) (coeqRight F D.obj)
      naturality := fun X Y g ↦ by
        dsimp; rw [Category.comp_id]
        exact (coequalizerCocone F D.obj).w
          ((costructuredArrowSubcatYonedaEquiv S hY D).functor.map g) }

/-- `Rem:CoequalizerFormula`: `subcatCoequalizerCocone S hY F D` is a colimit cocone for
`CostructuredArrow.proj (subcatYoneda S hY) D ⋙ F`. -/
noncomputable def isColimitSubcatCoequalizerCocone (F : 𝒞 ⥤ ℰ) (D : S.FullSubcategory)
    [HasCoproducts.{max u₁ w v₁} ℰ] [HasCoequalizers ℰ] :
    IsColimit (subcatCoequalizerCocone S hY F D) :=
  (IsColimit.equivOfNatIsoOfIso
    (Functor.associator (costructuredArrowSubcatYonedaEquiv S hY D).functor
      (CostructuredArrow.proj uliftYoneda.{w} D.obj) F).symm
    ((coequalizerCocone F D.obj).whisker (costructuredArrowSubcatYonedaEquiv S hY D).functor)
    (subcatCoequalizerCocone S hY F D)
    (Cocone.ext (Iso.refl _) (fun X ↦ by
      dsimp [coequalizerCocone, subcatCoequalizerCocone, costructuredArrowSubcatYonedaEquiv]
      rw [Category.id_comp, Category.comp_id]))).toFun
    ((isColimitCoequalizerCocone F D.obj).whiskerEquivalence
      (costructuredArrowSubcatYonedaEquiv S hY D))

lemma hasColimit_proj_subcatYoneda (F : 𝒞 ⥤ ℰ) (D : S.FullSubcategory)
    [HasCoproducts.{max u₁ w v₁} ℰ] [HasCoequalizers ℰ] :
    HasColimit (CostructuredArrow.proj (subcatYoneda S hY) D ⋙ F) :=
  HasColimit.mk ⟨_, isColimitSubcatCoequalizerCocone S hY F D⟩

/-- `Rem:CoequalizerFormula`: `colimit (CostructuredArrow.proj (subcatYoneda S hY) D ⋙ F)` is
canonically isomorphic to `coequalizer (coeqLeft F D.obj) (coeqRight F D.obj)`. -/
noncomputable def colimitSubcatYonedaIsoCoequalizer (F : 𝒞 ⥤ ℰ) (D : S.FullSubcategory)
    [HasCoproducts.{max u₁ w v₁} ℰ] [HasCoequalizers ℰ]
    [HasColimit (CostructuredArrow.proj (subcatYoneda S hY) D ⋙ F)] :
    colimit (CostructuredArrow.proj (subcatYoneda S hY) D ⋙ F) ≅
      coequalizer (coeqLeft F D.obj) (coeqRight F D.obj) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (isColimitSubcatCoequalizerCocone S hY F D)

theorem pointwiseLeftKanExtensionSubcat_map_coeq_comm (F : 𝒞 ⥤ ℰ)
    [HasCoproducts.{max u₁ w v₁} ℰ] [HasCoequalizers ℰ]
    [(subcatYoneda S hY).HasPointwiseLeftKanExtension F]
    {D D' : S.FullSubcategory} (α : D ⟶ D') :
    (colimitSubcatYonedaIsoCoequalizer S hY F D).inv ≫
        ((subcatYoneda S hY).pointwiseLeftKanExtension F).map α ≫
        (colimitSubcatYonedaIsoCoequalizer S hY F D').hom =
      coeqMap F α.hom := by
  refine coequalizer.hom_ext (Sigma.hom_ext _ _ fun ⟨C', s⟩ ↦ ?_)
  rw [coeqMap_ι_π]
  let x : CostructuredArrow (subcatYoneda S hY) D :=
    CostructuredArrow.mk (ObjectProperty.homMk (uliftYonedaEquiv.{w}.symm s))
  let y : CostructuredArrow (subcatYoneda S hY) D' :=
    CostructuredArrow.mk (ObjectProperty.homMk (uliftYonedaEquiv.{w}.symm (α.hom.app (op C') s)))
  have h12 : (Sigma.ι (fun q : CoeqCodIdx.{w} D.obj ↦ F.obj q.1) ⟨C', s⟩ ≫
      coequalizer.π (coeqLeft F D.obj) (coeqRight F D.obj)) ≫
      (colimitSubcatYonedaIsoCoequalizer S hY F D).inv =
      colimit.ι (CostructuredArrow.proj (subcatYoneda S hY) D ⋙ F) x := by
    have hb := IsColimit.comp_coconePointUniqueUpToIso_inv (colimit.isColimit _)
      (isColimitSubcatCoequalizerCocone S hY F D) x
    change _ = colimit.ι (CostructuredArrow.proj (subcatYoneda S hY) D ⋙ F) x at hb
    refine Eq.trans ?_ hb; dsimp [x, subcatCoequalizerCocone]; rw [Equiv.apply_symm_apply]; rfl
  have h3 : colimit.ι (CostructuredArrow.proj (subcatYoneda S hY) D ⋙ F) x ≫
      ((subcatYoneda S hY).pointwiseLeftKanExtension F).map α =
      colimit.ι (CostructuredArrow.proj (subcatYoneda S hY) D' ⋙ F) y := by
    let φ : (CostructuredArrow.map α).obj x ⟶ y := CostructuredArrow.homMk (𝟙 C')
      (ObjectProperty.hom_ext S (by
        dsimp [x, y, subcatYoneda]; rw [CategoryTheory.Functor.map_id, Category.id_comp]
        exact (uliftYonedaEquiv_symm_comp s α.hom).symm))
    have hw := (colimit.w (CostructuredArrow.proj (subcatYoneda S hY) D' ⋙ F) φ).symm
    change _ = F.map (𝟙 C') ≫ _ at hw
    rw [F.map_id, Category.id_comp] at hw
    exact (colimit.ι_desc _ x).trans hw
  have h5 : colimit.ι (CostructuredArrow.proj (subcatYoneda S hY) D' ⋙ F) y ≫
      (colimitSubcatYonedaIsoCoequalizer S hY F D').hom =
      Sigma.ι (fun q : CoeqCodIdx.{w} D'.obj ↦ F.obj q.1) ⟨C', α.hom.app (op C') s⟩ ≫
        coequalizer.π (coeqLeft F D'.obj) (coeqRight F D'.obj) := by
    have hc := IsColimit.comp_coconePointUniqueUpToIso_hom
      (colimit.isColimit _) (isColimitSubcatCoequalizerCocone S hY F D') y
    dsimp [y, subcatCoequalizerCocone] at hc; rwa [Equiv.apply_symm_apply] at hc
  let i₀ := Sigma.ι (fun q : CoeqCodIdx.{w} D.obj ↦ F.obj q.1) ⟨C', s⟩
  let p₀ := coequalizer.π (coeqLeft F D.obj) (coeqRight F D.obj)
  let f₂ := (colimitSubcatYonedaIsoCoequalizer S hY F D).inv
  let f₃ := ((subcatYoneda S hY).pointwiseLeftKanExtension F).map α
  let f₄ := (colimitSubcatYonedaIsoCoequalizer S hY F D').hom
  exact (Category.assoc i₀ p₀ (f₂ ≫ f₃ ≫ f₄)).symm.trans
    ((Category.assoc (i₀ ≫ p₀) f₂ (f₃ ≫ f₄)).symm.trans ((congrArg (· ≫ (f₃ ≫ f₄)) h12).trans
      ((Category.assoc (colimit.ι _ x) f₃ f₄).symm.trans ((congrArg (· ≫ f₄) h3).trans h5))))

end SubcatYoneda

end CoequalizerFormula

/-! ### Left Kan Extension Adjunction (`Prop:KanExtYoneda`, `Prop:KanExtYonedaSubcat`) -/

section KanExtAdjunction

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] {ℰ : Type u₂} [Category.{v₂} ℰ]

/-- `Prop:KanExtYoneda` (`Riehl Remark 6.5.9`): along the full Yoneda embedding `uliftYoneda`,
the pointwise left Kan extension of `F : 𝒞 ⥤ ℰ` is left adjoint to the restricted singular nerve
`Presheaf.restrictedULiftYoneda F`. -/
noncomputable def kanExtYonedaAdjunction (F : 𝒞 ⥤ ℰ)
    [uliftYoneda.{max w v₂}.HasPointwiseLeftKanExtension F] :
    uliftYoneda.{max w v₂}.pointwiseLeftKanExtension F ⊣
      Presheaf.restrictedULiftYoneda.{max w v₁} F :=
  Presheaf.restrictedULiftYonedaAdjunction
    (uliftYoneda.{max w v₂}.pointwiseLeftKanExtensionUnit F)

section Subcat

variable (F : 𝒞 ⥤ ℰ) (S : ObjectProperty (𝒞ᵒᵖ ⥤ Type (max w v₁ v₂)))
  (hY : ∀ X : 𝒞, S (uliftYoneda.{max w v₂}.obj X))
  (hR : ∀ E' : ℰ, S ((Presheaf.restrictedULiftYoneda.{max w v₁} F).obj E'))

/-- Restricted left Kan extension `Lan_{y_S} F : S.FullSubcategory ⥤ ℰ` constructed from
pointwise `CostructuredArrow.proj` colimits without global cocompleteness of `ℰ`. -/
noncomputable abbrev lanSubcatYoneda
    [(subcatYoneda.{max w v₂, v₁, u₁} S hY).HasPointwiseLeftKanExtension F] :
    S.FullSubcategory ⥤ ℰ :=
  (subcatYoneda.{max w v₂, v₁, u₁} S hY).pointwiseLeftKanExtension F

/-- Restricted singular nerve `R_S : ℰ ⥤ S.FullSubcategory` sending `E' ↦ Hom_ℰ(F(-), E')`. -/
@[implicit_reducible]
def restrictedNerveSubcat : ℰ ⥤ S.FullSubcategory :=
  S.lift (Presheaf.restrictedULiftYoneda.{max w v₁} F) hR

@[simp]
lemma restrictedNerveSubcat_obj_obj (E' : ℰ) :
    ((restrictedNerveSubcat F S hR).obj E').obj =
      (Presheaf.restrictedULiftYoneda.{max w v₁} F).obj E' := rfl

@[simp]
lemma restrictedNerveSubcat_map_hom {E₁ E₂ : ℰ} (e : E₁ ⟶ E₂) :
    ((restrictedNerveSubcat F S hR).map e).hom =
      (Presheaf.restrictedULiftYoneda.{max w v₁} F).map e := rfl

/-- Explicit map `φ_{S', E'}` from `S' ⟶ R_S E'` to cocones on
`CostructuredArrow.proj y_S S' ⋙ F` with nadir `E'` (`Prop:KanExtYonedaSubcat`, step 3). -/
def homToNerveToCocone {S' : S.FullSubcategory} {E' : ℰ}
    (α : S' ⟶ (restrictedNerveSubcat F S hR).obj E') :
    CostructuredArrow.proj (subcatYoneda.{max w v₂, v₁, u₁} S hY) S' ⋙ F ⟶
      (Functor.const
        (CostructuredArrow (subcatYoneda.{max w v₂, v₁, u₁} S hY) S')).obj E' where
  app g := (α.hom.app (op g.left) (uliftYonedaEquiv.{max w v₂} g.hom.hom)).down
  naturality {g₁ g₂} c := by
    dsimp; rw [Category.comp_id]
    have hnat := ConcreteCategory.congr_hom (α.hom.naturality c.left.op)
      (uliftYonedaEquiv.{max w v₂} g₂.hom.hom)
    dsimp [restrictedNerveSubcat] at hnat
    have hw : uliftYoneda.{max w v₂}.map c.left ≫ g₂.hom.hom = g₁.hom.hom :=
      congrArg InducedCategory.Hom.hom (CostructuredArrow.w c)
    have hdown := congrArg ULift.down hnat
    dsimp at hdown
    rw [← hdown, uliftYonedaEquiv_naturality.{max w v₂} g₂.hom.hom c.left.op,
      Quiver.Hom.unop_op, hw]

/-- Explicit inverse map `ψ_{S', E'}` from cocones on `CostructuredArrow.proj y_S S' ⋙ F` with
nadir `E'` to `S' ⟶ R_S E'` (`Prop:KanExtYonedaSubcat`, step 3). -/
def coconeToHomToNerve {S' : S.FullSubcategory} {E' : ℰ}
    (η : CostructuredArrow.proj (subcatYoneda.{max w v₂, v₁, u₁} S hY) S' ⋙ F ⟶
      (Functor.const
        (CostructuredArrow (subcatYoneda.{max w v₂, v₁, u₁} S hY) S')).obj E') :
    S' ⟶ (restrictedNerveSubcat F S hR).obj E' :=
  ObjectProperty.homMk
    { app := fun X ↦ ↾fun s ↦ ULift.up
        (η.app (CostructuredArrow.mk (ObjectProperty.homMk (uliftYonedaEquiv.{max w v₂}.symm s))))
      naturality := fun {X Y} c ↦ by
        ext s; apply ULift.down_injective; dsimp
        let ν₂ : (subcatYoneda.{max w v₂, v₁, u₁} S hY).obj X.unop ⟶ S' :=
          ObjectProperty.homMk (uliftYonedaEquiv.{max w v₂}.symm s)
        let ν₁ : (subcatYoneda.{max w v₂, v₁, u₁} S hY).obj Y.unop ⟶ S' :=
          ObjectProperty.homMk (uliftYonedaEquiv.{max w v₂}.symm (S'.obj.map c s))
        let φ : CostructuredArrow.mk ν₁ ⟶ CostructuredArrow.mk ν₂ :=
          CostructuredArrow.homMk c.unop (ObjectProperty.hom_ext S (by
            simpa [ν₁, ν₂] using (uliftYonedaEquiv_symm_map.{max w v₂} c s).symm))
        have hη := η.naturality φ; dsimp [φ] at hη; rw [Category.comp_id] at hη; exact hη.symm }

/-- First bijection `(S' ⟶ R_S E') ≃ Cocone(F P^{S'}, E')` in `Prop:KanExtYonedaSubcat`
equation (1). -/
@[simps]
def homToNerveEquivCocone (S' : S.FullSubcategory) (E' : ℰ) :
    (S' ⟶ (restrictedNerveSubcat F S hR).obj E') ≃
      (CostructuredArrow.proj (subcatYoneda.{max w v₂, v₁, u₁} S hY) S' ⋙ F ⟶
        (Functor.const
          (CostructuredArrow (subcatYoneda.{max w v₂, v₁, u₁} S hY) S')).obj E') where
  toFun := homToNerveToCocone F S hY hR
  invFun := coconeToHomToNerve F S hY hR
  left_inv α := by
    apply ObjectProperty.hom_ext S; ext X s; apply ULift.down_injective
    dsimp [coconeToHomToNerve, homToNerveToCocone, CostructuredArrow.mk, ObjectProperty.homMk]
    rw [Equiv.apply_symm_apply]
  right_inv η := by
    ext g; dsimp [coconeToHomToNerve, homToNerveToCocone, subcatYoneda]
    rw [Equiv.symm_apply_apply]; rfl

lemma homToNerveEquivCocone_naturality_left {S₁ S₂ : S.FullSubcategory} (β : S₁ ⟶ S₂) (E' : ℰ)
    (α : S₂ ⟶ (restrictedNerveSubcat F S hR).obj E')
    (g : CostructuredArrow (subcatYoneda.{max w v₂, v₁, u₁} S hY) S₁) :
    (homToNerveEquivCocone F S hY hR S₁ E' (β ≫ α)).app g =
      (homToNerveEquivCocone F S hY hR S₂ E' α).app ((CostructuredArrow.map β).obj g) := rfl

lemma homToNerveEquivCocone_naturality_right (S' : S.FullSubcategory) {E₁ E₂ : ℰ} (e : E₁ ⟶ E₂)
    (α : S' ⟶ (restrictedNerveSubcat F S hR).obj E₁)
    (g : CostructuredArrow (subcatYoneda.{max w v₂, v₁, u₁} S hY) S') :
    (homToNerveEquivCocone F S hY hR S' E₂ (α ≫ (restrictedNerveSubcat F S hR).map e)).app g =
      (homToNerveEquivCocone F S hY hR S' E₁ α).app g ≫ e := rfl

/-- Composite hom-bijection `(Lan_{y_S} F S' ⟶ E') ≃ (S' ⟶ R_S E')` in
`Prop:KanExtYonedaSubcat` equation (1). -/
noncomputable def kanExtSubcatHomEquiv
    [(subcatYoneda.{max w v₂, v₁, u₁} S hY).HasPointwiseLeftKanExtension F]
    (S' : S.FullSubcategory) (E' : ℰ) :
    ((lanSubcatYoneda F S hY).obj S' ⟶ E') ≃ (S' ⟶ (restrictedNerveSubcat F S hR).obj E') :=
  (colimit.isColimit
    (CostructuredArrow.proj (subcatYoneda.{max w v₂, v₁, u₁} S hY) S' ⋙ F)).homEquiv.trans
    (homToNerveEquivCocone F S hY hR S' E').symm

/-- `Prop:KanExtYonedaSubcat`: when `S` contains the Yoneda image `hY` and the restricted nerve
`hR`, and `CostructuredArrow.proj y_S S' ⋙ F` has a colimit for each `S' : S.FullSubcategory`,
`Lan_{y_S} F` is left adjoint to `R_S`. -/
noncomputable def kanExtYonedaSubcatAdjunction
    [(subcatYoneda.{max w v₂, v₁, u₁} S hY).HasPointwiseLeftKanExtension F] :
    lanSubcatYoneda F S hY ⊣ restrictedNerveSubcat F S hR :=
  Adjunction.mkOfHomEquiv
    { homEquiv := kanExtSubcatHomEquiv F S hY hR
      homEquiv_naturality_left_symm := fun {S₁ S₂ E'} β α ↦ by
        refine colimit.hom_ext fun g ↦ ?_
        dsimp [kanExtSubcatHomEquiv, lanSubcatYoneda]
        rw [Functor.pointwiseLeftKanExtension_map]
        erw [colimit.ι_desc_assoc, (colimit.isColimit _).ι_app_homEquiv_symm,
          (colimit.isColimit _).ι_app_homEquiv_symm]
        exact homToNerveEquivCocone_naturality_left F S hY hR β E' α g
      homEquiv_naturality_right := fun {S' E₁ E₂} f e ↦ by
        apply (homToNerveEquivCocone F S hY hR S' E₂).injective
        ext g
        have hL := (homToNerveEquivCocone F S hY hR S' E₂).apply_symm_apply
          ((colimit.isColimit _).homEquiv (f ≫ e))
        have hR' := (homToNerveEquivCocone F S hY hR S' E₁).apply_symm_apply
          ((colimit.isColimit _).homEquiv f)
        change (homToNerveEquivCocone F S hY hR S' E₂)
          (kanExtSubcatHomEquiv F S hY hR S' E₂ (f ≫ e)) = _ at hL
        change (homToNerveEquivCocone F S hY hR S' E₁)
          (kanExtSubcatHomEquiv F S hY hR S' E₁ f) = _ at hR'
        rw [congrArg (fun η ↦ η.app g) hL, homToNerveEquivCocone_naturality_right,
          congrArg (fun η ↦ η.app g) hR']
        exact (Category.assoc (colimit.ι _ g) f e).symm }

/-- Specialization of `Prop:KanExtYonedaSubcat` to `S = ⊤` recovering `Prop:KanExtYoneda` on
`⊤.FullSubcategory`. -/
noncomputable def kanExtYonedaTopAdjunction
    [(subcatYoneda.{max w v₂, v₁, u₁} (⊤ : ObjectProperty (𝒞ᵒᵖ ⥤ Type (max w v₁ v₂)))
      (fun _ ↦ trivial)).HasPointwiseLeftKanExtension F] :
    lanSubcatYoneda F (⊤ : ObjectProperty (𝒞ᵒᵖ ⥤ Type (max w v₁ v₂))) (fun _ ↦ trivial) ⊣
      restrictedNerveSubcat F (⊤ : ObjectProperty _) (fun _ ↦ trivial) :=
  kanExtYonedaSubcatAdjunction F ⊤ (fun _ ↦ trivial) (fun _ ↦ trivial)

end Subcat

end KanExtAdjunction

end Papers.arxiv_2603_03375
