module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Wegmann, "The Theory behind UMAP?",
   arXiv:2603.03375 (v1), https://arxiv.org/abs/2603.03375v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Papers.arxiv_2603_03375.CategoricalKan
public import Papers.arxiv_2603_03375.ValuedSets

/-!
# Simplicial Valued Sets (Section 3.3)

Formalizes Section 3.3 of David Wegmann, *"The Theory behind UMAP?"* (`arXiv:2603.03375v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `SimpCValCat`, `USValCat`, `USValNoBotCat`, `usvalEquivUSValNoBot`: simplicial classical and
  sheaf-theoretic `L`-valued sets and bottomless equivalence.
* `smFunctor`, `scFunctor`, `equivSimpCValUSVal`, `SFuzCat`, `SNSetCat`: main equivalence
  `SimpCValCat L ≌ USValCat L` via `equivCValVal` and `restrictedCurrying`.
* `simplicialSetKanAdjunction`, `usvalYonedaNoBot`, `usvalYoneda`, `simplicialNerve`,
  `simplicialLan`, `simplicialKanAdjunction`: Yoneda and valued Yoneda simplicial Kan-extension
  adjunctions.

## Source correspondence

* `Rem:KanAlongYoneda` (`simplicialSetKanAdjunction`, `sections/ValuedSets.tex:453–461`)
* `Def:SimpValSet`, `Rem:SimpValSet`, `Thm:EquivCValSVal`, `Def:SimpValSetsSpecialCases`,
  `Lem:ValYonedaEmb`, `Cor:SimplicialKanExt` (`sections/ValuedSets.tex:469–575`)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_03375

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.Prod Simplicial

universe u v w u₂ v₂

noncomputable section

/-! ### Left Kan Extension Along the Simplicial Yoneda Embedding (`Rem:KanAlongYoneda`) -/

/-- Every functor `F : SimplexCategory ⥤ ℰ` into a cocomplete category admits a pointwise left
Kan extension along `uliftYoneda : SimplexCategory ⥤ SSet.{v}` (`Rem:KanAlongYoneda`). -/
theorem hasPointwiseLeftKanExtension_simplicialSet
    {ℰ : Type u} [Category.{v} ℰ] [HasColimits ℰ] (F : SimplexCategory ⥤ ℰ) :
    (uliftYoneda.{v} : SimplexCategory ⥤ SSet.{v}).HasPointwiseLeftKanExtension F :=
  have : Small.{v} SimplexCategory := ⟨⟨ULift.{v} SimplexCategory, ⟨Equiv.ulift.symm⟩⟩⟩
  hasPointwiseLeftKanExtension_of_hasColimits.{v} (uliftYoneda.{v} : SimplexCategory ⥤ SSet.{v}) F

/-- `Rem:KanAlongYoneda` (`sections/ValuedSets.tex:453–461`): for any cocomplete category `ℰ` and
`F : SimplexCategory ⥤ ℰ`, instantiating `kanExtYonedaAdjunction` along
`uliftYoneda : SimplexCategory ⥤ SSet.{v}` exhibits the pointwise left Kan extension of `F` as
left adjoint to `Presheaf.restrictedULiftYoneda F`. -/
def simplicialSetKanAdjunction
    {ℰ : Type u} [Category.{v} ℰ] [HasColimits ℰ] (F : SimplexCategory ⥤ ℰ) :
    @Functor.pointwiseLeftKanExtension _ _ _ _ _ _
        (uliftYoneda.{v} : SimplexCategory ⥤ SSet.{v}) F
        (hasPointwiseLeftKanExtension_simplicialSet F) ⊣
      Presheaf.restrictedULiftYoneda.{v} F :=
  let _ := hasPointwiseLeftKanExtension_simplicialSet F
  kanExtYonedaAdjunction.{v} F

/-! ### Simplicial and Uncurried Simplicial Valued Sets (`Def:SimpValSet`, `Rem:SimpValSet`) -/

/-- Category of simplicial classical `L`-valued sets `CVal(L)^{Δᵒᵖ}` (`Def:SimpValSet`). -/
abbrev SimpCValCat (L : Type u) [PartialOrder L] [OrderBot L] : Type (max u (v + 1)) :=
  SimplicialObject (CValCat.{u, v} L)

/-- Presheaf-level predicate characterizing sheaf-theoretic `L`-valued sets on `Lᵒᵖ`. -/
def IsValuedPresheaf {L : Type u} [Order.Frame L] (P : Lᵒᵖ ⥤ Type v) : Prop :=
  IsLocaleSheaf P ∧ ∀ ⦃a b : L⦄ (h : b ≤ a), b ≠ ⊥ → Function.Injective (res P h)

/-- `ObjectProperty` carving out sheaf-theoretic `L`-valued sets inside `Lᵒᵖ ⥤ Type v`. -/
def isValuedPresheafProp (L : Type u) [Order.Frame L] : ObjectProperty (Lᵒᵖ ⥤ Type v) :=
  IsValuedPresheaf

/-- Equivalence between `ValCat L` (sub-subcategory of `SheafCat L`) and the direct presheaf
full subcategory `(isValuedPresheafProp L).FullSubcategory`. -/
@[implicit_reducible]
def valCatEquivValuedPresheaf (L : Type u) [Order.Frame L] :
    ValCat.{u, v} L ≌ (isValuedPresheafProp.{u, v} L).FullSubcategory where
  functor :=
    { obj := fun S ↦ ⟨S.obj.obj, ⟨S.obj.property, S.property⟩⟩
      map := fun α ↦ ObjectProperty.homMk α.hom.hom }
  inverse :=
    { obj := fun P ↦ ⟨⟨P.obj, P.property.1⟩, P.property.2⟩
      map := fun α ↦ ObjectProperty.homMk (ObjectProperty.homMk α.hom) }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Presheaf-level predicate characterizing bottomless `L`-valued sets on `(NonBot L)ᵒᵖ`. -/
def IsNoBotValuedPresheaf {L : Type u} [Order.Frame L]
    (P : (NonBot L)ᵒᵖ ⥤ Type v) : Prop :=
  IsBottomlessSheaf P ∧ ∀ ⦃a b : NonBot L⦄ (h : b ≤ a), Function.Injective (res P h)

/-- `ObjectProperty` carving out bottomless `L`-valued sets inside `(NonBot L)ᵒᵖ ⥤ Type v`. -/
def isNoBotValuedPresheafProp (L : Type u) [Order.Frame L] :
    ObjectProperty ((NonBot L)ᵒᵖ ⥤ Type v) :=
  IsNoBotValuedPresheaf

/-- Equivalence between `ValNoBotCat L` and `(isNoBotValuedPresheafProp L).FullSubcategory`. -/
@[implicit_reducible]
def valNoBotCatEquivNoBotValuedPresheaf (L : Type u) [Order.Frame L] :
    ValNoBotCat.{u, v} L ≌ (isNoBotValuedPresheafProp.{u, v} L).FullSubcategory where
  functor :=
    { obj := fun F ↦ ⟨F.obj.obj, ⟨F.obj.property, F.property⟩⟩
      map := fun α ↦ ObjectProperty.homMk α.hom.hom }
  inverse :=
    { obj := fun P ↦ ⟨⟨P.obj, P.property.1⟩, P.property.2⟩
      map := fun α ↦ ObjectProperty.homMk (ObjectProperty.homMk α.hom) }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Level-slice presheaf `S([n], -) : Pᵒᵖ ⥤ Type v` of `S : (SimplexCategory × P)ᵒᵖ ⥤ Type v`. -/
def usvalSlice {P : Type u} [Preorder P] (S : (SimplexCategory × P)ᵒᵖ ⥤ Type v)
    (n : SimplexCategory) : Pᵒᵖ ⥤ Type v :=
  (Prod.sectR n P).op ⋙ S

@[simp]
theorem usvalSlice_obj {P : Type u} [Preorder P] (S : (SimplexCategory × P)ᵒᵖ ⥤ Type v)
    (n : SimplexCategory) (a : Pᵒᵖ) :
    (usvalSlice S n).obj a = S.obj (op (n, a.unop)) := rfl

@[simp]
theorem usvalSlice_map {P : Type u} [Preorder P] (S : (SimplexCategory × P)ᵒᵖ ⥤ Type v)
    (n : SimplexCategory) {a b : Pᵒᵖ} (f : a ⟶ b) :
    (usvalSlice S n).map f = S.map (𝟙 n ×ₘ f.unop).op := rfl

/-- Uncurried simplicial `L`-valued set predicate: every `S([n], -)` is an `L`-valued set
(`Def:SimpValSet`). -/
def IsUSVal {L : Type u} [Order.Frame L] (S : (SimplexCategory × L)ᵒᵖ ⥤ Type v) : Prop :=
  ∀ n : SimplexCategory, IsValuedPresheaf (usvalSlice S n)

/-- `ObjectProperty` carving out uncurried simplicial `L`-valued sets `USVal(L)`. -/
def isUSValProp (L : Type u) [Order.Frame L] :
    ObjectProperty ((SimplexCategory × L)ᵒᵖ ⥤ Type v) :=
  IsUSVal

@[simp]
theorem isUSValProp_iff {L : Type u} [Order.Frame L]
    (S : (SimplexCategory × L)ᵒᵖ ⥤ Type v) :
    isUSValProp L S ↔ ∀ n : SimplexCategory, IsValuedPresheaf (usvalSlice S n) :=
  Iff.rfl

/-- Category of uncurried simplicial `L`-valued sets `USVal(L)` (`Def:SimpValSet`). -/
abbrev USValCat (L : Type u) [Order.Frame L] : Type (max u (v + 1)) :=
  (isUSValProp.{u, v} L).FullSubcategory

/-- Every `S : USValCat L` gives an `L`-valued set `usvalSliceVal S n : ValCat L` at `[n]`. -/
def usvalSliceVal {L : Type u} [Order.Frame L] (S : USValCat.{u, v} L)
    (n : SimplexCategory) : ValCat.{u, v} L :=
  ⟨⟨usvalSlice S.obj n, (S.property n).1⟩, (S.property n).2⟩

@[simp]
theorem usvalSliceVal_obj_obj {L : Type u} [Order.Frame L] (S : USValCat.{u, v} L)
    (n : SimplexCategory) (a : Lᵒᵖ) :
    (usvalSliceVal S n).obj.obj.obj a = S.obj.obj (op (n, a.unop)) := rfl

/-- Simplicial transition map `S(g, -) : S([m], -) ⟶ S([n], -)` in `ValCat L` for
`g : n ⟶ m` in `SimplexCategory`. -/
def usvalSliceMap {L : Type u} [Order.Frame L] (S : USValCat.{u, v} L)
    {n m : SimplexCategory} (g : n ⟶ m) : usvalSliceVal S m ⟶ usvalSliceVal S n :=
  ObjectProperty.homMk (ObjectProperty.homMk
    { app := fun a ↦ S.obj.map (g ×ₘ 𝟙 a.unop).op
      naturality := fun {a b} f ↦ by
        change S.obj.map (𝟙 m ×ₘ f.unop).op ≫ S.obj.map (g ×ₘ 𝟙 b.unop).op =
          S.obj.map (g ×ₘ 𝟙 a.unop).op ≫ S.obj.map (𝟙 n ×ₘ f.unop).op
        have hcomp : (g ×ₘ 𝟙 b.unop) ≫ (𝟙 m ×ₘ f.unop) =
            (𝟙 n ×ₘ f.unop) ≫ (g ×ₘ 𝟙 a.unop) := by
          ext <;> simp
        rw [← S.obj.map_comp, ← S.obj.map_comp, ← op_comp, ← op_comp, hcomp] })

/-- Component natural transformation `α_{n, -} : S([n], -) ⟶ T([n], -)` in `ValCat L` for
`α : S ⟶ T` in `USValCat L`. -/
def usvalSliceNatApp {L : Type u} [Order.Frame L] {S T : USValCat.{u, v} L} (α : S ⟶ T)
    (n : SimplexCategory) : usvalSliceVal S n ⟶ usvalSliceVal T n :=
  ObjectProperty.homMk (ObjectProperty.homMk
    { app := fun a ↦ α.hom.app (op (n, a.unop))
      naturality := fun {a b} f ↦ by
        change S.obj.map (𝟙 n ×ₘ f.unop).op ≫ α.hom.app (op (n, b.unop)) =
          α.hom.app (op (n, a.unop)) ≫ T.obj.map (𝟙 n ×ₘ f.unop).op
        exact α.hom.naturality (𝟙 n ×ₘ f.unop).op })

/-- Bottomless uncurried simplicial `L`-valued set predicate (`Rem:SimpValSet`). -/
def IsUSValNoBot {L : Type u} [Order.Frame L]
    (S : (SimplexCategory × NonBot L)ᵒᵖ ⥤ Type v) : Prop :=
  ∀ n : SimplexCategory, IsNoBotValuedPresheaf (usvalSlice S n)

/-- `ObjectProperty` carving out bottomless uncurried simplicial `L`-valued sets
(`Rem:SimpValSet`). -/
def isUSValNoBotProp (L : Type u) [Order.Frame L] :
    ObjectProperty ((SimplexCategory × NonBot L)ᵒᵖ ⥤ Type v) :=
  IsUSValNoBot

@[simp]
theorem isUSValNoBotProp_iff {L : Type u} [Order.Frame L]
    (S : (SimplexCategory × NonBot L)ᵒᵖ ⥤ Type v) :
    isUSValNoBotProp L S ↔
      ∀ n : SimplexCategory, IsNoBotValuedPresheaf (usvalSlice S n) :=
  Iff.rfl

/-- Category of bottomless uncurried simplicial `L`-valued sets (`Rem:SimpValSet`). -/
abbrev USValNoBotCat (L : Type u) [Order.Frame L] : Type (max u (v + 1)) :=
  (isUSValNoBotProp.{u, v} L).FullSubcategory

/-- Bottomless slice `ValNoBotCat L` extracted from `S : USValNoBotCat L` at `[n]`. -/
def usvalNoBotSliceVal {L : Type u} [Order.Frame L] (S : USValNoBotCat.{u, v} L)
    (n : SimplexCategory) : ValNoBotCat.{u, v} L :=
  ⟨⟨usvalSlice S.obj n, (S.property n).1⟩, (S.property n).2⟩

@[simp]
theorem usvalNoBotSliceVal_obj_obj {L : Type u} [Order.Frame L] (S : USValNoBotCat.{u, v} L)
    (n : SimplexCategory) (a : (NonBot L)ᵒᵖ) :
    (usvalNoBotSliceVal S n).obj.obj.obj a = S.obj.obj (op (n, a.unop)) := rfl

/-! ### Currying Equivalence and `Thm:EquivCValSVal` -/

private lemma curry_prodOpInv_eq_usvalSlice {P : Type u} [Preorder P]
    (S : (SimplexCategory × P)ᵒᵖ ⥤ Type v) (n : SimplexCategoryᵒᵖ) :
    (Functor.curry.obj ((prodOpEquiv SimplexCategory P).inverse ⋙ S)).obj n =
      usvalSlice S n.unop := rfl

/-- Equivalence between `USValCat L` and `(curriedObjProp SimplexCategoryᵒᵖ
(isValuedPresheafProp L)).FullSubcategory` induced by `prodOpEquiv`. -/
@[implicit_reducible]
def usvalEquivCurried (L : Type u) [Order.Frame L] :
    USValCat.{u, v} L ≌
      (curriedObjProp SimplexCategoryᵒᵖ (isValuedPresheafProp.{u, v} L)).FullSubcategory where
  functor :=
    { obj := fun S ↦ ⟨(prodOpEquiv SimplexCategory L).inverse ⋙ S.obj, fun n ↦ S.property n.unop⟩
      map := fun α ↦ ObjectProperty.homMk
        (Functor.whiskerLeft (prodOpEquiv SimplexCategory L).inverse α.hom) }
  inverse :=
    { obj := fun F ↦ ⟨(prodOpEquiv SimplexCategory L).functor ⋙ F.obj, fun n ↦ by
        have hn := F.property (op n)
        exact hn⟩
      map := fun α ↦ ObjectProperty.homMk
        (Functor.whiskerLeft (prodOpEquiv SimplexCategory L).functor α.hom) }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Equivalence `USValCat L ≌ SimplicialObject (ValCat L)` via `prodOpEquiv` and
`restrictedCurrying` (`Lem:Curry`). -/
@[implicit_reducible]
def usvalEquivSimpVal (L : Type u) [Order.Frame L] :
    USValCat.{u, v} L ≌ SimplicialObject (ValCat.{u, v} L) :=
  (usvalEquivCurried L).trans
    ((restrictedCurrying SimplexCategoryᵒᵖ (isValuedPresheafProp.{u, v} L)).trans
      (valCatEquivValuedPresheaf L).symm.congrRight)

/-- Equivalence between `USValNoBotCat L` and `(curriedObjProp SimplexCategoryᵒᵖ
(isNoBotValuedPresheafProp L)).FullSubcategory` induced by `prodOpEquiv`. -/
@[implicit_reducible]
def usvalNoBotEquivCurried (L : Type u) [Order.Frame L] :
    USValNoBotCat.{u, v} L ≌
      (curriedObjProp SimplexCategoryᵒᵖ
        (isNoBotValuedPresheafProp.{u, v} L)).FullSubcategory where
  functor :=
    { obj := fun S ↦
        ⟨(prodOpEquiv SimplexCategory (NonBot L)).inverse ⋙ S.obj, fun n ↦ S.property n.unop⟩
      map := fun α ↦ ObjectProperty.homMk
        (Functor.whiskerLeft (prodOpEquiv SimplexCategory (NonBot L)).inverse α.hom) }
  inverse :=
    { obj := fun F ↦
        ⟨(prodOpEquiv SimplexCategory (NonBot L)).functor ⋙ F.obj, fun n ↦ F.property (op n)⟩
      map := fun α ↦ ObjectProperty.homMk
        (Functor.whiskerLeft (prodOpEquiv SimplexCategory (NonBot L)).functor α.hom) }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Equivalence `USValNoBotCat L ≌ SimplicialObject (ValNoBotCat L)` via `prodOpEquiv` and
`restrictedCurrying` (`Lem:Curry`, `Rem:SimpValSet`). -/
@[implicit_reducible]
def usvalNoBotEquivSimpValNoBot (L : Type u) [Order.Frame L] :
    USValNoBotCat.{u, v} L ≌ SimplicialObject (ValNoBotCat.{u, v} L) :=
  (usvalNoBotEquivCurried L).trans
    ((restrictedCurrying SimplexCategoryᵒᵖ (isNoBotValuedPresheafProp.{u, v} L)).trans
      (valNoBotCatEquivNoBotValuedPresheaf L).symm.congrRight)

/-- Equivalence `USValCat L ≌ USValNoBotCat L` restricting and extending at `⊥`
(`Rem:SimpValSet`). -/
@[implicit_reducible]
def usvalEquivUSValNoBot (L : Type u) [Order.Frame L] :
    USValCat.{u, v} L ≌ USValNoBotCat.{u, v} L :=
  (usvalEquivSimpVal L).trans
    ((valEquivValNoBot L).congrRight.trans (usvalNoBotEquivSimpValNoBot L).symm)

@[simp]
theorem usvalEquivUSValNoBot_functor_obj_obj (L : Type u) [Order.Frame L]
    (S : USValCat.{u, v} L) (n : SimplexCategory) (a : NonBot L) :
    ((usvalEquivUSValNoBot L).functor.obj S).obj.obj (op (n, a)) =
      S.obj.obj (op (n, a.1)) := rfl

@[simp]
theorem usvalEquivUSValNoBot_functor_obj_map (L : Type u) [Order.Frame L]
    (S : USValCat.{u, v} L) {n m : SimplexCategory} {a b : NonBot L}
    (f : m ⟶ n) (h : b ≤ a) :
    ((usvalEquivUSValNoBot L).functor.obj S).obj.map (f ×ₘ homOfLE h).op =
      S.obj.map (f ×ₘ homOfLE (Subtype.coe_le_coe.mpr h)).op := by
  change S.obj.map (f ×ₘ 𝟙 a.1).op ≫ S.obj.map (𝟙 m ×ₘ homOfLE (Subtype.coe_le_coe.mpr h)).op =
    S.obj.map (f ×ₘ homOfLE (Subtype.coe_le_coe.mpr h)).op
  have hcomp : (𝟙 m ×ₘ homOfLE (Subtype.coe_le_coe.mpr h)) ≫ (f ×ₘ 𝟙 a.1) =
      f ×ₘ homOfLE (Subtype.coe_le_coe.mpr h) := by
    ext <;> simp
  rw [← S.obj.map_comp, ← op_comp, hcomp]

@[simp]
theorem usvalEquivUSValNoBot_functor_map_app (L : Type u) [Order.Frame L]
    {S T : USValCat.{u, v} L} (α : S ⟶ T) (n : SimplexCategory) (a : NonBot L) :
    ((usvalEquivUSValNoBot L).functor.map α).hom.app (op (n, a)) =
      α.hom.app (op (n, a.1)) := rfl

@[simp]
theorem usvalEquivUSValNoBot_inverse_obj_obj (L : Type u) [Order.Frame L]
    (T : USValNoBotCat.{u, v} L) (n : SimplexCategory) (a : L) :
    ((usvalEquivUSValNoBot L).inverse.obj T).obj.obj (op (n, a)) =
      LiftBotVal (usvalSlice T.obj n) a := rfl

theorem usvalEquivUSValNoBot_inverse_obj_map_val (L : Type u) [Order.Frame L]
    (T : USValNoBotCat.{u, v} L) {n m : SimplexCategory} {a b : L}
    (f : m ⟶ n) (h : b ≤ a) (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (x : T.obj.obj (op (n, ⟨a, ha⟩))) :
    ((usvalEquivUSValNoBot L).inverse.obj T).obj.map (f ×ₘ homOfLE h).op (.val ha x) =
      .val hb (T.obj.map (f ×ₘ homOfLE (show (⟨b, hb⟩ : NonBot L) ≤ ⟨a, ha⟩ from h)).op x) := by
  let x' : (usvalSlice T.obj m).obj (op ⟨a, ha⟩) := T.obj.map (f ×ₘ 𝟙 (⟨a, ha⟩ : NonBot L)).op x
  change liftBotMap (usvalSlice T.obj m) h (LiftBotVal.val ha x') =
    .val hb (T.obj.map (f ×ₘ homOfLE (show (⟨b, hb⟩ : NonBot L) ≤ ⟨a, ha⟩ from h)).op x)
  rw [liftBotMap_val_of_ne_bot (hb := hb)]
  congr 1
  have hcomp : (f ×ₘ 𝟙 (⟨a, ha⟩ : NonBot L)).op ≫
      (𝟙 m ×ₘ homOfLE (show (⟨b, hb⟩ : NonBot L) ≤ ⟨a, ha⟩ from h)).op =
      (f ×ₘ homOfLE (show (⟨b, hb⟩ : NonBot L) ≤ ⟨a, ha⟩ from h)).op := by
    rw [← op_comp]; congr 1; ext <;> simp
  have hmap := congrArg (fun φ ↦ T.obj.map φ x) hcomp
  rw [T.obj.map_comp] at hmap
  exact hmap

theorem usvalEquivUSValNoBot_inverse_map_app_val (L : Type u) [Order.Frame L]
    {S T : USValNoBotCat.{u, v} L} (α : S ⟶ T) (n : SimplexCategory) {a : L}
    (ha : a ≠ ⊥) (x : S.obj.obj (op (n, ⟨a, ha⟩))) :
    ((usvalEquivUSValNoBot L).inverse.map α).hom.app (op (n, a)) (.val ha x) =
      .val ha (α.hom.app (op (n, ⟨a, ha⟩)) x) := rfl

/-- Equivalence `SimpCValCat L ≌ SimplicialObject (ValCat L)` induced by `equivCValVal htc`
(`Thm:EquivCM`, `Thm:EquivCValSVal`). -/
@[implicit_reducible]
def simpCValEquivSimpVal {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L) :
    SimpCValCat.{u, max u v} L ≌ SimplicialObject (ValCat.{u, max u v} L) :=
  (equivCValVal.{u, v} htc).congrRight

/-- Equivalence `SimpCValCat L ≌ USValCat L` (`Thm:EquivCValSVal`). -/
@[implicit_reducible]
def equivSimpCValUSVal {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L) :
    SimpCValCat.{u, max u v} L ≌ USValCat.{u, max u v} L :=
  (simpCValEquivSimpVal htc).trans (usvalEquivSimpVal L).symm

/-- Functor `SM : SimpCValCat L ⥤ USValCat L` (`Thm:EquivCValSVal`). -/
@[implicit_reducible]
def smFunctor {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L) :
    SimpCValCat.{u, max u v} L ⥤ USValCat.{u, max u v} L :=
  (equivSimpCValUSVal htc).functor

/-- Functor `SC : USValCat L ⥤ SimpCValCat L` (`Thm:EquivCValSVal`). -/
@[implicit_reducible]
def scFunctor (L : Type u) [Order.Frame L] :
    USValCat.{u, max u v} L ⥤ SimpCValCat.{u, max u v} L :=
  (usvalEquivSimpVal L).functor ⋙ (Functor.whiskeringRight _ _ _).obj (cValFunctor L)

theorem equivSimpCValUSVal_inverse_eq {L : Type u} [Order.Frame L]
    (htc : IsTotallyConnected L) :
    (equivSimpCValUSVal.{u, v} htc).inverse = scFunctor.{u, v} L := rfl

@[simp]
theorem smFunctor_obj_obj {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L)
    (S : SimpCValCat.{u, max u v} L) (n : SimplexCategory) (a : L) :
    ((smFunctor htc).obj S).obj.obj (op (n, a)) = MSection (S.obj (op n)) a := rfl

theorem smFunctor_obj_map {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L)
    (S : SimpCValCat.{u, max u v} L) {m n : SimplexCategory} {a b : L}
    (f : m ⟶ n) (h : b ≤ a) :
    ((smFunctor htc).obj S).obj.map (f ×ₘ homOfLE h).op =
      ((mValFunctor htc).obj (S.obj (op n))).obj.obj.map (homOfLE h).op ≫
        ((mValFunctor htc).map (S.map f.op)).hom.hom.app (op b) := by
  dsimp [smFunctor, equivSimpCValUSVal, simpCValEquivSimpVal, usvalEquivSimpVal]
  change ((restrictedUncurry SimplexCategoryᵒᵖ (isValuedPresheafProp L)).obj _).obj.map
      (f.op ×ₘ (homOfLE h).op) = _
  rw [restrictedUncurry_obj_obj_map_eq]; rfl

theorem smFunctor_obj_map_apply {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L)
    (S : SimpCValCat.{u, max u v} L) {m n : SimplexCategory} {a b : L}
    (f : m ⟶ n) (h : b ≤ a) (s : MSection (S.obj (op n)) a) :
    ((smFunctor htc).obj S).obj.map (f ×ₘ homOfLE h).op s =
      mSectionMap (S.map f.op) b (mSectionRes (S.obj (op n)) h s) := by
  rw [smFunctor_obj_map]; rfl

theorem smFunctor_obj_map_elem {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L)
    (S : SimpCValCat.{u, max u v} L) {m n : SimplexCategory} {a b : L}
    (f : m ⟶ n) (h : b ≤ a) (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (x : (S.obj (op n)).carrier) (hx : a ≤ ((S.obj (op n)).val x).1) :
    ((smFunctor htc).obj S).obj.map (f ×ₘ homOfLE h).op (.elem ha x hx) =
      .elem hb (S.map f.op x) ((h.trans hx).trans ((S.map f.op).val_le' x)) := by
  rw [smFunctor_obj_map_apply, mSectionRes_elem_of_ne_bot _ _ ha hb]; rfl

@[simp]
theorem smFunctor_map_app {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L)
    {S T : SimpCValCat.{u, max u v} L} (α : S ⟶ T) (n : SimplexCategory) (a : L) :
    ((smFunctor htc).map α).hom.app (op (n, a)) =
      ((mValFunctor htc).map (α.app (op n))).hom.hom.app (op a) := rfl

theorem smFunctor_map_app_apply {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L)
    {S T : SimpCValCat.{u, max u v} L} (α : S ⟶ T) (n : SimplexCategory) (a : L)
    (s : MSection (S.obj (op n)) a) :
    ((smFunctor htc).map α).hom.app (op (n, a)) s = mSectionMap (α.app (op n)) a s := rfl

@[simp]
theorem scFunctor_obj_obj {L : Type u} [Order.Frame L]
    (S : USValCat.{u, max u v} L) (n : SimplexCategory) :
    ((scFunctor L).obj S).obj (op n) = (cValFunctor L).obj (usvalSliceVal S n) := rfl

@[simp]
theorem scFunctor_obj_map {L : Type u} [Order.Frame L]
    (S : USValCat.{u, max u v} L) {n m : SimplexCategory} (g : n ⟶ m) :
    ((scFunctor L).obj S).map g.op = (cValFunctor L).map (usvalSliceMap S g) := by
  refine congrArg (cValFunctor L).map ?_
  apply ObjectProperty.hom_ext; apply ObjectProperty.hom_ext
  apply NatTrans.ext; funext a; rfl

@[simp]
theorem scFunctor_map_app {L : Type u} [Order.Frame L]
    {S T : USValCat.{u, max u v} L} (α : S ⟶ T) (n : SimplexCategory) :
    ((scFunctor L).map α).app (op n) = (cValFunctor L).map (usvalSliceNatApp α n) := by
  refine congrArg (cValFunctor L).map ?_
  apply ObjectProperty.hom_ext; apply ObjectProperty.hom_ext
  apply NatTrans.ext; funext a; rfl

/-! ### Special Cases (`Def:SimpValSetsSpecialCases`) -/

/-- Category of uncurried simplicial fuzzy sets `USFuz := USVal([0, 1], ≤)`
(`Def:SimpValSetsSpecialCases`). -/
abbrev SFuzCat : Type (v + 1) := USValCat.{0, v} unitInterval
/-- Category of uncurried simplicial normed sets `USNSet := USVal([0, ∞], ≥)`
(`Def:SimpValSetsSpecialCases`). -/
abbrev SNSetCat : Type (v + 1) := USValCat.{0, v} ENNRealᵒᵈ
/-- Category of bottomless uncurried simplicial fuzzy sets (`Def:SimpValSetsSpecialCases`). -/
abbrev SFuzNoBotCat : Type (v + 1) := USValNoBotCat.{0, v} unitInterval
/-- Category of bottomless uncurried simplicial normed sets (`Def:SimpValSetsSpecialCases`). -/
abbrev SNSetNoBotCat : Type (v + 1) := USValNoBotCat.{0, v} ENNRealᵒᵈ
/-- Category of simplicial classical fuzzy sets `CFuz^{Δᵒᵖ}` (`Def:SimpValSetsSpecialCases`). -/
abbrev SimpCFuzCat : Type (v + 1) := SimpCValCat.{0, v} unitInterval
/-- Category of simplicial classical normed sets `CNSet^{Δᵒᵖ}` (`Def:SimpValSetsSpecialCases`). -/
abbrev SimpCNSetCat : Type (v + 1) := SimpCValCat.{0, v} ENNRealᵒᵈ

/-- Equivalence `SimpCFuzCat ≌ SFuzCat` (`Def:SimpValSetsSpecialCases`). -/
@[implicit_reducible]
def equivSimpCFuzSFuz : SimpCFuzCat.{v} ≌ SFuzCat.{v} :=
  equivSimpCValUSVal isTotallyConnected_unitInterval

/-- Equivalence `SimpCNSetCat ≌ SNSetCat` (`Def:SimpValSetsSpecialCases`). -/
@[implicit_reducible]
def equivSimpCNSetSNSet : SimpCNSetCat.{v} ≌ SNSetCat.{v} :=
  equivSimpCValUSVal isTotallyConnected_ennreal_dual

/-- Equivalence `SFuzCat ≌ SFuzNoBotCat` (`Rem:SimpValSet`, `Def:SimpValSetsSpecialCases`). -/
@[implicit_reducible]
def sfuzEquivSFuzNoBot : SFuzCat.{v} ≌ SFuzNoBotCat.{v} :=
  usvalEquivUSValNoBot unitInterval

/-- Equivalence `SNSetCat ≌ SNSetNoBotCat` (`Rem:SimpValSet`, `Def:SimpValSetsSpecialCases`). -/
@[implicit_reducible]
def snsetEquivSNSetNoBot : SNSetCat.{v} ≌ SNSetNoBotCat.{v} :=
  usvalEquivUSValNoBot ENNRealᵒᵈ

/-! ### Restricted Yoneda Embedding (`Lem:ValYonedaEmb`) -/

/-- `Lem:ValYonedaEmb`: every representable presheaf `uliftYoneda.obj X` on
`SimplexCategory × NonBot L` belongs to `USValNoBotCat L` when `L` is totally connected. -/
theorem isUSValNoBotProp_uliftYoneda {L : Type u} [Order.Frame L]
    (htc : IsTotallyConnected L) (X : SimplexCategory × NonBot L) :
    isUSValNoBotProp.{u, max u v} L (uliftYoneda.{v}.obj X) := by
  intro n
  have hres {a b : NonBot L} (h : b ≤ a)
      (z : (usvalSlice (uliftYoneda.{v}.obj X) n).obj (op a)) :
      (res (usvalSlice (uliftYoneda.{v}.obj X) n) h z).down.1 = z.down.1 :=
    Category.id_comp (z.down.1 : n ⟶ X.1)
  refine ⟨?_, ?_⟩
  · intro ι a c hc x hx
    have hne : Nonempty ι := by
      by_contra hEmpty
      have hbot : a.1 = ⊥ := hc.trans (iSup_eq_bot.mpr fun i ↦ False.elim (hEmpty ⟨i⟩))
      exact a.2 hbot
    obtain ⟨i₀⟩ := hne
    let f₀ : n ⟶ X.1 := (x i₀).down.1
    have hf_eq (i : ι) : (x i).down.1 = f₀ := by
      have hinf : (c i).1 ⊓ (c i₀).1 ≠ ⊥ := htc (c i).2 (c i₀).2
      have hf := congrArg (fun p ↦ p.down.1) (hx i i₀ hinf)
      rw [hres, hres] at hf
      exact hf
    have ha_le : a ≤ X.2 := show a.1 ≤ X.2.1 from
      hc ▸ iSup_le fun i ↦ leOfHom (x i).down.2
    let g : (usvalSlice (uliftYoneda.{v}.obj X) n).obj (op a) :=
      ULift.up (f₀ ×ₘ homOfLE ha_le)
    refine ⟨g, fun i ↦ ?_, fun g' hg' ↦ ?_⟩
    · apply ULift.ext; apply Prod.hom_ext
      · rw [hres]; exact (hf_eq i).symm
      · exact Subsingleton.elim _ _
    · have hg₀ := congrArg (fun p ↦ p.down.1) (hg' i₀)
      rw [hres] at hg₀
      apply ULift.ext; apply Prod.hom_ext
      · exact hg₀
      · exact Subsingleton.elim _ _
  · intro a b h x y hxy
    have h1 := congrArg (fun p ↦ p.down.1) hxy
    rw [hres, hres] at h1
    apply ULift.ext; apply Prod.hom_ext
    · exact h1
    · exact Subsingleton.elim _ _

/-- Restricted Yoneda embedding `y : SimplexCategory × NonBot L ⥤ USValNoBotCat L`
(`Lem:ValYonedaEmb`). -/
abbrev usvalYonedaNoBot (L : Type u) [Order.Frame L] (htc : IsTotallyConnected L) :
    SimplexCategory × NonBot L ⥤ USValNoBotCat.{u, max u v} L :=
  subcatYoneda (isUSValNoBotProp.{u, max u v} L) (isUSValNoBotProp_uliftYoneda.{u, v} htc)

@[simp]
theorem usvalYonedaNoBot_obj_obj {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L)
    (X : SimplexCategory × NonBot L) :
    ((usvalYonedaNoBot.{u, v} L htc).obj X).obj = uliftYoneda.{v}.obj X := rfl

@[simp]
theorem usvalYonedaNoBot_map_hom {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L)
    {X Y : SimplexCategory × NonBot L} (f : X ⟶ Y) :
    ((usvalYonedaNoBot.{u, v} L htc).map f).hom = uliftYoneda.{v}.map f := rfl

/-- Restricted Yoneda embedding into `USValCat L` obtained by extending at `⊥`
(`Lem:ValYonedaEmb`, `Rem:SimpValSet`). -/
@[implicit_reducible]
def usvalYoneda (L : Type u) [Order.Frame L] (htc : IsTotallyConnected L) :
    SimplexCategory × NonBot L ⥤ USValCat.{u, max u v} L :=
  usvalYonedaNoBot.{u, v} L htc ⋙ (usvalEquivUSValNoBot.{u, max u v} L).inverse

@[simp]
theorem usvalYoneda_obj_obj_ne_bot {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L)
    (X : SimplexCategory × NonBot L) (n : SimplexCategory) (a : L) :
    ((usvalYoneda.{u, v} L htc).obj X).obj.obj (op (n, a)) =
      LiftBotVal (usvalSlice (uliftYoneda.{v}.obj X) n) a := rfl

/-! ### Left Kan Extensions and Singular Nerve Adjunction (`Cor:SimplicialKanExt`) -/

section SimplicialKanExt

variable {L : Type u} [Order.Frame L] (htc : IsTotallyConnected L)
  {ℰ : Type u₂} [Category.{v₂} ℰ] (F : SimplexCategory × NonBot L ⥤ ℰ)

/-- Condition (1) of `Cor:SimplicialKanExt`: `F([n], a ≤ b)` is an epimorphism for all
`a ≤ b` in `NonBot L`. -/
def IsLevelwiseEpi : Prop :=
  ∀ (n : SimplexCategory) {a b : NonBot L} (h : a ≤ b), Epi (F.map (𝟙 n ×ₘ homOfLE h))

/-- Condition (2) of `Cor:SimplicialKanExt` (`item:uniqueMorph`): compatible families of
morphisms out of `F([n], a_i)` over a bottomless cover of `a` glue uniquely to `F([n], a)`. -/
def HasUniqueCoverGluing : Prop :=
  ∀ (n : SimplexCategory) {ι : Type u} (a : NonBot L) (c : ι → NonBot L)
    (hc : IsBottomlessCover a c) (E : ℰ) (f : ∀ i, F.obj (n, c i) ⟶ E),
    (∀ i j,
      F.map (𝟙 n ×ₘ homOfLE (show (⟨(c i).1 ⊓ (c j).1, htc (c i).2 (c j).2⟩ : NonBot L) ≤ c i
        from inf_le_left)) ≫ f i =
      F.map (𝟙 n ×ₘ homOfLE (show (⟨(c i).1 ⊓ (c j).1, htc (c i).2 (c j).2⟩ : NonBot L) ≤ c j
        from inf_le_right)) ≫ f j) →
    ∃! g : F.obj (n, a) ⟶ E, ∀ i,
      F.map (𝟙 n ×ₘ homOfLE (show c i ≤ a from
        (le_iSup (fun k ↦ (c k).1) i).trans_eq hc.symm)) ≫ g = f i

/-- `Cor:SimplicialKanExt`, step 2: under `IsLevelwiseEpi F` and `HasUniqueCoverGluing htc F`,
the restricted singular nerve `Presheaf.restrictedULiftYoneda F` lands in `USValNoBotCat L`. -/
theorem isUSValNoBotProp_restrictedULiftYoneda
    (hEpi : IsLevelwiseEpi F) (hGlue : HasUniqueCoverGluing htc F) (E : ℰ) :
    isUSValNoBotProp.{u, max w v₂} L ((Presheaf.restrictedULiftYoneda.{w} F).obj E) := by
  intro n
  refine ⟨?_, ?_⟩
  · intro ι a c hc x hx
    let f : ∀ i, F.obj (n, c i) ⟶ E := fun i ↦ (x i).down
    have hcomp : ∀ i j,
        F.map (𝟙 n ×ₘ homOfLE (show (⟨(c i).1 ⊓ (c j).1, htc (c i).2 (c j).2⟩ : NonBot L) ≤ c i
          from inf_le_left)) ≫ f i =
        F.map (𝟙 n ×ₘ homOfLE (show (⟨(c i).1 ⊓ (c j).1, htc (c i).2 (c j).2⟩ : NonBot L) ≤ c j
          from inf_le_right)) ≫ f j := fun i j ↦ by
      have hxy := hx i j (htc (c i).2 (c j).2)
      exact congrArg ULift.down hxy
    obtain ⟨g, hg, huniq⟩ := hGlue n a c hc E f hcomp
    refine ⟨ULift.up g, fun i ↦ ULift.ext (hg i), fun g' hg' ↦ ?_⟩
    exact ULift.ext (huniq g'.down fun i ↦ congrArg ULift.down (hg' i))
  · intro a b h x y hxy
    have hdown : F.map (𝟙 n ×ₘ homOfLE h) ≫ x.down = F.map (𝟙 n ×ₘ homOfLE h) ≫ y.down :=
      congrArg ULift.down hxy
    have : Epi (F.map (𝟙 n ×ₘ homOfLE h)) := hEpi n h
    exact ULift.ext ((cancel_epi (F.map (𝟙 n ×ₘ homOfLE h))).mp hdown)

/-- Restricted singular nerve into `USValNoBotCat L` (`Cor:SimplicialKanExt`). -/
@[implicit_reducible]
def simplicialNerveNoBot (hEpi : IsLevelwiseEpi F) (hGlue : HasUniqueCoverGluing htc F) :
    ℰ ⥤ USValNoBotCat.{u, max u v₂ w} L :=
  restrictedNerveSubcat.{w, u, v₂, u, u₂} F (isUSValNoBotProp.{u, max u v₂ w} L)
    (isUSValNoBotProp_restrictedULiftYoneda.{u, max w u, u₂, v₂} htc F hEpi hGlue)

@[simp]
theorem simplicialNerveNoBot_obj_obj (hEpi : IsLevelwiseEpi F)
    (hGlue : HasUniqueCoverGluing htc F) (E : ℰ) (n : SimplexCategory) (a : NonBot L) :
    ((simplicialNerveNoBot.{u, w, u₂, v₂} htc F hEpi hGlue).obj E).obj.obj (op (n, a)) =
      ULift.{max w u} (F.obj (n, a) ⟶ E) := rfl

/-- Left Kan extension `Lan_{y_*} F : USValNoBotCat L ⥤ ℰ` assuming pointwise `CostructuredArrow`
colimits (`Cor:SimplicialKanExt` without global cocompleteness, e.g. `FinPseudoEMetricCat`). -/
abbrev simplicialLanNoBot
    [(usvalYonedaNoBot.{u, max w v₂} L htc).HasPointwiseLeftKanExtension F] :
    USValNoBotCat.{u, max u v₂ w} L ⥤ ℰ :=
  lanSubcatYoneda.{w, u, v₂, u, u₂} F (isUSValNoBotProp.{u, max u v₂ w} L)
    (isUSValNoBotProp_uliftYoneda.{u, max w v₂} htc)

/-- `Cor:SimplicialKanExt` (bottomless version without global cocompleteness): when every
`CostructuredArrow.proj (usvalYonedaNoBot L htc) S ⋙ F` has a colimit in `ℰ`,
`simplicialLanNoBot` is left adjoint to `simplicialNerveNoBot`. -/
def simplicialKanAdjunctionNoBot (hEpi : IsLevelwiseEpi F) (hGlue : HasUniqueCoverGluing htc F)
    [(usvalYonedaNoBot.{u, max w v₂} L htc).HasPointwiseLeftKanExtension F] :
    simplicialLanNoBot.{u, w, u₂, v₂} htc F ⊣
      simplicialNerveNoBot.{u, w, u₂, v₂} htc F hEpi hGlue :=
  kanExtYonedaSubcatAdjunction.{w, u, v₂, u, u₂} F (isUSValNoBotProp.{u, max u v₂ w} L)
    (isUSValNoBotProp_uliftYoneda.{u, max w v₂} htc)
    (isUSValNoBotProp_restrictedULiftYoneda.{u, max w u, u₂, v₂} htc F hEpi hGlue)

/-- Global coproducts of size `max u v₂ w` and coequalizers suffice to guarantee all pointwise
left Kan extension colimits along `usvalYonedaNoBot` (`Cor:ColimitFormula`,
`Rem:CoequalizerFormula`). -/
theorem hasPointwiseLeftKanExtension_usvalYonedaNoBot_of_hasCoproducts
    [HasCoproducts.{max u v₂ w} ℰ] [HasCoequalizers ℰ] :
    (usvalYonedaNoBot.{u, max w v₂} L htc).HasPointwiseLeftKanExtension F :=
  fun D ↦ hasColimit_proj_subcatYoneda (isUSValNoBotProp.{u, max u v₂ w} L)
    (isUSValNoBotProp_uliftYoneda.{u, max w v₂} htc) F D

/-- Small cocompleteness of size `max u v₂ w` suffices for pointwise left Kan extensions along
`usvalYonedaNoBot` (`Cor:SimplicialKanExt`). -/
theorem hasPointwiseLeftKanExtension_usvalYonedaNoBot_of_hasColimits
    [HasColimitsOfSize.{max u v₂ w, max u v₂ w} ℰ] :
    (usvalYonedaNoBot.{u, max w v₂} L htc).HasPointwiseLeftKanExtension F :=
  let _ : HasColimitsOfSize.{0, 0} ℰ := hasColimitsOfSizeShrink.{0, 0} ℰ
  hasPointwiseLeftKanExtension_usvalYonedaNoBot_of_hasCoproducts.{u, w, u₂, v₂} htc F

/-- Cocomplete specialization of `simplicialKanAdjunctionNoBot` (`Cor:SimplicialKanExt`). -/
def simplicialKanAdjunctionNoBotOfHasColimits (hEpi : IsLevelwiseEpi F)
    (hGlue : HasUniqueCoverGluing htc F) [HasColimitsOfSize.{max u v₂ w, max u v₂ w} ℰ] :
    @simplicialLanNoBot _ _ htc _ _ F
        (hasPointwiseLeftKanExtension_usvalYonedaNoBot_of_hasColimits.{u, w, u₂, v₂} htc F) ⊣
      simplicialNerveNoBot.{u, w, u₂, v₂} htc F hEpi hGlue :=
  let _ := hasPointwiseLeftKanExtension_usvalYonedaNoBot_of_hasColimits.{u, w, u₂, v₂} htc F
  simplicialKanAdjunctionNoBot.{u, w, u₂, v₂} htc F hEpi hGlue

/-- Transported singular nerve into `USValCat L` (`Cor:SimplicialKanExt`). -/
@[implicit_reducible]
def simplicialNerve (hEpi : IsLevelwiseEpi F) (hGlue : HasUniqueCoverGluing htc F) :
    ℰ ⥤ USValCat.{u, max u v₂ w} L :=
  simplicialNerveNoBot.{u, w, u₂, v₂} htc F hEpi hGlue ⋙
    (usvalEquivUSValNoBot.{u, max u v₂ w} L).inverse

/-- Transported left Kan extension `Lan_y F : USValCat L ⥤ ℰ` (`Cor:SimplicialKanExt`). -/
@[implicit_reducible]
def simplicialLan [(usvalYonedaNoBot.{u, max w v₂} L htc).HasPointwiseLeftKanExtension F] :
    USValCat.{u, max u v₂ w} L ⥤ ℰ :=
  (usvalEquivUSValNoBot.{u, max u v₂ w} L).functor ⋙ simplicialLanNoBot.{u, w, u₂, v₂} htc F

/-- Canonical unit extension `F ⟶ usvalYoneda L htc ⋙ simplicialLan htc F` induced by
`pointwiseLeftKanExtensionUnit`. -/
def simplicialLanUnit [(usvalYonedaNoBot.{u, max w v₂} L htc).HasPointwiseLeftKanExtension F] :
    F ⟶ usvalYoneda.{u, max w v₂} L htc ⋙ simplicialLan.{u, w, u₂, v₂} htc F :=
  let y₀ := usvalYonedaNoBot.{u, max w v₂} L htc
  let e := usvalEquivUSValNoBot.{u, max u v₂ w} L
  let L₀ := simplicialLanNoBot.{u, w, u₂, v₂} htc F
  y₀.pointwiseLeftKanExtensionUnit F ≫
    Functor.whiskerRight
      (y₀.rightUnitor.inv ≫ Functor.whiskerLeft y₀ e.counitIso.inv ≫
        (Functor.associator y₀ e.inverse e.functor).inv) L₀ ≫
    (Functor.associator (y₀ ⋙ e.inverse) e.functor L₀).hom

/-- `simplicialLan htc F` is a genuine left Kan extension of `F` along `usvalYoneda L htc`
(`Cor:SimplicialKanExt`). -/
theorem isLeftKanExtension_simplicialLan
    [(usvalYonedaNoBot.{u, max w v₂} L htc).HasPointwiseLeftKanExtension F] :
    (simplicialLan.{u, w, u₂, v₂} htc F).IsLeftKanExtension
      (simplicialLanUnit.{u, w, u₂, v₂} htc F) := by
  let y₀ := usvalYonedaNoBot.{u, max w v₂} L htc
  let e := usvalEquivUSValNoBot.{u, max u v₂ w} L
  let L₀ := simplicialLanNoBot.{u, w, u₂, v₂} htc F
  let iso : 𝟭 (SimplexCategory × NonBot L) ⋙ y₀ ≅
      usvalYoneda.{u, max w v₂} L htc ⋙ e.functor :=
    (Functor.leftUnitor y₀).trans ((Functor.rightUnitor y₀).symm.trans
      ((Functor.isoWhiskerLeft y₀ e.counitIso.symm).trans
        (Functor.associator y₀ e.inverse e.functor).symm))
  have hunit : simplicialLanUnit.{u, w, u₂, v₂} htc F =
      (Functor.leftUnitor F).symm.hom ≫
        Functor.whiskerLeft (𝟭 _) (y₀.pointwiseLeftKanExtensionUnit F) ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight iso.hom L₀ ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (usvalYoneda.{u, max w v₂} L htc) (Iso.refl _).hom := by
    ext X
    simp only [simplicialLanUnit, iso, usvalYoneda, y₀, e, L₀, NatTrans.comp_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_inv_app,
      Functor.associator_hom_app, Functor.leftUnitor_hom_app, Functor.leftUnitor_inv_app,
      Functor.rightUnitor_inv_app, Functor.id_obj, Functor.comp_obj, Iso.symm_hom,
      Iso.trans_hom, Iso.refl_hom, NatTrans.id_app, Functor.isoWhiskerLeft_hom,
      Category.id_comp, Category.comp_id]
  exact (Functor.isLeftKanExtension_iff_precomp_equivalence
    (simplicialLanUnit.{u, w, u₂, v₂} htc F) (y₀.pointwiseLeftKanExtensionUnit F)
    (G := 𝟭 (SimplexCategory × NonBot L)) (G' := e.functor)
    iso (Functor.leftUnitor F).symm (Iso.refl (e.functor ⋙ L₀)) hunit).mp inferInstance

/-- `Cor:SimplicialKanExt` on `USValCat L`: `simplicialLan htc F ⊣ simplicialNerve htc F ...`. -/
def simplicialKanAdjunction (hEpi : IsLevelwiseEpi F) (hGlue : HasUniqueCoverGluing htc F)
    [(usvalYonedaNoBot.{u, max w v₂} L htc).HasPointwiseLeftKanExtension F] :
    simplicialLan.{u, w, u₂, v₂} htc F ⊣ simplicialNerve.{u, w, u₂, v₂} htc F hEpi hGlue :=
  (usvalEquivUSValNoBot.{u, max u v₂ w} L).toAdjunction.comp
    (simplicialKanAdjunctionNoBot.{u, w, u₂, v₂} htc F hEpi hGlue)

/-- Cocomplete specialization of `simplicialKanAdjunction` on `USValCat L`
(`Cor:SimplicialKanExt`). -/
def simplicialKanAdjunctionOfHasColimits (hEpi : IsLevelwiseEpi F)
    (hGlue : HasUniqueCoverGluing htc F) [HasColimitsOfSize.{max u v₂ w, max u v₂ w} ℰ] :
    @simplicialLan _ _ htc _ _ F
        (hasPointwiseLeftKanExtension_usvalYonedaNoBot_of_hasColimits.{u, w, u₂, v₂} htc F) ⊣
      simplicialNerve.{u, w, u₂, v₂} htc F hEpi hGlue :=
  let _ := hasPointwiseLeftKanExtension_usvalYonedaNoBot_of_hasColimits.{u, w, u₂, v₂} htc F
  simplicialKanAdjunction.{u, w, u₂, v₂} htc F hEpi hGlue

end SimplicialKanExt

end

end Papers.arxiv_2603_03375
