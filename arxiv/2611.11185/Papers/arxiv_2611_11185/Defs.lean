module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kishan Dayaram, Zurab Janelidze and Ronald
   Kerario, "On Proximity Subgroups of Groups", arXiv:2611.11185 (v1),
   https://arxiv.org/abs/2611.11185. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.NoetherianForm.Basic
public import PaperLib.CategoryTheory.NoetherianForm.Consequences
public import PaperLib.CategoryTheory.NoetherianForm.Models
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.Hom.Bounded
import Mathlib.Basic.ENNReal.Operations

/-!
# Foundational Definitions for Proximity Subgroups and Noetherian Form Morphisms

This module sets up the shared definitions for formalizing Dayaram, Janelidze, and Kerario's
paper *On proximity subgroups of groups* (`arXiv:2611.11185v1`) on top of
`CategoryTheory.NoetherianForm`, `GrpCat.noetherianForm`, and Mathlib's `CompleteLattice` and
`GrpCat`.

## Main declarations

- `Papers.arxiv_2611_11185.FunctorialForm`: faithful amnestic functor `F : A ⥤ C` (`def:form`).
- `Papers.arxiv_2611_11185.SubgroupFormTotal`: Grothendieck total category of a
  `CategoryTheory.SubgroupForm`, together with its faithful amnestic forgetful functor.
- `Papers.arxiv_2611_11185.IsFibreComplete`: fibre-completeness mixin on a `NoetherianForm`.
- `Papers.arxiv_2611_11185.NoetherianFormMorphism`, `NFCat`, `CompleteNFCat`: morphisms and
  categories of Noetherian forms (`def:nfmorphism`).
- `Papers.arxiv_2611_11185.FormOperator`, `FullOperator`, `FormIso`: operators and full
  operators of forms over a base category (`Section 1`).
- `Papers.arxiv_2611_11185.IsAdditiveMCL`, `SupAdditive`, `MCLCat`, `twoMCL`: multiplicative
  complete lattices in additive convention (`def:coefficient`), idempotent `SupAdditive`, and the
  category `MCLCat`.
- `Papers.arxiv_2611_11185.GroupNormVal`, `NormFiber`, `NormedGrpCat`, `forgetNormedGrp`,
  `normClosure`, `rawDirect`, `charNorm`: `L`-valued group norms (`def:norm`), the category of
  `L`-normed groups, norm closure `c_G`, raw fibre infimum `r_f`, and characteristic norms
  `κ_A`.

## Source correspondence

Corresponds to Definitions in Sections 1 and 2 of `paper.tex`
(`def:form`, `def:nf`, `def:nfmorphism`, `def:coefficient`, `def:norm`, `eq:closure`, `eq:direct`,
`eq:characteristic`).
-/

@[expose] public section

namespace Papers.arxiv_2611_11185

open CategoryTheory
open scoped ENNReal

universe u v w w₁ w₂ w₃ uA vA

/-! ### Functorial forms and total category -/

/-- A functorial form over a category `C` is a faithful, amnestic functor `F : A ⥤ C`.
Amnesticity requires that any isomorphism in `A` mapped by `F` to an identity (or `eqToHom`)
is between equal objects (and hence an identity by faithfulness). -/
structure FunctorialForm (C : Type u) [Category.{v} C] where
  /-- The total category of the form. -/
  Total : Type uA
  /-- Category instance on `Total`. -/
  [instCategory : Category.{vA} Total]
  /-- The forgetful functor to the base category `C`. -/
  functor : Total ⥤ C
  /-- Faithfulness of `functor`. -/
  [faithful : functor.Faithful]
  /-- Amnesticity: isomorphisms mapped to `eqToHom` connect equal objects. -/
  amnestic : ∀ {X Y : Total} (e : X ≅ Y) (h : functor.obj X = functor.obj Y),
    functor.map e.hom = eqToHom h → X = Y

instance instCategoryFunctorialFormTotal {C : Type u} [Category.{v} C]
    (F : FunctorialForm.{u, v, uA, vA} C) : Category.{vA} F.Total :=
  F.instCategory

instance instFaithfulFunctorialForm {C : Type u} [Category.{v} C]
    (F : FunctorialForm.{u, v, uA, vA} C) : F.functor.Faithful :=
  F.faithful

/-- The fibre of a functorial form over an object `X : C`. -/
def FunctorialForm.Fibre {C : Type u} [Category.{v} C]
    (F : FunctorialForm.{u, v, uA, vA} C) (X : C) : Type uA :=
  { A : F.Total // F.functor.obj A = X }

/-- Fibre membership relation `S ≤_f T` in a functorial form along `f : X ⟶ Y`. -/
def FunctorialForm.RelLift {C : Type u} [Category.{v} C]
    (F : FunctorialForm.{u, v, uA, vA} C) {X Y : C}
    (S : F.Fibre X) (f : X ⟶ Y) (T : F.Fibre Y) : Prop :=
  ∃ φ : S.1 ⟶ T.1, F.functor.map φ = eqToHom S.2 ≫ f ≫ eqToHom T.2.symm

lemma FunctorialForm.relLift_iff {C : Type u} [Category.{v} C]
    (F : FunctorialForm.{u, v, uA, vA} C) {X Y : C}
    (S : F.Fibre X) (f : X ⟶ Y) (T : F.Fibre Y) :
    F.RelLift S f T ↔
      ∃ φ : S.1 ⟶ T.1, F.functor.map φ = eqToHom S.2 ≫ f ≫ eqToHom T.2.symm :=
  Iff.rfl

/-- Objects of the total category associated to a `CategoryTheory.SubgroupForm`. -/
@[ext]
structure SubgroupFormTotal {C : Type u} [Category.{v} C] (F : SubgroupForm.{w} C) where
  /-- Base object in `C`. -/
  base : C
  /-- Cluster (abstract subgroup) in the fibre over `base`. -/
  cluster : F.Sub base

/-- Morphisms in the total category associated to a `CategoryTheory.SubgroupForm`. -/
@[ext]
structure SubgroupFormTotalHom {C : Type u} [Category.{v} C] {F : SubgroupForm.{w} C}
    (X Y : SubgroupFormTotal F) where
  /-- Underlying morphism in `C`. -/
  hom : X.base ⟶ Y.base
  /-- Direct-image compatibility `F.dir hom X.cluster ≤ Y.cluster`. -/
  le_dir : F.dir hom X.cluster ≤ Y.cluster

instance instCategorySubgroupFormTotal {C : Type u} [Category.{v} C]
    (F : SubgroupForm.{w} C) : Category.{v} (SubgroupFormTotal F) where
  Hom X Y := SubgroupFormTotalHom X Y
  id X := ⟨𝟙 X.base, by rw [F.dir_id]⟩
  comp {X Y Z} f g := ⟨f.hom ≫ g.hom, by
    rw [F.dir_comp]
    exact (F.dir_mono g.hom f.le_dir).trans g.le_dir⟩
  id_comp f := by ext; exact Category.id_comp f.hom
  comp_id f := by ext; exact Category.comp_id f.hom
  assoc f g h := by ext; exact Category.assoc f.hom g.hom h.hom

@[simp]
lemma subgroupFormTotal_id_hom {C : Type u} [Category.{v} C] (F : SubgroupForm.{w} C)
    (X : SubgroupFormTotal F) : (𝟙 X : SubgroupFormTotalHom X X).hom = 𝟙 X.base :=
  rfl

@[simp]
lemma subgroupFormTotal_comp_hom {C : Type u} [Category.{v} C] (F : SubgroupForm.{w} C)
    {X Y Z : SubgroupFormTotal F} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

/-- Forgetful functor from the total category of a `SubgroupForm` to the base category `C`. -/
def subgroupFormForget {C : Type u} [Category.{v} C] (F : SubgroupForm.{w} C) :
    SubgroupFormTotal F ⥤ C where
  obj X := X.base
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
lemma subgroupFormForget_obj {C : Type u} [Category.{v} C] (F : SubgroupForm.{w} C)
    (X : SubgroupFormTotal F) : (subgroupFormForget F).obj X = X.base :=
  rfl

@[simp]
lemma subgroupFormForget_map {C : Type u} [Category.{v} C] (F : SubgroupForm.{w} C)
    {X Y : SubgroupFormTotal F} (f : X ⟶ Y) : (subgroupFormForget F).map f = f.hom :=
  rfl

instance instFaithfulSubgroupFormForget {C : Type u} [Category.{v} C] (F : SubgroupForm.{w} C) :
    (subgroupFormForget F).Faithful where
  map_injective h := SubgroupFormTotalHom.ext h

/-- Functorial form induced by a `CategoryTheory.SubgroupForm`. -/
def SubgroupForm.toFunctorialForm {C : Type u} [Category.{v} C] (F : SubgroupForm.{w} C) :
    FunctorialForm.{u, v, max u w, v} C where
  Total := SubgroupFormTotal F
  functor := subgroupFormForget F
  amnestic := by
    intro X Y e h he
    rcases X with ⟨X, S⟩
    rcases Y with ⟨Y, T⟩
    change X = Y at h
    subst h
    have h1 : e.hom.hom = 𝟙 X := by simpa using he
    have h2 : e.inv.hom = 𝟙 X := by
      have hinv := congrArg SubgroupFormTotalHom.hom e.inv_hom_id
      simp only [subgroupFormTotal_comp_hom, subgroupFormTotal_id_hom, h1, Category.comp_id] at hinv
      exact hinv
    have hST : S ≤ T := by
      have h := e.hom.le_dir
      rwa [h1, F.dir_id] at h
    have hTS : T ≤ S := by
      have h := e.inv.le_dir
      rwa [h2, F.dir_id] at h
    have : S = T := le_antisymm hST hTS
    subst this
    rfl

/-! ### Fibre completeness, morphisms of Noetherian forms, and operators -/

/-- A `NoetherianForm` is fibre-complete when every fibre `F.Sub G` admits arbitrary meets and
joins compatible with its lattice order. -/
class IsFibreComplete {C : Type u} [Category.{v} C] (F : NoetherianForm.{w} C) where
  /-- Arbitrary join on `F.Sub G`. -/
  sSup : ∀ G : C, Set (F.Sub G) → F.Sub G
  /-- Arbitrary meet on `F.Sub G`. -/
  sInf : ∀ G : C, Set (F.Sub G) → F.Sub G
  /-- Upper bound property of `sSup`. -/
  le_sSup : ∀ (G : C) (s : Set (F.Sub G)) (a : F.Sub G), a ∈ s → a ≤ sSup G s
  /-- Least upper bound property of `sSup`. -/
  sSup_le : ∀ (G : C) (s : Set (F.Sub G)) (a : F.Sub G), (∀ b ∈ s, b ≤ a) → sSup G s ≤ a
  /-- Lower bound property of `sInf`. -/
  sInf_le : ∀ (G : C) (s : Set (F.Sub G)) (a : F.Sub G), a ∈ s → sInf G s ≤ a
  /-- Greatest lower bound property of `sInf`. -/
  le_sInf : ∀ (G : C) (s : Set (F.Sub G)) (a : F.Sub G), (∀ b ∈ s, a ≤ b) → a ≤ sInf G s

/-- A morphism of Noetherian forms `F ⟶ F'` over `C` assigns to each object `X : C` a bounded
lattice homomorphism `F.Sub X → F'.Sub X` commuting with direct and inverse images. -/
@[ext]
structure NoetherianFormMorphism {C : Type u} [Category.{v} C]
    (F : NoetherianForm.{w₁} C) (F' : NoetherianForm.{w₂} C) where
  /-- Fibre map over each object `X : C`. -/
  mapObj : ∀ X : C, BoundedLatticeHom (F.Sub X) (F'.Sub X)
  /-- Commutation with direct images. -/
  dir_map : ∀ {X Y : C} (f : X ⟶ Y) (S : F.Sub X),
    mapObj Y (F.dir f S) = F'.dir f (mapObj X S)
  /-- Commutation with inverse images. -/
  inv_map : ∀ {X Y : C} (f : X ⟶ Y) (T : F.Sub Y),
    mapObj X (F.inv f T) = F'.inv f (mapObj Y T)

/-- Identity morphism of Noetherian forms. -/
def NoetherianFormMorphism.id {C : Type u} [Category.{v} C] (F : NoetherianForm.{w} C) :
    NoetherianFormMorphism F F where
  mapObj _ := BoundedLatticeHom.id _
  dir_map _ _ := rfl
  inv_map _ _ := rfl

/-- Composition of morphisms of Noetherian forms. -/
def NoetherianFormMorphism.comp {C : Type u} [Category.{v} C]
    {F₁ : NoetherianForm.{w₁} C} {F₂ : NoetherianForm.{w₂} C} {F₃ : NoetherianForm.{w₃} C}
    (α : NoetherianFormMorphism F₁ F₂) (β : NoetherianFormMorphism F₂ F₃) :
    NoetherianFormMorphism F₁ F₃ where
  mapObj X := (β.mapObj X).comp (α.mapObj X)
  dir_map f S := by simp [BoundedLatticeHom.comp_apply, α.dir_map, β.dir_map]
  inv_map f T := by simp [BoundedLatticeHom.comp_apply, α.inv_map, β.inv_map]

@[simp]
lemma NoetherianFormMorphism.id_mapObj {C : Type u} [Category.{v} C]
    (F : NoetherianForm.{w} C) (X : C) (S : F.Sub X) :
    (NoetherianFormMorphism.id F).mapObj X S = S :=
  rfl

@[simp]
lemma NoetherianFormMorphism.comp_mapObj {C : Type u} [Category.{v} C]
    {F₁ : NoetherianForm.{w₁} C} {F₂ : NoetherianForm.{w₂} C} {F₃ : NoetherianForm.{w₃} C}
    (α : NoetherianFormMorphism F₁ F₂) (β : NoetherianFormMorphism F₂ F₃)
    (X : C) (S : F₁.Sub X) :
    (α.comp β).mapObj X S = β.mapObj X (α.mapObj X S) :=
  rfl

/-- Category `NF(C)` of Noetherian forms over `C` with fixed fibre universe `w`. -/
structure NFCat (C : Type u) [Category.{v} C] where
  /-- The underlying Noetherian form. -/
  form : NoetherianForm.{w} C

instance instCategoryNFCat {C : Type u} [Category.{v} C] : Category (NFCat.{u, v, w} C) where
  Hom F F' := NoetherianFormMorphism F.form F'.form
  id F := NoetherianFormMorphism.id F.form
  comp α β := α.comp β
  id_comp α := by ext X S; rfl
  comp_id α := by ext X S; rfl
  assoc α β γ := by ext X S; rfl

/-- Full subcategory `NF^c(C)` of fibre-complete Noetherian forms over `C`. -/
structure CompleteNFCat (C : Type u) [Category.{v} C] where
  /-- The underlying Noetherian form. -/
  form : NoetherianForm.{w} C
  /-- Fibre-completeness witness. -/
  [fibreComplete : IsFibreComplete form]

instance instIsFibreCompleteCompleteNFCat {C : Type u} [Category.{v} C]
    (F : CompleteNFCat.{u, v, w} C) : IsFibreComplete F.form :=
  F.fibreComplete

instance instCategoryCompleteNFCat {C : Type u} [Category.{v} C] :
    Category (CompleteNFCat.{u, v, w} C) where
  Hom F F' := NoetherianFormMorphism F.form F'.form
  id F := NoetherianFormMorphism.id F.form
  comp α β := α.comp β
  id_comp α := by ext X S; rfl
  comp_id α := by ext X S; rfl
  assoc α β γ := by ext X S; rfl

/-- Forgetful functor from `CompleteNFCat C` to `NFCat C`. -/
def completeNFCatForget (C : Type u) [Category.{v} C] :
    CompleteNFCat.{u, v, w} C ⥤ NFCat.{u, v, w} C where
  obj F := ⟨F.form⟩
  map α := α

/-- An operator of forms `F → F'` over `C` is a family of fibre maps respecting the lift
relation `S ≤_f T`, i.e. `F.dir f S ≤ T → F'.dir f (mapObj X S) ≤ mapObj Y T`. -/
@[ext]
structure FormOperator {C : Type u} [Category.{v} C]
    (F : SubgroupForm.{w₁} C) (F' : SubgroupForm.{w₂} C) where
  /-- Fibre map over each object `X : C`. -/
  mapObj : ∀ X : C, F.Sub X → F'.Sub X
  /-- Preservation of the lift relation `S ≤_f T`. -/
  map_rel : ∀ {X Y : C} (f : X ⟶ Y) {S : F.Sub X} {T : F.Sub Y},
    F.dir f S ≤ T → F'.dir f (mapObj X S) ≤ mapObj Y T

/-- Identity operator on a subgroup form. -/
def FormOperator.id {C : Type u} [Category.{v} C] (F : SubgroupForm.{w} C) :
    FormOperator F F where
  mapObj _ S := S
  map_rel {_ _} _ {_ _} h := h

/-- Composition of operators of subgroup forms. -/
def FormOperator.comp {C : Type u} [Category.{v} C]
    {F₁ : SubgroupForm.{w₁} C} {F₂ : SubgroupForm.{w₂} C} {F₃ : SubgroupForm.{w₃} C}
    (α : FormOperator F₁ F₂) (β : FormOperator F₂ F₃) :
    FormOperator F₁ F₃ where
  mapObj X S := β.mapObj X (α.mapObj X S)
  map_rel {_ _} f {_ _} h := β.map_rel f (α.map_rel f h)

@[simp]
lemma FormOperator.id_mapObj {C : Type u} [Category.{v} C] (F : SubgroupForm.{w} C)
    (X : C) (S : F.Sub X) : (FormOperator.id F).mapObj X S = S :=
  rfl

@[simp]
lemma FormOperator.comp_mapObj {C : Type u} [Category.{v} C]
    {F₁ : SubgroupForm.{w₁} C} {F₂ : SubgroupForm.{w₂} C} {F₃ : SubgroupForm.{w₃} C}
    (α : FormOperator F₁ F₂) (β : FormOperator F₂ F₃) (X : C) (S : F₁.Sub X) :
    (α.comp β).mapObj X S = β.mapObj X (α.mapObj X S) :=
  rfl

/-- A full operator of forms `F → F'` over `C` reflects and preserves the lift relation
`S ≤_f T`. -/
@[ext]
structure FullOperator {C : Type u} [Category.{v} C]
    (F : SubgroupForm.{w₁} C) (F' : SubgroupForm.{w₂} C) extends FormOperator F F' where
  /-- Fullness: `F'.dir f (mapObj X S) ≤ mapObj Y T` implies `F.dir f S ≤ T`. -/
  reflect_rel : ∀ {X Y : C} (f : X ⟶ Y) {S : F.Sub X} {T : F.Sub Y},
    F'.dir f (mapObj X S) ≤ mapObj Y T → F.dir f S ≤ T

/-- Identity full operator on a subgroup form. -/
def FullOperator.id {C : Type u} [Category.{v} C] (F : SubgroupForm.{w} C) :
    FullOperator F F where
  toFormOperator := FormOperator.id F
  reflect_rel {_ _} _ {_ _} h := h

/-- Composition of full operators of subgroup forms. -/
def FullOperator.comp {C : Type u} [Category.{v} C]
    {F₁ : SubgroupForm.{w₁} C} {F₂ : SubgroupForm.{w₂} C} {F₃ : SubgroupForm.{w₃} C}
    (α : FullOperator F₁ F₂) (β : FullOperator F₂ F₃) :
    FullOperator F₁ F₃ where
  toFormOperator := α.toFormOperator.comp β.toFormOperator
  reflect_rel {_ _} f {_ _} h := α.reflect_rel f (β.reflect_rel f h)

@[simp]
lemma FullOperator.id_mapObj {C : Type u} [Category.{v} C] (F : SubgroupForm.{w} C)
    (X : C) (S : F.Sub X) : (FullOperator.id F).mapObj X S = S :=
  rfl

@[simp]
lemma FullOperator.comp_mapObj {C : Type u} [Category.{v} C]
    {F₁ : SubgroupForm.{w₁} C} {F₂ : SubgroupForm.{w₂} C} {F₃ : SubgroupForm.{w₃} C}
    (α : FullOperator F₁ F₂) (β : FullOperator F₂ F₃) (X : C) (S : F₁.Sub X) :
    (α.comp β).mapObj X S = β.mapObj X (α.mapObj X S) :=
  rfl

/-- Isomorphism of subgroup forms over `C` (inverse pair of operators). -/
@[ext]
structure FormIso {C : Type u} [Category.{v} C]
    (F : SubgroupForm.{w₁} C) (F' : SubgroupForm.{w₂} C) where
  /-- Forward operator. -/
  hom : FormOperator F F'
  /-- Backward operator. -/
  inv : FormOperator F' F
  /-- Left inverse identity. -/
  hom_inv_id : hom.comp inv = FormOperator.id F
  /-- Right inverse identity. -/
  inv_hom_id : inv.comp hom = FormOperator.id F'

/-! ### Multiplicative complete lattices in additive convention -/

/-- A multiplicative complete lattice in additive convention: a complete lattice `L` equipped with
an associative, commutative, monotone addition `+` whose identity `0` equals the least element `⊥`.
No distributivity over meets or joins is assumed. -/
class IsAdditiveMCL (L : Type w) [CompleteLattice L] [AddCommMonoid L] : Prop where
  /-- The additive identity equals the bottom element `⊥`. -/
  bot_eq_zero : (⊥ : L) = 0
  /-- Addition is monotone in each argument. -/
  add_le_add_left : ∀ a b : L, a ≤ b → ∀ c : L, c + a ≤ c + b

section AdditiveMCLAPI

variable {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]

lemma mcl_bot_eq_zero : (⊥ : L) = 0 :=
  IsAdditiveMCL.bot_eq_zero

lemma mcl_zero_eq_bot : (0 : L) = ⊥ :=
  IsAdditiveMCL.bot_eq_zero.symm

lemma mcl_add_le_add_left {a b : L} (h : a ≤ b) (c : L) : c + a ≤ c + b :=
  IsAdditiveMCL.add_le_add_left a b h c

lemma mcl_add_le_add_right {a b : L} (h : a ≤ b) (c : L) : a + c ≤ b + c := by
  simpa only [add_comm] using mcl_add_le_add_left h c

lemma mcl_add_le_add {a b c d : L} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  (mcl_add_le_add_right hab c).trans (mcl_add_le_add_left hcd b)

lemma mcl_zero_le (a : L) : (0 : L) ≤ a := by
  rw [mcl_zero_eq_bot]
  exact bot_le

lemma mcl_left_le_add (a b : L) : a ≤ a + b := by
  calc
    a = a + 0 := (add_zero a).symm
    _ ≤ a + b := mcl_add_le_add_left (mcl_zero_le b) a

lemma mcl_right_le_add (a b : L) : b ≤ a + b := by
  rw [add_comm]
  exact mcl_left_le_add b a

/-- Coefficient bound `a ⊔ b ≤ a + b` (`eq:coefficientbounds`). -/
lemma mcl_sup_le_add (a b : L) : a ⊔ b ≤ a + b :=
  sup_le (mcl_left_le_add a b) (mcl_right_le_add a b)

/-- Coefficient bound `a + ⊤ = ⊤` (`eq:coefficientbounds`). -/
@[simp]
lemma mcl_add_top (a : L) : a + ⊤ = ⊤ :=
  top_le_iff.mp (mcl_right_le_add a ⊤)

/-- Coefficient bound `⊤ + a = ⊤`. -/
@[simp]
lemma mcl_top_add (a : L) : ⊤ + a = ⊤ := by
  rw [add_comm, mcl_add_top]

/-- Idempotent coefficient addition coincides with binary join. -/
lemma mcl_add_eq_sup_iff_idempotent :
    (∀ a b : L, a + b = a ⊔ b) ↔ (∀ a : L, a + a = a) := by
  constructor
  · intro h a
    rw [h a a, sup_idem]
  · intro h a b
    apply le_antisymm _ (mcl_sup_le_add a b)
    calc
      a + b ≤ (a ⊔ b) + (a ⊔ b) := mcl_add_le_add le_sup_left le_sup_right
      _ = a ⊔ b := h (a ⊔ b)

end AdditiveMCLAPI

/-- `ℝ≥0∞` (`[0, ∞]`) is a multiplicative complete lattice in additive convention. -/
lemma ennreal_isAdditiveMCL : IsAdditiveMCL ℝ≥0∞ where
  bot_eq_zero := ENNReal.bot_eq_zero
  add_le_add_left _ _ h c := add_le_add_right h c

/-- Wrapper equipping any `CompleteLattice L` with idempotent addition `a + b := a ⊔ b`. -/
@[ext]
structure SupAdditive (L : Type w) where
  /-- Underlying element of `L`. -/
  val : L

@[simp]
lemma SupAdditive.val_mk {L : Type w} (x : L) : (SupAdditive.mk x).val = x :=
  rfl

instance instCompleteLatticeSupAdditive {L : Type w} [CompleteLattice L] :
    CompleteLattice (SupAdditive L) where
  le a b := a.val ≤ b.val
  le_refl _ := le_rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 h2 := SupAdditive.ext (h1.antisymm h2)
  sup a b := ⟨a.val ⊔ b.val⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h1 h2 := sup_le h1 h2
  inf a b := ⟨a.val ⊓ b.val⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h1 h2 := le_inf h1 h2
  top := ⟨⊤⟩
  le_top _ := le_top
  bot := ⟨⊥⟩
  bot_le _ := bot_le
  sSup s := ⟨sSup (SupAdditive.val '' s)⟩
  isLUB_sSup s := by
    refine ⟨fun a ha ↦ le_sSup ⟨a, ha, rfl⟩, fun a ha ↦ sSup_le ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact ha hb
  sInf s := ⟨sInf (SupAdditive.val '' s)⟩
  isGLB_sInf s := by
    refine ⟨fun a ha ↦ sInf_le ⟨a, ha, rfl⟩, fun a ha ↦ le_sInf ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact ha hb

instance instAddCommMonoidSupAdditive {L : Type w} [CompleteLattice L] :
    AddCommMonoid (SupAdditive L) where
  add a b := ⟨a.val ⊔ b.val⟩
  add_assoc a b c := SupAdditive.ext (sup_assoc a.val b.val c.val)
  zero := ⟨⊥⟩
  zero_add a := SupAdditive.ext (bot_sup_eq a.val)
  add_zero a := SupAdditive.ext (sup_bot_eq a.val)
  add_comm a b := SupAdditive.ext (sup_comm a.val b.val)
  nsmul n a := if n = 0 then ⟨⊥⟩ else a
  nsmul_zero _ := rfl
  nsmul_succ n a := by
    cases n with
    | zero => exact SupAdditive.ext (bot_sup_eq a.val).symm
    | succ k => exact SupAdditive.ext (sup_idem (a := a.val)).symm

instance instIsAdditiveMCLSupAdditive {L : Type w} [CompleteLattice L] :
    IsAdditiveMCL (SupAdditive L) where
  bot_eq_zero := rfl
  add_le_add_left _ _ h c := sup_le_sup_left (α := L) h c.val

instance instNontrivialSupAdditive {L : Type w} [Nontrivial L] :
    Nontrivial (SupAdditive L) :=
  let ⟨x, y, hxy⟩ := ‹Nontrivial L›
  ⟨⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg SupAdditive.val h)⟩⟩

@[simp]
lemma SupAdditive.add_val {L : Type w} [CompleteLattice L] (a b : SupAdditive L) :
    (a + b).val = a.val ⊔ b.val :=
  rfl

@[simp]
lemma SupAdditive.zero_val {L : Type w} [CompleteLattice L] :
    (0 : SupAdditive L).val = ⊥ :=
  rfl

@[simp]
lemma SupAdditive.top_val {L : Type w} [CompleteLattice L] :
    (⊤ : SupAdditive L).val = ⊤ :=
  rfl

@[simp]
lemma SupAdditive.bot_val {L : Type w} [CompleteLattice L] :
    (⊥ : SupAdditive L).val = ⊥ :=
  rfl

@[simp]
lemma SupAdditive.le_iff {L : Type w} [CompleteLattice L] (a b : SupAdditive L) :
    a ≤ b ↔ a.val ≤ b.val :=
  Iff.rfl

/-- Category `MCL` of nontrivial multiplicative complete lattices in additive convention. -/
structure MCLCat : Type (w + 1) where
  /-- Underlying lattice type. -/
  carrier : Type w
  /-- Complete lattice structure on `carrier`. -/
  [instCompleteLattice : CompleteLattice carrier]
  /-- Additive commutative monoid structure on `carrier`. -/
  [instAddCommMonoid : AddCommMonoid carrier]
  /-- Multiplicative complete lattice axioms in additive convention. -/
  [instIsAdditiveMCL : IsAdditiveMCL carrier]
  /-- Nontriviality (`0 ≠ ⊤`). -/
  [instNontrivial : Nontrivial carrier]

instance instCompleteLatticeMCLCat (L : MCLCat.{w}) : CompleteLattice L.carrier :=
  L.instCompleteLattice

instance instAddCommMonoidMCLCat (L : MCLCat.{w}) : AddCommMonoid L.carrier :=
  L.instAddCommMonoid

instance instIsAdditiveMCLMCLCat (L : MCLCat.{w}) : IsAdditiveMCL L.carrier :=
  L.instIsAdditiveMCL

instance instNontrivialMCLCat (L : MCLCat.{w}) : Nontrivial L.carrier :=
  L.instNontrivial

instance : CoeSort MCLCat.{w} (Type w) := ⟨MCLCat.carrier⟩

/-- Morphism in `MCL`: preserves arbitrary meets, binary joins, `0`, and addition. -/
@[ext]
structure MCLHom (L M : MCLCat.{w}) where
  /-- Underlying function `L → M`. -/
  toFun : L → M
  /-- Preservation of arbitrary meets. -/
  map_sInf' : ∀ s : Set L, toFun (sInf s) = sInf (toFun '' s)
  /-- Preservation of binary joins. -/
  map_sup' : ∀ a b : L, toFun (a ⊔ b) = toFun a ⊔ toFun b
  /-- Preservation of `0` (`⊥`). -/
  map_zero' : toFun 0 = 0
  /-- Preservation of addition. -/
  map_add' : ∀ a b : L, toFun (a + b) = toFun a + toFun b

instance {L M : MCLCat.{w}} : CoeFun (MCLHom L M) (fun _ ↦ L → M) := ⟨MCLHom.toFun⟩

lemma MCLHom.map_sInf {L M : MCLCat.{w}} (h : MCLHom L M) (s : Set L) :
    h (sInf s) = sInf (h '' s) :=
  h.map_sInf' s

lemma MCLHom.map_iInf {L M : MCLCat.{w}} (h : MCLHom L M) {ι : Sort*} (f : ι → L) :
    h (⨅ i, f i) = ⨅ i, h (f i) := by
  rw [iInf, iInf, h.map_sInf, ← Set.range_comp]
  rfl

@[simp]
lemma MCLHom.map_sup {L M : MCLCat.{w}} (h : MCLHom L M) (a b : L) :
    h (a ⊔ b) = h a ⊔ h b :=
  h.map_sup' a b

@[simp]
lemma MCLHom.map_zero {L M : MCLCat.{w}} (h : MCLHom L M) : h 0 = 0 :=
  h.map_zero'

@[simp]
lemma MCLHom.map_bot {L M : MCLCat.{w}} (h : MCLHom L M) : h ⊥ = ⊥ := by
  rw [mcl_bot_eq_zero, mcl_bot_eq_zero, h.map_zero]

@[simp]
lemma MCLHom.map_top {L M : MCLCat.{w}} (h : MCLHom L M) : h ⊤ = ⊤ := by
  simpa using h.map_sInf (∅ : Set L)

@[simp]
lemma MCLHom.map_add {L M : MCLCat.{w}} (h : MCLHom L M) (a b : L) :
    h (a + b) = h a + h b :=
  h.map_add' a b

@[simp]
lemma MCLHom.map_inf {L M : MCLCat.{w}} (h : MCLHom L M) (a b : L) :
    h (a ⊓ b) = h a ⊓ h b := by
  have hs := h.map_sInf {a, b}
  simpa [sInf_pair] using hs

lemma MCLHom.monotone {L M : MCLCat.{w}} (h : MCLHom L M) : Monotone h := by
  intro a b hab
  have hsup := h.map_sup a b
  rw [sup_eq_right.mpr hab] at hsup
  exact le_sup_left.trans_eq hsup.symm

instance instCategoryMCLCat : Category MCLCat.{w} where
  Hom L M := MCLHom L M
  id L :=
    { toFun := id
      map_sInf' := fun s ↦ by simp
      map_sup' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  comp f g :=
    { toFun := fun x ↦ g (f x)
      map_sInf' := fun s ↦ by simp [f.map_sInf, g.map_sInf, Set.image_image]
      map_sup' := fun a b ↦ by simp
      map_zero' := by simp
      map_add' := fun a b ↦ by simp }
  id_comp f := by ext x; rfl
  comp_id f := by ext x; rfl
  assoc f g h := by ext x; rfl

@[simp]
lemma mclCat_id_apply {L : MCLCat.{w}} (a : L) :
    (𝟙 L : L ⟶ L).toFun a = a :=
  rfl

@[simp]
lemma mclCat_comp_apply {L M N : MCLCat.{w}} (f : L ⟶ M) (g : M ⟶ N) (a : L) :
    (f ≫ g).toFun a = g.toFun (f.toFun a) :=
  rfl

/-- The two-element multiplicative complete lattice `2 = {0, ∞}` with `+ = max`. -/
noncomputable def twoMCL : MCLCat.{w} where
  carrier := SupAdditive (ULift.{w} Bool)

/-- The canonical `ℝ≥0∞` object in `MCLCat.{0}`. -/
noncomputable def ennrealMCL : MCLCat.{0} where
  carrier := ℝ≥0∞
  instIsAdditiveMCL := ennreal_isAdditiveMCL

/-! ### `L`-valued group norms and the category `NGrp_L` -/

/-- An `L`-valued norm on a group `G` (`def:norm`). -/
@[ext]
structure GroupNormVal (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    (G : Type u) [Group G] where
  /-- Underlying function `G → L`. -/
  toFun : G → L
  /-- Vanishing at the group identity. -/
  map_one' : toFun 1 = 0
  /-- Symmetry under inversion. -/
  map_inv' : ∀ g : G, toFun g⁻¹ = toFun g
  /-- Triangle inequality. -/
  map_mul_le' : ∀ g h : G, toFun (g * h) ≤ toFun g + toFun h

instance {L : Type w} [CompleteLattice L] [AddCommMonoid L] (G : Type u) [Group G] :
    CoeFun (GroupNormVal L G) (fun _ ↦ G → L) :=
  ⟨GroupNormVal.toFun⟩

@[simp]
lemma GroupNormVal.map_one {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    {G : Type u} [Group G] (ν : GroupNormVal L G) : ν 1 = 0 :=
  ν.map_one'

@[simp]
lemma GroupNormVal.map_inv {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    {G : Type u} [Group G] (ν : GroupNormVal L G) (g : G) : ν g⁻¹ = ν g :=
  ν.map_inv' g

lemma GroupNormVal.map_mul_le {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    {G : Type u} [Group G] (ν : GroupNormVal L G) (g h : G) :
    ν (g * h) ≤ ν g + ν h :=
  ν.map_mul_le' g h

/-- Pointwise partial order on `GroupNormVal L G`. -/
instance instPartialOrderGroupNormVal (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    (G : Type u) [Group G] : PartialOrder (GroupNormVal L G) where
  le ν μ := ∀ g : G, ν g ≤ μ g
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 g := (h1 g).trans (h2 g)
  le_antisymm _ _ h1 h2 := GroupNormVal.ext (funext fun g ↦ (h1 g).antisymm (h2 g))

@[simp]
lemma GroupNormVal.le_iff {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    {G : Type u} [Group G] (ν μ : GroupNormVal L G) :
    ν ≤ μ ↔ ∀ g : G, ν g ≤ μ g :=
  Iff.rfl

/-- Pullback (inverse image) of an `L`-valued norm along a group homomorphism. -/
def GroupNormVal.comap {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    {G H : Type u} [Group G] [Group H] (f : G →* H) (μ : GroupNormVal L H) :
    GroupNormVal L G where
  toFun g := μ (f g)
  map_one' := by simp
  map_inv' g := by simp
  map_mul_le' g h := by simpa only [map_mul] using μ.map_mul_le (f g) (f h)

@[simp]
lemma GroupNormVal.comap_apply {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    {G H : Type u} [Group G] [Group H] (f : G →* H) (μ : GroupNormVal L H) (g : G) :
    μ.comap f g = μ (f g) :=
  rfl

/-- Pointwise supremum of a set of `L`-valued norms on `G` (`lem:bifibration`). -/
def GroupNormVal.sSupPointwise {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : Type u} [Group G] (S : Set (GroupNormVal L G)) :
    GroupNormVal L G where
  toFun g := ⨆ ν ∈ S, ν g
  map_one' := by
    simp only [GroupNormVal.map_one]
    exact le_antisymm (iSup₂_le fun _ _ ↦ le_rfl) (mcl_zero_le _)
  map_inv' g := by simp
  map_mul_le' g h := by
    refine iSup₂_le fun ν hν ↦ ?_
    exact (ν.map_mul_le g h).trans
      (mcl_add_le_add (le_iSup₂ (f := fun η _ ↦ η g) ν hν)
        (le_iSup₂ (f := fun η _ ↦ η h) ν hν))

@[simp]
lemma GroupNormVal.sSupPointwise_apply {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {G : Type u} [Group G] (S : Set (GroupNormVal L G)) (g : G) :
    GroupNormVal.sSupPointwise S g = ⨆ ν ∈ S, ν g :=
  rfl

/-- Norm closure `c_G(u)`: the greatest `L`-valued norm pointwise below `u : G → L`
(`eq:closure`). -/
def normClosure {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] (u : G → L) : GroupNormVal L G :=
  GroupNormVal.sSupPointwise {η : GroupNormVal L G | ∀ x : G, η x ≤ u x}

lemma normClosure_def {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] (u : G → L) :
    normClosure u = GroupNormVal.sSupPointwise {η : GroupNormVal L G | ∀ x : G, η x ≤ u x} :=
  rfl

@[simp]
lemma normClosure_apply {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] (u : G → L) (g : G) :
    normClosure u g = ⨆ η ∈ {η : GroupNormVal L G | ∀ x : G, η x ≤ u x}, η g :=
  rfl

lemma normClosure_le {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] (u : G → L) (g : G) : normClosure u g ≤ u g := by
  rw [normClosure_apply]
  exact iSup₂_le fun η hη ↦ hη g

lemma le_normClosure {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] {u : G → L} {η : GroupNormVal L G} (hη : ∀ x : G, η x ≤ u x) :
    η ≤ normClosure u := by
  intro g
  rw [normClosure_apply]
  exact le_iSup₂ (f := fun ξ (_ : ξ ∈ {η : GroupNormVal L G | ∀ x : G, η x ≤ u x}) ↦ ξ g) η hη

/-- Raw fibre infimum `(r_f ν)(h) = ⋀ { ν(g) | f(g) = h }` (`eq:direct`). -/
def rawDirect {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    {G H : Type u} [Group G] [Group H] (f : G →* H) (ν : GroupNormVal L G) (h : H) : L :=
  ⨅ g ∈ {g : G | f g = h}, ν g

lemma rawDirect_def {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    {G H : Type u} [Group G] [Group H] (f : G →* H) (ν : GroupNormVal L G) :
    rawDirect f ν = fun h ↦ ⨅ g ∈ {g : G | f g = h}, ν g :=
  rfl

@[simp]
lemma rawDirect_apply {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    {G H : Type u} [Group G] [Group H] (f : G →* H) (ν : GroupNormVal L G) (h : H) :
    rawDirect f ν h = ⨅ g ∈ {g : G | f g = h}, ν g :=
  rfl

/-- Characteristic norm `κ_A` associated to a subgroup `A ≤ G` (`eq:characteristic`):
`0` on `A` and `⊤` (`∞`) outside `A`. -/
noncomputable def charNorm (L : Type w) [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] (A : Subgroup G) : GroupNormVal L G where
  toFun g := by classical exact if g ∈ A then 0 else ⊤
  map_one' := by classical simp [A.one_mem]
  map_inv' g := by classical simp [A.inv_mem_iff]
  map_mul_le' g h := by
    classical
    by_cases hgh : g * h ∈ A
    · by_cases hg : g ∈ A <;> by_cases hh : h ∈ A <;>
        simp only [hgh, hg, hh, ↓reduceIte, add_zero, mcl_add_top, le_top, le_refl]
    · by_cases hg : g ∈ A <;> by_cases hh : h ∈ A
      · exact absurd (A.mul_mem hg hh) hgh
      · simp only [hgh, hg, hh, ↓reduceIte, zero_add, le_refl]
      · simp only [hgh, hg, hh, ↓reduceIte, add_zero, le_refl]
      · simp only [hgh, hg, hh, ↓reduceIte, mcl_top_add, le_refl]

@[simp]
lemma charNorm_apply_mem {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] (A : Subgroup G) {g : G} (hg : g ∈ A) :
    charNorm L A g = 0 := by
  classical
  change (if g ∈ A then (0 : L) else ⊤) = 0
  simp [hg]

@[simp]
lemma charNorm_apply_not_mem {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] (A : Subgroup G) {g : G} (hg : g ∉ A) :
    charNorm L A g = ⊤ := by
  classical
  change (if g ∈ A then (0 : L) else ⊤) = ⊤
  simp [hg]

/-- The fibre `Norm_L(G)` with reverse pointwise order `ν ⪯ μ ↔ ∀ g, μ g ≤ ν g` (`eq:reverse`). -/
@[ext]
structure NormFiber (L : Type w) [CompleteLattice L] [AddCommMonoid L]
    (G : Type u) [Group G] where
  /-- Underlying `L`-valued norm. -/
  toNorm : GroupNormVal L G

@[simp]
lemma NormFiber.toNorm_mk {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    {G : Type u} [Group G] (ν : GroupNormVal L G) :
    (NormFiber.mk ν).toNorm = ν :=
  rfl

noncomputable instance instCompleteLatticeNormFiber (L : Type w) [CompleteLattice L]
    [AddCommMonoid L] [IsAdditiveMCL L] (G : Type u) [Group G] :
    CompleteLattice (NormFiber L G) where
  le ν μ := μ.toNorm ≤ ν.toNorm
  le_refl _ := le_rfl
  le_trans _ _ _ h1 h2 := h2.trans h1
  le_antisymm _ _ h1 h2 := NormFiber.ext (h2.antisymm h1)
  sup ν μ := ⟨normClosure (fun g ↦ ν.toNorm g ⊓ μ.toNorm g)⟩
  le_sup_left ν μ := by
    intro g
    exact (normClosure_le _ g).trans inf_le_left
  le_sup_right ν μ := by
    intro g
    exact (normClosure_le _ g).trans inf_le_right
  sup_le ν μ ξ h1 h2 := by
    refine le_normClosure fun g ↦ le_inf (h1 g) (h2 g)
  inf ν μ := ⟨GroupNormVal.sSupPointwise {ν.toNorm, μ.toNorm}⟩
  inf_le_left ν μ g := le_iSup₂ (f := fun η _ ↦ η g) ν.toNorm (by simp)
  inf_le_right ν μ g := le_iSup₂ (f := fun η _ ↦ η g) μ.toNorm (by simp)
  le_inf ν μ ξ h1 h2 g := by
    refine iSup₂_le fun η hη ↦ ?_
    rcases hη with rfl | rfl
    · exact h1 g
    · exact h2 g
  top := ⟨charNorm L (⊤ : Subgroup G)⟩
  le_top ν g := by
    rw [charNorm_apply_mem (⊤ : Subgroup G) (Subgroup.mem_top g)]
    exact mcl_zero_le _
  bot := ⟨charNorm L (⊥ : Subgroup G)⟩
  bot_le ν g := by
    by_cases hg : g = 1
    · subst hg
      rw [charNorm_apply_mem (⊥ : Subgroup G) (Subgroup.one_mem _), ν.toNorm.map_one]
    · rw [charNorm_apply_not_mem (⊥ : Subgroup G) (by simpa [Subgroup.mem_bot] using hg)]
      exact le_top
  sSup S := ⟨normClosure (fun g ↦ ⨅ ν ∈ S, ν.toNorm g)⟩
  isLUB_sSup S := by
    refine ⟨fun ν hν g ↦ (normClosure_le _ g).trans (iInf₂_le ν hν), fun ν hν ↦ ?_⟩
    exact le_normClosure fun g ↦ le_iInf₂ fun μ hμ ↦ hν hμ g
  sInf S := ⟨GroupNormVal.sSupPointwise (NormFiber.toNorm '' S)⟩
  isGLB_sInf S := by
    refine ⟨fun ν hν g ↦ le_iSup₂ (f := fun η _ ↦ η g) ν.toNorm ⟨ν, hν, rfl⟩,
      fun ν hν g ↦ ?_⟩
    refine iSup₂_le ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact hν hμ g

@[simp]
lemma NormFiber.le_iff {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] (ν μ : NormFiber L G) :
    ν ≤ μ ↔ ∀ g : G, μ.toNorm g ≤ ν.toNorm g :=
  Iff.rfl

@[simp]
lemma NormFiber.top_apply {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] (g : G) :
    (⊤ : NormFiber L G).toNorm g = 0 :=
  charNorm_apply_mem (⊤ : Subgroup G) (Subgroup.mem_top g)

@[simp]
lemma NormFiber.bot_toNorm {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] :
    (⊥ : NormFiber L G).toNorm = charNorm L (⊥ : Subgroup G) :=
  rfl

@[simp]
lemma NormFiber.sInf_apply {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] (S : Set (NormFiber L G)) (g : G) :
    (sInf S).toNorm g = ⨆ ν ∈ S, ν.toNorm g := by
  change (GroupNormVal.sSupPointwise (NormFiber.toNorm '' S)) g = _
  rw [GroupNormVal.sSupPointwise_apply]
  apply le_antisymm
  · refine iSup₂_le ?_
    rintro _ ⟨ν, hν, rfl⟩
    exact le_iSup₂ (f := fun (η : NormFiber L G) _ ↦ η.toNorm g) ν hν
  · refine iSup₂_le fun ν hν ↦ ?_
    exact le_iSup₂ (f := fun η (_ : η ∈ NormFiber.toNorm '' S) ↦ η g) ν.toNorm ⟨ν, hν, rfl⟩

@[simp]
lemma NormFiber.inf_apply {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] (ν μ : NormFiber L G) (g : G) :
    (ν ⊓ μ).toNorm g = ν.toNorm g ⊔ μ.toNorm g := by
  change (GroupNormVal.sSupPointwise {ν.toNorm, μ.toNorm}) g = ν.toNorm g ⊔ μ.toNorm g
  rw [GroupNormVal.sSupPointwise_apply]
  apply le_antisymm
  · refine iSup₂_le fun η hη ↦ ?_
    rcases hη with rfl | rfl
    · exact le_sup_left
    · exact le_sup_right
  · exact sup_le (le_iSup₂ (f := fun η _ ↦ η g) ν.toNorm (by simp))
      (le_iSup₂ (f := fun η _ ↦ η g) μ.toNorm (by simp))

@[simp]
lemma NormFiber.sup_toNorm {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    {G : Type u} [Group G] (ν μ : NormFiber L G) :
    (ν ⊔ μ).toNorm = normClosure (fun g ↦ ν.toNorm g ⊓ μ.toNorm g) :=
  rfl

/-- Category `NGrp_L` of `L`-normed groups and nonexpansive homomorphisms (`def:norm`). -/
@[ext]
structure NormedGrpCat (L : Type w) [CompleteLattice L] [AddCommMonoid L] :
    Type (max (u + 1) w) where
  /-- Underlying group object in `GrpCat`. -/
  grp : GrpCat.{u}
  /-- `L`-valued norm on `grp`. -/
  norm : GroupNormVal L grp

/-- Nonexpansive group homomorphism `(G, ν) → (H, μ)` (`eq:nonexpansive`). -/
@[ext]
structure NormedGrpHom {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    (X Y : NormedGrpCat.{u, w} L) where
  /-- Underlying group homomorphism. -/
  hom : X.grp ⟶ Y.grp
  /-- Nonexpansiveness condition `μ(f(g)) ≤ ν(g)`. -/
  nonexpansive : ∀ g : X.grp, Y.norm (hom.hom g) ≤ X.norm g

instance instCategoryNormedGrpCat (L : Type w) [CompleteLattice L] [AddCommMonoid L] :
    Category (NormedGrpCat.{u, w} L) where
  Hom X Y := NormedGrpHom X Y
  id X := ⟨𝟙 X.grp, fun _ ↦ le_rfl⟩
  comp {X Y Z} f g :=
    ⟨f.hom ≫ g.hom, fun x ↦ (g.nonexpansive (f.hom.hom x)).trans (f.nonexpansive x)⟩
  id_comp f := by ext x; rfl
  comp_id f := by ext x; rfl
  assoc f g h := by ext x; rfl

@[simp]
lemma normedGrpCat_id_hom {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    (X : NormedGrpCat.{u, w} L) : (𝟙 X : NormedGrpHom X X).hom = 𝟙 X.grp :=
  rfl

@[simp]
lemma normedGrpCat_comp_hom {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    {X Y Z : NormedGrpCat.{u, w} L} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

/-- The forgetful functor `U_L : NGrp_L ⥤ GrpCat` (`def:norm`). -/
def forgetNormedGrp (L : Type w) [CompleteLattice L] [AddCommMonoid L] :
    NormedGrpCat.{u, w} L ⥤ GrpCat.{u} where
  obj X := X.grp
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
lemma forgetNormedGrp_obj {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    (X : NormedGrpCat.{u, w} L) : (forgetNormedGrp L).obj X = X.grp :=
  rfl

@[simp]
lemma forgetNormedGrp_map {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    {X Y : NormedGrpCat.{u, w} L} (f : X ⟶ Y) : (forgetNormedGrp L).map f = f.hom :=
  rfl

instance instFaithfulForgetNormedGrp (L : Type w) [CompleteLattice L] [AddCommMonoid L] :
    (forgetNormedGrp L).Faithful where
  map_injective h := NormedGrpHom.ext h

end Papers.arxiv_2611_11185
