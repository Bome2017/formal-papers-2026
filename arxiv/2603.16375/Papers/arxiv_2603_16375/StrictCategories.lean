/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Earnshaw, Chad Nester, Mario
   Román, "Monoidal categories graded by partial commutative monoids", arXiv:2603.16375,
   https://arxiv.org/abs/2603.16375, DOI: https://doi.org/10.46298/entics.19580. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Category.Cat

/-!
# Strict Monoidal and Premonoidal Categories

Formalization of Appendices A.1 and A.2 of Matthew Earnshaw, Chad Nester, and Mario Román,
*Monoidal categories graded by partial commutative monoids* (`arXiv:2603.16375`, v1).

## Main declarations

* `StrictMonCat`, `SymStrictMonCat`, `CartStrictMonCat`: strict monoidal, symmetric strict
  monoidal, and strict cartesian monoidal categories (with canonical bridges to Mathlib's
  `MonoidalCategory`, `SymmetricCategory`, and `CartesianMonoidalCategory`).
* `StrictMonFunctor`, `SymStrictMonFunctor`, `CartStrictMonFunctor`: strict, symmetric strict,
  and cartesian strict monoidal functors.
* `StrictPremonCat`, `StrictPremonCat.IsCentral`, `StrictPremonCat.center`,
  `SymStrictPremonCat`, `StrictPremonFunctor`, `SymStrictPremonFunctor`: strict premonoidal
  categories, central morphisms, center strict monoidal category, symmetric strict premonoidal
  categories, and their functors.

## Source correspondence

* `StrictMonCat`, `StrictMonFunctor`: Appendix A.1 (`arxivmain.tex` L1673–1694).
* `SymStrictMonCat`, `SymStrictMonFunctor`: Appendix A.1 (`arxivmain.tex` L1696–1703).
* `CartStrictMonCat`, `CartStrictMonFunctor`: Appendix A.1 (`arxivmain.tex` L1705–1708).
* `StrictPremonCat`, `IsCentral`, `center`, `SymStrictPremonCat`, `StrictPremonFunctor`,
  `SymStrictPremonFunctor`: Appendix A.2 (`arxivmain.tex` L1713–1754).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_16375

open CategoryTheory

universe v u

/-! ### Helper lemmas for HEq and eqToHom -/

section EqToHomHelpers

theorem eqToHom_comp_eq_of_heq {C : Type u} [Category.{v} C] {X₁ X₂ Y₁ Y₂ : C}
    (hx : X₁ = X₂) (hy : Y₁ = Y₂) {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} (h : HEq f g) :
    eqToHom hx.symm ≫ f ≫ eqToHom hy = g := by
  subst hx; subst hy
  simpa using eq_of_heq h

theorem eqToHom_comp_eq_of_heq' {C : Type u} [Category.{v} C] {X₁ X₂ Y₁ Y₂ : C}
    (hx : X₁ = X₂) (hy : Y₁ = Y₂) {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} (h : HEq f g) :
    f ≫ eqToHom hy = eqToHom hx ≫ g := by
  subst hx; subst hy
  simpa using eq_of_heq h

theorem eqToHom_comp_eq_of_heq'' {C : Type u} [Category.{v} C] {X₁ X₂ Y₁ Y₂ : C}
    (hx : X₁ = X₂) (hy : Y₁ = Y₂) {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} (h : HEq f g) :
    f = eqToHom hx ≫ g ≫ eqToHom hy.symm := by
  subst hx; subst hy
  simpa using eq_of_heq h

theorem heq_of_eqToHom_comp_eq {C : Type u} [Category.{v} C] {X₁ X₂ Y₁ Y₂ : C}
    (hx : X₁ = X₂) (hy : Y₁ = Y₂) {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
    (h : eqToHom hx.symm ≫ f ≫ eqToHom hy = g) : HEq f g := by
  subst hx; subst hy
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact heq_of_eq h

theorem heq_iff_eqToHom_comp_eq {C : Type u} [Category.{v} C] {X₁ X₂ Y₁ Y₂ : C}
    (hx : X₁ = X₂) (hy : Y₁ = Y₂) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    HEq f g ↔ eqToHom hx.symm ≫ f ≫ eqToHom hy = g :=
  ⟨eqToHom_comp_eq_of_heq hx hy, heq_of_eqToHom_comp_eq hx hy⟩

end EqToHomHelpers

/-! ### Strict monoidal categories (Appendix A.1) -/

/-- A strict monoidal category `(C, ⊗, I)` whose objects form a strict monoid under `tensorObj`
and `tensorUnit`. -/
structure StrictMonCat : Type (max u v + 1) where
  /-- The underlying type of objects. -/
  Obj : Type u
  /-- The underlying category structure on `Obj`. -/
  str : Category.{v} Obj
  /-- Monoidal product on objects. -/
  tensorObj : Obj → Obj → Obj
  /-- Monoidal unit object. -/
  tensorUnit : Obj
  /-- Strict associativity on objects. -/
  tensor_assoc (X Y Z : Obj) : tensorObj (tensorObj X Y) Z = tensorObj X (tensorObj Y Z)
  /-- Strict left unit on objects. -/
  unit_tensor (X : Obj) : tensorObj tensorUnit X = X
  /-- Strict right unit on objects. -/
  tensor_unit (X : Obj) : tensorObj X tensorUnit = X
  /-- Monoidal product of morphisms. -/
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : Obj},
    str.Hom X₁ Y₁ → str.Hom X₂ Y₂ → str.Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  /-- Parallel composition and identities interchange: `id_X ⊗ id_Y = id_{X ⊗ Y}`. -/
  tensorHom_id_id (X Y : Obj) : tensorHom (str.id X) (str.id Y) = str.id (tensorObj X Y)
  /-- Parallel and sequential composition interchange. -/
  tensorHom_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj}
    (f₁ : str.Hom X₁ Y₁) (g₁ : str.Hom Y₁ Z₁) (f₂ : str.Hom X₂ Y₂) (g₂ : str.Hom Y₂ Z₂),
    tensorHom (str.comp f₁ g₁) (str.comp f₂ g₂) =
      str.comp (tensorHom f₁ f₂) (tensorHom g₁ g₂)
  /-- Right unitality of tensor on morphisms: `f ⊗ id_I ≍ f`. -/
  tensorHom_unit_right : ∀ {X Y : Obj} (f : str.Hom X Y),
    HEq (tensorHom f (str.id tensorUnit)) f
  /-- Left unitality of tensor on morphisms: `id_I ⊗ f ≍ f`. -/
  tensorHom_unit_left : ∀ {X Y : Obj} (f : str.Hom X Y),
    HEq (tensorHom (str.id tensorUnit) f) f
  /-- Associativity of tensor on morphisms: `(f ⊗ g) ⊗ h ≍ f ⊗ (g ⊗ h)`. -/
  tensorHom_assoc : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Obj}
    (f : str.Hom X₁ Y₁) (g : str.Hom X₂ Y₂) (h : str.Hom X₃ Y₃),
    HEq (tensorHom (tensorHom f g) h) (tensorHom f (tensorHom g h))

namespace StrictMonCat

scoped[Papers.arxiv_2603_16375] attribute [instance] StrictMonCat.str

instance : CoeSort StrictMonCat.{v, u} (Type u) := ⟨StrictMonCat.Obj⟩

/-- The strict monoid of objects `(C_obj, ⊗, I)` of a strict monoidal category. -/
@[expose, instance_reducible]
def objMonoid (C : StrictMonCat.{v, u}) : Monoid C.Obj where
  mul := C.tensorObj
  one := C.tensorUnit
  mul_assoc := C.tensor_assoc
  one_mul := C.unit_tensor
  mul_one := C.tensor_unit

/-- Left whiskering `X ◁ f := id_X ⊗ f` in a strict monoidal category. -/
@[expose]
def whiskerLeft (C : StrictMonCat.{v, u}) (X : C.Obj) {Y₁ Y₂ : C.Obj} (f : Y₁ ⟶ Y₂) :
    C.tensorObj X Y₁ ⟶ C.tensorObj X Y₂ :=
  C.tensorHom (𝟙 X) f

/-- Right whiskering `f ▷ Y := f ⊗ id_Y` in a strict monoidal category. -/
@[expose]
def whiskerRight (C : StrictMonCat.{v, u}) {X₁ X₂ : C.Obj} (f : X₁ ⟶ X₂) (Y : C.Obj) :
    C.tensorObj X₁ Y ⟶ C.tensorObj X₂ Y :=
  C.tensorHom f (𝟙 Y)

theorem tensorHom_eqToHom_eq (C : StrictMonCat.{v, u})
    {X₁ Y₁ X₂ Y₂ : C.Obj} (hx : X₁ = Y₁) (hy : X₂ = Y₂) :
    C.tensorHom (eqToHom hx) (eqToHom hy) =
      eqToHom (congrArg₂ C.tensorObj hx hy) := by
  subst hx; subst hy
  exact C.tensorHom_id_id X₁ X₂

theorem whiskerLeft_eqToHom (C : StrictMonCat.{v, u}) (X : C.Obj) {Y₁ Y₂ : C.Obj}
    (hy : Y₁ = Y₂) :
    C.tensorHom (𝟙 X) (eqToHom hy) = eqToHom (congrArg (C.tensorObj X) hy) := by
  subst hy
  exact C.tensorHom_id_id X Y₁

theorem whiskerRight_eqToHom (C : StrictMonCat.{v, u}) {X₁ X₂ : C.Obj}
    (hx : X₁ = X₂) (Y : C.Obj) :
    C.tensorHom (eqToHom hx) (𝟙 Y) = eqToHom (congrArg (C.tensorObj · Y) hx) := by
  subst hx
  exact C.tensorHom_id_id X₁ Y

/-- Canonical `MonoidalCategoryStruct` on a strict monoidal category. -/
@[expose, instance_reducible]
def toMonoidalCategoryStruct (C : StrictMonCat.{v, u}) :
    @MonoidalCategoryStruct C.Obj C.str where
  tensorObj := C.tensorObj
  whiskerLeft X _ _ f := C.tensorHom (𝟙 X) f
  whiskerRight f Y := C.tensorHom f (𝟙 Y)
  tensorHom := C.tensorHom
  tensorUnit := C.tensorUnit
  associator X Y Z := eqToIso (C.tensor_assoc X Y Z)
  leftUnitor X := eqToIso (C.unit_tensor X)
  rightUnitor X := eqToIso (C.tensor_unit X)

/-- Canonical `Mathlib.CategoryTheory.MonoidalCategory` structure on a strict monoidal category
with strict `eqToIso` associators and unitors. -/
@[expose, instance_reducible]
def toMonoidalCategory (C : StrictMonCat.{v, u}) : @MonoidalCategory C.Obj C.str :=
  let _ := C.str
  let _ := C.toMonoidalCategoryStruct
  { toMonoidalCategoryStruct := C.toMonoidalCategoryStruct
    tensorHom_def {X₁ Y₁ X₂ Y₂} f g := by
      change C.tensorHom f g =
        C.tensorHom f (𝟙 X₂) ≫ C.tensorHom (𝟙 Y₁) g
      rw [← C.tensorHom_comp f (𝟙 Y₁) (𝟙 X₂) g, Category.comp_id, Category.id_comp]
    id_tensorHom_id := C.tensorHom_id_id
    tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := (C.tensorHom_comp f₁ g₁ f₂ g₂).symm
    whiskerLeft_id X Y := C.tensorHom_id_id X Y
    id_whiskerRight X Y := C.tensorHom_id_id X Y
    associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
      change C.tensorHom (C.tensorHom f₁ f₂) f₃ ≫ eqToHom (C.tensor_assoc Y₁ Y₂ Y₃) =
        eqToHom (C.tensor_assoc X₁ X₂ X₃) ≫ C.tensorHom f₁ (C.tensorHom f₂ f₃)
      exact eqToHom_comp_eq_of_heq' (C.tensor_assoc X₁ X₂ X₃)
        (C.tensor_assoc Y₁ Y₂ Y₃) (C.tensorHom_assoc f₁ f₂ f₃)
    leftUnitor_naturality {X Y} f := by
      change C.tensorHom (𝟙 C.tensorUnit) f ≫ eqToHom (C.unit_tensor Y) =
        eqToHom (C.unit_tensor X) ≫ f
      exact eqToHom_comp_eq_of_heq' (C.unit_tensor X) (C.unit_tensor Y)
        (C.tensorHom_unit_left f)
    rightUnitor_naturality {X Y} f := by
      change C.tensorHom f (𝟙 C.tensorUnit) ≫ eqToHom (C.tensor_unit Y) =
        eqToHom (C.tensor_unit X) ≫ f
      exact eqToHom_comp_eq_of_heq' (C.tensor_unit X) (C.tensor_unit Y)
        (C.tensorHom_unit_right f)
    pentagon W X Y Z := by
      change C.tensorHom (eqToHom (C.tensor_assoc W X Y)) (𝟙 Z) ≫
          eqToHom (C.tensor_assoc W (C.tensorObj X Y) Z) ≫
            C.tensorHom (𝟙 W) (eqToHom (C.tensor_assoc X Y Z)) =
        eqToHom (C.tensor_assoc (C.tensorObj W X) Y Z) ≫
          eqToHom (C.tensor_assoc W X (C.tensorObj Y Z))
      rw [C.whiskerRight_eqToHom, C.whiskerLeft_eqToHom]
      simp
    triangle X Y := by
      change eqToHom (C.tensor_assoc X C.tensorUnit Y) ≫
          C.tensorHom (𝟙 X) (eqToHom (C.unit_tensor Y)) =
        C.tensorHom (eqToHom (C.tensor_unit X)) (𝟙 Y)
      rw [C.whiskerLeft_eqToHom, C.whiskerRight_eqToHom]
      simp }

end StrictMonCat

/-- A strict monoidal functor `F : C → D` between strict monoidal categories. -/
@[ext]
structure StrictMonFunctor (C D : StrictMonCat.{v, u}) where
  /-- The underlying functor. -/
  toFunctor : C.Obj ⥤ D.Obj
  /-- Strict preservation of the tensor unit. -/
  map_tensorUnit : toFunctor.obj C.tensorUnit = D.tensorUnit
  /-- Strict preservation of object tensor products. -/
  map_tensorObj (X Y : C.Obj) :
    toFunctor.obj (C.tensorObj X Y) = D.tensorObj (toFunctor.obj X) (toFunctor.obj Y)
  /-- Strict preservation of morphism tensor products. -/
  map_tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : C.Obj} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
    HEq (toFunctor.map (C.tensorHom f g)) (D.tensorHom (toFunctor.map f) (toFunctor.map g))

namespace StrictMonFunctor

/-- Identity strict monoidal functor. -/
@[expose]
def id (C : StrictMonCat.{v, u}) : StrictMonFunctor C C where
  toFunctor := 𝟭 C.Obj
  map_tensorUnit := rfl
  map_tensorObj _ _ := rfl
  map_tensorHom _ _ := HEq.rfl

/-- Composition of strict monoidal functors. -/
@[expose]
def comp {C D E : StrictMonCat.{v, u}}
    (F : StrictMonFunctor C D) (G : StrictMonFunctor D E) : StrictMonFunctor C E where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  map_tensorUnit := by simp [F.map_tensorUnit, G.map_tensorUnit]
  map_tensorObj X Y := by simp [F.map_tensorObj, G.map_tensorObj]
  map_tensorHom {X₁ Y₁ X₂ Y₂} f g := by
    refine heq_of_eqToHom_comp_eq (by simp [F.map_tensorObj, G.map_tensorObj])
      (by simp [F.map_tensorObj, G.map_tensorObj]) ?_
    have hF := eqToHom_comp_eq_of_heq (F.map_tensorObj X₁ X₂) (F.map_tensorObj Y₁ Y₂)
      (F.map_tensorHom f g)
    have hG := eqToHom_comp_eq_of_heq (G.map_tensorObj (F.toFunctor.obj X₁) (F.toFunctor.obj X₂))
      (G.map_tensorObj (F.toFunctor.obj Y₁) (F.toFunctor.obj Y₂))
      (G.map_tensorHom (F.toFunctor.map f) (F.toFunctor.map g))
    dsimp only [Functor.comp_obj, Functor.comp_map]
    rw [← hG, ← hF]
    simp [Functor.map_comp, eqToHom_map]

/-- Bridge to Mathlib's `Functor.Monoidal` on `F.toFunctor`. -/
@[expose, instance_reducible]
def toFunctorMonoidal {C D : StrictMonCat.{v, u}} (F : StrictMonFunctor C D) :
    @Functor.Monoidal C.Obj C.str C.toMonoidalCategory D.Obj D.str D.toMonoidalCategory
      F.toFunctor :=
  let _ := C.toMonoidalCategory
  let _ := D.toMonoidalCategory
  Functor.CoreMonoidal.toMonoidal
    { εIso := eqToIso F.map_tensorUnit.symm
      μIso := fun X Y ↦ eqToIso (F.map_tensorObj X Y).symm
      μIso_hom_natural_left := fun {X Y} f X' ↦ by
        have h := eqToHom_comp_eq_of_heq (F.map_tensorObj X X') (F.map_tensorObj Y X')
          (F.map_tensorHom f (𝟙 X'))
        rw [F.toFunctor.map_id X'] at h
        change D.tensorHom (F.toFunctor.map f) (𝟙 (F.toFunctor.obj X')) ≫
            eqToHom (F.map_tensorObj Y X').symm =
          eqToHom (F.map_tensorObj X X').symm ≫
            F.toFunctor.map (C.tensorHom f (𝟙 X'))
        rw [← h]
        simp
      μIso_hom_natural_right := fun {X Y} X' f ↦ by
        have h := eqToHom_comp_eq_of_heq (F.map_tensorObj X' X) (F.map_tensorObj X' Y)
          (F.map_tensorHom (𝟙 X') f)
        rw [F.toFunctor.map_id X'] at h
        change D.tensorHom (𝟙 (F.toFunctor.obj X')) (F.toFunctor.map f) ≫
            eqToHom (F.map_tensorObj X' Y).symm =
          eqToHom (F.map_tensorObj X' X).symm ≫
            F.toFunctor.map (C.tensorHom (𝟙 X') f)
        rw [← h]
        simp
      associativity := fun X Y Z ↦ by
        change D.tensorHom (eqToHom (F.map_tensorObj X Y).symm) (𝟙 (F.toFunctor.obj Z)) ≫
            eqToHom (F.map_tensorObj (C.tensorObj X Y) Z).symm ≫
              F.toFunctor.map (eqToHom (C.tensor_assoc X Y Z)) =
          eqToHom (D.tensor_assoc (F.toFunctor.obj X) (F.toFunctor.obj Y) (F.toFunctor.obj Z)) ≫
            D.tensorHom (𝟙 (F.toFunctor.obj X)) (eqToHom (F.map_tensorObj Y Z).symm) ≫
              eqToHom (F.map_tensorObj X (C.tensorObj Y Z)).symm
        rw [D.whiskerRight_eqToHom, D.whiskerLeft_eqToHom]
        simp [eqToHom_map]
      left_unitality := fun X ↦ by
        change eqToHom (D.unit_tensor (F.toFunctor.obj X)) =
          D.tensorHom (eqToHom F.map_tensorUnit.symm) (𝟙 (F.toFunctor.obj X)) ≫
            eqToHom (F.map_tensorObj C.tensorUnit X).symm ≫
              F.toFunctor.map (eqToHom (C.unit_tensor X))
        rw [D.whiskerRight_eqToHom]
        simp [eqToHom_map]
      right_unitality := fun X ↦ by
        change eqToHom (D.tensor_unit (F.toFunctor.obj X)) =
          D.tensorHom (𝟙 (F.toFunctor.obj X)) (eqToHom F.map_tensorUnit.symm) ≫
            eqToHom (F.map_tensorObj X C.tensorUnit).symm ≫
              F.toFunctor.map (eqToHom (C.tensor_unit X))
        rw [D.whiskerLeft_eqToHom]
        simp [eqToHom_map] }

end StrictMonFunctor

instance instCategoryStrictMonCat : Category StrictMonCat.{v, u} where
  Hom := StrictMonFunctor
  id := StrictMonFunctor.id
  comp := StrictMonFunctor.comp
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-- A symmetric strict monoidal category (Definition `symstrmoncat`). -/
structure SymStrictMonCat : Type (max u v + 1) extends StrictMonCat.{v, u} where
  /-- Symmetry braiding `σ_{X, Y} : X ⊗ Y → Y ⊗ X`. -/
  braiding (X Y : Obj) : tensorObj X Y ⟶ tensorObj Y X
  /-- Naturality of the braiding. -/
  braiding_naturality : ∀ {X₁ X₂ Y₁ Y₂ : Obj} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
    tensorHom f g ≫ braiding X₂ Y₂ = braiding X₁ Y₁ ≫ tensorHom g f
  /-- Symmetry axiom `σ_{X, Y} ≫ σ_{Y, X} = id`. -/
  braiding_symm (X Y : Obj) : braiding X Y ≫ braiding Y X = 𝟙 (tensorObj X Y)
  /-- Hexagon axiom `(σ_{X, Y} ⊗ id_Z) ≫ (id_Y ⊗ σ_{X, Z}) ≍ σ_{X, Y ⊗ Z}`. -/
  braiding_assoc (X Y Z : Obj) :
    HEq (tensorHom (braiding X Y) (𝟙 Z) ≫
      eqToHom (tensor_assoc Y X Z) ≫ tensorHom (𝟙 Y) (braiding X Z))
      (braiding X (tensorObj Y Z))
  /-- Unit axiom `σ_{X, I} ≍ id_X`. -/
  braiding_unit (X : Obj) : HEq (braiding X tensorUnit) (𝟙 X)

namespace SymStrictMonCat

/-- Canonical `Mathlib.CategoryTheory.SymmetricCategory` structure on `SymStrictMonCat`. -/
@[expose, instance_reducible]
def toSymmetricCategory (C : SymStrictMonCat.{v, u}) :
    @SymmetricCategory C.Obj C.str C.toStrictMonCat.toMonoidalCategory :=
  let _ := C.toStrictMonCat.toMonoidalCategory
  let hexF : ∀ A B D : C.Obj,
      eqToHom (C.tensor_assoc A B D) ≫ C.braiding A (C.tensorObj B D) ≫
        eqToHom (C.tensor_assoc B D A) =
      C.tensorHom (C.braiding A B) (𝟙 D) ≫ eqToHom (C.tensor_assoc B A D) ≫
        C.tensorHom (𝟙 B) (C.braiding A D) := fun A B D ↦ by
    have h := eqToHom_comp_eq_of_heq (C.tensor_assoc A B D) (C.tensor_assoc B D A).symm
      (C.braiding_assoc A B D)
    have h' := congrArg (fun k ↦ eqToHom (C.tensor_assoc A B D) ≫ k ≫
      eqToHom (C.tensor_assoc B D A)) h
    simpa [Category.assoc] using h'.symm
  { braiding := fun X Y ↦
      { hom := C.braiding X Y
        inv := C.braiding Y X
        hom_inv_id := C.braiding_symm X Y
        inv_hom_id := C.braiding_symm Y X }
    braiding_naturality_right := fun X {Y Z} f ↦ by
      change C.tensorHom (𝟙 X) f ≫ C.braiding X Z = C.braiding X Y ≫ C.tensorHom f (𝟙 X)
      exact C.braiding_naturality (𝟙 X) f
    braiding_naturality_left := fun {X Y} f Z ↦ by
      change C.tensorHom f (𝟙 Z) ≫ C.braiding Y Z = C.braiding X Z ≫ C.tensorHom (𝟙 Z) f
      exact C.braiding_naturality f (𝟙 Z)
    hexagon_forward := fun X Y Z ↦ by
      change eqToHom (C.tensor_assoc X Y Z) ≫ C.braiding X (C.tensorObj Y Z) ≫
          eqToHom (C.tensor_assoc Y Z X) =
        C.tensorHom (C.braiding X Y) (𝟙 Z) ≫ eqToHom (C.tensor_assoc Y X Z) ≫
          C.tensorHom (𝟙 Y) (C.braiding X Z)
      exact hexF X Y Z
    hexagon_reverse := fun X Y Z ↦ by
      change eqToHom (C.tensor_assoc X Y Z).symm ≫ C.braiding (C.tensorObj X Y) Z ≫
          eqToHom (C.tensor_assoc Z X Y).symm =
        C.tensorHom (𝟙 X) (C.braiding Y Z) ≫ eqToHom (C.tensor_assoc X Z Y).symm ≫
          C.tensorHom (C.braiding X Z) (𝟙 Y)
      have hf := hexF Z X Y
      have hleft :
          (eqToHom (C.tensor_assoc Z X Y) ≫ C.braiding Z (C.tensorObj X Y) ≫
              eqToHom (C.tensor_assoc X Y Z)) ≫
            (eqToHom (C.tensor_assoc X Y Z).symm ≫ C.braiding (C.tensorObj X Y) Z ≫
              eqToHom (C.tensor_assoc Z X Y).symm) =
            𝟙 (C.tensorObj (C.tensorObj Z X) Y) := by
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc (C.braiding Z (C.tensorObj X Y)), C.braiding_symm,
          Category.id_comp]
        simp
      have hright :
          (C.tensorHom (C.braiding Z X) (𝟙 Y) ≫ eqToHom (C.tensor_assoc X Z Y) ≫
              C.tensorHom (𝟙 X) (C.braiding Z Y)) ≫
            (C.tensorHom (𝟙 X) (C.braiding Y Z) ≫ eqToHom (C.tensor_assoc X Z Y).symm ≫
              C.tensorHom (C.braiding X Z) (𝟙 Y)) =
            𝟙 (C.tensorObj (C.tensorObj Z X) Y) := by
        calc
          (C.tensorHom (C.braiding Z X) (𝟙 Y) ≫ eqToHom (C.tensor_assoc X Z Y) ≫
              C.tensorHom (𝟙 X) (C.braiding Z Y)) ≫
            (C.tensorHom (𝟙 X) (C.braiding Y Z) ≫ eqToHom (C.tensor_assoc X Z Y).symm ≫
              C.tensorHom (C.braiding X Z) (𝟙 Y))
            = C.tensorHom (C.braiding Z X) (𝟙 Y) ≫ eqToHom (C.tensor_assoc X Z Y) ≫
                (C.tensorHom (𝟙 X) (C.braiding Z Y) ≫ C.tensorHom (𝟙 X) (C.braiding Y Z)) ≫
                  eqToHom (C.tensor_assoc X Z Y).symm ≫
                    C.tensorHom (C.braiding X Z) (𝟙 Y) := by
              simp only [Category.assoc]
          _ = C.tensorHom (C.braiding Z X) (𝟙 Y) ≫ eqToHom (C.tensor_assoc X Z Y) ≫
                𝟙 (C.tensorObj X (C.tensorObj Z Y)) ≫
                  eqToHom (C.tensor_assoc X Z Y).symm ≫
                    C.tensorHom (C.braiding X Z) (𝟙 Y) := by
              rw [← C.tensorHom_comp (𝟙 X) (𝟙 X) (C.braiding Z Y) (C.braiding Y Z),
                Category.id_comp, C.braiding_symm, C.tensorHom_id_id]
          _ = C.tensorHom (C.braiding Z X) (𝟙 Y) ≫ C.tensorHom (C.braiding X Z) (𝟙 Y) := by
              simp
          _ = 𝟙 (C.tensorObj (C.tensorObj Z X) Y) := by
              rw [← C.tensorHom_comp (C.braiding Z X) (C.braiding X Z) (𝟙 Y) (𝟙 Y),
                C.braiding_symm, Category.id_comp, C.tensorHom_id_id]
      have hmid :
          (C.tensorHom (C.braiding Z X) (𝟙 Y) ≫ eqToHom (C.tensor_assoc X Z Y) ≫
              C.tensorHom (𝟙 X) (C.braiding Z Y)) ≫
            (eqToHom (C.tensor_assoc X Y Z).symm ≫ C.braiding (C.tensorObj X Y) Z ≫
              eqToHom (C.tensor_assoc Z X Y).symm) =
            𝟙 (C.tensorObj (C.tensorObj Z X) Y) := by
        rw [← hf]; exact hleft
      have heq := hmid.trans hright.symm
      have hiso : IsIso (C.tensorHom (C.braiding Z X) (𝟙 Y) ≫
          eqToHom (C.tensor_assoc X Z Y) ≫ C.tensorHom (𝟙 X) (C.braiding Z Y)) := by
        rw [← hf]
        refine IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' ?_ inferInstance)
        exact ⟨⟨C.braiding (C.tensorObj X Y) Z, C.braiding_symm _ _, C.braiding_symm _ _⟩⟩
      exact (cancel_epi _).mp heq
    symmetry := fun X Y ↦ C.braiding_symm X Y }

end SymStrictMonCat

/-- A symmetric strict monoidal functor preserving the symmetry braidings. -/
@[ext]
structure SymStrictMonFunctor (C D : SymStrictMonCat.{v, u}) extends
    StrictMonFunctor C.toStrictMonCat D.toStrictMonCat where
  /-- Strict preservation of symmetry braidings. -/
  map_braiding (X Y : C.Obj) :
    HEq (toFunctor.map (C.braiding X Y))
      (D.braiding (toFunctor.obj X) (toFunctor.obj Y))

namespace SymStrictMonFunctor

/-- Identity symmetric strict monoidal functor. -/
@[expose]
def id (C : SymStrictMonCat.{v, u}) : SymStrictMonFunctor C C where
  toStrictMonFunctor := StrictMonFunctor.id C.toStrictMonCat
  map_braiding _ _ := HEq.rfl

/-- Composition of symmetric strict monoidal functors. -/
@[expose]
def comp {C D E : SymStrictMonCat.{v, u}}
    (F : SymStrictMonFunctor C D) (G : SymStrictMonFunctor D E) :
    SymStrictMonFunctor C E where
  toStrictMonFunctor := StrictMonFunctor.comp F.toStrictMonFunctor G.toStrictMonFunctor
  map_braiding X Y := by
    refine heq_of_eqToHom_comp_eq
      (by dsimp [StrictMonFunctor.comp]; rw [F.map_tensorObj, G.map_tensorObj])
      (by dsimp [StrictMonFunctor.comp]; rw [F.map_tensorObj, G.map_tensorObj]) ?_
    have hF := eqToHom_comp_eq_of_heq (F.map_tensorObj X Y) (F.map_tensorObj Y X)
      (F.map_braiding X Y)
    have hG := eqToHom_comp_eq_of_heq
      (G.map_tensorObj (F.toFunctor.obj X) (F.toFunctor.obj Y))
      (G.map_tensorObj (F.toFunctor.obj Y) (F.toFunctor.obj X))
      (G.map_braiding (F.toFunctor.obj X) (F.toFunctor.obj Y))
    dsimp only [StrictMonFunctor.comp, Functor.comp_obj, Functor.comp_map]
    rw [← hG, ← hF]
    simp [Functor.map_comp, eqToHom_map]

end SymStrictMonFunctor

instance instCategorySymStrictMonCat : Category SymStrictMonCat.{v, u} where
  Hom := SymStrictMonFunctor
  id := SymStrictMonFunctor.id
  comp := SymStrictMonFunctor.comp
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-- A strict cartesian monoidal category: a strict monoidal category whose unit is terminal
and whose monoidal product is a chosen binary product. -/
structure CartStrictMonCat : Type (max u v + 1) extends StrictMonCat.{v, u} where
  /-- The tensor unit is terminal. -/
  isTerminalUnit : let _ := str; Limits.IsTerminal tensorUnit
  /-- First projection from `X ⊗ Y`. -/
  fst (X Y : Obj) : tensorObj X Y ⟶ X
  /-- Second projection from `X ⊗ Y`. -/
  snd (X Y : Obj) : tensorObj X Y ⟶ Y
  /-- Compatibility of `fst` with deleting the second factor via the terminal unit. -/
  fst_def (X Y : Obj) :
    fst X Y = tensorHom (𝟙 X) (isTerminalUnit.from Y) ≫ eqToHom (tensor_unit X)
  /-- Compatibility of `snd` with deleting the first factor via the terminal unit. -/
  snd_def (X Y : Obj) :
    snd X Y = tensorHom (isTerminalUnit.from X) (𝟙 Y) ≫ eqToHom (unit_tensor Y)
  /-- Chosen binary product limit witness for `(X ⊗ Y, fst X Y, snd X Y)`. -/
  isBinaryProduct (X Y : Obj) :
    let _ := str; Limits.IsLimit (Limits.BinaryFan.mk (fst X Y) (snd X Y))

namespace CartStrictMonCat

/-- Canonical `Mathlib.CategoryTheory.CartesianMonoidalCategory` structure on `CartStrictMonCat`. -/
@[expose, instance_reducible]
def toCartesianMonoidalCategory (C : CartStrictMonCat.{v, u}) :
    @CartesianMonoidalCategory C.Obj C.str :=
  let _ := C.str
  let _ := C.toStrictMonCat.toMonoidalCategory
  { toMonoidalCategory := C.toStrictMonCat.toMonoidalCategory
    isTerminalTensorUnit := C.isTerminalUnit
    fst := C.fst
    snd := C.snd
    fst_def := fun X Y ↦ C.fst_def X Y
    snd_def := fun X Y ↦ C.snd_def X Y
    tensorProductIsBinaryProduct := C.isBinaryProduct }

/-- Universal pairing map `⟨f, g⟩ : T ⟶ X ⊗ Y` in a cartesian strict monoidal category. -/
@[expose]
def lift {C : CartStrictMonCat.{v, u}} {T X Y : C.Obj}
    (f : T ⟶ X) (g : T ⟶ Y) : T ⟶ C.tensorObj X Y :=
  (C.isBinaryProduct X Y).lift (Limits.BinaryFan.mk f g)

@[simp]
theorem lift_fst {C : CartStrictMonCat.{v, u}} {T X Y : C.Obj}
    (f : T ⟶ X) (g : T ⟶ Y) : C.lift f g ≫ C.fst X Y = f :=
  (C.isBinaryProduct X Y).fac (Limits.BinaryFan.mk f g) ⟨Limits.WalkingPair.left⟩

@[simp]
theorem lift_snd {C : CartStrictMonCat.{v, u}} {T X Y : C.Obj}
    (f : T ⟶ X) (g : T ⟶ Y) : C.lift f g ≫ C.snd X Y = g :=
  (C.isBinaryProduct X Y).fac (Limits.BinaryFan.mk f g) ⟨Limits.WalkingPair.right⟩

theorem hom_ext {C : CartStrictMonCat.{v, u}} {T X Y : C.Obj} {f g : T ⟶ C.tensorObj X Y}
    (hf : f ≫ C.fst X Y = g ≫ C.fst X Y) (hs : f ≫ C.snd X Y = g ≫ C.snd X Y) : f = g := by
  let _ := C.toCartesianMonoidalCategory
  exact CartesianMonoidalCategory.hom_ext f g hf hs

theorem lift_eq_cartesian {C : CartStrictMonCat.{v, u}} {T X Y : C.Obj}
    (f : T ⟶ X) (g : T ⟶ Y) :
    C.lift f g =
      @CartesianMonoidalCategory.lift C.Obj C.str C.toCartesianMonoidalCategory T X Y f g := by
  let _ := C.toCartesianMonoidalCategory
  apply CartesianMonoidalCategory.hom_ext
  · rw [CartesianMonoidalCategory.lift_fst]
    change C.lift f g ≫ C.fst X Y = f
    exact lift_fst f g
  · rw [CartesianMonoidalCategory.lift_snd]
    change C.lift f g ≫ C.snd X Y = g
    exact lift_snd f g

private theorem lift_snd_fst_eq_braiding (C : CartStrictMonCat.{v, u}) (A B : C.Obj) :
    let _ := C.toCartesianMonoidalCategory
    let _ := @BraidedCategory.ofCartesianMonoidalCategory C.Obj C.str C.toCartesianMonoidalCategory
    C.lift (C.snd A B) (C.fst A B) = (β_ A B).hom := by
  let _ := C.toCartesianMonoidalCategory
  let _ := @BraidedCategory.ofCartesianMonoidalCategory C.Obj C.str C.toCartesianMonoidalCategory
  rw [C.lift_eq_cartesian]
  change @CartesianMonoidalCategory.lift C.Obj C.str C.toCartesianMonoidalCategory _ _ _
      (SemiCartesianMonoidalCategory.snd A B) (SemiCartesianMonoidalCategory.fst A B) =
    (β_ A B).hom
  exact CartesianMonoidalCategory.lift_snd_fst

open MonoidalCategory BraidedCategory in
/-- The canonical symmetric strict monoidal structure induced by binary products, with braiding
`⟨π₂, π₁⟩`. -/
@[expose]
def toSymStrictMonCat (C : CartStrictMonCat.{v, u}) : SymStrictMonCat.{v, u} where
  toStrictMonCat := C.toStrictMonCat
  braiding X Y := C.lift (C.snd X Y) (C.fst X Y)
  braiding_naturality {X₁ X₂ Y₁ Y₂} f g := by
    let _ := C.toCartesianMonoidalCategory
    let _ := @BraidedCategory.ofCartesianMonoidalCategory C.Obj C.str C.toCartesianMonoidalCategory
    rw [lift_snd_fst_eq_braiding C X₁ Y₁, lift_snd_fst_eq_braiding C X₂ Y₂]
    exact BraidedCategory.braiding_naturality f g
  braiding_symm X Y := by
    let _ := C.toCartesianMonoidalCategory
    let _ := @BraidedCategory.ofCartesianMonoidalCategory C.Obj C.str C.toCartesianMonoidalCategory
    rw [lift_snd_fst_eq_braiding C X Y, lift_snd_fst_eq_braiding C Y X]
    exact SymmetricCategory.symmetry X Y
  braiding_assoc X Y Z := by
    let _ := C.toCartesianMonoidalCategory
    let _ := @BraidedCategory.ofCartesianMonoidalCategory C.Obj C.str C.toCartesianMonoidalCategory
    refine heq_of_eqToHom_comp_eq (C.tensor_assoc X Y Z) (C.tensor_assoc Y Z X).symm ?_
    rw [lift_snd_fst_eq_braiding C X Y, lift_snd_fst_eq_braiding C X Z,
      lift_snd_fst_eq_braiding C X (C.tensorObj Y Z)]
    have hf := BraidedCategory.hexagon_forward X Y Z
    change (α_ X Y Z).inv ≫
        ((β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom) ≫
        (α_ Y Z X).inv =
      (β_ X (Y ⊗ Z)).hom
    rw [← hf]
    simp [Category.assoc]
  braiding_unit X := by
    let _ := C.toCartesianMonoidalCategory
    refine heq_of_eqToHom_comp_eq (C.tensor_unit X) (C.unit_tensor X) ?_
    have htarget : C.lift (C.snd X C.tensorUnit) (C.fst X C.tensorUnit) =
        eqToHom (C.tensor_unit X) ≫ eqToHom (C.unit_tensor X).symm := by
      rw [C.lift_eq_cartesian]
      apply CartesianMonoidalCategory.hom_ext
      · change @CartesianMonoidalCategory.lift C.Obj C.str C.toCartesianMonoidalCategory _ _ _
            (SemiCartesianMonoidalCategory.snd X C.tensorUnit)
            (SemiCartesianMonoidalCategory.fst X C.tensorUnit) ≫
            SemiCartesianMonoidalCategory.fst C.tensorUnit X =
          (eqToHom (C.tensor_unit X) ≫ eqToHom (C.unit_tensor X).symm) ≫
            SemiCartesianMonoidalCategory.fst C.tensorUnit X
        exact C.isTerminalUnit.hom_ext _ _
      · change @CartesianMonoidalCategory.lift C.Obj C.str C.toCartesianMonoidalCategory _ _ _
            (SemiCartesianMonoidalCategory.snd X C.tensorUnit)
            (SemiCartesianMonoidalCategory.fst X C.tensorUnit) ≫
            SemiCartesianMonoidalCategory.snd C.tensorUnit X =
          (eqToHom (C.tensor_unit X) ≫ eqToHom (C.unit_tensor X).symm) ≫
            SemiCartesianMonoidalCategory.snd C.tensorUnit X
        rw [CartesianMonoidalCategory.lift_snd]
        simp only [SemiCartesianMonoidalCategory.fst_def, SemiCartesianMonoidalCategory.snd_def]
        have hu1 : C.isTerminalUnit.from C.tensorUnit = 𝟙 C.tensorUnit :=
          C.isTerminalUnit.hom_ext _ _
        change X ◁ (C.isTerminalUnit.from C.tensorUnit) ≫ (ρ_ X).hom =
          (eqToHom (C.tensor_unit X) ≫ eqToHom (C.unit_tensor X).symm) ≫
            (C.isTerminalUnit.from C.tensorUnit) ▷ X ≫ (λ_ X).hom
        rw [hu1, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight]
        change 𝟙 (X ⊗ 𝟙_ C.Obj) ≫ (ρ_ X).hom =
          (eqToHom (C.tensor_unit X) ≫ eqToHom (C.unit_tensor X).symm) ≫
            𝟙 (𝟙_ C.Obj ⊗ X) ≫ (λ_ X).hom
        rw [Category.id_comp (ρ_ X).hom, Category.id_comp (λ_ X).hom]
        change eqToHom (C.tensor_unit X) =
          (eqToHom (C.tensor_unit X) ≫ eqToHom (C.unit_tensor X).symm) ≫ eqToHom (C.unit_tensor X)
        simp
    rw [htarget]
    simp

theorem toSymStrictMonCat_braiding_eq (C : CartStrictMonCat.{v, u}) (X Y : C.Obj) :
    C.toSymStrictMonCat.braiding X Y = C.lift (C.snd X Y) (C.fst X Y) := rfl

/-- Any strict monoidal functor between cartesian strict monoidal categories preserves finite
products and therefore automatically preserves the canonical symmetry braidings. -/
theorem map_lift_snd_fst {C D : CartStrictMonCat.{v, u}}
    (F : StrictMonFunctor C.toStrictMonCat D.toStrictMonCat) (X Y : C.Obj) :
    HEq (F.toFunctor.map (C.lift (C.snd X Y) (C.fst X Y)))
      (D.lift (D.snd (F.toFunctor.obj X) (F.toFunctor.obj Y))
        (D.fst (F.toFunctor.obj X) (F.toFunctor.obj Y))) := by
  let _ := C.toCartesianMonoidalCategory
  let _ := D.toCartesianMonoidalCategory
  let _ := F.toFunctorMonoidal
  refine heq_of_eqToHom_comp_eq (F.map_tensorObj X Y) (F.map_tensorObj Y X) ?_
  have hfst : ∀ A B : C.Obj,
      eqToHom (F.map_tensorObj A B).symm ≫ F.toFunctor.map (C.fst A B) =
        D.fst (F.toFunctor.obj A) (F.toFunctor.obj B) := fun A B ↦
    Functor.Monoidal.μ_fst F.toFunctor A B
  have hsnd : ∀ A B : C.Obj,
      eqToHom (F.map_tensorObj A B).symm ≫ F.toFunctor.map (C.snd A B) =
        D.snd (F.toFunctor.obj A) (F.toFunctor.obj B) := fun A B ↦
    Functor.Monoidal.μ_snd F.toFunctor A B
  apply D.hom_ext
  · calc
      (eqToHom (F.map_tensorObj X Y).symm ≫
          F.toFunctor.map (C.lift (C.snd X Y) (C.fst X Y)) ≫
          eqToHom (F.map_tensorObj Y X)) ≫ D.fst (F.toFunctor.obj Y) (F.toFunctor.obj X)
        = eqToHom (F.map_tensorObj X Y).symm ≫
            F.toFunctor.map (C.lift (C.snd X Y) (C.fst X Y)) ≫
              (eqToHom (F.map_tensorObj Y X) ≫
                (eqToHom (F.map_tensorObj Y X).symm ≫ F.toFunctor.map (C.fst Y X))) := by
          rw [hfst Y X]; simp [Category.assoc]
      _ = eqToHom (F.map_tensorObj X Y).symm ≫
            F.toFunctor.map (C.lift (C.snd X Y) (C.fst X Y) ≫ C.fst Y X) := by
          simp [← Functor.map_comp]
      _ = eqToHom (F.map_tensorObj X Y).symm ≫ F.toFunctor.map (C.snd X Y) := by
          rw [C.lift_fst]
      _ = D.snd (F.toFunctor.obj X) (F.toFunctor.obj Y) := hsnd X Y
      _ = D.lift (D.snd (F.toFunctor.obj X) (F.toFunctor.obj Y))
            (D.fst (F.toFunctor.obj X) (F.toFunctor.obj Y)) ≫
          D.fst (F.toFunctor.obj Y) (F.toFunctor.obj X) := (D.lift_fst _ _).symm
  · calc
      (eqToHom (F.map_tensorObj X Y).symm ≫
          F.toFunctor.map (C.lift (C.snd X Y) (C.fst X Y)) ≫
          eqToHom (F.map_tensorObj Y X)) ≫ D.snd (F.toFunctor.obj Y) (F.toFunctor.obj X)
        = eqToHom (F.map_tensorObj X Y).symm ≫
            F.toFunctor.map (C.lift (C.snd X Y) (C.fst X Y)) ≫
              (eqToHom (F.map_tensorObj Y X) ≫
                (eqToHom (F.map_tensorObj Y X).symm ≫ F.toFunctor.map (C.snd Y X))) := by
          rw [hsnd Y X]; simp [Category.assoc]
      _ = eqToHom (F.map_tensorObj X Y).symm ≫
            F.toFunctor.map (C.lift (C.snd X Y) (C.fst X Y) ≫ C.snd Y X) := by
          simp [← Functor.map_comp]
      _ = eqToHom (F.map_tensorObj X Y).symm ≫ F.toFunctor.map (C.fst X Y) := by
          rw [C.lift_snd]
      _ = D.fst (F.toFunctor.obj X) (F.toFunctor.obj Y) := hfst X Y
      _ = D.lift (D.snd (F.toFunctor.obj X) (F.toFunctor.obj Y))
            (D.fst (F.toFunctor.obj X) (F.toFunctor.obj Y)) ≫
          D.snd (F.toFunctor.obj Y) (F.toFunctor.obj X) := (D.lift_snd _ _).symm

end CartStrictMonCat

/-- A cartesian monoidal functor between cartesian strict monoidal categories is simply a strict
monoidal functor (`arxivmain.tex` L1707). -/
abbrev CartStrictMonFunctor (C D : CartStrictMonCat.{v, u}) :=
  StrictMonFunctor C.toStrictMonCat D.toStrictMonCat

/-- Coercion of a cartesian strict monoidal functor to a symmetric strict monoidal functor. -/
def CartStrictMonFunctor.toSymStrictMonFunctor {C D : CartStrictMonCat.{v, u}}
    (F : CartStrictMonFunctor C D) :
    SymStrictMonFunctor C.toSymStrictMonCat D.toSymStrictMonCat where
  toFunctor := F.toFunctor
  map_tensorUnit := F.map_tensorUnit
  map_tensorObj := F.map_tensorObj
  map_tensorHom := F.map_tensorHom
  map_braiding X Y := CartStrictMonCat.map_lift_snd_fst F X Y

instance instCategoryCartStrictMonCat : Category CartStrictMonCat.{v, u} where
  Hom C D := CartStrictMonFunctor C D
  id C := StrictMonFunctor.id C.toStrictMonCat
  comp F G := StrictMonFunctor.comp F G
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-! ### Strict premonoidal categories, centers, and functors (Appendix A.2) -/

/-- A strict premonoidal category (Definition `defn:premonoidal`). -/
structure StrictPremonCat : Type (max u v + 1) where
  /-- The underlying type of objects. -/
  Obj : Type u
  /-- The underlying category structure on `Obj`. -/
  str : Category.{v} Obj
  /-- Monoidal product on objects. -/
  tensorObj : Obj → Obj → Obj
  /-- Monoidal unit object. -/
  tensorUnit : Obj
  /-- Strict associativity on objects. -/
  tensor_assoc (X Y Z : Obj) : tensorObj (tensorObj X Y) Z = tensorObj X (tensorObj Y Z)
  /-- Strict left unit on objects. -/
  unit_tensor (X : Obj) : tensorObj tensorUnit X = X
  /-- Strict right unit on objects. -/
  tensor_unit (X : Obj) : tensorObj X tensorUnit = X
  /-- Left whiskering `A ⋉ f`. -/
  whiskerLeft (A : Obj) {X Y : Obj} (f : str.Hom X Y) :
    str.Hom (tensorObj A X) (tensorObj A Y)
  /-- Left whiskering preserves identity. -/
  whiskerLeft_id (A X : Obj) : whiskerLeft A (str.id X) = str.id (tensorObj A X)
  /-- Left whiskering preserves composition. -/
  whiskerLeft_comp (A : Obj) {X Y Z : Obj} (f : str.Hom X Y) (g : str.Hom Y Z) :
    whiskerLeft A (str.comp f g) = str.comp (whiskerLeft A f) (whiskerLeft A g)
  /-- Right whiskering `f ⋊ A`. -/
  whiskerRight {X Y : Obj} (f : str.Hom X Y) (A : Obj) :
    str.Hom (tensorObj X A) (tensorObj Y A)
  /-- Right whiskering preserves identity. -/
  id_whiskerRight (X A : Obj) : whiskerRight (str.id X) A = str.id (tensorObj X A)
  /-- Right whiskering preserves composition. -/
  comp_whiskerRight {X Y Z : Obj} (f : str.Hom X Y) (g : str.Hom Y Z) (A : Obj) :
    whiskerRight (str.comp f g) A = str.comp (whiskerRight f A) (whiskerRight g A)
  /-- Mixed associativity `(A ⋉ f) ⋊ B ≍ A ⋉ (f ⋊ B)`. -/
  whiskerLeft_whiskerRight (A : Obj) {X Y : Obj} (f : str.Hom X Y) (B : Obj) :
    HEq (whiskerRight (whiskerLeft A f) B) (whiskerLeft A (whiskerRight f B))
  /-- Left associativity `(A ⊗ B) ⋉ f ≍ A ⋉ (B ⋉ f)`. -/
  tensor_whiskerLeft (A B : Obj) {X Y : Obj} (f : str.Hom X Y) :
    HEq (whiskerLeft (tensorObj A B) f) (whiskerLeft A (whiskerLeft B f))
  /-- Right associativity `f ⋊ (A ⊗ B) ≍ (f ⋊ A) ⋊ B`. -/
  whiskerRight_tensor {X Y : Obj} (f : str.Hom X Y) (A B : Obj) :
    HEq (whiskerRight f (tensorObj A B)) (whiskerRight (whiskerRight f A) B)
  /-- Left unitality `I ⋉ f ≍ f`. -/
  unit_whiskerLeft {X Y : Obj} (f : str.Hom X Y) :
    HEq (whiskerLeft tensorUnit f) f
  /-- Right unitality `f ⋊ I ≍ f`. -/
  whiskerRight_unit {X Y : Obj} (f : str.Hom X Y) :
    HEq (whiskerRight f tensorUnit) f

namespace StrictPremonCat

scoped[Papers.arxiv_2603_16375] attribute [instance] StrictPremonCat.str

instance : CoeSort StrictPremonCat.{v, u} (Type u) := ⟨StrictPremonCat.Obj⟩

theorem whiskerLeft_whiskerRight_eq (C : StrictPremonCat.{v, u}) (A : C.Obj)
    {X Y : C.Obj} (f : X ⟶ Y) (B : C.Obj) :
    C.whiskerRight (C.whiskerLeft A f) B =
      eqToHom (C.tensor_assoc A X B) ≫ C.whiskerLeft A (C.whiskerRight f B) ≫
        eqToHom (C.tensor_assoc A Y B).symm :=
  eqToHom_comp_eq_of_heq'' (C.tensor_assoc A X B) (C.tensor_assoc A Y B)
    (C.whiskerLeft_whiskerRight A f B)

theorem tensor_whiskerLeft_eq (C : StrictPremonCat.{v, u}) (A B : C.Obj)
    {X Y : C.Obj} (f : X ⟶ Y) :
    C.whiskerLeft (C.tensorObj A B) f =
      eqToHom (C.tensor_assoc A B X) ≫ C.whiskerLeft A (C.whiskerLeft B f) ≫
        eqToHom (C.tensor_assoc A B Y).symm :=
  eqToHom_comp_eq_of_heq'' (C.tensor_assoc A B X) (C.tensor_assoc A B Y)
    (C.tensor_whiskerLeft A B f)

theorem whiskerRight_tensor_eq (C : StrictPremonCat.{v, u}) {X Y : C.Obj}
    (f : X ⟶ Y) (A B : C.Obj) :
    C.whiskerRight f (C.tensorObj A B) =
      eqToHom (C.tensor_assoc X A B).symm ≫ C.whiskerRight (C.whiskerRight f A) B ≫
        eqToHom (C.tensor_assoc Y A B) :=
  eqToHom_comp_eq_of_heq'' (C.tensor_assoc X A B).symm (C.tensor_assoc Y A B).symm
    (C.whiskerRight_tensor f A B)

theorem unit_whiskerLeft_eq (C : StrictPremonCat.{v, u}) {X Y : C.Obj} (f : X ⟶ Y) :
    C.whiskerLeft C.tensorUnit f =
      eqToHom (C.unit_tensor X) ≫ f ≫ eqToHom (C.unit_tensor Y).symm :=
  eqToHom_comp_eq_of_heq'' (C.unit_tensor X) (C.unit_tensor Y) (C.unit_whiskerLeft f)

theorem whiskerRight_unit_eq (C : StrictPremonCat.{v, u}) {X Y : C.Obj} (f : X ⟶ Y) :
    C.whiskerRight f C.tensorUnit =
      eqToHom (C.tensor_unit X) ≫ f ≫ eqToHom (C.tensor_unit Y).symm :=
  eqToHom_comp_eq_of_heq'' (C.tensor_unit X) (C.tensor_unit Y) (C.whiskerRight_unit f)

/-- A morphism `f : A ⟶ B` in a strict premonoidal category is central if it interchanges
with every morphism `g : C ⟶ D` (Definition `defn:premonoidal_central`). -/
structure IsCentral (C : StrictPremonCat.{v, u}) {A B : C.Obj} (f : A ⟶ B) : Prop where
  /-- Left-then-right interchange `(A ⋉ g) ≫ (f ⋊ D) = (f ⋊ C) ≫ (B ⋉ g)`. -/
  central_left : ∀ {X Y : C.Obj} (g : X ⟶ Y),
    C.whiskerLeft A g ≫ C.whiskerRight f Y = C.whiskerRight f X ≫ C.whiskerLeft B g
  /-- Right-then-left interchange `(g ⋊ A) ≫ (Y ⋉ f) = (X ⋉ f) ≫ (g ⋊ B)`. -/
  central_right : ∀ {X Y : C.Obj} (g : X ⟶ Y),
    C.whiskerRight g A ≫ C.whiskerLeft Y f = C.whiskerLeft X f ≫ C.whiskerRight g B

theorem isCentral_id (C : StrictPremonCat.{v, u}) (A : C.Obj) : C.IsCentral (𝟙 A) where
  central_left _ := by simp [C.id_whiskerRight]
  central_right _ := by simp [C.whiskerLeft_id]

theorem isCentral_comp (C : StrictPremonCat.{v, u}) {A B D : C.Obj}
    {f : A ⟶ B} {h : B ⟶ D} (hf : C.IsCentral f) (hh : C.IsCentral h) :
    C.IsCentral (f ≫ h) where
  central_left g := by
    rw [C.comp_whiskerRight, ← Category.assoc, hf.central_left g, Category.assoc,
      hh.central_left g, ← Category.assoc, ← C.comp_whiskerRight]
  central_right g := by
    rw [C.whiskerLeft_comp, ← Category.assoc, hf.central_right g, Category.assoc,
      hh.central_right g, ← Category.assoc, ← C.whiskerLeft_comp]

theorem isCentral_whiskerLeft (C : StrictPremonCat.{v, u}) (A : C.Obj) {B D : C.Obj}
    {f : B ⟶ D} (hf : C.IsCentral f) : C.IsCentral (C.whiskerLeft A f) where
  central_left {X Y} g := by
    rw [C.tensor_whiskerLeft_eq, C.whiskerLeft_whiskerRight_eq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (C.whiskerLeft A (C.whiskerLeft B g)), ← C.whiskerLeft_comp,
      hf.central_left g, C.whiskerLeft_comp]
    rw [C.whiskerLeft_whiskerRight_eq, C.tensor_whiskerLeft_eq]
    simp [Category.assoc]
  central_right {X Y} g := by
    have hc := hf.central_right (C.whiskerRight g A)
    have hL' : C.whiskerRight (C.whiskerRight g A) B =
        eqToHom (C.tensor_assoc X A B) ≫ C.whiskerRight g (C.tensorObj A B) ≫
          eqToHom (C.tensor_assoc Y A B).symm :=
      (eqToHom_comp_eq_of_heq (C.tensor_assoc X A B).symm (C.tensor_assoc Y A B).symm
        (C.whiskerRight_tensor g A B)).symm
    have hR' : C.whiskerRight (C.whiskerRight g A) D =
        eqToHom (C.tensor_assoc X A D) ≫ C.whiskerRight g (C.tensorObj A D) ≫
          eqToHom (C.tensor_assoc Y A D).symm :=
      (eqToHom_comp_eq_of_heq (C.tensor_assoc X A D).symm (C.tensor_assoc Y A D).symm
        (C.whiskerRight_tensor g A D)).symm
    have heq :
        (eqToHom (C.tensor_assoc X A B) ≫ C.whiskerRight g (C.tensorObj A B) ≫
          eqToHom (C.tensor_assoc Y A B).symm) ≫ C.whiskerLeft (C.tensorObj Y A) f =
        C.whiskerLeft (C.tensorObj X A) f ≫
          (eqToHom (C.tensor_assoc X A D) ≫ C.whiskerRight g (C.tensorObj A D) ≫
            eqToHom (C.tensor_assoc Y A D).symm) := by
      rw [← hL', ← hR']; exact hc
    rw [C.tensor_whiskerLeft_eq X A f, C.tensor_whiskerLeft_eq Y A f] at heq
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at heq
    have heq2 := congrArg (fun k ↦ eqToHom (C.tensor_assoc X A B).symm ≫ k ≫
      eqToHom (C.tensor_assoc Y A D)) heq
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at heq2
    simpa [Category.assoc] using heq2

theorem isCentral_whiskerRight (C : StrictPremonCat.{v, u}) {B D : C.Obj}
    {f : B ⟶ D} (hf : C.IsCentral f) (A : C.Obj) : C.IsCentral (C.whiskerRight f A) where
  central_left {X Y} g := by
    have hc := hf.central_left (C.whiskerLeft A g)
    have h1 : C.whiskerLeft B (C.whiskerLeft A g) =
        eqToHom (C.tensor_assoc B A X).symm ≫ C.whiskerLeft (C.tensorObj B A) g ≫
          eqToHom (C.tensor_assoc B A Y) := by
      rw [C.tensor_whiskerLeft_eq B A g]; simp [Category.assoc]
    have h2 : C.whiskerLeft D (C.whiskerLeft A g) =
        eqToHom (C.tensor_assoc D A X).symm ≫ C.whiskerLeft (C.tensorObj D A) g ≫
          eqToHom (C.tensor_assoc D A Y) := by
      rw [C.tensor_whiskerLeft_eq D A g]; simp [Category.assoc]
    rw [h1, h2] at hc
    rw [C.whiskerRight_tensor_eq f A X, C.whiskerRight_tensor_eq f A Y] at hc
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hc
    have hc2 := congrArg (fun k ↦ eqToHom (C.tensor_assoc B A X) ≫ k ≫
      eqToHom (C.tensor_assoc D A Y).symm) hc
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hc2
    simpa [Category.assoc] using hc2
  central_right {X Y} g := by
    have hL : C.whiskerRight g (C.tensorObj B A) =
        eqToHom (C.tensor_assoc X B A).symm ≫ C.whiskerRight (C.whiskerRight g B) A ≫
          eqToHom (C.tensor_assoc Y B A) := C.whiskerRight_tensor_eq g B A
    have hR : C.whiskerRight g (C.tensorObj D A) =
        eqToHom (C.tensor_assoc X D A).symm ≫ C.whiskerRight (C.whiskerRight g D) A ≫
          eqToHom (C.tensor_assoc Y D A) := C.whiskerRight_tensor_eq g D A
    have h1 := C.whiskerLeft_whiskerRight_eq X f A
    have h2 := C.whiskerLeft_whiskerRight_eq Y f A
    have hc := congrArg (C.whiskerRight · A) (hf.central_right g)
    simp only [C.comp_whiskerRight] at hc
    rw [hL, hR]
    calc
      (eqToHom (C.tensor_assoc X B A).symm ≫ C.whiskerRight (C.whiskerRight g B) A ≫
          eqToHom (C.tensor_assoc Y B A)) ≫ C.whiskerLeft Y (C.whiskerRight f A)
        = eqToHom (C.tensor_assoc X B A).symm ≫
            C.whiskerRight (C.whiskerRight g B) A ≫
              (eqToHom (C.tensor_assoc Y B A) ≫ C.whiskerLeft Y (C.whiskerRight f A) ≫
                eqToHom (C.tensor_assoc Y D A).symm) ≫
                eqToHom (C.tensor_assoc Y D A) := by
          simp [Category.assoc]
      _ = eqToHom (C.tensor_assoc X B A).symm ≫
            (C.whiskerRight (C.whiskerRight g B) A ≫ C.whiskerRight (C.whiskerLeft Y f) A) ≫
              eqToHom (C.tensor_assoc Y D A) := by
          rw [← h2]; simp [Category.assoc]
      _ = eqToHom (C.tensor_assoc X B A).symm ≫
            (C.whiskerRight (C.whiskerLeft X f) A ≫ C.whiskerRight (C.whiskerRight g D) A) ≫
              eqToHom (C.tensor_assoc Y D A) := by
          rw [hc]
      _ = C.whiskerLeft X (C.whiskerRight f A) ≫
            eqToHom (C.tensor_assoc X D A).symm ≫
              C.whiskerRight (C.whiskerRight g D) A ≫
                eqToHom (C.tensor_assoc Y D A) := by
          rw [h1]; simp [Category.assoc]

/-- Category structure on the central morphisms of a strict premonoidal category. -/
@[expose, instance_reducible]
def centerCategory (C : StrictPremonCat.{v, u}) : Category.{v} C.Obj where
  Hom X Y := { f : C.str.Hom X Y // C.IsCentral f }
  id X := ⟨𝟙 X, C.isCentral_id X⟩
  comp f g := ⟨f.1 ≫ g.1, C.isCentral_comp f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

theorem centerCategory_eqToHom (C : StrictPremonCat.{v, u}) {X Y : C.Obj} (h : X = Y) :
    (@eqToHom C.Obj C.centerCategory.toCategoryStruct X Y h).1 = eqToHom h := by
  subst h
  exact (rfl : (@eqToHom C.Obj C.centerCategory.toCategoryStruct X X rfl).1 = eqToHom rfl)

private theorem center_heq_of_eqToHom_comp_eq (C : StrictPremonCat.{v, u})
    {X₁ X₂ Y₁ Y₂ : C.Obj} (hx : X₁ = X₂) (hy : Y₁ = Y₂)
    {f : C.centerCategory.Hom X₁ Y₁} {g : C.centerCategory.Hom X₂ Y₂}
    (h : eqToHom hx.symm ≫ f.1 ≫ eqToHom hy = g.1) : HEq f g := by
  subst hx; subst hy
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact heq_of_eq (Subtype.ext h)

/-- The center of a strict premonoidal category is the wide subcategory of central morphisms,
equipped with its canonical strict monoidal structure (`defn:premonoidal_centre`). -/
def center (C : StrictPremonCat.{v, u}) : StrictMonCat.{v, u} where
  Obj := C.Obj
  str := C.centerCategory
  tensorObj := C.tensorObj
  tensorUnit := C.tensorUnit
  tensor_assoc := C.tensor_assoc
  unit_tensor := C.unit_tensor
  tensor_unit := C.tensor_unit
  tensorHom {X₁ Y₁ X₂ Y₂} f g :=
    ⟨C.whiskerRight f.1 X₂ ≫ C.whiskerLeft Y₁ g.1,
      C.isCentral_comp (C.isCentral_whiskerRight f.2 X₂) (C.isCentral_whiskerLeft Y₁ g.2)⟩
  tensorHom_id_id X Y := by
    apply Subtype.ext
    change C.whiskerRight (𝟙 X) Y ≫ C.whiskerLeft X (𝟙 Y) = 𝟙 (C.tensorObj X Y)
    rw [C.id_whiskerRight, C.whiskerLeft_id, Category.id_comp]
  tensorHom_comp f₁ g₁ f₂ g₂ := by
    apply Subtype.ext
    change C.whiskerRight (f₁.1 ≫ g₁.1) _ ≫ C.whiskerLeft _ (f₂.1 ≫ g₂.1) =
      (C.whiskerRight f₁.1 _ ≫ C.whiskerLeft _ f₂.1) ≫
        (C.whiskerRight g₁.1 _ ≫ C.whiskerLeft _ g₂.1)
    rw [C.comp_whiskerRight, C.whiskerLeft_comp, Category.assoc,
      ← Category.assoc (C.whiskerRight g₁.1 _), ← g₁.2.central_left f₂.1]
    simp [Category.assoc]
  tensorHom_unit_right f := by
    refine C.center_heq_of_eqToHom_comp_eq (C.tensor_unit _) (C.tensor_unit _) ?_
    change eqToHom (C.tensor_unit _).symm ≫
        (C.whiskerRight f.1 C.tensorUnit ≫ C.whiskerLeft _ (𝟙 C.tensorUnit)) ≫
        eqToHom (C.tensor_unit _) = f.1
    rw [C.whiskerLeft_id, Category.comp_id, C.whiskerRight_unit_eq]
    simp [Category.assoc]
  tensorHom_unit_left f := by
    refine C.center_heq_of_eqToHom_comp_eq (C.unit_tensor _) (C.unit_tensor _) ?_
    change eqToHom (C.unit_tensor _).symm ≫
        (C.whiskerRight (𝟙 C.tensorUnit) _ ≫ C.whiskerLeft C.tensorUnit f.1) ≫
        eqToHom (C.unit_tensor _) = f.1
    rw [C.id_whiskerRight, Category.id_comp, C.unit_whiskerLeft_eq]
    simp [Category.assoc]
  tensorHom_assoc {X₁ Y₁ X₂ Y₂ X₃ Y₃} f g h := by
    refine C.center_heq_of_eqToHom_comp_eq (C.tensor_assoc X₁ X₂ X₃) (C.tensor_assoc Y₁ Y₂ Y₃) ?_
    change eqToHom (C.tensor_assoc X₁ X₂ X₃).symm ≫
        (C.whiskerRight (C.whiskerRight f.1 X₂ ≫ C.whiskerLeft Y₁ g.1) X₃ ≫
          C.whiskerLeft (C.tensorObj Y₁ Y₂) h.1) ≫
        eqToHom (C.tensor_assoc Y₁ Y₂ Y₃) =
      C.whiskerRight f.1 (C.tensorObj X₂ X₃) ≫
        C.whiskerLeft Y₁ (C.whiskerRight g.1 X₃ ≫ C.whiskerLeft Y₂ h.1)
    rw [C.comp_whiskerRight, C.whiskerLeft_comp,
      C.whiskerRight_tensor_eq f.1 X₂ X₃, C.whiskerLeft_whiskerRight_eq Y₁ g.1 X₃,
      C.tensor_whiskerLeft_eq Y₁ Y₂ h.1]
    simp [Category.assoc]

/-- Every strict monoidal category gives a strict premonoidal category in which all
morphisms are central. -/
@[expose]
def ofStrictMonCat (C : StrictMonCat.{v, u}) : StrictPremonCat.{v, u} where
  Obj := C.Obj
  str := C.str
  tensorObj := C.tensorObj
  tensorUnit := C.tensorUnit
  tensor_assoc := C.tensor_assoc
  unit_tensor := C.unit_tensor
  tensor_unit := C.tensor_unit
  whiskerLeft := C.whiskerLeft
  whiskerLeft_id X Y := C.tensorHom_id_id X Y
  whiskerLeft_comp A _ _ _ f g := by
    change C.tensorHom (𝟙 A) (f ≫ g) = C.tensorHom (𝟙 A) f ≫ C.tensorHom (𝟙 A) g
    rw [← C.tensorHom_comp (𝟙 A) (𝟙 A) f g, Category.id_comp]
  whiskerRight := C.whiskerRight
  id_whiskerRight X Y := C.tensorHom_id_id X Y
  comp_whiskerRight f g A := by
    change C.tensorHom (f ≫ g) (𝟙 A) = C.tensorHom f (𝟙 A) ≫ C.tensorHom g (𝟙 A)
    rw [← C.tensorHom_comp f g (𝟙 A) (𝟙 A), Category.id_comp]
  whiskerLeft_whiskerRight A _ _ f B := by
    change HEq (C.tensorHom (C.tensorHom (𝟙 A) f) (𝟙 B))
      (C.tensorHom (𝟙 A) (C.tensorHom f (𝟙 B)))
    exact C.tensorHom_assoc (𝟙 A) f (𝟙 B)
  tensor_whiskerLeft A B _ _ f := by
    change HEq (C.tensorHom (𝟙 (C.tensorObj A B)) f)
      (C.tensorHom (𝟙 A) (C.tensorHom (𝟙 B) f))
    rw [← C.tensorHom_id_id A B]
    exact C.tensorHom_assoc (𝟙 A) (𝟙 B) f
  whiskerRight_tensor f A B := by
    change HEq (C.tensorHom f (𝟙 (C.tensorObj A B)))
      (C.tensorHom (C.tensorHom f (𝟙 A)) (𝟙 B))
    rw [← C.tensorHom_id_id A B]
    exact (C.tensorHom_assoc f (𝟙 A) (𝟙 B)).symm
  unit_whiskerLeft f := C.tensorHom_unit_left f
  whiskerRight_unit f := C.tensorHom_unit_right f

theorem ofStrictMonCat_isCentral (C : StrictMonCat.{v, u}) {A B : C.Obj} (f : A ⟶ B) :
    (ofStrictMonCat C).IsCentral f where
  central_left {X Y} g := by
    have hL : ∀ {X' Y' : C.Obj} (g' : X' ⟶ Y'),
        C.tensorHom (𝟙 A) g' ≫ C.tensorHom f (𝟙 Y') =
          C.tensorHom f (𝟙 X') ≫ C.tensorHom (𝟙 B) g' := fun {X' Y'} g' ↦ by
      rw [← C.tensorHom_comp (𝟙 A) f g' (𝟙 Y'), ← C.tensorHom_comp f (𝟙 B) (𝟙 X') g',
        Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp]
    exact hL g
  central_right {X Y} g := by
    have hR : ∀ {X' Y' : C.Obj} (g' : X' ⟶ Y'),
        C.tensorHom g' (𝟙 A) ≫ C.tensorHom (𝟙 Y') f =
          C.tensorHom (𝟙 X') f ≫ C.tensorHom g' (𝟙 B) := fun {X' Y'} g' ↦ by
      rw [← C.tensorHom_comp g' (𝟙 Y') (𝟙 A) f, ← C.tensorHom_comp (𝟙 X') g' f (𝟙 B),
        Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp]
    exact hR g

end StrictPremonCat

/-- A strict premonoidal functor preserving objects as a monoid homomorphism and preserving left
and right whiskerings (Definition `defn:premonoidalfunctor`). -/
structure StrictPremonFunctor (C D : StrictPremonCat.{v, u}) where
  /-- The underlying functor. -/
  toFunctor : C.Obj ⥤ D.Obj
  /-- Strict preservation of the tensor unit. -/
  map_tensorUnit : toFunctor.obj C.tensorUnit = D.tensorUnit
  /-- Strict preservation of object tensor products. -/
  map_tensorObj (X Y : C.Obj) :
    toFunctor.obj (C.tensorObj X Y) = D.tensorObj (toFunctor.obj X) (toFunctor.obj Y)
  /-- Strict preservation of left whiskering `F(A ⋉ f) ≍ F(A) ⋉ F(f)`. -/
  map_whiskerLeft : ∀ (A : C.Obj) {X Y : C.Obj} (f : X ⟶ Y),
    HEq (toFunctor.map (C.whiskerLeft A f))
      (D.whiskerLeft (toFunctor.obj A) (toFunctor.map f))
  /-- Strict preservation of right whiskering `F(f ⋊ A) ≍ F(f) ⋊ F(A)`. -/
  map_whiskerRight : ∀ {X Y : C.Obj} (f : X ⟶ Y) (A : C.Obj),
    HEq (toFunctor.map (C.whiskerRight f A))
      (D.whiskerRight (toFunctor.map f) (toFunctor.obj A))

namespace StrictPremonFunctor

@[ext]
theorem ext {C D : StrictPremonCat.{v, u}} {F G : StrictPremonFunctor C D}
    (h : F.toFunctor = G.toFunctor) : F = G := by
  cases F; cases G; dsimp only at h; subst h; rfl

/-- Identity strict premonoidal functor. -/
@[expose]
def id (C : StrictPremonCat.{v, u}) : StrictPremonFunctor C C where
  toFunctor := 𝟭 C.Obj
  map_tensorUnit := rfl
  map_tensorObj _ _ := rfl
  map_whiskerLeft := fun _ {_ _} _ ↦ HEq.rfl
  map_whiskerRight := fun {_ _} _ _ ↦ HEq.rfl

/-- Composition of strict premonoidal functors. -/
@[expose]
def comp {C D E : StrictPremonCat.{v, u}}
    (F : StrictPremonFunctor C D) (G : StrictPremonFunctor D E) :
    StrictPremonFunctor C E where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  map_tensorUnit := by simp [F.map_tensorUnit, G.map_tensorUnit]
  map_tensorObj X Y := by simp [F.map_tensorObj, G.map_tensorObj]
  map_whiskerLeft A {X Y} f := by
    refine heq_of_eqToHom_comp_eq
      (by dsimp; rw [F.map_tensorObj, G.map_tensorObj])
      (by dsimp; rw [F.map_tensorObj, G.map_tensorObj]) ?_
    have hF := eqToHom_comp_eq_of_heq (F.map_tensorObj A X) (F.map_tensorObj A Y)
      (F.map_whiskerLeft A f)
    have hG := eqToHom_comp_eq_of_heq
      (G.map_tensorObj (F.toFunctor.obj A) (F.toFunctor.obj X))
      (G.map_tensorObj (F.toFunctor.obj A) (F.toFunctor.obj Y))
      (G.map_whiskerLeft (F.toFunctor.obj A) (F.toFunctor.map f))
    dsimp only [Functor.comp_obj, Functor.comp_map]
    rw [← hG, ← hF]
    simp [Functor.map_comp, eqToHom_map]
  map_whiskerRight {X Y} f A := by
    refine heq_of_eqToHom_comp_eq
      (by dsimp; rw [F.map_tensorObj, G.map_tensorObj])
      (by dsimp; rw [F.map_tensorObj, G.map_tensorObj]) ?_
    have hF := eqToHom_comp_eq_of_heq (F.map_tensorObj X A) (F.map_tensorObj Y A)
      (F.map_whiskerRight f A)
    have hG := eqToHom_comp_eq_of_heq
      (G.map_tensorObj (F.toFunctor.obj X) (F.toFunctor.obj A))
      (G.map_tensorObj (F.toFunctor.obj Y) (F.toFunctor.obj A))
      (G.map_whiskerRight (F.toFunctor.map f) (F.toFunctor.obj A))
    dsimp only [Functor.comp_obj, Functor.comp_map]
    rw [← hG, ← hF]
    simp [Functor.map_comp, eqToHom_map]

end StrictPremonFunctor

instance instCategoryStrictPremonCat : Category StrictPremonCat.{v, u} where
  Hom := StrictPremonFunctor
  id := StrictPremonFunctor.id
  comp := StrictPremonFunctor.comp
  id_comp _ := by apply StrictPremonFunctor.ext; exact Functor.id_comp _
  comp_id _ := by apply StrictPremonFunctor.ext; exact Functor.comp_id _
  assoc _ _ _ := by apply StrictPremonFunctor.ext; exact Functor.assoc _ _ _

/-- A symmetric strict premonoidal category (`arxivmain.tex` L1744–1746). -/
structure SymStrictPremonCat : Type (max u v + 1) extends StrictPremonCat.{v, u} where
  /-- Symmetry braiding `σ_{X, Y} : X ⊗ Y ⟶ Y ⊗ X`. -/
  braiding (X Y : Obj) : tensorObj X Y ⟶ tensorObj Y X
  /-- Each braiding is central. -/
  braiding_central (X Y : Obj) : toStrictPremonCat.IsCentral (braiding X Y)
  /-- Naturality with respect to right whiskering: `(f ⋊ Z) ≫ σ_{Y, Z} = σ_{X, Z} ≫ (Z ⋉ f)`. -/
  braiding_naturality_left : ∀ {X Y : Obj} (f : X ⟶ Y) (Z : Obj),
    whiskerRight f Z ≫ braiding Y Z = braiding X Z ≫ whiskerLeft Z f
  /-- Naturality with respect to left whiskering: `(Z ⋉ f) ≫ σ_{Z, Y} = σ_{Z, X} ≫ (f ⋊ Z)`. -/
  braiding_naturality_right : ∀ (Z : Obj) {X Y : Obj} (f : X ⟶ Y),
    whiskerLeft Z f ≫ braiding Z Y = braiding Z X ≫ whiskerRight f Z
  /-- Symmetry `σ_{X, Y} ≫ σ_{Y, X} = id`. -/
  braiding_symm (X Y : Obj) : braiding X Y ≫ braiding Y X = 𝟙 (tensorObj X Y)
  /-- Hexagon axiom `(σ_{X, Y} ⋊ Z) ≫ (Y ⋉ σ_{X, Z}) ≍ σ_{X, Y ⊗ Z}`. -/
  braiding_assoc (X Y Z : Obj) :
    HEq (whiskerRight (braiding X Y) Z ≫
      eqToHom (tensor_assoc Y X Z) ≫ whiskerLeft Y (braiding X Z))
      (braiding X (tensorObj Y Z))
  /-- Unit axiom `σ_{X, I} ≍ id_X`. -/
  braiding_unit (X : Obj) : HEq (braiding X tensorUnit) (𝟙 X)

/-- A symmetric strict premonoidal functor preserving central braidings
(Definition `defn:sympremonoidalfunctor`). -/
structure SymStrictPremonFunctor (C D : SymStrictPremonCat.{v, u}) extends
    StrictPremonFunctor C.toStrictPremonCat D.toStrictPremonCat where
  /-- Strict preservation of central symmetry braidings. -/
  map_braiding (X Y : C.Obj) :
    HEq (toFunctor.map (C.braiding X Y))
      (D.braiding (toFunctor.obj X) (toFunctor.obj Y))

namespace SymStrictPremonFunctor

@[ext]
theorem ext {C D : SymStrictPremonCat.{v, u}} {F G : SymStrictPremonFunctor C D}
    (h : F.toStrictPremonFunctor = G.toStrictPremonFunctor) : F = G := by
  cases F; cases G; dsimp only at h; subst h; rfl

/-- Identity symmetric strict premonoidal functor. -/
@[expose]
def id (C : SymStrictPremonCat.{v, u}) : SymStrictPremonFunctor C C where
  toStrictPremonFunctor := StrictPremonFunctor.id C.toStrictPremonCat
  map_braiding _ _ := HEq.rfl

/-- Composition of symmetric strict premonoidal functors. -/
@[expose]
def comp {C D E : SymStrictPremonCat.{v, u}}
    (F : SymStrictPremonFunctor C D) (G : SymStrictPremonFunctor D E) :
    SymStrictPremonFunctor C E where
  toStrictPremonFunctor := StrictPremonFunctor.comp F.toStrictPremonFunctor G.toStrictPremonFunctor
  map_braiding X Y := by
    refine heq_of_eqToHom_comp_eq
      (by dsimp [StrictPremonFunctor.comp]; rw [F.map_tensorObj, G.map_tensorObj])
      (by dsimp [StrictPremonFunctor.comp]; rw [F.map_tensorObj, G.map_tensorObj]) ?_
    have hF := eqToHom_comp_eq_of_heq (F.map_tensorObj X Y) (F.map_tensorObj Y X)
      (F.map_braiding X Y)
    have hG := eqToHom_comp_eq_of_heq
      (G.map_tensorObj (F.toFunctor.obj X) (F.toFunctor.obj Y))
      (G.map_tensorObj (F.toFunctor.obj Y) (F.toFunctor.obj X))
      (G.map_braiding (F.toFunctor.obj X) (F.toFunctor.obj Y))
    dsimp only [StrictPremonFunctor.comp, Functor.comp_obj, Functor.comp_map]
    rw [← hG, ← hF]
    simp [Functor.map_comp, eqToHom_map]

end SymStrictPremonFunctor

instance instCategorySymStrictPremonCat : Category SymStrictPremonCat.{v, u} where
  Hom := SymStrictPremonFunctor
  id := SymStrictPremonFunctor.id
  comp := SymStrictPremonFunctor.comp
  id_comp _ := by
    apply SymStrictPremonFunctor.ext; apply StrictPremonFunctor.ext; exact Functor.id_comp _
  comp_id _ := by
    apply SymStrictPremonFunctor.ext; apply StrictPremonFunctor.ext; exact Functor.comp_id _
  assoc _ _ _ := by
    apply SymStrictPremonFunctor.ext; apply StrictPremonFunctor.ext; exact Functor.assoc _ _ _

end Papers.arxiv_2603_16375
