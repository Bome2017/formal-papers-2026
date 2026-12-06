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

public import «Papers».arxiv_2603_16375.StrictCategories

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Strict Effectful Categories and Freyd Categories

Formalization of Appendix A.3 of Matthew Earnshaw, Chad Nester, and Mario Román,
*Monoidal categories graded by partial commutative monoids* (`arXiv:2603.16375`, v1), together
with concrete non-degenerate instantiations showing strict effectful and Freyd categories with
non-central morphisms.

## Main declarations

* `StrictEffectfulCat`, `StrictEffectfulFunctor`, `instCategoryStrictEffectfulCat`: category
  `Eff` of strict effectful categories `(V, C, η)`.
* `SymStrictEffectfulCat`, `SymStrictEffectfulFunctor`, `instCategorySymStrictEffectfulCat`:
  category `SymEff` of symmetric strict effectful categories.
* `FreydCat`, `FreydFunctor`, `instCategoryFreydCat`: category `Freyd` of strict Freyd
  categories.
* `finCartStrictMonCat`, `finBoolStateFreydCat`, `finBoolState_not_isCentral`: concrete
  non-degenerate cartesian strict monoidal category and `Bool`-stateful Freyd category exhibiting
  non-central morphisms.

## Source correspondence

* `StrictEffectfulCat`, `SymStrictEffectfulCat`, `FreydCat`, and their morphisms/categories:
  Appendix A.3 (`arxivmain.tex` L1758–1793).
-/

public section

namespace Papers.arxiv_2603_16375

open CategoryTheory

universe v u

/-! ### Effectful categories and their morphisms (Appendix A.3) -/

/-- A strict effectful category `(V, C, η)` sharing a common monoid of objects
(`arxivmain.tex` L1758–1765). -/
structure StrictEffectfulCat : Type (max u v + 1) where
  /-- The common type of objects of `V` and `C`. -/
  Obj : Type u
  /-- Pure category structure `V`. -/
  pureStr : Category.{v} Obj
  /-- Effectful category structure `C`. -/
  effStr : Category.{v} Obj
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
  /-- Pure monoidal product of morphisms. -/
  pureTensorHom : ∀ {X₁ Y₁ X₂ Y₂ : Obj},
    pureStr.Hom X₁ Y₁ → pureStr.Hom X₂ Y₂ → pureStr.Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  /-- Pure tensor preserves identities. -/
  pureTensorHom_id_id (X Y : Obj) :
    pureTensorHom (pureStr.id X) (pureStr.id Y) = pureStr.id (tensorObj X Y)
  /-- Pure tensor interchanges with sequential composition. -/
  pureTensorHom_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj}
    (f₁ : pureStr.Hom X₁ Y₁) (g₁ : pureStr.Hom Y₁ Z₁)
    (f₂ : pureStr.Hom X₂ Y₂) (g₂ : pureStr.Hom Y₂ Z₂),
    pureTensorHom (pureStr.comp f₁ g₁) (pureStr.comp f₂ g₂) =
      pureStr.comp (pureTensorHom f₁ f₂) (pureTensorHom g₁ g₂)
  /-- Pure tensor right unitality. -/
  pureTensorHom_unit_right : ∀ {X Y : Obj} (f : pureStr.Hom X Y),
    HEq (pureTensorHom f (pureStr.id tensorUnit)) f
  /-- Pure tensor left unitality. -/
  pureTensorHom_unit_left : ∀ {X Y : Obj} (f : pureStr.Hom X Y),
    HEq (pureTensorHom (pureStr.id tensorUnit) f) f
  /-- Pure tensor associativity. -/
  pureTensorHom_assoc : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Obj}
    (f : pureStr.Hom X₁ Y₁) (g : pureStr.Hom X₂ Y₂) (h : pureStr.Hom X₃ Y₃),
    HEq (pureTensorHom (pureTensorHom f g) h) (pureTensorHom f (pureTensorHom g h))
  /-- Effectful left whiskering `A ⋉ f`. -/
  effWhiskerLeft (A : Obj) {X Y : Obj} (f : effStr.Hom X Y) :
    effStr.Hom (tensorObj A X) (tensorObj A Y)
  /-- Effectful left whiskering preserves identity. -/
  effWhiskerLeft_id (A X : Obj) :
    effWhiskerLeft A (effStr.id X) = effStr.id (tensorObj A X)
  /-- Effectful left whiskering preserves composition. -/
  effWhiskerLeft_comp (A : Obj) {X Y Z : Obj} (f : effStr.Hom X Y) (g : effStr.Hom Y Z) :
    effWhiskerLeft A (effStr.comp f g) = effStr.comp (effWhiskerLeft A f) (effWhiskerLeft A g)
  /-- Effectful right whiskering `f ⋊ A`. -/
  effWhiskerRight {X Y : Obj} (f : effStr.Hom X Y) (A : Obj) :
    effStr.Hom (tensorObj X A) (tensorObj Y A)
  /-- Effectful right whiskering preserves identity. -/
  effId_whiskerRight (X A : Obj) :
    effWhiskerRight (effStr.id X) A = effStr.id (tensorObj X A)
  /-- Effectful right whiskering preserves composition. -/
  effComp_whiskerRight {X Y Z : Obj} (f : effStr.Hom X Y) (g : effStr.Hom Y Z) (A : Obj) :
    effWhiskerRight (effStr.comp f g) A = effStr.comp (effWhiskerRight f A) (effWhiskerRight g A)
  /-- Effectful mixed associativity `(A ⋉ f) ⋊ B ≍ A ⋉ (f ⋊ B)`. -/
  effWhiskerLeft_whiskerRight (A : Obj) {X Y : Obj} (f : effStr.Hom X Y) (B : Obj) :
    HEq (effWhiskerRight (effWhiskerLeft A f) B) (effWhiskerLeft A (effWhiskerRight f B))
  /-- Effectful left associativity `(A ⊗ B) ⋉ f ≍ A ⋉ (B ⋉ f)`. -/
  effTensor_whiskerLeft (A B : Obj) {X Y : Obj} (f : effStr.Hom X Y) :
    HEq (effWhiskerLeft (tensorObj A B) f) (effWhiskerLeft A (effWhiskerLeft B f))
  /-- Effectful right associativity `f ⋊ (A ⊗ B) ≍ (f ⋊ A) ⋊ B`. -/
  effWhiskerRight_tensor {X Y : Obj} (f : effStr.Hom X Y) (A B : Obj) :
    HEq (effWhiskerRight f (tensorObj A B)) (effWhiskerRight (effWhiskerRight f A) B)
  /-- Effectful left unitality `I ⋉ f ≍ f`. -/
  effUnit_whiskerLeft {X Y : Obj} (f : effStr.Hom X Y) :
    HEq (effWhiskerLeft tensorUnit f) f
  /-- Effectful right unitality `f ⋊ I ≍ f`. -/
  effWhiskerRight_unit {X Y : Obj} (f : effStr.Hom X Y) :
    HEq (effWhiskerRight f tensorUnit) f
  /-- Identity-on-objects inclusion `η : V → C`. -/
  eta : ∀ {X Y : Obj}, pureStr.Hom X Y → effStr.Hom X Y
  /-- Functoriality of `η` on identities. -/
  eta_id (X : Obj) : eta (pureStr.id X) = effStr.id X
  /-- Functoriality of `η` on composition. -/
  eta_comp : ∀ {X Y Z : Obj} (f : pureStr.Hom X Y) (g : pureStr.Hom Y Z),
    eta (pureStr.comp f g) = effStr.comp (eta f) (eta g)
  /-- Preservation of left whiskering by `η`. -/
  eta_whiskerLeft (A : Obj) {X Y : Obj} (f : pureStr.Hom X Y) :
    eta (pureTensorHom (pureStr.id A) f) = effWhiskerLeft A (eta f)
  /-- Preservation of right whiskering by `η`. -/
  eta_whiskerRight {X Y : Obj} (f : pureStr.Hom X Y) (A : Obj) :
    eta (pureTensorHom f (pureStr.id A)) = effWhiskerRight (eta f) A
  /-- Centrality of the image of `η` (left-then-right interchange). -/
  eta_central_left : ∀ {A B X Y : Obj} (f : pureStr.Hom A B) (g : effStr.Hom X Y),
    effStr.comp (effWhiskerLeft A g) (effWhiskerRight (eta f) Y) =
      effStr.comp (effWhiskerRight (eta f) X) (effWhiskerLeft B g)
  /-- Centrality of the image of `η` (right-then-left interchange). -/
  eta_central_right : ∀ {A B X Y : Obj} (f : pureStr.Hom A B) (g : effStr.Hom X Y),
    effStr.comp (effWhiskerRight g A) (effWhiskerLeft Y (eta f)) =
      effStr.comp (effWhiskerLeft X (eta f)) (effWhiskerRight g B)

namespace StrictEffectfulCat

/-- The underlying pure strict monoidal category `V`. -/
@[expose]
def toPureStrictMonCat (C : StrictEffectfulCat.{v, u}) : StrictMonCat.{v, u} where
  Obj := C.Obj
  str := C.pureStr
  tensorObj := C.tensorObj
  tensorUnit := C.tensorUnit
  tensor_assoc := C.tensor_assoc
  unit_tensor := C.unit_tensor
  tensor_unit := C.tensor_unit
  tensorHom := C.pureTensorHom
  tensorHom_id_id := C.pureTensorHom_id_id
  tensorHom_comp := C.pureTensorHom_comp
  tensorHom_unit_right := C.pureTensorHom_unit_right
  tensorHom_unit_left := C.pureTensorHom_unit_left
  tensorHom_assoc := C.pureTensorHom_assoc

/-- The underlying effectful strict premonoidal category `C`. -/
@[expose]
def toEffStrictPremonCat (C : StrictEffectfulCat.{v, u}) : StrictPremonCat.{v, u} where
  Obj := C.Obj
  str := C.effStr
  tensorObj := C.tensorObj
  tensorUnit := C.tensorUnit
  tensor_assoc := C.tensor_assoc
  unit_tensor := C.unit_tensor
  tensor_unit := C.tensor_unit
  whiskerLeft := C.effWhiskerLeft
  whiskerLeft_id := C.effWhiskerLeft_id
  whiskerLeft_comp := C.effWhiskerLeft_comp
  whiskerRight := C.effWhiskerRight
  id_whiskerRight := C.effId_whiskerRight
  comp_whiskerRight := C.effComp_whiskerRight
  whiskerLeft_whiskerRight := C.effWhiskerLeft_whiskerRight
  tensor_whiskerLeft := C.effTensor_whiskerLeft
  whiskerRight_tensor := C.effWhiskerRight_tensor
  unit_whiskerLeft := C.effUnit_whiskerLeft
  whiskerRight_unit := C.effWhiskerRight_unit

theorem eta_isCentral (C : StrictEffectfulCat.{v, u}) {A B : C.Obj}
    (f : C.pureStr.Hom A B) : C.toEffStrictPremonCat.IsCentral (C.eta f) where
  central_left g := C.eta_central_left f g
  central_right g := C.eta_central_right f g

/-- The inclusion functor `η : V → C` as a strict premonoidal functor. -/
def etaPremonFunctor (C : StrictEffectfulCat.{v, u}) :
    StrictPremonFunctor (StrictPremonCat.ofStrictMonCat C.toPureStrictMonCat)
      C.toEffStrictPremonCat where
  toFunctor :=
    let _ := C.pureStr
    let _ := C.effStr
    { obj := id
      map := C.eta
      map_id := C.eta_id
      map_comp := C.eta_comp }
  map_tensorUnit := rfl
  map_tensorObj _ _ := rfl
  map_whiskerLeft A {_ _} f := heq_of_eq (C.eta_whiskerLeft A f)
  map_whiskerRight {_ _} f A := heq_of_eq (C.eta_whiskerRight f A)

end StrictEffectfulCat

/-- A strict effectful functor `(F_0, F_1) : (V, C, η) → (V', C', η')`
(`arxivmain.tex` L1771–1773). -/
structure StrictEffectfulFunctor (C D : StrictEffectfulCat.{v, u}) where
  /-- Common action on objects `F_0(X) = F_1(X)`. -/
  objMap : C.Obj → D.Obj
  /-- Strict preservation of the tensor unit. -/
  map_tensorUnit : objMap C.tensorUnit = D.tensorUnit
  /-- Strict preservation of object tensor products. -/
  map_tensorObj (X Y : C.Obj) :
    objMap (C.tensorObj X Y) = D.tensorObj (objMap X) (objMap Y)
  /-- Action `F_0` on pure morphisms. -/
  pureMap : ∀ {X Y : C.Obj}, C.pureStr.Hom X Y → D.pureStr.Hom (objMap X) (objMap Y)
  /-- Pure functoriality on identities. -/
  pureMap_id (X : C.Obj) : pureMap (C.pureStr.id X) = D.pureStr.id (objMap X)
  /-- Pure functoriality on composition. -/
  pureMap_comp : ∀ {X Y Z : C.Obj} (f : C.pureStr.Hom X Y) (g : C.pureStr.Hom Y Z),
    pureMap (C.pureStr.comp f g) = D.pureStr.comp (pureMap f) (pureMap g)
  /-- Preservation of pure monoidal product on morphisms. -/
  map_pureTensorHom : ∀ {X₁ Y₁ X₂ Y₂ : C.Obj} (f : C.pureStr.Hom X₁ Y₁) (g : C.pureStr.Hom X₂ Y₂),
    HEq (pureMap (C.pureTensorHom f g)) (D.pureTensorHom (pureMap f) (pureMap g))
  /-- Action `F_1` on effectful morphisms. -/
  effMap : ∀ {X Y : C.Obj}, C.effStr.Hom X Y → D.effStr.Hom (objMap X) (objMap Y)
  /-- Effectful functoriality on identities. -/
  effMap_id (X : C.Obj) : effMap (C.effStr.id X) = D.effStr.id (objMap X)
  /-- Effectful functoriality on composition. -/
  effMap_comp : ∀ {X Y Z : C.Obj} (f : C.effStr.Hom X Y) (g : C.effStr.Hom Y Z),
    effMap (C.effStr.comp f g) = D.effStr.comp (effMap f) (effMap g)
  /-- Preservation of effectful left whiskering. -/
  map_effWhiskerLeft : ∀ (A : C.Obj) {X Y : C.Obj} (f : C.effStr.Hom X Y),
    HEq (effMap (C.effWhiskerLeft A f)) (D.effWhiskerLeft (objMap A) (effMap f))
  /-- Preservation of effectful right whiskering. -/
  map_effWhiskerRight : ∀ {X Y : C.Obj} (f : C.effStr.Hom X Y) (A : C.Obj),
    HEq (effMap (C.effWhiskerRight f A)) (D.effWhiskerRight (effMap f) (objMap A))
  /-- Commutation with inclusions: `F_1(η(f)) = η'(F_0(f))`. -/
  comm_eta : ∀ {X Y : C.Obj} (f : C.pureStr.Hom X Y),
    effMap (C.eta f) = D.eta (pureMap f)

namespace StrictEffectfulFunctor

@[ext]
theorem ext {C D : StrictEffectfulCat.{v, u}} {F G : StrictEffectfulFunctor C D}
    (hobj : ∀ X : C.Obj, F.objMap X = G.objMap X)
    (hpure : ∀ {X Y : C.Obj} (f : C.pureStr.Hom X Y), HEq (F.pureMap f) (G.pureMap f))
    (heff : ∀ {X Y : C.Obj} (f : C.effStr.Hom X Y), HEq (F.effMap f) (G.effMap f)) :
    F = G := by
  have hfun : F.objMap = G.objMap := funext hobj
  cases F with
  | mk oF _ _ pF _ _ _ eF _ _ _ _ _ =>
    cases G with
    | mk oG _ _ pG _ _ _ eG _ _ _ _ _ =>
      dsimp only at hfun
      subst hfun
      have hp : @pF = @pG := by
        funext X Y f
        exact eq_of_heq (hpure f)
      have he : @eF = @eG := by
        funext X Y f
        exact eq_of_heq (heff f)
      subst hp; subst he
      rfl

/-- Pure component `F_0` as a `StrictMonFunctor`. -/
@[expose] def toPureStrictMonFunctor {C D : StrictEffectfulCat.{v, u}}
    (F : StrictEffectfulFunctor C D) :
    StrictMonFunctor C.toPureStrictMonCat D.toPureStrictMonCat where
  toFunctor :=
    let _ := C.pureStr
    let _ := D.pureStr
    { obj := F.objMap
      map := F.pureMap
      map_id := F.pureMap_id
      map_comp := F.pureMap_comp }
  map_tensorUnit := F.map_tensorUnit
  map_tensorObj := F.map_tensorObj
  map_tensorHom := F.map_pureTensorHom

/-- Effectful component `F_1` as a `StrictPremonFunctor`. -/
@[expose] def toEffStrictPremonFunctor {C D : StrictEffectfulCat.{v, u}}
    (F : StrictEffectfulFunctor C D) :
    StrictPremonFunctor C.toEffStrictPremonCat D.toEffStrictPremonCat where
  toFunctor :=
    let _ := C.effStr
    let _ := D.effStr
    { obj := F.objMap
      map := F.effMap
      map_id := F.effMap_id
      map_comp := F.effMap_comp }
  map_tensorUnit := F.map_tensorUnit
  map_tensorObj := F.map_tensorObj
  map_whiskerLeft := F.map_effWhiskerLeft
  map_whiskerRight := F.map_effWhiskerRight

/-- Identity strict effectful functor. -/
@[expose] def id (C : StrictEffectfulCat.{v, u}) : StrictEffectfulFunctor C C where
  objMap x := x
  map_tensorUnit := rfl
  map_tensorObj _ _ := rfl
  pureMap f := f
  pureMap_id _ := rfl
  pureMap_comp _ _ := rfl
  map_pureTensorHom _ _ := HEq.rfl
  effMap f := f
  effMap_id _ := rfl
  effMap_comp _ _ := rfl
  map_effWhiskerLeft := fun _ {_ _} _ ↦ HEq.rfl
  map_effWhiskerRight := fun {_ _} _ _ ↦ HEq.rfl
  comm_eta _ := rfl

/-- Composition of strict effectful functors. -/
@[expose] def comp {C D E : StrictEffectfulCat.{v, u}}
    (F : StrictEffectfulFunctor C D) (G : StrictEffectfulFunctor D E) :
    StrictEffectfulFunctor C E where
  objMap x := G.objMap (F.objMap x)
  map_tensorUnit := by rw [F.map_tensorUnit, G.map_tensorUnit]
  map_tensorObj X Y := by rw [F.map_tensorObj, G.map_tensorObj]
  pureMap f := G.pureMap (F.pureMap f)
  pureMap_id X := by rw [F.pureMap_id, G.pureMap_id]
  pureMap_comp f g := by rw [F.pureMap_comp, G.pureMap_comp]
  map_pureTensorHom f g :=
    (F.toPureStrictMonFunctor.comp G.toPureStrictMonFunctor).map_tensorHom f g
  effMap f := G.effMap (F.effMap f)
  effMap_id X := by rw [F.effMap_id, G.effMap_id]
  effMap_comp f g := by rw [F.effMap_comp, G.effMap_comp]
  map_effWhiskerLeft A {X Y} f :=
    (F.toEffStrictPremonFunctor.comp G.toEffStrictPremonFunctor).map_whiskerLeft A f
  map_effWhiskerRight {X Y} f A :=
    (F.toEffStrictPremonFunctor.comp G.toEffStrictPremonFunctor).map_whiskerRight f A
  comm_eta f := by rw [F.comm_eta, G.comm_eta]

end StrictEffectfulFunctor

instance instCategoryStrictEffectfulCat : Category StrictEffectfulCat.{v, u} where
  Hom := StrictEffectfulFunctor
  id := StrictEffectfulFunctor.id
  comp := StrictEffectfulFunctor.comp
  id_comp _ := by
    apply StrictEffectfulFunctor.ext <;>
      [exact fun _ ↦ rfl; exact fun {_ _} _ ↦ HEq.rfl; exact fun {_ _} _ ↦ HEq.rfl]
  comp_id _ := by
    apply StrictEffectfulFunctor.ext <;>
      [exact fun _ ↦ rfl; exact fun {_ _} _ ↦ HEq.rfl; exact fun {_ _} _ ↦ HEq.rfl]
  assoc _ _ _ := by
    apply StrictEffectfulFunctor.ext <;>
      [exact fun _ ↦ rfl; exact fun {_ _} _ ↦ HEq.rfl; exact fun {_ _} _ ↦ HEq.rfl]

/-- A symmetric strict effectful category (`arxivmain.tex` L1767–1769). -/
structure SymStrictEffectfulCat : Type (max u v + 1) extends StrictEffectfulCat.{v, u} where
  /-- Pure braiding `σ^V_{X, Y}`. -/
  braiding (X Y : Obj) : pureStr.Hom (tensorObj X Y) (tensorObj Y X)
  /-- Naturality of the pure braiding. -/
  braiding_naturality : ∀ {X₁ X₂ Y₁ Y₂ : Obj} (f : pureStr.Hom X₁ X₂) (g : pureStr.Hom Y₁ Y₂),
    pureStr.comp (pureTensorHom f g) (braiding X₂ Y₂) =
      pureStr.comp (braiding X₁ Y₁) (pureTensorHom g f)
  /-- Symmetry of the pure braiding. -/
  braiding_symm (X Y : Obj) :
    pureStr.comp (braiding X Y) (braiding Y X) = pureStr.id (tensorObj X Y)
  /-- Pure hexagon axiom. -/
  braiding_assoc (X Y Z : Obj) :
    let _ := pureStr
    HEq (pureStr.comp (pureTensorHom (braiding X Y) (pureStr.id Z))
      (pureStr.comp (eqToHom (tensor_assoc Y X Z))
        (pureTensorHom (pureStr.id Y) (braiding X Z))))
      (braiding X (tensorObj Y Z))
  /-- Pure braiding unit axiom. -/
  braiding_unit (X : Obj) : HEq (braiding X tensorUnit) (pureStr.id X)
  /-- Effectful braiding `σ^C_{X, Y}`. -/
  effBraiding (X Y : Obj) : effStr.Hom (tensorObj X Y) (tensorObj Y X)
  /-- Each effectful braiding is central. -/
  effBraiding_central_left : ∀ (A B : Obj) {X Y : Obj} (g : effStr.Hom X Y),
    effStr.comp (effWhiskerLeft (tensorObj A B) g) (effWhiskerRight (effBraiding A B) Y) =
      effStr.comp (effWhiskerRight (effBraiding A B) X) (effWhiskerLeft (tensorObj B A) g)
  /-- Each effectful braiding is central (right-then-left). -/
  effBraiding_central_right : ∀ (A B : Obj) {X Y : Obj} (g : effStr.Hom X Y),
    effStr.comp (effWhiskerRight g (tensorObj A B)) (effWhiskerLeft Y (effBraiding A B)) =
      effStr.comp (effWhiskerLeft X (effBraiding A B)) (effWhiskerRight g (tensorObj B A))
  /-- Effectful braiding naturality on the left. -/
  effBraiding_naturality_left : ∀ {X Y : Obj} (f : effStr.Hom X Y) (Z : Obj),
    effStr.comp (effWhiskerRight f Z) (effBraiding Y Z) =
      effStr.comp (effBraiding X Z) (effWhiskerLeft Z f)
  /-- Effectful braiding naturality on the right. -/
  effBraiding_naturality_right : ∀ (Z : Obj) {X Y : Obj} (f : effStr.Hom X Y),
    effStr.comp (effWhiskerLeft Z f) (effBraiding Z Y) =
      effStr.comp (effBraiding Z X) (effWhiskerRight f Z)
  /-- Symmetry of the effectful braiding. -/
  effBraiding_symm (X Y : Obj) :
    effStr.comp (effBraiding X Y) (effBraiding Y X) = effStr.id (tensorObj X Y)
  /-- Effectful hexagon axiom. -/
  effBraiding_assoc (X Y Z : Obj) :
    let _ := effStr
    HEq (effStr.comp (effWhiskerRight (effBraiding X Y) Z)
      (effStr.comp (eqToHom (tensor_assoc Y X Z))
        (effWhiskerLeft Y (effBraiding X Z))))
      (effBraiding X (tensorObj Y Z))
  /-- Effectful braiding unit axiom. -/
  effBraiding_unit (X : Obj) : HEq (effBraiding X tensorUnit) (effStr.id X)
  /-- Inclusion preserves braidings: `η(σ^V_{X, Y}) = σ^C_{X, Y}`. -/
  eta_braiding (X Y : Obj) : eta (braiding X Y) = effBraiding X Y

namespace SymStrictEffectfulCat

/-- Pure symmetric strict monoidal category `V`. -/
@[expose]
def toSymPureStrictMonCat (C : SymStrictEffectfulCat.{v, u}) : SymStrictMonCat.{v, u} where
  toStrictMonCat := C.toPureStrictMonCat
  braiding := C.braiding
  braiding_naturality := C.braiding_naturality
  braiding_symm := C.braiding_symm
  braiding_assoc := C.braiding_assoc
  braiding_unit := C.braiding_unit

/-- Effectful symmetric strict premonoidal category `C`. -/
@[expose]
def toSymEffStrictPremonCat (C : SymStrictEffectfulCat.{v, u}) : SymStrictPremonCat.{v, u} where
  toStrictPremonCat := C.toEffStrictPremonCat
  braiding := C.effBraiding
  braiding_central A B :=
    ⟨C.effBraiding_central_left A B, C.effBraiding_central_right A B⟩
  braiding_naturality_left := C.effBraiding_naturality_left
  braiding_naturality_right := C.effBraiding_naturality_right
  braiding_symm := C.effBraiding_symm
  braiding_assoc := C.effBraiding_assoc
  braiding_unit := C.effBraiding_unit

end SymStrictEffectfulCat

/-- A symmetric strict effectful functor (`arxivmain.tex` L1775–1777). -/
structure SymStrictEffectfulFunctor (C D : SymStrictEffectfulCat.{v, u}) extends
    StrictEffectfulFunctor C.toStrictEffectfulCat D.toStrictEffectfulCat where
  /-- Preservation of pure braidings (which automatically entails preservation of effectful
  braidings via `eta_braiding` and `comm_eta`). -/
  map_braiding (X Y : C.Obj) :
    HEq (pureMap (C.braiding X Y)) (D.braiding (objMap X) (objMap Y))

namespace SymStrictEffectfulFunctor

@[ext]
theorem ext {C D : SymStrictEffectfulCat.{v, u}} {F G : SymStrictEffectfulFunctor C D}
    (h : F.toStrictEffectfulFunctor = G.toStrictEffectfulFunctor) : F = G := by
  cases F; cases G; dsimp only at h; subst h; rfl

private lemma eta_eqToHom (C : StrictEffectfulCat.{v, u}) {X Y : C.Obj} (h : X = Y) :
    C.eta (@eqToHom C.Obj C.pureStr.toCategoryStruct X Y h) =
      @eqToHom C.Obj C.effStr.toCategoryStruct X Y h := by
  subst h; exact C.eta_id X

/-- Automatic preservation of effectful braidings by a symmetric strict effectful functor. -/
theorem map_effBraiding {C D : SymStrictEffectfulCat.{v, u}}
    (F : SymStrictEffectfulFunctor C D) (X Y : C.Obj) :
    HEq (F.effMap (C.effBraiding X Y)) (D.effBraiding (F.objMap X) (F.objMap Y)) := by
  rw [← C.eta_braiding X Y, F.comm_eta, ← D.eta_braiding]
  have h := @eqToHom_comp_eq_of_heq D.Obj D.pureStr _ _ _ _
    (F.map_tensorObj X Y) (F.map_tensorObj Y X) _ _ (F.map_braiding X Y)
  have hD := congrArg D.eta h
  rw [D.eta_comp, D.eta_comp, eta_eqToHom D.toStrictEffectfulCat,
    eta_eqToHom D.toStrictEffectfulCat] at hD
  let _ := D.effStr
  exact heq_of_eqToHom_comp_eq (F.map_tensorObj X Y) (F.map_tensorObj Y X) hD

/-- Pure component as a `SymStrictMonFunctor`. -/
@[expose] def toSymPureStrictMonFunctor {C D : SymStrictEffectfulCat.{v, u}}
    (F : SymStrictEffectfulFunctor C D) :
    SymStrictMonFunctor C.toSymPureStrictMonCat D.toSymPureStrictMonCat where
  toStrictMonFunctor := F.toPureStrictMonFunctor
  map_braiding := F.map_braiding

/-- Effectful component as a `SymStrictPremonFunctor`. -/
@[expose] def toSymEffStrictPremonFunctor {C D : SymStrictEffectfulCat.{v, u}}
    (F : SymStrictEffectfulFunctor C D) :
    SymStrictPremonFunctor C.toSymEffStrictPremonCat D.toSymEffStrictPremonCat where
  toStrictPremonFunctor := F.toEffStrictPremonFunctor
  map_braiding := F.map_effBraiding

/-- Identity symmetric strict effectful functor. -/
@[expose] def id (C : SymStrictEffectfulCat.{v, u}) : SymStrictEffectfulFunctor C C where
  toStrictEffectfulFunctor := StrictEffectfulFunctor.id C.toStrictEffectfulCat
  map_braiding _ _ := HEq.rfl

/-- Composition of symmetric strict effectful functors. -/
@[expose] def comp {C D E : SymStrictEffectfulCat.{v, u}}
    (F : SymStrictEffectfulFunctor C D) (G : SymStrictEffectfulFunctor D E) :
    SymStrictEffectfulFunctor C E where
  toStrictEffectfulFunctor :=
    StrictEffectfulFunctor.comp F.toStrictEffectfulFunctor G.toStrictEffectfulFunctor
  map_braiding X Y :=
    (F.toSymPureStrictMonFunctor.comp G.toSymPureStrictMonFunctor).map_braiding X Y

end SymStrictEffectfulFunctor

instance instCategorySymStrictEffectfulCat : Category SymStrictEffectfulCat.{v, u} where
  Hom := SymStrictEffectfulFunctor
  id := SymStrictEffectfulFunctor.id
  comp := SymStrictEffectfulFunctor.comp
  id_comp _ := by
    apply SymStrictEffectfulFunctor.ext
    apply StrictEffectfulFunctor.ext <;>
      [exact fun _ ↦ rfl; exact fun {_ _} _ ↦ HEq.rfl; exact fun {_ _} _ ↦ HEq.rfl]
  comp_id _ := by
    apply SymStrictEffectfulFunctor.ext
    apply StrictEffectfulFunctor.ext <;>
      [exact fun _ ↦ rfl; exact fun {_ _} _ ↦ HEq.rfl; exact fun {_ _} _ ↦ HEq.rfl]
  assoc _ _ _ := by
    apply SymStrictEffectfulFunctor.ext
    apply StrictEffectfulFunctor.ext <;>
      [exact fun _ ↦ rfl; exact fun {_ _} _ ↦ HEq.rfl; exact fun {_ _} _ ↦ HEq.rfl]

/-- A (strict) Freyd category: a symmetric strict effectful category whose pure category is
cartesian monoidal (`arxivmain.tex` L1781–1786). -/
structure FreydCat : Type (max u v + 1) extends SymStrictEffectfulCat.{v, u} where
  /-- The tensor unit is terminal in the pure category `V`. -/
  isTerminalUnit : let _ := pureStr; Limits.IsTerminal tensorUnit
  /-- First projection in `V`. -/
  fst (X Y : Obj) : pureStr.Hom (tensorObj X Y) X
  /-- Second projection in `V`. -/
  snd (X Y : Obj) : pureStr.Hom (tensorObj X Y) Y
  /-- Compatibility of `fst` with the terminal unit. -/
  fst_def (X Y : Obj) :
    let _ := pureStr
    fst X Y = pureTensorHom (𝟙 X) (isTerminalUnit.from Y) ≫ eqToHom (tensor_unit X)
  /-- Compatibility of `snd` with the terminal unit. -/
  snd_def (X Y : Obj) :
    let _ := pureStr
    snd X Y = pureTensorHom (isTerminalUnit.from X) (𝟙 Y) ≫ eqToHom (unit_tensor Y)
  /-- Chosen binary product witness in `V`. -/
  isBinaryProduct (X Y : Obj) :
    let _ := pureStr; Limits.IsLimit (Limits.BinaryFan.mk (fst X Y) (snd X Y))

namespace FreydCat

/-- Pure cartesian strict monoidal category `V` of a Freyd category. -/
@[expose]
def toPureCartStrictMonCat (C : FreydCat.{v, u}) : CartStrictMonCat.{v, u} where
  toStrictMonCat := C.toPureStrictMonCat
  isTerminalUnit := C.isTerminalUnit
  fst := C.fst
  snd := C.snd
  fst_def := C.fst_def
  snd_def := C.snd_def
  isBinaryProduct := C.isBinaryProduct

/-- In a Freyd category, the symmetry braiding in `V` necessarily equals the canonical product
swap `⟨π₂, π₁⟩`. -/
theorem braiding_eq_lift (C : FreydCat.{v, u}) (X Y : C.Obj) :
    C.braiding X Y = C.toPureCartStrictMonCat.lift (C.snd X Y) (C.fst X Y) := by
  let _ := C.pureStr
  have hbu : ∀ A : C.Obj,
      C.braiding A C.tensorUnit ≫ eqToHom (C.unit_tensor A) = eqToHom (C.tensor_unit A) :=
    fun A ↦ by
      have h := @eqToHom_comp_eq_of_heq'' C.Obj C.pureStr _ _ _ _
        (C.tensor_unit A) (C.unit_tensor A) _ _ (C.braiding_unit A)
      rw [h]
      simp
  have hub : ∀ A : C.Obj,
      C.braiding C.tensorUnit A ≫ eqToHom (C.tensor_unit A) = eqToHom (C.unit_tensor A) :=
    fun A ↦ by
      have h := @eqToHom_comp_eq_of_heq'' C.Obj C.pureStr _ _ _ _
        (C.tensor_unit A) (C.unit_tensor A) _ _ (C.braiding_unit A)
      have hs : C.braiding C.tensorUnit A ≫ C.braiding A C.tensorUnit =
          C.pureStr.id (C.tensorObj C.tensorUnit A) :=
        C.braiding_symm C.tensorUnit A
      rw [h] at hs
      have hs' := congrArg (· ≫ eqToHom (C.unit_tensor A)) hs
      simpa using hs'
  apply (C.isBinaryProduct Y X).hom_ext
  rintro ⟨_ | _⟩
  · change C.braiding X Y ≫ C.fst Y X =
      (C.isBinaryProduct Y X).lift (Limits.BinaryFan.mk (C.snd X Y) (C.fst X Y)) ≫
        (Limits.BinaryFan.mk (C.fst Y X) (C.snd Y X)).fst
    rw [(C.isBinaryProduct Y X).fac _ ⟨Limits.WalkingPair.left⟩]
    rw [C.fst_def Y X, C.snd_def X Y, ← Category.assoc]
    have hnat : C.braiding X Y ≫ C.pureTensorHom (C.pureStr.id Y) (C.isTerminalUnit.from X) =
        C.pureTensorHom (C.isTerminalUnit.from X) (C.pureStr.id Y) ≫
          C.braiding C.tensorUnit Y :=
      (C.braiding_naturality (C.isTerminalUnit.from X) (C.pureStr.id Y)).symm
    rw [hnat, Category.assoc, hub Y]
    rfl
  · change C.braiding X Y ≫ C.snd Y X =
      (C.isBinaryProduct Y X).lift (Limits.BinaryFan.mk (C.snd X Y) (C.fst X Y)) ≫
        (Limits.BinaryFan.mk (C.fst Y X) (C.snd Y X)).snd
    rw [(C.isBinaryProduct Y X).fac _ ⟨Limits.WalkingPair.right⟩]
    rw [C.snd_def Y X, C.fst_def X Y, ← Category.assoc]
    have hnat : C.braiding X Y ≫ C.pureTensorHom (C.isTerminalUnit.from Y) (C.pureStr.id X) =
        C.pureTensorHom (C.pureStr.id X) (C.isTerminalUnit.from Y) ≫
          C.braiding X C.tensorUnit :=
      (C.braiding_naturality (C.pureStr.id X) (C.isTerminalUnit.from Y)).symm
    rw [hnat, Category.assoc, hbu X]
    rfl

end FreydCat

/-- A functor of Freyd categories (`arxivmain.tex` L1788–1791): a symmetric strict effectful
functor whose pure part is cartesian (strict monoidal). -/
abbrev FreydFunctor (C D : FreydCat.{v, u}) :=
  SymStrictEffectfulFunctor C.toSymStrictEffectfulCat D.toSymStrictEffectfulCat

/-- Construct a Freyd functor directly from a strict effectful functor (cartesianness of `pureMap`
automatically ensures preservation of the canonical product braiding). -/
@[expose] def FreydFunctor.ofStrictEffectful {C D : FreydCat.{v, u}}
    (F : StrictEffectfulFunctor C.toStrictEffectfulCat D.toStrictEffectfulCat) :
    FreydFunctor C D where
  toStrictEffectfulFunctor := F
  map_braiding X Y := by
    rw [C.braiding_eq_lift, D.braiding_eq_lift]
    exact @CartStrictMonCat.map_lift_snd_fst C.toPureCartStrictMonCat D.toPureCartStrictMonCat
      F.toPureStrictMonFunctor X Y

instance instCategoryFreydCat : Category FreydCat.{v, u} where
  Hom C D := FreydFunctor C D
  id C := SymStrictEffectfulFunctor.id C.toSymStrictEffectfulCat
  comp F G := SymStrictEffectfulFunctor.comp F G
  id_comp _ := by
    apply SymStrictEffectfulFunctor.ext
    apply StrictEffectfulFunctor.ext <;>
      [exact fun _ ↦ rfl; exact fun {_ _} _ ↦ HEq.rfl; exact fun {_ _} _ ↦ HEq.rfl]
  comp_id _ := by
    apply SymStrictEffectfulFunctor.ext
    apply StrictEffectfulFunctor.ext <;>
      [exact fun _ ↦ rfl; exact fun {_ _} _ ↦ HEq.rfl; exact fun {_ _} _ ↦ HEq.rfl]
  assoc _ _ _ := by
    apply SymStrictEffectfulFunctor.ext
    apply StrictEffectfulFunctor.ext <;>
      [exact fun _ ↦ rfl; exact fun {_ _} _ ↦ HEq.rfl; exact fun {_ _} _ ↦ HEq.rfl]

end Papers.arxiv_2603_16375

end

public section

namespace Papers.arxiv_2603_16375

open CategoryTheory

/-! ### Non-degenerate concrete instantiation (`FinSet` and `Bool`-stateful maps) -/

@[instance_reducible]
private def finCartCategory : Category.{0, 0} ℕ where
  Hom m n := Fin m → Fin n
  id _ := _root_.id
  comp f g := g ∘ f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private lemma finCart_eqToHom {m n : ℕ} (h : m = n) :
    @eqToHom ℕ finCartCategory.toCategoryStruct m n h = Fin.cast h := by
  subst h; rfl

private def finCartTensorHom {m₁ n₁ m₂ n₂ : ℕ}
    (f : Fin m₁ → Fin n₁) (g : Fin m₂ → Fin n₂) :
    Fin (m₁ * m₂) → Fin (n₁ * n₂) :=
  fun x ↦ let p := finProdFinEquiv.symm x; finProdFinEquiv (f p.1, g p.2)

private lemma finCartTensorHom_apply {m₁ n₁ m₂ n₂ : ℕ}
    (f : Fin m₁ → Fin n₁) (g : Fin m₂ → Fin n₂) (i : Fin m₁) (j : Fin m₂) :
    finCartTensorHom f g (finProdFinEquiv (i, j)) = finProdFinEquiv (f i, g j) := by
  simp [finCartTensorHom]

private lemma finProd_assoc_cast {a b c : ℕ} (i : Fin a) (j : Fin b) (k : Fin c) :
    Fin.cast (Nat.mul_assoc a b c) (finProdFinEquiv (finProdFinEquiv (i, j), k)) =
      finProdFinEquiv (i, finProdFinEquiv (j, k)) := by
  ext
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_cast, Fin.val_mk,
    Nat.mul_add, Nat.add_assoc]
  rw [Nat.mul_left_comm, ← Nat.mul_assoc]

private lemma finProd_assoc_cast_symm {a b c : ℕ} (i : Fin a) (j : Fin b) (k : Fin c) :
    Fin.cast (Nat.mul_assoc a b c).symm (finProdFinEquiv (i, finProdFinEquiv (j, k))) =
      finProdFinEquiv (finProdFinEquiv (i, j), k) := by
  rw [← finProd_assoc_cast i j k]
  ext; rfl

private lemma finProd_one_left {a : ℕ} (i : Fin a) :
    Fin.cast (Nat.one_mul a) (finProdFinEquiv ((0 : Fin 1), i)) = i := by
  ext; simp [finProdFinEquiv]

private lemma finProd_one_left_symm {a : ℕ} (i : Fin a) :
    Fin.cast (Nat.one_mul a).symm i = finProdFinEquiv ((0 : Fin 1), i) := by
  ext; simp [finProdFinEquiv]

private lemma finProd_one_right {a : ℕ} (i : Fin a) :
    Fin.cast (Nat.mul_one a) (finProdFinEquiv (i, (0 : Fin 1))) = i := by
  ext; simp [finProdFinEquiv]

private lemma finProd_one_right_symm {a : ℕ} (i : Fin a) :
    Fin.cast (Nat.mul_one a).symm i = finProdFinEquiv (i, (0 : Fin 1)) := by
  ext; simp [finProdFinEquiv]

private lemma finCart_tensorHom_id_id (m n : ℕ) :
    finCartTensorHom (finCartCategory.id m) (finCartCategory.id n) =
      finCartCategory.id (m * n) := by
  funext x
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
  exact finCartTensorHom_apply _root_.id _root_.id i j

private lemma finCart_tensorHom_comp {m₁ n₁ k₁ m₂ n₂ k₂ : ℕ}
    (f₁ : Fin m₁ → Fin n₁) (g₁ : Fin n₁ → Fin k₁)
    (f₂ : Fin m₂ → Fin n₂) (g₂ : Fin n₂ → Fin k₂) :
    finCartTensorHom (finCartCategory.comp f₁ g₁) (finCartCategory.comp f₂ g₂) =
      finCartCategory.comp (finCartTensorHom f₁ f₂) (finCartTensorHom g₁ g₂) := by
  funext x
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
  change finCartTensorHom (g₁ ∘ f₁) (g₂ ∘ f₂) (finProdFinEquiv (i, j)) =
    finCartTensorHom g₁ g₂ (finCartTensorHom f₁ f₂ (finProdFinEquiv (i, j)))
  simp only [finCartTensorHom_apply, Function.comp_apply]

private lemma finCart_tensorHom_unit_right {m n : ℕ} (f : Fin m → Fin n) :
    HEq (finCartTensorHom f (finCartCategory.id 1)) f := by
  let _ := finCartCategory
  refine heq_of_eqToHom_comp_eq (Nat.mul_one m) (Nat.mul_one n) ?_
  funext x
  rw [finCart_eqToHom, finCart_eqToHom]
  change Fin.cast (Nat.mul_one n)
      (finCartTensorHom f _root_.id (Fin.cast (Nat.mul_one m).symm x)) = f x
  rw [finProd_one_right_symm x, finCartTensorHom_apply]
  exact finProd_one_right (f x)

private lemma finCart_tensorHom_unit_left {m n : ℕ} (f : Fin m → Fin n) :
    HEq (finCartTensorHom (finCartCategory.id 1) f) f := by
  let _ := finCartCategory
  refine heq_of_eqToHom_comp_eq (Nat.one_mul m) (Nat.one_mul n) ?_
  funext x
  rw [finCart_eqToHom, finCart_eqToHom]
  change Fin.cast (Nat.one_mul n)
      (finCartTensorHom _root_.id f (Fin.cast (Nat.one_mul m).symm x)) = f x
  rw [finProd_one_left_symm x, finCartTensorHom_apply]
  exact finProd_one_left (f x)

private lemma finCart_tensorHom_assoc {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    (f₁ : Fin m₁ → Fin n₁) (f₂ : Fin m₂ → Fin n₂) (f₃ : Fin m₃ → Fin n₃) :
    HEq (finCartTensorHom (finCartTensorHom f₁ f₂) f₃)
      (finCartTensorHom f₁ (finCartTensorHom f₂ f₃)) := by
  let _ := finCartCategory
  refine heq_of_eqToHom_comp_eq (Nat.mul_assoc m₁ m₂ m₃) (Nat.mul_assoc n₁ n₂ n₃) ?_
  funext x
  rw [finCart_eqToHom, finCart_eqToHom]
  obtain ⟨⟨i, jk⟩, rfl⟩ := (finProdFinEquiv (m := m₁) (n := m₂ * m₃)).surjective x
  obtain ⟨⟨j, k⟩, rfl⟩ := (finProdFinEquiv (m := m₂) (n := m₃)).surjective jk
  change Fin.cast (Nat.mul_assoc n₁ n₂ n₃)
      (finCartTensorHom (finCartTensorHom f₁ f₂) f₃
        (Fin.cast (Nat.mul_assoc m₁ m₂ m₃).symm
          (finProdFinEquiv (i, finProdFinEquiv (j, k))))) =
    finCartTensorHom f₁ (finCartTensorHom f₂ f₃)
      (finProdFinEquiv (i, finProdFinEquiv (j, k)))
  rw [finProd_assoc_cast_symm, finCartTensorHom_apply, finCartTensorHom_apply,
    finProd_assoc_cast, finCartTensorHom_apply, finCartTensorHom_apply]

private def finCartIsTerminal : @Limits.IsTerminal ℕ finCartCategory 1 :=
  @Limits.IsTerminal.ofUniqueHom ℕ finCartCategory 1 (fun _ _ ↦ (0 : Fin 1))
    (fun _ _ ↦ funext fun _ ↦ Subsingleton.elim _ _)

private def finCartFst (m n : ℕ) (x : Fin (m * n)) : Fin m := (finProdFinEquiv.symm x).1

private def finCartSnd (m n : ℕ) (x : Fin (m * n)) : Fin n := (finProdFinEquiv.symm x).2

private lemma finCart_fst_def (m n : ℕ) :
    finCartFst m n = finCartCategory.comp
      (finCartTensorHom (finCartCategory.id m)
        (@Limits.IsTerminal.from ℕ finCartCategory 1 finCartIsTerminal n))
      (@eqToHom ℕ finCartCategory.toCategoryStruct (m * 1) m (Nat.mul_one m)) := by
  funext x
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
  rw [finCart_eqToHom]
  change (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 =
    Fin.cast (Nat.mul_one m) (finCartTensorHom _root_.id (fun _ ↦ (0 : Fin 1))
      (finProdFinEquiv (i, j)))
  rw [Equiv.symm_apply_apply, finCartTensorHom_apply, finProd_one_right]
  rfl

private lemma finCart_snd_def (m n : ℕ) :
    finCartSnd m n = finCartCategory.comp
      (finCartTensorHom
        (@Limits.IsTerminal.from ℕ finCartCategory 1 finCartIsTerminal m)
        (finCartCategory.id n))
      (@eqToHom ℕ finCartCategory.toCategoryStruct (1 * n) n (Nat.one_mul n)) := by
  funext x
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
  rw [finCart_eqToHom]
  change (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 =
    Fin.cast (Nat.one_mul n) (finCartTensorHom (fun _ ↦ (0 : Fin 1)) _root_.id
      (finProdFinEquiv (i, j)))
  rw [Equiv.symm_apply_apply, finCartTensorHom_apply, finProd_one_left]
  rfl

private noncomputable def finCartIsBinaryProduct (m n : ℕ) :
    @Limits.IsLimit _ _ _ finCartCategory _
      (@Limits.BinaryFan.mk ℕ finCartCategory m n (m * n)
        (finCartFst m n) (finCartSnd m n)) :=
  @Limits.BinaryFan.IsLimit.mk ℕ finCartCategory m n
    (@Limits.BinaryFan.mk ℕ finCartCategory m n (m * n) (finCartFst m n) (finCartSnd m n))
    (fun l r i ↦ finProdFinEquiv (l i, r i))
    (fun l r ↦ by
      funext i
      change (finProdFinEquiv.symm (finProdFinEquiv (l i, r i))).1 = l i
      rw [Equiv.symm_apply_apply])
    (fun l r ↦ by
      funext i
      change (finProdFinEquiv.symm (finProdFinEquiv (l i, r i))).2 = r i
      rw [Equiv.symm_apply_apply])
    (fun l r h hl hr ↦ by
      funext i
      have hl' := congrFun hl i
      have hr' := congrFun hr i
      change (finProdFinEquiv.symm (h i)).1 = l i at hl'
      change (finProdFinEquiv.symm (h i)).2 = r i at hr'
      calc
        h i = finProdFinEquiv (finProdFinEquiv.symm (h i)) :=
          (finProdFinEquiv.apply_symm_apply (h i)).symm
        _ = finProdFinEquiv (l i, r i) := by rw [← hl', ← hr'])

/-- Non-degenerate cartesian strict monoidal category on `ℕ`, with morphisms `m ⟶ n` given by
functions `Fin m → Fin n` and strict monoidal product `m * n` (skeleton of `FinSet`). -/
noncomputable def finCartStrictMonCat : CartStrictMonCat.{0, 0} where
  Obj := ℕ
  str := finCartCategory
  tensorObj := (· * ·)
  tensorUnit := 1
  tensor_assoc := Nat.mul_assoc
  unit_tensor := Nat.one_mul
  tensor_unit := Nat.mul_one
  tensorHom := finCartTensorHom
  tensorHom_id_id := finCart_tensorHom_id_id
  tensorHom_comp := finCart_tensorHom_comp
  tensorHom_unit_right := finCart_tensorHom_unit_right
  tensorHom_unit_left := finCart_tensorHom_unit_left
  tensorHom_assoc := finCart_tensorHom_assoc
  isTerminalUnit := finCartIsTerminal
  fst := finCartFst
  snd := finCartSnd
  fst_def := finCart_fst_def
  snd_def := finCart_snd_def
  isBinaryProduct := finCartIsBinaryProduct

@[instance_reducible]
private def boolStateCategory : Category.{0, 0} ℕ where
  Hom m n := Bool × Fin m → Bool × Fin n
  id _ := _root_.id
  comp f g := g ∘ f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private lemma boolState_eqToHom {m n : ℕ} (h : m = n) :
    @eqToHom ℕ boolStateCategory.toCategoryStruct m n h = Prod.map _root_.id (Fin.cast h) := by
  subst h; rfl

private def boolStateWhiskerLeft (a : ℕ) {m n : ℕ}
    (f : Bool × Fin m → Bool × Fin n) : Bool × Fin (a * m) → Bool × Fin (a * n)
  | (s, x) =>
    let p := finProdFinEquiv.symm x
    let q := f (s, p.2)
    (q.1, finProdFinEquiv (p.1, q.2))

private def boolStateWhiskerRight {m n : ℕ}
    (f : Bool × Fin m → Bool × Fin n) (a : ℕ) :
    Bool × Fin (m * a) → Bool × Fin (n * a)
  | (s, x) =>
    let p := finProdFinEquiv.symm x
    let q := f (s, p.1)
    (q.1, finProdFinEquiv (q.2, p.2))

private lemma boolStateWhiskerLeft_apply (a : ℕ) {m n : ℕ}
    (f : Bool × Fin m → Bool × Fin n) (s : Bool) (i : Fin a) (j : Fin m) :
    boolStateWhiskerLeft a f (s, finProdFinEquiv (i, j)) =
      ((f (s, j)).1, finProdFinEquiv (i, (f (s, j)).2)) := by
  simp [boolStateWhiskerLeft]

private lemma boolStateWhiskerRight_apply {m n : ℕ}
    (f : Bool × Fin m → Bool × Fin n) (a : ℕ) (s : Bool) (i : Fin m) (j : Fin a) :
    boolStateWhiskerRight f a (s, finProdFinEquiv (i, j)) =
      ((f (s, i)).1, finProdFinEquiv ((f (s, i)).2, j)) := by
  simp [boolStateWhiskerRight]

private def boolStateEta {m n : ℕ} (f : Fin m → Fin n) : Bool × Fin m → Bool × Fin n
  | (s, i) => (s, f i)

private lemma boolStateEta_eqToHom {m n : ℕ} (h : m = n) :
    boolStateEta (@eqToHom ℕ finCartCategory.toCategoryStruct m n h) =
      @eqToHom ℕ boolStateCategory.toCategoryStruct m n h := by
  subst h; rfl

private lemma boolStateEta_id_cat (m : ℕ) :
    boolStateEta (finCartCategory.id m) = boolStateCategory.id m := rfl

private lemma boolStateEta_comp {m n k : ℕ} (f : Fin m → Fin n) (g : Fin n → Fin k) :
    boolStateEta (g ∘ f) = boolStateEta g ∘ boolStateEta f := rfl

private lemma boolStateEta_comp_cat {m n k : ℕ} (f : Fin m → Fin n) (g : Fin n → Fin k) :
    boolStateEta (finCartCategory.comp f g) =
      boolStateCategory.comp (boolStateEta f) (boolStateEta g) := rfl

private lemma boolStateEta_whiskerLeft (a : ℕ) {m n : ℕ} (f : Fin m → Fin n) :
    boolStateEta (finCartTensorHom (finCartCategory.id a) f) =
      boolStateWhiskerLeft a (boolStateEta f) := by
  funext ⟨s, x⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
  change boolStateEta (finCartTensorHom _root_.id f) (s, finProdFinEquiv (i, j)) =
    boolStateWhiskerLeft a (boolStateEta f) (s, finProdFinEquiv (i, j))
  simp only [boolStateEta, finCartTensorHom_apply, boolStateWhiskerLeft_apply, _root_.id_eq]

private lemma boolStateEta_whiskerRight {m n : ℕ} (f : Fin m → Fin n) (a : ℕ) :
    boolStateEta (finCartTensorHom f (finCartCategory.id a)) =
      boolStateWhiskerRight (boolStateEta f) a := by
  funext ⟨s, x⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
  change boolStateEta (finCartTensorHom f _root_.id) (s, finProdFinEquiv (i, j)) =
    boolStateWhiskerRight (boolStateEta f) a (s, finProdFinEquiv (i, j))
  simp only [boolStateEta, finCartTensorHom_apply, boolStateWhiskerRight_apply, _root_.id_eq]

private def finCartBraiding (m n : ℕ) : Fin (m * n) → Fin (n * m) :=
  fun x ↦ let p := finProdFinEquiv.symm x; finProdFinEquiv (p.2, p.1)

private lemma finCartBraiding_apply (m n : ℕ) (i : Fin m) (j : Fin n) :
    finCartBraiding m n (finProdFinEquiv (i, j)) = finProdFinEquiv (j, i) := by
  simp [finCartBraiding]

private lemma finCartBraiding_naturality {m₁ m₂ n₁ n₂ : ℕ}
    (f : Fin m₁ → Fin m₂) (g : Fin n₁ → Fin n₂) :
    finCartCategory.comp (finCartTensorHom f g) (finCartBraiding m₂ n₂) =
      finCartCategory.comp (finCartBraiding m₁ n₁) (finCartTensorHom g f) := by
  funext x
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
  change finCartBraiding m₂ n₂ (finCartTensorHom f g (finProdFinEquiv (i, j))) =
    finCartTensorHom g f (finCartBraiding m₁ n₁ (finProdFinEquiv (i, j)))
  simp only [finCartTensorHom_apply, finCartBraiding_apply]

private lemma finCartBraiding_symm (m n : ℕ) :
    finCartCategory.comp (finCartBraiding m n) (finCartBraiding n m) =
      finCartCategory.id (m * n) := by
  funext x
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
  change finCartBraiding n m (finCartBraiding m n (finProdFinEquiv (i, j))) =
    finProdFinEquiv (i, j)
  simp only [finCartBraiding_apply]

private lemma finCartBraiding_assoc (m n k : ℕ) :
    let _ := finCartCategory
    HEq (finCartCategory.comp (finCartTensorHom (finCartBraiding m n) (finCartCategory.id k))
        (finCartCategory.comp
          (@eqToHom ℕ finCartCategory.toCategoryStruct _ _ (Nat.mul_assoc n m k))
          (finCartTensorHom (finCartCategory.id n) (finCartBraiding m k))))
      (finCartBraiding m (n * k)) := by
  let _ := finCartCategory
  refine heq_of_eqToHom_comp_eq (Nat.mul_assoc m n k) (Nat.mul_assoc n k m).symm ?_
  funext x
  rw [finCart_eqToHom, finCart_eqToHom, finCart_eqToHom]
  obtain ⟨⟨a, bc⟩, rfl⟩ := (finProdFinEquiv (m := m) (n := n * k)).surjective x
  obtain ⟨⟨b, c⟩, rfl⟩ := (finProdFinEquiv (m := n) (n := k)).surjective bc
  change Fin.cast (Nat.mul_assoc n k m).symm
      (finCartTensorHom _root_.id (finCartBraiding m k)
        (Fin.cast (Nat.mul_assoc n m k)
          (finCartTensorHom (finCartBraiding m n) _root_.id
            (Fin.cast (Nat.mul_assoc m n k).symm
              (finProdFinEquiv (a, finProdFinEquiv (b, c))))))) =
    finCartBraiding m (n * k) (finProdFinEquiv (a, finProdFinEquiv (b, c)))
  rw [finProd_assoc_cast_symm, finCartTensorHom_apply, finCartBraiding_apply, _root_.id_eq,
    finProd_assoc_cast, finCartTensorHom_apply, _root_.id_eq, finCartBraiding_apply,
    finProd_assoc_cast_symm, finCartBraiding_apply]

private lemma finCartBraiding_unit (m : ℕ) :
    HEq (finCartBraiding m 1) (finCartCategory.id m) := by
  let _ := finCartCategory
  refine heq_of_eqToHom_comp_eq (Nat.mul_one m) (Nat.one_mul m) ?_
  funext x
  rw [finCart_eqToHom, finCart_eqToHom]
  change Fin.cast (Nat.one_mul m) (finCartBraiding m 1 (Fin.cast (Nat.mul_one m).symm x)) = x
  rw [finProd_one_right_symm x, finCartBraiding_apply, finProd_one_left]

private lemma boolStateEta_central_left {a b m n : ℕ}
    (f : Fin a → Fin b) (g : Bool × Fin m → Bool × Fin n) :
    boolStateWhiskerRight (boolStateEta f) n ∘ boolStateWhiskerLeft a g =
      boolStateWhiskerLeft b g ∘ boolStateWhiskerRight (boolStateEta f) m := by
  funext ⟨s, x⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
  simp only [Function.comp_apply, boolStateWhiskerLeft_apply, boolStateWhiskerRight_apply,
    boolStateEta]

private lemma boolStateEta_central_right {a b m n : ℕ}
    (f : Fin a → Fin b) (g : Bool × Fin m → Bool × Fin n) :
    boolStateWhiskerLeft n (boolStateEta f) ∘ boolStateWhiskerRight g a =
      boolStateWhiskerRight g b ∘ boolStateWhiskerLeft m (boolStateEta f) := by
  funext ⟨s, x⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
  simp only [Function.comp_apply, boolStateWhiskerLeft_apply, boolStateWhiskerRight_apply,
    boolStateEta]

/-- Non-degenerate Freyd category whose pure part is `finCartStrictMonCat` and whose effectful
morphisms carry a mutable `Bool` state (with genuinely non-central morphisms). -/
noncomputable def finBoolStateFreydCat : FreydCat.{0, 0} where
  Obj := ℕ
  pureStr := finCartCategory
  effStr := boolStateCategory
  tensorObj := (· * ·)
  tensorUnit := 1
  tensor_assoc := Nat.mul_assoc
  unit_tensor := Nat.one_mul
  tensor_unit := Nat.mul_one
  pureTensorHom := finCartTensorHom
  pureTensorHom_id_id := finCart_tensorHom_id_id
  pureTensorHom_comp := finCart_tensorHom_comp
  pureTensorHom_unit_right := finCart_tensorHom_unit_right
  pureTensorHom_unit_left := finCart_tensorHom_unit_left
  pureTensorHom_assoc := finCart_tensorHom_assoc
  effWhiskerLeft := boolStateWhiskerLeft
  effWhiskerLeft_id a m := by
    funext ⟨s, x⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
    exact boolStateWhiskerLeft_apply a _root_.id s i j
  effWhiskerLeft_comp a {_ _ _} f g := by
    funext ⟨s, x⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
    change boolStateWhiskerLeft a (g ∘ f) (s, finProdFinEquiv (i, j)) =
      boolStateWhiskerLeft a g (boolStateWhiskerLeft a f (s, finProdFinEquiv (i, j)))
    simp only [boolStateWhiskerLeft_apply, Function.comp_apply]
  effWhiskerRight := boolStateWhiskerRight
  effId_whiskerRight m a := by
    funext ⟨s, x⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
    exact boolStateWhiskerRight_apply _root_.id a s i j
  effComp_whiskerRight f g a := by
    funext ⟨s, x⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
    change boolStateWhiskerRight (g ∘ f) a (s, finProdFinEquiv (i, j)) =
      boolStateWhiskerRight g a (boolStateWhiskerRight f a (s, finProdFinEquiv (i, j)))
    simp only [boolStateWhiskerRight_apply, Function.comp_apply]
  effWhiskerLeft_whiskerRight a {m n} f b := by
    let _ := boolStateCategory
    refine heq_of_eqToHom_comp_eq (Nat.mul_assoc a m b) (Nat.mul_assoc a n b) ?_
    funext ⟨s, x⟩
    rw [boolState_eqToHom, boolState_eqToHom]
    obtain ⟨⟨i, jk⟩, rfl⟩ := (finProdFinEquiv (m := a) (n := m * b)).surjective x
    obtain ⟨⟨j, k⟩, rfl⟩ := (finProdFinEquiv (m := m) (n := b)).surjective jk
    change Prod.map _root_.id (Fin.cast (Nat.mul_assoc a n b))
        (boolStateWhiskerRight (boolStateWhiskerLeft a f) b
          (Prod.map _root_.id (Fin.cast (Nat.mul_assoc a m b).symm)
            (s, finProdFinEquiv (i, finProdFinEquiv (j, k))))) =
      boolStateWhiskerLeft a (boolStateWhiskerRight f b)
        (s, finProdFinEquiv (i, finProdFinEquiv (j, k)))
    simp only [Prod.map_apply, _root_.id_eq, finProd_assoc_cast_symm,
      boolStateWhiskerRight_apply, boolStateWhiskerLeft_apply, finProd_assoc_cast]
  effTensor_whiskerLeft a b {m n} f := by
    let _ := boolStateCategory
    refine heq_of_eqToHom_comp_eq (Nat.mul_assoc a b m) (Nat.mul_assoc a b n) ?_
    funext ⟨s, x⟩
    rw [boolState_eqToHom, boolState_eqToHom]
    obtain ⟨⟨i, jk⟩, rfl⟩ := (finProdFinEquiv (m := a) (n := b * m)).surjective x
    obtain ⟨⟨j, k⟩, rfl⟩ := (finProdFinEquiv (m := b) (n := m)).surjective jk
    change Prod.map _root_.id (Fin.cast (Nat.mul_assoc a b n))
        (boolStateWhiskerLeft (a * b) f
          (Prod.map _root_.id (Fin.cast (Nat.mul_assoc a b m).symm)
            (s, finProdFinEquiv (i, finProdFinEquiv (j, k))))) =
      boolStateWhiskerLeft a (boolStateWhiskerLeft b f)
        (s, finProdFinEquiv (i, finProdFinEquiv (j, k)))
    simp only [Prod.map_apply, _root_.id_eq, finProd_assoc_cast_symm,
      boolStateWhiskerLeft_apply, finProd_assoc_cast]
  effWhiskerRight_tensor {m n} f a b := by
    let _ := boolStateCategory
    refine heq_of_eqToHom_comp_eq (Nat.mul_assoc m a b).symm (Nat.mul_assoc n a b).symm ?_
    funext ⟨s, x⟩
    rw [boolState_eqToHom, boolState_eqToHom]
    obtain ⟨⟨ij, k⟩, rfl⟩ := (finProdFinEquiv (m := m * a) (n := b)).surjective x
    obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv (m := m) (n := a)).surjective ij
    change Prod.map _root_.id (Fin.cast (Nat.mul_assoc n a b).symm)
        (boolStateWhiskerRight f (a * b)
          (Prod.map _root_.id (Fin.cast (Nat.mul_assoc m a b))
            (s, finProdFinEquiv (finProdFinEquiv (i, j), k)))) =
      boolStateWhiskerRight (boolStateWhiskerRight f a) b
        (s, finProdFinEquiv (finProdFinEquiv (i, j), k))
    simp only [Prod.map_apply, _root_.id_eq, finProd_assoc_cast,
      boolStateWhiskerRight_apply, finProd_assoc_cast_symm]
  effUnit_whiskerLeft {m n} f := by
    let _ := boolStateCategory
    refine heq_of_eqToHom_comp_eq (Nat.one_mul m) (Nat.one_mul n) ?_
    funext ⟨s, x⟩
    rw [boolState_eqToHom, boolState_eqToHom]
    change (let q := boolStateWhiskerLeft 1 f (s, Fin.cast (Nat.one_mul m).symm x);
      (q.1, Fin.cast (Nat.one_mul n) q.2)) = f (s, x)
    dsimp only
    rw [finProd_one_left_symm x, boolStateWhiskerLeft_apply, finProd_one_left]
  effWhiskerRight_unit {m n} f := by
    let _ := boolStateCategory
    refine heq_of_eqToHom_comp_eq (Nat.mul_one m) (Nat.mul_one n) ?_
    funext ⟨s, x⟩
    rw [boolState_eqToHom, boolState_eqToHom]
    change (let q := boolStateWhiskerRight f 1 (s, Fin.cast (Nat.mul_one m).symm x);
      (q.1, Fin.cast (Nat.mul_one n) q.2)) = f (s, x)
    dsimp only
    rw [finProd_one_right_symm x, boolStateWhiskerRight_apply, finProd_one_right]
  eta := boolStateEta
  eta_id _ := rfl
  eta_comp _ _ := rfl
  eta_whiskerLeft a {_ _} f := boolStateEta_whiskerLeft a f
  eta_whiskerRight {_ _} f a := boolStateEta_whiskerRight f a
  eta_central_left f g := boolStateEta_central_left f g
  eta_central_right f g := boolStateEta_central_right f g
  braiding := finCartBraiding
  braiding_naturality := finCartBraiding_naturality
  braiding_symm := finCartBraiding_symm
  braiding_assoc := finCartBraiding_assoc
  braiding_unit := finCartBraiding_unit
  effBraiding m n := boolStateEta (finCartBraiding m n)
  effBraiding_central_left a b {_ _} g :=
    boolStateEta_central_left (finCartBraiding a b) g
  effBraiding_central_right a b {_ _} g :=
    boolStateEta_central_right (finCartBraiding a b) g
  effBraiding_naturality_left {m n} f k := by
    funext ⟨s, x⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
    change boolStateEta (finCartBraiding n k)
        (boolStateWhiskerRight f k (s, finProdFinEquiv (i, j))) =
      boolStateWhiskerLeft k f (boolStateEta (finCartBraiding m k) (s, finProdFinEquiv (i, j)))
    simp only [boolStateWhiskerRight_apply, boolStateEta, finCartBraiding_apply,
      boolStateWhiskerLeft_apply]
  effBraiding_naturality_right k {m n} f := by
    funext ⟨s, x⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
    change boolStateEta (finCartBraiding k n)
        (boolStateWhiskerLeft k f (s, finProdFinEquiv (i, j))) =
      boolStateWhiskerRight f k (boolStateEta (finCartBraiding k m) (s, finProdFinEquiv (i, j)))
    simp only [boolStateWhiskerLeft_apply, boolStateEta, finCartBraiding_apply,
      boolStateWhiskerRight_apply]
  effBraiding_symm m n := by
    change boolStateEta (finCartBraiding n m) ∘ boolStateEta (finCartBraiding m n) = _root_.id
    rw [← boolStateEta_comp]
    have hs := finCartBraiding_symm m n
    change finCartBraiding n m ∘ finCartBraiding m n = _root_.id at hs
    rw [hs]; rfl
  effBraiding_assoc m n k := by
    let _ := boolStateCategory
    refine heq_of_eqToHom_comp_eq (Nat.mul_assoc m n k) (Nat.mul_assoc n k m).symm ?_
    have hpure := @eqToHom_comp_eq_of_heq ℕ finCartCategory _ _ _ _
      (Nat.mul_assoc m n k) (Nat.mul_assoc n k m).symm _ _ (finCartBraiding_assoc m n k)
    have hpure' := congrArg boolStateEta hpure
    change boolStateCategory.comp
        (@eqToHom ℕ boolStateCategory.toCategoryStruct _ _ (Nat.mul_assoc m n k).symm)
        (boolStateCategory.comp
          (boolStateCategory.comp
            (boolStateWhiskerRight (boolStateEta (finCartBraiding m n)) k)
            (boolStateCategory.comp
              (@eqToHom ℕ boolStateCategory.toCategoryStruct _ _ (Nat.mul_assoc n m k))
              (boolStateWhiskerLeft n (boolStateEta (finCartBraiding m k)))))
          (@eqToHom ℕ boolStateCategory.toCategoryStruct _ _ (Nat.mul_assoc n k m).symm)) =
      boolStateEta (finCartBraiding m (n * k))
    rw [← boolStateEta_eqToHom, ← boolStateEta_whiskerRight, ← boolStateEta_whiskerLeft,
      ← boolStateEta_eqToHom, ← boolStateEta_eqToHom,
      ← boolStateEta_comp_cat, ← boolStateEta_comp_cat, ← boolStateEta_comp_cat,
      ← boolStateEta_comp_cat]
    exact hpure'
  effBraiding_unit m := by
    let _ := boolStateCategory
    refine heq_of_eqToHom_comp_eq (Nat.mul_one m) (Nat.one_mul m) ?_
    have hpure := @eqToHom_comp_eq_of_heq ℕ finCartCategory _ _ _ _
      (Nat.mul_one m) (Nat.one_mul m) _ _ (finCartBraiding_unit m)
    have hpure' := congrArg boolStateEta hpure
    change boolStateCategory.comp
        (@eqToHom ℕ boolStateCategory.toCategoryStruct _ _ (Nat.mul_one m).symm)
        (boolStateCategory.comp
          (boolStateEta (finCartBraiding m 1))
          (@eqToHom ℕ boolStateCategory.toCategoryStruct _ _ (Nat.one_mul m))) =
      boolStateCategory.id m
    rw [← boolStateEta_eqToHom, ← boolStateEta_eqToHom,
      ← boolStateEta_comp_cat, ← boolStateEta_comp_cat, hpure', boolStateEta_id_cat]
  eta_braiding _ _ := rfl
  isTerminalUnit := finCartIsTerminal
  fst := finCartFst
  snd := finCartSnd
  fst_def := finCart_fst_def
  snd_def := finCart_snd_def
  isBinaryProduct := finCartIsBinaryProduct

/-- The `Bool`-state assignment `s ↦ true` is genuinely non-central in `finBoolStateFreydCat`:
whiskering with `s ↦ false` does not interchange with it. -/
theorem finBoolState_not_isCentral :
    ∃ f : finBoolStateFreydCat.effStr.Hom finBoolStateFreydCat.tensorUnit
        finBoolStateFreydCat.tensorUnit,
      ¬ finBoolStateFreydCat.toEffStrictPremonCat.IsCentral f := by
  change ∃ f : boolStateCategory.Hom 1 1, ¬ finBoolStateFreydCat.toEffStrictPremonCat.IsCentral f
  let f : boolStateCategory.Hom 1 1 := fun (_, i) ↦ (true, i)
  let g : boolStateCategory.Hom 1 1 := fun (_, i) ↦ (false, i)
  refine ⟨f, fun hc ↦ ?_⟩
  have h := hc.central_left g
  change (boolStateWhiskerRight f 1 ∘ boolStateWhiskerLeft 1 g) =
    (boolStateWhiskerLeft 1 g ∘ boolStateWhiskerRight f 1) at h
  have happ := congrArg Prod.fst (congrFun h (true, finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))))
  simp only [Function.comp_apply, boolStateWhiskerLeft_apply, boolStateWhiskerRight_apply,
    f, g, Bool.true_eq_false] at happ

/-- `finBoolStateFreydCat` has genuinely distinct binary product projections (`fst 2 2 ≠ snd 2 2`).
-/
theorem finBoolState_fst_ne_snd :
    ∃ X : finBoolStateFreydCat.Obj,
      finBoolStateFreydCat.fst X X ≠ finBoolStateFreydCat.snd X X := by
  refine ⟨(2 : ℕ), fun h ↦ ?_⟩
  have happ := congrFun h (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)))
  change (finProdFinEquiv.symm (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)))).1 =
    (finProdFinEquiv.symm (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)))).2 at happ
  rw [Equiv.symm_apply_apply] at happ
  exact absurd happ (by decide)

end Papers.arxiv_2603_16375

end
