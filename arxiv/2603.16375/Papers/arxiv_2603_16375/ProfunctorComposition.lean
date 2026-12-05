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

public import «Papers».arxiv_2603_16375.DayConvolution
public import Mathlib.CategoryTheory.Monoidal.Discrete
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Lax Convolution Profunctors and Monoidal Composition

Formalization of Proposition `\label{circl}` (`arxivmain.tex` L1556–1567, citing Heunen and
Sigal, §5 Propositions 3, 4, and 5) of Matthew Earnshaw, Chad Nester, and Mario Román,
*Monoidal categories graded by partial commutative monoids* (`arXiv:2603.16375v1`), under
standard Lean axioms.

## Main declarations

* `discreteProd_tensorUnit`, `discreteProd_tensorObj`, `discreteProdFunctorOfObj`,
  `discreteProdNatTrans`: helpers for the monoidal category `(Discrete M)ᵒᵖ × Discrete M`.
* `LaxConvProf`: wrapper around
  `LaxMonoidalFunctor ((Discrete M)ᵒᵖ × Discrete M) (ConvCopresheaf.{max u v, w} E)` carrying
  the profunctor composition monoidal structure `(∘, L)`.
* `compProf`, `unitProf`: profunctor composition `(P ∘ Q)(X; Z) := ∐ Y, Q(X; Y) × P(Y; Z)` and
  the identity profunctor `L(X; Y)`, together with diagonal/off-diagonal characterizations
  `unitProf_diag_iso` and `unitProf_off_diag_isEmpty`.
* `compProfHom`, `compProfAssoc`, `compProfLeftUnitor`, `compProfRightUnitor`,
  `instMonoidalCategoryLaxConvProf`: functoriality, associator, unitors, and the
  `MonoidalCategory (LaxConvProf E M)` instance lifting the pointwise cartesian structure
  `(×, K)` on `ConvCopresheaf E`.

## Source correspondence

* `LaxConvProf`, `compProf`, `unitProf`, `instMonoidalCategoryLaxConvProf`:
  Section 6, Proposition `\label{circl}` (`arxivmain.tex` L1556–1567).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_16375

open CategoryTheory MonoidalCategory Opposite

universe v w u

/-! ### Monoidal domain `(Discrete M)ᵒᵖ × Discrete M` -/

section DiscreteProd

/-- The monoidal unit of `(Discrete M)ᵒᵖ × Discrete M` is `(op (Discrete.mk 1), Discrete.mk 1)`.
-/
theorem discreteProd_tensorUnit {M : Type u} [Monoid M] :
    (𝟙_ ((Discrete M)ᵒᵖ × Discrete M)) = (op (Discrete.mk 1), Discrete.mk 1) := rfl

/-- The monoidal product on `(Discrete M)ᵒᵖ × Discrete M` multiplies both coordinates in `M`. -/
theorem discreteProd_tensorObj {M : Type u} [Monoid M] (X Y X' Y' : M) :
    (op (Discrete.mk X), Discrete.mk Y) ⊗ (op (Discrete.mk X'), Discrete.mk Y') =
      (op (Discrete.mk (X * X')), Discrete.mk (Y * Y')) := rfl

private theorem discreteProd_eq_of_hom {M : Type u} {A B : (Discrete M)ᵒᵖ × Discrete M}
    (f : A ⟶ B) : A = B := by
  rcases A with ⟨⟨⟨x₁⟩⟩, ⟨y₁⟩⟩
  rcases B with ⟨⟨⟨x₂⟩⟩, ⟨y₂⟩⟩
  have hx : x₁ = x₂ := (Discrete.eq_of_hom f.1.unop).symm
  have hy : y₁ = y₂ := Discrete.eq_of_hom f.2
  subst hx; subst hy; rfl

private theorem discreteProd_hom_eq_id {M : Type u} {A : (Discrete M)ᵒᵖ × Discrete M}
    (f : A ⟶ A) : f = 𝟙 A :=
  Prod.ext (Quiver.Hom.unop_inj (Subsingleton.elim _ _)) (Subsingleton.elim _ _)

/-- Construct a functor out of the discrete category `(Discrete M)ᵒᵖ × Discrete M` from an
object assignment `obj : M → M → C`. -/
@[expose, implicit_reducible]
def discreteProdFunctorOfObj {M : Type u} {C : Type*} [Category* C] (obj : M → M → C) :
    (Discrete M)ᵒᵖ × Discrete M ⥤ C where
  obj A := obj A.1.unop.as A.2.as
  map {A B} f :=
    eqToHom (congrArg₂ obj (Discrete.eq_of_hom f.1.unop).symm (Discrete.eq_of_hom f.2))
  map_id _ := by simp
  map_comp _ _ := by simp

@[simp]
theorem discreteProdFunctorOfObj_obj {M : Type u} {C : Type*} [Category* C]
    (obj : M → M → C) (X Y : M) :
    (discreteProdFunctorOfObj obj).obj (op (Discrete.mk X), Discrete.mk Y) = obj X Y := rfl

/-- Any natural transformation between functors out of `(Discrete M)ᵒᵖ × Discrete M` is uniquely
determined by its components on pairs `(X, Y) : M × M`. -/
@[expose]
def discreteProdNatTrans {M : Type u} {C : Type*} [Category* C]
    {F G : (Discrete M)ᵒᵖ × Discrete M ⥤ C}
    (app : ∀ X Y : M, F.obj (op (Discrete.mk X), Discrete.mk Y) ⟶
      G.obj (op (Discrete.mk X), Discrete.mk Y)) : F ⟶ G where
  app A := app A.1.unop.as A.2.as
  naturality {A B} f := by
    obtain rfl := discreteProd_eq_of_hom f
    obtain rfl := discreteProd_hom_eq_id f
    simp

@[simp]
theorem discreteProdNatTrans_app {M : Type u} {C : Type*} [Category* C]
    {F G : (Discrete M)ᵒᵖ × Discrete M ⥤ C}
    (app : ∀ X Y : M, F.obj (op (Discrete.mk X), Discrete.mk Y) ⟶
      G.obj (op (Discrete.mk X), Discrete.mk Y)) (X Y : M) :
    (discreteProdNatTrans app).app (op (Discrete.mk X), Discrete.mk Y) = app X Y := rfl

end DiscreteProd

/-! ### Wrapper carrier `LaxConvProf E M` -/

/-- Lax monoidal functors `(Discrete M)ᵒᵖ × Discrete M ⥤ ConvCopresheaf.{max u v, w} E`
with respect to the Day convolution monoidal structure `(*, J)` on `ConvCopresheaf E`,
equipped with profunctor composition `(∘, L)`. -/
@[ext]
structure LaxConvProf.{v', w', u'} (E : PartialCommMonoid.{w'}) (M : Type u') [Monoid M] :
    Type (max w' u' v' + 1) where
  /-- The underlying bundled lax monoidal functor. -/
  toLaxMonoidalFunctor :
    LaxMonoidalFunctor ((Discrete M)ᵒᵖ × Discrete M) (ConvCopresheaf.{max u' v', w'} E)

namespace LaxConvProf

section CategoryAPI

variable {E : PartialCommMonoid.{w}} {M : Type u} [Monoid M]

/-- Category structure on `LaxConvProf E M` inherited from `LaxMonoidalFunctor`. -/
@[implicit_reducible]
instance instCategoryLaxConvProf :
    Category.{max w u v} (LaxConvProf.{v, w, u} E M) where
  Hom P Q := P.toLaxMonoidalFunctor ⟶ Q.toLaxMonoidalFunctor
  id P := 𝟙 P.toLaxMonoidalFunctor
  comp α β := α ≫ β

/-- The fiber copresheaf `P(X; Y) : ConvCopresheaf E` at objects `X Y : M`. -/
@[expose]
def objAt (P : LaxConvProf.{v, w, u} E M) (X Y : M) : ConvCopresheaf.{max u v, w} E :=
  P.toLaxMonoidalFunctor.obj (op (Discrete.mk X), Discrete.mk Y)

theorem objAt_def (P : LaxConvProf.{v, w, u} E M) (X Y : M) :
    P.objAt X Y = P.toLaxMonoidalFunctor.obj (op (Discrete.mk X), Discrete.mk Y) := rfl

/-- The lax monoidal unit `ε : J ⟶ P(1; 1)` of a lax convolution profunctor `P`. -/
@[expose]
def ε (P : LaxConvProf.{v, w, u} E M) : convUnit.{max u v, w} E ⟶ P.objAt 1 1 :=
  Functor.LaxMonoidal.ε P.toLaxMonoidalFunctor.toFunctor

theorem ε_def (P : LaxConvProf.{v, w, u} E M) :
    P.ε = Functor.LaxMonoidal.ε P.toLaxMonoidalFunctor.toFunctor := rfl

/-- The lax monoidal tensorator `μ : P(X; Y) * P(X'; Y') ⟶ P(X * X'; Y * Y')`. -/
@[expose]
def μ (P : LaxConvProf.{v, w, u} E M) (X Y X' Y' : M) :
    P.objAt X Y ⊗ P.objAt X' Y' ⟶ P.objAt (X * X') (Y * Y') :=
  Functor.LaxMonoidal.μ P.toLaxMonoidalFunctor.toFunctor
    (op (Discrete.mk X), Discrete.mk Y) (op (Discrete.mk X'), Discrete.mk Y')

theorem μ_def (P : LaxConvProf.{v, w, u} E M) (X Y X' Y' : M) :
    P.μ X Y X' Y' = Functor.LaxMonoidal.μ P.toLaxMonoidalFunctor.toFunctor
      (op (Discrete.mk X), Discrete.mk Y) (op (Discrete.mk X'), Discrete.mk Y') := rfl

/-- The component morphism `α(X; Y) : P(X; Y) ⟶ Q(X; Y)` of `α : P ⟶ Q` in `LaxConvProf`. -/
@[expose]
def appAt {P Q : LaxConvProf.{v, w, u} E M} (α : P ⟶ Q) (X Y : M) :
    P.objAt X Y ⟶ Q.objAt X Y :=
  α.hom.app (op (Discrete.mk X), Discrete.mk Y)

theorem appAt_def {P Q : LaxConvProf.{v, w, u} E M} (α : P ⟶ Q) (X Y : M) :
    appAt α X Y = α.hom.app (op (Discrete.mk X), Discrete.mk Y) := rfl

/-- Extensionality for morphisms in `LaxConvProf E M` at `(X, Y, c, x)`. -/
theorem hom_ext {P Q : LaxConvProf.{v, w, u} E M} {α β : P ⟶ Q}
    (h : ∀ (X Y : M) (c : ExtensionOrder E) (x : (P.objAt X Y).obj c),
      (appAt α X Y).app c x = (appAt β X Y).app c x) : α = β := by
  apply LaxMonoidalFunctor.hom_ext
  ext ⟨⟨⟨X⟩⟩, ⟨Y⟩⟩ c x
  exact h X Y c x

@[simp]
theorem id_appAt (P : LaxConvProf.{v, w, u} E M) (X Y : M) :
    appAt (𝟙 P) X Y = 𝟙 (P.objAt X Y) := rfl

@[simp]
theorem comp_appAt {P Q R : LaxConvProf.{v, w, u} E M} (α : P ⟶ Q) (β : Q ⟶ R) (X Y : M) :
    appAt (α ≫ β) X Y = appAt α X Y ≫ appAt β X Y := rfl

/-- Construct a morphism in `LaxConvProf E M` from component morphisms `P(X; Y) ⟶ Q(X; Y)`
preserving `ε` and `μ`. -/
@[expose]
def homMk {P Q : LaxConvProf.{v, w, u} E M}
    (app : ∀ X Y : M, P.objAt X Y ⟶ Q.objAt X Y)
    (hunit : P.ε ≫ app 1 1 = Q.ε)
    (htensor : ∀ X Y X' Y' : M,
      P.μ X Y X' Y' ≫ app (X * X') (Y * Y') = (app X Y ⊗ₘ app X' Y') ≫ Q.μ X Y X' Y') :
    P ⟶ Q :=
  let τ : P.toLaxMonoidalFunctor.toFunctor ⟶ Q.toLaxMonoidalFunctor.toFunctor :=
    discreteProdNatTrans app
  have : NatTrans.IsMonoidal τ :=
    { unit := hunit
      tensor := fun A B ↦ htensor A.1.unop.as A.2.as B.1.unop.as B.2.as }
  LaxMonoidalFunctor.homMk τ

@[simp]
theorem homMk_appAt {P Q : LaxConvProf.{v, w, u} E M}
    (app : ∀ X Y : M, P.objAt X Y ⟶ Q.objAt X Y) (hunit htensor) (X Y : M) :
    appAt (homMk app hunit htensor) X Y = app X Y := rfl

/-- Every morphism in `(Discrete M)ᵒᵖ × Discrete M` acts on components of `P` via `HEq`. -/
theorem functor_map_app_heq (P : LaxConvProf.{v, w, u} E M)
    {A B : (Discrete M)ᵒᵖ × Discrete M} (f : A ⟶ B) (c : ExtensionOrder E)
    (x : (P.toLaxMonoidalFunctor.obj A).obj c) :
    HEq ((P.toLaxMonoidalFunctor.map f).app c x) x := by
  obtain rfl := discreteProd_eq_of_hom f
  obtain rfl := discreteProd_hom_eq_id f
  simp

private def convTensorMk {F G : ConvCopresheaf.{v, w} E} (a b : ExtensionOrder E)
    {c : ExtensionOrder E} (habc : pcmAddExtLE E a.val b.val c.val)
    (fx : F.obj a) (gy : G.obj b) : (F ⊗ G).obj c :=
  convMk a b habc fx gy

private theorem convTensor_whiskerRight_app {F F' G : ConvCopresheaf.{v, w} E}
    (α : F ⟶ F') (a b c : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
    (fx : F.obj a) (gy : G.obj b) :
    (α ▷ G).app c (convTensorMk a b habc fx gy) = convTensorMk a b habc (α.app a fx) gy := rfl

private theorem convTensor_whiskerLeft_app {F G G' : ConvCopresheaf.{v, w} E}
    (β : G ⟶ G') (a b c : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
    (fx : F.obj a) (gy : G.obj b) :
    (F ◁ β).app c (convTensorMk a b habc fx gy) = convTensorMk a b habc fx (β.app b gy) := rfl

private theorem convTensor_assoc_hom_app (F G H : ConvCopresheaf.{v, w} E)
    {a b c x y d : ExtensionOrder E}
    (habx : pcmAddExtLE E a.val b.val x.val) (hxcd : pcmAddExtLE E x.val c.val d.val)
    (hbcy : pcmAddExtLE E b.val c.val y.val) (hayd : pcmAddExtLE E a.val y.val d.val)
    (fx : F.obj a) (gy : G.obj b) (hz : H.obj c) :
    (α_ F G H).hom.app d (convTensorMk x c hxcd (convTensorMk a b habx fx gy) hz) =
      convTensorMk a y hayd fx (convTensorMk b c hbcy gy hz) :=
  convAssocHom_app_convMk_of_witness F G H habx hxcd hbcy hayd fx gy hz

private theorem convTensor_leftUnitor_hom_app (F : ConvCopresheaf.{v, w} E)
    (a b c : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
    (u : (𝟙_ (ConvCopresheaf.{v, w} E)).obj a) (y : F.obj b) :
    (λ_ F).hom.app c (convTensorMk a b habc u y) = F.map (homOfLE habc.extLE_right) y := rfl

private theorem convTensor_rightUnitor_hom_app (F : ConvCopresheaf.{v, w} E)
    (a b c : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
    (x : F.obj a) (u : (𝟙_ (ConvCopresheaf.{v, w} E)).obj b) :
    (ρ_ F).hom.app c (convTensorMk a b habc x u) = F.map (homOfLE habc.extLE_left) x := rfl

/-- Associativity of `P.μ` evaluated on nested `convMk` generators up to `HEq` over `mul_assoc`.
-/
theorem μ_assoc_heq (P : LaxConvProf.{v, w, u} E M)
    (X₁ Y₁ X₂ Y₂ X₃ Y₃ : M) {a b x c y d : ExtensionOrder E}
    (habx : pcmAddExtLE E a.val b.val x.val) (hxcd : pcmAddExtLE E x.val c.val d.val)
    (hbcy : pcmAddExtLE E b.val c.val y.val) (hayd : pcmAddExtLE E a.val y.val d.val)
    (p₁ : (P.objAt X₁ Y₁).obj a) (p₂ : (P.objAt X₂ Y₂).obj b)
    (p₃ : (P.objAt X₃ Y₃).obj c) :
    HEq
      ((P.μ (X₁ * X₂) (Y₁ * Y₂) X₃ Y₃).app d
        (convMk x c hxcd ((P.μ X₁ Y₁ X₂ Y₂).app x (convMk a b habx p₁ p₂)) p₃))
      ((P.μ X₁ Y₁ (X₂ * X₃) (Y₂ * Y₃)).app d
        (convMk a y hayd p₁ ((P.μ X₂ Y₂ X₃ Y₃).app y (convMk b c hbcy p₂ p₃)))) := by
  let A : (Discrete M)ᵒᵖ × Discrete M := (op (Discrete.mk X₁), Discrete.mk Y₁)
  let B : (Discrete M)ᵒᵖ × Discrete M := (op (Discrete.mk X₂), Discrete.mk Y₂)
  let C : (Discrete M)ᵒᵖ × Discrete M := (op (Discrete.mk X₃), Discrete.mk Y₃)
  let p₁' : (P.toLaxMonoidalFunctor.obj A).obj a := p₁
  let p₂' : (P.toLaxMonoidalFunctor.obj B).obj b := p₂
  let p₃' : (P.toLaxMonoidalFunctor.obj C).obj c := p₃
  have hassoc :=
    Functor.LaxMonoidal.associativity P.toLaxMonoidalFunctor.toFunctor A B C
  have happ :=
    congrArg (fun φ ↦ φ.app d (convTensorMk x c hxcd (convTensorMk a b habx p₁' p₂') p₃')) hassoc
  simp only [ConvCopresheaf.comp_app] at happ
  rw [convTensor_whiskerRight_app, convTensor_assoc_hom_app _ _ _ habx hxcd hbcy hayd,
    convTensor_whiskerLeft_app] at happ
  have hheq := P.functor_map_app_heq (α_ A B C).hom d
    ((Functor.LaxMonoidal.μ P.toLaxMonoidalFunctor.toFunctor (A ⊗ B) C).app d
      (convTensorMk x c hxcd
        ((Functor.LaxMonoidal.μ P.toLaxMonoidalFunctor.toFunctor A B).app x
          (convTensorMk a b habx p₁' p₂')) p₃'))
  exact hheq.symm.trans (heq_of_eq happ)

/-- Left unitality of `P.μ` and `P.ε` up to `HEq` over `one_mul`. -/
theorem left_unitality_heq (P : LaxConvProf.{v, w, u} E M) (X Y : M)
    {a b c : ExtensionOrder E} (habc : pcmAddExtLE E a.val b.val c.val)
    (y : (P.objAt X Y).obj b) :
    HEq
      ((P.objAt X Y).map (homOfLE habc.extLE_right) y)
      ((P.μ 1 1 X Y).app c (convMk a b habc (P.ε.app a PUnit.unit) y)) := by
  let A : (Discrete M)ᵒᵖ × Discrete M := (op (Discrete.mk X), Discrete.mk Y)
  let y' : (P.toLaxMonoidalFunctor.obj A).obj b := y
  let u : (𝟙_ (ConvCopresheaf.{max u v, w} E)).obj a := PUnit.unit
  have hlu := Functor.LaxMonoidal.left_unitality P.toLaxMonoidalFunctor.toFunctor A
  have happ := congrArg (fun φ ↦ φ.app c (convTensorMk a b habc u y')) hlu
  simp only [ConvCopresheaf.comp_app] at happ
  rw [convTensor_leftUnitor_hom_app, convTensor_whiskerRight_app] at happ
  have hheq := P.functor_map_app_heq (λ_ A).hom c
    ((Functor.LaxMonoidal.μ P.toLaxMonoidalFunctor.toFunctor
      (𝟙_ ((Discrete M)ᵒᵖ × Discrete M)) A).app c
      (convTensorMk a b habc ((Functor.LaxMonoidal.ε P.toLaxMonoidalFunctor.toFunctor).app a u)
        y'))
  exact (heq_of_eq happ).trans hheq

/-- Right unitality of `P.μ` and `P.ε` up to `HEq` over `mul_one`. -/
theorem right_unitality_heq (P : LaxConvProf.{v, w, u} E M) (X Y : M)
    {a b c : ExtensionOrder E} (habc : pcmAddExtLE E a.val b.val c.val)
    (x : (P.objAt X Y).obj a) :
    HEq
      ((P.objAt X Y).map (homOfLE habc.extLE_left) x)
      ((P.μ X Y 1 1).app c (convMk a b habc x (P.ε.app b PUnit.unit))) := by
  let A : (Discrete M)ᵒᵖ × Discrete M := (op (Discrete.mk X), Discrete.mk Y)
  let x' : (P.toLaxMonoidalFunctor.obj A).obj a := x
  let u : (𝟙_ (ConvCopresheaf.{max u v, w} E)).obj b := PUnit.unit
  have hru := Functor.LaxMonoidal.right_unitality P.toLaxMonoidalFunctor.toFunctor A
  have happ := congrArg (fun φ ↦ φ.app c (convTensorMk a b habc x' u)) hru
  simp only [ConvCopresheaf.comp_app] at happ
  rw [convTensor_rightUnitor_hom_app, convTensor_whiskerLeft_app] at happ
  have hheq := P.functor_map_app_heq (ρ_ A).hom c
    ((Functor.LaxMonoidal.μ P.toLaxMonoidalFunctor.toFunctor
      A (𝟙_ ((Discrete M)ᵒᵖ × Discrete M))).app c
      (convTensorMk a b habc x'
        ((Functor.LaxMonoidal.ε P.toLaxMonoidalFunctor.toFunctor).app b u)))
  exact (heq_of_eq happ).trans hheq

/-- Internal helper building `(discreteProdFunctorOfObj obj).LaxMonoidal` from object-indexed
unit, tensorator, associativity, and unit equations. -/
@[expose, instance_reducible]
def ofObjLaxMonoidal
    (obj : M → M → ConvCopresheaf.{max u v, w} E)
    (ε : convUnit.{max u v, w} E ⟶ obj 1 1)
    (μ : ∀ X Y X' Y' : M, obj X Y ⊗ obj X' Y' ⟶ obj (X * X') (Y * Y'))
    (assoc : ∀ (X₁ Y₁ X₂ Y₂ X₃ Y₃ : M),
      μ X₁ Y₁ X₂ Y₂ ▷ obj X₃ Y₃ ≫ μ (X₁ * X₂) (Y₁ * Y₂) X₃ Y₃ ≫
        eqToHom (congrArg₂ obj (mul_assoc X₁ X₂ X₃) (mul_assoc Y₁ Y₂ Y₃)) =
      (α_ (obj X₁ Y₁) (obj X₂ Y₂) (obj X₃ Y₃)).hom ≫
        obj X₁ Y₁ ◁ μ X₂ Y₂ X₃ Y₃ ≫ μ X₁ Y₁ (X₂ * X₃) (Y₂ * Y₃))
    (left_unit : ∀ (X Y : M),
      (λ_ (obj X Y)).hom =
        ε ▷ obj X Y ≫ μ 1 1 X Y ≫ eqToHom (congrArg₂ obj (one_mul X) (one_mul Y)))
    (right_unit : ∀ (X Y : M),
      (ρ_ (obj X Y)).hom =
        obj X Y ◁ ε ≫ μ X Y 1 1 ≫ eqToHom (congrArg₂ obj (mul_one X) (mul_one Y))) :
    (discreteProdFunctorOfObj obj).LaxMonoidal where
  ε := ε
  μ A B := μ A.1.unop.as A.2.as B.1.unop.as B.2.as
  μ_natural_left {A B} f C := by
    obtain rfl := discreteProd_eq_of_hom f
    obtain rfl := discreteProd_hom_eq_id f
    rw [Functor.map_id, id_whiskerRight, Category.id_comp,
      discreteProd_hom_eq_id (𝟙 A ▷ C), Functor.map_id, Category.comp_id]
  μ_natural_right {A B} C f := by
    obtain rfl := discreteProd_eq_of_hom f
    obtain rfl := discreteProd_hom_eq_id f
    rw [Functor.map_id, whiskerLeft_id, Category.id_comp,
      discreteProd_hom_eq_id (C ◁ 𝟙 A), Functor.map_id, Category.comp_id]
  associativity A B C := by
    rcases A with ⟨⟨⟨X₁⟩⟩, ⟨Y₁⟩⟩
    rcases B with ⟨⟨⟨X₂⟩⟩, ⟨Y₂⟩⟩
    rcases C with ⟨⟨⟨X₃⟩⟩, ⟨Y₃⟩⟩
    exact assoc X₁ Y₁ X₂ Y₂ X₃ Y₃
  left_unitality A := by
    rcases A with ⟨⟨⟨X⟩⟩, ⟨Y⟩⟩
    exact left_unit X Y
  right_unitality A := by
    rcases A with ⟨⟨⟨X⟩⟩, ⟨Y⟩⟩
    exact right_unit X Y

/-- Construct a `LaxConvProf E M` from an object assignment `M → M → ConvCopresheaf E`, unit
`ε : J ⟶ obj 1 1`, tensorator `μ`, and the three monoidal functor coherence laws. -/
@[expose]
def ofObj
    (obj : M → M → ConvCopresheaf.{max u v, w} E)
    (ε : convUnit.{max u v, w} E ⟶ obj 1 1)
    (μ : ∀ X Y X' Y' : M, obj X Y ⊗ obj X' Y' ⟶ obj (X * X') (Y * Y'))
    (assoc : ∀ (X₁ Y₁ X₂ Y₂ X₃ Y₃ : M),
      μ X₁ Y₁ X₂ Y₂ ▷ obj X₃ Y₃ ≫ μ (X₁ * X₂) (Y₁ * Y₂) X₃ Y₃ ≫
        eqToHom (congrArg₂ obj (mul_assoc X₁ X₂ X₃) (mul_assoc Y₁ Y₂ Y₃)) =
      (α_ (obj X₁ Y₁) (obj X₂ Y₂) (obj X₃ Y₃)).hom ≫
        obj X₁ Y₁ ◁ μ X₂ Y₂ X₃ Y₃ ≫ μ X₁ Y₁ (X₂ * X₃) (Y₂ * Y₃))
    (left_unit : ∀ (X Y : M),
      (λ_ (obj X Y)).hom =
        ε ▷ obj X Y ≫ μ 1 1 X Y ≫ eqToHom (congrArg₂ obj (one_mul X) (one_mul Y)))
    (right_unit : ∀ (X Y : M),
      (ρ_ (obj X Y)).hom =
        obj X Y ◁ ε ≫ μ X Y 1 1 ≫ eqToHom (congrArg₂ obj (mul_one X) (mul_one Y))) :
    LaxConvProf.{v, w, u} E M where
  toLaxMonoidalFunctor :=
    { toFunctor := discreteProdFunctorOfObj obj
      laxMonoidal := ofObjLaxMonoidal obj ε μ assoc left_unit right_unit }

theorem ofObj_objAt
    (obj : M → M → ConvCopresheaf.{max u v, w} E) (ε μ assoc left_unit right_unit) (X Y : M) :
    (ofObj obj ε μ assoc left_unit right_unit).objAt X Y = obj X Y := rfl

@[simp]
theorem ofObj_ε
    (obj : M → M → ConvCopresheaf.{max u v, w} E) (ε μ assoc left_unit right_unit) :
    (ofObj obj ε μ assoc left_unit right_unit).ε = ε := rfl

@[simp]
theorem ofObj_μ
    (obj : M → M → ConvCopresheaf.{max u v, w} E) (ε μ assoc left_unit right_unit)
    (X Y X' Y' : M) :
    (ofObj obj ε μ assoc left_unit right_unit).μ X Y X' Y' = μ X Y X' Y' := rfl

end CategoryAPI

/-! ### Profunctor composition `(P ∘ Q)` and identity profunctor `L` -/

section CompositionAndUnit

variable {E : PartialCommMonoid.{w}} {M : Type u} [Monoid M]

/-- The fiber copresheaf `(P ∘ Q)(X; Z) := ∐ Y, Q(X; Y) × P(Y; Z)`. -/
@[expose]
def compProfObj (P Q : LaxConvProf.{v, w, u} E M) (X Z : M) :
    ConvCopresheaf.{max u v, w} E :=
  ConvCopresheaf.ofMap
    (fun e ↦ Σ Y : M, (Q.objAt X Y).obj e × (P.objAt Y Z).obj e)
    (fun h t ↦ ⟨t.1, (Q.objAt X t.1).map (homOfLE h) t.2.1,
      (P.objAt t.1 Z).map (homOfLE h) t.2.2⟩)
    (fun e ⟨Y, q, p⟩ ↦ by
      change (⟨Y, (Q.objAt X Y).map (𝟙 e) q, (P.objAt Y Z).map (𝟙 e) p⟩ :
        Σ Y : M, (Q.objAt X Y).obj e × (P.objAt Y Z).obj e) = _
      congr 1
      exact Prod.ext (by simp) (by simp))
    (fun hab hbc ⟨Y, q, p⟩ ↦ by
      change (⟨Y, (Q.objAt X Y).map (homOfLE hbc) ((Q.objAt X Y).map (homOfLE hab) q),
          (P.objAt Y Z).map (homOfLE hbc) ((P.objAt Y Z).map (homOfLE hab) p)⟩ :
          Σ Y : M, (Q.objAt X Y).obj _ × (P.objAt Y Z).obj _) =
        ⟨Y, (Q.objAt X Y).map (homOfLE (hab.trans hbc)) q,
          (P.objAt Y Z).map (homOfLE (hab.trans hbc)) p⟩
      rw [← CategoryTheory.types_comp_apply, ← CategoryTheory.types_comp_apply,
        ← Functor.map_comp, ← Functor.map_comp]
      rfl)

theorem compProf_heq_mk {P Q : LaxConvProf.{v, w, u} E M}
    {X' X'' Z' Z'' Y' Y'' : M}
    (hX : X' = X'') (hZ : Z' = Z'') (hY : Y' = Y'')
    {d : ExtensionOrder E}
    {q' : (Q.objAt X' Y').obj d} {q'' : (Q.objAt X'' Y'').obj d}
    {p' : (P.objAt Y' Z').obj d} {p'' : (P.objAt Y'' Z'').obj d}
    (hq : HEq q' q'') (hp : HEq p' p'') :
    HEq (⟨Y', q', p'⟩ : (compProfObj P Q X' Z').obj d)
      (⟨Y'', q'', p''⟩ : (compProfObj P Q X'' Z'').obj d) := by
  subst hX; subst hZ; subst hY
  cases hq; cases hp; rfl

theorem convCopresheaf_eqToHom_app_heq {E : PartialCommMonoid.{w}}
    {F G : ConvCopresheaf.{v, w} E} (h : F = G) (c : ExtensionOrder E) (x : F.obj c) :
    HEq ((eqToHom h).app c x) x := by
  subst h; simp

/-- The lax monoidal unit `J ⟶ (P ∘ Q)(1; 1)` induced by `Q.ε` and `P.ε`. -/
@[expose]
def compProfε (P Q : LaxConvProf.{v, w, u} E M) :
    convUnit.{max u v, w} E ⟶ compProfObj P Q 1 1 :=
  ConvCopresheaf.homMk
    (fun e _ ↦ ⟨1, Q.ε.app e PUnit.unit, P.ε.app e PUnit.unit⟩)
    (fun h _ ↦ by
      change ⟨1, (Q.objAt 1 1).map (homOfLE h) (Q.ε.app _ PUnit.unit),
          (P.objAt 1 1).map (homOfLE h) (P.ε.app _ PUnit.unit)⟩ =
        (⟨1, Q.ε.app _ PUnit.unit, P.ε.app _ PUnit.unit⟩ : (compProfObj P Q 1 1).obj _)
      rw [Q.ε.naturality_le h PUnit.unit, P.ε.naturality_le h PUnit.unit]
      rfl)

/-- The lax monoidal tensorator `(P ∘ Q)(X; Z) * (P ∘ Q)(X'; Z') ⟶ (P ∘ Q)(X * X'; Z * Z')`
induced by `Q.μ` and `P.μ`. -/
@[expose]
noncomputable def compProfμ (P Q : LaxConvProf.{v, w, u} E M) (X Z X' Z' : M) :
    compProfObj P Q X Z ⊗ compProfObj P Q X' Z' ⟶ compProfObj P Q (X * X') (Z * Z') :=
  ConvCopresheaf.homOfBilinear
    { app := fun a b c habc t₁ t₂ ↦
        ⟨t₁.1 * t₂.1,
          (Q.μ X t₁.1 X' t₂.1).app c (convMk a b habc t₁.2.1 t₂.2.1),
          (P.μ t₁.1 Z t₂.1 Z').app c (convMk a b habc t₁.2.2 t₂.2.2)⟩
      compat := fun {a a' b b' c} ha hb habc ha'b'c t₁ t₂ ↦ by
        dsimp only [compProfObj, ConvCopresheaf.ofMap_obj] at t₁ t₂
        rcases t₁ with ⟨Y, q₁, p₁⟩
        rcases t₂ with ⟨Y', q₂, p₂⟩
        have h1 : (compProfObj P Q X Z).map (homOfLE ha) ⟨Y, q₁, p₁⟩ =
            ⟨Y, (Q.objAt X Y).map (homOfLE ha) q₁, (P.objAt Y Z).map (homOfLE ha) p₁⟩ := rfl
        have h2 : (compProfObj P Q X' Z').map (homOfLE hb) ⟨Y', q₂, p₂⟩ =
            ⟨Y', (Q.objAt X' Y').map (homOfLE hb) q₂,
              (P.objAt Y' Z').map (homOfLE hb) p₂⟩ := rfl
        rw [h1, h2]
        have hq : convMk a b habc q₁ q₂ =
            convMk a' b' ha'b'c ((Q.objAt X Y).map (homOfLE ha) q₁)
              ((Q.objAt X' Y').map (homOfLE hb) q₂) :=
          convMk_eq_of_le ha hb habc ha'b'c q₁ q₂
        have hp : convMk a b habc p₁ p₂ =
            convMk a' b' ha'b'c ((P.objAt Y Z).map (homOfLE ha) p₁)
              ((P.objAt Y' Z').map (homOfLE hb) p₂) :=
          convMk_eq_of_le ha hb habc ha'b'c p₁ p₂
        change (⟨Y * Y', (Q.μ X Y X' Y').app _ _, (P.μ Y Z Y' Z').app _ _⟩ :
            (compProfObj P Q (X * X') (Z * Z')).obj c) =
          ⟨Y * Y', (Q.μ X Y X' Y').app _ _, (P.μ Y Z Y' Z').app _ _⟩
        rw [← hq, ← hp]
      naturality := fun {a b c d} habc hcd t₁ t₂ ↦ by
        dsimp only [compProfObj, ConvCopresheaf.ofMap_obj] at t₁ t₂
        rcases t₁ with ⟨Y, q₁, p₁⟩
        rcases t₂ with ⟨Y', q₂, p₂⟩
        change (⟨Y * Y',
            (Q.objAt (X * X') (Y * Y')).map (homOfLE hcd)
              ((Q.μ X Y X' Y').app _ (convMk _ _ habc q₁ q₂)),
            (P.objAt (Y * Y') (Z * Z')).map (homOfLE hcd)
              ((P.μ Y Z Y' Z').app _ (convMk _ _ habc p₁ p₂))⟩ :
            (compProfObj P Q (X * X') (Z * Z')).obj d) =
          ⟨Y * Y',
            (Q.μ X Y X' Y').app _ (convMk _ _ (habc.trans_extLE hcd) q₁ q₂),
            (P.μ Y Z Y' Z').app _ (convMk _ _ (habc.trans_extLE hcd) p₁ p₂)⟩
        rw [(Q.μ X Y X' Y').naturality_le hcd (convMk _ _ habc q₁ q₂),
          (P.μ Y Z Y' Z').naturality_le hcd (convMk _ _ habc p₁ p₂)]
        rfl }

private theorem convTensor_hom_ext {F G H : ConvCopresheaf.{v, w} E} {φ₁ φ₂ : F ⊗ G ⟶ H}
    (h : ∀ (a b c : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
      (fx : F.obj a) (gy : G.obj b),
      φ₁.app c (convTensorMk a b habc fx gy) = φ₂.app c (convTensorMk a b habc fx gy)) :
    φ₁ = φ₂ :=
  ConvCopresheaf.tensor_hom_ext h

private theorem convTensor_hom_ext₂ {F G H K : ConvCopresheaf.{v, w} E}
    {φ₁ φ₂ : (F ⊗ G) ⊗ H ⟶ K}
    (h : ∀ (a b x c d : ExtensionOrder E) (habx : pcmAddExtLE E a.val b.val x.val)
      (hxcd : pcmAddExtLE E x.val c.val d.val)
      (fx : F.obj a) (gy : G.obj b) (hz : H.obj c),
      φ₁.app d (convTensorMk x c hxcd (convTensorMk a b habx fx gy) hz) =
        φ₂.app d (convTensorMk x c hxcd (convTensorMk a b habx fx gy) hz)) :
    φ₁ = φ₂ :=
  ConvCopresheaf.tensor_hom_ext₂ h

/-- Composition `(P ∘ Q)` of lax convolution profunctors in `LaxConvProf E M`, defined by
`(P ∘ Q)(X; Z) := ∐ Y, Q(X; Y) × P(Y; Z)`. -/
@[expose]
noncomputable def compProf (P Q : LaxConvProf.{v, w, u} E M) : LaxConvProf.{v, w, u} E M :=
  ofObj
    (compProfObj P Q)
    (compProfε P Q)
    (compProfμ P Q)
    (fun X₁ Z₁ X₂ Z₂ X₃ Z₃ ↦ by
      apply convTensor_hom_ext₂
      intro a b x c d habx hxcd t₁ t₂ t₃
      let hbc := (habx.assoc_right hxcd).1
      obtain ⟨y, hy⟩ : { y : ExtensionOrder E // y.val = E.add hbc } := ⟨⟨E.add hbc⟩, rfl⟩
      have hbcy : pcmAddExtLE E b.val c.val y.val := hy ▸ pcmAddExtLE.self hbc
      have hayd : pcmAddExtLE E a.val y.val d.val := hy ▸ (habx.assoc_right hxcd).2
      let hXZ := congrArg₂ (compProfObj P Q) (mul_assoc X₁ X₂ X₃) (mul_assoc Z₁ Z₂ Z₃)
      have hmid : (α_ (compProfObj P Q X₁ Z₁) (compProfObj P Q X₂ Z₂)
          (compProfObj P Q X₃ Z₃)).hom.app d
            (convTensorMk x c hxcd (convTensorMk a b habx t₁ t₂) t₃) =
          convTensorMk a y hayd t₁ (convTensorMk b c hbcy t₂ t₃) :=
        convTensor_assoc_hom_app _ _ _ habx hxcd hbcy hayd t₁ t₂ t₃
      have hR0 : ((α_ (compProfObj P Q X₁ Z₁) (compProfObj P Q X₂ Z₂)
            (compProfObj P Q X₃ Z₃)).hom ≫
          compProfObj P Q X₁ Z₁ ◁ compProfμ P Q X₂ Z₂ X₃ Z₃ ≫
          compProfμ P Q X₁ Z₁ (X₂ * X₃) (Z₂ * Z₃)).app d
            (convTensorMk x c hxcd (convTensorMk a b habx t₁ t₂) t₃) =
          (compProfμ P Q X₁ Z₁ (X₂ * X₃) (Z₂ * Z₃)).app d
            (convTensorMk a y hayd t₁
              ((compProfμ P Q X₂ Z₂ X₃ Z₃).app y (convTensorMk b c hbcy t₂ t₃))) := by
        simp only [ConvCopresheaf.comp_app]
        rw [hmid, convTensor_whiskerLeft_app]
      dsimp only [compProfObj, ConvCopresheaf.ofMap_obj] at t₁ t₂ t₃
      rcases t₁ with ⟨Y₁, q₁, p₁⟩
      rcases t₂ with ⟨Y₂, q₂, p₂⟩
      rcases t₃ with ⟨Y₃, q₃, p₃⟩
      have hL : (compProfμ P Q X₁ Z₁ X₂ Z₂ ▷ compProfObj P Q X₃ Z₃ ≫
            compProfμ P Q (X₁ * X₂) (Z₁ * Z₂) X₃ Z₃ ≫ eqToHom hXZ).app d
            (convTensorMk x c hxcd (convTensorMk a b habx
              (⟨Y₁, q₁, p₁⟩ : (compProfObj P Q X₁ Z₁).obj a)
              (⟨Y₂, q₂, p₂⟩ : (compProfObj P Q X₂ Z₂).obj b))
              (⟨Y₃, q₃, p₃⟩ : (compProfObj P Q X₃ Z₃).obj c)) =
          (eqToHom hXZ).app d
            (⟨(Y₁ * Y₂) * Y₃,
              (Q.μ (X₁ * X₂) (Y₁ * Y₂) X₃ Y₃).app d
                (convMk x c hxcd ((Q.μ X₁ Y₁ X₂ Y₂).app x (convMk a b habx q₁ q₂)) q₃),
              (P.μ (Y₁ * Y₂) (Z₁ * Z₂) Y₃ Z₃).app d
                (convMk x c hxcd ((P.μ Y₁ Z₁ Y₂ Z₂).app x (convMk a b habx p₁ p₂)) p₃)⟩ :
              (compProfObj P Q ((X₁ * X₂) * X₃) ((Z₁ * Z₂) * Z₃)).obj d) := rfl
      have hR : (compProfμ P Q X₁ Z₁ (X₂ * X₃) (Z₂ * Z₃)).app d
            (convTensorMk a y hayd (⟨Y₁, q₁, p₁⟩ : (compProfObj P Q X₁ Z₁).obj a)
              ((compProfμ P Q X₂ Z₂ X₃ Z₃).app y (convTensorMk b c hbcy
                (⟨Y₂, q₂, p₂⟩ : (compProfObj P Q X₂ Z₂).obj b)
                (⟨Y₃, q₃, p₃⟩ : (compProfObj P Q X₃ Z₃).obj c)))) =
          (⟨Y₁ * (Y₂ * Y₃),
            (Q.μ X₁ Y₁ (X₂ * X₃) (Y₂ * Y₃)).app d
              (convMk a y hayd q₁ ((Q.μ X₂ Y₂ X₃ Y₃).app y (convMk b c hbcy q₂ q₃))),
            (P.μ Y₁ Z₁ (Y₂ * Y₃) (Z₂ * Z₃)).app d
              (convMk a y hayd p₁ ((P.μ Y₂ Z₂ Y₃ Z₃).app y (convMk b c hbcy p₂ p₃)))⟩ :
            (compProfObj P Q (X₁ * (X₂ * X₃)) (Z₁ * (Z₂ * Z₃))).obj d) := rfl
      rw [hL, hR0, hR]
      have hq := Q.μ_assoc_heq X₁ Y₁ X₂ Y₂ X₃ Y₃ habx hxcd hbcy hayd q₁ q₂ q₃
      have hp := P.μ_assoc_heq Y₁ Z₁ Y₂ Z₂ Y₃ Z₃ habx hxcd hbcy hayd p₁ p₂ p₃
      have hinner := compProf_heq_mk (P := P) (Q := Q)
        (mul_assoc X₁ X₂ X₃) (mul_assoc Z₁ Z₂ Z₃) (mul_assoc Y₁ Y₂ Y₃) hq hp
      have heq := convCopresheaf_eqToHom_app_heq hXZ d
        (⟨(Y₁ * Y₂) * Y₃,
          (Q.μ (X₁ * X₂) (Y₁ * Y₂) X₃ Y₃).app d
            (convMk x c hxcd ((Q.μ X₁ Y₁ X₂ Y₂).app x (convMk a b habx q₁ q₂)) q₃),
          (P.μ (Y₁ * Y₂) (Z₁ * Z₂) Y₃ Z₃).app d
            (convMk x c hxcd ((P.μ Y₁ Z₁ Y₂ Z₂).app x (convMk a b habx p₁ p₂)) p₃)⟩ :
          (compProfObj P Q ((X₁ * X₂) * X₃) ((Z₁ * Z₂) * Z₃)).obj d)
      exact eq_of_heq (heq.trans hinner))
    (fun X Z ↦ by
      apply convTensor_hom_ext
      intro a b c habc u t
      dsimp only [compProfObj, ConvCopresheaf.ofMap_obj] at t
      rcases t with ⟨Y, q, p⟩
      let hXZ := congrArg₂ (compProfObj P Q) (one_mul X) (one_mul Z)
      have hL : (λ_ (compProfObj P Q X Z)).hom.app c
          (convTensorMk a b habc u (⟨Y, q, p⟩ : (compProfObj P Q X Z).obj b)) =
          (⟨Y, (Q.objAt X Y).map (homOfLE habc.extLE_right) q,
            (P.objAt Y Z).map (homOfLE habc.extLE_right) p⟩ :
            (compProfObj P Q X Z).obj c) := rfl
      have hR : (compProfε P Q ▷ compProfObj P Q X Z ≫
            compProfμ P Q 1 1 X Z ≫ eqToHom hXZ).app c
          (convTensorMk a b habc u (⟨Y, q, p⟩ : (compProfObj P Q X Z).obj b)) =
          (eqToHom hXZ).app c (⟨1 * Y,
            (Q.μ 1 1 X Y).app c (convMk a b habc (Q.ε.app a PUnit.unit) q),
            (P.μ 1 1 Y Z).app c (convMk a b habc (P.ε.app a PUnit.unit) p)⟩ :
            (compProfObj P Q (1 * X) (1 * Z)).obj c) := rfl
      have hq := Q.left_unitality_heq X Y habc q
      have hp := P.left_unitality_heq Y Z habc p
      have hinner := compProf_heq_mk (P := P) (Q := Q)
        (one_mul X).symm (one_mul Z).symm (one_mul Y).symm hq hp
      have heq := convCopresheaf_eqToHom_app_heq hXZ c
        (⟨1 * Y,
          (Q.μ 1 1 X Y).app c (convMk a b habc (Q.ε.app a PUnit.unit) q),
          (P.μ 1 1 Y Z).app c (convMk a b habc (P.ε.app a PUnit.unit) p)⟩ :
          (compProfObj P Q (1 * X) (1 * Z)).obj c)
      exact hL.trans ((eq_of_heq (hinner.trans heq.symm)).trans hR.symm))
    (fun X Z ↦ by
      apply convTensor_hom_ext
      intro a b c habc t u
      dsimp only [compProfObj, ConvCopresheaf.ofMap_obj] at t
      rcases t with ⟨Y, q, p⟩
      let hXZ := congrArg₂ (compProfObj P Q) (mul_one X) (mul_one Z)
      have hL : (ρ_ (compProfObj P Q X Z)).hom.app c
          (convTensorMk a b habc (⟨Y, q, p⟩ : (compProfObj P Q X Z).obj a) u) =
          (⟨Y, (Q.objAt X Y).map (homOfLE habc.extLE_left) q,
            (P.objAt Y Z).map (homOfLE habc.extLE_left) p⟩ :
            (compProfObj P Q X Z).obj c) := rfl
      have hR : (compProfObj P Q X Z ◁ compProfε P Q ≫
            compProfμ P Q X Z 1 1 ≫ eqToHom hXZ).app c
          (convTensorMk a b habc (⟨Y, q, p⟩ : (compProfObj P Q X Z).obj a) u) =
          (eqToHom hXZ).app c (⟨Y * 1,
            (Q.μ X Y 1 1).app c (convMk a b habc q (Q.ε.app b PUnit.unit)),
            (P.μ Y Z 1 1).app c (convMk a b habc p (P.ε.app b PUnit.unit))⟩ :
            (compProfObj P Q (X * 1) (Z * 1)).obj c) := rfl
      have hq := Q.right_unitality_heq X Y habc q
      have hp := P.right_unitality_heq Y Z habc p
      have hinner := compProf_heq_mk (P := P) (Q := Q)
        (mul_one X).symm (mul_one Z).symm (mul_one Y).symm hq hp
      have heq := convCopresheaf_eqToHom_app_heq hXZ c
        (⟨Y * 1,
          (Q.μ X Y 1 1).app c (convMk a b habc q (Q.ε.app b PUnit.unit)),
          (P.μ Y Z 1 1).app c (convMk a b habc p (P.ε.app b PUnit.unit))⟩ :
          (compProfObj P Q (X * 1) (Z * 1)).obj c)
      exact hL.trans ((eq_of_heq (hinner.trans heq.symm)).trans hR.symm))

theorem compProf_objAt (P Q : LaxConvProf.{v, w, u} E M) (X Z : M) :
    (compProf P Q).objAt X Z = compProfObj P Q X Z := rfl

@[simp]
theorem compProf_objAt_obj (P Q : LaxConvProf.{v, w, u} E M) (X Z : M)
    (e : ExtensionOrder E) :
    ((compProf P Q).objAt X Z).obj e =
      Σ Y : M, (Q.objAt X Y).obj e × (P.objAt Y Z).obj e := rfl

theorem compProf_objAt_map_apply (P Q : LaxConvProf.{v, w, u} E M) (X Z : M)
    {a b : ExtensionOrder E} (f : a ⟶ b) (t : ((compProf P Q).objAt X Z).obj a) :
    ((compProf P Q).objAt X Z).map f t =
      ⟨t.1, (Q.objAt X t.1).map f t.2.1, (P.objAt t.1 Z).map f t.2.2⟩ := rfl

@[simp]
theorem compProf_ε_app (P Q : LaxConvProf.{v, w, u} E M) (e : ExtensionOrder E) :
    (compProf P Q).ε.app e PUnit.unit = ⟨1, Q.ε.app e PUnit.unit, P.ε.app e PUnit.unit⟩ := rfl

@[simp]
theorem compProf_μ_app_convMk (P Q : LaxConvProf.{v, w, u} E M) (X Z X' Z' : M)
    (a b c : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
    (Y : M) (q₁ : (Q.objAt X Y).obj a) (p₁ : (P.objAt Y Z).obj a)
    (Y' : M) (q₂ : (Q.objAt X' Y').obj b) (p₂ : (P.objAt Y' Z').obj b) :
    ConvCopresheaf.Hom.app
        (F := convTensor ((compProf P Q).objAt X Z) ((compProf P Q).objAt X' Z'))
        ((compProf P Q).μ X Z X' Z') c
        (convMk a b habc ⟨Y, q₁, p₁⟩ ⟨Y', q₂, p₂⟩) =
      ⟨Y * Y',
        (Q.μ X Y X' Y').app c (convMk a b habc q₁ q₂),
        (P.μ Y Z Y' Z').app c (convMk a b habc p₁ p₂)⟩ := rfl

end CompositionAndUnit

section UnitProf

/-- The fiber copresheaf `L(X; Y)` of the identity profunctor, equal to `K` when `X = Y` and
constant at the empty type when `X ≠ Y`. -/
@[expose]
def unitProfObj (E : PartialCommMonoid.{w}) {M : Type u} (X Y : M) :
    ConvCopresheaf.{max u v, w} E :=
  ConvCopresheaf.ofMap
    (fun _ ↦ ULift.{max w u v} (PLift (X = Y)))
    (fun _ x ↦ x)
    (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl)

/-- The lax monoidal unit `J ⟶ L(1; 1)` of the identity profunctor `L`. -/
@[expose]
def unitProfε (E : PartialCommMonoid.{w}) (M : Type u) [Monoid M] :
    convUnit.{max u v, w} E ⟶ unitProfObj.{v, w, u} E (1 : M) 1 :=
  ConvCopresheaf.homMk (fun _ _ ↦ ULift.up (PLift.up rfl)) (fun _ _ ↦ rfl)

/-- The lax monoidal tensorator `L(X; Y) * L(X'; Y') ⟶ L(X * X'; Y * Y')` of `L`. -/
@[expose]
noncomputable def unitProfμ (E : PartialCommMonoid.{w}) (M : Type u) [Monoid M]
    (X Y X' Y' : M) :
    unitProfObj.{v, w, u} E X Y ⊗ unitProfObj.{v, w, u} E X' Y' ⟶
      unitProfObj.{v, w, u} E (X * X') (Y * Y') :=
  ConvCopresheaf.homOfBilinear
    { app := fun _ _ _ _ x y ↦ ULift.up (PLift.up (congrArg₂ (· * ·) x.down.down y.down.down))
      compat := fun _ _ _ _ _ _ ↦ rfl
      naturality := fun _ _ _ _ ↦ rfl }

/-- The identity profunctor `L` in `LaxConvProf E M`, where `L(X; X) ≅ K` and `L(X; Y) = ∅`
for `X ≠ Y`. -/
@[expose]
noncomputable def unitProf (E : PartialCommMonoid.{w}) (M : Type u) [Monoid M] :
    LaxConvProf.{v, w, u} E M :=
  ofObj
    (unitProfObj.{v, w, u} E)
    (unitProfε E M)
    (unitProfμ E M)
    (fun X₁ Y₁ X₂ Y₂ X₃ Y₃ ↦ ConvCopresheaf.tensor_hom_ext₂ fun _ _ _ _ _ _ _ _ _ _ ↦
      (inferInstance : Subsingleton (ULift.{max w u v}
        (PLift (X₁ * (X₂ * X₃) = Y₁ * (Y₂ * Y₃))))).elim _ _)
    (fun X Y ↦ ConvCopresheaf.tensor_hom_ext fun _ _ _ _ _ _ ↦
      (inferInstance : Subsingleton (ULift.{max w u v} (PLift (X = Y)))).elim _ _)
    (fun X Y ↦ ConvCopresheaf.tensor_hom_ext fun _ _ _ _ _ _ ↦
      (inferInstance : Subsingleton (ULift.{max w u v} (PLift (X = Y)))).elim _ _)

theorem unitProf_objAt (E : PartialCommMonoid.{w}) (M : Type u) [Monoid M] (X Y : M) :
    (unitProf.{v, w, u} E M).objAt X Y = unitProfObj.{v, w, u} E X Y := rfl

@[simp]
theorem unitProf_objAt_obj (E : PartialCommMonoid.{w}) (M : Type u) [Monoid M]
    (X Y : M) (e : ExtensionOrder E) :
    ((unitProf.{v, w, u} E M).objAt X Y).obj e = ULift.{max w u v} (PLift (X = Y)) := rfl

theorem unitProf_objAt_map_apply (E : PartialCommMonoid.{w}) (M : Type u) [Monoid M]
    (X Y : M) {a b : ExtensionOrder E} (f : a ⟶ b)
    (x : ((unitProf.{v, w, u} E M).objAt X Y).obj a) :
    ((unitProf.{v, w, u} E M).objAt X Y).map f x = x := rfl

@[simp]
theorem unitProf_ε_app (E : PartialCommMonoid.{w}) (M : Type u) [Monoid M]
    (e : ExtensionOrder E) :
    (unitProf.{v, w, u} E M).ε.app e PUnit.unit = ULift.up (PLift.up rfl) := rfl

@[simp]
theorem unitProf_μ_app_convMk (E : PartialCommMonoid.{w}) (M : Type u) [Monoid M]
    (X Y X' Y' : M) (a b c : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
    (h₁ : ((unitProf.{v, w, u} E M).objAt X Y).obj a)
    (h₂ : ((unitProf.{v, w, u} E M).objAt X' Y').obj b) :
    ConvCopresheaf.Hom.app
        (F := convTensor ((unitProf.{v, w, u} E M).objAt X Y)
          ((unitProf.{v, w, u} E M).objAt X' Y'))
        ((unitProf.{v, w, u} E M).μ X Y X' Y') c
        (convMk a b habc h₁ h₂) =
      ULift.up (PLift.up (congrArg₂ (· * ·) h₁.down.down h₂.down.down)) := rfl

/-- On the diagonal `X = X`, `(unitProf E M).objAt X X` is isomorphic to `pointwiseUnit E`. -/
noncomputable def unitProf_diag_iso (E : PartialCommMonoid.{w}) (M : Type u) [Monoid M] (X : M) :
    (unitProf.{v, w, u} E M).objAt X X ≅ pointwiseUnit.{max u v, w} E where
  hom := ConvCopresheaf.homMk (fun _ _ ↦ PUnit.unit) (fun _ _ ↦ rfl)
  inv := ConvCopresheaf.homMk (fun _ _ ↦ ULift.up (PLift.up rfl)) (fun _ _ ↦ rfl)
  hom_inv_id := by ext c ⟨⟨_⟩⟩; rfl
  inv_hom_id := by ext c ⟨⟩; rfl

/-- Off the diagonal `X ≠ Y`, every fiber of `(unitProf E M).objAt X Y` is empty. -/
theorem unitProf_off_diag_isEmpty (E : PartialCommMonoid.{w}) (M : Type u) [Monoid M]
    {X Y : M} (hne : X ≠ Y) (e : ExtensionOrder E) :
    IsEmpty (((unitProf.{v, w, u} E M).objAt X Y).obj e) :=
  ⟨fun ⟨⟨h⟩⟩ ↦ hne h⟩

end UnitProf

/-! ### Monoidal structure `(∘, L)` on `LaxConvProf E M` -/

section MonoidalStructure

variable {E : PartialCommMonoid.{w}} {M : Type u} [Monoid M]

/-- Functorial action of profunctor composition on morphisms `α : P₁ ⟶ P₂` and `β : Q₁ ⟶ Q₂`.
-/
@[expose]
noncomputable def compProfHom {P₁ P₂ Q₁ Q₂ : LaxConvProf.{v, w, u} E M}
    (α : P₁ ⟶ P₂) (β : Q₁ ⟶ Q₂) : compProf P₁ Q₁ ⟶ compProf P₂ Q₂ :=
  let compMap (X Z : M) : (compProf P₁ Q₁).objAt X Z ⟶ (compProf P₂ Q₂).objAt X Z :=
    ConvCopresheaf.homMk
      (fun e t ↦ ⟨t.1, (appAt β X t.1).app e t.2.1, (appAt α t.1 Z).app e t.2.2⟩)
      (fun {e e'} h ⟨Y, q, p⟩ ↦ by
        change (⟨Y, (Q₂.objAt X Y).map (homOfLE h) ((appAt β X Y).app _ q),
            (P₂.objAt Y Z).map (homOfLE h) ((appAt α Y Z).app _ p)⟩ :
            ((compProf P₂ Q₂).objAt X Z).obj e') =
          ⟨Y, (appAt β X Y).app _ ((Q₁.objAt X Y).map (homOfLE h) q),
            (appAt α Y Z).app _ ((P₁.objAt Y Z).map (homOfLE h) p)⟩
        rw [(appAt β X Y).naturality_le h q, (appAt α Y Z).naturality_le h p])
  homMk
    compMap
    (by
      ext e ⟨⟩
      have hβ := congrArg (fun φ ↦ φ.app e PUnit.unit) β.isMonoidal.unit
      have hα := congrArg (fun φ ↦ φ.app e PUnit.unit) α.isMonoidal.unit
      change (appAt β 1 1).app e (Q₁.ε.app e PUnit.unit) = Q₂.ε.app e PUnit.unit at hβ
      change (appAt α 1 1).app e (P₁.ε.app e PUnit.unit) = P₂.ε.app e PUnit.unit at hα
      have hL : ((compProf P₁ Q₁).ε ≫ compMap 1 1).app e PUnit.unit =
          (⟨1, (appAt β 1 1).app e (Q₁.ε.app e PUnit.unit),
            (appAt α 1 1).app e (P₁.ε.app e PUnit.unit)⟩ :
            ((compProf P₂ Q₂).objAt 1 1).obj e) := rfl
      have hR : (compProf P₂ Q₂).ε.app e PUnit.unit =
          (⟨1, Q₂.ε.app e PUnit.unit, P₂.ε.app e PUnit.unit⟩ :
            ((compProf P₂ Q₂).objAt 1 1).obj e) := rfl
      have hmid : (⟨1, (appAt β 1 1).app e (Q₁.ε.app e PUnit.unit),
            (appAt α 1 1).app e (P₁.ε.app e PUnit.unit)⟩ :
            ((compProf P₂ Q₂).objAt 1 1).obj e) =
          ⟨1, Q₂.ε.app e PUnit.unit, P₂.ε.app e PUnit.unit⟩ :=
        congrArg (fun qp : _ × _ ↦ (⟨1, qp⟩ : ((compProf P₂ Q₂).objAt 1 1).obj e))
          (Prod.ext hβ hα)
      exact hL.trans (hmid.trans hR.symm))
    (fun X Z X' Z' ↦ by
      apply convTensor_hom_ext
      intro a b c habc t₁ t₂
      dsimp only [compProf_objAt_obj] at t₁ t₂
      rcases t₁ with ⟨Y, q₁, p₁⟩
      rcases t₂ with ⟨Y', q₂, p₂⟩
      have hβ := congrArg (fun φ ↦ φ.app c (convMk a b habc q₁ q₂))
        (β.isMonoidal.tensor
          (op (Discrete.mk X), Discrete.mk Y) (op (Discrete.mk X'), Discrete.mk Y'))
      have hα := congrArg (fun φ ↦ φ.app c (convMk a b habc p₁ p₂))
        (α.isMonoidal.tensor
          (op (Discrete.mk Y), Discrete.mk Z) (op (Discrete.mk Y'), Discrete.mk Z'))
      change (appAt β (X * X') (Y * Y')).app c
          ((Q₁.μ X Y X' Y').app c (convMk a b habc q₁ q₂)) =
        (Q₂.μ X Y X' Y').app c
          (convMk a b habc ((appAt β X Y).app a q₁) ((appAt β X' Y').app b q₂)) at hβ
      change (appAt α (Y * Y') (Z * Z')).app c
          ((P₁.μ Y Z Y' Z').app c (convMk a b habc p₁ p₂)) =
        (P₂.μ Y Z Y' Z').app c
          (convMk a b habc ((appAt α Y Z).app a p₁) ((appAt α Y' Z').app b p₂)) at hα
      have hL : ((compProf P₁ Q₁).μ X Z X' Z' ≫ compMap (X * X') (Z * Z')).app c
          (convTensorMk a b habc
            (⟨Y, q₁, p₁⟩ : ((compProf P₁ Q₁).objAt X Z).obj a)
            (⟨Y', q₂, p₂⟩ : ((compProf P₁ Q₁).objAt X' Z').obj b)) =
          (⟨Y * Y',
            (appAt β (X * X') (Y * Y')).app c
              ((Q₁.μ X Y X' Y').app c (convMk a b habc q₁ q₂)),
            (appAt α (Y * Y') (Z * Z')).app c
              ((P₁.μ Y Z Y' Z').app c (convMk a b habc p₁ p₂))⟩ :
            ((compProf P₂ Q₂).objAt (X * X') (Z * Z')).obj c) := rfl
      have hR : ((compMap X Z ⊗ₘ compMap X' Z') ≫ (compProf P₂ Q₂).μ X Z X' Z').app c
          (convTensorMk a b habc
            (⟨Y, q₁, p₁⟩ : ((compProf P₁ Q₁).objAt X Z).obj a)
            (⟨Y', q₂, p₂⟩ : ((compProf P₁ Q₁).objAt X' Z').obj b)) =
          (⟨Y * Y',
            (Q₂.μ X Y X' Y').app c
              (convMk a b habc ((appAt β X Y).app a q₁) ((appAt β X' Y').app b q₂)),
            (P₂.μ Y Z Y' Z').app c
              (convMk a b habc ((appAt α Y Z).app a p₁) ((appAt α Y' Z').app b p₂))⟩ :
            ((compProf P₂ Q₂).objAt (X * X') (Z * Z')).obj c) := rfl
      have hmid : (⟨Y * Y',
            (appAt β (X * X') (Y * Y')).app c
              ((Q₁.μ X Y X' Y').app c (convMk a b habc q₁ q₂)),
            (appAt α (Y * Y') (Z * Z')).app c
              ((P₁.μ Y Z Y' Z').app c (convMk a b habc p₁ p₂))⟩ :
            ((compProf P₂ Q₂).objAt (X * X') (Z * Z')).obj c) =
          ⟨Y * Y',
            (Q₂.μ X Y X' Y').app c
              (convMk a b habc ((appAt β X Y).app a q₁) ((appAt β X' Y').app b q₂)),
            (P₂.μ Y Z Y' Z').app c
              (convMk a b habc ((appAt α Y Z).app a p₁) ((appAt α Y' Z').app b p₂))⟩ :=
        congrArg (fun qp : _ × _ ↦
          (⟨Y * Y', qp⟩ : ((compProf P₂ Q₂).objAt (X * X') (Z * Z')).obj c))
          (Prod.ext hβ hα)
      exact hL.trans (hmid.trans hR.symm))

@[simp]
theorem compProfHom_appAt_app {P₁ P₂ Q₁ Q₂ : LaxConvProf.{v, w, u} E M}
    (α : P₁ ⟶ P₂) (β : Q₁ ⟶ Q₂) (X Z : M) (e : ExtensionOrder E)
    (Y : M) (q : (Q₁.objAt X Y).obj e) (p : (P₁.objAt Y Z).obj e) :
    (appAt (compProfHom α β) X Z).app e ⟨Y, q, p⟩ =
      ⟨Y, (appAt β X Y).app e q, (appAt α Y Z).app e p⟩ := rfl

/-- Associator isomorphism `(P ∘ Q) ∘ R ≅ P ∘ (Q ∘ R)` for profunctor composition. -/
@[expose]
noncomputable def compProfAssoc (P Q R : LaxConvProf.{v, w, u} E M) :
    compProf (compProf P Q) R ≅ compProf P (compProf Q R) where
  hom := homMk
    (fun X W ↦ ConvCopresheaf.homMk
      (fun _ t ↦ ⟨t.2.2.1, ⟨t.1, t.2.1, t.2.2.2.1⟩, t.2.2.2.2⟩)
      (fun _ ⟨_, _, ⟨_, _, _⟩⟩ ↦ rfl))
    (by ext _ ⟨⟩; rfl)
    (fun _ _ _ _ ↦ ConvCopresheaf.tensor_hom_ext fun _ _ _ _ ⟨_, _, ⟨_, _, _⟩⟩ ⟨_, _, ⟨_, _, _⟩⟩ ↦
      rfl)
  inv := homMk
    (fun X W ↦ ConvCopresheaf.homMk
      (fun _ t ↦ ⟨t.2.1.1, t.2.1.2.1, ⟨t.1, t.2.1.2.2, t.2.2⟩⟩)
      (fun _ ⟨_, ⟨_, _, _⟩, _⟩ ↦ rfl))
    (by ext _ ⟨⟩; rfl)
    (fun _ _ _ _ ↦ ConvCopresheaf.tensor_hom_ext fun _ _ _ _ ⟨_, ⟨_, _, _⟩, _⟩ ⟨_, ⟨_, _, _⟩, _⟩ ↦
      rfl)
  hom_inv_id := by apply hom_ext; intro _ _ _ ⟨_, _, ⟨_, _, _⟩⟩; rfl
  inv_hom_id := by apply hom_ext; intro _ _ _ ⟨_, ⟨_, _, _⟩, _⟩; rfl

@[simp]
theorem compProfAssoc_hom_appAt_app (P Q R : LaxConvProf.{v, w, u} E M)
    (X W : M) (e : ExtensionOrder E) (Z : M) (r : (R.objAt X Z).obj e)
    (Y : M) (q : (Q.objAt Z Y).obj e) (p : (P.objAt Y W).obj e) :
    (appAt (compProfAssoc P Q R).hom X W).app e ⟨Z, r, ⟨Y, q, p⟩⟩ = ⟨Y, ⟨Z, r, q⟩, p⟩ := rfl

@[simp]
theorem compProfAssoc_inv_appAt_app (P Q R : LaxConvProf.{v, w, u} E M)
    (X W : M) (e : ExtensionOrder E) (Y : M) (Z : M)
    (r : (R.objAt X Z).obj e) (q : (Q.objAt Z Y).obj e) (p : (P.objAt Y W).obj e) :
    (appAt (compProfAssoc P Q R).inv X W).app e ⟨Y, ⟨Z, r, q⟩, p⟩ = ⟨Z, r, ⟨Y, q, p⟩⟩ := rfl

/-- Left unitor isomorphism `L ∘ P ≅ P` for profunctor composition. -/
@[expose]
noncomputable def compProfLeftUnitor (P : LaxConvProf.{v, w, u} E M) :
    compProf (unitProf.{v, w, u} E M) P ≅ P where
  hom := homMk
    (fun X Z ↦ ConvCopresheaf.homMk
      (fun _ t ↦
        have hYZ : t.1 = Z := t.2.2.down.down
        hYZ ▸ t.2.1)
      (fun _ t ↦ by
        dsimp only [compProf_objAt_obj, unitProf_objAt_obj] at t
        rcases t with ⟨Y, p, ⟨⟨h⟩⟩⟩
        cases h; rfl))
    (by ext _ ⟨⟩; rfl)
    (fun X Z X' Z' ↦ ConvCopresheaf.tensor_hom_ext fun a b c habc t₁ t₂ ↦ by
      dsimp only [compProf_objAt_obj, unitProf_objAt_obj] at t₁ t₂
      rcases t₁ with ⟨Y₁, p₁, ⟨⟨h₁⟩⟩⟩
      rcases t₂ with ⟨Y₂, p₂, ⟨⟨h₂⟩⟩⟩
      cases h₁; cases h₂; rfl)
  inv := homMk
    (fun X Z ↦ ConvCopresheaf.homMk
      (fun _ p ↦ ⟨Z, p, ULift.up (PLift.up rfl)⟩)
      (fun _ _ ↦ rfl))
    (by ext _ ⟨⟩; rfl)
    (fun _ _ _ _ ↦ ConvCopresheaf.tensor_hom_ext fun _ _ _ _ _ _ ↦ rfl)
  hom_inv_id := by
    apply hom_ext
    intro X Z e t
    dsimp only [compProf_objAt_obj, unitProf_objAt_obj] at t
    rcases t with ⟨Y, p, ⟨⟨h⟩⟩⟩
    cases h; rfl
  inv_hom_id := by apply hom_ext; intro _ _ _ _; rfl

@[simp]
theorem compProfLeftUnitor_hom_appAt_app (P : LaxConvProf.{v, w, u} E M)
    (X Z : M) (e : ExtensionOrder E) (Y : M) (p : (P.objAt X Y).obj e) (h : Y = Z) :
    (appAt (compProfLeftUnitor P).hom X Z).app e ⟨Y, p, ULift.up (PLift.up h)⟩ = h ▸ p := by
  cases h; rfl

@[simp]
theorem compProfLeftUnitor_inv_appAt_app (P : LaxConvProf.{v, w, u} E M)
    (X Z : M) (e : ExtensionOrder E) (p : (P.objAt X Z).obj e) :
    (appAt (compProfLeftUnitor P).inv X Z).app e p = ⟨Z, p, ULift.up (PLift.up rfl)⟩ := rfl

/-- Right unitor isomorphism `P ∘ L ≅ P` for profunctor composition. -/
@[expose]
noncomputable def compProfRightUnitor (P : LaxConvProf.{v, w, u} E M) :
    compProf P (unitProf.{v, w, u} E M) ≅ P where
  hom := homMk
    (fun X Z ↦ ConvCopresheaf.homMk
      (fun _ t ↦
        have hXY : X = t.1 := t.2.1.down.down
        hXY.symm ▸ t.2.2)
      (fun _ t ↦ by
        dsimp only [compProf_objAt_obj, unitProf_objAt_obj] at t
        rcases t with ⟨Y, ⟨⟨h⟩⟩, p⟩
        cases h; rfl))
    (by ext _ ⟨⟩; rfl)
    (fun X Z X' Z' ↦ ConvCopresheaf.tensor_hom_ext fun a b c habc t₁ t₂ ↦ by
      dsimp only [compProf_objAt_obj, unitProf_objAt_obj] at t₁ t₂
      rcases t₁ with ⟨Y₁, ⟨⟨h₁⟩⟩, p₁⟩
      rcases t₂ with ⟨Y₂, ⟨⟨h₂⟩⟩, p₂⟩
      cases h₁; cases h₂; rfl)
  inv := homMk
    (fun X Z ↦ ConvCopresheaf.homMk
      (fun _ p ↦ ⟨X, ULift.up (PLift.up rfl), p⟩)
      (fun _ _ ↦ rfl))
    (by ext _ ⟨⟩; rfl)
    (fun _ _ _ _ ↦ ConvCopresheaf.tensor_hom_ext fun _ _ _ _ _ _ ↦ rfl)
  hom_inv_id := by
    apply hom_ext
    intro X Z e t
    dsimp only [compProf_objAt_obj, unitProf_objAt_obj] at t
    rcases t with ⟨Y, ⟨⟨h⟩⟩, p⟩
    cases h; rfl
  inv_hom_id := by apply hom_ext; intro _ _ _ _; rfl

@[simp]
theorem compProfRightUnitor_hom_appAt_app (P : LaxConvProf.{v, w, u} E M)
    (X Z : M) (e : ExtensionOrder E) (Y : M) (h : X = Y) (p : (P.objAt Y Z).obj e) :
    (appAt (compProfRightUnitor P).hom X Z).app e ⟨Y, ULift.up (PLift.up h), p⟩ =
      h.symm ▸ p := by
  cases h; rfl

@[simp]
theorem compProfRightUnitor_inv_appAt_app (P : LaxConvProf.{v, w, u} E M)
    (X Z : M) (e : ExtensionOrder E) (p : (P.objAt X Z).obj e) :
    (appAt (compProfRightUnitor P).inv X Z).app e p = ⟨X, ULift.up (PLift.up rfl), p⟩ := rfl

/-- Monoidal category structure `(∘, L)` on `LaxConvProf E M`. -/
@[implicit_reducible]
noncomputable instance instMonoidalCategoryStructLaxConvProf :
    MonoidalCategoryStruct (LaxConvProf.{v, w, u} E M) where
  tensorObj := compProf
  whiskerLeft P _ _ β := compProfHom (𝟙 P) β
  whiskerRight α Q := compProfHom α (𝟙 Q)
  tensorHom := compProfHom
  tensorUnit := unitProf.{v, w, u} E M
  associator := compProfAssoc
  leftUnitor := compProfLeftUnitor
  rightUnitor := compProfRightUnitor

@[simp]
theorem laxConvProf_tensorObj (P Q : LaxConvProf.{v, w, u} E M) :
    (P ⊗ Q) = compProf P Q := rfl

@[simp]
theorem laxConvProf_tensorUnit :
    (𝟙_ (LaxConvProf.{v, w, u} E M)) = unitProf.{v, w, u} E M := rfl

@[simp]
theorem laxConvProf_tensorHom {P₁ P₂ Q₁ Q₂ : LaxConvProf.{v, w, u} E M}
    (α : P₁ ⟶ P₂) (β : Q₁ ⟶ Q₂) :
    (α ⊗ₘ β) = compProfHom α β := rfl

@[simp]
theorem laxConvProf_whiskerLeft (P : LaxConvProf.{v, w, u} E M)
    {Q₁ Q₂ : LaxConvProf.{v, w, u} E M} (β : Q₁ ⟶ Q₂) :
    (P ◁ β) = compProfHom (𝟙 P) β := rfl

@[simp]
theorem laxConvProf_whiskerRight {P₁ P₂ : LaxConvProf.{v, w, u} E M}
    (α : P₁ ⟶ P₂) (Q : LaxConvProf.{v, w, u} E M) :
    (α ▷ Q) = compProfHom α (𝟙 Q) := rfl

@[simp]
theorem laxConvProf_associator_hom (P Q R : LaxConvProf.{v, w, u} E M) :
    (α_ P Q R).hom = (compProfAssoc P Q R).hom := rfl

@[simp]
theorem laxConvProf_associator_inv (P Q R : LaxConvProf.{v, w, u} E M) :
    (α_ P Q R).inv = (compProfAssoc P Q R).inv := rfl

@[simp]
theorem laxConvProf_leftUnitor_hom (P : LaxConvProf.{v, w, u} E M) :
    (λ_ P).hom = (compProfLeftUnitor P).hom := rfl

@[simp]
theorem laxConvProf_leftUnitor_inv (P : LaxConvProf.{v, w, u} E M) :
    (λ_ P).inv = (compProfLeftUnitor P).inv := rfl

@[simp]
theorem laxConvProf_rightUnitor_hom (P : LaxConvProf.{v, w, u} E M) :
    (ρ_ P).hom = (compProfRightUnitor P).hom := rfl

@[simp]
theorem laxConvProf_rightUnitor_inv (P : LaxConvProf.{v, w, u} E M) :
    (ρ_ P).inv = (compProfRightUnitor P).inv := rfl

/-- The monoidal category `(LaxConvProf E M, ∘, L)` lifting the pointwise cartesian structure
`(×, K)` on `ConvCopresheaf E` (Proposition `\label{circl}`, citing Heunen and Sigal, §5
Propositions 3, 4, and 5). -/
noncomputable instance instMonoidalCategoryLaxConvProf :
    MonoidalCategory (LaxConvProf.{v, w, u} E M) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ ↦ hom_ext fun _ _ _ _ ↦ rfl)
    (id_tensorHom := fun {_ _ _} _ ↦ rfl)
    (tensorHom_id := fun {_ _ _} _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ ↦ hom_ext fun _ _ _ _ ↦ rfl)
    (associator_naturality := fun _ _ _ ↦ hom_ext fun _ _ _ ⟨_, _, ⟨_, _, _⟩⟩ ↦ rfl)
    (leftUnitor_naturality := fun _ ↦ hom_ext fun _ _ _ ⟨_, _, ⟨⟨h⟩⟩⟩ ↦ by cases h; rfl)
    (rightUnitor_naturality := fun _ ↦ hom_ext fun _ _ _ ⟨_, ⟨⟨h⟩⟩, _⟩ ↦ by cases h; rfl)
    (pentagon := fun _ _ _ _ ↦ hom_ext fun _ _ _ ⟨_, _, ⟨_, _, ⟨_, _, _⟩⟩⟩ ↦ rfl)
    (triangle := fun _ _ ↦ hom_ext fun _ _ _ ⟨_, _, ⟨_, ⟨⟨h⟩⟩, _⟩⟩ ↦ by cases h; rfl)

end MonoidalStructure

end LaxConvProf

end Papers.arxiv_2603_16375

end
