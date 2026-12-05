module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Martins-Ferreira, "From Matrices to
   Morphisms II: Examples of Computational Categories in MATLAB and Octave", arXiv:2609.04982,
   https://arxiv.org/abs/2609.04982v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Skeletal
public import Papers.arxiv_2609_04982.MatrixCategories

import Mathlib.Data.Fintype.Card

/-!
# Computational Categories (`Fin(C)`, `Rep(C)`, `Fin(C, V)`, `Rep(C, V)`)

Formalizes the general framework of Section 4 ("Computational Categories") of Nelson
Martins-Ferreira, *From Matrices to Morphisms II: Examples of Computational Categories in MATLAB
and Octave* (`arXiv:2609.04982v1`, lines 524–709):
1. Abstract `Fin(C)` and `Rep(C)` with `Rep(C) ≌ Fin(C)`, the sharp skeletality criterion
   `Skeletal (RepCatObj emb) ↔ SeparatesDimensions emb` (with a counterexample
   `singletonRowsFunctor : ℕ ⥤ RowsObj ℕ`), and computational categories of finite type;
2. Adjoining a distinguished non-finite object `V` via `Fin(C, V)` and `Rep(C, V)`, with
   `Rep(C, V) ≌ Fin(C, V)` and computational categories of type `V`.

## Main declarations

- `Papers.arxiv_2609_04982.RepCatObj`, `Papers.arxiv_2609_04982.FinCatObj`,
  `Papers.arxiv_2609_04982.IsFiniteObj`, `Papers.arxiv_2609_04982.SeparatesDimensions`:
  dimension-indexed representatives and coordinatized finite objects.
- `Papers.arxiv_2609_04982.repToFinEquiv`, `Papers.arxiv_2609_04982.skeletal_repCat_iff`,
  `Papers.arxiv_2609_04982.repToFinIsSkeleton`,
  `Papers.arxiv_2609_04982.IsComputationalOfFiniteType`,
  `Papers.arxiv_2609_04982.equivOfComputationalOfFiniteType`,
  `Papers.arxiv_2609_04982.skeletonEquivOfComputationalOfFiniteType`: equivalences and
  skeleton characterizations for `Fin(C)` and `Rep(C)`.
- `Papers.arxiv_2609_04982.singletonRowsFunctor`,
  `Papers.arxiv_2609_04982.singletonRowsFunctor_faithful`,
  `Papers.arxiv_2609_04982.singletonRowsFunctor_obj_injective`,
  `Papers.arxiv_2609_04982.not_skeletal_repCat_singletonRows`,
  `Papers.arxiv_2609_04982.skeleton_finCat_equiv_repCat_singletonRows_isEmpty`: faithful,
  injective-on-objects embedding `(ℕ, ≤) ⥤ RowsObj ℕ` showing `Rep(C) = Fin(C)/~` requires
  `SeparatesDimensions`.
- `Papers.arxiv_2609_04982.FinWithObj`, `Papers.arxiv_2609_04982.RepWithObj`,
  `Papers.arxiv_2609_04982.repWithEquivFinWith`, `Papers.arxiv_2609_04982.skeletal_repWith_iff`,
  `Papers.arxiv_2609_04982.IsComputationalOfType`,
  `Papers.arxiv_2609_04982.equivOfComputationalOfType`: distinguished non-finite representative
  framework.

## Source correspondence

- `matrix2morphismII.tex`, Section 4 (lines 524–709).

## Formalization notes

- Identifying `Rep(C) = Fin(C)/~` with `{0, 1, 2, ...}` (`matrix2morphismII.tex`, lines 569–594)
  implicitly requires `SeparatesDimensions emb` (`Nonempty (emb n ≅ emb m) → n = m`); see
  `singletonRowsFunctor`, `not_skeletal_repCat_singletonRows`, and
  `skeleton_finCat_equiv_repCat_singletonRows_isEmpty`.
-/

public section

namespace Papers.arxiv_2609_04982

open CategoryTheory

universe u v

/-! ### 1. Abstract `Fin(C)` and `Rep(C)` Framework -/

/-- Objects of `Rep(C)` for `emb : ℕ → C`: natural numbers representing `emb n`. -/
@[ext]
structure RepCatObj {C : Type u} (emb : ℕ → C) : Type where
  /-- Dimension representing `emb dim`. -/
  dim : ℕ

namespace RepCatObj
/-- Construct the object of `Rep(C)` corresponding to `n : ℕ`. -/
abbrev of {C : Type u} {emb : ℕ → C} (n : ℕ) : RepCatObj emb := ⟨n⟩
@[simp] theorem of_dim {C : Type u} {emb : ℕ → C} (n : ℕ) : (of (emb := emb) n).dim = n := rfl
@[simp] theorem of_eta {C : Type u} {emb : ℕ → C} (a : RepCatObj emb) : of a.dim = a := rfl
end RepCatObj

section AbstractFinRep
variable {C : Type u} [Category.{v} C]

/-- An object `X : C` is finite relative to `emb : ℕ → C` if `emb n ≅ X` for some `n : ℕ`. -/
@[expose] def IsFiniteObj (emb : ℕ → C) (X : C) : Prop := ∃ n : ℕ, Nonempty (emb n ≅ X)

/-- `emb : ℕ → C` separates dimensions if distinct natural numbers map to non-isomorphic objects.
This is the exact condition making `dim(X)` well-defined and `Rep(C)` skeletal. -/
@[expose] def SeparatesDimensions (emb : ℕ → C) : Prop :=
  ∀ ⦃n m : ℕ⦄, Nonempty (emb n ≅ emb m) → n = m

theorem IsFiniteObj.dim_unique {emb : ℕ → C} (hsep : SeparatesDimensions emb) {X : C} {n m : ℕ}
    (θ : emb n ≅ X) (φ : emb m ≅ X) : n = m := hsep ⟨θ ≪≫ φ.symm⟩

/-- Objects of `Fin(C)` for `emb : ℕ → C`: triples `(X, n, θ)` with `θ : emb n ≅ X`. -/
structure FinCatObj (emb : ℕ → C) : Type (max u v) where
  /-- Underlying object of `C`. -/
  X : C
  /-- Dimension index `n : ℕ`. -/
  n : ℕ
  /-- Chosen coordinatization `emb n ≅ X`. -/
  θ : emb n ≅ X

namespace FinCatObj
/-- Canonical coordinatized representative `(emb n, n, Iso.refl (emb n))`. -/
abbrev ofRep (emb : ℕ → C) (n : ℕ) : FinCatObj emb := ⟨emb n, n, Iso.refl (emb n)⟩

instance instCategory (emb : ℕ → C) : Category.{v, max u v} (FinCatObj emb) where
  Hom A B := A.X ⟶ B.X
  id A := 𝟙 A.X
  comp f g := f ≫ g

/-- Forgetful functor `Fin(C) ⥤ C` discarding the chosen coordinatization. -/
@[expose] def forget (emb : ℕ → C) : FinCatObj emb ⥤ C where
  obj A := A.X
  map f := f
end FinCatObj

instance RepCatObj.instCategory (emb : ℕ → C) : Category.{v, 0} (RepCatObj emb) where
  Hom a b := emb a.dim ⟶ emb b.dim
  id a := 𝟙 (emb a.dim)
  comp f g := f ≫ g

/-- Inclusion functor `Rep(C) ⥤ Fin(C)` sending `n` to `(emb n, n, Iso.refl (emb n))`. -/
@[expose] def repToFinFunctor (emb : ℕ → C) : RepCatObj emb ⥤ FinCatObj emb where
  obj a := FinCatObj.ofRep emb a.dim
  map f := f

/-- Coordinatization functor `Fin(C) ⥤ Rep(C)` sending `f : (X, n, θ) ⟶ (Y, m, φ)` to
`θ.hom ≫ f ≫ φ.inv : emb n ⟶ emb m`. -/
@[expose] def finToRepFunctor (emb : ℕ → C) : FinCatObj emb ⥤ RepCatObj emb where
  obj A := RepCatObj.of A.n
  map {A B} f := (A.θ.hom ≫ (f : A.X ⟶ B.X) ≫ B.θ.inv : emb A.n ⟶ emb B.n)
  map_id A := by
    change (A.θ.hom ≫ 𝟙 A.X ≫ A.θ.inv : emb A.n ⟶ emb A.n) = 𝟙 (emb A.n)
    rw [Category.id_comp, A.θ.hom_inv_id]
  map_comp {A B D} f g := by
    change (A.θ.hom ≫ ((f : A.X ⟶ B.X) ≫ (g : B.X ⟶ D.X)) ≫ D.θ.inv : emb A.n ⟶ emb D.n) =
      (A.θ.hom ≫ (f : A.X ⟶ B.X) ≫ B.θ.inv) ≫ (B.θ.hom ≫ (g : B.X ⟶ D.X) ≫ D.θ.inv)
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Strict composite identity `repToFinFunctor emb ⋙ finToRepFunctor emb = 𝟭 (RepCatObj emb)`. -/
theorem repToFin_comp_finToRep (emb : ℕ → C) :
    repToFinFunctor emb ⋙ finToRepFunctor emb = 𝟭 (RepCatObj emb) :=
  Functor.hext (fun _ => rfl) fun a b f => heq_of_eq (by
    change (𝟙 (emb a.dim) ≫ (f : emb a.dim ⟶ emb b.dim) ≫ 𝟙 (emb b.dim) : emb a.dim ⟶ emb b.dim) = f
    rw [Category.id_comp, Category.comp_id])

/-- Natural isomorphism `finToRepFunctor emb ⋙ repToFinFunctor emb ≅ 𝟭 (FinCatObj emb)`. -/
def finToRep_comp_repToFin_iso (emb : ℕ → C) :
    finToRepFunctor emb ⋙ repToFinFunctor emb ≅ 𝟭 (FinCatObj emb) :=
  NatIso.ofComponents
    (fun A => ⟨(A.θ.hom : (FinCatObj.ofRep emb A.n).X ⟶ A.X),
      (A.θ.inv : A.X ⟶ (FinCatObj.ofRep emb A.n).X), A.θ.hom_inv_id, A.θ.inv_hom_id⟩)
    fun {A B} f => by
      change (A.θ.hom ≫ (f : A.X ⟶ B.X) ≫ B.θ.inv) ≫ B.θ.hom = A.θ.hom ≫ (f : A.X ⟶ B.X)
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Equivalence of categories `Rep(C) ≌ Fin(C)`. -/
def repToFinEquiv (emb : ℕ → C) : RepCatObj emb ≌ FinCatObj emb :=
  CategoryTheory.Equivalence.mk (repToFinFunctor emb) (finToRepFunctor emb)
    (eqToIso (repToFin_comp_finToRep emb)).symm (finToRep_comp_repToFin_iso emb)

/-- `Rep(C)` is skeletal if and only if `emb` separates dimensions. -/
theorem skeletal_repCat_iff (emb : ℕ → C) :
    Skeletal (RepCatObj emb) ↔ SeparatesDimensions emb :=
  ⟨fun hskel _ _ ⟨e⟩ =>
      congrArg RepCatObj.dim (hskel ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩),
   fun hsep _ _ ⟨e⟩ =>
      RepCatObj.ext (hsep ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩)⟩

/-- When `emb` separates dimensions, `Rep(C)` is a skeleton of `Fin(C)`. -/
theorem repToFinIsSkeleton {emb : ℕ → C} (hsep : SeparatesDimensions emb) :
    IsSkeletonOf (FinCatObj emb) (RepCatObj emb) (repToFinFunctor emb) :=
  ⟨(skeletal_repCat_iff emb).mpr hsep, (repToFinEquiv emb).isEquivalence_functor⟩

/-- Canonical embedding functor `Rep(C) ⥤ C` sending `n` to `emb n`. -/
@[expose] def repToC (emb : ℕ → C) : RepCatObj emb ⥤ C :=
  repToFinFunctor emb ⋙ FinCatObj.forget emb

/-- `C` is computational of finite type relative to `emb` (`matrix2morphismII.tex`, lines 663–669).
-/
@[expose] def IsComputationalOfFiniteType (emb : ℕ → C) : Prop :=
  SeparatesDimensions emb ∧ ∀ X : C, IsFiniteObj emb X

/-- If `C` is computational of finite type relative to `emb`, then `Rep(C)` is a skeleton of `C`. -/
theorem isSkeletonOf_of_isComputationalOfFiniteType {emb : ℕ → C}
    (h : IsComputationalOfFiniteType emb) :
    IsSkeletonOf C (RepCatObj emb) (repToC emb) where
  skel := (skeletal_repCat_iff emb).mpr h.1
  eqv :=
    { faithful := { map_injective := fun hfg => hfg }
      full := { map_surjective := fun f => ⟨f, rfl⟩ }
      essSurj :=
        { mem_essImage := fun X => by obtain ⟨n, ⟨θ⟩⟩ := h.2 X; exact ⟨RepCatObj.of n, ⟨θ⟩⟩ } }

/-- Equivalence `Rep(C) ≌ C` when `C` is computational of finite type relative to `emb`. -/
noncomputable def equivOfComputationalOfFiniteType {emb : ℕ → C}
    (h : IsComputationalOfFiniteType emb) : RepCatObj emb ≌ C :=
  @Functor.asEquivalence _ _ _ _ (repToC emb) (isSkeletonOf_of_isComputationalOfFiniteType h).eqv

/-- Equivalence `Skeleton C ≌ Rep(C)` when `C` is computational of finite type relative to `emb`. -/
noncomputable def skeletonEquivOfComputationalOfFiniteType {emb : ℕ → C}
    (h : IsComputationalOfFiniteType emb) : Skeleton C ≌ RepCatObj emb :=
  (fromSkeleton C).asEquivalence.trans (equivOfComputationalOfFiniteType h).symm

/-- Unconditional non-degenerate witness: `Idx` is computational of finite type relative to
`Idx.mk : ℕ → Idx`. -/
theorem isComputationalOfFiniteType_idx : IsComputationalOfFiniteType Idx.mk := by
  refine ⟨fun n m ⟨e⟩ => ?_, fun X => ⟨X.len, ⟨Iso.refl X⟩⟩⟩
  have hcard := Fintype.card_congr
    (⟨Idx.toFun e.hom, Idx.toFun e.inv,
      fun i => congrFun (congrArg Idx.toFun e.hom_inv_id) i,
      fun j => congrFun (congrArg Idx.toFun e.inv_hom_id) j⟩ : Fin n ≃ Fin m)
  simpa only [Fintype.card_fin] using hcard

end AbstractFinRep

/-! #### Counterexample: `Rep(C) = Fin(C)/~` Requires Dimension Separation -/

/-- Canonical `1 × 1` matrix `[n]` in `RowsObj ℕ`, representing the singleton `{n}`. -/
@[expose] def singletonRow (n : ℕ) : RowsObj ℕ where
  m := 1
  k := 1
  A := Matrix.of fun _ _ => n
  hLex _ _ hij := absurd hij (by omega)

/-- Faithful, injective-on-objects embedding functor `(ℕ, ≤) ⥤ RowsObj ℕ` sending `n` to the
`1 × 1` row matrix `[n]` and `n ≤ m` to the unique bijection `Fin 1 → Fin 1`. -/
@[expose] def singletonRowsFunctor : ℕ ⥤ RowsObj ℕ where
  obj := singletonRow
  map _ := id
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `singletonRowsFunctor : (ℕ, ≤) ⥤ RowsObj ℕ` is faithful. -/
theorem singletonRowsFunctor_faithful : singletonRowsFunctor.Faithful where
  map_injective {_ _ _ _} _ := Subsingleton.elim _ _

/-- `singletonRowsFunctor` is injective on objects (`[n] = [m] → n = m`). -/
theorem singletonRowsFunctor_obj_injective : Function.Injective singletonRowsFunctor.obj := by
  intro n m h
  let head : RowsObj ℕ → ℕ :=
    fun X => if hk : 0 < X.m ∧ 0 < X.k then X.A ⟨0, hk.1⟩ ⟨0, hk.2⟩ else 0
  simpa [head, singletonRowsFunctor, singletonRow] using congrArg head h

theorem not_separatesDimensions_singletonRows :
    ¬ SeparatesDimensions singletonRowsFunctor.obj :=
  fun hsep => Nat.zero_ne_one (hsep (n := 0) (m := 1) ⟨⟨id, id, rfl, rfl⟩⟩)

/-- Counterexample (`matrix2morphismII.tex`, lines 529, 576–594): even for a faithful,
injective-on-objects functor `(ℕ, ≤) ⥤ RowsObj ℕ`, `Rep(C)` fails skeletality without
`SeparatesDimensions`. -/
theorem not_skeletal_repCat_singletonRows : ¬ Skeletal (RepCatObj singletonRowsFunctor.obj) :=
  (skeletal_repCat_iff singletonRowsFunctor.obj).not.mpr not_separatesDimensions_singletonRows

/-- Every object of `Fin(RowsObj ℕ)` relative to `singletonRowsFunctor` is isomorphic to
`singletonRowsFunctor.obj 0`, so `Skeleton (Fin(C))` has a single object. -/
theorem subsingleton_skeleton_finCat_singletonRows :
    Subsingleton (Skeleton (FinCatObj singletonRowsFunctor.obj)) :=
  ⟨fun x y => Quotient.inductionOn₂ x y fun A B => Quotient.sound <|
    let e0 : singletonRow A.n ≅ singletonRow B.n := ⟨id, id, rfl, rfl⟩
    let e : A.X ≅ B.X := A.θ.symm ≪≫ e0 ≪≫ B.θ
    ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩⟩

/-- Consequently, `Skeleton (FinCatObj singletonRowsFunctor.obj)` is not in bijection with
`RepCatObj singletonRowsFunctor.obj`. -/
theorem skeleton_finCat_equiv_repCat_singletonRows_isEmpty :
    IsEmpty (Skeleton (FinCatObj singletonRowsFunctor.obj) ≃
      RepCatObj singletonRowsFunctor.obj) :=
  ⟨fun e =>
    have : Subsingleton (Skeleton (FinCatObj singletonRowsFunctor.obj)) :=
      subsingleton_skeleton_finCat_singletonRows
    Nat.zero_ne_one (congrArg RepCatObj.dim (e.symm.injective (Subsingleton.elim _ _)))⟩

/-! ### 2. Distinguished Non-Finite Representative: `Fin(C, V)` and `Rep(C, V)` -/

section AbstractFinRepWithV
variable {C : Type u} [Category.{v} C]

/-- Objects of `Fin(C, V)` (`matrix2morphismII.tex`, lines 609–622): either coordinatized finite
objects `(X, n, θ)` or non-finite objects `(U, φ)` equipped with `φ : U ≅ V`. -/
inductive FinWithObj (emb : ℕ → C) (V : C) (hV : ∀ n, IsEmpty (emb n ≅ V)) : Type (max u v)
  | fin (X : C) (n : ℕ) (θ : emb n ≅ X)
  | inf (U : C) (φ : U ≅ V)

namespace FinWithObj
variable {emb : ℕ → C} {V : C} {hV : ∀ n, IsEmpty (emb n ≅ V)}

/-- Underlying object of `C` for an object of `Fin(C, V)`. -/
abbrev carrier : FinWithObj emb V hV → C
  | .fin X _ _ => X
  | .inf U _ => U

/-- Predicate expressing `dim(A) = NaN` (non-finite object in `Fin(C, V)`). -/
abbrev isInf : FinWithObj emb V hV → Prop
  | .fin _ _ _ => False
  | .inf _ _ => True

/-- Morphisms in `Fin(C, V)`: morphisms in `C` that are isomorphisms when the domain is non-finite.
-/
abbrev Hom (A B : FinWithObj emb V hV) : Type v :=
  { f : A.carrier ⟶ B.carrier // A.isInf → IsIso f }

/-- No morphism exists from a non-finite object to a finite object in `Fin(C, V)`. -/
theorem not_hom_inf_fin {U Y : C} {m : ℕ} (φ : U ≅ V) (ψ : emb m ≅ Y)
    (f : Hom (.inf (emb := emb) (hV := hV) U φ) (.fin (hV := hV) Y m ψ)) : False :=
  (hV m).false (ψ ≪≫ (@asIso _ _ _ _ f.val (f.property trivial)).symm ≪≫ φ)

instance instCategory : Category.{v, max u v} (FinWithObj emb V hV) where
  Hom := Hom
  id A := ⟨𝟙 A.carrier, fun _ => inferInstance⟩
  comp {A B _} f g := ⟨f.val ≫ g.val, fun hA => by
    have : IsIso f.val := f.property hA
    cases A with
    | fin _ _ _ => exact False.elim hA
    | inf _ φ =>
      cases B with
      | fin _ _ ψ => exact False.elim (not_hom_inf_fin φ ψ f)
      | inf _ _ => have : IsIso g.val := g.property trivial; exact inferInstance⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)
end FinWithObj

/-- Objects of `Rep(C, V)` (`matrix2morphismII.tex`, lines 634–661): `Option ℕ` where `some n`
represents `emb n` and `none` represents `V`. -/
@[ext]
structure RepWithObj (emb : ℕ → C) (V : C) : Type where
  /-- `some n` for finite representative `emb n`, or `none` for distinguished non-finite `V`. -/
  dim : Option ℕ

namespace RepWithObj
variable {emb : ℕ → C} {V : C}

/-- Finite representative object `n` in `Rep(C, V)`. -/
abbrev fin (n : ℕ) : RepWithObj emb V := ⟨some n⟩
/-- Distinguished non-finite representative object `V` in `Rep(C, V)`. -/
abbrev inf : RepWithObj emb V := ⟨none⟩

/-- Underlying object of `C` represented by an object of `Rep(C, V)`. -/
abbrev target : RepWithObj emb V → C
  | ⟨some n⟩ => emb n
  | ⟨none⟩ => V

/-- Hom-sets of `Rep(C, V)`: `emb n ⟶ emb m`, `emb n ⟶ V`, `PEmpty`, and `V ≅ V`. -/
abbrev Hom : RepWithObj emb V → RepWithObj emb V → Type v
  | ⟨some n⟩, ⟨some m⟩ => emb n ⟶ emb m
  | ⟨some n⟩, ⟨none⟩ => emb n ⟶ V
  | ⟨none⟩, ⟨some _⟩ => PEmpty.{v + 1}
  | ⟨none⟩, ⟨none⟩ => V ≅ V

/-- Identity morphism in `Rep(C, V)`. -/
abbrev idHom : (a : RepWithObj emb V) → Hom a a
  | ⟨some n⟩ => 𝟙 (emb n)
  | ⟨none⟩ => Iso.refl V

/-- Composition of morphisms in `Rep(C, V)`. -/
abbrev compHom : {a b d : RepWithObj emb V} → Hom a b → Hom b d → Hom a d
  | ⟨some _⟩, ⟨some _⟩, ⟨some _⟩, f, g => f ≫ g
  | ⟨some _⟩, ⟨some _⟩, ⟨none⟩, f, g => f ≫ g
  | ⟨some _⟩, ⟨none⟩, ⟨some _⟩, _, g => PEmpty.elim g
  | ⟨some _⟩, ⟨none⟩, ⟨none⟩, f, g => f ≫ g.hom
  | ⟨none⟩, ⟨some _⟩, _, f, _ => PEmpty.elim f
  | ⟨none⟩, ⟨none⟩, ⟨some _⟩, _, g => PEmpty.elim g
  | ⟨none⟩, ⟨none⟩, ⟨none⟩, f, g => f ≪≫ g

instance instCategory : Category.{v, 0} (RepWithObj emb V) where
  Hom := Hom
  id := idHom
  comp := compHom
  id_comp {a b} f := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;>
      first | exact Iso.refl_trans f | exact PEmpty.elim f | exact Category.id_comp f
  comp_id {a b} f := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;>
      first | exact Iso.trans_refl f | exact PEmpty.elim f | exact Category.comp_id f
  assoc {a b d e} f g h := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases d with ⟨_ | _⟩ <;>
      rcases e with ⟨_ | _⟩ <;>
      first
      | exact Iso.trans_assoc f g h | exact Category.assoc _ _ _
      | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h

/-- Underlying morphism in `C` associated to a morphism of `Rep(C, V)`. -/
abbrev homToC : {a b : RepWithObj emb V} → (a ⟶ b) → (a.target ⟶ b.target)
  | ⟨some _⟩, ⟨some _⟩, f => f
  | ⟨some _⟩, ⟨none⟩, f => f
  | ⟨none⟩, ⟨some _⟩, f => PEmpty.elim f
  | ⟨none⟩, ⟨none⟩, f => f.hom

theorem homToC_id (a : RepWithObj emb V) : homToC (𝟙 a) = 𝟙 a.target := by
  rcases a with ⟨_ | _⟩ <;> rfl

theorem homToC_comp {a b d : RepWithObj emb V} (f : a ⟶ b) (g : b ⟶ d) :
    homToC (f ≫ g) = homToC f ≫ homToC g := by
  rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases d with ⟨_ | _⟩ <;>
    first | rfl | exact PEmpty.elim f | exact PEmpty.elim g

theorem homToC_injective {a b : RepWithObj emb V} {f g : a ⟶ b} (h : homToC f = homToC g) :
    f = g := by
  rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
  · exact Iso.ext h
  · exact PEmpty.elim f
  · exact h
  · exact h

/-- Equivalence `(RepWithObj.inf ⟶ RepWithObj.inf) ≃ (V ≅ V)`. -/
abbrev homInfEquivIso : (inf (emb := emb) (V := V) ⟶ inf) ≃ (V ≅ V) := Equiv.refl _
/-- Equivalence `(RepWithObj.fin n ⟶ RepWithObj.inf) ≃ (emb n ⟶ V)`. -/
abbrev homFinInfEquiv (n : ℕ) : (fin (emb := emb) (V := V) n ⟶ inf) ≃ (emb n ⟶ V) := Equiv.refl _

/-- Group isomorphism `Aut (RepWithObj.inf) ≃* Aut V`. -/
def autInfMulEquiv : Aut (inf (emb := emb) (V := V)) ≃* Aut V where
  toFun e := Aut.of e.asIso.hom
  invFun e := Aut.of ⟨e.asIso, e.asIso.symm, Iso.self_symm_id e.asIso, Iso.symm_self_id e.asIso⟩
  left_inv _ := by ext; exact Iso.ext rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := rfl
end RepWithObj

/-- `Rep(C, V)` is skeletal if and only if `emb` separates dimensions. -/
theorem skeletal_repWith_iff (emb : ℕ → C) (V : C) :
    Skeletal (RepWithObj emb V) ↔ SeparatesDimensions emb := by
  refine ⟨fun hskel _ _ ⟨e⟩ => Option.some.inj (congrArg RepWithObj.dim
      (hskel ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩)), fun hsep a b ⟨e⟩ => ?_⟩
  rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
  · rfl
  · exact PEmpty.elim e.hom
  · exact PEmpty.elim e.inv
  · exact congrArg (fun k => RepWithObj.mk (some k))
      (hsep ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩)

/-- Canonical inclusion functor `Rep(C, V) ⥤ Fin(C, V)`. -/
@[expose] def repWithToFinWith (emb : ℕ → C) (V : C) (hV : ∀ n, IsEmpty (emb n ≅ V)) :
    RepWithObj emb V ⥤ FinWithObj emb V hV where
  obj a := match a with
    | ⟨some n⟩ => .fin (emb n) n (Iso.refl (emb n))
    | ⟨none⟩ => .inf V (Iso.refl V)
  map {a b} f := match a, b, f with
    | ⟨some _⟩, ⟨some _⟩, f => ⟨f, False.elim⟩
    | ⟨some _⟩, ⟨none⟩, f => ⟨f, False.elim⟩
    | ⟨none⟩, ⟨some _⟩, f => PEmpty.elim f
    | ⟨none⟩, ⟨none⟩, f => ⟨f.hom, fun _ => inferInstance⟩
  map_id a := by rcases a with ⟨_ | _⟩ <;> exact Subtype.ext rfl
  map_comp {a b d} f g := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases d with ⟨_ | _⟩ <;>
      first | exact Subtype.ext rfl | exact PEmpty.elim f | exact PEmpty.elim g

/-- Coordinatization functor `Fin(C, V) ⥤ Rep(C, V)`. -/
@[expose] noncomputable def finWithToRepWith (emb : ℕ → C) (V : C)
    (hV : ∀ n, IsEmpty (emb n ≅ V)) : FinWithObj emb V hV ⥤ RepWithObj emb V where
  obj A := match A with
    | .fin _ n _ => RepWithObj.fin n
    | .inf _ _ => RepWithObj.inf
  map {A B} f := match A, B, f with
    | .fin _ _ θ, .fin _ _ ψ, f => (θ.hom ≫ f.val ≫ ψ.inv : emb _ ⟶ emb _)
    | .fin _ _ θ, .inf _ φ, f => (θ.hom ≫ f.val ≫ φ.hom : emb _ ⟶ V)
    | .inf _ φ, .fin _ _ ψ, f => False.elim (FinWithObj.not_hom_inf_fin φ ψ f)
    | .inf _ φ, .inf _ χ, f => φ.symm ≪≫ @asIso _ _ _ _ f.val (f.property trivial) ≪≫ χ
  map_id A := by
    cases A with
    | fin _ _ θ =>
      change (θ.hom ≫ 𝟙 _ ≫ θ.inv : emb _ ⟶ emb _) = 𝟙 _; rw [Category.id_comp, θ.hom_inv_id]
    | inf _ φ =>
      apply Iso.ext; change φ.inv ≫ 𝟙 _ ≫ φ.hom = 𝟙 V; rw [Category.id_comp, φ.inv_hom_id]
  map_comp {A B D} f g := by
    cases A <;> cases B <;> cases D
    · change _ ≫ (f.val ≫ g.val) ≫ _ = (_ ≫ f.val ≫ _) ≫ _ ≫ g.val ≫ _
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    · change _ ≫ (f.val ≫ g.val) ≫ _ = (_ ≫ f.val ≫ _) ≫ _ ≫ g.val ≫ _
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    · exact False.elim (FinWithObj.not_hom_inf_fin _ _ g)
    · change _ ≫ (f.val ≫ g.val) ≫ _ = (_ ≫ f.val ≫ _) ≫ _ ≫ g.val ≫ _
      simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
    · exact False.elim (FinWithObj.not_hom_inf_fin _ _ f)
    · exact False.elim (FinWithObj.not_hom_inf_fin _ _ f)
    · exact False.elim (FinWithObj.not_hom_inf_fin _ _ g)
    · apply Iso.ext
      change _ ≫ (f.val ≫ g.val) ≫ _ = (_ ≫ f.val ≫ _) ≫ _ ≫ g.val ≫ _
      simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

theorem repWithToFinWith_comp_finWithToRepWith (emb : ℕ → C) (V : C)
    (hV : ∀ n, IsEmpty (emb n ≅ V)) :
    repWithToFinWith emb V hV ⋙ finWithToRepWith emb V hV = 𝟭 (RepWithObj emb V) := by
  refine Functor.hext (fun a => by rcases a with ⟨_ | _⟩ <;> rfl) fun a b f => ?_
  rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
  · exact heq_of_eq (Iso.ext (by change 𝟙 V ≫ f.hom ≫ 𝟙 V = f.hom; simp))
  · exact PEmpty.elim f
  · exact heq_of_eq (by change (𝟙 _ ≫ f ≫ 𝟙 V : emb _ ⟶ V) = f; simp)
  · exact heq_of_eq (by change (𝟙 _ ≫ f ≫ 𝟙 _ : emb _ ⟶ emb _) = f; simp)

/-- Natural isomorphism `finWithToRepWith ⋙ repWithToFinWith ≅ 𝟭 (FinWithObj emb V hV)`. -/
noncomputable def finWithToRepWith_comp_repWithToFinWith_iso (emb : ℕ → C) (V : C)
    (hV : ∀ n, IsEmpty (emb n ≅ V)) :
    finWithToRepWith emb V hV ⋙ repWithToFinWith emb V hV ≅ 𝟭 (FinWithObj emb V hV) :=
  NatIso.ofComponents
    (fun A => match A with
      | .fin _ _ θ => ⟨⟨θ.hom, False.elim⟩, ⟨θ.inv, False.elim⟩,
          Subtype.ext θ.hom_inv_id, Subtype.ext θ.inv_hom_id⟩
      | .inf _ φ => ⟨⟨φ.inv, fun _ => Iso.isIso_inv φ⟩, ⟨φ.hom, fun _ => Iso.isIso_hom φ⟩,
          Subtype.ext φ.inv_hom_id, Subtype.ext φ.hom_inv_id⟩)
    fun {A B} f => by
      cases A with
      | fin _ _ θ =>
        cases B with
        | fin _ _ ψ =>
          apply Subtype.ext; change (θ.hom ≫ f.val ≫ ψ.inv) ≫ ψ.hom = θ.hom ≫ f.val
          rw [Category.assoc, Category.assoc, ψ.inv_hom_id, Category.comp_id]
        | inf _ φ =>
          apply Subtype.ext; change (θ.hom ≫ f.val ≫ φ.hom) ≫ φ.inv = θ.hom ≫ f.val
          rw [Category.assoc, Category.assoc, φ.hom_inv_id, Category.comp_id]
      | inf _ φ =>
        cases B with
        | fin _ _ ψ => exact False.elim (FinWithObj.not_hom_inf_fin φ ψ f)
        | inf _ χ =>
          apply Subtype.ext; change (φ.inv ≫ f.val ≫ χ.hom) ≫ χ.inv = φ.inv ≫ f.val
          rw [Category.assoc, Category.assoc, χ.hom_inv_id, Category.comp_id]

/-- Equivalence of categories `Rep(C, V) ≌ Fin(C, V)`. -/
noncomputable def repWithEquivFinWith (emb : ℕ → C) (V : C) (hV : ∀ n, IsEmpty (emb n ≅ V)) :
    RepWithObj emb V ≌ FinWithObj emb V hV :=
  CategoryTheory.Equivalence.mk (repWithToFinWith emb V hV) (finWithToRepWith emb V hV)
    (eqToIso (repWithToFinWith_comp_finWithToRepWith emb V hV)).symm
    (finWithToRepWith_comp_repWithToFinWith_iso emb V hV)

/-- When `emb` separates dimensions, `Rep(C, V)` is a skeleton of `Fin(C, V)`. -/
theorem repWithIsSkeletonOfFinWith {emb : ℕ → C} {V : C} (hV : ∀ n, IsEmpty (emb n ≅ V))
    (hsep : SeparatesDimensions emb) :
    IsSkeletonOf (FinWithObj emb V hV) (RepWithObj emb V) (repWithToFinWith emb V hV) :=
  ⟨(skeletal_repWith_iff emb V).mpr hsep, (repWithEquivFinWith emb V hV).isEquivalence_functor⟩

/-- Canonical faithful functor `Rep(C, V) ⥤ C` sending `some n ↦ emb n` and `none ↦ V`. -/
@[expose] def repWithToC (emb : ℕ → C) (V : C) : RepWithObj emb V ⥤ C where
  obj a := a.target
  map f := RepWithObj.homToC f
  map_id a := RepWithObj.homToC_id a
  map_comp f g := RepWithObj.homToC_comp f g

/-- `C` is computational of type `V` relative to `emb` (`matrix2morphismII.tex`, lines 670–676). -/
@[expose] def IsComputationalOfType (emb : ℕ → C) (V : C) : Prop :=
  SeparatesDimensions emb ∧ (∀ n : ℕ, IsEmpty (emb n ≅ V)) ∧
    (∀ X : C, IsFiniteObj emb X ∨ Nonempty (X ≅ V)) ∧
    (∀ (X Y : C) (f : X ⟶ Y), Nonempty (X ≅ V) → IsIso f)

/-- If `C` is computational of type `V`, then `Rep(C, V)` is a skeleton of `C`. -/
theorem isSkeletonOf_of_isComputationalOfType {emb : ℕ → C} {V : C}
    (h : IsComputationalOfType emb V) :
    IsSkeletonOf C (RepWithObj emb V) (repWithToC emb V) where
  skel := (skeletal_repWith_iff emb V).mpr h.1
  eqv :=
    { faithful := { map_injective := fun hfg => RepWithObj.homToC_injective hfg }
      full :=
        { map_surjective := fun {a b} f => by
            rcases a with ⟨_ | n⟩ <;> rcases b with ⟨_ | m⟩
            · exact ⟨@asIso _ _ _ _ f (h.2.2.2 V V f ⟨Iso.refl V⟩), rfl⟩
            · exact False.elim
                ((h.2.1 m).false (@asIso _ _ _ _ f (h.2.2.2 V (emb m) f ⟨Iso.refl V⟩)).symm)
            · exact ⟨f, rfl⟩
            · exact ⟨f, rfl⟩ }
      essSurj :=
        { mem_essImage := fun X => by
            rcases h.2.2.1 X with ⟨n, ⟨θ⟩⟩ | hφ
            · exact ⟨RepWithObj.fin n, ⟨θ⟩⟩
            · obtain ⟨φ⟩ := hφ; exact ⟨RepWithObj.inf, ⟨φ.symm⟩⟩ } }

/-- Equivalence `Rep(C, V) ≌ C` when `C` is computational of type `V`. -/
noncomputable def equivOfComputationalOfType {emb : ℕ → C} {V : C}
    (h : IsComputationalOfType emb V) : RepWithObj emb V ≌ C :=
  @Functor.asEquivalence _ _ _ _ (repWithToC emb V) (isSkeletonOf_of_isComputationalOfType h).eqv

/-- `Fin(C, V)` itself is computational of type `V` whenever `emb` separates dimensions. -/
theorem isComputationalOfType_finWith {emb : ℕ → C} {V : C}
    (hV : ∀ n, IsEmpty (emb n ≅ V)) (hsep : SeparatesDimensions emb) :
    IsComputationalOfType
      (fun n : ℕ => FinWithObj.fin (emb := emb) (V := V) (hV := hV) (emb n) n (Iso.refl (emb n)))
      (FinWithObj.inf (emb := emb) (V := V) (hV := hV) V (Iso.refl V)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n m ⟨e⟩
    exact hsep ⟨⟨e.hom.val, e.inv.val, congrArg Subtype.val e.hom_inv_id,
      congrArg Subtype.val e.inv_hom_id⟩⟩
  · intro n
    exact ⟨fun e => FinWithObj.not_hom_inf_fin (Iso.refl V) (Iso.refl (emb n)) e.inv⟩
  · intro X
    cases X with
    | fin X n θ =>
      exact Or.inl ⟨n, ⟨⟨⟨θ.hom, False.elim⟩, ⟨θ.inv, False.elim⟩,
        Subtype.ext θ.hom_inv_id, Subtype.ext θ.inv_hom_id⟩⟩⟩
    | inf U φ =>
      exact Or.inr ⟨⟨⟨φ.hom, fun _ => Iso.isIso_hom φ⟩, ⟨φ.inv, fun _ => Iso.isIso_inv φ⟩,
        Subtype.ext φ.hom_inv_id, Subtype.ext φ.inv_hom_id⟩⟩
  · intro X Y f ⟨e⟩
    cases X with
    | fin _ _ θ =>
      exact False.elim (FinWithObj.not_hom_inf_fin (Iso.refl V) θ e.inv)
    | inf _ _ =>
      cases Y with
      | fin _ _ ψ => exact False.elim (FinWithObj.not_hom_inf_fin _ ψ f)
      | inf _ _ =>
        have : IsIso f.val := f.property trivial
        exact ⟨⟨⟨inv f.val, fun _ => inferInstance⟩,
          Subtype.ext (IsIso.hom_inv_id f.val), Subtype.ext (IsIso.inv_hom_id f.val)⟩⟩

/-- No `Fin n` is isomorphic to `ℕ` in `Type`. -/
theorem finIsoNat_isEmpty (n : ℕ) : IsEmpty ((Fin n : Type) ≅ (ℕ : Type)) := ⟨fun e => by
  have hinj : Function.Injective (fun i : Fin (n + 1) => e.inv i.1) := by
    intro i j hij
    have hi : e.hom (e.inv i.1) = i.1 :=
      congrArg (fun f : (ℕ : Type) ⟶ (ℕ : Type) => f i.1) e.inv_hom_id
    have hj : e.hom (e.inv j.1) = j.1 :=
      congrArg (fun f : (ℕ : Type) ⟶ (ℕ : Type) => f j.1) e.inv_hom_id
    exact Fin.ext (by rw [← hi, ← hj]; exact congrArg e.hom hij)
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hle
  omega⟩

/-- Unconditional non-degenerate witness: `Fin(Type, ℕ)` with `emb n = Fin n` is computational of
type `ℕ`. -/
theorem isComputationalOfType_finWith_nat :
    IsComputationalOfType
      (fun n : ℕ => FinWithObj.fin (emb := Fin) (V := (ℕ : Type)) (hV := finIsoNat_isEmpty)
        (Fin n) n (Iso.refl (Fin n)))
      (FinWithObj.inf (emb := Fin) (V := (ℕ : Type)) (hV := finIsoNat_isEmpty)
        (ℕ : Type) (Iso.refl (ℕ : Type))) :=
  isComputationalOfType_finWith finIsoNat_isEmpty fun n m ⟨e⟩ => by
    have hcard := Fintype.card_congr
      ⟨fun i => e.hom i, fun j => e.inv j,
        fun i => congrArg (fun f : (Fin n : Type) ⟶ (Fin n : Type) => f i) e.hom_inv_id,
        fun j => congrArg (fun f : (Fin m : Type) ⟶ (Fin m : Type) => f j) e.inv_hom_id⟩
    simpa [Fintype.card_fin] using hcard

end AbstractFinRepWithV

end Papers.arxiv_2609_04982
