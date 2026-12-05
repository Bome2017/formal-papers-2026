module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Goncharov, Dirk Hofmann, Pedro Nora,
   Lutz Schröder, Paul Wild, "The Only Distributive Law Over the Powerset Monad Is the One You
   Know", arXiv:2602.13144, https://arxiv.org/abs/2602.13144. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Rel
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Limits.WeakLimits.WeakPullbacks
public import Mathlib.CategoryTheory.Monad.Kleisli
public import Mathlib.CategoryTheory.Monad.Types
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Set.Functor
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Data.Finset.Image
import Mathlib.Data.Set.Lattice.Image

/-!
# Core Definitions for Distributive Laws over the Powerset Monad

This module establishes the categorical framework, relation calculus, Barr construction,
weak-pullback and inverse-image preservation, elementwise boundedness, and concrete functor
and monad carriers used throughout the formalization of Goncharov–Hofmann–Nora–Schröder–Wild,
*"The Only Distributive Law Over the Powerset Monad Is the One You Know"* (`arXiv:2602.13144`).

## Main definitions

* `typeHom_ext`, `RelCat`, `graphFunctor`: morphism extensionality in `Type u`, the category of
  sets and relations, and the graph functor `Type u ⥤ RelCat.{u}`.
* `RelExtension`, `RelExtension.IsLocallyMonotone`: relational extensions of endofunctors on
  `Type u` and local monotonicity.
* `KleisliLaw`: Kleisli distributive laws `F T ⟶ T F` of an endofunctor over a monad.
* `powersetFunctor`, `powersetMonad`, `relExtensionEquivKleisliLaw`: the powerset monad and
  the bijection between relational extensions and Kleisli distributive laws over it.
* `barrRel`, `barrExtension`: the Barr extension construction and its functoriality
  characterization via weak pullback preservation.
* `PreservesWeakPullbacks`, `PreservesInverseImages`: preservation of weak pullbacks and
  inverse images for set functors.
* `IsElementwiseKBounded`, `IsElementwiseBounded`: elementwise boundedness (Section 3).
* Concrete functors and monads from Examples 2.1–2.6, 3.7–3.9, and 4.2, together with
  `IsPositiveMonoid` and `IsRefinableMonoid` for Corollary 3.14.
-/

public section

universe u v

open CategoryTheory CategoryTheory.Limits ConcreteCategory
open scoped SetRel

namespace Papers.arxiv_2602_13144

/-- Extensionality helper for morphisms in `Type u`. -/
lemma typeHom_ext {X Y : Type u} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g :=
  ConcreteCategory.ext (TypeCat.Fun.ext (funext h))

/-! ### Category of Sets and Relations -/

/-- The category of sets (types in universe `u`) and binary relations (`SetRel`). -/
structure RelCat : Type (u + 1) where
  /-- Underlying type of an object of `RelCat`. -/
  as : Type u

namespace RelCat

/-- Package a type as an object of `RelCat`. -/
abbrev of (X : Type u) : RelCat.{u} := ⟨X⟩

@[simp]
lemma of_as (X : RelCat.{u}) : of X.as = X := rfl

@[simp]
lemma as_of (X : Type u) : (of X).as = X := rfl

instance instCategory : Category.{u} RelCat.{u} where
  Hom X Y := SetRel X.as Y.as
  id _ := SetRel.id
  comp r s := r ○ s
  id_comp r := SetRel.id_comp r
  comp_id r := SetRel.comp_id r
  assoc r s t := SetRel.comp_assoc r s t

@[simp]
lemma id_eq (X : RelCat.{u}) : (𝟙 X : SetRel X.as X.as) = SetRel.id := rfl

@[simp]
lemma comp_eq {X Y Z : RelCat.{u}} (r : X ⟶ Y) (s : Y ⟶ Z) :
    (r ≫ s : SetRel X.as Z.as) = r ○ s := rfl

end RelCat

/-- The graph functor `Set ⥤ Rel` sending a function to its graph relation. -/
@[expose]
def graphFunctor : Type u ⥤ RelCat.{u} where
  obj X := RelCat.of X
  map f := Function.graph f
  map_id _ := Function.graph_id
  map_comp f g := Function.graph_comp g f

@[simp]
lemma graphFunctor_obj (X : Type u) : (graphFunctor.obj X).as = X := rfl

@[simp]
lemma graphFunctor_map {X Y : Type u} (f : X ⟶ Y) :
    (graphFunctor.map f : SetRel X Y) = Function.graph f := rfl

/-! ### Helper Calculus for Graphs and Converses -/

/-- The diagonal is contained in `f ○ f°`. -/
lemma id_subset_graph_comp_inv {X Y : Type u} (f : X → Y) :
    SetRel.id ⊆ Function.graph f ○ (Function.graph f).inv := by
  rintro ⟨x, x'⟩ hx
  rw [SetRel.mem_id] at hx
  subst hx
  exact ⟨f x, rfl, rfl⟩

/-- `f° ○ f` is contained in the diagonal. -/
lemma inv_comp_graph_subset_id {X Y : Type u} (f : X → Y) :
    (Function.graph f).inv ○ Function.graph f ⊆ SetRel.id := by
  rintro ⟨y, y'⟩ ⟨x, hxy, hxy'⟩
  rw [SetRel.mem_inv, Function.mem_graph] at hxy
  rw [Function.mem_graph] at hxy'
  rw [SetRel.mem_id]
  exact hxy.symm.trans hxy'

/-- For an injective map `i`, `i ○ i° = id`. -/
lemma graph_comp_inv_eq_id_of_injective {X Y : Type u} {i : X → Y}
    (hi : Function.Injective i) :
    Function.graph i ○ (Function.graph i).inv = SetRel.id := by
  apply Set.Subset.antisymm _ (id_subset_graph_comp_inv i)
  rintro ⟨x, x'⟩ ⟨y, hxy, hxy'⟩
  rw [Function.mem_graph] at hxy
  rw [SetRel.mem_inv, Function.mem_graph] at hxy'
  rw [SetRel.mem_id]
  exact hi (hxy.trans hxy'.symm)

/-- For a surjective map `e`, `e° ○ e = id`. -/
lemma inv_comp_graph_eq_id_of_surjective {X Y : Type u} {e : X → Y}
    (he : Function.Surjective e) :
    (Function.graph e).inv ○ Function.graph e = SetRel.id := by
  apply Set.Subset.antisymm (inv_comp_graph_subset_id e)
  rintro ⟨y, y'⟩ hy
  rw [SetRel.mem_id] at hy
  subst hy
  obtain ⟨x, rfl⟩ := he y
  exact ⟨x, rfl, rfl⟩

/-- Canonical span factorization `r = π₁° ○ π₂` of a binary relation `r`. -/
lemma canonical_factorization {X Y : Type u} (r : SetRel X Y) :
    r = (Function.graph (fun p : r ↦ p.1.1)).inv ○ Function.graph (fun p : r ↦ p.1.2) := by
  ext ⟨x, y⟩
  constructor
  · intro hxy
    exact ⟨⟨(x, y), hxy⟩, rfl, rfl⟩
  · rintro ⟨⟨⟨x', y'⟩, h⟩, hx, hy⟩
    rw [SetRel.mem_inv, Function.mem_graph] at hx
    rw [Function.mem_graph] at hy
    dsimp at hx hy
    rwa [← hx, ← hy]

/-- Codiagonal morphism `∇_X : X ⊕ X ⟶ X` in `Type u`. -/
@[expose]
def codiag (X : Type u) : (X ⊕ X) ⟶ X := ↾Sum.elim id id

/-- First coproduct injection `ρ₁ : X ⟶ X ⊕ X` in `Type u`. -/
@[expose]
def inlHom (X : Type u) : X ⟶ (X ⊕ X) := ↾Sum.inl

/-- Second coproduct injection `ρ₂ : X ⟶ X ⊕ X` in `Type u`. -/
@[expose]
def inrHom (X : Type u) : X ⟶ (X ⊕ X) := ↾Sum.inr

@[simp]
lemma codiag_inl (X : Type u) (x : X) : codiag X (Sum.inl x) = x := rfl

@[simp]
lemma codiag_inr (X : Type u) (x : X) : codiag X (Sum.inr x) = x := rfl

@[simp]
lemma inlHom_apply (X : Type u) (x : X) : inlHom X x = Sum.inl x := rfl

@[simp]
lemma inrHom_apply (X : Type u) (x : X) : inrHom X x = Sum.inr x := rfl

@[simp]
lemma inlHom_comp_codiag (X : Type u) : inlHom X ≫ codiag X = 𝟙 X :=
  typeHom_ext fun _ ↦ rfl

/-- The codiagonal `∇_X : X ⊕ X → X` is surjective. -/
lemma codiag_surjective (X : Type u) : Function.Surjective (codiag X) :=
  fun x ↦ ⟨Sum.inl x, rfl⟩

/-- The first injection `ρ₁ : X → X ⊕ X` is injective. -/
lemma inlHom_injective (X : Type u) : Function.Injective (inlHom X) :=
  Sum.inl_injective

/-! ### Relational Extensions and Kleisli Distributive Laws -/

/-- An extension of a set endofunctor `F : Type u ⥤ Type u` to the category of sets and relations
`RelCat.{u}`. -/
@[ext]
structure RelExtension (F : Type u ⥤ Type u) where
  /-- Action on relations. -/
  mapRel : ∀ {X Y : Type u}, SetRel X Y → SetRel (F.obj X) (F.obj Y)
  /-- Preservation of relational composition. -/
  mapRel_comp : ∀ {X Y Z : Type u} (r : SetRel X Y) (s : SetRel Y Z),
    mapRel (r ○ s) = mapRel r ○ mapRel s
  /-- Agreement with `F` on graphs of functions. -/
  mapRel_graph : ∀ {X Y : Type u} (f : X ⟶ Y),
    mapRel (Function.graph f) = Function.graph (F.map f)

namespace RelExtension

variable {F : Type u ⥤ Type u}

@[simp]
lemma mapRel_id (E : RelExtension F) (X : Type u) :
    E.mapRel (SetRel.id : SetRel X X) = SetRel.id := by
  have h : (SetRel.id : SetRel X X) = Function.graph (𝟙 X) := rfl
  rw [h, E.mapRel_graph, F.map_id]
  rfl

/-- View a relational extension `E` of `F` as a functor `RelCat.{u} ⥤ RelCat.{u}`. -/
@[expose]
def toRelFunctor (E : RelExtension F) : RelCat.{u} ⥤ RelCat.{u} where
  obj X := RelCat.of (F.obj X.as)
  map r := E.mapRel r
  map_id X := E.mapRel_id X.as
  map_comp r s := E.mapRel_comp r s

/-- The diagram relating `graphFunctor`, `F`, and `E.toRelFunctor` commutes strictly. -/
lemma graphFunctor_comp_toRelFunctor (E : RelExtension F) :
    graphFunctor ⋙ E.toRelFunctor = F ⋙ graphFunctor :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ f ↦ heq_of_eq (E.mapRel_graph f))

/-- Pointwise inclusion order on relational extensions of `F`. -/
instance instPartialOrder : PartialOrder (RelExtension F) where
  le E₁ E₂ := ∀ {X Y : Type u} (r : SetRel X Y), E₁.mapRel r ⊆ E₂.mapRel r
  le_refl _ _ _ _ := Set.Subset.rfl
  le_trans _ _ _ h₁₂ h₂₃ _ _ r := (h₁₂ r).trans (h₂₃ r)
  le_antisymm _ _ h₁₂ h₂₁ := by
    ext X Y r p
    exact ⟨fun hp ↦ h₁₂ r hp, fun hp ↦ h₂₁ r hp⟩

lemma le_iff {E₁ E₂ : RelExtension F} :
    E₁ ≤ E₂ ↔ ∀ {X Y : Type u} (r : SetRel X Y), E₁.mapRel r ⊆ E₂.mapRel r := Iff.rfl

/-- A relational extension is *locally monotone* if it preserves inclusion of relations. -/
@[expose]
def IsLocallyMonotone (E : RelExtension F) : Prop :=
  ∀ {X Y : Type u} {r r' : SetRel X Y}, r ⊆ r' → E.mapRel r ⊆ E.mapRel r'

end RelExtension

/-- A Kleisli distributive law `σ : F T ⟶ T F` of an endofunctor `F : C ⥤ C` over a monad
`T : Monad C`. -/
@[ext]
structure KleisliLaw {C : Type u} [Category.{v} C] (F : C ⥤ C) (T : CategoryTheory.Monad C) where
  /-- Underlying natural transformation `T ⋙ F ⟶ F ⋙ T`. -/
  toNatTrans : T.toFunctor ⋙ F ⟶ F ⋙ T.toFunctor
  /-- Compatibility with the monad unit: `F(η_X) ≫ σ_X = η_{FX}`. -/
  unit : ∀ X : C, F.map (T.η.app X) ≫ toNatTrans.app X = T.η.app (F.obj X)
  /-- Compatibility with the monad multiplication:
  `F(μ_X) ≫ σ_X = σ_{TX} ≫ T(σ_X) ≫ μ_{FX}`. -/
  mul : ∀ X : C,
    F.map (T.μ.app X) ≫ toNatTrans.app X =
      toNatTrans.app (T.obj X) ≫ T.map (toNatTrans.app X) ≫ T.μ.app (F.obj X)

/-- Every Kleisli distributive law `σ : F T ⟶ T F` induces a lifting of `F` to `Kleisli T`. -/
@[expose]
def KleisliLaw.liftKleisli {C : Type u} [Category.{v} C] {F : C ⥤ C}
    {T : CategoryTheory.Monad C} (σ : KleisliLaw F T) :
    Kleisli T ⥤ Kleisli T where
  obj X := Kleisli.mk T (F.obj X.of)
  map f := ⟨F.map f.of ≫ σ.toNatTrans.app _⟩
  map_id X := by
    apply Kleisli.hom_ext
    exact σ.unit X.of
  map_comp {X Y Z} f g := by
    apply Kleisli.hom_ext
    change F.map (f.of ≫ T.map g.of ≫ T.μ.app Z.of) ≫ σ.toNatTrans.app Z.of =
      (F.map f.of ≫ σ.toNatTrans.app Y.of) ≫
        T.map (F.map g.of ≫ σ.toNatTrans.app Z.of) ≫ T.μ.app (F.obj Z.of)
    rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, σ.mul Z.of,
      T.map_comp, Category.assoc, Category.assoc]
    congr 1
    rw [← Category.assoc (F.map (T.map g.of)), ← Category.assoc (σ.toNatTrans.app Y.of)]
    congr 1
    exact σ.toNatTrans.naturality g.of

/-! ### Powerset Monad and Equivalence with `RelCat` -/

/-- The powerset endofunctor `𝒫 : Type u ⥤ Type u`. -/
@[expose]
def powersetFunctor : Type u ⥤ Type u where
  obj X := Set X
  map f := ↾(Set.image f)
  map_id _ := typeHom_ext fun _ ↦ Set.image_id _
  map_comp f g := typeHom_ext fun _ ↦ Set.image_comp g f _

/-- The powerset monad `P = (Set, η, μ)` on `Type u`. -/
@[expose]
def powersetMonad : CategoryTheory.Monad (Type u) where
  toFunctor := powersetFunctor
  η :=
    { app X := ↾fun x : X ↦ ({x} : Set X)
      naturality _ _ _ := typeHom_ext fun _ ↦ Set.image_singleton.symm }
  μ :=
    { app X := ↾(Set.sUnion : Set (Set X) → Set X)
      naturality _ _ _ := typeHom_ext fun _ ↦ Set.image_sUnion.symm }
  assoc _ := typeHom_ext fun (T : Set (Set (Set _))) ↦ Set.ext fun x ↦ by
    change x ∈ ⋃₀ (Set.sUnion '' T) ↔ x ∈ ⋃₀ (⋃₀ T)
    simp only [Set.mem_sUnion, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨S, hS, rfl⟩, A, hA, hx⟩
      exact ⟨A, ⟨S, hS, hA⟩, hx⟩
    · rintro ⟨A, ⟨S, hS, hA⟩, hx⟩
      exact ⟨⋃₀ S, ⟨S, hS, rfl⟩, A, hA, hx⟩
  left_unit _ := typeHom_ext fun _ ↦ Set.sUnion_singleton _
  right_unit _ := typeHom_ext fun (s : Set _) ↦ Set.ext fun x ↦ by
    change x ∈ ⋃₀ ((fun a ↦ ({a} : Set _)) '' s) ↔ x ∈ s
    simp

/-- The object action of `powersetFunctor` is `Set`. -/
lemma powersetFunctor_obj (X : Type u) : powersetFunctor.obj X = Set X := rfl

/-- The morphism action of `powersetFunctor` is direct image. -/
lemma powersetFunctor_map {X Y : Type u} (f : X ⟶ Y) (s : Set X) :
    powersetFunctor.map f s = f '' s := rfl

/-- The underlying functor of `powersetMonad` is `powersetFunctor`. -/
lemma powersetMonad_toFunctor : powersetMonad.{u}.toFunctor = powersetFunctor.{u} := rfl

/-- The unit of `powersetMonad` sends `x` to `{x}`. -/
lemma powersetMonad_η_apply {X : Type u} (x : X) :
    powersetMonad.η.app X x = ({x} : Set X) := rfl

/-- The multiplication of `powersetMonad` is `Set.sUnion`. -/
lemma powersetMonad_μ_apply {X : Type u} (S : Set (Set X)) :
    powersetMonad.μ.app X S = ⋃₀ S := rfl

/-- The function `r♯ : X → Set Y` corresponding to a relation `r : SetRel X Y`. -/
@[expose]
def relToKleisliFun {X Y : Type u} (r : SetRel X Y) : X → Set Y :=
  fun x ↦ {y | x ~[r] y}

/-- The relation corresponding to a Kleisli map `f : X → Set Y`. -/
@[expose]
def kleisliFunToRel {X Y : Type u} (f : X → Set Y) : SetRel X Y :=
  {p : X × Y | p.2 ∈ f p.1}

@[simp]
lemma mem_relToKleisliFun {X Y : Type u} (r : SetRel X Y) (x : X) (y : Y) :
    y ∈ relToKleisliFun r x ↔ x ~[r] y := Iff.rfl

@[simp]
lemma mem_kleisliFunToRel {X Y : Type u} (f : X → Set Y) (x : X) (y : Y) :
    x ~[kleisliFunToRel f] y ↔ y ∈ f x := Iff.rfl

@[simp]
lemma kleisliFunToRel_relToKleisliFun {X Y : Type u} (r : SetRel X Y) :
    kleisliFunToRel (relToKleisliFun r) = r := rfl

@[simp]
lemma relToKleisliFun_kleisliFunToRel {X Y : Type u} (f : X → Set Y) :
    relToKleisliFun (kleisliFunToRel f) = f := rfl

/-- The reverse membership relation `∋ : Set X ↛ X`. -/
@[expose]
def memRel (X : Type u) : SetRel (Set X) X := {p : Set X × X | p.2 ∈ p.1}

@[simp]
lemma mem_memRel {X : Type u} (A : Set X) (x : X) :
    A ~[memRel X] x ↔ x ∈ A := Iff.rfl

/-- Every relation factors through its Kleisli map and the reverse membership relation `∋`. -/
lemma rel_eq_graph_relToKleisliFun_comp_memRel {X Y : Type u} (r : SetRel X Y) :
    r = Function.graph (relToKleisliFun r) ○ memRel Y := by
  ext ⟨x, y⟩
  simp [SetRel.mem_comp]

/-- Composition of `∋` with a relation computes the relational image. -/
lemma memRel_comp_rel {X Y : Type u} (r : SetRel X Y) :
    memRel X ○ r = Function.graph (fun A : Set X ↦ r.image A) ○ memRel Y := by
  ext ⟨A, y⟩
  simp [SetRel.mem_comp, SetRel.mem_image]

/-- The equivalence (isomorphism on objects) `RelCat.{u} ≌ Kleisli powersetMonad.{u}`. -/
@[expose]
def relCatEquivKleisli : RelCat.{u} ≌ Kleisli powersetMonad.{u} where
  functor :=
    { obj X := Kleisli.mk powersetMonad X.as
      map r := ⟨↾(relToKleisliFun r)⟩
      map_id X := by
        apply Kleisli.hom_ext
        refine typeHom_ext fun x ↦ Set.ext fun y ↦ ?_
        change (x = y) ↔ y ∈ ({x} : Set X.as)
        simp [eq_comm]
      map_comp {X Y Z} r s := by
        apply Kleisli.hom_ext
        let r' : SetRel X.as Y.as := r
        let s' : SetRel Y.as Z.as := s
        refine typeHom_ext fun x ↦ Set.ext fun z ↦ ?_
        change (∃ y : Y.as, (x, y) ∈ r' ∧ (y, z) ∈ s') ↔
          z ∈ ⋃₀ (relToKleisliFun s' '' relToKleisliFun r' x)
        simp }
  inverse :=
    { obj X := RelCat.of X.of
      map f := kleisliFunToRel f.of
      map_id X := by
        change kleisliFunToRel (powersetMonad.η.app X.of) = SetRel.id
        ext ⟨x, y⟩
        change y ∈ ({x} : Set X.of) ↔ x = y
        simp [eq_comm]
      map_comp {X Y Z} f g := by
        let f' : X.of → Set Y.of := f.of
        let g' : Y.of → Set Z.of := g.of
        change kleisliFunToRel (f.of ≫ powersetFunctor.map g.of ≫ powersetMonad.μ.app Z.of) =
          kleisliFunToRel f' ○ kleisliFunToRel g'
        ext ⟨x, z⟩
        change z ∈ ⋃₀ (g' '' f' x) ↔ ∃ y : Y.of, y ∈ f' x ∧ z ∈ g' y
        simp }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun r ↦ by
    let r' : SetRel _ _ := r
    change r' ○ SetRel.id = SetRel.id ○ kleisliFunToRel (relToKleisliFun r')
    simp)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    apply Kleisli.hom_ext
    let f' : _ → Set _ := f.of
    refine typeHom_ext fun x ↦ Set.ext fun y ↦ ?_
    change y ∈ ⋃₀ ((fun z ↦ ({z} : Set _)) '' f' x) ↔ y ∈ ⋃₀ (f' '' ({x} : Set _))
    simp)
  functor_unitIso_comp X := by
    apply Kleisli.hom_ext
    refine typeHom_ext fun x ↦ Set.ext fun y ↦ ?_
    change y ∈ ⋃₀ ((fun z ↦ ({z} : Set X.as)) '' relToKleisliFun SetRel.id x) ↔
      y ∈ ({x} : Set X.as)
    simp [eq_comm]

/-- Construct a relational extension of `F` from a Kleisli distributive law `F 𝒫 ⟶ 𝒫 F`. -/
@[expose]
def relExtensionOfKleisliLaw {F : Type u ⥤ Type u}
    (σ : KleisliLaw F powersetMonad.{u}) : RelExtension F where
  mapRel {X Y} r := kleisliFunToRel (σ.toNatTrans.app Y ∘ F.map (↾(relToKleisliFun r)))
  mapRel_comp {X Y Z} r s := by
    ext ⟨a, c⟩
    let fr : X ⟶ Set Y := ↾(relToKleisliFun r)
    let gs : Set Y ⟶ Set (Set Z) := powersetFunctor.map (↾(relToKleisliFun s))
    let μZ : Set (Set Z) ⟶ Set Z := powersetMonad.μ.app Z
    have hcomp : (↾(relToKleisliFun (r ○ s)) : X ⟶ Set Z) = fr ≫ gs ≫ μZ := by
      refine typeHom_ext fun x ↦ Set.ext fun z ↦ ?_
      change (∃ y, x ~[r] y ∧ y ~[s] z) ↔
        z ∈ ⋃₀ (relToKleisliFun s '' relToKleisliFun r x)
      simp
    let σY : F.obj (Set Y) → Set (F.obj Y) := σ.toNatTrans.app Y
    let σZ : F.obj (Set Z) → Set (F.obj Z) := σ.toNatTrans.app Z
    let σPZ : F.obj (Set (Set Z)) → Set (F.obj (Set Z)) := σ.toNatTrans.app (Set Z)
    have h1 : σZ (F.map μZ (F.map gs (F.map fr a))) =
        ⋃₀ (σZ '' (σPZ (F.map gs (F.map fr a)))) :=
      congr_hom (σ.mul Z) (F.map gs (F.map fr a))
    have h2 : σPZ (F.map gs (F.map fr a)) =
        (F.map (↾(relToKleisliFun s))) '' (σY (F.map fr a)) :=
      congr_hom (σ.toNatTrans.naturality (↾(relToKleisliFun s))) (F.map fr a)
    change c ∈ σZ (F.map (↾(relToKleisliFun (r ○ s))) a) ↔
      ∃ b, b ∈ σY (F.map fr a) ∧ c ∈ σZ (F.map (↾(relToKleisliFun s)) b)
    rw [hcomp, F.map_comp, F.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      h1, h2]
    simp
  mapRel_graph {X Y} f := by
    ext ⟨a, b⟩
    let ηY : Y ⟶ Set Y := powersetMonad.η.app Y
    have hgr : (↾(relToKleisliFun (Function.graph f)) : X ⟶ Set Y) = f ≫ ηY := by
      refine typeHom_ext fun x ↦ Set.ext fun y ↦ ?_
      change (f x = y) ↔ y ∈ ({f x} : Set Y)
      simp [eq_comm]
    let σY : F.obj (Set Y) → Set (F.obj Y) := σ.toNatTrans.app Y
    have h1 : σY (F.map ηY (F.map f a)) = ({F.map f a} : Set (F.obj Y)) :=
      congr_hom (σ.unit Y) (F.map f a)
    change b ∈ σY (F.map (↾(relToKleisliFun (Function.graph f))) a) ↔ F.map f a = b
    rw [hgr, F.map_comp, ConcreteCategory.comp_apply, h1]
    simp [eq_comm]

/-- Construct a Kleisli distributive law `F 𝒫 ⟶ 𝒫 F` from a relational extension of `F`. -/
@[expose]
def kleisliLawOfRelExtension {F : Type u ⥤ Type u}
    (E : RelExtension F) : KleisliLaw F powersetMonad.{u} where
  toNatTrans :=
    { app X := ↾(relToKleisliFun (E.mapRel (memRel X)))
      naturality {X Y} f := by
        refine typeHom_ext fun u ↦ Set.ext fun b ↦ ?_
        let Pf : Set X ⟶ Set Y := powersetFunctor.map f
        have hrel : Function.graph Pf ○ memRel Y = memRel X ○ Function.graph f := by
          ext ⟨A, y⟩
          change (∃ B, f '' A = B ∧ y ∈ B) ↔ (∃ x, x ∈ A ∧ f x = y)
          simp
        have hE := congrArg E.mapRel hrel
        rw [E.mapRel_comp, E.mapRel_comp, E.mapRel_graph, E.mapRel_graph] at hE
        have hmem : (∃ w, F.map Pf u = w ∧ (w, b) ∈ E.mapRel (memRel Y)) ↔
            (∃ a, (u, a) ∈ E.mapRel (memRel X) ∧ F.map f a = b) :=
          Set.ext_iff.mp hE (u, b)
        change (F.map Pf u, b) ∈ E.mapRel (memRel Y) ↔
          ∃ a, (u, a) ∈ E.mapRel (memRel X) ∧ F.map f a = b
        simpa using hmem }
  unit X := by
    refine typeHom_ext fun a ↦ Set.ext fun b ↦ ?_
    let ηX : X ⟶ Set X := powersetMonad.η.app X
    have hrel : Function.graph ηX ○ memRel X = SetRel.id := by
      ext ⟨x, y⟩
      change (∃ A, ({x} : Set X) = A ∧ y ∈ A) ↔ x = y
      simp [eq_comm]
    have hE := congrArg E.mapRel hrel
    rw [E.mapRel_comp, E.mapRel_graph, E.mapRel_id] at hE
    have hmem : (∃ w, F.map ηX a = w ∧ (w, b) ∈ E.mapRel (memRel X)) ↔ a = b :=
      Set.ext_iff.mp hE (a, b)
    change (F.map ηX a, b) ∈ E.mapRel (memRel X) ↔ b ∈ ({a} : Set (F.obj X))
    simpa [eq_comm] using hmem
  mul X := by
    refine typeHom_ext fun u ↦ Set.ext fun b ↦ ?_
    let μX : Set (Set X) ⟶ Set X := powersetMonad.μ.app X
    have hrel : Function.graph μX ○ memRel X = memRel (Set X) ○ memRel X := by
      ext ⟨S, x⟩
      change (∃ A, ⋃₀ S = A ∧ x ∈ A) ↔ ∃ A, A ∈ S ∧ x ∈ A
      simp
    have hE := congrArg E.mapRel hrel
    rw [E.mapRel_comp, E.mapRel_comp, E.mapRel_graph] at hE
    have hmem : (∃ w, F.map μX u = w ∧ (w, b) ∈ E.mapRel (memRel X)) ↔
        (∃ v, (u, v) ∈ E.mapRel (memRel (Set X)) ∧ (v, b) ∈ E.mapRel (memRel X)) :=
      Set.ext_iff.mp hE (u, b)
    change (F.map μX u, b) ∈ E.mapRel (memRel X) ↔
      b ∈ ⋃₀ (relToKleisliFun (E.mapRel (memRel X)) ''
        relToKleisliFun (E.mapRel (memRel (Set X))) u)
    simpa [relToKleisliFun, powersetMonad_toFunctor, powersetFunctor_obj] using hmem

/-- Bijection between relational extensions of `F` and Kleisli distributive laws `F 𝒫 ⟶ 𝒫 F`. -/
@[expose]
def relExtensionEquivKleisliLaw (F : Type u ⥤ Type u) :
    RelExtension F ≃ KleisliLaw F powersetMonad.{u} where
  toFun := kleisliLawOfRelExtension
  invFun := relExtensionOfKleisliLaw
  left_inv E := by
    ext X Y r ⟨a, b⟩
    have hfac : r = Function.graph (↾(relToKleisliFun r) : X ⟶ Set Y) ○ memRel Y :=
      rel_eq_graph_relToKleisliFun_comp_memRel r
    have hE := congrArg E.mapRel hfac
    rw [E.mapRel_comp, E.mapRel_graph] at hE
    have hmem : (a, b) ∈ E.mapRel r ↔
        ∃ w, F.map (↾(relToKleisliFun r)) a = w ∧ (w, b) ∈ E.mapRel (memRel Y) :=
      Set.ext_iff.mp hE (a, b)
    change (F.map (↾(relToKleisliFun r)) a, b) ∈ E.mapRel (memRel Y) ↔ (a, b) ∈ E.mapRel r
    simpa using hmem.symm
  right_inv σ := by
    ext X u
    let σX : F.obj (Set X) → Set (F.obj X) := σ.toNatTrans.app X
    apply Set.ext
    intro b
    have h2 : (↾(relToKleisliFun (memRel X)) : Set X ⟶ Set X) = 𝟙 (Set X) :=
      typeHom_ext fun _ ↦ Set.ext fun _ ↦ Iff.rfl
    change b ∈ σX (F.map (↾(relToKleisliFun (memRel X))) u) ↔ b ∈ σX u
    rw [h2, F.map_id]
    rfl

/-! ### Weak Pullbacks, Inverse Images, and the Barr Extension -/

/-- A set functor `F : Type u ⥤ Type u` *preserves weak pullbacks* if it maps every weak limit
pullback cone to a weak limit pullback cone. -/
@[expose]
def PreservesWeakPullbacks (F : Type u ⥤ Type u) : Prop :=
  ∀ {X Y Z : Type u} {f : X ⟶ Z} {g : Y ⟶ Z} (c : PullbackCone f g),
    Nonempty (IsWeakLimit c) → Nonempty (IsWeakLimit (F.mapCone c))

/-- A set functor `F : Type u ⥤ Type u` *preserves inverse images* if it maps every pullback
square with an injective morphism in the cospan to a pullback square. -/
@[expose]
def PreservesInverseImages (F : Type u ⥤ Type u) : Prop :=
  ∀ {P X Y Z : Type u} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z},
    IsPullback fst snd f g → (Mono f ∨ Mono g) →
      IsPullback (F.map fst) (F.map snd) (F.map f) (F.map g)

/-- In `Type u`, a pullback cone is a weak limit iff the canonical map to `PullbackObj` is
surjective. -/
lemma isWeakLimit_pullbackCone_iff_surjective {X Y Z : Type u} {f : X ⟶ Z} {g : Y ⟶ Z}
    (c : PullbackCone f g) :
    Nonempty (IsWeakLimit c) ↔ Function.Surjective c.toPullbackObj := by
  constructor
  · rintro ⟨hc⟩ ⟨⟨x, y⟩, hxy⟩
    let s : PullbackCone f g :=
      PullbackCone.mk (↾fun _ : PUnit.{u + 1} ↦ x) (↾fun _ : PUnit.{u + 1} ↦ y) (by
        ext _
        exact hxy)
    refine ⟨hc.lift s PUnit.unit, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · exact congr_hom (hc.fac s WalkingCospan.left) PUnit.unit
    · exact congr_hom (hc.fac s WalkingCospan.right) PUnit.unit
  · intro hsurj
    refine ⟨PullbackCone.isWeakLimitAux c (fun s ↦ ↾fun w ↦
        (hsurj ⟨⟨s.fst w, s.snd w⟩, congr_hom s.condition w⟩).choose) ?_ ?_⟩
    · intro s
      ext w
      have hspec := (hsurj ⟨⟨s.fst w, s.snd w⟩, congr_hom s.condition w⟩).choose_spec
      exact congrArg (fun p : Types.PullbackObj f g ↦ p.1.1) hspec
    · intro s
      ext w
      have hspec := (hsurj ⟨⟨s.fst w, s.snd w⟩, congr_hom s.condition w⟩).choose_spec
      exact congrArg (fun p : Types.PullbackObj f g ↦ p.1.2) hspec

/-- Helper bridging `IsWeakLimit (F.mapCone c)` to surjectivity of the mapped `PullbackCone`. -/
lemma isWeakLimit_mapCone_pullbackCone_iff {F : Type u ⥤ Type u} {X Y Z : Type u}
    {f : X ⟶ Z} {g : Y ⟶ Z} (c : PullbackCone f g) :
    Nonempty (IsWeakLimit (F.mapCone c)) ↔
      Function.Surjective
        (PullbackCone.mk (f := F.map f) (g := F.map g) (F.map c.fst) (F.map c.snd)
          (by rw [← F.map_comp, ← F.map_comp, c.condition])).toPullbackObj := by
  let c' : PullbackCone (F.map f) (F.map g) :=
    PullbackCone.mk (F.map c.fst) (F.map c.snd) (by rw [← F.map_comp, ← F.map_comp, c.condition])
  have hiso : (Cone.postcompose (diagramIsoCospan (cospan f g ⋙ F)).hom).obj (F.mapCone c) ≅
      c' := by
    refine Cone.ext (Iso.refl _) (fun j ↦ ?_)
    rcases j with _ | (_ | _)
    · simp [c', PullbackCone.mk]
    · simp [c', PullbackCone.mk]
    · simp [c', PullbackCone.mk]
  rw [IsWeakLimit.iff_of_natIso_of_iso (diagramIsoCospan (cospan f g ⋙ F)) (F.mapCone c) c' hiso]
  exact isWeakLimit_pullbackCone_iff_surjective c'

/-- Elementwise characterization of `PreservesWeakPullbacks` in `Type u`. -/
lemma preservesWeakPullbacks_iff (F : Type u ⥤ Type u) :
    PreservesWeakPullbacks F ↔
      ∀ {X Y Z : Type u} (f : X ⟶ Z) (g : Y ⟶ Z) (u : F.obj X) (v : F.obj Y),
        F.map f u = F.map g v →
          ∃ w : F.obj (Types.PullbackObj f g),
            F.map (↾fun p : Types.PullbackObj f g ↦ p.1.1) w = u ∧
            F.map (↾fun p : Types.PullbackObj f g ↦ p.1.2) w = v := by
  constructor
  · intro hF X Y Z f g u v huv
    have hc : Nonempty (IsWeakLimit (Types.pullbackCone f g)) :=
      ⟨(Types.pullbackLimitCone f g).isLimit.isWeakLimit⟩
    have hsurj := (isWeakLimit_mapCone_pullbackCone_iff (Types.pullbackCone f g)).mp
      (hF (Types.pullbackCone f g) hc)
    obtain ⟨w, hw⟩ := hsurj ⟨⟨u, v⟩, huv⟩
    exact ⟨w, congrArg (fun p ↦ p.1.1) hw, congrArg (fun p ↦ p.1.2) hw⟩
  · intro hF X Y Z f g c hc
    have hsurj : Function.Surjective c.toPullbackObj :=
      (isWeakLimit_pullbackCone_iff_surjective c).mp hc
    let sec : Types.PullbackObj f g ⟶ c.pt := ↾(Function.surjInv hsurj)
    have hsec_fst : sec ≫ c.fst = ↾fun p : Types.PullbackObj f g ↦ p.1.1 := by
      ext p
      have h := Function.surjInv_eq hsurj p
      exact congrArg (fun q : Types.PullbackObj f g ↦ q.1.1) h
    have hsec_snd : sec ≫ c.snd = ↾fun p : Types.PullbackObj f g ↦ p.1.2 := by
      ext p
      have h := Function.surjInv_eq hsurj p
      exact congrArg (fun q : Types.PullbackObj f g ↦ q.1.2) h
    rw [isWeakLimit_mapCone_pullbackCone_iff]
    rintro ⟨⟨u, v⟩, huv⟩
    obtain ⟨w, hw1, hw2⟩ := hF f g u v huv
    refine ⟨F.map sec w, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · change F.map c.fst (F.map sec w) = u
      rw [← ConcreteCategory.comp_apply, ← F.map_comp, hsec_fst, hw1]
    · change F.map c.snd (F.map sec w) = v
      rw [← ConcreteCategory.comp_apply, ← F.map_comp, hsec_snd, hw2]

/-- Every weak-pullback-preserving set functor preserves injections. -/
lemma injective_map_of_preservesWeakPullbacks {F : Type u ⥤ Type u}
    (hF : PreservesWeakPullbacks F) {X Y : Type u} {i : X ⟶ Y}
    (hi : Function.Injective i) : Function.Injective (F.map i) := by
  intro u v huv
  let c : PullbackCone i i := PullbackCone.mk (𝟙 X) (𝟙 X) rfl
  have hc : Nonempty (IsWeakLimit c) := by
    rw [isWeakLimit_pullbackCone_iff_surjective]
    rintro ⟨⟨x, x'⟩, hxx'⟩
    have hEq : x = x' := hi hxx'
    subst hEq
    exact ⟨x, rfl⟩
  have hsurj := (isWeakLimit_mapCone_pullbackCone_iff c).mp (hF c hc)
  obtain ⟨w, hw⟩ := hsurj ⟨⟨u, v⟩, huv⟩
  have h1 : w = u := by simpa [c] using congrArg (fun p ↦ p.1.1) hw
  have h2 : w = v := by simpa [c] using congrArg (fun p ↦ p.1.2) hw
  exact h1.symm.trans h2

/-- Preserving weak pullbacks implies preserving inverse images (Section 2). -/
lemma preservesInverseImages_of_preservesWeakPullbacks {F : Type u ⥤ Type u}
    (hF : PreservesWeakPullbacks F) : PreservesInverseImages F := by
  intro P X Y Z fst snd f g hpb hmono
  have hweak : Nonempty (IsWeakLimit (F.mapCone hpb.cone)) :=
    hF hpb.cone ⟨hpb.isLimit.isWeakLimit⟩
  let c : PullbackCone (F.map f) (F.map g) :=
    PullbackCone.mk (F.map fst) (F.map snd) (by
      rw [← F.map_comp, ← F.map_comp, hpb.w])
  have hsurj : Function.Surjective c.toPullbackObj :=
    (isWeakLimit_mapCone_pullbackCone_iff hpb.cone).mp hweak
  have hinj : Function.Injective c.toPullbackObj := by
    intro w₁ w₂ hw
    rcases hmono with hf | hg
    · have hf_inj : Function.Injective f := (mono_iff_injective f).mp hf
      have hsnd_inj : Function.Injective snd := by
        intro p₁ p₂ hp
        have hfst : fst p₁ = fst p₂ := hf_inj (by
          calc f (fst p₁) = g (snd p₁) := congr_hom hpb.w p₁
            _ = g (snd p₂) := congrArg g hp
            _ = f (fst p₂) := (congr_hom hpb.w p₂).symm)
        exact PullbackCone.IsLimit.type_ext hpb.isLimit hfst hp
      have hFsnd_inj := injective_map_of_preservesWeakPullbacks hF hsnd_inj
      exact hFsnd_inj (congrArg (fun p ↦ p.1.2) hw)
    · have hg_inj : Function.Injective g := (mono_iff_injective g).mp hg
      have hfst_inj : Function.Injective fst := by
        intro p₁ p₂ hp
        have hsnd : snd p₁ = snd p₂ := hg_inj (by
          calc g (snd p₁) = f (fst p₁) := (congr_hom hpb.w p₁).symm
            _ = f (fst p₂) := congrArg f hp
            _ = g (snd p₂) := congr_hom hpb.w p₂)
        exact PullbackCone.IsLimit.type_ext hpb.isLimit hp hsnd
      have hFfst_inj := injective_map_of_preservesWeakPullbacks hF hfst_inj
      exact hFfst_inj (congrArg (fun p ↦ p.1.1) hw)
  exact IsPullback.of_isLimit ((PullbackCone.isLimitEquivBijective c).symm ⟨hinj, hsurj⟩)

/-- The Barr construction `F̄ r` of a set functor `F` on a relation `r : SetRel X Y`, defined
via the canonical factorization `r = π₁° ○ π₂`. -/
@[expose]
def barrRel (F : Type u ⥤ Type u) {X Y : Type u} (r : SetRel X Y) :
    SetRel (F.obj X) (F.obj Y) :=
  (Function.graph (F.map (↾fun p : r ↦ p.1.1))).inv ○
    Function.graph (F.map (↾fun p : r ↦ p.1.2))

/-- Membership characterization for `barrRel F r`. -/
lemma mem_barrRel {F : Type u ⥤ Type u} {X Y : Type u} {r : SetRel X Y}
    {a : F.obj X} {b : F.obj Y} :
    a ~[barrRel F r] b ↔
      ∃ z : F.obj r,
        F.map (↾fun p : r ↦ p.1.1) z = a ∧ F.map (↾fun p : r ↦ p.1.2) z = b := by
  simp [barrRel, SetRel.mem_comp]

/-- Well-definedness of the Barr construction: `F̄ r = (F f)° ○ F g` for *any* span
`X ←f— Z —g→ Y` factoring `r = f° ○ g` (independent of weak pullback preservation). -/
lemma barrRel_eq_of_factorization (F : Type u ⥤ Type u) {X Y Z : Type u}
    {r : SetRel X Y} {f : Z ⟶ X} {g : Z ⟶ Y}
    (hfac : r = (Function.graph f).inv ○ Function.graph g) :
    barrRel F r = (Function.graph (F.map f)).inv ○ Function.graph (F.map g) := by
  let h : Z ⟶ (r : Type u) := ↾fun z ↦ ⟨(f z, g z), hfac.symm ▸ ⟨z, rfl, rfl⟩⟩
  have hsurj : Function.Surjective h := by
    rintro ⟨⟨x, y⟩, hxy⟩
    rw [hfac] at hxy
    obtain ⟨z, hzx, hzy⟩ := hxy
    rw [SetRel.mem_inv, Function.mem_graph] at hzx
    rw [Function.mem_graph] at hzy
    refine ⟨z, Subtype.ext (Prod.ext hzx hzy)⟩
  let sec : (r : Type u) ⟶ Z := ↾(Function.surjInv hsurj)
  have hcomp_fst : h ≫ (↾fun p : r ↦ p.1.1) = f := by ext z; rfl
  have hcomp_snd : h ≫ (↾fun p : r ↦ p.1.2) = g := by ext z; rfl
  have hsec_h : sec ≫ h = 𝟙 (r : Type u) := typeHom_ext fun p ↦ Function.surjInv_eq hsurj p
  ext ⟨a, b⟩
  rw [mem_barrRel]
  simp only [SetRel.mem_comp, SetRel.mem_inv, Function.mem_graph]
  constructor
  · rintro ⟨w, hw1, hw2⟩
    refine ⟨F.map sec w, ?_, ?_⟩
    · rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← hcomp_fst, ← Category.assoc, hsec_h,
        Category.id_comp]
      exact hw1
    · rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← hcomp_snd, ← Category.assoc, hsec_h,
        Category.id_comp]
      exact hw2
  · rintro ⟨z, hz1, hz2⟩
    refine ⟨F.map h z, ?_, ?_⟩
    · rw [← ConcreteCategory.comp_apply, ← F.map_comp, hcomp_fst]
      exact hz1
    · rw [← ConcreteCategory.comp_apply, ← F.map_comp, hcomp_snd]
      exact hz2

@[gcongr]
lemma barrRel_mono (F : Type u ⥤ Type u) {X Y : Type u} {r s : SetRel X Y} (hrs : r ⊆ s) :
    barrRel F r ⊆ barrRel F s := by
  rintro ⟨a, b⟩ hab
  rw [mem_barrRel] at hab ⊢
  obtain ⟨z, hz1, hz2⟩ := hab
  let inc : (r : Type u) ⟶ (s : Type u) := ↾fun p ↦ ⟨p.1, hrs p.2⟩
  refine ⟨F.map inc z, ?_, ?_⟩
  · rw [← ConcreteCategory.comp_apply, ← F.map_comp]
    exact hz1
  · rw [← ConcreteCategory.comp_apply, ← F.map_comp]
    exact hz2

@[simp]
lemma barrRel_graph (F : Type u ⥤ Type u) {X Y : Type u} (f : X ⟶ Y) :
    barrRel F (Function.graph f) = Function.graph (F.map f) := by
  have hfac : Function.graph f = (Function.graph (𝟙 X)).inv ○ Function.graph f := by
    ext ⟨x, y⟩
    simp [SetRel.mem_comp]
  rw [barrRel_eq_of_factorization F hfac, F.map_id]
  ext ⟨a, b⟩
  simp [SetRel.mem_comp]

@[simp]
lemma barrRel_inv_graph (F : Type u ⥤ Type u) {X Y : Type u} (f : X ⟶ Y) :
    barrRel F (Function.graph f).inv = (Function.graph (F.map f)).inv := by
  have hfac : (Function.graph f).inv = (Function.graph f).inv ○ Function.graph (𝟙 X) := by
    ext ⟨y, x⟩
    simp [SetRel.mem_comp]
  rw [barrRel_eq_of_factorization F hfac, F.map_id]
  ext ⟨b, a⟩
  simp [SetRel.mem_comp]

/-- The Barr construction always satisfies lax composition `F̄(r ○ s) ⊆ F̄ r ○ F̄ s`. -/
lemma barrRel_comp_subset (F : Type u ⥤ Type u) {X Y Z : Type u}
    (r : SetRel X Y) (s : SetRel Y Z) :
    barrRel F (r ○ s) ⊆ barrRel F r ○ barrRel F s := by
  let p₂r : (r : Type u) ⟶ Y := ↾fun p ↦ p.1.2
  let p₁s : (s : Type u) ⟶ Y := ↾fun q ↦ q.1.1
  let P := Types.PullbackObj p₂r p₁s
  let q₁ : P ⟶ X := ↾fun w ↦ w.1.1.1.1
  let q₂ : P ⟶ Z := ↾fun w ↦ w.1.2.1.2
  have hfac : r ○ s = (Function.graph q₁).inv ○ Function.graph q₂ := by
    ext ⟨x, z⟩
    simp only [SetRel.mem_comp, SetRel.mem_inv, Function.mem_graph]
    constructor
    · rintro ⟨y, hxy, hyz⟩
      exact ⟨⟨(⟨(x, y), hxy⟩, ⟨(y, z), hyz⟩), rfl⟩, rfl, rfl⟩
    · rintro ⟨⟨⟨⟨⟨x', y₁⟩, h₁⟩, ⟨⟨y₂, z'⟩, h₂⟩⟩, hy⟩, hx, hz⟩
      dsimp [q₁, q₂, p₂r, p₁s] at hx hz hy
      subst hx; subst hz; subst hy
      exact ⟨y₁, h₁, h₂⟩
  rw [barrRel_eq_of_factorization F hfac]
  rintro ⟨a, c⟩ ⟨w, hwa, hwc⟩
  rw [SetRel.mem_inv, Function.mem_graph] at hwa
  rw [Function.mem_graph] at hwc
  let pr : P ⟶ (r : Type u) := ↾fun t ↦ t.1.1
  let ps : P ⟶ (s : Type u) := ↾fun t ↦ t.1.2
  refine ⟨F.map (pr ≫ p₂r) w, ?_, ?_⟩
  · rw [mem_barrRel]
    refine ⟨F.map pr w, ?_, ?_⟩
    · rw [← ConcreteCategory.comp_apply, ← F.map_comp]
      exact hwa
    · rw [← ConcreteCategory.comp_apply, ← F.map_comp]
  · rw [mem_barrRel]
    refine ⟨F.map ps w, ?_, ?_⟩
    · rw [← ConcreteCategory.comp_apply, ← F.map_comp]
      have hEq : pr ≫ p₂r = ps ≫ p₁s := by ext t; exact t.2
      rw [hEq]
    · rw [← ConcreteCategory.comp_apply, ← F.map_comp]
      exact hwc

/-- The Barr construction yields an extension of `F` if and only if `F` preserves weak pullbacks
(Barr 1970, Trnková 1980). -/
theorem barrRel_comp_eq_iff_preservesWeakPullbacks (F : Type u ⥤ Type u) :
    (∀ {X Y Z : Type u} (r : SetRel X Y) (s : SetRel Y Z),
      barrRel F (r ○ s) = barrRel F r ○ barrRel F s) ↔ PreservesWeakPullbacks F := by
  rw [preservesWeakPullbacks_iff]
  constructor
  · intro hcomp X Y Z f g u v huv
    let r : SetRel X Z := Function.graph f
    let s : SetRel Z Y := (Function.graph g).inv
    have hmem : u ~[barrRel F r ○ barrRel F s] v := by
      refine ⟨F.map f u, ?_, ?_⟩
      · rw [barrRel_graph]; rfl
      · rw [barrRel_inv_graph]; exact huv.symm
    rw [← hcomp r s] at hmem
    let p₁ : Types.PullbackObj f g ⟶ X := ↾fun p ↦ p.1.1
    let p₂ : Types.PullbackObj f g ⟶ Y := ↾fun p ↦ p.1.2
    have hfac : r ○ s = (Function.graph p₁).inv ○ Function.graph p₂ := by
      ext ⟨x, y⟩
      simp only [r, s, SetRel.mem_comp, SetRel.mem_inv, Function.mem_graph]
      constructor
      · rintro ⟨z, hxz, hyz⟩
        exact ⟨⟨(x, y), hxz.trans hyz.symm⟩, rfl, rfl⟩
      · rintro ⟨⟨⟨x', y'⟩, hxy⟩, hx, hy⟩
        dsimp [p₁, p₂] at hx hy
        subst hx; subst hy
        exact ⟨f x', rfl, hxy.symm⟩
    rw [barrRel_eq_of_factorization F hfac] at hmem
    obtain ⟨w, hw1, hw2⟩ := hmem
    exact ⟨w, hw1, hw2⟩
  · intro hwp X Y Z r s
    apply Set.Subset.antisymm (barrRel_comp_subset F r s)
    rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
    rw [mem_barrRel] at hab hbc
    obtain ⟨u, hu1, hu2⟩ := hab
    obtain ⟨v, hv1, hv2⟩ := hbc
    let p₂r : (r : Type u) ⟶ Y := ↾fun p ↦ p.1.2
    let p₁s : (s : Type u) ⟶ Y := ↾fun q ↦ q.1.1
    obtain ⟨w, hw1, hw2⟩ := hwp p₂r p₁s u v (hu2.trans hv1.symm)
    let q₁ : Types.PullbackObj p₂r p₁s ⟶ X := ↾fun t ↦ t.1.1.1.1
    let q₂ : Types.PullbackObj p₂r p₁s ⟶ Z := ↾fun t ↦ t.1.2.1.2
    have hfac : r ○ s = (Function.graph q₁).inv ○ Function.graph q₂ := by
      ext ⟨x, z⟩
      simp only [SetRel.mem_comp, SetRel.mem_inv, Function.mem_graph]
      constructor
      · rintro ⟨y, hxy, hyz⟩
        exact ⟨⟨(⟨(x, y), hxy⟩, ⟨(y, z), hyz⟩), rfl⟩, rfl, rfl⟩
      · rintro ⟨⟨⟨⟨⟨x', y₁⟩, h₁⟩, ⟨⟨y₂, z'⟩, h₂⟩⟩, hy⟩, hx, hz⟩
        dsimp [q₁, q₂, p₂r, p₁s] at hx hz hy
        subst hx; subst hz; subst hy
        exact ⟨y₁, h₁, h₂⟩
    rw [barrRel_eq_of_factorization F hfac]
    refine ⟨w, ?_, ?_⟩
    · rw [SetRel.mem_inv, Function.mem_graph]
      have hq₁ : q₁ = (↾fun t : Types.PullbackObj p₂r p₁s ↦ t.1.1) ≫
          (↾fun p : r ↦ p.1.1) := rfl
      rw [hq₁, F.map_comp, ConcreteCategory.comp_apply, hw1, hu1]
    · rw [Function.mem_graph]
      have hq₂ : q₂ = (↾fun t : Types.PullbackObj p₂r p₁s ↦ t.1.2) ≫
          (↾fun q : s ↦ q.1.2) := rfl
      rw [hq₂, F.map_comp, ConcreteCategory.comp_apply, hw2, hv2]

/-- The Barr extension of a weak-pullback-preserving set functor `F`. -/
@[expose]
def barrExtension (F : Type u ⥤ Type u) (hF : PreservesWeakPullbacks F) : RelExtension F where
  mapRel r := barrRel F r
  mapRel_comp r s := (barrRel_comp_eq_iff_preservesWeakPullbacks F).mpr hF r s
  mapRel_graph f := barrRel_graph F f

@[simp]
lemma barrExtension_mapRel (F : Type u ⥤ Type u) (hF : PreservesWeakPullbacks F)
    {X Y : Type u} (r : SetRel X Y) :
    (barrExtension F hF).mapRel r = barrRel F r := rfl

/-- The Barr extension is always locally monotone. -/
lemma barrExtension_isLocallyMonotone (F : Type u ⥤ Type u) (hF : PreservesWeakPullbacks F) :
    (barrExtension F hF).IsLocallyMonotone :=
  fun hrs ↦ barrRel_mono F hrs

/-! ### Elementwise Boundedness (Section 3, Definition 3.5) -/

/-- Membership `a ∈ F A`, meaning `a` lies in the image of `F(i_A) : F A → F X` where
`i_A : A ↪ X` is the subtype inclusion. -/
@[expose]
def memFunctorImage (F : Type u ⥤ Type u) {X : Type u} (A : Set X) (a : F.obj X) : Prop :=
  a ∈ Set.range (F.map (↾(Subtype.val : A → X)))

/-- `memFunctorImage` is monotone in the subset `A`. -/
lemma memFunctorImage_mono (F : Type u ⥤ Type u) {X : Type u} {A B : Set X}
    (hAB : A ⊆ B) {a : F.obj X} (ha : memFunctorImage F A a) :
    memFunctorImage F B a := by
  obtain ⟨u, rfl⟩ := ha
  refine ⟨F.map (↾(Set.inclusion hAB)) u, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← F.map_comp]
  rfl

/-- A set functor `F` is *elementwise `K`-bounded* for a family `K : Type u → Type u` (with
`2 ≤ #(K X)` for every `X`) if every `a ∈ F(X × K X)` lies in `F A` for some subset
`A ⊆ X × K X` containing no full fiber `{x} × K X`. -/
@[expose]
def IsElementwiseKBounded (F : Type u ⥤ Type u) (K : Type u → Type u) : Prop :=
  (∀ X : Type u, 2 ≤ Cardinal.mk (K X)) ∧
  ∀ (X : Type u) (a : F.obj (X × K X)),
    ∃ A : Set (X × K X),
      memFunctorImage F A a ∧ ∀ x : X, ¬ (({x} : Set X) ×ˢ (Set.univ : Set (K X)) ⊆ A)

/-- A set functor `F` is *elementwise bounded* if it is elementwise `K`-bounded for some
`Set`-indexed family `K`. -/
@[expose]
def IsElementwiseBounded (F : Type u ⥤ Type u) : Prop :=
  ∃ K : Type u → Type u, IsElementwiseKBounded F K

/-! ### Concrete Functors and Monads (Examples 2.1–2.6, 3.7–3.9, 4.2) -/

/-- The polynomial functor `X ↦ Σ i : I, A i × (B i → X)`. -/
@[expose]
def polynomialFunctor (I : Type u) (A B : I → Type u) : Type u ⥤ Type u where
  obj X := Σ i : I, A i × (B i → X)
  map f := ↾fun p ↦ ⟨p.1, (p.2.1, f ∘ p.2.2)⟩
  map_id _ := typeHom_ext fun _ ↦ rfl
  map_comp _ _ := typeHom_ext fun _ ↦ rfl

/-- Classical image of a `Finset` under an arbitrary function. -/
@[expose]
noncomputable def finsetImage {X Y : Type u} (f : X → Y) (s : Finset X) : Finset Y :=
  by classical exact s.image f

@[simp]
lemma mem_finsetImage {X Y : Type u} (f : X → Y) (s : Finset X) (y : Y) :
    y ∈ finsetImage f s ↔ ∃ x ∈ s, f x = y := by
  classical
  change y ∈ s.image f ↔ _
  exact Finset.mem_image

lemma card_finsetImage_le {X Y : Type u} (f : X → Y) (s : Finset X) :
    (finsetImage f s).card ≤ s.card := by
  classical
  exact Finset.card_image_le

/-- The finite powerset functor `𝒫_ω` (`Finset`). -/
@[expose]
noncomputable def finPowersetFunctor : Type u ⥤ Type u where
  obj X := Finset X
  map f := ↾(finsetImage f)
  map_id _ := typeHom_ext fun s ↦ by
    apply Finset.ext
    intro x
    simp
  map_comp f g := typeHom_ext fun s ↦ by
    apply Finset.ext
    intro z
    simp only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply, mem_finsetImage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩

/-- The restricted finite powerset functor `𝒫_n X = { A : Finset X // A.card ≤ n }`. -/
@[expose]
noncomputable def restrictedPowersetFunctor (n : ℕ) : Type u ⥤ Type u where
  obj X := { s : Finset X // s.card ≤ n }
  map f := ↾fun s ↦ ⟨finsetImage f s.1, (card_finsetImage_le f s.1).trans s.2⟩
  map_id _ := typeHom_ext fun s ↦ by
    apply Subtype.ext
    apply Finset.ext
    intro x
    simp
  map_comp f g := typeHom_ext fun s ↦ by
    apply Subtype.ext
    apply Finset.ext
    intro z
    simp only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply, mem_finsetImage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩

/-- The discrete probability distribution functor `𝒟` (`PMF`). -/
@[expose]
noncomputable def distFunctor : Type u ⥤ Type u where
  obj X := PMF X
  map f := ↾fun μ : PMF _ ↦ PMF.map f μ
  map_id _ := typeHom_ext fun μ ↦ PMF.map_id μ
  map_comp f g := typeHom_ext fun μ ↦ (PMF.map_comp f μ g).symm

/-- The monoid-valued functor `M^{(-)}` (`X ↦ (X →₀ M)`) for a commutative additive monoid `M`. -/
@[expose]
noncomputable def monoidValuedFunctor (M : Type u) [AddCommMonoid M] : Type u ⥤ Type u where
  obj X := X →₀ M
  map f := ↾(Finsupp.mapDomain f)
  map_id _ := typeHom_ext fun _ ↦ Finsupp.mapDomain_id
  map_comp f g := typeHom_ext fun u ↦ Finsupp.mapDomain_comp (f := f) (g := g) (v := u)

/-- An additive commutative monoid is *positive* if `a + b = 0` implies `a = 0 ∧ b = 0`. -/
@[expose]
def IsPositiveMonoid (M : Type u) [AddCommMonoid M] : Prop :=
  ∀ a b : M, a + b = 0 → a = 0 ∧ b = 0

/-- An additive commutative monoid is *refinable* if every 2-term sum equality admits a
2×2 refinement matrix. -/
@[expose]
def IsRefinableMonoid (M : Type u) [AddCommMonoid M] : Prop :=
  ∀ a₁ a₂ b₁ b₂ : M, a₁ + a₂ = b₁ + b₂ →
    ∃ c₁₁ c₁₂ c₂₁ c₂₂ : M,
      c₁₁ + c₁₂ = a₁ ∧ c₂₁ + c₂₂ = a₂ ∧ c₁₁ + c₂₁ = b₁ ∧ c₁₂ + c₂₂ = b₂

/-- The neighbourhood functor `𝒩 X = Set (Set X)` (double contravariant powerset). -/
@[expose]
def neighbFunctor : Type u ⥤ Type u where
  obj X := Set (Set X)
  map f := ↾fun U ↦ {B : Set _ | f ⁻¹' B ∈ U}
  map_id _ := typeHom_ext fun _ ↦ rfl
  map_comp _ _ := typeHom_ext fun _ ↦ rfl

/-- The neighbourhood monad `𝐍 = (𝒩, e^𝒩, m^𝒩)` (Example 2.3). -/
@[expose]
def neighbMonad : CategoryTheory.Monad (Type u) where
  toFunctor := neighbFunctor
  η :=
    { app X := ↾fun x : X ↦ {A : Set X | x ∈ A}
      naturality _ _ _ := typeHom_ext fun _ ↦ rfl }
  μ :=
    { app X := ↾fun Φ : Set (Set (Set (Set X))) ↦ {A : Set X | {U : Set (Set X) | A ∈ U} ∈ Φ}
      naturality _ _ _ := typeHom_ext fun _ ↦ rfl }
  assoc _ := typeHom_ext fun _ ↦ rfl
  left_unit _ := typeHom_ext fun _ ↦ rfl
  right_unit _ := typeHom_ext fun _ ↦ rfl

/-- A monotone neighbourhood system on `X`: an upwards-closed family of subsets of `X`. -/
@[ext]
structure MonotoneNeighb (X : Type u) where
  /-- The underlying family of subsets. -/
  sets : Set (Set X)
  /-- Upwards closure under subset inclusion. -/
  upper : IsUpperSet sets

/-- Pushforward of a monotone neighbourhood system along a function. -/
@[expose]
def MonotoneNeighb.map {X Y : Type u} (f : X → Y) (U : MonotoneNeighb X) :
    MonotoneNeighb Y where
  sets := {B : Set Y | f ⁻¹' B ∈ U.sets}
  upper _ _ hAB hA := U.upper (Set.preimage_mono hAB) hA

/-- The monotone neighbourhood functor `ℳ`. -/
@[expose]
def monotoneNeighbFunctor : Type u ⥤ Type u where
  obj X := MonotoneNeighb X
  map f := ↾(MonotoneNeighb.map f)
  map_id _ := typeHom_ext fun _ ↦ rfl
  map_comp _ _ := typeHom_ext fun _ ↦ rfl

/-- The monotone neighbourhood monad `𝐌 = (ℳ, e^ℳ, m^ℳ)` (Example 2.3). -/
@[expose]
def monotoneNeighbMonad : CategoryTheory.Monad (Type u) where
  toFunctor := monotoneNeighbFunctor
  η :=
    { app X := ↾fun x : X ↦ ⟨{A : Set X | x ∈ A}, fun _ _ hAB hx ↦ hAB hx⟩
      naturality _ _ _ := typeHom_ext fun _ ↦ rfl }
  μ :=
    { app X := ↾fun Φ : MonotoneNeighb (MonotoneNeighb X) ↦
        ⟨{A : Set X | {U : MonotoneNeighb X | A ∈ U.sets} ∈ Φ.sets},
          fun _ _ hAB hA ↦ Φ.upper (fun U hU ↦ U.upper hAB hU) hA⟩
      naturality _ _ _ := typeHom_ext fun _ ↦ rfl }
  assoc _ := typeHom_ext fun _ ↦ rfl
  left_unit _ := typeHom_ext fun _ ↦ rfl
  right_unit _ := typeHom_ext fun _ ↦ rfl

/-- The filter functor `ℱ : Type u ⥤ Type u`. -/
@[expose]
def filterFunctor : Type u ⥤ Type u where
  obj X := Filter X
  map f := ↾(Filter.map f)
  map_id _ := typeHom_ext fun _ ↦ Filter.map_id
  map_comp _ _ := typeHom_ext fun _ ↦ Filter.map_map.symm

/-- The filter monad `𝐅 = (ℱ, e^ℱ, m^ℱ)` on `Type u` (Example 2.3). -/
@[expose]
def filterMonad : CategoryTheory.Monad (Type u) where
  toFunctor := filterFunctor
  η :=
    { app X := ↾(pure : X → Filter X)
      naturality _ _ _ := typeHom_ext fun _ ↦ Filter.ext fun _ ↦ Iff.rfl }
  μ :=
    { app X := ↾(Filter.join : Filter (Filter X) → Filter X)
      naturality _ _ f := typeHom_ext fun (Φ : Filter (Filter _)) ↦ Filter.ext fun B ↦ by
        change B ∈ Filter.join (Filter.map (Filter.map f) Φ) ↔
          B ∈ Filter.map f (Filter.join Φ)
        simp only [Filter.mem_join, Filter.mem_map]
        rfl }
  assoc _ := typeHom_ext fun (Ψ : Filter (Filter (Filter _))) ↦ Filter.ext fun A ↦ by
    change A ∈ Filter.join (Filter.map Filter.join Ψ) ↔ A ∈ Filter.join (Filter.join Ψ)
    simp only [Filter.mem_join, Filter.mem_map]
    rfl
  left_unit _ := typeHom_ext fun (U : Filter _) ↦ Filter.ext fun A ↦ by
    change A ∈ Filter.join (pure U) ↔ A ∈ U
    simp
  right_unit _ := typeHom_ext fun (U : Filter _) ↦ Filter.ext fun A ↦ by
    change A ∈ Filter.join (Filter.map pure U) ↔ A ∈ U
    simp only [Filter.mem_join, Filter.mem_map]
    rfl

/-- The ultrafilter functor `𝒰 : Type u ⥤ Type u`. -/
@[expose]
def ultrafilterFunctor : Type u ⥤ Type u where
  obj X := Ultrafilter X
  map f := ↾(Ultrafilter.map f)
  map_id _ := typeHom_ext fun u ↦ Ultrafilter.map_id u
  map_comp _ _ := typeHom_ext fun u ↦ (Ultrafilter.map_map u _ _).symm

/-- The ultrafilter monad `𝐔 = (𝒰, e^𝒰, m^𝒰)` on `Type u` (Example 2.3). -/
@[expose]
def ultrafilterMonad : CategoryTheory.Monad (Type u) where
  toFunctor := ultrafilterFunctor
  η :=
    { app X := ↾(pure : X → Ultrafilter X)
      naturality _ _ _ := typeHom_ext fun _ ↦ rfl }
  μ :=
    { app X := ↾fun Φ : Ultrafilter (Ultrafilter X) ↦ Ultrafilter.bind Φ id
      naturality {X Y} f := typeHom_ext fun (Φ : Ultrafilter (Ultrafilter X)) ↦
        Ultrafilter.ext fun B ↦ by
          change B ∈ Filter.bind (Filter.map (Ultrafilter.map f) (Φ : Filter (Ultrafilter X)))
              (fun u : Ultrafilter Y ↦ (u : Filter Y)) ↔
            f ⁻¹' B ∈ Filter.bind (Φ : Filter (Ultrafilter X))
              (fun u : Ultrafilter X ↦ (u : Filter X))
          simp only [Filter.mem_bind, Filter.mem_map, Ultrafilter.mem_coe]
          constructor
          · rintro ⟨t, ht, hB⟩
            exact ⟨_, ht, fun x hx ↦ hB _ hx⟩
          · rintro ⟨t, ht, hB⟩
            exact ⟨{u | B ∈ u}, Filter.mem_of_superset ht fun x hx ↦ hB x hx, fun _ h ↦ h⟩ }
  assoc X := typeHom_ext fun (Ψ : Ultrafilter (Ultrafilter (Ultrafilter X))) ↦
    Ultrafilter.ext fun A ↦ by
      change A ∈ Filter.bind
          (Filter.map (fun Φ : Ultrafilter (Ultrafilter X) ↦ Ultrafilter.bind Φ id)
            (Ψ : Filter (Ultrafilter (Ultrafilter X))))
          (fun u : Ultrafilter X ↦ (u : Filter X)) ↔
        A ∈ Filter.bind
          (Filter.bind (Ψ : Filter (Ultrafilter (Ultrafilter X)))
            (fun Φ : Ultrafilter (Ultrafilter X) ↦ (Φ : Filter (Ultrafilter X))))
          (fun u : Ultrafilter X ↦ (u : Filter X))
      simp only [Filter.mem_bind, Filter.mem_map, Ultrafilter.mem_coe]
      constructor
      · rintro ⟨t, ht, hA⟩
        refine ⟨{u | A ∈ u}, ⟨_, ht, fun Φ hΦ ↦ ?_⟩, fun _ h ↦ h⟩
        have hmem : A ∈ Filter.bind (Φ : Filter (Ultrafilter X))
            (fun u : Ultrafilter X ↦ (u : Filter X)) := hA _ hΦ
        simp only [Filter.mem_bind, Ultrafilter.mem_coe] at hmem
        rcases hmem with ⟨s, hs, hAs⟩
        exact Filter.mem_of_superset hs fun u hu ↦ hAs u hu
      · rintro ⟨t, ⟨t₁, ht₁, ht⟩, hA⟩
        refine ⟨{u | A ∈ u}, Filter.mem_of_superset ht₁ fun Φ hΦ ↦ ?_, fun _ h ↦ h⟩
        change A ∈ Filter.bind (Φ : Filter (Ultrafilter X))
          (fun u : Ultrafilter X ↦ (u : Filter X))
        simp only [Filter.mem_bind, Ultrafilter.mem_coe]
        exact ⟨t, ht Φ hΦ, hA⟩
  left_unit X := typeHom_ext fun (U : Ultrafilter X) ↦ Ultrafilter.ext fun A ↦ by
    change A ∈ Filter.bind (pure U : Filter (Ultrafilter X))
      (fun u : Ultrafilter X ↦ (u : Filter X)) ↔ A ∈ U
    simp
  right_unit X := typeHom_ext fun (U : Ultrafilter X) ↦ Ultrafilter.ext fun A ↦ by
    change A ∈ Filter.bind (Filter.map (pure : X → Ultrafilter X) (U : Filter X))
      (fun u : Ultrafilter X ↦ (u : Filter X)) ↔ A ∈ U
    simp only [Filter.mem_bind, Filter.mem_map, Ultrafilter.mem_coe]
    constructor
    · rintro ⟨t, ht, hA⟩
      exact Filter.mem_of_superset ht fun x hx ↦ hA _ hx
    · intro hA
      exact ⟨{u | A ∈ u}, hA, fun _ h ↦ h⟩

/-- The terminal monad `𝟏` on `Type u` sending every set to `PUnit`. -/
@[expose]
def terminalMonad : CategoryTheory.Monad (Type u) where
  toFunctor := (Functor.const (Type u)).obj PUnit.{u + 1}
  η := { app _ := ↾fun _ ↦ PUnit.unit }
  μ := { app _ := ↾fun _ ↦ PUnit.unit }

/-- The functor `(-)^3_2` sending `X` to triples with at most two distinct entries
(Example 2.5(1)). -/
@[expose]
def tripleAtMostTwoFunctor : Type u ⥤ Type u where
  obj X := { t : X × X × X // t.1 = t.2.1 ∨ t.1 = t.2.2 ∨ t.2.1 = t.2.2 }
  map f := ↾fun t ↦
    ⟨(f t.1.1, f t.1.2.1, f t.1.2.2), by
      rcases t.2 with h | h | h
      · exact Or.inl (congrArg f h)
      · exact Or.inr (Or.inl (congrArg f h))
      · exact Or.inr (Or.inr (congrArg f h))⟩
  map_id _ := typeHom_ext fun _ ↦ rfl
  map_comp _ _ := typeHom_ext fun _ ↦ rfl

/-- The squaring functor `(-)^2` (Example 2.6(1)). -/
@[expose]
def squareFunctor : Type u ⥤ Type u where
  obj X := X × X
  map f := ↾(Prod.map f f)
  map_id _ := typeHom_ext fun _ ↦ rfl
  map_comp _ _ := typeHom_ext fun _ ↦ rfl

/-- The constant functor `X ↦ S` (Example 3.7(1)). -/
abbrev constFunctor (S : Type u) : Type u ⥤ Type u := (Functor.const (Type u)).obj S

/-- The exponentiable functor `(-)^S` (`X ↦ (S → X)`) (Example 3.7(2)). -/
@[expose]
def expFunctor (S : Type u) : Type u ⥤ Type u where
  obj X := S → X
  map f := ↾fun g ↦ f ∘ g
  map_id _ := typeHom_ext fun _ ↦ rfl
  map_comp _ _ := typeHom_ext fun _ ↦ rfl

/-- The functor `(-) + S` (Example 3.7(3)). -/
@[expose]
def sumConstFunctor (S : Type u) : Type u ⥤ Type u where
  obj X := X ⊕ S
  map f := ↾(Sum.map f id)
  map_id _ := typeHom_ext fun x ↦ by cases x <;> rfl
  map_comp _ _ := typeHom_ext fun x ↦ by cases x <;> rfl

/-- The functor `A × (-)` (Example 3.7(4)). -/
@[expose]
def prodConstFunctor (A : Type u) : Type u ⥤ Type u where
  obj X := A × X
  map f := ↾(Prod.map id f)
  map_id _ := typeHom_ext fun _ ↦ rfl
  map_comp _ _ := typeHom_ext fun _ ↦ rfl

/-- The `κ`-accessible subfunctor `F_κ` of a set functor `F` (Section 2, eq. (1)). -/
@[expose]
def cardinalPartFunctor (F : Type u ⥤ Type u) (κ : Cardinal.{u}) : Type u ⥤ Type u where
  obj X := { a : F.obj X // ∃ A : Set X, HasCardinalLT A κ ∧ memFunctorImage F A a }
  map {X Y} f := ↾fun ⟨a, h⟩ ↦
    ⟨F.map f a, by
      obtain ⟨A, hA, u, hu⟩ := h
      refine ⟨f '' A, (hasCardinalLT_iff_cardinal_mk_lt _ _).mpr
        (lt_of_le_of_lt Cardinal.mk_image_le ((hasCardinalLT_iff_cardinal_mk_lt _ _).mp hA)), ?_⟩
      let fA : (A : Type u) ⟶ ((f '' A : Set Y) : Type u) :=
        ↾fun x ↦ ⟨f x.1, Set.mem_image_of_mem f x.2⟩
      refine ⟨F.map fA u, ?_⟩
      have hsq : fA ≫ ↾(Subtype.val : (f '' A : Set Y) → Y) =
          ↾(Subtype.val : A → X) ≫ f := typeHom_ext fun _ ↦ rfl
      rw [← ConcreteCategory.comp_apply, ← F.map_comp, hsq, F.map_comp,
        ConcreteCategory.comp_apply, hu]⟩
  map_id _ := typeHom_ext fun ⟨a, _⟩ ↦ Subtype.ext (congr_hom (F.map_id _) a)
  map_comp f g := typeHom_ext fun ⟨a, _⟩ ↦ Subtype.ext (congr_hom (F.map_comp f g) a)

/-- The finitary part `F_ω` of a set functor `F` (Section 2). -/
abbrev finitaryPartFunctor (F : Type u ⥤ Type u) : Type u ⥤ Type u :=
  cardinalPartFunctor F Cardinal.aleph0

end Papers.arxiv_2602_13144
