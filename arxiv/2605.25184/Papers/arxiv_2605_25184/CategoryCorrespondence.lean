module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. K. Minnumol, P. G. Romeo, "Ordered
   semigroups and ideal categories of principal ideal rings", arXiv:2605.25184,
   https://arxiv.org/abs/2605.25184. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Ideal Categories and Contravariant Correspondence for Principal Ideal Rings

This module formalizes the categorical foundations, the category of ideals of a commutative
principal ideal ring, and its contravariant correspondence with the divisibility preorder category
from Minnumol and Romeo (`arXiv:2605.25184`, Sections 1.3, 3, and 4).

## Main declarations

* `Papers.arxiv_2605_25184.ContravariantFunctor`: contravariant functors between categories,
  with equivalences `toOpFunctor` and `ofOpFunctor` to covariant functors into the opposite
  category.
* `Papers.arxiv_2605_25184.IsStrictPreorderCategory`: predicate characterizing categories whose
  hom-sets are subsingletons and whose reachability relation is antisymmetric.
* `Papers.arxiv_2605_25184.IsCategoryWithSubobjects`: Nambooripad's axioms for a category
  equipped with a multiplicative morphism property whose `CategoryTheory.WideSubcategory` is a
  strict preorder subcategory of monomorphic inclusions.
* `Papers.arxiv_2605_25184.IdealCat`: the category of ideals of a commutative ring `R` with
  `R`-linear maps as morphisms, together with generator characterizations
  (`idealCat_hom_map_add_smul`, `idealCat_hom_exists_coeff`, `idealCat_hom_ext_generator`),
  canonical inclusion monomorphisms (`idealInclusion`, `idealInclusion_mono`), and
  `isCategoryWithSubobjects_idealCat`.
* `Papers.arxiv_2605_25184.IdealDivCat`,
  `Papers.arxiv_2605_25184.idealCorrespondenceContravariantFunctor`, and
  `Papers.arxiv_2605_25184.idealCorrespondenceFunctor`: the strict preorder category of ideals
  ordered by generator divisibility (reverse inclusion) and its faithful contravariant
  correspondence with the subobject subcategory of `IdealCat R`.

## Source correspondence

* Section 1.3 of `pir.tex`: `ContravariantFunctor`,
  `IsStrictPreorderCategory`, `CategoryTheory.WideSubcategory`, and `IsCategoryWithSubobjects`.
* Section 3 of `pir.tex`: `IdealCat`, principal-ideal morphism
  characterizations, `idealInclusion`, `idealSubobjectSubcat`, and
  `isCategoryWithSubobjects_idealCat`.
* Section 4 of `pir.tex`: `IdealDivCat`,
  `isStrictPreorderCategory_idealDivCat`, `idealCorrespondenceContravariantFunctor`,
  `idealCorrespondenceFunctor`, and `idealCorrespondenceFunctor_faithful`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_25184

open CategoryTheory

section CategoryFoundations

universe u₁ v₁ u₂ v₂

/-- A contravariant functor `F` from `C` to `D` assigns to each object `A : C` an object
`F.obj A : D` and reverses morphism directions while preserving identities and composition. -/
@[ext]
structure ContravariantFunctor (C : Type u₁) [Category.{v₁} C]
    (D : Type u₂) [Category.{v₂} D] where
  /-- Object assignment of the contravariant functor. -/
  obj : C → D
  /-- Morphism assignment reversing source and target. -/
  map : {A B : C} → (A ⟶ B) → (obj B ⟶ obj A)
  /-- Preservation of identity morphisms. -/
  map_id : ∀ A : C, map (𝟙 A) = 𝟙 (obj A)
  /-- Reversal of morphism composition. -/
  map_comp : ∀ {A B E : C} (f : A ⟶ B) (g : B ⟶ E), map (f ≫ g) = map g ≫ map f

@[simp]
theorem ContravariantFunctor.map_id_eq {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : ContravariantFunctor C D) (A : C) :
    F.map (𝟙 A) = 𝟙 (F.obj A) :=
  F.map_id A

@[simp]
theorem ContravariantFunctor.map_comp_eq {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : ContravariantFunctor C D) {A B E : C}
    (f : A ⟶ B) (g : B ⟶ E) :
    F.map (f ≫ g) = F.map g ≫ F.map f :=
  F.map_comp f g

/-- View a contravariant functor `C → D` as a covariant functor `C ⥤ Dᵒᵖ`. -/
def ContravariantFunctor.toOpFunctor {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : ContravariantFunctor C D) : C ⥤ Dᵒᵖ where
  obj A := Opposite.op (F.obj A)
  map f := (F.map f).op
  map_id A := by simp
  map_comp f g := by simp [op_comp]

/-- View a covariant functor `C ⥤ Dᵒᵖ` as a contravariant functor `C → D`. -/
def ContravariantFunctor.ofOpFunctor {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (G : C ⥤ Dᵒᵖ) : ContravariantFunctor C D where
  obj A := (G.obj A).unop
  map f := (G.map f).unop
  map_id A := by simp
  map_comp f g := by simp [unop_comp]

@[simp]
theorem ContravariantFunctor.toOpFunctor_obj {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : ContravariantFunctor C D) (A : C) :
    F.toOpFunctor.obj A = Opposite.op (F.obj A) :=
  rfl

@[simp]
theorem ContravariantFunctor.toOpFunctor_map {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : ContravariantFunctor C D) {A B : C} (f : A ⟶ B) :
    F.toOpFunctor.map f = (F.map f).op :=
  rfl

@[simp]
theorem ContravariantFunctor.ofOpFunctor_obj {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (G : C ⥤ Dᵒᵖ) (A : C) :
    (ContravariantFunctor.ofOpFunctor G).obj A = (G.obj A).unop :=
  rfl

@[simp]
theorem ContravariantFunctor.ofOpFunctor_map {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (G : C ⥤ Dᵒᵖ) {A B : C} (f : A ⟶ B) :
    (ContravariantFunctor.ofOpFunctor G).map f = (G.map f).unop :=
  rfl

@[simp]
theorem ContravariantFunctor.toOpFunctor_ofOpFunctor {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (G : C ⥤ Dᵒᵖ) :
    (ContravariantFunctor.ofOpFunctor G).toOpFunctor = G := by
  cases G
  rfl

@[simp]
theorem ContravariantFunctor.ofOpFunctor_toOpFunctor {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : ContravariantFunctor C D) :
    ContravariantFunctor.ofOpFunctor F.toOpFunctor = F := by
  cases F
  rfl

/-- Contravariant functors `C → D` are equivalent to covariant functors `C ⥤ Dᵒᵖ`. -/
def ContravariantFunctor.equivOpFunctor (C : Type u₁) [Category.{v₁} C]
    (D : Type u₂) [Category.{v₂} D] : ContravariantFunctor C D ≃ (C ⥤ Dᵒᵖ) where
  toFun := ContravariantFunctor.toOpFunctor
  invFun := ContravariantFunctor.ofOpFunctor
  left_inv := ContravariantFunctor.ofOpFunctor_toOpFunctor
  right_inv := ContravariantFunctor.toOpFunctor_ofOpFunctor

/-- A category `C` is a strict preorder category if every hom-set has at most one morphism and
mutually reachable objects are equal. -/
def IsStrictPreorderCategory (C : Type u₁) [Category.{v₁} C] : Prop :=
  (∀ X Y : C, Subsingleton (X ⟶ Y)) ∧
    (∀ X Y : C, Nonempty (X ⟶ Y) → Nonempty (Y ⟶ X) → X = Y)

theorem isStrictPreorderCategory_iff (C : Type u₁) [Category.{v₁} C] :
    IsStrictPreorderCategory C ↔
      (∀ X Y : C, Subsingleton (X ⟶ Y)) ∧
        (∀ X Y : C, Nonempty (X ⟶ Y) → Nonempty (Y ⟶ X) → X = Y) :=
  Iff.rfl

theorem IsStrictPreorderCategory.subsingleton_hom {C : Type u₁} [Category.{v₁} C]
    (hC : IsStrictPreorderCategory C) (X Y : C) : Subsingleton (X ⟶ Y) :=
  hC.1 X Y

theorem IsStrictPreorderCategory.eq_of_hom {C : Type u₁} [Category.{v₁} C]
    (hC : IsStrictPreorderCategory C) {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) : X = Y :=
  hC.2 X Y ⟨f⟩ ⟨g⟩

/-- A pair `(C, P)` of a category `C` and a multiplicative morphism property `P` (defining the wide
subcategory `CategoryTheory.WideSubcategory P`) is a category with subobjects if
`CategoryTheory.WideSubcategory P` is a strict preorder category, every morphism in `P` is a
monomorphism in `C`, and `P` is left-cancellative with respect to composition (`h ≫ g = f` with
`f, g ∈ P` implies `h ∈ P`). -/
def IsCategoryWithSubobjects (C : Type u₁) [Category.{v₁} C]
    (P : MorphismProperty C) [P.IsMultiplicative] : Prop :=
  IsStrictPreorderCategory (WideSubcategory P) ∧
    (∀ {X Y : C} (f : X ⟶ Y), P f → Mono f) ∧
    (∀ {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) (h : X ⟶ Y),
      P f → P g → h ≫ g = f → P h)

theorem isCategoryWithSubobjects_iff (C : Type u₁) [Category.{v₁} C]
    (P : MorphismProperty C) [P.IsMultiplicative] :
    IsCategoryWithSubobjects C P ↔
      IsStrictPreorderCategory (WideSubcategory P) ∧
        (∀ {X Y : C} (f : X ⟶ Y), P f → Mono f) ∧
        (∀ {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) (h : X ⟶ Y),
          P f → P g → h ≫ g = f → P h) :=
  Iff.rfl

end CategoryFoundations

section IdealCategory

universe u

/-- Objects of the category `IdealCat R` of ideals of a commutative ring `R`. -/
@[ext]
structure IdealCat (R : Type u) [CommRing R] where
  /-- The underlying ideal of `R`. -/
  val : Ideal R

/-- Construct an object of `IdealCat R` from an ideal `I : Ideal R`. -/
def IdealCat.of {R : Type u} [CommRing R] (I : Ideal R) : IdealCat R :=
  ⟨I⟩

@[simp]
theorem IdealCat.val_of {R : Type u} [CommRing R] (I : Ideal R) :
    (IdealCat.of I).val = I :=
  rfl

instance {R : Type u} [CommRing R] : Category.{u} (IdealCat R) where
  Hom A B := A.val →ₗ[R] B.val
  id _ := LinearMap.id
  comp f g := g.comp f

/-- View a morphism `f : A ⟶ B` in `IdealCat R` as an `R`-linear map `A.val →ₗ[R] B.val`. -/
def IdealCat.toLinearMap {R : Type u} [CommRing R] {A B : IdealCat R} (f : A ⟶ B) :
    A.val →ₗ[R] B.val :=
  f

instance {R : Type u} [CommRing R] {A B : IdealCat R} :
    CoeFun (A ⟶ B) fun _ => A.val → B.val where
  coe f := IdealCat.toLinearMap f

@[ext]
theorem IdealCat.hom_ext {R : Type u} [CommRing R] {A B : IdealCat R} {f g : A ⟶ B}
    (h : ∀ x : A.val, f x = g x) : f = g :=
  LinearMap.ext h

@[simp]
theorem IdealCat.id_apply {R : Type u} [CommRing R] (A : IdealCat R) (x : A.val) :
    (𝟙 A : A ⟶ A) x = x :=
  rfl

@[simp]
theorem IdealCat.comp_apply {R : Type u} [CommRing R] {A B D : IdealCat R}
    (f : A ⟶ B) (g : B ⟶ D) (x : A.val) :
    (f ≫ g) x = g (f x) :=
  rfl

/-- In a commutative principal ideal ring, every object of `IdealCat R` is generated by a single
element of `R`. -/
theorem idealCat_exists_generator {R : Type u} [CommRing R] [IsPrincipalIdealRing R]
    (A : IdealCat R) : ∃ a : R, A = IdealCat.of (Ideal.span {a}) := by
  refine ⟨Submodule.IsPrincipal.generator A.val, ?_⟩
  ext1
  exact (Submodule.IsPrincipal.span_singleton_generator A.val).symm

/-- Any morphism `f : ⟨a⟩ ⟶ B` in `IdealCat R` satisfies
`f (r₁ * a + r₂ * a) = (r₁ + r₂) • f a`. -/
theorem idealCat_hom_map_add_smul {R : Type u} [CommRing R] {a : R} {B : IdealCat R}
    (f : IdealCat.of (Ideal.span {a}) ⟶ B) (r₁ r₂ : R) :
    f ⟨r₁ * a + r₂ * a,
        Submodule.add_mem _ (Ideal.mul_mem_left _ r₁ (Ideal.subset_span rfl))
          (Ideal.mul_mem_left _ r₂ (Ideal.subset_span rfl))⟩ =
      (r₁ + r₂) • f ⟨a, Ideal.subset_span rfl⟩ := by
  have hmem :
      (⟨r₁ * a + r₂ * a,
          Submodule.add_mem _ (Ideal.mul_mem_left _ r₁ (Ideal.subset_span rfl))
            (Ideal.mul_mem_left _ r₂ (Ideal.subset_span rfl))⟩ :
        (IdealCat.of (Ideal.span {a})).val) =
      (r₁ + r₂) • (⟨a, Ideal.subset_span rfl⟩ : (IdealCat.of (Ideal.span {a})).val) := by
    ext
    exact (add_mul r₁ r₂ a).symm
  change (IdealCat.toLinearMap f) _ = (r₁ + r₂) • (IdealCat.toLinearMap f) _
  rw [hmem, map_smul]

/-- Conversely, any function `φ : ⟨a⟩ → B` satisfying `φ (r₁ * a + r₂ * a) = (r₁ + r₂) • φ a`
for all `r₁, r₂ : R` defines a morphism in `IdealCat R`. -/
theorem idealCat_hom_of_map_add_smul {R : Type u} [CommRing R] {a : R} {B : IdealCat R}
    (φ : (IdealCat.of (Ideal.span {a})).val → B.val)
    (hφ : ∀ r₁ r₂ : R,
      φ ⟨r₁ * a + r₂ * a,
          Submodule.add_mem _ (Ideal.mul_mem_left _ r₁ (Ideal.subset_span rfl))
            (Ideal.mul_mem_left _ r₂ (Ideal.subset_span rfl))⟩ =
        (r₁ + r₂) • φ ⟨a, Ideal.subset_span rfl⟩) :
    ∃ f : IdealCat.of (Ideal.span {a}) ⟶ B, ∀ x, f x = φ x := by
  have hsmul_gen : ∀ r : R,
      φ ⟨r * a, Ideal.mul_mem_left _ r (Ideal.subset_span rfl)⟩ =
        r • φ ⟨a, Ideal.subset_span rfl⟩ := by
    intro r
    have h0 := hφ r 0
    have harg :
        (⟨r * a + 0 * a,
            Submodule.add_mem _ (Ideal.mul_mem_left _ r (Ideal.subset_span rfl))
              (Ideal.mul_mem_left _ 0 (Ideal.subset_span rfl))⟩ :
          (IdealCat.of (Ideal.span {a})).val) =
        ⟨r * a, Ideal.mul_mem_left _ r (Ideal.subset_span rfl)⟩ := by
      ext
      simp
    rw [harg, add_zero] at h0
    exact h0
  let fLin : (IdealCat.of (Ideal.span {a})).val →ₗ[R] B.val :=
    { toFun := φ
      map_add' := fun x y => by
        rcases Ideal.mem_span_singleton.mp x.2 with ⟨r₁, hr₁⟩
        rcases Ideal.mem_span_singleton.mp y.2 with ⟨r₂, hr₂⟩
        have hx : x = ⟨r₁ * a, Ideal.mul_mem_left _ r₁ (Ideal.subset_span rfl)⟩ := by
          ext
          rw [hr₁, mul_comm]
        have hy : y = ⟨r₂ * a, Ideal.mul_mem_left _ r₂ (Ideal.subset_span rfl)⟩ := by
          ext
          rw [hr₂, mul_comm]
        have hxy :
            x + y =
              ⟨r₁ * a + r₂ * a,
                Submodule.add_mem _ (Ideal.mul_mem_left _ r₁ (Ideal.subset_span rfl))
                  (Ideal.mul_mem_left _ r₂ (Ideal.subset_span rfl))⟩ := by
          rw [hx, hy]
          rfl
        rw [hxy, hφ, hx, hy, hsmul_gen, hsmul_gen, add_smul]
      map_smul' := fun s x => by
        rcases Ideal.mem_span_singleton.mp x.2 with ⟨r, hr⟩
        have hx : x = ⟨r * a, Ideal.mul_mem_left _ r (Ideal.subset_span rfl)⟩ := by
          ext
          rw [hr, mul_comm]
        have hsx :
            s • x = ⟨(s * r) * a, Ideal.mul_mem_left _ (s * r) (Ideal.subset_span rfl)⟩ := by
          rw [hx]
          ext
          exact (mul_assoc s r a).symm
        rw [hsx, hsmul_gen, RingHom.id_apply, hx, hsmul_gen, mul_smul] }
  exact ⟨fLin, fun _ => rfl⟩

/-- Every morphism `f : ⟨a⟩ ⟶ ⟨b⟩` in `IdealCat R` is given on `r * a` by multiplication by
`c * b` for some `c : R`. -/
theorem idealCat_hom_exists_coeff {R : Type u} [CommRing R] (a b : R)
    (f : IdealCat.of (Ideal.span {a}) ⟶ IdealCat.of (Ideal.span {b})) :
    ∃ c : R, ∀ r : R,
      (f ⟨r * a, Ideal.mul_mem_left _ r (Ideal.subset_span rfl)⟩ : R) = r * (c * b) := by
  have hfb : (f ⟨a, Ideal.subset_span rfl⟩ : R) ∈ Ideal.span {b} :=
    (f ⟨a, Ideal.subset_span rfl⟩).2
  rcases Ideal.mem_span_singleton.mp hfb with ⟨c, hc⟩
  refine ⟨c, fun r => ?_⟩
  have harg :
      (⟨r * a, Ideal.mul_mem_left _ r (Ideal.subset_span rfl)⟩ :
        (IdealCat.of (Ideal.span {a})).val) =
      r • (⟨a, Ideal.subset_span rfl⟩ : (IdealCat.of (Ideal.span {a})).val) :=
    rfl
  change ((IdealCat.toLinearMap f) _ : R) = r * (c * b)
  rw [harg, map_smul]
  change r * (f ⟨a, Ideal.subset_span rfl⟩ : R) = r * (c * b)
  rw [hc, mul_comm b c]

/-- Two morphisms out of a principal ideal `IdealCat.of (Ideal.span {a})` agree if and only if
they agree on the generator `a`. -/
theorem idealCat_hom_ext_generator {R : Type u} [CommRing R] {a : R} {B : IdealCat R}
    (f g : IdealCat.of (Ideal.span {a}) ⟶ B) :
    f = g ↔ f ⟨a, Ideal.subset_span rfl⟩ = g ⟨a, Ideal.subset_span rfl⟩ := by
  constructor
  · intro h
    rw [h]
  · intro h
    apply IdealCat.hom_ext
    intro x
    rcases Ideal.mem_span_singleton.mp x.2 with ⟨r, hr⟩
    have hx : x = r • (⟨a, Ideal.subset_span rfl⟩ : (IdealCat.of (Ideal.span {a})).val) := by
      ext
      rw [hr, mul_comm]
      rfl
    change (IdealCat.toLinearMap f) x = (IdealCat.toLinearMap g) x
    rw [hx, map_smul, map_smul]
    exact congrArg (r • ·) h

/-- Canonical inclusion morphism `j_{(A, B)} : A ⟶ B` in `IdealCat R` induced by `A.val ≤ B.val`. -/
def idealInclusion {R : Type u} [CommRing R] {A B : IdealCat R} (h : A.val ≤ B.val) : A ⟶ B :=
  Submodule.inclusion h

@[simp]
theorem idealInclusion_apply {R : Type u} [CommRing R] {A B : IdealCat R}
    (h : A.val ≤ B.val) (x : A.val) :
    (idealInclusion h x : R) = (x : R) :=
  rfl

@[simp]
theorem idealInclusion_id {R : Type u} [CommRing R] (A : IdealCat R) :
    idealInclusion (le_refl A.val) = 𝟙 A := by
  ext x
  rfl

@[simp]
theorem idealInclusion_comp {R : Type u} [CommRing R] {A B D : IdealCat R}
    (h₁ : A.val ≤ B.val) (h₂ : B.val ≤ D.val) :
    idealInclusion h₁ ≫ idealInclusion h₂ = idealInclusion (h₁.trans h₂) := by
  ext x
  rfl

/-- Every inclusion morphism `idealInclusion h : A ⟶ B` in `IdealCat R` is a monomorphism. -/
theorem idealInclusion_mono {R : Type u} [CommRing R] {A B : IdealCat R} (h : A.val ≤ B.val) :
    Mono (idealInclusion h) where
  right_cancellation {Z} g k hgk := by
    apply IdealCat.hom_ext
    intro z
    have hz := congrArg (fun φ : Z ⟶ B => (φ z : R)) hgk
    exact Subtype.ext hz

/-- The morphism property `𝒫` of `IdealCat R` consisting of the canonical ideal inclusions,
defining the wide subcategory `CategoryTheory.WideSubcategory (idealSubobjectSubcat R)`. -/
def idealSubobjectSubcat (R : Type u) [CommRing R] : MorphismProperty (IdealCat R) :=
  fun {A B} f => ∃ h : A.val ≤ B.val, f = idealInclusion h

instance instIsMultiplicativeIdealSubobjectSubcat (R : Type u) [CommRing R] :
    (idealSubobjectSubcat R).IsMultiplicative where
  id_mem A := ⟨le_refl A.val, (idealInclusion_id A).symm⟩
  comp_mem {A B D} f g hf hg := by
    rcases hf with ⟨h₁, rfl⟩
    rcases hg with ⟨h₂, rfl⟩
    exact ⟨h₁.trans h₂, (idealInclusion_comp h₁ h₂).symm⟩

theorem idealSubobjectSubcat_mem_iff {R : Type u} [CommRing R] {A B : IdealCat R} (f : A ⟶ B) :
    idealSubobjectSubcat R f ↔ ∃ h : A.val ≤ B.val, f = idealInclusion h :=
  Iff.rfl

/-- Between principal ideals `⟨a⟩` and `⟨b⟩`, there exists a subobject inclusion morphism
`⟨a⟩ ⟶ ⟨b⟩` if and only if `b ∣ a`. -/
theorem idealSubobjectSubcat_principal_nonempty_iff_dvd {R : Type u} [CommRing R] (a b : R) :
    Nonempty ((WideSubcategory.mk (IdealCat.of (Ideal.span {a})) :
        WideSubcategory (idealSubobjectSubcat R)) ⟶
      WideSubcategory.mk (IdealCat.of (Ideal.span {b}))) ↔ b ∣ a := by
  constructor
  · rintro ⟨f⟩
    rcases f.property with ⟨h, _⟩
    exact Ideal.span_singleton_le_span_singleton.mp h
  · intro hdvd
    have hle : Ideal.span {a} ≤ Ideal.span {b} :=
      Ideal.span_singleton_le_span_singleton.mpr hdvd
    exact ⟨⟨idealInclusion hle, ⟨hle, rfl⟩⟩⟩

/-- The wide subcategory of ideal inclusions is a strict preorder category. -/
theorem isStrictPreorderCategory_idealSubobjectSubcat (R : Type u) [CommRing R] :
    IsStrictPreorderCategory (WideSubcategory (idealSubobjectSubcat R)) := by
  refine ⟨fun A B => ⟨fun f g => ?_⟩, fun A B hAB hBA => ?_⟩
  · rcases f.property with ⟨h₁, hf'⟩
    rcases g.property with ⟨h₂, hg'⟩
    exact WideSubcategory.hom_ext _ (by rw [hf', hg'])
  · rcases hAB with ⟨f⟩
    rcases hBA with ⟨g⟩
    rcases f.property with ⟨h₁, _⟩
    rcases g.property with ⟨h₂, _⟩
    exact WideSubcategory.ext (IdealCat.ext (le_antisymm h₁ h₂))

/-- `IdealCat R` equipped with the wide subcategory of ideal inclusions is a category with
subobjects. -/
theorem isCategoryWithSubobjects_idealCat (R : Type u) [CommRing R] :
    IsCategoryWithSubobjects (IdealCat R) (idealSubobjectSubcat R) := by
  refine ⟨isStrictPreorderCategory_idealSubobjectSubcat R, ?_, ?_⟩
  · intro A B f hf
    rcases hf with ⟨h, rfl⟩
    exact idealInclusion_mono h
  · intro A B D f g h hf hg hcomp
    rcases hf with ⟨hAD, rfl⟩
    rcases hg with ⟨hBD, rfl⟩
    have hAB : A.val ≤ B.val := by
      intro x hx
      have hxeq : (h ⟨x, hx⟩ : R) = x := by
        have hcomp_x := congrArg (fun φ : A ⟶ D => (φ ⟨x, hx⟩ : R)) hcomp
        simpa using hcomp_x
      rw [← hxeq]
      exact (h ⟨x, hx⟩).2
    refine ⟨hAB, ?_⟩
    apply IdealCat.hom_ext
    intro x
    have hcomp_x := congrArg (fun φ : A ⟶ D => (φ x : R)) hcomp
    exact Subtype.ext hcomp_x

end IdealCategory

section Correspondence

universe u

/-- The strict preorder category `IdealDivCat R` of ideals ordered by divisibility of generators
(equivalently, reverse inclusion `B.val ≤ A.val`). -/
@[ext]
structure IdealDivCat (R : Type u) [CommRing R] where
  /-- The underlying ideal of `R`. -/
  val : Ideal R

/-- Construct an object of `IdealDivCat R` from an ideal `I : Ideal R`. -/
def IdealDivCat.of {R : Type u} [CommRing R] (I : Ideal R) : IdealDivCat R :=
  ⟨I⟩

@[simp]
theorem IdealDivCat.val_of {R : Type u} [CommRing R] (I : Ideal R) :
    (IdealDivCat.of I).val = I :=
  rfl

instance {R : Type u} [CommRing R] : Category.{0} (IdealDivCat R) where
  Hom A B := PLift (B.val ≤ A.val)
  id A := ⟨le_refl A.val⟩
  comp f g := ⟨g.down.trans f.down⟩

/-- In a commutative principal ideal ring, every object of `IdealDivCat R` is generated by a
single element of `R`. -/
theorem idealDivCat_exists_generator {R : Type u} [CommRing R] [IsPrincipalIdealRing R]
    (A : IdealDivCat R) : ∃ a : R, A = IdealDivCat.of (Ideal.span {a}) := by
  refine ⟨Submodule.IsPrincipal.generator A.val, ?_⟩
  ext1
  exact (Submodule.IsPrincipal.span_singleton_generator A.val).symm

/-- Existence of a morphism `A ⟶ B` in `IdealDivCat R` is equivalent to `B.val ≤ A.val`. -/
theorem idealDivCat_hom_nonempty_iff_le {R : Type u} [CommRing R] (A B : IdealDivCat R) :
    Nonempty (A ⟶ B) ↔ B.val ≤ A.val :=
  ⟨fun ⟨h⟩ => h.down, fun h => ⟨⟨h⟩⟩⟩

/-- On principal ideals `⟨a⟩` and `⟨b⟩`, existence of a morphism `⟨a⟩ ⟶ ⟨b⟩` in
`IdealDivCat R` is equivalent to divisibility `a ∣ b`. -/
theorem idealDivCat_hom_nonempty_iff_dvd {R : Type u} [CommRing R] (a b : R) :
    Nonempty (IdealDivCat.of (Ideal.span {a}) ⟶ IdealDivCat.of (Ideal.span {b})) ↔ a ∣ b :=
  (idealDivCat_hom_nonempty_iff_le _ _).trans Ideal.span_singleton_le_span_singleton

/-- `IdealDivCat R` is a strict preorder category. -/
theorem isStrictPreorderCategory_idealDivCat (R : Type u) [CommRing R] :
    IsStrictPreorderCategory (IdealDivCat R) := by
  refine ⟨fun A B => ⟨fun f g => ?_⟩, fun A B hAB hBA => ?_⟩
  · cases f
    cases g
    rfl
  · rcases hAB with ⟨f⟩
    rcases hBA with ⟨g⟩
    exact IdealDivCat.ext (le_antisymm g.down f.down)

/-- Contravariant correspondence functor `F : IdealDivCat R → IdealCat R` sending each ideal `A`
to itself in `IdealCat R` and each divisibility morphism `A ⟶ B` (`B.val ≤ A.val`) to the
canonical inclusion `j_{(B, A)} : B ⟶ A`. -/
def idealCorrespondenceContravariantFunctor (R : Type u) [CommRing R] :
    ContravariantFunctor (IdealDivCat R) (IdealCat R) where
  obj A := IdealCat.of A.val
  map f := idealInclusion f.down
  map_id A := idealInclusion_id (IdealCat.of A.val)
  map_comp f g := (idealInclusion_comp g.down f.down).symm

@[simp]
theorem idealCorrespondenceContravariantFunctor_obj {R : Type u} [CommRing R]
    (A : IdealDivCat R) :
    (idealCorrespondenceContravariantFunctor R).obj A = IdealCat.of A.val :=
  rfl

@[simp]
theorem idealCorrespondenceContravariantFunctor_map {R : Type u} [CommRing R]
    {A B : IdealDivCat R} (f : A ⟶ B) :
    (idealCorrespondenceContravariantFunctor R).map f = idealInclusion f.down :=
  rfl

/-- Covariant opposite-category formulation `IdealDivCat R ⥤ (IdealCat R)ᵒᵖ` of the
contravariant correspondence functor. -/
def idealCorrespondenceFunctor (R : Type u) [CommRing R] :
    IdealDivCat R ⥤ (IdealCat R)ᵒᵖ :=
  (idealCorrespondenceContravariantFunctor R).toOpFunctor

/-- The correspondence functor `IdealDivCat R ⥤ (IdealCat R)ᵒᵖ` is faithful. -/
theorem idealCorrespondenceFunctor_faithful (R : Type u) [CommRing R] :
    (idealCorrespondenceFunctor R).Faithful where
  map_injective {A B} f g _ :=
    (isStrictPreorderCategory_idealDivCat R).subsingleton_hom A B |>.elim f g

/-- Every morphism in the image of `idealCorrespondenceContravariantFunctor R` belongs to the
subobject wide subcategory `idealSubobjectSubcat R`. -/
theorem idealCorrespondenceContravariantFunctor_mem_subobject {R : Type u} [CommRing R]
    {A B : IdealDivCat R} (f : A ⟶ B) :
    idealSubobjectSubcat R ((idealCorrespondenceContravariantFunctor R).map f) :=
  ⟨f.down, rfl⟩

/-- Every morphism in `idealSubobjectSubcat R` arises uniquely as the image under
`idealCorrespondenceContravariantFunctor R` of a morphism in `IdealDivCat R`. -/
theorem idealSubobjectSubcat_existsUnique_preimage {R : Type u} [CommRing R]
    {A B : IdealDivCat R}
    (g : (idealCorrespondenceContravariantFunctor R).obj B ⟶
      (idealCorrespondenceContravariantFunctor R).obj A)
    (hg : idealSubobjectSubcat R g) :
    ∃! f : A ⟶ B, (idealCorrespondenceContravariantFunctor R).map f = g := by
  rcases hg with ⟨h, rfl⟩
  refine ⟨⟨h⟩, rfl, fun f' _ => ?_⟩
  exact (isStrictPreorderCategory_idealDivCat R).subsingleton_hom A B |>.elim f' ⟨h⟩

/-- Equivalence between morphisms `A ⟶ B` in `IdealDivCat R` and subobject inclusions
`IdealCat.of B.val ⟶ IdealCat.of A.val` in `IdealCat R`. -/
def idealCorrespondenceHomEquiv {R : Type u} [CommRing R] (A B : IdealDivCat R) :
    (A ⟶ B) ≃ { g : IdealCat.of B.val ⟶ IdealCat.of A.val // idealSubobjectSubcat R g } where
  toFun f := ⟨(idealCorrespondenceContravariantFunctor R).map f,
    idealCorrespondenceContravariantFunctor_mem_subobject f⟩
  invFun g := ⟨g.2.choose⟩
  left_inv f := (isStrictPreorderCategory_idealDivCat R).subsingleton_hom A B |>.elim _ f
  right_inv g := by
    ext1
    exact g.2.choose_spec.symm

end Correspondence

section BenchmarkExamples

/-- Non-degenerate benchmark ideal `⟨2⟩` in the principal ideal ring `ℤ`. -/
def intIdealCatTwo : IdealCat ℤ :=
  IdealCat.of (Ideal.span {(2 : ℤ)})

/-- Non-degenerate benchmark ideal `⟨6⟩` in the principal ideal ring `ℤ`. -/
def intIdealCatSix : IdealCat ℤ :=
  IdealCat.of (Ideal.span {(6 : ℤ)})

/-- Benchmark object `⟨2⟩` in `IdealDivCat ℤ`. -/
def intIdealDivTwo : IdealDivCat ℤ :=
  IdealDivCat.of (Ideal.span {(2 : ℤ)})

/-- Benchmark object `⟨6⟩` in `IdealDivCat ℤ`. -/
def intIdealDivSix : IdealDivCat ℤ :=
  IdealDivCat.of (Ideal.span {(6 : ℤ)})

/-- The divisibility morphism `⟨2⟩ ⟶ ⟨6⟩` in `IdealDivCat ℤ` witnessed by `2 ∣ 6`. -/
def intIdealDivTwoToSix : intIdealDivTwo ⟶ intIdealDivSix :=
  ⟨Ideal.span_singleton_le_span_singleton.mpr ⟨3, rfl⟩⟩

theorem intIdealDivTwo_ne_six : intIdealDivTwo ≠ intIdealDivSix := by
  intro h
  have hmem : (2 : ℤ) ∈ Ideal.span {(6 : ℤ)} := by
    have heq : Ideal.span {(2 : ℤ)} = Ideal.span {(6 : ℤ)} := congrArg IdealDivCat.val h
    rw [← heq]
    exact Ideal.subset_span rfl
  rcases Ideal.mem_span_singleton.mp hmem with ⟨k, hk⟩
  omega

theorem intIdealCorrespondence_two_six :
    (idealCorrespondenceContravariantFunctor ℤ).map intIdealDivTwoToSix =
      idealInclusion intIdealDivTwoToSix.down :=
  rfl

end BenchmarkExamples

end Papers.arxiv_2605_25184
