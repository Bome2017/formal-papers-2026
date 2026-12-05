module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Hoefnagel, N. Martins-Ferreira, M.
   Sobral, "On the zero-classes of monoid semi-congruences", arXiv:2602.14015,
   https://arxiv.org/abs/2602.14015. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.MonCat.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.GroupTheory.Congruence.Defs

/-!
# Core Definitions for Zero-Classes of Monoid Semi-Congruences

This module defines the fundamental syntactic relations, zero-classes, internal relations in
monoids and `MonCat`, submonoid properties, and the category `SubmonoidPair` of monoids equipped
with a distinguished submonoid from Sections 2–4 of M. Hoefnagel, N. Martins-Ferreira, and
M. Sobral, *On the zero-classes of monoid semi-congruences* (`arXiv:2602.14015`).

## Main declarations

- **Syntactic relations**: `syntacticRel`, `syntacticCon`, `syntacticPreorderRel`, `mRel`,
  `zeroClass`.
- **Internal relations**: `IsMulCompatible`, `IsMonoidInternalRel`, `IsMonCatInternalRel`,
  `IsRealizedInMonCat`, `IsSemiCongruence`, `IsInternalPreorder`, `IsInternalEquivalence`.
- **Submonoid classes and conditions**: `IsNormalSubmonoid`, `IsPositiveCone`, `IsClot`,
  `ConditionR`, `ConditionStar`, `IsRightHomogeneous`, `IsLeftHomogeneous`, `IsHomogeneous`,
  `IsSubmonoidGroup`, `IsConjugationClosed`.
- **Category of monoid-submonoid pairs**: `SubmonoidPair`, `SubmonoidPair.Hom`,
  `SubmonoidPair.instCategory`.

## Source correspondence

- `main.tex`, Section 2 (lines 72–134) and Section 3–4
  definitions (lines 160–376).

## Formalization notes

None in definitions; see `Papers/arxiv_2602_14015/README.md` (`## Formalization Notes`) for
Proposition 1(5), Example 2, and Section 4 statement notes.
-/

public section

namespace Papers.arxiv_2602_14015

universe u

section SyntacticRelations

variable {A : Type*}

/-- The $M$-congruence (Eilenberg's syntactic congruence) on a monoid `A` relative to a subset
`M : Set A`: `a ~_M b` iff `x * a * y ∈ M ↔ x * b * y ∈ M` for all `x, y : A`. -/
def syntacticRel [Monoid A] (M : Set A) (a b : A) : Prop :=
  ∀ x y : A, x * a * y ∈ M ↔ x * b * y ∈ M

/-- Definitional unfolding of `syntacticRel`. -/
theorem syntacticRel_def [Monoid A] (M : Set A) (a b : A) :
    syntacticRel M a b = (∀ x y : A, x * a * y ∈ M ↔ x * b * y ∈ M) := by rfl

/-- Characterization of `syntacticRel`. -/
@[simp, grind =]
theorem syntacticRel_iff [Monoid A] {M : Set A} {a b : A} :
    syntacticRel M a b ↔ ∀ x y : A, x * a * y ∈ M ↔ x * b * y ∈ M := by rfl

/-- The $M$-congruence `~_M` as a bundled `Con A` on a monoid `A`. -/
def syntacticCon [Monoid A] (M : Set A) : Con A where
  r := syntacticRel M
  iseqv :=
    { refl := fun a x y ↦ Iff.rfl
      symm := fun h x y ↦ (h x y).symm
      trans := fun h₁ h₂ x y ↦ (h₁ x y).trans (h₂ x y) }
  mul' := fun {w x y z} h₁ h₂ a b ↦ by
    have h₁' := h₁ a (y * b)
    have h₂' := h₂ (a * x) b
    simp only [mul_assoc] at h₁' h₂' ⊢
    exact h₁'.trans h₂'

/-- Definitional unfolding of `syntacticCon`. -/
theorem syntacticCon_def [Monoid A] (M : Set A) :
    (syntacticCon M : A → A → Prop) = syntacticRel M := by rfl

/-- Elementwise characterization of `syntacticCon M`. -/
@[simp, grind =]
theorem syntacticCon_apply [Monoid A] {M : Set A} {a b : A} :
    syntacticCon M a b ↔ ∀ x y : A, x * a * y ∈ M ↔ x * b * y ∈ M := by rfl

/-- The $M$-preorder (Pin's syntactic preorder) on a monoid `A` relative to a subset `M : Set A`:
`a ≤_M b` iff `x * a * y ∈ M → x * b * y ∈ M` for all `x, y : A`. -/
def syntacticPreorderRel [Monoid A] (M : Set A) (a b : A) : Prop :=
  ∀ x y : A, x * a * y ∈ M → x * b * y ∈ M

/-- Definitional unfolding of `syntacticPreorderRel`. -/
theorem syntacticPreorderRel_def [Monoid A] (M : Set A) (a b : A) :
    syntacticPreorderRel M a b = (∀ x y : A, x * a * y ∈ M → x * b * y ∈ M) := by rfl

/-- Characterization of `syntacticPreorderRel`. -/
@[simp, grind =]
theorem syntacticPreorderRel_iff [Monoid A] {M : Set A} {a b : A} :
    syntacticPreorderRel M a b ↔ ∀ x y : A, x * a * y ∈ M → x * b * y ∈ M := by rfl

/-- The $M$-relation `R_M` on a monoid `A` relative to a subset `M : Set A`:
`a R_M b` iff `x * a * y = 1 → x * b * y ∈ M` for all `x, y : A`. -/
def mRel [Monoid A] (M : Set A) (a b : A) : Prop :=
  ∀ x y : A, x * a * y = 1 → x * b * y ∈ M

/-- Definitional unfolding of `mRel`. -/
theorem mRel_def [Monoid A] (M : Set A) (a b : A) :
    mRel M a b = (∀ x y : A, x * a * y = 1 → x * b * y ∈ M) := by rfl

/-- Characterization of `mRel`. -/
@[simp, grind =]
theorem mRel_iff [Monoid A] {M : Set A} {a b : A} :
    mRel M a b ↔ ∀ x y : A, x * a * y = 1 → x * b * y ∈ M := by rfl

/-- The zero-class `[1]_S = {u ∈ A | S 1 u}` of a binary relation `S` on a pointed type `A`. -/
def zeroClass [One A] (S : A → A → Prop) : Set A :=
  {u | S 1 u}

/-- Definitional unfolding of `zeroClass`. -/
theorem zeroClass_def [One A] (S : A → A → Prop) :
    zeroClass S = {u | S 1 u} := by rfl

/-- Membership in `zeroClass S`. -/
@[simp, grind =]
theorem mem_zeroClass_iff [One A] {S : A → A → Prop} {u : A} :
    u ∈ zeroClass S ↔ S 1 u := by rfl

end SyntacticRelations

section InternalRelations

open CategoryTheory

variable {A : Type*}

/-- A binary relation `S` on `A` is compatible with multiplication when `S a b` and `S a' b'`
imply `S (a * a') (b * b')`. -/
def IsMulCompatible [Mul A] (S : A → A → Prop) : Prop :=
  ∀ ⦃a b a' b' : A⦄, S a b → S a' b' → S (a * a') (b * b')

/-- Definitional unfolding of `IsMulCompatible`. -/
theorem isMulCompatible_def [Mul A] (S : A → A → Prop) :
    IsMulCompatible S = (∀ ⦃a b a' b' : A⦄, S a b → S a' b' → S (a * a') (b * b')) := by rfl

/-- Characterization of `IsMulCompatible`. -/
@[simp, grind =]
theorem isMulCompatible_iff [Mul A] {S : A → A → Prop} :
    IsMulCompatible S ↔ ∀ ⦃a b a' b' : A⦄, S a b → S a' b' → S (a * a') (b * b') := by rfl

/-- A binary relation `S` on a monoid (or `MulOneClass`) `A` is an internal relation in the
category of monoids when `{(a, b) | S a b}` is a submonoid of `A × A`, i.e., `S 1 1` and
`IsMulCompatible S`. -/
def IsMonoidInternalRel [MulOneClass A] (S : A → A → Prop) : Prop :=
  S 1 1 ∧ IsMulCompatible S

/-- Definitional unfolding of `IsMonoidInternalRel`. -/
theorem isMonoidInternalRel_def [MulOneClass A] (S : A → A → Prop) :
    IsMonoidInternalRel S = (S 1 1 ∧ IsMulCompatible S) := by rfl

/-- Characterization of `IsMonoidInternalRel`. -/
@[simp, grind =]
theorem isMonoidInternalRel_iff [MulOneClass A] {S : A → A → Prop} :
    IsMonoidInternalRel S ↔ S 1 1 ∧ IsMulCompatible S := by rfl

/-- Reflexivity at `1` for an internal relation in `Monoid`. -/
theorem IsMonoidInternalRel.one [MulOneClass A] {S : A → A → Prop}
    (hS : IsMonoidInternalRel S) : S 1 1 := hS.1

/-- Multiplication compatibility of an internal relation in `Monoid`. -/
theorem IsMonoidInternalRel.mul [MulOneClass A] {S : A → A → Prop}
    (hS : IsMonoidInternalRel S) : IsMulCompatible S := hS.2

/-- Construct `IsMonoidInternalRel` from `S 1 1` and multiplication compatibility. -/
theorem IsMonoidInternalRel.mk [MulOneClass A] {S : A → A → Prop} (h1 : S 1 1)
    (hmul : IsMulCompatible S) : IsMonoidInternalRel S := ⟨h1, hmul⟩

/-- View an internal relation `S` on `A` as a `Submonoid (A × A)`. -/
def relSubmonoid [MulOneClass A] {S : A → A → Prop} (hS : IsMonoidInternalRel S) :
    Submonoid (A × A) where
  carrier := {p | S p.1 p.2}
  one_mem' := hS.1
  mul_mem' ha hb := hS.2 ha hb

/-- Membership in `relSubmonoid hS`. -/
@[simp, grind =]
theorem mem_relSubmonoid_iff [MulOneClass A] {S : A → A → Prop} (hS : IsMonoidInternalRel S)
    {p : A × A} : p ∈ relSubmonoid hS ↔ S p.1 p.2 := by rfl

/-- A parallel pair `r₁, r₂ : R ⟶ X` in `MonCat` is an internal relation on `X` when it is
jointly monomorphic in `MonCat`. -/
def IsMonCatInternalRel {R X : MonCat.{u}} (r₁ r₂ : R ⟶ X) : Prop :=
  ∀ ⦃W : MonCat.{u}⦄ {f g : W ⟶ R}, f ≫ r₁ = g ≫ r₁ → f ≫ r₂ = g ≫ r₂ → f = g

/-- Definitional unfolding of `IsMonCatInternalRel`. -/
theorem isMonCatInternalRel_def {R X : MonCat.{u}} (r₁ r₂ : R ⟶ X) :
    IsMonCatInternalRel r₁ r₂ =
      (∀ ⦃W : MonCat.{u}⦄ {f g : W ⟶ R}, f ≫ r₁ = g ≫ r₁ → f ≫ r₂ = g ≫ r₂ → f = g) := by rfl

/-- Characterization of `IsMonCatInternalRel`. -/
@[simp, grind =]
theorem isMonCatInternalRel_iff {R X : MonCat.{u}} (r₁ r₂ : R ⟶ X) :
    IsMonCatInternalRel r₁ r₂ ↔
      ∀ ⦃W : MonCat.{u}⦄ {f g : W ⟶ R}, f ≫ r₁ = g ≫ r₁ → f ≫ r₂ = g ≫ r₂ → f = g := by rfl

/-- A binary relation `S` on `X : MonCat.{u}` is realized as an internal relation in `MonCat` when
it is the joint image of a jointly monomorphic pair `r₁, r₂ : R ⟶ X` in `MonCat`. -/
def IsRealizedInMonCat {X : MonCat.{u}} (S : X → X → Prop) : Prop :=
  ∃ (R : MonCat.{u}) (r₁ r₂ : R ⟶ X),
    IsMonCatInternalRel r₁ r₂ ∧ ∀ a b : X, S a b ↔ ∃ z : R, r₁ z = a ∧ r₂ z = b

/-- Definitional unfolding of `IsRealizedInMonCat`. -/
theorem isRealizedInMonCat_def {X : MonCat.{u}} (S : X → X → Prop) :
    IsRealizedInMonCat S =
      (∃ (R : MonCat.{u}) (r₁ r₂ : R ⟶ X),
        IsMonCatInternalRel r₁ r₂ ∧ ∀ a b : X, S a b ↔ ∃ z : R, r₁ z = a ∧ r₂ z = b) := by rfl

/-- Characterization of `IsRealizedInMonCat`. -/
theorem isRealizedInMonCat_iff {X : MonCat.{u}} {S : X → X → Prop} :
    IsRealizedInMonCat S ↔
      ∃ (R : MonCat.{u}) (r₁ r₂ : R ⟶ X),
        IsMonCatInternalRel r₁ r₂ ∧ ∀ a b : X, S a b ↔ ∃ z : R, r₁ z = a ∧ r₂ z = b := by rfl

/-- A binary relation `S` on `A` is a *semi-congruence* (internal reflexive relation) when it is
reflexive and an internal relation in `Monoid` (equivalently, reflexive and multiplication-
compatible). -/
def IsSemiCongruence [MulOneClass A] (S : A → A → Prop) : Prop :=
  (∀ a : A, S a a) ∧ IsMonoidInternalRel S

/-- Definitional unfolding of `IsSemiCongruence`. -/
theorem isSemiCongruence_def [MulOneClass A] (S : A → A → Prop) :
    IsSemiCongruence S = ((∀ a : A, S a a) ∧ IsMonoidInternalRel S) := by rfl

/-- Characterization of `IsSemiCongruence`. -/
@[simp, grind =]
theorem isSemiCongruence_iff [MulOneClass A] {S : A → A → Prop} :
    IsSemiCongruence S ↔ (∀ a : A, S a a) ∧ IsMulCompatible S :=
  ⟨fun ⟨hr, _, hm⟩ ↦ ⟨hr, hm⟩, fun ⟨hr, hm⟩ ↦ ⟨hr, hr 1, hm⟩⟩

/-- Construct a semi-congruence from reflexivity and `IsMonoidInternalRel`. -/
theorem IsSemiCongruence.mk [MulOneClass A] {S : A → A → Prop} (hrefl : ∀ a : A, S a a)
    (hint : IsMonoidInternalRel S) : IsSemiCongruence S := ⟨hrefl, hint⟩

/-- Reflexivity of a semi-congruence. -/
theorem IsSemiCongruence.refl [MulOneClass A] {S : A → A → Prop} (hS : IsSemiCongruence S)
    (a : A) : S a a := hS.1 a

/-- Multiplication compatibility of a semi-congruence. -/
theorem IsSemiCongruence.mul [MulOneClass A] {S : A → A → Prop} (hS : IsSemiCongruence S)
    {a b a' b' : A} (hab : S a b) (ha'b' : S a' b') : S (a * a') (b * b') := hS.2.2 hab ha'b'

/-- Internal-relation property of a semi-congruence. -/
theorem IsSemiCongruence.internal [MulOneClass A] {S : A → A → Prop}
    (hS : IsSemiCongruence S) : IsMonoidInternalRel S := hS.2

/-- A binary relation `P` on `A` is an *internal preorder* when it is reflexive, transitive, and an
internal relation in `Monoid`. -/
def IsInternalPreorder [MulOneClass A] (P : A → A → Prop) : Prop :=
  (∀ a : A, P a a) ∧ (∀ ⦃a b c : A⦄, P a b → P b c → P a c) ∧ IsMonoidInternalRel P

/-- Definitional unfolding of `IsInternalPreorder`. -/
theorem isInternalPreorder_def [MulOneClass A] (P : A → A → Prop) :
    IsInternalPreorder P =
      ((∀ a : A, P a a) ∧ (∀ ⦃a b c : A⦄, P a b → P b c → P a c) ∧ IsMonoidInternalRel P) := by
  rfl

/-- Characterization of `IsInternalPreorder`. -/
@[simp, grind =]
theorem isInternalPreorder_iff [MulOneClass A] {P : A → A → Prop} :
    IsInternalPreorder P ↔
      (∀ a : A, P a a) ∧ (∀ ⦃a b c : A⦄, P a b → P b c → P a c) ∧ IsMulCompatible P :=
  ⟨fun ⟨hr, ht, _, hm⟩ ↦ ⟨hr, ht, hm⟩, fun ⟨hr, ht, hm⟩ ↦ ⟨hr, ht, hr 1, hm⟩⟩

/-- Construct an internal preorder from reflexivity, transitivity, and `IsMonoidInternalRel`. -/
theorem IsInternalPreorder.mk [MulOneClass A] {P : A → A → Prop} (hrefl : ∀ a : A, P a a)
    (htrans : ∀ ⦃a b c : A⦄, P a b → P b c → P a c) (hint : IsMonoidInternalRel P) :
    IsInternalPreorder P := ⟨hrefl, htrans, hint⟩

/-- Reflexivity of an internal preorder. -/
theorem IsInternalPreorder.refl [MulOneClass A] {P : A → A → Prop} (hP : IsInternalPreorder P)
    (a : A) : P a a := hP.1 a

/-- Transitivity of an internal preorder. -/
theorem IsInternalPreorder.trans [MulOneClass A] {P : A → A → Prop} (hP : IsInternalPreorder P)
    {a b c : A} (hab : P a b) (hbc : P b c) : P a c := hP.2.1 hab hbc

/-- Multiplication compatibility of an internal preorder. -/
theorem IsInternalPreorder.mul [MulOneClass A] {P : A → A → Prop} (hP : IsInternalPreorder P)
    {a b a' b' : A} (hab : P a b) (ha'b' : P a' b') : P (a * a') (b * b') := hP.2.2.2 hab ha'b'

/-- Internal-relation property of an internal preorder. -/
theorem IsInternalPreorder.internal [MulOneClass A] {P : A → A → Prop}
    (hP : IsInternalPreorder P) : IsMonoidInternalRel P := hP.2.2

/-- Every internal preorder is a semi-congruence. -/
theorem IsInternalPreorder.isSemiCongruence [MulOneClass A] {P : A → A → Prop}
    (hP : IsInternalPreorder P) : IsSemiCongruence P :=
  ⟨hP.1, hP.2.2⟩

/-- A binary relation `E` on `A` is an *internal equivalence relation* (congruence) when it is an
equivalence relation and an internal relation in `Monoid`. -/
def IsInternalEquivalence [MulOneClass A] (E : A → A → Prop) : Prop :=
  Equivalence E ∧ IsMonoidInternalRel E

/-- Definitional unfolding of `IsInternalEquivalence`. -/
theorem isInternalEquivalence_def [MulOneClass A] (E : A → A → Prop) :
    IsInternalEquivalence E = (Equivalence E ∧ IsMonoidInternalRel E) := by rfl

/-- Characterization of `IsInternalEquivalence`. -/
@[simp, grind =]
theorem isInternalEquivalence_iff [MulOneClass A] {E : A → A → Prop} :
    IsInternalEquivalence E ↔ Equivalence E ∧ IsMulCompatible E :=
  ⟨fun ⟨he, _, hm⟩ ↦ ⟨he, hm⟩, fun ⟨he, hm⟩ ↦ ⟨he, he.refl 1, hm⟩⟩

/-- Construct an internal equivalence relation from `Equivalence` and `IsMonoidInternalRel`. -/
theorem IsInternalEquivalence.mk [MulOneClass A] {E : A → A → Prop} (heqv : Equivalence E)
    (hint : IsMonoidInternalRel E) : IsInternalEquivalence E := ⟨heqv, hint⟩

/-- Underlying equivalence relation of an internal equivalence relation. -/
theorem IsInternalEquivalence.equiv [MulOneClass A] {E : A → A → Prop}
    (hE : IsInternalEquivalence E) : Equivalence E := hE.1

/-- Reflexivity of an internal equivalence relation. -/
theorem IsInternalEquivalence.refl [MulOneClass A] {E : A → A → Prop}
    (hE : IsInternalEquivalence E) (a : A) : E a a := hE.1.refl a

/-- Symmetry of an internal equivalence relation. -/
theorem IsInternalEquivalence.symm [MulOneClass A] {E : A → A → Prop}
    (hE : IsInternalEquivalence E) {a b : A} (hab : E a b) : E b a := hE.1.symm hab

/-- Transitivity of an internal equivalence relation. -/
theorem IsInternalEquivalence.trans [MulOneClass A] {E : A → A → Prop}
    (hE : IsInternalEquivalence E) {a b c : A} (hab : E a b) (hbc : E b c) : E a c :=
  hE.1.trans hab hbc

/-- Multiplication compatibility of an internal equivalence relation. -/
theorem IsInternalEquivalence.mul [MulOneClass A] {E : A → A → Prop}
    (hE : IsInternalEquivalence E) {a b a' b' : A} (hab : E a b) (ha'b' : E a' b') :
    E (a * a') (b * b') := hE.2.2 hab ha'b'

/-- Internal-relation property of an internal equivalence relation. -/
theorem IsInternalEquivalence.internal [MulOneClass A] {E : A → A → Prop}
    (hE : IsInternalEquivalence E) : IsMonoidInternalRel E := hE.2

/-- Every `Con A` is an internal equivalence relation. -/
theorem Con.isInternalEquivalence [MulOneClass A] (E : Con A) :
    IsInternalEquivalence (fun a b : A ↦ E a b) :=
  ⟨E.toSetoid.iseqv, E.refl 1, fun _ _ _ _ h₁ h₂ ↦ E.mul h₁ h₂⟩

/-- Package an internal equivalence relation as a Mathlib `Con A`. -/
def IsInternalEquivalence.toCon [MulOneClass A] {E : A → A → Prop}
    (hE : IsInternalEquivalence E) : Con A where
  r := E
  iseqv := hE.1
  mul' h₁ h₂ := hE.2.2 h₁ h₂

/-- Membership in `IsInternalEquivalence.toCon`. -/
@[simp, grind =]
theorem IsInternalEquivalence.toCon_apply [MulOneClass A] {E : A → A → Prop}
    (hE : IsInternalEquivalence E) (a b : A) : hE.toCon a b ↔ E a b := by rfl

/-- Every internal equivalence relation is an internal preorder. -/
theorem IsInternalEquivalence.isInternalPreorder [MulOneClass A] {E : A → A → Prop}
    (hE : IsInternalEquivalence E) : IsInternalPreorder E :=
  ⟨hE.1.refl, fun _ _ _ h₁ h₂ ↦ hE.1.trans h₁ h₂, hE.2⟩

end InternalRelations

section SubmonoidConditions

variable {A : Type*}

/-- A submonoid `M` of `A` is *normal* if it is the zero-class `[1]_E` of some congruence
`E : Con A`. -/
def IsNormalSubmonoid [MulOneClass A] (M : Submonoid A) : Prop :=
  ∃ E : Con A, (M : Set A) = zeroClass (fun a b ↦ E a b)

/-- Definitional unfolding of `IsNormalSubmonoid`. -/
theorem isNormalSubmonoid_def [MulOneClass A] (M : Submonoid A) :
    IsNormalSubmonoid M = (∃ E : Con A, (M : Set A) = zeroClass (fun a b ↦ E a b)) := by rfl

/-- Characterization of `IsNormalSubmonoid`. -/
@[simp, grind =]
theorem isNormalSubmonoid_iff [MulOneClass A] {M : Submonoid A} :
    IsNormalSubmonoid M ↔ ∃ E : Con A, (M : Set A) = zeroClass (fun a b ↦ E a b) := by rfl

/-- Construct `IsNormalSubmonoid M` from a witnessing congruence `E`. -/
theorem IsNormalSubmonoid.mk [MulOneClass A] {M : Submonoid A} (E : Con A)
    (hE : (M : Set A) = zeroClass (fun a b ↦ E a b)) : IsNormalSubmonoid M := ⟨E, hE⟩

/-- A submonoid `M` of `A` is a *positive cone* if it is the zero-class `[1]_P` of some internal
preorder `P`. -/
def IsPositiveCone [MulOneClass A] (M : Submonoid A) : Prop :=
  ∃ P : A → A → Prop, IsInternalPreorder P ∧ (M : Set A) = zeroClass P

/-- Definitional unfolding of `IsPositiveCone`. -/
theorem isPositiveCone_def [MulOneClass A] (M : Submonoid A) :
    IsPositiveCone M =
      (∃ P : A → A → Prop, IsInternalPreorder P ∧ (M : Set A) = zeroClass P) := by rfl

/-- Characterization of `IsPositiveCone`. -/
@[simp, grind =]
theorem isPositiveCone_iff [MulOneClass A] {M : Submonoid A} :
    IsPositiveCone M ↔ ∃ P : A → A → Prop, IsInternalPreorder P ∧ (M : Set A) = zeroClass P := by
  rfl

/-- Construct `IsPositiveCone M` from a witnessing internal preorder `P`. -/
theorem IsPositiveCone.mk [MulOneClass A] {M : Submonoid A} (P : A → A → Prop)
    (hP : IsInternalPreorder P) (hEq : (M : Set A) = zeroClass P) : IsPositiveCone M :=
  ⟨P, hP, hEq⟩

/-- A submonoid `M` of `A` is a *clot* if it is the zero-class `[1]_S` of some semi-congruence
(internal reflexive relation) `S`. -/
def IsClot [MulOneClass A] (M : Submonoid A) : Prop :=
  ∃ S : A → A → Prop, IsSemiCongruence S ∧ (M : Set A) = zeroClass S

/-- Definitional unfolding of `IsClot`. -/
theorem isClot_def [MulOneClass A] (M : Submonoid A) :
    IsClot M = (∃ S : A → A → Prop, IsSemiCongruence S ∧ (M : Set A) = zeroClass S) := by rfl

/-- Characterization of `IsClot`. -/
@[simp, grind =]
theorem isClot_iff [MulOneClass A] {M : Submonoid A} :
    IsClot M ↔ ∃ S : A → A → Prop, IsSemiCongruence S ∧ (M : Set A) = zeroClass S := by rfl

/-- Construct `IsClot M` from a witnessing semi-congruence `S`. -/
theorem IsClot.mk [MulOneClass A] {M : Submonoid A} (S : A → A → Prop)
    (hS : IsSemiCongruence S) (hEq : (M : Set A) = zeroClass S) : IsClot M :=
  ⟨S, hS, hEq⟩

/-- Condition `(R)` for a submonoid `M` of a monoid `A`: whenever `x * y = 1` and `u ∈ M`,
we have `x * u * y ∈ M`. -/
def ConditionR [Monoid A] (M : Submonoid A) : Prop :=
  ∀ x y : A, ∀ u ∈ M, x * y = 1 → x * u * y ∈ M

/-- Definitional unfolding of `ConditionR`. -/
theorem conditionR_def [Monoid A] (M : Submonoid A) :
    ConditionR M = (∀ x y : A, ∀ u ∈ M, x * y = 1 → x * u * y ∈ M) := by rfl

/-- Characterization of `ConditionR`. -/
@[simp, grind =]
theorem conditionR_iff [Monoid A] {M : Submonoid A} :
    ConditionR M ↔ ∀ x y : A, ∀ u ∈ M, x * y = 1 → x * u * y ∈ M := by rfl

/-- Condition `(*)` for a submonoid `M` of a monoid `A`: whenever `x * y = 1`, `x * s ∈ M`, and
`t * y ∈ M`, we have `t * s ∈ M`. -/
def ConditionStar [Monoid A] (M : Submonoid A) : Prop :=
  ∀ x y s t : A, x * y = 1 → x * s ∈ M → t * y ∈ M → t * s ∈ M

/-- Definitional unfolding of `ConditionStar`. -/
theorem conditionStar_def [Monoid A] (M : Submonoid A) :
    ConditionStar M = (∀ x y s t : A, x * y = 1 → x * s ∈ M → t * y ∈ M → t * s ∈ M) := by rfl

/-- Characterization of `ConditionStar`. -/
@[simp, grind =]
theorem conditionStar_iff [Monoid A] {M : Submonoid A} :
    ConditionStar M ↔ ∀ x y s t : A, x * y = 1 → x * s ∈ M → t * y ∈ M → t * s ∈ M := by rfl

/-- A submonoid `M` of `A` is *right homogeneous* if `a * M ⊆ M * a` for every `a : A`. -/
def IsRightHomogeneous [MulOneClass A] (M : Submonoid A) : Prop :=
  ∀ a : A, ∀ u ∈ M, ∃ v ∈ M, a * u = v * a

/-- Definitional unfolding of `IsRightHomogeneous`. -/
theorem isRightHomogeneous_def [MulOneClass A] (M : Submonoid A) :
    IsRightHomogeneous M = (∀ a : A, ∀ u ∈ M, ∃ v ∈ M, a * u = v * a) := by rfl

/-- Characterization of `IsRightHomogeneous`. -/
@[simp, grind =]
theorem isRightHomogeneous_iff [MulOneClass A] {M : Submonoid A} :
    IsRightHomogeneous M ↔ ∀ a : A, ∀ u ∈ M, ∃ v ∈ M, a * u = v * a := by rfl

/-- A submonoid `M` of `A` is *left homogeneous* if `M * a ⊆ a * M` for every `a : A`. -/
def IsLeftHomogeneous [MulOneClass A] (M : Submonoid A) : Prop :=
  ∀ a : A, ∀ u ∈ M, ∃ v ∈ M, u * a = a * v

/-- Definitional unfolding of `IsLeftHomogeneous`. -/
theorem isLeftHomogeneous_def [MulOneClass A] (M : Submonoid A) :
    IsLeftHomogeneous M = (∀ a : A, ∀ u ∈ M, ∃ v ∈ M, u * a = a * v) := by rfl

/-- Characterization of `IsLeftHomogeneous`. -/
@[simp, grind =]
theorem isLeftHomogeneous_iff [MulOneClass A] {M : Submonoid A} :
    IsLeftHomogeneous M ↔ ∀ a : A, ∀ u ∈ M, ∃ v ∈ M, u * a = a * v := by rfl

/-- A submonoid `M` of `A` is *homogeneous* if it is both left and right homogeneous
(`M * a = a * M` for all `a : A`). -/
def IsHomogeneous [MulOneClass A] (M : Submonoid A) : Prop :=
  IsLeftHomogeneous M ∧ IsRightHomogeneous M

/-- Definitional unfolding of `IsHomogeneous`. -/
theorem isHomogeneous_def [MulOneClass A] (M : Submonoid A) :
    IsHomogeneous M = (IsLeftHomogeneous M ∧ IsRightHomogeneous M) := by rfl

/-- Characterization of `IsHomogeneous`. -/
@[simp, grind =]
theorem isHomogeneous_iff [MulOneClass A] {M : Submonoid A} :
    IsHomogeneous M ↔ IsLeftHomogeneous M ∧ IsRightHomogeneous M := by rfl

/-- Construct `IsHomogeneous M` from left and right homogeneity. -/
theorem IsHomogeneous.mk [MulOneClass A] {M : Submonoid A} (hl : IsLeftHomogeneous M)
    (hr : IsRightHomogeneous M) : IsHomogeneous M := ⟨hl, hr⟩

/-- Left homogeneity of a homogeneous submonoid. -/
theorem IsHomogeneous.left [MulOneClass A] {M : Submonoid A} (hM : IsHomogeneous M) :
    IsLeftHomogeneous M := hM.1

/-- Right homogeneity of a homogeneous submonoid. -/
theorem IsHomogeneous.right [MulOneClass A] {M : Submonoid A} (hM : IsHomogeneous M) :
    IsRightHomogeneous M := hM.2

/-- A monoid `A` *is a group* when every element admits a two-sided inverse (`IsUnit`). -/
def IsMonoidGroup (A : Type*) [Monoid A] : Prop :=
  ∀ a : A, ∃ b : A, a * b = 1 ∧ b * a = 1

/-- Definitional unfolding of `IsMonoidGroup`. -/
theorem isMonoidGroup_def (A : Type*) [Monoid A] :
    IsMonoidGroup A = (∀ a : A, ∃ b : A, a * b = 1 ∧ b * a = 1) := by rfl

/-- Characterization of `IsMonoidGroup`. -/
@[simp, grind =]
theorem isMonoidGroup_iff (A : Type*) [Monoid A] :
    IsMonoidGroup A ↔ ∀ a : A, ∃ b : A, a * b = 1 ∧ b * a = 1 := by rfl

/-- A monoid `A` satisfies `IsMonoidGroup A` if and only if every element is a unit. -/
theorem isMonoidGroup_iff_forall_isUnit (A : Type*) [Monoid A] :
    IsMonoidGroup A ↔ ∀ a : A, IsUnit a := by
  simp only [isMonoidGroup_iff, isUnit_iff_exists]

/-- A submonoid `M` of `A` *is a group* when every `u ∈ M` admits a two-sided inverse in `M`. -/
def IsSubmonoidGroup [Monoid A] (M : Submonoid A) : Prop :=
  ∀ u ∈ M, ∃ v ∈ M, u * v = 1 ∧ v * u = 1

/-- Definitional unfolding of `IsSubmonoidGroup`. -/
theorem isSubmonoidGroup_def [Monoid A] (M : Submonoid A) :
    IsSubmonoidGroup M = (∀ u ∈ M, ∃ v ∈ M, u * v = 1 ∧ v * u = 1) := by rfl

/-- Characterization of `IsSubmonoidGroup`. -/
@[simp, grind =]
theorem isSubmonoidGroup_iff [Monoid A] {M : Submonoid A} :
    IsSubmonoidGroup M ↔ ∀ u ∈ M, ∃ v ∈ M, u * v = 1 ∧ v * u = 1 := by rfl

/-- A submonoid `M` of a group `A` is closed under conjugation when `g * u * g⁻¹ ∈ M` for all
`g : A` and `u ∈ M`. -/
def IsConjugationClosed [Group A] (M : Submonoid A) : Prop :=
  ∀ g : A, ∀ u ∈ M, g * u * g⁻¹ ∈ M

/-- Definitional unfolding of `IsConjugationClosed`. -/
theorem isConjugationClosed_def [Group A] (M : Submonoid A) :
    IsConjugationClosed M = (∀ g : A, ∀ u ∈ M, g * u * g⁻¹ ∈ M) := by rfl

/-- Characterization of `IsConjugationClosed`. -/
@[simp, grind =]
theorem isConjugationClosed_iff [Group A] {M : Submonoid A} :
    IsConjugationClosed M ↔ ∀ g : A, ∀ u ∈ M, g * u * g⁻¹ ∈ M := by rfl

/-- Right divisibility preorder induced by `M`: `a ≤_r b` iff `b ∈ M * a`. -/
def rightDivPreorder [Mul A] (M : Set A) (a b : A) : Prop :=
  ∃ u ∈ M, b = u * a

/-- Definitional unfolding of `rightDivPreorder`. -/
theorem rightDivPreorder_def [Mul A] (M : Set A) (a b : A) :
    rightDivPreorder M a b = (∃ u ∈ M, b = u * a) := by rfl

/-- Characterization of `rightDivPreorder`. -/
@[simp, grind =]
theorem rightDivPreorder_iff [Mul A] {M : Set A} {a b : A} :
    rightDivPreorder M a b ↔ ∃ u ∈ M, b = u * a := by rfl

/-- Left divisibility preorder induced by `M`: `a ≤_l b` iff `b ∈ a * M`. -/
def leftDivPreorder [Mul A] (M : Set A) (a b : A) : Prop :=
  ∃ u ∈ M, b = a * u

/-- Definitional unfolding of `leftDivPreorder`. -/
theorem leftDivPreorder_def [Mul A] (M : Set A) (a b : A) :
    leftDivPreorder M a b = (∃ u ∈ M, b = a * u) := by rfl

/-- Characterization of `leftDivPreorder`. -/
@[simp, grind =]
theorem leftDivPreorder_iff [Mul A] {M : Set A} {a b : A} :
    leftDivPreorder M a b ↔ ∃ u ∈ M, b = a * u := by rfl

end SubmonoidConditions

section CategoryC

open CategoryTheory

/-- An object of the category `𝒞` of monoid–submonoid pairs `(A, M)`, where `A` is a monoid in
`MonCat` and `M : Submonoid A`. -/
@[ext]
structure SubmonoidPair : Type (u + 1) where
  /-- The underlying monoid object in `MonCat`. -/
  obj : MonCat.{u}
  /-- The distinguished submonoid of `obj`. -/
  sub : Submonoid obj

namespace SubmonoidPair

/-- Morphisms in `SubmonoidPair`: monoid homomorphisms `f : P.obj ⟶ Q.obj` mapping `P.sub` into
`Q.sub`. -/
@[ext]
structure Hom (P Q : SubmonoidPair.{u}) : Type u where
  /-- The underlying morphism in `MonCat`. -/
  hom : P.obj ⟶ Q.obj
  /-- Preservation of the distinguished submonoid. -/
  maps_sub' : P.sub ≤ Q.sub.comap hom.hom

/-- Membership transport along a `SubmonoidPair.Hom`. -/
theorem Hom.maps_sub {P Q : SubmonoidPair.{u}} (f : Hom P Q) {x : P.obj} (hx : x ∈ P.sub) :
    f.hom x ∈ Q.sub :=
  f.maps_sub' hx

/-- Category instance on `SubmonoidPair` (`𝒞`). -/
instance instCategory : Category.{u} SubmonoidPair.{u} where
  Hom := Hom
  id P := ⟨𝟙 P.obj, fun _ hx ↦ hx⟩
  comp f g := ⟨f.hom ≫ g.hom, fun _ hx ↦ g.maps_sub' (f.maps_sub' hx)⟩
  id_comp f := by ext1; simp
  comp_id f := by ext1; simp
  assoc f g h := by ext1; simp

/-- The identity morphism in `SubmonoidPair` has underlying map `𝟙 P.obj`. -/
@[simp]
theorem id_hom (P : SubmonoidPair.{u}) : (𝟙 P : Hom P P).hom = 𝟙 P.obj := by rfl

/-- Composition in `SubmonoidPair` acts by composition on underlying `MonCat` morphisms. -/
@[simp]
theorem comp_hom {P Q R : SubmonoidPair.{u}} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).hom = f.hom ≫ g.hom := by rfl

/-- Construct a `SubmonoidPair` from a type `A` with `[Monoid A]` and `M : Submonoid A`. -/
abbrev of (A : Type u) [Monoid A] (M : Submonoid A) : SubmonoidPair.{u} :=
  ⟨MonCat.of A, M⟩

end SubmonoidPair

end CategoryC

end Papers.arxiv_2602_14015
