module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Misselbeck-Wessel, Iosif Petrakis,
   "Constructive Stone representations for separated swap and Boolean algebras",
   arXiv:2606.08176, https://arxiv.org/abs/2606.08176. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Notation

/-!
# Extensional and Complemented Subsets in Bishop Set Theory

Sections 2 and 3 of Daniel Misselbeck-Wessel and Iosif Petrakis, *Constructive Stone
representations for separated swap and Boolean algebras* (`arXiv:2606.08176`), formalized under
standard Lean axioms using bundled Bishop setoids (`BSet`, `SetIneq`, `SetExtIneq`).

## Main declarations
- `BSet`, `BMap`, `BSetEquiv`: Bishop sets, functions, embeddings, surjections, `𝔽(X, Y)`,
  equivalences (`=_{𝕍_0}`), and the category `(Set, Fun)`.
- `Ineq1`..`Ineq6`, `IsApartness`, `PreSetExtIneq`, `SetIneq`, `SetExtIneq`, `StrExtMap`:
  inequality axioms, `isApartness_imp_ineq2`, strongly extensional maps, product/function-space
  inequalities, and categories `(SetIneq, StrExtFun)` and `(SetExtIneq, StrExtFun)`.
- `ExtSet`, `strongCompl`, `weakCompl`, `strongEmpty`, `weakEmpty`, `twoSet`, `TwoElem`:
  extensional subsets, strong/weak complements and empty subsets, and Boolean operations on `𝔻2`.
- `ComplSet`: complemented subsets `(A¹, A⁰)`, `charMap`, type-(II) `(⊔, ⊓, -, -)` and type-(I)
  `(union1, inter1)` operations, `zeroX`, `oneX`, `zeroOf`, `oneOf`, and their algebraic laws.

## Source correspondence
- Section 2: `\label{def: function}`, `\label{def: extempty}`.
- Section 3: `\label{def: extapartsubsets}`, `\label{prp: isswapa1}`.

## Formalization Notes
1. Symmetry (`Ineq4`) is omitted from `\label{def: apartness}` for `SetIneq` in `arXiv:2606.08176`
   but used in `\label{def: opers}` (`-𝑨`), `\label{rem: seops}`(i), and `\label{prp: extcompl2}`.
   Here `SetIneq` includes `Ineq4`, while `PreSetExtIneq` records `Ineq1` and `Ineq2` alone.
2. In `\label{prp: isswapa1}`(v)–(vi) (`arXiv:2606.08176`), type-(II) operations satisfy
   `0_𝑿 ∧ 𝑨 = 0_𝑨` and `1_𝑿 ∨ 𝑨 = 1_𝑨` (equaling `0_𝑿`/`1_𝑿` iff `𝑨` is total), whereas
   `inter1 0_𝑿 𝑨 = 0_𝑿` and `union1 1_𝑿 𝑨 = 1_𝑿` hold unconditionally for type (I).
-/

@[expose] public section
namespace Papers.arxiv_2606_08176
universe u v w

/-! ### Section 2: Bishop sets, functions, inequalities, and extensional subsets -/
/-- A Bishop set `(X, =_X)` consisting of a carrier type equipped with an explicit `Setoid`. -/
structure BSet : Type (u + 1) where
  /-- Underlying carrier type of the Bishop set. -/
  carrier : Type u
  /-- Underlying equivalence relation (`=_X`) on `carrier`. -/
  setoid : Setoid carrier
/-- Coercion from a Bishop set to its underlying carrier type. -/
instance instCoeSortBSet : CoeSort BSet.{u} (Type u) := ⟨BSet.carrier⟩
/-- The equality relation `x =_X y` of a Bishop set `X`. -/
def BSet.eqv (X : BSet.{u}) (x y : X) : Prop := X.setoid.r x y
/-- A type `α` equipped with propositional equality `=` as a Bishop set. -/
abbrev BSet.ofType (α : Type u) : BSet.{u} := ⟨α, ⟨Eq, eq_equivalence⟩⟩
/-- Product of two Bishop sets with componentwise equality. -/
abbrev BSet.prod (X : BSet.{u}) (Y : BSet.{v}) : BSet.{max u v} :=
  ⟨X × Y, ⟨fun p q ↦ X.eqv p.1 q.1 ∧ Y.eqv p.2 q.2,
    ⟨fun p ↦ ⟨X.setoid.iseqv.refl p.1, Y.setoid.iseqv.refl p.2⟩,
     fun h ↦ ⟨X.setoid.iseqv.symm h.1, Y.setoid.iseqv.symm h.2⟩,
     fun h₁ h₂ ↦ ⟨X.setoid.iseqv.trans h₁.1 h₂.1, Y.setoid.iseqv.trans h₁.2 h₂.2⟩⟩⟩⟩
/-- A Bishop function `f : X → Y`, i.e. an assignment routine preserving setoid equality. -/
@[ext] structure BMap (X : BSet.{u}) (Y : BSet.{v}) : Type (max u v) where
  /-- Underlying assignment routine `X → Y`. -/
  toFun : X → Y
  /-- Preservation of Bishop set equality (`x =_X x' → f(x) =_Y f(x')`). -/
  map_eqv' : ∀ ⦃x x' : X⦄, X.eqv x x' → Y.eqv (toFun x) (toFun x')
/-- Coercion of a `BMap` to an ordinary function. -/
instance instCoeFunBMap (X : BSet.{u}) (Y : BSet.{v}) : CoeFun (BMap X Y) (fun _ ↦ X → Y) :=
  ⟨BMap.toFun⟩

section BMapAPI
variable {X : BSet.{u}} {Y : BSet.{v}} {Z : BSet.{w}}
@[simp] theorem BSet.setoid_r_eq_eqv (x y : X) : X.setoid.r x y ↔ X.eqv x y := Iff.rfl
@[refl, simp] theorem BSet.eqv_refl (X : BSet.{u}) (x : X) : X.eqv x x := X.setoid.iseqv.refl x
@[symm] theorem BSet.eqv_symm {x y : X} (h : X.eqv x y) : X.eqv y x := X.setoid.iseqv.symm h
theorem BSet.eqv_trans {x y z : X} (h₁ : X.eqv x y) (h₂ : X.eqv y z) : X.eqv x z :=
  X.setoid.iseqv.trans h₁ h₂
@[simp] theorem BMap.mk_apply (f : X → Y) (hf : ∀ ⦃x x' : X⦄, X.eqv x x' → Y.eqv (f x) (f x'))
    (x : X) : (BMap.mk f hf) x = f x := rfl
/-- Setoid-preservation property of a Bishop function `f`. -/
theorem BMap.map_eqv (f : BMap X Y) {x x' : X} (h : X.eqv x x') : Y.eqv (f x) (f x') := f.map_eqv' h
/-- Identity Bishop function `id_X : X → X`. -/
def BMap.id (X : BSet.{u}) : BMap X X := ⟨fun x ↦ x, fun _ _ h ↦ h⟩
@[simp] theorem BMap.id_apply (X : BSet.{u}) (x : X) : BMap.id X x = x := rfl
/-- Composition `g ∘ f` of Bishop functions. -/
def BMap.comp (g : BMap Y Z) (f : BMap X Y) : BMap X Z :=
  ⟨fun x ↦ g (f x), fun _ _ h ↦ g.map_eqv (f.map_eqv h)⟩
@[simp] theorem BMap.comp_apply (g : BMap Y Z) (f : BMap X Y) (x : X) : g.comp f x = g (f x) := rfl
/-- Pointwise equality `f =_{𝔽(X,Y)} g` on Bishop functions. -/
def BMap.Eqv (f g : BMap X Y) : Prop := ∀ x : X, Y.eqv (f x) (g x)
@[refl] theorem BMap.eqv_refl (f : BMap X Y) : BMap.Eqv f f := fun x ↦ Y.eqv_refl (f x)
@[symm] theorem BMap.eqv_symm {f g : BMap X Y} (h : BMap.Eqv f g) : BMap.Eqv g f :=
  fun x ↦ Y.eqv_symm (h x)
theorem BMap.eqv_trans {f g h : BMap X Y} (h₁ : BMap.Eqv f g) (h₂ : BMap.Eqv g h) : BMap.Eqv f h :=
  fun x ↦ Y.eqv_trans (h₁ x) (h₂ x)
/-- The Bishop set `𝔽(X, Y)` of functions from `X` to `Y` with pointwise equality. -/
abbrev BSet.funSpace (X : BSet.{u}) (Y : BSet.{v}) : BSet.{max u v} :=
  ⟨BMap X Y, ⟨BMap.Eqv, ⟨BMap.eqv_refl, BMap.eqv_symm, BMap.eqv_trans⟩⟩⟩
/-- A Bishop function `f : X → Y` is an embedding (`X ↪ Y`) if `f(x) =_Y f(x') → x =_X x'`. -/
def BMap.IsEmbedding (f : BMap X Y) : Prop := ∀ ⦃x x' : X⦄, Y.eqv (f x) (f x') → X.eqv x x'
/-- A Bishop function `f : X → Y` is a surjection if `∀ y ∈ Y, ∃ x ∈ X, f(x) =_Y y`. -/
def BMap.IsSurjection (f : BMap X Y) : Prop := ∀ y : Y, ∃ x : X, Y.eqv (f x) y
/-- Equality of Bishop sets in `𝕍_0`, witnessed by mutually inverse `BMap`s up to `BMap.Eqv`. -/
structure BSetEquiv (X : BSet.{u}) (Y : BSet.{v}) : Type (max u v) where
  /-- Forward Bishop function `X → Y`. -/
  toFun : BMap X Y
  /-- Inverse Bishop function `Y → X`. -/
  invFun : BMap Y X
  /-- Left inverse identity `invFun ∘ toFun =_{𝔽(X,X)} id_X`. -/
  left_inv : BMap.Eqv (invFun.comp toFun) (BMap.id X)
  /-- Right inverse identity `toFun ∘ invFun =_{𝔽(Y,Y)} id_Y`. -/
  right_inv : BMap.Eqv (toFun.comp invFun) (BMap.id Y)
/-- Reflexivity of Bishop set equivalence `=_{𝕍_0}`. -/
def BSetEquiv.refl (X : BSet.{u}) : BSetEquiv X X :=
  ⟨BMap.id X, BMap.id X, fun x ↦ X.eqv_refl x, fun x ↦ X.eqv_refl x⟩
/-- Symmetry of Bishop set equivalence `=_{𝕍_0}`. -/
def BSetEquiv.symm (e : BSetEquiv X Y) : BSetEquiv Y X :=
  ⟨e.invFun, e.toFun, e.right_inv, e.left_inv⟩
/-- Transitivity of Bishop set equivalence `=_{𝕍_0}`. -/
def BSetEquiv.trans (e₁ : BSetEquiv X Y) (e₂ : BSetEquiv Y Z) : BSetEquiv X Z :=
  ⟨e₂.toFun.comp e₁.toFun, e₁.invFun.comp e₂.invFun,
   fun x ↦ X.eqv_trans (e₁.invFun.map_eqv (e₂.left_inv (e₁.toFun x))) (e₁.left_inv x),
   fun z ↦ Z.eqv_trans (e₂.toFun.map_eqv (e₁.right_inv (e₂.invFun z))) (e₂.right_inv z)⟩
end BMapAPI
/-- Morphisms in `(Set, Fun)` represented as `BMap X Y` quotiented by `BMap.Eqv`. -/
abbrev BSetHom (X Y : BSet.{u}) : Type u := Quotient (X.funSpace Y).setoid
/-- Category instance on `BSet.{u}` modeling `(Set, Fun)`. -/
instance instCategoryBSet : CategoryTheory.Category BSet.{u} where
  Hom X Y := BSetHom X Y
  id X := Quotient.mk _ (BMap.id X)
  comp {X _ Z} f g :=
    Quotient.liftOn₂ f g (fun f₀ g₀ ↦ Quotient.mk (X.funSpace Z).setoid (g₀.comp f₀))
      (fun _ _ _ _ hf hg ↦ Quotient.sound fun x ↦ Z.eqv_trans (hg _) (BMap.map_eqv _ (hf x)))
  id_comp f := Quotient.inductionOn f fun _ ↦ Quotient.sound fun _ ↦ BSet.eqv_refl _ _
  comp_id f := Quotient.inductionOn f fun _ ↦ Quotient.sound fun _ ↦ BSet.eqv_refl _ _
  assoc f g h := Quotient.inductionOn₃ f g h fun _ _ _ ↦ Quotient.sound fun _ ↦ BSet.eqv_refl _ _
/-- Condition `(Ineq₁)`: `x =_X y` and `x ≠_X y` are mutually inconsistent. -/
def Ineq1 (X : BSet.{u}) (ineq : X → X → Prop) : Prop := ∀ ⦃x y : X⦄, X.eqv x y → ineq x y → False
/-- Reformulation of `Ineq1` using the arithmetic falsum `0 = 1` in `ℕ`. -/
theorem ineq1_iff_zero_eq_one (X : BSet.{u}) (ineq : X → X → Prop) :
    Ineq1 X ineq ↔ ∀ ⦃x y : X⦄, X.eqv x y → ineq x y → (0 : ℕ) = 1 :=
  ⟨fun h _ _ he hi ↦ False.elim (h he hi), fun h _ _ he hi ↦ Nat.zero_ne_one (h he hi)⟩
/-- Condition `(Ineq₂)`: extensionality of `≠_X` with respect to `=_X`. -/
def Ineq2 (X : BSet.{u}) (ineq : X → X → Prop) : Prop :=
  ∀ ⦃x x' y y' : X⦄, X.eqv x x' → X.eqv y y' → ineq x y → ineq x' y'
/-- Condition `(Ineq₃)`: tightness `¬(x ≠_X y) → x =_X y`. -/
def Ineq3 (X : BSet.{u}) (ineq : X → X → Prop) : Prop := ∀ ⦃x y : X⦄, ¬ ineq x y → X.eqv x y
/-- Condition `(Ineq₄)`: symmetry `x ≠_X y → y ≠_X x`. -/
def Ineq4 (X : BSet.{u}) (ineq : X → X → Prop) : Prop := ∀ ⦃x y : X⦄, ineq x y → ineq y x
/-- Condition `(Ineq₅)`: cotransitivity `x ≠_X y → ∀ z, z ≠_X x ∨ z ≠_X y`. -/
def Ineq5 (X : BSet.{u}) (ineq : X → X → Prop) : Prop :=
  ∀ ⦃x y : X⦄, ineq x y → ∀ z : X, ineq z x ∨ ineq z y
/-- Condition `(Ineq₆)`: discreteness `∀ x y, x =_X y ∨ x ≠_X y`. -/
def Ineq6 (X : BSet.{u}) (ineq : X → X → Prop) : Prop := ∀ x y : X, X.eqv x y ∨ ineq x y
/-- An inequality `≠_X` is an apartness relation if it satisfies `Ineq1`, `Ineq4`, and `Ineq5`. -/
def IsApartness (X : BSet.{u}) (ineq : X → X → Prop) : Prop :=
  Ineq1 X ineq ∧ Ineq4 X ineq ∧ Ineq5 X ineq
/-- Every apartness relation on a Bishop set `X` is extensional (`Ineq2`). -/
theorem isApartness_imp_ineq2 {X : BSet.{u}} {ineq : X → X → Prop}
    (h : IsApartness X ineq) : Ineq2 X ineq := by
  rcases h with ⟨h1, h4, h5⟩
  intro x x' y y' hxx' hyy' hxy
  exact (h5 hxy x').elim (fun hx'x ↦ False.elim (h1 hxx' (h4 hx'x)))
    fun hx'y ↦ (h5 hx'y y').elim (fun h' ↦ h4 h') fun hy'y ↦ False.elim (h1 hyy' (h4 hy'y))
/-- Pre-symmetric set with extensional inequality (`Ineq1` and `Ineq2`, without `Ineq4`). -/
structure PreSetExtIneq : Type (u + 1) extends BSet.{u} where
  /-- Underlying binary relation `≠_X`. -/
  ineq : carrier → carrier → Prop
  /-- Consistency condition `Ineq1`. -/
  ineq_irrefl_eqv : Ineq1 toBSet ineq
  /-- Extensionality condition `Ineq2`. -/
  ineq_ext : Ineq2 toBSet ineq
/-- Coercion from `PreSetExtIneq` to its carrier type. -/
instance instCoeSortPreSetExtIneq : CoeSort PreSetExtIneq.{u} (Type u) := ⟨fun X ↦ X.carrier⟩
/-- A Bishop set equipped with a symmetric inequality (`Ineq1` and `Ineq4`). -/
structure SetIneq : Type (u + 1) extends BSet.{u} where
  /-- Inequality relation `x ≠_X y`. -/
  ineq : carrier → carrier → Prop
  /-- Disjointness of `=_X` and `≠_X` (`Ineq1`). -/
  ineq_irrefl_eqv : Ineq1 toBSet ineq
  /-- Symmetry of `≠_X` (`Ineq4`). -/
  ineq_symm' : Ineq4 toBSet ineq
/-- Coercion from `SetIneq` to its underlying carrier type. -/
instance instCoeSortSetIneq : CoeSort SetIneq.{u} (Type u) := ⟨fun X ↦ X.carrier⟩
@[symm] theorem SetIneq.ineq_symm {X : SetIneq.{u}} {x y : X} (h : X.ineq x y) : X.ineq y x :=
  X.ineq_symm' h
theorem SetIneq.not_ineq_of_eqv {X : SetIneq.{u}} {x y : X} (h : X.eqv x y) : ¬ X.ineq x y :=
  fun hi ↦ X.ineq_irrefl_eqv h hi
theorem SetIneq.not_ineq_self (X : SetIneq.{u}) (x : X) : ¬ X.ineq x x :=
  X.not_ineq_of_eqv (X.eqv_refl x)
/-- A Bishop set equipped with a symmetric, extensional inequality (`Ineq1`, `Ineq4`, `Ineq2`). -/
structure SetExtIneq : Type (u + 1) extends SetIneq.{u} where
  /-- Extensionality of `≠_X` with respect to `=_X` (`Ineq2`). -/
  ineq_ext' : Ineq2 toBSet ineq
/-- Coercion from `SetExtIneq` to its underlying carrier type. -/
instance instCoeSortSetExtIneq : CoeSort SetExtIneq.{u} (Type u) := ⟨fun X ↦ X.carrier⟩
theorem SetExtIneq.ineq_congr {X : SetExtIneq.{u}} {x x' y y' : X}
    (hx : X.eqv x x') (hy : X.eqv y y') (h : X.ineq x y) : X.ineq x' y' := X.ineq_ext' hx hy h
/-- Forgetful projection from `SetExtIneq` to `PreSetExtIneq`. -/
def SetExtIneq.toPreSetExtIneq (X : SetExtIneq.{u}) : PreSetExtIneq.{u} :=
  ⟨X.toBSet, X.ineq, X.ineq_irrefl_eqv, X.ineq_ext'⟩
/-- Any type `α` equipped with standard `=` and `≠` forms a `SetExtIneq`. -/
abbrev SetExtIneq.ofType (α : Type u) : SetExtIneq.{u} :=
  ⟨⟨BSet.ofType α, Ne, fun _ _ he hne ↦ hne he, fun _ _ hne ↦ hne.symm⟩,
   fun _ _ _ _ hx hy hne ↦ hx ▸ hy ▸ hne⟩
/-- Primitive set of natural numbers `(ℕ, =_ℕ, ≠_ℕ)` as a `SetExtIneq`. -/
abbrev natSetExtIneq : SetExtIneq.{0} := SetExtIneq.ofType ℕ
/-- The primitive inequality `≠_ℕ` on `ℕ` is discrete (`Ineq6`), tight (`Ineq3`), and an apartness
relation (`IsApartness`). -/
theorem natSetExtIneq_discrete_tight_apartness :
    Ineq6 natSetExtIneq.toBSet natSetExtIneq.ineq ∧
      Ineq3 natSetExtIneq.toBSet natSetExtIneq.ineq ∧
      IsApartness natSetExtIneq.toBSet natSetExtIneq.ineq :=
  ⟨fun (x y : ℕ) ↦ dec_em (x = y), fun (x y : ℕ) h ↦ Decidable.of_not_not (p := x = y) h,
   natSetExtIneq.ineq_irrefl_eqv, natSetExtIneq.ineq_symm',
   fun (x _ : ℕ) hxy (z : ℕ) ↦ (dec_em (z = x)).elim (fun hzx ↦ Or.inr (hzx ▸ hxy)) Or.inl⟩
/-- A Bishop function `f : X → Y` is strongly extensional if `f(x) ≠_Y f(x') → x ≠_X x'`. -/
def BMap.IsStrExt {X : SetIneq.{u}} {Y : SetIneq.{v}} (f : BMap X.toBSet Y.toBSet) : Prop :=
  ∀ ⦃x x' : X⦄, Y.ineq (f x) (f x') → X.ineq x x'
/-- A strongly extensional function `f : X → Y` is an injection if `x ≠_X x' → f(x) ≠_Y f(x')`. -/
def BMap.IsInjection {X : SetIneq.{u}} {Y : SetIneq.{v}} (f : BMap X.toBSet Y.toBSet) : Prop :=
  BMap.IsStrExt f ∧ ∀ ⦃x x' : X⦄, X.ineq x x' → Y.ineq (f x) (f x')
/-- Bundled strongly extensional function between sets with inequality. -/
@[ext] structure StrExtMap (X : SetIneq.{u}) (Y : SetIneq.{v}) : Type (max u v)
    extends BMap X.toBSet Y.toBSet where
  /-- Strong extensionality (`f(x) ≠_Y f(x') → x ≠_X x'`). -/
  str_ext' : BMap.IsStrExt toBMap
/-- Coercion from `StrExtMap` to a function `X → Y`. -/
instance instCoeFunStrExtMap (X : SetIneq.{u}) (Y : SetIneq.{v}) :
    CoeFun (StrExtMap X Y) (fun _ ↦ X → Y) := ⟨fun f ↦ f.toBMap.toFun⟩
section StrExtAPI
variable {X : SetIneq.{u}} {Y : SetIneq.{v}} {Z : SetIneq.{w}}
theorem StrExtMap.str_ext (f : StrExtMap X Y) {x x' : X} (h : Y.ineq (f x) (f x')) :
    X.ineq x x' := f.str_ext' h
/-- Identity strongly extensional function on `X`. -/
def StrExtMap.id (X : SetIneq.{u}) : StrExtMap X X := ⟨BMap.id X.toBSet, fun _ _ h ↦ h⟩
/-- Composition of strongly extensional functions. -/
def StrExtMap.comp (g : StrExtMap Y Z) (f : StrExtMap X Y) : StrExtMap X Z :=
  ⟨g.toBMap.comp f.toBMap, fun _ _ h ↦ f.str_ext (g.str_ext h)⟩
/-- Pointwise equality on `StrExtMap X Y`. -/
def StrExtMap.Eqv (f g : StrExtMap X Y) : Prop := BMap.Eqv f.toBMap g.toBMap
/-- Setoid on `StrExtMap X Y` induced by pointwise equality. -/
def StrExtMap.setoid (X : SetIneq.{u}) (Y : SetIneq.{v}) : Setoid (StrExtMap X Y) :=
  ⟨StrExtMap.Eqv, ⟨fun f ↦ BMap.eqv_refl f.toBMap, BMap.eqv_symm, BMap.eqv_trans⟩⟩
end StrExtAPI
/-- Quotient hom-type for `(SetIneq, StrExtFun)`. -/
abbrev SetIneqHom (X Y : SetIneq.{u}) : Type u := Quotient (StrExtMap.setoid X Y)
/-- Category `(SetIneq, StrExtFun)` of sets with inequality and strongly extensional maps. -/
instance instCategorySetIneq : CategoryTheory.Category SetIneq.{u} where
  Hom X Y := SetIneqHom X Y
  id X := Quotient.mk _ (StrExtMap.id X)
  comp {X _ Z} f g :=
    Quotient.liftOn₂ f g (fun f₀ g₀ ↦ Quotient.mk (StrExtMap.setoid X Z) (g₀.comp f₀))
      (fun _ _ _ _ hf hg ↦ Quotient.sound fun x ↦ Z.eqv_trans (hg _) (BMap.map_eqv _ (hf x)))
  id_comp f := Quotient.inductionOn f fun _ ↦ Quotient.sound fun _ ↦ BSet.eqv_refl _ _
  comp_id f := Quotient.inductionOn f fun _ ↦ Quotient.sound fun _ ↦ BSet.eqv_refl _ _
  assoc f g h := Quotient.inductionOn₃ f g h fun _ _ _ ↦ Quotient.sound fun _ ↦ BSet.eqv_refl _ _
/-- Full subcategory `(SetExtIneq, StrExtFun)` of sets with extensional inequality. -/
instance instCategorySetExtIneq : CategoryTheory.Category SetExtIneq.{u} where
  Hom X Y := SetIneqHom X.toSetIneq Y.toSetIneq
  id X := Quotient.mk _ (StrExtMap.id X.toSetIneq)
  comp {X _ Z} f g := Quotient.liftOn₂ f g
    (fun f₀ g₀ ↦ Quotient.mk (StrExtMap.setoid X.toSetIneq Z.toSetIneq) (g₀.comp f₀))
    (fun _ _ _ _ hf hg ↦ Quotient.sound fun x ↦ Z.eqv_trans (hg _) (BMap.map_eqv _ (hf x)))
  id_comp f := Quotient.inductionOn f fun _ ↦ Quotient.sound fun _ ↦ BSet.eqv_refl _ _
  comp_id f := Quotient.inductionOn f fun _ ↦ Quotient.sound fun _ ↦ BSet.eqv_refl _ _
  assoc f g h := Quotient.inductionOn₃ f g h fun _ _ _ ↦ Quotient.sound fun _ ↦ BSet.eqv_refl _ _
/-- Canonical inequality on the product `X × Y` of two sets with inequality. -/
abbrev SetIneq.prod (X : SetIneq.{u}) (Y : SetIneq.{v}) : SetIneq.{max u v} :=
  ⟨X.toBSet.prod Y.toBSet, fun p q ↦ X.ineq p.1 q.1 ∨ Y.ineq p.2 q.2,
   fun _ _ he hi ↦ hi.elim (X.ineq_irrefl_eqv he.1) (Y.ineq_irrefl_eqv he.2),
   fun _ _ hi ↦ hi.imp (fun h ↦ X.ineq_symm h) (fun h ↦ Y.ineq_symm h)⟩
/-- Canonical extensional inequality on the product `X × Y` of two `SetExtIneq`s. -/
abbrev SetExtIneq.prod (X : SetExtIneq.{u}) (Y : SetExtIneq.{v}) : SetExtIneq.{max u v} :=
  ⟨X.toSetIneq.prod Y.toSetIneq,
   fun _ _ _ _ hp hq hi ↦ hi.imp (X.ineq_congr hp.1 hq.1) (Y.ineq_congr hp.2 hq.2)⟩
/-- First projection `pr_X : X × Y → X` as a strongly extensional function. -/
def SetIneq.fstStrExt (X : SetIneq.{u}) (Y : SetIneq.{v}) : StrExtMap (X.prod Y) X :=
  ⟨⟨Prod.fst, fun _ _ h ↦ h.1⟩, fun _ _ h ↦ Or.inl h⟩
/-- Second projection `pr_Y : X × Y → Y` as a strongly extensional function. -/
def SetIneq.sndStrExt (X : SetIneq.{u}) (Y : SetIneq.{v}) : StrExtMap (X.prod Y) Y :=
  ⟨⟨Prod.snd, fun _ _ h ↦ h.2⟩, fun _ _ h ↦ Or.inr h⟩
/-- Canonical existential inequality on `𝔽(X, Y)` for `X : BSet` and `Y : SetIneq`. -/
abbrev BSet.funSpaceSetIneq (X : BSet.{u}) (Y : SetIneq.{v}) : SetIneq.{max u v} :=
  ⟨X.funSpace Y.toBSet, fun f g ↦ ∃ x : X, Y.ineq (f x) (g x),
   fun _ _ he ⟨x, hx⟩ ↦ Y.ineq_irrefl_eqv (he x) hx, fun _ _ ⟨x, hx⟩ ↦ ⟨x, Y.ineq_symm hx⟩⟩
/-- Canonical extensional inequality on `𝔽(X, Y)` when `Y : SetExtIneq`. -/
abbrev BSet.funSpaceSetExtIneq (X : BSet.{u}) (Y : SetExtIneq.{v}) : SetExtIneq.{max u v} :=
  ⟨X.funSpaceSetIneq Y.toSetIneq, fun _ _ _ _ hf hg ⟨x, hx⟩ ↦ ⟨x, Y.ineq_congr (hf x) (hg x) hx⟩⟩
/-- Canonical inequality on `𝔽(X, Y)` for `X : SetIneq` and `Y : SetIneq`. -/
abbrev SetIneq.funSpace (X : SetIneq.{u}) (Y : SetIneq.{v}) : SetIneq.{max u v} :=
  X.toBSet.funSpaceSetIneq Y
/-- Canonical extensional inequality on `𝔽(X, Y)` for `X : SetExtIneq` and `Y : SetExtIneq`. -/
abbrev SetExtIneq.funSpace (X : SetExtIneq.{u}) (Y : SetExtIneq.{v}) : SetExtIneq.{max u v} :=
  X.toBSet.funSpaceSetExtIneq Y
/-- A property `P : X → Prop` on a Bishop set `X` is extensional if `x =_X y ∧ P x → P y`. -/
def IsExtProp (X : BSet.{u}) (P : X → Prop) : Prop := ∀ ⦃x y : X⦄, X.eqv x y → P x → P y
/-- An extensional subset `X_P ∈ ℰ(X)` of a Bishop set `X`. -/
structure ExtSet (X : BSet.{u}) : Type u where
  /-- Defining property `P : X → Prop`. -/
  pred : X → Prop
  /-- Extensionality of `pred` with respect to `=_X`. -/
  ext_prop' : IsExtProp X pred
/-- Membership relation `x ∈ A` on an extensional subset `A : ExtSet X`. -/
instance instMembershipExtSet (X : BSet.{u}) : Membership X (ExtSet X) := ⟨fun A x ↦ A.pred x⟩

section ExtSetAPI
variable {X : BSet.{u}}
@[simp] theorem ExtSet.mem_mk (P : X → Prop) (hP : IsExtProp X P) (x : X) :
    x ∈ ExtSet.mk P hP ↔ P x := Iff.rfl
@[ext] theorem ExtSet.ext {A B : ExtSet X} (h : ∀ x : X, x ∈ A ↔ x ∈ B) : A = B := by
  cases A; cases B; simp only [ExtSet.mk.injEq]; funext x; exact propext (h x)
theorem ExtSet.mem_of_eqv (A : ExtSet X) {x y : X} (hxy : X.eqv x y) (hx : x ∈ A) : y ∈ A :=
  A.ext_prop' hxy hx
theorem ExtSet.mem_congr (A : ExtSet X) {x y : X} (hxy : X.eqv x y) : x ∈ A ↔ y ∈ A :=
  ⟨A.mem_of_eqv hxy, A.mem_of_eqv (X.eqv_symm hxy)⟩
/-- Inclusion `A ⊆ B` of extensional subsets (`∀ x, P(x) → Q(x)`). -/
instance instHasSubsetExtSet (X : BSet.{u}) : HasSubset (ExtSet X) :=
  ⟨fun A B ↦ ∀ ⦃x : X⦄, x ∈ A → x ∈ B⟩
@[simp] theorem ExtSet.subset_def (A B : ExtSet X) : (A ⊆ B) ↔ ∀ ⦃x : X⦄, x ∈ A → x ∈ B := Iff.rfl
/-- Equality `A =_{ℰ(X)} B` of extensional subsets (`A ⊆ B ∧ B ⊆ A`). -/
def ExtSet.Eqv (A B : ExtSet X) : Prop := A ⊆ B ∧ B ⊆ A
theorem ExtSet.ext_iff_eqv {A B : ExtSet X} : A = B ↔ ExtSet.Eqv A B :=
  ⟨fun h ↦ h ▸ ⟨fun _ hx ↦ hx, fun _ hx ↦ hx⟩, fun ⟨h₁, h₂⟩ ↦ ExtSet.ext fun x ↦ ⟨@h₁ x, @h₂ x⟩⟩
/-- The totality `ℰ(X)` of extensional subsets of `X` as a Bishop set. -/
def ExtSet.bset (X : BSet.{u}) : BSet.{u} :=
  ⟨ExtSet X, ⟨ExtSet.Eqv, ⟨fun _ ↦ ⟨fun _ h ↦ h, fun _ h ↦ h⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩,
    fun ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ ↦ ⟨fun _ hx ↦ h₃ (h₁ hx), fun _ hx ↦ h₂ (h₄ hx)⟩⟩⟩⟩
/-- Total extensional subset `X_{=_X} := {x ∈ X | x =_X x}` representing `X` itself. -/
def ExtSet.univ (X : BSet.{u}) : ExtSet X := ⟨fun x ↦ X.eqv x x, fun _ y _ _ ↦ X.eqv_refl y⟩
@[simp] theorem ExtSet.mem_univ (X : BSet.{u}) (x : X) : x ∈ ExtSet.univ X := X.eqv_refl x
/-- Binary union `A ∪ B` of extensional subsets. -/
def ExtSet.union (A B : ExtSet X) : ExtSet X :=
  ⟨fun x ↦ x ∈ A ∨ x ∈ B, fun _ _ hxy h ↦ h.imp (A.mem_of_eqv hxy) (B.mem_of_eqv hxy)⟩
/-- `Union` notation instance on `ExtSet X`. -/
instance instUnionExtSet (X : BSet.{u}) : Union (ExtSet X) := ⟨ExtSet.union⟩
@[simp] theorem ExtSet.mem_union (A B : ExtSet X) (x : X) : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B := Iff.rfl
/-- Binary intersection `A ∩ B` of extensional subsets. -/
def ExtSet.inter (A B : ExtSet X) : ExtSet X :=
  ⟨fun x ↦ x ∈ A ∧ x ∈ B, fun _ _ hxy ⟨ha, hb⟩ ↦ ⟨A.mem_of_eqv hxy ha, B.mem_of_eqv hxy hb⟩⟩
/-- `Inter` notation instance on `ExtSet X`. -/
instance instInterExtSet (X : BSet.{u}) : Inter (ExtSet X) := ⟨ExtSet.inter⟩
@[simp] theorem ExtSet.mem_inter (A B : ExtSet X) (x : X) : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B := Iff.rfl
/-- Extensional singleton `{x₀} := {x ∈ X | x =_X x₀}`. -/
def ExtSet.singleton (X : BSet.{u}) (x₀ : X) : ExtSet X :=
  ⟨fun x ↦ X.eqv x x₀, fun _ _ hxy hx ↦ X.eqv_trans (X.eqv_symm hxy) hx⟩
@[simp] theorem ExtSet.mem_singleton (x₀ x : X) : x ∈ ExtSet.singleton X x₀ ↔ X.eqv x x₀ := Iff.rfl
/-- Extensional diagonal `D(X, =_X) := {(x, y) ∈ X × X | x =_X y}` of `X`. -/
def ExtSet.diagonal (X : BSet.{u}) : ExtSet (X.prod X) :=
  ⟨fun p ↦ X.eqv p.1 p.2, fun _ _ ⟨h₁, h₂⟩ hp ↦ X.eqv_trans (X.eqv_symm h₁) (X.eqv_trans hp h₂)⟩
/-- An extensional subset `A` of `X` is inhabited if `∃ x : X, x ∈ A`. -/
def ExtSet.IsInhabited (A : ExtSet X) : Prop := ∃ x : X, x ∈ A
/-- Sub-`BSet` determined by an extensional subset `A ⊆ X`, with inherited equality. -/
abbrev ExtSet.toBSet (A : ExtSet X) : BSet.{u} :=
  ⟨{x : X // x ∈ A}, ⟨fun a b ↦ X.eqv a.1 b.1,
    ⟨fun a ↦ X.eqv_refl a.1, fun h ↦ X.eqv_symm h, fun h₁ h₂ ↦ X.eqv_trans h₁ h₂⟩⟩⟩
/-- Canonical equivalence `X =_{𝕍_0} X_{=_X}` between `X` and `ExtSet.univ X`. -/
def ExtSet.univEquiv (X : BSet.{u}) : BSetEquiv X (ExtSet.univ X).toBSet :=
  ⟨⟨fun x ↦ ⟨x, X.eqv_refl x⟩, fun _ _ h ↦ h⟩, ⟨Subtype.val, fun _ _ h ↦ h⟩,
   fun x ↦ X.eqv_refl x, fun a ↦ X.eqv_refl a.1⟩
/-- Weak complement `A^c := {x ∈ X | ∀ a ∈ A, ¬(x =_X a)}` of an extensional subset. -/
def weakCompl (A : ExtSet X) : ExtSet X :=
  ⟨fun x ↦ ∀ ⦃a : X⦄, a ∈ A → ¬ X.eqv x a, fun _ _ hxy hx _ ha hya ↦ hx ha (X.eqv_trans hxy hya)⟩
@[simp] theorem mem_weakCompl (A : ExtSet X) (x : X) :
    x ∈ weakCompl A ↔ ∀ ⦃a : X⦄, a ∈ A → ¬ X.eqv x a := Iff.rfl
/-- Weak empty subset `∅_X := {x ∈ X | ¬(x =_X x)}` of a Bishop set `X`. -/
def weakEmpty (X : BSet.{u}) : ExtSet X :=
  ⟨fun x ↦ ¬ X.eqv x x, fun x _ _ hx ↦ False.elim (hx (X.eqv_refl x))⟩
@[simp] theorem mem_weakEmpty (x : X) : x ∈ weakEmpty X ↔ ¬ X.eqv x x := Iff.rfl
/-- An extensional subset `A` of `X` is weakly empty if `A ⊆ ∅_X`. -/
def IsWeaklyEmpty (A : ExtSet X) : Prop := A ⊆ weakEmpty X
/-- Negated equality `¬(x =_X y)` on any Bishop set `X` forms a `SetExtIneq`. -/
def negEqvSetExtIneq (X : BSet.{u}) : SetExtIneq.{u} :=
  ⟨⟨X, fun x y ↦ ¬ X.eqv x y, fun _ _ he hne ↦ hne he, fun _ _ hne hyx ↦ hne (X.eqv_symm hyx)⟩,
   fun _ _ _ _ hx hy hne hx'y' ↦ hne (X.eqv_trans hx (X.eqv_trans hx'y' (X.eqv_symm hy)))⟩
end ExtSetAPI
/-- Sub-`SetIneq` determined by `A : ExtSet X.toBSet` with inherited inequality. -/
abbrev ExtSet.toSetIneq {X : SetIneq.{u}} (A : ExtSet X.toBSet) : SetIneq.{u} :=
  ⟨A.toBSet, fun a b ↦ X.ineq a.1 b.1,
   fun _ _ he hi ↦ X.ineq_irrefl_eqv he hi, fun _ _ hi ↦ X.ineq_symm hi⟩
/-- Sub-`SetExtIneq` determined by `A : ExtSet X.toBSet` with inherited extensional inequality. -/
abbrev ExtSet.toSetExtIneq {X : SetExtIneq.{u}} (A : ExtSet X.toBSet) : SetExtIneq.{u} :=
  ⟨A.toSetIneq, fun _ _ _ _ ha hb hi ↦ X.ineq_congr ha hb hi⟩
/-- Strong complement `A^{≠_X} := {x ∈ X | ∀ a ∈ A, x ≠_X a}` of an extensional subset. -/
def strongCompl (X : SetExtIneq.{u}) (A : ExtSet X.toBSet) : ExtSet X.toBSet :=
  ⟨fun x ↦ ∀ ⦃a : X⦄, a ∈ A → X.ineq x a,
   fun _ _ hxy hx a ha ↦ X.ineq_congr hxy (X.eqv_refl a) (hx ha)⟩
@[simp] theorem mem_strongCompl {X : SetExtIneq.{u}} (A : ExtSet X.toBSet) (x : X) :
    x ∈ strongCompl X A ↔ ∀ ⦃a : X⦄, a ∈ A → X.ineq x a := Iff.rfl
/-- Strong empty subset `⦰_X := {x ∈ X | x ≠_X x}` of `X : SetExtIneq`. -/
def strongEmpty (X : SetExtIneq.{u}) : ExtSet X.toBSet :=
  ⟨fun x ↦ X.ineq x x, fun _ _ hxy hx ↦ X.ineq_congr hxy hxy hx⟩
@[simp] theorem mem_strongEmpty {X : SetExtIneq.{u}} (x : X) : x ∈ strongEmpty X ↔ X.ineq x x :=
  Iff.rfl
/-- An extensional subset `A` of `X` is strongly empty if `A ⊆ ⦰_X`. -/
def IsStronglyEmpty {X : SetExtIneq.{u}} (A : ExtSet X.toBSet) : Prop := A ⊆ strongEmpty X
/-- Within intuitionistic logic, `⦰_X ⊆ A` holds for every extensional subset `A` of `X`. -/
theorem strongEmpty_subset (X : SetExtIneq.{u}) (A : ExtSet X.toBSet) : strongEmpty X ⊆ A :=
  fun x hx ↦ False.elim (X.not_ineq_self x hx)
/-- Standard one-element extensional subset `𝟙 := {x ∈ ℕ | x = 0}`. -/
def oneExtSet : ExtSet natSetExtIneq.toBSet := ⟨fun x ↦ x = 0, fun _ _ hxy hx ↦ hxy ▸ hx⟩
/-- Standard two-element Boolean extensional subset `𝔻2 := {x ∈ ℕ | x = 0 ∨ x = 1}`. -/
def twoExtSet : ExtSet natSetExtIneq.toBSet := ⟨fun x ↦ x = 0 ∨ x = 1, fun _ _ hxy hx ↦ hxy ▸ hx⟩
@[simp] theorem mem_twoExtSet (n : ℕ) : n ∈ twoExtSet ↔ n = 0 ∨ n = 1 := Iff.rfl
/-- The two-element Boolean carrier `𝔻2 = {0, 1} ⊆ ℕ` as a `SetExtIneq`. -/
abbrev twoSet : SetExtIneq.{0} := twoExtSet.toSetExtIneq
/-- Underlying type `{x : ℕ // x ∈ twoExtSet}` of `𝔻2`. -/
abbrev TwoElem : Type := {x : ℕ // x ∈ twoExtSet}
/-- Element `0 ∈ 𝔻2`. -/
def twoZero : TwoElem := ⟨0, Or.inl rfl⟩
/-- Element `1 ∈ 𝔻2`. -/
def twoOne : TwoElem := ⟨1, Or.inr rfl⟩
/-- Decidable equality on `TwoElem`. -/
instance instDecidableEqTwoElem : DecidableEq TwoElem := Subtype.instDecidableEq
@[simp] theorem twoZero_val : (twoZero : TwoElem).1 = 0 := rfl
@[simp] theorem twoOne_val : (twoOne : TwoElem).1 = 1 := rfl
@[simp] theorem twoZero_ne_twoOne : twoZero ≠ twoOne := by decide
@[simp] theorem twoOne_ne_twoZero : twoOne ≠ twoZero := by decide
theorem twoElem_dichotomy (a : TwoElem) : a = twoZero ∨ a = twoOne := by
  rcases a with ⟨n, rfl | rfl⟩; exacts [Or.inl rfl, Or.inr rfl]
@[simp] theorem twoElem_ne_zero_iff (a : TwoElem) : a ≠ twoZero ↔ a = twoOne := by
  rcases twoElem_dichotomy a with rfl | rfl <;> simp
@[simp] theorem twoElem_ne_one_iff (a : TwoElem) : a ≠ twoOne ↔ a = twoZero := by
  rcases twoElem_dichotomy a with rfl | rfl <;> simp
/-- Canonical bijection between `TwoElem` (`{0, 1} ⊆ ℕ`) and `Bool`. -/
def twoEquivBool : TwoElem ≃ Bool where
  toFun a := decide (a = twoOne)
  invFun b := if b then twoOne else twoZero
  left_inv a := by rcases twoElem_dichotomy a with rfl | rfl <;> decide
  right_inv b := by cases b <;> decide
/-- Addition modulo 2 (`+`) on `𝔻2`. -/
def twoAdd (a b : TwoElem) : TwoElem := ⟨(a.1 + b.1) % 2, Nat.mod_two_eq_zero_or_one _⟩
/-- Binary meet (`∧ = min`) on `𝔻2`. -/
def twoInf (a b : TwoElem) : TwoElem := if a = twoOne ∧ b = twoOne then twoOne else twoZero
/-- Binary multiplication (`·`) on `𝔻2`, coinciding with `twoInf`. -/
abbrev twoMul (a b : TwoElem) : TwoElem := twoInf a b
/-- Binary join (`∨ = max`) on `𝔻2`. -/
def twoSup (a b : TwoElem) : TwoElem := if a = twoOne ∨ b = twoOne then twoOne else twoZero
/-- Boolean negation (`swap` / `1 - x`) on `𝔻2`. -/
def twoSwap (a : TwoElem) : TwoElem := if a = twoOne then twoZero else twoOne
@[simp] theorem twoSwap_zero : twoSwap twoZero = twoOne := by decide
@[simp] theorem twoSwap_one : twoSwap twoOne = twoZero := by decide
@[simp] theorem twoSwap_swap (a : TwoElem) : twoSwap (twoSwap a) = a := by
  rcases twoElem_dichotomy a with rfl | rfl <;> decide
@[simp] theorem twoSup_eq_one_iff (a b : TwoElem) :
    twoSup a b = twoOne ↔ a = twoOne ∨ b = twoOne := by
  rcases twoElem_dichotomy a with rfl | rfl <;> rcases twoElem_dichotomy b with rfl | rfl <;> decide
@[simp] theorem twoSup_eq_zero_iff (a b : TwoElem) :
    twoSup a b = twoZero ↔ a = twoZero ∧ b = twoZero := by
  rcases twoElem_dichotomy a with rfl | rfl <;> rcases twoElem_dichotomy b with rfl | rfl <;> decide
@[simp] theorem twoInf_eq_one_iff (a b : TwoElem) :
    twoInf a b = twoOne ↔ a = twoOne ∧ b = twoOne := by
  rcases twoElem_dichotomy a with rfl | rfl <;> rcases twoElem_dichotomy b with rfl | rfl <;> decide
@[simp] theorem twoInf_eq_zero_iff (a b : TwoElem) :
    twoInf a b = twoZero ↔ a = twoZero ∨ b = twoZero := by
  rcases twoElem_dichotomy a with rfl | rfl <;> rcases twoElem_dichotomy b with rfl | rfl <;> decide
/-- Any binary operation `op : 𝔻2 × 𝔻2 → 𝔻2` is strongly extensional on `𝔻2`. -/
def twoBinStrExt (op : TwoElem → TwoElem → TwoElem) :
    StrExtMap (twoSet.toSetIneq.prod twoSet.toSetIneq) twoSet.toSetIneq where
  toFun p := op p.1 p.2
  map_eqv' := fun _ _ ⟨h₁, h₂⟩ ↦
    congrArg Subtype.val (congrArg₂ op (Subtype.ext h₁) (Subtype.ext h₂))
  str_ext' := fun ⟨a, b⟩ ⟨c, d⟩ h ↦ by
    rcases twoElem_dichotomy a with rfl | rfl <;> rcases twoElem_dichotomy b with rfl | rfl <;>
      rcases twoElem_dichotomy c with rfl | rfl <;> rcases twoElem_dichotomy d with rfl | rfl
    all_goals first | exact False.elim (h rfl) | decide
/-- Strong extensionality of `+ : 𝔻2 × 𝔻2 → 𝔻2`. -/
def twoAddStrExt : StrExtMap (twoSet.toSetIneq.prod twoSet.toSetIneq) twoSet.toSetIneq :=
  twoBinStrExt twoAdd
/-- Strong extensionality of `∧ : 𝔻2 × 𝔻2 → 𝔻2`. -/
def twoInfStrExt : StrExtMap (twoSet.toSetIneq.prod twoSet.toSetIneq) twoSet.toSetIneq :=
  twoBinStrExt twoInf
/-- Strong extensionality of `∨ : 𝔻2 × 𝔻2 → 𝔻2`. -/
def twoSupStrExt : StrExtMap (twoSet.toSetIneq.prod twoSet.toSetIneq) twoSet.toSetIneq :=
  twoBinStrExt twoSup
/-- Strong extensionality of `swap : 𝔻2 → 𝔻2`. -/
def twoSwapStrExt : StrExtMap twoSet.toSetIneq twoSet.toSetIneq :=
  ⟨⟨twoSwap, fun _ _ h ↦ congrArg Subtype.val (congrArg twoSwap (Subtype.ext h))⟩, fun a b h ↦ by
    rcases twoElem_dichotomy a with rfl | rfl <;> rcases twoElem_dichotomy b with rfl | rfl
    all_goals first | exact False.elim (h rfl) | decide⟩

/-! ### Section 3: Complemented subsets and their algebras -/
/-- Strong overlap `A ≬ B :↔ ∃ x ∈ A, ∃ x' ∈ B, x =_X x'` of extensional subsets. -/
def Overlaps {X : BSet.{u}} (A B : ExtSet X) : Prop :=
  ∃ x : X, x ∈ A ∧ ∃ x' : X, x' ∈ B ∧ X.eqv x x'
theorem overlaps_iff_exists_mem {X : BSet.{u}} (A B : ExtSet X) :
    Overlaps A B ↔ ∃ x : X, x ∈ A ∧ x ∈ B :=
  ⟨fun ⟨x, hxA, _, hx'B, hxx'⟩ ↦ ⟨x, hxA, B.mem_of_eqv (X.eqv_symm hxx') hx'B⟩,
   fun ⟨x, hxA, hxB⟩ ↦ ⟨x, hxA, x, hxB, X.eqv_refl x⟩⟩
/-- Strong disjointness `A )( B :↔ ∀ x ∈ A, ∀ x' ∈ B, x ≠_X x'` with respect to `≠_X`. -/
def StrDisjoint (X : SetIneq.{u}) (A B : ExtSet X.toBSet) : Prop :=
  ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃x' : X⦄, x' ∈ B → X.ineq x x'
/-- A complemented extensional subset `𝑨 = (A¹, A⁰) ∈ ℰ^)( (X)` of a set with inequality `X`. -/
structure ComplSet (X : SetIneq.{u}) : Type u where
  /-- Positive ("prover") extensional subset `A¹`. -/
  pos : ExtSet X.toBSet
  /-- Negative ("refuter") extensional subset `A⁰`. -/
  neg : ExtSet X.toBSet
  /-- Strong disjointness `A¹ )( A⁰`. -/
  disj' : StrDisjoint X pos neg

section ComplSetSetIneq
variable {X : SetIneq.{u}}
@[ext] theorem ComplSet.ext {A B : ComplSet X}
    (hpos : ∀ x : X, x ∈ A.pos ↔ x ∈ B.pos) (hneg : ∀ x : X, x ∈ A.neg ↔ x ∈ B.neg) : A = B := by
  cases A; cases B; simp only [ComplSet.mk.injEq]; exact ⟨ExtSet.ext hpos, ExtSet.ext hneg⟩
theorem ComplSet.disj (A : ComplSet X) : StrDisjoint X A.pos A.neg := A.disj'
theorem ComplSet.not_mem_pos_and_neg (A : ComplSet X) {x : X} (hp : x ∈ A.pos) (hn : x ∈ A.neg) :
    False := X.not_ineq_self x (A.disj hp hn)
/-- Domain `dom(𝑨) := A¹ ∪ A⁰` of a complemented subset `𝑨`. -/
def ComplSet.dom (A : ComplSet X) : ExtSet X.toBSet := A.pos ∪ A.neg
@[simp] theorem ComplSet.mem_dom (A : ComplSet X) (x : X) : x ∈ A.dom ↔ x ∈ A.pos ∨ x ∈ A.neg :=
  Iff.rfl
/-- Characteristic Bishop function `χ_𝑨 : dom(𝑨) → 𝔻2` mapping `A¹` to `1` and `A⁰` to `0`. -/
noncomputable def ComplSet.charMap (A : ComplSet X) : BMap A.dom.toBSet twoSet.toBSet :=
  ⟨fun x ↦ @ite TwoElem (x.1 ∈ A.pos) (Classical.propDecidable _) twoOne twoZero, fun x y hxy ↦ by
    have hiff : x.1 ∈ A.pos ↔ y.1 ∈ A.pos := A.pos.mem_congr hxy
    exact congrArg Subtype.val (by by_cases hx : x.1 ∈ A.pos <;> simp [hx, hiff.mp, mt hiff.mpr])⟩
@[simp] theorem ComplSet.charMap_eq_one_of_mem_pos (A : ComplSet X) (x : A.dom.toBSet)
    (hx : x.1 ∈ A.pos) : A.charMap x = twoOne := by simp [ComplSet.charMap, hx]
@[simp] theorem ComplSet.charMap_eq_zero_of_mem_neg (A : ComplSet X) (x : A.dom.toBSet)
    (hx : x.1 ∈ A.neg) : A.charMap x = twoZero := by
  have hnp : x.1 ∉ A.pos := fun hp ↦ A.not_mem_pos_and_neg hp hx; simp [ComplSet.charMap, hnp]
theorem ComplSet.charMap_eq_one_iff (A : ComplSet X) (x : A.dom.toBSet) :
    A.charMap x = twoOne ↔ x.1 ∈ A.pos := by
  rcases x.2 with hpos | hneg; · simp [hpos]
  · rw [A.charMap_eq_zero_of_mem_neg x hneg]
    exact ⟨fun h ↦ False.elim (twoZero_ne_twoOne h),
      fun hp ↦ False.elim (A.not_mem_pos_and_neg hp hneg)⟩
theorem ComplSet.charMap_eq_zero_iff (A : ComplSet X) (x : A.dom.toBSet) :
    A.charMap x = twoZero ↔ x.1 ∈ A.neg := by
  rcases x.2 with hpos | hneg
  · rw [A.charMap_eq_one_of_mem_pos x hpos]
    exact ⟨fun h ↦ False.elim (twoOne_ne_twoZero h),
      fun hn ↦ False.elim (A.not_mem_pos_and_neg hpos hn)⟩
  · simp [hneg]
/-- A complemented subset `𝑨` is inhabited if `A¹` is inhabited. -/
def ComplSet.IsInhabited (A : ComplSet X) : Prop := A.pos.IsInhabited
/-- A complemented subset `𝑨` is coinhabited if `A⁰` is inhabited. -/
def ComplSet.IsCoinhabited (A : ComplSet X) : Prop := A.neg.IsInhabited
/-- A complemented subset `𝑨` is total if `dom(𝑨) =_{ℰ(X)} X`. -/
def ComplSet.IsTotal (A : ComplSet X) : Prop := ExtSet.Eqv A.dom (ExtSet.univ X.toBSet)
@[simp] theorem ComplSet.isTotal_iff (A : ComplSet X) :
    A.IsTotal ↔ ∀ x : X, x ∈ A.pos ∨ x ∈ A.neg :=
  ⟨fun ⟨_, h⟩ x ↦ h (X.eqv_refl x), fun h ↦ ⟨fun x _ ↦ X.eqv_refl x, fun x _ ↦ h x⟩⟩
/-- A complemented subset `𝑨` is `1`-tight if `∀ x, x ∉ A¹ → x ∈ A⁰`. -/
def ComplSet.IsOneTight (A : ComplSet X) : Prop := ∀ x : X, x ∉ A.pos → x ∈ A.neg
/-- A complemented subset `𝑨` is `0`-tight if `∀ x, x ∉ A⁰ → x ∈ A¹`. -/
def ComplSet.IsZeroTight (A : ComplSet X) : Prop := ∀ x : X, x ∉ A.neg → x ∈ A.pos
/-- Inclusion order `𝑨 ⊆ 𝑩 :↔ A¹ ⊆ B¹ ∧ B⁰ ⊆ A⁰` on complemented subsets. -/
instance instLEComplSet (X : SetIneq.{u}) : LE (ComplSet X) :=
  ⟨fun A B ↦ A.pos ⊆ B.pos ∧ B.neg ⊆ A.neg⟩
@[simp] theorem ComplSet.le_def (A B : ComplSet X) : (A ≤ B) ↔ A.pos ⊆ B.pos ∧ B.neg ⊆ A.neg :=
  Iff.rfl
/-- Partial order structure on `ComplSet X` under inclusion `𝑨 ⊆ 𝑩`. -/
instance instPartialOrderComplSet (X : SetIneq.{u}) : PartialOrder (ComplSet X) where
  le_refl _ := ⟨fun _ h ↦ h, fun _ h ↦ h⟩
  le_trans _ _ _ h₁ h₂ := ⟨fun _ hx ↦ h₂.1 (h₁.1 hx), fun _ hx ↦ h₁.2 (h₂.2 hx)⟩
  le_antisymm _ _ h₁ h₂ := ComplSet.ext (fun x ↦ ⟨@h₁.1 x, @h₂.1 x⟩) (fun x ↦ ⟨@h₂.2 x, @h₁.2 x⟩)
/-- Equality `𝑨 =_{ℰ^)( (X)} 𝑩` of complemented subsets (`𝑨 ⊆ 𝑩 ∧ 𝑩 ⊆ 𝑨`). -/
def ComplSet.Eqv (A B : ComplSet X) : Prop := A ≤ B ∧ B ≤ A
theorem ComplSet.ext_iff_eqv {A B : ComplSet X} : A = B ↔ ComplSet.Eqv A B :=
  ⟨fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩, fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂⟩
/-- The totality `ℰ^)( (X)` of complemented subsets of `X` as a Bishop set. -/
def ComplSet.bset (X : SetIneq.{u}) : BSet.{u} :=
  ⟨ComplSet X, ⟨ComplSet.Eqv, ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩,
    fun ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ ↦ ⟨le_trans h₁ h₃, le_trans h₄ h₂⟩⟩⟩⟩
/-- Type-(II) join `𝑨 ∨ 𝑩 = ((A¹ ∩ B¹) ∪ (A¹ ∩ B⁰) ∪ (A⁰ ∩ B¹), A⁰ ∩ B⁰)`. -/
def ComplSet.sup (A B : ComplSet X) : ComplSet X :=
  ⟨(A.pos ∩ B.pos) ∪ (A.pos ∩ B.neg) ∪ (A.neg ∩ B.pos), A.neg ∩ B.neg, fun _ hx _ hy ↦ by
    simp only [ExtSet.mem_union, ExtSet.mem_inter] at hx hy
    exact hx.elim (fun h ↦ h.elim (fun h₁ ↦ A.disj h₁.1 hy.1) (fun h₂ ↦ A.disj h₂.1 hy.1))
      fun h₃ ↦ B.disj h₃.2 hy.2⟩
/-- Type-(II) meet `𝑨 ∧ 𝑩 = (A¹ ∩ B¹, (A¹ ∩ B⁰) ∪ (A⁰ ∩ B¹) ∪ (A⁰ ∩ B⁰))`. -/
def ComplSet.inf (A B : ComplSet X) : ComplSet X :=
  ⟨A.pos ∩ B.pos, (A.pos ∩ B.neg) ∪ (A.neg ∩ B.pos) ∪ (A.neg ∩ B.neg), fun _ hx _ hy ↦ by
    simp only [ExtSet.mem_union, ExtSet.mem_inter] at hx hy
    exact hy.elim (fun h ↦ h.elim (fun h₁ ↦ B.disj hx.2 h₁.2) (fun h₂ ↦ A.disj hx.1 h₂.1))
      fun h₃ ↦ A.disj hx.1 h₃.1⟩
/-- Swap complement `-𝑨 = (A⁰, A¹)` of a complemented subset `𝑨`. -/
def ComplSet.compl (A : ComplSet X) : ComplSet X :=
  ⟨A.neg, A.pos, fun _ hx _ hy ↦ X.ineq_symm (A.disj hy hx)⟩
/-- Type-(II) difference `𝑨 - 𝑩 := 𝑨 ∧ (-𝑩)`. -/
def ComplSet.sdiff (A B : ComplSet X) : ComplSet X := A.inf B.compl
/-- `Max` (`⊔`) notation on `ComplSet X` for the type-(II) join `ComplSet.sup`. -/
instance instMaxComplSet (X : SetIneq.{u}) : Max (ComplSet X) := ⟨ComplSet.sup⟩
/-- `Min` (`⊓`) notation on `ComplSet X` for the type-(II) meet `ComplSet.inf`. -/
instance instMinComplSet (X : SetIneq.{u}) : Min (ComplSet X) := ⟨ComplSet.inf⟩
/-- `Neg` (`-`) notation on `ComplSet X` for the swap complement `ComplSet.compl`. -/
instance instNegComplSet (X : SetIneq.{u}) : Neg (ComplSet X) := ⟨ComplSet.compl⟩
/-- `Sub` (`-`) notation on `ComplSet X` for `ComplSet.sdiff`. -/
instance instSubComplSet (X : SetIneq.{u}) : Sub (ComplSet X) := ⟨ComplSet.sdiff⟩
@[simp] theorem ComplSet.pos_sup (A B : ComplSet X) :
    (A ⊔ B).pos = (A.pos ∩ B.pos) ∪ (A.pos ∩ B.neg) ∪ (A.neg ∩ B.pos) := rfl
@[simp] theorem ComplSet.neg_sup (A B : ComplSet X) : (A ⊔ B).neg = A.neg ∩ B.neg := rfl
@[simp] theorem ComplSet.pos_inf (A B : ComplSet X) : (A ⊓ B).pos = A.pos ∩ B.pos := rfl
@[simp] theorem ComplSet.neg_inf (A B : ComplSet X) :
    (A ⊓ B).neg = (A.pos ∩ B.neg) ∪ (A.neg ∩ B.pos) ∪ (A.neg ∩ B.neg) := rfl
@[simp] theorem ComplSet.pos_compl (A : ComplSet X) : (-A).pos = A.neg := rfl
@[simp] theorem ComplSet.neg_compl (A : ComplSet X) : (-A).neg = A.pos := rfl
@[simp] theorem ComplSet.sdiff_def (A B : ComplSet X) : A - B = A ⊓ -B := rfl
/-- Order-reversal law `𝑨 ⊆ 𝑩 ↔ -𝑩 ⊆ -𝑨` for complemented subsets. -/
theorem ComplSet.le_iff_compl_le_compl {A B : ComplSet X} : A ≤ B ↔ -B ≤ -A := and_comm
/-- Double-complement involution `-(-𝑨) = 𝑨`. -/
@[simp] theorem ComplSet.compl_compl (A : ComplSet X) : -(-A) = A := rfl
/-- Type-(I) join `𝑨 ∪ 𝑩 := (A¹ ∪ B¹, A⁰ ∩ B⁰)` in the first algebra of complemented subsets. -/
def ComplSet.union1 (A B : ComplSet X) : ComplSet X :=
  ⟨A.pos ∪ B.pos, A.neg ∩ B.neg, fun x hx y hy ↦ ((ExtSet.mem_union _ _ x).mp hx).elim
    (fun ha ↦ A.disj ha ((ExtSet.mem_inter _ _ y).mp hy).1)
    (fun hb ↦ B.disj hb ((ExtSet.mem_inter _ _ y).mp hy).2)⟩
/-- Type-(I) meet `𝑨 ∩ 𝑩 := (A¹ ∩ B¹, A⁰ ∪ B⁰)` in the first algebra of complemented subsets. -/
def ComplSet.inter1 (A B : ComplSet X) : ComplSet X :=
  ⟨A.pos ∩ B.pos, A.neg ∪ B.neg, fun x hx y hy ↦ ((ExtSet.mem_union _ _ y).mp hy).elim
    (fun ha ↦ A.disj ((ExtSet.mem_inter _ _ x).mp hx).1 ha)
    (fun hb ↦ B.disj ((ExtSet.mem_inter _ _ x).mp hx).2 hb)⟩
@[simp] theorem ComplSet.pos_union1 (A B : ComplSet X) : (A.union1 B).pos = A.pos ∪ B.pos := rfl
@[simp] theorem ComplSet.neg_union1 (A B : ComplSet X) : (A.union1 B).neg = A.neg ∩ B.neg := rfl
@[simp] theorem ComplSet.pos_inter1 (A B : ComplSet X) : (A.inter1 B).pos = A.pos ∩ B.pos := rfl
@[simp] theorem ComplSet.neg_inter1 (A B : ComplSet X) : (A.inter1 B).neg = A.neg ∪ B.neg := rfl
end ComplSetSetIneq

section ComplSetSetExtIneq
variable {X : SetExtIneq.{u}}
/-- Minimal-logic inclusion `A¹ ∩ A⁰ ⊆ ⦰_X` for any complemented subset `𝑨` of `X : SetExtIneq`. -/
theorem ComplSet.pos_inter_neg_subset_strongEmpty (X : SetExtIneq.{u})
    (A : ComplSet X.toSetIneq) : A.pos ∩ A.neg ⊆ strongEmpty X :=
  fun x h ↦ A.disj ((ExtSet.mem_inter _ _ x).mp h).1 ((ExtSet.mem_inter _ _ x).mp h).2
/-- Intuitionistic inclusion `⦰_X ⊆ A¹ ∩ A⁰` for any complemented subset `𝑨` of `X : SetExtIneq`. -/
theorem ComplSet.strongEmpty_subset_pos_inter_neg (X : SetExtIneq.{u})
    (A : ComplSet X.toSetIneq) : strongEmpty X ⊆ A.pos ∩ A.neg := strongEmpty_subset X _
/-- Equality `A¹ ∩ A⁰ = ⦰_X` for any complemented subset `𝑨` of `X : SetExtIneq`. -/
theorem ComplSet.pos_inter_neg_eq_strongEmpty (X : SetExtIneq.{u})
    (A : ComplSet X.toSetIneq) : A.pos ∩ A.neg = strongEmpty X :=
  ExtSet.ext_iff_eqv.mpr
    ⟨ComplSet.pos_inter_neg_subset_strongEmpty X A, ComplSet.strongEmpty_subset_pos_inter_neg X A⟩
/-- Global empty complemented subset `0_𝑿 := (⦰_X, X)` of `X : SetExtIneq`. -/
def ComplSet.zeroX (X : SetExtIneq.{u}) : ComplSet X.toSetIneq :=
  ⟨strongEmpty X, ExtSet.univ X.toBSet, fun x hx _ _ ↦ False.elim (X.not_ineq_self x hx)⟩
/-- Global coempty complemented subset `1_𝑿 := (X, ⦰_X)` of `X : SetExtIneq`. -/
def ComplSet.oneX (X : SetExtIneq.{u}) : ComplSet X.toSetIneq :=
  ⟨ExtSet.univ X.toBSet, strongEmpty X, fun _ _ y hy ↦ False.elim (X.not_ineq_self y hy)⟩
/-- Local unit `1_𝑨 := (dom(𝑨), ⦰_X)` associated to `𝑨 ∈ ℰ^)( (X)`. -/
def ComplSet.oneOf (A : ComplSet X.toSetIneq) : ComplSet X.toSetIneq :=
  ⟨A.dom, strongEmpty X, fun _ _ y hy ↦ False.elim (X.not_ineq_self y hy)⟩
/-- Local zero `0_𝑨 := (⦰_X, dom(𝑨))` associated to `𝑨 ∈ ℰ^)( (X)`. -/
def ComplSet.zeroOf (A : ComplSet X.toSetIneq) : ComplSet X.toSetIneq :=
  ⟨strongEmpty X, A.dom, fun x hx _ _ ↦ False.elim (X.not_ineq_self x hx)⟩
@[simp] theorem ComplSet.pos_zeroX : (ComplSet.zeroX X).pos = strongEmpty X := rfl
@[simp] theorem ComplSet.neg_zeroX : (ComplSet.zeroX X).neg = ExtSet.univ X.toBSet := rfl
@[simp] theorem ComplSet.pos_oneX : (ComplSet.oneX X).pos = ExtSet.univ X.toBSet := rfl
@[simp] theorem ComplSet.neg_oneX : (ComplSet.oneX X).neg = strongEmpty X := rfl
@[simp] theorem ComplSet.pos_oneOf (A : ComplSet X.toSetIneq) : (ComplSet.oneOf A).pos = A.dom :=
  rfl
@[simp] theorem ComplSet.neg_oneOf (A : ComplSet X.toSetIneq) :
    (ComplSet.oneOf A).neg = strongEmpty X := rfl
@[simp] theorem ComplSet.pos_zeroOf (A : ComplSet X.toSetIneq) :
    (ComplSet.zeroOf A).pos = strongEmpty X := rfl
@[simp] theorem ComplSet.neg_zeroOf (A : ComplSet X.toSetIneq) : (ComplSet.zeroOf A).neg = A.dom :=
  rfl
/-- Relative complement identity `(X, ⦰_X) - 𝑨 = -𝑨`. -/
theorem ComplSet.oneX_sub_eq_compl (X : SetExtIneq.{u}) (A : ComplSet X.toSetIneq) :
    ComplSet.oneX X - A = -A := by ext x <;> simp [X.not_ineq_self]
/-- Extensional subset `Empty(𝒳)` of empty complemented subsets of `X`. -/
def emptyComplSets (X : SetExtIneq.{u}) : ExtSet (ComplSet.bset X.toSetIneq) :=
  ⟨fun A ↦ ExtSet.Eqv A.pos (strongEmpty X), fun _ _ hAB hA ↦ ComplSet.ext_iff_eqv.mpr hAB ▸ hA⟩
/-- Extensional subset `coEmpty(𝒳)` of coempty complemented subsets of `X`. -/
def coEmptyComplSets (X : SetExtIneq.{u}) : ExtSet (ComplSet.bset X.toSetIneq) :=
  ⟨fun A ↦ ExtSet.Eqv A.neg (strongEmpty X), fun _ _ hAB hA ↦ ComplSet.ext_iff_eqv.mpr hAB ▸ hA⟩
/-- Bottom property `0_𝑿 ⊆ 𝑨` for every `𝑨 ∈ ℰ^)( (X)`. -/
theorem ComplSet.zeroX_le (A : ComplSet X.toSetIneq) : ComplSet.zeroX X ≤ A :=
  ⟨strongEmpty_subset X A.pos, fun x _ ↦ X.eqv_refl x⟩
/-- Top property `𝑨 ⊆ 1_𝑿` for every `𝑨 ∈ ℰ^)( (X)`. -/
theorem ComplSet.le_oneX (A : ComplSet X.toSetIneq) : A ≤ ComplSet.oneX X :=
  ⟨fun x _ ↦ X.eqv_refl x, strongEmpty_subset X A.neg⟩
/-- Complement of global and local zeros: `-0_𝑿 = 1_𝑿` and `-0_𝑨 = 1_𝑨`. -/
theorem ComplSet.compl_zeroX_and_zeroOf (A : ComplSet X.toSetIneq) :
    -(ComplSet.zeroX X) = ComplSet.oneX X ∧ -(ComplSet.zeroOf A) = ComplSet.oneOf A := ⟨rfl, rfl⟩
/-- Local excluded middle and non-contradiction laws `𝑨 ∨ (-𝑨) = 1_𝑨` and `𝑨 ∧ (-𝑨) = 0_𝑨`. -/
theorem ComplSet.sup_and_inf_compl_self (A : ComplSet X.toSetIneq) :
    A ⊔ -A = ComplSet.oneOf A ∧ A ⊓ -A = ComplSet.zeroOf A := by
  refine ⟨?_, ?_⟩
  · ext x <;> simp only [pos_sup, neg_sup, pos_compl, neg_compl, pos_oneOf, neg_oneOf,
      mem_dom, ExtSet.mem_union, ExtSet.mem_inter, mem_strongEmpty]
    exacts [by tauto, ⟨fun ⟨h₀, h₁⟩ ↦ A.disj h₁ h₀, fun hx ↦ False.elim (X.not_ineq_self x hx)⟩]
  · ext x <;> simp only [pos_inf, neg_inf, pos_compl, neg_compl, pos_zeroOf, neg_zeroOf,
      mem_dom, ExtSet.mem_union, ExtSet.mem_inter, mem_strongEmpty]
    exacts [⟨fun ⟨h₁, h₀⟩ ↦ A.disj h₁ h₀, fun hx ↦ False.elim (X.not_ineq_self x hx)⟩, by tauto]
/-- Neutrality of global and local zeros for type-(II) join: `0_𝑿 ∨ 𝑨 = 𝑨` and `0_𝑨 ∨ 𝑨 = 𝑨`. -/
theorem ComplSet.zeroX_and_zeroOf_sup (A : ComplSet X.toSetIneq) :
    ComplSet.zeroX X ⊔ A = A ∧ ComplSet.zeroOf A ⊔ A = A := by
  refine ⟨by ext x <;> simp [X.not_ineq_self], ?_⟩
  ext x <;> simp only [pos_sup, neg_sup, pos_zeroOf, neg_zeroOf, mem_dom, ExtSet.mem_union,
    ExtSet.mem_inter, mem_strongEmpty, X.not_ineq_self, false_and, false_or] <;> tauto
/-- Type-(II) meet with zeros: `0_𝑿 ∧ 𝑨 = 0_𝑨`, `0_𝑨 ∧ 𝑨 = 0_𝑨`, totality criterion, and type I. -/
theorem ComplSet.zeroX_and_zeroOf_inf (A : ComplSet X.toSetIneq) :
    ComplSet.zeroX X ⊓ A = ComplSet.zeroOf A ∧ ComplSet.zeroOf A ⊓ A = ComplSet.zeroOf A ∧
      (ComplSet.zeroX X ⊓ A = ComplSet.zeroX X ↔ A.IsTotal) ∧
      (ComplSet.zeroX X).inter1 A = ComplSet.zeroX X := by
  have h₁ : ComplSet.zeroX X ⊓ A = ComplSet.zeroOf A := by ext x <;> simp [X.not_ineq_self]
  refine ⟨h₁, ?_, ?_, by ext x <;> simp [X.not_ineq_self]⟩
  · ext x; · simp [X.not_ineq_self]
    · simp only [neg_inf, pos_zeroOf, neg_zeroOf, mem_dom, ExtSet.mem_union,
        ExtSet.mem_inter, mem_strongEmpty, X.not_ineq_self, false_and, false_or]; tauto
  · rw [h₁, ComplSet.ext_iff_eqv]; simp [ComplSet.Eqv, ComplSet.IsTotal, ExtSet.Eqv]
/-- Type-(II) join with units: `1_𝑿 ∨ 𝑨 = 1_𝑨`, `1_𝑨 ∨ 𝑨 = 1_𝑨`, totality criterion, and type I. -/
theorem ComplSet.oneX_and_oneOf_sup (A : ComplSet X.toSetIneq) :
    ComplSet.oneX X ⊔ A = ComplSet.oneOf A ∧ ComplSet.oneOf A ⊔ A = ComplSet.oneOf A ∧
      (ComplSet.oneX X ⊔ A = ComplSet.oneX X ↔ A.IsTotal) ∧
      (ComplSet.oneX X).union1 A = ComplSet.oneX X := by
  have h₁ : ComplSet.oneX X ⊔ A = ComplSet.oneOf A := by ext x <;> simp [X.not_ineq_self]
  refine ⟨h₁, ?_, ?_, by ext x <;> simp [X.not_ineq_self]⟩
  · ext x; · simp only [pos_sup, pos_oneOf, neg_oneOf, mem_dom, ExtSet.mem_union,
      ExtSet.mem_inter, mem_strongEmpty, X.not_ineq_self, false_and, or_false]; tauto
    · simp [X.not_ineq_self]
  · rw [h₁, ComplSet.ext_iff_eqv]; simp [ComplSet.Eqv, ComplSet.IsTotal, ExtSet.Eqv]
/-- Neutrality of global and local units for type-(II) meet: `1_𝑿 ∧ 𝑨 = 𝑨` and `1_𝑨 ∧ 𝑨 = 𝑨`. -/
theorem ComplSet.oneX_and_oneOf_inf (A : ComplSet X.toSetIneq) :
    ComplSet.oneX X ⊓ A = A ∧ ComplSet.oneOf A ⊓ A = A := by
  refine ⟨by ext x <;> simp [X.not_ineq_self], ?_⟩
  ext x; · simp only [pos_inf, pos_oneOf, mem_dom, ExtSet.mem_inter]; tauto
  · simp only [neg_inf, pos_oneOf, neg_oneOf, mem_dom, ExtSet.mem_union, ExtSet.mem_inter,
      mem_strongEmpty, X.not_ineq_self, false_and, or_false]; tauto
/-- Local zero of the complement: `0_{-𝑨} = 0_𝑨`. -/
@[simp] theorem ComplSet.zeroOf_compl (A : ComplSet X.toSetIneq) :
    ComplSet.zeroOf (-A) = ComplSet.zeroOf A := by ext x <;> simp [or_comm]
/-- Idempotence `0_{0_𝑿} = 0_𝑿` and `1_{1_𝑿} = 1_𝑿`. -/
theorem ComplSet.zeroOf_zeroX_and_oneOf_oneX (X : SetExtIneq.{u}) :
    ComplSet.zeroOf (ComplSet.zeroX X) = ComplSet.zeroX X ∧
      ComplSet.oneOf (ComplSet.oneX X) = ComplSet.oneX X := by
  refine ⟨?_, ?_⟩ <;> (ext x <;> simp [X.not_ineq_self])
/-- Iterated local zero laws `0_{0_𝑨} = 0_𝑨` and `0_{1_𝑨} = 0_𝑨`. -/
theorem ComplSet.zeroOf_zeroOf_and_oneOf (A : ComplSet X.toSetIneq) :
    ComplSet.zeroOf (ComplSet.zeroOf A) = ComplSet.zeroOf A ∧
      ComplSet.zeroOf (ComplSet.oneOf A) = ComplSet.zeroOf A := by
  refine ⟨?_, ?_⟩ <;> (ext x <;> simp [X.not_ineq_self])
end ComplSetSetExtIneq

end Papers.arxiv_2606_08176
