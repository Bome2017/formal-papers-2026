module

public import PaperLib.Algebra.Nearring.Basic
public import Mathlib.Algebra.Free

/-!
# Semigroups and Monoids with Left Zero and Their Explicit Free Constructions

Algebraic theory of semigroups with left zero and monoids with left zero, their morphism classes
and bundled homomorphisms, and the explicit word-and-left-zero constructions of the free semigroup
with left zero and the free monoid with left zero over an arbitrary generating type, formalizing
the multiplicative foundation of Stefan Veldsman, *Free nearrings* (`arXiv:2608.08992v1`,
`Free_nearrings.tex`).

In a not necessarily zero-symmetric right nearring $N$, left multiplication by $0_N$ annihilates
every element ($0_N a = 0_N$), whereas right multiplication by $0_N$ need not vanish; instead,
each element $a 0_N$ is again a left zero ($(a 0_N) b = a 0_N$). Consequently, the multiplicative
reduct $(N, \cdot, 0_N)$ lies in the category of semigroups with left zero, and the first stage of
constructing the free right nearring $F(X)$ (respectively, the free right nearring with identity)
over $X$ is the explicit construction of the free semigroup with left zero $R = R_w \cup R_0$
(respectively, the free monoid with left zero $R = R_w \cup R_0 \cup \{1_R\}$).

## Main declarations

- **Category of semigroups with left zero**:
  - `SemigroupWithLeftZero`: class of semigroups equipped with a left-absorbing zero `0 * a = 0`.
  - `SemigroupWithLeftZero.zero_mul_apply`, `SemigroupWithLeftZero.mul_zero_mul`: left-zero
    absorption by `0` and by every right multiple `a * 0`.
  - `Nearring.toSemigroupWithLeftZero`: canonical semigroup-with-left-zero structure on any right
    nearring.
  - `SemigroupWithLeftZeroHomClass`, `SemigroupWithLeftZeroHom` (`S₁ →ₙ*₀ S₂`): unbundled morphism
    class and bundled morphisms preserving `*` and `0`, with identity and composition API.
- **Category of monoids with left zero**:
  - `MonoidWithLeftZero`, `MonoidWithLeftZero.toSemigroupWithLeftZero`: class of monoids equipped
    with a left-absorbing zero `0 * a = 0` and diamond-free forgetful instance.
  - `Ring.toMonoidWithLeftZero`, `Ring.toSemigroupWithLeftZero_eq`: canonical
    monoid-with-left-zero structure on any associative unital ring and definitional compatibility
    with `Nearring.toSemigroupWithLeftZero`.
  - `MonoidWithLeftZeroHomClass`, `MonoidWithLeftZeroHom` (`S₁ →*ₗ₀ S₂`): unbundled morphism class
    and bundled morphisms preserving `*`, `1`, and `0`, with forgetful coercion to `S₁ →ₙ*₀ S₂`,
    identity, and composition API.
- **Explicit free semigroup with left zero** (`FreeSemigroupLeftZero X`):
  - `FreeSemigroupLeftZero`: inductive carrier with constructors `word`, `zero`, and `wordZero`,
    explicit 4-case multiplication, and `SemigroupWithLeftZero` structure.
  - `FreeSemigroupLeftZero.wordsSet`, `FreeSemigroupLeftZero.leftZeroSet`,
    `FreeSemigroupLeftZero.wordsSet_union_leftZeroSet`,
    `FreeSemigroupLeftZero.disjoint_wordsSet_leftZeroSet`,
    `FreeSemigroupLeftZero.mem_leftZeroSet_iff_mul_zero_eq`,
    `FreeSemigroupLeftZero.mul_eq_left_of_mem_leftZeroSet`,
    `FreeSemigroupLeftZero.mem_wordsSet_iff_mul_zero_ne`: decomposition $R = R_w \sqcup R_0$ and
    equational characterizations of $R_0$ and $R_w$.
  - `FreeSemigroupLeftZero.of`, `FreeSemigroupLeftZero.lift`,
    `FreeSemigroupLeftZero.lift_unique`, `FreeSemigroupLeftZero.hom_ext`,
    `FreeSemigroupLeftZero.liftEquiv`: generator inclusion and universal property in the category
    of semigroups with left zero.
- **Explicit free monoid with left zero** (`FreeMonoidLeftZero X`):
  - `FreeMonoidLeftZero`: inductive carrier with constructors `one`, `word`, `zero`, and
    `wordZero`, `Nontrivial` instance, explicit 6-case multiplication, and `MonoidWithLeftZero`
    structure.
  - `FreeMonoidLeftZero.wordsSet`, `FreeMonoidLeftZero.leftZeroSet`,
    `FreeMonoidLeftZero.wordsSet_union_leftZeroSet_union_singleton_one`,
    `FreeMonoidLeftZero.disjoint_wordsSet_leftZeroSet`,
    `FreeMonoidLeftZero.disjoint_wordsSet_singleton_one`,
    `FreeMonoidLeftZero.disjoint_leftZeroSet_singleton_one`,
    `FreeMonoidLeftZero.mem_leftZeroSet_iff_mul_zero_eq`,
    `FreeMonoidLeftZero.mul_eq_left_of_mem_leftZeroSet`: decomposition
    $R = R_w \sqcup R_0 \sqcup \{1_R\}$ and equational characterization of $R_0$.
  - `FreeMonoidLeftZero.of`, `FreeMonoidLeftZero.lift`, `FreeMonoidLeftZero.lift_unique`,
    `FreeMonoidLeftZero.hom_ext`, `FreeMonoidLeftZero.liftEquiv`,
    `FreeMonoidLeftZero.embedFreeSemigroupLeftZero`: generator inclusion, universal property in
    the category of monoids with left zero, and injective embedding of `FreeSemigroupLeftZero X`.

## Source correspondence

- `Free_nearrings.tex` (`arXiv:2608.08992v1`):
  - Section 1 (`lines 83–85`, multiplicative semigroup with left zero $0_N$ of a right nearring and
    left-zero property of $a 0_N$): `SemigroupWithLeftZero`, `SemigroupWithLeftZero.zero_mul_apply`,
    `SemigroupWithLeftZero.mul_zero_mul`, `Nearring.toSemigroupWithLeftZero`.
  - Section 2.1 (`lines 107–114`, category of semigroups with left zero and its morphisms):
    `SemigroupWithLeftZero`, `SemigroupWithLeftZeroHomClass`, `SemigroupWithLeftZeroHom`,
    `SemigroupWithLeftZeroHom.id`, `SemigroupWithLeftZeroHom.comp`.
  - Section 2.1 (`lines 115–135`, explicit construction $R = R_w \cup R_0$, product table, and
    freeness over $X$): `FreeSemigroupLeftZero`, `FreeSemigroupLeftZero.instMul`,
    `FreeSemigroupLeftZero.instSemigroupWithLeftZero`, `FreeSemigroupLeftZero.wordsSet`,
    `FreeSemigroupLeftZero.leftZeroSet`, `FreeSemigroupLeftZero.wordsSet_union_leftZeroSet`,
    `FreeSemigroupLeftZero.disjoint_wordsSet_leftZeroSet`,
    `FreeSemigroupLeftZero.mem_leftZeroSet_iff_mul_zero_eq`,
    `FreeSemigroupLeftZero.mul_eq_left_of_mem_leftZeroSet`,
    `FreeSemigroupLeftZero.mem_wordsSet_iff_mul_zero_ne`, `FreeSemigroupLeftZero.of`,
    `FreeSemigroupLeftZero.lift`, `FreeSemigroupLeftZero.liftEquiv`.
  - Section 2 Example (`lines 519–528`, category of semigroups with identity $1_S$ and left zero
    $0_S$ and its morphisms): `MonoidWithLeftZero`, `MonoidWithLeftZero.toSemigroupWithLeftZero`,
    `Ring.toMonoidWithLeftZero`, `MonoidWithLeftZeroHomClass`, `MonoidWithLeftZeroHom`,
    `MonoidWithLeftZeroHom.id`, `MonoidWithLeftZeroHom.comp`,
    `MonoidWithLeftZeroHom.toSemigroupWithLeftZeroHom`.
  - Section 2 Example (`lines 529–555`, explicit construction $R = R_w \cup R_0 \cup \{1_R\}$,
    6-case product table, and freeness over $X$): `FreeMonoidLeftZero`,
    `FreeMonoidLeftZero.instNontrivial`, `FreeMonoidLeftZero.instMul`,
    `FreeMonoidLeftZero.instMonoidWithLeftZero`, `FreeMonoidLeftZero.wordsSet`,
    `FreeMonoidLeftZero.leftZeroSet`,
    `FreeMonoidLeftZero.wordsSet_union_leftZeroSet_union_singleton_one`,
    `FreeMonoidLeftZero.disjoint_wordsSet_leftZeroSet`,
    `FreeMonoidLeftZero.disjoint_wordsSet_singleton_one`,
    `FreeMonoidLeftZero.disjoint_leftZeroSet_singleton_one`,
    `FreeMonoidLeftZero.mem_leftZeroSet_iff_mul_zero_eq`,
    `FreeMonoidLeftZero.mul_eq_left_of_mem_leftZeroSet`, `FreeMonoidLeftZero.of`,
    `FreeMonoidLeftZero.lift`, `FreeMonoidLeftZero.liftEquiv`.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2608_08992

/-! ### Category of Semigroups with Left Zero -/

/-- A semigroup with left zero is a semigroup `(S, *)` equipped with a distinguished element
`0 : S` that absorbs every element from the left: `0 * a = 0` for all `a : S`. -/
class SemigroupWithLeftZero (S : Type*) extends Semigroup S, Zero S where
  /-- Left multiplication by `0` absorbs every element: `0 * a = 0`. -/
  zero_mul : ∀ a : S, (0 : S) * a = 0

namespace SemigroupWithLeftZero

section Basic

variable {S : Type*} [SemigroupWithLeftZero S]

/-- Left multiplication by `0` in a semigroup with left zero absorbs every element: `0 * a = 0`. -/
@[simp, grind =]
theorem zero_mul_apply (a : S) : (0 : S) * a = 0 := SemigroupWithLeftZero.zero_mul a

/-- In any semigroup with left zero `S`, every element of the form `a * 0` is itself a left zero:
`(a * 0) * b = a * 0` for all `a, b : S`. -/
@[simp, grind =]
theorem mul_zero_mul (a b : S) : (a * 0) * b = a * 0 := by rw [mul_assoc, zero_mul_apply]

end Basic

end SemigroupWithLeftZero

namespace Nearring

/-- Every right nearring is canonically a semigroup with left zero under its multiplication and
additive identity `0`. -/
instance toSemigroupWithLeftZero {N : Type*} [Nearring N] : SemigroupWithLeftZero N where
  zero_mul := Nearring.zero_mul

end Nearring

/-- `SemigroupWithLeftZeroHomClass F S₁ S₂` states that `F` is a type of morphisms between
semigroups with left zero, preserving both multiplication and `0`. -/
class SemigroupWithLeftZeroHomClass (F : Type*) (S₁ S₂ : outParam Type*)
    [SemigroupWithLeftZero S₁] [SemigroupWithLeftZero S₂] [FunLike F S₁ S₂] : Prop
    extends MulHomClass F S₁ S₂, ZeroHomClass F S₁ S₂

section SemigroupWithLeftZeroHomClassLemmas

variable {F S₁ S₂ : Type*} [SemigroupWithLeftZero S₁] [SemigroupWithLeftZero S₂]
  [FunLike F S₁ S₂] [SemigroupWithLeftZeroHomClass F S₁ S₂]

/-- Any morphism of semigroups with left zero sends a right-zero multiple `a * 0` to `f a * 0`. -/
theorem SemigroupWithLeftZeroHomClass.map_mul_zero (f : F) (a : S₁) : f (a * 0) = f a * 0 := by
  rw [map_mul, map_zero]

end SemigroupWithLeftZeroHomClassLemmas

/-- Bundled morphism `S₁ →ₙ*₀ S₂` between semigroups with left zero, preserving multiplication
and `0`. -/
structure SemigroupWithLeftZeroHom (S₁ S₂ : Type*)
    [SemigroupWithLeftZero S₁] [SemigroupWithLeftZero S₂]
    extends ZeroHom S₁ S₂, S₁ →ₙ* S₂

/-- `S₁ →ₙ*₀ S₂` denotes the type of bundled morphisms of semigroups with left zero. -/
scoped infixr:25 " →ₙ*₀ " => SemigroupWithLeftZeroHom

attribute [nolint docBlame] SemigroupWithLeftZeroHom.toMulHom
attribute [nolint docBlame] SemigroupWithLeftZeroHom.toZeroHom

namespace SemigroupWithLeftZeroHom

section Morphisms

variable {S₁ S₂ S₃ S₄ : Type*} [SemigroupWithLeftZero S₁] [SemigroupWithLeftZero S₂]
  [SemigroupWithLeftZero S₃] [SemigroupWithLeftZero S₄]

/-- Coercion of a bundled `SemigroupWithLeftZeroHom` to its underlying function. -/
instance instFunLike : FunLike (S₁ →ₙ*₀ S₂) S₁ S₂ where
  coe f := f.toFun
  coe_injective f g h := by obtain ⟨⟨_, _⟩, _⟩ := f; obtain ⟨⟨_, _⟩, _⟩ := g; congr

/-- Bundled `SemigroupWithLeftZeroHom`s satisfy `SemigroupWithLeftZeroHomClass`. -/
instance instSemigroupWithLeftZeroHomClass :
    SemigroupWithLeftZeroHomClass (S₁ →ₙ*₀ S₂) S₁ S₂ where
  map_mul f := f.map_mul'
  map_zero f := f.map_zero'

attribute [coe] toMulHom toZeroHom

/-- Upcast a `SemigroupWithLeftZeroHom` to its underlying semigroup homomorphism `S₁ →ₙ* S₂`. -/
instance instCoeToMulHom : Coe (S₁ →ₙ*₀ S₂) (S₁ →ₙ* S₂) := ⟨toMulHom⟩

/-- Upcast a `SemigroupWithLeftZeroHom` to its underlying zero-preserving map `ZeroHom S₁ S₂`. -/
instance instCoeToZeroHom : Coe (S₁ →ₙ*₀ S₂) (ZeroHom S₁ S₂) := ⟨toZeroHom⟩

@[simp, grind =] theorem toFun_eq_coe (f : S₁ →ₙ*₀ S₂) : f.toFun = f := rfl
@[simp, grind =] theorem coe_mk (f : ZeroHom S₁ S₂) (hmul) :
    ((⟨f, hmul⟩ : S₁ →ₙ*₀ S₂) : S₁ → S₂) = f := rfl
@[simp, grind =] theorem coe_toZeroHom (f : S₁ →ₙ*₀ S₂) : (f.toZeroHom : S₁ → S₂) = f := rfl
@[simp, grind =] theorem coe_toMulHom (f : S₁ →ₙ*₀ S₂) : (f.toMulHom : S₁ → S₂) = f := rfl

/-- Two morphisms of semigroups with left zero are equal if they agree pointwise. -/
@[ext] theorem ext {f g : S₁ →ₙ*₀ S₂} (h : ∀ x : S₁, f x = g x) : f = g := DFunLike.ext f g h

/-- Rebundle any map satisfying `SemigroupWithLeftZeroHomClass` as a `S₁ →ₙ*₀ S₂`. -/
def ofClass {F : Type*} [FunLike F S₁ S₂] [SemigroupWithLeftZeroHomClass F S₁ S₂]
    (f : F) : S₁ →ₙ*₀ S₂ where
  toFun := f
  map_zero' := map_zero f
  map_mul' := map_mul f

/-- Explicit formula for `SemigroupWithLeftZeroHom.ofClass`. -/
theorem ofClass_def {F : Type*} [FunLike F S₁ S₂] [SemigroupWithLeftZeroHomClass F S₁ S₂]
    (f : F) : ofClass f = { toFun := f, map_zero' := map_zero f, map_mul' := map_mul f } := rfl

@[simp, grind =] theorem ofClass_apply {F : Type*} [FunLike F S₁ S₂]
    [SemigroupWithLeftZeroHomClass F S₁ S₂] (f : F) (x : S₁) : ofClass f x = f x := rfl

/-- The identity morphism on a semigroup with left zero `S`. -/
def id (S : Type*) [SemigroupWithLeftZero S] : S →ₙ*₀ S where
  toFun x := x
  map_zero' := rfl
  map_mul' _ _ := rfl

/-- Explicit formula for `SemigroupWithLeftZeroHom.id`. -/
theorem id_def (S : Type*) [SemigroupWithLeftZero S] :
    id S = { toFun := fun x ↦ x, map_zero' := rfl, map_mul' := fun _ _ ↦ rfl } := rfl

/-- Default inhabitant of `S₁ →ₙ*₀ S₁` given by the identity morphism. -/
instance instInhabited : Inhabited (S₁ →ₙ*₀ S₁) := ⟨id S₁⟩

@[simp, grind =] theorem id_apply (x : S₁) : id S₁ x = x := rfl

/-- Function coercion of `SemigroupWithLeftZeroHom.id`. -/
theorem coe_id : (id S₁ : S₁ → S₁) = _root_.id := rfl

/-- Composition of morphisms of semigroups with left zero. -/
def comp (g : S₂ →ₙ*₀ S₃) (f : S₁ →ₙ*₀ S₂) : S₁ →ₙ*₀ S₃ where
  toFun x := g (f x)
  map_zero' := by simp
  map_mul' x y := by simp

/-- Explicit formula for `SemigroupWithLeftZeroHom.comp`. -/
theorem comp_def (g : S₂ →ₙ*₀ S₃) (f : S₁ →ₙ*₀ S₂) :
    g.comp f =
      { toFun := fun x ↦ g (f x), map_zero' := by simp, map_mul' := fun x y ↦ by simp } := rfl

@[simp, grind =]
theorem comp_apply (g : S₂ →ₙ*₀ S₃) (f : S₁ →ₙ*₀ S₂) (x : S₁) : g.comp f x = g (f x) := rfl

/-- Function coercion of `SemigroupWithLeftZeroHom.comp`. -/
theorem coe_comp (g : S₂ →ₙ*₀ S₃) (f : S₁ →ₙ*₀ S₂) : (g.comp f : S₁ → S₃) = g ∘ f := rfl

/-- Right identity law for composition of morphisms of semigroups with left zero. -/
@[simp, grind =] theorem comp_id (f : S₁ →ₙ*₀ S₂) : f.comp (id S₁) = f := ext fun _ ↦ rfl

/-- Left identity law for composition of morphisms of semigroups with left zero. -/
@[simp, grind =] theorem id_comp (f : S₁ →ₙ*₀ S₂) : (id S₂).comp f = f := ext fun _ ↦ rfl

/-- Associativity of composition of morphisms of semigroups with left zero. -/
@[simp, grind =]
theorem comp_assoc (h : S₃ →ₙ*₀ S₄) (g : S₂ →ₙ*₀ S₃) (f : S₁ →ₙ*₀ S₂) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end Morphisms

end SemigroupWithLeftZeroHom

/-! ### Category of Monoids with Left Zero -/

/-- A monoid with left zero is a multiplicative monoid `(S, *, 1)` equipped with a distinguished
element `0 : S` that absorbs every element from the left: `0 * a = 0` for all `a : S`. -/
class MonoidWithLeftZero (S : Type*) extends Monoid S, Zero S where
  /-- Left multiplication by `0` absorbs every element: `0 * a = 0`. -/
  zero_mul : ∀ a : S, (0 : S) * a = 0

namespace MonoidWithLeftZero

/-- Every monoid with left zero is canonically a semigroup with left zero, sharing the same
underlying semigroup and zero instances. -/
instance toSemigroupWithLeftZero {S : Type*} [MonoidWithLeftZero S] :
    SemigroupWithLeftZero S where
  zero_mul := MonoidWithLeftZero.zero_mul

end MonoidWithLeftZero

namespace Ring

/-- Every associative unital ring is canonically a monoid with left zero under its multiplication,
multiplicative identity `1`, and additive identity `0`. -/
instance toMonoidWithLeftZero {R : Type*} [Ring R] : MonoidWithLeftZero R where
  zero_mul := zero_mul

/-- On any associative unital ring `R`, the `SemigroupWithLeftZero` instance inherited via
`Nearring` agrees definitionally with the one inherited via `MonoidWithLeftZero`. -/
theorem toSemigroupWithLeftZero_eq {R : Type*} [Ring R] :
    (Nearring.toSemigroupWithLeftZero : SemigroupWithLeftZero R) =
      MonoidWithLeftZero.toSemigroupWithLeftZero := rfl

end Ring

/-- `MonoidWithLeftZeroHomClass F S₁ S₂` states that `F` is a type of morphisms between monoids
with left zero, preserving multiplication, `1`, and `0`. -/
class MonoidWithLeftZeroHomClass (F : Type*) (S₁ S₂ : outParam Type*)
    [MonoidWithLeftZero S₁] [MonoidWithLeftZero S₂] [FunLike F S₁ S₂] : Prop
    extends MonoidHomClass F S₁ S₂, ZeroHomClass F S₁ S₂

namespace MonoidWithLeftZeroHomClass

/-- Every morphism class of monoids with left zero is also a morphism class of semigroups with
left zero. -/
instance toSemigroupWithLeftZeroHomClass {F S₁ S₂ : Type*}
    [MonoidWithLeftZero S₁] [MonoidWithLeftZero S₂] [FunLike F S₁ S₂]
    [MonoidWithLeftZeroHomClass F S₁ S₂] :
    SemigroupWithLeftZeroHomClass F S₁ S₂ where

end MonoidWithLeftZeroHomClass

/-- Bundled morphism `S₁ →*ₗ₀ S₂` between monoids with left zero, preserving multiplication, `1`,
and `0`. -/
structure MonoidWithLeftZeroHom (S₁ S₂ : Type*)
    [MonoidWithLeftZero S₁] [MonoidWithLeftZero S₂]
    extends ZeroHom S₁ S₂, S₁ →* S₂

/-- `S₁ →*ₗ₀ S₂` denotes the type of bundled morphisms of monoids with left zero. -/
scoped infixr:25 " →*ₗ₀ " => MonoidWithLeftZeroHom

attribute [nolint docBlame] MonoidWithLeftZeroHom.toMonoidHom
attribute [nolint docBlame] MonoidWithLeftZeroHom.toZeroHom

namespace MonoidWithLeftZeroHom

section Morphisms

variable {S₁ S₂ S₃ S₄ : Type*} [MonoidWithLeftZero S₁] [MonoidWithLeftZero S₂]
  [MonoidWithLeftZero S₃] [MonoidWithLeftZero S₄]

/-- Coercion of a bundled `MonoidWithLeftZeroHom` to its underlying function. -/
instance instFunLike : FunLike (S₁ →*ₗ₀ S₂) S₁ S₂ where
  coe f := f.toFun
  coe_injective f g h := by obtain ⟨⟨_, _⟩, _, _⟩ := f; obtain ⟨⟨_, _⟩, _, _⟩ := g; congr

/-- Bundled `MonoidWithLeftZeroHom`s satisfy `MonoidWithLeftZeroHomClass`. -/
instance instMonoidWithLeftZeroHomClass :
    MonoidWithLeftZeroHomClass (S₁ →*ₗ₀ S₂) S₁ S₂ where
  map_mul f := f.map_mul'
  map_one f := f.map_one'
  map_zero f := f.map_zero'

attribute [coe] toMonoidHom toZeroHom

/-- Upcast a `MonoidWithLeftZeroHom` to its underlying monoid homomorphism `S₁ →* S₂`. -/
instance instCoeToMonoidHom : Coe (S₁ →*ₗ₀ S₂) (S₁ →* S₂) := ⟨toMonoidHom⟩

/-- Upcast a `MonoidWithLeftZeroHom` to its underlying zero-preserving map `ZeroHom S₁ S₂`. -/
instance instCoeToZeroHom : Coe (S₁ →*ₗ₀ S₂) (ZeroHom S₁ S₂) := ⟨toZeroHom⟩

@[simp, grind =] theorem toFun_eq_coe (f : S₁ →*ₗ₀ S₂) : f.toFun = f := rfl
@[simp, grind =] theorem coe_mk (f : ZeroHom S₁ S₂) (hone hmul) :
    ((⟨f, hone, hmul⟩ : S₁ →*ₗ₀ S₂) : S₁ → S₂) = f := rfl
@[simp, grind =] theorem coe_toZeroHom (f : S₁ →*ₗ₀ S₂) : (f.toZeroHom : S₁ → S₂) = f := rfl
@[simp, grind =] theorem coe_toMonoidHom (f : S₁ →*ₗ₀ S₂) : (f.toMonoidHom : S₁ → S₂) = f := rfl

/-- Forget the preservation of `1` to view a `MonoidWithLeftZeroHom` as a
`SemigroupWithLeftZeroHom`. -/
@[coe]
def toSemigroupWithLeftZeroHom (f : S₁ →*ₗ₀ S₂) : S₁ →ₙ*₀ S₂ where
  toFun := f
  map_zero' := map_zero f
  map_mul' := map_mul f

/-- Upcast a `MonoidWithLeftZeroHom` to a `SemigroupWithLeftZeroHom`. -/
instance instCoeToSemigroupWithLeftZeroHom : Coe (S₁ →*ₗ₀ S₂) (S₁ →ₙ*₀ S₂) :=
  ⟨toSemigroupWithLeftZeroHom⟩

/-- Explicit formula for `MonoidWithLeftZeroHom.toSemigroupWithLeftZeroHom`. -/
theorem toSemigroupWithLeftZeroHom_def (f : S₁ →*ₗ₀ S₂) :
    f.toSemigroupWithLeftZeroHom =
      { toFun := f, map_zero' := map_zero f, map_mul' := map_mul f } := rfl

@[simp, grind =]
theorem toSemigroupWithLeftZeroHom_apply (f : S₁ →*ₗ₀ S₂) (x : S₁) :
    f.toSemigroupWithLeftZeroHom x = f x := rfl

/-- Function coercion of `MonoidWithLeftZeroHom.toSemigroupWithLeftZeroHom`. -/
theorem coe_toSemigroupWithLeftZeroHom (f : S₁ →*ₗ₀ S₂) :
    (f.toSemigroupWithLeftZeroHom : S₁ → S₂) = f := rfl

/-- Two morphisms of monoids with left zero are equal if they agree pointwise. -/
@[ext] theorem ext {f g : S₁ →*ₗ₀ S₂} (h : ∀ x : S₁, f x = g x) : f = g := DFunLike.ext f g h

/-- Rebundle any map satisfying `MonoidWithLeftZeroHomClass` as a `S₁ →*ₗ₀ S₂`. -/
def ofClass {F : Type*} [FunLike F S₁ S₂] [MonoidWithLeftZeroHomClass F S₁ S₂]
    (f : F) : S₁ →*ₗ₀ S₂ where
  toFun := f
  map_zero' := map_zero f
  map_one' := map_one f
  map_mul' := map_mul f

/-- Explicit formula for `MonoidWithLeftZeroHom.ofClass`. -/
theorem ofClass_def {F : Type*} [FunLike F S₁ S₂] [MonoidWithLeftZeroHomClass F S₁ S₂] (f : F) :
    ofClass f =
      { toFun := f, map_zero' := map_zero f, map_one' := map_one f, map_mul' := map_mul f } := rfl

@[simp, grind =] theorem ofClass_apply {F : Type*} [FunLike F S₁ S₂]
    [MonoidWithLeftZeroHomClass F S₁ S₂] (f : F) (x : S₁) : ofClass f x = f x := rfl

/-- The identity morphism on a monoid with left zero `S`. -/
def id (S : Type*) [MonoidWithLeftZero S] : S →*ₗ₀ S where
  toFun x := x
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Explicit formula for `MonoidWithLeftZeroHom.id`. -/
theorem id_def (S : Type*) [MonoidWithLeftZero S] :
    id S =
      { toFun := fun x ↦ x, map_zero' := rfl, map_one' := rfl, map_mul' := fun _ _ ↦ rfl } := rfl

/-- Default inhabitant of `S₁ →*ₗ₀ S₁` given by the identity morphism. -/
instance instInhabited : Inhabited (S₁ →*ₗ₀ S₁) := ⟨id S₁⟩

@[simp, grind =] theorem id_apply (x : S₁) : id S₁ x = x := rfl

/-- Function coercion of `MonoidWithLeftZeroHom.id`. -/
theorem coe_id : (id S₁ : S₁ → S₁) = _root_.id := rfl

@[simp, grind =] theorem toSemigroupWithLeftZeroHom_id :
    (id S₁).toSemigroupWithLeftZeroHom = SemigroupWithLeftZeroHom.id S₁ := rfl

/-- Composition of morphisms of monoids with left zero. -/
def comp (g : S₂ →*ₗ₀ S₃) (f : S₁ →*ₗ₀ S₂) : S₁ →*ₗ₀ S₃ where
  toFun x := g (f x)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by simp

/-- Explicit formula for `MonoidWithLeftZeroHom.comp`. -/
theorem comp_def (g : S₂ →*ₗ₀ S₃) (f : S₁ →*ₗ₀ S₂) :
    g.comp f =
      { toFun := fun x ↦ g (f x)
        map_zero' := by simp
        map_one' := by simp
        map_mul' := fun x y ↦ by simp } := rfl

@[simp, grind =]
theorem comp_apply (g : S₂ →*ₗ₀ S₃) (f : S₁ →*ₗ₀ S₂) (x : S₁) : g.comp f x = g (f x) := rfl

/-- Function coercion of `MonoidWithLeftZeroHom.comp`. -/
theorem coe_comp (g : S₂ →*ₗ₀ S₃) (f : S₁ →*ₗ₀ S₂) : (g.comp f : S₁ → S₃) = g ∘ f := rfl

/-- Right identity law for composition of morphisms of monoids with left zero. -/
@[simp, grind =] theorem comp_id (f : S₁ →*ₗ₀ S₂) : f.comp (id S₁) = f := ext fun _ ↦ rfl

/-- Left identity law for composition of morphisms of monoids with left zero. -/
@[simp, grind =] theorem id_comp (f : S₁ →*ₗ₀ S₂) : (id S₂).comp f = f := ext fun _ ↦ rfl

/-- Associativity of composition of morphisms of monoids with left zero. -/
@[simp, grind =]
theorem comp_assoc (h : S₃ →*ₗ₀ S₄) (g : S₂ →*ₗ₀ S₃) (f : S₁ →*ₗ₀ S₂) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp, grind =]
theorem toSemigroupWithLeftZeroHom_comp (g : S₂ →*ₗ₀ S₃) (f : S₁ →*ₗ₀ S₂) :
    (g.comp f).toSemigroupWithLeftZeroHom =
      g.toSemigroupWithLeftZeroHom.comp f.toSemigroupWithLeftZeroHom := rfl

end Morphisms

end MonoidWithLeftZeroHom

/-! ### Explicit Free Semigroup with Left Zero -/

/-- The explicit free semigroup with left zero over a generating type `X`, decomposed into
nonempty words `word w` (`w : FreeSemigroup X`), the adjoined left zero `zero`, and formal
right-zero products `wordZero w` (`w : FreeSemigroup X`). -/
inductive FreeSemigroupLeftZero (X : Type u) : Type u
  /-- A nonempty word over `X` in the free semigroup part $R_w$. -/
  | word (w : FreeSemigroup X) : FreeSemigroupLeftZero X
  /-- The adjoined left zero element $0_R$. -/
  | zero : FreeSemigroupLeftZero X
  /-- The formal product $w 0_R$ of a nonempty word `w` with the left zero $0_R$. -/
  | wordZero (w : FreeSemigroup X) : FreeSemigroupLeftZero X
  deriving DecidableEq

attribute [nolint simpNF] FreeSemigroupLeftZero.zero.sizeOf_spec

namespace FreeSemigroupLeftZero

section AlgebraicStructure

variable {X : Type u}

/-- Distinguished left zero element `0` of `FreeSemigroupLeftZero X`, defined as `zero`. -/
instance instZero : Zero (FreeSemigroupLeftZero X) where zero := .zero

/-- Default inhabitant of `FreeSemigroupLeftZero X`, given by `0`. -/
instance instInhabited : Inhabited (FreeSemigroupLeftZero X) where default := 0

/-- Normalization of the constructor `FreeSemigroupLeftZero.zero` to `0`. -/
@[simp, grind =]
theorem zero_eq : FreeSemigroupLeftZero.zero = (0 : FreeSemigroupLeftZero X) := rfl

/-- Explicit definition of `0` in `FreeSemigroupLeftZero X`. -/
theorem zero_def : (0 : FreeSemigroupLeftZero X) = FreeSemigroupLeftZero.zero := rfl

/-- The constructor `word` is injective. -/
theorem word_injective : Function.Injective (word : FreeSemigroup X → FreeSemigroupLeftZero X) :=
  fun _ _ h ↦ word.inj h

/-- The constructor `wordZero` is injective. -/
theorem wordZero_injective :
    Function.Injective (wordZero : FreeSemigroup X → FreeSemigroupLeftZero X) :=
  fun _ _ h ↦ wordZero.inj h

@[simp] theorem word_ne_zero (w : FreeSemigroup X) : word w ≠ (0 : FreeSemigroupLeftZero X) :=
  fun h ↦ by cases h
@[simp] theorem zero_ne_word (w : FreeSemigroup X) : (0 : FreeSemigroupLeftZero X) ≠ word w :=
  fun h ↦ by cases h
@[simp] theorem wordZero_ne_zero (w : FreeSemigroup X) :
    wordZero w ≠ (0 : FreeSemigroupLeftZero X) := fun h ↦ by cases h
@[simp] theorem zero_ne_wordZero (w : FreeSemigroup X) :
    (0 : FreeSemigroupLeftZero X) ≠ wordZero w := fun h ↦ by cases h

/-- A nonempty word `word u` is never equal to a formal right-zero product `wordZero w`. -/
theorem word_ne_wordZero (u w : FreeSemigroup X) : word u ≠ wordZero w := fun h ↦ by cases h

/-- `FreeSemigroupLeftZero X` is nontrivial whenever `X` is nonempty. -/
instance instNontrivial [Nonempty X] : Nontrivial (FreeSemigroupLeftZero X) :=
  let ⟨x⟩ := ‹Nonempty X›
  ⟨⟨word (.of x), 0, word_ne_zero (.of x)⟩⟩

/-- Explicit multiplication on `FreeSemigroupLeftZero X`: concatenation on nonempty words, formal
right-zero attachment `word u * 0 = wordZero u` and `word u * wordZero w = wordZero (u * w)`, and
left absorption by `0` and `wordZero u`. -/
instance instMul : Mul (FreeSemigroupLeftZero X) where
  mul u v :=
    match u, v with
    | .word u, .word v => .word (u * v)
    | .word u, .zero => .wordZero u
    | .word u, .wordZero w => .wordZero (u * w)
    | .zero, _ => .zero
    | .wordZero u, _ => .wordZero u

/-- Product of two nonempty words in `FreeSemigroupLeftZero X` is their concatenated word. -/
@[simp, grind =]
theorem word_mul_word (u v : FreeSemigroup X) : word u * word v = word (u * v) := rfl

/-- Multiplying a nonempty word `word u` on the right by `0` produces `wordZero u`. -/
@[simp, grind =]
theorem word_mul_zero (u : FreeSemigroup X) : word u * 0 = wordZero u := rfl

/-- Multiplying `word u` on the right by `wordZero w` produces `wordZero (u * w)`. -/
@[simp, grind =]
theorem word_mul_wordZero (u w : FreeSemigroup X) : word u * wordZero w = wordZero (u * w) := rfl

/-- Every element `wordZero u` is a left zero in `FreeSemigroupLeftZero X`. -/
@[simp, grind =]
theorem wordZero_mul (u : FreeSemigroup X) (v : FreeSemigroupLeftZero X) :
    wordZero u * v = wordZero u := rfl

/-- Left multiplication by `0` absorbs every element of `FreeSemigroupLeftZero X`. -/
@[grind =]
theorem zero_mul (v : FreeSemigroupLeftZero X) : (0 : FreeSemigroupLeftZero X) * v = 0 := rfl

/-- Associativity of multiplication on `FreeSemigroupLeftZero X`. -/
protected theorem mul_assoc (a b c : FreeSemigroupLeftZero X) : a * b * c = a * (b * c) := by
  cases a with
  | zero => rfl
  | wordZero u => rfl
  | word u =>
    cases b with
    | zero => rfl
    | wordZero v => rfl
    | word v =>
      cases c with
      | word w => exact congrArg word (mul_assoc u v w)
      | zero => rfl
      | wordZero w => exact congrArg wordZero (mul_assoc u v w)

/-- Semigroup structure on `FreeSemigroupLeftZero X`. -/
instance instSemigroup : Semigroup (FreeSemigroupLeftZero X) where
  mul_assoc := FreeSemigroupLeftZero.mul_assoc

/-- Semigroup-with-left-zero structure on `FreeSemigroupLeftZero X`. -/
instance instSemigroupWithLeftZero : SemigroupWithLeftZero (FreeSemigroupLeftZero X) where
  zero_mul := zero_mul

/-- In `FreeSemigroupLeftZero X`, a product `u * v` equals `0` if and only if `u = 0`. -/
@[simp, grind =]
theorem mul_eq_zero_iff {u v : FreeSemigroupLeftZero X} : u * v = 0 ↔ u = 0 := by
  cases u <;> cases v <;> simp

/-- Bundled semigroup homomorphism embedding `FreeSemigroup X` into `FreeSemigroupLeftZero X` via
`word`. -/
def wordMulHom : FreeSemigroup X →ₙ* FreeSemigroupLeftZero X where
  toFun := word
  map_mul' := word_mul_word

/-- Explicit formula for `FreeSemigroupLeftZero.wordMulHom`. -/
theorem wordMulHom_def :
    (wordMulHom : FreeSemigroup X →ₙ* FreeSemigroupLeftZero X) =
      { toFun := word, map_mul' := word_mul_word } := rfl

@[simp, grind =]
theorem wordMulHom_apply (w : FreeSemigroup X) : wordMulHom w = word w := rfl

end AlgebraicStructure

section DecompositionSubsets

/-- The subset $R_w$ of nonempty words in `FreeSemigroupLeftZero X`. -/
def wordsSet (X : Type u) : Set (FreeSemigroupLeftZero X) := Set.range word

/-- Explicit definition of `FreeSemigroupLeftZero.wordsSet`. -/
theorem wordsSet_def (X : Type u) : wordsSet X = Set.range word := rfl

/-- The subset $R_0 = \{0\} \cup \{w 0 \mid w \in R_w\}$ of left zeros in
`FreeSemigroupLeftZero X`. -/
def leftZeroSet (X : Type u) : Set (FreeSemigroupLeftZero X) := {0} ∪ Set.range wordZero

/-- Explicit definition of `FreeSemigroupLeftZero.leftZeroSet`. -/
theorem leftZeroSet_def (X : Type u) : leftZeroSet X = {0} ∪ Set.range wordZero := rfl

variable {X : Type u}

/-- Membership in `wordsSet X` characterizes elements of the form `word w`. -/
@[grind =]
theorem mem_wordsSet_iff {u : FreeSemigroupLeftZero X} :
    u ∈ wordsSet X ↔ ∃ w : FreeSemigroup X, word w = u := Iff.rfl

@[simp] theorem word_mem_wordsSet (w : FreeSemigroup X) : word w ∈ wordsSet X := ⟨w, rfl⟩
@[simp] theorem zero_notMem_wordsSet : (0 : FreeSemigroupLeftZero X) ∉ wordsSet X := by
  rintro ⟨w, hw⟩; exact word_ne_zero w hw
@[simp] theorem wordZero_notMem_wordsSet (w : FreeSemigroup X) : wordZero w ∉ wordsSet X := by
  rintro ⟨u, hu⟩; exact word_ne_wordZero u w hu

/-- Membership in `leftZeroSet X` characterizes `0` and elements of the form `wordZero w`. -/
@[grind =]
theorem mem_leftZeroSet_iff {u : FreeSemigroupLeftZero X} :
    u ∈ leftZeroSet X ↔ u = 0 ∨ ∃ w : FreeSemigroup X, wordZero w = u := Iff.rfl

@[simp] theorem zero_mem_leftZeroSet : (0 : FreeSemigroupLeftZero X) ∈ leftZeroSet X := Or.inl rfl
@[simp] theorem wordZero_mem_leftZeroSet (w : FreeSemigroup X) : wordZero w ∈ leftZeroSet X :=
  Or.inr ⟨w, rfl⟩
@[simp] theorem word_notMem_leftZeroSet (w : FreeSemigroup X) : word w ∉ leftZeroSet X := by
  rintro (h | ⟨u, hu⟩)
  · exact word_ne_zero w h
  · exact word_ne_wordZero w u hu.symm

/-- The word subset $R_w$ and left-zero subset $R_0$ cover `FreeSemigroupLeftZero X`. -/
theorem wordsSet_union_leftZeroSet :
    wordsSet X ∪ leftZeroSet X = (Set.univ : Set (FreeSemigroupLeftZero X)) := by
  ext u; cases u <;> simp

/-- The word subset $R_w$ and left-zero subset $R_0$ of `FreeSemigroupLeftZero X` are disjoint. -/
theorem disjoint_wordsSet_leftZeroSet : Disjoint (wordsSet X) (leftZeroSet X) := by
  rw [Set.disjoint_left]; rintro _ ⟨w, rfl⟩; exact word_notMem_leftZeroSet w

/-- An element `u : FreeSemigroupLeftZero X` belongs to `leftZeroSet X` if and only if
`u * 0 = u`. -/
theorem mem_leftZeroSet_iff_mul_zero_eq {u : FreeSemigroupLeftZero X} :
    u ∈ leftZeroSet X ↔ u * 0 = u := by cases u <;> simp

/-- Every element of `leftZeroSet X` acts as a left zero on all of `FreeSemigroupLeftZero X`. -/
theorem mul_eq_left_of_mem_leftZeroSet {u : FreeSemigroupLeftZero X}
    (hu : u ∈ leftZeroSet X) (v : FreeSemigroupLeftZero X) : u * v = u := by
  rcases hu with rfl | ⟨w, rfl⟩ <;> simp

/-- An element `u : FreeSemigroupLeftZero X` belongs to `wordsSet X` if and only if
`u * 0 ≠ u`. -/
theorem mem_wordsSet_iff_mul_zero_ne {u : FreeSemigroupLeftZero X} :
    u ∈ wordsSet X ↔ u * 0 ≠ u := by cases u <;> simp

/-- The subset `wordsSet X` is closed under multiplication. -/
theorem mul_mem_wordsSet {u v : FreeSemigroupLeftZero X}
    (hu : u ∈ wordsSet X) (hv : v ∈ wordsSet X) : u * v ∈ wordsSet X := by
  rcases hu with ⟨w₁, rfl⟩; rcases hv with ⟨w₂, rfl⟩; exact word_mem_wordsSet (w₁ * w₂)

/-- Right multiplication by any element preserves membership in `leftZeroSet X`. -/
theorem mul_mem_leftZeroSet_of_left {u : FreeSemigroupLeftZero X}
    (hu : u ∈ leftZeroSet X) (v : FreeSemigroupLeftZero X) : u * v ∈ leftZeroSet X := by
  rwa [mul_eq_left_of_mem_leftZeroSet hu]

/-- Left multiplication by any element preserves membership in `leftZeroSet X`. -/
theorem mul_mem_leftZeroSet_of_right (u : FreeSemigroupLeftZero X)
    {v : FreeSemigroupLeftZero X} (hv : v ∈ leftZeroSet X) : u * v ∈ leftZeroSet X := by
  cases u with
  | zero => simp
  | wordZero w => simp
  | word w => rcases hv with rfl | ⟨w', rfl⟩ <;> simp

end DecompositionSubsets

section UniversalProperty

variable {X : Type u}

/-- Canonical inclusion `X → FreeSemigroupLeftZero X` sending `x` to the single-letter word
`word (.of x)`. -/
def of (x : X) : FreeSemigroupLeftZero X := word (.of x)

/-- Explicit formula for `FreeSemigroupLeftZero.of`. -/
theorem of_def (x : X) : of x = word (.of x) := rfl

/-- The canonical generator inclusion `of : X → FreeSemigroupLeftZero X` is injective. -/
theorem of_injective : Function.Injective (of : X → FreeSemigroupLeftZero X) :=
  fun _ _ h ↦ congrArg FreeSemigroup.head (word_injective h)

@[simp, grind =]
theorem of_inj {x y : X} : (of x : FreeSemigroupLeftZero X) = of y ↔ x = y := of_injective.eq_iff

/-- Every generator `of x` in `FreeSemigroupLeftZero X` is nonzero. -/
@[simp] theorem of_ne_zero (x : X) : (of x : FreeSemigroupLeftZero X) ≠ 0 := word_ne_zero (.of x)
@[simp] theorem zero_ne_of (x : X) : (0 : FreeSemigroupLeftZero X) ≠ of x := zero_ne_word (.of x)

/-- Every generator `of x` belongs to `wordsSet X`. -/
@[simp] theorem of_mem_wordsSet (x : X) : of x ∈ wordsSet X := word_mem_wordsSet (.of x)
@[simp] theorem of_notMem_leftZeroSet (x : X) : of x ∉ leftZeroSet X :=
  word_notMem_leftZeroSet (.of x)

/-- Right multiplication of a generator `of x` by `0` yields `wordZero (.of x) ≠ 0`, witnessing
that `FreeSemigroupLeftZero X` is not zero-symmetric whenever `X` is nonempty. -/
theorem of_mul_zero_ne_zero (x : X) : (of x : FreeSemigroupLeftZero X) * 0 ≠ 0 :=
  wordZero_ne_zero (.of x)

/-- Universal lift of a function `g : X → S` into any semigroup with left zero `S` to a bundled
morphism `FreeSemigroupLeftZero X →ₙ*₀ S`. -/
def lift {S : Type v} [SemigroupWithLeftZero S] (g : X → S) :
    FreeSemigroupLeftZero X →ₙ*₀ S where
  toFun u :=
    match u with
    | .word w => FreeSemigroup.lift g w
    | .zero => 0
    | .wordZero w => FreeSemigroup.lift g w * 0
  map_zero' := rfl
  map_mul' u v := by
    cases u with
    | zero => exact (SemigroupWithLeftZero.zero_mul_apply _).symm
    | wordZero u => exact (SemigroupWithLeftZero.mul_zero_mul _ _).symm
    | word u =>
      cases v with
      | word v => exact map_mul (FreeSemigroup.lift g) u v
      | zero => rfl
      | wordZero w => dsimp only; rw [map_mul, mul_assoc]

/-- Explicit characterization of `FreeSemigroupLeftZero.lift` on the three constructors. -/
theorem lift_def {S : Type v} [SemigroupWithLeftZero S] (g : X → S)
    (u : FreeSemigroupLeftZero X) :
    lift g u =
      match u with
      | .word w => FreeSemigroup.lift g w
      | .zero => 0
      | .wordZero w => FreeSemigroup.lift g w * 0 := rfl

@[simp, grind =] theorem lift_of {S : Type v} [SemigroupWithLeftZero S] (g : X → S) (x : X) :
    lift g (of x) = g x := rfl
@[simp, grind =] theorem lift_word {S : Type v} [SemigroupWithLeftZero S] (g : X → S)
    (w : FreeSemigroup X) : lift g (word w) = FreeSemigroup.lift g w := rfl
@[simp, grind =] theorem lift_wordZero {S : Type v} [SemigroupWithLeftZero S] (g : X → S)
    (w : FreeSemigroup X) : lift g (wordZero w) = FreeSemigroup.lift g w * 0 := rfl
@[simp, grind =] theorem lift_comp_of {S : Type v} [SemigroupWithLeftZero S] (g : X → S) :
    lift g ∘ of = g := rfl

/-- Any morphism of semigroups with left zero out of `FreeSemigroupLeftZero X` evaluates on
`word w` as `FreeSemigroup.lift (fun x ↦ f (of x)) w`. -/
theorem map_word_eq_freeSemigroup_lift {F : Type*} {S : Type v} [SemigroupWithLeftZero S]
    [FunLike F (FreeSemigroupLeftZero X) S]
    [SemigroupWithLeftZeroHomClass F (FreeSemigroupLeftZero X) S]
    (f : F) (w : FreeSemigroup X) :
    f (word w) = FreeSemigroup.lift (fun x ↦ f (of x)) w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => rfl
  | ih2 x y _ ihy => rw [← word_mul_word, map_mul, FreeSemigroup.lift_of_mul, ihy]; rfl

/-- Uniqueness of the universal lift out of `FreeSemigroupLeftZero X`: any morphism `f` agreeing
with `g` on `of x` for all `x : X` equals `lift g`. -/
theorem lift_unique {S : Type v} [SemigroupWithLeftZero S] {g : X → S}
    {f : FreeSemigroupLeftZero X →ₙ*₀ S} (hf : ∀ x : X, f (of x) = g x) : f = lift g := by
  have hfg : (fun x ↦ f (of x)) = g := funext hf
  ext u
  cases u with
  | word w => rw [map_word_eq_freeSemigroup_lift, hfg, lift_word]
  | zero => change f 0 = lift g 0; rw [map_zero, map_zero]
  | wordZero w =>
    rw [← word_mul_zero, map_mul, map_zero, map_word_eq_freeSemigroup_lift, hfg,
      word_mul_zero, lift_wordZero]

/-- Two morphisms of semigroups with left zero out of `FreeSemigroupLeftZero X` are equal if they
agree on every generator `of x`. -/
@[ext 1100]
theorem hom_ext {S : Type v} [SemigroupWithLeftZero S]
    {f₁ f₂ : FreeSemigroupLeftZero X →ₙ*₀ S} (h : ∀ x : X, f₁ (of x) = f₂ (of x)) : f₁ = f₂ :=
  (lift_unique h).trans (lift_unique fun _ ↦ rfl).symm

@[simp, grind =]
theorem lift_comp_of_eq {S : Type v} [SemigroupWithLeftZero S]
    (f : FreeSemigroupLeftZero X →ₙ*₀ S) : lift (f ∘ of) = f :=
  (lift_unique fun _ ↦ rfl).symm

/-- Universal property adjunction equivalence `(FreeSemigroupLeftZero X →ₙ*₀ S) ≃ (X → S)` for
the free semigroup with left zero over `X`. -/
def liftEquiv {S : Type v} [SemigroupWithLeftZero S] :
    (FreeSemigroupLeftZero X →ₙ*₀ S) ≃ (X → S) where
  toFun f x := f (of x)
  invFun := lift
  left_inv f := lift_comp_of_eq f
  right_inv _ := rfl

/-- Explicit formula for `FreeSemigroupLeftZero.liftEquiv`. -/
theorem liftEquiv_def {S : Type v} [SemigroupWithLeftZero S] :
    (liftEquiv : (FreeSemigroupLeftZero X →ₙ*₀ S) ≃ (X → S)) =
      { toFun := fun f x ↦ f (of x)
        invFun := lift
        left_inv := lift_comp_of_eq
        right_inv := fun _ ↦ rfl } := rfl

@[simp, grind =] theorem liftEquiv_apply {S : Type v} [SemigroupWithLeftZero S]
    (f : FreeSemigroupLeftZero X →ₙ*₀ S) (x : X) : liftEquiv f x = f (of x) := rfl
@[simp, grind =] theorem liftEquiv_symm_apply {S : Type v} [SemigroupWithLeftZero S]
    (g : X → S) : liftEquiv.symm g = lift g := rfl

end UniversalProperty

end FreeSemigroupLeftZero

/-! ### Explicit Free Monoid with Left Zero -/

/-- The explicit free monoid with left zero over a generating type `X`, decomposed into the
two-sided multiplicative identity `one`, nonempty words `word w` (`w : FreeSemigroup X`), the
adjoined left zero `zero`, and formal right-zero products `wordZero w` (`w : FreeSemigroup X`). -/
inductive FreeMonoidLeftZero (X : Type u) : Type u
  /-- The adjoined two-sided multiplicative identity $1_R$. -/
  | one : FreeMonoidLeftZero X
  /-- A nonempty word over `X` in the free semigroup part $R_w$. -/
  | word (w : FreeSemigroup X) : FreeMonoidLeftZero X
  /-- The adjoined left zero element $0_R$. -/
  | zero : FreeMonoidLeftZero X
  /-- The formal product $w 0_R$ of a nonempty word `w` with the left zero $0_R$. -/
  | wordZero (w : FreeSemigroup X) : FreeMonoidLeftZero X
  deriving DecidableEq

attribute [nolint simpNF] FreeMonoidLeftZero.one.sizeOf_spec
attribute [nolint simpNF] FreeMonoidLeftZero.zero.sizeOf_spec

namespace FreeMonoidLeftZero

section AlgebraicStructure

variable {X : Type u}

/-- Distinguished multiplicative identity `1` of `FreeMonoidLeftZero X`, defined as `one`. -/
instance instOne : One (FreeMonoidLeftZero X) where one := .one

/-- Distinguished left zero element `0` of `FreeMonoidLeftZero X`, defined as `zero`. -/
instance instZero : Zero (FreeMonoidLeftZero X) where zero := .zero

/-- Default inhabitant of `FreeMonoidLeftZero X`, given by `0`. -/
instance instInhabited : Inhabited (FreeMonoidLeftZero X) where default := 0

/-- Normalization of the constructor `FreeMonoidLeftZero.one` to `1`. -/
@[simp, grind =] theorem one_eq : FreeMonoidLeftZero.one = (1 : FreeMonoidLeftZero X) := rfl

/-- Explicit definition of `1` in `FreeMonoidLeftZero X`. -/
theorem one_def : (1 : FreeMonoidLeftZero X) = FreeMonoidLeftZero.one := rfl

/-- Normalization of the constructor `FreeMonoidLeftZero.zero` to `0`. -/
@[simp, grind =] theorem zero_eq : FreeMonoidLeftZero.zero = (0 : FreeMonoidLeftZero X) := rfl

/-- Explicit definition of `0` in `FreeMonoidLeftZero X`. -/
theorem zero_def : (0 : FreeMonoidLeftZero X) = FreeMonoidLeftZero.zero := rfl

/-- In `FreeMonoidLeftZero X`, the adjoined elements `0` and `1` are distinct. -/
@[simp] theorem zero_ne_one : (0 : FreeMonoidLeftZero X) ≠ 1 := fun h ↦ by cases h
@[simp] theorem one_ne_zero : (1 : FreeMonoidLeftZero X) ≠ 0 := fun h ↦ by cases h

/-- `FreeMonoidLeftZero X` is unconditionally nontrivial for every type `X`, since `0 ≠ 1`. -/
instance instNontrivial : Nontrivial (FreeMonoidLeftZero X) := ⟨⟨0, 1, zero_ne_one⟩⟩

/-- The constructor `word` is injective. -/
theorem word_injective : Function.Injective (word : FreeSemigroup X → FreeMonoidLeftZero X) :=
  fun _ _ h ↦ word.inj h

/-- The constructor `wordZero` is injective. -/
theorem wordZero_injective :
    Function.Injective (wordZero : FreeSemigroup X → FreeMonoidLeftZero X) :=
  fun _ _ h ↦ wordZero.inj h

@[simp] theorem word_ne_zero (w : FreeSemigroup X) : word w ≠ (0 : FreeMonoidLeftZero X) :=
  fun h ↦ by cases h
@[simp] theorem zero_ne_word (w : FreeSemigroup X) : (0 : FreeMonoidLeftZero X) ≠ word w :=
  fun h ↦ by cases h
@[simp] theorem word_ne_one (w : FreeSemigroup X) : word w ≠ (1 : FreeMonoidLeftZero X) :=
  fun h ↦ by cases h
@[simp] theorem one_ne_word (w : FreeSemigroup X) : (1 : FreeMonoidLeftZero X) ≠ word w :=
  fun h ↦ by cases h
@[simp] theorem wordZero_ne_zero (w : FreeSemigroup X) :
    wordZero w ≠ (0 : FreeMonoidLeftZero X) := fun h ↦ by cases h
@[simp] theorem zero_ne_wordZero (w : FreeSemigroup X) :
    (0 : FreeMonoidLeftZero X) ≠ wordZero w := fun h ↦ by cases h
@[simp] theorem wordZero_ne_one (w : FreeSemigroup X) :
    wordZero w ≠ (1 : FreeMonoidLeftZero X) := fun h ↦ by cases h
@[simp] theorem one_ne_wordZero (w : FreeSemigroup X) :
    (1 : FreeMonoidLeftZero X) ≠ wordZero w := fun h ↦ by cases h

/-- A nonempty word `word u` is never equal to a formal right-zero product `wordZero w`. -/
theorem word_ne_wordZero (u w : FreeSemigroup X) : word u ≠ wordZero w := fun h ↦ by cases h

/-- Explicit 6-case multiplication on `FreeMonoidLeftZero X`: two-sided identity `1`, word
concatenation on `word`, formal right-zero attachment `word u * 0 = wordZero u` and
`word u * wordZero w = wordZero (u * w)`, and left absorption on `0` and `wordZero u`. -/
instance instMul : Mul (FreeMonoidLeftZero X) where
  mul u v :=
    match u, v with
    | u, .one => u
    | .one, v => v
    | .word u, .word v => .word (u * v)
    | .word u, .zero => .wordZero u
    | .word u, .wordZero w => .wordZero (u * w)
    | .zero, _ => .zero
    | .wordZero u, _ => .wordZero u

/-- Right identity law on `FreeMonoidLeftZero X`. -/
@[grind =] protected theorem mul_one (u : FreeMonoidLeftZero X) : u * 1 = u := by cases u <;> rfl

/-- Left identity law on `FreeMonoidLeftZero X`. -/
@[grind =] protected theorem one_mul (v : FreeMonoidLeftZero X) : 1 * v = v := by cases v <;> rfl

/-- Product of two nonempty words in `FreeMonoidLeftZero X` is their concatenated word. -/
@[simp, grind =]
theorem word_mul_word (u v : FreeSemigroup X) : word u * word v = word (u * v) := rfl

/-- Multiplying a nonempty word `word u` on the right by `0` produces `wordZero u`. -/
@[simp, grind =]
theorem word_mul_zero (u : FreeSemigroup X) : word u * 0 = wordZero u := rfl

/-- Multiplying `word u` on the right by `wordZero w` produces `wordZero (u * w)`. -/
@[simp, grind =]
theorem word_mul_wordZero (u w : FreeSemigroup X) : word u * wordZero w = wordZero (u * w) := rfl

/-- Every element `wordZero u` is a left zero in `FreeMonoidLeftZero X`. -/
@[simp, grind =]
theorem wordZero_mul (u : FreeSemigroup X) (v : FreeMonoidLeftZero X) :
    wordZero u * v = wordZero u := by cases v <;> rfl

/-- Left multiplication by `0` absorbs every element of `FreeMonoidLeftZero X`. -/
@[grind =]
theorem zero_mul (v : FreeMonoidLeftZero X) : (0 : FreeMonoidLeftZero X) * v = 0 := by
  cases v <;> rfl

/-- Associativity of multiplication on `FreeMonoidLeftZero X`. -/
protected theorem mul_assoc (a b c : FreeMonoidLeftZero X) : a * b * c = a * (b * c) := by
  cases a with
  | one => cases b <;> cases c <;> rfl
  | zero => cases b <;> cases c <;> rfl
  | wordZero u => cases b <;> cases c <;> rfl
  | word u =>
    cases b with
    | one => cases c <;> rfl
    | zero => cases c <;> rfl
    | wordZero v => cases c <;> rfl
    | word v =>
      cases c with
      | one => rfl
      | word w => exact congrArg word (mul_assoc u v w)
      | zero => rfl
      | wordZero w => exact congrArg wordZero (mul_assoc u v w)

/-- Multiplicative monoid structure on `FreeMonoidLeftZero X`. -/
instance instMonoid : Monoid (FreeMonoidLeftZero X) where
  mul_assoc := FreeMonoidLeftZero.mul_assoc
  one_mul := FreeMonoidLeftZero.one_mul
  mul_one := FreeMonoidLeftZero.mul_one

/-- Monoid-with-left-zero structure on `FreeMonoidLeftZero X`. -/
instance instMonoidWithLeftZero : MonoidWithLeftZero (FreeMonoidLeftZero X) where
  zero_mul := zero_mul

/-- In `FreeMonoidLeftZero X`, a product `u * v` equals `0` if and only if `u = 0` or
`u = 1 ∧ v = 0`. -/
@[simp, grind =]
theorem mul_eq_zero_iff {u v : FreeMonoidLeftZero X} :
    u * v = 0 ↔ u = 0 ∨ u = 1 ∧ v = 0 := by cases u <;> cases v <;> simp

/-- In `FreeMonoidLeftZero X`, a product `u * v` equals `1` if and only if `u = 1` and `v = 1`. -/
@[simp, grind =]
theorem mul_eq_one_iff {u v : FreeMonoidLeftZero X} : u * v = 1 ↔ u = 1 ∧ v = 1 := by
  cases u <;> cases v <;> simp

end AlgebraicStructure

section DecompositionSubsets

/-- The subset $R_w$ of nonempty words in `FreeMonoidLeftZero X`. -/
def wordsSet (X : Type u) : Set (FreeMonoidLeftZero X) := Set.range word

/-- Explicit definition of `FreeMonoidLeftZero.wordsSet`. -/
theorem wordsSet_def (X : Type u) : wordsSet X = Set.range word := rfl

/-- The subset $R_0 = \{0\} \cup \{w 0 \mid w \in R_w\}$ of left zeros in `FreeMonoidLeftZero X`. -/
def leftZeroSet (X : Type u) : Set (FreeMonoidLeftZero X) := {0} ∪ Set.range wordZero

/-- Explicit definition of `FreeMonoidLeftZero.leftZeroSet`. -/
theorem leftZeroSet_def (X : Type u) : leftZeroSet X = {0} ∪ Set.range wordZero := rfl

variable {X : Type u}

/-- Membership in `wordsSet X` characterizes elements of the form `word w`. -/
@[grind =]
theorem mem_wordsSet_iff {u : FreeMonoidLeftZero X} :
    u ∈ wordsSet X ↔ ∃ w : FreeSemigroup X, word w = u := Iff.rfl

@[simp] theorem word_mem_wordsSet (w : FreeSemigroup X) : word w ∈ wordsSet X := ⟨w, rfl⟩
@[simp] theorem one_notMem_wordsSet : (1 : FreeMonoidLeftZero X) ∉ wordsSet X := by
  rintro ⟨w, hw⟩; exact word_ne_one w hw
@[simp] theorem zero_notMem_wordsSet : (0 : FreeMonoidLeftZero X) ∉ wordsSet X := by
  rintro ⟨w, hw⟩; exact word_ne_zero w hw
@[simp] theorem wordZero_notMem_wordsSet (w : FreeSemigroup X) : wordZero w ∉ wordsSet X := by
  rintro ⟨u, hu⟩; exact word_ne_wordZero u w hu

/-- Membership in `leftZeroSet X` characterizes `0` and elements of the form `wordZero w`. -/
@[grind =]
theorem mem_leftZeroSet_iff {u : FreeMonoidLeftZero X} :
    u ∈ leftZeroSet X ↔ u = 0 ∨ ∃ w : FreeSemigroup X, wordZero w = u := Iff.rfl

@[simp] theorem zero_mem_leftZeroSet : (0 : FreeMonoidLeftZero X) ∈ leftZeroSet X := Or.inl rfl
@[simp] theorem wordZero_mem_leftZeroSet (w : FreeSemigroup X) : wordZero w ∈ leftZeroSet X :=
  Or.inr ⟨w, rfl⟩
@[simp] theorem one_notMem_leftZeroSet : (1 : FreeMonoidLeftZero X) ∉ leftZeroSet X := by
  rintro (h | ⟨w, hw⟩)
  · exact one_ne_zero h
  · exact wordZero_ne_one w hw
@[simp] theorem word_notMem_leftZeroSet (w : FreeSemigroup X) : word w ∉ leftZeroSet X := by
  rintro (h | ⟨u, hu⟩)
  · exact word_ne_zero w h
  · exact word_ne_wordZero w u hu.symm

/-- The subsets `wordsSet X`, `leftZeroSet X`, and `{1}` cover `FreeMonoidLeftZero X`. -/
theorem wordsSet_union_leftZeroSet_union_singleton_one :
    wordsSet X ∪ leftZeroSet X ∪ {1} = (Set.univ : Set (FreeMonoidLeftZero X)) := by
  ext u; cases u <;> simp

/-- The subsets `wordsSet X` and `leftZeroSet X` of `FreeMonoidLeftZero X` are disjoint. -/
theorem disjoint_wordsSet_leftZeroSet : Disjoint (wordsSet X) (leftZeroSet X) := by
  rw [Set.disjoint_left]; rintro _ ⟨w, rfl⟩; exact word_notMem_leftZeroSet w

/-- The subset `wordsSet X` and `{1}` in `FreeMonoidLeftZero X` are disjoint. -/
theorem disjoint_wordsSet_singleton_one :
    Disjoint (wordsSet X) ({1} : Set (FreeMonoidLeftZero X)) :=
  Set.disjoint_singleton_right.mpr one_notMem_wordsSet

/-- The subset `leftZeroSet X` and `{1}` in `FreeMonoidLeftZero X` are disjoint. -/
theorem disjoint_leftZeroSet_singleton_one :
    Disjoint (leftZeroSet X) ({1} : Set (FreeMonoidLeftZero X)) :=
  Set.disjoint_singleton_right.mpr one_notMem_leftZeroSet

/-- An element `u : FreeMonoidLeftZero X` belongs to `leftZeroSet X` if and only if
`u * 0 = u`. -/
theorem mem_leftZeroSet_iff_mul_zero_eq {u : FreeMonoidLeftZero X} :
    u ∈ leftZeroSet X ↔ u * 0 = u := by cases u <;> simp

/-- Every element of `leftZeroSet X` acts as a left zero on all of `FreeMonoidLeftZero X`. -/
theorem mul_eq_left_of_mem_leftZeroSet {u : FreeMonoidLeftZero X}
    (hu : u ∈ leftZeroSet X) (v : FreeMonoidLeftZero X) : u * v = u := by
  rcases hu with rfl | ⟨w, rfl⟩ <;> simp

/-- An element `u : FreeMonoidLeftZero X` belongs to `wordsSet X` if and only if `u * 0 ≠ u` and
`u ≠ 1`. -/
theorem mem_wordsSet_iff_mul_zero_ne_and_ne_one {u : FreeMonoidLeftZero X} :
    u ∈ wordsSet X ↔ u * 0 ≠ u ∧ u ≠ 1 := by cases u <;> simp

/-- The subset `wordsSet X` of `FreeMonoidLeftZero X` is closed under multiplication. -/
theorem mul_mem_wordsSet {u v : FreeMonoidLeftZero X}
    (hu : u ∈ wordsSet X) (hv : v ∈ wordsSet X) : u * v ∈ wordsSet X := by
  rcases hu with ⟨w₁, rfl⟩; rcases hv with ⟨w₂, rfl⟩; exact word_mem_wordsSet (w₁ * w₂)

end DecompositionSubsets

section UniversalProperty

variable {X : Type u}

/-- Canonical inclusion `X → FreeMonoidLeftZero X` sending `x` to the single-letter word
`word (.of x)`. -/
def of (x : X) : FreeMonoidLeftZero X := word (.of x)

/-- Explicit formula for `FreeMonoidLeftZero.of`. -/
theorem of_def (x : X) : of x = word (.of x) := rfl

/-- The canonical generator inclusion `of : X → FreeMonoidLeftZero X` is injective. -/
theorem of_injective : Function.Injective (of : X → FreeMonoidLeftZero X) :=
  fun _ _ h ↦ congrArg FreeSemigroup.head (word_injective h)

@[simp, grind =]
theorem of_inj {x y : X} : (of x : FreeMonoidLeftZero X) = of y ↔ x = y := of_injective.eq_iff

/-- Every generator `of x` in `FreeMonoidLeftZero X` is nonzero. -/
@[simp] theorem of_ne_zero (x : X) : (of x : FreeMonoidLeftZero X) ≠ 0 := word_ne_zero (.of x)
@[simp] theorem zero_ne_of (x : X) : (0 : FreeMonoidLeftZero X) ≠ of x := zero_ne_word (.of x)

/-- Every generator `of x` in `FreeMonoidLeftZero X` is distinct from `1`. -/
@[simp] theorem of_ne_one (x : X) : (of x : FreeMonoidLeftZero X) ≠ 1 := word_ne_one (.of x)
@[simp] theorem one_ne_of (x : X) : (1 : FreeMonoidLeftZero X) ≠ of x := one_ne_word (.of x)

/-- Every generator `of x` belongs to `wordsSet X`. -/
@[simp] theorem of_mem_wordsSet (x : X) : of x ∈ wordsSet X := word_mem_wordsSet (.of x)
@[simp] theorem of_notMem_leftZeroSet (x : X) : of x ∉ leftZeroSet X :=
  word_notMem_leftZeroSet (.of x)

/-- Right multiplication of a generator `of x` by `0` yields `wordZero (.of x) ≠ 0`, witnessing
that `FreeMonoidLeftZero X` is not zero-symmetric whenever `X` is nonempty. -/
theorem of_mul_zero_ne_zero (x : X) : (of x : FreeMonoidLeftZero X) * 0 ≠ 0 :=
  wordZero_ne_zero (.of x)

/-- Universal lift of a function `g : X → S` into any monoid with left zero `S` to a bundled
morphism `FreeMonoidLeftZero X →*ₗ₀ S`. -/
def lift {S : Type v} [MonoidWithLeftZero S] (g : X → S) :
    FreeMonoidLeftZero X →*ₗ₀ S where
  toFun u :=
    match u with
    | .one => 1
    | .word w => FreeSemigroup.lift g w
    | .zero => 0
    | .wordZero w => FreeSemigroup.lift g w * 0
  map_zero' := rfl
  map_one' := rfl
  map_mul' u v := by
    cases u with
    | one => cases v <;> simp
    | zero => cases v <;> simp
    | wordZero u => cases v <;> simp
    | word u =>
      cases v with
      | one => exact (mul_one _).symm
      | word v => exact map_mul (FreeSemigroup.lift g) u v
      | zero => rfl
      | wordZero w => dsimp only; rw [map_mul, mul_assoc]

/-- Explicit characterization of `FreeMonoidLeftZero.lift` on the four constructors. -/
theorem lift_def {S : Type v} [MonoidWithLeftZero S] (g : X → S)
    (u : FreeMonoidLeftZero X) :
    lift g u =
      match u with
      | .one => 1
      | .word w => FreeSemigroup.lift g w
      | .zero => 0
      | .wordZero w => FreeSemigroup.lift g w * 0 := rfl

@[simp, grind =] theorem lift_of {S : Type v} [MonoidWithLeftZero S] (g : X → S) (x : X) :
    lift g (of x) = g x := rfl
@[simp, grind =] theorem lift_word {S : Type v} [MonoidWithLeftZero S] (g : X → S)
    (w : FreeSemigroup X) : lift g (word w) = FreeSemigroup.lift g w := rfl
@[simp, grind =] theorem lift_wordZero {S : Type v} [MonoidWithLeftZero S] (g : X → S)
    (w : FreeSemigroup X) : lift g (wordZero w) = FreeSemigroup.lift g w * 0 := rfl
@[simp, grind =] theorem lift_comp_of {S : Type v} [MonoidWithLeftZero S] (g : X → S) :
    lift g ∘ of = g := rfl

/-- Any morphism of monoids with left zero out of `FreeMonoidLeftZero X` evaluates on `word w` as
`FreeSemigroup.lift (fun x ↦ f (of x)) w`. -/
theorem map_word_eq_freeSemigroup_lift {F : Type*} {S : Type v} [MonoidWithLeftZero S]
    [FunLike F (FreeMonoidLeftZero X) S]
    [MonoidWithLeftZeroHomClass F (FreeMonoidLeftZero X) S]
    (f : F) (w : FreeSemigroup X) :
    f (word w) = FreeSemigroup.lift (fun x ↦ f (of x)) w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => rfl
  | ih2 x y _ ihy => rw [← word_mul_word, map_mul, FreeSemigroup.lift_of_mul, ihy]; rfl

/-- Uniqueness of the universal lift out of `FreeMonoidLeftZero X`: any morphism `f` agreeing
with `g` on `of x` for all `x : X` equals `lift g`. -/
theorem lift_unique {S : Type v} [MonoidWithLeftZero S] {g : X → S}
    {f : FreeMonoidLeftZero X →*ₗ₀ S} (hf : ∀ x : X, f (of x) = g x) : f = lift g := by
  have hfg : (fun x ↦ f (of x)) = g := funext hf
  ext u
  cases u with
  | one => change f 1 = lift g 1; rw [map_one, map_one]
  | word w => rw [map_word_eq_freeSemigroup_lift, hfg, lift_word]
  | zero => change f 0 = lift g 0; rw [map_zero, map_zero]
  | wordZero w =>
    rw [← word_mul_zero, map_mul, map_zero, map_word_eq_freeSemigroup_lift, hfg,
      word_mul_zero, lift_wordZero]

/-- Two morphisms of monoids with left zero out of `FreeMonoidLeftZero X` are equal if they agree
on every generator `of x`. -/
@[ext 1100]
theorem hom_ext {S : Type v} [MonoidWithLeftZero S]
    {f₁ f₂ : FreeMonoidLeftZero X →*ₗ₀ S} (h : ∀ x : X, f₁ (of x) = f₂ (of x)) : f₁ = f₂ :=
  (lift_unique h).trans (lift_unique fun _ ↦ rfl).symm

@[simp, grind =]
theorem lift_comp_of_eq {S : Type v} [MonoidWithLeftZero S]
    (f : FreeMonoidLeftZero X →*ₗ₀ S) : lift (f ∘ of) = f :=
  (lift_unique fun _ ↦ rfl).symm

/-- Universal property adjunction equivalence `(FreeMonoidLeftZero X →*ₗ₀ S) ≃ (X → S)` for the
free monoid with left zero over `X`. -/
def liftEquiv {S : Type v} [MonoidWithLeftZero S] :
    (FreeMonoidLeftZero X →*ₗ₀ S) ≃ (X → S) where
  toFun f x := f (of x)
  invFun := lift
  left_inv f := lift_comp_of_eq f
  right_inv _ := rfl

/-- Explicit formula for `FreeMonoidLeftZero.liftEquiv`. -/
theorem liftEquiv_def {S : Type v} [MonoidWithLeftZero S] :
    (liftEquiv : (FreeMonoidLeftZero X →*ₗ₀ S) ≃ (X → S)) =
      { toFun := fun f x ↦ f (of x)
        invFun := lift
        left_inv := lift_comp_of_eq
        right_inv := fun _ ↦ rfl } := rfl

@[simp, grind =] theorem liftEquiv_apply {S : Type v} [MonoidWithLeftZero S]
    (f : FreeMonoidLeftZero X →*ₗ₀ S) (x : X) : liftEquiv f x = f (of x) := rfl
@[simp, grind =] theorem liftEquiv_symm_apply {S : Type v} [MonoidWithLeftZero S]
    (g : X → S) : liftEquiv.symm g = lift g := rfl

/-- Canonical embedding of `FreeSemigroupLeftZero X` into `FreeMonoidLeftZero X` as a morphism of
semigroups with left zero, induced by `FreeMonoidLeftZero.of`. -/
def embedFreeSemigroupLeftZero (X : Type u) :
    FreeSemigroupLeftZero X →ₙ*₀ FreeMonoidLeftZero X :=
  FreeSemigroupLeftZero.lift of

/-- Explicit formula for `FreeMonoidLeftZero.embedFreeSemigroupLeftZero`. -/
theorem embedFreeSemigroupLeftZero_def (X : Type u) :
    embedFreeSemigroupLeftZero X = FreeSemigroupLeftZero.lift of := rfl

@[simp, grind =] theorem embedFreeSemigroupLeftZero_of (x : X) :
    embedFreeSemigroupLeftZero X (.of x) = of x := rfl

@[simp, grind =]
theorem embedFreeSemigroupLeftZero_word (w : FreeSemigroup X) :
    embedFreeSemigroupLeftZero X (.word w) = word w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => rfl
  | ih2 x y _ ihy => rw [← FreeSemigroupLeftZero.word_mul_word, map_mul, ihy]; rfl

@[simp, grind =]
theorem embedFreeSemigroupLeftZero_wordZero (w : FreeSemigroup X) :
    embedFreeSemigroupLeftZero X (.wordZero w) = wordZero w := by
  rw [← FreeSemigroupLeftZero.word_mul_zero, map_mul, map_zero,
    embedFreeSemigroupLeftZero_word, word_mul_zero]

/-- The canonical morphism `embedFreeSemigroupLeftZero X` is injective, identifying
`FreeSemigroupLeftZero X` with the complement of `{1}` in `FreeMonoidLeftZero X`. -/
theorem embedFreeSemigroupLeftZero_injective :
    Function.Injective (embedFreeSemigroupLeftZero X) := by
  intro u v h
  cases u <;> cases v <;> simp_all [word_injective.eq_iff, wordZero_injective.eq_iff]

end UniversalProperty

end FreeMonoidLeftZero

end Papers.arxiv_2608_08992
