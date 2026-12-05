module

/- Source paper attribution (adapted work):
   Adapted from Takuma Imamura (https://arxiv.org/abs/2610.37108v1); copyright (c) 2026 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2610_37108/README.md.
-/

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.Notation.Prod

/-!
# Combinatory Fragment Algebras and Syntactic Term Calculi

This module develops the algebraic and syntactic foundations for the $\mathbf{B}$-,
$\mathbf{BM}$-, $\mathbf{BI}$-, and $\mathbf{BMI}$-fragments of combinatory logic on magmas
(`Mul A`), where application is written left-associatively as binary multiplication `*`:

- **Combinator element predicates**: `CombinatoryLogic.IsBElement`,
  `CombinatoryLogic.IsMElement`, `CombinatoryLogic.IsIElement`,
  `CombinatoryLogic.IsLeftUnit`, `CombinatoryLogic.IsYElement`, and
  `CombinatoryLogic.HasYElement`.
- **Left translations and iterated left application**: `CombinatoryLogic.leftTrans` ($L_a$) and
  `CombinatoryLogic.iterMulLeft` ($a^n b$), together with addition and `Function.iterate` laws.
- **Combinatory fragment algebra classes**: `CombinatoryLogic.BAlgebra`,
  `CombinatoryLogic.BMAlgebra`, `CombinatoryLogic.BIAlgebra`, and
  `CombinatoryLogic.BMIAlgebra`, equipped with canonical instances on `PUnit`, `ULift`, binary
  products `A × B`, and indexed products `∀ i, P i`.
- **Bundled homomorphisms**: `CombinatoryLogic.BMHom` and `CombinatoryLogic.BMIHom` with
  `FunLike` and `MulHomClass` instances, identity, and composition.
- **Term calculi, weak reduction, and free quotient algebras**: `CombinatoryLogic.BMTerm`,
  `CombinatoryLogic.BMQuot`, `CombinatoryLogic.BMITerm`, and `CombinatoryLogic.BMIQuot`,
  including one-step weak reduction (`WeakStep`), reflexive-transitive reduction (`WeakRed`),
  weak equivalence (`WeakEq`), algebraic soundness and completeness, free algebra universal
  equivalences (`BMQuot.liftEquiv`, `BMIQuot.liftEquiv`), and the syntactic embedding
  `CombinatoryLogic.BMTerm.toBMI`.

## Main declarations

- `CombinatoryLogic.IsBElement`, `CombinatoryLogic.IsMElement`, `CombinatoryLogic.IsIElement`,
  `CombinatoryLogic.IsLeftUnit`, `CombinatoryLogic.IsYElement`, `CombinatoryLogic.HasYElement`:
  magma predicates for $\mathbf{B}$-, $\mathbf{M}$-, $\mathbf{I}$-, left-unit, and
  $\mathbf{Y}$-elements.
- `CombinatoryLogic.leftTrans`, `CombinatoryLogic.iterMulLeft`,
  `CombinatoryLogic.iterMulLeft_add`, `CombinatoryLogic.leftTrans_iterate_apply`: left
  translations and $n$-fold left multiplication $a^n b$.
- `CombinatoryLogic.BAlgebra`, `CombinatoryLogic.BMAlgebra`, `CombinatoryLogic.BIAlgebra`,
  `CombinatoryLogic.BMIAlgebra`: typeclasses for combinatory fragment algebras and product/lift
  instances.
- `CombinatoryLogic.BMHom`, `CombinatoryLogic.BMIHom`: bundled homomorphisms of $\mathbf{BM}$-
  and $\mathbf{BMI}$-algebras.
- `CombinatoryLogic.BMTerm`, `CombinatoryLogic.BMQuot`, `CombinatoryLogic.BMQuot.liftEquiv`:
  syntactic $\mathbf{BM}$-terms, weak reduction/equivalence, and the free $\mathbf{BM}$-algebra
  quotient $\mathcal{T}_{\mathbf{BM}} / {=_w}$.
- `CombinatoryLogic.BMITerm`, `CombinatoryLogic.BMIQuot`, `CombinatoryLogic.BMIQuot.liftEquiv`,
  `CombinatoryLogic.BMTerm.toBMI`: syntactic $\mathbf{BMI}$-terms, weak reduction/equivalence,
  the free $\mathbf{BMI}$-algebra quotient $\mathcal{T}_{\mathbf{BMI}} / {=_w}$, and the
  inclusion of $\mathbf{BM}$-terms into $\mathbf{BMI}$-terms.

## Source correspondence

- Introduction, Definition of combinator elements and fragment algebras (`main.tex`, lines
  121–132): `CombinatoryLogic.IsBElement`,
  `CombinatoryLogic.IsMElement`, `CombinatoryLogic.IsIElement`, `CombinatoryLogic.IsLeftUnit`,
  `CombinatoryLogic.IsYElement`, `CombinatoryLogic.HasYElement`, `CombinatoryLogic.BAlgebra`,
  `CombinatoryLogic.BMAlgebra`, `CombinatoryLogic.BIAlgebra`, `CombinatoryLogic.BMIAlgebra`.
- Section 1, Preliminaries (`main.tex`, lines 196–221): `CombinatoryLogic.leftTrans`,
  `CombinatoryLogic.iterMulLeft`, `CombinatoryLogic.BMHom`, `CombinatoryLogic.BMIHom`,
  `CombinatoryLogic.BMTerm`, `CombinatoryLogic.BMQuot`, `CombinatoryLogic.BMQuot.liftEquiv`,
  `CombinatoryLogic.BMITerm`, `CombinatoryLogic.BMIQuot`, `CombinatoryLogic.BMIQuot.liftEquiv`,
  `CombinatoryLogic.BMTerm.toBMI`.

## Formalization Notes

None.
-/

@[expose] public section

namespace CombinatoryLogic

/-! ### Combinator element predicates on magmas -/

section ElementPredicates

variable {A : Type*} [Mul A]

/-- An element $b \in A$ of a magma is a $\mathbf{B}$-element if $((bx)y)z = x(yz)$ for all
$x, y, z \in A$. -/
def IsBElement (b : A) : Prop := ∀ x y z : A, b * x * y * z = x * (y * z)
theorem isBElement_def (b : A) : IsBElement b = ∀ x y z : A, b * x * y * z = x * (y * z) := rfl
@[simp, grind =]
theorem isBElement_iff {b : A} : IsBElement b ↔ ∀ x y z : A, b * x * y * z = x * (y * z) := Iff.rfl

/-- An element $m \in A$ of a magma is an $\mathbf{M}$-element if $mx = xx$ for all $x \in A$. -/
def IsMElement (m : A) : Prop := ∀ x : A, m * x = x * x
theorem isMElement_def (m : A) : IsMElement m = ∀ x : A, m * x = x * x := rfl
@[simp, grind =] theorem isMElement_iff {m : A} : IsMElement m ↔ ∀ x : A, m * x = x * x := Iff.rfl

/-- An element $i \in A$ of a magma is an $\mathbf{I}$-element if $ix = x$ for all $x \in A$. -/
def IsIElement (i : A) : Prop := ∀ x : A, i * x = x
theorem isIElement_def (i : A) : IsIElement i = ∀ x : A, i * x = x := rfl
@[simp, grind =] theorem isIElement_iff {i : A} : IsIElement i ↔ ∀ x : A, i * x = x := Iff.rfl

/-- An element $e \in A$ of a magma is a left unit if $ex = x$ for all $x \in A$. -/
def IsLeftUnit (e : A) : Prop := ∀ x : A, e * x = x
theorem isLeftUnit_def (e : A) : IsLeftUnit e = ∀ x : A, e * x = x := rfl
@[simp, grind =] theorem isLeftUnit_iff {e : A} : IsLeftUnit e ↔ ∀ x : A, e * x = x := Iff.rfl

/-- An element of a magma is a left unit if and only if it is an $\mathbf{I}$-element. -/
theorem isLeftUnit_iff_isIElement {e : A} : IsLeftUnit e ↔ IsIElement e := Iff.rfl

/-- An element $y \in A$ of a magma is a $\mathbf{Y}$-element (fixed-point element) if
$yx = x(yx)$ for all $x \in A$. -/
def IsYElement (y : A) : Prop := ∀ x : A, y * x = x * (y * x)
theorem isYElement_def (y : A) : IsYElement y = ∀ x : A, y * x = x * (y * x) := rfl
@[simp, grind =]
theorem isYElement_iff {y : A} : IsYElement y ↔ ∀ x : A, y * x = x * (y * x) := Iff.rfl

end ElementPredicates

/-- A magma $A$ has a $\mathbf{Y}$-element if there exists $y \in A$ satisfying $yx = x(yx)$ for
all $x \in A$. -/
def HasYElement (A : Type*) [Mul A] : Prop := ∃ y : A, IsYElement y
theorem hasYElement_def (A : Type*) [Mul A] : HasYElement A = ∃ y : A, IsYElement y := rfl

section HasYElementLaws

variable {A : Type*} [Mul A]

@[simp, grind =] theorem hasYElement_iff : HasYElement A ↔ ∃ y : A, IsYElement y := Iff.rfl

/-- Surjective multiplicative homomorphisms preserve $\mathbf{Y}$-elements. -/
theorem IsYElement.map_of_surjective {B F : Type*} [Mul B] [FunLike F A B] [MulHomClass F A B]
    {y : A} (hy : IsYElement y) (f : F) (hf : Function.Surjective f) : IsYElement (f y) := by
  intro b; rcases hf b with ⟨x, rfl⟩
  calc
    f y * f x = f (y * x) := (map_mul f y x).symm
    _ = f (x * (y * x)) := congrArg f (hy x)
    _ = f x * (f y * f x) := by rw [map_mul, map_mul]

/-- Existence of a $\mathbf{Y}$-element transfers along surjective multiplicative homomorphisms. -/
theorem HasYElement.of_surjective {B F : Type*} [Mul B] [FunLike F A B] [MulHomClass F A B]
    (hA : HasYElement A) (f : F) (hf : Function.Surjective f) : HasYElement B :=
  let ⟨y, hy⟩ := hA; ⟨f y, hy.map_of_surjective f hf⟩

end HasYElementLaws

/-! ### Left translations and iterated left multiplication -/

section IterMulLeft

variable {A : Type*} [Mul A]

/-- The left translation $L_a : A \to A$ on a magma defined by $L_a(x) = a \cdot x$. -/
def leftTrans (a : A) : A → A := fun x ↦ a * x

/-- Definitional unfolding of `leftTrans`. -/
theorem leftTrans_def (a : A) : leftTrans a = fun x ↦ a * x := rfl

@[simp, grind =] theorem leftTrans_apply (a x : A) : leftTrans a x = a * x := rfl

/-- Iterated left multiplication $a^n b$ in a magma, defined recursively by $a^0 b = b$ and
$a^{n+1} b = a \cdot (a^n b)$. -/
def iterMulLeft (a : A) : ℕ → A → A
  | 0, b => b
  | n + 1, b => a * iterMulLeft a n b

@[simp, grind =] theorem iterMulLeft_zero (a b : A) : iterMulLeft a 0 b = b := rfl
@[simp, grind =] theorem iterMulLeft_succ (a : A) (n : ℕ) (b : A) :
    iterMulLeft a (n + 1) b = a * iterMulLeft a n b := rfl
@[simp, grind =] theorem iterMulLeft_one (a b : A) : iterMulLeft a 1 b = a * b := rfl

/-- Addition law $a^{m+n} b = a^m (a^n b)$ for iterated left multiplication. -/
theorem iterMulLeft_add (a : A) (m n : ℕ) (b : A) :
    iterMulLeft a (m + n) b = iterMulLeft a m (iterMulLeft a n b) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, iterMulLeft_succ, iterMulLeft_succ, ih]

/-- Right-step law $a^{n+1} b = a^n (a \cdot b)$ for iterated left multiplication. -/
theorem iterMulLeft_succ_right (a : A) (n : ℕ) (b : A) :
    iterMulLeft a (n + 1) b = iterMulLeft a n (a * b) := iterMulLeft_add a n 1 b

/-- Iterating the left translation $L_a$ $n$ times agrees with `iterMulLeft a n`. -/
theorem leftTrans_iterate_apply (a : A) (n : ℕ) (b : A) :
    (leftTrans a)^[n] b = iterMulLeft a n b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, iterMulLeft_succ, leftTrans_apply]

/-- Any `MulHomClass` morphism preserves iterated left multiplication `iterMulLeft`. -/
theorem map_iterMulLeft {B F : Type*} [Mul B] [FunLike F A B] [MulHomClass F A B]
    (f : F) (a : A) (n : ℕ) (b : A) : f (iterMulLeft a n b) = iterMulLeft (f a) n (f b) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterMulLeft_succ, map_mul, ih, iterMulLeft_succ]

end IterMulLeft

/-! ### Combinatory fragment algebra typeclasses -/

/-- A $\mathbf{B}$-algebra is a magma equipped with a distinguished $\mathbf{B}$-element `bComb`
satisfying $((Bx)y)z = x(yz)$ for all $x, y, z \in A$. -/
class BAlgebra (A : Type*) extends Mul A where
  /-- The distinguished composition combinator $B \in A$. -/
  bComb : A
  /-- The $\mathbf{B}$-combinator reduction identity $((Bx)y)z = x(yz)$. -/
  mul_bComb : ∀ x y z : A, bComb * x * y * z = x * (y * z)

export BAlgebra (bComb mul_bComb)

section BAlgebraLaws

variable {A : Type*} [BAlgebra A]

@[simp, grind =]
theorem bComb_mul_mul_mul (x y z : A) : (bComb : A) * x * y * z = x * (y * z) := mul_bComb x y z

/-- The distinguished element `bComb` of a $\mathbf{B}$-algebra is a $\mathbf{B}$-element. -/
theorem isBElement_bComb : IsBElement (bComb : A) := mul_bComb

/-- Every $\mathbf{B}$-algebra is nonempty, witnessed by `bComb`. -/
instance instNonemptyOfBAlgebra : Nonempty A := ⟨bComb⟩

end BAlgebraLaws

/-- A $\mathbf{BM}$-algebra is a $\mathbf{B}$-algebra equipped with a distinguished
$\mathbf{M}$-element `mComb` satisfying $Mx = xx$ for all $x \in A$. -/
class BMAlgebra (A : Type*) extends BAlgebra A where
  /-- The distinguished self-application combinator $M \in A$. -/
  mComb : A
  /-- The $\mathbf{M}$-combinator reduction identity $Mx = xx$. -/
  mul_mComb : ∀ x : A, mComb * x = x * x

export BMAlgebra (mComb mul_mComb)

section BMAlgebraLaws

variable {A : Type*} [BMAlgebra A]

@[simp, grind =] theorem mComb_mul (x : A) : (mComb : A) * x = x * x := mul_mComb x

/-- The distinguished element `mComb` of a $\mathbf{BM}$-algebra is an $\mathbf{M}$-element. -/
theorem isMElement_mComb : IsMElement (mComb : A) := mul_mComb

end BMAlgebraLaws

/-- A $\mathbf{BI}$-algebra is a $\mathbf{B}$-algebra equipped with a distinguished
$\mathbf{I}$-element `iComb` satisfying $Ix = x$ for all $x \in A$. -/
class BIAlgebra (A : Type*) extends BAlgebra A where
  /-- The distinguished identity combinator $I \in A$. -/
  iComb : A
  /-- The $\mathbf{I}$-combinator reduction identity $Ix = x$. -/
  mul_iComb : ∀ x : A, iComb * x = x

export BIAlgebra (iComb mul_iComb)

section BIAlgebraLaws

variable {A : Type*} [BIAlgebra A]

@[simp, grind =] theorem iComb_mul (x : A) : (iComb : A) * x = x := mul_iComb x

/-- The distinguished element `iComb` of a $\mathbf{BI}$-algebra is an $\mathbf{I}$-element. -/
theorem isIElement_iComb : IsIElement (iComb : A) := mul_iComb

/-- The distinguished element `iComb` of a $\mathbf{BI}$-algebra is a left unit. -/
theorem isLeftUnit_iComb : IsLeftUnit (iComb : A) := mul_iComb

end BIAlgebraLaws

/-- A $\mathbf{BMI}$-algebra is a magma equipped with distinguished $\mathbf{B}$-, $\mathbf{M}$-,
and $\mathbf{I}$-elements. -/
class BMIAlgebra (A : Type*) extends BMAlgebra A, BIAlgebra A

/-! ### Canonical algebra instances (`PUnit`, `ULift`, `Prod`, `Pi`) -/

section AlgebraInstances

universe u v

/-- Trivial $\mathbf{B}$-algebra structure on `PUnit`. -/
instance instBAlgebraPUnit : BAlgebra PUnit := ⟨PUnit.unit, fun _ _ _ ↦ rfl⟩

/-- Trivial $\mathbf{BM}$-algebra structure on `PUnit`. -/
instance instBMAlgebraPUnit : BMAlgebra PUnit := { mComb := PUnit.unit, mul_mComb := fun _ ↦ rfl }

/-- Trivial $\mathbf{BI}$-algebra structure on `PUnit`. -/
instance instBIAlgebraPUnit : BIAlgebra PUnit := { iComb := PUnit.unit, mul_iComb := fun _ ↦ rfl }

/-- Trivial $\mathbf{BMI}$-algebra structure on `PUnit`. -/
instance instBMIAlgebraPUnit : BMIAlgebra PUnit := {}

/-- Universe-lifted $\mathbf{B}$-algebra structure on `ULift.{v} A`. -/
instance instBAlgebraULift {A : Type u} [BAlgebra A] : BAlgebra (ULift.{v} A) where
  bComb := ULift.up bComb
  mul_bComb x y z := ULift.ext (bComb_mul_mul_mul x.down y.down z.down)

/-- Universe-lifted $\mathbf{BM}$-algebra structure on `ULift.{v} A`. -/
instance instBMAlgebraULift {A : Type u} [BMAlgebra A] : BMAlgebra (ULift.{v} A) where
  mComb := ULift.up mComb
  mul_mComb x := ULift.ext (mComb_mul x.down)

/-- Universe-lifted $\mathbf{BI}$-algebra structure on `ULift.{v} A`. -/
instance instBIAlgebraULift {A : Type u} [BIAlgebra A] : BIAlgebra (ULift.{v} A) where
  iComb := ULift.up iComb
  mul_iComb x := ULift.ext (iComb_mul x.down)

/-- Universe-lifted $\mathbf{BMI}$-algebra structure on `ULift.{v} A`. -/
instance instBMIAlgebraULift {A : Type u} [BMIAlgebra A] : BMIAlgebra (ULift.{v} A) := {}

@[simp, grind =]
theorem down_bComb_ulift {A : Type u} [BAlgebra A] : (bComb : ULift.{v} A).down = bComb := rfl
@[simp, grind =]
theorem down_mComb_ulift {A : Type u} [BMAlgebra A] : (mComb : ULift.{v} A).down = mComb := rfl
@[simp, grind =]
theorem down_iComb_ulift {A : Type u} [BIAlgebra A] : (iComb : ULift.{v} A).down = iComb := rfl
theorem bComb_ulift {A : Type u} [BAlgebra A] : (bComb : ULift.{v} A) = ULift.up bComb := rfl
theorem mComb_ulift {A : Type u} [BMAlgebra A] : (mComb : ULift.{v} A) = ULift.up mComb := rfl
theorem iComb_ulift {A : Type u} [BIAlgebra A] : (iComb : ULift.{v} A) = ULift.up iComb := rfl

@[grind =]
theorem isYElement_up_iff {A : Type u} [Mul A] {y : A} :
    IsYElement (ULift.up.{v} y) ↔ IsYElement y :=
  ⟨fun h x ↦ congrArg ULift.down (h (ULift.up x)), fun h x ↦ ULift.ext (h x.down)⟩

/-- Universe lifting `ULift.{v} A` preserves and reflects existence of a $\mathbf{Y}$-element. -/
@[grind =]
theorem hasYElement_ulift_iff {A : Type u} [Mul A] :
    HasYElement (ULift.{v} A) ↔ HasYElement A :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨y.down, isYElement_up_iff.mp hy⟩,
    fun ⟨y, hy⟩ ↦ ⟨ULift.up y, isYElement_up_iff.mpr hy⟩⟩

/-- Componentwise $\mathbf{B}$-algebra structure on a binary product $A \times B$. -/
instance instBAlgebraProd {A B : Type*} [BAlgebra A] [BAlgebra B] : BAlgebra (A × B) where
  bComb := (bComb, bComb)
  mul_bComb x y z := Prod.ext (bComb_mul_mul_mul x.1 y.1 z.1) (bComb_mul_mul_mul x.2 y.2 z.2)

/-- Componentwise $\mathbf{BM}$-algebra structure on a binary product $A \times B$. -/
instance instBMAlgebraProd {A B : Type*} [BMAlgebra A] [BMAlgebra B] : BMAlgebra (A × B) where
  mComb := (mComb, mComb)
  mul_mComb x := Prod.ext (mComb_mul x.1) (mComb_mul x.2)

/-- Componentwise $\mathbf{BI}$-algebra structure on a binary product $A \times B$. -/
instance instBIAlgebraProd {A B : Type*} [BIAlgebra A] [BIAlgebra B] : BIAlgebra (A × B) where
  iComb := (iComb, iComb)
  mul_iComb x := Prod.ext (iComb_mul x.1) (iComb_mul x.2)

/-- Componentwise $\mathbf{BMI}$-algebra structure on a binary product $A \times B$. -/
instance instBMIAlgebraProd {A B : Type*} [BMIAlgebra A] [BMIAlgebra B] : BMIAlgebra (A × B) := {}

@[simp, grind =] theorem fst_bComb {A B : Type*} [BAlgebra A] [BAlgebra B] :
    (bComb : A × B).1 = bComb := rfl
@[simp, grind =] theorem snd_bComb {A B : Type*} [BAlgebra A] [BAlgebra B] :
    (bComb : A × B).2 = bComb := rfl
@[simp, grind =] theorem fst_mComb {A B : Type*} [BMAlgebra A] [BMAlgebra B] :
    (mComb : A × B).1 = mComb := rfl
@[simp, grind =] theorem snd_mComb {A B : Type*} [BMAlgebra A] [BMAlgebra B] :
    (mComb : A × B).2 = mComb := rfl
@[simp, grind =] theorem fst_iComb {A B : Type*} [BIAlgebra A] [BIAlgebra B] :
    (iComb : A × B).1 = iComb := rfl
@[simp, grind =] theorem snd_iComb {A B : Type*} [BIAlgebra A] [BIAlgebra B] :
    (iComb : A × B).2 = iComb := rfl

/-- Pointwise $\mathbf{B}$-algebra structure on an indexed product $\prod_i P_i$. -/
instance instBAlgebraPi {ι : Type*} {P : ι → Type*} [∀ i, BAlgebra (P i)] :
    BAlgebra (∀ i, P i) where
  bComb _ := bComb
  mul_bComb x y z := funext fun i ↦ bComb_mul_mul_mul (x i) (y i) (z i)

/-- Pointwise $\mathbf{BM}$-algebra structure on an indexed product $\prod_i P_i$. -/
instance instBMAlgebraPi {ι : Type*} {P : ι → Type*} [∀ i, BMAlgebra (P i)] :
    BMAlgebra (∀ i, P i) where
  mComb _ := mComb
  mul_mComb x := funext fun i ↦ mComb_mul (x i)

/-- Pointwise $\mathbf{BI}$-algebra structure on an indexed product $\prod_i P_i$. -/
instance instBIAlgebraPi {ι : Type*} {P : ι → Type*} [∀ i, BIAlgebra (P i)] :
    BIAlgebra (∀ i, P i) where
  iComb _ := iComb
  mul_iComb x := funext fun i ↦ iComb_mul (x i)

/-- Pointwise $\mathbf{BMI}$-algebra structure on an indexed product $\prod_i P_i$. -/
instance instBMIAlgebraPi {ι : Type*} {P : ι → Type*} [∀ i, BMIAlgebra (P i)] :
    BMIAlgebra (∀ i, P i) := {}

@[simp] theorem bComb_apply {ι : Type*} {P : ι → Type*} [∀ i, BAlgebra (P i)] (i : ι) :
    (bComb : ∀ i, P i) i = bComb := rfl
@[simp] theorem mComb_apply {ι : Type*} {P : ι → Type*} [∀ i, BMAlgebra (P i)] (i : ι) :
    (mComb : ∀ i, P i) i = mComb := rfl
@[simp] theorem iComb_apply {ι : Type*} {P : ι → Type*} [∀ i, BIAlgebra (P i)] (i : ι) :
    (iComb : ∀ i, P i) i = iComb := rfl

end AlgebraInstances

/-! ### Bundled homomorphisms of `BM`- and `BMI`-algebras -/

/-- Bundled homomorphism of $\mathbf{BM}$-algebras, preserving binary application together with
the distinguished combinators `bComb` and `mComb`. -/
structure BMHom (A B : Type*) [BMAlgebra A] [BMAlgebra B] extends A →ₙ* B where
  /-- Preservation of the composition combinator `bComb`. -/
  map_bComb' : toFun bComb = bComb
  /-- Preservation of the self-application combinator `mComb`. -/
  map_mComb' : toFun mComb = mComb

namespace BMHom

/-- Identity homomorphism on a $\mathbf{BM}$-algebra $A$. -/
def id (A : Type*) [BMAlgebra A] : BMHom A A := ⟨MulHom.id A, rfl, rfl⟩

section Basic

variable {A B C D : Type*} [BMAlgebra A] [BMAlgebra B] [BMAlgebra C] [BMAlgebra D]

/-- `FunLike` coercion of a `BMHom` to a function $A \to B$. -/
instance instFunLike : FunLike (BMHom A B) A B where
  coe f := f.toMulHom
  coe_injective f g h := by cases f; cases g; congr; exact MulHom.ext (congr_fun h)

/-- `MulHomClass` instance on `BMHom A B`. -/
instance instMulHomClass : MulHomClass (BMHom A B) A B where
  map_mul f := f.toMulHom.map_mul'

@[simp, grind =] theorem coe_toMulHom (f : BMHom A B) : ⇑f.toMulHom = f := rfl
@[simp, grind =] theorem toMulHom_apply (f : BMHom A B) (x : A) : f.toMulHom x = f x := rfl
@[simp] theorem coe_mk (f : A →ₙ* B) (hb hm) : ((⟨f, hb, hm⟩ : BMHom A B) : A → B) = f := rfl

/-- Two $\mathbf{BM}$-algebra homomorphisms are equal if and only if they agree pointwise. -/
@[ext] theorem ext {f g : BMHom A B} (h : ∀ x : A, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =] theorem map_bComb (f : BMHom A B) : f bComb = bComb := f.map_bComb'
@[simp, grind =] theorem map_mComb (f : BMHom A B) : f mComb = mComb := f.map_mComb'

/-- A $\mathbf{BM}$-algebra homomorphism preserves iterated left multiplication `iterMulLeft`. -/
@[simp, grind =]
theorem map_iterMulLeft (f : BMHom A B) (a : A) (n : ℕ) (b : A) :
    f (iterMulLeft a n b) = iterMulLeft (f a) n (f b) :=
  CombinatoryLogic.map_iterMulLeft f a n b

@[simp, grind =] theorem id_apply (x : A) : BMHom.id A x = x := rfl

/-- Composition of $\mathbf{BM}$-algebra homomorphisms. -/
def comp (g : BMHom B C) (f : BMHom A B) : BMHom A C where
  toMulHom := g.toMulHom.comp f.toMulHom
  map_bComb' := by simp
  map_mComb' := by simp

@[simp, grind =]
theorem comp_apply (g : BMHom B C) (f : BMHom A B) (x : A) : g.comp f x = g (f x) := rfl
@[simp] theorem comp_id (f : BMHom A B) : f.comp (BMHom.id A) = f := ext fun _ ↦ rfl
@[simp] theorem id_comp (f : BMHom A B) : (BMHom.id B).comp f = f := ext fun _ ↦ rfl

/-- Associativity of composition for $\mathbf{BM}$-algebra homomorphisms. -/
theorem comp_assoc (h : BMHom C D) (g : BMHom B C) (f : BMHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ rfl

end Basic

end BMHom

/-- Bundled homomorphism of $\mathbf{BMI}$-algebras, extending `BMHom A B` with preservation of
the identity combinator `iComb`. -/
structure BMIHom (A B : Type*) [BMIAlgebra A] [BMIAlgebra B] extends BMHom A B where
  /-- Preservation of the identity combinator `iComb`. -/
  map_iComb' : toFun iComb = iComb

namespace BMIHom

/-- Identity homomorphism on a $\mathbf{BMI}$-algebra $A$. -/
def id (A : Type*) [BMIAlgebra A] : BMIHom A A := ⟨BMHom.id A, rfl⟩

section Basic

variable {A B C D : Type*} [BMIAlgebra A] [BMIAlgebra B] [BMIAlgebra C] [BMIAlgebra D]

/-- `FunLike` coercion of a `BMIHom` to a function $A \to B$. -/
instance instFunLike : FunLike (BMIHom A B) A B where
  coe f := f.toBMHom
  coe_injective f g h := by cases f; cases g; congr; exact BMHom.ext (congr_fun h)

/-- `MulHomClass` instance on `BMIHom A B`. -/
instance instMulHomClass : MulHomClass (BMIHom A B) A B where
  map_mul f := map_mul f.toBMHom

@[simp, grind =] theorem coe_toBMHom (f : BMIHom A B) : ⇑f.toBMHom = f := rfl
@[simp, grind =] theorem toBMHom_apply (f : BMIHom A B) (x : A) : f.toBMHom x = f x := rfl
@[simp] theorem coe_mk (f : BMHom A B) (hi) : ((⟨f, hi⟩ : BMIHom A B) : A → B) = f := rfl

/-- Two $\mathbf{BMI}$-algebra homomorphisms are equal if and only if they agree pointwise. -/
@[ext] theorem ext {f g : BMIHom A B} (h : ∀ x : A, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =] theorem map_bComb (f : BMIHom A B) : f bComb = bComb := f.toBMHom.map_bComb
@[simp, grind =] theorem map_mComb (f : BMIHom A B) : f mComb = mComb := f.toBMHom.map_mComb
@[simp, grind =] theorem map_iComb (f : BMIHom A B) : f iComb = iComb := f.map_iComb'

/-- A $\mathbf{BMI}$-algebra homomorphism preserves iterated left multiplication `iterMulLeft`. -/
@[simp, grind =]
theorem map_iterMulLeft (f : BMIHom A B) (a : A) (n : ℕ) (b : A) :
    f (iterMulLeft a n b) = iterMulLeft (f a) n (f b) :=
  f.toBMHom.map_iterMulLeft a n b

@[simp, grind =] theorem id_apply (x : A) : BMIHom.id A x = x := rfl

/-- Composition of $\mathbf{BMI}$-algebra homomorphisms. -/
def comp (g : BMIHom B C) (f : BMIHom A B) : BMIHom A C where
  toBMHom := g.toBMHom.comp f.toBMHom
  map_iComb' := by simp

@[simp, grind =]
theorem comp_apply (g : BMIHom B C) (f : BMIHom A B) (x : A) : g.comp f x = g (f x) := rfl
@[simp] theorem comp_id (f : BMIHom A B) : f.comp (BMIHom.id A) = f := ext fun _ ↦ rfl
@[simp] theorem id_comp (f : BMIHom A B) : (BMIHom.id B).comp f = f := ext fun _ ↦ rfl

/-- Associativity of composition for $\mathbf{BMI}$-algebra homomorphisms. -/
theorem comp_assoc (h : BMIHom C D) (g : BMIHom B C) (f : BMIHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ rfl

end Basic

end BMIHom

/-! ### Syntactic `BM`-terms, weak reduction, and free `BM`-algebra quotient -/

/-- Syntactic terms $\mathcal{T}_{\mathbf{BM}}(V)$ of the $\mathbf{BM}$-fragment over a variable
type $V$. -/
inductive BMTerm (V : Type*) : Type _
  /-- A variable symbol from $V$. -/
  | var : V → BMTerm V
  /-- The constant combinator symbol $\mathbf{B}$. -/
  | bConst : BMTerm V
  /-- The constant combinator symbol $\mathbf{M}$. -/
  | mConst : BMTerm V
  /-- Binary application of $\mathbf{BM}$-terms. -/
  | app : BMTerm V → BMTerm V → BMTerm V
  deriving DecidableEq

namespace BMTerm

variable {V W U : Type*}

/-- Binary multiplication on `BMTerm V` is syntactic application `BMTerm.app`. -/
instance instMul : Mul (BMTerm V) := ⟨BMTerm.app⟩

/-- `BMTerm V` is nonempty, witnessed by `bConst`. -/
instance instNonempty : Nonempty (BMTerm V) := ⟨.bConst⟩

attribute [nolint simpNF] BMTerm.app.injEq BMTerm.app.sizeOf_spec

@[simp, grind =] theorem app_eq_mul (u v : BMTerm V) : BMTerm.app u v = u * v := rfl

@[simp, grind =] theorem mul_inj {u₁ v₁ u₂ v₂ : BMTerm V} :
    u₁ * v₁ = u₂ * v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := of_eq (app.injEq u₁ v₁ u₂ v₂)

@[simp] theorem sizeOf_mul (u v : BMTerm V) : sizeOf (u * v) = 1 + sizeOf u + sizeOf v := rfl

/-- Syntactic size (total node count) of a $\mathbf{BM}$-term. -/
def size : BMTerm V → ℕ
  | .var _ | .bConst | .mConst => 1
  | .app u v => u.size + v.size + 1

@[simp, grind =] theorem size_var (x : V) : (var x).size = 1 := rfl
@[simp, grind =] theorem size_bConst : (bConst : BMTerm V).size = 1 := rfl
@[simp, grind =] theorem size_mConst : (mConst : BMTerm V).size = 1 := rfl
@[simp, grind =] theorem size_mul (u v : BMTerm V) : (u * v).size = u.size + v.size + 1 := rfl

/-- Every $\mathbf{BM}$-term has strictly positive syntactic size. -/
theorem size_pos (t : BMTerm V) : 0 < t.size := by cases t <;> exact Nat.succ_pos _

/-- Functorial variable renaming on `BMTerm`. -/
def mapVars (f : V → W) : BMTerm V → BMTerm W
  | .var x => .var (f x)
  | .bConst => .bConst
  | .mConst => .mConst
  | .app u v => u.mapVars f * v.mapVars f

@[simp, grind =] theorem mapVars_var (f : V → W) (x : V) : (var x).mapVars f = var (f x) := rfl
@[simp, grind =] theorem mapVars_bConst (f : V → W) : (bConst : BMTerm V).mapVars f = bConst := rfl
@[simp, grind =] theorem mapVars_mConst (f : V → W) : (mConst : BMTerm V).mapVars f = mConst := rfl
@[simp, grind =] theorem mapVars_mul (f : V → W) (u v : BMTerm V) :
    (u * v).mapVars f = u.mapVars f * v.mapVars f := rfl

@[simp, grind =]
theorem mapVars_iterMulLeft (f : V → W) (u : BMTerm V) (n : ℕ) (v : BMTerm V) :
    (iterMulLeft u n v).mapVars f = iterMulLeft (u.mapVars f) n (v.mapVars f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterMulLeft_succ, mapVars_mul, ih, iterMulLeft_succ]

@[simp, grind =]
theorem mapVars_id (t : BMTerm V) : t.mapVars _root_.id = t := by
  induction t with
  | var _ | bConst | mConst => rfl
  | app u v ihu ihv => simp [ihu, ihv]

/-- Composition law for variable renaming on `BMTerm`. -/
theorem mapVars_comp (g : W → U) (f : V → W) (t : BMTerm V) :
    (t.mapVars f).mapVars g = t.mapVars (g ∘ f) := by
  induction t with
  | var _ | bConst | mConst => rfl
  | app u v ihu ihv => simp [ihu, ihv]

/-- Canonical inclusion of closed $\mathbf{BM}$-terms (`BMTerm Empty`) into `BMTerm V`. -/
def castEmpty (t : BMTerm Empty) : BMTerm V := t.mapVars Empty.elim

/-- Definitional unfolding of `BMTerm.castEmpty`. -/
theorem castEmpty_def (t : BMTerm Empty) : (t.castEmpty : BMTerm V) = t.mapVars Empty.elim := rfl

@[simp, grind =] theorem castEmpty_bConst :
    (bConst : BMTerm Empty).castEmpty = (bConst : BMTerm V) := rfl
@[simp, grind =] theorem castEmpty_mConst :
    (mConst : BMTerm Empty).castEmpty = (mConst : BMTerm V) := rfl
@[simp, grind =] theorem castEmpty_mul (u v : BMTerm Empty) :
    (u * v).castEmpty = (u.castEmpty : BMTerm V) * v.castEmpty := rfl

@[simp, grind =]
theorem mapVars_castEmpty (f : V → W) (t : BMTerm Empty) :
    (t.castEmpty : BMTerm V).mapVars f = t.castEmpty := by
  rw [castEmpty_def, castEmpty_def, mapVars_comp]; congr 1; funext x; exact x.elim

/-- Evaluation of a $\mathbf{BM}$-term in a $\mathbf{BM}$-algebra $A$ under a variable valuation
`val : V → A`. -/
def eval {A : Type*} [BMAlgebra A] (val : V → A) : BMTerm V → A
  | .var x => val x
  | .bConst => bComb
  | .mConst => mComb
  | .app u v => u.eval val * v.eval val

section Eval

variable {A B : Type*} [BMAlgebra A] [BMAlgebra B]

@[simp, grind =] theorem eval_var (val : V → A) (x : V) : (var x).eval val = val x := rfl
@[simp, grind =] theorem eval_bConst (val : V → A) : (bConst : BMTerm V).eval val = bComb := rfl
@[simp, grind =] theorem eval_mConst (val : V → A) : (mConst : BMTerm V).eval val = mComb := rfl
@[simp, grind =] theorem eval_mul (val : V → A) (u v : BMTerm V) :
    (u * v).eval val = u.eval val * v.eval val := rfl

@[simp, grind =]
theorem eval_iterMulLeft (val : V → A) (u : BMTerm V) (n : ℕ) (v : BMTerm V) :
    (iterMulLeft u n v).eval val = iterMulLeft (u.eval val) n (v.eval val) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterMulLeft_succ, eval_mul, ih, iterMulLeft_succ]

@[simp, grind =]
theorem eval_mapVars (val : W → A) (f : V → W) (t : BMTerm V) :
    (t.mapVars f).eval val = t.eval (val ∘ f) := by
  induction t with
  | var _ | bConst | mConst => rfl
  | app u v ihu ihv => simp [ihu, ihv]

/-- Homomorphisms of $\mathbf{BM}$-algebras commute with `BMTerm.eval`. -/
theorem map_eval (φ : BMHom A B) (val : V → A) (t : BMTerm V) :
    φ (t.eval val) = t.eval (φ ∘ val) := by
  induction t with
  | var _ => rfl
  | bConst | mConst => simp
  | app u v ihu ihv => simp [map_mul, ihu, ihv]

end Eval

/-- Interpretation $t^{\mathcal{A}} \in A$ of a closed $\mathbf{BM}$-term $t$ in a
$\mathbf{BM}$-algebra $A$. -/
def interp (A : Type*) [BMAlgebra A] (t : BMTerm Empty) : A := t.eval Empty.elim

/-- Definitional unfolding of `BMTerm.interp`. -/
theorem interp_def (A : Type*) [BMAlgebra A] (t : BMTerm Empty) :
    t.interp A = t.eval Empty.elim := rfl

@[simp, grind =]
theorem eval_castEmpty {A : Type*} [BMAlgebra A] (val : V → A) (t : BMTerm Empty) :
    (t.castEmpty : BMTerm V).eval val = t.interp A := by
  rw [castEmpty_def, interp_def, eval_mapVars]; congr 1; funext x; exact x.elim

@[simp, grind =] theorem interp_bConst (A : Type*) [BMAlgebra A] :
    (bConst : BMTerm Empty).interp A = bComb := rfl
@[simp, grind =] theorem interp_mConst (A : Type*) [BMAlgebra A] :
    (mConst : BMTerm Empty).interp A = mComb := rfl
@[simp, grind =] theorem interp_mul (A : Type*) [BMAlgebra A] (u v : BMTerm Empty) :
    (u * v).interp A = u.interp A * v.interp A := rfl

/-- Homomorphisms of $\mathbf{BM}$-algebras preserve interpretations of closed $\mathbf{BM}$-terms.
-/
theorem map_interp {A B : Type*} [BMAlgebra A] [BMAlgebra B] (φ : BMHom A B) (t : BMTerm Empty) :
    φ (t.interp A) = t.interp B := by
  rw [interp_def, interp_def, map_eval]; congr 1; funext x; exact x.elim

/-- One-step weak reduction $\to_w$ on $\mathbf{BM}$-terms, generated by
$\mathbf{B}xyz \to_w x(yz)$ and $\mathbf{M}x \to_w xx$ closed under left and right application. -/
inductive WeakStep : BMTerm V → BMTerm V → Prop
  /-- Contraction of a $\mathbf{B}$-redex $((\mathbf{B}x)y)z \to_w x(yz)$. -/
  | stepB (x y z : BMTerm V) : WeakStep (bConst * x * y * z) (x * (y * z))
  /-- Contraction of an $\mathbf{M}$-redex $\mathbf{M}x \to_w xx$. -/
  | stepM (x : BMTerm V) : WeakStep (mConst * x) (x * x)
  /-- Congruence of one-step weak reduction in the function position of an application. -/
  | appLeft {u u' v : BMTerm V} : WeakStep u u' → WeakStep (u * v) (u' * v)
  /-- Congruence of one-step weak reduction in the argument position of an application. -/
  | appRight {u v v' : BMTerm V} : WeakStep v v' → WeakStep (u * v) (u * v')

/-- Reflexive-transitive weak reduction $\to_w^*$ on `BMTerm V`. -/
def WeakRed : BMTerm V → BMTerm V → Prop := Relation.ReflTransGen WeakStep

/-- Definitional unfolding of `BMTerm.WeakRed`. -/
theorem weakRed_def : (@WeakRed V) = Relation.ReflTransGen WeakStep := rfl

/-- Weak equivalence $=_w$ on `BMTerm V`, defined as the equivalence closure of `WeakStep`. -/
def WeakEq : BMTerm V → BMTerm V → Prop := Relation.EqvGen WeakStep

/-- Definitional unfolding of `BMTerm.WeakEq`. -/
theorem weakEq_def : (@WeakEq V) = Relation.EqvGen WeakStep := rfl

/-- Variable renaming preserves one-step weak reduction on `BMTerm`. -/
theorem WeakStep.mapVars {u v : BMTerm V} (f : V → W) (h : WeakStep u v) :
    WeakStep (u.mapVars f) (v.mapVars f) := by
  induction h with
  | stepB x y z => exact .stepB (x.mapVars f) (y.mapVars f) (z.mapVars f)
  | stepM x => exact .stepM (x.mapVars f)
  | appLeft _ ih => exact .appLeft ih
  | appRight _ ih => exact .appRight ih

@[refl] theorem WeakRed.refl (t : BMTerm V) : WeakRed t t := Relation.ReflTransGen.refl
theorem WeakRed.single {u v : BMTerm V} (h : WeakStep u v) : WeakRed u v :=
  Relation.ReflTransGen.single h
theorem WeakRed.head {t u v : BMTerm V} (h₁ : WeakStep t u) (h₂ : WeakRed u v) : WeakRed t v :=
  Relation.ReflTransGen.head h₁ h₂
theorem WeakRed.tail {t u v : BMTerm V} (h₁ : WeakRed t u) (h₂ : WeakStep u v) : WeakRed t v :=
  Relation.ReflTransGen.tail h₁ h₂
@[trans] theorem WeakRed.trans {t u v : BMTerm V} (h₁ : WeakRed t u) (h₂ : WeakRed u v) :
    WeakRed t v := Relation.ReflTransGen.trans h₁ h₂

/-- Left application congruence for `BMTerm.WeakRed`. -/
theorem WeakRed.mul_left {u u' : BMTerm V} (h : WeakRed u u') (v : BMTerm V) :
    WeakRed (u * v) (u' * v) := by
  induction h with | refl => rfl | tail _ hs ih => exact ih.tail (.appLeft hs)

/-- Right application congruence for `BMTerm.WeakRed`. -/
theorem WeakRed.mul_right (u : BMTerm V) {v v' : BMTerm V} (h : WeakRed v v') :
    WeakRed (u * v) (u * v') := by
  induction h with | refl => rfl | tail _ hs ih => exact ih.tail (.appRight hs)

/-- Application congruence in both arguments for `BMTerm.WeakRed`. -/
theorem WeakRed.mul {u u' v v' : BMTerm V} (hu : WeakRed u u') (hv : WeakRed v v') :
    WeakRed (u * v) (u' * v') := (hu.mul_left v).trans (WeakRed.mul_right u' hv)

/-- Congruence of `BMTerm.WeakRed` under `iterMulLeft`. -/
theorem WeakRed.iterMulLeft {u u' v v' : BMTerm V} (hu : WeakRed u u') (n : ℕ)
    (hv : WeakRed v v') : WeakRed (iterMulLeft u n v) (iterMulLeft u' n v') := by
  induction n with | zero => exact hv | succ _ ih => exact hu.mul ih

/-- Variable renaming preserves multi-step weak reduction on `BMTerm`. -/
theorem WeakRed.mapVars {u v : BMTerm V} (f : V → W) (h : WeakRed u v) :
    WeakRed (u.mapVars f) (v.mapVars f) := by
  induction h with | refl => rfl | tail _ hs ih => exact ih.tail (hs.mapVars f)

theorem WeakEq.of_weakStep {u v : BMTerm V} (h : WeakStep u v) : WeakEq u v := .rel _ _ h
theorem WeakEq.of_weakRed {u v : BMTerm V} (h : WeakRed u v) : WeakEq u v :=
  Relation.EqvGen.reflTransGen_le_eqvGen WeakStep _ _ h
@[refl] theorem WeakEq.refl (t : BMTerm V) : WeakEq t t := Relation.EqvGen.refl t
@[symm] theorem WeakEq.symm {u v : BMTerm V} (h : WeakEq u v) : WeakEq v u :=
  Relation.EqvGen.symm _ _ h
@[trans] theorem WeakEq.trans {t u v : BMTerm V} (h₁ : WeakEq t u) (h₂ : WeakEq u v) :
    WeakEq t v := Relation.EqvGen.trans _ _ _ h₁ h₂

/-- Left application congruence for `BMTerm.WeakEq`. -/
theorem WeakEq.mul_left {u u' : BMTerm V} (h : WeakEq u u') (v : BMTerm V) :
    WeakEq (u * v) (u' * v) := by
  induction h with
  | rel _ _ hs => exact .of_weakStep (.appLeft hs)
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Right application congruence for `BMTerm.WeakEq`. -/
theorem WeakEq.mul_right (u : BMTerm V) {v v' : BMTerm V} (h : WeakEq v v') :
    WeakEq (u * v) (u * v') := by
  induction h with
  | rel _ _ hs => exact .of_weakStep (.appRight hs)
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Application congruence in both arguments for `BMTerm.WeakEq`. -/
theorem WeakEq.mul {u u' v v' : BMTerm V} (hu : WeakEq u u') (hv : WeakEq v v') :
    WeakEq (u * v) (u' * v') := (hu.mul_left v).trans (WeakEq.mul_right u' hv)

/-- Congruence of `BMTerm.WeakEq` under `iterMulLeft`. -/
theorem WeakEq.iterMulLeft {u u' v v' : BMTerm V} (hu : WeakEq u u') (n : ℕ)
    (hv : WeakEq v v') : WeakEq (iterMulLeft u n v) (iterMulLeft u' n v') := by
  induction n with | zero => exact hv | succ _ ih => exact hu.mul ih

/-- Variable renaming preserves weak equivalence on `BMTerm`. -/
theorem WeakEq.mapVars {u v : BMTerm V} (f : V → W) (h : WeakEq u v) :
    WeakEq (u.mapVars f) (v.mapVars f) := by
  induction h with
  | rel _ _ hs => exact .of_weakStep (hs.mapVars f)
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Soundness of one-step weak reduction in any $\mathbf{BM}$-algebra. -/
theorem eval_eq_of_weakStep {A : Type*} [BMAlgebra A] (val : V → A) {u v : BMTerm V}
    (h : WeakStep u v) : u.eval val = v.eval val := by
  induction h with | stepB _ _ _ | stepM _ => simp | appLeft _ ih | appRight _ ih => simp [ih]

/-- Soundness of multi-step weak reduction in any $\mathbf{BM}$-algebra. -/
theorem eval_eq_of_weakRed {A : Type*} [BMAlgebra A] (val : V → A) {u v : BMTerm V}
    (h : WeakRed u v) : u.eval val = v.eval val := by
  induction h with | refl => rfl | tail _ hs ih => exact ih.trans (eval_eq_of_weakStep val hs)

/-- Algebraic soundness of weak equivalence: weakly equivalent $\mathbf{BM}$-terms evaluate to the
same element in every $\mathbf{BM}$-algebra. -/
theorem eval_eq_of_weakEq {A : Type*} [BMAlgebra A] (val : V → A) {u v : BMTerm V}
    (h : WeakEq u v) : u.eval val = v.eval val := by
  induction h with
  | rel _ _ hs => exact eval_eq_of_weakStep val hs
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The setoid on `BMTerm V` induced by weak equivalence `BMTerm.WeakEq`. -/
def weakEqSetoid (V : Type*) : Setoid (BMTerm V) := Relation.EqvGen.setoid WeakStep

@[simp, grind =]
theorem weakEqSetoid_rel_iff {u v : BMTerm V} : (weakEqSetoid V).r u v ↔ WeakEq u v := Iff.rfl

end BMTerm

/-- The quotient $\mathcal{T}_{\mathbf{BM}}(V) / {=_w}$ of syntactic $\mathbf{BM}$-terms by weak
equivalence, forming the free $\mathbf{BM}$-algebra generated by $V$. -/
def BMQuot (V : Type*) : Type _ := Quotient (BMTerm.weakEqSetoid V)

namespace BMQuot

variable {V : Type*}

/-- Canonical quotient map $\mathcal{T}_{\mathbf{BM}}(V) \to \mathcal{T}_{\mathbf{BM}}(V) / {=_w}$.
-/
def mk (t : BMTerm V) : BMQuot V := Quotient.mk (BMTerm.weakEqSetoid V) t

/-- Quotient induction principle for `BMQuot V`. -/
theorem ind {p : BMQuot V → Prop} (h : ∀ t : BMTerm V, p (mk t)) (q : BMQuot V) : p q :=
  Quotient.ind h q

/-- Surjectivity of `BMQuot.mk`. -/
theorem surjective_mk : Function.Surjective (@mk V) := Quotient.mk_surjective

/-- The free $\mathbf{BM}$-algebra structure on `BMQuot V`. -/
instance instBMAlgebra : BMAlgebra (BMQuot V) where
  mul := Quotient.map₂ (· * ·) fun _ _ h₁ _ _ h₂ ↦ BMTerm.WeakEq.mul h₁ h₂
  bComb := mk .bConst
  mComb := mk .mConst
  mul_bComb := Quotient.ind₂ fun x y ↦ Quotient.ind fun z ↦
    Quotient.sound (BMTerm.WeakEq.of_weakStep (.stepB x y z))
  mul_mComb := Quotient.ind fun x ↦ Quotient.sound (BMTerm.WeakEq.of_weakStep (.stepM x))

@[simp, grind =] theorem mk_mul (u v : BMTerm V) : mk (u * v) = mk u * mk v := rfl
@[simp, grind =] theorem mk_bConst : mk (.bConst : BMTerm V) = bComb := rfl
@[simp, grind =] theorem mk_mConst : mk (.mConst : BMTerm V) = mComb := rfl

@[simp, grind =]
theorem mk_iterMulLeft (u : BMTerm V) (n : ℕ) (v : BMTerm V) :
    mk (iterMulLeft u n v) = iterMulLeft (mk u) n (mk v) := by
  induction n with | zero => rfl | succ n ih => rw [iterMulLeft_succ, mk_mul, ih, iterMulLeft_succ]

@[simp, grind =]
theorem mk_eq_mk_iff {u v : BMTerm V} : mk u = mk v ↔ BMTerm.WeakEq u v :=
  Quotient.eq (r := BMTerm.weakEqSetoid V)

@[simp, grind =]
theorem eval_mk_var (t : BMTerm V) : t.eval (fun x ↦ mk (.var x)) = mk t := by
  induction t with | var _ | bConst | mConst => rfl | app u v ihu ihv => simp [ihu, ihv]

/-- Universal $\mathbf{BM}$-algebra homomorphism `BMQuot V → A` induced by a valuation `V → A`. -/
def lift {A : Type*} [BMAlgebra A] (val : V → A) : BMHom (BMQuot V) A where
  toFun := Quotient.lift (fun t : BMTerm V ↦ t.eval val) fun _ _ h ↦
    BMTerm.eval_eq_of_weakEq val h
  map_mul' := Quotient.ind₂ fun _ _ ↦ rfl
  map_bComb' := rfl
  map_mComb' := rfl

@[simp, grind =] theorem lift_mk {A : Type*} [BMAlgebra A] (val : V → A) (t : BMTerm V) :
    lift val (mk t) = t.eval val := rfl

/-- Two $\mathbf{BM}$-algebra homomorphisms out of `BMQuot V` agree if they agree on variables. -/
theorem hom_ext {A : Type*} [BMAlgebra A] {f g : BMHom (BMQuot V) A}
    (h : ∀ x : V, f (mk (.var x)) = g (mk (.var x))) : f = g := by
  ext q; refine ind (p := fun q ↦ f q = g q) (fun t ↦ ?_) q
  rw [← eval_mk_var t, BMTerm.map_eval, BMTerm.map_eval]; congr 1; exact funext h

/-- Universal property of `BMQuot V` as the free $\mathbf{BM}$-algebra on $V$: homomorphisms
`BMHom (BMQuot V) A` correspond bijectively to valuations `V → A`. -/
def liftEquiv {V A : Type*} [BMAlgebra A] : (V → A) ≃ BMHom (BMQuot V) A where
  toFun := lift
  invFun φ x := φ (mk (.var x))
  left_inv _ := rfl
  right_inv _ := hom_ext fun _ ↦ rfl

@[simp, grind =]
theorem liftEquiv_apply {A : Type*} [BMAlgebra A] (val : V → A) : liftEquiv val = lift val := rfl
@[simp, grind =]
theorem liftEquiv_symm_apply {A : Type*} [BMAlgebra A] (φ : BMHom (BMQuot V) A) (x : V) :
    liftEquiv.symm φ x = φ (mk (.var x)) := rfl

end BMQuot

section BMCompleteness

universe u

/-- Algebraic completeness of weak equivalence on `BMTerm V`: two terms are weakly equivalent if
and only if they evaluate identically in every $\mathbf{BM}$-algebra in the same universe. -/
theorem BMTerm.weakEq_iff_forall_eval_eq {V : Type u} {s t : BMTerm V} :
    BMTerm.WeakEq s t ↔ ∀ (A : Type u) [BMAlgebra A] (val : V → A), s.eval val = t.eval val :=
  ⟨fun h _ _ val ↦ BMTerm.eval_eq_of_weakEq val h, fun h ↦ by
    have hq := h (BMQuot V) (fun x ↦ BMQuot.mk (.var x))
    rwa [BMQuot.eval_mk_var, BMQuot.eval_mk_var, BMQuot.mk_eq_mk_iff] at hq⟩

end BMCompleteness

/-! ### Syntactic `BMI`-terms, weak reduction, and free `BMI`-algebra quotient -/

/-- Syntactic terms $\mathcal{T}_{\mathbf{BMI}}(V)$ of the $\mathbf{BMI}$-fragment over a variable
type $V$. -/
inductive BMITerm (V : Type*) : Type _
  /-- A variable symbol from $V$. -/
  | var : V → BMITerm V
  /-- The constant combinator symbol $\mathbf{B}$. -/
  | bConst : BMITerm V
  /-- The constant combinator symbol $\mathbf{M}$. -/
  | mConst : BMITerm V
  /-- The constant combinator symbol $\mathbf{I}$. -/
  | iConst : BMITerm V
  /-- Binary application of $\mathbf{BMI}$-terms. -/
  | app : BMITerm V → BMITerm V → BMITerm V
  deriving DecidableEq

namespace BMITerm

variable {V W U : Type*}

/-- Binary multiplication on `BMITerm V` is syntactic application `BMITerm.app`. -/
instance instMul : Mul (BMITerm V) := ⟨BMITerm.app⟩

/-- `BMITerm V` is nonempty, witnessed by `bConst`. -/
instance instNonempty : Nonempty (BMITerm V) := ⟨.bConst⟩

attribute [nolint simpNF] BMITerm.app.injEq BMITerm.app.sizeOf_spec

@[simp, grind =] theorem app_eq_mul (u v : BMITerm V) : BMITerm.app u v = u * v := rfl

@[simp, grind =] theorem mul_inj {u₁ v₁ u₂ v₂ : BMITerm V} :
    u₁ * v₁ = u₂ * v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := of_eq (app.injEq u₁ v₁ u₂ v₂)

@[simp] theorem sizeOf_mul (u v : BMITerm V) : sizeOf (u * v) = 1 + sizeOf u + sizeOf v := rfl

/-- Syntactic size (total node count) of a $\mathbf{BMI}$-term. -/
def size : BMITerm V → ℕ
  | .var _ | .bConst | .mConst | .iConst => 1
  | .app u v => u.size + v.size + 1

@[simp, grind =] theorem size_var (x : V) : (var x).size = 1 := rfl
@[simp, grind =] theorem size_bConst : (bConst : BMITerm V).size = 1 := rfl
@[simp, grind =] theorem size_mConst : (mConst : BMITerm V).size = 1 := rfl
@[simp, grind =] theorem size_iConst : (iConst : BMITerm V).size = 1 := rfl
@[simp, grind =] theorem size_mul (u v : BMITerm V) : (u * v).size = u.size + v.size + 1 := rfl

/-- Every $\mathbf{BMI}$-term has strictly positive syntactic size. -/
theorem size_pos (t : BMITerm V) : 0 < t.size := by cases t <;> exact Nat.succ_pos _

/-- Functorial variable renaming on `BMITerm`. -/
def mapVars (f : V → W) : BMITerm V → BMITerm W
  | .var x => .var (f x)
  | .bConst => .bConst
  | .mConst => .mConst
  | .iConst => .iConst
  | .app u v => u.mapVars f * v.mapVars f

@[simp, grind =] theorem mapVars_var (f : V → W) (x : V) : (var x).mapVars f = var (f x) := rfl
@[simp, grind =] theorem mapVars_bConst (f : V → W) : (bConst : BMITerm V).mapVars f = bConst := rfl
@[simp, grind =] theorem mapVars_mConst (f : V → W) : (mConst : BMITerm V).mapVars f = mConst := rfl
@[simp, grind =] theorem mapVars_iConst (f : V → W) : (iConst : BMITerm V).mapVars f = iConst := rfl
@[simp, grind =] theorem mapVars_mul (f : V → W) (u v : BMITerm V) :
    (u * v).mapVars f = u.mapVars f * v.mapVars f := rfl

@[simp, grind =]
theorem mapVars_iterMulLeft (f : V → W) (u : BMITerm V) (n : ℕ) (v : BMITerm V) :
    (iterMulLeft u n v).mapVars f = iterMulLeft (u.mapVars f) n (v.mapVars f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterMulLeft_succ, mapVars_mul, ih, iterMulLeft_succ]

@[simp, grind =]
theorem mapVars_id (t : BMITerm V) : t.mapVars _root_.id = t := by
  induction t with
  | var _ | bConst | mConst | iConst => rfl
  | app u v ihu ihv => simp [ihu, ihv]

/-- Composition law for variable renaming on `BMITerm`. -/
theorem mapVars_comp (g : W → U) (f : V → W) (t : BMITerm V) :
    (t.mapVars f).mapVars g = t.mapVars (g ∘ f) := by
  induction t with
  | var _ | bConst | mConst | iConst => rfl
  | app u v ihu ihv => simp [ihu, ihv]

/-- Canonical inclusion of closed $\mathbf{BMI}$-terms (`BMITerm Empty`) into `BMITerm V`. -/
def castEmpty (t : BMITerm Empty) : BMITerm V := t.mapVars Empty.elim

/-- Definitional unfolding of `BMITerm.castEmpty`. -/
theorem castEmpty_def (t : BMITerm Empty) : (t.castEmpty : BMITerm V) = t.mapVars Empty.elim := rfl

@[simp, grind =] theorem castEmpty_bConst :
    (bConst : BMITerm Empty).castEmpty = (bConst : BMITerm V) := rfl
@[simp, grind =] theorem castEmpty_mConst :
    (mConst : BMITerm Empty).castEmpty = (mConst : BMITerm V) := rfl
@[simp, grind =] theorem castEmpty_iConst :
    (iConst : BMITerm Empty).castEmpty = (iConst : BMITerm V) := rfl
@[simp, grind =] theorem castEmpty_mul (u v : BMITerm Empty) :
    (u * v).castEmpty = (u.castEmpty : BMITerm V) * v.castEmpty := rfl

@[simp, grind =]
theorem mapVars_castEmpty (f : V → W) (t : BMITerm Empty) :
    (t.castEmpty : BMITerm V).mapVars f = t.castEmpty := by
  rw [castEmpty_def, castEmpty_def, mapVars_comp]; congr 1; funext x; exact x.elim

/-- Evaluation of a $\mathbf{BMI}$-term in a $\mathbf{BMI}$-algebra $A$ under a variable valuation
`val : V → A`. -/
def eval {A : Type*} [BMIAlgebra A] (val : V → A) : BMITerm V → A
  | .var x => val x
  | .bConst => bComb
  | .mConst => mComb
  | .iConst => iComb
  | .app u v => u.eval val * v.eval val

section Eval

variable {A B : Type*} [BMIAlgebra A] [BMIAlgebra B]

@[simp, grind =] theorem eval_var (val : V → A) (x : V) : (var x).eval val = val x := rfl
@[simp, grind =] theorem eval_bConst (val : V → A) : (bConst : BMITerm V).eval val = bComb := rfl
@[simp, grind =] theorem eval_mConst (val : V → A) : (mConst : BMITerm V).eval val = mComb := rfl
@[simp, grind =] theorem eval_iConst (val : V → A) : (iConst : BMITerm V).eval val = iComb := rfl
@[simp, grind =] theorem eval_mul (val : V → A) (u v : BMITerm V) :
    (u * v).eval val = u.eval val * v.eval val := rfl

@[simp, grind =]
theorem eval_iterMulLeft (val : V → A) (u : BMITerm V) (n : ℕ) (v : BMITerm V) :
    (iterMulLeft u n v).eval val = iterMulLeft (u.eval val) n (v.eval val) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterMulLeft_succ, eval_mul, ih, iterMulLeft_succ]

@[simp, grind =]
theorem eval_mapVars (val : W → A) (f : V → W) (t : BMITerm V) :
    (t.mapVars f).eval val = t.eval (val ∘ f) := by
  induction t with
  | var _ | bConst | mConst | iConst => rfl
  | app u v ihu ihv => simp [ihu, ihv]

/-- Homomorphisms of $\mathbf{BMI}$-algebras commute with `BMITerm.eval`. -/
theorem map_eval (φ : BMIHom A B) (val : V → A) (t : BMITerm V) :
    φ (t.eval val) = t.eval (φ ∘ val) := by
  induction t with
  | var _ => rfl
  | bConst | mConst | iConst => simp
  | app u v ihu ihv => simp [map_mul, ihu, ihv]

end Eval

/-- Interpretation $t^{\mathcal{A}} \in A$ of a closed $\mathbf{BMI}$-term $t$ in a
$\mathbf{BMI}$-algebra $A$. -/
def interp (A : Type*) [BMIAlgebra A] (t : BMITerm Empty) : A := t.eval Empty.elim

/-- Definitional unfolding of `BMITerm.interp`. -/
theorem interp_def (A : Type*) [BMIAlgebra A] (t : BMITerm Empty) :
    t.interp A = t.eval Empty.elim := rfl

@[simp, grind =]
theorem eval_castEmpty {A : Type*} [BMIAlgebra A] (val : V → A) (t : BMITerm Empty) :
    (t.castEmpty : BMITerm V).eval val = t.interp A := by
  rw [castEmpty_def, interp_def, eval_mapVars]; congr 1; funext x; exact x.elim

@[simp, grind =] theorem interp_bConst (A : Type*) [BMIAlgebra A] :
    (bConst : BMITerm Empty).interp A = bComb := rfl
@[simp, grind =] theorem interp_mConst (A : Type*) [BMIAlgebra A] :
    (mConst : BMITerm Empty).interp A = mComb := rfl
@[simp, grind =] theorem interp_iConst (A : Type*) [BMIAlgebra A] :
    (iConst : BMITerm Empty).interp A = iComb := rfl
@[simp, grind =] theorem interp_mul (A : Type*) [BMIAlgebra A] (u v : BMITerm Empty) :
    (u * v).interp A = u.interp A * v.interp A := rfl

/-- Homomorphisms of $\mathbf{BMI}$-algebras preserve interpretations of closed
$\mathbf{BMI}$-terms. -/
theorem map_interp {A B : Type*} [BMIAlgebra A] [BMIAlgebra B] (φ : BMIHom A B)
    (t : BMITerm Empty) : φ (t.interp A) = t.interp B := by
  rw [interp_def, interp_def, map_eval]; congr 1; funext x; exact x.elim

/-- One-step weak reduction $\to_w$ on $\mathbf{BMI}$-terms, generated by
$\mathbf{B}xyz \to_w x(yz)$, $\mathbf{M}x \to_w xx$, and $\mathbf{I}x \to_w x$ closed under left
and right application. -/
inductive WeakStep : BMITerm V → BMITerm V → Prop
  /-- Contraction of a $\mathbf{B}$-redex $((\mathbf{B}x)y)z \to_w x(yz)$. -/
  | stepB (x y z : BMITerm V) : WeakStep (bConst * x * y * z) (x * (y * z))
  /-- Contraction of an $\mathbf{M}$-redex $\mathbf{M}x \to_w xx$. -/
  | stepM (x : BMITerm V) : WeakStep (mConst * x) (x * x)
  /-- Contraction of an $\mathbf{I}$-redex $\mathbf{I}x \to_w x$. -/
  | stepI (x : BMITerm V) : WeakStep (iConst * x) x
  /-- Congruence of one-step weak reduction in the function position of an application. -/
  | appLeft {u u' v : BMITerm V} : WeakStep u u' → WeakStep (u * v) (u' * v)
  /-- Congruence of one-step weak reduction in the argument position of an application. -/
  | appRight {u v v' : BMITerm V} : WeakStep v v' → WeakStep (u * v) (u * v')

/-- Reflexive-transitive weak reduction $\to_w^*$ on `BMITerm V`. -/
def WeakRed : BMITerm V → BMITerm V → Prop := Relation.ReflTransGen WeakStep

/-- Definitional unfolding of `BMITerm.WeakRed`. -/
theorem weakRed_def : (@WeakRed V) = Relation.ReflTransGen WeakStep := rfl

/-- Weak equivalence $=_w$ on `BMITerm V`, defined as the equivalence closure of `WeakStep`. -/
def WeakEq : BMITerm V → BMITerm V → Prop := Relation.EqvGen WeakStep

/-- Definitional unfolding of `BMITerm.WeakEq`. -/
theorem weakEq_def : (@WeakEq V) = Relation.EqvGen WeakStep := rfl

/-- Variable renaming preserves one-step weak reduction on `BMITerm`. -/
theorem WeakStep.mapVars {u v : BMITerm V} (f : V → W) (h : WeakStep u v) :
    WeakStep (u.mapVars f) (v.mapVars f) := by
  induction h with
  | stepB x y z => exact .stepB (x.mapVars f) (y.mapVars f) (z.mapVars f)
  | stepM x => exact .stepM (x.mapVars f)
  | stepI x => exact .stepI (x.mapVars f)
  | appLeft _ ih => exact .appLeft ih
  | appRight _ ih => exact .appRight ih

@[refl] theorem WeakRed.refl (t : BMITerm V) : WeakRed t t := Relation.ReflTransGen.refl
theorem WeakRed.single {u v : BMITerm V} (h : WeakStep u v) : WeakRed u v :=
  Relation.ReflTransGen.single h
theorem WeakRed.head {t u v : BMITerm V} (h₁ : WeakStep t u) (h₂ : WeakRed u v) : WeakRed t v :=
  Relation.ReflTransGen.head h₁ h₂
theorem WeakRed.tail {t u v : BMITerm V} (h₁ : WeakRed t u) (h₂ : WeakStep u v) : WeakRed t v :=
  Relation.ReflTransGen.tail h₁ h₂
@[trans] theorem WeakRed.trans {t u v : BMITerm V} (h₁ : WeakRed t u) (h₂ : WeakRed u v) :
    WeakRed t v := Relation.ReflTransGen.trans h₁ h₂

/-- Left application congruence for `BMITerm.WeakRed`. -/
theorem WeakRed.mul_left {u u' : BMITerm V} (h : WeakRed u u') (v : BMITerm V) :
    WeakRed (u * v) (u' * v) := by
  induction h with | refl => rfl | tail _ hs ih => exact ih.tail (.appLeft hs)

/-- Right application congruence for `BMITerm.WeakRed`. -/
theorem WeakRed.mul_right (u : BMITerm V) {v v' : BMITerm V} (h : WeakRed v v') :
    WeakRed (u * v) (u * v') := by
  induction h with | refl => rfl | tail _ hs ih => exact ih.tail (.appRight hs)

/-- Application congruence in both arguments for `BMITerm.WeakRed`. -/
theorem WeakRed.mul {u u' v v' : BMITerm V} (hu : WeakRed u u') (hv : WeakRed v v') :
    WeakRed (u * v) (u' * v') := (hu.mul_left v).trans (WeakRed.mul_right u' hv)

/-- Congruence of `BMITerm.WeakRed` under `iterMulLeft`. -/
theorem WeakRed.iterMulLeft {u u' v v' : BMITerm V} (hu : WeakRed u u') (n : ℕ)
    (hv : WeakRed v v') : WeakRed (iterMulLeft u n v) (iterMulLeft u' n v') := by
  induction n with | zero => exact hv | succ _ ih => exact hu.mul ih

/-- Variable renaming preserves multi-step weak reduction on `BMITerm`. -/
theorem WeakRed.mapVars {u v : BMITerm V} (f : V → W) (h : WeakRed u v) :
    WeakRed (u.mapVars f) (v.mapVars f) := by
  induction h with | refl => rfl | tail _ hs ih => exact ih.tail (hs.mapVars f)

theorem WeakEq.of_weakStep {u v : BMITerm V} (h : WeakStep u v) : WeakEq u v := .rel _ _ h
theorem WeakEq.of_weakRed {u v : BMITerm V} (h : WeakRed u v) : WeakEq u v :=
  Relation.EqvGen.reflTransGen_le_eqvGen WeakStep _ _ h
@[refl] theorem WeakEq.refl (t : BMITerm V) : WeakEq t t := Relation.EqvGen.refl t
@[symm] theorem WeakEq.symm {u v : BMITerm V} (h : WeakEq u v) : WeakEq v u :=
  Relation.EqvGen.symm _ _ h
@[trans] theorem WeakEq.trans {t u v : BMITerm V} (h₁ : WeakEq t u) (h₂ : WeakEq u v) :
    WeakEq t v := Relation.EqvGen.trans _ _ _ h₁ h₂

/-- Left application congruence for `BMITerm.WeakEq`. -/
theorem WeakEq.mul_left {u u' : BMITerm V} (h : WeakEq u u') (v : BMITerm V) :
    WeakEq (u * v) (u' * v) := by
  induction h with
  | rel _ _ hs => exact .of_weakStep (.appLeft hs)
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Right application congruence for `BMITerm.WeakEq`. -/
theorem WeakEq.mul_right (u : BMITerm V) {v v' : BMITerm V} (h : WeakEq v v') :
    WeakEq (u * v) (u * v') := by
  induction h with
  | rel _ _ hs => exact .of_weakStep (.appRight hs)
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Application congruence in both arguments for `BMITerm.WeakEq`. -/
theorem WeakEq.mul {u u' v v' : BMITerm V} (hu : WeakEq u u') (hv : WeakEq v v') :
    WeakEq (u * v) (u' * v') := (hu.mul_left v).trans (WeakEq.mul_right u' hv)

/-- Congruence of `BMITerm.WeakEq` under `iterMulLeft`. -/
theorem WeakEq.iterMulLeft {u u' v v' : BMITerm V} (hu : WeakEq u u') (n : ℕ)
    (hv : WeakEq v v') : WeakEq (iterMulLeft u n v) (iterMulLeft u' n v') := by
  induction n with | zero => exact hv | succ _ ih => exact hu.mul ih

/-- Variable renaming preserves weak equivalence on `BMITerm`. -/
theorem WeakEq.mapVars {u v : BMITerm V} (f : V → W) (h : WeakEq u v) :
    WeakEq (u.mapVars f) (v.mapVars f) := by
  induction h with
  | rel _ _ hs => exact .of_weakStep (hs.mapVars f)
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Soundness of one-step weak reduction in any $\mathbf{BMI}$-algebra. -/
theorem eval_eq_of_weakStep {A : Type*} [BMIAlgebra A] (val : V → A) {u v : BMITerm V}
    (h : WeakStep u v) : u.eval val = v.eval val := by
  induction h with
  | stepB _ _ _ | stepM _ | stepI _ => simp
  | appLeft _ ih | appRight _ ih => simp [ih]

/-- Soundness of multi-step weak reduction in any $\mathbf{BMI}$-algebra. -/
theorem eval_eq_of_weakRed {A : Type*} [BMIAlgebra A] (val : V → A) {u v : BMITerm V}
    (h : WeakRed u v) : u.eval val = v.eval val := by
  induction h with | refl => rfl | tail _ hs ih => exact ih.trans (eval_eq_of_weakStep val hs)

/-- Algebraic soundness of weak equivalence: weakly equivalent $\mathbf{BMI}$-terms evaluate to the
same element in every $\mathbf{BMI}$-algebra. -/
theorem eval_eq_of_weakEq {A : Type*} [BMIAlgebra A] (val : V → A) {u v : BMITerm V}
    (h : WeakEq u v) : u.eval val = v.eval val := by
  induction h with
  | rel _ _ hs => exact eval_eq_of_weakStep val hs
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The setoid on `BMITerm V` induced by weak equivalence `BMITerm.WeakEq`. -/
def weakEqSetoid (V : Type*) : Setoid (BMITerm V) := Relation.EqvGen.setoid WeakStep

@[simp, grind =]
theorem weakEqSetoid_rel_iff {u v : BMITerm V} : (weakEqSetoid V).r u v ↔ WeakEq u v := Iff.rfl

end BMITerm

/-- The quotient $\mathcal{T}_{\mathbf{BMI}}(V) / {=_w}$ of syntactic $\mathbf{BMI}$-terms by weak
equivalence, forming the free $\mathbf{BMI}$-algebra generated by $V$. -/
def BMIQuot (V : Type*) : Type _ := Quotient (BMITerm.weakEqSetoid V)

namespace BMIQuot

variable {V : Type*}

/-- Canonical quotient map
$\mathcal{T}_{\mathbf{BMI}}(V) \to \mathcal{T}_{\mathbf{BMI}}(V) / {=_w}$. -/
def mk (t : BMITerm V) : BMIQuot V := Quotient.mk (BMITerm.weakEqSetoid V) t

/-- Quotient induction principle for `BMIQuot V`. -/
theorem ind {p : BMIQuot V → Prop} (h : ∀ t : BMITerm V, p (mk t)) (q : BMIQuot V) : p q :=
  Quotient.ind h q

/-- Surjectivity of `BMIQuot.mk`. -/
theorem surjective_mk : Function.Surjective (@mk V) := Quotient.mk_surjective

/-- The free $\mathbf{BMI}$-algebra structure on `BMIQuot V`. -/
instance instBMIAlgebra : BMIAlgebra (BMIQuot V) where
  mul := Quotient.map₂ (· * ·) fun _ _ h₁ _ _ h₂ ↦ BMITerm.WeakEq.mul h₁ h₂
  bComb := mk .bConst
  mComb := mk .mConst
  iComb := mk .iConst
  mul_bComb := Quotient.ind₂ fun x y ↦ Quotient.ind fun z ↦
    Quotient.sound (BMITerm.WeakEq.of_weakStep (.stepB x y z))
  mul_mComb := Quotient.ind fun x ↦ Quotient.sound (BMITerm.WeakEq.of_weakStep (.stepM x))
  mul_iComb := Quotient.ind fun x ↦ Quotient.sound (BMITerm.WeakEq.of_weakStep (.stepI x))

@[simp, grind =] theorem mk_mul (u v : BMITerm V) : mk (u * v) = mk u * mk v := rfl
@[simp, grind =] theorem mk_bConst : mk (.bConst : BMITerm V) = bComb := rfl
@[simp, grind =] theorem mk_mConst : mk (.mConst : BMITerm V) = mComb := rfl
@[simp, grind =] theorem mk_iConst : mk (.iConst : BMITerm V) = iComb := rfl

@[simp, grind =]
theorem mk_iterMulLeft (u : BMITerm V) (n : ℕ) (v : BMITerm V) :
    mk (iterMulLeft u n v) = iterMulLeft (mk u) n (mk v) := by
  induction n with | zero => rfl | succ n ih => rw [iterMulLeft_succ, mk_mul, ih, iterMulLeft_succ]

@[simp, grind =]
theorem mk_eq_mk_iff {u v : BMITerm V} : mk u = mk v ↔ BMITerm.WeakEq u v :=
  Quotient.eq (r := BMITerm.weakEqSetoid V)

@[simp, grind =]
theorem eval_mk_var (t : BMITerm V) : t.eval (fun x ↦ mk (.var x)) = mk t := by
  induction t with
  | var _ | bConst | mConst | iConst => rfl
  | app u v ihu ihv => simp [ihu, ihv]

/-- Universal $\mathbf{BMI}$-algebra homomorphism `BMIQuot V → A` induced by a valuation `V → A`.
-/
def lift {A : Type*} [BMIAlgebra A] (val : V → A) : BMIHom (BMIQuot V) A where
  toFun := Quotient.lift (fun t : BMITerm V ↦ t.eval val) fun _ _ h ↦
    BMITerm.eval_eq_of_weakEq val h
  map_mul' := Quotient.ind₂ fun _ _ ↦ rfl
  map_bComb' := rfl
  map_mComb' := rfl
  map_iComb' := rfl

@[simp, grind =] theorem lift_mk {A : Type*} [BMIAlgebra A] (val : V → A) (t : BMITerm V) :
    lift val (mk t) = t.eval val := rfl

/-- Two $\mathbf{BMI}$-algebra homomorphisms out of `BMIQuot V` agree if they agree on variables.
-/
theorem hom_ext {A : Type*} [BMIAlgebra A] {f g : BMIHom (BMIQuot V) A}
    (h : ∀ x : V, f (mk (.var x)) = g (mk (.var x))) : f = g := by
  ext q; refine ind (p := fun q ↦ f q = g q) (fun t ↦ ?_) q
  rw [← eval_mk_var t, BMITerm.map_eval, BMITerm.map_eval]; congr 1; exact funext h

/-- Universal property of `BMIQuot V` as the free $\mathbf{BMI}$-algebra on $V$: homomorphisms
`BMIHom (BMIQuot V) A` correspond bijectively to valuations `V → A`. -/
def liftEquiv {V A : Type*} [BMIAlgebra A] : (V → A) ≃ BMIHom (BMIQuot V) A where
  toFun := lift
  invFun φ x := φ (mk (.var x))
  left_inv _ := rfl
  right_inv _ := hom_ext fun _ ↦ rfl

@[simp, grind =]
theorem liftEquiv_apply {A : Type*} [BMIAlgebra A] (val : V → A) : liftEquiv val = lift val := rfl
@[simp, grind =]
theorem liftEquiv_symm_apply {A : Type*} [BMIAlgebra A] (φ : BMIHom (BMIQuot V) A) (x : V) :
    liftEquiv.symm φ x = φ (mk (.var x)) := rfl

end BMIQuot

section BMICompleteness

universe u

/-- Algebraic completeness of weak equivalence on `BMITerm V`: two terms are weakly equivalent if
and only if they evaluate identically in every $\mathbf{BMI}$-algebra in the same universe. -/
theorem BMITerm.weakEq_iff_forall_eval_eq {V : Type u} {s t : BMITerm V} :
    BMITerm.WeakEq s t ↔ ∀ (A : Type u) [BMIAlgebra A] (val : V → A), s.eval val = t.eval val :=
  ⟨fun h _ _ val ↦ BMITerm.eval_eq_of_weakEq val h, fun h ↦ by
    have hq := h (BMIQuot V) (fun x ↦ BMIQuot.mk (.var x))
    rwa [BMIQuot.eval_mk_var, BMIQuot.eval_mk_var, BMIQuot.mk_eq_mk_iff] at hq⟩

end BMICompleteness

/-! ### Syntactic embedding of `BM`-terms into `BMI`-terms -/

namespace BMTerm

variable {V W : Type*}

/-- Canonical syntactic embedding of $\mathbf{BM}$-terms into $\mathbf{BMI}$-terms. -/
def toBMI : BMTerm V → BMITerm V
  | .var x => .var x
  | .bConst => .bConst
  | .mConst => .mConst
  | .app u v => u.toBMI * v.toBMI

@[simp, grind =] theorem toBMI_var (x : V) : (var x).toBMI = .var x := rfl
@[simp, grind =] theorem toBMI_bConst : (bConst : BMTerm V).toBMI = .bConst := rfl
@[simp, grind =] theorem toBMI_mConst : (mConst : BMTerm V).toBMI = .mConst := rfl
@[simp, grind =] theorem toBMI_mul (u v : BMTerm V) : (u * v).toBMI = u.toBMI * v.toBMI := rfl

@[simp, grind =]
theorem size_toBMI (t : BMTerm V) : t.toBMI.size = t.size := by
  induction t with | var _ | bConst | mConst => rfl | app u v ihu ihv => simp [ihu, ihv]

private def ofBMI? : BMITerm V → Option (BMTerm V)
  | .var x => some (.var x)
  | .bConst => some .bConst
  | .mConst => some .mConst
  | .iConst => none
  | .app u v => match ofBMI? u, ofBMI? v with
    | some u', some v' => some (u' * v')
    | _, _ => none

private lemma ofBMI?_mul_eq_some {t₁ t₂ : BMITerm V} {u : BMTerm V}
    (h : ofBMI? (t₁ * t₂) = some u) :
    ∃ u₁ u₂ : BMTerm V, ofBMI? t₁ = some u₁ ∧ ofBMI? t₂ = some u₂ ∧ u = u₁ * u₂ := by
  change (match ofBMI? t₁, ofBMI? t₂ with
    | some u', some v' => some (u' * v') | _, _ => none) = some u at h
  cases h₁ : ofBMI? t₁ with
  | none => rw [h₁] at h; nomatch h
  | some u₁ =>
    cases h₂ : ofBMI? t₂ with
    | none => rw [h₁, h₂] at h; nomatch h
    | some u₂ => rw [h₁, h₂, Option.some.injEq] at h; exact ⟨u₁, u₂, rfl, rfl, h.symm⟩

private lemma ofBMI?_mul {t₁ t₂ : BMITerm V} {u₁ u₂ : BMTerm V}
    (h₁ : ofBMI? t₁ = some u₁) (h₂ : ofBMI? t₂ = some u₂) :
    ofBMI? (t₁ * t₂) = some (u₁ * u₂) := by
  change (match ofBMI? t₁, ofBMI? t₂ with
    | some u', some v' => some (u' * v') | _, _ => none) = some (u₁ * u₂)
  rw [h₁, h₂]

private lemma ofBMI?_toBMI (t : BMTerm V) : ofBMI? t.toBMI = some t := by
  induction t with
  | var _ | bConst | mConst => rfl
  | app u v ihu ihv => exact ofBMI?_mul ihu ihv

/-- Injectivity of the syntactic embedding `BMTerm.toBMI`. -/
theorem toBMI_injective : Function.Injective (@toBMI V) := fun _ _ h ↦ by
  have := congrArg ofBMI? h; rwa [ofBMI?_toBMI, ofBMI?_toBMI, Option.some.injEq] at this

@[simp, grind =]
theorem toBMI_inj {u v : BMTerm V} : u.toBMI = v.toBMI ↔ u = v := toBMI_injective.eq_iff

@[simp, grind =]
theorem toBMI_iterMulLeft (u : BMTerm V) (n : ℕ) (v : BMTerm V) :
    (iterMulLeft u n v).toBMI = iterMulLeft u.toBMI n v.toBMI := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterMulLeft_succ, toBMI_mul, ih, iterMulLeft_succ]

@[simp, grind =]
theorem toBMI_mapVars (f : V → W) (t : BMTerm V) : (t.mapVars f).toBMI = t.toBMI.mapVars f := by
  induction t with | var _ | bConst | mConst => rfl | app u v ihu ihv => simp [ihu, ihv]

@[simp, grind =]
theorem toBMI_castEmpty (t : BMTerm Empty) :
    (t.castEmpty : BMTerm V).toBMI = t.toBMI.castEmpty := by
  rw [castEmpty_def, BMITerm.castEmpty_def, toBMI_mapVars]

@[simp, grind =]
theorem eval_toBMI {A : Type*} [BMIAlgebra A] (val : V → A) (t : BMTerm V) :
    t.toBMI.eval val = t.eval val := by
  induction t with | var _ | bConst | mConst => rfl | app u v ihu ihv => simp [ihu, ihv]

@[simp, grind =]
theorem interp_toBMI (A : Type*) [BMIAlgebra A] (t : BMTerm Empty) :
    t.toBMI.interp A = t.interp A := eval_toBMI Empty.elim t

/-- One-step weak reduction on `BMTerm` embeds into one-step weak reduction on `BMITerm`. -/
theorem WeakStep.toBMI {u v : BMTerm V} (h : WeakStep u v) : BMITerm.WeakStep u.toBMI v.toBMI := by
  induction h with
  | stepB x y z => exact .stepB x.toBMI y.toBMI z.toBMI
  | stepM x => exact .stepM x.toBMI
  | appLeft _ ih => exact .appLeft ih
  | appRight _ ih => exact .appRight ih

private lemma exists_of_weakStep_ofBMI? {t t' : BMITerm V} (hs : BMITerm.WeakStep t t')
    {u : BMTerm V} (hu : ofBMI? t = some u) :
    ∃ v : BMTerm V, ofBMI? t' = some v ∧ WeakStep u v := by
  induction hs generalizing u with
  | stepB x y z =>
    rcases ofBMI?_mul_eq_some hu with ⟨ab, z', hab, hz, rfl⟩
    rcases ofBMI?_mul_eq_some hab with ⟨a, y', ha, hy, rfl⟩
    rcases ofBMI?_mul_eq_some ha with ⟨b', x', hb, hx, rfl⟩
    injection hb with hb; subst hb
    exact ⟨x' * (y' * z'), ofBMI?_mul hx (ofBMI?_mul hy hz), .stepB x' y' z'⟩
  | stepM x =>
    rcases ofBMI?_mul_eq_some hu with ⟨m', x', hm, hx, rfl⟩
    injection hm with hm; subst hm
    exact ⟨x' * x', ofBMI?_mul hx hx, .stepM x'⟩
  | stepI _ =>
    rcases ofBMI?_mul_eq_some hu with ⟨_, _, hi, _, _⟩
    nomatch hi
  | appLeft _ ih =>
    rcases ofBMI?_mul_eq_some hu with ⟨u₁, u₂, h₁, h₂, rfl⟩
    rcases ih h₁ with ⟨v₁, hv₁, hs₁⟩
    exact ⟨v₁ * u₂, ofBMI?_mul hv₁ h₂, .appLeft hs₁⟩
  | appRight _ ih =>
    rcases ofBMI?_mul_eq_some hu with ⟨u₁, u₂, h₁, h₂, rfl⟩
    rcases ih h₂ with ⟨v₂, hv₂, hs₂⟩
    exact ⟨u₁ * v₂, ofBMI?_mul h₁ hv₂, .appRight hs₂⟩

@[simp, grind =]
theorem toBMI_weakStep_iff {u v : BMTerm V} :
    BMITerm.WeakStep u.toBMI v.toBMI ↔ WeakStep u v :=
  ⟨fun h ↦ by
    rcases exists_of_weakStep_ofBMI? h (ofBMI?_toBMI u) with ⟨v', hv', hs⟩
    rw [ofBMI?_toBMI, Option.some.injEq] at hv'
    exact hv' ▸ hs, WeakStep.toBMI⟩

/-- Multi-step weak reduction on `BMTerm` embeds into multi-step weak reduction on `BMITerm`. -/
theorem WeakRed.toBMI {u v : BMTerm V} (h : WeakRed u v) : BMITerm.WeakRed u.toBMI v.toBMI := by
  induction h with | refl => rfl | tail _ hs ih => exact ih.tail hs.toBMI

private lemma exists_of_weakRed_ofBMI? {t t' : BMITerm V} (hr : BMITerm.WeakRed t t')
    {u : BMTerm V} (hu : ofBMI? t = some u) :
    ∃ v : BMTerm V, ofBMI? t' = some v ∧ WeakRed u v := by
  induction hr generalizing u with
  | refl => exact ⟨u, hu, .refl u⟩
  | tail _ hs ih =>
    rcases ih hu with ⟨w, hw, hrw⟩
    rcases exists_of_weakStep_ofBMI? hs hw with ⟨v, hv, hsv⟩
    exact ⟨v, hv, hrw.tail hsv⟩

@[simp, grind =]
theorem toBMI_weakRed_iff {u v : BMTerm V} :
    BMITerm.WeakRed u.toBMI v.toBMI ↔ WeakRed u v :=
  ⟨fun h ↦ by
    rcases exists_of_weakRed_ofBMI? h (ofBMI?_toBMI u) with ⟨v', hv', hr⟩
    rw [ofBMI?_toBMI, Option.some.injEq] at hv'
    exact hv' ▸ hr, WeakRed.toBMI⟩

/-- Weak equivalence on `BMTerm` embeds into weak equivalence on `BMITerm`. -/
theorem WeakEq.toBMI {u v : BMTerm V} (h : WeakEq u v) : BMITerm.WeakEq u.toBMI v.toBMI := by
  induction h with
  | rel _ _ hs => exact .of_weakStep hs.toBMI
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end BMTerm

end CombinatoryLogic
