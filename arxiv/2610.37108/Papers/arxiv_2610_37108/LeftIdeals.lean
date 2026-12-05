module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, "Finite
   $\mathbf{BM}$-algebras and fixed-point combinators", arXiv:2610.37108,
   https://arxiv.org/abs/2610.37108v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.Congruence.Defs
public import Papers.arxiv_2610_37108.Defs

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Idempotent Left Ideals, Extensional Congruence, and the BI-Quotient

This module develops the structural theory of finite $\mathbf{B}$-algebras through their descending
square-filtrations, eventual left-translation images, extensional equivalences, and associated
$\mathbf{BI}$-quotient algebras, together with the concrete three-element witness showing that
finite $\mathbf{BM}$-algebras need neither be idempotent nor associative:

1. **A non-idempotent, non-associative finite $\mathbf{BM}$-algebra**:
   We construct the three-element magma `CombinatoryLogic.ThreeElemBMMagma` on $\{0, 1, 2\}$ via
   `CombinatoryLogic.threeElemBMTable`, equip it with a `BMAlgebra` structure ($B = 0$, $M = 1$),
   classify all of its $\mathbf{B}$-, $\mathbf{M}$-, $\mathbf{I}$-, and $\mathbf{Y}$-elements, and
   establish `CombinatoryLogic.exists_finite_bmAlgebra_not_idempotent_not_assoc`.

2. **Composition operation, left ideals $A_i, A_\infty$, and eventual images $L_a^\infty[A]$**:
   On any $\mathbf{B}$-algebra $A$, we define $a \bullet b := B a b$ (`CombinatoryLogic.compOp`),
   show $L_a \circ L_b = L_{a \bullet b}$ (`CombinatoryLogic.leftTrans_comp_leftTrans`), realize the
   set of left translations $\mathcal{L} = \{L_a \mid a \in A\}$ as a composition subsemigroup
   `CombinatoryLogic.leftTransCompSubsemigroup` of `Function.End A`, and construct the surjective
   multiplicative homomorphism `CombinatoryLogic.leftTransCompHom` from `CombinatoryLogic.CompMagma`
   onto `leftTransCompSubsemigroup`. We then define the descending iterated-square subsets $A_i$
   (`CombinatoryLogic.iterSquareSet`), their intersection $A_\infty$
   (`CombinatoryLogic.limitIdeal`), and the eventual images $L_a^\infty[A]$
   (`CombinatoryLogic.eventualImage`), proving left-ideal invariance of $A_i$ and $A_\infty$,
   idempotence $A_\infty A_\infty = A_\infty$ for finite $\mathbf{B}$-algebras
   (`CombinatoryLogic.limitIdeal_mul_limitIdeal_eq`), bijectivity of $L_a$ on $L_a^\infty[A]$
   (`CombinatoryLogic.bijOn_leftTrans_eventualImage`), and the inclusion
   $\bigcup_{a \in A} L_a^\infty[A] \subseteq A_\infty$
   (`CombinatoryLogic.iUnion_eventualImage_subset_limitIdeal`).

3. **Extensional equivalences $\sim_n$, the $\beta$-map, and congruence on $A_\infty$**:
   We define the extensional equivalence hierarchy $\sim_n$ (`CombinatoryLogic.extEquiv`) and the
   quotient map $\beta : A / {\sim_1} \to A / {\sim_2}$ (`CombinatoryLogic.betaMap`) sending
   $[a]_1 \mapsto [B a]_2$. For finite $\mathbf{B}$-algebras, we prove that all $\sim_n$ ($n \ge 1$)
   coincide (`CombinatoryLogic.extEquiv_iff_one`), that $\beta$ is bijective
   (`CombinatoryLogic.bijective_betaMap`, `CombinatoryLogic.bijective_betaMapOn`), that every
   element of $A$ is $\sim_1$-equivalent to an element of $A_\infty$
   (`CombinatoryLogic.exists_mem_limitIdeal_extEquiv`), and that $\sim_1$ restricts to a magma
   congruence `CombinatoryLogic.limitIdealCon` on `CombinatoryLogic.LimitIdeal`.

4. **The quotient algebra $\mathcal{Q} = A_\infty / {\sim}$**:
   For any finite $\mathbf{B}$-algebra $A$, we construct the quotient magma
   `CombinatoryLogic.LimitQuot` ($\mathcal{Q} = A_\infty / {\sim}$), prove that it possesses both
   $\mathbf{B}$- and $\mathbf{I}$-elements (`CombinatoryLogic.LimitQuot.instBIAlgebra`), show that
   $\beta$ acts as the identity on $\mathcal{Q}$ (`CombinatoryLogic.LimitQuot.betaMap_eq_id` and
   `CombinatoryLogic.bComb_mul_extEquiv_self`), and prove that $\mathbf{M}$-elements descend from
   $A$ to $\mathcal{Q}$ (`CombinatoryLogic.LimitQuot.exists_isMElement` and
   `CombinatoryLogic.LimitQuot.instBMIAlgebra`).

## Main declarations

- `CombinatoryLogic.threeElemBMTable`, `CombinatoryLogic.ThreeElemBMMagma`,
  `CombinatoryLogic.exists_finite_bmAlgebra_not_idempotent_not_assoc`: the three-element
  non-idempotent, non-associative $\mathbf{BM}$-algebra.
- `CombinatoryLogic.compOp`, `CombinatoryLogic.CompMagma`,
  `CombinatoryLogic.leftTransCompSubsemigroup`, `CombinatoryLogic.leftTransCompHom`,
  `CombinatoryLogic.leftTrans_comp_leftTrans`: the composition operation $a \bullet b = B a b$ and
  its homomorphism onto $(\mathcal{L}, \circ)$.
- `CombinatoryLogic.isLeftIdeal`, `CombinatoryLogic.iterSquareSet`, `CombinatoryLogic.limitIdeal`,
  `CombinatoryLogic.isLeftIdeal_iterSquareSet`, `CombinatoryLogic.isLeftIdeal_limitIdeal`,
  `CombinatoryLogic.exists_iterSquareSet_eq_limitIdeal`,
  `CombinatoryLogic.limitIdeal_mul_limitIdeal_eq`: the descending left ideals $A_i$, their limit
  ideal $A_\infty$, and idempotence $A_\infty A_\infty = A_\infty$.
- `CombinatoryLogic.eventualImage`, `CombinatoryLogic.bijOn_leftTrans_eventualImage`,
  `CombinatoryLogic.eventualImage_subset_limitIdeal`,
  `CombinatoryLogic.iUnion_eventualImage_subset_limitIdeal`: eventual images $L_a^\infty[A]$ and
  their inclusion in $A_\infty$.
- `CombinatoryLogic.extEquiv`, `CombinatoryLogic.ExtQuot`, `CombinatoryLogic.betaMap`,
  `CombinatoryLogic.betaMapOn`, `CombinatoryLogic.extEquiv_iff_one`,
  `CombinatoryLogic.bijective_betaMapOn`, `CombinatoryLogic.exists_mem_limitIdeal_extEquiv`,
  `CombinatoryLogic.LimitIdeal`, `CombinatoryLogic.limitIdealCon`: extensional equivalences,
  bijectivity of $\beta$, representation in $A_\infty$, and congruence on $A_\infty$.
- `CombinatoryLogic.LimitQuot`, `CombinatoryLogic.LimitQuot.instBIAlgebra`,
  `CombinatoryLogic.LimitQuot.instSemigroup`, `CombinatoryLogic.LimitQuot.betaMap_eq_id`,
  `CombinatoryLogic.bComb_mul_extEquiv_self`, `CombinatoryLogic.LimitQuot.exists_isMElement`,
  `CombinatoryLogic.LimitQuot.instBMIAlgebra`: the $\mathbf{BI}$-algebra structure on
  $\mathcal{Q} = A_\infty / {\sim}$, triviality of $\beta$ on $\mathcal{Q}$, and descent of
  $\mathbf{M}$-elements.

## Source correspondence

Corresponds to `main.tex` (lines 538–849):

- Section 4 preamble (`\label{sec:finite-bm-algebras}`, lines 543–570):
  `CombinatoryLogic.threeElemBMTable`,
  `CombinatoryLogic.ThreeElemBMMagma`,
  `CombinatoryLogic.exists_finite_bmAlgebra_not_idempotent_not_assoc`.
- Section 4.1, Left ideals $A_\infty$ of $\mathbf{B}$-algebras
  (`\label{lem:composition-homomorphism}`, lines 575–706):
  `CombinatoryLogic.compOp`, `CombinatoryLogic.CompMagma`,
  `CombinatoryLogic.leftTransCompSubsemigroup`, `CombinatoryLogic.leftTransCompHom`,
  `CombinatoryLogic.leftTrans_comp_leftTrans`, `CombinatoryLogic.iterSquareSet`,
  `CombinatoryLogic.limitIdeal`, `CombinatoryLogic.isLeftIdeal_iterSquareSet`,
  `CombinatoryLogic.iterSquareSet_succ_subset`, `CombinatoryLogic.isLeftIdeal_limitIdeal`,
  `CombinatoryLogic.limitIdeal_mul_limitIdeal_eq`, `CombinatoryLogic.eventualImage`,
  `CombinatoryLogic.range_iterate_leftTrans_succ_subset`,
  `CombinatoryLogic.exists_range_iterate_leftTrans_eq_eventualImage`,
  `CombinatoryLogic.bijOn_leftTrans_eventualImage`,
  `CombinatoryLogic.eventualImage_subset_limitIdeal`,
  `CombinatoryLogic.iUnion_eventualImage_subset_limitIdeal`.
- Section 4.2, Extensional equivalence (`\label{lem:extensional-equivalences-and-beta}`, lines
  708–800): `CombinatoryLogic.extEquiv`,
  `CombinatoryLogic.ExtQuot`, `CombinatoryLogic.betaMap`, `CombinatoryLogic.betaMapOn`,
  `CombinatoryLogic.extEquiv_iff_one`, `CombinatoryLogic.bijective_betaMap`,
  `CombinatoryLogic.bijective_betaMapOn`, `CombinatoryLogic.exists_mem_limitIdeal_extEquiv`,
  `CombinatoryLogic.LimitIdeal`, `CombinatoryLogic.limitIdealCon`.
- Section 4.3, Quotient algebra $A_\infty / {\sim}$ (`\label{thm:Q-is-BI-algebra}`, lines
  802–848): `CombinatoryLogic.LimitQuot`, `CombinatoryLogic.LimitQuot.instBIAlgebra`,
  `CombinatoryLogic.LimitQuot.exists_isBElement`, `CombinatoryLogic.LimitQuot.exists_isIElement`,
  `CombinatoryLogic.LimitQuot.betaMap_eq_id`, `CombinatoryLogic.bComb_mul_extEquiv_self`,
  `CombinatoryLogic.LimitQuot.exists_isMElement`, `CombinatoryLogic.LimitQuot.instBMIAlgebra`.

## Formalization Notes

None.
-/

@[expose] public section

namespace CombinatoryLogic

/-! ### A three-element non-idempotent, non-associative finite `BM`-algebra -/

/-- Multiplication table on `Fin 3` for the three-element $\mathbf{BM}$-algebra $A_3 = \{0, 1, 2\}$:
$0 \ast y = 0$ for all $y$, whereas for $x \in \{1, 2\}$, $x \ast 0 = 0$, $x \ast 1 = 0$, and
$x \ast 2 = 1$. -/
def threeElemBMTable (x y : Fin 3) : Fin 3 :=
  if x = 0 then 0 else if y = 2 then 1 else 0

/-- Definitional unfolding of `threeElemBMTable`. -/
theorem threeElemBMTable_def (x y : Fin 3) :
    threeElemBMTable x y = if x = 0 then 0 else if y = 2 then 1 else 0 := rfl

/-- Carrier of the three-element $\mathbf{BM}$-algebra $A_3 = \{0, 1, 2\}$ that is neither
idempotent nor associative. -/
@[ext]
structure ThreeElemBMMagma where
  /-- Underlying index in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

namespace ThreeElemBMMagma

/-- Element $0 \in A_3$, serving as the unique $\mathbf{B}$-element and $\mathbf{Y}$-element. -/
def e0 : ThreeElemBMMagma := ⟨0⟩

/-- Element $1 \in A_3$, serving as the distinguished $\mathbf{M}$-element. -/
def e1 : ThreeElemBMMagma := ⟨1⟩

/-- Element $2 \in A_3$, a second $\mathbf{M}$-element witnessing non-idempotence and
non-associativity. -/
def e2 : ThreeElemBMMagma := ⟨2⟩

@[simp, grind =] theorem val_e0 : e0.val = 0 := rfl
@[simp, grind =] theorem val_e1 : e1.val = 1 := rfl
@[simp, grind =] theorem val_e2 : e2.val = 2 := rfl

/-- Canonical bijection between `ThreeElemBMMagma` and `Fin 3`. -/
def equivFin3 : ThreeElemBMMagma ≃ Fin 3 where
  toFun := ThreeElemBMMagma.val
  invFun := ThreeElemBMMagma.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivFin3_apply (x : ThreeElemBMMagma) : equivFin3 x = x.val := rfl
@[simp, grind =] theorem equivFin3_symm_apply (i : Fin 3) : equivFin3.symm i = ⟨i⟩ := rfl

/-- `ThreeElemBMMagma` is finite (of cardinality $3$). -/
instance instFinite : Finite ThreeElemBMMagma := Finite.of_equiv (Fin 3) equivFin3.symm

/-- Binary magma multiplication on `ThreeElemBMMagma` induced by `threeElemBMTable`. -/
instance instMul : Mul ThreeElemBMMagma where
  mul x y := ⟨threeElemBMTable x.val y.val⟩

@[simp, grind =]
theorem val_mul (x y : ThreeElemBMMagma) : (x * y).val = threeElemBMTable x.val y.val := rfl

/-- $\mathbf{B}$-algebra structure on `ThreeElemBMMagma` with $B = 0$. -/
instance instBAlgebra : BAlgebra ThreeElemBMMagma where
  bComb := e0
  mul_bComb x y z := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    ext
    revert x y z
    decide

/-- $\mathbf{BM}$-algebra structure on `ThreeElemBMMagma` with $B = 0$ and $M = 1$. -/
instance instBMAlgebra : BMAlgebra ThreeElemBMMagma where
  mComb := e1
  mul_mComb x := by
    rcases x with ⟨x⟩
    ext
    revert x
    decide

@[simp, grind =] theorem bComb_eq_e0 : (bComb : ThreeElemBMMagma) = e0 := rfl
@[simp, grind =] theorem mComb_eq_e1 : (mComb : ThreeElemBMMagma) = e1 := rfl

/-- In `ThreeElemBMMagma`, $0$ is the unique $\mathbf{B}$-element. -/
theorem isBElement_iff_eq_e0 {x : ThreeElemBMMagma} : IsBElement x ↔ x = e0 := by
  constructor
  · intro hx
    have h2 := congrArg ThreeElemBMMagma.val (hx e2 e2 e2)
    clear hx
    rcases x with ⟨x⟩
    apply ThreeElemBMMagma.ext
    change x = 0
    revert x h2
    decide
  · rintro rfl
    exact isBElement_bComb

/-- In `ThreeElemBMMagma`, the $\mathbf{M}$-elements are precisely $1$ and $2$. -/
theorem isMElement_iff_eq_e1_or_e2 {x : ThreeElemBMMagma} :
    IsMElement x ↔ x = e1 ∨ x = e2 := by
  constructor
  · intro hx
    have h2 := congrArg ThreeElemBMMagma.val (hx e2)
    clear hx
    rcases x with ⟨x⟩
    change (⟨x⟩ : ThreeElemBMMagma) = ⟨1⟩ ∨ (⟨x⟩ : ThreeElemBMMagma) = ⟨2⟩
    simp only [ThreeElemBMMagma.mk.injEq]
    revert x h2
    decide
  · rintro (rfl | rfl)
    · exact isMElement_mComb
    · rw [isMElement_iff]
      rintro ⟨y⟩
      ext
      revert y
      decide

/-- `ThreeElemBMMagma` contains no $\mathbf{I}$-element. -/
theorem not_isIElement (x : ThreeElemBMMagma) : ¬ IsIElement x := by
  rw [isIElement_iff]
  intro hx
  have h2 := congrArg ThreeElemBMMagma.val (hx e2)
  clear hx
  rcases x with ⟨x⟩
  revert x h2
  decide

/-- In `ThreeElemBMMagma`, $0$ is the unique $\mathbf{Y}$-element. -/
theorem isYElement_iff_eq_e0 {x : ThreeElemBMMagma} : IsYElement x ↔ x = e0 := by
  constructor
  · intro hx
    have h2 := congrArg ThreeElemBMMagma.val (hx e2)
    clear hx
    rcases x with ⟨x⟩
    apply ThreeElemBMMagma.ext
    change x = 0
    revert x h2
    decide
  · rintro rfl
    rw [isYElement_iff]
    rintro ⟨y⟩
    ext
    revert y
    decide

@[simp, grind =] theorem e2_mul_e2 : e2 * e2 = e1 := rfl
@[simp, grind =] theorem e1_mul_e2 : e1 * e2 = e1 := rfl
@[simp, grind =] theorem e2_mul_e1 : e2 * e1 = e0 := rfl

/-- Left-associated triple product $(2 \ast 2) \ast 2 = 1$ in `ThreeElemBMMagma`. -/
theorem e2_mul_e2_mul_e2 : e2 * e2 * e2 = e1 := rfl

/-- Right-associated triple product $2 \ast (2 \ast 2) = 0$ in `ThreeElemBMMagma`. -/
theorem e2_mul_paren_e2_mul_e2 : e2 * (e2 * e2) = e0 := rfl

/-- Element $2 \in A_3$ is not idempotent: $2 \ast 2 = 1 \ne 2$. -/
theorem e2_mul_e2_ne_e2 : e2 * e2 ≠ e2 := by decide

/-- Multiplication on $A_3$ is not associative:
$(2 \ast 2) \ast 2 = 1 \ne 0 = 2 \ast (2 \ast 2)$. -/
theorem not_mul_assoc_e2 : e2 * e2 * e2 ≠ e2 * (e2 * e2) := by decide

end ThreeElemBMMagma

/-- There exists a finite $\mathbf{BM}$-algebra that is neither idempotent nor associative. -/
theorem exists_finite_bmAlgebra_not_idempotent_not_assoc :
    ∃ (A : Type) (_ : BMAlgebra A), Finite A ∧
      (∃ x : A, x * x ≠ x) ∧ (∃ x y z : A, x * y * z ≠ x * (y * z)) :=
  ⟨ThreeElemBMMagma, inferInstance, inferInstance,
    ⟨ThreeElemBMMagma.e2, ThreeElemBMMagma.e2_mul_e2_ne_e2⟩,
    ⟨ThreeElemBMMagma.e2, ThreeElemBMMagma.e2, ThreeElemBMMagma.e2,
      ThreeElemBMMagma.not_mul_assoc_e2⟩⟩

/-! ### Section 4.1: Composition operation, left ideals $A_i, A_\infty$, and eventual images -/

section CompOp

variable {A : Type*} [BAlgebra A]

/-- The derived composition operation $a \bullet b := (B a) b$ on a $\mathbf{B}$-algebra. -/
def compOp (a b : A) : A := bComb * a * b

/-- Definitional unfolding of `compOp`. -/
theorem compOp_def (a b : A) : compOp a b = bComb * a * b := rfl

@[simp, grind =]
theorem compOp_mul (a b x : A) : compOp a b * x = a * (b * x) := bComb_mul_mul_mul a b x

/-- Composition of left translations in a $\mathbf{B}$-algebra satisfies
$L_a \circ L_b = L_{a \bullet b}$. -/
@[simp, grind =]
theorem leftTrans_comp_leftTrans (a b : A) :
    leftTrans a ∘ leftTrans b = leftTrans (compOp a b) := by
  funext x
  simp

/-- Right-associated $k+1$-fold $\bullet$-power of an element $a$ in a $\mathbf{B}$-algebra:
`iterComp a 0 = a` and `iterComp a (k + 1) = compOp a (iterComp a k)`. -/
def iterComp (a : A) : ℕ → A
  | 0 => a
  | k + 1 => compOp a (iterComp a k)

@[simp, grind =] theorem iterComp_zero (a : A) : iterComp a 0 = a := rfl
@[simp, grind =]
theorem iterComp_succ (a : A) (k : ℕ) : iterComp a (k + 1) = compOp a (iterComp a k) := rfl

/-- Left translation by `iterComp a k` equals the $(k + 1)$-fold iterate $(L_a)^{k+1}$. -/
theorem leftTrans_iterComp (a : A) (k : ℕ) :
    leftTrans (iterComp a k) = (leftTrans a)^[k + 1] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterComp_succ, ← leftTrans_comp_leftTrans, ih, ← Function.iterate_succ']

/-- Iterated $\bullet$-squaring sequence $a_0 = a$, $a_{i+1} = a_i \bullet a_i = B a_i a_i$ in a
$\mathbf{B}$-algebra. -/
def iterCompSq (a : A) : ℕ → A
  | 0 => a
  | i + 1 => compOp (iterCompSq a i) (iterCompSq a i)

@[simp, grind =] theorem iterCompSq_zero (a : A) : iterCompSq a 0 = a := rfl
@[simp, grind =]
theorem iterCompSq_succ (a : A) (i : ℕ) :
    iterCompSq a (i + 1) = compOp (iterCompSq a i) (iterCompSq a i) := rfl

/-- Repeated $\bullet$-squaring satisfies $L_{a_i} = (L_a)^{2^i}$. -/
theorem leftTrans_iterCompSq (a : A) (i : ℕ) :
    leftTrans (iterCompSq a i) = (leftTrans a)^[2 ^ i] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hpow : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [Nat.pow_succ, Nat.mul_two]
    rw [iterCompSq_succ, ← leftTrans_comp_leftTrans, ih, ← Function.iterate_add, hpow]

end CompOp

/-- Type wrapper equipping a $\mathbf{B}$-algebra $A$ with the derived binary operation
$a \bullet b = B a b$ (`compOp`) as its multiplication `(· * ·)`. -/
@[ext]
structure CompMagma (A : Type*) where
  /-- Wrap an element of $A$ into `CompMagma A`. -/
  of ::
  /-- Underlying element of $A$. -/
  toOrig : A

namespace CompMagma

/-- Canonical equivalence between $A$ and `CompMagma A`. -/
def equiv (A : Type*) : A ≃ CompMagma A where
  toFun := of
  invFun := toOrig
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equiv_apply {A : Type*} (a : A) : equiv A a = of a := rfl
@[simp, grind =] theorem equiv_symm_apply {A : Type*} (x : CompMagma A) :
    (equiv A).symm x = x.toOrig := rfl

/-- `CompMagma A` is finite whenever $A$ is finite. -/
instance instFinite {A : Type*} [Finite A] : Finite (CompMagma A) :=
  Finite.of_equiv A (equiv A)

/-- Multiplication on `CompMagma A` is `compOp` ($a \bullet b = B a b$). -/
instance instMul {A : Type*} [BAlgebra A] : Mul (CompMagma A) where
  mul x y := of (compOp x.toOrig y.toOrig)

@[simp, grind =]
theorem of_mul {A : Type*} [BAlgebra A] (a b : A) : of a * of b = of (compOp a b) := rfl

@[simp, grind =]
theorem toOrig_mul {A : Type*} [BAlgebra A] (x y : CompMagma A) :
    (x * y).toOrig = compOp x.toOrig y.toOrig := rfl

end CompMagma

section LeftTransSemigroup

variable (A : Type*) [BAlgebra A]

/-- The set of left translations $\mathcal{L} := \{L_a \mid a \in A\}$ on a $\mathbf{B}$-algebra
$A$, bundled as a composition subsemigroup of `Function.End A` ($(A^A, \circ)$). -/
def leftTransCompSubsemigroup : Subsemigroup (Function.End A) where
  carrier := Set.range (leftTrans (A := A))
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨compOp a b, (leftTrans_comp_leftTrans a b).symm⟩

@[simp, grind =]
theorem mem_leftTransCompSubsemigroup_iff {f : Function.End A} :
    f ∈ leftTransCompSubsemigroup A ↔ ∃ a : A, leftTrans a = f := Iff.rfl

/-- The assignment $a \mapsto L_a$ as a multiplicative homomorphism from $(A, \bullet)$
(`CompMagma A`) onto the composition semigroup $(\mathcal{L}, \circ)$
(`leftTransCompSubsemigroup A`). -/
def leftTransCompHom : CompMagma A →ₙ* leftTransCompSubsemigroup A where
  toFun x := ⟨leftTrans x.toOrig, x.toOrig, rfl⟩
  map_mul' x y := Subtype.ext (leftTrans_comp_leftTrans x.toOrig y.toOrig).symm

@[simp, grind =]
theorem val_leftTransCompHom_apply (x : CompMagma A) :
    (leftTransCompHom A x).1 = leftTrans x.toOrig := rfl

/-- The homomorphism $a \mapsto L_a$ from $(A, \bullet)$ to $(\mathcal{L}, \circ)$ is surjective. -/
theorem surjective_leftTransCompHom : Function.Surjective (leftTransCompHom A) := by
  rintro ⟨_, a, rfl⟩
  exact ⟨CompMagma.of a, rfl⟩

end LeftTransSemigroup

/-! #### Descending square chain $A_i$, limit ideal $A_\infty$, and eventual images -/

private lemma exists_eq_iInter_of_antitone {α : Type*} [Finite α] {S : ℕ → Set α}
    (hS : Antitone S) : ∃ N : ℕ, ∀ i ≥ N, S i = ⋂ k : ℕ, S k := by
  classical
  cases nonempty_fintype α
  let c : ℕ → ℕ := fun i ↦ (S i).toFinset.card
  obtain ⟨_, ⟨N, rfl⟩, hmin⟩ := Nat.lt_wfRel.wf.has_min (Set.range c) ⟨c 0, 0, rfl⟩
  have hstab : ∀ i ≥ N, S i = S N := by
    intro i hi
    have hsub : (S i).toFinset ⊆ (S N).toFinset := Set.toFinset_subset_toFinset.mpr (hS hi)
    have hle : c N ≤ c i := not_lt.mp fun hlt ↦ hmin (c i) ⟨i, rfl⟩ hlt
    exact Set.toFinset_inj.mp (Finset.eq_of_subset_of_card_le hsub hle)
  refine ⟨N, fun i hi ↦ Set.Subset.antisymm ?_ (Set.iInter_subset S i)⟩
  rw [hstab i hi]
  refine Set.subset_iInter fun k ↦ ?_
  rcases le_total k N with hkN | hNk
  · exact hS hkN
  · rw [hstab k hNk]

/-- The $i$-th iterated square subset $A_i \subseteq A$ of a magma, defined recursively by
$A_0 = A$ and $A_{i+1} = A_i A_i$. -/
def iterSquareSet (A : Type*) [Mul A] : ℕ → Set A
  | 0 => Set.univ
  | i + 1 => {z | ∃ x ∈ iterSquareSet A i, ∃ y ∈ iterSquareSet A i, z = x * y}

@[simp, grind =]
theorem iterSquareSet_zero (A : Type*) [Mul A] : iterSquareSet A 0 = Set.univ := rfl

/-- Recursive unfolding of `iterSquareSet` at `i + 1`. -/
theorem iterSquareSet_succ (A : Type*) [Mul A] (i : ℕ) :
    iterSquareSet A (i + 1) = {z | ∃ x ∈ iterSquareSet A i, ∃ y ∈ iterSquareSet A i, z = x * y} :=
  rfl

/-- The intersection $A_\infty := \bigcap_{i \in \mathbb{N}} A_i$ of all iterated square subsets
of a magma $A$. -/
def limitIdeal (A : Type*) [Mul A] : Set A := ⋂ i : ℕ, iterSquareSet A i

/-- Definitional unfolding of `limitIdeal`. -/
theorem limitIdeal_def (A : Type*) [Mul A] : limitIdeal A = ⋂ i : ℕ, iterSquareSet A i := rfl

section MagmaIdeals

variable {A : Type*} [Mul A]

/-- A subset $S \subseteq A$ of a magma is a left ideal if $A S \subseteq S$, i.e. $a \ast x \in S$
for all $a \in A$ and $x \in S$. -/
def isLeftIdeal (S : Set A) : Prop := ∀ a : A, ∀ x ∈ S, a * x ∈ S

/-- Definitional unfolding of `isLeftIdeal`. -/
theorem isLeftIdeal_def (S : Set A) : isLeftIdeal S = ∀ a : A, ∀ x ∈ S, a * x ∈ S := rfl

@[simp, grind =]
theorem isLeftIdeal_iff {S : Set A} : isLeftIdeal S ↔ ∀ a : A, ∀ x ∈ S, a * x ∈ S := Iff.rfl

/-- Every element belongs to the $0$-th iterated square subset $A_0 = A$. -/
theorem mem_iterSquareSet_zero (x : A) : x ∈ iterSquareSet A 0 := trivial

@[simp, grind =]
theorem mem_iterSquareSet_succ_iff {i : ℕ} {z : A} :
    z ∈ iterSquareSet A (i + 1) ↔
      ∃ x ∈ iterSquareSet A i, ∃ y ∈ iterSquareSet A i, z = x * y := Iff.rfl

/-- If $x, y \in A_i$, then $x \ast y \in A_{i+1}$. -/
theorem mul_mem_iterSquareSet_succ {i : ℕ} {x y : A} (hx : x ∈ iterSquareSet A i)
    (hy : y ∈ iterSquareSet A i) : x * y ∈ iterSquareSet A (i + 1) :=
  ⟨x, hx, y, hy, rfl⟩

/-- Every iterated square subset $A_i$ of a nonempty magma is nonempty. -/
theorem iterSquareSet_nonempty [Nonempty A] (i : ℕ) : (iterSquareSet A i).Nonempty := by
  induction i with
  | zero => exact Set.univ_nonempty
  | succ i ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨x * x, mul_mem_iterSquareSet_succ hx hx⟩

@[simp, grind =]
theorem mem_limitIdeal_iff {x : A} : x ∈ limitIdeal A ↔ ∀ i : ℕ, x ∈ iterSquareSet A i :=
  Set.mem_iInter

/-- The eventual image $L_a^\infty[A] := \bigcap_{i \in \mathbb{N}} L_a^i[A]$ of the left
translation $L_a$ on a magma $A$. -/
def eventualImage (a : A) : Set A := ⋂ i : ℕ, Set.range ((leftTrans a)^[i])

/-- Definitional unfolding of `eventualImage`. -/
theorem eventualImage_def (a : A) : eventualImage a = ⋂ i : ℕ, Set.range ((leftTrans a)^[i]) := rfl

@[simp, grind =]
theorem mem_eventualImage_iff {a x : A} :
    x ∈ eventualImage a ↔ ∀ i : ℕ, x ∈ Set.range ((leftTrans a)^[i]) := Set.mem_iInter

/-- Characterization of membership in $L_a^\infty[A]$ via `iterMulLeft`. -/
theorem mem_eventualImage_iff_iterMulLeft {a x : A} :
    x ∈ eventualImage a ↔ ∀ i : ℕ, ∃ y : A, iterMulLeft a i y = x := by
  simp_rw [mem_eventualImage_iff, Set.mem_range, leftTrans_iterate_apply]

/-- Every fixed point of $L_a$ ($a \ast x = x$) belongs to the eventual image $L_a^\infty[A]$. -/
theorem mem_eventualImage_of_fixed {a x : A} (hx : a * x = x) : x ∈ eventualImage a := by
  rw [mem_eventualImage_iff_iterMulLeft]
  intro i
  refine ⟨x, ?_⟩
  induction i with
  | zero => rfl
  | succ i ih => rw [iterMulLeft_succ, ih, hx]

/-- For every element $a$ of a magma $A$ and $i \in \mathbb{N}$,
$L_a^{i+1}[A] \subseteq L_a^i[A]$. -/
theorem range_iterate_leftTrans_succ_subset (a : A) (i : ℕ) :
    Set.range ((leftTrans a)^[i + 1]) ⊆ Set.range ((leftTrans a)^[i]) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨leftTrans a x, Function.iterate_succ_apply (leftTrans a) i x⟩

/-- The sequence $i \mapsto L_a^i[A]$ is antitone with respect to inclusion. -/
theorem range_iterate_leftTrans_antitone (a : A) :
    Antitone (fun i : ℕ ↦ Set.range ((leftTrans a)^[i])) :=
  antitone_nat_of_succ_le (range_iterate_leftTrans_succ_subset a)

/-- In a finite magma $A$, the descending sequence $L_a^i[A]$ stabilizes at $L_a^\infty[A]$ for
all sufficiently large $i \in \mathbb{N}$. -/
theorem exists_range_iterate_leftTrans_eq_eventualImage [Finite A] (a : A) :
    ∃ N : ℕ, ∀ i ≥ N, Set.range ((leftTrans a)^[i]) = eventualImage a :=
  exists_eq_iInter_of_antitone (range_iterate_leftTrans_antitone a)

/-- In a finite magma $A$, $L_a[L_a^\infty[A]] = L_a^\infty[A]$. -/
theorem image_leftTrans_eventualImage [Finite A] (a : A) :
    leftTrans a '' eventualImage a = eventualImage a := by
  obtain ⟨N, hN⟩ := exists_range_iterate_leftTrans_eq_eventualImage a
  calc
    leftTrans a '' eventualImage a = leftTrans a '' Set.range ((leftTrans a)^[N]) := by
      rw [hN N le_rfl]
    _ = Set.range (leftTrans a ∘ (leftTrans a)^[N]) := (Set.range_comp _ _).symm
    _ = Set.range ((leftTrans a)^[N + 1]) := by rw [Function.iterate_succ']
    _ = eventualImage a := hN (N + 1) (Nat.le_succ N)

/-- In a finite magma $A$, the restriction of $L_a$ to its eventual image $L_a^\infty[A]$ is a
bijection $L_a^\infty[A] \to L_a^\infty[A]$. -/
theorem bijOn_leftTrans_eventualImage [Finite A] (a : A) :
    Set.BijOn (leftTrans a) (eventualImage a) (eventualImage a) := by
  have himg := image_leftTrans_eventualImage a
  have hmaps : Set.MapsTo (leftTrans a) (eventualImage a) (eventualImage a) :=
    Set.mapsTo_iff_image_subset.mpr himg.le
  have hsurj : Set.SurjOn (leftTrans a) (eventualImage a) (eventualImage a) := himg.ge
  let g : eventualImage a → eventualImage a := fun x ↦ ⟨leftTrans a x.1, hmaps x.2⟩
  have hg_surj : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := hsurj hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have hg_inj : Function.Injective g := Finite.injective_iff_surjective.mpr hg_surj
  refine ⟨hmaps, ?_, hsurj⟩
  intro x hx y hy hxy
  have hgxy : g ⟨x, hx⟩ = g ⟨y, hy⟩ := Subtype.ext hxy
  exact congrArg Subtype.val (hg_inj hgxy)

/-- In a finite magma $A$, every iterate $(L_a)^k$ restricts to a bijection on $L_a^\infty[A]$. -/
theorem bijOn_iterate_leftTrans_eventualImage [Finite A] (a : A) (k : ℕ) :
    Set.BijOn ((leftTrans a)^[k]) (eventualImage a) (eventualImage a) := by
  induction k with
  | zero => exact Set.bijOn_id (eventualImage a)
  | succ k ih =>
    rw [Function.iterate_succ']
    exact (bijOn_leftTrans_eventualImage a).comp ih

/-- In a finite nonempty magma $A$, every eventual image $L_a^\infty[A]$ is nonempty. -/
theorem eventualImage_nonempty [Nonempty A] [Finite A] (a : A) :
    (eventualImage a).Nonempty := by
  obtain ⟨N, hN⟩ := exists_range_iterate_leftTrans_eq_eventualImage a
  rw [← hN N le_rfl]
  exact Set.range_nonempty _

end MagmaIdeals

section BAlgebraIdeals

variable {A : Type*} [BAlgebra A]

/-- In a $\mathbf{B}$-algebra $A$, every iterated square subset $A_i$ is a left ideal of $A$. -/
theorem isLeftIdeal_iterSquareSet (i : ℕ) : isLeftIdeal (iterSquareSet A i) := by
  induction i with
  | zero =>
    intro _ _ _
    exact mem_iterSquareSet_zero _
  | succ i ih =>
    intro a x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_iterSquareSet_succ_iff.mp hx
    rw [← bComb_mul_mul_mul]
    exact mul_mem_iterSquareSet_succ (ih (bComb * a) y hy) hz

/-- In a $\mathbf{B}$-algebra $A$, $A_{i+1} \subseteq A_i$ for every $i \in \mathbb{N}$. -/
theorem iterSquareSet_succ_subset (i : ℕ) : iterSquareSet A (i + 1) ⊆ iterSquareSet A i := by
  intro z hz
  obtain ⟨x, _, y, hy, rfl⟩ := mem_iterSquareSet_succ_iff.mp hz
  exact isLeftIdeal_iterSquareSet i x y hy

/-- In a $\mathbf{B}$-algebra $A$, the sequence $i \mapsto A_i$ is antitone. -/
theorem iterSquareSet_antitone : Antitone (iterSquareSet A) :=
  antitone_nat_of_succ_le iterSquareSet_succ_subset

/-- In a $\mathbf{B}$-algebra $A$, $A_\infty$ is a left ideal of $A$. -/
theorem isLeftIdeal_limitIdeal : isLeftIdeal (limitIdeal A) := by
  intro a x hx
  rw [mem_limitIdeal_iff] at hx ⊢
  exact fun i ↦ isLeftIdeal_iterSquareSet i a x (hx i)

/-- The subset $A_\infty$ of a $\mathbf{B}$-algebra is closed under multiplication. -/
theorem mul_mem_limitIdeal {x y : A} (_ : x ∈ limitIdeal A) (hy : y ∈ limitIdeal A) :
    x * y ∈ limitIdeal A :=
  isLeftIdeal_limitIdeal x y hy

/-- For any $a \in A$ and $i \in \mathbb{N}$, the $i$-th $\bullet$-square `iterCompSq a i` lies in
$A_i$. -/
theorem iterCompSq_mem_iterSquareSet (a : A) (i : ℕ) : iterCompSq a i ∈ iterSquareSet A i := by
  induction i with
  | zero => exact mem_iterSquareSet_zero a
  | succ i ih =>
    rw [iterCompSq_succ, compOp_def]
    exact mul_mem_iterSquareSet_succ (isLeftIdeal_iterSquareSet i bComb _ ih) ih

/-- In a finite $\mathbf{B}$-algebra $A$, the descending sequence $(A_i)_{i \in \mathbb{N}}$
stabilizes at $A_\infty$. -/
theorem exists_iterSquareSet_eq_limitIdeal [Finite A] :
    ∃ N : ℕ, ∀ i ≥ N, iterSquareSet A i = limitIdeal A :=
  exists_eq_iInter_of_antitone iterSquareSet_antitone

/-- In a finite $\mathbf{B}$-algebra $A$, the left ideal $A_\infty$ is idempotent as a submagma:
$A_\infty A_\infty = A_\infty$. -/
theorem limitIdeal_mul_limitIdeal_eq [Finite A] :
    {z : A | ∃ x ∈ limitIdeal A, ∃ y ∈ limitIdeal A, z = x * y} = limitIdeal A := by
  obtain ⟨N, hN⟩ := exists_iterSquareSet_eq_limitIdeal (A := A)
  calc
    {z : A | ∃ x ∈ limitIdeal A, ∃ y ∈ limitIdeal A, z = x * y} =
        {z : A | ∃ x ∈ iterSquareSet A N, ∃ y ∈ iterSquareSet A N, z = x * y} := by
      simp_rw [hN N le_rfl]
    _ = iterSquareSet A (N + 1) := (iterSquareSet_succ A N).symm
    _ = limitIdeal A := hN (N + 1) (Nat.le_succ N)

/-- Elementwise form of $A_\infty A_\infty = A_\infty$ in a finite $\mathbf{B}$-algebra. -/
theorem mem_limitIdeal_iff_exists_mul [Finite A] {z : A} :
    z ∈ limitIdeal A ↔ ∃ x ∈ limitIdeal A, ∃ y ∈ limitIdeal A, z = x * y := by
  conv_lhs => rw [← limitIdeal_mul_limitIdeal_eq]
  rfl

/-- In a finite $\mathbf{B}$-algebra $A$, the limit ideal $A_\infty$ is nonempty. -/
theorem limitIdeal_nonempty [Finite A] : (limitIdeal A).Nonempty := by
  obtain ⟨N, hN⟩ := exists_iterSquareSet_eq_limitIdeal (A := A)
  rw [← hN N le_rfl]
  exact iterSquareSet_nonempty N

/-- In a finite $\mathbf{B}$-algebra $A$, every eventual image $L_a^\infty[A]$ is contained in
$A_\infty$. -/
theorem eventualImage_subset_limitIdeal [Finite A] (a : A) :
    eventualImage a ⊆ limitIdeal A := by
  have hsub : ∀ i : ℕ, eventualImage a ⊆ iterSquareSet A i := by
    intro i
    induction i with
    | zero => exact Set.subset_univ _
    | succ i ih =>
      intro y hy
      have hbij := bijOn_iterate_leftTrans_eventualImage a (2 ^ i)
      rw [← leftTrans_iterCompSq a i] at hbij
      obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
      exact mul_mem_iterSquareSet_succ (iterCompSq_mem_iterSquareSet a i) (ih hx)
  exact Set.subset_iInter hsub

/-- In a finite $\mathbf{B}$-algebra $A$, $\bigcup_{a \in A} L_a^\infty[A] \subseteq A_\infty$. -/
theorem iUnion_eventualImage_subset_limitIdeal [Finite A] :
    (⋃ a : A, eventualImage a) ⊆ limitIdeal A :=
  Set.iUnion_subset eventualImage_subset_limitIdeal

end BAlgebraIdeals

/-! ### Section 4.2: Extensional equivalences $\sim_n$, $\beta$, and congruence on $A_\infty$ -/

section ExtEquivMagma

variable {A : Type*} [Mul A]

/-- The $n$-th extensional equivalence relation $\sim_n$ on a magma $A$ relative to $A_\infty$,
defined recursively by $a \sim_0 b \iff a = b$ and
$a \sim_{n+1} b \iff \forall x \in A_\infty,\; a x \sim_n b x$. -/
def extEquiv : ℕ → A → A → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∀ x ∈ limitIdeal A, extEquiv n (a * x) (b * x)

@[simp, grind =] theorem extEquiv_zero {a b : A} : extEquiv 0 a b ↔ a = b := Iff.rfl

@[simp, grind =]
theorem extEquiv_succ {n : ℕ} {a b : A} :
    extEquiv (n + 1) a b ↔ ∀ x ∈ limitIdeal A, extEquiv n (a * x) (b * x) := Iff.rfl

/-- Explicit unfolding of $a \sim_1 b$: $a \ast x = b \ast x$ for all $x \in A_\infty$. -/
theorem extEquiv_one_iff {a b : A} :
    extEquiv 1 a b ↔ ∀ x ∈ limitIdeal A, a * x = b * x := Iff.rfl

/-- Explicit unfolding of $a \sim_2 b$: $a \ast x \ast y = b \ast x \ast y$ for all
$x, y \in A_\infty$. -/
theorem extEquiv_two_iff {a b : A} :
    extEquiv 2 a b ↔ ∀ x ∈ limitIdeal A, ∀ y ∈ limitIdeal A, a * x * y = b * x * y := Iff.rfl

/-- Characterization of $a \sim_n b$ via $n$-fold left-associated application of lists of elements
from $A_\infty$: $a x_1 \cdots x_n = b x_1 \cdots x_n$. -/
theorem extEquiv_iff_foldl (n : ℕ) (a b : A) :
    extEquiv n a b ↔
      ∀ xs : List A, xs.length = n → (∀ x ∈ xs, x ∈ limitIdeal A) →
        xs.foldl (· * ·) a = xs.foldl (· * ·) b := by
  induction n generalizing a b with
  | zero =>
    constructor
    · rintro rfl _ _ _
      rfl
    · intro h
      exact h [] rfl (by simp)
  | succ n ih =>
    rw [extEquiv_succ]
    constructor
    · intro h xs hlen hmem
      rcases xs with _ | ⟨x, xs'⟩
      · cases hlen
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [List.foldl_cons]
        exact (ih (a * x) (b * x)).mp
          (h x (hmem x List.mem_cons_self)) xs' hlen
          (fun y hy ↦ hmem y (List.mem_cons_of_mem x hy))
    · intro h x hx
      rw [ih]
      intro xs' hlen hmem
      refine h (x :: xs') (by simp [hlen]) ?_
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx
      · exact hmem y hy'

/-- Reflexivity of $\sim_n$. -/
@[refl]
theorem extEquiv_refl (n : ℕ) (a : A) : extEquiv n a a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact fun x _ ↦ ih (a * x)

/-- Symmetry of $\sim_n$. -/
@[symm]
theorem extEquiv_symm {n : ℕ} {a b : A} (h : extEquiv n a b) : extEquiv n b a := by
  induction n generalizing a b with
  | zero => exact h.symm
  | succ n ih => exact fun x hx ↦ ih (h x hx)

/-- Transitivity of $\sim_n$. -/
@[trans]
theorem extEquiv_trans {n : ℕ} {a b c : A} (h₁ : extEquiv n a b) (h₂ : extEquiv n b c) :
    extEquiv n a c := by
  induction n generalizing a b c with
  | zero => exact h₁.trans h₂
  | succ n ih => exact fun x hx ↦ ih (h₁ x hx) (h₂ x hx)

/-- For every $n \in \mathbb{N}$, $\sim_n$ is an equivalence relation on $A$. -/
theorem equivalence_extEquiv (n : ℕ) : Equivalence (extEquiv (A := A) n) :=
  ⟨extEquiv_refl n, extEquiv_symm, extEquiv_trans⟩

/-- Monotonicity step: $a \sim_n b \implies a \sim_{n+1} b$ on any magma $A$. -/
theorem extEquiv_succ_of_extEquiv {n : ℕ} {a b : A} (h : extEquiv n a b) :
    extEquiv (n + 1) a b := by
  induction n generalizing a b with
  | zero =>
    subst h
    exact fun _ _ ↦ rfl
  | succ n ih => exact fun x hx ↦ ih (h x hx)

/-- If $m \le n$, then $a \sim_m b \implies a \sim_n b$ on any magma $A$. -/
theorem extEquiv_of_le {m n : ℕ} (hmn : m ≤ n) {a b : A} (h : extEquiv m a b) :
    extEquiv n a b := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact extEquiv_succ_of_extEquiv ih

variable (A) in
/-- The `Setoid` on a magma $A$ given by the $n$-th extensional equivalence $\sim_n$. -/
def extEquivSetoid (n : ℕ) : Setoid A :=
  ⟨extEquiv n, equivalence_extEquiv n⟩

@[simp]
theorem extEquivSetoid_rel_iff {n : ℕ} {a b : A} :
    (extEquivSetoid A n).r a b ↔ extEquiv n a b := Iff.rfl

variable (A) in
/-- The quotient set $A / {\sim_n}$ of a magma $A$ modulo its $n$-th extensional equivalence. -/
def ExtQuot (n : ℕ) : Type _ := Quotient (extEquivSetoid A n)

/-- Canonical quotient map $a \mapsto [a]_n$ onto `ExtQuot A n`. -/
def ExtQuot.mk (n : ℕ) (a : A) : ExtQuot A n :=
  Quotient.mk (extEquivSetoid A n) a

@[simp, grind =]
theorem ExtQuot.mk_eq_mk_iff {n : ℕ} {a b : A} :
    ExtQuot.mk n a = ExtQuot.mk n b ↔ extEquiv n a b := Quotient.eq

/-- Surjectivity of `ExtQuot.mk n`. -/
theorem ExtQuot.surjective_mk (n : ℕ) : Function.Surjective (ExtQuot.mk (A := A) n) :=
  Quotient.mk_surjective

/-- Induction principle for `ExtQuot A n`. -/
@[elab_as_elim]
theorem ExtQuot.ind {n : ℕ} {motive : ExtQuot A n → Prop}
    (h : ∀ a : A, motive (ExtQuot.mk n a)) (q : ExtQuot A n) : motive q :=
  Quotient.inductionOn q h

/-- Two-argument induction principle for `ExtQuot A n`. -/
@[elab_as_elim]
theorem ExtQuot.ind₂ {m n : ℕ} {motive : ExtQuot A m → ExtQuot A n → Prop}
    (h : ∀ a b : A, motive (ExtQuot.mk m a) (ExtQuot.mk n b))
    (p : ExtQuot A m) (q : ExtQuot A n) : motive p q :=
  Quotient.inductionOn₂ p q h

/-- For a finite magma $A$, every extensional quotient $A / {\sim_n}$ is finite. -/
instance ExtQuot.instFinite [Finite A] (n : ℕ) : Finite (ExtQuot A n) := Quotient.finite _

variable (A) in
/-- Bundled carrier of the subset $A_\infty \subseteq A$ of a magma $A$. -/
@[ext]
structure LimitIdeal where
  /-- Underlying element of $A$. -/
  val : A
  /-- Proof that `val` belongs to $A_\infty$. -/
  mem : val ∈ limitIdeal A

variable (A) in
/-- Equivalence between `LimitIdeal A` and the subtype `{x : A // x ∈ limitIdeal A}`. -/
def LimitIdeal.equivSubtype : LimitIdeal A ≃ {x : A // x ∈ limitIdeal A} where
  toFun x := ⟨x.val, x.mem⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem LimitIdeal.coe_equivSubtype_apply (x : LimitIdeal A) :
    (LimitIdeal.equivSubtype A x).1 = x.val := rfl

@[simp, grind =]
theorem LimitIdeal.equivSubtype_symm_apply (x : {x : A // x ∈ limitIdeal A}) :
    (LimitIdeal.equivSubtype A).symm x = ⟨x.1, x.2⟩ := rfl

/-- Finiteness of `LimitIdeal A` when $A$ is finite. -/
instance LimitIdeal.instFinite [Finite A] : Finite (LimitIdeal A) :=
  Finite.of_equiv _ (LimitIdeal.equivSubtype A).symm

end ExtEquivMagma

section ExtEquivBAlgebra

variable {A : Type*} [BAlgebra A]

/-- In any $\mathbf{B}$-algebra $A$, $a \sim_1 b$ implies $B a \sim_2 B b$. -/
theorem bComb_extEquiv_two_of_extEquiv_one {a b : A} (hab : extEquiv 1 a b) :
    extEquiv 2 (bComb * a) (bComb * b) := by
  intro x hx y hy
  rw [bComb_mul_mul_mul, bComb_mul_mul_mul]
  exact hab (x * y) (mul_mem_limitIdeal hx hy)

variable (A) in
/-- The $\beta$-map $A / {\sim_1} \to A / {\sim_2}$ on a $\mathbf{B}$-algebra defined by
$\beta([a]_1) = [B a]_2$. -/
def betaMap : ExtQuot A 1 → ExtQuot A 2 :=
  Quotient.map (sa := extEquivSetoid A 1) (sb := extEquivSetoid A 2) (leftTrans bComb)
    fun _ _ hab ↦ bComb_extEquiv_two_of_extEquiv_one hab

@[simp, grind =]
theorem betaMap_mk (a : A) : betaMap A (ExtQuot.mk 1 a) = ExtQuot.mk 2 (bComb * a) := rfl

/-- Submagma multiplication on `LimitIdeal A` ($A_\infty$) for a $\mathbf{B}$-algebra $A$. -/
instance LimitIdeal.instMul : Mul (LimitIdeal A) where
  mul x y := ⟨x.val * y.val, mul_mem_limitIdeal x.mem y.mem⟩

@[simp, grind =]
theorem LimitIdeal.val_mul (x y : LimitIdeal A) : (x * y).val = x.val * y.val := rfl

end ExtEquivBAlgebra

section ExtEquivFiniteBAlgebra

variable {A : Type*} [BAlgebra A] [Finite A]

/-- For a finite $\mathbf{B}$-algebra $A$, `LimitIdeal A` ($A_\infty$) is nonempty. -/
instance LimitIdeal.instNonempty : Nonempty (LimitIdeal A) :=
  let ⟨x, hx⟩ := limitIdeal_nonempty (A := A)
  ⟨⟨x, hx⟩⟩

/-- In a finite $\mathbf{B}$-algebra $A$, $a \sim_1 b \iff B a \sim_2 B b$. -/
theorem extEquiv_one_iff_bComb_extEquiv_two {a b : A} :
    extEquiv 1 a b ↔ extEquiv 2 (bComb * a) (bComb * b) := by
  refine ⟨bComb_extEquiv_two_of_extEquiv_one, fun h z hz ↦ ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_limitIdeal_iff_exists_mul.mp hz
  calc
    a * (x * y) = bComb * a * x * y := (bComb_mul_mul_mul a x y).symm
    _ = bComb * b * x * y := h x hx y hy
    _ = b * (x * y) := bComb_mul_mul_mul b x y

/-- In a finite $\mathbf{B}$-algebra $A$, the map $\beta : A / {\sim_1} \to A / {\sim_2}$ is
injective. -/
theorem injective_betaMap : Function.Injective (betaMap A) := by
  intro p q hpq
  refine ExtQuot.ind₂ (fun a b hab ↦ ?_) p q hpq
  rw [betaMap_mk, betaMap_mk] at hab
  exact ExtQuot.mk_eq_mk_iff.mpr (extEquiv_one_iff_bComb_extEquiv_two.mpr
    (ExtQuot.mk_eq_mk_iff.mp hab))

private lemma bijective_betaMap_and_extEquiv_one_iff_two :
    Function.Bijective (betaMap A) ∧ ∀ a b : A, extEquiv 1 a b ↔ extEquiv 2 a b := by
  let proj : ExtQuot A 1 → ExtQuot A 2 :=
    Quotient.map (sa := extEquivSetoid A 1) (sb := extEquivSetoid A 2) id
      fun _ _ ↦ extEquiv_succ_of_extEquiv
  have hproj_surj : Function.Surjective proj := fun q ↦
    ExtQuot.ind (fun a ↦ ⟨ExtQuot.mk 1 a, rfl⟩) q
  let s : ExtQuot A 2 → ExtQuot A 1 := Function.surjInv hproj_surj
  have hs_inj : Function.Injective s := Function.injective_surjInv hproj_surj
  have hcomp_inj : Function.Injective (s ∘ betaMap A) := hs_inj.comp injective_betaMap
  have hcomp_surj : Function.Surjective (s ∘ betaMap A) :=
    Finite.injective_iff_surjective.mp hcomp_inj
  have hs_surj : Function.Surjective s := fun x ↦
    let ⟨x', hx'⟩ := hcomp_surj x
    ⟨betaMap A x', hx'⟩
  have hbeta_surj : Function.Surjective (betaMap A) := fun y ↦
    let ⟨x, hx⟩ := hcomp_surj (s y)
    ⟨x, hs_inj hx⟩
  have hproj_inj : Function.Injective proj := by
    intro x₁ x₂ hx
    obtain ⟨y₁, rfl⟩ := hs_surj x₁
    obtain ⟨y₂, rfl⟩ := hs_surj x₂
    have hy : y₁ = y₂ := by
      calc
        y₁ = proj (s y₁) := (Function.surjInv_eq hproj_surj y₁).symm
        _ = proj (s y₂) := hx
        _ = y₂ := Function.surjInv_eq hproj_surj y₂
    rw [hy]
  refine ⟨⟨injective_betaMap, hbeta_surj⟩, fun a b ↦ ⟨extEquiv_succ_of_extEquiv, fun h ↦ ?_⟩⟩
  have heq : proj (ExtQuot.mk 1 a) = proj (ExtQuot.mk 1 b) := ExtQuot.mk_eq_mk_iff.mpr h
  exact ExtQuot.mk_eq_mk_iff.mp (hproj_inj heq)

/-- In a finite $\mathbf{B}$-algebra $A$, $\beta : A / {\sim_1} \to A / {\sim_2}$ is bijective. -/
theorem bijective_betaMap : Function.Bijective (betaMap A) :=
  bijective_betaMap_and_extEquiv_one_iff_two.1

/-- In a finite $\mathbf{B}$-algebra $A$, the relations $\sim_1$ and $\sim_2$ coincide. -/
theorem extEquiv_one_iff_extEquiv_two {a b : A} : extEquiv 1 a b ↔ extEquiv 2 a b :=
  bijective_betaMap_and_extEquiv_one_iff_two.2 a b

/-- In a finite $\mathbf{B}$-algebra $A$, all extensional equivalences $\sim_n$ ($n \ge 1$) are
equivalent to $\sim_1$. -/
theorem extEquiv_iff_one {n : ℕ} (hn : 1 ≤ n) {a b : A} :
    extEquiv n a b ↔ extEquiv 1 a b := by
  have hsucc : ∀ k : ℕ, ∀ u v : A, extEquiv (k + 1) u v ↔ extEquiv 1 u v := by
    intro k
    induction k with
    | zero => exact fun _ _ ↦ Iff.rfl
    | succ k ih =>
      intro u v
      calc
        extEquiv (k + 2) u v ↔ ∀ x ∈ limitIdeal A, extEquiv (k + 1) (u * x) (v * x) := Iff.rfl
        _ ↔ ∀ x ∈ limitIdeal A, extEquiv 1 (u * x) (v * x) :=
          forall₂_congr fun x _ ↦ ih (u * x) (v * x)
        _ ↔ extEquiv 2 u v := Iff.rfl
        _ ↔ extEquiv 1 u v := extEquiv_one_iff_extEquiv_two.symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact hsucc k a b

variable (A) in
/-- The $\beta$-map viewed as a self-map $A / {\sim_1} \to A / {\sim_1}$ on a finite
$\mathbf{B}$-algebra, sending $[a]_1 \mapsto [B a]_1$. -/
def betaMapOn : ExtQuot A 1 → ExtQuot A 1 :=
  Quotient.map (sa := extEquivSetoid A 1) (sb := extEquivSetoid A 1) (leftTrans bComb)
    fun _ _ hab ↦ extEquiv_one_iff_extEquiv_two.mpr (bComb_extEquiv_two_of_extEquiv_one hab)

@[simp, grind =]
theorem betaMapOn_mk (a : A) : betaMapOn A (ExtQuot.mk 1 a) = ExtQuot.mk 1 (bComb * a) := rfl

/-- Iterating `betaMapOn A` $m$ times sends $[a]_1$ to $[L_B^m(a)]_1$. -/
theorem betaMapOn_iterate_mk (m : ℕ) (a : A) :
    (betaMapOn A)^[m] (ExtQuot.mk 1 a) = ExtQuot.mk 1 ((leftTrans bComb)^[m] a) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, betaMapOn_mk, leftTrans_apply, ih]

/-- In a finite $\mathbf{B}$-algebra $A$, `betaMapOn A` is a bijection on $A / {\sim_1}$. -/
theorem bijective_betaMapOn : Function.Bijective (betaMapOn A) := by
  let e : ExtQuot A 1 ≃ ExtQuot A 2 :=
    { toFun := Quotient.map (sa := extEquivSetoid A 1) (sb := extEquivSetoid A 2) id
        fun _ _ ↦ extEquiv_one_iff_extEquiv_two.mp
      invFun := Quotient.map (sa := extEquivSetoid A 2) (sb := extEquivSetoid A 1) id
        fun _ _ ↦ extEquiv_one_iff_extEquiv_two.mpr
      left_inv := ExtQuot.ind fun _ ↦ rfl
      right_inv := ExtQuot.ind fun _ ↦ rfl }
  have hcomp : betaMapOn A = e.symm ∘ betaMap A := funext (ExtQuot.ind fun _ ↦ rfl)
  rw [hcomp]
  exact e.symm.bijective.comp bijective_betaMap

/-- In a finite $\mathbf{B}$-algebra $A$, every element $a \in A$ has a representative
$a_\infty \in A_\infty$ such that $a \sim_1 a_\infty$. -/
theorem exists_mem_limitIdeal_extEquiv (a : A) :
    ∃ a_inf ∈ limitIdeal A, extEquiv 1 a a_inf := by
  obtain ⟨m, hm⟩ := exists_range_iterate_leftTrans_eq_eventualImage (bComb : A)
  obtain ⟨q, hq⟩ := bijective_betaMapOn.2.iterate m (ExtQuot.mk 1 a)
  obtain ⟨c, rfl⟩ := ExtQuot.surjective_mk 1 q
  rw [betaMapOn_iterate_mk] at hq
  refine ⟨(leftTrans bComb)^[m] c, ?_, extEquiv_symm (ExtQuot.mk_eq_mk_iff.mp hq)⟩
  apply eventualImage_subset_limitIdeal (bComb : A)
  rw [← hm m le_rfl]
  exact ⟨c, rfl⟩

/-- Left multiplication congruence relative to $A_\infty$: if $a \sim_1 a'$ and $b \in A_\infty$,
then $a \ast b \sim_1 a' \ast b$. -/
theorem extEquiv_mul_left {a a' b : A} (ha : extEquiv 1 a a') (hb : b ∈ limitIdeal A) :
    extEquiv 1 (a * b) (a' * b) := by
  have ha2 : extEquiv 2 a a' := extEquiv_one_iff_extEquiv_two.mp ha
  exact fun x hx ↦ ha2 b hb x hx

/-- Right multiplication congruence on $A_\infty$: for any $a \in A$ and $b, b' \in A_\infty$, if
$b \sim_1 b'$, then $a \ast b \sim_1 a \ast b'$. -/
theorem extEquiv_mul_right (a : A) {b b' : A} (hb : b ∈ limitIdeal A) (hb' : b' ∈ limitIdeal A)
    (hbb' : extEquiv 1 b b') : extEquiv 1 (a * b) (a * b') := by
  obtain ⟨q, hq⟩ := bijective_betaMap.2 (ExtQuot.mk 2 a)
  obtain ⟨a', rfl⟩ := ExtQuot.surjective_mk 1 q
  rw [betaMap_mk] at hq
  have ha' : extEquiv 2 (bComb * a') a := ExtQuot.mk_eq_mk_iff.mp hq
  intro x hx
  calc
    a * b * x = (bComb * a') * b * x := (ha' b hb x hx).symm
    _ = a' * (b * x) := bComb_mul_mul_mul a' b x
    _ = a' * (b' * x) := congrArg (a' * ·) (hbb' x hx)
    _ = (bComb * a') * b' * x := (bComb_mul_mul_mul a' b' x).symm
    _ = a * b' * x := ha' b' hb' x hx

/-- Two-sided congruence of $\sim_1$ on $A_\infty$: if $a, a', b, b' \in A_\infty$ satisfy
$a \sim_1 a'$ and $b \sim_1 b'$, then $a \ast b \sim_1 a' \ast b'$. -/
theorem extEquiv_mul {a a' b b' : A} (_ : a ∈ limitIdeal A) (_ : a' ∈ limitIdeal A)
    (hb : b ∈ limitIdeal A) (hb' : b' ∈ limitIdeal A) (haa' : extEquiv 1 a a')
    (hbb' : extEquiv 1 b b') : extEquiv 1 (a * b) (a' * b') :=
  extEquiv_trans (extEquiv_mul_left haa' hb) (extEquiv_mul_right a' hb hb' hbb')

variable (A) in
/-- The extensional equivalence $\sim_1$ restricted to `LimitIdeal A` ($A_\infty$) as a bundled
multiplicative congruence `Con (LimitIdeal A)`. -/
def limitIdealCon : Con (LimitIdeal A) where
  r x y := extEquiv 1 x.val y.val
  iseqv :=
    ⟨fun x ↦ extEquiv_refl 1 x.val,
      fun h ↦ extEquiv_symm h,
      fun h₁ h₂ ↦ extEquiv_trans h₁ h₂⟩
  mul' {w x y z} hwx hyz := extEquiv_mul w.mem x.mem y.mem z.mem hwx hyz

@[simp, grind =]
theorem limitIdealCon_iff {x y : LimitIdeal A} :
    limitIdealCon A x y ↔ extEquiv 1 x.val y.val := Iff.rfl

end ExtEquivFiniteBAlgebra

/-! ### Section 4.3: Quotient algebra $\mathcal{Q} = A_\infty / {\sim}$ -/

private lemma exists_iterate_succ_eq_id_of_bijective {α : Type*} [Finite α] {f : α → α}
    (hf : Function.Bijective f) : ∃ k : ℕ, f^[k + 1] = id := by
  classical
  cases nonempty_fintype α
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ f^[n])
  have hlt : ∀ m n : ℕ, m < n → f^[m] = f^[n] → ∃ k : ℕ, f^[k + 1] = id := by
    intro m n hmn hmn_eq
    refine ⟨n - m - 1, ?_⟩
    have hadd : (n - m - 1 + 1) + m = n := by omega
    funext y
    obtain ⟨x, rfl⟩ := hf.2.iterate m y
    calc
      f^[n - m - 1 + 1] (f^[m] x) = f^[(n - m - 1 + 1) + m] x :=
        (Function.iterate_add_apply f (n - m - 1 + 1) m x).symm
      _ = f^[n] x := by rw [hadd]
      _ = f^[m] x := (congrFun hmn_eq x).symm
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact hlt i j h heq
  · exact hlt j i h heq.symm

private lemma bComb_mul_of_biAlgebra_of_finite {Q : Type*} [BIAlgebra Q] [Finite Q] (x : Q) :
    (bComb : Q) * x = x := by
  let L := leftTransCompSubsemigroup Q
  have hL_fin : Finite L :=
    Finite.of_surjective (leftTransCompHom Q) (surjective_leftTransCompHom Q)
  let φ : L → L := fun f ↦ ⟨leftTrans (f.1 iComb), f.1 iComb, rfl⟩
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨_, a, rfl⟩
    refine ⟨⟨leftTrans (bComb * a), bComb * a, rfl⟩, Subtype.ext ?_⟩
    funext z
    simp [φ]
  have hφ_inj : Function.Injective φ := Finite.injective_iff_surjective.mpr hφ_surj
  have hφ2 : φ (φ ⟨leftTrans bComb, bComb, rfl⟩) = φ (φ ⟨leftTrans iComb, iComb, rfl⟩) := by
    apply Subtype.ext
    funext z
    simp [φ]
  have hBI : (⟨leftTrans bComb, bComb, rfl⟩ : L) = ⟨leftTrans iComb, iComb, rfl⟩ :=
    hφ_inj (hφ_inj hφ2)
  have hfun : leftTrans (bComb : Q) = leftTrans (iComb : Q) := congrArg Subtype.val hBI
  simpa using congrFun hfun x

/-- The quotient magma $\mathcal{Q} := A_\infty / {\sim}$ of the idempotent left ideal $A_\infty$
of a finite $\mathbf{B}$-algebra $A$ modulo extensional equivalence $\sim_1$. -/
def LimitQuot (A : Type*) [BAlgebra A] [Finite A] : Type _ :=
  (limitIdealCon A).Quotient

namespace LimitQuot

section FiniteBAlgebra

variable {A : Type*} [BAlgebra A] [Finite A]

/-- Quotient magma multiplication on `LimitQuot A`. -/
instance instMul : Mul (LimitQuot A) :=
  inferInstanceAs (Mul (limitIdealCon A).Quotient)

/-- `LimitQuot A` is finite whenever $A$ is finite. -/
instance instFinite : Finite (LimitQuot A) :=
  inferInstanceAs (Finite (Quotient (limitIdealCon A).toSetoid))

/-- Canonical quotient projection $A_\infty \to A_\infty / {\sim}$. -/
def mk (x : LimitIdeal A) : LimitQuot A := (x : (limitIdealCon A).Quotient)

/-- Quotient projection of an element $x \in A$ equipped with a membership proof
$x \in A_\infty$. -/
def ofMem (x : A) (hx : x ∈ limitIdeal A) : LimitQuot A := mk ⟨x, hx⟩

/-- `LimitQuot A` is nonempty. -/
instance instNonempty : Nonempty (LimitQuot A) :=
  let ⟨x⟩ := (inferInstance : Nonempty (LimitIdeal A))
  ⟨mk x⟩

@[simp, grind =]
theorem mk_mul (x y : LimitIdeal A) : mk (x * y) = mk x * mk y := rfl

@[simp, grind =]
theorem ofMem_mul (x y : A) (hx : x ∈ limitIdeal A) (hy : y ∈ limitIdeal A) :
    ofMem (x * y) (mul_mem_limitIdeal hx hy) = ofMem x hx * ofMem y hy := rfl

@[simp, grind =]
theorem mk_eq_mk_iff {x y : LimitIdeal A} : mk x = mk y ↔ extEquiv 1 x.val y.val :=
  Con.eq (limitIdealCon A)

@[simp, grind =]
theorem ofMem_eq_ofMem_iff {x y : A} {hx : x ∈ limitIdeal A} {hy : y ∈ limitIdeal A} :
    ofMem x hx = ofMem y hy ↔ extEquiv 1 x y :=
  Con.eq (limitIdealCon A)

/-- Surjectivity of `LimitQuot.mk`. -/
theorem surjective_mk : Function.Surjective (mk (A := A)) := Quotient.mk_surjective

/-- Induction principle for `LimitQuot A`. -/
@[elab_as_elim]
theorem ind {motive : LimitQuot A → Prop} (h : ∀ x : LimitIdeal A, motive (mk x))
    (q : LimitQuot A) : motive q :=
  Con.induction_on q h

variable (A) in
/-- Canonical bijection between $\mathcal{Q} = A_\infty / {\sim}$ and $A / {\sim_1}$ induced by
the inclusion $A_\infty \hookrightarrow A$. -/
noncomputable def equivExtQuot : LimitQuot A ≃ ExtQuot A 1 :=
  Equiv.ofBijective
    (Quotient.lift (s := (limitIdealCon A).toSetoid) (fun x : LimitIdeal A ↦ ExtQuot.mk 1 x.val)
      fun _ _ h ↦ ExtQuot.mk_eq_mk_iff.mpr h)
    ⟨by
        intro p q hpq
        refine ind (fun x ↦ ind (fun y hxy ↦ ?_) q) p hpq
        exact mk_eq_mk_iff.mpr (ExtQuot.mk_eq_mk_iff.mp hxy),
      by
        intro q
        obtain ⟨a, rfl⟩ := ExtQuot.surjective_mk 1 q
        obtain ⟨a_inf, ha_inf, ha_eq⟩ := exists_mem_limitIdeal_extEquiv a
        exact ⟨ofMem a_inf ha_inf, ExtQuot.mk_eq_mk_iff.mpr (extEquiv_symm ha_eq)⟩⟩

@[simp, grind =]
theorem equivExtQuot_mk (x : LimitIdeal A) : equivExtQuot A (mk x) = ExtQuot.mk 1 x.val := rfl

@[simp, grind =]
theorem equivExtQuot_ofMem (x : A) (hx : x ∈ limitIdeal A) :
    equivExtQuot A (ofMem x hx) = ExtQuot.mk 1 x := rfl

/-- The $\beta$-map on $\mathcal{Q} = A_\infty / {\sim}$, sending $[x] \mapsto [B x]$ for
$x \in A_\infty$. -/
def betaMap (q : LimitQuot A) : LimitQuot A :=
  Quotient.liftOn (s := (limitIdealCon A).toSetoid) q
    (fun x : LimitIdeal A ↦ mk ⟨bComb * x.val, isLeftIdeal_limitIdeal bComb x.val x.mem⟩)
    fun _ _ hxy ↦ mk_eq_mk_iff.mpr
      (extEquiv_one_iff_extEquiv_two.mpr (bComb_extEquiv_two_of_extEquiv_one hxy))

@[simp, grind =]
theorem betaMap_mk (x : LimitIdeal A) :
    betaMap (mk x) = mk ⟨bComb * x.val, isLeftIdeal_limitIdeal bComb x.val x.mem⟩ := rfl

@[simp, grind =]
theorem betaMap_ofMem (x : A) (hx : x ∈ limitIdeal A) :
    betaMap (ofMem x hx) = ofMem (bComb * x) (isLeftIdeal_limitIdeal bComb x hx) := rfl

/-- `LimitQuot.equivExtQuot` intertwines `LimitQuot.betaMap` with `betaMapOn A`. -/
theorem equivExtQuot_betaMap (q : LimitQuot A) :
    equivExtQuot A (betaMap q) = betaMapOn A (equivExtQuot A q) := by
  refine ind (fun x ↦ ?_) q
  rw [betaMap_mk, equivExtQuot_mk, equivExtQuot_mk, betaMapOn_mk]

/-- The map $\beta : \mathcal{Q} \to \mathcal{Q}$ is bijective. -/
theorem bijective_betaMap : Function.Bijective (betaMap (A := A)) := by
  have hcomp : betaMap (A := A) = (equivExtQuot A).symm ∘ betaMapOn A ∘ equivExtQuot A := by
    funext q
    apply (equivExtQuot A).injective
    simp [equivExtQuot_betaMap]
  rw [hcomp]
  exact (equivExtQuot A).symm.bijective.comp
    (bijective_betaMapOn.comp (equivExtQuot A).bijective)

variable (A) in
/-- Chosen representative $B_\infty \in A_\infty$ satisfying $B \sim_1 B_\infty$. -/
noncomputable def bInfElem : LimitIdeal A :=
  ⟨(exists_mem_limitIdeal_extEquiv (bComb : A)).choose,
    (exists_mem_limitIdeal_extEquiv (bComb : A)).choose_spec.1⟩

/-- The chosen representative `bInfElem A` satisfies $B \sim_1 B_\infty$. -/
theorem extEquiv_bComb_bInfElem : extEquiv 1 (bComb : A) (bInfElem A).val :=
  (exists_mem_limitIdeal_extEquiv (bComb : A)).choose_spec.2

/-- The class $[B_\infty] \in \mathcal{Q}$ is a $\mathbf{B}$-element of `LimitQuot A`. -/
theorem isBElement_mk_bInfElem : IsBElement (mk (bInfElem A)) := by
  rw [isBElement_iff]
  refine ind fun x ↦ ind fun y ↦ ind fun z ↦ ?_
  simp only [← mk_mul, mk_eq_mk_iff, LimitIdeal.val_mul]
  have hb3 : extEquiv 3 (bInfElem A).val (bComb : A) :=
    (extEquiv_iff_one (by decide : 1 ≤ 3)).mpr (extEquiv_symm extEquiv_bComb_bInfElem)
  have heq : (bInfElem A).val * x.val * y.val * z.val = x.val * (y.val * z.val) := by
    calc
      (bInfElem A).val * x.val * y.val * z.val = (bComb : A) * x.val * y.val * z.val :=
        hb3 x.val x.mem y.val y.mem z.val z.mem
      _ = x.val * (y.val * z.val) := bComb_mul_mul_mul x.val y.val z.val
  rw [heq]

/-- Canonical $\mathbf{B}$-algebra structure on $\mathcal{Q} = A_\infty / {\sim}$ with
$B_{\mathcal{Q}} = [B_\infty]$. -/
noncomputable instance instBAlgebra : BAlgebra (LimitQuot A) where
  bComb := mk (bInfElem A)
  mul_bComb := isBElement_iff.mp isBElement_mk_bInfElem

/-- Definitional characterization of `bComb` on `LimitQuot A`. -/
theorem bComb_def : (bComb : LimitQuot A) = mk (bInfElem A) := rfl

/-- Left translation by $[B_\infty]$ on $\mathcal{Q}$ coincides with `LimitQuot.betaMap`. -/
theorem leftTrans_bComb_eq_betaMap :
    leftTrans (bComb : LimitQuot A) = betaMap (A := A) := by
  funext q
  refine ind (fun x ↦ ?_) q
  rw [leftTrans_apply, bComb_def, ← mk_mul, betaMap_mk, mk_eq_mk_iff]
  exact extEquiv_mul_left (extEquiv_symm extEquiv_bComb_bInfElem) x.mem

/-- Left translation by $[B_\infty]$ on $\mathcal{Q}$ is bijective. -/
theorem bijective_leftTrans_bComb : Function.Bijective (leftTrans (bComb : LimitQuot A)) := by
  rw [leftTrans_bComb_eq_betaMap]
  exact bijective_betaMap

/-- Since $\mathcal{Q}$ is finite and $L_{[B_\infty]}$ is bijective, some positive iterate
$(L_{[B_\infty]})^{k+1}$ equals the identity on $\mathcal{Q}$. -/
theorem exists_iterate_leftTrans_bComb_eq_id :
    ∃ k : ℕ, (leftTrans (bComb : LimitQuot A))^[k + 1] = id :=
  exists_iterate_succ_eq_id_of_bijective bijective_leftTrans_bComb

variable (A) in
/-- Chosen $\mathbf{I}$-element $I_{\mathcal{Q}} \in \mathcal{Q}$ obtained as a positive
$\bullet$-power of $[B_\infty]$. -/
noncomputable def iElem : LimitQuot A :=
  iterComp (bComb : LimitQuot A) (exists_iterate_leftTrans_bComb_eq_id (A := A)).choose

/-- `LimitQuot.iElem A` is an $\mathbf{I}$-element of $\mathcal{Q}$. -/
theorem isIElement_iElem : IsIElement (iElem A) := by
  rw [isIElement_iff]
  intro q
  have hk := (exists_iterate_leftTrans_bComb_eq_id (A := A)).choose_spec
  change leftTrans (iElem A) q = q
  rw [iElem, leftTrans_iterComp, hk]
  rfl

/-- Canonical $\mathbf{BI}$-algebra structure on $\mathcal{Q} = A_\infty / {\sim}$. -/
noncomputable instance instBIAlgebra : BIAlgebra (LimitQuot A) where
  iComb := iElem A
  mul_iComb := isIElement_iff.mp isIElement_iElem

/-- Definitional characterization of `iComb` on `LimitQuot A`. -/
theorem iComb_def : (iComb : LimitQuot A) = iElem A := rfl

/-- For every finite $\mathbf{B}$-algebra $A$, the quotient magma $\mathcal{Q} = A_\infty / {\sim}$
has a $\mathbf{B}$-element. -/
theorem exists_isBElement : ∃ b : LimitQuot A, IsBElement b := ⟨bComb, isBElement_bComb⟩

/-- For every finite $\mathbf{B}$-algebra $A$, the quotient magma $\mathcal{Q} = A_\infty / {\sim}$
has an $\mathbf{I}$-element. -/
theorem exists_isIElement : ∃ i : LimitQuot A, IsIElement i := ⟨iComb, isIElement_iComb⟩

/-- The distinguished $\mathbf{B}$-element $[B_\infty]$ of $\mathcal{Q}$ is a left unit. -/
theorem bComb_mul (q : LimitQuot A) : (bComb : LimitQuot A) * q = q :=
  bComb_mul_of_biAlgebra_of_finite q

/-- `[B_∞]` is a left unit of `LimitQuot A`. -/
theorem isLeftUnit_bComb : IsLeftUnit (bComb : LimitQuot A) := bComb_mul

/-- Multiplication on $\mathcal{Q} = A_\infty / {\sim}$ is associative. -/
theorem mul_assoc (p q r : LimitQuot A) : p * q * r = p * (q * r) := by
  calc
    p * q * r = (bComb * p) * q * r := by rw [bComb_mul p]
    _ = p * (q * r) := bComb_mul_mul_mul p q r

/-- Semigroup structure on $\mathcal{Q} = A_\infty / {\sim}$. -/
noncomputable instance instSemigroup : Semigroup (LimitQuot A) where
  mul_assoc := mul_assoc

/-- Pointwise evaluation showing that $\beta$ is the identity on $\mathcal{Q}$. -/
@[simp, grind =]
theorem betaMap_apply (q : LimitQuot A) : betaMap q = q := by
  rw [← leftTrans_bComb_eq_betaMap, leftTrans_apply, bComb_mul]

/-- The map $\beta$ is the identity map on $\mathcal{Q} = A_\infty / {\sim}$. -/
theorem betaMap_eq_id : betaMap (A := A) = id := funext betaMap_apply

/-- If a finite $\mathbf{B}$-algebra $A$ possesses an $\mathbf{M}$-element, then so does its
quotient $\mathcal{Q} = A_\infty / {\sim}$. -/
theorem exists_isMElement (hM : ∃ m : A, IsMElement m) : ∃ m : LimitQuot A, IsMElement m := by
  obtain ⟨m, hm⟩ := hM
  obtain ⟨m_inf, hm_inf, hm_eq⟩ := exists_mem_limitIdeal_extEquiv m
  refine ⟨ofMem m_inf hm_inf, isMElement_iff.mpr ?_⟩
  refine ind fun x ↦ ?_
  rw [ofMem, ← mk_mul, ← mk_mul, mk_eq_mk_iff, LimitIdeal.val_mul, LimitIdeal.val_mul]
  have hm2 : extEquiv 2 m_inf m :=
    extEquiv_one_iff_extEquiv_two.mp (extEquiv_symm hm_eq)
  intro z hz
  calc
    m_inf * x.val * z = m * x.val * z := hm2 x.val x.mem z hz
    _ = x.val * x.val * z := by rw [isMElement_iff.mp hm x.val]

end FiniteBAlgebra

section FiniteBMAlgebra

variable {A : Type*} [BMAlgebra A] [Finite A]

variable (A) in
/-- Chosen representative $M_\infty \in A_\infty$ satisfying $M \sim_1 M_\infty$ for a finite
$\mathbf{BM}$-algebra $A$. -/
noncomputable def mInfElem : LimitIdeal A :=
  ⟨(exists_mem_limitIdeal_extEquiv (mComb : A)).choose,
    (exists_mem_limitIdeal_extEquiv (mComb : A)).choose_spec.1⟩

/-- The chosen representative `mInfElem A` satisfies $M \sim_1 M_\infty$. -/
theorem extEquiv_mComb_mInfElem : extEquiv 1 (mComb : A) (mInfElem A).val :=
  (exists_mem_limitIdeal_extEquiv (mComb : A)).choose_spec.2

/-- The class $[M_\infty] \in \mathcal{Q}$ is an $\mathbf{M}$-element of `LimitQuot A`. -/
theorem isMElement_mk_mInfElem : IsMElement (mk (mInfElem A)) := by
  rw [isMElement_iff]
  refine ind fun x ↦ ?_
  simp only [← mk_mul, mk_eq_mk_iff, LimitIdeal.val_mul]
  have hm2 : extEquiv 2 (mInfElem A).val (mComb : A) :=
    extEquiv_one_iff_extEquiv_two.mp (extEquiv_symm extEquiv_mComb_mInfElem)
  intro z hz
  calc
    (mInfElem A).val * x.val * z = (mComb : A) * x.val * z := hm2 x.val x.mem z hz
    _ = x.val * x.val * z := by rw [mComb_mul]

/-- Canonical $\mathbf{BM}$-algebra structure on $\mathcal{Q} = A_\infty / {\sim}$ for a finite
$\mathbf{BM}$-algebra $A$. -/
noncomputable instance instBMAlgebra : BMAlgebra (LimitQuot A) where
  mComb := mk (mInfElem A)
  mul_mComb := isMElement_iff.mp isMElement_mk_mInfElem

/-- Definitional characterization of `mComb` on `LimitQuot A`. -/
theorem mComb_def : (mComb : LimitQuot A) = mk (mInfElem A) := rfl

/-- Canonical $\mathbf{BMI}$-algebra structure on $\mathcal{Q} = A_\infty / {\sim}$ for a finite
$\mathbf{BM}$-algebra $A$. -/
noncomputable instance instBMIAlgebra : BMIAlgebra (LimitQuot A) := {}

end FiniteBMAlgebra

end LimitQuot

section BetaIdentityOnA

variable {A : Type*} [BAlgebra A] [Finite A]

/-- In a finite $\mathbf{B}$-algebra $A$, $B \ast a \sim_1 a$ holds for every $a \in A$. -/
theorem bComb_mul_extEquiv_self (a : A) : extEquiv 1 (bComb * a) a := by
  obtain ⟨a_inf, ha_inf, ha_eq⟩ := exists_mem_limitIdeal_extEquiv a
  have hba : extEquiv 1 (bComb * a) (bComb * a_inf) :=
    extEquiv_one_iff_extEquiv_two.mpr (bComb_extEquiv_two_of_extEquiv_one ha_eq)
  have hbinf : extEquiv 1 (bComb * a_inf) a_inf :=
    LimitQuot.ofMem_eq_ofMem_iff.mp (LimitQuot.betaMap_apply (LimitQuot.ofMem a_inf ha_inf))
  exact extEquiv_trans hba (extEquiv_trans hbinf (extEquiv_symm ha_eq))

/-- `betaMapOn A` acts as the identity on every class in $A / {\sim_1}$. -/
@[simp, grind =]
theorem betaMapOn_apply (q : ExtQuot A 1) : betaMapOn A q = q := by
  refine ExtQuot.ind (fun a ↦ ?_) q
  rw [betaMapOn_mk, ExtQuot.mk_eq_mk_iff]
  exact bComb_mul_extEquiv_self a

/-- For a finite $\mathbf{B}$-algebra $A$, `betaMapOn A` equals the identity map on
$A / {\sim_1}$. -/
theorem betaMapOn_eq_id : betaMapOn A = id := funext betaMapOn_apply

end BetaIdentityOnA

/-! ### Concrete filtration benchmark on `ThreeElemBMMagma` -/

namespace ThreeElemBMMagma

/-- In `ThreeElemBMMagma`, $1 = 2 \ast 2 \in A_1$. -/
theorem e1_mem_iterSquareSet_one : e1 ∈ iterSquareSet ThreeElemBMMagma 1 :=
  ⟨e2, mem_iterSquareSet_zero e2, e2, mem_iterSquareSet_zero e2, rfl⟩

/-- In `ThreeElemBMMagma`, $2 \notin A_1$, witnessing $A_1 \subsetneq A_0$. -/
theorem e2_notMem_iterSquareSet_one : e2 ∉ iterSquareSet ThreeElemBMMagma 1 := by
  rintro ⟨⟨u⟩, hu, ⟨v⟩, hv, huv⟩
  have hval : (2 : Fin 3) = threeElemBMTable u v := congrArg ThreeElemBMMagma.val huv
  clear hu hv huv
  revert u v hval
  decide

/-- In `ThreeElemBMMagma`, $A_2 = \{0\}$ while $1 \in A_1 \setminus A_2$, so stabilization
requires two genuine steps and $A_\infty = \{0\}$. -/
theorem limitIdeal_eq_singleton_e0 : limitIdeal ThreeElemBMMagma = {e0} := by
  ext x
  simp only [mem_limitIdeal_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    obtain ⟨u, hu1, v, hv1, rfl⟩ := mem_iterSquareSet_succ_iff.mp (hx 2)
    have hu2 : u ≠ e2 := fun h ↦ e2_notMem_iterSquareSet_one (h ▸ hu1)
    have hv2 : v ≠ e2 := fun h ↦ e2_notMem_iterSquareSet_one (h ▸ hv1)
    rcases u with ⟨u⟩; rcases v with ⟨v⟩
    have hu' : u ≠ 2 := fun h ↦ hu2 (congrArg ThreeElemBMMagma.mk h)
    have hv' : v ≠ 2 := fun h ↦ hv2 (congrArg ThreeElemBMMagma.mk h)
    clear hx hu1 hv1 hu2 hv2
    apply ThreeElemBMMagma.ext
    change threeElemBMTable u v = 0
    revert u v hu' hv'
    decide
  · rintro rfl i
    induction i with
    | zero => exact mem_iterSquareSet_zero e0
    | succ i ih => exact ⟨e0, ih, e0, ih, rfl⟩

end ThreeElemBMMagma

end CombinatoryLogic
