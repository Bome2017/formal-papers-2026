module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agon Hajdari, Johannes Niederhauser,
   "SATisfying the High School Identities but not Wilkie's Identity", arXiv:2608.16406,
   https://arxiv.org/abs/2608.16406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.PNat.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# High School Identities, Equational Logic, and Wilkie's Identity

Core algebraic and equational definitions for arXiv:2608.16406 (*SATisfying the High School
Identities but not Wilkie's Identity*, Section 2, `main.tex:81–158`).

## Main definitions

* `HSIOps`: signature `(+, ·, exp, 1)` on a carrier `A : Type u`.
* `IsHSIAlgebra`: the eleven High School Identities (HSI) (`main.tex:104–116`).
* `HSITerm`, `HSIEquation`, `HSIDerives`: terms, equations, and equational derivability
  (reflexivity, symmetry, transitivity, substitution, congruence; `main.tex:87–96`).
* `HSIHom`, `HSIEquiv`: homomorphisms and isomorphisms of HSI signatures.
* `wilkieP`, `wilkieQ`, `wilkieR`, `wilkieS`, `wilkieLHS`, `wilkieRHS`, `SatisfiesWilkie`,
  `IsWilkieWitness`: Wilkie's identity (`main.tex:124–138`).
* `IsGBA`, `ExistsGBAOfCard`: Gurevič–Burris algebras (finite HSI countermodels to Wilkie's
  identity; `main.tex:140–145`).
* `natHSIAlgebra`: the standard natural-number structure `(ℕ, +, ·, exp, 1)` (`main.tex:117–118`).

## Main results

* `hsiDerives_sound`: equational soundness (`main.tex:94–96, 137–138`).
* `not_hsiDerives_of_countermodel`: any HSI countermodel proves non-derivability from HSI.
* `nat_isHSIAlgebra`, `nat_satisfiesWilkie`: `(ℕ, +, ·, exp, 1)` models HSI and Wilkie's
  identity (`main.tex:117–118, 136`).
* `existsGBAOfCard_iff_exists_fintype`: equivalence between `Fin n`-carrier and arbitrary
  `n`-element `Fintype` carriers.
-/

public section

namespace Papers.arxiv_2608_16406

universe u v

/-! ### Algebraic Signature and High School Identities -/

/-- Operations of the High School Identities signature `{+, ·, exp, 1}` on a carrier `A`
(`main.tex:88–89, 140–141`). -/
@[ext]
public structure HSIOps (A : Type u) where
  /-- Binary addition `+`. -/
  add : A → A → A
  /-- Binary multiplication `·`. -/
  mul : A → A → A
  /-- Binary exponentiation `exp x y = x^y`. -/
  exp : A → A → A
  /-- Distinguished constant `1`. -/
  one : A

/-- The eleven High School Identities (HSI) for an `{+, ·, exp, 1}`-structure
(`main.tex:104–116`). -/
public structure IsHSIAlgebra {A : Type u} (ops : HSIOps A) : Prop where
  /-- Commutativity of addition: `x + y = y + x`. -/
  add_comm : ∀ x y, ops.add x y = ops.add y x
  /-- Associativity of addition: `(x + y) + z = x + (y + z)`. -/
  add_assoc : ∀ x y z, ops.add (ops.add x y) z = ops.add x (ops.add y z)
  /-- Left distributivity: `x · (y + z) = (x · y) + (x · z)`. -/
  mul_add : ∀ x y z, ops.mul x (ops.add y z) = ops.add (ops.mul x y) (ops.mul x z)
  /-- Commutativity of multiplication: `x · y = y · x`. -/
  mul_comm : ∀ x y, ops.mul x y = ops.mul y x
  /-- Associativity of multiplication: `(x · y) · z = x · (y · z)`. -/
  mul_assoc : ∀ x y z, ops.mul (ops.mul x y) z = ops.mul x (ops.mul y z)
  /-- Right multiplicative identity: `x · 1 = x`. -/
  mul_one : ∀ x, ops.mul x ops.one = x
  /-- Exponential additive law: `x^(y + z) = x^y · x^z`. -/
  exp_add : ∀ x y z, ops.exp x (ops.add y z) = ops.mul (ops.exp x y) (ops.exp x z)
  /-- Exponential multiplicative law: `(x · y)^z = x^z · y^z`. -/
  mul_exp : ∀ x y z, ops.exp (ops.mul x y) z = ops.mul (ops.exp x z) (ops.exp y z)
  /-- Iterated exponentiation law: `(x^y)^z = x^(y · z)`. -/
  exp_exp : ∀ x y z, ops.exp (ops.exp x y) z = ops.exp x (ops.mul y z)
  /-- Base-one identity: `1^x = 1`. -/
  one_exp : ∀ x, ops.exp ops.one x = ops.one
  /-- Exponent-one identity: `x^1 = x`. -/
  exp_one : ∀ x, ops.exp x ops.one = x

namespace IsHSIAlgebra

variable {A : Type u} {ops : HSIOps A} (h : IsHSIAlgebra ops)
include h

/-- Left multiplicative identity `1 · x = x`. -/
theorem one_mul (x : A) : ops.mul ops.one x = x := by
  rw [h.mul_comm, h.mul_one]

/-- Right distributivity `(x + y) · z = x · z + y · z`. -/
theorem add_mul (x y z : A) : ops.mul (ops.add x y) z = ops.add (ops.mul x z) (ops.mul y z) := by
  rw [h.mul_comm, h.mul_add, h.mul_comm z x, h.mul_comm z y]

/-- Commutativity of swapping the outer two exponents: `(x^y)^z = (x^z)^y`. -/
theorem exp_exp_comm (x y z : A) : ops.exp (ops.exp x y) z = ops.exp (ops.exp x z) y := by
  rw [h.exp_exp, h.mul_comm y z, ← h.exp_exp]

end IsHSIAlgebra

/-! ### Homomorphisms and Isomorphisms -/

/-- A homomorphism of `{+, ·, exp, 1}`-algebras. -/
@[ext]
public structure HSIHom {A : Type u} {B : Type v} (opsA : HSIOps A) (opsB : HSIOps B) where
  /-- Underlying map. -/
  toFun : A → B
  /-- Preservation of addition. -/
  map_add : ∀ x y, toFun (opsA.add x y) = opsB.add (toFun x) (toFun y)
  /-- Preservation of multiplication. -/
  map_mul : ∀ x y, toFun (opsA.mul x y) = opsB.mul (toFun x) (toFun y)
  /-- Preservation of exponentiation. -/
  map_exp : ∀ x y, toFun (opsA.exp x y) = opsB.exp (toFun x) (toFun y)
  /-- Preservation of `1`. -/
  map_one : toFun opsA.one = opsB.one

/-- An isomorphism of `{+, ·, exp, 1}`-algebras (`main.tex:157, 557–559`). -/
@[ext]
public structure HSIEquiv {A : Type u} {B : Type v} (opsA : HSIOps A) (opsB : HSIOps B) where
  /-- Underlying bijection. -/
  toEquiv : A ≃ B
  /-- Preservation of addition. -/
  map_add : ∀ x y, toEquiv (opsA.add x y) = opsB.add (toEquiv x) (toEquiv y)
  /-- Preservation of multiplication. -/
  map_mul : ∀ x y, toEquiv (opsA.mul x y) = opsB.mul (toEquiv x) (toEquiv y)
  /-- Preservation of exponentiation. -/
  map_exp : ∀ x y, toEquiv (opsA.exp x y) = opsB.exp (toEquiv x) (toEquiv y)
  /-- Preservation of `1`. -/
  map_one : toEquiv opsA.one = opsB.one

/-- Transport an `HSIOps` structure along a bijection `e : A ≃ B`. -/
@[expose] public def HSIOps.transport {A : Type u} {B : Type v} (ops : HSIOps A) (e : A ≃ B) :
    HSIOps B where
  add x y := e (ops.add (e.symm x) (e.symm y))
  mul x y := e (ops.mul (e.symm x) (e.symm y))
  exp x y := e (ops.exp (e.symm x) (e.symm y))
  one := e ops.one

/-- Canonical isomorphism between `ops` and `ops.transport e`. -/
@[expose] public def HSIOps.transportEquiv {A : Type u} {B : Type v} (ops : HSIOps A) (e : A ≃ B) :
    HSIEquiv ops (ops.transport e) where
  toEquiv := e
  map_add x y := by simp [HSIOps.transport]
  map_mul x y := by simp [HSIOps.transport]
  map_exp x y := by simp [HSIOps.transport]
  map_one := rfl

/-- The underlying equivalence of `ops.transportEquiv e` is `e`. -/
@[simp]
public theorem HSIOps.transportEquiv_toEquiv {A : Type u} {B : Type v} (ops : HSIOps A)
    (e : A ≃ B) : (ops.transportEquiv e).toEquiv = e := rfl

/-- The inverse of an algebra isomorphism. -/
public def HSIEquiv.symm {A : Type u} {B : Type v} {opsA : HSIOps A} {opsB : HSIOps B}
    (e : HSIEquiv opsA opsB) : HSIEquiv opsB opsA where
  toEquiv := e.toEquiv.symm
  map_add x y := e.toEquiv.injective (by
    change e.toEquiv (e.toEquiv.symm (opsB.add x y)) =
      e.toEquiv (opsA.add (e.toEquiv.symm x) (e.toEquiv.symm y))
    rw [Equiv.apply_symm_apply, e.map_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  map_mul x y := e.toEquiv.injective (by
    change e.toEquiv (e.toEquiv.symm (opsB.mul x y)) =
      e.toEquiv (opsA.mul (e.toEquiv.symm x) (e.toEquiv.symm y))
    rw [Equiv.apply_symm_apply, e.map_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  map_exp x y := e.toEquiv.injective (by
    change e.toEquiv (e.toEquiv.symm (opsB.exp x y)) =
      e.toEquiv (opsA.exp (e.toEquiv.symm x) (e.toEquiv.symm y))
    rw [Equiv.apply_symm_apply, e.map_exp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  map_one := e.toEquiv.injective (by
    change e.toEquiv (e.toEquiv.symm opsB.one) = e.toEquiv opsA.one
    rw [Equiv.apply_symm_apply, e.map_one])

/-- `IsHSIAlgebra` transfers across algebra isomorphisms. -/
public theorem HSIEquiv.isHSIAlgebra {A : Type u} {B : Type v}
    {opsA : HSIOps A} {opsB : HSIOps B} (e : HSIEquiv opsA opsB) (hA : IsHSIAlgebra opsA) :
    IsHSIAlgebra opsB := by
  have inv_eq : ∀ b, e.toEquiv (e.toEquiv.symm b) = b := e.toEquiv.apply_symm_apply
  refine
    { add_comm := fun x y ↦ ?_
      add_assoc := fun x y z ↦ ?_
      mul_add := fun x y z ↦ ?_
      mul_comm := fun x y ↦ ?_
      mul_assoc := fun x y z ↦ ?_
      mul_one := fun x ↦ ?_
      exp_add := fun x y z ↦ ?_
      mul_exp := fun x y z ↦ ?_
      exp_exp := fun x y z ↦ ?_
      one_exp := fun x ↦ ?_
      exp_one := fun x ↦ ?_ }
  · rw [← inv_eq x, ← inv_eq y, ← e.map_add, ← e.map_add, hA.add_comm]
  · rw [← inv_eq x, ← inv_eq y, ← inv_eq z]
    simp only [← e.map_add, hA.add_assoc]
  · rw [← inv_eq x, ← inv_eq y, ← inv_eq z]
    simp only [← e.map_add, ← e.map_mul, hA.mul_add]
  · rw [← inv_eq x, ← inv_eq y, ← e.map_mul, ← e.map_mul, hA.mul_comm]
  · rw [← inv_eq x, ← inv_eq y, ← inv_eq z]
    simp only [← e.map_mul, hA.mul_assoc]
  · rw [← inv_eq x, ← e.map_one, ← e.map_mul, hA.mul_one]
  · rw [← inv_eq x, ← inv_eq y, ← inv_eq z]
    simp only [← e.map_add, ← e.map_exp, ← e.map_mul, hA.exp_add]
  · rw [← inv_eq x, ← inv_eq y, ← inv_eq z]
    simp only [← e.map_mul, ← e.map_exp, hA.mul_exp]
  · rw [← inv_eq x, ← inv_eq y, ← inv_eq z]
    simp only [← e.map_exp, ← e.map_mul, hA.exp_exp]
  · rw [← inv_eq x, ← e.map_one, ← e.map_exp, hA.one_exp]
  · rw [← inv_eq x, ← e.map_one, ← e.map_exp, hA.exp_one]

/-- `IsHSIAlgebra` transfers along `HSIOps.transport`. -/
public theorem HSIOps.transport_isHSIAlgebra {A : Type u} {B : Type v}
    {ops : HSIOps A} (h : IsHSIAlgebra ops) (e : A ≃ B) :
    IsHSIAlgebra (ops.transport e) :=
  (ops.transportEquiv e).isHSIAlgebra h

/-! ### Integer Subalgebra and Positive Powers -/

/-- Auxiliary recursion for positive integer elements: `iterOne ops k` is the sum of `k + 1` copies
of `ops.one`. -/
@[expose] public def HSIOps.iterOne {A : Type u} (ops : HSIOps A) : ℕ → A
  | 0 => ops.one
  | k + 1 => ops.add (ops.iterOne k) ops.one

/-- The canonical element `n = 1 + ⋯ + 1` (`n` times) in the integer subalgebra of `ops`
(`main.tex:224–227`). -/
@[expose] public def HSIOps.intElem {A : Type u} (ops : HSIOps A) (n : ℕ+) : A :=
  ops.iterOne (n.val - 1)

/-- The canonical element `2 := 1 + 1` (`main.tex:227`). -/
@[expose] public def HSIOps.two {A : Type u} (ops : HSIOps A) : A :=
  ops.add ops.one ops.one

/-- Equation characterizing `ops.two`. -/
public theorem HSIOps.two_eq {A : Type u} (ops : HSIOps A) :
    ops.two = ops.add ops.one ops.one := rfl

/-- The canonical element `3 := 2 + 1` (`main.tex:227`). -/
@[expose] public def HSIOps.three {A : Type u} (ops : HSIOps A) : A :=
  ops.add ops.two ops.one

/-- Equation characterizing `ops.three`. -/
public theorem HSIOps.three_eq {A : Type u} (ops : HSIOps A) :
    ops.three = ops.add ops.two ops.one := rfl

/-- An element belongs to the integer subalgebra generated by `1` under `+`
(`main.tex:224–225`). -/
public def HSIOps.IsInteger {A : Type u} (ops : HSIOps A) (x : A) : Prop :=
  ∃ n : ℕ+, x = ops.intElem n

/-- Characterization of membership in the integer subalgebra. -/
public theorem HSIOps.isInteger_iff {A : Type u} (ops : HSIOps A) (x : A) :
    ops.IsInteger x ↔ ∃ n : ℕ+, x = ops.intElem n := Iff.rfl

@[simp]
public theorem HSIOps.intElem_one {A : Type u} (ops : HSIOps A) :
    ops.intElem 1 = ops.one := rfl

@[simp]
public theorem HSIOps.intElem_two {A : Type u} (ops : HSIOps A) :
    ops.intElem 2 = ops.two := rfl

@[simp]
public theorem HSIOps.intElem_three {A : Type u} (ops : HSIOps A) :
    ops.intElem 3 = ops.three := rfl

/-- `iterOne` adds `iterOne` under associativity of addition. -/
public theorem IsHSIAlgebra.iterOne_add {A : Type u} {ops : HSIOps A} (h : IsHSIAlgebra ops)
    (m n : ℕ) : ops.add (ops.iterOne m) (ops.iterOne n) = ops.iterOne (m + n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ops.add (ops.iterOne m) (ops.add (ops.iterOne n) ops.one) =
      ops.add (ops.iterOne (m + n + 1)) ops.one
    rw [← h.add_assoc, ih]

/-- `intElem` preserves addition on `ℕ+`. -/
public theorem IsHSIAlgebra.intElem_add {A : Type u} {ops : HSIOps A} (h : IsHSIAlgebra ops)
    (m n : ℕ+) : ops.intElem (m + n) = ops.add (ops.intElem m) (ops.intElem n) := by
  unfold HSIOps.intElem
  rw [h.iterOne_add]
  congr 1
  have hm := m.pos
  have hn := n.pos
  change (m.val + n.val) - 1 = (m.val - 1) + (n.val - 1) + 1
  omega

/-- Auxiliary recursion for positive multiplicative powers: `iterMul ops x k` is `x^(k + 1)`. -/
@[expose] public def HSIOps.iterMul {A : Type u} (ops : HSIOps A) (x : A) : ℕ → A
  | 0 => x
  | k + 1 => ops.mul (ops.iterMul x k) x

/-- Base step of `iterMul`. -/
@[simp]
public theorem HSIOps.iterMul_zero {A : Type u} (ops : HSIOps A) (x : A) :
    ops.iterMul x 0 = x := rfl

/-- Successor step of `iterMul`. -/
@[simp]
public theorem HSIOps.iterMul_succ {A : Type u} (ops : HSIOps A) (x : A) (k : ℕ) :
    ops.iterMul x (k + 1) = ops.mul (ops.iterMul x k) x := rfl

/-- Multiplicative power `x^n` for `n : ℕ+` defined by repeated multiplication. -/
@[expose] public def HSIOps.mulPow {A : Type u} (ops : HSIOps A) (x : A) (n : ℕ+) : A :=
  ops.iterMul x (n.val - 1)

/-- Express `mulPow` via `iterMul`. -/
public theorem HSIOps.mulPow_eq_iterMul {A : Type u} (ops : HSIOps A) (x : A) (n : ℕ+) :
    ops.mulPow x n = ops.iterMul x (n.val - 1) := rfl

@[simp]
public theorem HSIOps.mulPow_one {A : Type u} (ops : HSIOps A) (x : A) :
    ops.mulPow x 1 = x := rfl

/-- Exponentiation by an integer equals repeated multiplication: `x^(intElem n) = mulPow x n`. -/
public theorem IsHSIAlgebra.exp_intElem_eq_mulPow {A : Type u} {ops : HSIOps A}
    (h : IsHSIAlgebra ops) (x : A) (n : ℕ+) :
    ops.exp x (ops.intElem n) = ops.mulPow x n := by
  unfold HSIOps.intElem HSIOps.mulPow
  induction (n.val - 1) with
  | zero => exact h.exp_one x
  | succ k ih =>
    change ops.exp x (ops.add (ops.iterOne k) ops.one) = ops.mul (ops.iterMul x k) x
    rw [h.exp_add, ih, h.exp_one]

/-- `iterMul` preserves addition of exponents. -/
public theorem IsHSIAlgebra.iterMul_add {A : Type u} {ops : HSIOps A} (h : IsHSIAlgebra ops)
    (x : A) (m n : ℕ) :
    ops.mul (ops.iterMul x m) (ops.iterMul x n) = ops.iterMul x (m + n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ops.mul (ops.iterMul x m) (ops.mul (ops.iterMul x n) x) =
      ops.mul (ops.iterMul x (m + n + 1)) x
    rw [← h.mul_assoc, ih]

/-- `intElem` preserves multiplication on `ℕ+`. -/
public theorem IsHSIAlgebra.intElem_mul {A : Type u} {ops : HSIOps A} (h : IsHSIAlgebra ops)
    (m n : ℕ+) : ops.intElem (m * n) = ops.mul (ops.intElem m) (ops.intElem n) := by
  induction n using PNat.recOn with
  | one => rw [_root_.mul_one, HSIOps.intElem_one, h.mul_one]
  | succ k ih =>
    have hmul : m * (k + 1) = m * k + m := by
      apply PNat.eq
      simp [Nat.mul_add]
    rw [hmul, h.intElem_add, h.intElem_add, ih, HSIOps.intElem_one, h.mul_add, h.mul_one]

/-- Isomorphisms preserve `iterOne`. -/
public theorem HSIEquiv.map_iterOne {A : Type u} {B : Type v}
    {opsA : HSIOps A} {opsB : HSIOps B} (e : HSIEquiv opsA opsB) (k : ℕ) :
    e.toEquiv (opsA.iterOne k) = opsB.iterOne k := by
  induction k with
  | zero => exact e.map_one
  | succ k ih =>
    change e.toEquiv (opsA.add (opsA.iterOne k) opsA.one) = opsB.add (opsB.iterOne k) opsB.one
    rw [e.map_add, ih, e.map_one]

/-- Isomorphisms preserve `intElem`. -/
public theorem HSIEquiv.map_intElem {A : Type u} {B : Type v}
    {opsA : HSIOps A} {opsB : HSIOps B} (e : HSIEquiv opsA opsB) (n : ℕ+) :
    e.toEquiv (opsA.intElem n) = opsB.intElem n :=
  e.map_iterOne (n.val - 1)

/-! ### Wilkie's Identity and Gurevič–Burris Algebras -/

/-- Wilkie base term `P(x) = 1 + x` (`main.tex:131, 406`). -/
@[expose] public def wilkieP {A : Type u} (ops : HSIOps A) (x : A) : A :=
  ops.add ops.one x

/-- Equation characterizing `wilkieP`. -/
public theorem wilkieP_eq {A : Type u} (ops : HSIOps A) (x : A) :
    wilkieP ops x = ops.add ops.one x := rfl

/-- Wilkie base term `Q(x) = (1 + x) + x²` (`main.tex:132, 406`). -/
@[expose] public def wilkieQ {A : Type u} (ops : HSIOps A) (x : A) : A :=
  ops.add (wilkieP ops x) (ops.mul x x)

/-- Equation characterizing `wilkieQ`. -/
public theorem wilkieQ_eq {A : Type u} (ops : HSIOps A) (x : A) :
    wilkieQ ops x = ops.add (wilkieP ops x) (ops.mul x x) := rfl

/-- Wilkie base term `R(x) = 1 + x³` (`main.tex:133, 407`). -/
@[expose] public def wilkieR {A : Type u} (ops : HSIOps A) (x : A) : A :=
  ops.add ops.one (ops.mul (ops.mul x x) x)

/-- Equation characterizing `wilkieR`. -/
public theorem wilkieR_eq {A : Type u} (ops : HSIOps A) (x : A) :
    wilkieR ops x = ops.add ops.one (ops.mul (ops.mul x x) x) := rfl

/-- Wilkie base term `S(x) = (1 + x²) + x⁴` (`main.tex:134, 408`). -/
@[expose] public def wilkieS {A : Type u} (ops : HSIOps A) (x : A) : A :=
  ops.add (ops.add ops.one (ops.mul x x)) (ops.mul (ops.mul x x) (ops.mul x x))

/-- Equation characterizing `wilkieS`. -/
public theorem wilkieS_eq {A : Type u} (ops : HSIOps A) (x : A) :
    wilkieS ops x =
      ops.add (ops.add ops.one (ops.mul x x)) (ops.mul (ops.mul x x) (ops.mul x x)) := rfl

/-- Left-hand side of Wilkie's identity `(P^x + Q^x)^y · (R^y + S^y)^x`
(`main.tex:125, 414–415`). -/
@[expose] public def wilkieLHS {A : Type u} (ops : HSIOps A) (x y : A) : A :=
  let P := wilkieP ops x
  let Q := wilkieQ ops x
  let R := wilkieR ops x
  let S := wilkieS ops x
  ops.mul
    (ops.exp (ops.add (ops.exp P x) (ops.exp Q x)) y)
    (ops.exp (ops.add (ops.exp R y) (ops.exp S y)) x)

/-- Equation characterizing `wilkieLHS`. -/
public theorem wilkieLHS_eq {A : Type u} (ops : HSIOps A) (x y : A) :
    wilkieLHS ops x y =
      ops.mul
        (ops.exp (ops.add (ops.exp (wilkieP ops x) x) (ops.exp (wilkieQ ops x) x)) y)
        (ops.exp (ops.add (ops.exp (wilkieR ops x) y) (ops.exp (wilkieS ops x) y)) x) := rfl

/-- Right-hand side of Wilkie's identity `(P^y + Q^y)^x · (R^x + S^x)^y`
(`main.tex:127, 416–417`). -/
@[expose] public def wilkieRHS {A : Type u} (ops : HSIOps A) (x y : A) : A :=
  let P := wilkieP ops x
  let Q := wilkieQ ops x
  let R := wilkieR ops x
  let S := wilkieS ops x
  ops.mul
    (ops.exp (ops.add (ops.exp P y) (ops.exp Q y)) x)
    (ops.exp (ops.add (ops.exp R x) (ops.exp S x)) y)

/-- Equation characterizing `wilkieRHS`. -/
public theorem wilkieRHS_eq {A : Type u} (ops : HSIOps A) (x y : A) :
    wilkieRHS ops x y =
      ops.mul
        (ops.exp (ops.add (ops.exp (wilkieP ops x) y) (ops.exp (wilkieQ ops x) y)) x)
        (ops.exp (ops.add (ops.exp (wilkieR ops x) x) (ops.exp (wilkieS ops x) x)) y) := rfl

/-- Under HSI, `Q(x)` also equals `1 + x + x^(1+1)` (`main.tex:132`). -/
public theorem IsHSIAlgebra.wilkieQ_eq_exp {A : Type u} {ops : HSIOps A} (h : IsHSIAlgebra ops)
    (x : A) : wilkieQ ops x = ops.add (ops.add ops.one x) (ops.exp x ops.two) := by
  have h2 : ops.exp x ops.two = ops.mul x x := by
    rw [← HSIOps.intElem_two, h.exp_intElem_eq_mulPow]; rfl
  rw [wilkieQ, wilkieP, h2]

/-- Under HSI, `R(x)` also equals `1 + x^3` using exponentiation (`main.tex:133`). -/
public theorem IsHSIAlgebra.wilkieR_eq_exp {A : Type u} {ops : HSIOps A} (h : IsHSIAlgebra ops)
    (x : A) : wilkieR ops x = ops.add ops.one (ops.exp x ops.three) := by
  have h3 : ops.exp x ops.three = ops.mul (ops.mul x x) x := by
    rw [← HSIOps.intElem_three, h.exp_intElem_eq_mulPow]; rfl
  rw [wilkieR, h3]

/-- Under HSI, `S(x)` also equals `1 + x^2 + x^4` using exponentiation (`main.tex:134`). -/
public theorem IsHSIAlgebra.wilkieS_eq_exp {A : Type u} {ops : HSIOps A} (h : IsHSIAlgebra ops)
    (x : A) :
    wilkieS ops x =
      ops.add (ops.add ops.one (ops.exp x ops.two)) (ops.exp x (ops.intElem 4)) := by
  have h2 : ops.exp x ops.two = ops.mul x x := by
    rw [← HSIOps.intElem_two, h.exp_intElem_eq_mulPow]; rfl
  have h4 : ops.exp x (ops.intElem 4) = ops.mul (ops.mul x x) (ops.mul x x) := by
    rw [h.exp_intElem_eq_mulPow]
    change ops.mul (ops.mul (ops.mul x x) x) x = ops.mul (ops.mul x x) (ops.mul x x)
    rw [h.mul_assoc]
  rw [wilkieS, h2, h4]

/-- An `{+, ·, exp, 1}`-algebra satisfies Wilkie's identity if `wilkieLHS x y = wilkieRHS x y` for
all `x, y` (`main.tex:124–128`). -/
public def SatisfiesWilkie {A : Type u} (ops : HSIOps A) : Prop :=
  ∀ x y, wilkieLHS ops x y = wilkieRHS ops x y

/-- Characterization of `SatisfiesWilkie`. -/
public theorem satisfiesWilkie_iff {A : Type u} {ops : HSIOps A} :
    SatisfiesWilkie ops ↔ ∀ x y, wilkieLHS ops x y = wilkieRHS ops x y := Iff.rfl

/-- A witness pair `(a, b)` refuting Wilkie's identity in `ops` (`main.tex:234`). -/
public def IsWilkieWitness {A : Type u} (ops : HSIOps A) (a b : A) : Prop :=
  wilkieLHS ops a b ≠ wilkieRHS ops a b

/-- Characterization of `IsWilkieWitness`. -/
public theorem isWilkieWitness_iff {A : Type u} {ops : HSIOps A} {a b : A} :
    IsWilkieWitness ops a b ↔ wilkieLHS ops a b ≠ wilkieRHS ops a b := Iff.rfl

/-- `¬ SatisfiesWilkie ops` is equivalent to the existence of a witness pair `(a, b)`. -/
public theorem not_satisfiesWilkie_iff {A : Type u} {ops : HSIOps A} :
    ¬ SatisfiesWilkie ops ↔ ∃ a b, IsWilkieWitness ops a b := by
  simp only [SatisfiesWilkie, IsWilkieWitness, not_forall]

/-- A Gurevič–Burris algebra (GBA): a finite HSI-algebra falsifying Wilkie's identity
(`main.tex:142–144`). -/
public def IsGBA {A : Type u} (ops : HSIOps A) : Prop :=
  Finite A ∧ IsHSIAlgebra ops ∧ ¬ SatisfiesWilkie ops

/-- Characterization of `IsGBA`. -/
public theorem isGBA_iff {A : Type u} {ops : HSIOps A} :
    IsGBA ops ↔ Finite A ∧ IsHSIAlgebra ops ∧ ¬ SatisfiesWilkie ops := Iff.rfl

/-- Existence of an `n`-element Gurevič–Burris algebra (stated canonically on `Fin n`). -/
public def ExistsGBAOfCard (n : ℕ) : Prop :=
  ∃ ops : HSIOps (Fin n), IsHSIAlgebra ops ∧ ¬ SatisfiesWilkie ops

/-- Characterization of `ExistsGBAOfCard`. -/
public theorem existsGBAOfCard_iff (n : ℕ) :
    ExistsGBAOfCard n ↔ ∃ ops : HSIOps (Fin n), IsHSIAlgebra ops ∧ ¬ SatisfiesWilkie ops :=
  Iff.rfl

/-- Isomorphisms preserve `wilkieLHS`. -/
public theorem HSIEquiv.map_wilkieLHS {A : Type u} {B : Type v}
    {opsA : HSIOps A} {opsB : HSIOps B} (e : HSIEquiv opsA opsB) (x y : A) :
    e.toEquiv (wilkieLHS opsA x y) = wilkieLHS opsB (e.toEquiv x) (e.toEquiv y) := by
  simp only [wilkieLHS, wilkieP, wilkieQ, wilkieR, wilkieS,
    e.map_mul, e.map_exp, e.map_add, e.map_one]

/-- Isomorphisms preserve `wilkieRHS`. -/
public theorem HSIEquiv.map_wilkieRHS {A : Type u} {B : Type v}
    {opsA : HSIOps A} {opsB : HSIOps B} (e : HSIEquiv opsA opsB) (x y : A) :
    e.toEquiv (wilkieRHS opsA x y) = wilkieRHS opsB (e.toEquiv x) (e.toEquiv y) := by
  simp only [wilkieRHS, wilkieP, wilkieQ, wilkieR, wilkieS,
    e.map_mul, e.map_exp, e.map_add, e.map_one]

/-- Isomorphisms preserve Wilkie witness pairs. -/
public theorem HSIEquiv.isWilkieWitness_iff {A : Type u} {B : Type v}
    {opsA : HSIOps A} {opsB : HSIOps B} (e : HSIEquiv opsA opsB) (a b : A) :
    IsWilkieWitness opsB (e.toEquiv a) (e.toEquiv b) ↔ IsWilkieWitness opsA a b := by
  simp only [IsWilkieWitness, ← e.map_wilkieLHS, ← e.map_wilkieRHS, ne_eq,
    e.toEquiv.injective.eq_iff]

/-- Isomorphisms preserve satisfaction of Wilkie's identity. -/
public theorem HSIEquiv.satisfiesWilkie_iff {A : Type u} {B : Type v}
    {opsA : HSIOps A} {opsB : HSIOps B} (e : HSIEquiv opsA opsB) :
    SatisfiesWilkie opsB ↔ SatisfiesWilkie opsA := by
  constructor
  · intro hB x y
    exact e.toEquiv.injective (by rw [e.map_wilkieLHS, e.map_wilkieRHS, hB])
  · intro hA x y
    rw [← e.toEquiv.apply_symm_apply x, ← e.toEquiv.apply_symm_apply y,
      ← e.map_wilkieLHS, ← e.map_wilkieRHS, hA]

/-- `ExistsGBAOfCard n` is equivalent to the existence of a GBA on any `Fintype` of cardinality `n`
in any universe `u`. -/
public theorem existsGBAOfCard_iff_exists_fintype (n : ℕ) :
    ExistsGBAOfCard n ↔
      ∃ (A : Type u) (_ : Fintype A) (ops : HSIOps A),
        Fintype.card A = n ∧ IsHSIAlgebra ops ∧ ¬ SatisfiesWilkie ops := by
  constructor
  · rintro ⟨ops, hHSI, hW⟩
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    refine ⟨ULift.{u} (Fin n), inferInstance, ops.transport e, by simp,
      ops.transport_isHSIAlgebra hHSI e, ?_⟩
    rwa [(ops.transportEquiv e).satisfiesWilkie_iff]
  · rintro ⟨A, hFin, ops, hcard, hHSI, hW⟩
    let e : A ≃ Fin n := Fintype.equivOfCardEq (by simp [hcard])
    refine ⟨ops.transport e, ops.transport_isHSIAlgebra hHSI e, ?_⟩
    rwa [(ops.transportEquiv e).satisfiesWilkie_iff]

/-! ### Equational Logic and Soundness -/

/-- Terms in the equational signature `{+, ·, exp, 1}` over variable type `α`
(`main.tex:87–96`). -/
public inductive HSITerm (α : Type u) : Type u
  /-- Variable symbol. -/
  | var : α → HSITerm α
  /-- Constant `1`. -/
  | one : HSITerm α
  /-- Addition `s + t`. -/
  | add : HSITerm α → HSITerm α → HSITerm α
  /-- Multiplication `s · t`. -/
  | mul : HSITerm α → HSITerm α → HSITerm α
  /-- Exponentiation `s^t`. -/
  | exp : HSITerm α → HSITerm α → HSITerm α

/-- Evaluate a term under an assignment `ρ : α → A` in `ops`. -/
@[expose] public def HSITerm.eval {α : Type u} {A : Type v} (ops : HSIOps A) (ρ : α → A) :
    HSITerm α → A
  | .var v => ρ v
  | .one => ops.one
  | .add s t => ops.add (s.eval ops ρ) (t.eval ops ρ)
  | .mul s t => ops.mul (s.eval ops ρ) (t.eval ops ρ)
  | .exp s t => ops.exp (s.eval ops ρ) (t.eval ops ρ)

/-- Simultaneous substitution of terms for variables. -/
@[expose] public def HSITerm.subst {α : Type u} {β : Type v} (σ : α → HSITerm β) :
    HSITerm α → HSITerm β
  | .var v => σ v
  | .one => .one
  | .add s t => .add (s.subst σ) (t.subst σ)
  | .mul s t => .mul (s.subst σ) (t.subst σ)
  | .exp s t => .exp (s.subst σ) (t.subst σ)

/-- Evaluation commutes with substitution. -/
public theorem HSITerm.eval_subst {α : Type u} {β : Type u} {A : Type v}
    (ops : HSIOps A) (ρ : β → A) (σ : α → HSITerm β) (t : HSITerm α) :
    (t.subst σ).eval ops ρ = t.eval ops (fun a ↦ (σ a).eval ops ρ) := by
  induction t with
  | var v => rfl
  | one => rfl
  | add s t ihs iht => simp only [HSITerm.subst, HSITerm.eval, ihs, iht]
  | mul s t ihs iht => simp only [HSITerm.subst, HSITerm.eval, ihs, iht]
  | exp s t ihs iht => simp only [HSITerm.subst, HSITerm.eval, ihs, iht]

/-- An equation `s = t` over variables `α`. -/
public abbrev HSIEquation (α : Type u) := HSITerm α × HSITerm α

/-- Validity of an equation `s = t` in an algebra `ops` (`main.tex:90–91`). -/
public def HSIOps.ModelsEq {α : Type u} {A : Type v} (ops : HSIOps A)
    (eq : HSIEquation α) : Prop :=
  ∀ ρ : α → A, eq.1.eval ops ρ = eq.2.eval ops ρ

/-- Equational derivability from a set of axiom equations `E`: reflexivity, symmetry, transitivity,
substitution, and congruence (`main.tex:91–93`). -/
public inductive HSIDerives {α : Type u} (E : Set (HSIEquation α)) :
    HSITerm α → HSITerm α → Prop
  | ax {s t} : (s, t) ∈ E → HSIDerives E s t
  | refl (s) : HSIDerives E s s
  | symm {s t} : HSIDerives E s t → HSIDerives E t s
  | trans {s t u} : HSIDerives E s t → HSIDerives E t u → HSIDerives E s u
  | subst {s t} (σ : α → HSITerm α) : HSIDerives E s t → HSIDerives E (s.subst σ) (t.subst σ)
  | add_cong {s₁ s₂ t₁ t₂} : HSIDerives E s₁ s₂ → HSIDerives E t₁ t₂ →
      HSIDerives E (.add s₁ t₁) (.add s₂ t₂)
  | mul_cong {s₁ s₂ t₁ t₂} : HSIDerives E s₁ s₂ → HSIDerives E t₁ t₂ →
      HSIDerives E (.mul s₁ t₁) (.mul s₂ t₂)
  | exp_cong {s₁ s₂ t₁ t₂} : HSIDerives E s₁ s₂ → HSIDerives E t₁ t₂ →
      HSIDerives E (.exp s₁ t₁) (.exp s₂ t₂)

/-- Soundness of equational derivability: every equation derivable from `E` is valid in every
model of `E` (`main.tex:94–96, 137–138`). -/
public theorem hsiDerives_sound {α : Type u} {A : Type v} {E : Set (HSIEquation α)}
    {s t : HSITerm α} (hd : HSIDerives E s t) (ops : HSIOps A)
    (hE : ∀ eq ∈ E, ops.ModelsEq eq) : ops.ModelsEq (s, t) := by
  induction hd with
  | ax hmem => exact hE _ hmem
  | refl _ => intro ρ; rfl
  | symm _ ih => intro ρ; exact (ih ρ).symm
  | trans _ _ ih₁ ih₂ => intro ρ; exact (ih₁ ρ).trans (ih₂ ρ)
  | subst σ _ ih =>
    intro ρ
    rw [HSITerm.eval_subst, HSITerm.eval_subst]
    exact ih (fun a ↦ (σ a).eval ops ρ)
  | add_cong _ _ ih₁ ih₂ =>
    intro ρ; simp only [HSITerm.eval, ih₁ ρ, ih₂ ρ]
  | mul_cong _ _ ih₁ ih₂ =>
    intro ρ; simp only [HSITerm.eval, ih₁ ρ, ih₂ ρ]
  | exp_cong _ _ ih₁ ih₂ =>
    intro ρ; simp only [HSITerm.eval, ih₁ ρ, ih₂ ρ]

/-- The finite set of eleven High School Identities as equations over `Fin 3` (`x = 0, y = 1,
z = 2`) (`main.tex:104–116`). -/
public def hsiAxioms : Set (HSIEquation (Fin 3)) :=
  let x : HSITerm (Fin 3) := .var 0
  let y : HSITerm (Fin 3) := .var 1
  let z : HSITerm (Fin 3) := .var 2
  { (.add x y, .add y x),
    (.add (.add x y) z, .add x (.add y z)),
    (.mul x (.add y z), .add (.mul x y) (.mul x z)),
    (.mul x y, .mul y x),
    (.mul (.mul x y) z, .mul x (.mul y z)),
    (.mul x .one, x),
    (.exp x (.add y z), .mul (.exp x y) (.exp x z)),
    (.exp (.mul x y) z, .mul (.exp x z) (.exp y z)),
    (.exp (.exp x y) z, .exp x (.mul y z)),
    (.exp .one x, .one),
    (.exp x .one, x) }

/-- Helper environment on `Fin 3` sending `0 ↦ a`, `1 ↦ b`, `2 ↦ c`. -/
private def env3 {A : Type u} (a b c : A) : Fin 3 → A
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨_, _⟩ => c

/-- An algebra models `hsiAxioms` if and only if it satisfies `IsHSIAlgebra`. -/
public theorem models_hsiAxioms_iff {A : Type u} (ops : HSIOps A) :
    (∀ eq ∈ hsiAxioms, ops.ModelsEq eq) ↔ IsHSIAlgebra ops := by
  constructor
  · intro h
    let x : HSITerm (Fin 3) := .var 0
    let y : HSITerm (Fin 3) := .var 1
    let z : HSITerm (Fin 3) := .var 2
    have eval3 : ∀ (a b c : A) (eq : HSIEquation (Fin 3)),
        eq ∈ hsiAxioms → eq.1.eval ops (env3 a b c) = eq.2.eval ops (env3 a b c) :=
      fun a b c eq heq ↦ h eq heq (env3 a b c)
    refine
      { add_comm := fun a b ↦ eval3 a b a (.add x y, .add y x) (by simp [hsiAxioms, x, y])
        add_assoc := fun a b c ↦
          eval3 a b c (.add (.add x y) z, .add x (.add y z)) (by simp [hsiAxioms, x, y, z])
        mul_add := fun a b c ↦
          eval3 a b c (.mul x (.add y z), .add (.mul x y) (.mul x z))
            (by simp [hsiAxioms, x, y, z])
        mul_comm := fun a b ↦ eval3 a b a (.mul x y, .mul y x) (by simp [hsiAxioms, x, y])
        mul_assoc := fun a b c ↦
          eval3 a b c (.mul (.mul x y) z, .mul x (.mul y z)) (by simp [hsiAxioms, x, y, z])
        mul_one := fun a ↦ eval3 a a a (.mul x .one, x) (by simp [hsiAxioms, x])
        exp_add := fun a b c ↦
          eval3 a b c (.exp x (.add y z), .mul (.exp x y) (.exp x z))
            (by simp [hsiAxioms, x, y, z])
        mul_exp := fun a b c ↦
          eval3 a b c (.exp (.mul x y) z, .mul (.exp x z) (.exp y z))
            (by simp [hsiAxioms, x, y, z])
        exp_exp := fun a b c ↦
          eval3 a b c (.exp (.exp x y) z, .exp x (.mul y z)) (by simp [hsiAxioms, x, y, z])
        one_exp := fun a ↦ eval3 a a a (.exp .one x, .one) (by simp [hsiAxioms, x])
        exp_one := fun a ↦ eval3 a a a (.exp x .one, x) (by simp [hsiAxioms, x]) }
  · intro h eq heq ρ
    simp only [hsiAxioms, Set.mem_insert_iff, Set.mem_singleton_iff] at heq
    rcases heq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.add_comm _ _
    · exact h.add_assoc _ _ _
    · exact h.mul_add _ _ _
    · exact h.mul_comm _ _
    · exact h.mul_assoc _ _ _
    · exact h.mul_one _
    · exact h.exp_add _ _ _
    · exact h.mul_exp _ _ _
    · exact h.exp_exp _ _ _
    · exact h.one_exp _
    · exact h.exp_one _

/-- Syntactic Wilkie equation over `Fin 3` (`x = 0, y = 1`) (`main.tex:124–135`). -/
@[expose] public def wilkieEquation : HSIEquation (Fin 3) :=
  let x : HSITerm (Fin 3) := .var 0
  let y : HSITerm (Fin 3) := .var 1
  let x2 := HSITerm.mul x x
  let x3 := HSITerm.mul x2 x
  let x4 := HSITerm.mul x2 x2
  let P := HSITerm.add .one x
  let Q := HSITerm.add P x2
  let R := HSITerm.add .one x3
  let S := HSITerm.add (.add .one x2) x4
  ( .mul (.exp (.add (.exp P x) (.exp Q x)) y) (.exp (.add (.exp R y) (.exp S y)) x),
    .mul (.exp (.add (.exp P y) (.exp Q y)) x) (.exp (.add (.exp R x) (.exp S x)) y) )

/-- Semantic validity of `wilkieEquation` coincides with `SatisfiesWilkie`. -/
public theorem modelsEq_wilkieEquation_iff {A : Type u} (ops : HSIOps A) :
    ops.ModelsEq wilkieEquation ↔ SatisfiesWilkie ops := by
  constructor
  · intro h x y
    exact h (env3 x y x)
  · intro h ρ
    exact h (ρ 0) (ρ 1)

/-- Semantic non-derivability criterion: any HSI countermodel to Wilkie's identity witnesses that
Wilkie's identity is not derivable from `hsiAxioms` (`main.tex:137–138`). -/
public theorem not_hsiDerives_wilkie_of_countermodel {A : Type u} (ops : HSIOps A)
    (hHSI : IsHSIAlgebra ops) (hW : ¬ SatisfiesWilkie ops) :
    ¬ HSIDerives hsiAxioms wilkieEquation.1 wilkieEquation.2 := by
  intro hd
  have hmod : ops.ModelsEq wilkieEquation :=
    hsiDerives_sound hd ops ((models_hsiAxioms_iff ops).2 hHSI)
  exact hW ((modelsEq_wilkieEquation_iff ops).1 hmod)

/-! ### Standard Model `(ℕ, +, ·, exp, 1)` -/

/-- The standard natural-number `{+, ·, exp, 1}`-algebra `(ℕ, +, ·, exp, 1)`
(`main.tex:117–118`). -/
@[expose] public def natHSIOps : HSIOps ℕ where
  add := (· + ·)
  mul := (· * ·)
  exp := (· ^ ·)
  one := 1

/-- The standard structure `(ℕ, +, ·, exp, 1)` satisfies all eleven High School Identities
(`main.tex:117–118`). -/
public theorem nat_isHSIAlgebra : IsHSIAlgebra natHSIOps where
  add_comm := Nat.add_comm
  add_assoc := Nat.add_assoc
  mul_add := Nat.mul_add
  mul_comm := Nat.mul_comm
  mul_assoc := Nat.mul_assoc
  mul_one := Nat.mul_one
  exp_add := Nat.pow_add
  mul_exp := Nat.mul_pow
  exp_exp := fun x y z ↦ (Nat.pow_mul x y z).symm
  one_exp := Nat.one_pow
  exp_one := Nat.pow_one

/-- Wilkie's identity holds in `(ℕ, +, ·, exp, 1)` (`main.tex:136`). -/
public theorem nat_satisfiesWilkie : SatisfiesWilkie natHSIOps := by
  intro x y
  set P : ℕ := 1 + x
  set Q : ℕ := (1 + x) + x * x
  set R : ℕ := 1 + x * x * x
  set S : ℕ := (1 + x * x) + x * x * (x * x)
  set D : ℕ := x * x + 1 - x
  have hxle : x ≤ x * x + 1 := by
    cases x with
    | zero => omega
    | succ k => nlinarith
  have hD : (D : ℤ) = (x : ℤ) * (x : ℤ) + 1 - (x : ℤ) := by
    dsimp only [D]
    omega
  have hR : R = P * D := by
    have hZ : (R : ℤ) = ((P * D : ℕ) : ℤ) := by
      simp only [R, P, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hD]
      ring
    exact Int.ofNat.inj hZ
  have hS : S = Q * D := by
    have hZ : (S : ℤ) = ((Q * D : ℕ) : ℤ) := by
      simp only [S, Q, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hD]
      ring
    exact Int.ofNat.inj hZ
  change (P ^ x + Q ^ x) ^ y * (R ^ y + S ^ y) ^ x =
    (P ^ y + Q ^ y) ^ x * (R ^ x + S ^ x) ^ y
  rw [hR, hS]
  have h1 : ((P * D) ^ y + (Q * D) ^ y) ^ x = (P ^ y + Q ^ y) ^ x * D ^ (y * x) := by
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.add_mul, Nat.mul_pow, ← Nat.pow_mul]
  have h2 : ((P * D) ^ x + (Q * D) ^ x) ^ y = (P ^ x + Q ^ x) ^ y * D ^ (x * y) := by
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.add_mul, Nat.mul_pow, ← Nat.pow_mul]
  rw [h1, h2, Nat.mul_comm y x]
  ring

end Papers.arxiv_2608_16406
