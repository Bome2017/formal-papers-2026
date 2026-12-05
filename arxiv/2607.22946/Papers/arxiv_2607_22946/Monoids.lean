module

public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Small Non-Group Monoids of Orders Two and Three

Formalization under standard Lean axioms of the algebraic carriers and classification up to
multiplicative isomorphism of all finite non-group monoids of orders `2` and `3`, following
Ramón H. Ruiz-Medina, *"A note on simple actions of small monoids"*, `arXiv:2607.22946v1`
(`https://arxiv.org/abs/2607.22946`, dedicated to the public domain under CC0 1.0).

## Main declarations

- **Order-2 non-group monoid**: `OrderTwoMonoid`, `card_orderTwoMonoid`, `univ_orderTwoMonoid`,
  `not_isUnit_orderTwoMonoid_a`, `exists_not_isUnit_orderTwoMonoid`,
  `orderTwoMonoid_classification`, `orderTwoMonoid_classification_natCard`.
- **Six non-group monoids of order 3**: `MonoidM1` ($\mathbb{Z}_2$ with zero), `MonoidM2`
  (idempotent and zero), `MonoidM3` (left-zero band with identity), `MonoidM4` (right-zero band
  with identity), `MonoidM5` (null extension with identity), `MonoidM6` ($\{1\}\sqcup\mathbb{Z}_2$),
  `monoidM3OpMulEquivM4` (`MonoidM3ᵐᵒᵖ ≃* MonoidM4`), `card_monoidM1`–`card_monoidM6`, and unit
  characterizations.
- **Pairwise non-isomorphisms (`15` theorems)**: `isEmpty_monoidM1_mulEquiv_monoidM2` through
  `isEmpty_monoidM5_mulEquiv_monoidM6`.
- **Exhaustive order-3 classification**: `orderThreeMonoid_classification`,
  `orderThreeMonoid_classification_natCard`.

## Source correspondence

- `arXiv:2607.22946v1`, Section 3 (lines 144–153): `OrderTwoMonoid`,
  `orderTwoMonoid_classification`, `orderTwoMonoid_classification_natCard`.
- `arXiv:2607.22946v1`, Sections 4.1–4.6 (lines 191–203, 347–353, 551–556, 686–690, 771–775,
  840–844): `MonoidM1`–`MonoidM6`, `monoidM3OpMulEquivM4`, pairwise non-isomorphisms,
  `orderThreeMonoid_classification`, `orderThreeMonoid_classification_natCard`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_22946

private lemma isUnit_iff_eq_one_of_right {M : Type*} [Monoid M] {m : M}
    (h : m ≠ 1 → ∀ y : M, m * y ≠ 1) : IsUnit m ↔ m = 1 :=
  ⟨fun ⟨⟨_, v, huv, _⟩, hu⟩ ↦ by_contra fun hm ↦ h hm v (hu ▸ huv), fun hm ↦ hm ▸ isUnit_one⟩

private lemma isUnit_iff_eq_one_of_left {M : Type*} [Monoid M] {m : M}
    (h : m ≠ 1 → ∀ y : M, y * m ≠ 1) : IsUnit m ↔ m = 1 :=
  ⟨fun ⟨⟨_, v, _, hvu⟩, hu⟩ ↦ by_contra fun hm ↦ h hm v (hu ▸ hvu), fun hm ↦ hm ▸ isUnit_one⟩

/-! ### Section 3: The unique non-group monoid of order 2 -/

/-- The unique two-element non-group monoid $\{1, a\}$ with $a^2 = a$. -/
inductive OrderTwoMonoid
  /-- Identity element $1$. -/
  | one
  /-- Absorbing idempotent non-unit element $a$. -/
  | a
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance enumerating `OrderTwoMonoid` as `{.one, .a}`. -/
instance instFintypeOrderTwoMonoid : Fintype OrderTwoMonoid where
  elems := {.one, .a}
  complete x := by cases x <;> simp

/-- `OrderTwoMonoid` has cardinality `2`. -/
@[simp] theorem card_orderTwoMonoid : Fintype.card OrderTwoMonoid = 2 := by decide
/-- Explicit `Finset.univ` enumeration of `OrderTwoMonoid`. -/
theorem univ_orderTwoMonoid : (Finset.univ : Finset OrderTwoMonoid) = {.one, .a} := rfl

/-- Commutative monoid structure on `OrderTwoMonoid` with `1 = .one` and `.a * .a = .a`. -/
instance instCommMonoidOrderTwoMonoid : CommMonoid OrderTwoMonoid where
  one := .one
  mul | .one, y => y | x, .one => x | .a, .a => .a
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl

namespace OrderTwoMonoid

/-- The multiplicative identity of `OrderTwoMonoid` is `.one`. -/
@[simp, grind =] theorem one_eq : (1 : OrderTwoMonoid) = .one := rfl
/-- Left multiplication by `.one` on `OrderTwoMonoid`. -/
@[simp, grind =] theorem one_mul (m : OrderTwoMonoid) : .one * m = m := by cases m <;> rfl
/-- Right multiplication by `.one` on `OrderTwoMonoid`. -/
@[simp, grind =] theorem mul_one (m : OrderTwoMonoid) : m * .one = m := by cases m <;> rfl
/-- Left absorption by `.a` on `OrderTwoMonoid`. -/
@[simp, grind =] theorem a_mul (m : OrderTwoMonoid) : .a * m = .a := by cases m <;> rfl
/-- Right absorption by `.a` on `OrderTwoMonoid`. -/
@[simp, grind =] theorem mul_a (m : OrderTwoMonoid) : m * .a = .a := by cases m <;> rfl
/-- Idempotence `.a * .a = .a` in `OrderTwoMonoid`. -/
@[grind =] theorem a_mul_a : OrderTwoMonoid.a * .a = .a := rfl
/-- Multiplying any element by a non-identity element in `OrderTwoMonoid` yields `.a`. -/
@[grind =] theorem mul_a_of_ne {n : OrderTwoMonoid} (m : OrderTwoMonoid) (hn : n ≠ .one) :
    m * n = .a := by cases n with | one => exact absurd rfl hn | a => exact mul_a m
/-- Product in `OrderTwoMonoid` equals `.one` if and only if both factors equal `.one`. -/
@[simp, grind =] theorem mul_eq_one_iff {m n : OrderTwoMonoid} :
    m * n = .one ↔ m = .one ∧ n = .one := by cases m <;> cases n <;> decide
/-- Characterization of units in `OrderTwoMonoid`: only `.one` is a unit. -/
@[simp, grind =] theorem isUnit_iff {m : OrderTwoMonoid} : IsUnit m ↔ m = .one :=
  isUnit_iff_eq_one_of_right (by cases m <;> decide)

end OrderTwoMonoid

/-- The element `OrderTwoMonoid.a` is not a unit. -/
theorem not_isUnit_orderTwoMonoid_a : ¬ IsUnit OrderTwoMonoid.a := by simp
/-- `OrderTwoMonoid` is not a group: it possesses a non-unit element. -/
theorem exists_not_isUnit_orderTwoMonoid : ∃ m : OrderTwoMonoid, ¬ IsUnit m :=
  ⟨.a, not_isUnit_orderTwoMonoid_a⟩

/-- Every finite non-group monoid of cardinality `2` is multiplicatively isomorphic to
`OrderTwoMonoid`. -/
theorem orderTwoMonoid_classification {M : Type*} [Monoid M] [Fintype M]
    (hcard : Fintype.card M = 2) (hng : ∃ m : M, ¬ IsUnit m) :
    Nonempty (M ≃* OrderTwoMonoid) := by
  classical
  obtain ⟨u, hu⟩ := hng
  have hu1 : u ≠ 1 := fun h ↦ hu (h ▸ isUnit_one)
  have huniv : ({1, u} : Finset M) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ, hcard, Finset.card_pair hu1.symm])
  have hmem : ∀ x : M, x = 1 ∨ x = u := fun x ↦ by
    have hx : x ∈ ({1, u} : Finset M) := huniv.symm ▸ Finset.mem_univ x
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have huu : u * u = u :=
    (hmem (u * u)).resolve_left fun h1 ↦ hu ⟨⟨u, u, h1, h1⟩, rfl⟩
  refine ⟨(MulEquiv.mk ⟨fun x ↦ OrderTwoMonoid.casesOn x 1 u,
      fun m ↦ if m = 1 then .one else .a, ?_, ?_⟩ ?_).symm⟩
  · intro x; cases x <;> simp [hu1]
  · intro m; rcases hmem m with rfl | rfl <;> simp [hu1]
  · intro x y; cases x <;> cases y <;> simp [huu]

/-- Cardinality-via-`Nat.card` version of `orderTwoMonoid_classification`: every monoid with
`Nat.card M = 2` containing a non-unit is multiplicatively isomorphic to `OrderTwoMonoid`. -/
theorem orderTwoMonoid_classification_natCard {M : Type*} [Monoid M]
    (hcard : Nat.card M = 2) (hng : ∃ m : M, ¬ IsUnit m) :
    Nonempty (M ≃* OrderTwoMonoid) := by
  have : Finite M := Nat.finite_of_card_ne_zero (by omega)
  cases nonempty_fintype M
  rw [Nat.card_eq_fintype_card] at hcard
  exact orderTwoMonoid_classification hcard hng

/-! ### Section 4.1: Monoid $M_1$ ($\mathbb{Z}_2$ with zero) -/

/-- The order-3 commutative monoid $M_1 = \{1, -1, 0\}$ obtained by adjoining an absorbing zero to
$\mathbb{Z}_2$, with $(-1)^2 = 1$. -/
inductive MonoidM1
  /-- Multiplicative identity $1$. -/
  | one
  /-- Involutive unit $-1$ satisfying $(-1)^2 = 1$. -/
  | negOne
  /-- Two-sided absorbing element $0$. -/
  | zero
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance enumerating `MonoidM1` as `{.one, .negOne, .zero}`. -/
instance instFintypeMonoidM1 : Fintype MonoidM1 where
  elems := {.one, .negOne, .zero}
  complete x := by cases x <;> simp

/-- `MonoidM1` has cardinality `3`. -/
@[simp] theorem card_monoidM1 : Fintype.card MonoidM1 = 3 := by decide
/-- Explicit `Finset.univ` enumeration of `MonoidM1`. -/
theorem univ_monoidM1 : (Finset.univ : Finset MonoidM1) = {.one, .negOne, .zero} := rfl

/-- Commutative monoid structure on `MonoidM1`. -/
instance instCommMonoidMonoidM1 : CommMonoid MonoidM1 where
  one := .one
  mul
    | .one, y => y | x, .one => x
    | .zero, _ => .zero | _, .zero => .zero | .negOne, .negOne => .one
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl

namespace MonoidM1

/-- The multiplicative identity of `MonoidM1` is `.one`. -/
@[simp, grind =] theorem one_eq : (1 : MonoidM1) = .one := rfl
/-- Left multiplication by `.one` on `MonoidM1`. -/
@[simp, grind =] theorem one_mul (m : MonoidM1) : .one * m = m := by cases m <;> rfl
/-- Right multiplication by `.one` on `MonoidM1`. -/
@[simp, grind =] theorem mul_one (m : MonoidM1) : m * .one = m := by cases m <;> rfl
/-- Left absorption by `.zero` on `MonoidM1`. -/
@[simp, grind =] theorem zero_mul (m : MonoidM1) : .zero * m = .zero := by cases m <;> rfl
/-- Right absorption by `.zero` on `MonoidM1`. -/
@[simp, grind =] theorem mul_zero (m : MonoidM1) : m * .zero = .zero := by cases m <;> rfl
/-- Involution identity `.negOne * .negOne = .one` in `MonoidM1`. -/
@[simp, grind =] theorem negOne_mul_negOne : MonoidM1.negOne * .negOne = .one := rfl
/-- Characterization of units in `MonoidM1`: `.one` and `.negOne` are the units. -/
@[simp, grind =] theorem isUnit_iff {m : MonoidM1} : IsUnit m ↔ m = .one ∨ m = .negOne := by
  cases m with
  | one => exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ isUnit_one⟩
  | negOne => exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨⟨.negOne, .negOne, rfl, rfl⟩, rfl⟩⟩
  | zero =>
    refine ⟨fun ⟨⟨u0, v, huv, _⟩, hu⟩ ↦ ?_, fun h ↦ nomatch h⟩
    dsimp at hu; subst hu; cases v <;> cases huv
end MonoidM1

/-- The element `MonoidM1.negOne` is a unit of `MonoidM1`. -/
theorem isUnit_monoidM1_negOne : IsUnit MonoidM1.negOne := by simp
/-- The absorbing element `MonoidM1.zero` is not a unit of `MonoidM1`. -/
theorem not_isUnit_monoidM1_zero : ¬ IsUnit MonoidM1.zero := by simp
/-- `MonoidM1` is not a group: it possesses a non-unit element. -/
theorem exists_not_isUnit_monoidM1 : ∃ m : MonoidM1, ¬ IsUnit m := ⟨.zero, not_isUnit_monoidM1_zero⟩

/-! ### Section 4.2: Monoid $M_2$ (idempotent and zero) -/

/-- The order-3 commutative idempotent monoid $M_2 = \{1, a, 0\}$ with $a^2 = a$ and two-sided
absorbing element $0$. -/
inductive MonoidM2
  /-- Multiplicative identity $1$. -/
  | one
  /-- Non-zero, non-unit idempotent element $a$. -/
  | a
  /-- Two-sided absorbing element $0$. -/
  | zero
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance enumerating `MonoidM2` as `{.one, .a, .zero}`. -/
instance instFintypeMonoidM2 : Fintype MonoidM2 where
  elems := {.one, .a, .zero}
  complete x := by cases x <;> simp

/-- `MonoidM2` has cardinality `3`. -/
@[simp] theorem card_monoidM2 : Fintype.card MonoidM2 = 3 := by decide
/-- Explicit `Finset.univ` enumeration of `MonoidM2`. -/
theorem univ_monoidM2 : (Finset.univ : Finset MonoidM2) = {.one, .a, .zero} := rfl

/-- Commutative monoid structure on `MonoidM2`. -/
instance instCommMonoidMonoidM2 : CommMonoid MonoidM2 where
  one := .one
  mul | .one, y => y | x, .one => x | .zero, _ => .zero | _, .zero => .zero | .a, .a => .a
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl

namespace MonoidM2

/-- The multiplicative identity of `MonoidM2` is `.one`. -/
@[simp, grind =] theorem one_eq : (1 : MonoidM2) = .one := rfl
/-- Left multiplication by `.one` on `MonoidM2`. -/
@[simp, grind =] theorem one_mul (m : MonoidM2) : .one * m = m := by cases m <;> rfl
/-- Right multiplication by `.one` on `MonoidM2`. -/
@[simp, grind =] theorem mul_one (m : MonoidM2) : m * .one = m := by cases m <;> rfl
/-- Left absorption by `.zero` on `MonoidM2`. -/
@[simp, grind =] theorem zero_mul (m : MonoidM2) : .zero * m = .zero := by cases m <;> rfl
/-- Right absorption by `.zero` on `MonoidM2`. -/
@[simp, grind =] theorem mul_zero (m : MonoidM2) : m * .zero = .zero := by cases m <;> rfl
/-- Idempotence `.a * .a = .a` in `MonoidM2`. -/
@[simp, grind =] theorem a_mul_a : MonoidM2.a * .a = .a := rfl
/-- Every element of `MonoidM2` is idempotent. -/
theorem mul_self (m : MonoidM2) : m * m = m := by cases m <;> rfl
/-- Characterization of units in `MonoidM2`: only `.one` is a unit. -/
@[simp, grind =] theorem isUnit_iff {m : MonoidM2} : IsUnit m ↔ m = .one :=
  isUnit_iff_eq_one_of_right (by cases m <;> decide)

end MonoidM2

/-- The idempotent element `MonoidM2.a` is not a unit of `MonoidM2`. -/
theorem not_isUnit_monoidM2_a : ¬ IsUnit MonoidM2.a := by simp
/-- The absorbing element `MonoidM2.zero` is not a unit of `MonoidM2`. -/
theorem not_isUnit_monoidM2_zero : ¬ IsUnit MonoidM2.zero := by simp
/-- `MonoidM2` is not a group: it possesses a non-unit element. -/
theorem exists_not_isUnit_monoidM2 : ∃ m : MonoidM2, ¬ IsUnit m := ⟨.a, not_isUnit_monoidM2_a⟩

/-! ### Section 4.3: Monoid $M_3$ (left-zero band $\{a, b\}$ with adjoined $1$) -/

/-- The order-3 non-commutative monoid $M_3 = \{1, a, b\}$ with $a^2 = a$, $b^2 = b$, $ab = a$,
and $ba = b$. -/
inductive MonoidM3
  /-- Multiplicative identity $1$. -/
  | one
  /-- First left-zero element $a$. -/
  | a
  /-- Second left-zero element $b$. -/
  | b
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance enumerating `MonoidM3` as `{.one, .a, .b}`. -/
instance instFintypeMonoidM3 : Fintype MonoidM3 where
  elems := {.one, .a, .b}
  complete x := by cases x <;> simp

/-- `MonoidM3` has cardinality `3`. -/
@[simp] theorem card_monoidM3 : Fintype.card MonoidM3 = 3 := by decide
/-- Explicit `Finset.univ` enumeration of `MonoidM3`. -/
theorem univ_monoidM3 : (Finset.univ : Finset MonoidM3) = {.one, .a, .b} := rfl

/-- Monoid structure on `MonoidM3` in which `.a` and `.b` are left-absorbing. -/
instance instMonoidMonoidM3 : Monoid MonoidM3 where
  one := .one
  mul | .one, y => y | .a, _ => .a | .b, _ => .b
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

namespace MonoidM3

/-- The multiplicative identity of `MonoidM3` is `.one`. -/
@[simp, grind =] theorem one_eq : (1 : MonoidM3) = .one := rfl
/-- Left multiplication by `.one` on `MonoidM3`. -/
@[simp, grind =] theorem one_mul (m : MonoidM3) : .one * m = m := by cases m <;> rfl
/-- Right multiplication by `.one` on `MonoidM3`. -/
@[simp, grind =] theorem mul_one (m : MonoidM3) : m * .one = m := by cases m <;> rfl
/-- Left absorption by `.a` on `MonoidM3`. -/
@[simp, grind =] theorem a_mul (m : MonoidM3) : .a * m = .a := rfl
/-- Left absorption by `.b` on `MonoidM3`. -/
@[simp, grind =] theorem b_mul (m : MonoidM3) : .b * m = .b := rfl
/-- Every element of `MonoidM3` is idempotent. -/
theorem mul_self (m : MonoidM3) : m * m = m := by cases m <;> rfl
/-- Characterization of units in `MonoidM3`: only `.one` is a unit. -/
@[simp, grind =] theorem isUnit_iff {m : MonoidM3} : IsUnit m ↔ m = .one :=
  isUnit_iff_eq_one_of_right (by cases m <;> decide)

end MonoidM3

/-- `MonoidM3` is non-commutative: `.a * .b ≠ .b * .a`. -/
theorem monoidM3_a_mul_b_ne_b_mul_a : MonoidM3.a * .b ≠ MonoidM3.b * .a := by decide
/-- The left-zero element `MonoidM3.a` is not a unit of `MonoidM3`. -/
theorem not_isUnit_monoidM3_a : ¬ IsUnit MonoidM3.a := by simp
/-- The left-zero element `MonoidM3.b` is not a unit of `MonoidM3`. -/
theorem not_isUnit_monoidM3_b : ¬ IsUnit MonoidM3.b := by simp
/-- `MonoidM3` is not a group: it possesses a non-unit element. -/
theorem exists_not_isUnit_monoidM3 : ∃ m : MonoidM3, ¬ IsUnit m := ⟨.a, not_isUnit_monoidM3_a⟩

/-! ### Section 4.4: Monoid $M_4$ (right-zero band $\{a, b\}$ with adjoined $1$) -/

/-- The order-3 non-commutative monoid $M_4 = \{1, a, b\}$ with $a^2 = a$, $b^2 = b$, $ab = b$,
and $ba = a$. -/
inductive MonoidM4
  /-- Multiplicative identity $1$. -/
  | one
  /-- First right-zero element $a$. -/
  | a
  /-- Second right-zero element $b$. -/
  | b
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance enumerating `MonoidM4` as `{.one, .a, .b}`. -/
instance instFintypeMonoidM4 : Fintype MonoidM4 where
  elems := {.one, .a, .b}
  complete x := by cases x <;> simp

/-- `MonoidM4` has cardinality `3`. -/
@[simp] theorem card_monoidM4 : Fintype.card MonoidM4 = 3 := by decide
/-- Explicit `Finset.univ` enumeration of `MonoidM4`. -/
theorem univ_monoidM4 : (Finset.univ : Finset MonoidM4) = {.one, .a, .b} := rfl

/-- Monoid structure on `MonoidM4` in which `.a` and `.b` are right-absorbing. -/
instance instMonoidMonoidM4 : Monoid MonoidM4 where
  one := .one
  mul | x, .one => x | _, .a => .a | _, .b => .b
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

namespace MonoidM4

/-- The multiplicative identity of `MonoidM4` is `.one`. -/
@[simp, grind =] theorem one_eq : (1 : MonoidM4) = .one := rfl
/-- Left multiplication by `.one` on `MonoidM4`. -/
@[simp, grind =] theorem one_mul (m : MonoidM4) : .one * m = m := by cases m <;> rfl
/-- Right multiplication by `.one` on `MonoidM4`. -/
@[simp, grind =] theorem mul_one (m : MonoidM4) : m * .one = m := by cases m <;> rfl
/-- Right absorption by `.a` on `MonoidM4`. -/
@[simp, grind =] theorem mul_a (m : MonoidM4) : m * .a = .a := by cases m <;> rfl
/-- Right absorption by `.b` on `MonoidM4`. -/
@[simp, grind =] theorem mul_b (m : MonoidM4) : m * .b = .b := by cases m <;> rfl
/-- Every element of `MonoidM4` is idempotent. -/
theorem mul_self (m : MonoidM4) : m * m = m := by cases m <;> rfl
/-- Characterization of units in `MonoidM4`: only `.one` is a unit. -/
@[simp, grind =] theorem isUnit_iff {m : MonoidM4} : IsUnit m ↔ m = .one :=
  isUnit_iff_eq_one_of_left (by cases m <;> decide)

end MonoidM4

/-- `MonoidM4` is non-commutative: `.a * .b ≠ .b * .a`. -/
theorem monoidM4_a_mul_b_ne_b_mul_a : MonoidM4.a * .b ≠ MonoidM4.b * .a := by decide

/-- Multiplicative equivalence identifying the opposite monoid `MonoidM3ᵐᵒᵖ` with `MonoidM4`. -/
def monoidM3OpMulEquivM4 : MonoidM3ᵐᵒᵖ ≃* MonoidM4 where
  toFun m := match m.unop with | .one => .one | .a => .a | .b => .b
  invFun m := match m with | .one => .op .one | .a => .op .a | .b => .op .b
  left_inv m := by rcases m with ⟨_ | _ | _⟩ <;> rfl
  right_inv m := by cases m <;> rfl
  map_mul' x y := by rcases x with ⟨_ | _ | _⟩ <;> rcases y with ⟨_ | _ | _⟩ <;> rfl

/-- Evaluation of `monoidM3OpMulEquivM4` on `MulOpposite.op .one`. -/
@[simp, grind =] theorem monoidM3OpMulEquivM4_op_one : monoidM3OpMulEquivM4 (.op .one) = .one := rfl
/-- Evaluation of `monoidM3OpMulEquivM4` on `MulOpposite.op .a`. -/
@[simp, grind =] theorem monoidM3OpMulEquivM4_op_a : monoidM3OpMulEquivM4 (.op .a) = .a := rfl
/-- Evaluation of `monoidM3OpMulEquivM4` on `MulOpposite.op .b`. -/
@[simp, grind =] theorem monoidM3OpMulEquivM4_op_b : monoidM3OpMulEquivM4 (.op .b) = .b := rfl
/-- Evaluation of `monoidM3OpMulEquivM4.symm` on `.one`. -/
@[simp, grind =] theorem monoidM3OpMulEquivM4_symm_one :
    monoidM3OpMulEquivM4.symm .one = .op .one := rfl
/-- Evaluation of `monoidM3OpMulEquivM4.symm` on `.a`. -/
@[simp, grind =] theorem monoidM3OpMulEquivM4_symm_a : monoidM3OpMulEquivM4.symm .a = .op .a := rfl
/-- Evaluation of `monoidM3OpMulEquivM4.symm` on `.b`. -/
@[simp, grind =] theorem monoidM3OpMulEquivM4_symm_b : monoidM3OpMulEquivM4.symm .b = .op .b := rfl
/-- The right-zero element `MonoidM4.a` is not a unit of `MonoidM4`. -/
theorem not_isUnit_monoidM4_a : ¬ IsUnit MonoidM4.a := by simp
/-- The right-zero element `MonoidM4.b` is not a unit of `MonoidM4`. -/
theorem not_isUnit_monoidM4_b : ¬ IsUnit MonoidM4.b := by simp
/-- `MonoidM4` is not a group: it possesses a non-unit element. -/
theorem exists_not_isUnit_monoidM4 : ∃ m : MonoidM4, ¬ IsUnit m := ⟨.a, not_isUnit_monoidM4_a⟩

/-! ### Section 4.5: Monoid $M_5$ (null extension with adjoined $1$) -/

/-- The order-3 commutative monoid $M_5 = \{1, a, b\}$ in which $b$ is absorbing and $a^2 = b$. -/
inductive MonoidM5
  /-- Multiplicative identity $1$. -/
  | one
  /-- Non-idempotent generator $a$ satisfying $a^2 = b$. -/
  | a
  /-- Two-sided absorbing element $b$. -/
  | b
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance enumerating `MonoidM5` as `{.one, .a, .b}`. -/
instance instFintypeMonoidM5 : Fintype MonoidM5 where
  elems := {.one, .a, .b}
  complete x := by cases x <;> simp

/-- `MonoidM5` has cardinality `3`. -/
@[simp] theorem card_monoidM5 : Fintype.card MonoidM5 = 3 := by decide
/-- Explicit `Finset.univ` enumeration of `MonoidM5`. -/
theorem univ_monoidM5 : (Finset.univ : Finset MonoidM5) = {.one, .a, .b} := rfl

/-- Commutative monoid structure on `MonoidM5`. -/
instance instCommMonoidMonoidM5 : CommMonoid MonoidM5 where
  one := .one
  mul | .one, y => y | x, .one => x | .b, _ => .b | _, .b => .b | .a, .a => .b
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl

namespace MonoidM5

/-- The multiplicative identity of `MonoidM5` is `.one`. -/
@[simp, grind =] theorem one_eq : (1 : MonoidM5) = .one := rfl
/-- Left multiplication by `.one` on `MonoidM5`. -/
@[simp, grind =] theorem one_mul (m : MonoidM5) : .one * m = m := by cases m <;> rfl
/-- Right multiplication by `.one` on `MonoidM5`. -/
@[simp, grind =] theorem mul_one (m : MonoidM5) : m * .one = m := by cases m <;> rfl
/-- Left absorption by `.b` on `MonoidM5`. -/
@[simp, grind =] theorem b_mul (m : MonoidM5) : .b * m = .b := by cases m <;> rfl
/-- Right absorption by `.b` on `MonoidM5`. -/
@[simp, grind =] theorem mul_b (m : MonoidM5) : m * .b = .b := by cases m <;> rfl
/-- Nilpotence-to-zero law `.a * .a = .b` in `MonoidM5`. -/
@[simp, grind =] theorem a_mul_a : MonoidM5.a * .a = .b := rfl
/-- Characterization of units in `MonoidM5`: only `.one` is a unit. -/
@[simp, grind =] theorem isUnit_iff {m : MonoidM5} : IsUnit m ↔ m = .one :=
  isUnit_iff_eq_one_of_right (by cases m <;> decide)

end MonoidM5

/-- The element `MonoidM5.a` is not a unit of `MonoidM5`. -/
theorem not_isUnit_monoidM5_a : ¬ IsUnit MonoidM5.a := by simp
/-- The absorbing element `MonoidM5.b` is not a unit of `MonoidM5`. -/
theorem not_isUnit_monoidM5_b : ¬ IsUnit MonoidM5.b := by simp
/-- `MonoidM5` is not a group: it possesses a non-unit element. -/
theorem exists_not_isUnit_monoidM5 : ∃ m : MonoidM5, ¬ IsUnit m := ⟨.a, not_isUnit_monoidM5_a⟩

/-! ### Section 4.6: Monoid $M_6$ ($\{1\} \sqcup \mathbb{Z}_2$) -/

/-- The order-3 commutative monoid $M_6 = \{1, a, b\}$ obtained by adjoining a new external
identity $1$ to $\mathbb{Z}_2 = \{a, b\}$, with $a^2 = a$, $b^2 = a$, and $ab = ba = b$. -/
inductive MonoidM6
  /-- External multiplicative identity $1$. -/
  | one
  /-- Identity element $a$ of the $\mathbb{Z}_2$ ideal $\{a, b\}$. -/
  | a
  /-- Involution element $b$ of $\{a, b\}$ satisfying $b^2 = a$ and $ab = ba = b$. -/
  | b
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance enumerating `MonoidM6` as `{.one, .a, .b}`. -/
instance instFintypeMonoidM6 : Fintype MonoidM6 where
  elems := {.one, .a, .b}
  complete x := by cases x <;> simp

/-- `MonoidM6` has cardinality `3`. -/
@[simp] theorem card_monoidM6 : Fintype.card MonoidM6 = 3 := by decide
/-- Explicit `Finset.univ` enumeration of `MonoidM6`. -/
theorem univ_monoidM6 : (Finset.univ : Finset MonoidM6) = {.one, .a, .b} := rfl

/-- Commutative monoid structure on `MonoidM6`. -/
instance instCommMonoidMonoidM6 : CommMonoid MonoidM6 where
  one := .one
  mul
    | .one, y => y | x, .one => x
    | .a, .a => .a | .a, .b => .b | .b, .a => .b | .b, .b => .a
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl

namespace MonoidM6

/-- The multiplicative identity of `MonoidM6` is `.one`. -/
@[simp, grind =] theorem one_eq : (1 : MonoidM6) = .one := rfl
/-- Left multiplication by `.one` on `MonoidM6`. -/
@[simp, grind =] theorem one_mul (m : MonoidM6) : .one * m = m := by cases m <;> rfl
/-- Right multiplication by `.one` on `MonoidM6`. -/
@[simp, grind =] theorem mul_one (m : MonoidM6) : m * .one = m := by cases m <;> rfl
/-- Idempotence `.a * .a = .a` in `MonoidM6`. -/
@[simp, grind =] theorem a_mul_a : MonoidM6.a * .a = .a := rfl
/-- Product `.a * .b = .b` in `MonoidM6`. -/
@[simp, grind =] theorem a_mul_b : MonoidM6.a * .b = .b := rfl
/-- Product `.b * .a = .b` in `MonoidM6`. -/
@[simp, grind =] theorem b_mul_a : MonoidM6.b * .a = .b := rfl
/-- Involution product `.b * .b = .a` in `MonoidM6`. -/
@[simp, grind =] theorem b_mul_b : MonoidM6.b * .b = .a := rfl
/-- Characterization of units in `MonoidM6`: only `.one` is a unit. -/
@[simp, grind =] theorem isUnit_iff {m : MonoidM6} : IsUnit m ↔ m = .one :=
  isUnit_iff_eq_one_of_right (by cases m <;> decide)

end MonoidM6

/-- The idempotent element `MonoidM6.a` is not a unit of `MonoidM6`. -/
theorem not_isUnit_monoidM6_a : ¬ IsUnit MonoidM6.a := by simp
/-- The element `MonoidM6.b` is not a unit of `MonoidM6`. -/
theorem not_isUnit_monoidM6_b : ¬ IsUnit MonoidM6.b := by simp
/-- `MonoidM6` is not a group: it possesses a non-unit element. -/
theorem exists_not_isUnit_monoidM6 : ∃ m : MonoidM6, ¬ IsUnit m := ⟨.a, not_isUnit_monoidM6_a⟩

/-! ### Pairwise non-isomorphism of $M_1, \dots, M_6$ (`15` theorems) -/

private lemma isEmpty_mulEquiv_of_comm_left {M N : Type*} [CommMonoid M] [Monoid N]
    {x y : N} (hne : x * y ≠ y * x) : IsEmpty (M ≃* N) :=
  ⟨fun e ↦ hne (by rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← map_mul, mul_comm,
    map_mul])⟩

private lemma isEmpty_mulEquiv_of_comm_right {M N : Type*} [Monoid M] [CommMonoid N]
    {x y : M} (hne : x * y ≠ y * x) : IsEmpty (M ≃* N) :=
  ⟨fun e ↦ hne (e.injective (by rw [map_mul, mul_comm, ← map_mul]))⟩

private lemma isEmpty_mulEquiv_of_nontrivial_involution {M N : Type*} [Monoid M] [Monoid N]
    {x : M} (hx1 : x ≠ 1) (hxx : x * x = 1) (hN : ∀ y : N, y * y = 1 → y = 1) :
    IsEmpty (M ≃* N) :=
  ⟨fun e ↦ hx1 <| e.injective <| by
    rw [map_one]; exact hN (e x) (by rw [← map_mul, hxx, map_one])⟩

private lemma isEmpty_mulEquiv_of_idempotent {M N : Type*} [Monoid M] [Monoid N]
    (hidem : ∀ x : M, x * x = x) {y : N} (hy : y * y ≠ y) : IsEmpty (M ≃* N) :=
  ⟨fun e ↦ hy (by rw [← e.apply_symm_apply y, ← map_mul, hidem])⟩

/-- `MonoidM1` and `MonoidM2` are not multiplicatively isomorphic. -/
theorem isEmpty_monoidM1_mulEquiv_monoidM2 : IsEmpty (MonoidM1 ≃* MonoidM2) :=
  isEmpty_mulEquiv_of_nontrivial_involution (x := .negOne) (by decide) rfl
    (fun y hy ↦ by cases y <;> first | rfl | cases hy)
/-- `MonoidM1` and `MonoidM3` are not multiplicatively isomorphic. -/
theorem isEmpty_monoidM1_mulEquiv_monoidM3 : IsEmpty (MonoidM1 ≃* MonoidM3) :=
  isEmpty_mulEquiv_of_comm_left monoidM3_a_mul_b_ne_b_mul_a
/-- `MonoidM1` and `MonoidM4` are not multiplicatively isomorphic. -/
theorem isEmpty_monoidM1_mulEquiv_monoidM4 : IsEmpty (MonoidM1 ≃* MonoidM4) :=
  isEmpty_mulEquiv_of_comm_left monoidM4_a_mul_b_ne_b_mul_a
/-- `MonoidM1` and `MonoidM5` are not multiplicatively isomorphic. -/
theorem isEmpty_monoidM1_mulEquiv_monoidM5 : IsEmpty (MonoidM1 ≃* MonoidM5) :=
  isEmpty_mulEquiv_of_nontrivial_involution (x := .negOne) (by decide) rfl
    (fun y hy ↦ by cases y <;> first | rfl | cases hy)
/-- `MonoidM1` and `MonoidM6` are not multiplicatively isomorphic. -/
theorem isEmpty_monoidM1_mulEquiv_monoidM6 : IsEmpty (MonoidM1 ≃* MonoidM6) :=
  isEmpty_mulEquiv_of_nontrivial_involution (x := .negOne) (by decide) rfl
    (fun y hy ↦ by cases y <;> first | rfl | cases hy)
/-- `MonoidM2` and `MonoidM3` are not multiplicatively isomorphic. -/
theorem isEmpty_monoidM2_mulEquiv_monoidM3 : IsEmpty (MonoidM2 ≃* MonoidM3) :=
  isEmpty_mulEquiv_of_comm_left monoidM3_a_mul_b_ne_b_mul_a
/-- `MonoidM2` and `MonoidM4` are not multiplicatively isomorphic. -/
theorem isEmpty_monoidM2_mulEquiv_monoidM4 : IsEmpty (MonoidM2 ≃* MonoidM4) :=
  isEmpty_mulEquiv_of_comm_left monoidM4_a_mul_b_ne_b_mul_a
/-- `MonoidM2` and `MonoidM5` are not multiplicatively isomorphic. -/
theorem isEmpty_monoidM2_mulEquiv_monoidM5 : IsEmpty (MonoidM2 ≃* MonoidM5) :=
  isEmpty_mulEquiv_of_idempotent MonoidM2.mul_self (y := .a) (by decide)
/-- `MonoidM2` and `MonoidM6` are not multiplicatively isomorphic. -/
theorem isEmpty_monoidM2_mulEquiv_monoidM6 : IsEmpty (MonoidM2 ≃* MonoidM6) :=
  isEmpty_mulEquiv_of_idempotent MonoidM2.mul_self (y := .b) (by decide)

/-- `MonoidM3` and `MonoidM4` are not multiplicatively isomorphic. -/
theorem isEmpty_monoidM3_mulEquiv_monoidM4 : IsEmpty (MonoidM3 ≃* MonoidM4) :=
  ⟨fun e ↦ by
    have hb1 : e .b ≠ .one := fun h ↦ nomatch e.injective (h.trans e.map_one.symm)
    have hmul : e .a * e .b = e .b := by
      rcases h : e .b with _ | _ | _
      · exact absurd h hb1
      · exact MonoidM4.mul_a (e .a)
      · exact MonoidM4.mul_b (e .a)
    exact nomatch e.injective ((e.map_mul .a .b).trans hmul)⟩

/-- `MonoidM3` and `MonoidM5` are not multiplicatively isomorphic. -/
theorem isEmpty_monoidM3_mulEquiv_monoidM5 : IsEmpty (MonoidM3 ≃* MonoidM5) :=
  isEmpty_mulEquiv_of_comm_right monoidM3_a_mul_b_ne_b_mul_a
/-- `MonoidM3` and `MonoidM6` are not multiplicatively isomorphic. -/
theorem isEmpty_monoidM3_mulEquiv_monoidM6 : IsEmpty (MonoidM3 ≃* MonoidM6) :=
  isEmpty_mulEquiv_of_comm_right monoidM3_a_mul_b_ne_b_mul_a
/-- `MonoidM4` and `MonoidM5` are not multiplicatively isomorphic. -/
theorem isEmpty_monoidM4_mulEquiv_monoidM5 : IsEmpty (MonoidM4 ≃* MonoidM5) :=
  isEmpty_mulEquiv_of_comm_right monoidM4_a_mul_b_ne_b_mul_a
/-- `MonoidM4` and `MonoidM6` are not multiplicatively isomorphic. -/
theorem isEmpty_monoidM4_mulEquiv_monoidM6 : IsEmpty (MonoidM4 ≃* MonoidM6) :=
  isEmpty_mulEquiv_of_comm_right monoidM4_a_mul_b_ne_b_mul_a

/-- `MonoidM5` and `MonoidM6` are not multiplicatively isomorphic. -/
theorem isEmpty_monoidM5_mulEquiv_monoidM6 : IsEmpty (MonoidM5 ≃* MonoidM6) :=
  ⟨fun e ↦ by
    have habs : ∀ z : MonoidM6, e .b * z = e .b := fun z ↦ by
      rw [← e.apply_symm_apply z, ← map_mul, MonoidM5.b_mul]
    rcases h : e .b with _ | _ | _
    · have := habs .a; rw [h] at this; cases this
    · have := habs .b; rw [h] at this; cases this
    · have := habs .b; rw [h] at this; cases this⟩

/-! ### Section 4: Exhaustive classification of non-group monoids of order 3 -/

private def mulTable (p11 p12 p21 p22 i j : Fin 3) : Fin 3 :=
  if i = 0 then j else if j = 0 then i
  else if i = 1 then (if j = 1 then p11 else p12) else (if j = 1 then p21 else p22)
private def assocAt (p11 p12 p21 p22 i j k : Fin 3) : Bool :=
  mulTable p11 p12 p21 p22 (mulTable p11 p12 p21 p22 i j) k ==
    mulTable p11 p12 p21 p22 i (mulTable p11 p12 p21 p22 j k)
private def isAssocQuad (p11 p12 p21 p22 : Fin 3) : Bool :=
  assocAt p11 p12 p21 p22 1 1 1 && assocAt p11 p12 p21 p22 1 1 2 &&
  assocAt p11 p12 p21 p22 1 2 1 && assocAt p11 p12 p21 p22 1 2 2 &&
  assocAt p11 p12 p21 p22 2 1 1 && assocAt p11 p12 p21 p22 2 1 2 &&
  assocAt p11 p12 p21 p22 2 2 1 && assocAt p11 p12 p21 p22 2 2 2
private def eqQuad (a b c d x y z w : Fin 3) : Bool := a == x && b == y && c == z && d == w
private def isValidQuad (a b c d : Fin 3) : Bool :=
  eqQuad a b c d 2 0 0 1 || eqQuad a b c d 0 2 2 2 || eqQuad a b c d 1 1 1 0 ||
  eqQuad a b c d 1 2 2 2 || eqQuad a b c d 1 1 1 2 || eqQuad a b c d 1 1 2 2 ||
  eqQuad a b c d 1 2 1 2 || eqQuad a b c d 2 2 2 2 || eqQuad a b c d 1 1 1 1 ||
  eqQuad a b c d 1 2 2 1 || eqQuad a b c d 2 1 1 2
private lemma quad_classification :
    ∀ p11 p12 p21 p22 : Fin 3,
      isAssocQuad p11 p12 p21 p22 = true → isValidQuad p11 p12 p21 p22 = true := by decide

private def mkMulEquivOfTable {M N : Type*} [Monoid M] [Monoid N]
    (e : M ≃ Fin 3) (f : Fin 3 ≃ N) (p11 p12 p21 p22 : Fin 3)
    (hmul : ∀ i j : Fin 3, e (e.symm i * e.symm j) = mulTable p11 p12 p21 p22 i j)
    (hf : ∀ i j : Fin 3, f (mulTable p11 p12 p21 p22 i j) = f i * f j) : M ≃* N where
  toEquiv := e.trans f
  map_mul' a b := by
    have h1 := congrArg f (hmul (e a) (e b))
    rw [e.symm_apply_apply, e.symm_apply_apply] at h1; exact h1.trans (hf (e a) (e b))

private def mkFin3Equiv {N : Type*} (c0 c1 c2 : N) (inv : N → Fin 3)
    (h0 : inv c0 = 0) (h1 : inv c1 = 1) (h2 : inv c2 = 2)
    (hr : ∀ x : N, (match (inv x).val with | 0 => c0 | 1 => c1 | _ => c2) = x) : Fin 3 ≃ N where
  toFun i := match i.val with | 0 => c0 | 1 => c1 | _ => c2
  invFun := inv
  left_inv i := by
    rcases i with ⟨_ | _ | _ | _, hi⟩
    · exact h0
    · exact h1
    · exact h2
    · omega
  right_inv := hr

private def fin3EquivM1 : Fin 3 ≃ MonoidM1 := mkFin3Equiv .one .negOne .zero
  (fun | .one => 0 | .negOne => 1 | .zero => 2) rfl rfl rfl (fun x ↦ by cases x <;> rfl)
private def fin3EquivM2 : Fin 3 ≃ MonoidM2 := mkFin3Equiv .one .a .zero
  (fun | .one => 0 | .a => 1 | .zero => 2) rfl rfl rfl (fun x ↦ by cases x <;> rfl)
private def fin3EquivM3 : Fin 3 ≃ MonoidM3 := mkFin3Equiv .one .a .b
  (fun | .one => 0 | .a => 1 | .b => 2) rfl rfl rfl (fun x ↦ by cases x <;> rfl)
private def fin3EquivM4 : Fin 3 ≃ MonoidM4 := mkFin3Equiv .one .a .b
  (fun | .one => 0 | .a => 1 | .b => 2) rfl rfl rfl (fun x ↦ by cases x <;> rfl)
private def fin3EquivM5 : Fin 3 ≃ MonoidM5 := mkFin3Equiv .one .a .b
  (fun | .one => 0 | .a => 1 | .b => 2) rfl rfl rfl (fun x ↦ by cases x <;> rfl)
private def fin3EquivM6 : Fin 3 ≃ MonoidM6 := mkFin3Equiv .one .a .b
  (fun | .one => 0 | .a => 1 | .b => 2) rfl rfl rfl (fun x ↦ by cases x <;> rfl)

/-- Exhaustive classification of non-group monoids of order `3`: every finite monoid of cardinality
`3` possessing a non-unit element is multiplicatively isomorphic to one of `MonoidM1`, `MonoidM2`,
`MonoidM3`, `MonoidM4`, `MonoidM5`, or `MonoidM6`. -/
theorem orderThreeMonoid_classification {M : Type*} [Monoid M] [Fintype M]
    (hcard : Fintype.card M = 3) (hng : ∃ m : M, ¬ IsUnit m) :
    Nonempty (M ≃* MonoidM1) ∨ Nonempty (M ≃* MonoidM2) ∨ Nonempty (M ≃* MonoidM3) ∨
      Nonempty (M ≃* MonoidM4) ∨ Nonempty (M ≃* MonoidM5) ∨ Nonempty (M ≃* MonoidM6) := by
  classical
  let e0 : M ≃ Fin 3 := Fintype.equivFinOfCardEq hcard
  let e : M ≃ Fin 3 := e0.trans (Equiv.swap (e0 1) 0)
  have he1 : e 1 = 0 := by simp [e]
  have he0 : e.symm 0 = 1 := by rw [← he1, e.symm_apply_apply]
  let p11 : Fin 3 := e (e.symm 1 * e.symm 1)
  let p12 : Fin 3 := e (e.symm 1 * e.symm 2)
  let p21 : Fin 3 := e (e.symm 2 * e.symm 1)
  let p22 : Fin 3 := e (e.symm 2 * e.symm 2)
  have htab : ∀ i j : Fin 3, e (e.symm i * e.symm j) = mulTable p11 p12 p21 p22 i j := by
    intro i j; rcases i with ⟨_ | _ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _ | _, hj⟩
    all_goals try omega
    all_goals simp [mulTable, he0, he1, p11, p12, p21, p22]
  have htabSymm : ∀ i j : Fin 3,
      e.symm (mulTable p11 p12 p21 p22 i j) = e.symm i * e.symm j := fun i j ↦ by
    rw [← htab, e.symm_apply_apply]
  have hassocPt : ∀ i j k : Fin 3, assocAt p11 p12 p21 p22 i j k = true := fun i j k ↦ by
    simp only [assocAt, beq_iff_eq]; rw [← htab, htabSymm, ← htab, htabSymm, mul_assoc]
  have hv : isValidQuad p11 p12 p21 p22 = true := quad_classification p11 p12 p21 p22 <| by
    simp only [isAssocQuad, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨hassocPt 1 1 1, hassocPt 1 1 2⟩, hassocPt 1 2 1⟩, hassocPt 1 2 2⟩,
      hassocPt 2 1 1⟩, hassocPt 2 1 2⟩, hassocPt 2 2 1⟩, hassocPt 2 2 2⟩
  simp only [isValidQuad, eqQuad, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
  rcases hv with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    rcases h with ⟨⟨⟨hp11, hp12⟩, hp21⟩, hp22⟩ <;> rw [hp11, hp12, hp21, hp22] at htab
  · exfalso
    obtain ⟨m, hm⟩ := hng
    have h12 : e.symm 1 * e.symm 2 = 1 := e.injective ((htab 1 2).trans he1.symm)
    have h21 : e.symm 2 * e.symm 1 = 1 := e.injective ((htab 2 1).trans he1.symm)
    rcases hi : e m with ⟨_ | _ | _ | _, hlt⟩
    · exact hm ((e.symm_apply_apply m ▸ congrArg e.symm hi).trans he0 ▸ isUnit_one)
    · exact hm ((e.symm_apply_apply m ▸ congrArg e.symm hi) ▸ ⟨⟨e.symm 1, e.symm 2, h12, h21⟩, rfl⟩)
    · exact hm ((e.symm_apply_apply m ▸ congrArg e.symm hi) ▸ ⟨⟨e.symm 2, e.symm 1, h21, h12⟩, rfl⟩)
    · omega
  · exact Or.inl ⟨mkMulEquivOfTable e fin3EquivM1 0 2 2 2 htab (by decide)⟩
  · exact Or.inl ⟨mkMulEquivOfTable e ((Equiv.swap 1 2).trans fin3EquivM1) 1 1 1 0 htab (by decide)⟩
  · exact Or.inr <| Or.inl ⟨mkMulEquivOfTable e fin3EquivM2 1 2 2 2 htab (by decide)⟩
  · exact Or.inr <| Or.inl
      ⟨mkMulEquivOfTable e ((Equiv.swap 1 2).trans fin3EquivM2) 1 1 1 2 htab (by decide)⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨mkMulEquivOfTable e fin3EquivM3 1 1 2 2 htab (by decide)⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨mkMulEquivOfTable e fin3EquivM4 1 2 1 2 htab (by decide)⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨mkMulEquivOfTable e fin3EquivM5 2 2 2 2 htab (by decide)⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨mkMulEquivOfTable e ((Equiv.swap 1 2).trans fin3EquivM5) 1 1 1 1 htab (by decide)⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
      ⟨mkMulEquivOfTable e fin3EquivM6 1 2 2 1 htab (by decide)⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
      ⟨mkMulEquivOfTable e ((Equiv.swap 1 2).trans fin3EquivM6) 2 1 1 2 htab (by decide)⟩

/-- Cardinality-via-`Nat.card` version of `orderThreeMonoid_classification`: every monoid with
`Nat.card M = 3` possessing a non-unit element is multiplicatively isomorphic to one of
`MonoidM1` through `MonoidM6`. -/
theorem orderThreeMonoid_classification_natCard {M : Type*} [Monoid M]
    (hcard : Nat.card M = 3) (hng : ∃ m : M, ¬ IsUnit m) :
    Nonempty (M ≃* MonoidM1) ∨ Nonempty (M ≃* MonoidM2) ∨ Nonempty (M ≃* MonoidM3) ∨
      Nonempty (M ≃* MonoidM4) ∨ Nonempty (M ≃* MonoidM5) ∨ Nonempty (M ≃* MonoidM6) := by
  have : Finite M := Nat.finite_of_card_ne_zero (by omega)
  cases nonempty_fintype M
  rw [Nat.card_eq_fintype_card] at hcard
  exact orderThreeMonoid_classification hcard hng

end Papers.arxiv_2607_22946
