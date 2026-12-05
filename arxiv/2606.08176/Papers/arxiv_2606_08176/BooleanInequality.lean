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
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2606_08176.SwapAlgebras

/-!
# Sets with a Boolean Inequality and Boolean Complemented Subsets

Section 8 of Daniel Misselbeck-Wessel and Iosif Petrakis, *Constructive Stone representations
for separated swap and Boolean algebras* (`arXiv:2606.08176`), formalized under standard Lean
axioms.

## Main declarations

- `MinBoolIneqSet`, `BoolIneqSet`: minimal-logic sets with a Boolean inequality (extending `BSet`
  without `Ineq1`, witnessed satisfiable on `unitMinBoolIneqSet`) and intuitionistic sets with a
  Boolean inequality (extending `SetExtIneq`), together with local top `topX`, local bottom
  `botX`, local weak negation `negX`, disjunctive syllogism `BoolIneqSet.or_resolve_left`, and
  forgetful bridges from `SwapAlgebra` and `SetoidBooleanAlgebra`.
- `natBoolIneq`, `twoBoolIneq`, `botNat_imp_ineq_self`, `botNat_imp_zero_eq`,
  `botNat_imp_all_eq`, `botNat_imp_all_ineq`, `semiring_all_ineq_of_zero_eq_one`,
  `MinBoolIneqSet.complete_of_mul`: Boolean inequalities on `ℕ` and `𝔻2`, minimal-logic
  consequences of `⊥_ℕ` by induction and by multiplication, and the semiring generalization.
- `MinBoolIneqSet.IsComplete`, `BoolIneqSet.IsComplete`, `extSetNatBoolIneq`,
  `complSetNatBoolIneq`: completeness of Boolean inequalities, Boolean inequalities on `ℰ(ℕ)` and
  `ℰ^)( (ℕ)`, and inhabited-only minimal-logic completeness of extensional and complemented
  subsets.
- `intBoolIneq`, `ratBoolIneq`, `natToRatBoolIneq`, `realBoolIneq`, `MinBoolIneqSet.diagProd`,
  `BoolIneqSet.diagProd`: complete Boolean inequalities on `ℤ`, `ℚ`, `𝔽(ℕ, ℚ)`, and `ℝ`,
  equivalence of their local bottoms and tops with those of `ℕ`, diagonal products `X × X`, and
  failure of `(bool_2)` on heterogeneous products `X × Y`.
- `ComplSet.IsBoolean`, `MinComplSet`, `boolComplExtSet`, `boolComplSwapAlgebraII`: Boolean
  complemented subsets, minimal-logic characterization of completeness and closure under `-`,
  `⊔`, `⊓`, and `-`, minimal-logic identity `A¹ ∩ A⁰ = ⦰_X`, and the type-`(II)` swap algebra of
  Boolean complemented subsets of a complete `BoolIneqSet`.

## Source correspondence

- Section 8: Definition 8.1, Example 8.2, Lemma 8.3, Remark 8.4, Definition 8.5, Proposition 8.6,
  Proposition 8.7, Definition 8.8, and Proposition 8.9.

## Minimal-logic remarks

In Definition 8.1, a set with a Boolean inequality omits `Ineq1` so that implications from `⊥_X`
hold within minimal logic, whereas Proposition 8.9 invokes `ℰ^)( (X)` and `(X, ⦰_X)` from
Sections 2–3 where `Ineq1` was used to establish strong disjointness `X )( ⦰_X`. Without `Ineq1`,
completeness (`⊥_X → ∀ x, x ≠_X x`) does not imply `X )( ⦰_X` (witnessed below on
`eqIneqMinBoolIneqSet`), whereas `(X, ⦰_X)` as an extensional pair still characterizes
completeness and all minimal-logic parts of Proposition 8.9 hold on `MinBoolIneqSet` without
`False.elim`, with `x ≠_X x` and `x =_X x` yielding `⊥_X` via `(bool_2)` in part (iv).
-/

@[expose] public section
namespace Papers.arxiv_2606_08176
universe u v

/-! ### Minimal-logic and intuitionistic sets with a Boolean inequality -/

/-- Minimal-logic set with a Boolean inequality `(X, =_X, ≠_X, 0_X, 1_X)` over a Bishop set,
omitting `Ineq1` so that implications from `0_X =_X 1_X` avoid `False.elim`. -/
structure MinBoolIneqSet : Type (u + 1) extends BSet.{u} where
  /-- Symmetric, extensional binary relation `x ≠_X y` on `carrier`. -/
  ineq : carrier → carrier → Prop
  /-- Symmetry of `≠_X` (`Ineq4`). -/
  ineq_symm' : Ineq4 toBSet ineq
  /-- Extensionality of `≠_X` with respect to `=_X` (`Ineq2`). -/
  ineq_ext' : Ineq2 toBSet ineq
  /-- Distinguished Boolean zero element `0_X`. -/
  zero : carrier
  /-- Distinguished Boolean unit element `1_X`. -/
  one : carrier
  /-- First Boolean inequality axiom `0_X ≠_X 1_X` (`bool_1`). -/
  bool1 : ineq zero one
  /-- Second Boolean inequality axiom `x =_X y → x ≠_X y → 0_X =_X 1_X` (`bool_2`). -/
  bool2 : ∀ ⦃x y : carrier⦄, toBSet.eqv x y → ineq x y → toBSet.eqv zero one

/-- Coercion from `MinBoolIneqSet` to its underlying carrier type. -/
instance instCoeSortMinBoolIneqSet : CoeSort MinBoolIneqSet.{u} (Type u) := ⟨fun X ↦ X.carrier⟩
/-- Every `MinBoolIneqSet` is inhabited by its Boolean zero `0_X`. -/
instance instNonemptyMinBoolIneqSet (X : MinBoolIneqSet.{u}) : Nonempty X := ⟨X.zero⟩

section MinBoolIneqSetAPI
variable (X : MinBoolIneqSet.{u})
/-- Symmetry of `≠_X` on a `MinBoolIneqSet`. -/
@[symm] theorem MinBoolIneqSet.ineq_symm {X : MinBoolIneqSet.{u}} {x y : X}
    (h : X.ineq x y) : X.ineq y x := X.ineq_symm' h
/-- Setoid congruence of `≠_X` on a `MinBoolIneqSet`. -/
theorem MinBoolIneqSet.ineq_congr {X : MinBoolIneqSet.{u}} {x x' y y' : X}
    (hx : X.eqv x x') (hy : X.eqv y y') (h : X.ineq x y) : X.ineq x' y' := X.ineq_ext' hx hy h
/-- Local top `⊤_X := (0_X ≠_X 1_X)` within `X`. -/
def MinBoolIneqSet.topX : Prop := X.ineq X.zero X.one
/-- Local bottom `⊥_X := (0_X =_X 1_X)` within `X`. -/
def MinBoolIneqSet.botX : Prop := X.eqv X.zero X.one
/-- Local weak negation `¬_X P := (P → ⊥_X)` within `X`. -/
def MinBoolIneqSet.negX (P : Prop) : Prop := P → X.botX
/-- The local top `⊤_X` holds unconditionally by `bool1`. -/
theorem MinBoolIneqSet.topX_holds : X.topX := X.bool1
/-- Any self-inequality `x ≠_X x` implies `⊥_X` in minimal logic via `bool2`. -/
theorem MinBoolIneqSet.botX_of_ineq_self {X : MinBoolIneqSet.{u}} {x : X}
    (h : X.ineq x x) : X.botX := X.bool2 (X.eqv_refl x) h
/-- Minimal-logic disjunctive syllogism `((P ∨ Q) ∧ ¬_X P) → Q` for propositions receiving `⊥_X`. -/
theorem MinBoolIneqSet.or_resolve_left_of_botX_imp {X : MinBoolIneqSet.{u}} {P Q : Prop}
    (hq : X.botX → Q) : (P ∨ Q) ∧ X.negX P → Q :=
  fun ⟨hpq, hnp⟩ ↦ hpq.elim (fun hp ↦ hq (hnp hp)) id
end MinBoolIneqSetAPI

/-- One-point `MinBoolIneqSet` with universal equality and inequality, witnessing that `botX` is
satisfiable so universally quantified implications from `MinBoolIneqSet.botX` avoid `False.elim`. -/
def unitMinBoolIneqSet : MinBoolIneqSet.{u} :=
  ⟨⟨PUnit.{u + 1}, ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun h ↦ h, fun h _ ↦ h⟩⟩⟩,
    fun _ _ ↦ True, fun _ _ h ↦ h, fun _ _ _ _ _ _ h ↦ h, PUnit.unit, PUnit.unit, trivial,
    fun _ _ _ _ ↦ trivial⟩

/-- The local bottom `botX` holds in `unitMinBoolIneqSet`. -/
theorem unitMinBoolIneqSet_botX : unitMinBoolIneqSet.{u}.botX := trivial

/-- Intuitionistic set with a Boolean inequality `(X, =_X, ≠_X, 0_X, 1_X)` extending
`SetExtIneq`. -/
structure BoolIneqSet : Type (u + 1) extends SetExtIneq.{u} where
  /-- Distinguished Boolean zero element `0_X`. -/
  zero : carrier
  /-- Distinguished Boolean unit element `1_X`. -/
  one : carrier
  /-- First Boolean inequality condition `0_X ≠_X 1_X` (`bool_1`). -/
  zero_ineq_one : ineq zero one

/-- Coercion from `BoolIneqSet` to its underlying carrier type. -/
instance instCoeSortBoolIneqSet : CoeSort BoolIneqSet.{u} (Type u) := ⟨fun X ↦ X.carrier⟩
/-- Every `BoolIneqSet` is inhabited by its Boolean zero `0_X`. -/
instance instNonemptyBoolIneqSet (X : BoolIneqSet.{u}) : Nonempty X := ⟨X.zero⟩

section BoolIneqSetAPI
variable (X : BoolIneqSet.{u})
/-- Local top `⊤_X := (0_X ≠_X 1_X)` of `X : BoolIneqSet`. -/
def BoolIneqSet.topX : Prop := X.ineq X.zero X.one
/-- Local bottom `⊥_X := (0_X =_X 1_X)` of `X : BoolIneqSet`. -/
def BoolIneqSet.botX : Prop := X.eqv X.zero X.one
/-- Local weak negation `¬_X P := (P → ⊥_X)` of `P` within `X : BoolIneqSet`. -/
def BoolIneqSet.negX (P : Prop) : Prop := P → X.botX
/-- Second Boolean inequality condition `x =_X y → x ≠_X y → 0_X =_X 1_X` (`bool_2`). -/
theorem BoolIneqSet.bool2 ⦃x y : X⦄ (heq : X.eqv x y) (hineq : X.ineq x y) :
    X.eqv X.zero X.one := False.elim (X.ineq_irrefl_eqv heq hineq)

/-- Forgetful projection from `BoolIneqSet` to `MinBoolIneqSet`. -/
abbrev BoolIneqSet.toMinBoolIneqSet : MinBoolIneqSet.{u} :=
  ⟨X.toBSet, X.ineq, X.ineq_symm', X.ineq_ext', X.zero, X.one, X.zero_ineq_one, X.bool2⟩

/-- The local top `⊤_X` holds unconditionally in any `BoolIneqSet`. -/
theorem BoolIneqSet.topX_holds : X.topX := X.zero_ineq_one
/-- Consistency `¬ ⊥_X` of the local bottom in any `BoolIneqSet`. -/
theorem BoolIneqSet.not_botX : ¬ X.botX := fun h ↦ X.ineq_irrefl_eqv h X.zero_ineq_one
/-- Equivalence between local weak negation `¬_X P` and intuitionistic negation `¬ P`. -/
theorem BoolIneqSet.negX_iff_not (P : Prop) : X.negX P ↔ ¬ P :=
  ⟨fun h hp ↦ X.not_botX (h hp), fun hnp hp ↦ False.elim (hnp hp)⟩
/-- Disjunctive syllogism `((P ∨ Q) ∧ ¬_X P) → Q` on a `BoolIneqSet`. -/
theorem BoolIneqSet.or_resolve_left {X : BoolIneqSet.{u}} {P Q : Prop} :
    (P ∨ Q) ∧ X.negX P → Q :=
  fun ⟨hpq, hnp⟩ ↦ hpq.elim (fun hp ↦ False.elim (X.not_botX (hnp hp))) id
end BoolIneqSetAPI

/-- Every `SwapAlgebra` carries a canonical `BoolIneqSet` structure via `0` and `1`. -/
abbrev SwapAlgebra.toBoolIneqSet (A : SwapAlgebra.{u}) : BoolIneqSet.{u} :=
  ⟨A.toSetExtIneq, A.zero, A.one, A.zero_ineq_one⟩
/-- Every `SwapAlgebraI` carries a canonical `BoolIneqSet` structure. -/
abbrev SwapAlgebraI.toBoolIneqSet (A : SwapAlgebraI.{u}) : BoolIneqSet.{u} :=
  A.toSwapAlgebra.toBoolIneqSet
/-- Every `SwapAlgebraII` carries a canonical `BoolIneqSet` structure. -/
abbrev SwapAlgebraII.toBoolIneqSet (A : SwapAlgebraII.{u}) : BoolIneqSet.{u} :=
  A.toSwapAlgebra.toBoolIneqSet
/-- Every `SetoidBooleanAlgebra` carries a canonical `BoolIneqSet` structure via `0` and `1`. -/
abbrev SetoidBooleanAlgebra.toBoolIneqSet (B : SetoidBooleanAlgebra.{u}) : BoolIneqSet.{u} :=
  ⟨B.toSetExtIneq, B.zero, B.one, B.zero_ineq_one⟩

/-! ### Primitive natural numbers, Booleans, and ring generalization -/

/-- Primitive set of natural numbers `𝐍 = (ℕ, =_ℕ, ≠_ℕ, 0, 1)` as a `BoolIneqSet`. -/
abbrev natBoolIneq : BoolIneqSet.{0} := ⟨natSetExtIneq, 0, 1, Nat.zero_ne_one⟩
/-- Defined Boolean set `𝟐 = (𝔻2, =_{𝔻2}, ≠_{𝔻2}, 0_{𝔻2}, 1_{𝔻2})` as a `BoolIneqSet`. -/
abbrev twoBoolIneq : BoolIneqSet.{0} := ⟨twoSet, twoZero, twoOne, by decide⟩
/-- Equivalence of local bottoms `⊥_{𝔻2} ↔ ⊥_ℕ`. -/
@[simp] theorem twoBoolIneq_botX_iff : twoBoolIneq.botX ↔ natBoolIneq.botX := Iff.rfl
/-- Equivalence of local tops `⊤_{𝔻2} ↔ ⊤_ℕ`. -/
@[simp] theorem twoBoolIneq_topX_iff : twoBoolIneq.topX ↔ natBoolIneq.topX := Iff.rfl
/-- Compatibility of `twoSetoidBooleanAlgebra.toBoolIneqSet` with `twoBoolIneq`. -/
theorem twoSetoidBooleanAlgebra_toBoolIneqSet :
    twoSetoidBooleanAlgebra.toBoolIneqSet = twoBoolIneq := rfl

private theorem nat_succ_ineq_of_ineq {n m : ℕ} (h : natBoolIneq.ineq n m) :
    natBoolIneq.ineq (n + 1) (m + 1) := fun hs ↦ h (congrArg Nat.pred hs)

/-- Inductive minimal-logic proof that `⊥_ℕ` implies `∀ n : ℕ, n ≠_ℕ n`. -/
theorem botNat_imp_ineq_self (hbot : natBoolIneq.botX) : ∀ n : ℕ, natBoolIneq.ineq n n := by
  intro n
  induction n with
  | zero =>
    exact natBoolIneq.ineq_congr (natBoolIneq.eqv_refl 0)
      (natBoolIneq.eqv_symm hbot) natBoolIneq.zero_ineq_one
  | succ _ ih => exact nat_succ_ineq_of_ineq ih

/-- Inductive minimal-logic proof that `⊥_ℕ` implies `∀ n : ℕ, 0 =_ℕ n`. -/
theorem botNat_imp_zero_eq (hbot : natBoolIneq.botX) : ∀ n : ℕ, natBoolIneq.eqv 0 n := by
  intro n
  induction n with
  | zero => rfl
  | succ _ ih => exact Eq.trans hbot (congrArg Nat.succ ih)

/-- Minimal-logic proof that `⊥_ℕ` implies `∀ n m : ℕ, n =_ℕ m`. -/
theorem botNat_imp_all_eq (hbot : natBoolIneq.botX) : ∀ n m : ℕ, natBoolIneq.eqv n m :=
  fun n m ↦ Eq.trans (Eq.symm (botNat_imp_zero_eq hbot n)) (botNat_imp_zero_eq hbot m)

/-- Minimal-logic proof that `⊥_ℕ` implies `∀ n m : ℕ, n ≠_ℕ m`. -/
theorem botNat_imp_all_ineq (hbot : natBoolIneq.botX) : ∀ n m : ℕ, natBoolIneq.ineq n m :=
  fun n m ↦ natBoolIneq.ineq_congr (natBoolIneq.eqv_refl n)
    (botNat_imp_all_eq hbot n m) (botNat_imp_ineq_self hbot n)

/-- In any `Semiring R`, `(0 : R) = 1` implies `0 = r` for all `r : R` without `False.elim` via
`0 = 0 * r = 1 * r = r`. -/
theorem semiring_zero_eq_of_zero_eq_one {R : Type u} [Semiring R] (hbot : (0 : R) = 1)
    (r : R) : (0 : R) = r :=
  Eq.trans (Eq.symm (zero_mul r)) (Eq.trans (congrArg (· * r) hbot) (one_mul r))

/-- In any `Semiring R`, `(0 : R) = 1` implies `r = s` for all `r s : R` without `False.elim`. -/
theorem semiring_all_eq_of_zero_eq_one {R : Type u} [Semiring R] (hbot : (0 : R) = 1)
    (r s : R) : r = s :=
  Eq.trans (Eq.symm (semiring_zero_eq_of_zero_eq_one hbot r))
    (semiring_zero_eq_of_zero_eq_one hbot s)

/-- In any `Semiring R` equipped with a binary relation `ineq` satisfying `ineq 0 1`, `(0 : R) = 1`
implies `ineq r s` for all `r s : R` without `False.elim`. -/
theorem semiring_all_ineq_of_zero_eq_one {R : Type u} [Semiring R] {ineq : R → R → Prop}
    (h01 : ineq 0 1) (hbot : (0 : R) = 1) (r s : R) : ineq r s := by
  have hr : (0 : R) = r := semiring_zero_eq_of_zero_eq_one hbot r
  have hs : (1 : R) = s := Eq.trans (Eq.symm hbot) (semiring_zero_eq_of_zero_eq_one hbot s)
  exact hr ▸ hs ▸ h01

/-! ### Completeness of Boolean inequalities -/

/-- A `MinBoolIneqSet` is complete if `⊥_X → ∀ x : X, x ≠_X x` holds in minimal logic. -/
def MinBoolIneqSet.IsComplete (X : MinBoolIneqSet.{u}) : Prop := X.botX → ∀ x : X, X.ineq x x
/-- A `BoolIneqSet` is complete if `⊥_X → ∀ x : X, x ≠_X x`. -/
def BoolIneqSet.IsComplete (X : BoolIneqSet.{u}) : Prop := X.botX → ∀ x : X, X.ineq x x
/-- Completeness of `X : BoolIneqSet` agrees with completeness of `X.toMinBoolIneqSet`. -/
@[simp] theorem BoolIneqSet.toMinBoolIneqSet_isComplete_iff (X : BoolIneqSet.{u}) :
    X.toMinBoolIneqSet.IsComplete ↔ X.IsComplete := Iff.rfl

/-- Setoid-generalized multiplicative collapse on a `MinBoolIneqSet`: any setoid-congruent
multiplication satisfying `0 * x =_X 0` and `1 * x =_X x` yields `⊥_X → 0 =_X x`,
`⊥_X → x =_X y`, `⊥_X → x ≠_X y`, and `X.IsComplete` without `False.elim`. -/
theorem MinBoolIneqSet.complete_of_mul (X : MinBoolIneqSet.{u}) (mul : X → X → X)
    (hmul_congr : ∀ ⦃a a' b b' : X⦄, X.eqv a a' → X.eqv b b' → X.eqv (mul a b) (mul a' b'))
    (hzero_mul : ∀ x : X, X.eqv (mul X.zero x) X.zero)
    (hone_mul : ∀ x : X, X.eqv (mul X.one x) x) :
    (X.botX → ∀ x : X, X.eqv X.zero x) ∧ (X.botX → ∀ x y : X, X.eqv x y) ∧
      (X.botX → ∀ x y : X, X.ineq x y) ∧ X.IsComplete := by
  have hzero : X.botX → ∀ x : X, X.eqv X.zero x := fun hbot x ↦
    X.eqv_trans (X.eqv_symm (hzero_mul x))
      (X.eqv_trans (hmul_congr hbot (X.eqv_refl x)) (hone_mul x))
  have hall_eq : X.botX → ∀ x y : X, X.eqv x y := fun hbot x y ↦
    X.eqv_trans (X.eqv_symm (hzero hbot x)) (hzero hbot y)
  have hall_ineq : X.botX → ∀ x y : X, X.ineq x y := fun hbot x y ↦
    X.ineq_congr (hzero hbot x) (X.eqv_trans (X.eqv_symm hbot) (hzero hbot y)) X.bool1
  exact ⟨hzero, hall_eq, hall_ineq, fun hbot x ↦ hall_ineq hbot x x⟩

/-- Completeness holds in `unitMinBoolIneqSet`. -/
theorem unitMinBoolIneqSet_isComplete : unitMinBoolIneqSet.{u}.IsComplete := fun _ _ ↦ trivial

/-- Two-point `MinBoolIneqSet` with `0 = 1 = false` and `x ≠ y :↔ x = false ∧ y = false`,
demonstrating that completeness is non-automatic in minimal logic. -/
def incompleteMinBoolIneqSet : MinBoolIneqSet.{0} :=
  ⟨BSet.ofType Bool, fun x y ↦ x = false ∧ y = false, fun _ _ ⟨hx, hy⟩ ↦ ⟨hy, hx⟩,
    fun _ _ _ _ hx hy ⟨h₁, h₂⟩ ↦ ⟨hx ▸ h₁, hy ▸ h₂⟩, false, false, ⟨rfl, rfl⟩,
    fun _ _ _ _ ↦ rfl⟩

/-- `incompleteMinBoolIneqSet` satisfies `botX` yet is not complete. -/
theorem incompleteMinBoolIneqSet_not_isComplete :
    incompleteMinBoolIneqSet.botX ∧ ¬ incompleteMinBoolIneqSet.IsComplete :=
  ⟨rfl, fun hc ↦ Bool.noConfusion (hc rfl true).1⟩

/-- The primitive Boolean inequality `natBoolIneq` on `ℕ` is complete. -/
theorem natBoolIneq_isComplete : natBoolIneq.IsComplete := botNat_imp_ineq_self
/-- The Boolean inequality `twoBoolIneq` on `𝔻2` is complete (proved without `False.elim`). -/
theorem twoBoolIneq_isComplete : twoBoolIneq.IsComplete :=
  fun hbot a ↦ botNat_imp_ineq_self hbot a.1

/-! ### Extensional and complemented subsets of `ℕ` -/

/-- Extensional subsets `(ℰ(ℕ), =_{ℰ(ℕ)}, ≠_{ℰ(ℕ)}, ⦰_ℕ, ℕ)` as a `BoolIneqSet`. -/
abbrev extSetNatBoolIneq : BoolIneqSet.{0} :=
  ⟨extSetSetExtIneq natSetExtIneq, strongEmpty natSetExtIneq, ExtSet.univ natSetExtIneq.toBSet,
    ⟨0, Or.inr ⟨rfl, fun u hu ↦ botNat_imp_all_ineq (natBoolIneq.bool2 (rfl : u = u) hu) 0 u⟩⟩⟩

/-- Complemented subsets `(ℰ^)( (ℕ), =_{ℰ^)( (ℕ)}, ≠_{ℰ^)( (ℕ)}, (⦰_ℕ, ℕ), (ℕ, ⦰_ℕ))` as a
`BoolIneqSet`. -/
abbrev complSetNatBoolIneq : BoolIneqSet.{0} :=
  ⟨complSetSetExtIneq natSetExtIneq, ComplSet.zeroX natSetExtIneq, ComplSet.oneX natSetExtIneq,
    ComplSet.zeroX_ineq_oneX natSetExtIneq⟩

/-- Minimal-logic proof of `(bool_2)` on `ℰ(ℕ)` from `botNat_imp_ineq_self`. -/
theorem extSetNatBoolIneq_bool2_min ⦃A B : ExtSet natSetExtIneq.toBSet⦄
    (heq : extSetNatBoolIneq.eqv A B) (hineq : extSetNatBoolIneq.ineq A B) :
    extSetNatBoolIneq.botX := by
  rcases hineq with ⟨n, ⟨hnA, hnB'⟩ | ⟨hnB, hnA'⟩⟩
  · have hbot := natBoolIneq.toMinBoolIneqSet.botX_of_ineq_self (hnB' (heq.1 hnA))
    exact ⟨fun _ _ ↦ rfl, fun m _ ↦ botNat_imp_ineq_self hbot m⟩
  · have hbot := natBoolIneq.toMinBoolIneqSet.botX_of_ineq_self (hnA' (heq.2 hnB))
    exact ⟨fun _ _ ↦ rfl, fun m _ ↦ botNat_imp_ineq_self hbot m⟩

/-- Minimal-logic proof of `(bool_2)` on `ℰ^)( (ℕ)` from `botNat_imp_ineq_self`. -/
theorem complSetNatBoolIneq_bool2_min ⦃A B : ComplSet natSetExtIneq.toSetIneq⦄
    (heq : complSetNatBoolIneq.eqv A B) (hineq : complSetNatBoolIneq.ineq A B) :
    complSetNatBoolIneq.botX := by
  have hbot : natBoolIneq.botX := by
    rcases (ComplSet.ineq_iff A B).mp hineq with
      ⟨n, ⟨hnA, hnB'⟩ | ⟨hnB, hnA'⟩ | ⟨hnA, hnB, hne⟩⟩
    · exact natBoolIneq.toMinBoolIneqSet.botX_of_ineq_self
        (hnB' (hnA.imp (@heq.1.1 n) (@heq.2.2 n)))
    · exact natBoolIneq.toMinBoolIneqSet.botX_of_ineq_self
        (hnA' (hnB.imp (@heq.2.1 n) (@heq.1.2 n)))
    · exact twoBoolIneq.bool2 (((ComplSet.simEqv_iff_eqv A B).mpr heq).1.2 n hnA hnB) hne
  exact ⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    ⟨fun m _ ↦ botNat_imp_ineq_self hbot m, fun m _ ↦ botNat_imp_ineq_self hbot m⟩⟩

/-- Inhabited extensional subsets of `ℕ` satisfy `⊥_{ℰ(ℕ)} → A ≠_{ℰ(ℕ)} A`. -/
theorem extSetNatBoolIneq_ineq_self_of_isInhabited {A : ExtSet natSetExtIneq.toBSet}
    (hA : A.IsInhabited) (hbot : extSetNatBoolIneq.botX) : extSetNatBoolIneq.ineq A A := by
  rcases hA with ⟨n₀, hn₀⟩
  have hbotN : natBoolIneq.botX :=
    natBoolIneq.bool2 (rfl : (0 : ℕ) = 0) (hbot.2 (rfl : (0 : ℕ) = 0))
  exact ⟨n₀, Or.inl ⟨hn₀, fun m _ ↦ botNat_imp_all_ineq hbotN n₀ m⟩⟩

/-- Inhabited complemented subsets of `ℕ` satisfy `⊥_{ℰ^)( (ℕ)} → 𝑨 ≠_{ℰ^)( (ℕ)} 𝑨`. -/
theorem complSetNatBoolIneq_ineq_self_of_isInhabited {A : ComplSet natSetExtIneq.toSetIneq}
    (hA : A.IsInhabited) (hbot : complSetNatBoolIneq.botX) : complSetNatBoolIneq.ineq A A := by
  rcases hA with ⟨n₀, hn₀⟩
  have hbotN : natBoolIneq.botX :=
    natBoolIneq.bool2 (rfl : (0 : ℕ) = 0) (hbot.2.1 (rfl : (0 : ℕ) = 0))
  exact ⟨n₀, Or.inl ⟨Or.inl hn₀, fun m _ ↦ botNat_imp_all_ineq hbotN n₀ m⟩⟩

/-- Strong empty extensional subset `⦰_X := {x ∈ X | x ≠_X x}` of a `MinBoolIneqSet`. -/
def MinBoolIneqSet.strongEmpty (X : MinBoolIneqSet.{u}) : ExtSet X.toBSet :=
  ⟨fun x ↦ X.ineq x x, fun _ _ hxy hx ↦ X.ineq_congr hxy hxy hx⟩
/-- Membership in `MinBoolIneqSet.strongEmpty`. -/
@[simp] theorem MinBoolIneqSet.mem_strongEmpty {X : MinBoolIneqSet.{u}} (x : X) :
    x ∈ X.strongEmpty ↔ X.ineq x x := Iff.rfl

/-- Minimal-logic `MinBoolIneqSet` of extensional subsets `ℰ(X)` whenever `⊥_X` implies universal
inequality on `X` (as holds for `ℕ`, semirings, and `unitMinBoolIneqSet`). -/
abbrev MinBoolIneqSet.extSet (X : MinBoolIneqSet.{u})
    (hall : X.botX → ∀ x y : X, X.ineq x y) : MinBoolIneqSet.{u} where
  toBSet := ExtSet.bset X.toBSet
  ineq (A B : ExtSet X.toBSet) := ∃ x : X,
    (x ∈ A ∧ ∀ ⦃b : X⦄, b ∈ B → X.ineq x b) ∨ (x ∈ B ∧ ∀ ⦃a : X⦄, a ∈ A → X.ineq x a)
  ineq_symm' := fun _ _ ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩
  ineq_ext' := fun _ _ _ _ hA hB ⟨x, hx⟩ ↦ ⟨x, hx.imp
    (fun ⟨hxA, hB'⟩ ↦ ⟨hA.1 hxA, fun _ hb ↦ hB' (hB.2 hb)⟩)
    (fun ⟨hxB, hA'⟩ ↦ ⟨hB.1 hxB, fun _ ha ↦ hA' (hA.2 ha)⟩)⟩
  zero := X.strongEmpty
  one := ExtSet.univ X.toBSet
  bool1 := ⟨X.zero, Or.inr ⟨X.eqv_refl X.zero,
    fun u hu ↦ hall (X.botX_of_ineq_self hu) X.zero u⟩⟩
  bool2 := fun _ _ heq ⟨_, hx⟩ ↦
    have hbot : X.botX := hx.elim
      (fun ⟨hxA, hB'⟩ ↦ X.botX_of_ineq_self (hB' (heq.1 hxA)))
      (fun ⟨hxB, hA'⟩ ↦ X.botX_of_ineq_self (hA' (heq.2 hxB)))
    ⟨fun z _ ↦ X.eqv_refl z, fun z _ ↦ hall hbot z z⟩

/-- Minimal-logic inhabited-completeness on `MinBoolIneqSet.extSet` without `False.elim`. -/
theorem MinBoolIneqSet.extSet_ineq_self_of_isInhabited {X : MinBoolIneqSet.{u}}
    (hall : X.botX → ∀ x y : X, X.ineq x y) {A : ExtSet X.toBSet}
    (hA : A.IsInhabited) (hbot : (X.extSet hall).botX) : (X.extSet hall).ineq A A := by
  rcases hA with ⟨x₀, hx₀⟩
  have ⟨_, h2⟩ : ExtSet.Eqv X.strongEmpty (ExtSet.univ X.toBSet) := hbot
  exact ⟨x₀, Or.inl ⟨hx₀, fun y _ ↦ hall (X.botX_of_ineq_self (h2 (X.eqv_refl X.zero))) x₀ y⟩⟩

/-- Uninhabited subsets witness that `MinBoolIneqSet.extSet` is not unconditionally complete in
minimal logic, even when `X` has universal inequality. -/
theorem unitMinBoolIneqSet_extSet_not_isComplete :
    (unitMinBoolIneqSet.{0}.extSet (fun _ _ _ ↦ trivial)).botX ∧
      ¬ (unitMinBoolIneqSet.{0}.extSet (fun _ _ _ ↦ trivial)).IsComplete := by
  have hbot : (unitMinBoolIneqSet.{0}.extSet (fun _ _ _ ↦ trivial)).botX :=
    show ExtSet.Eqv _ _ from ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  refine ⟨hbot, fun hc ↦ ?_⟩
  let emptyPred : ExtSet unitMinBoolIneqSet.{0}.toBSet := ⟨fun _ ↦ False, fun _ _ _ h ↦ h⟩
  rcases hc hbot emptyPred with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> exact h

/-! ### Number systems `ℤ, ℚ, 𝔽(ℕ, ℚ), ℝ` and product structures -/

/-- Constant Bishop map `X → Y` taking every element of `X` to `y₀`. -/
def BMap.const (X : BSet.{u}) {Y : BSet.{v}} (y₀ : Y) : BMap X Y :=
  ⟨fun _ ↦ y₀, fun _ _ _ ↦ Y.eqv_refl y₀⟩
/-- Evaluation of `BMap.const` at any point. -/
@[simp] theorem BMap.const_apply (X : BSet.{u}) {Y : BSet.{v}} (y₀ : Y) (x : X) :
    BMap.const X y₀ x = y₀ := rfl

/-- Integers `𝐙 = (ℤ, =_ℤ, ≠_ℤ, 0, 1)` as a `BoolIneqSet`. -/
abbrev intBoolIneq : BoolIneqSet.{0} := ⟨SetExtIneq.ofType ℤ, 0, 1, zero_ne_one⟩
/-- Rational numbers `𝐐 = (ℚ, =_ℚ, ≠_ℚ, 0, 1)` as a `BoolIneqSet`. -/
abbrev ratBoolIneq : BoolIneqSet.{0} := ⟨SetExtIneq.ofType ℚ, 0, 1, zero_ne_one⟩
/-- Rational sequence space `𝐍 → 𝐐 = (𝔽(ℕ, ℚ), =_{𝔽(ℕ,ℚ)}, ≠_{𝔽(ℕ,ℚ)}, 0, 1)` with constant `0`
and `1` Bishop maps as a `BoolIneqSet`. -/
abbrev natToRatBoolIneq : BoolIneqSet.{0} :=
  ⟨SetExtIneq.funSpace natSetExtIneq (SetExtIneq.ofType ℚ),
    BMap.const natSetExtIneq.toBSet (0 : ℚ), BMap.const natSetExtIneq.toBSet (1 : ℚ),
    ⟨0, zero_ne_one⟩⟩
/-- Real numbers `𝐑 = (ℝ, =_ℝ, ≠_ℝ, 0, 1)` as a `BoolIneqSet`. -/
abbrev realBoolIneq : BoolIneqSet.{0} := ⟨SetExtIneq.ofType ℝ, 0, 1, zero_ne_one⟩

/-- Minimal-logic completeness of `intBoolIneq` via multiplication on `ℤ`. -/
theorem intBoolIneq_isComplete : intBoolIneq.IsComplete :=
  fun hbot x ↦ semiring_all_ineq_of_zero_eq_one intBoolIneq.zero_ineq_one hbot x x
/-- Minimal-logic completeness of `ratBoolIneq` via multiplication on `ℚ`. -/
theorem ratBoolIneq_isComplete : ratBoolIneq.IsComplete :=
  fun hbot x ↦ semiring_all_ineq_of_zero_eq_one ratBoolIneq.zero_ineq_one hbot x x
/-- Minimal-logic completeness of `natToRatBoolIneq` via evaluation at `0 : ℕ`. -/
theorem natToRatBoolIneq_isComplete : natToRatBoolIneq.IsComplete :=
  fun hbot f ↦ ⟨0, semiring_all_ineq_of_zero_eq_one ratBoolIneq.zero_ineq_one (hbot 0) (f 0) (f 0)⟩
/-- Minimal-logic completeness of `realBoolIneq` via multiplication on `ℝ`. -/
theorem realBoolIneq_isComplete : realBoolIneq.IsComplete :=
  fun hbot x ↦ semiring_all_ineq_of_zero_eq_one realBoolIneq.zero_ineq_one hbot x x

private theorem zero_eq_one_iff_nat (R : Type*) [AddMonoidWithOne R] [CharZero R] :
    (0 : R) = 1 ↔ (0 : ℕ) = 1 := by
  simpa only [Nat.cast_zero, Nat.cast_one] using (Nat.cast_inj (R := R) (m := 0) (n := 1))

/-- Equivalence `⊥_ℕ ↔ ⊥_ℤ`. -/
theorem natBoolIneq_botX_iff_intBoolIneq_botX : natBoolIneq.botX ↔ intBoolIneq.botX :=
  (zero_eq_one_iff_nat ℤ).symm
/-- Equivalence `⊥_ℤ ↔ ⊥_ℚ`. -/
theorem intBoolIneq_botX_iff_ratBoolIneq_botX : intBoolIneq.botX ↔ ratBoolIneq.botX :=
  (zero_eq_one_iff_nat ℤ).trans (zero_eq_one_iff_nat ℚ).symm
/-- Equivalence `⊥_ℚ ↔ ⊥_{𝔽(ℕ, ℚ)}`. -/
theorem ratBoolIneq_botX_iff_natToRatBoolIneq_botX : ratBoolIneq.botX ↔ natToRatBoolIneq.botX :=
  ⟨fun h _ ↦ h, fun h ↦ h 0⟩
/-- Equivalence `⊥_{𝔽(ℕ, ℚ)} ↔ ⊥_ℝ`. -/
theorem natToRatBoolIneq_botX_iff_realBoolIneq_botX :
    natToRatBoolIneq.botX ↔ realBoolIneq.botX :=
  ⟨fun h ↦ (zero_eq_one_iff_nat ℝ).mpr ((zero_eq_one_iff_nat ℚ).mp (h 0)),
   fun h _ ↦ (zero_eq_one_iff_nat ℚ).mpr ((zero_eq_one_iff_nat ℝ).mp h)⟩

/-- Full chain of local-bottom equivalences `⊥_ℕ ↔ ⊥_ℤ ↔ ⊥_ℚ ↔ ⊥_{𝔽(ℕ, ℚ)} ↔ ⊥_ℝ`. -/
theorem botX_nat_iff_int_iff_rat_iff_natToRat_iff_real :
    (natBoolIneq.botX ↔ intBoolIneq.botX) ∧ (intBoolIneq.botX ↔ ratBoolIneq.botX) ∧
      (ratBoolIneq.botX ↔ natToRatBoolIneq.botX) ∧ (natToRatBoolIneq.botX ↔ realBoolIneq.botX) :=
  ⟨natBoolIneq_botX_iff_intBoolIneq_botX, intBoolIneq_botX_iff_ratBoolIneq_botX,
   ratBoolIneq_botX_iff_natToRatBoolIneq_botX, natToRatBoolIneq_botX_iff_realBoolIneq_botX⟩

/-- Full chain of local-top equivalences `⊤_ℕ ↔ ⊤_ℤ ↔ ⊤_ℚ ↔ ⊤_{𝔽(ℕ, ℚ)} ↔ ⊤_ℝ`. -/
theorem topX_nat_iff_int_iff_rat_iff_natToRat_iff_real :
    (natBoolIneq.topX ↔ intBoolIneq.topX) ∧ (intBoolIneq.topX ↔ ratBoolIneq.topX) ∧
      (ratBoolIneq.topX ↔ natToRatBoolIneq.topX) ∧ (natToRatBoolIneq.topX ↔ realBoolIneq.topX) :=
  ⟨⟨fun _ ↦ intBoolIneq.topX_holds, fun _ ↦ natBoolIneq.topX_holds⟩,
   ⟨fun _ ↦ ratBoolIneq.topX_holds, fun _ ↦ intBoolIneq.topX_holds⟩,
   ⟨fun _ ↦ natToRatBoolIneq.topX_holds, fun _ ↦ ratBoolIneq.topX_holds⟩,
   ⟨fun _ ↦ realBoolIneq.topX_holds, fun _ ↦ natToRatBoolIneq.topX_holds⟩⟩

/-- Homogeneous product `X × X` of a `MinBoolIneqSet` with Booleans `(0_X, 0_X)` and
`(1_X, 1_X)`. -/
abbrev MinBoolIneqSet.diagProd (X : MinBoolIneqSet.{u}) : MinBoolIneqSet.{u} :=
  ⟨X.toBSet.prod X.toBSet, fun p q ↦ X.ineq p.1 q.1 ∨ X.ineq p.2 q.2,
    fun _ _ h ↦ h.imp (fun h₁ ↦ X.ineq_symm h₁) (fun h₂ ↦ X.ineq_symm h₂),
    fun _ _ _ _ hp hq h ↦ h.imp (X.ineq_congr hp.1 hq.1) (X.ineq_congr hp.2 hq.2),
    (X.zero, X.zero), (X.one, X.one), Or.inl X.bool1, fun _ _ heq hineq ↦ hineq.elim
      (fun h₁ ↦ ⟨X.bool2 heq.1 h₁, X.bool2 heq.1 h₁⟩)
      (fun h₂ ↦ ⟨X.bool2 heq.2 h₂, X.bool2 heq.2 h₂⟩)⟩

/-- Local bottom of `X.diagProd` is equivalent to `X.botX`. -/
@[simp] theorem MinBoolIneqSet.diagProd_botX_iff (X : MinBoolIneqSet.{u}) :
    X.diagProd.botX ↔ X.botX := and_self_iff

/-- Homogeneous product `X × X` of a `BoolIneqSet` with Booleans `(0_X, 0_X)` and
`(1_X, 1_X)`. -/
abbrev BoolIneqSet.diagProd (X : BoolIneqSet.{u}) : BoolIneqSet.{u} :=
  ⟨SetExtIneq.prod X.toSetExtIneq X.toSetExtIneq, (X.zero, X.zero), (X.one, X.one),
    Or.inl X.zero_ineq_one⟩
/-- Local bottom of `X.diagProd` is equivalent to `X.botX` for `X : BoolIneqSet`. -/
@[simp] theorem BoolIneqSet.diagProd_botX_iff (X : BoolIneqSet.{u}) :
    X.diagProd.botX ↔ X.botX := and_self_iff

/-- Canonical product inequality `(x₁, y₁) ≠_{X × Y} (x₂, y₂) :↔ x₁ ≠_X x₂ ∨ y₁ ≠_Y y₂` on
`MinBoolIneqSet` carriers. -/
def MinBoolIneqSet.prodIneq (X : MinBoolIneqSet.{u}) (Y : MinBoolIneqSet.{v})
    (p q : X × Y) : Prop := X.ineq p.1 q.1 ∨ Y.ineq p.2 q.2
/-- Local bottom `⊥_{X × Y} := ((0_X, 0_Y) =_{X × Y} (1_X, 1_Y))` of a heterogeneous product. -/
def MinBoolIneqSet.prodBotX (X : MinBoolIneqSet.{u}) (Y : MinBoolIneqSet.{v}) : Prop :=
  (X.toBSet.prod Y.toBSet).eqv (X.zero, Y.zero) (X.one, Y.one)
/-- Characterization `⊥_{X × Y} ↔ ⊥_X ∧ ⊥_Y` for heterogeneous products. -/
@[simp] theorem MinBoolIneqSet.prodBotX_iff (X : MinBoolIneqSet.{u}) (Y : MinBoolIneqSet.{v}) :
    MinBoolIneqSet.prodBotX X Y ↔ X.botX ∧ Y.botX := Iff.rfl

/-- Heterogeneous products fail `(bool_2)` whenever `⊥_X` holds while `¬ ⊥_Y` (here
`Y = natBoolIneq.toMinBoolIneqSet`). -/
theorem MinBoolIneqSet.prod_not_bool2_of_botX {X : MinBoolIneqSet.{u}} (hX : X.botX) :
    ¬ (∀ ⦃p q : X × natBoolIneq.toMinBoolIneqSet⦄,
      (X.toBSet.prod natBoolIneq.toMinBoolIneqSet.toBSet).eqv p q →
      MinBoolIneqSet.prodIneq X natBoolIneq.toMinBoolIneqSet p q →
      MinBoolIneqSet.prodBotX X natBoolIneq.toMinBoolIneqSet) :=
  fun hbool2 ↦ natBoolIneq.not_botX
    (hbool2 (p := (X.zero, 0)) (q := (X.one, 0)) ⟨hX, rfl⟩ (Or.inl X.bool1)).2

/-- Concrete refutation of `(bool_2)` on `unitMinBoolIneqSet × natBoolIneq.toMinBoolIneqSet`. -/
theorem unit_prod_nat_not_bool2 :
    ¬ (∀ ⦃p q : unitMinBoolIneqSet.{0} × natBoolIneq.toMinBoolIneqSet⦄,
      (unitMinBoolIneqSet.{0}.toBSet.prod natBoolIneq.toMinBoolIneqSet.toBSet).eqv p q →
      MinBoolIneqSet.prodIneq unitMinBoolIneqSet.{0} natBoolIneq.toMinBoolIneqSet p q →
      MinBoolIneqSet.prodBotX unitMinBoolIneqSet.{0} natBoolIneq.toMinBoolIneqSet) :=
  MinBoolIneqSet.prod_not_bool2_of_botX unitMinBoolIneqSet_botX

/-! ### Boolean complemented subsets and their type-`(II)` swap algebra -/

/-- Minimal-logic Boolean pair predicate `(∀ x, ⊥_X → x ∈ P) ∧ (∀ x, ⊥_X → x ∈ Q)` for two
extensional subsets of `X : MinBoolIneqSet`. -/
def MinBoolIneqSet.IsBooleanPair (X : MinBoolIneqSet.{u}) (P Q : ExtSet X.toBSet) : Prop :=
  (∀ x : X, X.botX → x ∈ P) ∧ (∀ x : X, X.botX → x ∈ Q)

/-- Minimal-logic characterization of completeness: `≠_X` is complete if and only if `(X, ⦰_X)`
is a Boolean pair (proved without `False.elim`). -/
theorem MinBoolIneqSet.isComplete_iff_isBooleanPair_oneX (X : MinBoolIneqSet.{u}) :
    X.IsComplete ↔ X.IsBooleanPair (ExtSet.univ X.toBSet) X.strongEmpty :=
  ⟨fun hc ↦ ⟨fun x _ ↦ X.eqv_refl x, fun x hbot ↦ hc hbot x⟩, fun hb hbot x ↦ hb.2 x hbot⟩

/-- Two-point `MinBoolIneqSet` with `0 = 1 = false` and `x ≠ y :↔ x = y`, witnessing that
completeness alone does not imply strong disjointness `X )( ⦰_X` without `Ineq1`. -/
def eqIneqMinBoolIneqSet : MinBoolIneqSet.{0} :=
  ⟨BSet.ofType Bool, Eq, fun _ _ h ↦ h.symm, fun _ _ _ _ hx hy h ↦ hx ▸ hy ▸ h,
    false, false, rfl, fun _ _ _ _ ↦ rfl⟩

/-- `eqIneqMinBoolIneqSet` is complete, yet `univ` and `strongEmpty` are not strongly disjoint. -/
theorem eqIneqMinBoolIneqSet_complete_and_not_disj_oneX :
    eqIneqMinBoolIneqSet.IsComplete ∧
      ¬ (∀ x ∈ ExtSet.univ eqIneqMinBoolIneqSet.toBSet,
        ∀ y ∈ eqIneqMinBoolIneqSet.strongEmpty, eqIneqMinBoolIneqSet.ineq x y) :=
  ⟨fun _ _ ↦ rfl, fun hdisj ↦ Bool.noConfusion (hdisj true rfl false rfl)⟩

/-- Complemented extensional subset `(A¹, A⁰)` over a minimal-logic `MinBoolIneqSet`. -/
@[ext] structure MinComplSet (X : MinBoolIneqSet.{u}) : Type u where
  /-- Positive extensional subset `A¹`. -/
  pos : ExtSet X.toBSet
  /-- Negative extensional subset `A⁰`. -/
  neg : ExtSet X.toBSet
  /-- Strong disjointness `∀ x ∈ A¹, ∀ y ∈ A⁰, x ≠_X y`. -/
  disj' : ∀ ⦃x : X⦄, x ∈ pos → ∀ ⦃y : X⦄, y ∈ neg → X.ineq x y

section MinComplSetAPI
variable {X : MinBoolIneqSet.{u}}
/-- Swap complement `-𝑨 = (A⁰, A¹)` on `MinComplSet X`. -/
def MinComplSet.compl (A : MinComplSet X) : MinComplSet X :=
  ⟨A.neg, A.pos, fun _ hx _ hy ↦ X.ineq_symm (A.disj' hy hx)⟩
/-- Type-`(II)` join `𝑨 ⊔ 𝑩` on `MinComplSet X`. -/
def MinComplSet.sup (A B : MinComplSet X) : MinComplSet X :=
  ⟨(A.pos ∩ B.pos) ∪ (A.pos ∩ B.neg) ∪ (A.neg ∩ B.pos), A.neg ∩ B.neg, fun _ hx _ hy ↦
    hx.elim (fun h ↦ h.elim (fun h₁ ↦ A.disj' h₁.1 hy.1) (fun h₂ ↦ A.disj' h₂.1 hy.1))
      fun h₃ ↦ B.disj' h₃.2 hy.2⟩
/-- Type-`(II)` meet `𝑨 ⊓ 𝑩` on `MinComplSet X`. -/
def MinComplSet.inf (A B : MinComplSet X) : MinComplSet X :=
  ⟨A.pos ∩ B.pos, (A.pos ∩ B.neg) ∪ (A.neg ∩ B.pos) ∪ (A.neg ∩ B.neg), fun _ hx _ hy ↦
    hy.elim (fun h ↦ h.elim (fun h₁ ↦ B.disj' hx.2 h₁.2) (fun h₂ ↦ A.disj' hx.1 h₂.1))
      fun h₃ ↦ A.disj' hx.1 h₃.1⟩
/-- Type-`(II)` difference `𝑨 - 𝑩 := 𝑨 ⊓ (-𝑩)` on `MinComplSet X`. -/
def MinComplSet.sdiff (A B : MinComplSet X) : MinComplSet X := A.inf B.compl
/-- `Neg` (`-`) notation on `MinComplSet X`. -/
instance instNegMinComplSet (X : MinBoolIneqSet.{u}) : Neg (MinComplSet X) := ⟨MinComplSet.compl⟩
/-- `Max` (`⊔`) notation on `MinComplSet X`. -/
instance instMaxMinComplSet (X : MinBoolIneqSet.{u}) : Max (MinComplSet X) := ⟨MinComplSet.sup⟩
/-- `Min` (`⊓`) notation on `MinComplSet X`. -/
instance instMinMinComplSet (X : MinBoolIneqSet.{u}) : Min (MinComplSet X) := ⟨MinComplSet.inf⟩
/-- `Sub` (`-`) notation on `MinComplSet X`. -/
instance instSubMinComplSet (X : MinBoolIneqSet.{u}) : Sub (MinComplSet X) := ⟨MinComplSet.sdiff⟩
/-- Positive part of `-𝑨` on `MinComplSet X`. -/
@[simp] theorem MinComplSet.pos_compl (A : MinComplSet X) : (-A).pos = A.neg := rfl
/-- Negative part of `-𝑨` on `MinComplSet X`. -/
@[simp] theorem MinComplSet.neg_compl (A : MinComplSet X) : (-A).neg = A.pos := rfl
/-- Positive part of `𝑨 ⊔ 𝑩` on `MinComplSet X`. -/
@[simp] theorem MinComplSet.pos_sup (A B : MinComplSet X) :
    (A ⊔ B).pos = (A.pos ∩ B.pos) ∪ (A.pos ∩ B.neg) ∪ (A.neg ∩ B.pos) := rfl
/-- Negative part of `𝑨 ⊔ 𝑩` on `MinComplSet X`. -/
@[simp] theorem MinComplSet.neg_sup (A B : MinComplSet X) : (A ⊔ B).neg = A.neg ∩ B.neg := rfl
/-- Positive part of `𝑨 ⊓ 𝑩` on `MinComplSet X`. -/
@[simp] theorem MinComplSet.pos_inf (A B : MinComplSet X) : (A ⊓ B).pos = A.pos ∩ B.pos := rfl
/-- Negative part of `𝑨 ⊓ 𝑩` on `MinComplSet X`. -/
@[simp] theorem MinComplSet.neg_inf (A B : MinComplSet X) :
    (A ⊓ B).neg = (A.pos ∩ B.neg) ∪ (A.neg ∩ B.pos) ∪ (A.neg ∩ B.neg) := rfl
/-- Unfolding of `𝑨 - 𝑩` on `MinComplSet X`. -/
@[simp] theorem MinComplSet.sdiff_def (A B : MinComplSet X) : A - B = A ⊓ -B := rfl

/-- Minimal-logic strong inequality on `MinComplSet X`. -/
def MinComplSet.Ineq (A B : MinComplSet X) : Prop :=
  ∃ x : X, (x ∈ A.pos ∪ A.neg ∧ ∀ ⦃y : X⦄, y ∈ B.pos ∪ B.neg → X.ineq x y) ∨
    (x ∈ B.pos ∪ B.neg ∧ ∀ ⦃y : X⦄, y ∈ A.pos ∪ A.neg → X.ineq x y) ∨
    (x ∈ A.pos ∧ x ∈ B.neg) ∨ (x ∈ A.neg ∧ x ∈ B.pos)
/-- A `MinComplSet` is inhabited if its positive part `A¹` is inhabited. -/
def MinComplSet.IsInhabited (A : MinComplSet X) : Prop := A.pos.IsInhabited
/-- Minimal-logic inhabited-completeness on `MinComplSet X` without `False.elim`. -/
theorem MinComplSet.ineq_self_of_isInhabited (hall : X.botX → ∀ x y : X, X.ineq x y)
    {A : MinComplSet X} (hA : A.IsInhabited) (hbot : X.botX) : MinComplSet.Ineq A A :=
  let ⟨x₀, hx₀⟩ := hA
  ⟨x₀, Or.inl ⟨Or.inl hx₀, fun y _ ↦ hall hbot x₀ y⟩⟩

/-- A minimal-logic complemented subset `𝑨` of `X` is Boolean if `⊥_X → x ∈ A¹` and
`⊥_X → x ∈ A⁰` hold for all `x : X`. -/
def MinComplSet.IsBoolean (A : MinComplSet X) : Prop :=
  (∀ x : X, X.botX → x ∈ A.pos) ∧ (∀ x : X, X.botX → x ∈ A.neg)

/-- Whenever `(X, ⦰_X)` is strongly disjoint on `X : MinBoolIneqSet`, `X.IsComplete` is equivalent
to `(X, ⦰_X)` being Boolean (proved without `False.elim`). -/
theorem MinComplSet.isComplete_iff_isBoolean_oneX (X : MinBoolIneqSet.{u})
    (hdisj : ∀ ⦃x : X⦄, x ∈ ExtSet.univ X.toBSet → ∀ ⦃y : X⦄, y ∈ X.strongEmpty → X.ineq x y) :
    X.IsComplete ↔ (MinComplSet.mk (ExtSet.univ X.toBSet) X.strongEmpty hdisj).IsBoolean :=
  X.isComplete_iff_isBooleanPair_oneX

/-- Minimal-logic closure of `MinComplSet.IsBoolean` under `-` without `False.elim`. -/
theorem MinComplSet.isBoolean_compl {A : MinComplSet X} (hA : A.IsBoolean) : (-A).IsBoolean :=
  ⟨hA.2, hA.1⟩

/-- Minimal-logic closure of `MinComplSet.IsBoolean` under `⊔`, `⊓`, and `-` without
`False.elim`. -/
theorem MinComplSet.isBoolean_sup_inf_sdiff {A B : MinComplSet X}
    (hA : A.IsBoolean) (hB : B.IsBoolean) :
    (A ⊔ B).IsBoolean ∧ (A ⊓ B).IsBoolean ∧ (A - B).IsBoolean := by
  have hsup : (A ⊔ B).IsBoolean :=
    ⟨fun x hbot ↦ Or.inl (Or.inl ⟨hA.1 x hbot, hB.1 x hbot⟩),
     fun x hbot ↦ ⟨hA.2 x hbot, hB.2 x hbot⟩⟩
  have hinf : ∀ {C D : MinComplSet X}, C.IsBoolean → D.IsBoolean → (C ⊓ D).IsBoolean :=
    fun hC hD ↦ ⟨fun x hbot ↦ ⟨hC.1 x hbot, hD.1 x hbot⟩,
      fun x hbot ↦ Or.inr ⟨hC.2 x hbot, hD.2 x hbot⟩⟩
  exact ⟨hsup, hinf hA hB, hinf hA (MinComplSet.isBoolean_compl hB)⟩

/-- Minimal-logic proof that `A¹ ∩ A⁰ = ⦰_X` for any Boolean `A : MinComplSet X`, proved via
`bool2` without `False.elim`. -/
theorem MinComplSet.pos_inter_neg_eq_strongEmpty {A : MinComplSet X} (hA : A.IsBoolean) :
    A.pos ∩ A.neg = X.strongEmpty :=
  ExtSet.ext fun x ↦ ⟨fun ⟨hp, hn⟩ ↦ A.disj' hp hn, fun hx ↦
    have hbot : X.botX := X.botX_of_ineq_self hx
    ⟨hA.1 x hbot, hA.2 x hbot⟩⟩
end MinComplSetAPI

/-- Non-Boolean `MinComplSet` on `unitMinBoolIneqSet` witnessing that `A¹ ∩ A⁰ = ⦰_X` fails in
minimal logic when `A.IsBoolean` is omitted. -/
theorem exists_minComplSet_pos_inter_neg_ne_strongEmpty :
    ∃ A : MinComplSet unitMinBoolIneqSet.{0},
      ¬ A.IsBoolean ∧ A.pos ∩ A.neg ≠ unitMinBoolIneqSet.{0}.strongEmpty := by
  refine ⟨⟨⟨fun _ ↦ False, fun _ _ _ h ↦ h⟩, ⟨fun _ ↦ False, fun _ _ _ h ↦ h⟩,
    fun _ h _ _ ↦ h.elim⟩, fun hB ↦ hB.1 PUnit.unit unitMinBoolIneqSet_botX, fun heq ↦ ?_⟩
  have hmem : PUnit.unit ∈ unitMinBoolIneqSet.{0}.strongEmpty := trivial
  rw [← heq] at hmem; exact hmem.1

/-- A complemented subset `𝑨 = (A¹, A⁰)` of `X : BoolIneqSet` is Boolean if `⊥_X → x ∈ A¹` and
`⊥_X → x ∈ A⁰` hold for all `x : X`. -/
def ComplSet.IsBoolean (X : BoolIneqSet.{u}) (A : ComplSet X.toSetIneq) : Prop :=
  (∀ x : X, X.botX → x ∈ A.pos) ∧ (∀ x : X, X.botX → x ∈ A.neg)

/-- Completeness of `X : BoolIneqSet` is equivalent to `(X, ⦰_X)` being a Boolean complemented
subset (proved without `False.elim`). -/
theorem BoolIneqSet.isComplete_iff_isBoolean_oneX (X : BoolIneqSet.{u}) :
    X.IsComplete ↔ ComplSet.IsBoolean X (ComplSet.oneX X.toSetExtIneq) :=
  ⟨fun hc ↦ ⟨fun x _ ↦ X.eqv_refl x, fun x hbot ↦ hc hbot x⟩, fun hb hbot x ↦ hb.2 x hbot⟩

/-- Closure of `ComplSet.IsBoolean` under swap complement `-𝑨` (proved without `False.elim`). -/
theorem ComplSet.isBoolean_compl {X : BoolIneqSet.{u}} {A : ComplSet X.toSetIneq}
    (hA : ComplSet.IsBoolean X A) : ComplSet.IsBoolean X (-A) := ⟨hA.2, hA.1⟩

/-- If `X` is complete, `0_𝑿 = (⦰_X, X)` is a Boolean complemented subset. -/
theorem BoolIneqSet.isBoolean_zeroX {X : BoolIneqSet.{u}} (hc : X.IsComplete) :
    ComplSet.IsBoolean X (ComplSet.zeroX X.toSetExtIneq) :=
  ComplSet.isBoolean_compl ((X.isComplete_iff_isBoolean_oneX).mp hc)

/-- Closure of `ComplSet.IsBoolean` under `⊔`, `⊓`, and `-` (proved without `False.elim`). -/
theorem ComplSet.isBoolean_sup_inf_sdiff {X : BoolIneqSet.{u}} {A B : ComplSet X.toSetIneq}
    (hA : ComplSet.IsBoolean X A) (hB : ComplSet.IsBoolean X B) :
    ComplSet.IsBoolean X (A ⊔ B) ∧ ComplSet.IsBoolean X (A ⊓ B) ∧ ComplSet.IsBoolean X (A - B) := by
  have hsup : ComplSet.IsBoolean X (A ⊔ B) :=
    ⟨fun x hbot ↦ Or.inl (Or.inl ⟨hA.1 x hbot, hB.1 x hbot⟩),
     fun x hbot ↦ ⟨hA.2 x hbot, hB.2 x hbot⟩⟩
  have hinf : ∀ {C D : ComplSet X.toSetIneq},
      ComplSet.IsBoolean X C → ComplSet.IsBoolean X D → ComplSet.IsBoolean X (C ⊓ D) :=
    fun hC hD ↦ ⟨fun x hbot ↦ ⟨hC.1 x hbot, hD.1 x hbot⟩,
      fun x hbot ↦ Or.inr ⟨hC.2 x hbot, hD.2 x hbot⟩⟩
  exact ⟨hsup, hinf hA hB, hinf hA (ComplSet.isBoolean_compl hB)⟩

/-- Equality `A¹ ∩ A⁰ = ⦰_X` for any Boolean complemented subset `𝑨` of `X : BoolIneqSet`. -/
theorem ComplSet.pos_inter_neg_eq_strongEmpty_of_isBoolean {X : BoolIneqSet.{u}}
    {A : ComplSet X.toSetIneq} (hA : ComplSet.IsBoolean X A) :
    A.pos ∩ A.neg = strongEmpty X.toSetExtIneq :=
  ExtSet.ext fun x ↦ ⟨fun ⟨hp, hn⟩ ↦ A.disj hp hn, fun hx ↦
    have hbot : X.botX := X.bool2 (X.eqv_refl x) hx
    ⟨hA.1 x hbot, hA.2 x hbot⟩⟩

/-- Closure of `ComplSet.IsBoolean` under `ComplSet.oneOf` when `X` is complete. -/
theorem ComplSet.isBoolean_oneOf {X : BoolIneqSet.{u}} (hc : X.IsComplete)
    {A : ComplSet X.toSetIneq} (hA : ComplSet.IsBoolean X A) :
    ComplSet.IsBoolean X (ComplSet.oneOf A) :=
  ⟨fun x hbot ↦ Or.inl (hA.1 x hbot), fun x hbot ↦ hc hbot x⟩

/-- Closure of `ComplSet.IsBoolean` under `ComplSet.zeroOf` when `X` is complete. -/
theorem ComplSet.isBoolean_zeroOf {X : BoolIneqSet.{u}} (hc : X.IsComplete)
    {A : ComplSet X.toSetIneq} (hA : ComplSet.IsBoolean X A) :
    ComplSet.IsBoolean X (ComplSet.zeroOf A) :=
  ⟨fun x hbot ↦ hc hbot x, fun x hbot ↦ Or.inl (hA.1 x hbot)⟩

/-- Extensional subset of `ℰ^)( (X)` consisting of all Boolean complemented subsets of `X`. -/
def boolComplExtSet (X : BoolIneqSet.{u}) : ExtSet (complSetSetExtIneq X.toSetExtIneq).toBSet where
  pred A := ComplSet.IsBoolean X A
  ext_prop' _ _ hAB hA :=
    ⟨fun x hbot ↦ hAB.1.1 (hA.1 x hbot), fun x hbot ↦ hAB.2.2 (hA.2 x hbot)⟩

/-- Membership in `boolComplExtSet X`. -/
@[simp] theorem mem_boolComplExtSet {X : BoolIneqSet.{u}} (A : ComplSet X.toSetIneq) :
    A ∈ boolComplExtSet X ↔ ComplSet.IsBoolean X A := Iff.rfl

/-- If `X : BoolIneqSet` is complete, the totality of Boolean complemented subsets of `X` forms a
swap algebra of type `(II)`. -/
def boolComplSwapAlgebraII (X : BoolIneqSet.{u}) (hc : X.IsComplete) : SwapAlgebraII.{u} :=
  let S := complSetSwapAlgebraII X.toSetExtIneq
  { toSetExtIneq := (boolComplExtSet X).toSetExtIneq
    sup := fun a b ↦ ⟨ComplSet.sup a.1 b.1, (ComplSet.isBoolean_sup_inf_sdiff a.2 b.2).1⟩
    inf := fun a b ↦ ⟨ComplSet.inf a.1 b.1, (ComplSet.isBoolean_sup_inf_sdiff a.2 b.2).2.1⟩
    zero := ⟨ComplSet.zeroX X.toSetExtIneq, BoolIneqSet.isBoolean_zeroX hc⟩
    one := ⟨ComplSet.oneX X.toSetExtIneq, (X.isComplete_iff_isBoolean_oneX).mp hc⟩
    compl := fun a ↦ ⟨ComplSet.compl a.1, ComplSet.isBoolean_compl a.2⟩
    zeroOf := fun a ↦ ⟨ComplSet.zeroOf a.1, ComplSet.isBoolean_zeroOf hc a.2⟩
    oneOf := fun a ↦ ⟨ComplSet.oneOf a.1, ComplSet.isBoolean_oneOf hc a.2⟩
    sup_congr := fun a a' b b' ha hb ↦ S.sup_congr (a := a.1) (a' := a'.1) (b := b.1) (b' := b'.1)
      ha hb
    inf_congr := fun a a' b b' ha hb ↦ S.inf_congr (a := a.1) (a' := a'.1) (b := b.1) (b' := b'.1)
      ha hb
    compl_congr := fun a a' ha ↦ S.compl_congr (a := a.1) (a' := a'.1) ha
    zeroOf_congr := fun a a' ha ↦ S.zeroOf_congr (a := a.1) (a' := a'.1) ha
    oneOf_congr := fun a a' ha ↦ S.oneOf_congr (a := a.1) (a' := a'.1) ha
    sup_idem := fun a ↦ S.sup_idem a.1
    sup_comm := fun a b ↦ S.sup_comm a.1 b.1
    sup_assoc := fun a b c ↦ S.sup_assoc a.1 b.1 c.1
    sup_inf_left := fun a b c ↦ S.sup_inf_left a.1 b.1 c.1
    zero_ineq_one := S.zero_ineq_one
    compl_zero := S.compl_zero
    compl_compl := fun a ↦ S.compl_compl a.1
    compl_sup := fun a b ↦ S.compl_sup a.1 b.1
    sup_compl_self := fun a ↦ S.sup_compl_self a.1
    inf_compl_self := fun a ↦ S.inf_compl_self a.1
    zero_sup := fun a ↦ S.zero_sup a.1
    zeroOf_sup := fun a ↦ S.zeroOf_sup a.1
    zeroOf_sup_eq_oneOf_inf := fun a b ↦ S.zeroOf_sup_eq_oneOf_inf a.1 b.1 }

/-- Underlying complemented subset of `0` in `boolComplSwapAlgebraII X hc`. -/
@[simp] theorem boolComplSwapAlgebraII_zero_val (X : BoolIneqSet.{u}) (hc : X.IsComplete) :
    (boolComplSwapAlgebraII X hc).zero.1 = ComplSet.zeroX X.toSetExtIneq := rfl
/-- Underlying complemented subset of `1` in `boolComplSwapAlgebraII X hc`. -/
@[simp] theorem boolComplSwapAlgebraII_one_val (X : BoolIneqSet.{u}) (hc : X.IsComplete) :
    (boolComplSwapAlgebraII X hc).one.1 = ComplSet.oneX X.toSetExtIneq := rfl
/-- Underlying complemented subset of `sup` in `boolComplSwapAlgebraII X hc`. -/
@[simp] theorem boolComplSwapAlgebraII_sup_val (X : BoolIneqSet.{u}) (hc : X.IsComplete)
    (a b : boolComplSwapAlgebraII X hc) :
    ((boolComplSwapAlgebraII X hc).sup a b).1 = ComplSet.sup a.1 b.1 := rfl
/-- Underlying complemented subset of `inf` in `boolComplSwapAlgebraII X hc`. -/
@[simp] theorem boolComplSwapAlgebraII_inf_val (X : BoolIneqSet.{u}) (hc : X.IsComplete)
    (a b : boolComplSwapAlgebraII X hc) :
    ((boolComplSwapAlgebraII X hc).inf a b).1 = ComplSet.inf a.1 b.1 := rfl
/-- Underlying complemented subset of `compl` in `boolComplSwapAlgebraII X hc`. -/
@[simp] theorem boolComplSwapAlgebraII_compl_val (X : BoolIneqSet.{u}) (hc : X.IsComplete)
    (a : boolComplSwapAlgebraII X hc) :
    ((boolComplSwapAlgebraII X hc).compl a).1 = ComplSet.compl a.1 := rfl
/-- Underlying complemented subset of `zeroOf` in `boolComplSwapAlgebraII X hc`. -/
@[simp] theorem boolComplSwapAlgebraII_zeroOf_val (X : BoolIneqSet.{u}) (hc : X.IsComplete)
    (a : boolComplSwapAlgebraII X hc) :
    ((boolComplSwapAlgebraII X hc).zeroOf a).1 = ComplSet.zeroOf a.1 := rfl
/-- Underlying complemented subset of `oneOf` in `boolComplSwapAlgebraII X hc`. -/
@[simp] theorem boolComplSwapAlgebraII_oneOf_val (X : BoolIneqSet.{u}) (hc : X.IsComplete)
    (a : boolComplSwapAlgebraII X hc) :
    ((boolComplSwapAlgebraII X hc).oneOf a).1 = ComplSet.oneOf a.1 := rfl

end Papers.arxiv_2606_08176
