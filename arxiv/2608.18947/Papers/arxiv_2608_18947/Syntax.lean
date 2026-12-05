module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliel Minatti Andrade and Rogério Augusto
   dos Santos Fajardo, "Translations between interior preorder structures and coherent
   neighbourhood systems for intuitionist modal logic", arXiv:2608.18947 (v1),
   https://arxiv.org/abs/2608.18947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Heyting.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Fin.Basic

/-!
# Heyting Algebras and the Modal Intuitionistic Calculus `iS4h`

This module formalizes Sections 1 and 2 of Andrade and Fajardo (`arXiv:2608.18947v1`), covering
the pseudocomplement identities in Heyting algebras, the syntax and uniform substitution of the
intuitionistic modal language with primitive necessity `□`, intuitionistic modal logics, and the
Hilbert-style `iS4h` proof calculus together with its foundational metatheory in Lean with
standard axioms.

## Main declarations

* `Papers.«arxiv-2608.18947».heyting_pseudocomplement_properties`: bundled pseudocomplement laws
  on a `HeytingAlgebra`, accompanied by individual lemmas `compl_anti_of_le`,
  `compl_bot_and_compl_top`, `le_compl_compl_self`, `compl_compl_compl_eq`,
  `compl_inf_compl_eq_compl_sup`, `compl_sup_compl_le_compl_inf`, and `compl_inf_eq_himp_compl`.
* `Papers.«arxiv-2608.18947».Formula`: inductive syntax of intuitionistic modal formulas over a
  propositional variable type `P`, with derived connectives `Formula.top`, `Formula.neg`,
  `Formula.iff`, and uniform substitution `Formula.subst`.
* `Papers.«arxiv-2608.18947».IsIntModalLogic`: sets of formulas closed under modus ponens,
  uniform substitution, and modal generalization.
* `Papers.«arxiv-2608.18947».IsPropositionalAxiom` and `Papers.«arxiv-2608.18947».IsIS4hAxiom`:
  propositional (`A_1`–`A_9`) and full (`A_1`–`A_9`, `K`, `T`, `4`) axiom predicates of `iS4h`,
  built from named constructors `axiomA1` through `axiomFour`, together with the right-associated
  variant `axiomA2RightAssoc`, `IsRightAssocIS4hAxiom`, and `RightAssocDerivable`
  (`not_rightAssocDerivable_empty_axiomA2`, `not_rightAssocDerivable_empty_axiomA2_nat`).
* `Papers.«arxiv-2608.18947».Derivable`, `Papers.«arxiv-2608.18947».IsProvable`, and
  `Papers.«arxiv-2608.18947».iS4hLogic`: syntactic consequence relation, theoremhood predicate,
  and the `iS4h` logic, proved to satisfy `IsIntModalLogic` in `isIntModalLogic_iS4hLogic`.
* `Papers.«arxiv-2608.18947».LiteralDerivable`: unweakened five-clause consequence relation
  matching the literal text of the proof-rule list, agreeing with `Derivable` on `∅`
  (`literalDerivable_empty_iff`) while witnessing non-derivability from nonempty contexts
  (`not_literalDerivable_singleton_var_or`, `not_literalDerivable_singleton_var_bot_imp`).
* `Papers.«arxiv-2608.18947».derivable_insert_iff`: deduction theorem for `Derivable` over an
  infinite supply of propositional variables, together with monotonicity (`Derivable.mono`),
  finitary compactness (`derivable_iff_exists_finset_subset`), and propositional/modal `iS4h`
  combinators used in canonical-frame completeness.

## Source correspondence

* Section 1 (`heyting.tex`, lines 1–35):
  * Proposition 1.1 (`heyting.tex`, lines 17–31):
    * item (i): `compl_anti_of_le`
    * item (ii): `compl_bot_and_compl_top`
    * item (iii): `le_compl_compl_self`
    * item (iv): `compl_compl_compl_eq`
    * item (v): `compl_inf_compl_eq_compl_sup`
    * item (vi): `compl_sup_compl_le_compl_inf`
    * item (vii): `compl_inf_eq_himp_compl`
    * bundled statement: `heyting_pseudocomplement_properties`
* Section 2 (`heyting.tex`, lines 38–91):
  * Definition 2.1 (`heyting.tex`, lines 40–48): `Formula`, `Formula.subst`
  * Definition 2.2 (`heyting.tex`, lines 54–56): `IsIntModalLogic`
  * Definition 2.3 (`\label{Def 6.1.4}`, `heyting.tex`, lines 60–77): `axiomA1`, `axiomA2`,
    `axiomA2RightAssoc`, `axiomA3`, `axiomA4`, `axiomA5`, `axiomA6`, `axiomA7`, `axiomA8`,
    `axiomA9`, `axiomK`, `axiomT`, `axiomFour`, `IsPropositionalAxiom`, `IsIS4hAxiom`,
    `IsRightAssocIS4hAxiom`, `RightAssocDerivable`, `not_rightAssocDerivable_empty_axiomA2`,
    `not_rightAssocDerivable_empty_axiomA2_nat`
  * Definition 2.4 (`\label{Def 6.1.5}`, `heyting.tex`, lines 79–90): `Derivable`, `IsProvable`,
    `iS4hLogic`, `isIntModalLogic_iS4hLogic`, `LiteralDerivable`, `literalDerivable_empty_iff`
-/

@[expose] public section

namespace Papers.arxiv_2608_18947

universe u v w

/-! ### Heyting Algebra Pseudocomplement Properties -/

section HeytingAlgebra

variable {H : Type*} [HeytingAlgebra H]

/-- Pseudocomplementation in a Heyting algebra reverses the partial order. -/
theorem compl_anti_of_le {a b : H} (h : a ≤ b) : bᶜ ≤ aᶜ :=
  compl_anti h

/-- In a Heyting algebra, the pseudocomplement of `⊥` is `⊤` and the pseudocomplement of `⊤` is
`⊥`. -/
theorem compl_bot_and_compl_top : (⊥ : H)ᶜ = ⊤ ∧ (⊤ : H)ᶜ = ⊥ :=
  ⟨compl_bot, compl_top⟩

/-- Every element of a Heyting algebra is bounded above by its double pseudocomplement. -/
theorem le_compl_compl_self (a : H) : a ≤ aᶜᶜ :=
  le_compl_compl

/-- Triple pseudocomplementation collapses to single pseudocomplementation in any Heyting
algebra. -/
theorem compl_compl_compl_eq (a : H) : aᶜᶜᶜ = aᶜ :=
  compl_compl_compl a

/-- De Morgan law turning the pseudocomplement of a join into the meet of pseudocomplements in a
Heyting algebra. -/
theorem compl_inf_compl_eq_compl_sup (a b : H) : aᶜ ⊓ bᶜ = (a ⊔ b)ᶜ :=
  compl_sup.symm

/-- Join of pseudocomplements is bounded above by the pseudocomplement of the meet in any Heyting
algebra. -/
theorem compl_sup_compl_le_compl_inf (a b : H) : aᶜ ⊔ bᶜ ≤ (a ⊓ b)ᶜ :=
  sup_le (compl_anti inf_le_left) (compl_anti inf_le_right)

/-- In a Heyting algebra, the pseudocomplement of `a ⊓ b` equals the relative pseudocomplement
`b ⇨ aᶜ`. -/
theorem compl_inf_eq_himp_compl (a b : H) : (a ⊓ b)ᶜ = b ⇨ aᶜ := by
  rw [← himp_bot, ← himp_bot, inf_comm, himp_himp]

/-- Bundled collection of the seven fundamental pseudocomplement laws in a Heyting algebra. -/
theorem heyting_pseudocomplement_properties (a b : H) :
    (a ≤ b → bᶜ ≤ aᶜ) ∧
    ((⊥ : H)ᶜ = ⊤ ∧ (⊤ : H)ᶜ = ⊥) ∧
    a ≤ aᶜᶜ ∧
    aᶜᶜᶜ = aᶜ ∧
    aᶜ ⊓ bᶜ = (a ⊔ b)ᶜ ∧
    aᶜ ⊔ bᶜ ≤ (a ⊓ b)ᶜ ∧
    (a ⊓ b)ᶜ = b ⇨ aᶜ :=
  ⟨compl_anti_of_le, compl_bot_and_compl_top, le_compl_compl_self a, compl_compl_compl_eq a,
    compl_inf_compl_eq_compl_sup a b, compl_sup_compl_le_compl_inf a b,
    compl_inf_eq_himp_compl a b⟩

end HeytingAlgebra

/-! ### Intuitionistic Modal Formulas and Uniform Substitution -/

/-- Formulas of the intuitionistic modal language over a propositional variable type `P`, with
primitive absurdity `⊥`, disjunction, conjunction, intuitionistic implication, and necessity `□`. -/
inductive Formula (P : Type u) : Type u where
  /-- Propositional variable atom. -/
  | var (p : P) : Formula P
  /-- Falsity constant `⊥`. -/
  | bot : Formula P
  /-- Disjunction `A ∨ B`. -/
  | or (A B : Formula P) : Formula P
  /-- Conjunction `A ∧ B`. -/
  | and (A B : Formula P) : Formula P
  /-- Intuitionistic implication `A → B`. -/
  | imp (A B : Formula P) : Formula P
  /-- Necessity modality `□A`. -/
  | box (A : Formula P) : Formula P
  deriving DecidableEq

namespace Formula

/-- Truth constant `⊤`, defined as `⊥ → ⊥`. -/
def top {P : Type u} : Formula P :=
  .imp .bot .bot

/-- Unfolding equation for `Formula.top`. -/
theorem top_def {P : Type u} : (Formula.top : Formula P) = .imp .bot .bot :=
  rfl

/-- Intuitionistic negation `¬A`, defined as `A → ⊥`. -/
def neg {P : Type u} (A : Formula P) : Formula P :=
  .imp A .bot

/-- Unfolding equation for `Formula.neg`. -/
theorem neg_def {P : Type u} (A : Formula P) : A.neg = .imp A .bot :=
  rfl

/-- Bi-implication `A ↔ B`, defined as `(A → B) ∧ (B → A)`. -/
def iff {P : Type u} (A B : Formula P) : Formula P :=
  .and (.imp A B) (.imp B A)

/-- Unfolding equation for `Formula.iff`. -/
theorem iff_def {P : Type u} (A B : Formula P) : A.iff B = .and (.imp A B) (.imp B A) :=
  rfl

/-- `Formula P` is inhabited by falsum `Formula.bot`. -/
instance {P : Type u} : Inhabited (Formula P) :=
  ⟨.bot⟩

/-- `Formula P` is nontrivial because `Formula.bot` and `Formula.top` are syntactically distinct. -/
instance {P : Type u} : Nontrivial (Formula P) :=
  ⟨⟨.bot, .top, by simp [top]⟩⟩

/-- Simultaneous uniform substitution of formulas for propositional variables. -/
def subst {P : Type u} {Q : Type v} (σ : P → Formula Q) : Formula P → Formula Q
  | .var p => σ p
  | .bot => .bot
  | .or A B => .or (A.subst σ) (B.subst σ)
  | .and A B => .and (A.subst σ) (B.subst σ)
  | .imp A B => .imp (A.subst σ) (B.subst σ)
  | .box A => .box (A.subst σ)

/-- Structural characterization of `Formula.subst` across all formula constructors. -/
theorem subst_def {P : Type u} {Q : Type v} (σ : P → Formula Q) (A : Formula P) :
    A.subst σ =
      match A with
      | .var p => σ p
      | .bot => .bot
      | .or B C => .or (B.subst σ) (C.subst σ)
      | .and B C => .and (B.subst σ) (C.subst σ)
      | .imp B C => .imp (B.subst σ) (C.subst σ)
      | .box B => .box (B.subst σ) := by
  cases A <;> rfl

/-- Uniform substitution on a propositional variable evaluates the substitution map. -/
@[simp, grind =]
theorem subst_var {P : Type u} {Q : Type v} (σ : P → Formula Q) (p : P) :
    (Formula.var p).subst σ = σ p :=
  rfl

/-- Uniform substitution preserves `⊥`. -/
@[simp, grind =]
theorem subst_bot {P : Type u} {Q : Type v} (σ : P → Formula Q) :
    (Formula.bot : Formula P).subst σ = .bot :=
  rfl

/-- Uniform substitution commutes with disjunction. -/
@[simp, grind =]
theorem subst_or {P : Type u} {Q : Type v} (σ : P → Formula Q) (A B : Formula P) :
    (A.or B).subst σ = (A.subst σ).or (B.subst σ) :=
  rfl

/-- Uniform substitution commutes with conjunction. -/
@[simp, grind =]
theorem subst_and {P : Type u} {Q : Type v} (σ : P → Formula Q) (A B : Formula P) :
    (A.and B).subst σ = (A.subst σ).and (B.subst σ) :=
  rfl

/-- Uniform substitution commutes with implication. -/
@[simp, grind =]
theorem subst_imp {P : Type u} {Q : Type v} (σ : P → Formula Q) (A B : Formula P) :
    (A.imp B).subst σ = (A.subst σ).imp (B.subst σ) :=
  rfl

/-- Uniform substitution commutes with the necessity modality `□`. -/
@[simp, grind =]
theorem subst_box {P : Type u} {Q : Type v} (σ : P → Formula Q) (A : Formula P) :
    A.box.subst σ = (A.subst σ).box :=
  rfl

/-- Uniform substitution preserves `⊤`. -/
@[simp, grind =]
theorem subst_top {P : Type u} {Q : Type v} (σ : P → Formula Q) :
    (Formula.top : Formula P).subst σ = .top :=
  rfl

/-- Uniform substitution commutes with derived negation. -/
@[simp, grind =]
theorem subst_neg {P : Type u} {Q : Type v} (σ : P → Formula Q) (A : Formula P) :
    A.neg.subst σ = (A.subst σ).neg :=
  rfl

/-- Uniform substitution commutes with derived bi-implication. -/
@[simp, grind =]
theorem subst_iff {P : Type u} {Q : Type v} (σ : P → Formula Q) (A B : Formula P) :
    (A.iff B).subst σ = (A.subst σ).iff (B.subst σ) :=
  rfl

/-- Substituting each variable by itself leaves any formula unchanged. -/
@[simp, grind =]
theorem subst_var_eq_self {P : Type u} (A : Formula P) :
    A.subst Formula.var = A := by
  induction A <;> simp_all

/-- Sequential uniform substitutions compose by substituting into the first map's images. -/
theorem subst_subst {P : Type u} {Q : Type v} {R : Type w}
    (σ : P → Formula Q) (τ : Q → Formula R) (A : Formula P) :
    (A.subst σ).subst τ = A.subst (fun p => (σ p).subst τ) := by
  induction A <;> simp_all

end Formula

/-! ### Intuitionistic Modal Logics -/

/-- A set of intuitionistic modal formulas is an intuitionistic modal logic when it is closed under
modus ponens, uniform substitution, and modal generalization. -/
def IsIntModalLogic {P : Type u} (Γ : Set (Formula P)) : Prop :=
  (∀ {A B : Formula P}, A ∈ Γ → A.imp B ∈ Γ → B ∈ Γ) ∧
  (∀ (σ : P → Formula P) {A : Formula P}, A ∈ Γ → A.subst σ ∈ Γ) ∧
  (∀ {A : Formula P}, A ∈ Γ → A.box ∈ Γ)

/-- Unfolding equation for `IsIntModalLogic`. -/
theorem isIntModalLogic_def {P : Type u} (Γ : Set (Formula P)) :
    IsIntModalLogic Γ =
      ((∀ {A B : Formula P}, A ∈ Γ → A.imp B ∈ Γ → B ∈ Γ) ∧
        (∀ (σ : P → Formula P) {A : Formula P}, A ∈ Γ → A.subst σ ∈ Γ) ∧
        (∀ {A : Formula P}, A ∈ Γ → A.box ∈ Γ)) :=
  rfl

/-- Equivalence characterization of `IsIntModalLogic`. -/
theorem isIntModalLogic_iff {P : Type u} {Γ : Set (Formula P)} :
    IsIntModalLogic Γ ↔
      (∀ {A B : Formula P}, A ∈ Γ → A.imp B ∈ Γ → B ∈ Γ) ∧
      (∀ (σ : P → Formula P) {A : Formula P}, A ∈ Γ → A.subst σ ∈ Γ) ∧
      (∀ {A : Formula P}, A ∈ Γ → A.box ∈ Γ) :=
  Iff.rfl

/-- Modus ponens closure for an `IsIntModalLogic`. -/
theorem IsIntModalLogic.mp {P : Type u} {Γ : Set (Formula P)} (hΓ : IsIntModalLogic Γ)
    {A B : Formula P} (hA : A ∈ Γ) (hImp : A.imp B ∈ Γ) : B ∈ Γ :=
  hΓ.1 hA hImp

/-- Uniform substitution closure for an `IsIntModalLogic`. -/
theorem IsIntModalLogic.subst {P : Type u} {Γ : Set (Formula P)} (hΓ : IsIntModalLogic Γ)
    (σ : P → Formula P) {A : Formula P} (hA : A ∈ Γ) : A.subst σ ∈ Γ :=
  hΓ.2.1 σ hA

/-- Modal generalization closure for an `IsIntModalLogic`. -/
theorem IsIntModalLogic.box {P : Type u} {Γ : Set (Formula P)} (hΓ : IsIntModalLogic Γ)
    {A : Formula P} (hA : A ∈ Γ) : A.box ∈ Γ :=
  hΓ.2.2 hA

/-! ### Axioms of the `iS4h` Calculus -/

/-- Propositional `iS4h` axiom `(A_1)`: `p → (q → p)`. -/
def axiomA1 {P : Type u} (p q : P) : Formula P :=
  .imp (.var p) (.imp (.var q) (.var p))

/-- Propositional `iS4h` axiom `(A_2)`: `(p → (q → r)) → ((p → q) → (p → r))`. -/
def axiomA2 {P : Type u} (p q r : P) : Formula P :=
  .imp (.imp (.var p) (.imp (.var q) (.var r)))
    (.imp (.imp (.var p) (.var q)) (.imp (.var p) (.var r)))

/-- Propositional `iS4h` axiom `(A_3)`: `p → (p ∨ q)`. -/
def axiomA3 {P : Type u} (p q : P) : Formula P :=
  .imp (.var p) (.or (.var p) (.var q))

/-- Propositional `iS4h` axiom `(A_4)`: `q → (p ∨ q)`. -/
def axiomA4 {P : Type u} (p q : P) : Formula P :=
  .imp (.var q) (.or (.var p) (.var q))

/-- Propositional `iS4h` axiom `(A_5)`: `(p → r) → ((q → r) → ((p ∨ q) → r))`. -/
def axiomA5 {P : Type u} (p q r : P) : Formula P :=
  .imp (.imp (.var p) (.var r))
    (.imp (.imp (.var q) (.var r)) (.imp (.or (.var p) (.var q)) (.var r)))

/-- Propositional `iS4h` axiom `(A_6)`: `(p ∧ q) → p`. -/
def axiomA6 {P : Type u} (p q : P) : Formula P :=
  .imp (.and (.var p) (.var q)) (.var p)

/-- Propositional `iS4h` axiom `(A_7)`: `(p ∧ q) → q`. -/
def axiomA7 {P : Type u} (p q : P) : Formula P :=
  .imp (.and (.var p) (.var q)) (.var q)

/-- Propositional `iS4h` axiom `(A_8)`: `(p → q) → ((p → r) → (p → (q ∧ r)))`. -/
def axiomA8 {P : Type u} (p q r : P) : Formula P :=
  .imp (.imp (.var p) (.var q))
    (.imp (.imp (.var p) (.var r)) (.imp (.var p) (.and (.var q) (.var r))))

/-- Propositional `iS4h` axiom `(A_9)`: `⊥ → p`. -/
def axiomA9 {P : Type u} (p : P) : Formula P :=
  .imp .bot (.var p)

/-- Modal `iS4h` distribution axiom `(K)`: `□(p → q) → (□p → □q)`. -/
def axiomK {P : Type u} (p q : P) : Formula P :=
  .imp (.box (.imp (.var p) (.var q))) (.imp (.box (.var p)) (.box (.var q)))

/-- Modal `iS4h` reflexivity axiom `(T)`: `□p → p`. -/
def axiomT {P : Type u} (p : P) : Formula P :=
  .imp (.box (.var p)) (.var p)

/-- Modal `iS4h` transitivity axiom `(4)`: `□p → □□p`. -/
def axiomFour {P : Type u} (p : P) : Formula P :=
  .imp (.box (.var p)) (.box (.box (.var p)))

/-- Predicate selecting the nine intuitionistic propositional variable-axiom families `A_1`–`A_9`
of `iS4h`. -/
inductive IsPropositionalAxiom {P : Type u} : Formula P → Prop where
  /-- Instance of `(A_1)`. -/
  | a1 (p q : P) : IsPropositionalAxiom (axiomA1 p q)
  /-- Instance of `(A_2)`. -/
  | a2 (p q r : P) : IsPropositionalAxiom (axiomA2 p q r)
  /-- Instance of `(A_3)`. -/
  | a3 (p q : P) : IsPropositionalAxiom (axiomA3 p q)
  /-- Instance of `(A_4)`. -/
  | a4 (p q : P) : IsPropositionalAxiom (axiomA4 p q)
  /-- Instance of `(A_5)`. -/
  | a5 (p q r : P) : IsPropositionalAxiom (axiomA5 p q r)
  /-- Instance of `(A_6)`. -/
  | a6 (p q : P) : IsPropositionalAxiom (axiomA6 p q)
  /-- Instance of `(A_7)`. -/
  | a7 (p q : P) : IsPropositionalAxiom (axiomA7 p q)
  /-- Instance of `(A_8)`. -/
  | a8 (p q r : P) : IsPropositionalAxiom (axiomA8 p q r)
  /-- Instance of `(A_9)`. -/
  | a9 (p : P) : IsPropositionalAxiom (axiomA9 p)

/-- Explicit existential characterization of `IsPropositionalAxiom`. -/
theorem isPropositionalAxiom_iff {P : Type u} {A : Formula P} :
    IsPropositionalAxiom A ↔
      (∃ p q, A = axiomA1 p q) ∨
      (∃ p q r, A = axiomA2 p q r) ∨
      (∃ p q, A = axiomA3 p q) ∨
      (∃ p q, A = axiomA4 p q) ∨
      (∃ p q r, A = axiomA5 p q r) ∨
      (∃ p q, A = axiomA6 p q) ∨
      (∃ p q, A = axiomA7 p q) ∨
      (∃ p q r, A = axiomA8 p q r) ∨
      (∃ p, A = axiomA9 p) := by
  constructor
  · rintro (⟨p, q⟩ | ⟨p, q, r⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q, r⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q, r⟩ | ⟨p⟩)
    · exact Or.inl ⟨p, q, rfl⟩
    · exact Or.inr (Or.inl ⟨p, q, r, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p, q, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, r, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, r, rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, rfl⟩)))))))
  · rintro (⟨p, q, rfl⟩ | ⟨p, q, r, rfl⟩ | ⟨p, q, rfl⟩ | ⟨p, q, rfl⟩ | ⟨p, q, r, rfl⟩ |
      ⟨p, q, rfl⟩ | ⟨p, q, rfl⟩ | ⟨p, q, r, rfl⟩ | ⟨p, rfl⟩)
    · exact .a1 p q
    · exact .a2 p q r
    · exact .a3 p q
    · exact .a4 p q
    · exact .a5 p q r
    · exact .a6 p q
    · exact .a7 p q
    · exact .a8 p q r
    · exact .a9 p

/-- Predicate selecting all axioms (`A_1`–`A_9`, `K`, `T`, `4`) of the `iS4h` calculus. -/
inductive IsIS4hAxiom {P : Type u} : Formula P → Prop where
  /-- Any propositional axiom `A_1`–`A_9` is an `iS4h` axiom. -/
  | prop {A : Formula P} (h : IsPropositionalAxiom A) : IsIS4hAxiom A
  /-- Modal distribution axiom `(K)`. -/
  | k (p q : P) : IsIS4hAxiom (axiomK p q)
  /-- Modal reflexivity axiom `(T)`. -/
  | t (p : P) : IsIS4hAxiom (axiomT p)
  /-- Modal transitivity axiom `(4)`. -/
  | four (p : P) : IsIS4hAxiom (axiomFour p)

/-- Explicit characterization of `IsIS4hAxiom` in terms of `IsPropositionalAxiom` and the modal
axioms `(K)`, `(T)`, and `(4)`. -/
theorem isIS4hAxiom_iff {P : Type u} {A : Formula P} :
    IsIS4hAxiom A ↔
      IsPropositionalAxiom A ∨
      (∃ p q, A = axiomK p q) ∨
      (∃ p, A = axiomT p) ∨
      (∃ p, A = axiomFour p) := by
  constructor
  · rintro (h | ⟨p, q⟩ | ⟨p⟩ | ⟨p⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨p, q, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨p, rfl⟩))
  · rintro (h | ⟨p, q, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact .prop h
    · exact .k p q
    · exact .t p
    · exact .four p

/-! ### Syntactic Consequence, Theorems, and the Literal Rule Comparison -/

/-- Syntactic consequence `Γ ⊢ A` of the `iS4h` Hilbert calculus, generated by the five rules
`(Ax)`, `(C)`, `(MP)`, `(US)`, and `(G)` together with weakening of theorems (`∅ ⊢ A`) to any
context `Γ`. -/
inductive Derivable {P : Type u} : Set (Formula P) → Formula P → Prop where
  /-- Rule `(Ax)`: every `iS4h` axiom is derivable from the empty context. -/
  | ax {A : Formula P} (h : IsIS4hAxiom A) : Derivable ∅ A
  /-- Rule `(C)`: every formula in `Γ` is derivable from `Γ`. -/
  | hyp {Γ : Set (Formula P)} {A : Formula P} (h : A ∈ Γ) : Derivable Γ A
  /-- Rule `(MP)`: modus ponens within context `Γ`. -/
  | mp {Γ : Set (Formula P)} {A B : Formula P}
      (hImp : Derivable Γ (A.imp B)) (hA : Derivable Γ A) : Derivable Γ B
  /-- Rule `(US)`: uniform substitution on theorems (`∅ ⊢ A`). -/
  | us {A : Formula P} (σ : P → Formula P) (h : Derivable ∅ A) : Derivable ∅ (A.subst σ)
  /-- Rule `(G)`: modal generalization from `∅ ⊢ A` to `Γ ⊢ □A`. -/
  | gen {Γ : Set (Formula P)} {A : Formula P} (h : Derivable ∅ A) : Derivable Γ A.box
  /-- Weakening from `∅` to `Γ`: any theorem of `iS4h` is derivable in every context `Γ`. -/
  | of_empty {Γ : Set (Formula P)} {A : Formula P} (h : Derivable ∅ A) : Derivable Γ A

/-- Theoremhood `⊢ A` in `iS4h`, defined as derivability from the empty set of hypotheses. -/
abbrev IsProvable {P : Type u} (A : Formula P) : Prop :=
  Derivable ∅ A

/-- Unfolding equation for `IsProvable`. -/
theorem isTheorem_def {P : Type u} (A : Formula P) :
    IsProvable A = Derivable ∅ A :=
  rfl

/-- Equivalence characterization of `IsProvable`. -/
theorem isTheorem_iff {P : Type u} {A : Formula P} :
    IsProvable A ↔ Derivable ∅ A :=
  Iff.rfl

/-- Every `iS4h` theorem is derivable in an arbitrary hypothesis set `Γ`. -/
theorem IsTheorem.toDerivable {P : Type u} {A : Formula P} (h : IsProvable A)
    (Γ : Set (Formula P)) : Derivable Γ A :=
  Derivable.of_empty h

/-- Modus ponens specialized to `IsProvable`. -/
theorem IsTheorem.mp {P : Type u} {A B : Formula P} (hImp : IsProvable (A.imp B))
    (hA : IsProvable A) : IsProvable B :=
  Derivable.mp hImp hA

/-- Uniform substitution specialized to `IsProvable`. -/
theorem IsTheorem.us {P : Type u} {A : Formula P} (σ : P → Formula P) (h : IsProvable A) :
    IsProvable (A.subst σ) :=
  Derivable.us σ h

/-- Modal generalization specialized to `IsProvable`. -/
theorem IsTheorem.gen {P : Type u} {A : Formula P} (h : IsProvable A) : IsProvable A.box :=
  Derivable.gen h

/-- The `iS4h` logic over `P`, defined as the set of all `iS4h` theorems. -/
def iS4hLogic (P : Type u) : Set (Formula P) :=
  {A | IsProvable A}

/-- Unfolding equation for `iS4hLogic`. -/
theorem iS4hLogic_def (P : Type u) :
    iS4hLogic P = {A | IsProvable A} :=
  rfl

/-- Membership in `iS4hLogic P` is theoremhood `IsProvable`. -/
@[simp, grind =]
theorem mem_iS4hLogic_iff {P : Type u} {A : Formula P} :
    A ∈ iS4hLogic P ↔ IsProvable A :=
  Iff.rfl

/-- The set of `iS4h` theorems forms an intuitionistic modal logic. -/
theorem isIntModalLogic_iS4hLogic (P : Type u) : IsIntModalLogic (iS4hLogic P) :=
  ⟨fun hA hImp => Derivable.mp hImp hA, fun σ _ hA => Derivable.us σ hA, fun hA => Derivable.gen hA⟩

/-- Literal five-clause consequence relation omitting theorem weakening from `∅` to `Γ`. -/
inductive LiteralDerivable {P : Type u} : Set (Formula P) → Formula P → Prop where
  /-- Literal rule `(Ax)` on `∅`. -/
  | ax {A : Formula P} (h : IsIS4hAxiom A) : LiteralDerivable ∅ A
  /-- Literal rule `(C)` on `Γ`. -/
  | hyp {Γ : Set (Formula P)} {A : Formula P} (h : A ∈ Γ) : LiteralDerivable Γ A
  /-- Literal rule `(MP)` on `Γ`. -/
  | mp {Γ : Set (Formula P)} {A B : Formula P}
      (hImp : LiteralDerivable Γ (A.imp B)) (hA : LiteralDerivable Γ A) : LiteralDerivable Γ B
  /-- Literal rule `(US)` on `∅`. -/
  | us {A : Formula P} (σ : P → Formula P) (h : LiteralDerivable ∅ A) :
      LiteralDerivable ∅ (A.subst σ)
  /-- Literal rule `(G)` from `∅` to `Γ`. -/
  | gen {Γ : Set (Formula P)} {A : Formula P} (h : LiteralDerivable ∅ A) :
      LiteralDerivable Γ A.box

/-- Every literal derivation is a valid `Derivable` derivation. -/
theorem LiteralDerivable.toDerivable {P : Type u} {Γ : Set (Formula P)} {A : Formula P}
    (h : LiteralDerivable Γ A) : Derivable Γ A := by
  induction h with
  | ax hAx => exact .ax hAx
  | hyp hMem => exact .hyp hMem
  | mp _ _ ihImp ihA => exact .mp ihImp ihA
  | us σ _ ih => exact .us σ ih
  | gen _ ih => exact .gen ih

private theorem derivable_to_literalDerivable_of_eq_empty {P : Type u} {Γ : Set (Formula P)}
    {A : Formula P} (h : Derivable Γ A) (hΓ : Γ = ∅) : LiteralDerivable ∅ A := by
  induction h with
  | ax hAx => exact .ax hAx
  | hyp hMem =>
      subst hΓ
      exact .hyp hMem
  | mp _ _ ihImp ihA => exact .mp (ihImp hΓ) (ihA hΓ)
  | us σ _ ih => exact .us σ (ih rfl)
  | gen _ ih => exact .gen (ih rfl)
  | of_empty _ ih => exact ih rfl

/-- On the empty context `∅`, `LiteralDerivable` and `Derivable` define the exact same theorems. -/
theorem literalDerivable_empty_iff {P : Type u} {A : Formula P} :
    LiteralDerivable (∅ : Set (Formula P)) A ↔ Derivable ∅ A :=
  ⟨LiteralDerivable.toDerivable, fun h => derivable_to_literalDerivable_of_eq_empty h rfl⟩

private theorem literalDerivable_mem_or_box_of_nonempty {P : Type u} {Γ : Set (Formula P)}
    {C : Formula P} (h : LiteralDerivable Γ C) (hNe : Γ ≠ ∅)
    (hNoImp : ∀ A B : Formula P, A.imp B ∉ Γ) :
    C ∈ Γ ∨ ∃ D : Formula P, C = D.box := by
  induction h with
  | ax _ => exact False.elim (hNe rfl)
  | hyp hMem => exact Or.inl hMem
  | mp _ _ ihImp _ =>
      rcases ihImp hNe hNoImp with hMem | ⟨D, hEq⟩
      · exact False.elim (hNoImp _ _ hMem)
      · cases hEq
  | us _ _ _ => exact False.elim (hNe rfl)
  | gen _ => exact Or.inr ⟨_, rfl⟩

/-- Without theorem weakening from `∅` to `Γ`, `{p}` cannot derive `p ∨ q` under
`LiteralDerivable`. -/
theorem not_literalDerivable_singleton_var_or {P : Type u} (p q : P) :
    ¬ LiteralDerivable {Formula.var p} (.or (.var p) (.var q)) := by
  intro h
  have hCases := literalDerivable_mem_or_box_of_nonempty h
    (Set.singleton_ne_empty _) (by simp)
  rcases hCases with hMem | ⟨D, hEq⟩
  · simp at hMem
  · cases hEq

/-- Without theorem weakening from `∅` to `Γ`, `{p}` cannot even derive the axiom `⊥ → p` under
`LiteralDerivable`. -/
theorem not_literalDerivable_singleton_var_bot_imp {P : Type u} (p : P) :
    ¬ LiteralDerivable {Formula.var p} (.imp .bot (.var p)) := by
  intro h
  have hCases := literalDerivable_mem_or_box_of_nonempty h
    (Set.singleton_ne_empty _) (by simp)
  rcases hCases with hMem | ⟨D, hEq⟩
  · simp at hMem
  · cases hEq

/-! ### Structural Properties: Monotonicity, Cut, and Finitary Compactness -/

/-- Monotonicity (weakening) of `Derivable` with respect to context inclusion. -/
theorem Derivable.mono {P : Type u} {Γ Δ : Set (Formula P)} {A : Formula P}
    (hSub : Γ ⊆ Δ) (h : Derivable Γ A) : Derivable Δ A := by
  induction h with
  | ax hAx => exact .of_empty (.ax hAx)
  | hyp hMem => exact .hyp (hSub hMem)
  | mp _ _ ihImp ihA => exact .mp (ihImp hSub) (ihA hSub)
  | us σ h0 _ => exact .of_empty (.us σ h0)
  | gen h0 _ => exact .gen h0
  | of_empty h0 _ => exact .of_empty h0

/-- Cut admissibility for `Derivable`: an assumption `A` derivable from `Γ` can be eliminated from
`insert A Γ`. -/
theorem Derivable.cut {P : Type u} {Γ : Set (Formula P)} {A B : Formula P}
    (hAB : Derivable (insert A Γ) B) (hA : Derivable Γ A) : Derivable Γ B := by
  have aux : ∀ {Δ : Set (Formula P)} {C : Formula P},
      Derivable Δ C → Δ = insert A Γ → Derivable Γ C := by
    intro Δ C hDer
    induction hDer with
    | ax hAx => intro _; exact .of_empty (.ax hAx)
    | hyp hMem =>
        intro hEq
        rw [hEq, Set.mem_insert_iff] at hMem
        rcases hMem with rfl | hIn
        · exact hA
        · exact .hyp hIn
    | mp _ _ ihImp ihX => intro hEq; exact .mp (ihImp hEq) (ihX hEq)
    | us σ h0 _ => intro _; exact .of_empty (.us σ h0)
    | gen h0 _ => intro _; exact .gen h0
    | of_empty h0 _ => intro _; exact .of_empty h0
  exact aux hAB rfl

/-- Finitary compactness of `Derivable`: any derivation from `Γ` uses only a finite subset of
`Γ`. -/
theorem derivable_iff_exists_finset_subset {P : Type u} {Γ : Set (Formula P)} {A : Formula P} :
    Derivable Γ A ↔
      ∃ s : Finset (Formula P), (↑s : Set (Formula P)) ⊆ Γ ∧ Derivable (↑s) A := by
  constructor
  · intro h
    classical
    induction h with
    | ax hAx => exact ⟨∅, by simp, Finset.coe_empty ▸ .ax hAx⟩
    | @hyp _ B hMem =>
        exact ⟨{B}, by simp [hMem], Finset.coe_singleton B ▸ .hyp (Set.mem_singleton B)⟩
    | mp _ _ ihImp ihA =>
        rcases ihImp with ⟨s₁, hs₁, hd₁⟩
        rcases ihA with ⟨s₂, hs₂, hd₂⟩
        refine ⟨s₁ ∪ s₂, ?_, ?_⟩
        · rw [Finset.coe_union]
          exact Set.union_subset hs₁ hs₂
        · have hSub₁ : (↑s₁ : Set (Formula P)) ⊆ ↑(s₁ ∪ s₂) := by
            rw [Finset.coe_union]; exact Set.subset_union_left
          have hSub₂ : (↑s₂ : Set (Formula P)) ⊆ ↑(s₁ ∪ s₂) := by
            rw [Finset.coe_union]; exact Set.subset_union_right
          exact .mp (hd₁.mono hSub₁) (hd₂.mono hSub₂)
    | us σ h0 _ => exact ⟨∅, by simp, Finset.coe_empty ▸ .us σ h0⟩
    | gen h0 _ => exact ⟨∅, by simp, Finset.coe_empty ▸ .gen h0⟩
    | of_empty h0 _ => exact ⟨∅, by simp, Finset.coe_empty ▸ .of_empty h0⟩
  · rintro ⟨s, hs, hDer⟩
    exact hDer.mono hs

/-! ### Schematic Axiom Instances and the Deduction Theorem -/

private theorem exists_three_ne (P : Type u) [Infinite P] :
    ∃ p₀ p₁ p₂ : P, p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ := by
  classical
  obtain ⟨p₀, -⟩ := Infinite.exists_notMem_finset (∅ : Finset P)
  obtain ⟨p₁, hp₁⟩ := Infinite.exists_notMem_finset ({p₀} : Finset P)
  obtain ⟨p₂, hp₂⟩ := Infinite.exists_notMem_finset ({p₀, p₁} : Finset P)
  refine ⟨p₀, p₁, p₂, ?_, ?_, ?_⟩ <;> simp_all [ne_comm]

section InfiniteVars

variable {P : Type u} [Infinite P]

private theorem isTheorem_subst₁ {F : P → Formula P} (hAx : ∀ p, IsIS4hAxiom (F p))
    {G : Formula P} (A : Formula P)
    (hEq : ∀ (p₀ : P) (σ : P → Formula P), σ p₀ = A → (F p₀).subst σ = G) :
    IsProvable G := by
  obtain ⟨p₀, _, _, -, -, -⟩ := exists_three_ne P
  exact hEq p₀ (fun _ => A) rfl ▸ Derivable.us (fun _ => A) (Derivable.ax (hAx p₀))

private theorem isTheorem_subst₂ {F : P → P → Formula P} (hAx : ∀ p q, IsIS4hAxiom (F p q))
    {G : Formula P} (A B : Formula P)
    (hEq : ∀ (p₀ p₁ : P) (σ : P → Formula P),
      σ p₀ = A → σ p₁ = B → (F p₀ p₁).subst σ = G) :
    IsProvable G := by
  classical
  obtain ⟨p₀, p₁, _, h₀₁, -, -⟩ := exists_three_ne P
  let σ : P → Formula P := fun x => if x = p₀ then A else B
  exact hEq p₀ p₁ σ (by simp [σ]) (by simp [σ, h₀₁.symm]) ▸
    Derivable.us σ (Derivable.ax (hAx p₀ p₁))

private theorem isTheorem_subst₃ {F : P → P → P → Formula P}
    (hAx : ∀ p q r, IsIS4hAxiom (F p q r)) {G : Formula P} (A B C : Formula P)
    (hEq : ∀ (p₀ p₁ p₂ : P) (σ : P → Formula P),
      σ p₀ = A → σ p₁ = B → σ p₂ = C → (F p₀ p₁ p₂).subst σ = G) :
    IsProvable G := by
  classical
  obtain ⟨p₀, p₁, p₂, h₀₁, h₀₂, h₁₂⟩ := exists_three_ne P
  let σ : P → Formula P := fun x => if x = p₀ then A else if x = p₁ then B else C
  exact hEq p₀ p₁ p₂ σ (by simp [σ]) (by simp [σ, h₀₁.symm])
    (by simp [σ, h₀₂.symm, h₁₂.symm]) ▸ Derivable.us σ (Derivable.ax (hAx p₀ p₁ p₂))

/-- Every formula-level instance `A → (B → A)` of `(A_1)` is a theorem of `iS4h`. -/
theorem isTheorem_axiomA1 (A B : Formula P) : IsProvable (A.imp (B.imp A)) :=
  isTheorem_subst₂ (fun p q => .prop (.a1 p q)) A B
    (fun _ _ _ hA hB => by simp [axiomA1, hA, hB])

/-- Every formula-level instance `(A → (B → C)) → ((A → B) → (A → C))` of `(A_2)` is a theorem of
`iS4h`. -/
theorem isTheorem_axiomA2 (A B C : Formula P) :
    IsProvable ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))) :=
  isTheorem_subst₃ (fun p q r => .prop (.a2 p q r)) A B C
    (fun _ _ _ _ hA hB hC => by simp [axiomA2, hA, hB, hC])

/-- Every formula-level instance `A → (A ∨ B)` of `(A_3)` is a theorem of `iS4h`. -/
theorem isTheorem_axiomA3 (A B : Formula P) : IsProvable (A.imp (A.or B)) :=
  isTheorem_subst₂ (fun p q => .prop (.a3 p q)) A B
    (fun _ _ _ hA hB => by simp [axiomA3, hA, hB])

/-- Every formula-level instance `B → (A ∨ B)` of `(A_4)` is a theorem of `iS4h`. -/
theorem isTheorem_axiomA4 (A B : Formula P) : IsProvable (B.imp (A.or B)) :=
  isTheorem_subst₂ (fun p q => .prop (.a4 p q)) A B
    (fun _ _ _ hA hB => by simp [axiomA4, hA, hB])

/-- Every formula-level instance `(A → C) → ((B → C) → ((A ∨ B) → C))` of `(A_5)` is a theorem of
`iS4h`. -/
theorem isTheorem_axiomA5 (A B C : Formula P) :
    IsProvable ((A.imp C).imp ((B.imp C).imp ((A.or B).imp C))) :=
  isTheorem_subst₃ (fun p q r => .prop (.a5 p q r)) A B C
    (fun _ _ _ _ hA hB hC => by simp [axiomA5, hA, hB, hC])

/-- Every formula-level instance `(A ∧ B) → A` of `(A_6)` is a theorem of `iS4h`. -/
theorem isTheorem_axiomA6 (A B : Formula P) : IsProvable ((A.and B).imp A) :=
  isTheorem_subst₂ (fun p q => .prop (.a6 p q)) A B
    (fun _ _ _ hA hB => by simp [axiomA6, hA, hB])

/-- Every formula-level instance `(A ∧ B) → B` of `(A_7)` is a theorem of `iS4h`. -/
theorem isTheorem_axiomA7 (A B : Formula P) : IsProvable ((A.and B).imp B) :=
  isTheorem_subst₂ (fun p q => .prop (.a7 p q)) A B
    (fun _ _ _ hA hB => by simp [axiomA7, hA, hB])

/-- Every formula-level instance `(A → B) → ((A → C) → (A → (B ∧ C)))` of `(A_8)` is a theorem of
`iS4h`. -/
theorem isTheorem_axiomA8 (A B C : Formula P) :
    IsProvable ((A.imp B).imp ((A.imp C).imp (A.imp (B.and C)))) :=
  isTheorem_subst₃ (fun p q r => .prop (.a8 p q r)) A B C
    (fun _ _ _ _ hA hB hC => by simp [axiomA8, hA, hB, hC])

/-- Every formula-level instance `⊥ → A` of `(A_9)` is a theorem of `iS4h`. -/
theorem isTheorem_axiomA9 (A : Formula P) : IsProvable (Formula.bot.imp A) :=
  isTheorem_subst₁ (fun p => .prop (.a9 p)) A (fun _ _ hA => by simp [axiomA9, hA])

/-- Every formula-level instance `□(A → B) → (□A → □B)` of `(K)` is a theorem of `iS4h`. -/
theorem isTheorem_axiomK (A B : Formula P) :
    IsProvable ((A.imp B).box.imp (A.box.imp B.box)) :=
  isTheorem_subst₂ (fun p q => .k p q) A B
    (fun _ _ _ hA hB => by simp [axiomK, hA, hB])

/-- Every formula-level instance `□A → A` of `(T)` is a theorem of `iS4h`. -/
theorem isTheorem_axiomT (A : Formula P) : IsProvable (A.box.imp A) :=
  isTheorem_subst₁ (fun p => .t p) A (fun _ _ hA => by simp [axiomT, hA])

/-- Every formula-level instance `□A → □□A` of `(4)` is a theorem of `iS4h`. -/
theorem isTheorem_axiomFour (A : Formula P) : IsProvable (A.box.imp A.box.box) :=
  isTheorem_subst₁ (fun p => .four p) A (fun _ _ hA => by simp [axiomFour, hA])

/-- Reflexivity of implication `A → A` is a theorem of `iS4h`. -/
theorem isTheorem_imp_refl (A : Formula P) : IsProvable (A.imp A) := by
  have h1 := isTheorem_axiomA2 A (A.imp A) A
  have h2 := isTheorem_axiomA1 A (A.imp A)
  have h3 := isTheorem_axiomA1 A A
  exact IsTheorem.mp (IsTheorem.mp h1 h2) h3

/-- The constant `⊤` (`⊥ → ⊥`) is a theorem of `iS4h`. -/
theorem isTheorem_top : IsProvable (Formula.top : Formula P) :=
  isTheorem_imp_refl .bot

/-- Deduction theorem for `iS4h`: `insert A Γ ⊢ B` holds if and only if `Γ ⊢ A → B`. -/
theorem derivable_insert_iff {Γ : Set (Formula P)} {A B : Formula P} :
    Derivable (insert A Γ) B ↔ Derivable Γ (A.imp B) := by
  constructor
  · have aux : ∀ {Δ : Set (Formula P)} {C : Formula P},
        Derivable Δ C → Δ = insert A Γ → Derivable Γ (A.imp C) := by
      intro Δ C hDer
      induction hDer with
      | ax hAx =>
          intro _
          exact .mp (IsTheorem.toDerivable (isTheorem_axiomA1 _ A) Γ) (.of_empty (.ax hAx))
      | @hyp _ C hMem =>
          intro hEq
          rw [hEq, Set.mem_insert_iff] at hMem
          rcases hMem with rfl | hIn
          · exact IsTheorem.toDerivable (isTheorem_imp_refl C) Γ
          · exact .mp (IsTheorem.toDerivable (isTheorem_axiomA1 C A) Γ) (.hyp hIn)
      | mp _ _ ihImp ihX =>
          intro hEq
          exact .mp (.mp (IsTheorem.toDerivable (isTheorem_axiomA2 A _ _) Γ) (ihImp hEq)) (ihX hEq)
      | us σ h0 _ =>
          intro _
          exact .mp (IsTheorem.toDerivable (isTheorem_axiomA1 _ A) Γ) (.of_empty (.us σ h0))
      | gen h0 _ =>
          intro _
          exact .mp (IsTheorem.toDerivable (isTheorem_axiomA1 _ A) Γ) (.gen h0)
      | of_empty h0 _ =>
          intro _
          exact .mp (IsTheorem.toDerivable (isTheorem_axiomA1 _ A) Γ) (.of_empty h0)
    exact fun h => aux h rfl
  · intro hImp
    exact .mp (hImp.mono (Set.subset_insert A Γ)) (.hyp (Set.mem_insert A Γ))

/-- Specialization of the deduction theorem to `∅`: `⊢ A → B` holds if and only if `{A} ⊢ B`. -/
theorem isTheorem_imp_iff {A B : Formula P} :
    IsProvable (A.imp B) ↔ Derivable {A} B := by
  simpa [isTheorem_iff] using
    (derivable_insert_iff (Γ := (∅ : Set (Formula P))) (A := A) (B := B)).symm

/-! ### Propositional Intuitionistic Combinators -/

/-- Transitivity of implication inside context `Γ`. -/
theorem derivable_imp_trans {Γ : Set (Formula P)} {A B C : Formula P}
    (hAB : Derivable Γ (A.imp B)) (hBC : Derivable Γ (B.imp C)) :
    Derivable Γ (A.imp C) := by
  rw [← derivable_insert_iff]
  have hA : Derivable (insert A Γ) A := .hyp (Set.mem_insert A Γ)
  have hB : Derivable (insert A Γ) B := .mp (hAB.mono (Set.subset_insert A Γ)) hA
  exact .mp (hBC.mono (Set.subset_insert A Γ)) hB

/-- Theorem-level transitivity of implication. -/
theorem isTheorem_imp_trans {A B C : Formula P}
    (hAB : IsProvable (A.imp B)) (hBC : IsProvable (B.imp C)) :
    IsProvable (A.imp C) :=
  derivable_imp_trans hAB hBC

/-- Principle of explosion (`ex falso quodlibet`): `Γ ⊢ ⊥` implies `Γ ⊢ A`. -/
theorem derivable_ex_falso {Γ : Set (Formula P)} {A : Formula P}
    (hBot : Derivable Γ .bot) : Derivable Γ A :=
  .mp (IsTheorem.toDerivable (isTheorem_axiomA9 A) Γ) hBot

/-- Conjunction introduction theorem `⊢ A → (B → (A ∧ B))`. -/
theorem isTheorem_and_intro (A B : Formula P) :
    IsProvable (A.imp (B.imp (A.and B))) := by
  rw [isTheorem_iff, ← derivable_insert_iff, ← derivable_insert_iff]
  let Δ : Set (Formula P) := insert B (insert A ∅)
  have hA : Derivable Δ A := .hyp (Set.mem_insert_of_mem B (Set.mem_insert A ∅))
  have hB : Derivable Δ B := .hyp (Set.mem_insert B (insert A ∅))
  have hTopA : Derivable Δ (Formula.top.imp A) :=
    .mp (IsTheorem.toDerivable (isTheorem_axiomA1 A Formula.top) Δ) hA
  have hTopB : Derivable Δ (Formula.top.imp B) :=
    .mp (IsTheorem.toDerivable (isTheorem_axiomA1 B Formula.top) Δ) hB
  have hTopAB : Derivable Δ (Formula.top.imp (A.and B)) :=
    .mp (.mp (IsTheorem.toDerivable (isTheorem_axiomA8 Formula.top A B) Δ) hTopA) hTopB
  exact .mp hTopAB (IsTheorem.toDerivable isTheorem_top Δ)

/-- Conjunction introduction and elimination in context `Γ`: `Γ ⊢ A ∧ B` holds iff `Γ ⊢ A` and
`Γ ⊢ B`. -/
theorem derivable_and_iff {Γ : Set (Formula P)} {A B : Formula P} :
    Derivable Γ (A.and B) ↔ Derivable Γ A ∧ Derivable Γ B := by
  constructor
  · intro h
    exact ⟨.mp (IsTheorem.toDerivable (isTheorem_axiomA6 A B) Γ) h,
      .mp (IsTheorem.toDerivable (isTheorem_axiomA7 A B) Γ) h⟩
  · rintro ⟨hA, hB⟩
    exact .mp (.mp (IsTheorem.toDerivable (isTheorem_and_intro A B) Γ) hA) hB

/-- Left disjunction introduction in context `Γ`. -/
theorem derivable_or_inl {Γ : Set (Formula P)} {A B : Formula P}
    (hA : Derivable Γ A) : Derivable Γ (A.or B) :=
  .mp (IsTheorem.toDerivable (isTheorem_axiomA3 A B) Γ) hA

/-- Right disjunction introduction in context `Γ`. -/
theorem derivable_or_inr {Γ : Set (Formula P)} {A B : Formula P}
    (hB : Derivable Γ B) : Derivable Γ (A.or B) :=
  .mp (IsTheorem.toDerivable (isTheorem_axiomA4 A B) Γ) hB

/-- Disjunction elimination (case analysis) in context `Γ`. -/
theorem derivable_or_elim {Γ : Set (Formula P)} {A B C : Formula P}
    (hOr : Derivable Γ (A.or B)) (hA : Derivable (insert A Γ) C)
    (hB : Derivable (insert B Γ) C) : Derivable Γ C := by
  have hAC : Derivable Γ (A.imp C) := derivable_insert_iff.mp hA
  have hBC : Derivable Γ (B.imp C) := derivable_insert_iff.mp hB
  exact .mp (.mp (.mp (IsTheorem.toDerivable (isTheorem_axiomA5 A B C) Γ) hAC) hBC) hOr

/-! ### Modal `iS4h` Combinators -/

/-- Monotonicity rule for `□` on theorems: `⊢ A → B` implies `⊢ □A → □B`. -/
theorem isTheorem_box_imp_of_isTheorem {A B : Formula P}
    (h : IsProvable (A.imp B)) : IsProvable (A.box.imp B.box) :=
  IsTheorem.mp (isTheorem_axiomK A B) (IsTheorem.gen h)

/-- Necessitation of truth: `⊢ □⊤`. -/
theorem isTheorem_box_top : IsProvable (Formula.top : Formula P).box :=
  IsTheorem.gen isTheorem_top

/-- Distribution of `□` over conjunction in both directions: `⊢ □(A ∧ B) → (□A ∧ □B)` and
`⊢ (□A ∧ □B) → □(A ∧ B)`. -/
theorem isTheorem_box_and_iff (A B : Formula P) :
    IsProvable ((A.and B).box.imp (A.box.and B.box)) ∧
      IsProvable ((A.box.and B.box).imp (A.and B).box) := by
  refine ⟨?_, ?_⟩
  · have h1 := isTheorem_box_imp_of_isTheorem (isTheorem_axiomA6 A B)
    have h2 := isTheorem_box_imp_of_isTheorem (isTheorem_axiomA7 A B)
    exact IsTheorem.mp (IsTheorem.mp (isTheorem_axiomA8 (A.and B).box A.box B.box) h1) h2
  · rw [isTheorem_imp_iff]
    have hBoxAnd := Derivable.hyp (Set.mem_singleton (A.box.and B.box))
    rcases derivable_and_iff.mp hBoxAnd with ⟨hBoxA, hBoxB⟩
    have hStep1 := isTheorem_box_imp_of_isTheorem (isTheorem_and_intro A B)
    have hStep2 := isTheorem_imp_trans hStep1 (isTheorem_axiomK B (A.and B))
    exact .mp (.mp (IsTheorem.toDerivable hStep2 _) hBoxA) hBoxB

/-- Modal reflexivity combinator `⊢ □A → A`. -/
theorem isTheorem_box_elim (A : Formula P) : IsProvable (A.box.imp A) :=
  isTheorem_axiomT A

/-- Modal idempotence introduction combinator `⊢ □A → □□A`. -/
theorem isTheorem_box_idem_intro (A : Formula P) : IsProvable (A.box.imp A.box.box) :=
  isTheorem_axiomFour A

/-- Co-closure lift for `□`: `⊢ □A → B` implies `⊢ □A → □B`. -/
theorem isTheorem_box_imp_box_of_box_imp {A B : Formula P}
    (h : IsProvable (A.box.imp B)) : IsProvable (A.box.imp B.box) :=
  isTheorem_imp_trans (isTheorem_box_idem_intro A) (isTheorem_box_imp_of_isTheorem h)

end InfiniteVars

/-! ### Counterexample to Right-Associated Parenthesization of Axiom `(A_2)` -/

/-- Right-associated reading `p → ((q → r) → ((p → q) → (p → r)))` of the unparenthesized formula
`p → (q → r) → ((p → q) → (p → r))`. -/
def axiomA2RightAssoc {P : Type u} (p q r : P) : Formula P :=
  .imp (.var p) (.imp (.imp (.var q) (.var r))
    (.imp (.imp (.var p) (.var q)) (.imp (.var p) (.var r))))

/-- Variant `iS4h` axiom predicate replacing Frege's `axiomA2` with `axiomA2RightAssoc` while
keeping `(A_1)`, `(A_3)`–`(A_9)`, `(K)`, `(T)`, and `(4)` unchanged. -/
inductive IsRightAssocIS4hAxiom {P : Type u} : Formula P → Prop where
  /-- Instance of `(A_1)`. -/
  | a1 (p q : P) : IsRightAssocIS4hAxiom (axiomA1 p q)
  /-- Right-associated instance `p → ((q → r) → ((p → q) → (p → r)))`. -/
  | a2RightAssoc (p q r : P) : IsRightAssocIS4hAxiom (axiomA2RightAssoc p q r)
  /-- Instance of `(A_3)`. -/
  | a3 (p q : P) : IsRightAssocIS4hAxiom (axiomA3 p q)
  /-- Instance of `(A_4)`. -/
  | a4 (p q : P) : IsRightAssocIS4hAxiom (axiomA4 p q)
  /-- Instance of `(A_5)`. -/
  | a5 (p q r : P) : IsRightAssocIS4hAxiom (axiomA5 p q r)
  /-- Instance of `(A_6)`. -/
  | a6 (p q : P) : IsRightAssocIS4hAxiom (axiomA6 p q)
  /-- Instance of `(A_7)`. -/
  | a7 (p q : P) : IsRightAssocIS4hAxiom (axiomA7 p q)
  /-- Instance of `(A_8)`. -/
  | a8 (p q r : P) : IsRightAssocIS4hAxiom (axiomA8 p q r)
  /-- Instance of `(A_9)`. -/
  | a9 (p : P) : IsRightAssocIS4hAxiom (axiomA9 p)
  /-- Instance of `(K)`. -/
  | k (p q : P) : IsRightAssocIS4hAxiom (axiomK p q)
  /-- Instance of `(T)`. -/
  | t (p : P) : IsRightAssocIS4hAxiom (axiomT p)
  /-- Instance of `(4)`. -/
  | four (p : P) : IsRightAssocIS4hAxiom (axiomFour p)

/-- Syntactic consequence relation generated by `IsRightAssocIS4hAxiom` (including theorem
weakening `of_empty`). -/
inductive RightAssocDerivable {P : Type u} : Set (Formula P) → Formula P → Prop where
  /-- Empty-context axiom rule `(Ax)`. -/
  | ax {A : Formula P} (h : IsRightAssocIS4hAxiom A) : RightAssocDerivable ∅ A
  /-- Context membership rule `(C)`. -/
  | hyp {Γ : Set (Formula P)} {A : Formula P} (h : A ∈ Γ) : RightAssocDerivable Γ A
  /-- Modus ponens `(MP)`. -/
  | mp {Γ : Set (Formula P)} {A B : Formula P}
      (hImp : RightAssocDerivable Γ (A.imp B)) (hA : RightAssocDerivable Γ A) :
      RightAssocDerivable Γ B
  /-- Uniform substitution `(US)` on theorems. -/
  | us {A : Formula P} (σ : P → Formula P) (h : RightAssocDerivable ∅ A) :
      RightAssocDerivable ∅ (A.subst σ)
  /-- Modal generalization `(G)` from theorems. -/
  | gen {Γ : Set (Formula P)} {A : Formula P} (h : RightAssocDerivable ∅ A) :
      RightAssocDerivable Γ A.box
  /-- Weakening from `∅` to arbitrary contexts `Γ`. -/
  | of_empty {Γ : Set (Formula P)} {A : Formula P} (h : RightAssocDerivable ∅ A) :
      RightAssocDerivable Γ A

private def fin3WeakImp (a b : Fin 3) : Fin 3 :=
  if a ≤ b then 2 else 1

private def evalFin3Weak {P : Type u} (v : P → Fin 3) : Formula P → Fin 3
  | .var p => v p
  | .bot => 0
  | .or A B => max (evalFin3Weak v A) (evalFin3Weak v B)
  | .and A B => min (evalFin3Weak v A) (evalFin3Weak v B)
  | .imp A B => fin3WeakImp (evalFin3Weak v A) (evalFin3Weak v B)
  | .box A => evalFin3Weak v A

private theorem evalFin3Weak_subst {P : Type u} (v : P → Fin 3) (σ : P → Formula P)
    (A : Formula P) :
    evalFin3Weak v (A.subst σ) = evalFin3Weak (fun p => evalFin3Weak v (σ p)) A := by
  induction A <;> simp_all [evalFin3Weak]

private theorem fin3WeakImp_mp {a b : Fin 3} (hImp : fin3WeakImp a b = 2) (ha : a = 2) :
    b = 2 := by
  revert a b
  decide

private theorem evalFin3Weak_rightAssocAxiom {P : Type u} (v : P → Fin 3) {A : Formula P}
    (hAx : IsRightAssocIS4hAxiom A) : evalFin3Weak v A = 2 := by
  cases hAx with
  | a1 p q =>
      exact (by decide : ∀ a b : Fin 3, fin3WeakImp a (fin3WeakImp b a) = 2) (v p) (v q)
  | a2RightAssoc p q r =>
      exact (by decide : ∀ a b c : Fin 3,
        fin3WeakImp a (fin3WeakImp (fin3WeakImp b c)
          (fin3WeakImp (fin3WeakImp a b) (fin3WeakImp a c))) = 2) (v p) (v q) (v r)
  | a3 p q =>
      exact (by decide : ∀ a b : Fin 3, fin3WeakImp a (max a b) = 2) (v p) (v q)
  | a4 p q =>
      exact (by decide : ∀ a b : Fin 3, fin3WeakImp b (max a b) = 2) (v p) (v q)
  | a5 p q r =>
      exact (by decide : ∀ a b c : Fin 3,
        fin3WeakImp (fin3WeakImp a c)
          (fin3WeakImp (fin3WeakImp b c) (fin3WeakImp (max a b) c)) = 2) (v p) (v q) (v r)
  | a6 p q =>
      exact (by decide : ∀ a b : Fin 3, fin3WeakImp (min a b) a = 2) (v p) (v q)
  | a7 p q =>
      exact (by decide : ∀ a b : Fin 3, fin3WeakImp (min a b) b = 2) (v p) (v q)
  | a8 p q r =>
      exact (by decide : ∀ a b c : Fin 3,
        fin3WeakImp (fin3WeakImp a b)
          (fin3WeakImp (fin3WeakImp a c) (fin3WeakImp a (min b c))) = 2) (v p) (v q) (v r)
  | a9 p =>
      exact (by decide : ∀ a : Fin 3, fin3WeakImp 0 a = 2) (v p)
  | k p q =>
      exact (by decide : ∀ a b : Fin 3,
        fin3WeakImp (fin3WeakImp a b) (fin3WeakImp a b) = 2) (v p) (v q)
  | t p =>
      exact (by decide : ∀ a : Fin 3, fin3WeakImp a a = 2) (v p)
  | four p =>
      exact (by decide : ∀ a : Fin 3, fin3WeakImp a a = 2) (v p)

private theorem evalFin3Weak_of_rightAssocDerivable_empty {P : Type u} {Γ : Set (Formula P)}
    {A : Formula P} (h : RightAssocDerivable Γ A) (hEmpty : Γ = ∅) (v : P → Fin 3) :
    evalFin3Weak v A = 2 := by
  induction h generalizing v with
  | ax hAx => exact evalFin3Weak_rightAssocAxiom v hAx
  | hyp hMem =>
      rw [hEmpty] at hMem
      exact False.elim hMem
  | mp _ _ ihImp ihA =>
      exact fin3WeakImp_mp (ihImp hEmpty v) (ihA hEmpty v)
  | us σ _ ih =>
      rw [evalFin3Weak_subst]
      exact ih rfl (fun p => evalFin3Weak v (σ p))
  | gen _ ih =>
      exact ih rfl v
  | of_empty _ ih =>
      exact ih rfl v

/-- For any three distinct propositional variables `p, q, r`, Frege's axiom `axiomA2 p q r` is not
derivable from `∅` when `(A_2)` is replaced by its right-associated reading
`axiomA2RightAssoc`. -/
theorem not_rightAssocDerivable_empty_axiomA2 {P : Type u} {p q r : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ RightAssocDerivable ∅ (axiomA2 p q r) := by
  classical
  intro hDer
  let v : P → Fin 3 := fun x => if x = p then 1 else if x = q then 2 else 0
  have hvp : v p = 1 := by simp [v]
  have hvq : v q = 2 := by simp [v, hpq.symm]
  have hvr : v r = 0 := by simp [v, hpr.symm, hqr.symm]
  have hEval := evalFin3Weak_of_rightAssocDerivable_empty hDer rfl v
  change fin3WeakImp (fin3WeakImp (v p) (fin3WeakImp (v q) (v r)))
      (fin3WeakImp (fin3WeakImp (v p) (v q)) (fin3WeakImp (v p) (v r))) = 2 at hEval
  rw [hvp, hvq, hvr] at hEval
  exact (by decide :
    fin3WeakImp (fin3WeakImp 1 (fin3WeakImp 2 0))
      (fin3WeakImp (fin3WeakImp 1 2) (fin3WeakImp 1 0)) ≠ 2) hEval

/-- On `Formula ℕ`, `axiomA2 0 1 2` is not derivable from `∅` under `RightAssocDerivable`. -/
theorem not_rightAssocDerivable_empty_axiomA2_nat :
    ¬ RightAssocDerivable (P := ℕ) ∅ (axiomA2 0 1 2) :=
  not_rightAssocDerivable_empty_axiomA2 (by decide) (by decide) (by decide)

end Papers.arxiv_2608_18947
