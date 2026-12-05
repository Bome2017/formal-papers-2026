module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ngu Dang, Tim Jackman,
   "Convergent Gate Elimination and Constructive Circuit Lower Bounds", arXiv:2602.17942,
   https://arxiv.org/abs/2602.17942. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Confluence
public import Cslib.Foundations.Relation.RelatesInSteps
import Mathlib.Logic.Relation

/-!
# Convergent DeMorgan Formula Simplification (`R_B`) and Boolean Identities (`E_B`)

This module formalizes Section 3.1–3.2 of Carmosino, Dang, and Jackman (`arXiv:2602.17942`):

- Abstract rewriting notions (`Relation.Terminating`, `Relation.Confluent`, `Relation.Convergent`,
  `Relation.Normal`) from `Cslib.Foundations.Relation.Confluence`, together with Knuth–Bendix
  completion soundness (`knuthBendix_soundness`, `03-DeMorgan-Simp.tex:79-82`).
- DeMorgan formulas `DeMorganFormula V` over an arbitrary variable type `V` (`03-DeMorgan-Simp.tex`,
  Definition "DeMorgan Formulas as Terms", lines 57–64).
- The 25 Boolean identities `EBRootEq` / `EBStep` (`\label{def:gate-elim-identities}`,
  `03-DeMorgan-Simp.tex:37-48`) and their semantic soundness over Boolean assignments.
- The 16-rule Knuth–Bendix term rewriting system `RBRootStep` / `RBStep` (`\label{def:GE-TRS}`,
  `03-DeMorgan-Simp.tex:86-95`), its convergence (`rbStep_convergent`,
  `03-DeMorgan-Simp.tex:98-101`), equational equivalence
  with `EBStep` (`eqvGen_rbStep_eq_ebStep`), linear step bound (`rbStep_relatesInSteps_le`),
  explicit bottom-up normalizer `rbNormalize`, normal-form structural characterization
  (`rbNormalForm_trichotomy`, `03-DeMorgan-Simp.tex:16-20`), and closed-formula evaluation
  (`rbNormalize_closed_eq_eval`, `03-DeMorgan-Simp.tex:23`).
- The 10-rule left-linear subsystem `RBLinRootStep` / `RBLinStep` (`rbLinStep_convergent`), used as
  a sharp repair for collapse-free plain term graph rewriting.
-/

public section

namespace Papers.arxiv_2602_17942

open Relation

/-! ## 1. Measure Termination and Abstract Knuth–Bendix Soundness -/

/-- Any relation admitting a strictly decreasing `ℕ`-valued measure is terminating
(`Relation.Terminating`). -/
theorem terminating_of_nat_measure {α : Type*} {r : α → α → Prop} (μ : α → ℕ)
    (hdec : ∀ ⦃a b : α⦄, r a b → μ b < μ a) : Terminating r := by
  refine Subrelation.wf (r := InvImage (· < ·) μ) (fun {b a} hab ↦ hdec hab) ?_
  exact InvImage.wf μ Nat.lt_wfRel.wf

/-- If `μ` strictly decreases along `r`, every `k`-step reduction chain `a →^k b` satisfies
`k + μ b ≤ μ a`. -/
theorem relatesInSteps_add_measure_le {α : Type*} {r : α → α → Prop} (μ : α → ℕ)
    (hdec : ∀ ⦃a b : α⦄, r a b → μ b < μ a) {k : ℕ} {a b : α}
    (h : RelatesInSteps r a b k) : k + μ b ≤ μ a := by
  induction h with
  | refl => simp
  | tail _ _ _ _ hab ih =>
    have hlt := hdec hab
    omega

/-- If `μ` strictly decreases along `r`, every `k`-step reduction chain from `a` has length at most
`μ a`. -/
theorem relatesInSteps_le_measure {α : Type*} {r : α → α → Prop} (μ : α → ℕ)
    (hdec : ∀ ⦃a b : α⦄, r a b → μ b < μ a) {k : ℕ} {a b : α}
    (h : RelatesInSteps r a b k) : k ≤ μ a :=
  le_trans (Nat.le_add_right k (μ b)) (relatesInSteps_add_measure_le μ hdec h)

/-- An abstract Knuth–Bendix completion state `(E, R)` over a carrier `α`: pending equations `E`
and oriented rewrite rules `R`. -/
@[ext]
structure KBState (α : Type*) where
  /-- Remaining unoriented equations. -/
  eqns : α → α → Prop
  /-- Oriented rewrite rules. -/
  rules : α → α → Prop

/-- Sound inference step of abstract Knuth–Bendix completion (Huet 1981): preserves the joint
equational closure `EqvGen (eqns ⊔ rules)` and preserves termination of `rules` under a fixed
well-founded ordering `gt`. -/
def KBValidTransition {α : Type*} (gt : α → α → Prop) (S₁ S₂ : KBState α) : Prop :=
  (∀ ⦃a b : α⦄, S₂.rules a b → gt a b) ∧
  EqvGen (S₁.eqns ⊔ S₁.rules) = EqvGen (S₂.eqns ⊔ S₂.rules)

/-- **Abstract Knuth–Bendix Completion Soundness** (`03-DeMorgan-Simp.tex:79-82`): starting from
an equation set `E` with empty rule set, if a finite
sequence of sound completion transitions terminates in a state `(∅, R)` whose rules are contained
in a well-founded reduction order `gt` and locally confluent (all critical pairs joinable), then
`R` is convergent and has the exact same equational consequences as `E`. -/
theorem knuthBendix_soundness {α : Type*} {gt : α → α → Prop} (hwf : Terminating gt)
    {E R : α → α → Prop}
    (hrun : ReflTransGen (KBValidTransition gt) ⟨E, fun _ _ ↦ False⟩ ⟨fun _ _ ↦ False, R⟩)
    (hord : ∀ ⦃a b : α⦄, R a b → gt a b)
    (hloc : LocallyConfluent R) :
    Convergent R ∧ EqvGen R = EqvGen E := by
  have hterm : Terminating R := hwf.of_le hord
  have hconf : Confluent R := hloc.terminating_toConfluent hterm
  have heqv : EqvGen (E ⊔ fun _ _ ↦ False) = EqvGen ((fun _ _ ↦ False) ⊔ R) := by
    have hgen : ∀ S₁ S₂ : KBState α, ReflTransGen (KBValidTransition gt) S₁ S₂ →
        EqvGen (S₁.eqns ⊔ S₁.rules) = EqvGen (S₂.eqns ⊔ S₂.rules) := by
      intro S₁ S₂ hr
      induction hr with
      | refl => rfl
      | tail _ hstep ih => exact ih.trans hstep.2
    exact hgen _ _ hrun
  have hleft : (E ⊔ fun _ _ ↦ False) = E := by
    funext a b; exact or_false _
  have hright : ((fun _ _ ↦ False) ⊔ R) = R := by
    funext a b; exact false_or _
  rw [hleft, hright] at heqv
  exact ⟨⟨hconf, hterm⟩, heqv.symm⟩

/-! ## 2. DeMorgan Formulas as Terms (`03-DeMorgan-Simp.tex:57-64`) -/

/-- DeMorgan formulas `T(B, V)` over the signature `B = ⟨∧, ∨, ¬, 0, 1⟩` and variable type `V`. -/
inductive DeMorganFormula (V : Type*) : Type _
  /-- A propositional variable `v ∈ V`. -/
  | var (v : V) : DeMorganFormula V
  /-- The constant `0` (`false`). -/
  | zero : DeMorganFormula V
  /-- The constant `1` (`true`). -/
  | one : DeMorganFormula V
  /-- Unary negation `¬φ`. -/
  | not (φ : DeMorganFormula V) : DeMorganFormula V
  /-- Binary conjunction `φ ∧ ψ`. -/
  | and (φ ψ : DeMorganFormula V) : DeMorganFormula V
  /-- Binary disjunction `φ ∨ ψ`. -/
  | or (φ ψ : DeMorganFormula V) : DeMorganFormula V
  deriving DecidableEq

namespace DeMorganFormula

variable {V : Type*}

/-- Evaluate a `DeMorganFormula V` under a Boolean variable assignment `x : V → Bool`. -/
@[expose] def eval (x : V → Bool) : DeMorganFormula V → Bool
  | .var i => x i
  | .zero => false
  | .one => true
  | .not φ => !(eval x φ)
  | .and φ ψ => eval x φ && eval x ψ
  | .or φ ψ => eval x φ || eval x ψ

@[simp] theorem eval_var (x : V → Bool) (i : V) : eval x (.var i) = x i := rfl
@[simp] theorem eval_zero (x : V → Bool) : eval x .zero = false := rfl
@[simp] theorem eval_one (x : V → Bool) : eval x .one = true := rfl
@[simp] theorem eval_not (x : V → Bool) (φ : DeMorganFormula V) :
    eval x (.not φ) = !(eval x φ) := rfl
@[simp] theorem eval_and (x : V → Bool) (φ ψ : DeMorganFormula V) :
    eval x (.and φ ψ) = (eval x φ && eval x ψ) := rfl
@[simp] theorem eval_or (x : V → Bool) (φ ψ : DeMorganFormula V) :
    eval x (.or φ ψ) = (eval x φ || eval x ψ) := rfl

/-- Total operator and leaf node count of a `DeMorganFormula V`. -/
@[expose] def nodeCount : DeMorganFormula V → ℕ
  | .var _ => 1
  | .zero => 1
  | .one => 1
  | .not φ => φ.nodeCount + 1
  | .and φ ψ => φ.nodeCount + ψ.nodeCount + 1
  | .or φ ψ => φ.nodeCount + ψ.nodeCount + 1

/-- Number of binary `{∧, ∨}` operators in a `DeMorganFormula V`. -/
@[expose] def binaryCount : DeMorganFormula V → ℕ
  | .var _ => 0
  | .zero => 0
  | .one => 0
  | .not φ => φ.binaryCount
  | .and φ ψ => φ.binaryCount + ψ.binaryCount + 1
  | .or φ ψ => φ.binaryCount + ψ.binaryCount + 1

/-- Linear Knuth–Bendix termination weight for `R_B`:
`1 ↦ 1`, `var ↦ 2`, `¬φ ↦ w(φ) + 1` (so `¬1 ↦ 2`), `0 ↦ 3` (`0 → ¬1` drops `3 > 2`),
and `φ ∧ ψ`, `φ ∨ ψ ↦ w(φ) + w(ψ) + 3`. -/
@[expose] def rbWeight : DeMorganFormula V → ℕ
  | .var _ => 2
  | .zero => 3
  | .one => 1
  | .not φ => φ.rbWeight + 1
  | .and φ ψ => φ.rbWeight + ψ.rbWeight + 3
  | .or φ ψ => φ.rbWeight + ψ.rbWeight + 3

/-- Every formula has strictly positive `rbWeight`. -/
theorem rbWeight_pos (φ : DeMorganFormula V) : 1 ≤ φ.rbWeight := by
  cases φ <;> simp [rbWeight]

/-- The termination weight `rbWeight` is bounded above by `3 * nodeCount`. -/
theorem rbWeight_le_three_mul_nodeCount (φ : DeMorganFormula V) :
    φ.rbWeight ≤ 3 * φ.nodeCount := by
  induction φ with
  | var _ => simp [rbWeight, nodeCount]
  | zero => simp [rbWeight, nodeCount]
  | one => simp [rbWeight, nodeCount]
  | not φ ih => simp [rbWeight, nodeCount]; omega
  | and φ ψ ihφ ihψ => simp [rbWeight, nodeCount]; omega
  | or φ ψ ihφ ihψ => simp [rbWeight, nodeCount]; omega

/-- Predicate checking that a formula contains no `0` or `1` constants anywhere. -/
@[expose] def isConstantFree : DeMorganFormula V → Bool
  | .var _ => true
  | .zero => false
  | .one => false
  | .not φ => φ.isConstantFree
  | .and φ ψ => φ.isConstantFree && ψ.isConstantFree
  | .or φ ψ => φ.isConstantFree && ψ.isConstantFree

/-- Predicate checking that a formula contains no double negation `¬¬g` anywhere. -/
@[expose] def hasNoDoubleNeg : DeMorganFormula V → Bool
  | .var _ => true
  | .zero => true
  | .one => true
  | .not (.not _) => false
  | .not φ => φ.hasNoDoubleNeg
  | .and φ ψ => φ.hasNoDoubleNeg && ψ.hasNoDoubleNeg
  | .or φ ψ => φ.hasNoDoubleNeg && ψ.hasNoDoubleNeg

/-- Predicate checking that a formula contains no idempotent subformulas `g ∧ g` or `g ∨ g`. -/
@[expose] def hasNoIdemGate [DecidableEq V] : DeMorganFormula V → Bool
  | .var _ => true
  | .zero => true
  | .one => true
  | .not φ => φ.hasNoIdemGate
  | .and φ ψ => decide (φ ≠ ψ) && φ.hasNoIdemGate && ψ.hasNoIdemGate
  | .or φ ψ => decide (φ ≠ ψ) && φ.hasNoIdemGate && ψ.hasNoIdemGate

/-! ## 3. Useful Boolean Identities `E_B` (`03-DeMorgan-Simp.tex:37-48`) -/

/-- The 25 root Boolean identities `E_B` of Definition `\label{def:gate-elim-identities}`
(`03-DeMorgan-Simp.tex:37-48`). -/
inductive EBRootEq : DeMorganFormula V → DeMorganFormula V → Prop
  -- Truth table for AND (4)
  | ttAnd11 : EBRootEq (.and .one .one) .one
  | ttAnd10 : EBRootEq (.and .one .zero) .zero
  | ttAnd01 : EBRootEq (.and .zero .one) .zero
  | ttAnd00 : EBRootEq (.and .zero .zero) .zero
  -- Truth table for OR (4)
  | ttOr11 : EBRootEq (.or .one .one) .one
  | ttOr10 : EBRootEq (.or .one .zero) .one
  | ttOr01 : EBRootEq (.or .zero .one) .one
  | ttOr00 : EBRootEq (.or .zero .zero) .zero
  -- Truth table for NOT & double negation (3)
  | ttNot1 : EBRootEq (.not .one) .zero
  | ttNot0 : EBRootEq (.not .zero) .one
  | doubleNeg (g : DeMorganFormula V) : EBRootEq (.not (.not g)) g
  -- Passing (4)
  | passAndRight (g : DeMorganFormula V) : EBRootEq (.and g .one) g
  | passAndLeft (g : DeMorganFormula V) : EBRootEq (.and .one g) g
  | passOrRight (g : DeMorganFormula V) : EBRootEq (.or g .zero) g
  | passOrLeft (g : DeMorganFormula V) : EBRootEq (.or .zero g) g
  -- Fixing (4)
  | fixAndRight (g : DeMorganFormula V) : EBRootEq (.and g .zero) .zero
  | fixAndLeft (g : DeMorganFormula V) : EBRootEq (.and .zero g) .zero
  | fixOrRight (g : DeMorganFormula V) : EBRootEq (.or g .one) .one
  | fixOrLeft (g : DeMorganFormula V) : EBRootEq (.or .one g) .one
  -- Tautology / contradiction (4)
  | tautAndRight (g : DeMorganFormula V) : EBRootEq (.and g (.not g)) .zero
  | tautAndLeft (g : DeMorganFormula V) : EBRootEq (.and (.not g) g) .zero
  | tautOrRight (g : DeMorganFormula V) : EBRootEq (.or g (.not g)) .one
  | tautOrLeft (g : DeMorganFormula V) : EBRootEq (.or (.not g) g) .one
  -- Idempotence / simplify (2)
  | idemAnd (g : DeMorganFormula V) : EBRootEq (.and g g) g
  | idemOr (g : DeMorganFormula V) : EBRootEq (.or g g) g

/-- Contextual congruence closure of `EBRootEq`. -/
inductive EBStep : DeMorganFormula V → DeMorganFormula V → Prop
  | root {φ ψ : DeMorganFormula V} : EBRootEq φ ψ → EBStep φ ψ
  | congrNot {φ φ' : DeMorganFormula V} : EBStep φ φ' → EBStep (.not φ) (.not φ')
  | congrAndLeft {φ φ' : DeMorganFormula V} (ψ : DeMorganFormula V) :
      EBStep φ φ' → EBStep (.and φ ψ) (.and φ' ψ)
  | congrAndRight (φ : DeMorganFormula V) {ψ ψ' : DeMorganFormula V} :
      EBStep ψ ψ' → EBStep (.and φ ψ) (.and φ ψ')
  | congrOrLeft {φ φ' : DeMorganFormula V} (ψ : DeMorganFormula V) :
      EBStep φ φ' → EBStep (.or φ ψ) (.or φ' ψ)
  | congrOrRight (φ : DeMorganFormula V) {ψ ψ' : DeMorganFormula V} :
      EBStep ψ ψ' → EBStep (.or φ ψ) (.or φ ψ')

/-- Every identity of `E_B` is sound over Boolean algebra. -/
theorem EBRootEq.eval_eq {φ ψ : DeMorganFormula V} (h : EBRootEq φ ψ) (x : V → Bool) :
    φ.eval x = ψ.eval x := by
  cases h <;> simp

/-- Every contextual `E_B`-step preserves Boolean semantics. -/
theorem EBStep.eval_eq {φ ψ : DeMorganFormula V} (h : EBStep φ ψ) (x : V → Bool) :
    φ.eval x = ψ.eval x := by
  induction h with
  | root hr => exact hr.eval_eq x
  | congrNot _ ih => simp [ih]
  | congrAndLeft _ _ ih => simp [ih]
  | congrAndRight _ _ ih => simp [ih]
  | congrOrLeft _ _ ih => simp [ih]
  | congrOrRight _ _ ih => simp [ih]

/-! ## 4. The 16-Rule Knuth–Bendix System `R_B` (`03-DeMorgan-Simp.tex:86-95`) -/

/-- Exact 16-rule Knuth–Bendix root rewrite relation `R_B` of Definition `\label{def:GE-TRS}`
(`03-DeMorgan-Simp.tex:86-95`): 4 Normalizing, 4 Fixing, 4 Passing, and 4 Tautology rules. -/
inductive RBRootStep : DeMorganFormula V → DeMorganFormula V → Prop
  -- Normalizing (4 rules)
  | normZero : RBRootStep .zero (.not .one)
  | normNotNot (g : DeMorganFormula V) : RBRootStep (.not (.not g)) g
  | normAndIdem (g : DeMorganFormula V) : RBRootStep (.and g g) g
  | normOrIdem (g : DeMorganFormula V) : RBRootStep (.or g g) g
  -- Fixing (4 rules)
  | fixAndRight (g : DeMorganFormula V) : RBRootStep (.and g (.not .one)) (.not .one)
  | fixAndLeft (g : DeMorganFormula V) : RBRootStep (.and (.not .one) g) (.not .one)
  | fixOrRight (g : DeMorganFormula V) : RBRootStep (.or g .one) .one
  | fixOrLeft (g : DeMorganFormula V) : RBRootStep (.or .one g) .one
  -- Passing (4 rules)
  | passAndRight (g : DeMorganFormula V) : RBRootStep (.and g .one) g
  | passAndLeft (g : DeMorganFormula V) : RBRootStep (.and .one g) g
  | passOrRight (g : DeMorganFormula V) : RBRootStep (.or g (.not .one)) g
  | passOrLeft (g : DeMorganFormula V) : RBRootStep (.or (.not .one) g) g
  -- Tautology / contradiction (4 rules)
  | tautAndRight (g : DeMorganFormula V) : RBRootStep (.and g (.not g)) (.not .one)
  | tautAndLeft (g : DeMorganFormula V) : RBRootStep (.and (.not g) g) (.not .one)
  | tautOrRight (g : DeMorganFormula V) : RBRootStep (.or g (.not g)) .one
  | tautOrLeft (g : DeMorganFormula V) : RBRootStep (.or (.not g) g) .one

/-- Contextual term rewrite relation `→_{R_B}` induced by `RBRootStep`. -/
inductive RBStep : DeMorganFormula V → DeMorganFormula V → Prop
  | root {φ ψ : DeMorganFormula V} : RBRootStep φ ψ → RBStep φ ψ
  | congrNot {φ φ' : DeMorganFormula V} : RBStep φ φ' → RBStep (.not φ) (.not φ')
  | congrAndLeft {φ φ' : DeMorganFormula V} (ψ : DeMorganFormula V) :
      RBStep φ φ' → RBStep (.and φ ψ) (.and φ' ψ)
  | congrAndRight (φ : DeMorganFormula V) {ψ ψ' : DeMorganFormula V} :
      RBStep ψ ψ' → RBStep (.and φ ψ) (.and φ ψ')
  | congrOrLeft {φ φ' : DeMorganFormula V} (ψ : DeMorganFormula V) :
      RBStep φ φ' → RBStep (.or φ ψ) (.or φ' ψ)
  | congrOrRight (φ : DeMorganFormula V) {ψ ψ' : DeMorganFormula V} :
      RBStep ψ ψ' → RBStep (.or φ ψ) (.or φ ψ')

/-- Every `RBRootStep` preserves Boolean semantics. -/
theorem RBRootStep.eval_eq {φ ψ : DeMorganFormula V} (h : RBRootStep φ ψ) (x : V → Bool) :
    φ.eval x = ψ.eval x := by
  cases h <;> simp

/-- Every `RBStep` preserves Boolean semantics. -/
theorem RBStep.eval_eq {φ ψ : DeMorganFormula V} (h : RBStep φ ψ) (x : V → Bool) :
    φ.eval x = ψ.eval x := by
  induction h with
  | root hr => exact hr.eval_eq x
  | congrNot _ ih => simp [ih]
  | congrAndLeft _ _ ih => simp [ih]
  | congrAndRight _ _ ih => simp [ih]
  | congrOrLeft _ _ ih => simp [ih]
  | congrOrRight _ _ ih => simp [ih]

/-- Multi-step `R_B` rewriting preserves Boolean semantics. -/
theorem rbStar_eval_eq {φ ψ : DeMorganFormula V} (h : ReflTransGen RBStep φ ψ) (x : V → Bool) :
    φ.eval x = ψ.eval x := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (hbc.eval_eq x)

/-- Every `RBRootStep` strictly decreases `rbWeight`. -/
theorem RBRootStep.rbWeight_lt {φ ψ : DeMorganFormula V} (h : RBRootStep φ ψ) :
    ψ.rbWeight < φ.rbWeight := by
  cases h with
  | normZero => simp [rbWeight]
  | normNotNot => simp [rbWeight]
  | normAndIdem => have := rbWeight_pos ψ; simp [rbWeight]; omega
  | normOrIdem => have := rbWeight_pos ψ; simp [rbWeight]; omega
  | fixAndRight g => have := rbWeight_pos g; simp [rbWeight]
  | fixAndLeft g => have := rbWeight_pos g; simp [rbWeight]
  | fixOrRight g => have := rbWeight_pos g; simp [rbWeight]
  | fixOrLeft g => have := rbWeight_pos g; simp [rbWeight]
  | passAndRight => simp [rbWeight]; omega
  | passAndLeft => simp [rbWeight]; omega
  | passOrRight => simp [rbWeight]; omega
  | passOrLeft => simp [rbWeight]; omega
  | tautAndRight g => have := rbWeight_pos g; simp [rbWeight]
  | tautAndLeft g => have := rbWeight_pos g; simp [rbWeight]
  | tautOrRight g => have := rbWeight_pos g; simp [rbWeight]
  | tautOrLeft g => have := rbWeight_pos g; simp [rbWeight]

/-- Every `RBStep` strictly decreases `rbWeight`. -/
theorem RBStep.rbWeight_lt {φ ψ : DeMorganFormula V} (h : RBStep φ ψ) :
    ψ.rbWeight < φ.rbWeight := by
  induction h with
  | root hr => exact hr.rbWeight_lt
  | congrNot _ ih => simp [rbWeight]; omega
  | congrAndLeft _ _ ih => simp [rbWeight]; omega
  | congrAndRight _ _ ih => simp [rbWeight]; omega
  | congrOrLeft _ _ ih => simp [rbWeight]; omega
  | congrOrRight _ _ ih => simp [rbWeight]; omega

/-- Every `RBStep` never increases the binary `{∧, ∨}` operator count. -/
theorem RBStep.binaryCount_le {φ ψ : DeMorganFormula V} (h : RBStep φ ψ) :
    ψ.binaryCount ≤ φ.binaryCount := by
  induction h with
  | root hr => cases hr <;> simp [binaryCount] <;> omega
  | congrNot _ ih => simpa [binaryCount] using ih
  | congrAndLeft _ _ ih => simp [binaryCount]; omega
  | congrAndRight _ _ ih => simp [binaryCount]; omega
  | congrOrLeft _ _ ih => simp [binaryCount]; omega
  | congrOrRight _ _ ih => simp [binaryCount]; omega

/-- Multi-step `R_B` rewriting never increases `binaryCount`. -/
theorem rbStar_binaryCount_le {φ ψ : DeMorganFormula V} (h : ReflTransGen RBStep φ ψ) :
    ψ.binaryCount ≤ φ.binaryCount := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact le_trans hbc.binaryCount_le ih

/-! ### Congruence Lifting and Critical-Pair Joinability for `R_B` -/

/-- Congruence lifting of `ReflTransGen RBStep` through `.not`. -/
theorem rbStar_congrNot {φ ψ : DeMorganFormula V} (h : ReflTransGen RBStep φ ψ) :
    ReflTransGen RBStep (.not φ) (.not ψ) := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (.congrNot hbc)

/-- Congruence lifting of `ReflTransGen RBStep` through `.and`. -/
theorem rbStar_congrAnd {φ₁ φ₂ ψ₁ ψ₂ : DeMorganFormula V}
    (h₁ : ReflTransGen RBStep φ₁ φ₂) (h₂ : ReflTransGen RBStep ψ₁ ψ₂) :
    ReflTransGen RBStep (.and φ₁ ψ₁) (.and φ₂ ψ₂) := by
  have hl : ReflTransGen RBStep (.and φ₁ ψ₁) (.and φ₂ ψ₁) := by
    induction h₁ with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (.congrAndLeft ψ₁ hbc)
  have hr : ReflTransGen RBStep (.and φ₂ ψ₁) (.and φ₂ ψ₂) := by
    induction h₂ with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (.congrAndRight φ₂ hbc)
  exact hl.trans hr

/-- Congruence lifting of `ReflTransGen RBStep` through `.or`. -/
theorem rbStar_congrOr {φ₁ φ₂ ψ₁ ψ₂ : DeMorganFormula V}
    (h₁ : ReflTransGen RBStep φ₁ φ₂) (h₂ : ReflTransGen RBStep ψ₁ ψ₂) :
    ReflTransGen RBStep (.or φ₁ ψ₁) (.or φ₂ ψ₂) := by
  have hl : ReflTransGen RBStep (.or φ₁ ψ₁) (.or φ₂ ψ₁) := by
    induction h₁ with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (.congrOrLeft ψ₁ hbc)
  have hr : ReflTransGen RBStep (.or φ₂ ψ₁) (.or φ₂ ψ₂) := by
    induction h₂ with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (.congrOrRight φ₂ hbc)
  exact hl.trans hr

private theorem one_normal_rb : Normal (RBStep (V := V)) .one := by
  rintro ⟨ψ, h⟩
  cases h with
  | root hr => cases hr

private theorem not_one_normal_rb : Normal (RBStep (V := V)) (.not .one) := by
  rintro ⟨ψ, h⟩
  cases h with
  | root hr => cases hr
  | congrNot h1 => exact one_normal_rb ⟨_, h1⟩

/-- All root-vs-root critical pairs of `R_B` are joinable in at most one step. -/
theorem rbRootStep_joinable {φ ψ₁ ψ₂ : DeMorganFormula V}
    (h₁ : RBRootStep φ ψ₁) (h₂ : RBRootStep φ ψ₂) :
    Join (ReflTransGen RBStep) ψ₁ ψ₂ := by
  have hnn1 : Join (ReflTransGen (RBStep (V := V))) (.not (.not .one)) .one :=
    ⟨.one, .single (.root (.normNotNot .one)), .refl⟩
  have hnn2 : Join (ReflTransGen (RBStep (V := V))) .one (.not (.not .one)) :=
    ⟨.one, .refl, .single (.root (.normNotNot .one))⟩
  cases h₁ <;> cases h₂
  all_goals
    first
    | exact ⟨_, .refl, .refl⟩
    | exact hnn1
    | exact hnn2

private theorem rbRoot_vs_step_joinable {φ ψ₁ ψ₂ : DeMorganFormula V}
    (hr : RBRootStep φ ψ₁) (hs : RBStep φ ψ₂) :
    Join (ReflTransGen RBStep) ψ₁ ψ₂ := by
  cases hs with
  | root hr₂ => exact rbRootStep_joinable hr hr₂
  | @congrNot sub sub' hsub =>
    cases hr with
    | normNotNot =>
      cases hsub with
      | root hsub_r =>
        cases hsub_r with
        | normNotNot => exact ⟨.not sub', .refl, .refl⟩
      | @congrNot g₀ g' hg =>
        exact ⟨g', .single hg, .single (.root (.normNotNot g'))⟩
  | @congrAndLeft a a' b ha =>
    cases hr with
    | normAndIdem =>
      refine ⟨a', .single ha, ?_⟩
      exact .head (.congrAndRight a' ha) (.single (.root (.normAndIdem a')))
    | fixAndRight =>
      exact ⟨.not .one, .refl, .single (.root (.fixAndRight a'))⟩
    | fixAndLeft =>
      exact False.elim (not_one_normal_rb ⟨a', ha⟩)
    | passAndRight =>
      exact ⟨a', .single ha, .single (.root (.passAndRight a'))⟩
    | passAndLeft =>
      exact False.elim (one_normal_rb ⟨a', ha⟩)
    | tautAndRight =>
      refine ⟨.not .one, .refl, ?_⟩
      exact .head (.congrAndRight a' (.congrNot ha)) (.single (.root (.tautAndRight a')))
    | tautAndLeft =>
      cases ha with
      | root har =>
        cases har with
        | normNotNot => exact ⟨.not .one, .refl, .single (.root (.tautAndRight a'))⟩
      | @congrNot g₀ g' hg =>
        refine ⟨.not .one, .refl, ?_⟩
        exact .head (.congrAndRight (.not g') hg) (.single (.root (.tautAndLeft g')))
  | @congrAndRight a b b' hb =>
    cases hr with
    | normAndIdem =>
      refine ⟨b', .single hb, ?_⟩
      exact .head (.congrAndLeft b' hb) (.single (.root (.normAndIdem b')))
    | fixAndRight =>
      exact False.elim (not_one_normal_rb ⟨b', hb⟩)
    | fixAndLeft =>
      exact ⟨.not .one, .refl, .single (.root (.fixAndLeft b'))⟩
    | passAndRight =>
      exact False.elim (one_normal_rb ⟨b', hb⟩)
    | passAndLeft =>
      exact ⟨b', .single hb, .single (.root (.passAndLeft b'))⟩
    | tautAndRight =>
      cases hb with
      | root hbr =>
        cases hbr with
        | normNotNot => exact ⟨.not .one, .refl, .single (.root (.tautAndLeft b'))⟩
      | @congrNot g₀ g' hg =>
        refine ⟨.not .one, .refl, ?_⟩
        exact .head (.congrAndLeft (.not g') hg) (.single (.root (.tautAndRight g')))
    | tautAndLeft =>
      refine ⟨.not .one, .refl, ?_⟩
      exact .head (.congrAndLeft b' (.congrNot hb)) (.single (.root (.tautAndLeft b')))
  | @congrOrLeft a a' b ha =>
    cases hr with
    | normOrIdem =>
      refine ⟨a', .single ha, ?_⟩
      exact .head (.congrOrRight a' ha) (.single (.root (.normOrIdem a')))
    | fixOrRight =>
      exact ⟨.one, .refl, .single (.root (.fixOrRight a'))⟩
    | fixOrLeft =>
      exact False.elim (one_normal_rb ⟨a', ha⟩)
    | passOrRight =>
      exact ⟨a', .single ha, .single (.root (.passOrRight a'))⟩
    | passOrLeft =>
      exact False.elim (not_one_normal_rb ⟨a', ha⟩)
    | tautOrRight =>
      refine ⟨.one, .refl, ?_⟩
      exact .head (.congrOrRight a' (.congrNot ha)) (.single (.root (.tautOrRight a')))
    | tautOrLeft =>
      cases ha with
      | root har =>
        cases har with
        | normNotNot => exact ⟨.one, .refl, .single (.root (.tautOrRight a'))⟩
      | @congrNot g₀ g' hg =>
        refine ⟨.one, .refl, ?_⟩
        exact .head (.congrOrRight (.not g') hg) (.single (.root (.tautOrLeft g')))
  | @congrOrRight a b b' hb =>
    cases hr with
    | normOrIdem =>
      refine ⟨b', .single hb, ?_⟩
      exact .head (.congrOrLeft b' hb) (.single (.root (.normOrIdem b')))
    | fixOrRight =>
      exact False.elim (one_normal_rb ⟨b', hb⟩)
    | fixOrLeft =>
      exact ⟨.one, .refl, .single (.root (.fixOrLeft b'))⟩
    | passOrRight =>
      exact False.elim (not_one_normal_rb ⟨b', hb⟩)
    | passOrLeft =>
      exact ⟨b', .single hb, .single (.root (.passOrLeft b'))⟩
    | tautOrRight =>
      cases hb with
      | root hbr =>
        cases hbr with
        | normNotNot => exact ⟨.one, .refl, .single (.root (.tautOrLeft b'))⟩
      | @congrNot g₀ g' hg =>
        refine ⟨.one, .refl, ?_⟩
        exact .head (.congrOrLeft (.not g') hg) (.single (.root (.tautOrRight g')))
    | tautOrLeft =>
      refine ⟨.one, .refl, ?_⟩
      exact .head (.congrOrLeft b' (.congrNot hb)) (.single (.root (.tautOrLeft b')))

private theorem join_symm {α : Type*} {r : α → α → Prop} {a b : α} (h : Join r a b) :
    Join r b a :=
  let ⟨d, h₁, h₂⟩ := h; ⟨d, h₂, h₁⟩

/-- `R_B` is locally confluent on `DeMorganFormula V`. -/
theorem rbStep_locallyConfluent : LocallyConfluent (RBStep (V := V)) := by
  intro φ ψ₁ ψ₂ h₁
  induction h₁ generalizing ψ₂ with
  | root hr =>
    intro h₂
    exact rbRoot_vs_step_joinable hr h₂
  | @congrNot a a₁ ha ih =>
    intro h₂
    cases h₂ with
    | root hr₂ => exact join_symm (rbRoot_vs_step_joinable hr₂ (.congrNot ha))
    | congrNot ha₂ =>
      rcases ih ha₂ with ⟨d, hd₁, hd₂⟩
      exact ⟨.not d, rbStar_congrNot hd₁, rbStar_congrNot hd₂⟩
  | @congrAndLeft a a₁ b ha ih =>
    intro h₂
    cases h₂ with
    | root hr₂ => exact join_symm (rbRoot_vs_step_joinable hr₂ (.congrAndLeft b ha))
    | congrAndLeft _ ha₂ =>
      rcases ih ha₂ with ⟨d, hd₁, hd₂⟩
      exact ⟨.and d b, rbStar_congrAnd hd₁ .refl, rbStar_congrAnd hd₂ .refl⟩
    | congrAndRight _ hb₂ =>
      exact ⟨.and a₁ _, .single (.congrAndRight a₁ hb₂), .single (.congrAndLeft _ ha)⟩
  | @congrAndRight a b b₁ hb ih =>
    intro h₂
    cases h₂ with
    | root hr₂ => exact join_symm (rbRoot_vs_step_joinable hr₂ (.congrAndRight a hb))
    | congrAndLeft _ ha₂ =>
      exact ⟨.and _ b₁, .single (.congrAndLeft b₁ ha₂), .single (.congrAndRight _ hb)⟩
    | congrAndRight _ hb₂ =>
      rcases ih hb₂ with ⟨d, hd₁, hd₂⟩
      exact ⟨.and a d, rbStar_congrAnd .refl hd₁, rbStar_congrAnd .refl hd₂⟩
  | @congrOrLeft a a₁ b ha ih =>
    intro h₂
    cases h₂ with
    | root hr₂ => exact join_symm (rbRoot_vs_step_joinable hr₂ (.congrOrLeft b ha))
    | congrOrLeft _ ha₂ =>
      rcases ih ha₂ with ⟨d, hd₁, hd₂⟩
      exact ⟨.or d b, rbStar_congrOr hd₁ .refl, rbStar_congrOr hd₂ .refl⟩
    | congrOrRight _ hb₂ =>
      exact ⟨.or a₁ _, .single (.congrOrRight a₁ hb₂), .single (.congrOrLeft _ ha)⟩
  | @congrOrRight a b b₁ hb ih =>
    intro h₂
    cases h₂ with
    | root hr₂ => exact join_symm (rbRoot_vs_step_joinable hr₂ (.congrOrRight a hb))
    | congrOrLeft _ ha₂ =>
      exact ⟨.or _ b₁, .single (.congrOrLeft b₁ ha₂), .single (.congrOrRight _ hb)⟩
    | congrOrRight _ hb₂ =>
      rcases ih hb₂ with ⟨d, hd₁, hd₂⟩
      exact ⟨.or a d, rbStar_congrOr .refl hd₁, rbStar_congrOr .refl hd₂⟩

/-- `R_B` is terminating on `DeMorganFormula V`. -/
theorem rbStep_terminating : Terminating (RBStep (V := V)) :=
  terminating_of_nat_measure rbWeight (fun _ _ h ↦ h.rbWeight_lt)

/-- **Lemma `\label{lem:simplify-DeMorgan-converge}` (`03-DeMorgan-Simp.tex:98-101`)**:
`R_B` is a convergent (confluent and terminating) term rewriting system for DeMorgan formulas. -/
theorem rbStep_convergent : Convergent (RBStep (V := V)) :=
  ⟨rbStep_locallyConfluent.terminating_toConfluent rbStep_terminating, rbStep_terminating⟩

/-- Every `k`-step `R_B` reduction chain from `φ` has length at most `3 * φ.nodeCount`. -/
theorem rbStep_relatesInSteps_le {k : ℕ} {φ ψ : DeMorganFormula V}
    (h : RelatesInSteps RBStep φ ψ k) : k ≤ 3 * φ.nodeCount :=
  le_trans (relatesInSteps_le_measure rbWeight (fun _ _ hs ↦ hs.rbWeight_lt) h)
    (rbWeight_le_three_mul_nodeCount φ)

/-! ### Equational Equivalence of `R_B` and `E_B` (`03-DeMorgan-Simp.tex:104`) -/

private theorem eqvTrans {α : Type*} {r : α → α → Prop} {a b c : α}
    (h₁ : EqvGen r a b) (h₂ : EqvGen r b c) : EqvGen r a c :=
  EqvGen.trans _ _ _ h₁ h₂

private theorem ebEqv_congrNot {φ ψ : DeMorganFormula V} (h : EqvGen EBStep φ ψ) :
    EqvGen EBStep (.not φ) (.not ψ) := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (.congrNot hr)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact eqvTrans ih₁ ih₂

private theorem ebEqv_congrAnd {φ₁ φ₂ ψ₁ ψ₂ : DeMorganFormula V}
    (h₁ : EqvGen EBStep φ₁ φ₂) (h₂ : EqvGen EBStep ψ₁ ψ₂) :
    EqvGen EBStep (.and φ₁ ψ₁) (.and φ₂ ψ₂) := by
  have hl : EqvGen EBStep (.and φ₁ ψ₁) (.and φ₂ ψ₁) := by
    clear h₂
    induction h₁ with
    | rel _ _ hr => exact .rel _ _ (.congrAndLeft ψ₁ hr)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact eqvTrans ih₁ ih₂
  have hr : EqvGen EBStep (.and φ₂ ψ₁) (.and φ₂ ψ₂) := by
    clear h₁ hl
    induction h₂ with
    | rel _ _ hr => exact .rel _ _ (.congrAndRight φ₂ hr)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact eqvTrans ih₁ ih₂
  exact eqvTrans hl hr

private theorem ebEqv_congrOr {φ₁ φ₂ ψ₁ ψ₂ : DeMorganFormula V}
    (h₁ : EqvGen EBStep φ₁ φ₂) (h₂ : EqvGen EBStep ψ₁ ψ₂) :
    EqvGen EBStep (.or φ₁ ψ₁) (.or φ₂ ψ₂) := by
  have hl : EqvGen EBStep (.or φ₁ ψ₁) (.or φ₂ ψ₁) := by
    clear h₂
    induction h₁ with
    | rel _ _ hr => exact .rel _ _ (.congrOrLeft ψ₁ hr)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact eqvTrans ih₁ ih₂
  have hr : EqvGen EBStep (.or φ₂ ψ₁) (.or φ₂ ψ₂) := by
    clear h₁ hl
    induction h₂ with
    | rel _ _ hr => exact .rel _ _ (.congrOrRight φ₂ hr)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact eqvTrans ih₁ ih₂
  exact eqvTrans hl hr

private theorem rbRootStep_to_eqvGen_ebStep {φ ψ : DeMorganFormula V} (h : RBRootStep φ ψ) :
    EqvGen EBStep φ ψ := by
  have h0 : EqvGen (EBStep (V := V)) .zero (.not .one) :=
    EqvGen.symm _ _ (.rel _ _ (EBStep.root .ttNot1))
  cases h with
  | normZero => exact h0
  | normNotNot => exact .rel _ _ (EBStep.root (.doubleNeg _))
  | normAndIdem => exact .rel _ _ (EBStep.root (.idemAnd _))
  | normOrIdem => exact .rel _ _ (EBStep.root (.idemOr _))
  | fixAndRight g =>
    exact eqvTrans (ebEqv_congrAnd (.refl g) (.symm _ _ h0))
      (eqvTrans (.rel _ _ (EBStep.root (.fixAndRight g))) h0)
  | fixAndLeft g =>
    exact eqvTrans (ebEqv_congrAnd (.symm _ _ h0) (.refl g))
      (eqvTrans (.rel _ _ (EBStep.root (.fixAndLeft g))) h0)
  | fixOrRight g => exact .rel _ _ (EBStep.root (.fixOrRight g))
  | fixOrLeft g => exact .rel _ _ (EBStep.root (.fixOrLeft g))
  | passAndRight => exact .rel _ _ (EBStep.root (.passAndRight _))
  | passAndLeft => exact .rel _ _ (EBStep.root (.passAndLeft _))
  | passOrRight =>
    exact eqvTrans (ebEqv_congrOr (.refl _) (.symm _ _ h0))
      (.rel _ _ (EBStep.root (.passOrRight _)))
  | passOrLeft =>
    exact eqvTrans (ebEqv_congrOr (.symm _ _ h0) (.refl _))
      (.rel _ _ (EBStep.root (.passOrLeft _)))
  | tautAndRight g => exact eqvTrans (.rel _ _ (EBStep.root (.tautAndRight g))) h0
  | tautAndLeft g => exact eqvTrans (.rel _ _ (EBStep.root (.tautAndLeft g))) h0
  | tautOrRight g => exact .rel _ _ (EBStep.root (.tautOrRight g))
  | tautOrLeft g => exact .rel _ _ (EBStep.root (.tautOrLeft g))

private theorem rbStep_to_eqvGen_ebStep {φ ψ : DeMorganFormula V} (h : RBStep φ ψ) :
    EqvGen EBStep φ ψ := by
  induction h with
  | root hr => exact rbRootStep_to_eqvGen_ebStep hr
  | congrNot _ ih => exact ebEqv_congrNot ih
  | congrAndLeft _ _ ih => exact ebEqv_congrAnd ih (.refl _)
  | congrAndRight _ _ ih => exact ebEqv_congrAnd (.refl _) ih
  | congrOrLeft _ _ ih => exact ebEqv_congrOr ih (.refl _)
  | congrOrRight _ _ ih => exact ebEqv_congrOr (.refl _) ih

private theorem rbEqv_congrNot {φ ψ : DeMorganFormula V} (h : EqvGen RBStep φ ψ) :
    EqvGen RBStep (.not φ) (.not ψ) := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (.congrNot hr)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact eqvTrans ih₁ ih₂

private theorem rbEqv_congrAnd {φ₁ φ₂ ψ₁ ψ₂ : DeMorganFormula V}
    (h₁ : EqvGen RBStep φ₁ φ₂) (h₂ : EqvGen RBStep ψ₁ ψ₂) :
    EqvGen RBStep (.and φ₁ ψ₁) (.and φ₂ ψ₂) := by
  have hl : EqvGen RBStep (.and φ₁ ψ₁) (.and φ₂ ψ₁) := by
    clear h₂
    induction h₁ with
    | rel _ _ hr => exact .rel _ _ (.congrAndLeft ψ₁ hr)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact eqvTrans ih₁ ih₂
  have hr : EqvGen RBStep (.and φ₂ ψ₁) (.and φ₂ ψ₂) := by
    clear h₁ hl
    induction h₂ with
    | rel _ _ hr => exact .rel _ _ (.congrAndRight φ₂ hr)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact eqvTrans ih₁ ih₂
  exact eqvTrans hl hr

private theorem rbEqv_congrOr {φ₁ φ₂ ψ₁ ψ₂ : DeMorganFormula V}
    (h₁ : EqvGen RBStep φ₁ φ₂) (h₂ : EqvGen RBStep ψ₁ ψ₂) :
    EqvGen RBStep (.or φ₁ ψ₁) (.or φ₂ ψ₂) := by
  have hl : EqvGen RBStep (.or φ₁ ψ₁) (.or φ₂ ψ₁) := by
    clear h₂
    induction h₁ with
    | rel _ _ hr => exact .rel _ _ (.congrOrLeft ψ₁ hr)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact eqvTrans ih₁ ih₂
  have hr : EqvGen RBStep (.or φ₂ ψ₁) (.or φ₂ ψ₂) := by
    clear h₁ hl
    induction h₂ with
    | rel _ _ hr => exact .rel _ _ (.congrOrRight φ₂ hr)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact eqvTrans ih₁ ih₂
  exact eqvTrans hl hr

private theorem ebRootEq_to_eqvGen_rbStep {φ ψ : DeMorganFormula V} (h : EBRootEq φ ψ) :
    EqvGen RBStep φ ψ := by
  have h0 : EqvGen (RBStep (V := V)) .zero (.not .one) := .rel _ _ (RBStep.root .normZero)
  cases h with
  | ttAnd11 => exact .rel _ _ (RBStep.root (.normAndIdem .one))
  | ttAnd10 =>
    exact eqvTrans (rbEqv_congrAnd (.refl DeMorganFormula.one) h0)
      (eqvTrans (.rel _ _ (RBStep.root (.fixAndRight .one))) (.symm _ _ h0))
  | ttAnd01 =>
    exact eqvTrans (rbEqv_congrAnd h0 (.refl DeMorganFormula.one))
      (eqvTrans (.rel _ _ (RBStep.root (.fixAndLeft .one))) (.symm _ _ h0))
  | ttAnd00 =>
    exact eqvTrans (rbEqv_congrAnd h0 h0)
      (eqvTrans (.rel _ _ (RBStep.root (.normAndIdem (.not .one)))) (.symm _ _ h0))
  | ttOr11 => exact .rel _ _ (RBStep.root (.normOrIdem .one))
  | ttOr10 => exact .rel _ _ (RBStep.root (.fixOrLeft .zero))
  | ttOr01 => exact .rel _ _ (RBStep.root (.fixOrRight .zero))
  | ttOr00 =>
    exact eqvTrans (rbEqv_congrOr h0 h0)
      (eqvTrans (.rel _ _ (RBStep.root (.normOrIdem (.not .one)))) (.symm _ _ h0))
  | ttNot1 => exact .symm _ _ h0
  | ttNot0 =>
    exact eqvTrans (rbEqv_congrNot h0) (.rel _ _ (RBStep.root (.normNotNot .one)))
  | doubleNeg => exact .rel _ _ (RBStep.root (.normNotNot _))
  | passAndRight => exact .rel _ _ (RBStep.root (.passAndRight _))
  | passAndLeft => exact .rel _ _ (RBStep.root (.passAndLeft _))
  | passOrRight =>
    exact eqvTrans (rbEqv_congrOr (.refl _) h0) (.rel _ _ (RBStep.root (.passOrRight _)))
  | passOrLeft =>
    exact eqvTrans (rbEqv_congrOr h0 (.refl _)) (.rel _ _ (RBStep.root (.passOrLeft _)))
  | fixAndRight g =>
    exact eqvTrans (rbEqv_congrAnd (.refl g) h0)
      (eqvTrans (.rel _ _ (RBStep.root (.fixAndRight g))) (.symm _ _ h0))
  | fixAndLeft g =>
    exact eqvTrans (rbEqv_congrAnd h0 (.refl g))
      (eqvTrans (.rel _ _ (RBStep.root (.fixAndLeft g))) (.symm _ _ h0))
  | fixOrRight g => exact .rel _ _ (RBStep.root (.fixOrRight g))
  | fixOrLeft g => exact .rel _ _ (RBStep.root (.fixOrLeft g))
  | tautAndRight g => exact eqvTrans (.rel _ _ (RBStep.root (.tautAndRight g))) (.symm _ _ h0)
  | tautAndLeft g => exact eqvTrans (.rel _ _ (RBStep.root (.tautAndLeft g))) (.symm _ _ h0)
  | tautOrRight g => exact .rel _ _ (RBStep.root (.tautOrRight g))
  | tautOrLeft g => exact .rel _ _ (RBStep.root (.tautOrLeft g))
  | idemAnd => exact .rel _ _ (RBStep.root (.normAndIdem _))
  | idemOr => exact .rel _ _ (RBStep.root (.normOrIdem _))

private theorem ebStep_to_eqvGen_rbStep {φ ψ : DeMorganFormula V} (h : EBStep φ ψ) :
    EqvGen RBStep φ ψ := by
  induction h with
  | root hr => exact ebRootEq_to_eqvGen_rbStep hr
  | congrNot _ ih => exact rbEqv_congrNot ih
  | congrAndLeft _ _ ih => exact rbEqv_congrAnd ih (.refl _)
  | congrAndRight _ _ ih => exact rbEqv_congrAnd (.refl _) ih
  | congrOrLeft _ _ ih => exact rbEqv_congrOr ih (.refl _)
  | congrOrRight _ _ ih => exact rbEqv_congrOr (.refl _) ih

/-- `R_B` and `E_B` generate the exact same equational theory on `DeMorganFormula V`
(`03-DeMorgan-Simp.tex:104`). -/
theorem eqvGen_rbStep_eq_ebStep :
    EqvGen (RBStep (V := V)) = EqvGen (EBStep (V := V)) := by
  funext φ ψ
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact EqvGen.is_equivalence _ |>.eqvGen_le (fun _ _ hr ↦ rbStep_to_eqvGen_ebStep hr) φ ψ h
  · exact EqvGen.is_equivalence _ |>.eqvGen_le (fun _ _ hr ↦ ebStep_to_eqvGen_rbStep hr) φ ψ h

/-! ## 5. Constructive Bottom-Up Normalizer & Structural Normal-Form Properties -/

/-- One-step `R_B` root simplifier for `.not` on a normalized child. -/
@[expose] def normNot : DeMorganFormula V → DeMorganFormula V
  | .not g => g
  | φ => .not φ

/-- One-step `R_B` root simplifier for `.and` on normalized children. -/
@[expose] def normAnd [DecidableEq V] (φ ψ : DeMorganFormula V) : DeMorganFormula V :=
  if φ = .not .one then .not .one
  else if ψ = .not .one then .not .one
  else if φ = .one then ψ
  else if ψ = .one then φ
  else if φ = ψ then φ
  else if ψ = .not φ then .not .one
  else if φ = .not ψ then .not .one
  else .and φ ψ

/-- One-step `R_B` root simplifier for `.or` on normalized children. -/
@[expose] def normOr [DecidableEq V] (φ ψ : DeMorganFormula V) : DeMorganFormula V :=
  if φ = .one then .one
  else if ψ = .one then .one
  else if φ = .not .one then ψ
  else if ψ = .not .one then φ
  else if φ = ψ then φ
  else if ψ = .not φ then .one
  else if φ = .not ψ then .one
  else .or φ ψ

/-- Canonical constructive bottom-up `R_B`-normalizer on `DeMorganFormula V`. -/
@[expose] def rbNormalize [DecidableEq V] : DeMorganFormula V → DeMorganFormula V
  | .var i => .var i
  | .zero => .not .one
  | .one => .one
  | .not φ => normNot φ.rbNormalize
  | .and φ ψ => normAnd φ.rbNormalize ψ.rbNormalize
  | .or φ ψ => normOr φ.rbNormalize ψ.rbNormalize

private theorem rbStar_normNot (φ : DeMorganFormula V) :
    ReflTransGen RBStep (.not φ) (normNot φ) := by
  cases φ with
  | not g => exact .single (.root (.normNotNot g))
  | _ => exact .refl

private theorem rbStar_normAnd [DecidableEq V] (φ ψ : DeMorganFormula V) :
    ReflTransGen RBStep (.and φ ψ) (normAnd φ ψ) := by
  unfold normAnd
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · rw [h1]; exact .single (.root (.fixAndLeft ψ))
  · rw [h2]; exact .single (.root (.fixAndRight φ))
  · rw [h3]; exact .single (.root (.passAndLeft ψ))
  · rw [h4]; exact .single (.root (.passAndRight φ))
  · rw [h5]; exact .single (.root (.normAndIdem ψ))
  · rw [h6]; exact .single (.root (.tautAndRight φ))
  · rw [h7]; exact .single (.root (.tautAndLeft ψ))
  · exact .refl

private theorem rbStar_normOr [DecidableEq V] (φ ψ : DeMorganFormula V) :
    ReflTransGen RBStep (.or φ ψ) (normOr φ ψ) := by
  unfold normOr
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · rw [h1]; exact .single (.root (.fixOrLeft ψ))
  · rw [h2]; exact .single (.root (.fixOrRight φ))
  · rw [h3]; exact .single (.root (.passOrLeft ψ))
  · rw [h4]; exact .single (.root (.passOrRight φ))
  · rw [h5]; exact .single (.root (.normOrIdem ψ))
  · rw [h6]; exact .single (.root (.tautOrRight φ))
  · rw [h7]; exact .single (.root (.tautOrLeft ψ))
  · exact .refl

/-- Every formula `φ` reduces in `R_B` to `φ.rbNormalize`. -/
theorem rbStar_rbNormalize [DecidableEq V] (φ : DeMorganFormula V) :
    ReflTransGen RBStep φ φ.rbNormalize := by
  induction φ with
  | var _ => exact .refl
  | zero => exact .single (.root .normZero)
  | one => exact .refl
  | not _ ih => exact (rbStar_congrNot ih).trans (rbStar_normNot _)
  | and _ _ ih₁ ih₂ => exact (rbStar_congrAnd ih₁ ih₂).trans (rbStar_normAnd _ _)
  | or _ _ ih₁ ih₂ => exact (rbStar_congrOr ih₁ ih₂).trans (rbStar_normOr _ _)

/-- `φ.rbNormalize` is always in `R_B`-normal form. -/
theorem rbNormalize_isNormal [DecidableEq V] (φ : DeMorganFormula V) :
    Normal (RBStep (V := V)) φ.rbNormalize := by
  have hnot : ∀ {g : DeMorganFormula V}, Normal RBStep g → Normal RBStep (normNot g) := by
    intro g hnf
    rintro ⟨b, hb⟩
    cases g with
    | not h =>
      dsimp [normNot] at hb
      exact hnf ⟨.not b, .congrNot hb⟩
    | _ =>
      dsimp [normNot] at hb
      cases hb with
      | root hr => cases hr
      | congrNot hsub => exact hnf ⟨_, hsub⟩
  have hand : ∀ {a b : DeMorganFormula V}, Normal RBStep a → Normal RBStep b →
      Normal RBStep (normAnd a b) := by
    intro a b hna hnb
    rintro ⟨c, hc⟩
    unfold normAnd at hc
    split_ifs at hc with h1 h2 h3 h4 h5 h6 h7
    · exact not_one_normal_rb ⟨c, hc⟩
    · exact not_one_normal_rb ⟨c, hc⟩
    · exact hnb ⟨c, hc⟩
    · exact hna ⟨c, hc⟩
    · exact hna ⟨c, hc⟩
    · exact not_one_normal_rb ⟨c, hc⟩
    · exact not_one_normal_rb ⟨c, hc⟩
    · cases hc with
      | root hr =>
        cases hr with
        | normAndIdem => exact h5 rfl
        | fixAndRight => exact h2 rfl
        | fixAndLeft => exact h1 rfl
        | passAndRight => exact h4 rfl
        | passAndLeft => exact h3 rfl
        | tautAndRight => exact h6 rfl
        | tautAndLeft => exact h7 rfl
      | congrAndLeft _ hsub => exact hna ⟨_, hsub⟩
      | congrAndRight _ hsub => exact hnb ⟨_, hsub⟩
  have hor : ∀ {a b : DeMorganFormula V}, Normal RBStep a → Normal RBStep b →
      Normal RBStep (normOr a b) := by
    intro a b hna hnb
    rintro ⟨c, hc⟩
    unfold normOr at hc
    split_ifs at hc with h1 h2 h3 h4 h5 h6 h7
    · exact one_normal_rb ⟨c, hc⟩
    · exact one_normal_rb ⟨c, hc⟩
    · exact hnb ⟨c, hc⟩
    · exact hna ⟨c, hc⟩
    · exact hna ⟨c, hc⟩
    · exact one_normal_rb ⟨c, hc⟩
    · exact one_normal_rb ⟨c, hc⟩
    · cases hc with
      | root hr =>
        cases hr with
        | normOrIdem => exact h5 rfl
        | fixOrRight => exact h2 rfl
        | fixOrLeft => exact h1 rfl
        | passOrRight => exact h4 rfl
        | passOrLeft => exact h3 rfl
        | tautOrRight => exact h6 rfl
        | tautOrLeft => exact h7 rfl
      | congrOrLeft _ hsub => exact hna ⟨_, hsub⟩
      | congrOrRight _ hsub => exact hnb ⟨_, hsub⟩
  induction φ with
  | var _ => rintro ⟨_, h⟩; cases h with | root hr => cases hr
  | zero => exact not_one_normal_rb
  | one => exact one_normal_rb
  | not _ ih => exact hnot ih
  | and _ _ ih₁ ih₂ => exact hand ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact hor ih₁ ih₂

/-- **Unique Normal Form Characterization**: `ψ` is an `R_B`-normal form of `φ` iff
`ψ = φ.rbNormalize`. -/
theorem rbNormal_eq_rbNormalize_iff [DecidableEq V] (φ ψ : DeMorganFormula V) :
    (ReflTransGen RBStep φ ψ ∧ Normal RBStep ψ) ↔ ψ = φ.rbNormalize := by
  constructor
  · rintro ⟨hst, hnf⟩
    have hun := rbStep_convergent.unique_normal φ
    exact hun.unique ⟨hst, hnf⟩ ⟨rbStar_rbNormalize φ, rbNormalize_isNormal φ⟩
  · rintro rfl
    exact ⟨rbStar_rbNormalize φ, rbNormalize_isNormal φ⟩

/-- Structural properties of `R_B`-normal forms (`03-DeMorgan-Simp.tex:16-20`):
every `R_B`-normal form is `.one`, `.not .one`, or strictly constant-free, and has no double
negations or idempotent `g ∧ g` / `g ∨ g` gates. -/
theorem rbNormalForm_structural [DecidableEq V] {φ : DeMorganFormula V}
    (hnf : Normal RBStep φ) :
    (φ = .one ∨ φ = .not .one ∨ φ.isConstantFree = true) ∧
    φ.hasNoDoubleNeg = true ∧
    φ.hasNoIdemGate = true := by
  induction φ with
  | var _ => exact ⟨Or.inr (Or.inr rfl), rfl, rfl⟩
  | zero => exact False.elim (hnf ⟨.not .one, .root .normZero⟩)
  | one => exact ⟨Or.inl rfl, rfl, rfl⟩
  | not g ih =>
    have hng : Normal RBStep g := fun ⟨g', hg'⟩ ↦ hnf ⟨.not g', .congrNot hg'⟩
    rcases ih hng with ⟨htri, hdneg, hidem⟩
    have hnot_not : ∀ h, g ≠ .not h := by
      intro h heq; subst heq
      exact hnf ⟨h, .root (.normNotNot h)⟩
    have hdneg' : (DeMorganFormula.not g).hasNoDoubleNeg = true := by
      cases g with
      | not h => exact False.elim (hnot_not h rfl)
      | _ => exact hdneg
    refine ⟨?_, hdneg', hidem⟩
    rcases htri with rfl | rfl | hcf
    · exact Or.inr (Or.inl rfl)
    · exact False.elim (hnot_not .one rfl)
    · exact Or.inr (Or.inr hcf)
  | and a b iha ihb =>
    have hna : Normal RBStep a := fun ⟨a', ha'⟩ ↦ hnf ⟨.and a' b, .congrAndLeft b ha'⟩
    have hnb : Normal RBStep b := fun ⟨b', hb'⟩ ↦ hnf ⟨.and a b', .congrAndRight a hb'⟩
    rcases iha hna with ⟨hta, hda, hia⟩
    rcases ihb hnb with ⟨htb, hdb, hib⟩
    have hne : a ≠ b := fun heq ↦ by subst heq; exact hnf ⟨a, .root (.normAndIdem a)⟩
    refine ⟨?_, by simp [hasNoDoubleNeg, hda, hdb], by simp [hasNoIdemGate, hne, hia, hib]⟩
    rcases hta with rfl | rfl | hcfa
    · exact False.elim (hnf ⟨b, .root (.passAndLeft b)⟩)
    · exact False.elim (hnf ⟨.not .one, .root (.fixAndLeft b)⟩)
    · rcases htb with rfl | rfl | hcfb
      · exact False.elim (hnf ⟨a, .root (.passAndRight a)⟩)
      · exact False.elim (hnf ⟨.not .one, .root (.fixAndRight a)⟩)
      · exact Or.inr (Or.inr (by simp [isConstantFree, hcfa, hcfb]))
  | or a b iha ihb =>
    have hna : Normal RBStep a := fun ⟨a', ha'⟩ ↦ hnf ⟨.or a' b, .congrOrLeft b ha'⟩
    have hnb : Normal RBStep b := fun ⟨b', hb'⟩ ↦ hnf ⟨.or a b', .congrOrRight a hb'⟩
    rcases iha hna with ⟨hta, hda, hia⟩
    rcases ihb hnb with ⟨htb, hdb, hib⟩
    have hne : a ≠ b := fun heq ↦ by subst heq; exact hnf ⟨a, .root (.normOrIdem a)⟩
    refine ⟨?_, by simp [hasNoDoubleNeg, hda, hdb], by simp [hasNoIdemGate, hne, hia, hib]⟩
    rcases hta with rfl | rfl | hcfa
    · exact False.elim (hnf ⟨.one, .root (.fixOrLeft b)⟩)
    · exact False.elim (hnf ⟨b, .root (.passOrLeft b)⟩)
    · rcases htb with rfl | rfl | hcfb
      · exact False.elim (hnf ⟨.one, .root (.fixOrRight a)⟩)
      · exact False.elim (hnf ⟨a, .root (.passOrRight a)⟩)
      · exact Or.inr (Or.inr (by simp [isConstantFree, hcfa, hcfb]))

/-- Closed DeMorgan formulas evaluate by rewriting (`03-DeMorgan-Simp.tex:23`):
every variable-free formula `φ : DeMorganFormula Empty` normalizes to `.one` if `φ.eval` is `true`
and `.not .one` if `false`. -/
theorem rbNormalize_closed_eq_eval (φ : DeMorganFormula Empty) :
    φ.rbNormalize = (if φ.eval Empty.elim then .one else .not .one) := by
  have hno_cf : ∀ ψ : DeMorganFormula Empty, ψ.isConstantFree = false := by
    intro ψ
    induction ψ with
    | var i => exact i.elim
    | zero => rfl
    | one => rfl
    | not _ ih => exact ih
    | and _ _ iha _ => simp [isConstantFree, iha]
    | or _ _ iha _ => simp [isConstantFree, iha]
  have hev := rbStar_eval_eq (rbStar_rbNormalize φ) Empty.elim
  rcases (rbNormalForm_structural (rbNormalize_isNormal φ)).1 with h1 | h0 | hcf
  · rw [h1] at hev ⊢
    simp [hev]
  · rw [h0] at hev ⊢
    simp [hev]
  · rw [hno_cf φ.rbNormalize] at hcf
    cases hcf

/-! ## 6. Left-Linear 10-Rule Subsystem `R_B^{lin}` (for Plain Term Graph Confluence) -/

/-- The 10 left-linear root rules of `R_B` (Normalizing `0 → ¬1`, `¬¬g → g`, plus all 4 Fixing
and all 4 Passing rules — omitting the 6 non-left-linear idempotence and tautology rules). -/
inductive RBLinRootStep : DeMorganFormula V → DeMorganFormula V → Prop
  | normZero : RBLinRootStep .zero (.not .one)
  | normNotNot (g : DeMorganFormula V) : RBLinRootStep (.not (.not g)) g
  | fixAndRight (g : DeMorganFormula V) : RBLinRootStep (.and g (.not .one)) (.not .one)
  | fixAndLeft (g : DeMorganFormula V) : RBLinRootStep (.and (.not .one) g) (.not .one)
  | fixOrRight (g : DeMorganFormula V) : RBLinRootStep (.or g .one) .one
  | fixOrLeft (g : DeMorganFormula V) : RBLinRootStep (.or .one g) .one
  | passAndRight (g : DeMorganFormula V) : RBLinRootStep (.and g .one) g
  | passAndLeft (g : DeMorganFormula V) : RBLinRootStep (.and .one g) g
  | passOrRight (g : DeMorganFormula V) : RBLinRootStep (.or g (.not .one)) g
  | passOrLeft (g : DeMorganFormula V) : RBLinRootStep (.or (.not .one) g) g

/-- Contextual term rewrite step induced by `RBLinRootStep`. -/
inductive RBLinStep : DeMorganFormula V → DeMorganFormula V → Prop
  | root {φ ψ : DeMorganFormula V} : RBLinRootStep φ ψ → RBLinStep φ ψ
  | congrNot {φ φ' : DeMorganFormula V} : RBLinStep φ φ' → RBLinStep (.not φ) (.not φ')
  | congrAndLeft {φ φ' : DeMorganFormula V} (ψ : DeMorganFormula V) :
      RBLinStep φ φ' → RBLinStep (.and φ ψ) (.and φ' ψ)
  | congrAndRight (φ : DeMorganFormula V) {ψ ψ' : DeMorganFormula V} :
      RBLinStep ψ ψ' → RBLinStep (.and φ ψ) (.and φ ψ')
  | congrOrLeft {φ φ' : DeMorganFormula V} (ψ : DeMorganFormula V) :
      RBLinStep φ φ' → RBLinStep (.or φ ψ) (.or φ' ψ)
  | congrOrRight (φ : DeMorganFormula V) {ψ ψ' : DeMorganFormula V} :
      RBLinStep ψ ψ' → RBLinStep (.or φ ψ) (.or φ ψ')

/-- Every `RBLinRootStep` embeds into `RBRootStep`. -/
theorem RBLinRootStep.toRBRootStep {φ ψ : DeMorganFormula V} (h : RBLinRootStep φ ψ) :
    RBRootStep φ ψ := by
  cases h with
  | normZero => exact .normZero
  | normNotNot => exact .normNotNot _
  | fixAndRight g => exact .fixAndRight g
  | fixAndLeft g => exact .fixAndLeft g
  | fixOrRight g => exact .fixOrRight g
  | fixOrLeft g => exact .fixOrLeft g
  | passAndRight => exact .passAndRight _
  | passAndLeft => exact .passAndLeft _
  | passOrRight => exact .passOrRight _
  | passOrLeft => exact .passOrLeft _

/-- Every `RBLinStep` embeds into `RBStep`. -/
theorem RBLinStep.toRBStep {φ ψ : DeMorganFormula V} (h : RBLinStep φ ψ) : RBStep φ ψ := by
  induction h with
  | root hr => exact .root hr.toRBRootStep
  | congrNot _ ih => exact .congrNot ih
  | congrAndLeft _ _ ih => exact .congrAndLeft _ ih
  | congrAndRight _ _ ih => exact .congrAndRight _ ih
  | congrOrLeft _ _ ih => exact .congrOrLeft _ ih
  | congrOrRight _ _ ih => exact .congrOrRight _ ih

private theorem rbLinStar_congrNot {φ ψ : DeMorganFormula V} (h : ReflTransGen RBLinStep φ ψ) :
    ReflTransGen RBLinStep (.not φ) (.not ψ) := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (.congrNot hbc)

private theorem rbLinStar_congrAnd {φ₁ φ₂ ψ₁ ψ₂ : DeMorganFormula V}
    (h₁ : ReflTransGen RBLinStep φ₁ φ₂) (h₂ : ReflTransGen RBLinStep ψ₁ ψ₂) :
    ReflTransGen RBLinStep (.and φ₁ ψ₁) (.and φ₂ ψ₂) := by
  have hl : ReflTransGen RBLinStep (.and φ₁ ψ₁) (.and φ₂ ψ₁) := by
    induction h₁ with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (.congrAndLeft ψ₁ hbc)
  have hr : ReflTransGen RBLinStep (.and φ₂ ψ₁) (.and φ₂ ψ₂) := by
    induction h₂ with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (.congrAndRight φ₂ hbc)
  exact hl.trans hr

private theorem rbLinStar_congrOr {φ₁ φ₂ ψ₁ ψ₂ : DeMorganFormula V}
    (h₁ : ReflTransGen RBLinStep φ₁ φ₂) (h₂ : ReflTransGen RBLinStep ψ₁ ψ₂) :
    ReflTransGen RBLinStep (.or φ₁ ψ₁) (.or φ₂ ψ₂) := by
  have hl : ReflTransGen RBLinStep (.or φ₁ ψ₁) (.or φ₂ ψ₁) := by
    induction h₁ with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (.congrOrLeft ψ₁ hbc)
  have hr : ReflTransGen RBLinStep (.or φ₂ ψ₁) (.or φ₂ ψ₂) := by
    induction h₂ with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (.congrOrRight φ₂ hbc)
  exact hl.trans hr

private theorem rbLinRoot_vs_step_joinable {φ ψ₁ ψ₂ : DeMorganFormula V}
    (hr : RBLinRootStep φ ψ₁) (hs : RBLinStep φ ψ₂) :
    Join (ReflTransGen RBLinStep) ψ₁ ψ₂ := by
  cases hs with
  | root hr₂ =>
    cases hr <;> cases hr₂ <;> exact ⟨_, .refl, .refl⟩
  | @congrNot sub sub' hsub =>
    cases hr with
    | normNotNot =>
      cases hsub with
      | root hsub_r =>
        cases hsub_r with
        | normNotNot => exact ⟨.not sub', .refl, .refl⟩
      | @congrNot g₀ g' hg =>
        exact ⟨g', .single hg, .single (.root (.normNotNot g'))⟩
  | @congrAndLeft a a' b ha =>
    cases hr with
    | fixAndRight => exact ⟨.not .one, .refl, .single (.root (.fixAndRight a'))⟩
    | fixAndLeft => exact False.elim (not_one_normal_rb ⟨a', ha.toRBStep⟩)
    | passAndRight => exact ⟨a', .single ha, .single (.root (.passAndRight a'))⟩
    | passAndLeft => exact False.elim (one_normal_rb ⟨a', ha.toRBStep⟩)
  | @congrAndRight a b b' hb =>
    cases hr with
    | fixAndRight => exact False.elim (not_one_normal_rb ⟨b', hb.toRBStep⟩)
    | fixAndLeft => exact ⟨.not .one, .refl, .single (.root (.fixAndLeft b'))⟩
    | passAndRight => exact False.elim (one_normal_rb ⟨b', hb.toRBStep⟩)
    | passAndLeft => exact ⟨b', .single hb, .single (.root (.passAndLeft b'))⟩
  | @congrOrLeft a a' b ha =>
    cases hr with
    | fixOrRight => exact ⟨.one, .refl, .single (.root (.fixOrRight a'))⟩
    | fixOrLeft => exact False.elim (one_normal_rb ⟨a', ha.toRBStep⟩)
    | passOrRight => exact ⟨a', .single ha, .single (.root (.passOrRight a'))⟩
    | passOrLeft => exact False.elim (not_one_normal_rb ⟨a', ha.toRBStep⟩)
  | @congrOrRight a b b' hb =>
    cases hr with
    | fixOrRight => exact False.elim (one_normal_rb ⟨b', hb.toRBStep⟩)
    | fixOrLeft => exact ⟨.one, .refl, .single (.root (.fixOrLeft b'))⟩
    | passOrRight => exact False.elim (not_one_normal_rb ⟨b', hb.toRBStep⟩)
    | passOrLeft => exact ⟨b', .single hb, .single (.root (.passOrLeft b'))⟩

/-- The 10-rule left-linear subsystem `R_B^{lin}` is convergent. -/
theorem rbLinStep_convergent : Convergent (RBLinStep (V := V)) := by
  have hterm : Terminating (RBLinStep (V := V)) :=
    rbStep_terminating.of_le fun _ _ h ↦ h.toRBStep
  have hloc : LocallyConfluent (RBLinStep (V := V)) := by
    intro φ ψ₁ ψ₂ h₁
    induction h₁ generalizing ψ₂ with
    | root hr => intro h₂; exact rbLinRoot_vs_step_joinable hr h₂
    | @congrNot a a₁ ha ih =>
      intro h₂
      cases h₂ with
      | root hr₂ => exact join_symm (rbLinRoot_vs_step_joinable hr₂ (.congrNot ha))
      | congrNot ha₂ =>
        rcases ih ha₂ with ⟨d, hd₁, hd₂⟩
        exact ⟨.not d, rbLinStar_congrNot hd₁, rbLinStar_congrNot hd₂⟩
    | @congrAndLeft a a₁ b ha ih =>
      intro h₂
      cases h₂ with
      | root hr₂ => exact join_symm (rbLinRoot_vs_step_joinable hr₂ (.congrAndLeft b ha))
      | congrAndLeft _ ha₂ =>
        rcases ih ha₂ with ⟨d, hd₁, hd₂⟩
        exact ⟨.and d b, rbLinStar_congrAnd hd₁ .refl, rbLinStar_congrAnd hd₂ .refl⟩
      | congrAndRight _ hb₂ =>
        exact ⟨.and a₁ _, .single (.congrAndRight a₁ hb₂), .single (.congrAndLeft _ ha)⟩
    | @congrAndRight a b b₁ hb ih =>
      intro h₂
      cases h₂ with
      | root hr₂ => exact join_symm (rbLinRoot_vs_step_joinable hr₂ (.congrAndRight a hb))
      | congrAndLeft _ ha₂ =>
        exact ⟨.and _ b₁, .single (.congrAndLeft b₁ ha₂), .single (.congrAndRight _ hb)⟩
      | congrAndRight _ hb₂ =>
        rcases ih hb₂ with ⟨d, hd₁, hd₂⟩
        exact ⟨.and a d, rbLinStar_congrAnd .refl hd₁, rbLinStar_congrAnd .refl hd₂⟩
    | @congrOrLeft a a₁ b ha ih =>
      intro h₂
      cases h₂ with
      | root hr₂ => exact join_symm (rbLinRoot_vs_step_joinable hr₂ (.congrOrLeft b ha))
      | congrOrLeft _ ha₂ =>
        rcases ih ha₂ with ⟨d, hd₁, hd₂⟩
        exact ⟨.or d b, rbLinStar_congrOr hd₁ .refl, rbLinStar_congrOr hd₂ .refl⟩
      | congrOrRight _ hb₂ =>
        exact ⟨.or a₁ _, .single (.congrOrRight a₁ hb₂), .single (.congrOrLeft _ ha)⟩
    | @congrOrRight a b b₁ hb ih =>
      intro h₂
      cases h₂ with
      | root hr₂ => exact join_symm (rbLinRoot_vs_step_joinable hr₂ (.congrOrRight a hb))
      | congrOrLeft _ ha₂ =>
        exact ⟨.or _ b₁, .single (.congrOrLeft b₁ ha₂), .single (.congrOrRight _ hb)⟩
      | congrOrRight _ hb₂ =>
        rcases ih hb₂ with ⟨d, hd₁, hd₂⟩
        exact ⟨.or a d, rbLinStar_congrOr .refl hd₁, rbLinStar_congrOr .refl hd₂⟩
  exact ⟨hloc.terminating_toConfluent hterm, hterm⟩

end DeMorganFormula

end Papers.arxiv_2602_17942
