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

public import Papers.arxiv_2602_17942.DeMorganTRS
import Mathlib.Logic.Relation

/-!
# Convergent `{∧, ⊕, ¬, 0, 1}` Formula Simplification (`R_⊕`)

This module formalizes the convergent term rewriting system for the second basis
`{∧, ⊕, ¬, 0, 1}` discussed in `01-intro.tex:25-27`, `02-prelims.tex:4`, and
`03-DeMorgan-Simp.tex:31` of Carmosino, Dang, and Jackman (`arXiv:2602.17942`).

The 16-rule system `RXorRootStep` / `RXorStep` replaces the disjunction rules of `R_B` with the
seven convergent exclusive-or simplification rules:

- `g ⊕ 1 → ¬g`, `1 ⊕ g → ¬g`,
- `g ⊕ ¬1 → g`, `¬1 ⊕ g → g`,
- `g ⊕ g → ¬1`, `g ⊕ ¬g → 1`, `¬g ⊕ g → 1`.

We prove termination via a linear weight, local confluence via complete critical-pair analysis,
global convergence (`rxorStep_convergent`) via Newman's lemma (`Cslib.Foundations.Relation`),
Boolean soundness, non-increase of binary `{∧, ⊕}` operator count, and structural properties of
normal forms.
-/

public section

namespace Papers.arxiv_2602_17942

open Relation

/-- Formulas over the `{∧, ⊕, ¬, 0, 1}` signature and variable type `V`. -/
inductive XorFormula (V : Type*) : Type _
  /-- A propositional variable `v ∈ V`. -/
  | var (v : V) : XorFormula V
  /-- The constant `0` (`false`). -/
  | zero : XorFormula V
  /-- The constant `1` (`true`). -/
  | one : XorFormula V
  /-- Unary negation `¬φ`. -/
  | not (φ : XorFormula V) : XorFormula V
  /-- Binary conjunction `φ ∧ ψ`. -/
  | and (φ ψ : XorFormula V) : XorFormula V
  /-- Binary exclusive-or `φ ⊕ ψ`. -/
  | xor (φ ψ : XorFormula V) : XorFormula V
  deriving DecidableEq

namespace XorFormula

variable {V : Type*}

/-- Evaluate a `XorFormula V` under a Boolean assignment `x : V → Bool`. -/
@[expose] def eval (x : V → Bool) : XorFormula V → Bool
  | .var i => x i
  | .zero => false
  | .one => true
  | .not φ => !(eval x φ)
  | .and φ ψ => eval x φ && eval x ψ
  | .xor φ ψ => eval x φ ^^ eval x ψ

@[simp] theorem eval_var (x : V → Bool) (i : V) : eval x (.var i) = x i := rfl
@[simp] theorem eval_zero (x : V → Bool) : eval x .zero = false := rfl
@[simp] theorem eval_one (x : V → Bool) : eval x .one = true := rfl
@[simp] theorem eval_not (x : V → Bool) (φ : XorFormula V) :
    eval x (.not φ) = !(eval x φ) := rfl
@[simp] theorem eval_and (x : V → Bool) (φ ψ : XorFormula V) :
    eval x (.and φ ψ) = (eval x φ && eval x ψ) := rfl
@[simp] theorem eval_xor (x : V → Bool) (φ ψ : XorFormula V) :
    eval x (.xor φ ψ) = (eval x φ ^^ eval x ψ) := rfl

/-- Number of binary `{∧, ⊕}` operators in a `XorFormula V`. -/
@[expose] def binaryCount : XorFormula V → ℕ
  | .var _ => 0
  | .zero => 0
  | .one => 0
  | .not φ => φ.binaryCount
  | .and φ ψ => φ.binaryCount + ψ.binaryCount + 1
  | .xor φ ψ => φ.binaryCount + ψ.binaryCount + 1

/-- Linear termination weight for `R_⊕`:
`1 ↦ 1`, `var ↦ 2`, `¬φ ↦ w(φ) + 1`, `0 ↦ 3`, `φ ∧ ψ` and `φ ⊕ ψ ↦ w(φ) + w(ψ) + 3`. -/
@[expose] def rxorWeight : XorFormula V → ℕ
  | .var _ => 2
  | .zero => 3
  | .one => 1
  | .not φ => φ.rxorWeight + 1
  | .and φ ψ => φ.rxorWeight + ψ.rxorWeight + 3
  | .xor φ ψ => φ.rxorWeight + ψ.rxorWeight + 3

/-- Every formula has strictly positive `rxorWeight`. -/
theorem rxorWeight_pos (φ : XorFormula V) : 1 ≤ φ.rxorWeight := by
  cases φ <;> simp [rxorWeight]

/-- Predicate checking that a `XorFormula V` contains no constants `0` or `1`. -/
@[expose] def isConstantFree : XorFormula V → Bool
  | .var _ => true
  | .zero => false
  | .one => false
  | .not φ => φ.isConstantFree
  | .and φ ψ => φ.isConstantFree && ψ.isConstantFree
  | .xor φ ψ => φ.isConstantFree && ψ.isConstantFree

/-- The 16-rule convergent root rewrite system `R_⊕` over `{∧, ⊕, ¬, 0, 1}`. -/
inductive RXorRootStep : XorFormula V → XorFormula V → Prop
  -- Normalizing (3 rules)
  | normZero : RXorRootStep .zero (.not .one)
  | normNotNot (g : XorFormula V) : RXorRootStep (.not (.not g)) g
  | normAndIdem (g : XorFormula V) : RXorRootStep (.and g g) g
  -- AND fixing, passing, tautology (6 rules)
  | fixAndRight (g : XorFormula V) : RXorRootStep (.and g (.not .one)) (.not .one)
  | fixAndLeft (g : XorFormula V) : RXorRootStep (.and (.not .one) g) (.not .one)
  | passAndRight (g : XorFormula V) : RXorRootStep (.and g .one) g
  | passAndLeft (g : XorFormula V) : RXorRootStep (.and .one g) g
  | tautAndRight (g : XorFormula V) : RXorRootStep (.and g (.not g)) (.not .one)
  | tautAndLeft (g : XorFormula V) : RXorRootStep (.and (.not g) g) (.not .one)
  -- XOR simplification (7 rules)
  | xorOneRight (g : XorFormula V) : RXorRootStep (.xor g .one) (.not g)
  | xorOneLeft (g : XorFormula V) : RXorRootStep (.xor .one g) (.not g)
  | xorZeroRight (g : XorFormula V) : RXorRootStep (.xor g (.not .one)) g
  | xorZeroLeft (g : XorFormula V) : RXorRootStep (.xor (.not .one) g) g
  | xorSelf (g : XorFormula V) : RXorRootStep (.xor g g) (.not .one)
  | xorNotRight (g : XorFormula V) : RXorRootStep (.xor g (.not g)) .one
  | xorNotLeft (g : XorFormula V) : RXorRootStep (.xor (.not g) g) .one

/-- Contextual term rewrite step `→_{R_⊕}` induced by `RXorRootStep`. -/
inductive RXorStep : XorFormula V → XorFormula V → Prop
  | root {φ ψ : XorFormula V} : RXorRootStep φ ψ → RXorStep φ ψ
  | congrNot {φ φ' : XorFormula V} : RXorStep φ φ' → RXorStep (.not φ) (.not φ')
  | congrAndLeft {φ φ' : XorFormula V} (ψ : XorFormula V) :
      RXorStep φ φ' → RXorStep (.and φ ψ) (.and φ' ψ)
  | congrAndRight (φ : XorFormula V) {ψ ψ' : XorFormula V} :
      RXorStep ψ ψ' → RXorStep (.and φ ψ) (.and φ ψ')
  | congrXorLeft {φ φ' : XorFormula V} (ψ : XorFormula V) :
      RXorStep φ φ' → RXorStep (.xor φ ψ) (.xor φ' ψ)
  | congrXorRight (φ : XorFormula V) {ψ ψ' : XorFormula V} :
      RXorStep ψ ψ' → RXorStep (.xor φ ψ) (.xor φ ψ')

/-- Every `RXorRootStep` preserves Boolean semantics. -/
theorem RXorRootStep.eval_eq {φ ψ : XorFormula V} (h : RXorRootStep φ ψ) (x : V → Bool) :
    φ.eval x = ψ.eval x := by
  cases h <;> simp

/-- Every `RXorStep` preserves Boolean semantics. -/
theorem RXorStep.eval_eq {φ ψ : XorFormula V} (h : RXorStep φ ψ) (x : V → Bool) :
    φ.eval x = ψ.eval x := by
  induction h with
  | root hr => exact hr.eval_eq x
  | congrNot _ ih => simp [ih]
  | congrAndLeft _ _ ih => simp [ih]
  | congrAndRight _ _ ih => simp [ih]
  | congrXorLeft _ _ ih => simp [ih]
  | congrXorRight _ _ ih => simp [ih]

/-- Every `RXorRootStep` strictly decreases `rxorWeight`. -/
theorem RXorRootStep.rxorWeight_lt {φ ψ : XorFormula V} (h : RXorRootStep φ ψ) :
    ψ.rxorWeight < φ.rxorWeight := by
  cases h with
  | normZero => simp [rxorWeight]
  | normNotNot => simp [rxorWeight]
  | normAndIdem => have := rxorWeight_pos ψ; simp [rxorWeight]; omega
  | fixAndRight g => have := rxorWeight_pos g; simp [rxorWeight]
  | fixAndLeft g => have := rxorWeight_pos g; simp [rxorWeight]
  | passAndRight => simp [rxorWeight]; omega
  | passAndLeft => simp [rxorWeight]; omega
  | tautAndRight g => have := rxorWeight_pos g; simp [rxorWeight]
  | tautAndLeft g => have := rxorWeight_pos g; simp [rxorWeight]
  | xorOneRight g => simp [rxorWeight]
  | xorOneLeft g => simp [rxorWeight]; omega
  | xorZeroRight => simp [rxorWeight]; omega
  | xorZeroLeft => simp [rxorWeight]; omega
  | xorSelf g => have := rxorWeight_pos g; simp [rxorWeight]
  | xorNotRight g => have := rxorWeight_pos g; simp [rxorWeight]
  | xorNotLeft g => have := rxorWeight_pos g; simp [rxorWeight]

/-- Every `RXorStep` strictly decreases `rxorWeight`. -/
theorem RXorStep.rxorWeight_lt {φ ψ : XorFormula V} (h : RXorStep φ ψ) :
    ψ.rxorWeight < φ.rxorWeight := by
  induction h with
  | root hr => exact hr.rxorWeight_lt
  | congrNot _ ih => simp [rxorWeight]; omega
  | congrAndLeft _ _ ih => simp [rxorWeight]; omega
  | congrAndRight _ _ ih => simp [rxorWeight]; omega
  | congrXorLeft _ _ ih => simp [rxorWeight]; omega
  | congrXorRight _ _ ih => simp [rxorWeight]; omega

/-- Every `RXorStep` never increases binary `{∧, ⊕}` operator count. -/
theorem RXorStep.binaryCount_le {φ ψ : XorFormula V} (h : RXorStep φ ψ) :
    ψ.binaryCount ≤ φ.binaryCount := by
  induction h with
  | root hr => cases hr <;> simp only [binaryCount] <;> omega
  | congrNot _ ih => simpa [binaryCount] using ih
  | congrAndLeft _ _ ih => simp [binaryCount]; omega
  | congrAndRight _ _ ih => simp [binaryCount]; omega
  | congrXorLeft _ _ ih => simp [binaryCount]; omega
  | congrXorRight _ _ ih => simp [binaryCount]; omega

private theorem rxorStar_congrNot {φ ψ : XorFormula V} (h : ReflTransGen RXorStep φ ψ) :
    ReflTransGen RXorStep (.not φ) (.not ψ) := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (.congrNot hbc)

private theorem rxorStar_congrAnd {φ₁ φ₂ ψ₁ ψ₂ : XorFormula V}
    (h₁ : ReflTransGen RXorStep φ₁ φ₂) (h₂ : ReflTransGen RXorStep ψ₁ ψ₂) :
    ReflTransGen RXorStep (.and φ₁ ψ₁) (.and φ₂ ψ₂) := by
  have hl : ReflTransGen RXorStep (.and φ₁ ψ₁) (.and φ₂ ψ₁) := by
    induction h₁ with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (.congrAndLeft ψ₁ hbc)
  have hr : ReflTransGen RXorStep (.and φ₂ ψ₁) (.and φ₂ ψ₂) := by
    induction h₂ with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (.congrAndRight φ₂ hbc)
  exact hl.trans hr

private theorem rxorStar_congrXor {φ₁ φ₂ ψ₁ ψ₂ : XorFormula V}
    (h₁ : ReflTransGen RXorStep φ₁ φ₂) (h₂ : ReflTransGen RXorStep ψ₁ ψ₂) :
    ReflTransGen RXorStep (.xor φ₁ ψ₁) (.xor φ₂ ψ₂) := by
  have hl : ReflTransGen RXorStep (.xor φ₁ ψ₁) (.xor φ₂ ψ₁) := by
    induction h₁ with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (.congrXorLeft ψ₁ hbc)
  have hr : ReflTransGen RXorStep (.xor φ₂ ψ₁) (.xor φ₂ ψ₂) := by
    induction h₂ with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (.congrXorRight φ₂ hbc)
  exact hl.trans hr

private theorem one_normal_rxor : Normal (RXorStep (V := V)) .one := by
  rintro ⟨ψ, h⟩
  cases h with
  | root hr => cases hr

private theorem not_one_normal_rxor : Normal (RXorStep (V := V)) (.not .one) := by
  rintro ⟨ψ, h⟩
  cases h with
  | root hr => cases hr
  | congrNot h1 => exact one_normal_rxor ⟨_, h1⟩

/-- All root-vs-root critical pairs of `R_⊕` are joinable in at most one step. -/
theorem rxorRootStep_joinable {φ ψ₁ ψ₂ : XorFormula V}
    (h₁ : RXorRootStep φ ψ₁) (h₂ : RXorRootStep φ ψ₂) :
    Join (ReflTransGen RXorStep) ψ₁ ψ₂ := by
  have hnn1 : Join (ReflTransGen (RXorStep (V := V))) (.not (.not .one)) .one :=
    ⟨.one, .single (.root (.normNotNot .one)), .refl⟩
  have hnn2 : Join (ReflTransGen (RXorStep (V := V))) .one (.not (.not .one)) :=
    ⟨.one, .refl, .single (.root (.normNotNot .one))⟩
  cases h₁ <;> cases h₂
  all_goals
    first
    | exact ⟨_, .refl, .refl⟩
    | exact hnn1
    | exact hnn2

private theorem rxorRoot_vs_step_joinable {φ ψ₁ ψ₂ : XorFormula V}
    (hr : RXorRootStep φ ψ₁) (hs : RXorStep φ ψ₂) :
    Join (ReflTransGen RXorStep) ψ₁ ψ₂ := by
  cases hs with
  | root hr₂ => exact rxorRootStep_joinable hr hr₂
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
    | fixAndRight => exact ⟨.not .one, .refl, .single (.root (.fixAndRight a'))⟩
    | fixAndLeft => exact False.elim (not_one_normal_rxor ⟨a', ha⟩)
    | passAndRight => exact ⟨a', .single ha, .single (.root (.passAndRight a'))⟩
    | passAndLeft => exact False.elim (one_normal_rxor ⟨a', ha⟩)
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
    | fixAndRight => exact False.elim (not_one_normal_rxor ⟨b', hb⟩)
    | fixAndLeft => exact ⟨.not .one, .refl, .single (.root (.fixAndLeft b'))⟩
    | passAndRight => exact False.elim (one_normal_rxor ⟨b', hb⟩)
    | passAndLeft => exact ⟨b', .single hb, .single (.root (.passAndLeft b'))⟩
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
  | @congrXorLeft a a' b ha =>
    cases hr with
    | xorOneRight => exact ⟨.not a', .single (.congrNot ha), .single (.root (.xorOneRight a'))⟩
    | xorOneLeft => exact False.elim (one_normal_rxor ⟨a', ha⟩)
    | xorZeroRight => exact ⟨a', .single ha, .single (.root (.xorZeroRight a'))⟩
    | xorZeroLeft => exact False.elim (not_one_normal_rxor ⟨a', ha⟩)
    | xorSelf =>
      refine ⟨.not .one, .refl, ?_⟩
      exact .head (.congrXorRight a' ha) (.single (.root (.xorSelf a')))
    | xorNotRight =>
      refine ⟨.one, .refl, ?_⟩
      exact .head (.congrXorRight a' (.congrNot ha)) (.single (.root (.xorNotRight a')))
    | xorNotLeft =>
      cases ha with
      | root har =>
        cases har with
        | normNotNot => exact ⟨.one, .refl, .single (.root (.xorNotRight a'))⟩
      | @congrNot g₀ g' hg =>
        refine ⟨.one, .refl, ?_⟩
        exact .head (.congrXorRight (.not g') hg) (.single (.root (.xorNotLeft g')))
  | @congrXorRight a b b' hb =>
    cases hr with
    | xorOneRight => exact False.elim (one_normal_rxor ⟨b', hb⟩)
    | xorOneLeft => exact ⟨.not b', .single (.congrNot hb), .single (.root (.xorOneLeft b'))⟩
    | xorZeroRight => exact False.elim (not_one_normal_rxor ⟨b', hb⟩)
    | xorZeroLeft => exact ⟨b', .single hb, .single (.root (.xorZeroLeft b'))⟩
    | xorSelf =>
      refine ⟨.not .one, .refl, ?_⟩
      exact .head (.congrXorLeft b' hb) (.single (.root (.xorSelf b')))
    | xorNotRight =>
      cases hb with
      | root hbr =>
        cases hbr with
        | normNotNot => exact ⟨.one, .refl, .single (.root (.xorNotLeft b'))⟩
      | @congrNot g₀ g' hg =>
        refine ⟨.one, .refl, ?_⟩
        exact .head (.congrXorLeft (.not g') hg) (.single (.root (.xorNotRight g')))
    | xorNotLeft =>
      refine ⟨.one, .refl, ?_⟩
      exact .head (.congrXorLeft b' (.congrNot hb)) (.single (.root (.xorNotLeft b')))

/-- `R_⊕` is terminating on `XorFormula V`. -/
theorem rxorStep_terminating : Terminating (RXorStep (V := V)) :=
  terminating_of_nat_measure rxorWeight (fun _ _ h ↦ h.rxorWeight_lt)

private theorem join_symm_rxor {α : Type*} {r : α → α → Prop} {a b : α} (h : Join r a b) :
    Join r b a :=
  let ⟨d, h₁, h₂⟩ := h; ⟨d, h₂, h₁⟩

/-- `R_⊕` is locally confluent on `XorFormula V`. -/
theorem rxorStep_locallyConfluent : LocallyConfluent (RXorStep (V := V)) := by
  intro φ ψ₁ ψ₂ h₁
  induction h₁ generalizing ψ₂ with
  | root hr => intro h₂; exact rxorRoot_vs_step_joinable hr h₂
  | @congrNot a a₁ ha ih =>
    intro h₂
    cases h₂ with
    | root hr₂ => exact join_symm_rxor (rxorRoot_vs_step_joinable hr₂ (.congrNot ha))
    | congrNot ha₂ =>
      rcases ih ha₂ with ⟨d, hd₁, hd₂⟩
      exact ⟨.not d, rxorStar_congrNot hd₁, rxorStar_congrNot hd₂⟩
  | @congrAndLeft a a₁ b ha ih =>
    intro h₂
    cases h₂ with
    | root hr₂ => exact join_symm_rxor (rxorRoot_vs_step_joinable hr₂ (.congrAndLeft b ha))
    | congrAndLeft _ ha₂ =>
      rcases ih ha₂ with ⟨d, hd₁, hd₂⟩
      exact ⟨.and d b, rxorStar_congrAnd hd₁ .refl, rxorStar_congrAnd hd₂ .refl⟩
    | congrAndRight _ hb₂ =>
      exact ⟨.and a₁ _, .single (.congrAndRight a₁ hb₂), .single (.congrAndLeft _ ha)⟩
  | @congrAndRight a b b₁ hb ih =>
    intro h₂
    cases h₂ with
    | root hr₂ => exact join_symm_rxor (rxorRoot_vs_step_joinable hr₂ (.congrAndRight a hb))
    | congrAndLeft _ ha₂ =>
      exact ⟨.and _ b₁, .single (.congrAndLeft b₁ ha₂), .single (.congrAndRight _ hb)⟩
    | congrAndRight _ hb₂ =>
      rcases ih hb₂ with ⟨d, hd₁, hd₂⟩
      exact ⟨.and a d, rxorStar_congrAnd .refl hd₁, rxorStar_congrAnd .refl hd₂⟩
  | @congrXorLeft a a₁ b ha ih =>
    intro h₂
    cases h₂ with
    | root hr₂ => exact join_symm_rxor (rxorRoot_vs_step_joinable hr₂ (.congrXorLeft b ha))
    | congrXorLeft _ ha₂ =>
      rcases ih ha₂ with ⟨d, hd₁, hd₂⟩
      exact ⟨.xor d b, rxorStar_congrXor hd₁ .refl, rxorStar_congrXor hd₂ .refl⟩
    | congrXorRight _ hb₂ =>
      exact ⟨.xor a₁ _, .single (.congrXorRight a₁ hb₂), .single (.congrXorLeft _ ha)⟩
  | @congrXorRight a b b₁ hb ih =>
    intro h₂
    cases h₂ with
    | root hr₂ => exact join_symm_rxor (rxorRoot_vs_step_joinable hr₂ (.congrXorRight a hb))
    | congrXorLeft _ ha₂ =>
      exact ⟨.xor _ b₁, .single (.congrXorLeft b₁ ha₂), .single (.congrXorRight _ hb)⟩
    | congrXorRight _ hb₂ =>
      rcases ih hb₂ with ⟨d, hd₁, hd₂⟩
      exact ⟨.xor a d, rxorStar_congrXor .refl hd₁, rxorStar_congrXor .refl hd₂⟩

/-- **Convergence of `{∧, ⊕, ¬, 0, 1}` Formula Simplification** (`01-intro.tex:25-27`,
`03-DeMorgan-Simp.tex:31`): `R_⊕` is both confluent and terminating on `XorFormula V`. -/
theorem rxorStep_convergent : Convergent (RXorStep (V := V)) :=
  ⟨rxorStep_locallyConfluent.terminating_toConfluent rxorStep_terminating, rxorStep_terminating⟩

/-- Every `R_⊕`-normal form is `.one`, `.not .one`, or strictly constant-free. -/
theorem rxorNormalForm_trichotomy {φ : XorFormula V} (hnf : Normal RXorStep φ) :
    φ = .one ∨ φ = .not .one ∨ φ.isConstantFree = true := by
  induction φ with
  | var _ => exact Or.inr (Or.inr rfl)
  | zero => exact False.elim (hnf ⟨.not .one, .root .normZero⟩)
  | one => exact Or.inl rfl
  | not g ih =>
    have hng : Normal RXorStep g := fun ⟨g', hg'⟩ ↦ hnf ⟨.not g', .congrNot hg'⟩
    rcases ih hng with rfl | rfl | hcf
    · exact Or.inr (Or.inl rfl)
    · exact False.elim (hnf ⟨.one, .root (.normNotNot .one)⟩)
    · exact Or.inr (Or.inr hcf)
  | and a b iha ihb =>
    have hna : Normal RXorStep a := fun ⟨a', ha'⟩ ↦ hnf ⟨.and a' b, .congrAndLeft b ha'⟩
    have hnb : Normal RXorStep b := fun ⟨b', hb'⟩ ↦ hnf ⟨.and a b', .congrAndRight a hb'⟩
    rcases iha hna with rfl | rfl | hcfa
    · exact False.elim (hnf ⟨b, .root (.passAndLeft b)⟩)
    · exact False.elim (hnf ⟨.not .one, .root (.fixAndLeft b)⟩)
    · rcases ihb hnb with rfl | rfl | hcfb
      · exact False.elim (hnf ⟨a, .root (.passAndRight a)⟩)
      · exact False.elim (hnf ⟨.not .one, .root (.fixAndRight a)⟩)
      · exact Or.inr (Or.inr (by simp [isConstantFree, hcfa, hcfb]))
  | xor a b iha ihb =>
    have hna : Normal RXorStep a := fun ⟨a', ha'⟩ ↦ hnf ⟨.xor a' b, .congrXorLeft b ha'⟩
    have hnb : Normal RXorStep b := fun ⟨b', hb'⟩ ↦ hnf ⟨.xor a b', .congrXorRight a hb'⟩
    rcases iha hna with rfl | rfl | hcfa
    · exact False.elim (hnf ⟨.not b, .root (.xorOneLeft b)⟩)
    · exact False.elim (hnf ⟨b, .root (.xorZeroLeft b)⟩)
    · rcases ihb hnb with rfl | rfl | hcfb
      · exact False.elim (hnf ⟨.not a, .root (.xorOneRight a)⟩)
      · exact False.elim (hnf ⟨a, .root (.xorZeroRight a)⟩)
      · exact Or.inr (Or.inr (by simp [isConstantFree, hcfa, hcfb]))

end XorFormula

end Papers.arxiv_2602_17942
