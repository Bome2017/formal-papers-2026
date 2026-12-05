module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Rosella, Yale Weiss, "Post
   Completeness in Conditional Logic", arXiv:2607.21320, https://arxiv.org/abs/2607.21320v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Lattice.Bounded

/-!
# Conditional Logic Syntax, Tautologies, and Axiom Systems

This module formalizes the propositional conditional language, classical truth-functional
tautologies, uniform substitution, derivability, conditional logic families, and closure/join
operators for `arXiv:2607.21320v1` (*Post Completeness in Conditional Logic* by Giuliano Rosella
and Yale Weiss).

## Source correspondence

- Section 2 preamble (`main.tex` lines 100–108): conditional formulas `CondFormula`, `Fm`,
  variable-free fragment `fmBot` (`Fm^⊥`), derived connectives (`top`, `imp`, `and`, `iff`,
  `box`, `dia`), and uniform substitution `CondFormula.subst`.
- Section 2.1 (`main.tex` lines 109–180): `IsCondLogic` (`Definition:ConditionalLogic`),
  derivability `Derives`, consistency `IsConsistentLogic` and `IsConsistentSet`, extensions
  `IsExtension`, classical propositional logic `logicPL`, conditional axiom schemas (`CM`, `CC`,
  `CN`, `ID`, `MOD`, `SE`, `SI`, `RM`, and `Aristotle`), inference rules (`RCEA`, `RCEC`),
  semiregular/regular/seminormal/normal/variably-strict/connexive/quasi-* families, and minimal
  systems `logicCr`, `logicCk`, `logicCR`, `logicCK`, and `logicV`.
- Section 3.1 (`main.tex` lines 294–299): closure and join operators `condClosure`/`extJoin`
  (`+`), `semiregClosure`/`semiregJoin` (`⊞`), and `regClosure`/`regJoin` (`⊕`).

## Axioms and errata

All declarations in this module depend only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2607_21320

universe u v w

/-! ### Conditional language and syntactic operations -/

/-- Formulas of conditional logic over a variable type `V`, built from propositional variables,
falsity (`bot`), negation (`neg`), disjunction (`or`), and the conditional connective
(`boxright`). -/
inductive CondFormula (V : Type u) : Type u
  | var (p : V) : CondFormula V
  | bot : CondFormula V
  | neg (φ : CondFormula V) : CondFormula V
  | or (φ ψ : CondFormula V) : CondFormula V
  | boxright (φ ψ : CondFormula V) : CondFormula V
  deriving DecidableEq

/-- Countably infinite propositional variables indexed by natural numbers. -/
abbrev PropVar : Type := ℕ

/-- Conditional formulas over `PropVar`. -/
abbrev Fm : Type := CondFormula PropVar

namespace CondFormula

variable {V : Type u} {W : Type v} {U : Type w}

/-- Verum `⊤`, defined as `¬⊥`. -/
def top : CondFormula V := .neg .bot

theorem top_def : (top : CondFormula V) = .neg .bot := by rfl
@[simp] theorem top_ne_bot : (top : CondFormula V) ≠ .bot := by intro h; cases h
@[simp] theorem bot_ne_top : (.bot : CondFormula V) ≠ top := by intro h; cases h

/-- Material implication `φ → ψ`, defined as `¬φ ∨ ψ`. -/
def imp (φ ψ : CondFormula V) : CondFormula V := .or (.neg φ) ψ

theorem imp_def (φ ψ : CondFormula V) : φ.imp ψ = .or (.neg φ) ψ := by rfl

/-- Conjunction `φ ∧ ψ`, defined via De Morgan's law `¬(¬φ ∨ ¬ψ)`. -/
def and (φ ψ : CondFormula V) : CondFormula V := .neg (.or (.neg φ) (.neg ψ))

theorem and_def (φ ψ : CondFormula V) : φ.and ψ = .neg (.or (.neg φ) (.neg ψ)) := by rfl

/-- Material biconditional `φ ↔ ψ`, defined as `(φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : CondFormula V) : CondFormula V := (φ.imp ψ).and (ψ.imp φ)

theorem iff_def (φ ψ : CondFormula V) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := by rfl

/-- Inner necessity modality `□_φ ψ`, abbreviated from `φ ⊞ ψ`. -/
def box (φ ψ : CondFormula V) : CondFormula V := .boxright φ ψ

theorem box_def (φ ψ : CondFormula V) : φ.box ψ = .boxright φ ψ := by rfl

/-- Inner possibility modality `◇_φ ψ`, abbreviated from `¬(φ ⊞ ¬ψ)`. -/
def dia (φ ψ : CondFormula V) : CondFormula V := .neg (.boxright φ (.neg ψ))

theorem dia_def (φ ψ : CondFormula V) : φ.dia ψ = .neg (.boxright φ (.neg ψ)) := by rfl

/-- Syntactic size (node count) of a conditional formula. -/
def size : CondFormula V → ℕ
  | .var _ => 1
  | .bot => 1
  | .neg φ => 1 + φ.size
  | .or φ ψ => 1 + φ.size + ψ.size
  | .boxright φ ψ => 1 + φ.size + ψ.size

@[simp] theorem size_var (p : V) : (var p).size = 1 := by rfl
@[simp] theorem size_bot : (bot : CondFormula V).size = 1 := by rfl
@[simp] theorem size_neg (φ : CondFormula V) : φ.neg.size = 1 + φ.size := by rfl
@[simp] theorem size_or (φ ψ : CondFormula V) : (φ.or ψ).size = 1 + φ.size + ψ.size := by rfl
@[simp] theorem size_boxright (φ ψ : CondFormula V) :
    (φ.boxright ψ).size = 1 + φ.size + ψ.size := by rfl

/-- Every conditional formula has positive syntactic size. -/
theorem size_pos (φ : CondFormula V) : 0 < φ.size := by
  cases φ <;> simp [Nat.pos_iff_ne_zero]

/-- Predicate asserting that a formula contains no propositional variables. -/
def IsClosed : CondFormula V → Prop
  | .var _ => False
  | .bot => True
  | .neg φ => φ.IsClosed
  | .or φ ψ => φ.IsClosed ∧ ψ.IsClosed
  | .boxright φ ψ => φ.IsClosed ∧ ψ.IsClosed

@[simp] theorem isClosed_var (p : V) : ¬ (var p).IsClosed := id
@[simp] theorem isClosed_bot : (bot : CondFormula V).IsClosed := trivial
@[simp] theorem isClosed_neg (φ : CondFormula V) : φ.neg.IsClosed ↔ φ.IsClosed := Iff.rfl
@[simp] theorem isClosed_or (φ ψ : CondFormula V) :
    (φ.or ψ).IsClosed ↔ φ.IsClosed ∧ ψ.IsClosed := Iff.rfl
@[simp] theorem isClosed_boxright (φ ψ : CondFormula V) :
    (φ.boxright ψ).IsClosed ↔ φ.IsClosed ∧ ψ.IsClosed := Iff.rfl
@[simp] theorem isClosed_top : (top : CondFormula V).IsClosed := trivial
@[simp] theorem isClosed_imp (φ ψ : CondFormula V) :
    (φ.imp ψ).IsClosed ↔ φ.IsClosed ∧ ψ.IsClosed := Iff.rfl
@[simp] theorem isClosed_and (φ ψ : CondFormula V) :
    (φ.and ψ).IsClosed ↔ φ.IsClosed ∧ ψ.IsClosed := Iff.rfl
@[simp] theorem isClosed_iff (φ ψ : CondFormula V) :
    (φ.iff ψ).IsClosed ↔ φ.IsClosed ∧ ψ.IsClosed := by simp [iff_def, and_comm]
@[simp] theorem isClosed_box (φ ψ : CondFormula V) :
    (φ.box ψ).IsClosed ↔ φ.IsClosed ∧ ψ.IsClosed := Iff.rfl
@[simp] theorem isClosed_dia (φ ψ : CondFormula V) :
    (φ.dia ψ).IsClosed ↔ φ.IsClosed ∧ ψ.IsClosed := Iff.rfl

/-- Predicate asserting that a formula contains no occurrences of `boxright`. -/
def IsBoxrightFree : CondFormula V → Prop
  | .var _ => True
  | .bot => True
  | .neg φ => φ.IsBoxrightFree
  | .or φ ψ => φ.IsBoxrightFree ∧ ψ.IsBoxrightFree
  | .boxright _ _ => False

@[simp] theorem isBoxrightFree_var (p : V) : (var p).IsBoxrightFree := trivial
@[simp] theorem isBoxrightFree_bot : (bot : CondFormula V).IsBoxrightFree := trivial
@[simp] theorem isBoxrightFree_neg (φ : CondFormula V) :
    φ.neg.IsBoxrightFree ↔ φ.IsBoxrightFree := Iff.rfl
@[simp] theorem isBoxrightFree_or (φ ψ : CondFormula V) :
    (φ.or ψ).IsBoxrightFree ↔ φ.IsBoxrightFree ∧ ψ.IsBoxrightFree := Iff.rfl
@[simp] theorem isBoxrightFree_boxright (φ ψ : CondFormula V) :
    ¬ (φ.boxright ψ).IsBoxrightFree := id
@[simp] theorem isBoxrightFree_top : (top : CondFormula V).IsBoxrightFree := trivial
@[simp] theorem isBoxrightFree_imp (φ ψ : CondFormula V) :
    (φ.imp ψ).IsBoxrightFree ↔ φ.IsBoxrightFree ∧ ψ.IsBoxrightFree := Iff.rfl
@[simp] theorem isBoxrightFree_and (φ ψ : CondFormula V) :
    (φ.and ψ).IsBoxrightFree ↔ φ.IsBoxrightFree ∧ ψ.IsBoxrightFree := Iff.rfl
@[simp] theorem isBoxrightFree_iff (φ ψ : CondFormula V) :
    (φ.iff ψ).IsBoxrightFree ↔ φ.IsBoxrightFree ∧ ψ.IsBoxrightFree := by simp [iff_def, and_comm]
@[simp] theorem isBoxrightFree_box (φ ψ : CondFormula V) : ¬ (φ.box ψ).IsBoxrightFree := id
@[simp] theorem isBoxrightFree_dia (φ ψ : CondFormula V) : ¬ (φ.dia ψ).IsBoxrightFree := id

/-- Uniform substitution replacing each propositional variable `p` by `σ p`. -/
def subst (σ : V → CondFormula W) : CondFormula V → CondFormula W
  | .var p => σ p
  | .bot => .bot
  | .neg φ => .neg (φ.subst σ)
  | .or φ ψ => .or (φ.subst σ) (ψ.subst σ)
  | .boxright φ ψ => .boxright (φ.subst σ) (ψ.subst σ)

@[simp] theorem subst_var (σ : V → CondFormula W) (p : V) : (var p).subst σ = σ p := by rfl
@[simp] theorem subst_bot (σ : V → CondFormula W) : (bot : CondFormula V).subst σ = .bot := by rfl
@[simp] theorem subst_neg (σ : V → CondFormula W) (φ : CondFormula V) :
    φ.neg.subst σ = (φ.subst σ).neg := by rfl
@[simp] theorem subst_or (σ : V → CondFormula W) (φ ψ : CondFormula V) :
    (φ.or ψ).subst σ = (φ.subst σ).or (ψ.subst σ) := by rfl
@[simp] theorem subst_boxright (σ : V → CondFormula W) (φ ψ : CondFormula V) :
    (φ.boxright ψ).subst σ = (φ.subst σ).boxright (ψ.subst σ) := by rfl
@[simp] theorem subst_top (σ : V → CondFormula W) : (top : CondFormula V).subst σ = top := by rfl
@[simp] theorem subst_imp (σ : V → CondFormula W) (φ ψ : CondFormula V) :
    (φ.imp ψ).subst σ = (φ.subst σ).imp (ψ.subst σ) := by rfl
@[simp] theorem subst_and (σ : V → CondFormula W) (φ ψ : CondFormula V) :
    (φ.and ψ).subst σ = (φ.subst σ).and (ψ.subst σ) := by rfl
@[simp] theorem subst_iff (σ : V → CondFormula W) (φ ψ : CondFormula V) :
    (φ.iff ψ).subst σ = (φ.subst σ).iff (ψ.subst σ) := by rfl
@[simp] theorem subst_box (σ : V → CondFormula W) (φ ψ : CondFormula V) :
    (φ.box ψ).subst σ = (φ.subst σ).box (ψ.subst σ) := by rfl
@[simp] theorem subst_dia (σ : V → CondFormula W) (φ ψ : CondFormula V) :
    (φ.dia ψ).subst σ = (φ.subst σ).dia (ψ.subst σ) := by rfl

/-- Substituting each variable by itself is the identity on formulas. -/
@[simp] theorem subst_id (φ : CondFormula V) : φ.subst var = φ := by induction φ <;> simp [*]

/-- Composition law for uniform substitutions. -/
theorem subst_comp (σ : V → CondFormula W) (τ : W → CondFormula U) (φ : CondFormula V) :
    (φ.subst σ).subst τ = φ.subst (fun p ↦ (σ p).subst τ) := by induction φ <;> simp [*]

/-- Closed formulas are invariant under uniform substitution. -/
theorem subst_eq_self_of_isClosed {φ : CondFormula V} {σ : V → CondFormula V} (h : φ.IsClosed) :
    φ.subst σ = φ := by
  induction φ with
  | var _ => exact False.elim h
  | bot => rfl
  | neg φ ih => simp [ih h]
  | or φ ψ ihφ ihψ => simp [ihφ h.1, ihψ h.2]
  | boxright φ ψ ihφ ihψ => simp [ihφ h.1, ihψ h.2]

/-- Substituting closed formulas for all variables yields a closed formula. -/
theorem isClosed_subst_of_forall {φ : CondFormula V} {σ : V → CondFormula W}
    (hσ : ∀ p, (σ p).IsClosed) : (φ.subst σ).IsClosed := by induction φ <;> simp [*]

/-- Substituting into a closed formula yields a closed formula. -/
theorem isClosed_subst_of_isClosed {φ : CondFormula V} (h : φ.IsClosed)
    (σ : V → CondFormula W) : (φ.subst σ).IsClosed := by
  induction φ with
  | var _ => exact False.elim h
  | bot => trivial
  | neg φ ih => exact ih h
  | or φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | boxright φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩

/-- Substituting `boxright`-free formulas into a `boxright`-free formula preserves
`IsBoxrightFree`. -/
theorem isBoxrightFree_subst {φ : CondFormula V} {σ : V → CondFormula W}
    (hφ : φ.IsBoxrightFree) (hσ : ∀ p, (σ p).IsBoxrightFree) :
    (φ.subst σ).IsBoxrightFree := by
  induction φ with
  | var p => exact hσ p
  | bot => trivial
  | neg φ ih => exact ih hφ
  | or φ ψ ihφ ihψ => exact ⟨ihφ hφ.1, ihψ hφ.2⟩
  | boxright _ _ => exact False.elim hφ

/-- Right-associated conjunction of a finite list of formulas, defaulting to `top`. -/
def conjList : List (CondFormula V) → CondFormula V
  | [] => .top
  | φ :: l => φ.and (conjList l)

@[simp] theorem conjList_nil : conjList ([] : List (CondFormula V)) = .top := by rfl
@[simp] theorem conjList_cons (φ : CondFormula V) (l : List (CondFormula V)) :
    conjList (φ :: l) = φ.and (conjList l) := by rfl
@[simp] theorem isClosed_conjList {l : List (CondFormula V)} :
    (conjList l).IsClosed ↔ ∀ φ ∈ l, φ.IsClosed := by induction l <;> simp [*]
@[simp] theorem subst_conjList (σ : V → CondFormula W) (l : List (CondFormula V)) :
    (conjList l).subst σ = conjList (l.map (subst σ)) := by induction l <;> simp [*]

/-- Right-associated disjunction of a finite list of formulas, defaulting to `bot`. -/
def disjList : List (CondFormula V) → CondFormula V
  | [] => .bot
  | φ :: l => φ.or (disjList l)

@[simp] theorem disjList_nil : disjList ([] : List (CondFormula V)) = .bot := by rfl
@[simp] theorem disjList_cons (φ : CondFormula V) (l : List (CondFormula V)) :
    disjList (φ :: l) = φ.or (disjList l) := by rfl
@[simp] theorem isClosed_disjList {l : List (CondFormula V)} :
    (disjList l).IsClosed ↔ ∀ φ ∈ l, φ.IsClosed := by induction l <;> simp [*]
@[simp] theorem subst_disjList (σ : V → CondFormula W) (l : List (CondFormula V)) :
    (disjList l).subst σ = disjList (l.map (subst σ)) := by induction l <;> simp [*]

/-! ### Classical truth-functional evaluation and tautologies -/

/-- Classical truth-functional evaluation of a conditional formula, treating propositional
variables via `v` and conditional subformulas `α ⊞ β` as truth-functional atoms via `c`. -/
def boolEval (v : V → Bool) (c : CondFormula V → CondFormula V → Bool) :
    CondFormula V → Bool
  | .var p => v p
  | .bot => false
  | .neg φ => !(φ.boolEval v c)
  | .or φ ψ => φ.boolEval v c || ψ.boolEval v c
  | .boxright φ ψ => c φ ψ

@[simp] theorem boolEval_var (v : V → Bool) (c : CondFormula V → CondFormula V → Bool)
    (p : V) : (var p).boolEval v c = v p := by rfl
@[simp] theorem boolEval_bot (v : V → Bool) (c : CondFormula V → CondFormula V → Bool) :
    (bot : CondFormula V).boolEval v c = false := by rfl
@[simp] theorem boolEval_neg (v : V → Bool) (c : CondFormula V → CondFormula V → Bool)
    (φ : CondFormula V) : φ.neg.boolEval v c = !(φ.boolEval v c) := by rfl
@[simp] theorem boolEval_or (v : V → Bool) (c : CondFormula V → CondFormula V → Bool)
    (φ ψ : CondFormula V) :
    (φ.or ψ).boolEval v c = (φ.boolEval v c || ψ.boolEval v c) := by rfl
@[simp] theorem boolEval_boxright (v : V → Bool) (c : CondFormula V → CondFormula V → Bool)
    (φ ψ : CondFormula V) : (φ.boxright ψ).boolEval v c = c φ ψ := by rfl
@[simp] theorem boolEval_top (v : V → Bool) (c : CondFormula V → CondFormula V → Bool) :
    (top : CondFormula V).boolEval v c = true := by rfl
@[simp] theorem boolEval_imp (v : V → Bool) (c : CondFormula V → CondFormula V → Bool)
    (φ ψ : CondFormula V) :
    (φ.imp ψ).boolEval v c = (!(φ.boolEval v c) || ψ.boolEval v c) := by rfl
@[simp] theorem boolEval_and (v : V → Bool) (c : CondFormula V → CondFormula V → Bool)
    (φ ψ : CondFormula V) :
    (φ.and ψ).boolEval v c = (φ.boolEval v c && ψ.boolEval v c) := by
  simp only [and_def, boolEval_neg, boolEval_or]
  cases φ.boolEval v c <;> cases ψ.boolEval v c <;> rfl
@[simp] theorem boolEval_iff (v : V → Bool) (c : CondFormula V → CondFormula V → Bool)
    (φ ψ : CondFormula V) :
    (φ.iff ψ).boolEval v c = (φ.boolEval v c == ψ.boolEval v c) := by
  simp only [iff_def, boolEval_and, boolEval_imp]
  cases φ.boolEval v c <;> cases ψ.boolEval v c <;> rfl
@[simp] theorem boolEval_box (v : V → Bool) (c : CondFormula V → CondFormula V → Bool)
    (φ ψ : CondFormula V) : (φ.box ψ).boolEval v c = c φ ψ := by rfl
@[simp] theorem boolEval_dia (v : V → Bool) (c : CondFormula V → CondFormula V → Bool)
    (φ ψ : CondFormula V) : (φ.dia ψ).boolEval v c = !(c φ ψ.neg) := by rfl
@[simp] theorem boolEval_conjList (v : V → Bool) (c : CondFormula V → CondFormula V → Bool)
    (l : List (CondFormula V)) :
    (conjList l).boolEval v c = l.all (fun φ ↦ φ.boolEval v c) := by induction l <;> simp [*]
@[simp] theorem boolEval_disjList (v : V → Bool) (c : CondFormula V → CondFormula V → Bool)
    (l : List (CondFormula V)) :
    (disjList l).boolEval v c = l.any (fun φ ↦ φ.boolEval v c) := by induction l <;> simp [*]

/-- Truth-functional evaluation after uniform substitution pulls back `v` and `c`. -/
theorem boolEval_subst (σ : V → CondFormula W) (v : W → Bool)
    (c : CondFormula W → CondFormula W → Bool) (φ : CondFormula V) :
    (φ.subst σ).boolEval v c =
      φ.boolEval (fun p ↦ (σ p).boolEval v c) (fun α β ↦ c (α.subst σ) (β.subst σ)) := by
  induction φ <;> simp [*]

/-- Truth-functional evaluation of a closed formula does not depend on the variable valuation. -/
theorem boolEval_eq_of_isClosed {φ : CondFormula V} (h : φ.IsClosed) (v₁ v₂ : V → Bool)
    (c : CondFormula V → CondFormula V → Bool) : φ.boolEval v₁ c = φ.boolEval v₂ c := by
  induction φ with
  | var _ => exact False.elim h
  | bot => rfl
  | neg φ ih => simp [ih h]
  | or φ ψ ihφ ihψ => simp [ihφ h.1, ihψ h.2]
  | boxright _ _ => rfl

/-- Truth-functional evaluation of a `boxright`-free formula does not depend on `c`. -/
theorem boolEval_eq_of_isBoxrightFree {φ : CondFormula V} (h : φ.IsBoxrightFree)
    (v : V → Bool) (c₁ c₂ : CondFormula V → CondFormula V → Bool) :
    φ.boolEval v c₁ = φ.boolEval v c₂ := by
  induction φ with
  | var _ => rfl
  | bot => rfl
  | neg φ ih => simp [ih h]
  | or φ ψ ihφ ihψ => simp [ihφ h.1, ihψ h.2]
  | boxright _ _ => exact False.elim h

/-- Classical propositional tautologyhood in the conditional language. -/
def IsTautology (φ : CondFormula V) : Prop :=
  ∀ (v : V → Bool) (c : CondFormula V → CondFormula V → Bool), φ.boolEval v c = true

theorem isTautology_def (φ : CondFormula V) :
    φ.IsTautology = ∀ v c, φ.boolEval v c = true := by rfl
theorem isTautology_iff {φ : CondFormula V} :
    φ.IsTautology ↔ ∀ v c, φ.boolEval v c = true := Iff.rfl

/-- Classical tautologies are closed under modus ponens. -/
theorem IsTautology.mp {φ ψ : CondFormula V} (hφ : φ.IsTautology)
    (himp : (φ.imp ψ).IsTautology) : ψ.IsTautology := by
  intro v c
  have h₁ := hφ v c
  have h₂ := himp v c
  simp only [boolEval_imp, h₁, Bool.not_true, Bool.false_or] at h₂
  exact h₂

/-- Classical tautologies are closed under uniform substitution. -/
theorem IsTautology.subst {φ : CondFormula V} (hφ : φ.IsTautology)
    (σ : V → CondFormula W) : (φ.subst σ).IsTautology := by
  intro v c
  rw [boolEval_subst]
  exact hφ _ _

/-- Falsity `bot` is not a classical tautology. -/
@[simp] theorem not_isTautology_bot : ¬ (bot : CondFormula V).IsTautology := by
  intro h
  have hfalse := h (fun _ ↦ false) (fun _ _ ↦ false)
  simp at hfalse

/-- Verum `top` is a classical tautology. -/
@[simp] theorem isTautology_top : (top : CondFormula V).IsTautology := fun _ _ ↦ by rfl

end CondFormula

/-- The set `Fm^⊥` of closed (variable-free) conditional formulas. -/
def fmBot : Set Fm := {φ : Fm | φ.IsClosed}

theorem fmBot_def : fmBot = {φ : Fm | φ.IsClosed} := by rfl
@[simp] theorem mem_fmBot_iff {φ : Fm} : φ ∈ fmBot ↔ φ.IsClosed := Iff.rfl

/-! ### Factorization of tautologies through `boxright`-free propositional formulas -/

private def varBound : Fm → ℕ
  | .var p => p + 1
  | .bot => 0
  | .neg φ => varBound φ
  | .or φ ψ => max (varBound φ) (varBound ψ)
  | .boxright _ _ => 0

private def topBoxrights : Fm → List (Fm × Fm)
  | .var _ => []
  | .bot => []
  | .neg φ => topBoxrights φ
  | .or φ ψ => topBoxrights φ ++ topBoxrights ψ
  | .boxright α β => [(α, β)]

private def findPairIdx (x : Fm × Fm) : List (Fm × Fm) → ℕ
  | [] => 0
  | y :: ys => if x = y then 0 else findPairIdx x ys + 1

private theorem getElem?_findPairIdx {x : Fm × Fm} {L : List (Fm × Fm)} (hx : x ∈ L) :
    L[findPairIdx x L]? = some x := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hxy : x = y
    · subst hxy; simp [findPairIdx]
    · simp only [List.mem_cons] at hx
      simp [findPairIdx, hxy, ih (hx.resolve_left hxy)]

private def abstractBoxright (B : ℕ) (L : List (Fm × Fm)) : Fm → Fm
  | .var p => .var p
  | .bot => .bot
  | .neg θ => .neg (abstractBoxright B L θ)
  | .or θ₁ θ₂ => .or (abstractBoxright B L θ₁) (abstractBoxright B L θ₂)
  | .boxright α β => .var (B + findPairIdx (α, β) L)

private def restoreSubst (B : ℕ) (L : List (Fm × Fm)) (p : PropVar) : Fm :=
  if p < B then .var p
  else match L[p - B]? with
    | some (α, β) => .boxright α β
    | none => .var p

private theorem isBoxrightFree_abstractBoxright (B : ℕ) (L : List (Fm × Fm)) (θ : Fm) :
    (abstractBoxright B L θ).IsBoxrightFree := by induction θ <;> simp [abstractBoxright, *]

private theorem subst_abstractBoxright {B : ℕ} {L : List (Fm × Fm)} {θ : Fm}
    (hB : varBound θ ≤ B) (hL : ∀ x ∈ topBoxrights θ, x ∈ L) :
    (abstractBoxright B L θ).subst (restoreSubst B L) = θ := by
  induction θ with
  | var p =>
    have hp : p < B := hB
    simp [abstractBoxright, restoreSubst, hp]
  | bot => rfl
  | neg θ ih => simp [abstractBoxright, ih hB hL]
  | or θ₁ θ₂ ih₁ ih₂ =>
    simp only [varBound, Nat.max_le] at hB
    simp [abstractBoxright,
      ih₁ hB.1 (fun x hx ↦ hL x (List.mem_append_left _ hx)),
      ih₂ hB.2 (fun x hx ↦ hL x (List.mem_append_right _ hx))]
  | boxright α β =>
    have hmem : (α, β) ∈ L := hL (α, β) (by simp [topBoxrights])
    have hnotlt : ¬ (B + findPairIdx (α, β) L < B) := Nat.not_lt.mpr (Nat.le_add_right _ _)
    simp [abstractBoxright, restoreSubst, hnotlt, getElem?_findPairIdx hmem]

private theorem boolEval_abstractBoxright (B : ℕ) (L : List (Fm × Fm))
    (v : PropVar → Bool) (c : Fm → Fm → Bool) (θ : Fm) :
    (abstractBoxright B L θ).boolEval v c =
      θ.boolEval v (fun α β ↦ v (B + findPairIdx (α, β) L)) := by
  induction θ <;> simp [abstractBoxright, *]

/-- A conditional formula in `Fm` is a classical tautology if and only if it is a substitution
instance of a `boxright`-free classical propositional tautology. -/
theorem isTautology_iff_exists_boxrightFree_subst {φ : Fm} :
    φ.IsTautology ↔
      ∃ (ψ : Fm) (σ : PropVar → Fm), ψ.IsBoxrightFree ∧ ψ.IsTautology ∧ ψ.subst σ = φ := by
  constructor
  · intro hφ
    refine ⟨abstractBoxright (varBound φ) (topBoxrights φ) φ,
      restoreSubst (varBound φ) (topBoxrights φ),
      isBoxrightFree_abstractBoxright _ _ _, ?_,
      subst_abstractBoxright (Nat.le_refl _) (fun _ hx ↦ hx)⟩
    intro v c
    rw [boolEval_abstractBoxright]
    exact hφ _ _
  · rintro ⟨ψ, σ, -, hψ, rfl⟩
    exact hψ.subst σ

/-! ### Conditional logics, derivability, and consistency -/

/-- A conditional logic is a set of formulas containing all classical tautologies and closed
under modus ponens and uniform substitution. -/
def IsCondLogic (L : Set Fm) : Prop :=
  (∀ φ : Fm, φ.IsTautology → φ ∈ L) ∧
  (∀ {φ ψ : Fm}, φ ∈ L → φ.imp ψ ∈ L → ψ ∈ L) ∧
  (∀ {φ : Fm} (σ : PropVar → Fm), φ ∈ L → φ.subst σ ∈ L)

theorem isCondLogic_def (L : Set Fm) :
    IsCondLogic L =
      ((∀ φ : Fm, φ.IsTautology → φ ∈ L) ∧
       (∀ {φ ψ : Fm}, φ ∈ L → φ.imp ψ ∈ L → ψ ∈ L) ∧
       (∀ {φ : Fm} (σ : PropVar → Fm), φ ∈ L → φ.subst σ ∈ L)) := by rfl
theorem isCondLogic_iff {L : Set Fm} :
    IsCondLogic L ↔
      (∀ φ : Fm, φ.IsTautology → φ ∈ L) ∧
      (∀ {φ ψ : Fm}, φ ∈ L → φ.imp ψ ∈ L → ψ ∈ L) ∧
      (∀ {φ : Fm} (σ : PropVar → Fm), φ ∈ L → φ.subst σ ∈ L) := Iff.rfl

namespace IsCondLogic

theorem tautology {L : Set Fm} (hL : IsCondLogic L) {φ : Fm} (hφ : φ.IsTautology) : φ ∈ L :=
  hL.1 φ hφ
theorem mp {L : Set Fm} (hL : IsCondLogic L) {φ ψ : Fm} (hφ : φ ∈ L) (himp : φ.imp ψ ∈ L) :
    ψ ∈ L := hL.2.1 hφ himp
theorem subst {L : Set Fm} (hL : IsCondLogic L) {φ : Fm} (σ : PropVar → Fm) (hφ : φ ∈ L) :
    φ.subst σ ∈ L := hL.2.2 σ hφ

/-- Single-premise tautological consequence rule inside a conditional logic. -/
theorem mem_of_tautology_imp₁ {L : Set Fm} (hL : IsCondLogic L) {α φ : Fm}
    (ht : (α.imp φ).IsTautology) (hα : α ∈ L) : φ ∈ L :=
  hL.mp hα (hL.tautology ht)

/-- Two-premise tautological consequence rule inside a conditional logic. -/
theorem mem_of_tautology_imp₂ {L : Set Fm} (hL : IsCondLogic L) {α β φ : Fm}
    (ht : (α.imp (β.imp φ)).IsTautology) (hα : α ∈ L) (hβ : β ∈ L) : φ ∈ L :=
  hL.mp hβ (hL.mp hα (hL.tautology ht))

/-- Three-premise tautological consequence rule inside a conditional logic. -/
theorem mem_of_tautology_imp₃ {L : Set Fm} (hL : IsCondLogic L) {α β γ φ : Fm}
    (ht : (α.imp (β.imp (γ.imp φ))).IsTautology) (hα : α ∈ L) (hβ : β ∈ L) (hγ : γ ∈ L) :
    φ ∈ L :=
  hL.mp hγ (hL.mp hβ (hL.mp hα (hL.tautology ht)))

theorem top_mem {L : Set Fm} (hL : IsCondLogic L) : .top ∈ L :=
  hL.tautology CondFormula.isTautology_top
theorem not_bot {L : Set Fm} (hL : IsCondLogic L) : CondFormula.bot.neg ∈ L :=
  hL.tautology (fun _ _ ↦ by rfl)
theorem bot_imp {L : Set Fm} (hL : IsCondLogic L) (φ : Fm) : CondFormula.bot.imp φ ∈ L :=
  hL.tautology (fun _ _ ↦ by simp)
theorem ex_falso {L : Set Fm} (hL : IsCondLogic L) {φ : Fm} (hbot : .bot ∈ L) : φ ∈ L :=
  hL.mp hbot (hL.bot_imp φ)
theorem imp_refl {L : Set Fm} (hL : IsCondLogic L) (φ : Fm) : φ.imp φ ∈ L :=
  hL.tautology (fun _ _ ↦ by simp)

/-- Transitivity of implication in a conditional logic. -/
theorem imp_trans {L : Set Fm} (hL : IsCondLogic L) {φ ψ θ : Fm}
    (h₁ : φ.imp ψ ∈ L) (h₂ : ψ.imp θ ∈ L) : φ.imp θ ∈ L := by
  refine hL.mem_of_tautology_imp₂ (fun v c ↦ ?_) h₁ h₂
  simp only [CondFormula.boolEval_imp]
  cases φ.boolEval v c <;> cases ψ.boolEval v c <;> cases θ.boolEval v c <;> rfl

/-- Conjunction introduction in a conditional logic. -/
theorem and_intro {L : Set Fm} (hL : IsCondLogic L) {φ ψ : Fm}
    (hφ : φ ∈ L) (hψ : ψ ∈ L) : φ.and ψ ∈ L := by
  refine hL.mem_of_tautology_imp₂ (fun v c ↦ ?_) hφ hψ
  simp only [CondFormula.boolEval_imp, CondFormula.boolEval_and]
  cases φ.boolEval v c <;> cases ψ.boolEval v c <;> rfl

theorem and_left {L : Set Fm} (hL : IsCondLogic L) {φ ψ : Fm} (h : φ.and ψ ∈ L) : φ ∈ L := by
  refine hL.mem_of_tautology_imp₁ (fun v c ↦ ?_) h
  simp only [CondFormula.boolEval_imp, CondFormula.boolEval_and]
  cases φ.boolEval v c <;> cases ψ.boolEval v c <;> rfl

theorem and_right {L : Set Fm} (hL : IsCondLogic L) {φ ψ : Fm} (h : φ.and ψ ∈ L) : ψ ∈ L := by
  refine hL.mem_of_tautology_imp₁ (fun v c ↦ ?_) h
  simp only [CondFormula.boolEval_imp, CondFormula.boolEval_and]
  cases φ.boolEval v c <;> cases ψ.boolEval v c <;> rfl

/-- Iterated conjunction of formulas in `L` belongs to `L`. -/
theorem conjList_mem {L : Set Fm} (hL : IsCondLogic L) {l : List Fm}
    (hl : ∀ α ∈ l, α ∈ L) : CondFormula.conjList l ∈ L := by
  induction l with
  | nil => exact hL.top_mem
  | cons α l ih =>
    exact hL.and_intro (hl α List.mem_cons_self)
      (ih (fun β hβ ↦ hl β (List.mem_cons_of_mem _ hβ)))

/-- Semantic propositional consequence closure for any finite list of theorems in `L`. -/
theorem of_boolEval_imp {L : Set Fm} (hL : IsCondLogic L) {l : List Fm} {φ : Fm}
    (h : ∀ v c, (∀ α ∈ l, α.boolEval v c = true) → φ.boolEval v c = true)
    (hl : ∀ α ∈ l, α ∈ L) : φ ∈ L := by
  refine hL.mem_of_tautology_imp₁ (fun v c ↦ ?_) (hL.conjList_mem hl)
  simp only [CondFormula.boolEval_imp, CondFormula.boolEval_conjList]
  cases hall : l.all (fun α ↦ α.boolEval v c) with
  | false => rfl
  | true =>
    simp only [List.all_eq_true] at hall
    simp [h v c hall]

theorem iff_intro {L : Set Fm} (hL : IsCondLogic L) {φ ψ : Fm}
    (h₁ : φ.imp ψ ∈ L) (h₂ : ψ.imp φ ∈ L) : φ.iff ψ ∈ L := hL.and_intro h₁ h₂
theorem iff_mp {L : Set Fm} (hL : IsCondLogic L) {φ ψ : Fm} (h : φ.iff ψ ∈ L) : φ.imp ψ ∈ L :=
  hL.and_left h
theorem iff_mpr {L : Set Fm} (hL : IsCondLogic L) {φ ψ : Fm} (h : φ.iff ψ ∈ L) : ψ.imp φ ∈ L :=
  hL.and_right h
theorem iff_refl {L : Set Fm} (hL : IsCondLogic L) (φ : Fm) : φ.iff φ ∈ L :=
  hL.iff_intro (hL.imp_refl φ) (hL.imp_refl φ)
theorem iff_symm {L : Set Fm} (hL : IsCondLogic L) {φ ψ : Fm} (h : φ.iff ψ ∈ L) : ψ.iff φ ∈ L :=
  hL.iff_intro (hL.iff_mpr h) (hL.iff_mp h)
theorem iff_trans {L : Set Fm} (hL : IsCondLogic L) {φ ψ θ : Fm}
    (h₁ : φ.iff ψ ∈ L) (h₂ : ψ.iff θ ∈ L) : φ.iff θ ∈ L :=
  hL.iff_intro (hL.imp_trans (hL.iff_mp h₁) (hL.iff_mp h₂))
    (hL.imp_trans (hL.iff_mpr h₂) (hL.iff_mpr h₁))

/-- Classical proof by contradiction inside a conditional logic. -/
theorem by_contradiction {L : Set Fm} (hL : IsCondLogic L) {φ : Fm}
    (h : φ.neg.imp .bot ∈ L) : φ ∈ L := by
  refine hL.mem_of_tautology_imp₁ (fun v c ↦ ?_) h
  simp only [CondFormula.boolEval_imp, CondFormula.boolEval_neg, CondFormula.boolEval_bot]
  cases φ.boolEval v c <;> rfl

theorem subset_univ (L : Set Fm) : L ⊆ (Set.univ : Set Fm) := Set.subset_univ L

end IsCondLogic

/-- Classical propositional logic `PL` formulated in `Fm`. -/
def logicPL : Set Fm := {φ : Fm | φ.IsTautology}

theorem logicPL_def : logicPL = {φ : Fm | φ.IsTautology} := by rfl
@[simp] theorem mem_logicPL_iff {φ : Fm} : φ ∈ logicPL ↔ φ.IsTautology := Iff.rfl

/-- `logicPL` is the smallest conditional logic. -/
theorem isCondLogic_logicPL : IsCondLogic logicPL :=
  ⟨fun _ h ↦ h, fun h₁ h₂ ↦ h₁.mp h₂, fun σ h ↦ h.subst σ⟩

theorem logicPL_subset {L : Set Fm} (hL : IsCondLogic L) : logicPL ⊆ L :=
  fun _ hφ ↦ hL.tautology hφ
theorem isCondLogic_univ : IsCondLogic (Set.univ : Set Fm) :=
  ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
theorem subset_univ (L : Set Fm) : L ⊆ (Set.univ : Set Fm) := Set.subset_univ L

/-- `L`-derivability `Γ ⊢_L φ`: finitely many premises in `Γ` conjoin to imply `φ` in `L`. -/
def Derives (L Γ : Set Fm) (φ : Fm) : Prop :=
  ∃ l : List Fm, (∀ γ ∈ l, γ ∈ Γ) ∧ (CondFormula.conjList l).imp φ ∈ L

theorem derives_def (L Γ : Set Fm) (φ : Fm) :
    Derives L Γ φ = ∃ l : List Fm, (∀ γ ∈ l, γ ∈ Γ) ∧ (CondFormula.conjList l).imp φ ∈ L := by
  rfl
theorem derives_iff {L Γ : Set Fm} {φ : Fm} :
    Derives L Γ φ ↔ ∃ l : List Fm, (∀ γ ∈ l, γ ∈ Γ) ∧ (CondFormula.conjList l).imp φ ∈ L :=
  Iff.rfl

/-- Derivability from the empty set coincides with theoremhood in `L`. -/
theorem derives_empty_iff {L : Set Fm} (hL : IsCondLogic L) {φ : Fm} :
    Derives L ∅ φ ↔ φ ∈ L := by
  constructor
  · rintro ⟨l, hl, himp⟩
    cases l with
    | nil => exact hL.mp hL.top_mem himp
    | cons γ _ => exact False.elim (hl γ List.mem_cons_self)
  · intro hφ
    refine ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h),
      hL.mem_of_tautology_imp₁ (fun v c ↦ ?_) hφ⟩
    simp only [CondFormula.conjList_nil, CondFormula.boolEval_imp, CondFormula.boolEval_top]
    cases φ.boolEval v c <;> rfl

/-- Any member of `Γ` is `L`-derivable from `Γ`. -/
theorem derives_of_mem {L Γ : Set Fm} (hL : IsCondLogic L) {φ : Fm} (hφ : φ ∈ Γ) :
    Derives L Γ φ := by
  refine ⟨[φ], fun γ hγ ↦ (List.mem_singleton.mp hγ) ▸ hφ, hL.tautology (fun v c ↦ ?_)⟩
  simp only [CondFormula.conjList_cons, CondFormula.conjList_nil, CondFormula.boolEval_imp,
    CondFormula.boolEval_and, CondFormula.boolEval_top]
  cases φ.boolEval v c <;> rfl

theorem Derives.mono {L Γ Δ : Set Fm} (hΓΔ : Γ ⊆ Δ) {φ : Fm} (h : Derives L Γ φ) :
    Derives L Δ φ := by rcases h with ⟨l, hl, himp⟩; exact ⟨l, fun γ hγ ↦ hΓΔ (hl γ hγ), himp⟩

theorem derives_of_mem_logic {L Γ : Set Fm} (hL : IsCondLogic L) {φ : Fm} (hφ : φ ∈ L) :
    Derives L Γ φ := ((derives_empty_iff hL).mpr hφ).mono (Set.empty_subset Γ)

theorem Derives.mono_logic {L K Γ : Set Fm} (hLK : L ⊆ K) {φ : Fm} (h : Derives L Γ φ) :
    Derives K Γ φ := by rcases h with ⟨l, hl, himp⟩; exact ⟨l, hl, hLK himp⟩

/-- Closure of `L`-derivability under modus ponens. -/
theorem Derives.mp {L Γ : Set Fm} (hL : IsCondLogic L) {φ ψ : Fm}
    (hφ : Derives L Γ φ) (himp : Derives L Γ (φ.imp ψ)) : Derives L Γ ψ := by
  rcases hφ with ⟨l₁, hl₁, himp₁⟩
  rcases himp with ⟨l₂, hl₂, himp₂⟩
  refine ⟨l₁ ++ l₂, fun γ hγ ↦ (List.mem_append.mp hγ).elim (hl₁ γ) (hl₂ γ), ?_⟩
  refine hL.mem_of_tautology_imp₂ (fun v c ↦ ?_) himp₁ himp₂
  simp only [CondFormula.boolEval_imp, CondFormula.boolEval_conjList, List.all_append]
  cases l₁.all (fun α ↦ α.boolEval v c) <;>
    cases l₂.all (fun α ↦ α.boolEval v c) <;>
    cases φ.boolEval v c <;> cases ψ.boolEval v c <;> rfl

/-- The classical deduction theorem for `Derives`. -/
theorem derives_insert_iff {L Γ : Set Fm} (hL : IsCondLogic L) {ψ φ : Fm} :
    Derives L (insert ψ Γ) φ ↔ Derives L Γ (ψ.imp φ) := by
  constructor
  · rintro ⟨l, hl, himp⟩
    let l' := l.filter (fun γ ↦ decide (γ ≠ ψ))
    refine ⟨l', ?_, hL.mem_of_tautology_imp₁ (fun v c ↦ ?_) himp⟩
    · intro γ hγ
      simp only [l', List.mem_filter, decide_eq_true_eq] at hγ
      exact (Set.mem_insert_iff.mp (hl γ hγ.1)).resolve_left hγ.2
    · simp only [CondFormula.boolEval_imp, CondFormula.boolEval_conjList]
      cases h₁ : l'.all (fun α ↦ α.boolEval v c) with
      | false =>
        cases l.all (fun α ↦ α.boolEval v c) <;>
          cases ψ.boolEval v c <;> cases φ.boolEval v c <;> rfl
      | true =>
        cases hψ : ψ.boolEval v c with
        | false => cases l.all (fun α ↦ α.boolEval v c) <;> cases φ.boolEval v c <;> rfl
        | true =>
          have hall : l.all (fun α ↦ α.boolEval v c) = true := by
            rw [List.all_eq_true]
            intro γ hγ
            by_cases hγψ : γ = ψ
            · exact hγψ ▸ hψ
            · rw [List.all_eq_true] at h₁
              exact h₁ γ (List.mem_filter.mpr ⟨hγ, decide_eq_true hγψ⟩)
          rw [hall]
          cases φ.boolEval v c <;> rfl
  · intro himp
    exact (derives_of_mem hL (Set.mem_insert ψ Γ)).mp hL (himp.mono (Set.subset_insert ψ Γ))

/-- Consistency of a logic `L`: falsity `bot` is not a theorem of `L`. -/
def IsConsistentLogic (L : Set Fm) : Prop := CondFormula.bot ∉ L

theorem isConsistentLogic_def (L : Set Fm) : IsConsistentLogic L = (CondFormula.bot ∉ L) := by rfl
@[simp] theorem isConsistentLogic_iff {L : Set Fm} :
    IsConsistentLogic L ↔ CondFormula.bot ∉ L := Iff.rfl

/-- Classical propositional logic `logicPL` is consistent. -/
theorem isConsistentLogic_logicPL : IsConsistentLogic logicPL := CondFormula.not_isTautology_bot

/-- A conditional logic equals `Set.univ` iff it contains `bot`. -/
theorem IsCondLogic.eq_univ_iff_bot_mem {L : Set Fm} (hL : IsCondLogic L) :
    L = Set.univ ↔ .bot ∈ L :=
  ⟨fun h ↦ by simp [h], fun hbot ↦ Set.eq_univ_of_forall (fun _ ↦ hL.ex_falso hbot)⟩

/-- A conditional logic is consistent iff it is not equal to `Set.univ`. -/
theorem IsCondLogic.isConsistentLogic_iff_ne_univ {L : Set Fm} (hL : IsCondLogic L) :
    IsConsistentLogic L ↔ L ≠ Set.univ :=
  not_congr hL.eq_univ_iff_bot_mem.symm

/-- `L`-consistency of a set of formulas `Γ`: `Γ` does not `L`-derive `bot`. -/
def IsConsistentSet (L Γ : Set Fm) : Prop := ¬ Derives L Γ .bot

theorem isConsistentSet_def (L Γ : Set Fm) : IsConsistentSet L Γ = ¬ Derives L Γ .bot := by rfl
@[simp] theorem isConsistentSet_iff {L Γ : Set Fm} :
    IsConsistentSet L Γ ↔ ¬ Derives L Γ .bot := Iff.rfl

/-- `L` is an extension of `K` iff `K ⊆ L`. -/
def IsExtension (K L : Set Fm) : Prop := K ⊆ L

theorem isExtension_def (K L : Set Fm) : IsExtension K L = (K ⊆ L) := by rfl
@[simp] theorem isExtension_iff {K L : Set Fm} : IsExtension K L ↔ K ⊆ L := Iff.rfl

/-! ### Conditional axiom schemas and rule closure families -/

/-- Axiom schema `CM`: `(φ ⊞ (ψ ∧ θ)) → ((φ ⊞ ψ) ∧ (φ ⊞ θ))`. -/
def axiomCM (φ ψ θ : Fm) : Fm :=
  (φ.boxright (ψ.and θ)).imp ((φ.boxright ψ).and (φ.boxright θ))

theorem axiomCM_def (φ ψ θ : Fm) :
    axiomCM φ ψ θ = (φ.boxright (ψ.and θ)).imp ((φ.boxright ψ).and (φ.boxright θ)) := by rfl
@[simp] theorem subst_axiomCM (σ : PropVar → Fm) (φ ψ θ : Fm) :
    (axiomCM φ ψ θ).subst σ = axiomCM (φ.subst σ) (ψ.subst σ) (θ.subst σ) := by rfl

/-- Axiom schema `CC`: `((φ ⊞ ψ) ∧ (φ ⊞ θ)) → (φ ⊞ (ψ ∧ θ))`. -/
def axiomCC (φ ψ θ : Fm) : Fm :=
  ((φ.boxright ψ).and (φ.boxright θ)).imp (φ.boxright (ψ.and θ))

theorem axiomCC_def (φ ψ θ : Fm) :
    axiomCC φ ψ θ = ((φ.boxright ψ).and (φ.boxright θ)).imp (φ.boxright (ψ.and θ)) := by rfl
@[simp] theorem subst_axiomCC (σ : PropVar → Fm) (φ ψ θ : Fm) :
    (axiomCC φ ψ θ).subst σ = axiomCC (φ.subst σ) (ψ.subst σ) (θ.subst σ) := by rfl

/-- Axiom schema `CN`: `φ ⊞ ⊤`. -/
def axiomCN (φ : Fm) : Fm := φ.boxright .top

theorem axiomCN_def (φ : Fm) : axiomCN φ = φ.boxright .top := by rfl
@[simp] theorem subst_axiomCN (σ : PropVar → Fm) (φ : Fm) :
    (axiomCN φ).subst σ = axiomCN (φ.subst σ) := by rfl

/-- Axiom schema `ID`: `φ ⊞ φ`. -/
def axiomID (φ : Fm) : Fm := φ.boxright φ

theorem axiomID_def (φ : Fm) : axiomID φ = φ.boxright φ := by rfl
@[simp] theorem subst_axiomID (σ : PropVar → Fm) (φ : Fm) :
    (axiomID φ).subst σ = axiomID (φ.subst σ) := by rfl

/-- Axiom schema `MOD`: `(¬ψ ⊞ ⊥) → (φ ⊞ ψ)`. -/
def axiomMOD (φ ψ : Fm) : Fm := (ψ.neg.boxright .bot).imp (φ.boxright ψ)

theorem axiomMOD_def (φ ψ : Fm) :
    axiomMOD φ ψ = (ψ.neg.boxright .bot).imp (φ.boxright ψ) := by rfl
@[simp] theorem subst_axiomMOD (σ : PropVar → Fm) (φ ψ : Fm) :
    (axiomMOD φ ψ).subst σ = axiomMOD (φ.subst σ) (ψ.subst σ) := by rfl

/-- Segerberg exportation schema `SE`: `((φ ∧ ψ) ⊞ θ) → (φ ⊞ (ψ → θ))`. -/
def axiomSE (φ ψ θ : Fm) : Fm := ((φ.and ψ).boxright θ).imp (φ.boxright (ψ.imp θ))

theorem axiomSE_def (φ ψ θ : Fm) :
    axiomSE φ ψ θ = ((φ.and ψ).boxright θ).imp (φ.boxright (ψ.imp θ)) := by rfl
@[simp] theorem subst_axiomSE (σ : PropVar → Fm) (φ ψ θ : Fm) :
    (axiomSE φ ψ θ).subst σ = axiomSE (φ.subst σ) (ψ.subst σ) (θ.subst σ) := by rfl

/-- Segerberg importation schema `SI`:
`¬(φ ⊞ ¬ψ) → ((φ ⊞ (ψ → θ)) → ((φ ∧ ψ) ⊞ θ))`. -/
def axiomSI (φ ψ θ : Fm) : Fm :=
  (φ.boxright ψ.neg).neg.imp ((φ.boxright (ψ.imp θ)).imp ((φ.and ψ).boxright θ))

theorem axiomSI_def (φ ψ θ : Fm) :
    axiomSI φ ψ θ =
      (φ.boxright ψ.neg).neg.imp ((φ.boxright (ψ.imp θ)).imp ((φ.and ψ).boxright θ)) := by rfl
@[simp] theorem subst_axiomSI (σ : PropVar → Fm) (φ ψ θ : Fm) :
    (axiomSI φ ψ θ).subst σ = axiomSI (φ.subst σ) (ψ.subst σ) (θ.subst σ) := by rfl

/-- Rational monotonicity schema `RM`: `((φ ⊞ ψ) ∧ (φ ⊞ θ)) → ((φ ∧ ψ) ⊞ θ)`. -/
def axiomRM (φ ψ θ : Fm) : Fm :=
  ((φ.boxright ψ).and (φ.boxright θ)).imp ((φ.and ψ).boxright θ)

theorem axiomRM_def (φ ψ θ : Fm) :
    axiomRM φ ψ θ = ((φ.boxright ψ).and (φ.boxright θ)).imp ((φ.and ψ).boxright θ) := by rfl
@[simp] theorem subst_axiomRM (σ : PropVar → Fm) (φ ψ θ : Fm) :
    (axiomRM φ ψ θ).subst σ = axiomRM (φ.subst σ) (ψ.subst σ) (θ.subst σ) := by rfl

/-- Aristotle's thesis schema `¬(¬φ ⊞ φ)`. -/
def axiomAristotle (φ : Fm) : Fm := (φ.neg.boxright φ).neg

theorem axiomAristotle_def (φ : Fm) : axiomAristotle φ = (φ.neg.boxright φ).neg := by rfl
@[simp] theorem subst_axiomAristotle (σ : PropVar → Fm) (φ : Fm) :
    (axiomAristotle φ).subst σ = axiomAristotle (φ.subst σ) := by rfl

/-- Closure under replacement of provably equivalent antecedents (`RCEA`). -/
def ClosedRCEA (L : Set Fm) : Prop :=
  ∀ {φ ψ : Fm} (θ : Fm), φ.iff ψ ∈ L → (φ.boxright θ).iff (ψ.boxright θ) ∈ L

theorem closedRCEA_def (L : Set Fm) :
    ClosedRCEA L =
      ∀ {φ ψ : Fm} (θ : Fm), φ.iff ψ ∈ L → (φ.boxright θ).iff (ψ.boxright θ) ∈ L := by rfl
theorem closedRCEA_iff {L : Set Fm} :
    ClosedRCEA L ↔
      ∀ {φ ψ : Fm} (θ : Fm), φ.iff ψ ∈ L → (φ.boxright θ).iff (ψ.boxright θ) ∈ L := Iff.rfl

/-- Closure under replacement of provably equivalent consequents (`RCEC`). -/
def ClosedRCEC (L : Set Fm) : Prop :=
  ∀ {φ ψ : Fm} (θ : Fm), φ.iff ψ ∈ L → (θ.boxright φ).iff (θ.boxright ψ) ∈ L

theorem closedRCEC_def (L : Set Fm) :
    ClosedRCEC L =
      ∀ {φ ψ : Fm} (θ : Fm), φ.iff ψ ∈ L → (θ.boxright φ).iff (θ.boxright ψ) ∈ L := by rfl
theorem closedRCEC_iff {L : Set Fm} :
    ClosedRCEC L ↔
      ∀ {φ ψ : Fm} (θ : Fm), φ.iff ψ ∈ L → (θ.boxright φ).iff (θ.boxright ψ) ∈ L := Iff.rfl

/-- A conditional logic is semiregular if it contains `CM` and `CC` and is closed under `RCEC`. -/
def IsSemiregular (L : Set Fm) : Prop :=
  IsCondLogic L ∧ (∀ φ ψ θ, axiomCM φ ψ θ ∈ L) ∧ (∀ φ ψ θ, axiomCC φ ψ θ ∈ L) ∧ ClosedRCEC L

theorem isSemiregular_def (L : Set Fm) :
    IsSemiregular L =
      (IsCondLogic L ∧ (∀ φ ψ θ, axiomCM φ ψ θ ∈ L) ∧
        (∀ φ ψ θ, axiomCC φ ψ θ ∈ L) ∧ ClosedRCEC L) := by rfl
theorem isSemiregular_iff {L : Set Fm} :
    IsSemiregular L ↔
      IsCondLogic L ∧ (∀ φ ψ θ, axiomCM φ ψ θ ∈ L) ∧
        (∀ φ ψ θ, axiomCC φ ψ θ ∈ L) ∧ ClosedRCEC L := Iff.rfl
theorem IsSemiregular.isCondLogic {L : Set Fm} (hL : IsSemiregular L) : IsCondLogic L := hL.1
theorem IsSemiregular.cm {L : Set Fm} (hL : IsSemiregular L) (φ ψ θ : Fm) :
    axiomCM φ ψ θ ∈ L := hL.2.1 φ ψ θ
theorem IsSemiregular.cc {L : Set Fm} (hL : IsSemiregular L) (φ ψ θ : Fm) :
    axiomCC φ ψ θ ∈ L := hL.2.2.1 φ ψ θ
theorem IsSemiregular.rcec {L : Set Fm} (hL : IsSemiregular L) {φ ψ : Fm} (θ : Fm)
    (h : φ.iff ψ ∈ L) : (θ.boxright φ).iff (θ.boxright ψ) ∈ L :=
  let hc : ClosedRCEC L := hL.2.2.2
  @hc φ ψ θ h

/-- Monotonicity of the consequent in any semiregular conditional logic (`RCM`):
if `⊢_L φ → ψ`, then `⊢_L (θ ⊞ φ) → (θ ⊞ ψ)`. -/
theorem IsSemiregular.boxright_imp_of_imp {L : Set Fm} (hL : IsSemiregular L)
    {φ ψ θ : Fm} (h : φ.imp ψ ∈ L) : (θ.boxright φ).imp (θ.boxright ψ) ∈ L := by
  have hiff : φ.iff (φ.and ψ) ∈ L := by
    refine hL.isCondLogic.mem_of_tautology_imp₁ (fun v c ↦ ?_) h
    simp only [CondFormula.boolEval_imp, CondFormula.boolEval_iff, CondFormula.boolEval_and]
    cases φ.boolEval v c <;> cases ψ.boolEval v c <;> rfl
  have hrcec := hL.rcec (φ := φ) (ψ := φ.and ψ) θ hiff
  refine hL.isCondLogic.mem_of_tautology_imp₂ (fun v c ↦ ?_) hrcec (hL.cm θ φ ψ)
  simp only [axiomCM_def, CondFormula.boolEval_imp, CondFormula.boolEval_iff,
    CondFormula.boolEval_and]
  cases (θ.boxright φ).boolEval v c <;>
    cases (θ.boxright (φ.and ψ)).boolEval v c <;>
    cases (θ.boxright ψ).boolEval v c <;> rfl

/-- In any semiregular conditional logic, `(θ ⊞ ⊥) → (θ ⊞ ⊤)` is a theorem. -/
theorem IsSemiregular.boxright_bot_imp_boxright_top {L : Set Fm} (hL : IsSemiregular L)
    (θ : Fm) : (θ.boxright .bot).imp (θ.boxright .top) ∈ L :=
  hL.boxright_imp_of_imp (hL.isCondLogic.bot_imp .top)

/-- A conditional logic is regular if it is semiregular and closed under `RCEA`. -/
def IsRegular (L : Set Fm) : Prop := IsSemiregular L ∧ ClosedRCEA L

theorem isRegular_def (L : Set Fm) : IsRegular L = (IsSemiregular L ∧ ClosedRCEA L) := by rfl
theorem isRegular_iff {L : Set Fm} : IsRegular L ↔ IsSemiregular L ∧ ClosedRCEA L := Iff.rfl
theorem IsRegular.isSemiregular {L : Set Fm} (hL : IsRegular L) : IsSemiregular L := hL.1
theorem IsRegular.isCondLogic {L : Set Fm} (hL : IsRegular L) : IsCondLogic L :=
  hL.isSemiregular.isCondLogic
theorem IsRegular.rcea {L : Set Fm} (hL : IsRegular L) {φ ψ : Fm} (θ : Fm)
    (h : φ.iff ψ ∈ L) : (φ.boxright θ).iff (ψ.boxright θ) ∈ L :=
  let hc : ClosedRCEA L := hL.2
  @hc φ ψ θ h

/-- A conditional logic is seminormal if it is semiregular and contains `axiomCN`. -/
def IsSeminormal (L : Set Fm) : Prop := IsSemiregular L ∧ ∀ φ, axiomCN φ ∈ L

theorem isSeminormal_def (L : Set Fm) :
    IsSeminormal L = (IsSemiregular L ∧ ∀ φ, axiomCN φ ∈ L) := by rfl
theorem isSeminormal_iff {L : Set Fm} :
    IsSeminormal L ↔ IsSemiregular L ∧ ∀ φ, axiomCN φ ∈ L := Iff.rfl
theorem IsSeminormal.isSemiregular {L : Set Fm} (hL : IsSeminormal L) : IsSemiregular L := hL.1
theorem IsSeminormal.isCondLogic {L : Set Fm} (hL : IsSeminormal L) : IsCondLogic L :=
  hL.isSemiregular.isCondLogic
theorem IsSeminormal.cn {L : Set Fm} (hL : IsSeminormal L) (φ : Fm) : axiomCN φ ∈ L := hL.2 φ

/-- A conditional logic is normal if it is regular and contains `axiomCN`. -/
def IsNormal (L : Set Fm) : Prop := IsRegular L ∧ ∀ φ, axiomCN φ ∈ L

theorem isNormal_def (L : Set Fm) : IsNormal L = (IsRegular L ∧ ∀ φ, axiomCN φ ∈ L) := by rfl
theorem isNormal_iff {L : Set Fm} : IsNormal L ↔ IsRegular L ∧ ∀ φ, axiomCN φ ∈ L := Iff.rfl
theorem IsNormal.isRegular {L : Set Fm} (hL : IsNormal L) : IsRegular L := hL.1
theorem IsNormal.isSeminormal {L : Set Fm} (hL : IsNormal L) : IsSeminormal L :=
  ⟨hL.1.isSemiregular, hL.2⟩
theorem IsNormal.isSemiregular {L : Set Fm} (hL : IsNormal L) : IsSemiregular L :=
  hL.1.isSemiregular
theorem IsNormal.isCondLogic {L : Set Fm} (hL : IsNormal L) : IsCondLogic L := hL.1.isCondLogic
theorem IsNormal.cn {L : Set Fm} (hL : IsNormal L) (φ : Fm) : axiomCN φ ∈ L := hL.2 φ

/-- A conditional logic is variably strict if it is normal and contains `ID`, `MOD`, `SE`, `SI`,
and `RM`. -/
def IsVariablyStrict (L : Set Fm) : Prop :=
  IsNormal L ∧ (∀ φ, axiomID φ ∈ L) ∧ (∀ φ ψ, axiomMOD φ ψ ∈ L) ∧
    (∀ φ ψ θ, axiomSE φ ψ θ ∈ L) ∧ (∀ φ ψ θ, axiomSI φ ψ θ ∈ L) ∧
    (∀ φ ψ θ, axiomRM φ ψ θ ∈ L)

theorem isVariablyStrict_def (L : Set Fm) :
    IsVariablyStrict L =
      (IsNormal L ∧ (∀ φ, axiomID φ ∈ L) ∧ (∀ φ ψ, axiomMOD φ ψ ∈ L) ∧
        (∀ φ ψ θ, axiomSE φ ψ θ ∈ L) ∧ (∀ φ ψ θ, axiomSI φ ψ θ ∈ L) ∧
        (∀ φ ψ θ, axiomRM φ ψ θ ∈ L)) := by rfl
theorem isVariablyStrict_iff {L : Set Fm} :
    IsVariablyStrict L ↔
      IsNormal L ∧ (∀ φ, axiomID φ ∈ L) ∧ (∀ φ ψ, axiomMOD φ ψ ∈ L) ∧
        (∀ φ ψ θ, axiomSE φ ψ θ ∈ L) ∧ (∀ φ ψ θ, axiomSI φ ψ θ ∈ L) ∧
        (∀ φ ψ θ, axiomRM φ ψ θ ∈ L) := Iff.rfl
theorem IsVariablyStrict.isNormal {L : Set Fm} (hL : IsVariablyStrict L) : IsNormal L := hL.1

/-- A conditional logic is connexive if it contains Aristotle's thesis `¬(¬φ ⊞ φ)`. -/
def IsConnexive (L : Set Fm) : Prop := IsCondLogic L ∧ ∀ φ, axiomAristotle φ ∈ L

theorem isConnexive_def (L : Set Fm) :
    IsConnexive L = (IsCondLogic L ∧ ∀ φ, axiomAristotle φ ∈ L) := by rfl
theorem isConnexive_iff {L : Set Fm} :
    IsConnexive L ↔ IsCondLogic L ∧ ∀ φ, axiomAristotle φ ∈ L := Iff.rfl
theorem IsConnexive.isCondLogic {L : Set Fm} (hL : IsConnexive L) : IsCondLogic L := hL.1
theorem IsConnexive.aristotle {L : Set Fm} (hL : IsConnexive L) (φ : Fm) :
    axiomAristotle φ ∈ L := hL.2 φ

/-! ### Closure operators, join operators, and minimal logics -/

/-- Smallest conditional logic containing `S`. -/
def condClosure (S : Set Fm) : Set Fm := ⋂₀ {L : Set Fm | IsCondLogic L ∧ S ⊆ L}

theorem condClosure_def (S : Set Fm) :
    condClosure S = ⋂₀ {L : Set Fm | IsCondLogic L ∧ S ⊆ L} := by rfl

/-- `condClosure S` is the smallest conditional logic containing `S`. -/
theorem isCondLogic_condClosure (S : Set Fm) : IsCondLogic (condClosure S) :=
  ⟨fun _ hφ ↦ Set.mem_sInter.mpr fun _ ⟨hL, _⟩ ↦ hL.tautology hφ,
   fun hφ himp ↦ Set.mem_sInter.mpr fun L hL ↦
     hL.1.mp (Set.mem_sInter.mp hφ L hL) (Set.mem_sInter.mp himp L hL),
   fun σ hφ ↦ Set.mem_sInter.mpr fun L hL ↦ hL.1.subst σ (Set.mem_sInter.mp hφ L hL)⟩

theorem subset_condClosure (S : Set Fm) : S ⊆ condClosure S :=
  fun _ hφ ↦ Set.mem_sInter.mpr fun _ hL ↦ hL.2 hφ
theorem condClosure_minimal {S L : Set Fm} (hL : IsCondLogic L) (hSL : S ⊆ L) :
    condClosure S ⊆ L := fun _ hφ ↦ Set.mem_sInter.mp hφ L ⟨hL, hSL⟩
theorem condClosure_mono {S T : Set Fm} (hST : S ⊆ T) : condClosure S ⊆ condClosure T :=
  condClosure_minimal (isCondLogic_condClosure T) (hST.trans (subset_condClosure T))
@[simp] theorem condClosure_eq_self {L : Set Fm} (hL : IsCondLogic L) : condClosure L = L :=
  Set.Subset.antisymm (condClosure_minimal hL Set.Subset.rfl) (subset_condClosure L)

/-- Inductive characterization of `condClosure S`. -/
inductive CondGen (S : Set Fm) : Fm → Prop
  | mem {φ : Fm} : φ ∈ S → CondGen S φ
  | tautology {φ : Fm} : φ.IsTautology → CondGen S φ
  | mp {φ ψ : Fm} : CondGen S φ → CondGen S (φ.imp ψ) → CondGen S ψ
  | subst {φ : Fm} (σ : PropVar → Fm) : CondGen S φ → CondGen S (φ.subst σ)

/-- Membership in `condClosure S` coincides with `CondGen S`. -/
theorem mem_condClosure_iff_condGen {S : Set Fm} {φ : Fm} :
    φ ∈ condClosure S ↔ CondGen S φ := by
  constructor
  · intro hφ
    have hGen : IsCondLogic {ψ | CondGen S ψ} :=
      ⟨fun _ ↦ CondGen.tautology, fun h₁ h₂ ↦ CondGen.mp h₁ h₂, fun σ h ↦ CondGen.subst σ h⟩
    exact condClosure_minimal hGen (fun _ ↦ CondGen.mem) hφ
  · intro h
    induction h with
    | mem h => exact subset_condClosure S h
    | tautology h => exact (isCondLogic_condClosure S).tautology h
    | mp _ _ ih₁ ih₂ => exact (isCondLogic_condClosure S).mp ih₁ ih₂
    | subst σ _ ih => exact (isCondLogic_condClosure S).subst σ ih

/-- Induction principle for `condClosure S`. -/
theorem condClosure_ind {S : Set Fm} {P : Fm → Prop}
    (hmem : ∀ φ ∈ S, P φ) (htaut : ∀ φ : Fm, φ.IsTautology → P φ)
    (hmp : ∀ {φ ψ : Fm}, P φ → P (φ.imp ψ) → P ψ)
    (hsubst : ∀ {φ : Fm} (σ : PropVar → Fm), P φ → P (φ.subst σ))
    {φ : Fm} (hφ : φ ∈ condClosure S) : P φ :=
  condClosure_minimal ⟨htaut, hmp, hsubst⟩ hmem hφ

/-- Induction principle for `condClosure S` with substitution pushed down to generators in `S`. -/
theorem condClosure_ind_subst {S : Set Fm} {P : Fm → Prop}
    (hmem : ∀ ψ ∈ S, ∀ σ : PropVar → Fm, P (ψ.subst σ))
    (htaut : ∀ φ : Fm, φ.IsTautology → P φ)
    (hmp : ∀ {φ ψ : Fm}, P φ → P (φ.imp ψ) → P ψ)
    {φ : Fm} (hφ : φ ∈ condClosure S) : P φ := by
  let M : Set Fm := {ψ : Fm | ∀ σ : PropVar → Fm, P (ψ.subst σ)}
  have hM : IsCondLogic M :=
    ⟨fun ψ hψ σ ↦ htaut _ (hψ.subst σ),
      fun hα hαβ σ ↦ hmp (hα σ) (hαβ σ),
      fun τ hα σ ↦ by
        have hcomp := hα (fun p ↦ (τ p).subst σ)
        rwa [← CondFormula.subst_comp] at hcomp⟩
  have hvar := condClosure_minimal hM (fun ψ hψ σ ↦ hmem ψ hψ σ) hφ CondFormula.var
  rwa [CondFormula.subst_id] at hvar

/-- Join `L + X` in the lattice of conditional logics: `condClosure (L ∪ X)`. -/
def extJoin (L X : Set Fm) : Set Fm := condClosure (L ∪ X)

theorem extJoin_def (L X : Set Fm) : extJoin L X = condClosure (L ∪ X) := by rfl
theorem isCondLogic_extJoin (L X : Set Fm) : IsCondLogic (extJoin L X) :=
  isCondLogic_condClosure (L ∪ X)
theorem subset_extJoin_left (L X : Set Fm) : L ⊆ extJoin L X :=
  Set.subset_union_left.trans (subset_condClosure (L ∪ X))
theorem subset_extJoin_right (L X : Set Fm) : X ⊆ extJoin L X :=
  Set.subset_union_right.trans (subset_condClosure (L ∪ X))
theorem extJoin_minimal {L X K : Set Fm} (hK : IsCondLogic K) (hLK : L ⊆ K) (hXK : X ⊆ K) :
    extJoin L X ⊆ K := condClosure_minimal hK (Set.union_subset hLK hXK)

/-- When `X ⊆ fmBot` consists of closed formulas, membership in `L + X` coincides with
`L`-derivability from `X`. -/
theorem mem_extJoin_iff_derives_of_closed {L X : Set Fm} (hL : IsCondLogic L)
    (hX : X ⊆ fmBot) {φ : Fm} : φ ∈ extJoin L X ↔ Derives L X φ := by
  constructor
  · refine condClosure_ind_subst ?_ (fun _ hψ ↦ derives_of_mem_logic hL (hL.tautology hψ))
      (fun hα hαβ ↦ hα.mp hL hαβ)
    rintro ψ (hψL | hψX) σ
    · exact derives_of_mem_logic hL (hL.subst σ hψL)
    · rw [CondFormula.subst_eq_self_of_isClosed (hX hψX)]
      exact derives_of_mem hL hψX
  · rintro ⟨l, hl, himp⟩
    have hK := isCondLogic_extJoin L X
    exact hK.mp (hK.conjList_mem (fun γ hγ ↦ subset_extJoin_right L X (hl γ hγ)))
      (subset_extJoin_left L X himp)

/-- Consistency of `L + X` coincides with `L`-consistency of `X` whenever `X ⊆ fmBot`. -/
theorem isConsistentLogic_extJoin_iff_isConsistentSet_of_closed {L X : Set Fm}
    (hL : IsCondLogic L) (hX : X ⊆ fmBot) :
    IsConsistentLogic (extJoin L X) ↔ IsConsistentSet L X := by
  simp [mem_extJoin_iff_derives_of_closed hL hX]

/-- For a closed formula `ψ`, `φ ∈ L + {ψ}` iff `(ψ → φ) ∈ L`. -/
theorem mem_extJoin_singleton_iff_imp_mem_of_isClosed {L : Set Fm} (hL : IsCondLogic L)
    {ψ φ : Fm} (hψ : ψ.IsClosed) : φ ∈ extJoin L {ψ} ↔ ψ.imp φ ∈ L := by
  have hsub : ({ψ} : Set Fm) ⊆ fmBot := fun γ hγ ↦ (Set.mem_singleton_iff.mp hγ) ▸ hψ
  have hsing : ({ψ} : Set Fm) = insert ψ ∅ := by ext; simp
  rw [mem_extJoin_iff_derives_of_closed hL hsub, hsing,
    derives_insert_iff hL, derives_empty_iff hL]

/-- Smallest semiregular conditional logic containing `S`. -/
def semiregClosure (S : Set Fm) : Set Fm := ⋂₀ {L : Set Fm | IsSemiregular L ∧ S ⊆ L}

theorem semiregClosure_def (S : Set Fm) :
    semiregClosure S = ⋂₀ {L : Set Fm | IsSemiregular L ∧ S ⊆ L} := by rfl

/-- `semiregClosure S` is the smallest semiregular conditional logic containing `S`. -/
theorem isSemiregular_semiregClosure (S : Set Fm) : IsSemiregular (semiregClosure S) :=
  ⟨⟨fun _ hφ ↦ Set.mem_sInter.mpr fun _ ⟨hL, _⟩ ↦ hL.isCondLogic.tautology hφ,
    fun hφ himp ↦ Set.mem_sInter.mpr fun L ⟨hL, hSL⟩ ↦
      hL.isCondLogic.mp (Set.mem_sInter.mp hφ L ⟨hL, hSL⟩)
        (Set.mem_sInter.mp himp L ⟨hL, hSL⟩),
    fun σ hφ ↦ Set.mem_sInter.mpr fun L ⟨hL, hSL⟩ ↦
      hL.isCondLogic.subst σ (Set.mem_sInter.mp hφ L ⟨hL, hSL⟩)⟩,
    fun φ ψ θ ↦ Set.mem_sInter.mpr fun _ ⟨hL, _⟩ ↦ hL.cm φ ψ θ,
    fun φ ψ θ ↦ Set.mem_sInter.mpr fun _ ⟨hL, _⟩ ↦ hL.cc φ ψ θ,
    fun θ hiff ↦ Set.mem_sInter.mpr fun L ⟨hL, hSL⟩ ↦
      hL.rcec θ (Set.mem_sInter.mp hiff L ⟨hL, hSL⟩)⟩

theorem isCondLogic_semiregClosure (S : Set Fm) : IsCondLogic (semiregClosure S) :=
  (isSemiregular_semiregClosure S).isCondLogic
theorem subset_semiregClosure (S : Set Fm) : S ⊆ semiregClosure S :=
  fun _ hφ ↦ Set.mem_sInter.mpr fun _ hL ↦ hL.2 hφ
theorem semiregClosure_minimal {S L : Set Fm} (hL : IsSemiregular L) (hSL : S ⊆ L) :
    semiregClosure S ⊆ L := fun _ hφ ↦ Set.mem_sInter.mp hφ L ⟨hL, hSL⟩
theorem semiregClosure_mono {S T : Set Fm} (hST : S ⊆ T) :
    semiregClosure S ⊆ semiregClosure T :=
  semiregClosure_minimal (isSemiregular_semiregClosure T) (hST.trans (subset_semiregClosure T))
@[simp] theorem semiregClosure_eq_self {L : Set Fm} (hL : IsSemiregular L) :
    semiregClosure L = L :=
  Set.Subset.antisymm (semiregClosure_minimal hL Set.Subset.rfl) (subset_semiregClosure L)

/-- Inductive characterization of `semiregClosure S`. -/
inductive SemiregGen (S : Set Fm) : Fm → Prop
  | mem {φ : Fm} : φ ∈ S → SemiregGen S φ
  | tautology {φ : Fm} : φ.IsTautology → SemiregGen S φ
  | cm (φ ψ θ : Fm) : SemiregGen S (axiomCM φ ψ θ)
  | cc (φ ψ θ : Fm) : SemiregGen S (axiomCC φ ψ θ)
  | mp {φ ψ : Fm} : SemiregGen S φ → SemiregGen S (φ.imp ψ) → SemiregGen S ψ
  | subst {φ : Fm} (σ : PropVar → Fm) : SemiregGen S φ → SemiregGen S (φ.subst σ)
  | rcec {φ ψ : Fm} (θ : Fm) :
      SemiregGen S (φ.iff ψ) → SemiregGen S ((θ.boxright φ).iff (θ.boxright ψ))

/-- Membership in `semiregClosure S` coincides with `SemiregGen S`. -/
theorem mem_semiregClosure_iff_semiregGen {S : Set Fm} {φ : Fm} :
    φ ∈ semiregClosure S ↔ SemiregGen S φ := by
  constructor
  · intro hφ
    have hGen : IsSemiregular {ψ | SemiregGen S ψ} :=
      ⟨⟨fun _ ↦ SemiregGen.tautology, fun h₁ h₂ ↦ SemiregGen.mp h₁ h₂,
        fun σ h ↦ SemiregGen.subst σ h⟩,
        SemiregGen.cm, SemiregGen.cc, fun θ h ↦ SemiregGen.rcec θ h⟩
    exact semiregClosure_minimal hGen (fun _ ↦ SemiregGen.mem) hφ
  · intro h
    induction h with
    | mem h => exact subset_semiregClosure S h
    | tautology h => exact (isSemiregular_semiregClosure S).isCondLogic.tautology h
    | cm φ ψ θ => exact (isSemiregular_semiregClosure S).cm φ ψ θ
    | cc φ ψ θ => exact (isSemiregular_semiregClosure S).cc φ ψ θ
    | mp _ _ ih₁ ih₂ => exact (isSemiregular_semiregClosure S).isCondLogic.mp ih₁ ih₂
    | subst σ _ ih => exact (isSemiregular_semiregClosure S).isCondLogic.subst σ ih
    | rcec θ _ ih => exact (isSemiregular_semiregClosure S).rcec θ ih

/-- Induction principle for `semiregClosure S`. -/
theorem semiregClosure_ind {S : Set Fm} {P : Fm → Prop}
    (hmem : ∀ φ ∈ S, P φ) (htaut : ∀ φ : Fm, φ.IsTautology → P φ)
    (hcm : ∀ φ ψ θ : Fm, P (axiomCM φ ψ θ)) (hcc : ∀ φ ψ θ : Fm, P (axiomCC φ ψ θ))
    (hmp : ∀ {φ ψ : Fm}, P φ → P (φ.imp ψ) → P ψ)
    (hsubst : ∀ {φ : Fm} (σ : PropVar → Fm), P φ → P (φ.subst σ))
    (hrcec : ∀ {φ ψ : Fm} (θ : Fm), P (φ.iff ψ) → P ((θ.boxright φ).iff (θ.boxright ψ)))
    {φ : Fm} (hφ : φ ∈ semiregClosure S) : P φ :=
  semiregClosure_minimal ⟨⟨htaut, hmp, hsubst⟩, hcm, hcc, hrcec⟩ hmem hφ

/-- Induction principle for `semiregClosure S` with uniform substitution pushed down to
generators in `S`. -/
theorem semiregClosure_ind_subst {S : Set Fm} {P : Fm → Prop}
    (hmem : ∀ ψ ∈ S, ∀ σ : PropVar → Fm, P (ψ.subst σ))
    (htaut : ∀ φ : Fm, φ.IsTautology → P φ)
    (hcm : ∀ φ ψ θ : Fm, P (axiomCM φ ψ θ)) (hcc : ∀ φ ψ θ : Fm, P (axiomCC φ ψ θ))
    (hmp : ∀ {φ ψ : Fm}, P φ → P (φ.imp ψ) → P ψ)
    (hrcec : ∀ {φ ψ : Fm} (θ : Fm), P (φ.iff ψ) → P ((θ.boxright φ).iff (θ.boxright ψ)))
    {φ : Fm} (hφ : φ ∈ semiregClosure S) : P φ := by
  let M : Set Fm := {ψ : Fm | ∀ σ : PropVar → Fm, P (ψ.subst σ)}
  have hM : IsSemiregular M :=
    ⟨⟨fun ψ hψ σ ↦ htaut _ (hψ.subst σ),
      fun hα hαβ σ ↦ hmp (hα σ) (hαβ σ),
      fun τ hα σ ↦ by
        have hcomp := hα (fun p ↦ (τ p).subst σ)
        rwa [← CondFormula.subst_comp] at hcomp⟩,
      fun α β γ σ ↦ hcm (α.subst σ) (β.subst σ) (γ.subst σ),
      fun α β γ σ ↦ hcc (α.subst σ) (β.subst σ) (γ.subst σ),
      fun θ hiff σ ↦ hrcec (θ.subst σ) (hiff σ)⟩
  have hvar := semiregClosure_minimal hM (fun ψ hψ σ ↦ hmem ψ hψ σ) hφ CondFormula.var
  rwa [CondFormula.subst_id] at hvar

/-- Join `L ⊞ X` in the lattice of semiregular (or seminormal) conditional logics. -/
def semiregJoin (L X : Set Fm) : Set Fm := semiregClosure (L ∪ X)

theorem semiregJoin_def (L X : Set Fm) : semiregJoin L X = semiregClosure (L ∪ X) := by rfl
theorem isSemiregular_semiregJoin (L X : Set Fm) : IsSemiregular (semiregJoin L X) :=
  isSemiregular_semiregClosure (L ∪ X)
theorem subset_semiregJoin_left (L X : Set Fm) : L ⊆ semiregJoin L X :=
  Set.subset_union_left.trans (subset_semiregClosure (L ∪ X))
theorem subset_semiregJoin_right (L X : Set Fm) : X ⊆ semiregJoin L X :=
  Set.subset_union_right.trans (subset_semiregClosure (L ∪ X))
theorem semiregJoin_minimal {L X K : Set Fm} (hK : IsSemiregular K) (hLK : L ⊆ K)
    (hXK : X ⊆ K) : semiregJoin L X ⊆ K := semiregClosure_minimal hK (Set.union_subset hLK hXK)

/-- If `L` is seminormal, then `semiregJoin L X` (`L ⊞ X`) is seminormal. -/
theorem isSeminormal_semiregJoin {L : Set Fm} (hL : IsSeminormal L) (X : Set Fm) :
    IsSeminormal (semiregJoin L X) :=
  ⟨isSemiregular_semiregJoin L X, fun φ ↦ subset_semiregJoin_left L X (hL.cn φ)⟩

/-- Smallest regular conditional logic containing `S`. -/
def regClosure (S : Set Fm) : Set Fm := ⋂₀ {L : Set Fm | IsRegular L ∧ S ⊆ L}

theorem regClosure_def (S : Set Fm) :
    regClosure S = ⋂₀ {L : Set Fm | IsRegular L ∧ S ⊆ L} := by rfl

/-- `regClosure S` is the smallest regular conditional logic containing `S`. -/
theorem isRegular_regClosure (S : Set Fm) : IsRegular (regClosure S) :=
  ⟨⟨⟨fun _ hφ ↦ Set.mem_sInter.mpr fun _ ⟨hL, _⟩ ↦ hL.isCondLogic.tautology hφ,
    fun hφ himp ↦ Set.mem_sInter.mpr fun L ⟨hL, hSL⟩ ↦
      hL.isCondLogic.mp (Set.mem_sInter.mp hφ L ⟨hL, hSL⟩)
        (Set.mem_sInter.mp himp L ⟨hL, hSL⟩),
    fun σ hφ ↦ Set.mem_sInter.mpr fun L ⟨hL, hSL⟩ ↦
      hL.isCondLogic.subst σ (Set.mem_sInter.mp hφ L ⟨hL, hSL⟩)⟩,
    fun φ ψ θ ↦ Set.mem_sInter.mpr fun _ ⟨hL, _⟩ ↦ hL.isSemiregular.cm φ ψ θ,
    fun φ ψ θ ↦ Set.mem_sInter.mpr fun _ ⟨hL, _⟩ ↦ hL.isSemiregular.cc φ ψ θ,
    fun θ hiff ↦ Set.mem_sInter.mpr fun L ⟨hL, hSL⟩ ↦
      hL.isSemiregular.rcec θ (Set.mem_sInter.mp hiff L ⟨hL, hSL⟩)⟩,
    fun θ hiff ↦ Set.mem_sInter.mpr fun L ⟨hL, hSL⟩ ↦
      hL.rcea θ (Set.mem_sInter.mp hiff L ⟨hL, hSL⟩)⟩

theorem isSemiregular_regClosure (S : Set Fm) : IsSemiregular (regClosure S) :=
  (isRegular_regClosure S).isSemiregular
theorem isCondLogic_regClosure (S : Set Fm) : IsCondLogic (regClosure S) :=
  (isRegular_regClosure S).isCondLogic
theorem subset_regClosure (S : Set Fm) : S ⊆ regClosure S :=
  fun _ hφ ↦ Set.mem_sInter.mpr fun _ hL ↦ hL.2 hφ
theorem regClosure_minimal {S L : Set Fm} (hL : IsRegular L) (hSL : S ⊆ L) :
    regClosure S ⊆ L := fun _ hφ ↦ Set.mem_sInter.mp hφ L ⟨hL, hSL⟩
theorem regClosure_mono {S T : Set Fm} (hST : S ⊆ T) : regClosure S ⊆ regClosure T :=
  regClosure_minimal (isRegular_regClosure T) (hST.trans (subset_regClosure T))
@[simp] theorem regClosure_eq_self {L : Set Fm} (hL : IsRegular L) : regClosure L = L :=
  Set.Subset.antisymm (regClosure_minimal hL Set.Subset.rfl) (subset_regClosure L)

/-- Inductive characterization of `regClosure S`. -/
inductive RegGen (S : Set Fm) : Fm → Prop
  | mem {φ : Fm} : φ ∈ S → RegGen S φ
  | tautology {φ : Fm} : φ.IsTautology → RegGen S φ
  | cm (φ ψ θ : Fm) : RegGen S (axiomCM φ ψ θ)
  | cc (φ ψ θ : Fm) : RegGen S (axiomCC φ ψ θ)
  | mp {φ ψ : Fm} : RegGen S φ → RegGen S (φ.imp ψ) → RegGen S ψ
  | subst {φ : Fm} (σ : PropVar → Fm) : RegGen S φ → RegGen S (φ.subst σ)
  | rcec {φ ψ : Fm} (θ : Fm) :
      RegGen S (φ.iff ψ) → RegGen S ((θ.boxright φ).iff (θ.boxright ψ))
  | rcea {φ ψ : Fm} (θ : Fm) :
      RegGen S (φ.iff ψ) → RegGen S ((φ.boxright θ).iff (ψ.boxright θ))

/-- Membership in `regClosure S` coincides with `RegGen S`. -/
theorem mem_regClosure_iff_regGen {S : Set Fm} {φ : Fm} :
    φ ∈ regClosure S ↔ RegGen S φ := by
  constructor
  · intro hφ
    have hGen : IsRegular {ψ | RegGen S ψ} :=
      ⟨⟨⟨fun _ ↦ RegGen.tautology, fun h₁ h₂ ↦ RegGen.mp h₁ h₂,
        fun σ h ↦ RegGen.subst σ h⟩,
        RegGen.cm, RegGen.cc, fun θ h ↦ RegGen.rcec θ h⟩,
        fun θ h ↦ RegGen.rcea θ h⟩
    exact regClosure_minimal hGen (fun _ ↦ RegGen.mem) hφ
  · intro h
    induction h with
    | mem h => exact subset_regClosure S h
    | tautology h => exact (isRegular_regClosure S).isCondLogic.tautology h
    | cm φ ψ θ => exact (isRegular_regClosure S).isSemiregular.cm φ ψ θ
    | cc φ ψ θ => exact (isRegular_regClosure S).isSemiregular.cc φ ψ θ
    | mp _ _ ih₁ ih₂ => exact (isRegular_regClosure S).isCondLogic.mp ih₁ ih₂
    | subst σ _ ih => exact (isRegular_regClosure S).isCondLogic.subst σ ih
    | rcec θ _ ih => exact (isRegular_regClosure S).isSemiregular.rcec θ ih
    | rcea θ _ ih => exact (isRegular_regClosure S).rcea θ ih

/-- Induction principle for `regClosure S`. -/
theorem regClosure_ind {S : Set Fm} {P : Fm → Prop}
    (hmem : ∀ φ ∈ S, P φ) (htaut : ∀ φ : Fm, φ.IsTautology → P φ)
    (hcm : ∀ φ ψ θ : Fm, P (axiomCM φ ψ θ)) (hcc : ∀ φ ψ θ : Fm, P (axiomCC φ ψ θ))
    (hmp : ∀ {φ ψ : Fm}, P φ → P (φ.imp ψ) → P ψ)
    (hsubst : ∀ {φ : Fm} (σ : PropVar → Fm), P φ → P (φ.subst σ))
    (hrcec : ∀ {φ ψ : Fm} (θ : Fm), P (φ.iff ψ) → P ((θ.boxright φ).iff (θ.boxright ψ)))
    (hrcea : ∀ {φ ψ : Fm} (θ : Fm), P (φ.iff ψ) → P ((φ.boxright θ).iff (ψ.boxright θ)))
    {φ : Fm} (hφ : φ ∈ regClosure S) : P φ :=
  regClosure_minimal ⟨⟨⟨htaut, hmp, hsubst⟩, hcm, hcc, hrcec⟩, hrcea⟩ hmem hφ

/-- Induction principle for `regClosure S` with uniform substitution pushed down to generators
in `S`. -/
theorem regClosure_ind_subst {S : Set Fm} {P : Fm → Prop}
    (hmem : ∀ ψ ∈ S, ∀ σ : PropVar → Fm, P (ψ.subst σ))
    (htaut : ∀ φ : Fm, φ.IsTautology → P φ)
    (hcm : ∀ φ ψ θ : Fm, P (axiomCM φ ψ θ)) (hcc : ∀ φ ψ θ : Fm, P (axiomCC φ ψ θ))
    (hmp : ∀ {φ ψ : Fm}, P φ → P (φ.imp ψ) → P ψ)
    (hrcec : ∀ {φ ψ : Fm} (θ : Fm), P (φ.iff ψ) → P ((θ.boxright φ).iff (θ.boxright ψ)))
    (hrcea : ∀ {φ ψ : Fm} (θ : Fm), P (φ.iff ψ) → P ((φ.boxright θ).iff (ψ.boxright θ)))
    {φ : Fm} (hφ : φ ∈ regClosure S) : P φ := by
  let M : Set Fm := {ψ : Fm | ∀ σ : PropVar → Fm, P (ψ.subst σ)}
  have hM : IsRegular M :=
    ⟨⟨⟨fun ψ hψ σ ↦ htaut _ (hψ.subst σ),
      fun hα hαβ σ ↦ hmp (hα σ) (hαβ σ),
      fun τ hα σ ↦ by
        have hcomp := hα (fun p ↦ (τ p).subst σ)
        rwa [← CondFormula.subst_comp] at hcomp⟩,
      fun α β γ σ ↦ hcm (α.subst σ) (β.subst σ) (γ.subst σ),
      fun α β γ σ ↦ hcc (α.subst σ) (β.subst σ) (γ.subst σ),
      fun θ hiff σ ↦ hrcec (θ.subst σ) (hiff σ)⟩,
      fun θ hiff σ ↦ hrcea (θ.subst σ) (hiff σ)⟩
  have hvar := regClosure_minimal hM (fun ψ hψ σ ↦ hmem ψ hψ σ) hφ CondFormula.var
  rwa [CondFormula.subst_id] at hvar

/-- Join `L ⊕ X` in the lattice of regular (or normal) conditional logics. -/
def regJoin (L X : Set Fm) : Set Fm := regClosure (L ∪ X)

theorem regJoin_def (L X : Set Fm) : regJoin L X = regClosure (L ∪ X) := by rfl
theorem isRegular_regJoin (L X : Set Fm) : IsRegular (regJoin L X) :=
  isRegular_regClosure (L ∪ X)
theorem subset_regJoin_left (L X : Set Fm) : L ⊆ regJoin L X :=
  Set.subset_union_left.trans (subset_regClosure (L ∪ X))
theorem subset_regJoin_right (L X : Set Fm) : X ⊆ regJoin L X :=
  Set.subset_union_right.trans (subset_regClosure (L ∪ X))
theorem regJoin_minimal {L X K : Set Fm} (hK : IsRegular K) (hLK : L ⊆ K) (hXK : X ⊆ K) :
    regJoin L X ⊆ K := regClosure_minimal hK (Set.union_subset hLK hXK)

/-- If `L` is normal, then `regJoin L X` (`L ⊕ X`) is normal. -/
theorem isNormal_regJoin {L : Set Fm} (hL : IsNormal L) (X : Set Fm) :
    IsNormal (regJoin L X) :=
  ⟨isRegular_regJoin L X, fun φ ↦ subset_regJoin_left L X (hL.cn φ)⟩

/-- Smallest semiregular conditional logic `Cr`. -/
def logicCr : Set Fm := semiregClosure ∅

theorem logicCr_def : logicCr = semiregClosure ∅ := by rfl
theorem isSemiregular_logicCr : IsSemiregular logicCr := isSemiregular_semiregClosure ∅
theorem isCondLogic_logicCr : IsCondLogic logicCr := isSemiregular_logicCr.isCondLogic
theorem logicCr_subset {L : Set Fm} (hL : IsSemiregular L) : logicCr ⊆ L :=
  semiregClosure_minimal hL (Set.empty_subset L)

/-- Smallest seminormal conditional logic `Ck`. -/
def logicCk : Set Fm := semiregClosure {φ : Fm | ∃ α : Fm, φ = axiomCN α}

theorem logicCk_def : logicCk = semiregClosure {φ : Fm | ∃ α : Fm, φ = axiomCN α} := by rfl
theorem isSeminormal_logicCk : IsSeminormal logicCk :=
  ⟨isSemiregular_semiregClosure _, fun α ↦ subset_semiregClosure _ ⟨α, rfl⟩⟩
theorem isSemiregular_logicCk : IsSemiregular logicCk := isSeminormal_logicCk.isSemiregular
theorem isCondLogic_logicCk : IsCondLogic logicCk := isSeminormal_logicCk.isCondLogic
theorem logicCk_subset {L : Set Fm} (hL : IsSeminormal L) : logicCk ⊆ L := by
  refine semiregClosure_minimal hL.isSemiregular ?_
  rintro _ ⟨α, rfl⟩; exact hL.cn α

/-- `Ck` equals the semiregular join `Cr ⊞ {p₀ ⊞ ⊤}`. -/
theorem logicCk_eq_semiregJoin : logicCk = semiregJoin logicCr {axiomCN (.var 0)} := by
  apply Set.Subset.antisymm
  · refine logicCk_subset ⟨isSemiregular_semiregJoin _ _, fun α ↦ ?_⟩
    have h0 : axiomCN (.var 0) ∈ semiregJoin logicCr {axiomCN (.var 0)} :=
      subset_semiregJoin_right _ _ (Set.mem_singleton _)
    have hsub := (isSemiregular_semiregJoin _ _).isCondLogic.subst (fun _ ↦ α) h0
    rwa [subst_axiomCN, CondFormula.subst_var] at hsub
  · refine semiregJoin_minimal isSemiregular_logicCk (logicCr_subset isSemiregular_logicCk) ?_
    rintro _ rfl; exact isSeminormal_logicCk.cn (.var 0)

/-- Smallest regular conditional logic `CR`. -/
def logicCR : Set Fm := regClosure ∅

theorem logicCR_def : logicCR = regClosure ∅ := by rfl
theorem isRegular_logicCR : IsRegular logicCR := isRegular_regClosure ∅
theorem isSemiregular_logicCR : IsSemiregular logicCR := isRegular_logicCR.isSemiregular
theorem isCondLogic_logicCR : IsCondLogic logicCR := isRegular_logicCR.isCondLogic
theorem logicCR_subset {L : Set Fm} (hL : IsRegular L) : logicCR ⊆ L :=
  regClosure_minimal hL (Set.empty_subset L)

/-- Smallest normal conditional logic `CK`. -/
def logicCK : Set Fm := regClosure {φ : Fm | ∃ α : Fm, φ = axiomCN α}

theorem logicCK_def : logicCK = regClosure {φ : Fm | ∃ α : Fm, φ = axiomCN α} := by rfl
theorem isNormal_logicCK : IsNormal logicCK :=
  ⟨isRegular_regClosure _, fun α ↦ subset_regClosure _ ⟨α, rfl⟩⟩
theorem isRegular_logicCK : IsRegular logicCK := isNormal_logicCK.isRegular
theorem isSeminormal_logicCK : IsSeminormal logicCK := isNormal_logicCK.isSeminormal
theorem isSemiregular_logicCK : IsSemiregular logicCK := isNormal_logicCK.isSemiregular
theorem isCondLogic_logicCK : IsCondLogic logicCK := isNormal_logicCK.isCondLogic
theorem logicCK_subset {L : Set Fm} (hL : IsNormal L) : logicCK ⊆ L := by
  refine regClosure_minimal hL.isRegular ?_
  rintro _ ⟨α, rfl⟩; exact hL.cn α

/-- `CK` equals the regular join `CR ⊕ {p₀ ⊞ ⊤}`. -/
theorem logicCK_eq_regJoin : logicCK = regJoin logicCR {axiomCN (.var 0)} := by
  apply Set.Subset.antisymm
  · refine logicCK_subset ⟨isRegular_regJoin _ _, fun α ↦ ?_⟩
    have h0 : axiomCN (.var 0) ∈ regJoin logicCR {axiomCN (.var 0)} :=
      subset_regJoin_right _ _ (Set.mem_singleton _)
    have hsub := (isRegular_regJoin _ _).isCondLogic.subst (fun _ ↦ α) h0
    rwa [subst_axiomCN, CondFormula.subst_var] at hsub
  · refine regJoin_minimal isRegular_logicCK (logicCR_subset isRegular_logicCK) ?_
    rintro _ rfl; exact isNormal_logicCK.cn (.var 0)

/-- Smallest variably strict conditional logic `V`. -/
def logicV : Set Fm :=
  regClosure
    ({φ : Fm | ∃ α, φ = axiomCN α} ∪
     {φ : Fm | ∃ α, φ = axiomID α} ∪
     {φ : Fm | ∃ α β, φ = axiomMOD α β} ∪
     {φ : Fm | ∃ α β γ, φ = axiomSE α β γ} ∪
     {φ : Fm | ∃ α β γ, φ = axiomSI α β γ} ∪
     {φ : Fm | ∃ α β γ, φ = axiomRM α β γ})

theorem logicV_def :
    logicV =
      regClosure
        ({φ : Fm | ∃ α, φ = axiomCN α} ∪
         {φ : Fm | ∃ α, φ = axiomID α} ∪
         {φ : Fm | ∃ α β, φ = axiomMOD α β} ∪
         {φ : Fm | ∃ α β γ, φ = axiomSE α β γ} ∪
         {φ : Fm | ∃ α β γ, φ = axiomSI α β γ} ∪
         {φ : Fm | ∃ α β γ, φ = axiomRM α β γ}) := by rfl

/-- `logicV` is the smallest variably strict conditional logic. -/
theorem isVariablyStrict_logicV : IsVariablyStrict logicV :=
  ⟨⟨isRegular_regClosure _,
      fun α ↦ subset_regClosure _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨α, rfl⟩)))))⟩,
    fun α ↦ subset_regClosure _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨α, rfl⟩))))),
    fun α β ↦ subset_regClosure _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨α, β, rfl⟩)))),
    fun α β γ ↦ subset_regClosure _ (Or.inl (Or.inl (Or.inr ⟨α, β, γ, rfl⟩))),
    fun α β γ ↦ subset_regClosure _ (Or.inl (Or.inr ⟨α, β, γ, rfl⟩)),
    fun α β γ ↦ subset_regClosure _ (Or.inr ⟨α, β, γ, rfl⟩)⟩

theorem isNormal_logicV : IsNormal logicV := isVariablyStrict_logicV.isNormal
theorem isRegular_logicV : IsRegular logicV := isNormal_logicV.isRegular
theorem isCondLogic_logicV : IsCondLogic logicV := isNormal_logicV.isCondLogic
theorem logicV_subset {L : Set Fm} (hL : IsVariablyStrict L) : logicV ⊆ L := by
  refine regClosure_minimal hL.isNormal.isRegular ?_
  rintro _ (((((⟨α, rfl⟩ | ⟨α, rfl⟩) | ⟨α, β, rfl⟩) | ⟨α, β, γ, rfl⟩) | ⟨α, β, γ, rfl⟩) |
    ⟨α, β, γ, rfl⟩)
  · exact hL.1.cn α
  · exact hL.2.1 α
  · exact hL.2.2.1 α β
  · exact hL.2.2.2.1 α β γ
  · exact hL.2.2.2.2.1 α β γ
  · exact hL.2.2.2.2.2 α β γ

/-! ### Quasi-semiregular, quasi-seminormal, quasi-regular, and quasi-normal logics -/

/-- A conditional logic is quasi-semiregular if it contains `logicCr`. -/
def IsQuasiSemiregular (L : Set Fm) : Prop := IsCondLogic L ∧ logicCr ⊆ L

theorem isQuasiSemiregular_def (L : Set Fm) :
    IsQuasiSemiregular L = (IsCondLogic L ∧ logicCr ⊆ L) := by rfl
theorem isQuasiSemiregular_iff {L : Set Fm} :
    IsQuasiSemiregular L ↔ IsCondLogic L ∧ logicCr ⊆ L := Iff.rfl
theorem IsSemiregular.isQuasiSemiregular {L : Set Fm} (hL : IsSemiregular L) :
    IsQuasiSemiregular L := ⟨hL.isCondLogic, logicCr_subset hL⟩

/-- A conditional logic is quasi-seminormal if it contains `logicCk`. -/
def IsQuasiSeminormal (L : Set Fm) : Prop := IsCondLogic L ∧ logicCk ⊆ L

theorem isQuasiSeminormal_def (L : Set Fm) :
    IsQuasiSeminormal L = (IsCondLogic L ∧ logicCk ⊆ L) := by rfl
theorem isQuasiSeminormal_iff {L : Set Fm} :
    IsQuasiSeminormal L ↔ IsCondLogic L ∧ logicCk ⊆ L := Iff.rfl
theorem IsSeminormal.isQuasiSeminormal {L : Set Fm} (hL : IsSeminormal L) :
    IsQuasiSeminormal L := ⟨hL.isCondLogic, logicCk_subset hL⟩

/-- A conditional logic is quasi-regular if it contains `logicCR`. -/
def IsQuasiRegular (L : Set Fm) : Prop := IsCondLogic L ∧ logicCR ⊆ L

theorem isQuasiRegular_def (L : Set Fm) :
    IsQuasiRegular L = (IsCondLogic L ∧ logicCR ⊆ L) := by rfl
theorem isQuasiRegular_iff {L : Set Fm} :
    IsQuasiRegular L ↔ IsCondLogic L ∧ logicCR ⊆ L := Iff.rfl
theorem IsRegular.isQuasiRegular {L : Set Fm} (hL : IsRegular L) :
    IsQuasiRegular L := ⟨hL.isCondLogic, logicCR_subset hL⟩

/-- A conditional logic is quasi-normal if it contains `logicCK`. -/
def IsQuasiNormal (L : Set Fm) : Prop := IsCondLogic L ∧ logicCK ⊆ L

theorem isQuasiNormal_def (L : Set Fm) :
    IsQuasiNormal L = (IsCondLogic L ∧ logicCK ⊆ L) := by rfl
theorem isQuasiNormal_iff {L : Set Fm} :
    IsQuasiNormal L ↔ IsCondLogic L ∧ logicCK ⊆ L := Iff.rfl
theorem IsNormal.isQuasiNormal {L : Set Fm} (hL : IsNormal L) :
    IsQuasiNormal L := ⟨hL.isCondLogic, logicCK_subset hL⟩

end Papers.arxiv_2607_21320
