module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juha Kontinen, Ivano Ciardelli, "On the
   Expressive Power of Inquisitive Team Logic and Inquisitive First-Order Logic",
   arXiv:2603.08646, https://arxiv.org/abs/2603.08646, DOI:
   https://doi.org/10.4204/EPTCS.447.31. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.TeamSemantics.FirstOrder
public import Mathlib.ModelTheory.Semantics

/-!
# Syntax and Team Semantics of Inquisitive Team Logic (`InqBT`) and `InqBT + [x]`

This module formalizes Section 2 (Preliminaries) of Kontinen and Ciardelli (`arXiv:2603.08646`):

1. **Syntax**: Atomic first-order formulas (`Atom`), classical first-order formulas
   (`ClassicalFormula`), inquisitive team logic (`InqBTFormula`), and its extension with the
   range-generating universal quantifier (`InqBTeFormula`), together with derived connectives
   (`neg`, `or`, `iff`, `ex`, `qmark`), value questions `λt`, and dependence atoms `=(xs, y)`.
2. **Team Semantics**: Team update operations (`teamUpdateConst`, `teamUpdateSet`,
   `teamUpdateUniv`), team restriction (`restrictTeam`), relational projection (`teamRel`),
   the support relation `Supports`, sentence satisfaction `Satisfies`, entailment `Entails`,
   validity `IsValid`, and satisfiability `IsSatisfiable`.
3. **Metatheory**: Persistency (`Supports.anti`), the empty-team property (`supports_empty`),
   locality (`supports_congr_restrictTeam`), flatness (`IsFlat`) and Tarskian equivalence on the
   classical fragment (`supports_classical_iff`, `satisfies_classicalSentence_iff`), collapse of
   `{∨i, ∃i}`-free formulas (`exists_classical_equiv_of_isInqFree`), and exact semantic
   characterizations of `?α`, `λt`, and `=(xs, y)` (linking directly to
   `FirstOrder.Team.ModelsDep`).

## Main declarations

- `Atom`, `ClassicalFormula`, `InqBTFormula`, `InqBTeFormula`.
- `Supports`, `SupportsBT`, `Satisfies`, `Entails`, `IsValid`, `FormulaEquiv`, `IsSatisfiable`,
  `IsFlat`.
- `Supports.anti`, `supports_empty`, `supports_congr_restrictTeam`.
- `supports_singleton_classical_iff`, `isFlat_classical`, `supports_classical_iff`,
  `satisfies_classicalSentence_iff`, `entails_classical_iff`, `isValid_classical_iff`,
  `formulaEquiv_classical_iff`, `exists_classical_equiv_of_isInqFree`.
- `supports_qmark_classical_iff`, `supports_valueQuestion_iff`,
  `supports_exInq_eq_iff_valueQuestion`, `supports_depAtom_iff_modelsDep`,
  `domTeamPairEquiv`, `domTeamTupleEquiv`.

## Source correspondence

Corresponds to `Kontinen_Ciardelli.tex`, Section 2:
- Syntax BNF & abbreviations (lines 159–176): `Atom`, `ClassicalFormula`, `InqBTFormula`,
  `InqBTeFormula`, `neg`, `or`, `iff`, `ex`, `qmark`.
- Teams & operations (lines 178–186): `teamUpdateConst`, `teamUpdateSet`,
  `teamUpdateSet_eq_biUnion`, `teamUpdateUniv`, `restrictTeam`, `teamRel`, `teamTupleRel`,
  `domTeamPairEquiv`, `domTeamTupleEquiv`.
- Definition 1 (`Supports`, lines 188–199), Proposition 1 (`Supports.anti`, line 205),
  Proposition 2 (`supports_empty`, line 208), Proposition 3 (`supports_congr_restrictTeam`,
  line 211), sentence satisfaction (`Satisfies`, `satisfies_iff_supports_of_nonempty`,
  `satisfies_neg_iff`, line 217), and logical notions (`Entails`, `IsValid`, `FormulaEquiv`,
  `IsSatisfiable`, line 219).
- Definition 2 (`IsFlat`, line 224), Proposition 4 (`\label{prop:classical}`,
  `supports_singleton_classical_iff`, `isFlat_classical`, `supports_classical_iff`,
  `satisfies_classicalSentence_iff`, line 232), conservative extension (`entails_classical_iff`,
  `isValid_classical_iff`, `formulaEquiv_classical_iff`, line 237), `{∨i, ∃i}`-free collapse
  (`exists_classical_equiv_of_isInqFree`, line 239), `?α` (`supports_qmark_classical_iff`,
  line 242), value questions `λt` (`supports_valueQuestion_iff`,
  `supports_exInq_eq_iff_valueQuestion`, lines 247–250), and dependence atoms `=(xs, y)`
  (`supports_depAtom_iff_modelsDep`, line 253).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_08646

open FirstOrder FirstOrder.Language

universe u v w z

/-! ### 1. Terms, Atomic Formulas, and Syntax of `InqBT` and `InqBT + [x]` -/

/-- Set of variables occurring in a first-order term `t : L.Term V`. -/
def termVars {L : Language.{u, v}} {V : Type w} : L.Term V → Set V
  | .var x => {x}
  | .func _ ts => ⋃ i, termVars (ts i)

@[simp, grind =] lemma termVars_var {L : Language.{u, v}} {V : Type w} (x : V) :
    termVars (.var x : L.Term V) = {x} := rfl

@[simp, grind =] lemma termVars_func {L : Language.{u, v}} {V : Type w} {n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.Term V) :
    termVars (.func f ts) = ⋃ i, termVars (ts i) := rfl

/-- Term realization depends only on assignment values on `termVars t`. -/
theorem realize_term_congr {L : Language.{u, v}} {V : Type w} {M : Type z} [L.Structure M]
    {g₁ g₂ : V → M} (t : L.Term V) (h : ∀ x ∈ termVars t, g₁ x = g₂ x) :
    t.realize g₁ = t.realize g₂ := by
  induction t with
  | var x => exact h x (Set.mem_singleton x)
  | func f ts ih =>
    simp only [Term.realize_func]
    congr 1
    funext i
    exact ih i fun x hx ↦ h x (Set.mem_iUnion.mpr ⟨i, hx⟩)

/-- Atomic first-order formulas `(t₁ = t₂)` and `R(t₁, …, tₙ)` over `L` and variable type `V`. -/
inductive Atom (L : Language.{u, v}) (V : Type w) : Type (max u v w) where
  /-- Term equality atom `t₁ = t₂`. -/
  | equal (t₁ t₂ : L.Term V) : Atom L V
  /-- Relational atom `R(t₁, …, tₙ)`. -/
  | rel {n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term V) : Atom L V

namespace Atom

variable {L : Language.{u, v}} {V : Type w}

/-- Standard Tarskian realization of an atomic formula under assignment `g : V → M`. -/
def Realize {M : Type z} [L.Structure M] (g : V → M) : Atom L V → Prop
  | .equal t₁ t₂ => t₁.realize g = t₂.realize g
  | .rel R ts => Structure.RelMap R (fun i ↦ (ts i).realize g)

@[simp, grind =] lemma realize_equal {M : Type z} [L.Structure M] (g : V → M)
    (t₁ t₂ : L.Term V) : (equal t₁ t₂).Realize g ↔ t₁.realize g = t₂.realize g := Iff.rfl

@[simp, grind =] lemma realize_rel {M : Type z} [L.Structure M] (g : V → M) {n : ℕ}
    (R : L.Relations n) (ts : Fin n → L.Term V) :
    (rel R ts).Realize g ↔ Structure.RelMap R (fun i ↦ (ts i).realize g) := Iff.rfl

/-- Free variables occurring in an atomic formula. -/
def freeVars : Atom L V → Set V
  | .equal t₁ t₂ => termVars t₁ ∪ termVars t₂
  | .rel _ ts => ⋃ i, termVars (ts i)

@[simp, grind =] lemma freeVars_equal (t₁ t₂ : L.Term V) :
    (equal t₁ t₂).freeVars = termVars t₁ ∪ termVars t₂ := rfl

@[simp, grind =] lemma freeVars_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term V) :
    (rel R ts).freeVars = ⋃ i, termVars (ts i) := rfl

/-- Realization of an atom depends only on assignment values on `a.freeVars`. -/
theorem realize_congr {M : Type z} [L.Structure M] {g₁ g₂ : V → M} (a : Atom L V)
    (h : ∀ x ∈ a.freeVars, g₁ x = g₂ x) : a.Realize g₁ ↔ a.Realize g₂ := by
  cases a with
  | equal t₁ t₂ =>
    rw [realize_equal, realize_equal,
      realize_term_congr t₁ fun x hx ↦ h x (Set.mem_union_left _ hx),
      realize_term_congr t₂ fun x hx ↦ h x (Set.mem_union_right _ hx)]
  | rel R ts =>
    rw [realize_rel, realize_rel]
    refine iff_of_eq (congrArg (Structure.RelMap R) (funext fun i ↦ ?_))
    exact realize_term_congr (ts i) fun x hx ↦ h x (Set.mem_iUnion.mpr ⟨i, hx⟩)

/-- Embedding of `Atom L V` into Mathlib's `L.Formula V`. -/
def toFormula : Atom L V → L.Formula V
  | .equal t₁ t₂ => Term.equal t₁ t₂
  | .rel R ts => BoundedFormula.rel R (fun i ↦ (ts i).relabel Sum.inl)

@[simp, grind =] theorem realize_toFormula {M : Type z} [L.Structure M] (g : V → M)
    (a : Atom L V) : a.toFormula.Realize g ↔ a.Realize g := by
  cases a with
  | equal t₁ t₂ =>
    dsimp only [toFormula, Formula.Realize, Term.equal, BoundedFormula.Realize]
    simp
  | rel R ts =>
    dsimp only [toFormula, Formula.Realize, BoundedFormula.Realize]
    simp

end Atom

/-- Classical first-order formulas in the primitive basis `{p, ⊥, ∧, →, ∀}`. -/
inductive ClassicalFormula (L : Language.{u, v}) (V : Type w) : Type (max u v w) where
  /-- Atomic formula. -/
  | atom (a : Atom L V) : ClassicalFormula L V
  /-- Falsum `⊥`. -/
  | bot : ClassicalFormula L V
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : ClassicalFormula L V) : ClassicalFormula L V
  /-- Implication `φ → ψ`. -/
  | imp (φ ψ : ClassicalFormula L V) : ClassicalFormula L V
  /-- Universal quantification `∀x φ`. -/
  | all (x : V) (φ : ClassicalFormula L V) : ClassicalFormula L V

/-- Formulas of inquisitive team logic `InqBT` (and inquisitive first-order logic `InqBQ`). -/
inductive InqBTFormula (L : Language.{u, v}) (V : Type w) : Type (max u v w) where
  /-- Atomic formula. -/
  | atom (a : Atom L V) : InqBTFormula L V
  /-- Falsum `⊥`. -/
  | bot : InqBTFormula L V
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : InqBTFormula L V) : InqBTFormula L V
  /-- Inquisitive disjunction `φ ∨i ψ`. -/
  | orI (φ ψ : InqBTFormula L V) : InqBTFormula L V
  /-- Intuitionistic implication `φ → ψ`. -/
  | imp (φ ψ : InqBTFormula L V) : InqBTFormula L V
  /-- Constant-value universal quantification `∀x φ`. -/
  | allConst (x : V) (φ : InqBTFormula L V) : InqBTFormula L V
  /-- Inquisitive existential quantification `∃i x φ`. -/
  | exInq (x : V) (φ : InqBTFormula L V) : InqBTFormula L V

/-- Formulas of `InqBT + [x]`, extending `InqBT` with the range-generating quantifier `[x]`. -/
inductive InqBTeFormula (L : Language.{u, v}) (V : Type w) : Type (max u v w) where
  /-- Atomic formula. -/
  | atom (a : Atom L V) : InqBTeFormula L V
  /-- Falsum `⊥`. -/
  | bot : InqBTeFormula L V
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : InqBTeFormula L V) : InqBTeFormula L V
  /-- Inquisitive disjunction `φ ∨i ψ`. -/
  | orI (φ ψ : InqBTeFormula L V) : InqBTeFormula L V
  /-- Intuitionistic implication `φ → ψ`. -/
  | imp (φ ψ : InqBTeFormula L V) : InqBTeFormula L V
  /-- Constant-value universal quantification `∀x φ`. -/
  | allConst (x : V) (φ : InqBTeFormula L V) : InqBTeFormula L V
  /-- Inquisitive existential quantification `∃i x φ`. -/
  | exInq (x : V) (φ : InqBTeFormula L V) : InqBTeFormula L V
  /-- Range-generating universal quantification `[x]φ`. -/
  | allRange (x : V) (φ : InqBTeFormula L V) : InqBTeFormula L V

namespace ClassicalFormula

variable {L : Language.{u, v}} {V : Type w}

/-- Syntactic negation `¬φ := φ → ⊥`. -/
def neg (φ : ClassicalFormula L V) : ClassicalFormula L V := .imp φ .bot

/-- Classical disjunction `φ ∨ ψ := ¬(¬φ ∧ ¬ψ)`. -/
def or (φ ψ : ClassicalFormula L V) : ClassicalFormula L V := neg (.and (neg φ) (neg ψ))

/-- Classical biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : ClassicalFormula L V) : ClassicalFormula L V := .and (.imp φ ψ) (.imp ψ φ)

/-- Classical existential quantifier `∃x φ := ¬∀x ¬φ`. -/
def ex (x : V) (φ : ClassicalFormula L V) : ClassicalFormula L V := neg (.all x (neg φ))

/-- Standard Tarskian realization of a classical formula under assignment `g : V → M`. -/
def Realize [DecidableEq V] {M : Type z} [L.Structure M] (g : V → M) :
    ClassicalFormula L V → Prop
  | .atom a => a.Realize g
  | .bot => False
  | .and φ ψ => φ.Realize g ∧ ψ.Realize g
  | .imp φ ψ => φ.Realize g → ψ.Realize g
  | .all x φ => ∀ d : M, φ.Realize (Function.update g x d)

@[simp, grind =] lemma realize_atom [DecidableEq V] {M : Type z} [L.Structure M] (g : V → M)
    (a : Atom L V) : (atom a).Realize g ↔ a.Realize g := Iff.rfl

@[simp, grind =] lemma realize_bot [DecidableEq V] {M : Type z} [L.Structure M] (g : V → M) :
    (bot : ClassicalFormula L V).Realize g ↔ False := Iff.rfl

@[simp, grind =] lemma realize_and [DecidableEq V] {M : Type z} [L.Structure M] (g : V → M)
    (φ ψ : ClassicalFormula L V) : (and φ ψ).Realize g ↔ φ.Realize g ∧ ψ.Realize g := Iff.rfl

@[simp, grind =] lemma realize_imp [DecidableEq V] {M : Type z} [L.Structure M] (g : V → M)
    (φ ψ : ClassicalFormula L V) : (imp φ ψ).Realize g ↔ (φ.Realize g → ψ.Realize g) := Iff.rfl

@[simp, grind =] lemma realize_all [DecidableEq V] {M : Type z} [L.Structure M] (g : V → M)
    (x : V) (φ : ClassicalFormula L V) :
    (all x φ).Realize g ↔ ∀ d : M, φ.Realize (Function.update g x d) := Iff.rfl

@[simp, grind =] lemma realize_neg [DecidableEq V] {M : Type z} [L.Structure M] (g : V → M)
    (φ : ClassicalFormula L V) : φ.neg.Realize g ↔ ¬ φ.Realize g := Iff.rfl

@[simp, grind =] lemma realize_or [DecidableEq V] {M : Type z} [L.Structure M] (g : V → M)
    (φ ψ : ClassicalFormula L V) : (or φ ψ).Realize g ↔ φ.Realize g ∨ ψ.Realize g := by
  simp only [or, realize_neg, realize_and]; tauto

@[simp, grind =] lemma realize_iff [DecidableEq V] {M : Type z} [L.Structure M] (g : V → M)
    (φ ψ : ClassicalFormula L V) : (iff φ ψ).Realize g ↔ (φ.Realize g ↔ ψ.Realize g) := by
  simp only [iff, realize_and, realize_imp]; tauto

@[simp, grind =] lemma realize_ex [DecidableEq V] {M : Type z} [L.Structure M] (g : V → M)
    (x : V) (φ : ClassicalFormula L V) :
    (ex x φ).Realize g ↔ ∃ d : M, φ.Realize (Function.update g x d) := by
  simp only [ex, realize_neg, realize_all, not_forall, Classical.not_not]

/-- Free variables of a classical formula. -/
def freeVars : ClassicalFormula L V → Set V
  | .atom a => a.freeVars
  | .bot => ∅
  | .and φ ψ | .imp φ ψ => φ.freeVars ∪ ψ.freeVars
  | .all x φ => φ.freeVars \ {x}

@[simp, grind =] lemma freeVars_atom (a : Atom L V) : (atom a).freeVars = a.freeVars := rfl
@[simp, grind =] lemma freeVars_bot : (bot : ClassicalFormula L V).freeVars = ∅ := rfl
@[simp, grind =] lemma freeVars_and (φ ψ : ClassicalFormula L V) :
    (and φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp, grind =] lemma freeVars_imp (φ ψ : ClassicalFormula L V) :
    (imp φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp, grind =] lemma freeVars_all (x : V) (φ : ClassicalFormula L V) :
    (all x φ).freeVars = φ.freeVars \ {x} := rfl

/-- Tarskian realization depends only on assignment values on `φ.freeVars`. -/
theorem realize_congr [DecidableEq V] {M : Type z} [L.Structure M] {g₁ g₂ : V → M}
    (φ : ClassicalFormula L V) (h : ∀ x ∈ φ.freeVars, g₁ x = g₂ x) :
    φ.Realize g₁ ↔ φ.Realize g₂ := by
  induction φ generalizing g₁ g₂ with
  | atom a => exact a.realize_congr h
  | bot => exact Iff.rfl
  | and φ ψ ih₁ ih₂ =>
    rw [realize_and, realize_and,
      ih₁ fun x hx ↦ h x (Set.mem_union_left _ hx),
      ih₂ fun x hx ↦ h x (Set.mem_union_right _ hx)]
  | imp φ ψ ih₁ ih₂ =>
    rw [realize_imp, realize_imp,
      ih₁ fun x hx ↦ h x (Set.mem_union_left _ hx),
      ih₂ fun x hx ↦ h x (Set.mem_union_right _ hx)]
  | all x φ ih =>
    rw [realize_all, realize_all]
    refine forall_congr' fun d ↦ ih fun y hy ↦ ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [Function.update_of_ne hyx]
      exact h y ⟨hy, hyx⟩

/-- Embeds a classical formula into `InqBTFormula`. -/
def toInqBT : ClassicalFormula L V → InqBTFormula L V
  | .atom a => .atom a
  | .bot => .bot
  | .and φ ψ => .and φ.toInqBT ψ.toInqBT
  | .imp φ ψ => .imp φ.toInqBT ψ.toInqBT
  | .all x φ => .allConst x φ.toInqBT

@[simp, grind =] lemma toInqBT_atom (a : Atom L V) : (atom a).toInqBT = .atom a := rfl
@[simp, grind =] lemma toInqBT_bot : (bot : ClassicalFormula L V).toInqBT = .bot := rfl
@[simp, grind =] lemma toInqBT_and (φ ψ : ClassicalFormula L V) :
    (and φ ψ).toInqBT = .and φ.toInqBT ψ.toInqBT := rfl
@[simp, grind =] lemma toInqBT_imp (φ ψ : ClassicalFormula L V) :
    (imp φ ψ).toInqBT = .imp φ.toInqBT ψ.toInqBT := rfl
@[simp, grind =] lemma toInqBT_all (x : V) (φ : ClassicalFormula L V) :
    (all x φ).toInqBT = .allConst x φ.toInqBT := rfl

end ClassicalFormula

namespace InqBTFormula

variable {L : Language.{u, v}} {V : Type w}

/-- Syntactic negation `¬φ := φ → ⊥` in `InqBT`. -/
def neg (φ : InqBTFormula L V) : InqBTFormula L V := .imp φ .bot

/-- Classical disjunction abbreviation `φ ∨ ψ := ¬(¬φ ∧ ¬ψ)` in `InqBT`. -/
def or (φ ψ : InqBTFormula L V) : InqBTFormula L V := neg (.and (neg φ) (neg ψ))

/-- Biconditional abbreviation `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)` in `InqBT`. -/
def iff (φ ψ : InqBTFormula L V) : InqBTFormula L V := .and (.imp φ ψ) (.imp ψ φ)

/-- Classical existential abbreviation `∃x φ := ¬∀x ¬φ` in `InqBT`. -/
def ex (x : V) (φ : InqBTFormula L V) : InqBTFormula L V := neg (.allConst x (neg φ))

/-- Question-mark operator `?φ := φ ∨i ¬φ` in `InqBT`. -/
def qmark (φ : InqBTFormula L V) : InqBTFormula L V := .orI φ (neg φ)

/-- Value question `λt := ∀x ?(x = t)` in `InqBT`. -/
def valueQuestion (t : L.Term V) (x : V) : InqBTFormula L V :=
  .allConst x (qmark (.atom (.equal (.var x) t)))

/-- Conjunction of a list of `InqBT` formulas (`⊤ := ¬⊥` on `[]`). -/
def andList : List (InqBTFormula L V) → InqBTFormula L V
  | [] => neg .bot
  | [φ] => φ
  | φ :: ψ :: rest => .and φ (andList (ψ :: rest))

/-- Dependence atom abbreviation `=(xs, y) := (⋀ᵢ λxᵢ) → λy` using fresh variable `z`. -/
def depAtom (xs : List V) (y : V) (z : V) : InqBTFormula L V :=
  .imp (andList (xs.map fun x ↦ valueQuestion (.var x) z)) (valueQuestion (.var y) z)

/-- Free variables of an `InqBT` formula. -/
def freeVars : InqBTFormula L V → Set V
  | .atom a => a.freeVars
  | .bot => ∅
  | .and φ ψ | .orI φ ψ | .imp φ ψ => φ.freeVars ∪ ψ.freeVars
  | .allConst x φ | .exInq x φ => φ.freeVars \ {x}

@[simp, grind =] lemma freeVars_atom (a : Atom L V) : (atom a).freeVars = a.freeVars := rfl
@[simp, grind =] lemma freeVars_bot : (bot : InqBTFormula L V).freeVars = ∅ := rfl
@[simp, grind =] lemma freeVars_and (φ ψ : InqBTFormula L V) :
    (and φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp, grind =] lemma freeVars_orI (φ ψ : InqBTFormula L V) :
    (orI φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp, grind =] lemma freeVars_imp (φ ψ : InqBTFormula L V) :
    (imp φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp, grind =] lemma freeVars_allConst (x : V) (φ : InqBTFormula L V) :
    (allConst x φ).freeVars = φ.freeVars \ {x} := rfl
@[simp, grind =] lemma freeVars_exInq (x : V) (φ : InqBTFormula L V) :
    (exInq x φ).freeVars = φ.freeVars \ {x} := rfl

@[simp, grind =] lemma freeVars_toInqBT (φ : ClassicalFormula L V) :
    φ.toInqBT.freeVars = φ.freeVars := by
  induction φ with
  | atom _ | bot => rfl
  | and _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ _ ih => simp [ih]

/-- Embeds `InqBTFormula` into `InqBTeFormula`. -/
def toInqBTe : InqBTFormula L V → InqBTeFormula L V
  | .atom a => .atom a
  | .bot => .bot
  | .and φ ψ => .and φ.toInqBTe ψ.toInqBTe
  | .orI φ ψ => .orI φ.toInqBTe ψ.toInqBTe
  | .imp φ ψ => .imp φ.toInqBTe ψ.toInqBTe
  | .allConst x φ => .allConst x φ.toInqBTe
  | .exInq x φ => .exInq x φ.toInqBTe

@[simp, grind =] lemma toInqBTe_atom (a : Atom L V) : (atom a).toInqBTe = .atom a := rfl
@[simp, grind =] lemma toInqBTe_bot : (bot : InqBTFormula L V).toInqBTe = .bot := rfl
@[simp, grind =] lemma toInqBTe_and (φ ψ : InqBTFormula L V) :
    (and φ ψ).toInqBTe = .and φ.toInqBTe ψ.toInqBTe := rfl
@[simp, grind =] lemma toInqBTe_orI (φ ψ : InqBTFormula L V) :
    (orI φ ψ).toInqBTe = .orI φ.toInqBTe ψ.toInqBTe := rfl
@[simp, grind =] lemma toInqBTe_imp (φ ψ : InqBTFormula L V) :
    (imp φ ψ).toInqBTe = .imp φ.toInqBTe ψ.toInqBTe := rfl
@[simp, grind =] lemma toInqBTe_allConst (x : V) (φ : InqBTFormula L V) :
    (allConst x φ).toInqBTe = .allConst x φ.toInqBTe := rfl
@[simp, grind =] lemma toInqBTe_exInq (x : V) (φ : InqBTFormula L V) :
    (exInq x φ).toInqBTe = .exInq x φ.toInqBTe := rfl

end InqBTFormula

namespace ClassicalFormula

variable {L : Language.{u, v}} {V : Type w}

/-- Embeds a classical formula into `InqBTeFormula`. -/
def toInqBTe (φ : ClassicalFormula L V) : InqBTeFormula L V := φ.toInqBT.toInqBTe

lemma toInqBTe_def (φ : ClassicalFormula L V) : φ.toInqBTe = φ.toInqBT.toInqBTe := rfl

@[simp, grind =] lemma toInqBTe_atom (a : Atom L V) : (atom a).toInqBTe = .atom a := rfl
@[simp, grind =] lemma toInqBTe_bot : (bot : ClassicalFormula L V).toInqBTe = .bot := rfl
@[simp, grind =] lemma toInqBTe_and (φ ψ : ClassicalFormula L V) :
    (and φ ψ).toInqBTe = .and φ.toInqBTe ψ.toInqBTe := rfl
@[simp, grind =] lemma toInqBTe_imp (φ ψ : ClassicalFormula L V) :
    (imp φ ψ).toInqBTe = .imp φ.toInqBTe ψ.toInqBTe := rfl
@[simp, grind =] lemma toInqBTe_all (x : V) (φ : ClassicalFormula L V) :
    (all x φ).toInqBTe = .allConst x φ.toInqBTe := rfl

end ClassicalFormula

namespace InqBTeFormula

variable {L : Language.{u, v}} {V : Type w}

/-- Syntactic negation `¬φ := φ → ⊥` in `InqBTe`. -/
def neg (φ : InqBTeFormula L V) : InqBTeFormula L V := .imp φ .bot

/-- Classical disjunction abbreviation `φ ∨ ψ := ¬(¬φ ∧ ¬ψ)` in `InqBTe`. -/
def or (φ ψ : InqBTeFormula L V) : InqBTeFormula L V := neg (.and (neg φ) (neg ψ))

/-- Biconditional abbreviation `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)` in `InqBTe`. -/
def iff (φ ψ : InqBTeFormula L V) : InqBTeFormula L V := .and (.imp φ ψ) (.imp ψ φ)

/-- Classical existential abbreviation `∃x φ := ¬∀x ¬φ` in `InqBTe`. -/
def ex (x : V) (φ : InqBTeFormula L V) : InqBTeFormula L V := neg (.allConst x (neg φ))

/-- Question-mark operator `?φ := φ ∨i ¬φ` in `InqBTe`. -/
def qmark (φ : InqBTeFormula L V) : InqBTeFormula L V := .orI φ (neg φ)

/-- Free variables of an `InqBTe` formula. -/
def freeVars : InqBTeFormula L V → Set V
  | .atom a => a.freeVars
  | .bot => ∅
  | .and φ ψ | .orI φ ψ | .imp φ ψ => φ.freeVars ∪ ψ.freeVars
  | .allConst x φ | .exInq x φ | .allRange x φ => φ.freeVars \ {x}

@[simp, grind =] lemma freeVars_atom (a : Atom L V) : (atom a).freeVars = a.freeVars := rfl
@[simp, grind =] lemma freeVars_bot : (bot : InqBTeFormula L V).freeVars = ∅ := rfl
@[simp, grind =] lemma freeVars_and (φ ψ : InqBTeFormula L V) :
    (and φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp, grind =] lemma freeVars_orI (φ ψ : InqBTeFormula L V) :
    (orI φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp, grind =] lemma freeVars_imp (φ ψ : InqBTeFormula L V) :
    (imp φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp, grind =] lemma freeVars_allConst (x : V) (φ : InqBTeFormula L V) :
    (allConst x φ).freeVars = φ.freeVars \ {x} := rfl
@[simp, grind =] lemma freeVars_exInq (x : V) (φ : InqBTeFormula L V) :
    (exInq x φ).freeVars = φ.freeVars \ {x} := rfl
@[simp, grind =] lemma freeVars_allRange (x : V) (φ : InqBTeFormula L V) :
    (allRange x φ).freeVars = φ.freeVars \ {x} := rfl

@[simp, grind =] lemma freeVars_toInqBTe (φ : InqBTFormula L V) :
    φ.toInqBTe.freeVars = φ.freeVars := by
  induction φ with
  | atom _ | bot => rfl
  | and _ _ ih₁ ih₂ | orI _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | allConst _ _ ih | exInq _ _ ih => simp [ih]

@[simp, grind =] lemma freeVars_classical_toInqBTe (φ : ClassicalFormula L V) :
    φ.toInqBTe.freeVars = φ.freeVars := by
  simp [ClassicalFormula.toInqBTe_def]

/-- Predicate characterizing formulas of `InqBTe` that contain no inquisitive operators
`∨i` or `∃i` (the `{∨i, ∃i}`-free fragment). -/
def IsInqFree : InqBTeFormula L V → Prop
  | .atom _ | .bot => True
  | .and φ ψ | .imp φ ψ => φ.IsInqFree ∧ ψ.IsInqFree
  | .allConst _ φ | .allRange _ φ => φ.IsInqFree
  | .orI _ _ | .exInq _ _ => False

end InqBTeFormula

/-! ### 2. Team Operations and Support Semantics -/

section TeamOperations

variable {V : Type w} {M : Type z}

/-- Constant-value team update `X[x ↦ d] = {g[x ↦ d] | g ∈ X}`. -/
def teamUpdateConst [DecidableEq V] (X : FirstOrder.Team V M) (x : V) (d : M) :
    FirstOrder.Team V M :=
  (fun g ↦ Function.update g x d) '' X

lemma teamUpdateConst_def [DecidableEq V] (X : FirstOrder.Team V M) (x : V) (d : M) :
    teamUpdateConst X x d = (fun g ↦ Function.update g x d) '' X := rfl

@[simp, grind =] lemma mem_teamUpdateConst_iff [DecidableEq V] {X : FirstOrder.Team V M}
    {x : V} {d : M} {g' : FirstOrder.Assignment V M} :
    g' ∈ teamUpdateConst X x d ↔ ∃ g ∈ X, Function.update g x d = g' := Iff.rfl

@[simp] lemma teamUpdateConst_empty [DecidableEq V] (x : V) (d : M) :
    teamUpdateConst (∅ : FirstOrder.Team V M) x d = ∅ := Set.image_empty _

lemma teamUpdateConst_mono [DecidableEq V] {X Y : FirstOrder.Team V M} (hYX : Y ⊆ X)
    (x : V) (d : M) : teamUpdateConst Y x d ⊆ teamUpdateConst X x d :=
  Set.image_mono hYX

/-- Set-valued team update `X[x ↦ A] = {g[x ↦ d] | g ∈ X, d ∈ A}`. -/
def teamUpdateSet [DecidableEq V] (X : FirstOrder.Team V M) (x : V) (A : Set M) :
    FirstOrder.Team V M :=
  { g' | ∃ g ∈ X, ∃ d ∈ A, Function.update g x d = g' }

lemma teamUpdateSet_def [DecidableEq V] (X : FirstOrder.Team V M) (x : V) (A : Set M) :
    teamUpdateSet X x A = { g' | ∃ g ∈ X, ∃ d ∈ A, Function.update g x d = g' } := rfl

@[simp, grind =] lemma mem_teamUpdateSet_iff [DecidableEq V] {X : FirstOrder.Team V M}
    {x : V} {A : Set M} {g' : FirstOrder.Assignment V M} :
    g' ∈ teamUpdateSet X x A ↔ ∃ g ∈ X, ∃ d ∈ A, Function.update g x d = g' := Iff.rfl

/-- Set-valued team update decomposes as `X[x ↦ A] = ⋃_{d ∈ A} X[x ↦ d]`. -/
theorem teamUpdateSet_eq_biUnion [DecidableEq V] (X : FirstOrder.Team V M) (x : V) (A : Set M) :
    teamUpdateSet X x A = ⋃ d ∈ A, teamUpdateConst X x d := by
  ext g'
  simp only [mem_teamUpdateSet_iff, Set.mem_iUnion, mem_teamUpdateConst_iff, exists_prop]
  exact ⟨fun ⟨g, hg, d, hd, h⟩ ↦ ⟨d, hd, g, hg, h⟩, fun ⟨d, hd, g, hg, h⟩ ↦ ⟨g, hg, d, hd, h⟩⟩

/-- Full-domain team expansion `X[x ↦ D] = {g[x ↦ d] | g ∈ X, d : M}`. -/
def teamUpdateUniv [DecidableEq V] (X : FirstOrder.Team V M) (x : V) :
    FirstOrder.Team V M :=
  teamUpdateSet X x Set.univ

lemma teamUpdateUniv_def [DecidableEq V] (X : FirstOrder.Team V M) (x : V) :
    teamUpdateUniv X x = teamUpdateSet X x Set.univ := rfl

@[simp, grind =] lemma mem_teamUpdateUniv_iff [DecidableEq V] {X : FirstOrder.Team V M}
    {x : V} {g' : FirstOrder.Assignment V M} :
    g' ∈ teamUpdateUniv X x ↔ ∃ g ∈ X, ∃ d : M, Function.update g x d = g' := by
  simp [teamUpdateUniv, teamUpdateSet]

@[simp] lemma teamUpdateUniv_empty [DecidableEq V] (x : V) :
    teamUpdateUniv (∅ : FirstOrder.Team V M) x = ∅ := by
  ext g'; simp

lemma teamUpdateUniv_mono [DecidableEq V] {X Y : FirstOrder.Team V M} (hYX : Y ⊆ X)
    (x : V) : teamUpdateUniv Y x ⊆ teamUpdateUniv X x := by
  intro g' hg'
  rw [mem_teamUpdateUniv_iff] at hg' ⊢
  rcases hg' with ⟨g, hg, d, rfl⟩
  exact ⟨g, hYX hg, d, rfl⟩

/-- Restriction `X|_U` of a team `X` to a variable subset `U : Set V`. -/
def restrictTeam (X : FirstOrder.Team V M) (U : Set V) : Set (U → M) :=
  (fun g u ↦ g u.1) '' X

lemma restrictTeam_def (X : FirstOrder.Team V M) (U : Set V) :
    restrictTeam X U = (fun g u ↦ g u.1) '' X := rfl

@[simp, grind =] lemma mem_restrictTeam_iff {X : FirstOrder.Team V M} {U : Set V}
    {f : U → M} : f ∈ restrictTeam X U ↔ ∃ g ∈ X, (fun u : U ↦ g u.1) = f := Iff.rfl

/-- `n`-ary relation `X[x₁, …, xₙ] = {(g(x₁), …, g(xₙ)) | g ∈ X}` induced by a team `X`. -/
def teamTupleRel (X : FirstOrder.Team V M) {n : ℕ} (xs : Fin n → V) : Set (Fin n → M) :=
  { t | ∃ g ∈ X, (fun i ↦ g (xs i)) = t }

lemma teamTupleRel_def (X : FirstOrder.Team V M) {n : ℕ} (xs : Fin n → V) :
    teamTupleRel X xs = { t | ∃ g ∈ X, (fun i ↦ g (xs i)) = t } := rfl

@[simp, grind =] lemma mem_teamTupleRel_iff {X : FirstOrder.Team V M} {n : ℕ}
    {xs : Fin n → V} {t : Fin n → M} :
    t ∈ teamTupleRel X xs ↔ ∃ g ∈ X, (fun i ↦ g (xs i)) = t := Iff.rfl

/-- Canonical bijection between teams over `{x₁, …, xₙ}` (for pairwise distinct `xs : Fin n ↪ V`)
and `n`-ary relations `Set (Fin n → M)`. -/
noncomputable def domTeamTupleEquiv {n : ℕ} (xs : Fin n ↪ V) :
    Set (Set.range xs → M) ≃ Set (Fin n → M) := by
  classical
  exact
    { toFun := fun X ↦ { t | ∃ g ∈ X, (fun i ↦ g ⟨xs i, ⟨i, rfl⟩⟩) = t }
      invFun := fun R ↦ { g | (fun i ↦ g ⟨xs i, ⟨i, rfl⟩⟩) ∈ R }
      left_inv := fun X ↦ by
        ext g; simp only [Set.mem_ofPred_eq]
        refine ⟨fun ⟨g', hg', h⟩ ↦ ?_, fun hg ↦ ⟨g, hg, rfl⟩⟩
        have hgg' : g' = g := by
          funext ⟨v, hv⟩
          rcases hv with ⟨i, rfl⟩
          exact congrFun h i
        rwa [← hgg']
      right_inv := fun R ↦ by
        ext t; simp only [Set.mem_ofPred_eq]
        refine ⟨fun ⟨g, hg, h⟩ ↦ h ▸ hg, fun ht ↦ ?_⟩
        refine ⟨fun u ↦ t u.2.choose, ?_, ?_⟩
        · convert ht using 1
          funext i
          exact congrArg t (xs.injective (Exists.choose_spec (⟨i, rfl⟩ : ∃ j, xs j = xs i)))
        · funext i
          exact congrArg t (xs.injective (Exists.choose_spec (⟨i, rfl⟩ : ∃ j, xs j = xs i))) }

/-- Binary relation `X[x, y] = {(g(x), g(y)) | g ∈ X}` induced by a team `X`. -/
def teamRel (X : FirstOrder.Team V M) (x y : V) : Set (M × M) :=
  { p | ∃ g ∈ X, g x = p.1 ∧ g y = p.2 }

lemma teamRel_def (X : FirstOrder.Team V M) (x y : V) :
    teamRel X x y = { p | ∃ g ∈ X, g x = p.1 ∧ g y = p.2 } := rfl

@[simp, grind =] lemma mem_teamRel_iff {X : FirstOrder.Team V M} {x y : V} {p : M × M} :
    p ∈ teamRel X x y ↔ ∃ g ∈ X, g x = p.1 ∧ g y = p.2 := Iff.rfl

/-- Canonical bijection between teams over `{x, y}` (`x ≠ y`) and binary relations on `M`. -/
def domTeamPairEquiv [DecidableEq V] {x y : V} (hxy : x ≠ y) :
    Set (({x, y} : Set V) → M) ≃ Set (M × M) where
  toFun X := { p | ∃ g ∈ X, g ⟨x, by simp⟩ = p.1 ∧ g ⟨y, by simp⟩ = p.2 }
  invFun R := { g | (g ⟨x, by simp⟩, g ⟨y, by simp⟩) ∈ R }
  left_inv X := by
    ext g
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨g', hg', hx, hy⟩ ↦ ?_, fun hg ↦ ⟨g, hg, rfl, rfl⟩⟩
    have hgg' : g' = g := by
      funext ⟨v, hv⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · exact hx
      · exact hy
    rwa [← hgg']
  right_inv R := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨g, hg, hx, hy⟩ ↦ ?_, fun hab ↦ ?_⟩
    · simpa [hx, hy] using hg
    · refine ⟨fun ⟨v, _⟩ ↦ if v = x then a else b, ?_, ?_, ?_⟩
      · simp [hxy.symm, hab]
      · simp
      · simp [hxy.symm]

end TeamOperations

/-- Support relation `M ⊨_X φ` for `InqBTe` formulas over a team `X : FirstOrder.Team V M`. -/
def Supports {L : Language.{u, v}} {V : Type w} [DecidableEq V] (M : Type z) [L.Structure M]
    (X : FirstOrder.Team V M) : InqBTeFormula L V → Prop
  | .atom a => ∀ g ∈ X, a.Realize g
  | .bot => X = ∅
  | .and φ ψ => Supports M X φ ∧ Supports M X ψ
  | .orI φ ψ => Supports M X φ ∨ Supports M X ψ
  | .imp φ ψ => ∀ Y ⊆ X, Supports M Y φ → Supports M Y ψ
  | .allConst x φ => ∀ d : M, Supports M (teamUpdateConst X x d) φ
  | .exInq x φ => ∃ d : M, Supports M (teamUpdateConst X x d) φ
  | .allRange x φ => Supports M (teamUpdateUniv X x) φ

/-- Support relation for `InqBT` formulas via the canonical embedding into `InqBTe`. -/
def SupportsBT {L : Language.{u, v}} {V : Type w} [DecidableEq V] (M : Type z) [L.Structure M]
    (X : FirstOrder.Team V M) (φ : InqBTFormula L V) : Prop :=
  Supports M X φ.toInqBTe

lemma supportsBT_def {L : Language.{u, v}} {V : Type w} [DecidableEq V] (M : Type z)
    [L.Structure M] (X : FirstOrder.Team V M) (φ : InqBTFormula L V) :
    SupportsBT M X φ = Supports M X φ.toInqBTe := rfl

@[simp, grind =] lemma supports_atom {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : Type z) [L.Structure M] (X : FirstOrder.Team V M) (a : Atom L V) :
    Supports M X (.atom a) ↔ ∀ g ∈ X, a.Realize g := Iff.rfl

@[simp, grind =] lemma supports_bot {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : Type z) [L.Structure M] (X : FirstOrder.Team V M) :
    Supports M X (.bot : InqBTeFormula L V) ↔ X = ∅ := Iff.rfl

@[simp, grind =] lemma supports_and {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : Type z) [L.Structure M] (X : FirstOrder.Team V M) (φ ψ : InqBTeFormula L V) :
    Supports M X (.and φ ψ) ↔ Supports M X φ ∧ Supports M X ψ := Iff.rfl

@[simp, grind =] lemma supports_orI {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : Type z) [L.Structure M] (X : FirstOrder.Team V M) (φ ψ : InqBTeFormula L V) :
    Supports M X (.orI φ ψ) ↔ Supports M X φ ∨ Supports M X ψ := Iff.rfl

@[simp, grind =] lemma supports_imp {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : Type z) [L.Structure M] (X : FirstOrder.Team V M) (φ ψ : InqBTeFormula L V) :
    Supports M X (.imp φ ψ) ↔ ∀ Y ⊆ X, Supports M Y φ → Supports M Y ψ := Iff.rfl

@[simp, grind =] lemma supports_allConst {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : Type z) [L.Structure M] (X : FirstOrder.Team V M) (x : V) (φ : InqBTeFormula L V) :
    Supports M X (.allConst x φ) ↔ ∀ d : M, Supports M (teamUpdateConst X x d) φ := Iff.rfl

@[simp, grind =] lemma supports_exInq {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : Type z) [L.Structure M] (X : FirstOrder.Team V M) (x : V) (φ : InqBTeFormula L V) :
    Supports M X (.exInq x φ) ↔ ∃ d : M, Supports M (teamUpdateConst X x d) φ := Iff.rfl

@[simp, grind =] lemma supports_allRange {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : Type z) [L.Structure M] (X : FirstOrder.Team V M) (x : V) (φ : InqBTeFormula L V) :
    Supports M X (.allRange x φ) ↔ Supports M (teamUpdateUniv X x) φ := Iff.rfl

/-- Model satisfaction `M ⊨ φ` for sentences: support across all nonempty teams. -/
def Satisfies {L : Language.{u, v}} {V : Type w} [DecidableEq V] (M : Type z) [L.Structure M]
    (φ : InqBTeFormula L V) : Prop :=
  ∀ X : FirstOrder.Team V M, X.Nonempty → Supports M X φ

/-- Semantic entailment `Φ ⊨ ψ` in `InqBTe` across models in `Type z`. -/
def Entails {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (Φ : Set (InqBTeFormula L V)) (ψ : InqBTeFormula L V) : Prop :=
  ∀ (M : Type z) [Nonempty M] [L.Structure M] (X : FirstOrder.Team V M),
    (∀ φ ∈ Φ, Supports M X φ) → Supports M X ψ

/-- Validity `⊨ φ` in `InqBTe` across models in `Type z`. -/
def IsValid {L : Language.{u, v}} {V : Type w} [DecidableEq V] (φ : InqBTeFormula L V) : Prop :=
  ∀ (M : Type z) [Nonempty M] [L.Structure M] (X : FirstOrder.Team V M), Supports M X φ

/-- Mutual semantic equivalence `φ ≡ ψ` (`{φ} ⊨ ψ` and `{ψ} ⊨ φ`) across models in `Type z`. -/
def FormulaEquiv {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (φ ψ : InqBTeFormula L V) : Prop :=
  Entails.{u, v, w, z} {φ} ψ ∧ Entails.{u, v, w, z} {ψ} φ

@[simp, grind =] lemma formulaEquiv_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    {φ ψ : InqBTeFormula L V} :
    FormulaEquiv.{u, v, w, z} φ ψ ↔
      ∀ (M : Type z) [Nonempty M] [L.Structure M] (X : FirstOrder.Team V M),
        Supports M X φ ↔ Supports M X ψ := by
  simp only [FormulaEquiv, Entails, Set.mem_singleton_iff, forall_eq]
  exact ⟨fun ⟨h₁, h₂⟩ M _ _ X ↦ ⟨h₁ M X, h₂ M X⟩,
    fun h ↦ ⟨fun M _ _ X ↦ (h M X).mp, fun M _ _ X ↦ (h M X).mpr⟩⟩

/-- Satisfiability of a set of formulas `Φ` in `InqBTe` (with respect to nonempty teams). -/
def IsSatisfiable {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (Φ : Set (InqBTeFormula L V)) : Prop :=
  ∃ (M : Type z) (_ : Nonempty M) (_ : L.Structure M) (X : FirstOrder.Team V M),
    X.Nonempty ∧ ∀ φ ∈ Φ, Supports M X φ

/-! ### 3. Persistency, Empty-Team Property, and Locality (Propositions 1–3) -/

/-- **Proposition 1 (Persistency)**: support in `InqBTe` is downward closed under subteams. -/
theorem Supports.anti {L : Language.{u, v}} {V : Type w} [DecidableEq V] {M : Type z}
    [L.Structure M] {X Y : FirstOrder.Team V M} {φ : InqBTeFormula L V}
    (h : Supports M X φ) (hYX : Y ⊆ X) : Supports M Y φ := by
  induction φ generalizing X Y with
  | atom a => exact fun g hg ↦ h g (hYX hg)
  | bot => exact Set.subset_empty_iff.mp (h ▸ hYX)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hYX, ih₂ h.2 hYX⟩
  | orI _ _ ih₁ ih₂ => exact h.elim (fun h₁ ↦ Or.inl (ih₁ h₁ hYX)) (fun h₂ ↦ Or.inr (ih₂ h₂ hYX))
  | imp _ _ _ _ => exact fun Z hZY hZφ ↦ h Z (hZY.trans hYX) hZφ
  | allConst x _ ih => exact fun d ↦ ih (h d) (teamUpdateConst_mono hYX x d)
  | exInq x _ ih =>
    rcases h with ⟨d, hd⟩
    exact ⟨d, ih hd (teamUpdateConst_mono hYX x d)⟩
  | allRange x _ ih => exact ih h (teamUpdateUniv_mono hYX x)

/-- **Proposition 2 (Empty team property)**: every `InqBTe` formula is supported by `∅`. -/
@[simp] theorem supports_empty {L : Language.{u, v}} {V : Type w} [DecidableEq V] (M : Type z)
    [Nonempty M] [L.Structure M] (φ : InqBTeFormula L V) : Supports M ∅ φ := by
  induction φ with
  | atom _ => simp
  | bot => rfl
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | orI _ _ ih₁ _ => exact Or.inl ih₁
  | imp _ _ _ ih₂ => exact fun _ hY _ ↦ (Set.subset_empty_iff.mp hY).symm ▸ ih₂
  | allConst x _ ih => intro d; simpa [teamUpdateConst_empty] using ih
  | exInq x _ ih =>
    rcases ‹Nonempty M› with ⟨d⟩
    exact ⟨d, by simpa [teamUpdateConst_empty] using ih⟩
  | allRange x _ ih => simpa [teamUpdateUniv_empty] using ih

private lemma restrictTeam_insert_updateConst {V : Type w} [DecidableEq V] {M : Type z}
    {X Y : FirstOrder.Team V M} {U : Set V}
    (hXY : restrictTeam X U = restrictTeam Y U) (x : V) (d : M) :
    restrictTeam (teamUpdateConst X x d) (insert x U) =
      restrictTeam (teamUpdateConst Y x d) (insert x U) := by
  ext f
  simp only [mem_restrictTeam_iff, mem_teamUpdateConst_iff]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    obtain ⟨g', hg', hgg'⟩ : ∃ g' ∈ Y, (fun u : U ↦ g' u.1) = (fun u : U ↦ g u.1) :=
      (Set.ext_iff.mp hXY (fun u : U ↦ g u.1)).mp ⟨g, hg, rfl⟩
    refine ⟨Function.update g' x d, ⟨g', hg', rfl⟩, ?_⟩
    funext ⟨v, hv⟩
    by_cases hvx : v = x
    · subst hvx; simp
    · simp only [Function.update_of_ne hvx]
      have hvU : v ∈ U := (Set.mem_insert_iff.mp hv).resolve_left hvx
      exact congrFun hgg' ⟨v, hvU⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    obtain ⟨g', hg', hgg'⟩ : ∃ g' ∈ X, (fun u : U ↦ g' u.1) = (fun u : U ↦ g u.1) :=
      (Set.ext_iff.mp hXY (fun u : U ↦ g u.1)).mpr ⟨g, hg, rfl⟩
    refine ⟨Function.update g' x d, ⟨g', hg', rfl⟩, ?_⟩
    funext ⟨v, hv⟩
    by_cases hvx : v = x
    · subst hvx; simp
    · simp only [Function.update_of_ne hvx]
      have hvU : v ∈ U := (Set.mem_insert_iff.mp hv).resolve_left hvx
      exact congrFun hgg' ⟨v, hvU⟩

private lemma restrictTeam_insert_updateUniv {V : Type w} [DecidableEq V] {M : Type z}
    {X Y : FirstOrder.Team V M} {U : Set V}
    (hXY : restrictTeam X U = restrictTeam Y U) (x : V) :
    restrictTeam (teamUpdateUniv X x) (insert x U) =
      restrictTeam (teamUpdateUniv Y x) (insert x U) := by
  ext f
  simp only [mem_restrictTeam_iff, mem_teamUpdateUniv_iff]
  constructor
  · rintro ⟨_, ⟨g, hg, d, rfl⟩, rfl⟩
    obtain ⟨g', hg', hgg'⟩ : ∃ g' ∈ Y, (fun u : U ↦ g' u.1) = (fun u : U ↦ g u.1) :=
      (Set.ext_iff.mp hXY (fun u : U ↦ g u.1)).mp ⟨g, hg, rfl⟩
    refine ⟨Function.update g' x d, ⟨g', hg', d, rfl⟩, ?_⟩
    funext ⟨v, hv⟩
    by_cases hvx : v = x
    · subst hvx; simp
    · simp only [Function.update_of_ne hvx]
      have hvU : v ∈ U := (Set.mem_insert_iff.mp hv).resolve_left hvx
      exact congrFun hgg' ⟨v, hvU⟩
  · rintro ⟨_, ⟨g, hg, d, rfl⟩, rfl⟩
    obtain ⟨g', hg', hgg'⟩ : ∃ g' ∈ X, (fun u : U ↦ g' u.1) = (fun u : U ↦ g u.1) :=
      (Set.ext_iff.mp hXY (fun u : U ↦ g u.1)).mpr ⟨g, hg, rfl⟩
    refine ⟨Function.update g' x d, ⟨g', hg', d, rfl⟩, ?_⟩
    funext ⟨v, hv⟩
    by_cases hvx : v = x
    · subst hvx; simp
    · simp only [Function.update_of_ne hvx]
      have hvU : v ∈ U := (Set.mem_insert_iff.mp hv).resolve_left hvx
      exact congrFun hgg' ⟨v, hvU⟩

/-- **Locality (generalized to any superset `U ⊇ φ.freeVars`)**: support depends only on the
restriction of the team to `U`. -/
theorem supports_congr_restrictTeam_of_subset {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    {M : Type z} [L.Structure M] {X Y : FirstOrder.Team V M} {U : Set V}
    (φ : InqBTeFormula L V) (hU : φ.freeVars ⊆ U)
    (hXY : restrictTeam X U = restrictTeam Y U) :
    Supports M X φ ↔ Supports M Y φ := by
  induction φ generalizing X Y U with
  | atom a =>
    simp only [supports_atom]
    constructor
    · intro h g hg
      obtain ⟨g', hg', hgg'⟩ : ∃ g' ∈ X, (fun u : U ↦ g' u.1) = (fun u : U ↦ g u.1) :=
        (Set.ext_iff.mp hXY (fun u : U ↦ g u.1)).mpr ⟨g, hg, rfl⟩
      exact (a.realize_congr fun v hv ↦ congrFun hgg' ⟨v, hU hv⟩).mp (h g' hg')
    · intro h g hg
      obtain ⟨g', hg', hgg'⟩ : ∃ g' ∈ Y, (fun u : U ↦ g' u.1) = (fun u : U ↦ g u.1) :=
        (Set.ext_iff.mp hXY (fun u : U ↦ g u.1)).mp ⟨g, hg, rfl⟩
      exact (a.realize_congr fun v hv ↦ congrFun hgg' ⟨v, hU hv⟩).mp (h g' hg')
  | bot =>
    simp only [supports_bot]
    have hX : X = ∅ ↔ restrictTeam X U = ∅ := Set.image_eq_empty.symm
    have hY : Y = ∅ ↔ restrictTeam Y U = ∅ := Set.image_eq_empty.symm
    rw [hX, hY, hXY]
  | and φ ψ ih₁ ih₂ =>
    rw [InqBTeFormula.freeVars_and, Set.union_subset_iff] at hU
    rw [supports_and, supports_and, ih₁ hU.1 hXY, ih₂ hU.2 hXY]
  | orI φ ψ ih₁ ih₂ =>
    rw [InqBTeFormula.freeVars_orI, Set.union_subset_iff] at hU
    rw [supports_orI, supports_orI, ih₁ hU.1 hXY, ih₂ hU.2 hXY]
  | imp φ ψ ih₁ ih₂ =>
    rw [InqBTeFormula.freeVars_imp, Set.union_subset_iff] at hU
    simp only [supports_imp]
    constructor
    · intro h W hWY hWφ
      let Z : FirstOrder.Team V M := { g ∈ X | (fun u : U ↦ g u.1) ∈ restrictTeam W U }
      have hZW : restrictTeam Z U = restrictTeam W U := by
        ext f
        simp only [mem_restrictTeam_iff, Z, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨g, ⟨_, hgW⟩, rfl⟩; exact hgW
        · intro hfW
          have hfX : f ∈ restrictTeam X U := hXY.symm ▸ Set.image_mono hWY hfW
          rcases hfX with ⟨g, hgX, rfl⟩
          exact ⟨g, ⟨hgX, hfW⟩, rfl⟩
      exact (ih₂ hU.2 hZW).mp (h Z (fun _ hg ↦ hg.1) ((ih₁ hU.1 hZW).mpr hWφ))
    · intro h W hWX hWφ
      let Z : FirstOrder.Team V M := { g ∈ Y | (fun u : U ↦ g u.1) ∈ restrictTeam W U }
      have hZW : restrictTeam Z U = restrictTeam W U := by
        ext f
        simp only [mem_restrictTeam_iff, Z, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨g, ⟨_, hgW⟩, rfl⟩; exact hgW
        · intro hfW
          have hfY : f ∈ restrictTeam Y U := hXY ▸ Set.image_mono hWX hfW
          rcases hfY with ⟨g, hgY, rfl⟩
          exact ⟨g, ⟨hgY, hfW⟩, rfl⟩
      exact (ih₂ hU.2 hZW).mp (h Z (fun _ hg ↦ hg.1) ((ih₁ hU.1 hZW).mpr hWφ))
  | allConst x φ ih =>
    have hU' : φ.freeVars ⊆ insert x U := by
      intro v hv
      by_cases hvx : v = x
      · exact hvx ▸ Set.mem_insert x U
      · exact Set.mem_insert_of_mem x (hU ⟨hv, hvx⟩)
    simp only [supports_allConst]
    exact forall_congr' fun d ↦ ih hU' (restrictTeam_insert_updateConst hXY x d)
  | exInq x φ ih =>
    have hU' : φ.freeVars ⊆ insert x U := by
      intro v hv
      by_cases hvx : v = x
      · exact hvx ▸ Set.mem_insert x U
      · exact Set.mem_insert_of_mem x (hU ⟨hv, hvx⟩)
    simp only [supports_exInq]
    exact exists_congr fun d ↦ ih hU' (restrictTeam_insert_updateConst hXY x d)
  | allRange x φ ih =>
    have hU' : φ.freeVars ⊆ insert x U := by
      intro v hv
      by_cases hvx : v = x
      · exact hvx ▸ Set.mem_insert x U
      · exact Set.mem_insert_of_mem x (hU ⟨hv, hvx⟩)
    simp only [supports_allRange]
    exact ih hU' (restrictTeam_insert_updateUniv hXY x)

/-- **Proposition 3 (Locality)**: if `X|_{FV(φ)} = Y|_{FV(φ)}`, then `M ⊨_X φ ↔ M ⊨_Y φ`. -/
theorem supports_congr_restrictTeam {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    {M : Type z} [L.Structure M] {X Y : FirstOrder.Team V M} (φ : InqBTeFormula L V)
    (hXY : restrictTeam X φ.freeVars = restrictTeam Y φ.freeVars) :
    Supports M X φ ↔ Supports M Y φ :=
  supports_congr_restrictTeam_of_subset φ Set.Subset.rfl hXY

/-- Any two nonempty teams agree on every sentence (`φ.freeVars = ∅`). -/
theorem supports_sentence_iff_of_nonempty {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    {M : Type z} [L.Structure M] {φ : InqBTeFormula L V} (hSent : φ.freeVars = ∅)
    {X Y : FirstOrder.Team V M} (hX : X.Nonempty) (hY : Y.Nonempty) :
    Supports M X φ ↔ Supports M Y φ := by
  refine supports_congr_restrictTeam φ ?_
  rw [hSent]
  ext f
  simp only [mem_restrictTeam_iff]
  constructor
  · rintro ⟨_, _, rfl⟩
    rcases hY with ⟨g, hg⟩
    exact ⟨g, hg, funext fun u ↦ False.elim u.2⟩
  · rintro ⟨_, _, rfl⟩
    rcases hX with ⟨g, hg⟩
    exact ⟨g, hg, funext fun u ↦ False.elim u.2⟩

/-- For a sentence, `M ⊨ φ` holds iff `M ⊨_X φ` for any single nonempty team `X`. -/
theorem satisfies_iff_supports_of_nonempty {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    {M : Type z} [L.Structure M] {φ : InqBTeFormula L V} (hSent : φ.freeVars = ∅)
    {X : FirstOrder.Team V M} (hX : X.Nonempty) :
    Satisfies M φ ↔ Supports M X φ :=
  ⟨fun h ↦ h X hX, fun h _ hY ↦ (supports_sentence_iff_of_nonempty hSent hX hY).mp h⟩

/-- Classical behavior of negation on sentences: `M ⊨ ¬φ ↔ ¬(M ⊨ φ)`. -/
theorem satisfies_neg_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    {M : Type z} [Nonempty M] [L.Structure M]
    {φ : InqBTeFormula L V} (hSent : φ.freeVars = ∅) :
    Satisfies M φ.neg ↔ ¬ Satisfies M φ := by
  let g₀ : FirstOrder.Assignment V M := fun _ ↦ Classical.arbitrary M
  have hne : ({g₀} : FirstOrder.Team V M).Nonempty := Set.singleton_nonempty g₀
  have hnegSent : φ.neg.freeVars = ∅ := by simp [InqBTeFormula.neg, hSent]
  rw [satisfies_iff_supports_of_nonempty hnegSent hne,
    satisfies_iff_supports_of_nonempty hSent hne, InqBTeFormula.neg, supports_imp]
  constructor
  · intro h hφ
    exact Set.singleton_ne_empty g₀ (h {g₀} Set.Subset.rfl hφ)
  · intro hnφ Y hY hYφ
    rcases Set.subset_singleton_iff_eq.mp hY with rfl | rfl
    · rfl
    · exact absurd hYφ hnφ

/-! ### 4. Flatness, Classical Fragment, and `{∨i, ∃i}`-Free Collapse
  (Definition 2 & Proposition 4) -/

/-- **Definition 2 (Flatness)**: `φ` is flat if support on `X` reduces to support on all
singleton subteams `{g}` (`g ∈ X`). -/
def IsFlat {L : Language.{u, v}} {V : Type w} [DecidableEq V] (φ : InqBTeFormula L V) : Prop :=
  ∀ (M : Type z) [Nonempty M] [L.Structure M] (X : FirstOrder.Team V M),
    Supports M X φ ↔ ∀ g ∈ X, Supports M {g} φ

private lemma teamUpdateConst_singleton {V : Type w} [DecidableEq V] {M : Type z}
    (g : FirstOrder.Assignment V M) (x : V) (d : M) :
    teamUpdateConst ({g} : FirstOrder.Team V M) x d = {Function.update g x d} := by
  ext g'; simp [teamUpdateConst]

/-- **Proposition 4 (part 1)**: on singleton teams `{g}`, support for classical formulas coincides
with Tarskian truth relative to `g`. -/
theorem supports_singleton_classical_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    {M : Type z} [Nonempty M] [L.Structure M] (g : FirstOrder.Assignment V M)
    (φ : ClassicalFormula L V) :
    Supports M {g} φ.toInqBTe ↔ φ.Realize g := by
  induction φ generalizing g with
  | atom a => simp
  | bot => simp [Set.singleton_ne_empty]
  | and φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
    rw [ClassicalFormula.toInqBTe_imp, supports_imp, ClassicalFormula.realize_imp]
    constructor
    · intro h hφ
      exact (ih₂ g).mp (h {g} Set.Subset.rfl ((ih₁ g).mpr hφ))
    · intro h Y hY hYφ
      rcases Set.subset_singleton_iff_eq.mp hY with rfl | rfl
      · exact supports_empty M _
      · exact (ih₂ g).mpr (h ((ih₁ g).mp hYφ))
  | all x φ ih =>
    simp [teamUpdateConst_singleton, ih]

/-- **Proposition 4 (part 2)**: every classical formula is flat. -/
theorem isFlat_classical {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (φ : ClassicalFormula L V) : IsFlat.{u, v, w, z} φ.toInqBTe := by
  intro M _ _ X
  induction φ generalizing X with
  | atom a => simp
  | bot =>
    simp only [ClassicalFormula.toInqBTe_bot, supports_bot, Set.singleton_ne_empty, imp_false]
    exact ⟨fun h g hg ↦ by subst h; exact False.elim hg,
      fun h ↦ Set.eq_empty_of_forall_notMem h⟩
  | and φ ψ ih₁ ih₂ =>
    rw [ClassicalFormula.toInqBTe_and, supports_and, ih₁, ih₂]
    exact ⟨fun ⟨h₁, h₂⟩ g hg ↦ ⟨h₁ g hg, h₂ g hg⟩,
      fun h ↦ ⟨fun g hg ↦ (h g hg).1, fun g hg ↦ (h g hg).2⟩⟩
  | imp φ ψ ih₁ ih₂ =>
    rw [ClassicalFormula.toInqBTe_imp, supports_imp]
    constructor
    · intro h g hg Y hYg hYφ
      exact h Y (hYg.trans (Set.singleton_subset_iff.mpr hg)) hYφ
    · intro h Y hYX hYφ
      rw [ih₂]
      intro g hgY
      have hgX : g ∈ X := hYX hgY
      exact h g hgX {g} Set.Subset.rfl ((ih₁ Y).mp hYφ g hgY)
  | all x φ ih =>
    rw [ClassicalFormula.toInqBTe_all, supports_allConst]
    constructor
    · intro h g hg d
      have hsub := (ih (teamUpdateConst X x d)).mp (h d) (Function.update g x d)
        (Set.mem_image_of_mem _ hg)
      rwa [teamUpdateConst_singleton]
    · intro h d
      rw [ih]
      rintro _ ⟨g, hg, rfl⟩
      simpa [teamUpdateConst_singleton] using h g hg d

/-- **Proposition 4 (part 3)**: for classical formulas, support at a team `X` coincides with
Tarskian truth relative to each `g ∈ X`. -/
theorem supports_classical_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    {M : Type z} [L.Structure M] (X : FirstOrder.Team V M)
    (φ : ClassicalFormula L V) :
    Supports M X φ.toInqBTe ↔ ∀ g ∈ X, φ.Realize g := by
  induction φ generalizing X with
  | atom a => simp
  | bot =>
    simp only [ClassicalFormula.toInqBTe_bot, supports_bot, ClassicalFormula.realize_bot,
      imp_false]
    exact ⟨fun h g hg ↦ by subst h; exact False.elim hg,
      fun h ↦ Set.eq_empty_of_forall_notMem h⟩
  | and φ ψ ih₁ ih₂ =>
    rw [ClassicalFormula.toInqBTe_and, supports_and, ih₁, ih₂]
    simp only [ClassicalFormula.realize_and]
    exact ⟨fun ⟨h₁, h₂⟩ g hg ↦ ⟨h₁ g hg, h₂ g hg⟩,
      fun h ↦ ⟨fun g hg ↦ (h g hg).1, fun g hg ↦ (h g hg).2⟩⟩
  | imp φ ψ ih₁ ih₂ =>
    rw [ClassicalFormula.toInqBTe_imp, supports_imp]
    simp only [ClassicalFormula.realize_imp, ih₁, ih₂]
    constructor
    · intro h g hg hφ
      exact h {g} (Set.singleton_subset_iff.mpr hg) (by simpa using hφ) g rfl
    · intro h Y hYX hYφ g hgY
      exact h g (hYX hgY) (hYφ g hgY)
  | all x φ ih =>
    rw [ClassicalFormula.toInqBTe_all, supports_allConst]
    simp only [ClassicalFormula.realize_all, ih, mem_teamUpdateConst_iff, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
    exact ⟨fun h g hg d ↦ h d g hg, fun h d g hg ↦ h g hg d⟩

/-- Reverses a bound-variable tuple `xs` onto assignment `g` along variable list `ctx`. -/
def envRev {V : Type w} [DecidableEq V] {M : Type z} :
    ∀ (ctx : List V), (V → M) → (Fin ctx.length → M) → V → M
  | [], g, _ => g
  | x :: ctx, g, xs =>
    Function.update (envRev ctx g (fun i ↦ xs i.castSucc)) x (xs (Fin.last ctx.length))

/-- Maps variables in `V` to free `V` or bound `Fin ctx.length` indices under `ctx`. -/
def varToBound {V : Type w} [DecidableEq V] :
    ∀ (ctx : List V), V → V ⊕ Fin ctx.length
  | [], v => Sum.inl v
  | x :: ctx, v =>
    if v = x then Sum.inr (Fin.last ctx.length) else (varToBound ctx v).map id Fin.castSucc

private lemma realize_varToBound {L : Language.{u, v}} {V : Type w} [DecidableEq V] {M : Type z}
    [L.Structure M] (ctx : List V) (g : V → M) (xs : Fin ctx.length → M) (t : L.Term V) :
    (t.relabel (varToBound ctx)).realize (Sum.elim g xs) = t.realize (envRev ctx g xs) := by
  induction t with
  | var v =>
    induction ctx with
    | nil => rfl
    | cons x ctx ih =>
      simp only [Term.realize_relabel, Function.comp_apply, Term.realize_var, varToBound, envRev]
      split_ifs with hvx
      · subst hvx; simp
      · have ih' := ih (fun i ↦ xs i.castSucc)
        simp only [Term.realize_relabel, Function.comp_apply, Term.realize_var] at ih'
        rw [Function.update_of_ne hvx, ← ih']
        cases varToBound ctx v <;> simp
  | func f ts ih =>
    simp only [Term.realize_relabel, Term.realize_func]
    congr 1; funext i
    simpa [Term.realize_relabel] using ih i

/-- Translates a `ClassicalFormula L V` into Mathlib's `L.BoundedFormula V ctx.length`. -/
def ClassicalFormula.toBoundedFormula {L : Language.{u, v}} {V : Type w} [DecidableEq V] :
    ∀ (ctx : List V), ClassicalFormula L V → L.BoundedFormula V ctx.length
  | ctx, .atom (.equal t₁ t₂) =>
    .equal (t₁.relabel (varToBound ctx)) (t₂.relabel (varToBound ctx))
  | ctx, .atom (.rel R ts) => .rel R (fun i ↦ (ts i).relabel (varToBound ctx))
  | _, .bot => .falsum
  | ctx, .and φ ψ => (toBoundedFormula ctx φ) ⊓ (toBoundedFormula ctx ψ)
  | ctx, .imp φ ψ => (toBoundedFormula ctx φ).imp (toBoundedFormula ctx ψ)
  | ctx, .all x φ => (toBoundedFormula (x :: ctx) φ).all

/-- Translates a `ClassicalFormula L V` into Mathlib's `L.Formula V`. -/
def ClassicalFormula.toFOFormula {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (φ : ClassicalFormula L V) : L.Formula V :=
  φ.toBoundedFormula []

theorem ClassicalFormula.realize_toBoundedFormula {L : Language.{u, v}} {V : Type w}
    [DecidableEq V] {M : Type z} [L.Structure M] (ctx : List V) (g : V → M)
    (xs : Fin ctx.length → M) (φ : ClassicalFormula L V) :
    (φ.toBoundedFormula ctx).Realize g xs ↔ φ.Realize (envRev ctx g xs) := by
  induction φ generalizing ctx xs with
  | atom a =>
    cases a with
    | equal t₁ t₂ =>
      simp only [toBoundedFormula, BoundedFormula.Realize, ClassicalFormula.realize_atom,
        Atom.realize_equal]
      rw [realize_varToBound, realize_varToBound]
    | rel R ts =>
      simp only [toBoundedFormula, BoundedFormula.Realize, ClassicalFormula.realize_atom,
        Atom.realize_rel]
      exact iff_of_eq (congrArg (Structure.RelMap R)
        (funext fun i ↦ realize_varToBound ctx g xs (ts i)))
  | bot => rfl
  | and φ ψ ih₁ ih₂ => simp [toBoundedFormula, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp [toBoundedFormula, ih₁, ih₂]
  | all x φ ih =>
    simp only [toBoundedFormula, BoundedFormula.realize_all, ClassicalFormula.realize_all]
    refine forall_congr' fun a ↦ ?_
    rw [ih (x :: ctx) (Fin.snoc xs a)]
    simp [envRev]

/-- Tarskian realization of `φ.toFOFormula` in Mathlib coincides with `φ.Realize`. -/
@[simp, grind =] theorem ClassicalFormula.realize_toFOFormula {L : Language.{u, v}} {V : Type w}
    [DecidableEq V] {M : Type z} [L.Structure M] (g : V → M) (φ : ClassicalFormula L V) :
    φ.toFOFormula.Realize g ↔ φ.Realize g := by
  have h := φ.realize_toBoundedFormula [] g Fin.elim0
  have hdef : (default : Fin 0 → M) = Fin.elim0 := Subsingleton.elim _ _
  have henv : envRev ([] : List V) g Fin.elim0 = g := rfl
  change (φ.toBoundedFormula []).Realize g (default : Fin 0 → M) ↔ _
  rw [hdef, h, henv]

/-- **Proposition 4 (part 4)**: for a classical sentence, `Satisfies M φ.toInqBTe` coincides with
Tarskian satisfaction of `φ.toFOFormula` in `M`. -/
theorem satisfies_classicalSentence_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    {M : Type z} [Nonempty M] [L.Structure M] {φ : ClassicalFormula L V}
    (hSent : φ.freeVars = ∅) (g₀ : V → M) :
    Satisfies M φ.toInqBTe ↔ φ.toFOFormula.Realize g₀ := by
  rw [satisfies_iff_supports_of_nonempty (by simpa using hSent) (Set.singleton_nonempty g₀),
    supports_singleton_classical_iff, ClassicalFormula.realize_toFOFormula]

/-- Conservative extension for entailment on classical formulas: team entailment coincides with
Tarskian entailment across all models and assignments. -/
theorem entails_classical_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (Φ : Set (ClassicalFormula L V)) (ψ : ClassicalFormula L V) :
    Entails.{u, v, w, z} (ClassicalFormula.toInqBTe '' Φ) ψ.toInqBTe ↔
      ∀ (M : Type z) [Nonempty M] [L.Structure M] (g : V → M),
        (∀ φ ∈ Φ, φ.Realize g) → ψ.Realize g := by
  simp only [Entails, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    supports_classical_iff]
  exact ⟨fun h M _ _ g hΦ ↦ h M {g} (fun φ hφ _ hg ↦ (Set.mem_singleton_iff.mp hg) ▸ hΦ φ hφ) g
      (Set.mem_singleton g),
    fun h M _ _ X hX g hg ↦ h M g fun φ hφ ↦ hX φ hφ g hg⟩

/-- Conservative extension for validity on classical formulas: team validity coincides with
Tarskian validity across all models and assignments. -/
theorem isValid_classical_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (φ : ClassicalFormula L V) :
    IsValid.{u, v, w, z} φ.toInqBTe ↔
      ∀ (M : Type z) [Nonempty M] [L.Structure M] (g : V → M), φ.Realize g := by
  simp only [IsValid, supports_classical_iff]
  exact ⟨fun h M _ _ g ↦ h M {g} g (Set.mem_singleton g), fun h M _ _ X g _ ↦ h M g⟩

/-- Conservative extension for equivalence on classical formulas: team equivalence coincides with
Tarskian equivalence across all models and assignments. -/
theorem formulaEquiv_classical_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (φ ψ : ClassicalFormula L V) :
    FormulaEquiv.{u, v, w, z} φ.toInqBTe ψ.toInqBTe ↔
      ∀ (M : Type z) [Nonempty M] [L.Structure M] (g : V → M), φ.Realize g ↔ ψ.Realize g := by
  simp only [formulaEquiv_iff, supports_classical_iff]
  refine ⟨fun h M _ _ g ↦ ?_, fun h M _ _ X ↦ forall₂_congr fun g _ ↦ h M g⟩
  simpa using h M {g}

/-- Collapse of the `{∨i, ∃i}`-free fragment (`InqWT + [x]`): every `{∨i, ∃i}`-free formula of
`InqBTe` is semantically equivalent to a classical formula. -/
theorem exists_classical_equiv_of_isInqFree {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (φ : InqBTeFormula L V) (h : φ.IsInqFree) :
    ∃ ψ : ClassicalFormula L V,
      ∀ (M : Type z) [Nonempty M] [L.Structure M] (X : FirstOrder.Team V M),
        Supports M X φ ↔ Supports M X ψ.toInqBTe := by
  induction φ with
  | atom a => exact ⟨.atom a, fun _ _ _ _ ↦ Iff.rfl⟩
  | bot => exact ⟨.bot, fun _ _ _ _ ↦ Iff.rfl⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    rcases ih₁ h.1 with ⟨ψ₁, hψ₁⟩
    rcases ih₂ h.2 with ⟨ψ₂, hψ₂⟩
    exact ⟨.and ψ₁ ψ₂, fun M _ _ X ↦ by simp [hψ₁ M X, hψ₂ M X]⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rcases ih₁ h.1 with ⟨ψ₁, hψ₁⟩
    rcases ih₂ h.2 with ⟨ψ₂, hψ₂⟩
    exact ⟨.imp ψ₁ ψ₂, fun M _ _ X ↦ by
      simp only [supports_imp, ClassicalFormula.toInqBTe_imp]
      exact forall₂_congr fun Y _ ↦ imp_congr (hψ₁ M Y) (hψ₂ M Y)⟩
  | allConst x φ₁ ih =>
    rcases ih h with ⟨ψ₁, hψ₁⟩
    exact ⟨.all x ψ₁, fun M _ _ X ↦ by simp [hψ₁ M]⟩
  | allRange x φ₁ ih =>
    rcases ih h with ⟨ψ₁, hψ₁⟩
    refine ⟨.all x ψ₁, fun M _ _ X ↦ ?_⟩
    rw [supports_allRange, ClassicalFormula.toInqBTe_all, supports_allConst]
    simp only [hψ₁ M, supports_classical_iff, mem_teamUpdateUniv_iff, mem_teamUpdateConst_iff,
      forall_exists_index, and_imp]
    constructor
    · intro hU d _ g hg rfl; exact hU _ g hg d rfl
    · intro hC _ g hg d rfl; exact hC d _ g hg rfl
  | orI _ _ => exact False.elim h
  | exInq _ _ => exact False.elim h

/-! ### 5. Question-Mark, Value Questions `λt`, and Dependence Atoms `=(xs, y)` -/

/-- Support of `?α` for a classical formula `α`: `α` has the same truth value across `X`. -/
theorem supports_qmark_classical_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    {M : Type z} [L.Structure M] (X : FirstOrder.Team V M)
    (α : ClassicalFormula L V) :
    Supports M X (InqBTeFormula.qmark α.toInqBTe) ↔
      (∀ g ∈ X, α.Realize g) ∨ (∀ g ∈ X, ¬ α.Realize g) := by
  simp only [InqBTeFormula.qmark, InqBTeFormula.neg, supports_orI, supports_imp, supports_bot,
    supports_classical_iff]
  refine or_congr_right ⟨fun h g hg hα ↦ ?_, fun h Y hYX hY ↦ ?_⟩
  · exact Set.singleton_ne_empty g (h {g} (Set.singleton_subset_iff.mpr hg) (by simpa using hα))
  · exact Set.eq_empty_of_forall_notMem fun g hgY ↦ h g (hYX hgY) (hY g hgY)

/-- Support of a value question `λt := ∀x ?(x = t)` when `x ∉ termVars t`: `t` is constant
throughout `X`. -/
theorem supports_valueQuestion_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    {M : Type z} [L.Structure M] (X : FirstOrder.Team V M)
    (t : L.Term V) {x : V} (hx : x ∉ termVars t) :
    SupportsBT M X (InqBTFormula.valueQuestion t x) ↔
      ∀ g ∈ X, ∀ g' ∈ X, t.realize g = t.realize g' := by
  rw [supportsBT_def, InqBTFormula.valueQuestion]
  let eqAtom : ClassicalFormula L V := .atom (.equal (.var x) t)
  change Supports M X (.allConst x (InqBTeFormula.qmark eqAtom.toInqBTe)) ↔ _
  simp only [supports_allConst, supports_qmark_classical_iff, eqAtom,
    ClassicalFormula.realize_atom, Atom.realize_equal, Term.realize_var,
    mem_teamUpdateConst_iff, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Function.update_self]
  have ht : ∀ (g : V → M) (d : M), t.realize (Function.update g x d) = t.realize g := by
    intro g d
    exact realize_term_congr t fun v hv ↦
      Function.update_of_ne (fun hvx : v = x ↦ hx (hvx ▸ hv)) d g
  simp only [ht]
  constructor
  · intro h g hg g' hg'
    rcases h (t.realize g) with h₁ | h₂
    · exact h₁ g' hg'
    · exact False.elim (h₂ g hg rfl)
  · intro h d
    rcases X.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
    · exact Or.inl fun _ h ↦ False.elim h
    · by_cases hd : d = t.realize g₀
      · exact Or.inl fun g hg ↦ hd.trans (h g₀ hg₀ g hg)
      · exact Or.inr fun g hg hdg ↦ hd (hdg.trans (h g hg g₀ hg₀))

/-- Alternative characterization of value questions via `∃i x (x = t)` over nonempty models:
`M ⊨_X ∃i x (x = t)` holds iff `t` is constant throughout `X` (hence equivalent to `λt`). -/
theorem supports_exInq_eq_iff_valueQuestion {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    {M : Type z} [Nonempty M] [L.Structure M] (X : FirstOrder.Team V M)
    (t : L.Term V) {x : V} (hx : x ∉ termVars t) :
    SupportsBT M X (.exInq x (.atom (.equal (.var x) t))) ↔
      ∀ g ∈ X, ∀ g' ∈ X, t.realize g = t.realize g' := by
  rw [supportsBT_def, InqBTFormula.toInqBTe_exInq, InqBTFormula.toInqBTe_atom, supports_exInq]
  simp only [supports_atom, Atom.realize_equal, Term.realize_var, mem_teamUpdateConst_iff,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Function.update_self]
  have ht : ∀ (g : V → M) (d : M), t.realize (Function.update g x d) = t.realize g := fun g d ↦
    realize_term_congr t fun v hv ↦ Function.update_of_ne (fun hvx : v = x ↦ hx (hvx ▸ hv)) d g
  simp only [ht]
  constructor
  · rintro ⟨d, hd⟩ g hg g' hg'
    exact (hd g hg).symm.trans (hd g' hg')
  · intro h
    rcases X.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
    · exact ⟨Classical.arbitrary M, fun _ hg ↦ False.elim hg⟩
    · exact ⟨t.realize g₀, fun g hg ↦ h g₀ hg₀ g hg⟩

private lemma supports_andList_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    {M : Type z} [L.Structure M] (X : FirstOrder.Team V M)
    (φs : List (InqBTFormula L V)) :
    SupportsBT M X (InqBTFormula.andList φs) ↔ ∀ φ ∈ φs, SupportsBT M X φ := by
  induction φs with
  | nil =>
    simp [supportsBT_def, InqBTFormula.andList, InqBTFormula.neg]
  | cons φ rest ih =>
    cases rest with
    | nil => simp [InqBTFormula.andList]
    | cons ψ tail =>
      rw [supportsBT_def, InqBTFormula.andList, InqBTFormula.toInqBTe_and, supports_and,
        ← supportsBT_def, ← supportsBT_def, ih]
      simp [List.mem_cons]

/-- Support of the dependence atom abbreviation `=(xs, y)` coincides with
`FirstOrder.Team.ModelsDep`. -/
theorem supports_depAtom_iff_modelsDep (L : Language.{u, v}) {V : Type w} [DecidableEq V]
    {M : Type z} [L.Structure M] (X : FirstOrder.Team V M)
    (xs : List V) (y : V) {z : V} (hz_xs : z ∉ xs) (hz_y : z ≠ y) :
    SupportsBT M X (InqBTFormula.depAtom (L := L) xs y z) ↔ X.ModelsDep xs [y] := by
  rw [supportsBT_def, InqBTFormula.depAtom, InqBTFormula.toInqBTe_imp, supports_imp]
  have h_and : ∀ Y : FirstOrder.Team V M,
      Supports M Y (InqBTFormula.andList
        (xs.map fun x ↦ InqBTFormula.valueQuestion (L := L) (.var x) z)).toInqBTe ↔
        ∀ x ∈ xs, ∀ g ∈ Y, ∀ g' ∈ Y, g x = g' x := by
    intro Y
    change SupportsBT M Y _ ↔ _
    rw [supports_andList_iff]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun x hx ↦ ?_
    have hzx : z ∉ termVars (.var x : L.Term V) := by
      simp only [termVars_var, Set.mem_singleton_iff]
      exact fun h ↦ hz_xs (h ▸ hx)
    simpa using supports_valueQuestion_iff (L := L) Y (.var x) hzx
  have h_y : ∀ Y : FirstOrder.Team V M,
      Supports M Y (InqBTFormula.valueQuestion (L := L) (.var y) z).toInqBTe ↔
        ∀ g ∈ Y, ∀ g' ∈ Y, g y = g' y := by
    intro Y
    have hzy : z ∉ termVars (.var y : L.Term V) := by
      simp only [termVars_var, Set.mem_singleton_iff]; exact hz_y
    simpa [supportsBT_def] using supports_valueQuestion_iff (L := L) Y (.var y) hzy
  simp only [h_and, h_y]
  change (∀ Y ⊆ X, (∀ x ∈ xs, ∀ g ∈ Y, ∀ g' ∈ Y, g x = g' x) → ∀ g ∈ Y, ∀ g' ∈ Y, g y = g' y) ↔
    ∀ s ∈ X, ∀ s' ∈ X, FirstOrder.evalTuple s xs = FirstOrder.evalTuple s' xs →
      FirstOrder.evalTuple s [y] = FirstOrder.evalTuple s' [y]
  simp only [FirstOrder.evalTuple_eq_iff, List.mem_singleton, forall_eq]
  constructor
  · intro h g hg g' hg' hxs
    exact h {g, g'} (Set.pair_subset hg hg')
      (fun x hx a ha b hb ↦ by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · exact hxs x hx
        · exact (hxs x hx).symm
        · rfl)
      g (Set.mem_insert _ _) g' (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · intro h Y hYX hxs g hg g' hg'
    exact h g (hYX hg) g' (hYX hg') fun x hx ↦ hxs x hx g hg g' hg'

end Papers.arxiv_2603_08646
