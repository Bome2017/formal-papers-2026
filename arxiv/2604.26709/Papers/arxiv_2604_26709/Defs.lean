module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Isabel, Enric Rodríguez-Carbonell,
   Clara Rodríguez-Núñez, Albert Rubio, "An Effective Orchestral Approach to Satisfiability
   Modulo Prime Fields", arXiv:2604.26709, https://arxiv.org/abs/2604.26709. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Defs

/-!
# Core Prime-Field SMT Semantics (`arXiv:2604.26709`, §2–§3)

Core semantic carriers and DPLL(T) interface definitions for the theory of polynomial
equations and disequations over a prime field `ZMod p`, reusing
`Cslib.Logic.PL.{Literal, Clause, CNF}` from `CslibFrontier.Logics.Propositional.CNF`
and `MvPolynomial σ (ZMod p)` from `Mathlib`.

## Main definitions

- `PolyLit σ p`, `PolyClause σ p`, `PolyCNF σ p`: polynomial literals (`f = 0` or `f ≠ 0`),
  clauses, and CNF formulas over `MvPolynomial σ (ZMod p)`.
- `theoryVal`: Boolean valuation of polynomial atoms induced by a `ZMod p`-assignment.
- `SatLit`, `SatConj`, `SatClause`, `SatCNF`: satisfaction predicates over `ZMod p`.
- `IsConflictExplanation`, `IsPropagationExplanation`, `IsClauseExplanation`: DPLL(T)
  explanation soundness predicates (`main.tex:254-258`).
- `negateClause`, `impClause`: conflict and theory-propagation clauses for DPLL(T).
- `SolverVerdict`: theory-solver verdict (`sat`, `unsat`, `unknown`).

## Main results

- `satLit_iff_eval_theoryVal`, `satClause_iff_eval_theoryVal`, `satCNF_iff_eval_theoryVal`:
  exact correspondence with propositional CNF evaluation in `CslibFrontier`.
- `satCNF_append_conflict_iff`, `satCNF_append_clauseLemma_iff`: learning sound theory
  conflict or implication clauses preserves the exact set of `ZMod p`-models.
- `unsat_of_cnf_unsat_with_sound_lemmas`: DPLL(T) refutation soundness.
-/

public section

namespace Papers.arxiv_2604_26709

open Cslib.Logic.PL

/-- A polynomial theory literal over `ZMod p`: `(f, true)` represents the equation `f = 0`,
and `(f, false)` represents the disequation `f ≠ 0` (`main.tex:268`). -/
public abbrev PolyLit (σ : Type*) (p : ℕ) : Type _ :=
  Cslib.Logic.PL.Literal (MvPolynomial σ (ZMod p))

/-- A clause (disjunction) of polynomial literals over `ZMod p`. -/
public abbrev PolyClause (σ : Type*) (p : ℕ) : Type _ :=
  Cslib.Logic.PL.Clause (MvPolynomial σ (ZMod p))

/-- A CNF formula (conjunction of clauses) over polynomial literals in `ZMod p`. -/
public abbrev PolyCNF (σ : Type*) (p : ℕ) : Type _ :=
  Cslib.Logic.PL.CNF (MvPolynomial σ (ZMod p))

/-- Construct the polynomial equation literal `f = 0`. -/
@[expose] public def eqZeroLit {σ : Type*} {p : ℕ}
    (f : MvPolynomial σ (ZMod p)) : PolyLit σ p :=
  (f, true)

/-- Construct the polynomial disequation literal `f ≠ 0`. -/
@[expose] public def neZeroLit {σ : Type*} {p : ℕ}
    (f : MvPolynomial σ (ZMod p)) : PolyLit σ p :=
  (f, false)

/-- Construct the variable equality literal `x - y = 0`. -/
@[expose] public noncomputable def varEqLit {σ : Type*} {p : ℕ} (x y : σ) : PolyLit σ p :=
  eqZeroLit (MvPolynomial.X x - MvPolynomial.X y)

/-- Construct the variable disequality literal `x - y ≠ 0`. -/
@[expose] public noncomputable def varNeLit {σ : Type*} {p : ℕ} (x y : σ) : PolyLit σ p :=
  neZeroLit (MvPolynomial.X x - MvPolynomial.X y)

/-- Construct the domain equality literal `x - k = 0` (`x = k`). -/
@[expose] public noncomputable def domEqLit {σ : Type*} {p : ℕ} (x : σ) (k : ZMod p) :
    PolyLit σ p :=
  eqZeroLit (MvPolynomial.X x - MvPolynomial.C k)

/-- Construct the domain disequality literal `x - k ≠ 0` (`x ≠ k`). -/
@[expose] public noncomputable def domNeLit {σ : Type*} {p : ℕ} (x : σ) (k : ZMod p) :
    PolyLit σ p :=
  neZeroLit (MvPolynomial.X x - MvPolynomial.C k)

/-- Boolean valuation of polynomial atoms induced by an assignment `α : σ → ZMod p`. -/
public noncomputable def theoryVal {σ : Type*} {p : ℕ} (α : σ → ZMod p) :
    MvPolynomial σ (ZMod p) → Bool := by
  classical
  exact fun f ↦ decide (MvPolynomial.eval α f = 0)

/-- Satisfaction of a polynomial literal under assignment `α : σ → ZMod p`. -/
public def SatLit {σ : Type*} {p : ℕ} (α : σ → ZMod p) (ℓ : PolyLit σ p) : Prop :=
  if ℓ.2 then MvPolynomial.eval α ℓ.1 = 0 else MvPolynomial.eval α ℓ.1 ≠ 0

/-- Satisfaction of a conjunction (list) of polynomial literals under `α`. -/
public def SatConj {σ : Type*} {p : ℕ} (α : σ → ZMod p) (A : List (PolyLit σ p)) : Prop :=
  ∀ ℓ ∈ A, SatLit α ℓ

/-- Satisfaction of a polynomial clause (disjunction) under `α`. -/
public def SatClause {σ : Type*} {p : ℕ} (α : σ → ZMod p) (c : PolyClause σ p) : Prop :=
  ∃ ℓ ∈ c, SatLit α ℓ

/-- Satisfaction of a polynomial CNF formula under `α`. -/
public def SatCNF {σ : Type*} {p : ℕ} (α : σ → ZMod p) (φ : PolyCNF σ p) : Prop :=
  ∀ c ∈ φ, SatClause α c

/-- Satisfiability of a conjunction of polynomial literals over `ZMod p`. -/
public def ConjSat {σ : Type*} {p : ℕ} (A : List (PolyLit σ p)) : Prop :=
  ∃ α : σ → ZMod p, SatConj α A

/-- Satisfiability of a polynomial CNF formula over `ZMod p`. -/
public def CNFSat {σ : Type*} {p : ℕ} (φ : PolyCNF σ p) : Prop :=
  ∃ α : σ → ZMod p, SatCNF α φ

/-- Semantic entailment of a polynomial literal by a conjunction of literals (`E ⊨ ℓ`). -/
public def ConjEntailsLit {σ : Type*} {p : ℕ}
    (E : List (PolyLit σ p)) (ℓ : PolyLit σ p) : Prop :=
  ∀ α : σ → ZMod p, SatConj α E → SatLit α ℓ

/-- Semantic entailment of a polynomial clause by a conjunction of literals (`E ⊨ C`). -/
public def ConjEntailsClause {σ : Type*} {p : ℕ}
    (E : List (PolyLit σ p)) (C : PolyClause σ p) : Prop :=
  ∀ α : σ → ZMod p, SatConj α E → SatClause α C

/-- A conflict explanation for an asserted literal list `A` is an inconsistent subset `E ⊆ A`
(`main.tex:255-256`). -/
public def IsConflictExplanation {σ : Type*} {p : ℕ}
    (A E : List (PolyLit σ p)) : Prop :=
  (∀ ℓ ∈ E, ℓ ∈ A) ∧ ¬ ConjSat E

/-- A propagation explanation for `ℓ` from asserted literals `A` is a subset `E ⊆ A`
such that `E ⊨ ℓ` (`main.tex:256-258`). -/
public def IsPropagationExplanation {σ : Type*} {p : ℕ}
    (A E : List (PolyLit σ p)) (ℓ : PolyLit σ p) : Prop :=
  (∀ e ∈ E, e ∈ A) ∧ ConjEntailsLit E ℓ

/-- A clause explanation for an inferred clause `C` from asserted literals `A` is a subset
`E ⊆ A` such that `E ⊨ C`. -/
public def IsClauseExplanation {σ : Type*} {p : ℕ}
    (A E : List (PolyLit σ p)) (C : PolyClause σ p) : Prop :=
  (∀ e ∈ E, e ∈ A) ∧ ConjEntailsClause E C

/-- Negating a conjunction of literals yields its blocking (conflict) clause `⋁_{ℓ ∈ E} ¬ℓ`. -/
public def negateClause {σ : Type*} {p : ℕ} (E : List (PolyLit σ p)) : PolyClause σ p :=
  E.map Std.Sat.Literal.negate

/-- The implication clause `(⋁_{ℓ ∈ E} ¬ℓ) ∨ C` encoding `E ⟹ C`. -/
public def impClause {σ : Type*} {p : ℕ}
    (E : List (PolyLit σ p)) (C : PolyClause σ p) : PolyClause σ p :=
  negateClause E ++ C

/-- Verdict returned by a prime-field theory solver module (`main.tex:58-60, 235-258`). -/
public inductive SolverVerdict (σ : Type*) (p : ℕ) : Type _
  | sat (model : σ → ZMod p)
  | unsat (explanation : List (PolyLit σ p))
  | unknown

section BasicAPI

variable {σ : Type*} {p : ℕ}

@[simp]
public theorem satLit_eqZeroLit (α : σ → ZMod p) (f : MvPolynomial σ (ZMod p)) :
    SatLit α (eqZeroLit f) ↔ MvPolynomial.eval α f = 0 :=
  Iff.rfl

@[simp]
public theorem satLit_neZeroLit (α : σ → ZMod p) (f : MvPolynomial σ (ZMod p)) :
    SatLit α (neZeroLit f) ↔ MvPolynomial.eval α f ≠ 0 :=
  Iff.rfl

@[simp]
public theorem satLit_varEqLit (α : σ → ZMod p) (x y : σ) :
    SatLit α (varEqLit x y) ↔ α x = α y := by
  simp [varEqLit, eqZeroLit, SatLit, sub_eq_zero]

@[simp]
public theorem satLit_varNeLit (α : σ → ZMod p) (x y : σ) :
    SatLit α (varNeLit x y) ↔ α x ≠ α y := by
  simp [varNeLit, neZeroLit, SatLit, sub_eq_zero]

@[simp]
public theorem satLit_domEqLit (α : σ → ZMod p) (x : σ) (k : ZMod p) :
    SatLit α (domEqLit x k) ↔ α x = k := by
  simp [domEqLit, eqZeroLit, SatLit, sub_eq_zero]

@[simp]
public theorem satLit_domNeLit (α : σ → ZMod p) (x : σ) (k : ZMod p) :
    SatLit α (domNeLit x k) ↔ α x ≠ k := by
  simp [domNeLit, neZeroLit, SatLit, sub_eq_zero]

/-- Characterization of `SatConj` as universal satisfaction over the list. -/
public theorem satConj_iff (α : σ → ZMod p) (A : List (PolyLit σ p)) :
    SatConj α A ↔ ∀ ℓ ∈ A, SatLit α ℓ :=
  Iff.rfl

@[simp]
public theorem satConj_nil (α : σ → ZMod p) : SatConj α ([] : List (PolyLit σ p)) := by
  simp [SatConj]

/-- `SatConj` over a nonempty list decomposes into head and tail satisfaction. -/
public theorem satConj_cons (α : σ → ZMod p) (ℓ : PolyLit σ p) (A : List (PolyLit σ p)) :
    SatConj α (ℓ :: A) ↔ SatLit α ℓ ∧ SatConj α A := by
  simp [SatConj]

/-- `SatConj` over list concatenation decomposes into conjunction of the parts. -/
public theorem satConj_append (α : σ → ZMod p) (A B : List (PolyLit σ p)) :
    SatConj α (A ++ B) ↔ SatConj α A ∧ SatConj α B := by
  simp [SatConj, or_imp, forall_and]

/-- Characterization of `SatLit` by cases on polarity. -/
public theorem satLit_iff (α : σ → ZMod p) (ℓ : PolyLit σ p) :
    SatLit α ℓ ↔ (if ℓ.2 then MvPolynomial.eval α ℓ.1 = 0 else MvPolynomial.eval α ℓ.1 ≠ 0) :=
  Iff.rfl

/-- Characterization of `ConjEntailsLit`. -/
public theorem conjEntailsLit_iff (E : List (PolyLit σ p)) (ℓ : PolyLit σ p) :
    ConjEntailsLit E ℓ ↔ ∀ α : σ → ZMod p, SatConj α E → SatLit α ℓ :=
  Iff.rfl

/-- Characterization of `ConjEntailsClause`. -/
public theorem conjEntailsClause_iff (E : List (PolyLit σ p)) (C : PolyClause σ p) :
    ConjEntailsClause E C ↔ ∀ α : σ → ZMod p, SatConj α E → SatClause α C :=
  Iff.rfl

/-- Characterization of `IsConflictExplanation`. -/
public theorem isConflictExplanation_iff (A E : List (PolyLit σ p)) :
    IsConflictExplanation A E ↔ (∀ ℓ ∈ E, ℓ ∈ A) ∧ ¬ ConjSat E :=
  Iff.rfl

/-- Characterization of `IsPropagationExplanation`. -/
public theorem isPropagationExplanation_iff (A E : List (PolyLit σ p)) (ℓ : PolyLit σ p) :
    IsPropagationExplanation A E ℓ ↔ (∀ e ∈ E, e ∈ A) ∧ ConjEntailsLit E ℓ :=
  Iff.rfl

/-- Characterization of `IsClauseExplanation`. -/
public theorem isClauseExplanation_iff (A E : List (PolyLit σ p)) (C : PolyClause σ p) :
    IsClauseExplanation A E C ↔ (∀ e ∈ E, e ∈ A) ∧ ConjEntailsClause E C :=
  Iff.rfl

/-- Characterization of `SatClause` as existential satisfaction over the clause. -/
public theorem satClause_iff (α : σ → ZMod p) (c : PolyClause σ p) :
    SatClause α c ↔ ∃ ℓ ∈ c, SatLit α ℓ :=
  Iff.rfl

/-- Characterization of `SatCNF` as universal satisfaction over the CNF clauses. -/
public theorem satCNF_iff (α : σ → ZMod p) (φ : PolyCNF σ p) :
    SatCNF α φ ↔ ∀ c ∈ φ, SatClause α c :=
  Iff.rfl

/-- Characterization of `ConjSat`. -/
public theorem conjSat_iff (A : List (PolyLit σ p)) :
    ConjSat A ↔ ∃ α : σ → ZMod p, SatConj α A :=
  Iff.rfl

/-- Characterization of `CNFSat`. -/
public theorem cnfSat_iff (φ : PolyCNF σ p) :
    CNFSat φ ↔ ∃ α : σ → ZMod p, SatCNF α φ :=
  Iff.rfl

/-- Characterization of `SatLit` on a negated literal. -/
public theorem satLit_negate (α : σ → ZMod p) (ℓ : PolyLit σ p) :
    SatLit α (Std.Sat.Literal.negate ℓ) ↔ ¬ SatLit α ℓ := by
  rcases ℓ with ⟨f, b⟩
  cases b <;> simp [Std.Sat.Literal.negate, SatLit]

/-- `theoryVal α` evaluates `f` to `true` iff `MvPolynomial.eval α f = 0`. -/
public theorem theoryVal_eq_true_iff (α : σ → ZMod p) (f : MvPolynomial σ (ZMod p)) :
    theoryVal α f = true ↔ MvPolynomial.eval α f = 0 := by
  classical
  simp [theoryVal]

/-- `SatLit α ℓ` coincides with `Cslib.Logic.PL.Literal.eval (theoryVal α) ℓ = true`. -/
public theorem satLit_iff_eval_theoryVal (α : σ → ZMod p) (ℓ : PolyLit σ p) :
    SatLit α ℓ ↔ Literal.eval (theoryVal α) ℓ = true := by
  rcases ℓ with ⟨f, b⟩
  rw [Literal.eval_eq_true_iff]
  cases b
  · simp [SatLit, theoryVal]
  · simp [SatLit, theoryVal]

/-- `SatClause α c` coincides with `Cslib.Logic.PL.Clause.eval (theoryVal α) c = true`. -/
public theorem satClause_iff_eval_theoryVal (α : σ → ZMod p) (c : PolyClause σ p) :
    SatClause α c ↔ Clause.eval (theoryVal α) c = true := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨ℓ, hℓ, hsat⟩
    refine ⟨ℓ, hℓ, ?_⟩
    exact (Literal.eval_eq_true_iff (theoryVal α) ℓ).mp
      ((satLit_iff_eval_theoryVal α ℓ).mp hsat)
  · rintro ⟨ℓ, hℓ, hev⟩
    refine ⟨ℓ, hℓ, ?_⟩
    exact (satLit_iff_eval_theoryVal α ℓ).mpr
      ((Literal.eval_eq_true_iff (theoryVal α) ℓ).mpr hev)

/-- `SatCNF α φ` coincides with `Cslib.Logic.PL.CNF.eval (theoryVal α) φ = true`. -/
public theorem satCNF_iff_eval_theoryVal (α : σ → ZMod p) (φ : PolyCNF σ p) :
    SatCNF α φ ↔ CNF.eval (theoryVal α) φ = true := by
  rw [CNF.eval_eq_true_iff]
  exact forall₂_congr fun c _ ↦ satClause_iff_eval_theoryVal α c

/-- If a literal list `E` is unsatisfiable, then its blocking clause `negateClause E`
is satisfied by every `ZMod p`-assignment. -/
public theorem satClause_negateClause_of_unsat {E : List (PolyLit σ p)}
    (hE : ¬ ConjSat E) (α : σ → ZMod p) :
    SatClause α (negateClause E) := by
  classical
  by_contra hnot
  apply hE
  refine ⟨α, fun ℓ hℓ ↦ ?_⟩
  by_contra hℓ_false
  apply hnot
  exact ⟨Std.Sat.Literal.negate ℓ, List.mem_map_of_mem hℓ,
    (satLit_negate α ℓ).mpr hℓ_false⟩

/-- If `E ⊨ C`, then the implication clause `impClause E C` is valid over `ZMod p`. -/
public theorem satClause_impClause_of_entails {E : List (PolyLit σ p)} {C : PolyClause σ p}
    (hEC : ConjEntailsClause E C) (α : σ → ZMod p) :
    SatClause α (impClause E C) := by
  classical
  by_cases hE : SatConj α E
  · rcases hEC α hE with ⟨ℓ, hℓ, hsat⟩
    exact ⟨ℓ, List.mem_append_right _ hℓ, hsat⟩
  · simp only [SatConj, not_forall] at hE
    rcases hE with ⟨ℓ, hℓ, hnsat⟩
    exact ⟨Std.Sat.Literal.negate ℓ,
      List.mem_append_left _ (List.mem_map_of_mem hℓ),
      (satLit_negate α ℓ).mpr hnsat⟩

/-- If `E ⊆ A` is a conflict explanation, then `A` itself is unsatisfiable. -/
public theorem not_conjSat_of_conflictExplanation {A E : List (PolyLit σ p)}
    (h : IsConflictExplanation A E) : ¬ ConjSat A := by
  rintro ⟨α, hα⟩
  exact h.2 ⟨α, fun ℓ hℓ ↦ hα ℓ (h.1 ℓ hℓ)⟩

/-- Adding a blocking clause for an unsatisfiable literal set preserves all `ZMod p`-models
of a CNF formula. -/
public theorem satCNF_append_conflict_iff {φ : PolyCNF σ p} {E : List (PolyLit σ p)}
    (hE : ¬ ConjSat E) (α : σ → ZMod p) :
    SatCNF α (φ ++ [negateClause E]) ↔ SatCNF α φ := by
  constructor
  · intro h c hc
    exact h c (List.mem_append_left _ hc)
  · intro h c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h c hc
    · simp only [List.mem_singleton] at hc
      subst hc
      exact satClause_negateClause_of_unsat hE α

/-- Adding a sound theory implication clause `impClause E C` preserves all `ZMod p`-models
of a CNF formula. -/
public theorem satCNF_append_clauseLemma_iff {φ : PolyCNF σ p}
    {E : List (PolyLit σ p)} {C : PolyClause σ p}
    (hEC : ConjEntailsClause E C) (α : σ → ZMod p) :
    SatCNF α (φ ++ [impClause E C]) ↔ SatCNF α φ := by
  constructor
  · intro h c hc
    exact h c (List.mem_append_left _ hc)
  · intro h c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h c hc
    · simp only [List.mem_singleton] at hc
      subst hc
      exact satClause_impClause_of_entails hEC α

/-- Adding a list of `ZMod p`-valid theory lemmas to a CNF formula preserves all models. -/
public theorem satCNF_append_validLemmas_iff {φ L : PolyCNF σ p}
    (hL : ∀ c ∈ L, ∀ α : σ → ZMod p, SatClause α c) (α : σ → ZMod p) :
    SatCNF α (φ ++ L) ↔ SatCNF α φ := by
  constructor
  · intro h c hc
    exact h c (List.mem_append_left _ hc)
  · intro h c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h c hc
    · exact hL c hc α

/-- DPLL(T) refutation soundness: if `φ ++ L` is propositionally unsatisfiable (in the sense
of `Cslib.Logic.PL.CNF.Satisfiable`) where every clause in `L` is `ZMod p`-valid, then `φ`
has no `ZMod p`-model (`main.tex:235-258`). -/
public theorem not_cnfSat_of_prop_unsat {φ L : PolyCNF σ p}
    (hL : ∀ c ∈ L, ∀ α : σ → ZMod p, SatClause α c)
    (hunsat : ¬ CNF.Satisfiable (φ ++ L)) :
    ¬ CNFSat φ := by
  rintro ⟨α, hα⟩
  apply hunsat
  refine ⟨theoryVal α, ?_⟩
  exact (satCNF_iff_eval_theoryVal α (φ ++ L)).mp
    ((satCNF_append_validLemmas_iff hL α).mpr hα)

/-- Leaf soundness: if a literal assignment `A` covers every clause of `φ` (each clause contains
an asserted literal from `A`) and `α` satisfies `A`, then `α` satisfies `φ`. -/
public theorem satCNF_of_leaf_assignment {φ : PolyCNF σ p} {A : List (PolyLit σ p)}
    (hleaf : ∀ c ∈ φ, ∃ ℓ ∈ c, ℓ ∈ A) {α : σ → ZMod p} (hα : SatConj α A) :
    SatCNF α φ := by
  intro c hc
  rcases hleaf c hc with ⟨ℓ, hℓc, hℓA⟩
  exact ⟨ℓ, hℓc, hα ℓ hℓA⟩

end BasicAPI

end Papers.arxiv_2604_26709

end
