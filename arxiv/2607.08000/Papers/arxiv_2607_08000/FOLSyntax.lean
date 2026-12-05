module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen F. Siegel, Yuxin Zhou, "LAP: Simple
   Command-line Tools for Teaching Logic, Algorithms, and Proof in Computer Science",
   arXiv:2607.08000, https://arxiv.org/abs/2607.08000. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Semantics

/-!
# First-Order Logic Syntax, Substitution Side Conditions, and Tarski Semantics in LAP

This module formalizes LAP's named-variable first-order syntax (Section 3.1, `main.tex:371-408`),
the free-variable and freeness-for-substitution side conditions of Figure 3 (`main.tex:484-517`),
and standard Tarski semantics over Mathlib's `FirstOrder.Language` and
`FirstOrder.Language.Structure` (`Mathlib.ModelTheory.Semantics`).

## Main definitions

* `Papers.arxiv_2607_08000.FOLFormula`: named-variable first-order formulas over any
  `L : FirstOrder.Language` (using `L.Term Var` for variables, constants `L.Constants`, and
  function applications of arity `≥ 1`, and `L.Relations n` for predicate symbols of arity `≥ 0`).
* `Papers.arxiv_2607_08000.FOLFormula.freeVars`, `ctxFreeVars`: free variables of formulas and
  contexts.
* `Papers.arxiv_2607_08000.FOLFormula.substVar`: syntactic substitution `φ[t/x]`.
* `Papers.arxiv_2607_08000.FOLFormula.IsFreeFor` and `isFreeFor`: exact side-condition
  predicate "`t` is free for `x` in `φ`" (Figure 3 and Figure 7 Side Condition 2).
* `Papers.arxiv_2607_08000.FOLFormula.Realize`: standard Tarski satisfaction in any
  `L.Structure M`.
* `Papers.arxiv_2607_08000.FOLFormula.toMathlibFormula`: semantic-preserving translation into
  Mathlib's de Bruijn `L.Formula Var`.
* `Papers.arxiv_2607_08000.FOLFormula.extractSubst`: computable term-matching extractor for
  checking quantifier rules (`I∀`, `E∀`, `I∃`, `E∃`).

## Main results

* `Papers.arxiv_2607_08000.FOLFormula.isFreeFor_eq_true_iff`: decidability of `IsFreeFor`.
* `Papers.arxiv_2607_08000.FOLFormula.realize_congr`: coincidence lemma.
* `Papers.arxiv_2607_08000.FOLFormula.realize_substVar`: fundamental substitution lemma under
  `IsFreeFor`.
* `Papers.arxiv_2607_08000.FOLFormula.realize_toMathlibFormula`: exact agreement with Mathlib's
  `FirstOrder.Language.Formula.Realize`.
* `Papers.arxiv_2607_08000.FOLFormula.extractSubst_substVar`: completeness of substitution
  extraction.
-/

public section

namespace Papers.arxiv_2607_08000

open FirstOrder FirstOrder.Language

universe u v w w'

/-- Named-variable first-order formulas in LAP (`main.tex:371-408`) over a Mathlib first-order
language `L` (whose `L.Constants = L.Functions 0` represent declared constants, `L.Functions n`
for `n ≥ 1` represent function symbols, and `L.Relations n` for `n ≥ 0` represent predicate
symbols). -/
inductive FOLFormula (L : Language.{u, v}) (Var : Type w) : Type max u v w where
  /-- Predicate symbol application `P(t₁, ..., tₙ)` (`n ≥ 0`). -/
  | rel {n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term Var)
  /-- Logical falsehood `⊥`. -/
  | falsum
  /-- Logical truth `⊤`. -/
  | verum
  /-- Negation `¬φ`. -/
  | neg (φ : FOLFormula L Var)
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : FOLFormula L Var)
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : FOLFormula L Var)
  /-- Implication `φ → ψ`. -/
  | imp (φ ψ : FOLFormula L Var)
  /-- Biconditional `φ ↔ ψ`. -/
  | iff (φ ψ : FOLFormula L Var)
  /-- Universal quantification `∀x. φ`. -/
  | all (x : Var) (φ : FOLFormula L Var)
  /-- Existential quantification `∃x. φ`. -/
  | ex (x : Var) (φ : FOLFormula L Var)

namespace FOLFormula

variable {L : Language.{u, v}} {Var : Type w}

/-- Computable decidable equality for `FOLFormula` whenever variables, function symbols, and
relation symbols have decidable equality. -/
def decidableEqAux [DecidableEq Var] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)] :
    (φ ψ : FOLFormula L Var) → Decidable (φ = ψ)
  | .rel (n := m) R ts, .rel (n := n) S us =>
      if h : m = n then
        decidable_of_iff (R = h ▸ S ∧ ∀ i : Fin m, ts i = us (Fin.cast h i)) <| by
          subst h
          simp [funext_iff]
      else
        .isFalse <| by intro heq; cases heq; exact h rfl
  | .falsum, .falsum => .isTrue rfl
  | .verum, .verum => .isTrue rfl
  | .neg φ₁, .neg φ₂ =>
      match decidableEqAux φ₁ φ₂ with
      | .isTrue h => .isTrue (h ▸ rfl)
      | .isFalse h => .isFalse (by intro heq; cases heq; exact h rfl)
  | .and φ₁ ψ₁, .and φ₂ ψ₂ =>
      match decidableEqAux φ₁ φ₂, decidableEqAux ψ₁ ψ₂ with
      | .isTrue h₁, .isTrue h₂ => .isTrue (h₁ ▸ h₂ ▸ rfl)
      | .isFalse h, _ => .isFalse (by intro heq; cases heq; exact h rfl)
      | _, .isFalse h => .isFalse (by intro heq; cases heq; exact h rfl)
  | .or φ₁ ψ₁, .or φ₂ ψ₂ =>
      match decidableEqAux φ₁ φ₂, decidableEqAux ψ₁ ψ₂ with
      | .isTrue h₁, .isTrue h₂ => .isTrue (h₁ ▸ h₂ ▸ rfl)
      | .isFalse h, _ => .isFalse (by intro heq; cases heq; exact h rfl)
      | _, .isFalse h => .isFalse (by intro heq; cases heq; exact h rfl)
  | .imp φ₁ ψ₁, .imp φ₂ ψ₂ =>
      match decidableEqAux φ₁ φ₂, decidableEqAux ψ₁ ψ₂ with
      | .isTrue h₁, .isTrue h₂ => .isTrue (h₁ ▸ h₂ ▸ rfl)
      | .isFalse h, _ => .isFalse (by intro heq; cases heq; exact h rfl)
      | _, .isFalse h => .isFalse (by intro heq; cases heq; exact h rfl)
  | .iff φ₁ ψ₁, .iff φ₂ ψ₂ =>
      match decidableEqAux φ₁ φ₂, decidableEqAux ψ₁ ψ₂ with
      | .isTrue h₁, .isTrue h₂ => .isTrue (h₁ ▸ h₂ ▸ rfl)
      | .isFalse h, _ => .isFalse (by intro heq; cases heq; exact h rfl)
      | _, .isFalse h => .isFalse (by intro heq; cases heq; exact h rfl)
  | .all x₁ φ₁, .all x₂ φ₂ =>
      if hx : x₁ = x₂ then
        match decidableEqAux φ₁ φ₂ with
        | .isTrue hφ => .isTrue (hx ▸ hφ ▸ rfl)
        | .isFalse hφ => .isFalse (by intro heq; cases heq; exact hφ rfl)
      else
        .isFalse (by intro heq; cases heq; exact hx rfl)
  | .ex x₁ φ₁, .ex x₂ φ₂ =>
      if hx : x₁ = x₂ then
        match decidableEqAux φ₁ φ₂ with
        | .isTrue hφ => .isTrue (hx ▸ hφ ▸ rfl)
        | .isFalse hφ => .isFalse (by intro heq; cases heq; exact hφ rfl)
      else
        .isFalse (by intro heq; cases heq; exact hx rfl)
  | .rel _ _, .falsum | .rel _ _, .verum | .rel _ _, .neg _ | .rel _ _, .and _ _
  | .rel _ _, .or _ _ | .rel _ _, .imp _ _ | .rel _ _, .iff _ _ | .rel _ _, .all _ _
  | .rel _ _, .ex _ _
  | .falsum, .rel _ _ | .falsum, .verum | .falsum, .neg _ | .falsum, .and _ _
  | .falsum, .or _ _ | .falsum, .imp _ _ | .falsum, .iff _ _ | .falsum, .all _ _
  | .falsum, .ex _ _
  | .verum, .rel _ _ | .verum, .falsum | .verum, .neg _ | .verum, .and _ _
  | .verum, .or _ _ | .verum, .imp _ _ | .verum, .iff _ _ | .verum, .all _ _
  | .verum, .ex _ _
  | .neg _, .rel _ _ | .neg _, .falsum | .neg _, .verum | .neg _, .and _ _
  | .neg _, .or _ _ | .neg _, .imp _ _ | .neg _, .iff _ _ | .neg _, .all _ _
  | .neg _, .ex _ _
  | .and _ _, .rel _ _ | .and _ _, .falsum | .and _ _, .verum | .and _ _, .neg _
  | .and _ _, .or _ _ | .and _ _, .imp _ _ | .and _ _, .iff _ _ | .and _ _, .all _ _
  | .and _ _, .ex _ _
  | .or _ _, .rel _ _ | .or _ _, .falsum | .or _ _, .verum | .or _ _, .neg _
  | .or _ _, .and _ _ | .or _ _, .imp _ _ | .or _ _, .iff _ _ | .or _ _, .all _ _
  | .or _ _, .ex _ _
  | .imp _ _, .rel _ _ | .imp _ _, .falsum | .imp _ _, .verum | .imp _ _, .neg _
  | .imp _ _, .and _ _ | .imp _ _, .or _ _ | .imp _ _, .iff _ _ | .imp _ _, .all _ _
  | .imp _ _, .ex _ _
  | .iff _ _, .rel _ _ | .iff _ _, .falsum | .iff _ _, .verum | .iff _ _, .neg _
  | .iff _ _, .and _ _ | .iff _ _, .or _ _ | .iff _ _, .imp _ _ | .iff _ _, .all _ _
  | .iff _ _, .ex _ _
  | .all _ _, .rel _ _ | .all _ _, .falsum | .all _ _, .verum | .all _ _, .neg _
  | .all _ _, .and _ _ | .all _ _, .or _ _ | .all _ _, .imp _ _ | .all _ _, .iff _ _
  | .all _ _, .ex _ _
  | .ex _ _, .rel _ _ | .ex _ _, .falsum | .ex _ _, .verum | .ex _ _, .neg _
  | .ex _ _, .and _ _ | .ex _ _, .or _ _ | .ex _ _, .imp _ _ | .ex _ _, .iff _ _
  | .ex _ _, .all _ _ => .isFalse (by intro h; cases h)

instance instDecidableEq [DecidableEq Var] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)] : DecidableEq (FOLFormula L Var) :=
  decidableEqAux

/-! ### Free Variables and Term Substitution -/

/-- Free variables occurring in a LAP first-order formula. -/
def freeVars [DecidableEq Var] : FOLFormula L Var → Finset Var
  | .rel _ ts => Finset.univ.biUnion fun i ↦ (ts i).varFinset
  | .falsum | .verum => ∅
  | .neg φ => φ.freeVars
  | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ => φ.freeVars ∪ ψ.freeVars
  | .all x φ | .ex x φ => φ.freeVars.erase x

@[simp] theorem freeVars_rel [DecidableEq Var] {n : ℕ} (R : L.Relations n)
    (ts : Fin n → L.Term Var) :
    (rel R ts).freeVars = Finset.univ.biUnion fun i ↦ (ts i).varFinset := by rfl
@[simp] theorem freeVars_falsum [DecidableEq Var] :
    (falsum : FOLFormula L Var).freeVars = ∅ := by rfl
@[simp] theorem freeVars_verum [DecidableEq Var] :
    (verum : FOLFormula L Var).freeVars = ∅ := by rfl
@[simp] theorem freeVars_neg [DecidableEq Var] (φ : FOLFormula L Var) :
    (neg φ).freeVars = φ.freeVars := by rfl
@[simp] theorem freeVars_and [DecidableEq Var] (φ ψ : FOLFormula L Var) :
    (and φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl
@[simp] theorem freeVars_or [DecidableEq Var] (φ ψ : FOLFormula L Var) :
    (or φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl
@[simp] theorem freeVars_imp [DecidableEq Var] (φ ψ : FOLFormula L Var) :
    (imp φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl
@[simp] theorem freeVars_iff [DecidableEq Var] (φ ψ : FOLFormula L Var) :
    (iff φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl
@[simp] theorem freeVars_all [DecidableEq Var] (x : Var) (φ : FOLFormula L Var) :
    (all x φ).freeVars = φ.freeVars.erase x := by rfl
@[simp] theorem freeVars_ex [DecidableEq Var] (x : Var) (φ : FOLFormula L Var) :
    (ex x φ).freeVars = φ.freeVars.erase x := by rfl

/-- Free variables occurring anywhere in a finite context `Γ`. -/
def ctxFreeVars [DecidableEq Var] (Γ : Finset (FOLFormula L Var)) : Finset Var :=
  Γ.biUnion freeVars

/-- A variable occurs free in a context `Γ` iff it occurs free in some formula of `Γ`. -/
theorem mem_ctxFreeVars [DecidableEq Var] {Γ : Finset (FOLFormula L Var)} {x : Var} :
    x ∈ ctxFreeVars Γ ↔ ∃ φ ∈ Γ, x ∈ φ.freeVars := by
  simp [ctxFreeVars]

/-- Substitute term `t` for variable `x` inside term `u`, written `u[t/x]`. -/
def termSubstVar [DecidableEq Var] (x : Var) (t : L.Term Var) (u : L.Term Var) : L.Term Var :=
  u.subst (Function.update Term.var x t)

/-- Substituting `t` for `x` in the variable term `x` yields `t`. -/
@[simp] theorem termSubstVar_var_self [DecidableEq Var] (x : Var) (t : L.Term Var) :
    termSubstVar x t (.var x) = t := by
  simp [termSubstVar]

/-- Substitution in a term does nothing when `x` does not occur in the term. -/
theorem termSubstVar_of_not_mem [DecidableEq Var] {x : Var} {t u : L.Term Var}
    (hx : x ∉ u.varFinset) : termSubstVar x t u = u := by
  induction u with
  | var y =>
    have hne : y ≠ x := fun hyx ↦ hx (by simp [hyx])
    simp [termSubstVar, Function.update_of_ne hne]
  | func f ts ih =>
    simp only [termSubstVar, Term.subst]
    congr 1
    funext i
    exact ih i (fun hmem ↦ hx (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hmem⟩))

/-- Term realization depends only on the values of variables occurring in the term. -/
theorem realize_term_congr [DecidableEq Var] {M : Type w'} [L.Structure M]
    {v₁ v₂ : Var → M} {u : L.Term Var} (h : ∀ y ∈ u.varFinset, v₁ y = v₂ y) :
    u.realize v₁ = u.realize v₂ := by
  induction u with
  | var y => exact h y (by simp)
  | func f ts ih =>
    simp only [Term.realize_func]
    congr 1
    funext i
    exact ih i (fun y hy ↦ h y (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hy⟩))

/-- Realization of `u[t/x]` equals realization of `u` at `Function.update v x (t.realize v)`. -/
theorem realize_termSubstVar [DecidableEq Var] {M : Type w'} [L.Structure M]
    (v : Var → M) (x : Var) (t u : L.Term Var) :
    (termSubstVar x t u).realize v = u.realize (Function.update v x (t.realize v)) := by
  rw [termSubstVar, Term.realize_subst]
  congr 1
  funext y
  by_cases hy : y = x
  · subst hy; simp
  · simp [Function.update_of_ne hy]

/-- Syntactic substitution `φ[t/x]` replacing every free occurrence of `x` in `φ` with `t`
(Figure 3, `main.tex:484-517`). -/
def substVar [DecidableEq Var] (x : Var) (t : L.Term Var) : FOLFormula L Var → FOLFormula L Var
  | .rel R ts => .rel R fun i ↦ termSubstVar x t (ts i)
  | .falsum => .falsum
  | .verum => .verum
  | .neg φ => .neg (φ.substVar x t)
  | .and φ ψ => .and (φ.substVar x t) (ψ.substVar x t)
  | .or φ ψ => .or (φ.substVar x t) (ψ.substVar x t)
  | .imp φ ψ => .imp (φ.substVar x t) (ψ.substVar x t)
  | .iff φ ψ => .iff (φ.substVar x t) (ψ.substVar x t)
  | .all z φ => if z = x then .all z φ else .all z (φ.substVar x t)
  | .ex z φ => if z = x then .ex z φ else .ex z (φ.substVar x t)

@[simp] theorem substVar_rel [DecidableEq Var] (x : Var) (t : L.Term Var) {n : ℕ}
    (R : L.Relations n) (ts : Fin n → L.Term Var) :
    (rel R ts).substVar x t = rel R (fun i ↦ termSubstVar x t (ts i)) := by rfl
@[simp] theorem substVar_falsum [DecidableEq Var] (x : Var) (t : L.Term Var) :
    (falsum : FOLFormula L Var).substVar x t = falsum := by rfl
@[simp] theorem substVar_verum [DecidableEq Var] (x : Var) (t : L.Term Var) :
    (verum : FOLFormula L Var).substVar x t = verum := by rfl
@[simp] theorem substVar_neg [DecidableEq Var] (x : Var) (t : L.Term Var) (φ : FOLFormula L Var) :
    (neg φ).substVar x t = neg (φ.substVar x t) := by rfl
@[simp] theorem substVar_and [DecidableEq Var] (x : Var) (t : L.Term Var)
    (φ ψ : FOLFormula L Var) :
    (and φ ψ).substVar x t = and (φ.substVar x t) (ψ.substVar x t) := by rfl
@[simp] theorem substVar_or [DecidableEq Var] (x : Var) (t : L.Term Var)
    (φ ψ : FOLFormula L Var) :
    (or φ ψ).substVar x t = or (φ.substVar x t) (ψ.substVar x t) := by rfl
@[simp] theorem substVar_imp [DecidableEq Var] (x : Var) (t : L.Term Var)
    (φ ψ : FOLFormula L Var) :
    (imp φ ψ).substVar x t = imp (φ.substVar x t) (ψ.substVar x t) := by rfl
@[simp] theorem substVar_iff [DecidableEq Var] (x : Var) (t : L.Term Var)
    (φ ψ : FOLFormula L Var) :
    (iff φ ψ).substVar x t = iff (φ.substVar x t) (ψ.substVar x t) := by rfl
@[simp] theorem substVar_all [DecidableEq Var] (x z : Var) (t : L.Term Var)
    (φ : FOLFormula L Var) :
    (all z φ).substVar x t = if z = x then all z φ else all z (φ.substVar x t) := by rfl
@[simp] theorem substVar_ex [DecidableEq Var] (x z : Var) (t : L.Term Var)
    (φ : FOLFormula L Var) :
    (ex z φ).substVar x t = if z = x then ex z φ else ex z (φ.substVar x t) := by rfl

/-- Substituting for a variable that does not occur free in `φ` leaves `φ` unchanged. -/
theorem substVar_of_not_mem_freeVars [DecidableEq Var] {x : Var} {t : L.Term Var}
    {φ : FOLFormula L Var} (hx : x ∉ φ.freeVars) : φ.substVar x t = φ := by
  induction φ with
  | rel R ts =>
    simp only [substVar_rel]
    congr 1
    funext i
    exact termSubstVar_of_not_mem fun hmem ↦ hx (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hmem⟩)
  | falsum | verum => rfl
  | neg φ ih => simp [ih hx]
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ | iff φ ψ ih₁ ih₂ =>
    simp only [freeVars_and, freeVars_or, freeVars_imp, freeVars_iff, Finset.mem_union,
      not_or] at hx
    simp [ih₁ hx.1, ih₂ hx.2]
  | all z φ ih | ex z φ ih =>
    simp only [substVar_all, substVar_ex]
    split
    · rfl
    · rename_i hne
      have hne' : x ≠ z := Ne.symm hne
      have hx' : x ∉ φ.freeVars := by
        intro hmem
        exact hx (Finset.mem_erase.2 ⟨hne', hmem⟩)
      simp [ih hx']

/-! ### Side Condition: "`t` is free for `x` in `φ`" (Figure 3 & Figure 7) -/

/-- Exact textbook side condition from Figure 3 (`main.tex:484-517`) and Figure 7
(`main.tex:759`): term `t` is *free for `x` in `φ`* iff no free occurrence of `x` in `φ` lies
within the scope of a quantifier binding a variable occurring in `t`. -/
def IsFreeFor [DecidableEq Var] (t : L.Term Var) (x : Var) : FOLFormula L Var → Prop
  | .rel _ _ | .falsum | .verum => True
  | .neg φ => φ.IsFreeFor t x
  | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ => φ.IsFreeFor t x ∧ ψ.IsFreeFor t x
  | .all z φ => x ∈ (all z φ).freeVars → z ∉ t.varFinset ∧ φ.IsFreeFor t x
  | .ex z φ => x ∈ (ex z φ).freeVars → z ∉ t.varFinset ∧ φ.IsFreeFor t x

@[simp] theorem isFreeFor_rel [DecidableEq Var] (t : L.Term Var) (x : Var) {n : ℕ}
    (R : L.Relations n) (ts : Fin n → L.Term Var) :
    (rel R ts).IsFreeFor t x ↔ True := by rfl
@[simp] theorem isFreeFor_falsum [DecidableEq Var] (t : L.Term Var) (x : Var) :
    (falsum : FOLFormula L Var).IsFreeFor t x ↔ True := by rfl
@[simp] theorem isFreeFor_verum [DecidableEq Var] (t : L.Term Var) (x : Var) :
    (verum : FOLFormula L Var).IsFreeFor t x ↔ True := by rfl
@[simp] theorem isFreeFor_neg [DecidableEq Var] (t : L.Term Var) (x : Var)
    (φ : FOLFormula L Var) :
    (neg φ).IsFreeFor t x ↔ φ.IsFreeFor t x := by rfl
@[simp] theorem isFreeFor_and [DecidableEq Var] (t : L.Term Var) (x : Var)
    (φ ψ : FOLFormula L Var) :
    (and φ ψ).IsFreeFor t x ↔ φ.IsFreeFor t x ∧ ψ.IsFreeFor t x := by rfl
@[simp] theorem isFreeFor_or [DecidableEq Var] (t : L.Term Var) (x : Var)
    (φ ψ : FOLFormula L Var) :
    (or φ ψ).IsFreeFor t x ↔ φ.IsFreeFor t x ∧ ψ.IsFreeFor t x := by rfl
@[simp] theorem isFreeFor_imp [DecidableEq Var] (t : L.Term Var) (x : Var)
    (φ ψ : FOLFormula L Var) :
    (imp φ ψ).IsFreeFor t x ↔ φ.IsFreeFor t x ∧ ψ.IsFreeFor t x := by rfl
@[simp] theorem isFreeFor_iff [DecidableEq Var] (t : L.Term Var) (x : Var)
    (φ ψ : FOLFormula L Var) :
    (iff φ ψ).IsFreeFor t x ↔ φ.IsFreeFor t x ∧ ψ.IsFreeFor t x := by rfl

/-- Characterization of `IsFreeFor` for universal quantification. -/
theorem isFreeFor_all_iff [DecidableEq Var] (t : L.Term Var) (x z : Var)
    (φ : FOLFormula L Var) :
    (all z φ).IsFreeFor t x ↔ (x ∈ (all z φ).freeVars → z ∉ t.varFinset ∧ φ.IsFreeFor t x) := by
  rfl

/-- Characterization of `IsFreeFor` for existential quantification. -/
theorem isFreeFor_ex_iff [DecidableEq Var] (t : L.Term Var) (x z : Var)
    (φ : FOLFormula L Var) :
    (ex z φ).IsFreeFor t x ↔ (x ∈ (ex z φ).freeVars → z ∉ t.varFinset ∧ φ.IsFreeFor t x) := by
  rfl

/-- Computable decision procedure for "`t` is free for `x` in `φ`". -/
def isFreeFor [DecidableEq Var] (t : L.Term Var) (x : Var) : FOLFormula L Var → Bool
  | .rel _ _ | .falsum | .verum => true
  | .neg φ => φ.isFreeFor t x
  | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ => φ.isFreeFor t x && ψ.isFreeFor t x
  | .all z φ =>
      if x ∈ (all z φ).freeVars then decide (z ∉ t.varFinset) && φ.isFreeFor t x else true
  | .ex z φ =>
      if x ∈ (ex z φ).freeVars then decide (z ∉ t.varFinset) && φ.isFreeFor t x else true

/-- Soundness and completeness of the computable `isFreeFor` checker. -/
theorem isFreeFor_eq_true_iff [DecidableEq Var] (t : L.Term Var) (x : Var) (φ : FOLFormula L Var) :
    φ.isFreeFor t x = true ↔ φ.IsFreeFor t x := by
  induction φ with
  | rel _ _ | falsum | verum => simp [isFreeFor, IsFreeFor]
  | neg φ ih => exact ih
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ | iff φ ψ ih₁ ih₂ =>
    simp [isFreeFor, IsFreeFor, ih₁, ih₂]
  | all z φ ih =>
    simp only [isFreeFor, IsFreeFor]
    by_cases hx : x ∈ (all z φ).freeVars
    · simp only [hx, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, ih, true_implies]
    · simp only [hx, ↓reduceIte, false_implies]
  | ex z φ ih =>
    simp only [isFreeFor, IsFreeFor]
    by_cases hx : x ∈ (ex z φ).freeVars
    · simp only [hx, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, ih, true_implies]
    · simp only [hx, ↓reduceIte, false_implies]

/-- Every term `t` is vacuously free for `x` in `φ` when `x` does not occur free in `φ`. -/
theorem isFreeFor_of_not_mem_freeVars [DecidableEq Var] {t : L.Term Var} {x : Var}
    {φ : FOLFormula L Var} (hx : x ∉ φ.freeVars) : φ.IsFreeFor t x := by
  induction φ with
  | rel _ _ | falsum | verum => trivial
  | neg φ ih => exact ih hx
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ | iff φ ψ ih₁ ih₂ =>
    simp only [freeVars_and, freeVars_or, freeVars_imp, freeVars_iff, Finset.mem_union,
      not_or] at hx
    exact ⟨ih₁ hx.1, ih₂ hx.2⟩
  | all z φ _ | ex z φ _ =>
    intro hmem
    exact False.elim (hx hmem)

/-- Any ground term (in particular, a constant `c.term`) is free for every variable in every
formula. -/
theorem isFreeFor_of_varFinset_empty [DecidableEq Var] {t : L.Term Var} (ht : t.varFinset = ∅)
    (x : Var) (φ : FOLFormula L Var) : φ.IsFreeFor t x := by
  induction φ with
  | rel _ _ | falsum | verum => trivial
  | neg φ ih => exact ih
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ | iff φ ψ ih₁ ih₂ =>
    exact ⟨ih₁, ih₂⟩
  | all z φ ih | ex z φ ih =>
    intro _
    exact ⟨by simp [ht], ih⟩

/-! ### Tarski Semantics and Fundamental Substitution Lemma -/

/-- Standard Tarski satisfaction of a LAP first-order formula in a Mathlib `L.Structure M` under
variable assignment `v : Var → M`. -/
def Realize [DecidableEq Var] (M : Type w') [L.Structure M] (v : Var → M) :
    FOLFormula L Var → Prop
  | .rel R ts => Structure.RelMap R fun i ↦ (ts i).realize v
  | .falsum => False
  | .verum => True
  | .neg φ => ¬ φ.Realize M v
  | .and φ ψ => φ.Realize M v ∧ ψ.Realize M v
  | .or φ ψ => φ.Realize M v ∨ ψ.Realize M v
  | .imp φ ψ => φ.Realize M v → ψ.Realize M v
  | .iff φ ψ => φ.Realize M v ↔ ψ.Realize M v
  | .all x φ => ∀ a : M, φ.Realize M (Function.update v x a)
  | .ex x φ => ∃ a : M, φ.Realize M (Function.update v x a)

@[simp] theorem realize_rel [DecidableEq Var] {M : Type w'} [L.Structure M] (v : Var → M) {n : ℕ}
    (R : L.Relations n) (ts : Fin n → L.Term Var) :
    (rel R ts).Realize M v ↔ Structure.RelMap R fun i ↦ (ts i).realize v := by rfl
@[simp] theorem realize_falsum [DecidableEq Var] {M : Type w'} [L.Structure M] (v : Var → M) :
    (falsum : FOLFormula L Var).Realize M v ↔ False := by rfl
@[simp] theorem realize_verum [DecidableEq Var] {M : Type w'} [L.Structure M] (v : Var → M) :
    (verum : FOLFormula L Var).Realize M v ↔ True := by rfl
@[simp] theorem realize_neg [DecidableEq Var] {M : Type w'} [L.Structure M] (v : Var → M)
    (φ : FOLFormula L Var) :
    (neg φ).Realize M v ↔ ¬ φ.Realize M v := by rfl
@[simp] theorem realize_and [DecidableEq Var] {M : Type w'} [L.Structure M] (v : Var → M)
    (φ ψ : FOLFormula L Var) :
    (and φ ψ).Realize M v ↔ φ.Realize M v ∧ ψ.Realize M v := by rfl
@[simp] theorem realize_or [DecidableEq Var] {M : Type w'} [L.Structure M] (v : Var → M)
    (φ ψ : FOLFormula L Var) :
    (or φ ψ).Realize M v ↔ φ.Realize M v ∨ ψ.Realize M v := by rfl
@[simp] theorem realize_imp [DecidableEq Var] {M : Type w'} [L.Structure M] (v : Var → M)
    (φ ψ : FOLFormula L Var) :
    (imp φ ψ).Realize M v ↔ (φ.Realize M v → ψ.Realize M v) := by rfl
@[simp] theorem realize_iff [DecidableEq Var] {M : Type w'} [L.Structure M] (v : Var → M)
    (φ ψ : FOLFormula L Var) :
    (iff φ ψ).Realize M v ↔ (φ.Realize M v ↔ ψ.Realize M v) := by rfl
@[simp] theorem realize_all [DecidableEq Var] {M : Type w'} [L.Structure M] (v : Var → M) (x : Var)
    (φ : FOLFormula L Var) :
    (all x φ).Realize M v ↔ ∀ a : M, φ.Realize M (Function.update v x a) := by rfl
@[simp] theorem realize_ex [DecidableEq Var] {M : Type w'} [L.Structure M] (v : Var → M) (x : Var)
    (φ : FOLFormula L Var) :
    (ex x φ).Realize M v ↔ ∃ a : M, φ.Realize M (Function.update v x a) := by rfl

/-- **Coincidence lemma**: satisfaction of `φ` depends only on the values assigned to
`φ.freeVars`. -/
theorem realize_congr [DecidableEq Var] {M : Type w'} [L.Structure M]
    {v₁ v₂ : Var → M} {φ : FOLFormula L Var}
    (h : ∀ y ∈ φ.freeVars, v₁ y = v₂ y) :
    φ.Realize M v₁ ↔ φ.Realize M v₂ := by
  induction φ generalizing v₁ v₂ with
  | rel R ts =>
    simp only [realize_rel]
    have hts : (fun i ↦ (ts i).realize v₁) = (fun i ↦ (ts i).realize v₂) := by
      funext i
      exact realize_term_congr fun y hy ↦ h y (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hy⟩)
    rw [hts]
  | falsum | verum => rfl
  | neg φ ih => simp [ih h]
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ | iff φ ψ ih₁ ih₂ =>
    have h₁ : ∀ y ∈ φ.freeVars, v₁ y = v₂ y := fun y hy ↦ h y (Finset.mem_union_left _ hy)
    have h₂ : ∀ y ∈ ψ.freeVars, v₁ y = v₂ y := fun y hy ↦ h y (Finset.mem_union_right _ hy)
    simp [ih₁ h₁, ih₂ h₂]
  | all x φ ih =>
    simp only [realize_all]
    refine forall_congr' fun a ↦ ih fun y hy ↦ ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [Function.update_of_ne hyx]
      exact h y (Finset.mem_erase.2 ⟨hyx, hy⟩)
  | ex x φ ih =>
    simp only [realize_ex]
    refine exists_congr fun a ↦ ih fun y hy ↦ ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [Function.update_of_ne hyx]
      exact h y (Finset.mem_erase.2 ⟨hyx, hy⟩)

/-- **Fundamental substitution lemma**: whenever `t` is free for `x` in `φ`, satisfaction of
`φ[t/x]` under `v` coincides with satisfaction of `φ` under `Function.update v x (t.realize v)`. -/
theorem realize_substVar [DecidableEq Var] {M : Type w'} [L.Structure M]
    (v : Var → M) {x : Var} {t : L.Term Var} {φ : FOLFormula L Var}
    (hfree : φ.IsFreeFor t x) :
    (φ.substVar x t).Realize M v ↔ φ.Realize M (Function.update v x (t.realize v)) := by
  induction φ generalizing v with
  | rel R ts =>
    simp only [substVar_rel, realize_rel]
    have hts : (fun i ↦ (termSubstVar x t (ts i)).realize v) =
        (fun i ↦ (ts i).realize (Function.update v x (t.realize v))) := by
      funext i
      exact realize_termSubstVar v x t (ts i)
    rw [hts]
  | falsum | verum => rfl
  | neg φ ih => simp [ih v hfree]
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ | iff φ ψ ih₁ ih₂ =>
    simp [ih₁ v hfree.1, ih₂ v hfree.2]
  | all z φ ih =>
    by_cases hzx : z = x
    · subst hzx
      simp only [substVar_all, ↓reduceIte, realize_all]
      refine forall_congr' fun a ↦ ?_
      rw [Function.update_idem]
    · by_cases hx : x ∈ φ.freeVars
      · have hxall : x ∈ (all z φ).freeVars := Finset.mem_erase.2 ⟨Ne.symm hzx, hx⟩
        obtain ⟨hz_not_mem, hfree_φ⟩ := hfree hxall
        simp only [substVar_all, hzx, ↓reduceIte, realize_all]
        refine forall_congr' fun a ↦ ?_
        rw [ih (Function.update v z a) hfree_φ]
        have ht_eq : t.realize (Function.update v z a) = t.realize v :=
          realize_term_congr fun y hy ↦ by
            have hyz : y ≠ z := fun heq ↦ hz_not_mem (heq ▸ hy)
            exact Function.update_of_ne hyz a v
        rw [ht_eq, Function.update_comm (Ne.symm hzx)]
      · have hnot : x ∉ (all z φ).freeVars := by
          simp [hx]
        rw [substVar_of_not_mem_freeVars hnot]
        exact realize_congr fun y hy ↦ by
          have hyx : y ≠ x := fun heq ↦ hnot (heq ▸ hy)
          exact (Function.update_of_ne hyx _ _).symm
  | ex z φ ih =>
    by_cases hzx : z = x
    · subst hzx
      simp only [substVar_ex, ↓reduceIte, realize_ex]
      refine exists_congr fun a ↦ ?_
      rw [Function.update_idem]
    · by_cases hx : x ∈ φ.freeVars
      · have hxall : x ∈ (all z φ).freeVars := Finset.mem_erase.2 ⟨Ne.symm hzx, hx⟩
        obtain ⟨hz_not_mem, hfree_φ⟩ := hfree hxall
        simp only [substVar_ex, hzx, ↓reduceIte, realize_ex]
        refine exists_congr fun a ↦ ?_
        rw [ih (Function.update v z a) hfree_φ]
        have ht_eq : t.realize (Function.update v z a) = t.realize v :=
          realize_term_congr fun y hy ↦ by
            have hyz : y ≠ z := fun heq ↦ hz_not_mem (heq ▸ hy)
            exact Function.update_of_ne hyz a v
        rw [ht_eq, Function.update_comm (Ne.symm hzx)]
      · have hnot : x ∉ (ex z φ).freeVars := by
          simp [hx]
        rw [substVar_of_not_mem_freeVars hnot]
        exact realize_congr fun y hy ↦ by
          have hyx : y ≠ x := fun heq ↦ hnot (heq ▸ hy)
          exact (Function.update_of_ne hyx _ _).symm

/-! ### Semantic Bridge to Mathlib's `FirstOrder.Language.Formula` -/

private def lookupEnv [DecidableEq Var] : (n : ℕ) → (Fin n → Var) → Var → Var ⊕ Fin n
  | 0, _, y => .inl y
  | n + 1, bs, y =>
      if y = bs (Fin.last n) then .inr (Fin.last n)
      else Sum.map id Fin.castSucc (lookupEnv n (bs ∘ Fin.castSucc) y)

private def toMathlibBoundedFormula [DecidableEq Var] :
    {n : ℕ} → (Fin n → Var) → FOLFormula L Var → L.BoundedFormula Var n
  | n, bs, .rel R ts => BoundedFormula.rel R fun i ↦ (ts i).relabel (lookupEnv n bs)
  | _, _, .falsum => ⊥
  | _, _, .verum => ⊤
  | _, bs, .neg φ => (toMathlibBoundedFormula bs φ).not
  | _, bs, .and φ ψ => toMathlibBoundedFormula bs φ ⊓ toMathlibBoundedFormula bs ψ
  | _, bs, .or φ ψ => toMathlibBoundedFormula bs φ ⊔ toMathlibBoundedFormula bs ψ
  | _, bs, .imp φ ψ => (toMathlibBoundedFormula bs φ).imp (toMathlibBoundedFormula bs ψ)
  | _, bs, .iff φ ψ => (toMathlibBoundedFormula bs φ).iff (toMathlibBoundedFormula bs ψ)
  | _, bs, .all x φ => (toMathlibBoundedFormula (Fin.snoc bs x) φ).all
  | _, bs, .ex x φ => (toMathlibBoundedFormula (Fin.snoc bs x) φ).ex

/-- Translate a LAP named-variable first-order formula into Mathlib's canonical
`FirstOrder.Language.Formula L Var`. -/
def toMathlibFormula [DecidableEq Var] (φ : FOLFormula L Var) : L.Formula Var :=
  toMathlibBoundedFormula Fin.elim0 φ

private def evalEnv [DecidableEq Var] {M : Type w'} (v : Var → M) :
    {n : ℕ} → (Fin n → Var) → (Fin n → M) → Var → M
  | n, bs, xs, y => Sum.elim v xs (lookupEnv n bs y)

private theorem evalEnv_snoc [DecidableEq Var] {M : Type w'} (v : Var → M) {n : ℕ}
    (bs : Fin n → Var) (xs : Fin n → M) (x : Var) (a : M) :
    evalEnv v (Fin.snoc bs x) (Fin.snoc xs a) = Function.update (evalEnv v bs xs) x a := by
  funext y
  simp only [evalEnv, lookupEnv, Fin.snoc_last]
  by_cases hy : y = x
  · subst hy
    simp [Fin.snoc_last]
  · simp only [hy, ↓reduceIte, Function.update_of_ne hy]
    have hcomp : Fin.snoc bs x ∘ Fin.castSucc = bs := by
      funext i
      simp [Fin.snoc_castSucc]
    rw [hcomp]
    cases h : lookupEnv n bs y with
    | inl z => simp [evalEnv, h]
    | inr i => simp [evalEnv, h, Fin.snoc_castSucc]

private theorem realize_toMathlibBoundedFormula [DecidableEq Var] {M : Type w'} [L.Structure M]
    (v : Var → M) :
    ∀ {n : ℕ} (bs : Fin n → Var) (xs : Fin n → M) (φ : FOLFormula L Var),
      (toMathlibBoundedFormula bs φ).Realize v xs ↔ φ.Realize M (evalEnv v bs xs)
  | n, bs, xs, .rel R ts => by
    simp only [toMathlibBoundedFormula, realize_rel]
    change Structure.RelMap R (fun i ↦ ((ts i).relabel (lookupEnv n bs)).realize (Sum.elim v xs)) ↔
      Structure.RelMap R (fun i ↦ (ts i).realize (evalEnv v bs xs))
    have hts : (fun i ↦ ((ts i).relabel (lookupEnv n bs)).realize (Sum.elim v xs)) =
        (fun i ↦ (ts i).realize (evalEnv v bs xs)) := by
      funext i
      rw [Term.realize_relabel]
      rfl
    rw [hts]
  | _, _, _, .falsum => by simp [toMathlibBoundedFormula]
  | _, _, _, .verum => by simp [toMathlibBoundedFormula]
  | _, bs, xs, .neg φ => by
    simp [toMathlibBoundedFormula, realize_toMathlibBoundedFormula v bs xs φ]
  | _, bs, xs, .and φ ψ => by
    simp [toMathlibBoundedFormula, realize_toMathlibBoundedFormula v bs xs φ,
      realize_toMathlibBoundedFormula v bs xs ψ]
  | _, bs, xs, .or φ ψ => by
    simp [toMathlibBoundedFormula, realize_toMathlibBoundedFormula v bs xs φ,
      realize_toMathlibBoundedFormula v bs xs ψ]
  | _, bs, xs, .imp φ ψ => by
    simp [toMathlibBoundedFormula, realize_toMathlibBoundedFormula v bs xs φ,
      realize_toMathlibBoundedFormula v bs xs ψ]
  | _, bs, xs, .iff φ ψ => by
    simp [toMathlibBoundedFormula, realize_toMathlibBoundedFormula v bs xs φ,
      realize_toMathlibBoundedFormula v bs xs ψ]
  | _, bs, xs, .all x φ => by
    simp only [toMathlibBoundedFormula, BoundedFormula.realize_all, realize_all]
    refine forall_congr' fun a ↦ ?_
    rw [realize_toMathlibBoundedFormula v (Fin.snoc bs x) (Fin.snoc xs a) φ, evalEnv_snoc]
  | _, bs, xs, .ex x φ => by
    simp only [toMathlibBoundedFormula, BoundedFormula.realize_ex, realize_ex]
    refine exists_congr fun a ↦ ?_
    rw [realize_toMathlibBoundedFormula v (Fin.snoc bs x) (Fin.snoc xs a) φ, evalEnv_snoc]

/-- **Semantic agreement with Mathlib's `FirstOrder.Language.Formula`**: `φ.toMathlibFormula` has
the exact same truth value under `FirstOrder.Language.Formula.Realize` as `φ.Realize`. -/
theorem realize_toMathlibFormula [DecidableEq Var] {M : Type w'} [L.Structure M]
    (v : Var → M) (φ : FOLFormula L Var) :
    φ.toMathlibFormula.Realize v ↔ φ.Realize M v := by
  have h := realize_toMathlibBoundedFormula (M := M) v Fin.elim0 Fin.elim0 φ
  rw [Formula.boundedFormula_realize_eq_realize] at h
  have henv : evalEnv v Fin.elim0 Fin.elim0 = v := by
    funext y
    rfl
  rw [henv] at h
  exact h

/-! ### Computable Substitution Matching for Quantifier Rule Checking -/

private theorem exists_of_findSome?_eq_some {α β : Type*} {l : List α} {f : α → Option β} {b : β}
    (h : l.findSome? f = some b) : ∃ a ∈ l, f a = some b := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.findSome?_cons] at h
    cases hfa : f a with
    | none =>
      rw [hfa] at h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩
    | some b' =>
      rw [hfa] at h
      cases h
      exact ⟨a, List.mem_cons_self, hfa⟩

/-- Extract the candidate term `t` substituted for `x` by matching `u` against `u'`. -/
def termExtractSubst [DecidableEq Var] (x : Var) : L.Term Var → L.Term Var → Option (L.Term Var)
  | .var y, u' => if y = x then some u' else none
  | @Term.func _ _ m _ ts, @Term.func _ _ n _ us =>
      if h : m = n then
        (List.finRange m).findSome? fun i ↦ termExtractSubst x (ts i) (us (Fin.cast h i))
      else
        none
  | _, _ => none

private theorem termExtractSubst_eq_none_of_not_mem [DecidableEq Var] {x : Var}
    {u u' : L.Term Var} (hx : x ∉ u.varFinset) :
    termExtractSubst x u u' = none := by
  induction u generalizing u' with
  | var y =>
    have hne : y ≠ x := fun hyx ↦ hx (by simp [hyx])
    simp [termExtractSubst, hne]
  | func f ts ih =>
    cases u' with
    | var _ => rfl
    | func g us =>
      simp only [termExtractSubst]
      split
      · rw [List.findSome?_eq_none_iff]
        intro i _
        exact ih i (fun hmem ↦ hx (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hmem⟩))
      · rfl

/-- If `x` occurs in `u`, matching `u` against `u[t/x]` recovers `some t`. -/
theorem termExtractSubst_substVar [DecidableEq Var] {x : Var} {t u : L.Term Var}
    (hx : x ∈ u.varFinset) :
    termExtractSubst x u (termSubstVar x t u) = some t := by
  induction u with
  | var y =>
    have hxy : x = y := by simpa using hx
    subst hxy
    simp [termExtractSubst, termSubstVar]
  | func f ts ih =>
    simp only [termSubstVar, Term.subst, termExtractSubst, ↓reduceDIte]
    have hex : ∃ i, x ∈ (ts i).varFinset := by
      simpa using hx
    have hnone_or : ∀ i,
        termExtractSubst x (ts i) ((ts i).subst (Function.update Term.var x t)) = none ∨
        termExtractSubst x (ts i) ((ts i).subst (Function.update Term.var x t)) = some t := by
      intro i
      by_cases hi : x ∈ (ts i).varFinset
      · exact Or.inr (ih i hi)
      · exact Or.inl (termExtractSubst_eq_none_of_not_mem hi)
    cases hfind : (List.finRange _).findSome?
        (fun i ↦ termExtractSubst x (ts i) ((ts i).subst (Function.update Term.var x t))) with
    | none =>
      obtain ⟨i, hi⟩ := hex
      have hnone := List.findSome?_eq_none_iff.1 hfind i (List.mem_finRange i)
      have hsome := ih i hi
      simp only [termSubstVar] at hsome
      rw [hnone] at hsome
      cases hsome
    | some t' =>
      obtain ⟨i, _, hi⟩ := exists_of_findSome?_eq_some hfind
      rcases hnone_or i with hnone | hsome
      · rw [hnone] at hi; cases hi
      · rw [hsome] at hi; cases hi; exact hfind

/-- Extract the candidate term `t` substituted for free occurrences of `x` by matching `φ` against
`ψ`. -/
def extractSubst [DecidableEq Var] (x : Var) :
    FOLFormula L Var → FOLFormula L Var → Option (L.Term Var)
  | .rel (n := m) _ ts, .rel (n := n) _ us =>
      if h : m = n then
        (List.finRange m).findSome? fun i ↦ termExtractSubst x (ts i) (us (Fin.cast h i))
      else
        none
  | .neg φ, .neg ψ => extractSubst x φ ψ
  | .and φ₁ φ₂, .and ψ₁ ψ₂ => (extractSubst x φ₁ ψ₁).or (extractSubst x φ₂ ψ₂)
  | .or φ₁ φ₂, .or ψ₁ ψ₂ => (extractSubst x φ₁ ψ₁).or (extractSubst x φ₂ ψ₂)
  | .imp φ₁ φ₂, .imp ψ₁ ψ₂ => (extractSubst x φ₁ ψ₁).or (extractSubst x φ₂ ψ₂)
  | .iff φ₁ φ₂, .iff ψ₁ ψ₂ => (extractSubst x φ₁ ψ₁).or (extractSubst x φ₂ ψ₂)
  | .all z φ, .all _ ψ => if z = x then none else extractSubst x φ ψ
  | .ex z φ, .ex _ ψ => if z = x then none else extractSubst x φ ψ
  | _, _ => none

private theorem extractSubst_eq_none_of_not_mem_freeVars [DecidableEq Var] {x : Var}
    {φ ψ : FOLFormula L Var} (hx : x ∉ φ.freeVars) :
    extractSubst x φ ψ = none := by
  induction φ generalizing ψ with
  | rel R ts =>
    cases ψ with
    | rel S us =>
      simp only [extractSubst]
      split
      · rw [List.findSome?_eq_none_iff]
        intro i _
        exact termExtractSubst_eq_none_of_not_mem fun hmem ↦
          hx (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hmem⟩)
      · rfl
    | _ => rfl
  | falsum | verum => cases ψ <;> rfl
  | neg φ ih =>
    cases ψ with
    | neg ψ => exact ih hx
    | _ => rfl
  | and φ₁ φ₂ ih₁ ih₂ =>
    cases ψ with
    | and ψ₁ ψ₂ =>
      simp only [freeVars_and, Finset.mem_union, not_or] at hx
      simp [extractSubst, ih₁ hx.1, ih₂ hx.2]
    | _ => rfl
  | or φ₁ φ₂ ih₁ ih₂ =>
    cases ψ with
    | or ψ₁ ψ₂ =>
      simp only [freeVars_or, Finset.mem_union, not_or] at hx
      simp [extractSubst, ih₁ hx.1, ih₂ hx.2]
    | _ => rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    cases ψ with
    | imp ψ₁ ψ₂ =>
      simp only [freeVars_imp, Finset.mem_union, not_or] at hx
      simp [extractSubst, ih₁ hx.1, ih₂ hx.2]
    | _ => rfl
  | iff φ₁ φ₂ ih₁ ih₂ =>
    cases ψ with
    | iff ψ₁ ψ₂ =>
      simp only [freeVars_iff, Finset.mem_union, not_or] at hx
      simp [extractSubst, ih₁ hx.1, ih₂ hx.2]
    | _ => rfl
  | all z φ ih =>
    cases ψ with
    | all z' ψ =>
      simp only [extractSubst]
      split
      · rfl
      · rename_i hne
        exact ih fun hmem ↦ hx (Finset.mem_erase.2 ⟨Ne.symm hne, hmem⟩)
    | _ => rfl
  | ex z φ ih =>
    cases ψ with
    | ex z' ψ =>
      simp only [extractSubst]
      split
      · rfl
      · rename_i hne
        exact ih fun hmem ↦ hx (Finset.mem_erase.2 ⟨Ne.symm hne, hmem⟩)
    | _ => rfl

/-- **Completeness of substitution extraction**: whenever `x` occurs free in `φ`, matching `φ`
against `φ[t/x]` recovers `some t`. -/
theorem extractSubst_substVar [DecidableEq Var] {x : Var} {t : L.Term Var}
    {φ : FOLFormula L Var} (hx : x ∈ φ.freeVars) :
    extractSubst x φ (φ.substVar x t) = some t := by
  induction φ with
  | rel R ts =>
    simp only [substVar_rel, extractSubst, ↓reduceDIte]
    have hex : ∃ i, x ∈ (ts i).varFinset := by simpa using hx
    cases hfind : (List.finRange _).findSome?
        (fun i ↦ termExtractSubst x (ts i) (termSubstVar x t (ts i))) with
    | none =>
      obtain ⟨i, hi⟩ := hex
      have hnone := List.findSome?_eq_none_iff.1 hfind i (List.mem_finRange i)
      rw [termExtractSubst_substVar hi] at hnone
      cases hnone
    | some t' =>
      obtain ⟨i, _, hi⟩ := exists_of_findSome?_eq_some hfind
      by_cases hmem : x ∈ (ts i).varFinset
      · rw [termExtractSubst_substVar hmem] at hi
        cases hi
        exact hfind
      · rw [termExtractSubst_eq_none_of_not_mem hmem] at hi
        cases hi
  | falsum | verum => simp at hx
  | neg φ ih => exact ih hx
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ | imp φ₁ φ₂ ih₁ ih₂ | iff φ₁ φ₂ ih₁ ih₂ =>
    simp only [freeVars_and, freeVars_or, freeVars_imp, freeVars_iff, Finset.mem_union] at hx
    simp only [substVar_and, substVar_or, substVar_imp, substVar_iff, extractSubst]
    by_cases h₁ : x ∈ φ₁.freeVars
    · rw [ih₁ h₁]; rfl
    · rw [extractSubst_eq_none_of_not_mem_freeVars h₁]
      rcases hx with h₁' | h₂
      · exact False.elim (h₁ h₁')
      · exact ih₂ h₂
  | all z φ ih | ex z φ ih =>
    have hzx : x ≠ z := (Finset.mem_erase.1 hx).1
    have hx' : x ∈ φ.freeVars := (Finset.mem_erase.1 hx).2
    have hzx' : z ≠ x := Ne.symm hzx
    simp [substVar_all, substVar_ex, extractSubst, hzx', ih hx']

end FOLFormula

end Papers.arxiv_2607_08000
