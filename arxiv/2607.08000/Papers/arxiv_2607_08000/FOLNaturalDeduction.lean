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

public import Papers.arxiv_2607_08000.FOLSyntax

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.String.Basic

/-!
# First-Order Natural Deduction `N_FOL`, Derivation Checker, and Worked Examples in LAP

This module formalizes LAP's first-order natural deduction system `N_FOL` (Definition 3.1
extended with `RULES_FOL` of Figure 3, `main.tex:478-517`), the
executable tree and linear derivation checkers (`lap check -lang fol`), Tarski soundness, and
every FOL derivation and rule-violation example from Section 3 of Siegel and Zhou
(`arXiv:2607.08000`).

## Main definitions

* `Papers.arxiv_2607_08000.FOLSequent`: first-order sequent `Γ ⊢ φ`.
* `Papers.arxiv_2607_08000.FOLRule` and `FOLRule.IsInstance`: all 16 inference rules of
  `RULES_FOL` (Figures 2–3), including the exact quantifier side conditions for `I∀`, `E∀`, `I∃`,
  and `E∃`.
* `Papers.arxiv_2607_08000.FOLDerivationTree`, `FOLDerivationTree.IsValid`, `FOLDerivable`:
  Definition 3.1's inductive triple `(s, R, (D₁, ..., Dₙ))` for `N_FOL`.
* `Papers.arxiv_2607_08000.FOLLinearStep`, `checkFOLLinear`, `folLinearToTree`: linear format
  and computable checker for `N_FOL` derivations.
* `Papers.arxiv_2607_08000.lapExampleLang`: first-order language with constant `c`, unary
  predicate `P`, and binary predicate `R` used for the paper's worked examples.

## Main results

* `Papers.arxiv_2607_08000.FOLRule.checkInstance_eq_true_iff` and
  `FOLDerivationTree.check_eq_true_iff`: soundness and completeness of computable `N_FOL` rule
  and derivation checking when variables are infinite.
* `Papers.arxiv_2607_08000.isValid_folLinearToTree`: soundness of LAP's linear FOL checker.
* `Papers.arxiv_2607_08000.fol_soundness`: soundness of `N_FOL` in every Mathlib
  `FirstOrder.Language.Structure`.
* `Papers.arxiv_2607_08000.exAllToExists_valid`: valid 3-step derivation of
  `∀x. P(x) ⊢ ∃y. P(y)` (`main.tex:576-588`).
* `Papers.arxiv_2607_08000.quantifierDual_valid`: valid 7-node derivation of
  `∀x. ¬P(x) ⊢ ¬∃x. P(x)` (Figures 4–5, `main.tex:620-688, 704`).
* `Papers.arxiv_2607_08000.badEexists1_step3_violates_exE`,
  `check_badEexists1Tree`, and `badEexists1_not_semanticallyValid`: formal
  verification of Figure 7 (`badEexists1.lap`, `main.tex:743-785`) and semantic invalidity of
  `∃x. P(x) ⊢ P(y)`.
* `Papers.arxiv_2607_08000.capture_violates_allE_and_soundness`: sharpness of Side Condition 2
  ("`t` is free for `x` in `φ`").
-/

public section

namespace Papers.arxiv_2607_08000

open FirstOrder FirstOrder.Language

universe u v w w'

/-- A first-order sequent `Γ ⊢ φ` (`main.tex:478-517`). -/
@[ext] structure FOLSequent (L : Language.{u, v}) (Var : Type w) where
  /-- Antecedent context `Γ` (finite set of formulas). -/
  ctx : Finset (FOLFormula L Var)
  /-- Succedent formula `φ`. -/
  concl : FOLFormula L Var

instance instDecidableEqFOLSequent {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] [∀ n, DecidableEq (L.Functions n)] [∀ n, DecidableEq (L.Relations n)] :
    DecidableEq (FOLSequent L Var) :=
  fun s t ↦ decidable_of_iff (s.ctx = t.ctx ∧ s.concl = t.concl) FOLSequent.ext_iff.symm

/-- Tarski semantic validity of a first-order sequent `Γ ⊨ φ` in a fixed `L`-structure `M`. -/
def FOLSequent.SemanticallyValidIn {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]
    (M : Type w') [L.Structure M] (s : FOLSequent L Var) : Prop :=
  ∀ v : Var → M, (∀ ψ ∈ s.ctx, ψ.Realize M v) → s.concl.Realize M v

/-- The 16 inference rules `RULES_FOL` of `N_FOL`: the 12 propositional rules of Figure 2 plus
the 4 quantifier rules of Figure 3 (`\label{fig:natfol:rules}`, `main.tex:431-517`). -/
inductive FOLRule : Type where
  /-- Assumption rule `(Ax)`. -/
  | ax
  /-- Reductio ad absurdum `(RAA)`. -/
  | raa
  /-- Implication introduction `(I→)`. -/
  | impI
  /-- Negation introduction `(I¬)`. -/
  | negI
  /-- Conjunction introduction `(I∧)`. -/
  | andI
  /-- Left disjunction introduction `(I∨,1)`. -/
  | orI1
  /-- Right disjunction introduction `(I∨,2)`. -/
  | orI2
  /-- Implication elimination `(E→)`. -/
  | impE
  /-- Negation elimination `(E¬)`. -/
  | negE
  /-- Left conjunction elimination `(E∧,1)`. -/
  | andE1
  /-- Right conjunction elimination `(E∧,2)`. -/
  | andE2
  /-- Disjunction elimination `(E∨)`. -/
  | orE
  /-- Universal introduction `(I∀)` (Figure 3, `main.tex:489-494`). -/
  | allI
  /-- Universal elimination `(E∀)` (Figure 3, `main.tex:495-499`). -/
  | allE
  /-- Existential introduction `(I∃)` (Figure 3, `main.tex:500-504`). -/
  | exI
  /-- Existential elimination `(E∃)` (Figure 3, `main.tex:505-512`). -/
  | exE
  deriving DecidableEq

/-- Number of premises of each rule in `RULES_FOL`. -/
def FOLRule.arity : FOLRule → ℕ
  | .ax => 0
  | .raa | .impI | .negI | .orI1 | .orI2 | .andE1 | .andE2 | .allI | .allE | .exI => 1
  | .andI | .impE | .negE | .exE => 2
  | .orE => 3

/-- Exact rule-instance relation for `RULES_FOL` (Figures 2 and 3, `main.tex:431-517`), retaining
every side condition verbatim. -/
def FOLRule.IsInstance {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] [DecidableEq (FOLFormula L Var)]
    (r : FOLRule) (prems : List (FOLSequent L Var)) (concl : FOLSequent L Var) : Prop :=
  match r with
  | .ax => prems = [] ∧ concl.concl ∈ concl.ctx
  | .raa => prems = [⟨insert (.neg concl.concl) concl.ctx, .falsum⟩]
  | .impI => ∃ A B, concl.concl = .imp A B ∧ prems = [⟨insert A concl.ctx, B⟩]
  | .negI => ∃ A, concl.concl = .neg A ∧ prems = [⟨insert A concl.ctx, .falsum⟩]
  | .andI => ∃ A B, concl.concl = .and A B ∧ prems = [⟨concl.ctx, A⟩, ⟨concl.ctx, B⟩]
  | .orI1 => ∃ A B, concl.concl = .or A B ∧ prems = [⟨concl.ctx, A⟩]
  | .orI2 => ∃ A B, concl.concl = .or A B ∧ prems = [⟨concl.ctx, B⟩]
  | .impE => ∃ A, prems = [⟨concl.ctx, A⟩, ⟨concl.ctx, .imp A concl.concl⟩]
  | .negE => ∃ A, prems = [⟨concl.ctx, A⟩, ⟨concl.ctx, .neg A⟩]
  | .andE1 => ∃ B, prems = [⟨concl.ctx, .and concl.concl B⟩]
  | .andE2 => ∃ A, prems = [⟨concl.ctx, .and A concl.concl⟩]
  | .orE =>
      ∃ A B,
        prems = [⟨concl.ctx, .or A B⟩, ⟨insert A concl.ctx, concl.concl⟩,
          ⟨insert B concl.ctx, concl.concl⟩]
  | .allI =>
      ∃ x φ y,
        concl.concl = .all x φ ∧
        prems = [⟨concl.ctx, φ.substVar x (.var y)⟩] ∧
        φ.IsFreeFor (.var y) x ∧
        y ∉ FOLFormula.ctxFreeVars concl.ctx ∧
        y ∉ φ.freeVars
  | .allE =>
      ∃ x φ t,
        prems = [⟨concl.ctx, .all x φ⟩] ∧
        concl.concl = φ.substVar x t ∧
        φ.IsFreeFor t x
  | .exI =>
      ∃ x φ t,
        concl.concl = .ex x φ ∧
        prems = [⟨concl.ctx, φ.substVar x t⟩] ∧
        φ.IsFreeFor t x
  | .exE =>
      ∃ x φ y,
        prems = [⟨concl.ctx, .ex x φ⟩,
          ⟨insert (φ.substVar x (.var y)) concl.ctx, concl.concl⟩] ∧
        φ.IsFreeFor (.var y) x ∧
        y ∉ FOLFormula.ctxFreeVars concl.ctx ∧
        y ∉ φ.freeVars ∧
        y ∉ concl.concl.freeVars

/-- Every valid `RULES_FOL` instance has premise count equal to `r.arity`. -/
theorem FOLRule.IsInstance.length_eq_arity {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] [DecidableEq (FOLFormula L Var)]
    {r : FOLRule} {prems : List (FOLSequent L Var)} {concl : FOLSequent L Var}
    (h : r.IsInstance prems concl) : prems.length = r.arity := by
  cases r with
  | ax => rcases h with ⟨rfl, _⟩; rfl
  | raa => rw [FOLRule.IsInstance] at h; rw [h]; rfl
  | impI | andI | orI1 | orI2 => rcases h with ⟨_, _, _, rfl⟩; rfl
  | negI => rcases h with ⟨_, _, rfl⟩; rfl
  | impE | negE | andE1 | andE2 => rcases h with ⟨_, rfl⟩; rfl
  | orE => rcases h with ⟨_, _, rfl⟩; rfl
  | allI => rcases h with ⟨_, _, _, _, rfl, _, _, _⟩; rfl
  | allE => rcases h with ⟨_, _, _, rfl, _, _⟩; rfl
  | exI => rcases h with ⟨_, _, _, _, rfl, _⟩; rfl
  | exE => rcases h with ⟨_, _, _, rfl, _, _, _, _⟩; rfl

/-! ### Executable Rule Checker for `RULES_FOL` (`lap check -lang fol`) -/

private def checkSubstTermMatch {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] [∀ n, DecidableEq (L.Functions n)] [∀ n, DecidableEq (L.Relations n)]
    (x : Var) (φ ψ : FOLFormula L Var) : Bool :=
  if x ∈ φ.freeVars then
    match FOLFormula.extractSubst x φ ψ with
    | some t => decide (ψ = φ.substVar x t) && φ.isFreeFor t x
    | none => false
  else
    decide (ψ = φ)

private theorem checkSubstTermMatch_eq_true_iff {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] [∀ n, DecidableEq (L.Functions n)] [∀ n, DecidableEq (L.Relations n)]
    (x : Var) (φ ψ : FOLFormula L Var) :
    checkSubstTermMatch x φ ψ = true ↔ ∃ t : L.Term Var, ψ = φ.substVar x t ∧ φ.IsFreeFor t x := by
  unfold checkSubstTermMatch
  by_cases hx : x ∈ φ.freeVars
  · simp only [hx, ↓reduceIte]
    constructor
    · intro h
      cases hext : FOLFormula.extractSubst x φ ψ with
      | none => rw [hext] at h; simp at h
      | some t =>
        rw [hext] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, FOLFormula.isFreeFor_eq_true_iff] at h
        exact ⟨t, h.1, h.2⟩
    · rintro ⟨t, rfl, hfree⟩
      rw [FOLFormula.extractSubst_substVar hx]
      simp [FOLFormula.isFreeFor_eq_true_iff, hfree]
  · simp only [hx, ↓reduceIte, decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨Term.var x, (FOLFormula.substVar_of_not_mem_freeVars hx).symm,
        FOLFormula.isFreeFor_of_not_mem_freeVars hx⟩
    · rintro ⟨t, rfl, _⟩
      exact FOLFormula.substVar_of_not_mem_freeVars hx

private def checkEigenVarMatch {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] [∀ n, DecidableEq (L.Functions n)] [∀ n, DecidableEq (L.Relations n)]
    (forbid : Finset Var) (x : Var) (φ ψ : FOLFormula L Var) : Bool :=
  if x ∈ φ.freeVars then
    match FOLFormula.extractSubst x φ ψ with
    | some (.var y) =>
        decide (ψ = φ.substVar x (.var y)) &&
        φ.isFreeFor (.var y) x &&
        decide (y ∉ forbid)
    | _ => false
  else
    decide (ψ = φ)

private theorem checkEigenVarMatch_eq_true_iff {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] [Infinite Var]
    [∀ n, DecidableEq (L.Functions n)] [∀ n, DecidableEq (L.Relations n)]
    (forbid : Finset Var) (x : Var) (φ ψ : FOLFormula L Var) :
    checkEigenVarMatch forbid x φ ψ = true ↔
      ∃ y : Var, ψ = φ.substVar x (.var y) ∧ φ.IsFreeFor (.var y) x ∧ y ∉ forbid := by
  unfold checkEigenVarMatch
  by_cases hx : x ∈ φ.freeVars
  · simp only [hx, ↓reduceIte]
    constructor
    · intro h
      cases hext : FOLFormula.extractSubst x φ ψ with
      | none => rw [hext] at h; simp at h
      | some t =>
        rw [hext] at h
        cases t with
        | var y =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, FOLFormula.isFreeFor_eq_true_iff] at h
          exact ⟨y, h.1.1, h.1.2, h.2⟩
        | func _ _ => simp at h
    · rintro ⟨y, rfl, hfree, hy⟩
      rw [FOLFormula.extractSubst_substVar hx]
      simp [FOLFormula.isFreeFor_eq_true_iff, hfree, hy]
  · simp only [hx, ↓reduceIte, decide_eq_true_eq]
    constructor
    · rintro rfl
      obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset forbid
      exact ⟨y, (FOLFormula.substVar_of_not_mem_freeVars hx).symm,
        FOLFormula.isFreeFor_of_not_mem_freeVars hx, hy⟩
    · rintro ⟨y, rfl, _, _⟩
      exact FOLFormula.substVar_of_not_mem_freeVars hx

/-- Executable rule-instance checker for all 16 rules of `RULES_FOL` (`lap check -lang fol`). -/
def FOLRule.checkInstance {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] [∀ n, DecidableEq (L.Functions n)] [∀ n, DecidableEq (L.Relations n)]
    (r : FOLRule) (prems : List (FOLSequent L Var)) (concl : FOLSequent L Var) : Bool :=
  match r, prems, concl with
  | .ax, [], ⟨Γ, A⟩ => decide (A ∈ Γ)
  | .raa, [p], ⟨Γ, A⟩ => decide (p = ⟨insert (.neg A) Γ, .falsum⟩)
  | .impI, [p], ⟨Γ, .imp A B⟩ => decide (p = ⟨insert A Γ, B⟩)
  | .negI, [p], ⟨Γ, .neg A⟩ => decide (p = ⟨insert A Γ, .falsum⟩)
  | .andI, [p₁, p₂], ⟨Γ, .and A B⟩ => decide (p₁ = ⟨Γ, A⟩ ∧ p₂ = ⟨Γ, B⟩)
  | .orI1, [p], ⟨Γ, .or A _⟩ => decide (p = ⟨Γ, A⟩)
  | .orI2, [p], ⟨Γ, .or _ B⟩ => decide (p = ⟨Γ, B⟩)
  | .impE, [p₁, p₂], ⟨Γ, B⟩ => decide (p₁.ctx = Γ ∧ p₂ = ⟨Γ, .imp p₁.concl B⟩)
  | .negE, [p₁, p₂], ⟨Γ, _⟩ => decide (p₁.ctx = Γ ∧ p₂ = ⟨Γ, .neg p₁.concl⟩)
  | .andE1, [⟨Γ', .and A _⟩], ⟨Γ, A'⟩ => decide (Γ' = Γ ∧ A = A')
  | .andE2, [⟨Γ', .and _ B⟩], ⟨Γ, B'⟩ => decide (Γ' = Γ ∧ B = B')
  | .orE, [⟨Γ₁, .or A B⟩, p₂, p₃], ⟨Γ, C⟩ =>
      decide (Γ₁ = Γ ∧ p₂ = ⟨insert A Γ, C⟩ ∧ p₃ = ⟨insert B Γ, C⟩)
  | .allI, [⟨Γ', ψ⟩], ⟨Γ, .all x φ⟩ =>
      decide (Γ' = Γ) && checkEigenVarMatch (FOLFormula.ctxFreeVars Γ ∪ φ.freeVars) x φ ψ
  | .allE, [⟨Γ', .all x φ⟩], ⟨Γ, ψ⟩ =>
      decide (Γ' = Γ) && checkSubstTermMatch x φ ψ
  | .exI, [⟨Γ', ψ⟩], ⟨Γ, .ex x φ⟩ =>
      decide (Γ' = Γ) && checkSubstTermMatch x φ ψ
  | .exE, [⟨Γ₁, .ex x φ⟩, ⟨Γ₂, θ'⟩], ⟨Γ, θ⟩ =>
      decide (Γ₁ = Γ ∧ θ' = θ ∧
        ∃ ψ ∈ Γ₂,
          Γ₂ = insert ψ Γ ∧
          checkEigenVarMatch (FOLFormula.ctxFreeVars Γ ∪ φ.freeVars ∪ θ.freeVars) x φ ψ = true)
  | _, _, _ => false

/-- **Soundness and completeness of the computable `RULES_FOL` instance checker** when variables
are infinite (as in LAP, where identifiers are unbounded strings). -/
theorem FOLRule.checkInstance_eq_true_iff {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] [Infinite Var]
    [∀ n, DecidableEq (L.Functions n)] [∀ n, DecidableEq (L.Relations n)]
    (r : FOLRule) (prems : List (FOLSequent L Var)) (concl : FOLSequent L Var) :
    r.checkInstance prems concl = true ↔ r.IsInstance prems concl := by
  rcases concl with ⟨Γ, C⟩
  cases r with
  | ax => rcases prems with _ | ⟨_, _⟩ <;> simp [checkInstance, IsInstance]
  | raa => rcases prems with _ | ⟨p, _ | ⟨_, _⟩⟩ <;> simp [checkInstance, IsInstance]
  | impI | negI | orI1 | orI2 =>
    rcases prems with _ | ⟨p, _ | ⟨_, _⟩⟩ <;> cases C <;> simp [checkInstance, IsInstance]
  | andI =>
    rcases prems with _ | ⟨p₁, _ | ⟨p₂, _ | ⟨_, _⟩⟩⟩ <;>
      cases C <;> simp [checkInstance, IsInstance]
  | impE | negE =>
    rcases prems with _ | ⟨⟨Γ₁, A₁⟩, _ | ⟨p₂, _ | ⟨_, _⟩⟩⟩ <;> simp [checkInstance, IsInstance]
  | andE1 | andE2 =>
    rcases prems with _ | ⟨⟨Γ', F⟩, _ | ⟨_, _⟩⟩
    all_goals first
      | (simp [checkInstance, IsInstance]; done)
      | (cases F <;> simp [checkInstance, IsInstance])
  | orE =>
    rcases prems with _ | ⟨⟨Γ₁, F⟩, _ | ⟨p₂, _ | ⟨p₃, _ | ⟨_, _⟩⟩⟩⟩
    all_goals first
      | (simp [checkInstance, IsInstance]; done)
      | (cases F <;> simp [checkInstance, IsInstance])
  | allI =>
    rcases prems with _ | ⟨⟨Γ', ψ⟩, _ | ⟨_, _⟩⟩
    all_goals cases C
    all_goals first
      | (simp [checkInstance, IsInstance]; done)
      | (simp only [checkInstance, Bool.and_eq_true, decide_eq_true_eq,
          checkEigenVarMatch_eq_true_iff, Finset.mem_union, not_or, IsInstance,
          FOLFormula.all.injEq, List.cons.injEq, FOLSequent.mk.injEq, and_true]
         constructor
         · rintro ⟨rfl, y, rfl, hfree, hΓ, hφ⟩
           exact ⟨_, _, y, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hfree, hΓ, hφ⟩
         · rintro ⟨_, _, y, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hfree, hΓ, hφ⟩
           exact ⟨rfl, y, rfl, hfree, hΓ, hφ⟩)
  | allE =>
    rcases prems with _ | ⟨⟨Γ', F⟩, _ | ⟨_, _⟩⟩
    all_goals first
      | (simp [checkInstance, IsInstance]; done)
      | (cases F
         all_goals first
           | (simp [checkInstance, IsInstance]; done)
           | (simp only [checkInstance, Bool.and_eq_true, decide_eq_true_eq,
                checkSubstTermMatch_eq_true_iff, IsInstance, List.cons.injEq,
                FOLSequent.mk.injEq, FOLFormula.all.injEq, and_true]
              constructor
              · rintro ⟨rfl, t, rfl, hfree⟩
                exact ⟨_, _, t, ⟨rfl, rfl, rfl⟩, rfl, hfree⟩
              · rintro ⟨_, _, t, ⟨rfl, rfl, rfl⟩, rfl, hfree⟩
                exact ⟨rfl, t, rfl, hfree⟩))
  | exI =>
    rcases prems with _ | ⟨⟨Γ', ψ⟩, _ | ⟨_, _⟩⟩
    all_goals cases C
    all_goals first
      | (simp [checkInstance, IsInstance]; done)
      | (simp only [checkInstance, Bool.and_eq_true, decide_eq_true_eq,
          checkSubstTermMatch_eq_true_iff, IsInstance, FOLFormula.ex.injEq,
          List.cons.injEq, FOLSequent.mk.injEq, and_true]
         constructor
         · rintro ⟨rfl, t, rfl, hfree⟩
           exact ⟨_, _, t, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hfree⟩
         · rintro ⟨_, _, t, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hfree⟩
           exact ⟨rfl, t, rfl, hfree⟩)
  | exE =>
    rcases prems with _ | ⟨⟨Γ₁, F⟩, _ | ⟨⟨Γ₂, θ'⟩, _ | ⟨_, _⟩⟩⟩
    all_goals first
      | (simp [checkInstance, IsInstance]; done)
      | (cases F
         all_goals first
           | (simp [checkInstance, IsInstance]; done)
           | (simp only [checkInstance, decide_eq_true_eq, checkEigenVarMatch_eq_true_iff,
                Finset.mem_union, not_or, IsInstance, List.cons.injEq, FOLSequent.mk.injEq,
                FOLFormula.ex.injEq, and_true]
              constructor
              · rintro ⟨rfl, rfl, ψ, _, rfl, y, rfl, hfree, ⟨hΓ, hφ⟩, hθ⟩
                exact ⟨_, _, y, ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩, hfree, hΓ, hφ, hθ⟩
              · rintro ⟨_, _, y, ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩, hfree, hΓ, hφ, hθ⟩
                exact ⟨rfl, rfl, _, Finset.mem_insert_self _ _, rfl, y, rfl, hfree,
                  ⟨hΓ, hφ⟩, hθ⟩))

/-! ### Definition 3.1 for `N_FOL`: Candidate Trees, Valid Derivations, and Linear Checker -/

/-- Candidate `N_FOL` derivation triple `D = (s, R, (D₁, ..., Dₙ))` (Definition 3.1 extended to
`RULES_FOL`, `main.tex:413-429, 478-482`). -/
inductive FOLDerivationTree (L : Language.{u, v}) (Var : Type w) : Type max u v w where
  /-- A derivation node `(concl, rule, subderivs)`. -/
  | mk (concl : FOLSequent L Var) (rule : FOLRule) (subderivs : List (FOLDerivationTree L Var))

namespace FOLDerivationTree

variable {L : Language.{u, v}} {Var : Type w}

/-- Conclusion sequent `s` of a candidate `N_FOL` derivation tree. -/
def concl : FOLDerivationTree L Var → FOLSequent L Var
  | .mk s _ _ => s

/-- Inference rule `R` applied at the root. -/
def rule : FOLDerivationTree L Var → FOLRule
  | .mk _ r _ => r

/-- Immediate subderivations `(D₁, ..., Dₙ)`. -/
def subderivs : FOLDerivationTree L Var → List (FOLDerivationTree L Var)
  | .mk _ _ ds => ds

@[simp] theorem concl_mk (s : FOLSequent L Var) (r : FOLRule)
    (ds : List (FOLDerivationTree L Var)) :
    (FOLDerivationTree.mk s r ds).concl = s := by rfl
@[simp] theorem rule_mk (s : FOLSequent L Var) (r : FOLRule)
    (ds : List (FOLDerivationTree L Var)) :
    (FOLDerivationTree.mk s r ds).rule = r := by rfl
@[simp] theorem subderivs_mk (s : FOLSequent L Var) (r : FOLRule)
    (ds : List (FOLDerivationTree L Var)) :
    (FOLDerivationTree.mk s r ds).subderivs = ds := by rfl

/-- Number of nodes in an `N_FOL` derivation tree (`main.tex:704`). -/
def nodeCount : FOLDerivationTree L Var → ℕ
  | .mk _ _ ds => 1 + nodeCountList ds
where
  /-- Sum of node counts over a list of subderivations. -/
  nodeCountList : List (FOLDerivationTree L Var) → ℕ
    | [] => 0
    | d :: ds => d.nodeCount + nodeCountList ds

/-- Definition 3.1 validity for `N_FOL` derivation trees (`main.tex:413-429, 478-482`). -/
inductive IsValid [DecidableEq Var] [DecidableEq (FOLFormula L Var)] :
    FOLDerivationTree L Var → Prop where
  /-- Root rule validity and recursive subderivation validity. -/
  | mk {s : FOLSequent L Var} {r : FOLRule} {ds : List (FOLDerivationTree L Var)}
      (hinst : r.IsInstance (ds.map FOLDerivationTree.concl) s)
      (hsub : ∀ d ∈ ds, d.IsValid) :
      IsValid (.mk s r ds)

/-- Computable validity checker for candidate `N_FOL` derivation trees (`lap check -lang fol`). -/
def check [DecidableEq Var] [∀ n, DecidableEq (L.Functions n)] [∀ n, DecidableEq (L.Relations n)] :
    FOLDerivationTree L Var → Bool
  | .mk s r ds => r.checkInstance (ds.map concl) s && checkList ds
where
  /-- Check a list of immediate subderivations. -/
  checkList : List (FOLDerivationTree L Var) → Bool
    | [] => true
    | d :: ds => d.check && checkList ds

private theorem checkList_eq_true_iff [DecidableEq Var]
    [∀ n, DecidableEq (L.Functions n)] [∀ n, DecidableEq (L.Relations n)]
    (ds : List (FOLDerivationTree L Var))
    (ih : ∀ d ∈ ds, d.check = true ↔ d.IsValid) :
    check.checkList ds = true ↔ ∀ d ∈ ds, d.IsValid := by
  induction ds with
  | nil => simp [check.checkList]
  | cons d ds ihds =>
    simp only [check.checkList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    rw [ih d List.mem_cons_self, ihds (fun d' hd' ↦ ih d' (List.mem_cons_of_mem d hd'))]

/-- **Soundness and completeness of the `N_FOL` tree derivation checker** over an infinite variable
type. -/
theorem check_eq_true_iff [DecidableEq Var] [Infinite Var]
    [∀ n, DecidableEq (L.Functions n)] [∀ n, DecidableEq (L.Relations n)]
    (d : FOLDerivationTree L Var) :
    d.check = true ↔ d.IsValid := by
  cases d with
  | mk s r ds =>
    have ih : ∀ d' ∈ ds, d'.check = true ↔ d'.IsValid := by
      intro d' hd'
      have hsz : sizeOf d' < sizeOf (FOLDerivationTree.mk s r ds) := by
        have hmem := List.sizeOf_lt_of_mem hd'
        simp only [mk.sizeOf_spec]
        omega
      exact check_eq_true_iff d'
    simp only [check, Bool.and_eq_true, FOLRule.checkInstance_eq_true_iff,
      checkList_eq_true_iff ds ih]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ .mk h₁ h₂, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩
termination_by sizeOf d

end FOLDerivationTree

/-- Derivability in `N_FOL`: existence of a valid Definition 3.1 derivation tree for `s`. -/
def FOLDerivable {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] [DecidableEq (FOLFormula L Var)]
    (s : FOLSequent L Var) : Prop :=
  ∃ d : FOLDerivationTree L Var, d.concl = s ∧ d.IsValid

/-- One numbered step in LAP's linear FOL derivation syntax (`main.tex:548-589`). -/
@[ext] structure FOLLinearStep (L : Language.{u, v}) (Var : Type w) where
  /-- Sequent proved at this line. -/
  concl : FOLSequent L Var
  /-- Rule applied at this line. -/
  rule : FOLRule
  /-- 0-based line indices of premises (strictly smaller than the current line index). -/
  premises : List ℕ

/-- Check a single step `i` of a linear `N_FOL` derivation. -/
def checkFOLLinearStep {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] [∀ n, DecidableEq (L.Functions n)] [∀ n, DecidableEq (L.Relations n)]
    (steps : List (FOLLinearStep L Var)) (i : ℕ) (step : FOLLinearStep L Var) : Bool :=
  if step.premises.all (fun j ↦ decide (j < i)) then
    let premSeqs := step.premises.filterMap (fun j ↦ (steps[j]?).map FOLLinearStep.concl)
    step.rule.checkInstance premSeqs step.concl
  else
    false

/-- Check an entire non-empty linear `N_FOL` derivation (`lap check -lang fol`). -/
def checkFOLLinear {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] [∀ n, DecidableEq (L.Functions n)] [∀ n, DecidableEq (L.Relations n)]
    (steps : List (FOLLinearStep L Var)) : Bool :=
  !steps.isEmpty &&
    (steps.zipIdx.all fun ⟨step, i⟩ ↦ checkFOLLinearStep steps i step)

/-- Reconstruct the Definition 3.1 `N_FOL` derivation tree for line `i` (`main.tex:690-696`). -/
def folLinearStepToTree {L : Language.{u, v}} {Var : Type w}
    (steps : List (FOLLinearStep L Var)) : ℕ → Option (FOLDerivationTree L Var)
  | i =>
    match steps[i]? with
    | none => none
    | some step =>
      if h : step.premises.all (fun j ↦ decide (j < i)) then
        let sub := step.premises.attach.filterMap fun ⟨j, hj⟩ ↦
          have : j < i := of_decide_eq_true (List.all_eq_true.1 h j hj)
          folLinearStepToTree steps j
        some (.mk step.concl step.rule sub)
      else
        none
termination_by i => i

/-- Build the root Definition 3.1 derivation tree from a non-empty linear `N_FOL` derivation. -/
def folLinearToTree {L : Language.{u, v}} {Var : Type w}
    (steps : List (FOLLinearStep L Var)) : Option (FOLDerivationTree L Var) :=
  if steps.isEmpty then none else folLinearStepToTree steps (steps.length - 1)

private theorem folLinearStepToTree_valid {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] [Infinite Var]
    [∀ n, DecidableEq (L.Functions n)] [∀ n, DecidableEq (L.Relations n)]
    (steps : List (FOLLinearStep L Var))
    (hsteps : ∀ k step, steps[k]? = some step → checkFOLLinearStep steps k step = true) :
    ∀ (i : ℕ) (step : FOLLinearStep L Var), steps[i]? = some step →
      ∃ d : FOLDerivationTree L Var,
        folLinearStepToTree steps i = some d ∧ d.concl = step.concl ∧ d.IsValid := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro step hstep
    have hchk := hsteps i step hstep
    unfold checkFOLLinearStep at hchk
    split at hchk
    · rename_i hlt
      have hlt' : ∀ j ∈ step.premises, j < i :=
        fun j hj ↦ of_decide_eq_true (List.all_eq_true.1 hlt j hj)
      have hi_lt : i < steps.length := (List.getElem?_eq_some_iff.1 hstep).1
      let sub : List (FOLDerivationTree L Var) :=
        step.premises.attach.filterMap fun ⟨j, hj⟩ ↦ folLinearStepToTree steps j
      have hsub_map :
          sub.map FOLDerivationTree.concl =
            step.premises.filterMap (fun j ↦ (steps[j]?).map FOLLinearStep.concl) := by
        have haux : ∀ (l : List ℕ), (∀ j ∈ l, j < i) →
            (l.attach.filterMap fun ⟨j, _⟩ ↦ folLinearStepToTree steps j).map
              FOLDerivationTree.concl =
              l.filterMap (fun j ↦ (steps[j]?).map FOLLinearStep.concl) := by
          intro l hl
          induction l with
          | nil => rfl
          | cons j js ihjs =>
            have hj_lt : j < i := hl j List.mem_cons_self
            have hj_len : j < steps.length := Nat.lt_trans hj_lt hi_lt
            have hjs_lt : ∀ k ∈ js, k < i := fun k hk ↦ hl k (List.mem_cons_of_mem j hk)
            obtain ⟨dj, hdj_eq, hdj_concl, _⟩ :=
              ih j hj_lt steps[j] (List.getElem?_eq_getElem hj_len)
            have hstep_j : steps[j]? = some steps[j] := List.getElem?_eq_getElem hj_len
            simp only [List.attach_cons, List.filterMap_cons, hdj_eq, hstep_j, Option.map_some,
              List.map_cons, hdj_concl, List.filterMap_map]
            congr 1
            simpa [Function.comp_def] using ihjs hjs_lt
        exact haux step.premises hlt'
      have hsub_valid : ∀ d ∈ sub, d.IsValid := by
        intro d hd
        simp only [sub, List.mem_filterMap, List.mem_attach, true_and, Subtype.exists] at hd
        obtain ⟨j, hj, hdj⟩ := hd
        have hj_lt : j < i := hlt' j hj
        have hj_len : j < steps.length := Nat.lt_trans hj_lt hi_lt
        obtain ⟨d', hd'_eq, _, hd'_valid⟩ := ih j hj_lt steps[j] (List.getElem?_eq_getElem hj_len)
        rw [hd'_eq] at hdj
        cases hdj
        exact hd'_valid
      have hinst : step.rule.IsInstance (sub.map FOLDerivationTree.concl) step.concl := by
        rw [hsub_map]
        exact (FOLRule.checkInstance_eq_true_iff _ _ _).1 hchk
      refine ⟨.mk step.concl step.rule sub, ?_, rfl, .mk hinst hsub_valid⟩
      rw [folLinearStepToTree]
      simp [hstep, hlt, sub]
    · simp at hchk

/-- **Soundness of LAP's linear `N_FOL` checker** (`lap check -lang fol`, `main.tex:690-696`):
every accepted linear derivation builds a valid Definition 3.1 `N_FOL` derivation tree whose
conclusion is the final step's sequent. -/
theorem isValid_folLinearToTree {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] [Infinite Var]
    [∀ n, DecidableEq (L.Functions n)] [∀ n, DecidableEq (L.Relations n)]
    (steps : List (FOLLinearStep L Var)) (h : checkFOLLinear steps = true) :
    ∃ (last : FOLLinearStep L Var) (d : FOLDerivationTree L Var),
      steps.getLast? = some last ∧
      folLinearToTree steps = some d ∧
      d.concl = last.concl ∧
      d.IsValid := by
  simp only [checkFOLLinear, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at h
  obtain ⟨hne, hall⟩ := h
  have hsteps : ∀ k step, steps[k]? = some step → checkFOLLinearStep steps k step = true := by
    intro k step hk
    have hmem : (step, k) ∈ steps.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simpa using hk
    exact hall (step, k) hmem
  have hlen : 0 < steps.length := List.length_pos_iff.2 hne
  have hlast_idx : steps[steps.length - 1]? = some steps[steps.length - 1] :=
    List.getElem?_eq_getElem (Nat.sub_lt hlen Nat.zero_lt_one)
  obtain ⟨d, hd_eq, hd_concl, hd_valid⟩ :=
    folLinearStepToTree_valid steps hsteps (steps.length - 1) steps[steps.length - 1] hlast_idx
  refine ⟨steps[steps.length - 1], d, ?_, ?_, hd_concl, hd_valid⟩
  · rw [List.getLast?_eq_getElem?]
    exact hlast_idx
  · have hemp : steps.isEmpty = false := List.isEmpty_eq_false_iff.2 hne
    simp [folLinearToTree, hemp, hd_eq]

/-! ### Tarski Soundness of `N_FOL` -/

/-- Every rule of `RULES_FOL` (Figures 2–3) preserves Tarski semantic validity in every Mathlib
`FirstOrder.Language.Structure`. -/
theorem FOLRule.sound {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] [DecidableEq (FOLFormula L Var)]
    {M : Type w'} [L.Structure M]
    {r : FOLRule} {prems : List (FOLSequent L Var)} {concl : FOLSequent L Var}
    (hinst : r.IsInstance prems concl)
    (hprems : ∀ p ∈ prems, p.SemanticallyValidIn M) :
    concl.SemanticallyValidIn M := by
  intro v hv
  cases r with
  | ax => exact hv concl.concl hinst.2
  | raa =>
    rw [FOLRule.IsInstance] at hinst
    have hp := hprems ⟨insert (.neg concl.concl) concl.ctx, .falsum⟩
      (by rw [hinst]; exact List.mem_cons_self)
    by_contra hnot
    have hbot := hp v fun ψ hψ ↦ by
      rcases Finset.mem_insert.1 hψ with rfl | hψ
      · rw [FOLFormula.realize_neg]
        exact hnot
      · exact hv ψ hψ
    exact (FOLFormula.realize_falsum v).1 hbot
  | impI =>
    rcases hinst with ⟨A, B, hconcl, hprems_eq⟩
    have hp := hprems ⟨insert A concl.ctx, B⟩ (by rw [hprems_eq]; exact List.mem_cons_self)
    rw [hconcl, FOLFormula.realize_imp]
    intro hA
    exact hp v fun ψ hψ ↦ by
      rcases Finset.mem_insert.1 hψ with rfl | hψ
      · exact hA
      · exact hv ψ hψ
  | negI =>
    rcases hinst with ⟨A, hconcl, hprems_eq⟩
    have hp := hprems ⟨insert A concl.ctx, .falsum⟩ (by rw [hprems_eq]; exact List.mem_cons_self)
    rw [hconcl, FOLFormula.realize_neg]
    intro hA
    have hbot := hp v fun ψ hψ ↦ by
      rcases Finset.mem_insert.1 hψ with rfl | hψ
      · exact hA
      · exact hv ψ hψ
    exact (FOLFormula.realize_falsum v).1 hbot
  | andI =>
    rcases hinst with ⟨A, B, hconcl, hprems_eq⟩
    have hA := hprems ⟨concl.ctx, A⟩ (by rw [hprems_eq]; exact List.mem_cons_self) v hv
    have hB := hprems ⟨concl.ctx, B⟩
      (by rw [hprems_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self) v hv
    rw [hconcl, FOLFormula.realize_and]
    exact ⟨hA, hB⟩
  | orI1 =>
    rcases hinst with ⟨A, B, hconcl, hprems_eq⟩
    have hA := hprems ⟨concl.ctx, A⟩ (by rw [hprems_eq]; exact List.mem_cons_self) v hv
    rw [hconcl, FOLFormula.realize_or]
    exact Or.inl hA
  | orI2 =>
    rcases hinst with ⟨A, B, hconcl, hprems_eq⟩
    have hB := hprems ⟨concl.ctx, B⟩ (by rw [hprems_eq]; exact List.mem_cons_self) v hv
    rw [hconcl, FOLFormula.realize_or]
    exact Or.inr hB
  | impE =>
    rcases hinst with ⟨A, hprems_eq⟩
    have hA := hprems ⟨concl.ctx, A⟩ (by rw [hprems_eq]; exact List.mem_cons_self) v hv
    have hAB := hprems ⟨concl.ctx, .imp A concl.concl⟩
      (by rw [hprems_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self) v hv
    exact (FOLFormula.realize_imp v A concl.concl).1 hAB hA
  | negE =>
    rcases hinst with ⟨A, hprems_eq⟩
    have hA := hprems ⟨concl.ctx, A⟩ (by rw [hprems_eq]; exact List.mem_cons_self) v hv
    have hnA := hprems ⟨concl.ctx, .neg A⟩
      (by rw [hprems_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self) v hv
    exact False.elim ((FOLFormula.realize_neg v A).1 hnA hA)
  | andE1 =>
    rcases hinst with ⟨B, hprems_eq⟩
    have hAB := hprems ⟨concl.ctx, .and concl.concl B⟩
      (by rw [hprems_eq]; exact List.mem_cons_self) v hv
    exact ((FOLFormula.realize_and v concl.concl B).1 hAB).1
  | andE2 =>
    rcases hinst with ⟨A, hprems_eq⟩
    have hAB := hprems ⟨concl.ctx, .and A concl.concl⟩
      (by rw [hprems_eq]; exact List.mem_cons_self) v hv
    exact ((FOLFormula.realize_and v A concl.concl).1 hAB).2
  | orE =>
    rcases hinst with ⟨A, B, hprems_eq⟩
    have hAB := hprems ⟨concl.ctx, .or A B⟩ (by rw [hprems_eq]; exact List.mem_cons_self) v hv
    have hAC := hprems ⟨insert A concl.ctx, concl.concl⟩
      (by rw [hprems_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    have hBC := hprems ⟨insert B concl.ctx, concl.concl⟩ (by
      rw [hprems_eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rcases (FOLFormula.realize_or v A B).1 hAB with hA | hB
    · exact hAC v fun ψ hψ ↦ by
        rcases Finset.mem_insert.1 hψ with rfl | hψ
        · exact hA
        · exact hv ψ hψ
    · exact hBC v fun ψ hψ ↦ by
        rcases Finset.mem_insert.1 hψ with rfl | hψ
        · exact hB
        · exact hv ψ hψ
  | allI =>
    rcases hinst with ⟨x, φ, y, hconcl, hprems_eq, hfree, hyΓ, hyφ⟩
    have hp := hprems ⟨concl.ctx, φ.substVar x (.var y)⟩
      (by rw [hprems_eq]; exact List.mem_cons_self)
    rw [hconcl, FOLFormula.realize_all]
    intro a
    let v' : Var → M := Function.update v y a
    have hv' : ∀ ψ ∈ concl.ctx, ψ.Realize M v' := fun ψ hψ ↦ by
      refine (FOLFormula.realize_congr fun z hz ↦ ?_).1 (hv ψ hψ)
      have hzy : z ≠ y := fun heq ↦ hyΓ (FOLFormula.mem_ctxFreeVars.2 ⟨ψ, hψ, heq ▸ hz⟩)
      exact (Function.update_of_ne hzy a v).symm
    have hsub := (FOLFormula.realize_substVar v' hfree).1 (hp v' hv')
    refine (FOLFormula.realize_congr fun z hz ↦ ?_).1 hsub
    by_cases hzx : z = x
    · subst hzx
      simp [v']
    · have hzy : z ≠ y := fun heq ↦ hyφ (heq ▸ hz)
      simp [v', Function.update_of_ne hzx, Function.update_of_ne hzy]
  | allE =>
    rcases hinst with ⟨x, φ, t, hprems_eq, hconcl, hfree⟩
    have hp := hprems ⟨concl.ctx, .all x φ⟩ (by rw [hprems_eq]; exact List.mem_cons_self) v hv
    rw [hconcl, FOLFormula.realize_substVar v hfree]
    exact (FOLFormula.realize_all v x φ).1 hp (t.realize v)
  | exI =>
    rcases hinst with ⟨x, φ, t, hconcl, hprems_eq, hfree⟩
    have hp := hprems ⟨concl.ctx, φ.substVar x t⟩ (by rw [hprems_eq]; exact List.mem_cons_self) v hv
    rw [hconcl, FOLFormula.realize_ex]
    exact ⟨t.realize v, (FOLFormula.realize_substVar v hfree).1 hp⟩
  | exE =>
    rcases hinst with ⟨x, φ, y, hprems_eq, hfree, hyΓ, hyφ, hyθ⟩
    have hex := hprems ⟨concl.ctx, .ex x φ⟩ (by rw [hprems_eq]; exact List.mem_cons_self) v hv
    have hstep := hprems ⟨insert (φ.substVar x (.var y)) concl.ctx, concl.concl⟩
      (by rw [hprems_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    rcases (FOLFormula.realize_ex v x φ).1 hex with ⟨a, ha⟩
    let v' : Var → M := Function.update v y a
    have hv' : ∀ ψ ∈ insert (φ.substVar x (.var y)) concl.ctx, ψ.Realize M v' := fun ψ hψ ↦ by
      rcases Finset.mem_insert.1 hψ with rfl | hψ
      · rw [FOLFormula.realize_substVar v' hfree]
        refine (FOLFormula.realize_congr fun z hz ↦ ?_).1 ha
        by_cases hzx : z = x
        · subst hzx; simp [v']
        · have hzy : z ≠ y := fun heq ↦ hyφ (heq ▸ hz)
          simp [v', Function.update_of_ne hzx, Function.update_of_ne hzy]
      · refine (FOLFormula.realize_congr fun z hz ↦ ?_).1 (hv ψ hψ)
        have hzy : z ≠ y := fun heq ↦ hyΓ (FOLFormula.mem_ctxFreeVars.2 ⟨ψ, hψ, heq ▸ hz⟩)
        exact (Function.update_of_ne hzy a v).symm
    refine (FOLFormula.realize_congr fun z hz ↦ ?_).1 (hstep v' hv')
    have hzy : z ≠ y := fun heq ↦ hyθ (heq ▸ hz)
    exact Function.update_of_ne hzy a v

/-- **Soundness of `N_FOL` derivation trees** in every `FirstOrder.Language.Structure`. -/
theorem FOLDerivationTree.sound {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] [DecidableEq (FOLFormula L Var)]
    {M : Type w'} [L.Structure M] {d : FOLDerivationTree L Var} (hd : d.IsValid) :
    d.concl.SemanticallyValidIn M := by
  induction hd with
  | mk hinst _ ih =>
    apply FOLRule.sound hinst
    intro p hp
    rcases List.mem_map.1 hp with ⟨d', hd', rfl⟩
    exact ih d' hd'

/-- **Soundness of `N_FOL` derivability**: every derivable sequent `Γ ⊢ φ` holds in every
`L`-structure `M` under every assignment. -/
theorem fol_soundness {L : Language.{u, v}} {Var : Type w}
    [DecidableEq Var] [DecidableEq (FOLFormula L Var)]
    (M : Type w') [L.Structure M] {s : FOLSequent L Var} (h : FOLDerivable s) :
    s.SemanticallyValidIn M := by
  rcases h with ⟨d, rfl, hd⟩
  exact FOLDerivationTree.sound hd

/-! ### Worked FOL Examples from Section 3 of `arXiv:2607.08000` -/

/-- Function symbols of LAP's Section 3 example vocabulary: a single constant `c` of arity 0. -/
inductive LapFunc : ℕ → Type where
  /-- Constant symbol `c` (`main.tex:577`). -/
  | constC : LapFunc 0
  deriving DecidableEq

/-- Predicate symbols of LAP's Section 3 example vocabulary: unary `P` and binary `R`. -/
inductive LapRel : ℕ → Type where
  /-- Unary predicate symbol `P` (`main.tex:578, 625, 748`). -/
  | predP : LapRel 1
  /-- Binary predicate symbol `R` (used to demonstrate Side Condition 2 sharpness). -/
  | predR : LapRel 2
  deriving DecidableEq

/-- First-order vocabulary for LAP's Section 3 examples (`LapFunc`, `LapRel`). -/
abbrev lapExampleLang : Language.{0, 0} :=
  ⟨LapFunc, LapRel⟩

/-- Constant term `c` in `lapExampleLang` (`main.tex:577`). -/
def lapConstC : lapExampleLang.Term String :=
  Term.func LapFunc.constC Fin.elim0

/-- Unary predicate application `P(t)` in `lapExampleLang`. -/
def lapPredP (t : lapExampleLang.Term String) : FOLFormula lapExampleLang String :=
  .rel LapRel.predP ![t]

/-- Binary predicate application `R(t₁, t₂)` in `lapExampleLang`. -/
def lapPredR (t₁ t₂ : lapExampleLang.Term String) : FOLFormula lapExampleLang String :=
  .rel LapRel.predR ![t₁, t₂]

/-- Section 3.3 example (`main.tex:576-588`):
`1. ∀x.P(x) ⊢ ∀x.P(x) (Ax). 2. ∀x.P(x) ⊢ P(c) (E∀)1. 3. ∀x.P(x) ⊢ ∃y.P(y) (I∃)2.` -/
def exAllToExistsLinear : List (FOLLinearStep lapExampleLang String) :=
  let allPx : FOLFormula lapExampleLang String := .all "x" (lapPredP (.var "x"))
  let pc : FOLFormula lapExampleLang String := lapPredP lapConstC
  let exPy : FOLFormula lapExampleLang String := .ex "y" (lapPredP (.var "y"))
  [ ⟨⟨{allPx}, allPx⟩, .ax, []⟩,
    ⟨⟨{allPx}, pc⟩, .allE, [0]⟩,
    ⟨⟨{allPx}, exPy⟩, .exI, [1]⟩ ]

/-- Direct Definition 3.1 tree for the Section 3.3 example `∀x. P(x) ⊢ ∃y. P(y)`. -/
def exAllToExistsTree : FOLDerivationTree lapExampleLang String :=
  let allPx : FOLFormula lapExampleLang String := .all "x" (lapPredP (.var "x"))
  let pc : FOLFormula lapExampleLang String := lapPredP lapConstC
  let exPy : FOLFormula lapExampleLang String := .ex "y" (lapPredP (.var "y"))
  .mk ⟨{allPx}, exPy⟩ .exI
    [ .mk ⟨{allPx}, pc⟩ .allE
      [ .mk ⟨{allPx}, allPx⟩ .ax [] ] ]

private theorem substVar_lapPredP_var (v : String) (t : lapExampleLang.Term String) :
    (lapPredP (.var v)).substVar v t = lapPredP t := by
  simp only [lapPredP, FOLFormula.substVar_rel]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ j => exact Fin.elim0 j

/-- **Section 3.3 example verified (`main.tex:576-588`)**: `∀x. P(x) ⊢ ∃y. P(y)` has a valid
3-node `N_FOL` derivation tree accepted by `FOLDerivationTree.check`. -/
theorem exAllToExists_valid :
    exAllToExistsTree.IsValid ∧
      exAllToExistsTree.check = true ∧
      exAllToExistsTree.nodeCount = 3 ∧
      FOLDerivable ⟨{.all "x" (lapPredP (.var "x"))}, .ex "y" (lapPredP (.var "y"))⟩ := by
  have hvalid : exAllToExistsTree.IsValid := by
    refine .mk ?_ ?_
    · refine ⟨"y", lapPredP (.var "y"), lapConstC, rfl, ?_, by simp [lapPredP]⟩
      simp [FOLDerivationTree.concl, substVar_lapPredP_var]
    · intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      refine .mk ?_ ?_
      · exact ⟨"x", lapPredP (.var "x"), lapConstC, rfl,
          (substVar_lapPredP_var "x" lapConstC).symm, by simp [lapPredP]⟩
      · intro d' hd'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
        subst hd'
        exact .mk ⟨rfl, Finset.mem_singleton_self _⟩ (by simp)
  exact ⟨hvalid, (FOLDerivationTree.check_eq_true_iff exAllToExistsTree).2 hvalid, rfl,
    ⟨exAllToExistsTree, rfl, hvalid⟩⟩

/-- Figures 4 & 5 example (`quantifierdual.lap`, `main.tex:620-688`): the 7-node derivation tree
of `∀x. ¬P(x) ⊢ ¬∃x. P(x)`. -/
def quantifierDualTree : FOLDerivationTree lapExampleLang String :=
  let allNP : FOLFormula lapExampleLang String := .all "x" (.neg (lapPredP (.var "x")))
  let exP : FOLFormula lapExampleLang String := .ex "x" (lapPredP (.var "x"))
  let py : FOLFormula lapExampleLang String := lapPredP (.var "y")
  let ctx1 : Finset (FOLFormula lapExampleLang String) := {allNP}
  let ctx2 : Finset (FOLFormula lapExampleLang String) := insert exP ctx1
  let ctx3 : Finset (FOLFormula lapExampleLang String) := insert py ctx2
  let d1 : FOLDerivationTree lapExampleLang String := .mk ⟨ctx2, exP⟩ .ax []
  let d2 : FOLDerivationTree lapExampleLang String := .mk ⟨ctx3, py⟩ .ax []
  let d3 : FOLDerivationTree lapExampleLang String := .mk ⟨ctx3, allNP⟩ .ax []
  let d4 : FOLDerivationTree lapExampleLang String := .mk ⟨ctx3, .neg py⟩ .allE [d3]
  let d5 : FOLDerivationTree lapExampleLang String := .mk ⟨ctx3, .falsum⟩ .negE [d2, d4]
  let d6 : FOLDerivationTree lapExampleLang String := .mk ⟨ctx2, .falsum⟩ .exE [d1, d5]
  .mk ⟨ctx1, .neg exP⟩ .negI [d6]

private theorem freeVars_lapPredP_var (v : String) :
    (lapPredP (.var v)).freeVars = {v} := by
  ext z
  simp only [lapPredP, FOLFormula.freeVars_rel, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi⟩
    cases i using Fin.cases with
    | zero => simpa using hi
    | succ j => exact Fin.elim0 j
  · rintro rfl
    exact ⟨0, by simp⟩

/-- **Figures 4 & 5 example verified (`quantifierdual.lap`, `main.tex:620-688, 704`)**:
`∀x. ¬P(x) ⊢ ¬∃x. P(x)` has a valid 7-node `N_FOL` derivation tree accepted by
`FOLDerivationTree.check`. -/
theorem quantifierDual_valid :
    quantifierDualTree.IsValid ∧
      quantifierDualTree.check = true ∧
      quantifierDualTree.nodeCount = 7 ∧
      FOLDerivable
        ⟨{.all "x" (.neg (lapPredP (.var "x")))}, .neg (.ex "x" (lapPredP (.var "x")))⟩ := by
  have hvalid : quantifierDualTree.IsValid := by
    let allNP : FOLFormula lapExampleLang String := .all "x" (.neg (lapPredP (.var "x")))
    let exP : FOLFormula lapExampleLang String := .ex "x" (lapPredP (.var "x"))
    let py : FOLFormula lapExampleLang String := lapPredP (.var "y")
    let ctx1 : Finset (FOLFormula lapExampleLang String) := {allNP}
    let ctx2 : Finset (FOLFormula lapExampleLang String) := insert exP ctx1
    let ctx3 : Finset (FOLFormula lapExampleLang String) := insert py ctx2
    refine .mk ?_ ?_
    · exact ⟨exP, rfl, rfl⟩
    · intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      refine .mk ?_ ?_
      · refine ⟨"x", lapPredP (.var "x"), "y", ?_, by simp [lapPredP], ?_, ?_, ?_⟩
        · simp [FOLDerivationTree.concl, substVar_lapPredP_var]
        · rw [FOLFormula.mem_ctxFreeVars]
          rintro ⟨ψ, hψ, hy⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hψ
          rcases hψ with rfl | rfl
          · simp [freeVars_lapPredP_var] at hy
          · simp [freeVars_lapPredP_var] at hy
        · simp [freeVars_lapPredP_var]
        · simp
      · intro d' hd'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
        rcases hd' with rfl | rfl
        · exact .mk ⟨rfl, Finset.mem_insert_self _ _⟩ (by simp)
        · refine .mk ?_ ?_
          · exact ⟨py, rfl⟩
          · intro d'' hd''
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd''
            rcases hd'' with rfl | rfl
            · exact .mk ⟨rfl, Finset.mem_insert_self _ _⟩ (by simp)
            · refine .mk ?_ ?_
              · exact ⟨"x", .neg (lapPredP (.var "x")), .var "y", rfl,
                  by simp [substVar_lapPredP_var], by simp [lapPredP]⟩
              · intro d''' hd'''
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'''
                subst hd'''
                exact .mk ⟨rfl, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_singleton_self _))⟩ (by simp)
  exact ⟨hvalid, (FOLDerivationTree.check_eq_true_iff quantifierDualTree).2 hvalid, rfl,
    ⟨quantifierDualTree, rfl, hvalid⟩⟩

/-- Figure 7 example (`badEexists1.lap`, `main.tex:743-785`): the erroneous 3-node candidate
derivation of `∃x. P(x) ⊢ P(y)` attempting to apply `E∃` while `y` occurs free in `θ = P(y)`. -/
def badEexists1Tree : FOLDerivationTree lapExampleLang String :=
  let exP : FOLFormula lapExampleLang String := .ex "x" (lapPredP (.var "x"))
  let py : FOLFormula lapExampleLang String := lapPredP (.var "y")
  let d1 : FOLDerivationTree lapExampleLang String := .mk ⟨{exP}, exP⟩ .ax []
  let d2 : FOLDerivationTree lapExampleLang String := .mk ⟨insert py {exP}, py⟩ .ax []
  .mk ⟨{exP}, py⟩ .exE [d1, d2]

/-- **Figure 7 rule violation verified (`badEexists1.lap`, `main.tex:747-760`)**: step 3 is NOT a
valid instance of `E∃` because `"y"` occurs free in the conclusion's succedent `θ = P(y)`,
violating Side Condition 1. -/
theorem badEexists1_step3_violates_exE :
    ¬ FOLRule.exE.IsInstance
        [⟨{.ex "x" (lapPredP (.var "x"))}, .ex "x" (lapPredP (.var "x"))⟩,
         ⟨insert (lapPredP (.var "y")) {.ex "x" (lapPredP (.var "x"))}, lapPredP (.var "y")⟩]
        ⟨{.ex "x" (lapPredP (.var "x"))}, lapPredP (.var "y")⟩ := by
  rintro ⟨x, φ, y, hprems, _, _, _, hyθ⟩
  simp only [List.cons.injEq, FOLSequent.mk.injEq, FOLFormula.ex.injEq, true_and,
    and_true] at hprems
  obtain ⟨⟨hxeq, hφeq⟩, hctx⟩ := hprems
  subst hxeq
  subst hφeq
  have hmem : (lapPredP (.var "x")).substVar "x" (.var y) ∈
      insert (lapPredP (.var "y"))
        ({FOLFormula.ex "x" (lapPredP (.var "x"))} : Finset _) := by
    rw [hctx]
    exact Finset.mem_insert_self _ _
  rw [substVar_lapPredP_var] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with heq | hcontra
  · simp only [lapPredP, FOLFormula.rel.injEq, heq_eq_eq, true_and] at heq
    have hy_eq : y = "y" := by
      have h0 := congr_fun heq 0
      simpa using h0
    subst hy_eq
    exact hyθ (by simp [freeVars_lapPredP_var])
  · cases hcontra

/-- LAP's `N_FOL` derivation checker rejects `badEexists1Tree` (`main.tex:746`). -/
theorem check_badEexists1Tree : badEexists1Tree.check = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hval := (FOLDerivationTree.check_eq_true_iff badEexists1Tree).1 h
  cases hval with
  | mk hinst _ => exact badEexists1_step3_violates_exE hinst

/-- Countermodel structure on `Bool` interpreting `c = false`, `P(b) ↔ b = true`, and
`R(a, b) ↔ a ≠ b`. -/
@[instance_reducible] def lapBoolStructure : lapExampleLang.Structure Bool where
  funMap
    | .constC, _ => false
  RelMap
    | .predP, xs => xs 0 = true
    | .predR, xs => xs 0 ≠ xs 1

private theorem lapBoolStructure_predP (xs : Fin 1 → Bool) :
    @Structure.RelMap lapExampleLang Bool lapBoolStructure 1 LapRel.predP xs ↔ xs 0 = true :=
  Iff.rfl

private theorem lapBoolStructure_predR (xs : Fin 2 → Bool) :
    @Structure.RelMap lapExampleLang Bool lapBoolStructure 2 LapRel.predR xs ↔ xs 0 ≠ xs 1 :=
  Iff.rfl

/-- **Semantic invalidity of `badEexists1.lap` and sharpness of `E∃` Side Condition 1**:
`∃x. P(x) ⊭ P(y)` in `lapBoolStructure` (so no valid `N_FOL` derivation of `∃x. P(x) ⊢ P(y)`
can exist). -/
theorem badEexists1_not_semanticallyValid :
    ¬ (@FOLSequent.SemanticallyValidIn lapExampleLang String _ Bool lapBoolStructure
        ⟨{.ex "x" (lapPredP (.var "x"))}, lapPredP (.var "y")⟩) ∧
    ¬ FOLDerivable ⟨{.ex "x" (lapPredP (.var "x"))}, lapPredP (.var "y")⟩ := by
  let _ : lapExampleLang.Structure Bool := lapBoolStructure
  have hnotsem :
      ¬ (@FOLSequent.SemanticallyValidIn lapExampleLang String _ Bool lapBoolStructure
          ⟨{.ex "x" (lapPredP (.var "x"))}, lapPredP (.var "y")⟩) := by
    intro hsem
    have hfalse := hsem (fun _ ↦ false) (fun ψ hψ ↦ by
      simp only [Finset.mem_singleton] at hψ
      subst hψ
      rw [FOLFormula.realize_ex]
      refine ⟨true, ?_⟩
      rw [lapPredP, FOLFormula.realize_rel, lapBoolStructure_predP]
      simp)
    dsimp only at hfalse
    rw [lapPredP, FOLFormula.realize_rel, lapBoolStructure_predP] at hfalse
    simp at hfalse
  exact ⟨hnotsem, fun hder ↦ hnotsem (@fol_soundness _ _ _ _ Bool lapBoolStructure _ hder)⟩

/-- **Sharpness of Figure 3 Side Condition 2 ("`t` is free for `x` in `φ`")**:
variable `y` is NOT free for `x` in `∃y. R(x, y)`, so substituting `y` for `x` captures `y`;
accordingly `∀x. ∃y. R(x, y) ⊢ ∃y. R(y, y)` is neither a valid `E∀` instance nor semantically
valid in `lapBoolStructure` (`R = (· ≠ ·)` on `Bool`). -/
theorem capture_violates_allE_and_soundness :
    ¬ (FOLFormula.ex "y" (lapPredR (.var "x") (.var "y"))).IsFreeFor (.var "y") "x" ∧
    ¬ (@FOLSequent.SemanticallyValidIn lapExampleLang String _ Bool lapBoolStructure
        ⟨{.all "x" (.ex "y" (lapPredR (.var "x") (.var "y")))},
         .ex "y" (lapPredR (.var "y") (.var "y"))⟩) := by
  let _ : lapExampleLang.Structure Bool := lapBoolStructure
  constructor
  · intro hfree
    rw [FOLFormula.isFreeFor_ex_iff] at hfree
    have hx : "x" ∈ (FOLFormula.ex "y" (lapPredR (.var "x") (.var "y"))).freeVars := by
      rw [FOLFormula.freeVars_ex, Finset.mem_erase, lapPredR, FOLFormula.freeVars_rel]
      refine ⟨by decide, Finset.mem_biUnion.2 ⟨0, Finset.mem_univ 0, by simp⟩⟩
    exact (hfree hx).1 (by simp)
  · intro hsem
    have hdiag := hsem (fun _ ↦ false) (fun ψ hψ ↦ by
      simp only [Finset.mem_singleton] at hψ
      subst hψ
      rw [FOLFormula.realize_all]
      intro a
      rw [FOLFormula.realize_ex]
      refine ⟨!a, ?_⟩
      rw [lapPredR, FOLFormula.realize_rel, lapBoolStructure_predR]
      simp)
    dsimp only at hdiag
    rw [FOLFormula.realize_ex] at hdiag
    rcases hdiag with ⟨b, hb⟩
    rw [lapPredR, FOLFormula.realize_rel, lapBoolStructure_predR] at hb
    simp at hb

end Papers.arxiv_2607_08000
