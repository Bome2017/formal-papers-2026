module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Dančo, Karel Chvalovský, Mikoláš
   Janota, "Revisiting Incremental Linearization for Nonlinear Integer Arithmetic",
   arXiv:2608.04835, https://arxiv.org/abs/2608.04835. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04835.SyntacticAxioms

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Incremental Linearization CEGAR Algorithm, Implicant Targeting, and Examples

This module formalizes Section 3 (, Algorithms `\ref{alg:solve}` and
`\ref{alg:checknia}`) together with the compiled examples from Section 1
and Subsection 4.1 of Dančo, Chvalovský, and Janota,
*Revisiting Incremental Linearization for Nonlinear Integer Arithmetic* (`arXiv:2608.04835`).

## Main definitions

* `extractImplicant`: recursive implicant extraction descending through a satisfied formula,
  keeping all conjuncts of a conjunction and one satisfied disjunct of a disjunction.
* `failingPures`: collection `R` of pure constants `\llbracket t \rrbracket` occurring in
  NIA-falsified literals of the implicant with `\mu(\llbracket t \rrbracket) \neq \mu(t)`.
* `pairwiseCongruenceAxioms`, `ModelFix`, `checkNia`: formalization of Algorithm
  `\ref{alg:checknia}` (`Check-Nia`).
* `SoundLiaSolver`, `qfNiaSolveLoop`, `qfNiaSolve`: formalization of Algorithm
  `\ref{alg:solve}` (`Qf-Nia-Solve`).
* `sumOfThreeCubes79Formula`, `exampleXSqFormula`, `exampleXSqPurified`,
  `exampleXSqLiaSolver`: concrete encodings of Example `\ref{ex:intro}` and the Subsection 4.1
  two-iteration unsat example.

## Main results

* `extractImplicant_eval_self`, `extractImplicant_sufficient`, `extractImplicant_implies_eval`:
  soundness and sufficiency of implicant extraction.
* `failingPures_nonempty_of_spurious`: every spurious LIA model produces at least one blamed
  pure constant in `R`.
* `checkNia_sat_sound`, `checkNia_refine_isLinear`, `checkNia_refine_niaValid`,
  `checkNia_refine_excludes_spurious`: soundness, linearity, and strict spurious-model exclusion
  for `Check-Nia`.
* `qfNiaSolve_sat_sound`, `qfNiaSolve_unsat_sound`, `qfNiaSolve_timeout_axioms_sound`,
  `qfNiaSolve_spurious_never_revisits`: end-to-end soundness and non-repetition of spurious
  models for `Qf-Nia-Solve`.
* `example_sumOfThreeCubes_79_sat`, `exampleXSq_iter1_spurious`, `exampleXSq_iter2_unsat`,
  `exampleXSq_qfNiaSolve_unsat_two_steps`: verified paper examples and non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2608_04835

section Implicants

variable {W : Type*}

/-- Extract a polarity-aware implicant of a quantifier-free formula `φ` under assignment `μ`:
when `φ.evalB μ = pol`, descends through `φ` keeping all conjuncts of a conjunction and a single
satisfied disjunct of a disjunction (Section 3, lines 289–291 of `main.tex`). -/
def extractImplicant (μ : W → ℤ) : Bool → Formula W → List (Literal W)
  | _, .top => []
  | _, .bot => []
  | true, .atom a => [.pos a]
  | false, .atom a => [.neg a]
  | pol, .not φ => extractImplicant μ (!pol) φ
  | true, .and φ ψ => extractImplicant μ true φ ++ extractImplicant μ true ψ
  | false, .and φ ψ =>
      if !(φ.evalB μ) then extractImplicant μ false φ else extractImplicant μ false ψ
  | true, .or φ ψ =>
      if φ.evalB μ then extractImplicant μ true φ else extractImplicant μ true ψ
  | false, .or φ ψ => extractImplicant μ false φ ++ extractImplicant μ false ψ
  | true, .imp φ ψ =>
      if !(φ.evalB μ) then extractImplicant μ false φ else extractImplicant μ true ψ
  | false, .imp φ ψ => extractImplicant μ true φ ++ extractImplicant μ false ψ
  | true, .iff φ ψ =>
      if φ.evalB μ then
        extractImplicant μ true φ ++ extractImplicant μ true ψ
      else
        extractImplicant μ false φ ++ extractImplicant μ false ψ
  | false, .iff φ ψ =>
      if φ.evalB μ then
        extractImplicant μ true φ ++ extractImplicant μ false ψ
      else
        extractImplicant μ false φ ++ extractImplicant μ true ψ

/-- Every literal in `extractImplicant μ pol φ` holds under `μ` whenever `φ.evalB μ = pol`. -/
theorem extractImplicant_eval_self (μ : W → ℤ) (φ : Formula W) :
    ∀ pol : Bool, φ.evalB μ = pol → ∀ ℓ ∈ extractImplicant μ pol φ, ℓ.eval μ := by
  induction φ with
  | top =>
      intro pol _ ℓ hℓ
      simp [extractImplicant] at hℓ
  | bot =>
      intro pol _ ℓ hℓ
      simp [extractImplicant] at hℓ
  | atom a =>
      intro pol hpol ℓ hℓ
      cases pol with
      | true =>
          simp only [extractImplicant, List.mem_singleton] at hℓ
          subst hℓ
          simp only [Formula.evalB_atom] at hpol
          rw [Literal.eval_pos]
          exact (Atom.evalB_eq_true_iff μ a).1 hpol
      | false =>
          simp only [extractImplicant, List.mem_singleton] at hℓ
          subst hℓ
          simp only [Formula.evalB_atom] at hpol
          rw [Literal.eval_neg]
          intro h
          have htrue := (Atom.evalB_eq_true_iff μ a).2 h
          rw [hpol] at htrue
          exact Bool.false_ne_true htrue
  | not φ ih =>
      intro pol hpol ℓ hℓ
      simp only [Formula.evalB_not] at hpol
      have hpol' : φ.evalB μ = !pol := by
        cases h : φ.evalB μ <;> cases pol <;> simp_all
      exact ih (!pol) hpol' ℓ hℓ
  | and φ ψ ih₁ ih₂ =>
      intro pol hpol ℓ hℓ
      simp only [Formula.evalB_and] at hpol
      cases pol with
      | true =>
          simp only [Bool.and_eq_true] at hpol
          simp only [extractImplicant, List.mem_append] at hℓ
          rcases hℓ with hℓ | hℓ
          · exact ih₁ true hpol.1 ℓ hℓ
          · exact ih₂ true hpol.2 ℓ hℓ
      | false =>
          dsimp only [extractImplicant] at hℓ
          by_cases hφ : φ.evalB μ = false
          · simp only [hφ, Bool.not_false, ↓reduceIte] at hℓ
            exact ih₁ false hφ ℓ hℓ
          · have hφt : φ.evalB μ = true := by
              cases h : φ.evalB μ <;> simp_all
            have hψf : ψ.evalB μ = false := by
              rw [hφt, Bool.true_and] at hpol
              exact hpol
            simp only [hφt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hℓ
            exact ih₂ false hψf ℓ hℓ
  | or φ ψ ih₁ ih₂ =>
      intro pol hpol ℓ hℓ
      simp only [Formula.evalB_or] at hpol
      cases pol with
      | true =>
          dsimp only [extractImplicant] at hℓ
          by_cases hφ : φ.evalB μ = true
          · simp only [hφ, ↓reduceIte] at hℓ
            exact ih₁ true hφ ℓ hℓ
          · have hφf : φ.evalB μ = false := by
              cases h : φ.evalB μ <;> simp_all
            have hψt : ψ.evalB μ = true := by
              rw [hφf, Bool.false_or] at hpol
              exact hpol
            simp only [hφf, Bool.false_eq_true, ↓reduceIte] at hℓ
            exact ih₂ true hψt ℓ hℓ
      | false =>
          simp only [Bool.or_eq_false_iff] at hpol
          simp only [extractImplicant, List.mem_append] at hℓ
          rcases hℓ with hℓ | hℓ
          · exact ih₁ false hpol.1 ℓ hℓ
          · exact ih₂ false hpol.2 ℓ hℓ
  | imp φ ψ ih₁ ih₂ =>
      intro pol hpol ℓ hℓ
      simp only [Formula.evalB_imp] at hpol
      cases pol with
      | true =>
          dsimp only [extractImplicant] at hℓ
          by_cases hφ : φ.evalB μ = false
          · simp only [hφ, Bool.not_false, ↓reduceIte] at hℓ
            exact ih₁ false hφ ℓ hℓ
          · have hφt : φ.evalB μ = true := by
              cases h : φ.evalB μ <;> simp_all
            have hψt : ψ.evalB μ = true := by
              rw [hφt, Bool.not_true, Bool.false_or] at hpol
              exact hpol
            simp only [hφt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hℓ
            exact ih₂ true hψt ℓ hℓ
      | false =>
          have hφt : φ.evalB μ = true := by
            cases h : φ.evalB μ <;> simp_all
          have hψf : ψ.evalB μ = false := by
            rw [hφt, Bool.not_true, Bool.false_or] at hpol
            exact hpol
          simp only [extractImplicant, List.mem_append] at hℓ
          rcases hℓ with hℓ | hℓ
          · exact ih₁ true hφt ℓ hℓ
          · exact ih₂ false hψf ℓ hℓ
  | iff φ ψ ih₁ ih₂ =>
      intro pol hpol ℓ hℓ
      simp only [Formula.evalB_iff] at hpol
      cases pol with
      | true =>
          dsimp only [extractImplicant] at hℓ
          by_cases hφ : φ.evalB μ = true
          · have hψt : ψ.evalB μ = true := by
              cases h : ψ.evalB μ <;> simp_all
            simp only [hφ, ↓reduceIte, List.mem_append] at hℓ
            rcases hℓ with hℓ | hℓ
            · exact ih₁ true hφ ℓ hℓ
            · exact ih₂ true hψt ℓ hℓ
          · have hφf : φ.evalB μ = false := by
              cases h : φ.evalB μ <;> simp_all
            have hψf : ψ.evalB μ = false := by
              cases h : ψ.evalB μ <;> simp_all
            simp only [hφf, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hℓ
            rcases hℓ with hℓ | hℓ
            · exact ih₁ false hφf ℓ hℓ
            · exact ih₂ false hψf ℓ hℓ
      | false =>
          dsimp only [extractImplicant] at hℓ
          by_cases hφ : φ.evalB μ = true
          · have hψf : ψ.evalB μ = false := by
              cases h : ψ.evalB μ <;> simp_all
            simp only [hφ, ↓reduceIte, List.mem_append] at hℓ
            rcases hℓ with hℓ | hℓ
            · exact ih₁ true hφ ℓ hℓ
            · exact ih₂ false hψf ℓ hℓ
          · have hφf : φ.evalB μ = false := by
              cases h : φ.evalB μ <;> simp_all
            have hψt : ψ.evalB μ = true := by
              cases h : ψ.evalB μ <;> simp_all
            simp only [hφf, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hℓ
            rcases hℓ with hℓ | hℓ
            · exact ih₁ false hφf ℓ hℓ
            · exact ih₂ true hψt ℓ hℓ

/-- Implicant sufficiency theorem (Section 3, lines 219–221):
any assignment `ν` satisfying all literals in `extractImplicant μ pol φ` forces
`φ.evalB ν = pol`. -/
theorem extractImplicant_sufficient (μ ν : W → ℤ) (φ : Formula W) :
    ∀ pol : Bool, φ.evalB μ = pol →
      (∀ ℓ ∈ extractImplicant μ pol φ, ℓ.eval ν) → φ.evalB ν = pol := by
  induction φ with
  | top =>
      intro pol hpol _
      simpa using hpol
  | bot =>
      intro pol hpol _
      simpa using hpol
  | atom a =>
      intro pol _ hall
      cases pol with
      | true =>
          have h := hall (.pos a) (by simp [extractImplicant])
          rw [Literal.eval_pos] at h
          simp only [Formula.evalB_atom]
          exact (Atom.evalB_eq_true_iff ν a).2 h
      | false =>
          have h := hall (.neg a) (by simp [extractImplicant])
          rw [Literal.eval_neg] at h
          simp only [Formula.evalB_atom]
          cases hb : a.evalB ν with
          | false => rfl
          | true => exact absurd ((Atom.evalB_eq_true_iff ν a).1 hb) h
  | not φ ih =>
      intro pol hpol hall
      simp only [Formula.evalB_not] at hpol ⊢
      have hpol' : φ.evalB μ = !pol := by
        cases h : φ.evalB μ <;> cases pol <;> simp_all
      have hν := ih (!pol) hpol' hall
      rw [hν, Bool.not_not]
  | and φ ψ ih₁ ih₂ =>
      intro pol hpol hall
      simp only [Formula.evalB_and] at hpol ⊢
      cases pol with
      | true =>
          simp only [Bool.and_eq_true] at hpol
          have h1 : φ.evalB ν = true := ih₁ true hpol.1
            (fun ℓ hℓ ↦ hall ℓ (List.mem_append_left _ hℓ))
          have h2 : ψ.evalB ν = true := ih₂ true hpol.2
            (fun ℓ hℓ ↦ hall ℓ (List.mem_append_right _ hℓ))
          rw [h1, h2]; rfl
      | false =>
          by_cases hφ : φ.evalB μ = false
          · have h1 : φ.evalB ν = false :=
              ih₁ false hφ (fun ℓ hℓ ↦ hall ℓ (by simp [extractImplicant, hφ, hℓ]))
            rw [h1, Bool.false_and]
          · have hφt : φ.evalB μ = true := by
              cases h : φ.evalB μ <;> simp_all
            have hψf : ψ.evalB μ = false := by
              rw [hφt, Bool.true_and] at hpol
              exact hpol
            have h2 : ψ.evalB ν = false :=
              ih₂ false hψf (fun ℓ hℓ ↦ hall ℓ (by simp [extractImplicant, hφt, hℓ]))
            rw [h2, Bool.and_false]
  | or φ ψ ih₁ ih₂ =>
      intro pol hpol hall
      simp only [Formula.evalB_or] at hpol ⊢
      cases pol with
      | true =>
          by_cases hφ : φ.evalB μ = true
          · have h1 : φ.evalB ν = true :=
              ih₁ true hφ (fun ℓ hℓ ↦ hall ℓ (by simp [extractImplicant, hφ, hℓ]))
            rw [h1, Bool.true_or]
          · have hφf : φ.evalB μ = false := by
              cases h : φ.evalB μ <;> simp_all
            have hψt : ψ.evalB μ = true := by
              rw [hφf, Bool.false_or] at hpol
              exact hpol
            have h2 : ψ.evalB ν = true :=
              ih₂ true hψt (fun ℓ hℓ ↦ hall ℓ (by simp [extractImplicant, hφf, hℓ]))
            rw [h2, Bool.or_true]
      | false =>
          simp only [Bool.or_eq_false_iff] at hpol
          have h1 : φ.evalB ν = false := ih₁ false hpol.1
            (fun ℓ hℓ ↦ hall ℓ (List.mem_append_left _ hℓ))
          have h2 : ψ.evalB ν = false := ih₂ false hpol.2
            (fun ℓ hℓ ↦ hall ℓ (List.mem_append_right _ hℓ))
          rw [h1, h2]; rfl
  | imp φ ψ ih₁ ih₂ =>
      intro pol hpol hall
      simp only [Formula.evalB_imp] at hpol ⊢
      cases pol with
      | true =>
          by_cases hφ : φ.evalB μ = false
          · have h1 : φ.evalB ν = false :=
              ih₁ false hφ (fun ℓ hℓ ↦ hall ℓ (by simp [extractImplicant, hφ, hℓ]))
            rw [h1, Bool.not_false, Bool.true_or]
          · have hφt : φ.evalB μ = true := by
              cases h : φ.evalB μ <;> simp_all
            have hψt : ψ.evalB μ = true := by
              rw [hφt, Bool.not_true, Bool.false_or] at hpol
              exact hpol
            have h2 : ψ.evalB ν = true :=
              ih₂ true hψt (fun ℓ hℓ ↦ hall ℓ (by simp [extractImplicant, hφt, hℓ]))
            rw [h2, Bool.or_true]
      | false =>
          have hφt : φ.evalB μ = true := by
            cases h : φ.evalB μ <;> simp_all
          have hψf : ψ.evalB μ = false := by
            rw [hφt, Bool.not_true, Bool.false_or] at hpol
            exact hpol
          have h1 : φ.evalB ν = true := ih₁ true hφt
            (fun ℓ hℓ ↦ hall ℓ (List.mem_append_left _ hℓ))
          have h2 : ψ.evalB ν = false := ih₂ false hψf
            (fun ℓ hℓ ↦ hall ℓ (List.mem_append_right _ hℓ))
          rw [h1, h2]; rfl
  | iff φ ψ ih₁ ih₂ =>
      intro pol hpol hall
      simp only [Formula.evalB_iff] at hpol ⊢
      cases pol with
      | true =>
          by_cases hφ : φ.evalB μ = true
          · have hψt : ψ.evalB μ = true := by
              cases h : ψ.evalB μ <;> simp_all
            have h1 : φ.evalB ν = true := ih₁ true hφ
              (fun ℓ hℓ ↦ hall ℓ (by simp [extractImplicant, hφ, hℓ]))
            have h2 : ψ.evalB ν = true := ih₂ true hψt
              (fun ℓ hℓ ↦ hall ℓ (by simp [extractImplicant, hφ, hℓ]))
            rw [h1, h2]; rfl
          · have hφf : φ.evalB μ = false := by
              cases h : φ.evalB μ <;> simp_all
            have hψf : ψ.evalB μ = false := by
              cases h : ψ.evalB μ <;> simp_all
            have h1 : φ.evalB ν = false := ih₁ false hφf
              (fun ℓ hℓ ↦ hall ℓ (by simp [extractImplicant, hφf, hℓ]))
            have h2 : ψ.evalB ν = false := ih₂ false hψf
              (fun ℓ hℓ ↦ hall ℓ (by simp [extractImplicant, hφf, hℓ]))
            rw [h1, h2]; rfl
      | false =>
          by_cases hφ : φ.evalB μ = true
          · have hψf : ψ.evalB μ = false := by
              cases h : ψ.evalB μ <;> simp_all
            have h1 : φ.evalB ν = true := ih₁ true hφ
              (fun ℓ hℓ ↦ hall ℓ (by simp [extractImplicant, hφ, hℓ]))
            have h2 : ψ.evalB ν = false := ih₂ false hψf
              (fun ℓ hℓ ↦ hall ℓ (by simp [extractImplicant, hφ, hℓ]))
            rw [h1, h2]; rfl
          · have hφf : φ.evalB μ = false := by
              cases h : φ.evalB μ <;> simp_all
            have hψt : ψ.evalB μ = true := by
              cases h : ψ.evalB μ <;> simp_all
            have h1 : φ.evalB ν = false := ih₁ false hφf
              (fun ℓ hℓ ↦ hall ℓ (by simp [extractImplicant, hφf, hℓ]))
            have h2 : ψ.evalB ν = true := ih₂ true hψt
              (fun ℓ hℓ ↦ hall ℓ (by simp [extractImplicant, hφf, hℓ]))
            rw [h1, h2]; rfl

/-- Positive implicant sufficiency: if `μ ⊨ φ` and `ν` satisfies every literal of
`extractImplicant μ true φ`, then `ν ⊨ φ`. -/
theorem extractImplicant_implies_eval {μ ν : W → ℤ} {φ : Formula W}
    (hμ : φ.eval μ) (hall : ∀ ℓ ∈ extractImplicant μ true φ, ℓ.eval ν) :
    φ.eval ν :=
  (Formula.evalB_eq_true_iff ν φ).1
    (extractImplicant_sufficient μ ν φ true ((Formula.evalB_eq_true_iff μ φ).2 hμ) hall)

/-- Every variable occurring in any literal of `extractImplicant μ pol φ` occurs in `φ`. -/
theorem extractImplicant_vars_subset [DecidableEq W] (μ : W → ℤ) (φ : Formula W) :
    ∀ pol : Bool, ∀ ℓ ∈ extractImplicant μ pol φ, ℓ.vars ⊆ φ.vars := by
  induction φ with
  | top =>
      intro pol ℓ hℓ
      simp [extractImplicant] at hℓ
  | bot =>
      intro pol ℓ hℓ
      simp [extractImplicant] at hℓ
  | atom a =>
      intro pol ℓ hℓ
      cases pol <;> simp only [extractImplicant, List.mem_singleton] at hℓ <;>
        subst hℓ <;> simp
  | not φ ih =>
      intro pol ℓ hℓ
      simpa using ih (!pol) ℓ hℓ
  | and φ ψ ih₁ ih₂ =>
      intro pol ℓ hℓ
      rw [Formula.vars_and]
      cases pol with
      | true =>
          simp only [extractImplicant, List.mem_append] at hℓ
          rcases hℓ with hℓ | hℓ
          · exact Finset.Subset.trans (ih₁ true ℓ hℓ) Finset.subset_union_left
          · exact Finset.Subset.trans (ih₂ true ℓ hℓ) Finset.subset_union_right
      | false =>
          dsimp only [extractImplicant] at hℓ
          split_ifs at hℓ
          · exact Finset.Subset.trans (ih₁ false ℓ hℓ) Finset.subset_union_left
          · exact Finset.Subset.trans (ih₂ false ℓ hℓ) Finset.subset_union_right
  | or φ ψ ih₁ ih₂ =>
      intro pol ℓ hℓ
      rw [Formula.vars_or]
      cases pol with
      | true =>
          dsimp only [extractImplicant] at hℓ
          split_ifs at hℓ
          · exact Finset.Subset.trans (ih₁ true ℓ hℓ) Finset.subset_union_left
          · exact Finset.Subset.trans (ih₂ true ℓ hℓ) Finset.subset_union_right
      | false =>
          simp only [extractImplicant, List.mem_append] at hℓ
          rcases hℓ with hℓ | hℓ
          · exact Finset.Subset.trans (ih₁ false ℓ hℓ) Finset.subset_union_left
          · exact Finset.Subset.trans (ih₂ false ℓ hℓ) Finset.subset_union_right
  | imp φ ψ ih₁ ih₂ =>
      intro pol ℓ hℓ
      rw [Formula.vars_imp]
      cases pol with
      | true =>
          dsimp only [extractImplicant] at hℓ
          split_ifs at hℓ
          · exact Finset.Subset.trans (ih₁ false ℓ hℓ) Finset.subset_union_left
          · exact Finset.Subset.trans (ih₂ true ℓ hℓ) Finset.subset_union_right
      | false =>
          simp only [extractImplicant, List.mem_append] at hℓ
          rcases hℓ with hℓ | hℓ
          · exact Finset.Subset.trans (ih₁ true ℓ hℓ) Finset.subset_union_left
          · exact Finset.Subset.trans (ih₂ false ℓ hℓ) Finset.subset_union_right
  | iff φ ψ ih₁ ih₂ =>
      intro pol ℓ hℓ
      rw [Formula.vars_iff]
      cases pol with
      | true =>
          dsimp only [extractImplicant] at hℓ
          split_ifs at hℓ <;> simp only [List.mem_append] at hℓ <;> rcases hℓ with hℓ | hℓ
          · exact Finset.Subset.trans (ih₁ true ℓ hℓ) Finset.subset_union_left
          · exact Finset.Subset.trans (ih₂ true ℓ hℓ) Finset.subset_union_right
          · exact Finset.Subset.trans (ih₁ false ℓ hℓ) Finset.subset_union_left
          · exact Finset.Subset.trans (ih₂ false ℓ hℓ) Finset.subset_union_right
      | false =>
          dsimp only [extractImplicant] at hℓ
          split_ifs at hℓ <;> simp only [List.mem_append] at hℓ <;> rcases hℓ with hℓ | hℓ
          · exact Finset.Subset.trans (ih₁ true ℓ hℓ) Finset.subset_union_left
          · exact Finset.Subset.trans (ih₂ false ℓ hℓ) Finset.subset_union_right
          · exact Finset.Subset.trans (ih₁ false ℓ hℓ) Finset.subset_union_left
          · exact Finset.Subset.trans (ih₂ true ℓ hℓ) Finset.subset_union_right

end Implicants

section BlamingAndCheckNia

variable {V : Type*}

/-- Collect all pure keys occurring inside an extended term. -/
def pureVarsOfTerm : Term (ExtVar V) → List (PureKey V)
  | .const _ => []
  | .var (.inl _) => []
  | .var (.inr p) => [p]
  | .neg t => pureVarsOfTerm t
  | .add t₁ t₂ => pureVarsOfTerm t₁ ++ pureVarsOfTerm t₂
  | .sub t₁ t₂ => pureVarsOfTerm t₁ ++ pureVarsOfTerm t₂
  | .mul t₁ t₂ => pureVarsOfTerm t₁ ++ pureVarsOfTerm t₂
  | .ediv t₁ t₂ => pureVarsOfTerm t₁ ++ pureVarsOfTerm t₂
  | .emod t₁ t₂ => pureVarsOfTerm t₁ ++ pureVarsOfTerm t₂
  | .abs t => pureVarsOfTerm t

/-- Collect all pure keys occurring inside an extended atom. -/
def pureVarsOfAtom (a : Atom (ExtVar V)) : List (PureKey V) :=
  pureVarsOfTerm a.lhs ++ pureVarsOfTerm a.rhs

/-- Collect all pure keys occurring inside an extended literal. -/
def pureVarsOfLiteral : Literal (ExtVar V) → List (PureKey V)
  | .pos a => pureVarsOfAtom a
  | .neg a => pureVarsOfAtom a

/-- Exact correspondence between `pureVarsOfTerm` and `Term.vars`. -/
theorem mem_pureVarsOfTerm_iff [DecidableEq V] (t : Term (ExtVar V)) (p : PureKey V) :
    p ∈ pureVarsOfTerm t ↔ Sum.inr p ∈ t.vars := by
  induction t with
  | const _ => simp [pureVarsOfTerm]
  | var v =>
      cases v <;> simp [pureVarsOfTerm]
  | neg t ih => simpa [pureVarsOfTerm] using ih
  | add t₁ t₂ ih₁ ih₂ =>
      simp only [pureVarsOfTerm, List.mem_append, Term.vars_add, Finset.mem_union, ih₁, ih₂]
  | sub t₁ t₂ ih₁ ih₂ =>
      simp only [pureVarsOfTerm, List.mem_append, Term.vars_sub, Finset.mem_union, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ =>
      simp only [pureVarsOfTerm, List.mem_append, Term.vars_mul, Finset.mem_union, ih₁, ih₂]
  | ediv t₁ t₂ ih₁ ih₂ =>
      simp only [pureVarsOfTerm, List.mem_append, Term.vars_ediv, Finset.mem_union, ih₁, ih₂]
  | emod t₁ t₂ ih₁ ih₂ =>
      simp only [pureVarsOfTerm, List.mem_append, Term.vars_emod, Finset.mem_union, ih₁, ih₂]
  | abs t ih => simpa [pureVarsOfTerm] using ih

/-- Exact correspondence between `pureVarsOfLiteral` and `Literal.vars`. -/
theorem mem_pureVarsOfLiteral_iff [DecidableEq V] (ℓ : Literal (ExtVar V)) (p : PureKey V) :
    p ∈ pureVarsOfLiteral ℓ ↔ Sum.inr p ∈ ℓ.vars := by
  cases ℓ with
  | pos a =>
      rcases a with ⟨op, lhs, rhs⟩
      simp only [pureVarsOfLiteral, pureVarsOfAtom, List.mem_append, Literal.vars_pos,
        Atom.vars_mk, Finset.mem_union, mem_pureVarsOfTerm_iff]
  | neg a =>
      rcases a with ⟨op, lhs, rhs⟩
      simp only [pureVarsOfLiteral, pureVarsOfAtom, List.mem_append, Literal.vars_neg,
        Atom.vars_mk, Finset.mem_union, mem_pureVarsOfTerm_iff]

/-- Failing pures `R` collected by Algorithm `\ref{alg:checknia}` (lines 274–275 of `main.tex`):
all pures `p` occurring in an implicant literal falsified under NIA semantics such that
`μ(p) ≠ p.eval (origPart μ)`. -/
def failingPures (φHat : Formula (ExtVar V)) (μ : ExtVar V → ℤ) : List (PureKey V) :=
  let imp := extractImplicant μ true φHat
  let badLits := imp.filter (fun ℓ ↦ !(ℓ.evalB (niaEval μ)))
  (badLits.flatMap pureVarsOfLiteral).filter
    (fun p ↦ decide (μ (.inr p) ≠ p.eval (origPart μ)))

/-- Exact membership characterization of `failingPures` matching lines 274–275 of `main.tex`. -/
theorem mem_failingPures_iff [DecidableEq V] (φHat : Formula (ExtVar V))
    (μ : ExtVar V → ℤ) (p : PureKey V) :
    p ∈ failingPures φHat μ ↔
      (∃ ℓ ∈ extractImplicant μ true φHat, ¬ ℓ.eval (niaEval μ) ∧ Sum.inr p ∈ ℓ.vars) ∧
      μ (.inr p) ≠ p.eval (origPart μ) := by
  simp only [failingPures, List.mem_filter, List.mem_flatMap, Bool.not_eq_true',
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨ℓ, ⟨hℓI, hℓf⟩, hpℓ⟩, hne⟩
    refine ⟨⟨ℓ, hℓI, ?_, (mem_pureVarsOfLiteral_iff ℓ p).1 hpℓ⟩, hne⟩
    intro htrue
    have ht := (Literal.evalB_eq_true_iff (niaEval μ) ℓ).2 htrue
    rw [hℓf] at ht
    exact Bool.false_ne_true ht
  · rintro ⟨⟨ℓ, hℓI, hℓnot, hpℓ⟩, hne⟩
    refine ⟨⟨ℓ, ⟨hℓI, ?_⟩, (mem_pureVarsOfLiteral_iff ℓ p).2 hpℓ⟩, hne⟩
    cases hb : ℓ.evalB (niaEval μ) with
    | false => rfl
    | true => exact absurd ((Literal.evalB_eq_true_iff (niaEval μ) ℓ).1 hb) hℓnot

/-- Every blamed pure in `failingPures φHat μ` occurs in `φHat.vars`. -/
theorem failingPures_subset_vars [DecidableEq V] {φHat : Formula (ExtVar V)} {μ : ExtVar V → ℤ}
    {p : PureKey V} (hp : p ∈ failingPures φHat μ) :
    Sum.inr p ∈ φHat.vars := by
  obtain ⟨⟨ℓ, hℓI, _, hpℓ⟩, _⟩ := (mem_failingPures_iff φHat μ p).1 hp
  exact extractImplicant_vars_subset μ φHat true ℓ hℓI hpℓ

/-- Blaming completeness theorem for Algorithm `\ref{alg:checknia}`:
whenever `μ` satisfies the abstract LIA formula `φHat` but fails under NIA semantics,
the set `R = failingPures φHat μ` of blamed pure constants is nonempty. -/
theorem failingPures_nonempty_of_spurious {φHat : Formula (ExtVar V)}
    {μ : ExtVar V → ℤ} (hμ : φHat.eval μ) (hspurious : ¬ φHat.eval (niaEval μ)) :
    ∃ p : PureKey V, p ∈ failingPures φHat μ := by
  classical
  have hexLit : ∃ ℓ ∈ extractImplicant μ true φHat, ¬ ℓ.eval (niaEval μ) := by
    by_contra h
    push Not at h
    exact hspurious (extractImplicant_implies_eval hμ h)
  obtain ⟨ℓ, hℓI, hℓbad⟩ := hexLit
  have hℓgood : ℓ.eval μ :=
    extractImplicant_eval_self μ φHat true ((Formula.evalB_eq_true_iff μ φHat).2 hμ) ℓ hℓI
  have hexVar : ∃ v ∈ ℓ.vars, μ v ≠ niaEval μ v := by
    by_contra h
    push Not at h
    exact hℓbad ((Literal.eval_iff_of_eq_on_vars h).1 hℓgood)
  obtain ⟨v, hvℓ, hvne⟩ := hexVar
  cases v with
  | inl x =>
      simp only [niaEval_inl] at hvne
      exact absurd rfl hvne
  | inr p =>
      simp only [niaEval_inr] at hvne
      exact ⟨p, (mem_failingPures_iff φHat μ p).2 ⟨⟨ℓ, hℓI, hℓbad, hvℓ⟩, hvne⟩⟩

/-- Violated lazy congruence axioms across all pairs in `ps` (Algorithm `\ref{alg:checknia}`,
line 278 & lines 311–316 of `main.tex`). -/
def pairwiseCongruenceAxioms (ps : List (PureKey V)) (μ : ExtVar V → ℤ) :
    List (Formula (ExtVar V)) :=
  (ps.flatMap (fun p₁ ↦ ps.flatMap (fun p₂ ↦ congruenceAxioms p₁ p₂))).filter
    (fun ψ ↦ !(ψ.evalB μ))

/-- Every pairwise congruence axiom belongs syntactically to QF_LIA. -/
theorem pairwiseCongruenceAxioms_isLinear (ps : List (PureKey V)) (μ : ExtVar V → ℤ) :
    ∀ ψ ∈ pairwiseCongruenceAxioms ps μ, ψ.IsLinear := by
  intro ψ hψ
  have hmem := List.mem_of_mem_filter hψ
  simp only [List.mem_flatMap] at hmem
  obtain ⟨p₁, _, p₂, _, hc⟩ := hmem
  exact congruenceAxioms_isLinear p₁ p₂ ψ hc

/-- Every pairwise congruence axiom is NIA-valid. -/
theorem pairwiseCongruenceAxioms_niaValid (ps : List (PureKey V)) (μ : ExtVar V → ℤ) :
    ∀ ψ ∈ pairwiseCongruenceAxioms ps μ, ψ.NIAValid := by
  intro ψ hψ
  have hmem := List.mem_of_mem_filter hψ
  simp only [List.mem_flatMap] at hmem
  obtain ⟨p₁, _, p₂, _, hc⟩ := hmem
  exact congruenceAxioms_niaValid p₁ p₂ ψ hc

/-- Outcome of the optional `Model-Fix` heuristic (Algorithm `\ref{alg:checknia}`, line 276). -/
inductive ModelFixOutcome (V : Type*) where
  /-- Model repair found a NIA-valid assignment `ν`. -/
  | repaired (ν : V → ℤ)
  /-- Model repair did not succeed, returning any linear NIA-valid axioms accumulated. -/
  | failed (axioms : List (Formula (ExtVar V)))

/-- Sound `Model-Fix` strategy for a purified formula `φHat`
(Section 3, lines 296–302 of `main.tex`). -/
structure ModelFix (V : Type*) (φHat : Formula (ExtVar V)) where
  /-- Run heuristic model repair on spurious model `μ` and failing pures `R`. -/
  run : (ExtVar V → ℤ) → List (PureKey V) → ModelFixOutcome V
  /-- Any repaired model returned by `run` satisfies `φHat` under NIA semantics. -/
  repaired_sound : ∀ μ R ν, run μ R = .repaired ν → φHat.eval (niaLift ν)
  /-- Any axiom returned on failure belongs syntactically to QF_LIA. -/
  failed_isLinear : ∀ μ R ax, run μ R = .failed ax → ∀ ψ ∈ ax, ψ.IsLinear
  /-- Any axiom returned on failure is NIA-valid. -/
  failed_niaValid : ∀ μ R ax, run μ R = .failed ax → ∀ ψ ∈ ax, ψ.NIAValid

/-- Default no-op `Model-Fix` strategy that immediately falls through to axiom generation. -/
def ModelFix.noOp (φHat : Formula (ExtVar V)) : ModelFix V φHat where
  run _ _ := .failed []
  repaired_sound _ _ _ h := by cases h
  failed_isLinear _ _ _ h ψ hψ := by
    cases h
    cases hψ
  failed_niaValid _ _ _ h ψ hψ := by
    cases h
    cases hψ

/-- Result of Algorithm `\ref{alg:checknia}` (`Check-Nia`). -/
inductive CheckNiaResult (V : Type*) where
  /-- A verified NIA-valid model `ν` was found (either `origPart μ` or from `Model-Fix`). -/
  | sat (ν : V → ℤ)
  /-- New QF_LIA refinement axioms `𝒩` to add to `𝒜`. -/
  | refine (axioms : List (Formula (ExtVar V)))

/-- Formalization of Algorithm `\ref{alg:checknia}` (`Check-Nia`, lines 269–283 of `main.tex`). -/
def checkNia (φHat : Formula (ExtVar V)) (mfix : ModelFix V φHat) (useCongruence : Bool)
    (μ : ExtVar V → ℤ) : CheckNiaResult V :=
  if φHat.evalB (niaEval μ) then
    .sat (origPart μ)
  else
    let R := failingPures φHat μ
    match mfix.run μ R with
    | .repaired ν => .sat ν
    | .failed mfixAx =>
        let congAx := if useCongruence then pairwiseCongruenceAxioms R μ else []
        let pureAx := R.flatMap (fun p ↦ violatedAxiomsForPure p μ)
        .refine (mfixAx ++ congAx ++ pureAx)

/-- Soundness of `.sat` output from `checkNia`. -/
theorem checkNia_sat_sound {φHat : Formula (ExtVar V)} {mfix : ModelFix V φHat}
    {useCongruence : Bool} {μ : ExtVar V → ℤ} {ν : V → ℤ}
    (hres : checkNia φHat mfix useCongruence μ = .sat ν) :
    φHat.eval (niaLift ν) := by
  dsimp only [checkNia] at hres
  by_cases hsat : φHat.evalB (niaEval μ) = true
  · rw [ite_eq_left hsat] at hres
    injection hres with hν
    subst hν
    rw [← niaEval_eq_niaLift_origPart]
    exact (Formula.evalB_eq_true_iff (niaEval μ) φHat).1 hsat
  · rw [ite_eq_right hsat] at hres
    cases hmf : mfix.run μ (failingPures φHat μ) with
    | repaired ν' =>
        simp only [hmf, CheckNiaResult.sat.injEq] at hres
        subst hres
        exact mfix.repaired_sound μ (failingPures φHat μ) ν' hmf
    | failed mfixAx =>
        simp only [hmf, reduceCtorEq] at hres

/-- Soundness of `.sat` output from `checkNia` transferred to the original QF_NIA formula `φ`. -/
theorem checkNia_sat_sound_orig {φHat : Formula (ExtVar V)} {φ : Formula V}
    (hpur : φHat.Purifies φ) {mfix : ModelFix V φHat} {useCongruence : Bool}
    {μ : ExtVar V → ℤ} {ν : V → ℤ}
    (hres : checkNia φHat mfix useCongruence μ = .sat ν) :
    φ.eval ν :=
  (((Formula.purifies_iff φHat φ).1 hpur).2 ν).1 (checkNia_sat_sound hres)

/-- Every refinement axiom emitted by `checkNia` belongs syntactically to QF_LIA. -/
theorem checkNia_refine_isLinear {φHat : Formula (ExtVar V)} {mfix : ModelFix V φHat}
    {useCongruence : Bool} {μ : ExtVar V → ℤ} {ax : List (Formula (ExtVar V))}
    (hres : checkNia φHat mfix useCongruence μ = .refine ax) :
    ∀ ψ ∈ ax, ψ.IsLinear := by
  dsimp only [checkNia] at hres
  by_cases hsat : φHat.evalB (niaEval μ) = true
  · rw [ite_eq_left hsat] at hres
    cases hres
  · rw [ite_eq_right hsat] at hres
    cases hmf : mfix.run μ (failingPures φHat μ) with
    | repaired _ => simp only [hmf, reduceCtorEq] at hres
    | failed mfixAx =>
        simp only [hmf, CheckNiaResult.refine.injEq] at hres
        subst hres
        intro ψ hψ
        simp only [List.mem_append, List.mem_flatMap] at hψ
        rcases hψ with (hmfMem | hcongMem) | ⟨p, _, hpMem⟩
        · exact mfix.failed_isLinear μ (failingPures φHat μ) mfixAx hmf ψ hmfMem
        · split_ifs at hcongMem
          · exact pairwiseCongruenceAxioms_isLinear (failingPures φHat μ) μ ψ hcongMem
          · simp at hcongMem
        · exact violatedAxiomsForPure_isLinear p μ ψ hpMem

/-- Every refinement axiom emitted by `checkNia` is NIA-valid whenever all pures in `φHat` are
well-formed. -/
theorem checkNia_refine_niaValid [DecidableEq V] {φHat : Formula (ExtVar V)}
    (hwf : φHat.AllPuresWellFormed) {mfix : ModelFix V φHat}
    {useCongruence : Bool} {μ : ExtVar V → ℤ} {ax : List (Formula (ExtVar V))}
    (hres : checkNia φHat mfix useCongruence μ = .refine ax) :
    ∀ ψ ∈ ax, ψ.NIAValid := by
  dsimp only [checkNia] at hres
  by_cases hsat : φHat.evalB (niaEval μ) = true
  · rw [ite_eq_left hsat] at hres
    cases hres
  · rw [ite_eq_right hsat] at hres
    cases hmf : mfix.run μ (failingPures φHat μ) with
    | repaired _ => simp only [hmf, reduceCtorEq] at hres
    | failed mfixAx =>
        simp only [hmf, CheckNiaResult.refine.injEq] at hres
        subst hres
        intro ψ hψ
        simp only [List.mem_append, List.mem_flatMap] at hψ
        rcases hψ with (hmfMem | hcongMem) | ⟨p, hpR, hpMem⟩
        · exact mfix.failed_niaValid μ (failingPures φHat μ) mfixAx hmf ψ hmfMem
        · split_ifs at hcongMem
          · exact pairwiseCongruenceAxioms_niaValid (failingPures φHat μ) μ ψ hcongMem
          · simp at hcongMem
        · have hpWF : p.WellFormed :=
            (Formula.allPuresWellFormed_iff φHat).1 hwf p (failingPures_subset_vars hpR)
          exact violatedAxiomsForPure_niaValid hpWF μ ψ hpMem

/-- Strict spurious-model exclusion theorem for Algorithm `\ref{alg:checknia}`:
if `μ ⊨ φHat`, all pures in `φHat` are well-formed, every blamed `div`/`mod` pure has a nonzero
divisor under `μ`, and `checkNia` returns `.refine ax`, then `ax` contains at least one axiom
falsified by `μ`. -/
theorem checkNia_refine_excludes_spurious [DecidableEq V] {φHat : Formula (ExtVar V)}
    (hwf : φHat.AllPuresWellFormed) {mfix : ModelFix V φHat} {useCongruence : Bool}
    {μ : ExtVar V → ℤ} {ax : List (Formula (ExtVar V))}
    (hμ : φHat.eval μ)
    (hdiv : ∀ p ∈ failingPures φHat μ, p.DivisorNonzeroAt μ)
    (hres : checkNia φHat mfix useCongruence μ = .refine ax) :
    ∃ ψ ∈ ax, ¬ ψ.eval μ := by
  dsimp only [checkNia] at hres
  by_cases hsat : φHat.evalB (niaEval μ) = true
  · rw [ite_eq_left hsat] at hres
    cases hres
  · have hspurious : ¬ φHat.eval (niaEval μ) := by
      intro h
      exact hsat ((Formula.evalB_eq_true_iff (niaEval μ) φHat).2 h)
    rw [ite_eq_right hsat] at hres
    cases hmf : mfix.run μ (failingPures φHat μ) with
    | repaired _ => simp only [hmf, reduceCtorEq] at hres
    | failed mfixAx =>
        simp only [hmf, CheckNiaResult.refine.injEq] at hres
        subst hres
        obtain ⟨p, hpR⟩ := failingPures_nonempty_of_spurious hμ hspurious
        have hpWF : p.WellFormed :=
          (Formula.allPuresWellFormed_iff φHat).1 hwf p (failingPures_subset_vars hpR)
        have hfail : μ (.inr p) ≠ p.eval (origPart μ) :=
          ((mem_failingPures_iff φHat μ p).1 hpR).2
        obtain ⟨ψ, hψmem, hψnot⟩ :=
          violatedAxiomsForPure_nonempty_and_refutes hpWF (hdiv p hpR) hfail
        refine ⟨ψ, ?_, hψnot⟩
        simp only [List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨p, hpR, hψmem⟩

end BlamingAndCheckNia

section MainCEGARLoop

variable {V W : Type*}

/-- Result returned by an underlying QF_LIA backend solver. -/
inductive LiaResult (W : Type*) where
  /-- The QF_LIA formula is unsatisfiable. -/
  | unsat
  /-- The QF_LIA formula is satisfied by the returned assignment `μ`. -/
  | sat (μ : W → ℤ)
  /-- Solver returned unknown / resource limit reached. -/
  | unknown

/-- Sound QF_LIA solver interface used by Algorithm `\ref{alg:solve}` (`Check-Lia`). -/
structure SoundLiaSolver (W : Type*) where
  /-- Query the QF_LIA solver on a formula `φ`. -/
  solve : Formula W → LiaResult W
  /-- Soundness of `.unsat` on linear formulas. -/
  unsat_sound : ∀ φ, φ.IsLinear → solve φ = .unsat → ¬ φ.Satisfiable
  /-- Soundness of `.sat` on linear formulas. -/
  sat_sound : ∀ φ μ, φ.IsLinear → solve φ = .sat μ → φ.eval μ

/-- Result returned by the bounded-iteration CEGAR solver `qfNiaSolve`. -/
inductive SolveResult (V : Type*) where
  /-- The QF_NIA formula is proven unsatisfiable. -/
  | unsat
  /-- A verified NIA-valid model `ν` was found. -/
  | sat (ν : V → ℤ)
  /-- Fuel exhausted (or LIA backend returned `.unknown`), returning accumulated axioms. -/
  | timeout (axioms : List (Formula (ExtVar V)))

/-- Bounded-iteration CEGAR refinement loop of Algorithm `\ref{alg:solve}` (`Qf-Nia-Solve`,
lines 254–267 of `main.tex`). -/
def qfNiaSolveLoop (solver : SoundLiaSolver (ExtVar V)) {φHat : Formula (ExtVar V)}
    (mfix : ModelFix V φHat) (useCongruence : Bool) :
    ℕ → List (Formula (ExtVar V)) → SolveResult V
  | 0, ax => .timeout ax
  | fuel + 1, ax =>
      match solver.solve (Formula.and φHat (Formula.conj ax)) with
      | .unsat => .unsat
      | .unknown => .timeout ax
      | .sat μ =>
          match checkNia φHat mfix useCongruence μ with
          | .sat ν => .sat ν
          | .refine newAx => qfNiaSolveLoop solver mfix useCongruence fuel (ax ++ newAx)

/-- Top-level entry point of Algorithm `\ref{alg:solve}` starting with `𝒜 = ∅`. -/
def qfNiaSolve (solver : SoundLiaSolver (ExtVar V)) {φHat : Formula (ExtVar V)}
    (mfix : ModelFix V φHat) (useCongruence : Bool) (fuel : ℕ) : SolveResult V :=
  qfNiaSolveLoop solver mfix useCongruence fuel []

private theorem qfNiaSolveLoop_sat_sound (solver : SoundLiaSolver (ExtVar V))
    {φHat : Formula (ExtVar V)} {mfix : ModelFix V φHat} {useCongruence : Bool}
    {fuel : ℕ} {ax : List (Formula (ExtVar V))} {ν : V → ℤ}
    (hres : qfNiaSolveLoop solver mfix useCongruence fuel ax = .sat ν) :
    φHat.eval (niaLift ν) := by
  induction fuel generalizing ax with
  | zero => simp [qfNiaSolveLoop] at hres
  | succ fuel ih =>
      dsimp only [qfNiaSolveLoop] at hres
      cases hlia : solver.solve (Formula.and φHat (Formula.conj ax)) with
      | unsat => simp only [hlia, reduceCtorEq] at hres
      | unknown => simp only [hlia, reduceCtorEq] at hres
      | sat μ =>
          simp only [hlia] at hres
          cases hck : checkNia φHat mfix useCongruence μ with
          | sat ν' =>
              simp only [hck, SolveResult.sat.injEq] at hres
              subst hres
              exact checkNia_sat_sound hck
          | refine newAx =>
              simp only [hck] at hres
              exact ih hres

/-- Sat soundness of Algorithm `\ref{alg:solve}`: if `qfNiaSolve` returns `.sat ν` on a
purification `φHat` of `φ`, then `ν` is a genuine NIA model of `φ`. -/
theorem qfNiaSolve_sat_sound (solver : SoundLiaSolver (ExtVar V))
    {φHat : Formula (ExtVar V)} {φ : Formula V} (hpur : φHat.Purifies φ)
    {mfix : ModelFix V φHat} {useCongruence : Bool} {fuel : ℕ} {ν : V → ℤ}
    (hres : qfNiaSolve solver mfix useCongruence fuel = .sat ν) :
    φ.eval ν :=
  (((Formula.purifies_iff φHat φ).1 hpur).2 ν).1 (qfNiaSolveLoop_sat_sound solver hres)

private theorem qfNiaSolveLoop_unsat_sound [DecidableEq V] (solver : SoundLiaSolver (ExtVar V))
    {φHat : Formula (ExtVar V)} {φ : Formula V}
    (hpur : φHat.Purifies φ) (hwf : φHat.AllPuresWellFormed)
    {mfix : ModelFix V φHat} {useCongruence : Bool}
    {fuel : ℕ} {ax : List (Formula (ExtVar V))}
    (haxLin : ∀ ψ ∈ ax, ψ.IsLinear) (haxValid : ∀ ψ ∈ ax, ψ.NIAValid)
    (hres : qfNiaSolveLoop solver mfix useCongruence fuel ax = .unsat) :
    ¬ φ.Satisfiable := by
  induction fuel generalizing ax with
  | zero => simp [qfNiaSolveLoop] at hres
  | succ fuel ih =>
      dsimp only [qfNiaSolveLoop] at hres
      have hconjLin : (Formula.and φHat (Formula.conj ax)).IsLinear :=
        ((Formula.purifies_iff φHat φ).1 hpur).1.and ((Formula.isLinear_conj_iff ax).2 haxLin)
      cases hlia : solver.solve (Formula.and φHat (Formula.conj ax)) with
      | unsat =>
          have hunsat := solver.unsat_sound _ hconjLin hlia
          exact Formula.unsat_of_purified_unsat hpur haxValid hunsat
      | unknown => simp only [hlia, reduceCtorEq] at hres
      | sat μ =>
          simp only [hlia] at hres
          cases hck : checkNia φHat mfix useCongruence μ with
          | sat _ => simp only [hck, reduceCtorEq] at hres
          | refine newAx =>
              simp only [hck] at hres
              refine ih (fun ψ hψ ↦ ?_) (fun ψ hψ ↦ ?_) hres
              · rcases List.mem_append.1 hψ with h1 | h2
                · exact haxLin ψ h1
                · exact checkNia_refine_isLinear hck ψ h2
              · rcases List.mem_append.1 hψ with h1 | h2
                · exact haxValid ψ h1
                · exact checkNia_refine_niaValid hwf hck ψ h2

/-- Unsat soundness of Algorithm `\ref{alg:solve}`: if `qfNiaSolve` returns `.unsat` on a
well-formed purification `φHat` of `φ`, then `φ` is NIA-unsatisfiable
(Section 3, line 248 of `main.tex`). -/
theorem qfNiaSolve_unsat_sound [DecidableEq V] (solver : SoundLiaSolver (ExtVar V))
    {φHat : Formula (ExtVar V)} {φ : Formula V}
    (hpur : φHat.Purifies φ) (hwf : φHat.AllPuresWellFormed)
    {mfix : ModelFix V φHat} {useCongruence : Bool} {fuel : ℕ}
    (hres : qfNiaSolve solver mfix useCongruence fuel = .unsat) :
    ¬ φ.Satisfiable :=
  qfNiaSolveLoop_unsat_sound solver hpur hwf (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) hres

private theorem qfNiaSolveLoop_timeout_axioms_sound [DecidableEq V]
    (solver : SoundLiaSolver (ExtVar V)) {φHat : Formula (ExtVar V)}
    (hwf : φHat.AllPuresWellFormed) {mfix : ModelFix V φHat} {useCongruence : Bool}
    {fuel : ℕ} {ax outAx : List (Formula (ExtVar V))}
    (haxLin : ∀ ψ ∈ ax, ψ.IsLinear) (haxValid : ∀ ψ ∈ ax, ψ.NIAValid)
    (hres : qfNiaSolveLoop solver mfix useCongruence fuel ax = .timeout outAx) :
    (∀ ψ ∈ outAx, ψ.IsLinear) ∧ (∀ ψ ∈ outAx, ψ.NIAValid) := by
  induction fuel generalizing ax with
  | zero =>
      simp only [qfNiaSolveLoop, SolveResult.timeout.injEq] at hres
      subst hres
      exact ⟨haxLin, haxValid⟩
  | succ fuel ih =>
      dsimp only [qfNiaSolveLoop] at hres
      cases hlia : solver.solve (Formula.and φHat (Formula.conj ax)) with
      | unsat => simp only [hlia, reduceCtorEq] at hres
      | unknown =>
          simp only [hlia, SolveResult.timeout.injEq] at hres
          subst hres
          exact ⟨haxLin, haxValid⟩
      | sat μ =>
          simp only [hlia] at hres
          cases hck : checkNia φHat mfix useCongruence μ with
          | sat _ => simp only [hck, reduceCtorEq] at hres
          | refine newAx =>
              simp only [hck] at hres
              refine ih (fun ψ hψ ↦ ?_) (fun ψ hψ ↦ ?_) hres
              · rcases List.mem_append.1 hψ with h1 | h2
                · exact haxLin ψ h1
                · exact checkNia_refine_isLinear hck ψ h2
              · rcases List.mem_append.1 hψ with h1 | h2
                · exact haxValid ψ h1
                · exact checkNia_refine_niaValid hwf hck ψ h2

/-- Loop invariant for Algorithm `\ref{alg:solve}`: all accumulated axioms returned upon timeout
are both syntactically in QF_LIA and NIA-valid. -/
theorem qfNiaSolve_timeout_axioms_sound [DecidableEq V] (solver : SoundLiaSolver (ExtVar V))
    {φHat : Formula (ExtVar V)} (hwf : φHat.AllPuresWellFormed)
    {mfix : ModelFix V φHat} {useCongruence : Bool} {fuel : ℕ} {outAx : List (Formula (ExtVar V))}
    (hres : qfNiaSolve solver mfix useCongruence fuel = .timeout outAx) :
    (∀ ψ ∈ outAx, ψ.IsLinear) ∧ (∀ ψ ∈ outAx, ψ.NIAValid) :=
  qfNiaSolveLoop_timeout_axioms_sound solver hwf (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) hres

/-- Monotonicity / non-repetition of spurious models: once `newAx` contains an axiom falsified
by `μ`, `μ` can never satisfy `φHat ∧ ⋀(ax ++ newAx ++ extra)` in any subsequent iteration. -/
theorem qfNiaSolve_spurious_never_revisits {φHat : Formula (ExtVar V)}
    {ax newAx extra : List (Formula (ExtVar V))} {μ : ExtVar V → ℤ}
    (hex : ∃ ψ ∈ newAx, ¬ ψ.eval μ) :
    ¬ (Formula.and φHat (Formula.conj (ax ++ newAx ++ extra))).eval μ := by
  obtain ⟨ψ, hψnew, hψnot⟩ := hex
  intro hsat
  rw [Formula.eval_and, Formula.eval_conj_iff] at hsat
  have hmem : ψ ∈ ax ++ newAx ++ extra :=
    List.mem_append_left extra (List.mem_append_right ax hψnew)
  exact hψnot (hsat.2 ψ hmem)

end MainCEGARLoop

section PaperExamplesAndWitnesses

/-! ### Compiled Paper Examples and Intended-Domain Non-Vacuity Witnesses -/

/-- Sum-of-three-cubes formula `x^3 + y^3 + z^3 = 79` (Example `\ref{ex:intro}`, lines 131–143
of `main.tex`). -/
def sumOfThreeCubes79Formula : Formula (Fin 3) :=
  Formula.eq
    (.add (.add ((Term.var 0).pow 3) ((Term.var 1).pow 3)) ((Term.var 2).pow 3))
    (.const 79)

/-- Arithmetic witness of Example `\ref{ex:intro}`: `(-19)^3 + 35^3 + (-33)^3 = 79`. -/
theorem example_sumOfThreeCubes_79_arith :
    (-19 : ℤ) ^ 3 + 35 ^ 3 + (-33 : ℤ) ^ 3 = 79 := by
  norm_num

/-- Example `\ref{ex:intro}`: the assignment `x = -19, y = 35, z = -33` satisfies
`x^3 + y^3 + z^3 = 79`. -/
theorem example_sumOfThreeCubes_79_sat :
    sumOfThreeCubes79Formula.eval
      (fun i : Fin 3 ↦ match i with | 0 => -19 | 1 => 35 | 2 => -33) := by
  simp only [sumOfThreeCubes79Formula, Formula.eval_eq, Term.eval_add, Term.eval_pow,
    Term.eval_var, Term.eval_const]
  norm_num

/-- Satisfiability of Example `\ref{ex:intro}` (`x^3 + y^3 + z^3 = 79`). -/
theorem example_sumOfThreeCubes_79_satisfiable :
    sumOfThreeCubes79Formula.Satisfiable :=
  (Formula.satisfiable_iff _).2 ⟨_, example_sumOfThreeCubes_79_sat⟩

/-- Subsection 4.1 Example formula `x^2 ≤ x ∧ x ≥ 2` (lines 429–441 of `main.tex`). -/
def exampleXSqFormula : Formula Unit :=
  Formula.and
    (Formula.le ((Term.var ()).pow 2) (.var ()))
    (Formula.ge (.var ()) (.const 2))

/-- Purified QF_LIA abstraction `p ≤ x ∧ x ≥ 2` where `p = \llbracket x^2 \rrbracket`
(Subsection 4.1 Example, line 431 of `main.tex`). -/
def exampleXSqPurified : Formula (ExtVar Unit) :=
  Formula.and
    (Formula.le (pureVar (.pow () 2)) (origVar ()))
    (Formula.ge (origVar ()) (.const 2))

/-- `exampleXSqPurified` is a valid QF_LIA purification of `exampleXSqFormula`. -/
theorem exampleXSq_purifies : exampleXSqPurified.Purifies exampleXSqFormula := by
  rw [Formula.purifies_iff]
  refine ⟨?_, ?_⟩
  · exact (Formula.isLinear_le (pureVar_isLinear _) (origVar_isLinear ())).and
      (Formula.isLinear_ge (origVar_isLinear ()) (Term.isLinear_const 2))
  · intro μ
    simp [exampleXSqPurified, exampleXSqFormula]

/-- Every pure occurring in `exampleXSqPurified` is well-formed (`k = 2 ≥ 2`). -/
theorem exampleXSq_allPuresWellFormed : exampleXSqPurified.AllPuresWellFormed := by
  rw [Formula.allPuresWellFormed_iff]
  intro p hp
  simp only [exampleXSqPurified, Formula.vars_and, Formula.vars_le, Formula.vars_ge,
    pureVar_vars, origVar_vars, Term.vars_const, Finset.mem_union, Finset.mem_singleton,
    Finset.notMem_empty, or_false, reduceCtorEq, Sum.inr.injEq] at hp
  subst hp
  exact (PureKey.wellFormed_pow () 2).2 (by omega)

/-- Iteration-1 spurious LIA model `x = 2, p = 1` for Subsection 4.1 Example
(line 433 of `main.tex`). -/
def exampleXSqIter1Model : ExtVar Unit → ℤ
  | .inl () => 2
  | .inr (.pow () 2) => 1
  | .inr _ => 0

/-- Subsection 4.1 Example (Iteration 1): `x = 2, p = 1` satisfies the purified abstraction
`p ≤ x ∧ x ≥ 2`, fails NIA semantics (`2^2 = 4 ≠ 1`), blames `\llbracket x^2 \rrbracket`,
and violates the *Lin. LB* axiom `x ≥ 2 → p ≥ 2x` at `v = 2`. -/
theorem exampleXSq_iter1_spurious :
    exampleXSqPurified.eval exampleXSqIter1Model ∧
    ¬ exampleXSqPurified.eval (niaEval exampleXSqIter1Model) ∧
    PureKey.pow () 2 ∈ failingPures exampleXSqPurified exampleXSqIter1Model ∧
    ¬ (powLinLBAxiom () 2 2).eval exampleXSqIter1Model := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [exampleXSqPurified, exampleXSqIter1Model]
  · simp [exampleXSqPurified, exampleXSqIter1Model]
  · rw [mem_failingPures_iff]
    refine ⟨⟨.pos ⟨.le, pureVar (.pow () 2), origVar ()⟩, ?_, ?_, ?_⟩, ?_⟩
    · simp only [exampleXSqPurified, Formula.le_eq_atom, Formula.ge_eq_atom, extractImplicant,
        List.mem_append, List.mem_singleton, true_or]
    · simp [exampleXSqIter1Model]
    · simp
    · simp [exampleXSqIter1Model]
  · rw [powLinLBAxiom_eval, secantCond_down_iff]
    simp only [exampleXSqIter1Model]
    norm_num

/-- Subsection 4.1 Example (Iteration 2): conjoining the *Lin. LB* axiom `x ≥ 2 → p ≥ 2x`
with `p ≤ x ∧ x ≥ 2` yields an unsatisfiable QF_LIA formula (lines 435–440 of `main.tex`). -/
theorem exampleXSq_iter2_unsat :
    ¬ (Formula.and exampleXSqPurified (powLinLBAxiom () 2 2)).Satisfiable := by
  intro hsat
  obtain ⟨μ, hμ⟩ := (Formula.satisfiable_iff _).1 hsat
  rw [Formula.eval_and, powLinLBAxiom_eval, secantCond_down_iff] at hμ
  simp only [exampleXSqPurified, Formula.eval_and, Formula.eval_le, Formula.eval_ge,
    pureVar_eval, origVar_eval, Term.eval_const] at hμ
  rcases hμ with ⟨⟨hpx, hx2⟩, hlb⟩
  have h2x : 2 * μ (.inl ()) ≤ μ (.inr (.pow () 2)) := by
    have h := hlb (by simpa using hx2)
    simpa using h
  omega

private def hasConjunct {W : Type*} [DecidableEq W] (target : Formula W) : Formula W → Bool
  | .and φ ψ => (φ == target) || hasConjunct target φ || hasConjunct target ψ
  | φ => φ == target

private lemma eval_of_hasConjunct {W : Type*} [DecidableEq W] {μ : W → ℤ} {target φ : Formula W}
    (h : hasConjunct target φ = true) (hφ : φ.eval μ) : target.eval μ := by
  induction φ with
  | and φ₁ φ₂ ih₁ ih₂ =>
      simp only [hasConjunct, Bool.or_eq_true, beq_iff_eq] at h
      rw [Formula.eval_and] at hφ
      rcases h with (rfl | h1) | h2
      · exact hφ.1
      · exact ih₁ h1 hφ.1
      · exact ih₂ h2 hφ.2
  | _ =>
      simp only [hasConjunct, beq_iff_eq] at h
      rwa [← h]

private lemma hasConjunct_conj_of_mem {W : Type*} [DecidableEq W] {target : Formula W}
    {ax : List (Formula W)} (hmem : target ∈ ax) :
    hasConjunct target (Formula.conj ax) = true := by
  induction ax with
  | nil => cases hmem
  | cons ψ rest ih =>
      simp only [List.mem_cons] at hmem
      simp only [Formula.conj_cons, hasConjunct, Bool.or_eq_true, beq_iff_eq]
      rcases hmem with rfl | hrest
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (ih hrest)

/-- Concrete 2-iteration `SoundLiaSolver` witnessing `qfNiaSolve` on the Subsection 4.1
example (`x^2 ≤ x ∧ x ≥ 2`) without invoking any unverified axiom. -/
def exampleXSqLiaSolver : SoundLiaSolver (ExtVar Unit) where
  solve φ :=
    if φ = Formula.and exampleXSqPurified (Formula.conj []) then
      .sat exampleXSqIter1Model
    else
      match φ with
      | .and base rest =>
          if base = exampleXSqPurified ∧ hasConjunct (powLinLBAxiom () 2 2) rest then
            .unsat
          else
            .unknown
      | _ => .unknown
  unsat_sound φ _ hres := by
    by_cases h1 : φ = Formula.and exampleXSqPurified (Formula.conj [])
    · rw [ite_eq_left h1] at hres
      cases hres
    · rw [ite_eq_right h1] at hres
      cases φ with
      | and base rest =>
          dsimp only at hres
          by_cases h2 : base = exampleXSqPurified ∧ hasConjunct (powLinLBAxiom () 2 2) rest = true
          · obtain ⟨rfl, hhas⟩ := h2
            intro hsat
            obtain ⟨μ, hμ⟩ := (Formula.satisfiable_iff _).1 hsat
            rw [Formula.eval_and] at hμ
            exact exampleXSq_iter2_unsat ((Formula.satisfiable_iff _).2 ⟨μ, by
              rw [Formula.eval_and]
              exact ⟨hμ.1, eval_of_hasConjunct hhas hμ.2⟩⟩)
          · rw [ite_eq_right h2] at hres
            cases hres
      | _ => cases hres
  sat_sound φ μ _ hres := by
    by_cases h1 : φ = Formula.and exampleXSqPurified (Formula.conj [])
    · rw [ite_eq_left h1] at hres
      injection hres with hμ
      subst hμ
      rw [h1]
      simp [exampleXSqPurified, exampleXSqIter1Model]
    · rw [ite_eq_right h1] at hres
      cases φ with
      | and base rest =>
          dsimp only at hres
          by_cases h2 : base = exampleXSqPurified ∧ hasConjunct (powLinLBAxiom () 2 2) rest = true
          · rw [ite_eq_left h2] at hres
            cases hres
          · rw [ite_eq_right h2] at hres
            cases hres
      | _ => cases hres

/-- Subsection 4.1 Example (End-to-end 2-iteration trace): running `qfNiaSolve` with
`exampleXSqLiaSolver` on `exampleXSqPurified` returns `.unsat` in 2 iterations
(lines 429–441 of `main.tex`). -/
theorem exampleXSq_qfNiaSolve_unsat_two_steps :
    qfNiaSolve exampleXSqLiaSolver (ModelFix.noOp exampleXSqPurified) false 2 = .unsat := by
  have hmemLB : powLinLBAxiom () 2 2 ∈
      violatedAxiomsForPure (.pow () 2) exampleXSqIter1Model := by
    rw [mem_violatedAxiomsForPure_iff]
    exact ⟨powLinLBAxiom_mem_allAxiomsForPure () 2 exampleXSqIter1Model,
      exampleXSq_iter1_spurious.2.2.2⟩
  have hck : checkNia exampleXSqPurified (ModelFix.noOp exampleXSqPurified) false
      exampleXSqIter1Model =
      .refine ((failingPures exampleXSqPurified exampleXSqIter1Model).flatMap
        (fun p ↦ violatedAxiomsForPure p exampleXSqIter1Model)) := by
    have hsp : exampleXSqPurified.evalB (niaEval exampleXSqIter1Model) = false :=
      (Formula.evalB_eq_false_iff _ _).2 exampleXSq_iter1_spurious.2.1
    simp [checkNia, hsp, ModelFix.noOp]
  have hhas : hasConjunct (powLinLBAxiom () 2 2)
      (Formula.conj ((failingPures exampleXSqPurified exampleXSqIter1Model).flatMap
        (fun p ↦ violatedAxiomsForPure p exampleXSqIter1Model))) = true := by
    refine hasConjunct_conj_of_mem ?_
    exact List.mem_flatMap.2 ⟨.pow () 2, exampleXSq_iter1_spurious.2.2.1, hmemLB⟩
  have hne : Formula.and exampleXSqPurified
      (Formula.conj ((failingPures exampleXSqPurified exampleXSqIter1Model).flatMap
        (fun p ↦ violatedAxiomsForPure p exampleXSqIter1Model))) ≠
      Formula.and exampleXSqPurified (Formula.conj []) := by
    intro heq
    have hc : Formula.conj ((failingPures exampleXSqPurified exampleXSqIter1Model).flatMap
        (fun p ↦ violatedAxiomsForPure p exampleXSqIter1Model)) = Formula.conj [] := by
      injection heq
    rw [hc, Formula.conj_nil] at hhas
    simp only [hasConjunct, beq_iff_eq] at hhas
    exact powLinLBAxiom_ne_top () 2 2 hhas.symm
  simp only [qfNiaSolve, qfNiaSolveLoop, exampleXSqLiaSolver, ↓reduceIte, hck, List.nil_append,
    hne, hhas, true_and]

/-- Subsection 4.1 Example: `x^2 ≤ x ∧ x ≥ 2` is NIA-unsatisfiable, proved directly via
`qfNiaSolve_unsat_sound` and the two-iteration execution `exampleXSq_qfNiaSolve_unsat_two_steps`. -/
theorem exampleXSq_unsat : ¬ exampleXSqFormula.Satisfiable :=
  qfNiaSolve_unsat_sound exampleXSqLiaSolver exampleXSq_purifies
    exampleXSq_allPuresWellFormed exampleXSq_qfNiaSolve_unsat_two_steps

/-- Joint non-vacuity witness for mixed-product secant bounds (Tables `\ref{tab:mul-axioms-lb}`
and `\ref{tab:mul-axioms-ub}`): `k = 2, l = 3, v = 2, w = -3, x = 1, y = -2` satisfies the
Row-2 lower bound `v^(k-1) * x * w^l ≤ x^k * y^l` and `(x, y) = (3, -4)` satisfies the
Row-2 upper bound. -/
theorem mixedProduct_secant_witness :
    ((2 : ℤ) ^ (2 - 1) * 1 * (-3) ^ 3 ≤ 1 ^ 2 * (-2) ^ 3) ∧
    (3 ^ 2 * (-4) ^ 3 ≤ (2 : ℤ) ^ (2 - 1) * 3 * (-3) ^ 3) := by
  refine ⟨?_, ?_⟩
  · exact mulPow_linLB_pos_neg (k := 2) (l := 3) (v := 2) (w := -3) (x := 1) (y := -2)
      (by omega) (by omega) (by norm_num) (by norm_num)
      ((secantCond_up_iff 2 2 1).2 (by norm_num))
      ((secantCond_down_iff 3 (-3) (-2)).2 (by decide))
  · exact mulPow_linUB_pos_neg (k := 2) (l := 3) (v := 2) (w := -3) (x := 3) (y := -4)
      (by omega) (by omega) (by norm_num) (by norm_num)
      ((secantCond_down_iff 2 2 3).2 (by norm_num))
      ((secantCond_up_iff 3 (-3) (-4)).2 (by decide))

/-- Joint non-vacuity witness for negative-dividend Euclidean division and modulo
(Subsection 4.3, lines 646–649): `(-5) / 7 = -1` and `(-5) % 7 = 2`. -/
theorem divMod_neg_witness :
    (-5 : ℤ) / 7 = -1 ∧ (-5 : ℤ) % 7 = 2 := by
  refine ⟨?_, ?_⟩
  · exact ediv_largeDivisor_neg_pos (v := -5) (by norm_num) rfl (by norm_num) (by norm_num)
  · calc
      (-5 : ℤ) % 7 = |(7 : ℤ)| - |(-5 : ℤ)| :=
        emod_largeDivisor_neg (x := -5) (y := 7) (v := -5) (by norm_num) rfl (by norm_num)
      _ = 2 := by norm_num

/-- Joint non-vacuity witness for the frontier McCormick bounding-box theorem
(Section 3 lines 317–321 & Subsection 4.2 line 579) on `[1, 4] × [-3, 2]` at `(2, -1)`. -/
theorem mccormick_box_witness :
    (-3 : ℤ) * 2 + 1 * (-1) - 1 * (-3) ≤ 2 * (-1) ∧
    (2 : ℤ) * 2 + 4 * (-1) - 4 * 2 ≤ 2 * (-1) ∧
    (2 : ℤ) * (-1) ≤ 2 * 2 + 1 * (-1) - 1 * 2 ∧
    (2 : ℤ) * (-1) ≤ (-3) * 2 + 4 * (-1) - 4 * (-3) :=
  mul_mccormick_box_bounds (xMin := 1) (xMax := 4) (yMin := -3) (yMax := 2)
    (x := 2) (y := -1) (by omega) (by omega) (by omega) (by omega)

end PaperExamplesAndWitnesses

end Papers.arxiv_2608_04835

end
