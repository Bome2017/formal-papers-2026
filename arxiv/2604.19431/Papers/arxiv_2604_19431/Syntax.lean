module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro G. Buda, Giuseppe Primiero,
   Leonardo Ceragioli, Melissa Antonelli, "Counting Worlds Branching Time Semantics for post-hoc
   Bias Mitigation in generative AI", arXiv:2604.19431, https://arxiv.org/abs/2604.19431.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Logic.Operators
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Tactic.NormNum

/-! # Syntax of the Branching-Time Counting Logic `CTLF`

This module formalizes Definition 1 (`main.tex`, lines 166–175)
of Buda, Primiero, Ceragioli, and Antonelli (`arXiv:2604.19431`), defining the rational unit
interval `ℚ_{[0,1]}` and the state and path formula grammars of `CTLF`.

## Main definitions

* `Papers.arxiv_2604_19431.UnitRat`: rational thresholds in `[0, 1]`.
* `Papers.arxiv_2604_19431.StateFormula`: state formulas `φ` of `CTLF`.
* `Papers.arxiv_2604_19431.PathFormula`: path formulas `ψ` of `CTLF`.
* `Papers.arxiv_2604_19431.StateFormula.disj`: finite disjunction over a list of formulas.

## Main results

* `Cslib.Logic.HasNot`, `HasAnd`, and `HasOr` instances on `StateFormula Atom`.
-/

public section

namespace Papers.arxiv_2604_19431

/-- Rational probability/frequency thresholds `q ∈ ℚ_{[0,1]}`. -/
abbrev UnitRat : Type := Set.Icc (0 : ℚ) 1

namespace UnitRat

/-- The zero threshold `0 ∈ ℚ_{[0,1]}`. -/
def zero : UnitRat := ⟨0, by norm_num, by norm_num⟩

/-- The unit threshold `1 ∈ ℚ_{[0,1]}`. -/
def one : UnitRat := ⟨1, by norm_num, by norm_num⟩

/-- Lower bound `0 ≤ (q : ℚ)` for a rational unit-interval threshold. -/
theorem nonneg (q : UnitRat) : (0 : ℚ) ≤ q.val := q.property.1

/-- Upper bound `(q : ℚ) ≤ 1` for a rational unit-interval threshold. -/
theorem le_one (q : UnitRat) : q.val ≤ 1 := q.property.2

@[simp]
theorem coe_zero : (zero : ℚ) = 0 := by
  rfl

@[simp]
theorem coe_one : (one : ℚ) = 1 := by
  rfl

end UnitRat

/-- State formulas `φ` of `CTLF` over an arbitrary type of propositional atoms `Atom`
(Definition 1, `main.tex:166-175`):
`φ ::= p | ¬φ | φ ∧ φ | φ ∨ φ | □_q φ | ■_q φ | ○_q φ | ▷_q φ` with `q ∈ ℚ_{[0,1]}`. -/
inductive StateFormula (Atom : Type*) where
  /-- Atomic proposition `p ∈ 𝔓`. -/
  | atom (p : Atom)
  /-- Classical negation `¬φ`. -/
  | neg (φ : StateFormula Atom)
  /-- Conjunction `φ₁ ∧ φ₂`. -/
  | and (φ₁ φ₂ : StateFormula Atom)
  /-- Disjunction `φ₁ ∨ φ₂`. -/
  | or (φ₁ φ₂ : StateFormula Atom)
  /-- Backward counting modality `□_q φ`: `φ` has held at least `q`-fraction of the past. -/
  | wbox (q : UnitRat) (φ : StateFormula Atom)
  /-- Same-step `Σ`-compatible counting modality `■_q φ`. -/
  | bbox (q : UnitRat) (φ : StateFormula Atom)
  /-- Global-series quota modality `○_q φ`. -/
  | sat (q : UnitRat) (φ : StateFormula Atom)
  /-- Forward-looking next-step modality `▷_q φ`. -/
  | wnext (q : UnitRat) (φ : StateFormula Atom)
  deriving DecidableEq

/-- Path formulas `ψ` of `CTLF` over an arbitrary type of propositional atoms `Atom`
(Definition 1, `main.tex:172-174`):
`ψ ::= ▽_q φ | †_q φ` with `q ∈ ℚ_{[0,1]}`. -/
inductive PathFormula (Atom : Type*) where
  /-- Complete-path frequency modality `▽_q φ`. -/
  | bstar (q : UnitRat) (φ : StateFormula Atom)
  /-- Completion-probability modality `†_q φ`. -/
  | dagger (q : UnitRat) (φ : StateFormula Atom)
  deriving DecidableEq

/-- Connect `StateFormula` negation to `Cslib.Logic.HasNot`. -/
instance {Atom : Type*} : Cslib.Logic.HasNot (StateFormula Atom) where
  not := StateFormula.neg

/-- Connect `StateFormula` conjunction to `Cslib.Logic.HasAnd`. -/
instance {Atom : Type*} : Cslib.Logic.HasAnd (StateFormula Atom) where
  and := StateFormula.and

/-- Connect `StateFormula` disjunction to `Cslib.Logic.HasOr`. -/
instance {Atom : Type*} : Cslib.Logic.HasOr (StateFormula Atom) where
  or := StateFormula.or

namespace StateFormula

/-- Finite disjunction of a nonempty list of state formulas (used for exclusive-exhaustive
event spaces, `main.tex:163`). -/
def disj {Atom : Type*} : (l : List (StateFormula Atom)) → l ≠ [] → StateFormula Atom
  | [φ], _ => φ
  | φ :: ψ :: rest, _ => StateFormula.or φ (disj (ψ :: rest) (List.cons_ne_nil _ _))

@[simp]
theorem disj_singleton {Atom : Type*} (φ : StateFormula Atom) :
    disj [φ] (List.cons_ne_nil _ _) = φ := by
  rfl

@[simp]
theorem disj_cons_cons {Atom : Type*} (φ ψ : StateFormula Atom)
    (rest : List (StateFormula Atom)) :
    disj (φ :: ψ :: rest) (List.cons_ne_nil _ _) =
      StateFormula.or φ (disj (ψ :: rest) (List.cons_ne_nil _ _)) := by
  rfl

end StateFormula

end Papers.arxiv_2604_19431
