module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tate Rowney, Riyaz Ahuja, Jeremy Avigad,
   Sean Welleck, "DSLean: A Framework for Type-Correct Interoperability Between Lean 4 and
   External DSLs", arXiv:2602.18657, https://arxiv.org/abs/2602.18657. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 5.1 Case Study: `gappa` Interval Arithmetic Examples

This module formalizes the dyadic floating-point definition (`Gappa.Gappa_definitions.Float2`,
`main.tex:361`) and all three real interval arithmetic examples from Section 5.1
(`main.tex:315-409`) of Tate Rowney, Riyaz Ahuja, Jeremy Avigad, and Sean Welleck, *"DSLean: A
Framework for Type-Correct Interoperability Between Lean 4 and External DSLs"*
(`arXiv:2602.18657`), proved unconditionally under standard Lean axioms.

## Main definitions

* `gappaFloat2`: dyadic real number `(x : ℝ) * (2 : ℝ) ^ y` matching Gappa's
  `Gappa.Gappa_definitions.Float2` translation rule (`main.tex:361`).

## Main results

* `gappa_example_1`: interval bound implication `b + 1 ∈ Set.Icc 2 3.5` (`main.tex:321-326`).
* `gappa_example_2`: cubic unit-interval closure `y ∈ Set.Icc 0 1 → y * y * y ∈ Set.Icc 0 1`
  (`main.tex:331-337`).
* `gappa_example_3`: quadratic bound `y ∈ Set.Icc 0 1 → y * (1 - y) ∈ Set.Icc 0 0.5`
  (`main.tex:339-346`).
-/

public section

namespace Papers.arxiv_2602_18657

/-- Gappa dyadic real representation `Gappa.Gappa_definitions.Float2 x y`, translated in
`main.tex:361` to `(IntCast.intCast x : ℝ) * ((2 : ℝ) ^ (y : ℤ))`. -/
noncomputable def gappaFloat2 (x y : ℤ) : ℝ :=
  (x : ℝ) * (2 : ℝ) ^ y

/-- Evaluating `gappaFloat2 x 0` recovers the integer cast `(x : ℝ)`. -/
@[simp]
theorem gappaFloat2_zero_exp (x : ℤ) : gappaFloat2 x 0 = (x : ℝ) := by
  simp [gappaFloat2]

/-- Evaluating `gappaFloat2 0 y` gives `0` (covering `f1` in `main.tex:384, 398`). -/
@[simp]
theorem gappaFloat2_zero_left (y : ℤ) : gappaFloat2 0 y = 0 := by
  simp [gappaFloat2]

/-- Evaluating `gappaFloat2 1 0` gives `1` (covering `f2` in `main.tex:385, 399`). -/
theorem gappaFloat2_one_zero : gappaFloat2 1 0 = 1 := by
  simp [gappaFloat2]

/-- First `gappa` case-study example (`main.tex:321-326`): linear interval propagation for
`a b c : ℝ`. -/
theorem gappa_example_1 (a b c : ℝ) :
    c ∈ Set.Icc (-0.3 : ℝ) (-0.1 : ℝ) ∧
    (2 * a ∈ Set.Icc (3 : ℝ) 4 → b + c ∈ Set.Icc (1 : ℝ) 2) ∧
    a - c ∈ Set.Icc (1.9 : ℝ) 2.05 →
    b + 1 ∈ Set.Icc (2 : ℝ) 3.5 := by
  rintro ⟨hc, himp, hac⟩
  rw [Set.mem_Icc] at hc hac ⊢
  have h2a : 2 * a ∈ Set.Icc (3 : ℝ) 4 := by
    rw [Set.mem_Icc]
    constructor <;> linarith
  have hbc : b + c ∈ Set.Icc (1 : ℝ) 2 := himp h2a
  rw [Set.mem_Icc] at hbc
  constructor <;> linarith

/-- Second `gappa` case-study example (`main.tex:331-337`): unit-interval closure of `y * y * y`.
-/
theorem gappa_example_2 (y : ℝ) :
    y ∈ Set.Icc (0 : ℝ) 1 → y * y * y ∈ Set.Icc (0 : ℝ) 1 := by
  intro hy
  rw [Set.mem_Icc] at hy ⊢
  rcases hy with ⟨hy0, hy1⟩
  refine ⟨by positivity, ?_⟩
  have hsq : y * y ≤ 1 := by nlinarith
  nlinarith

/-- Third `gappa` case-study example (`main.tex:339-346`): `y * (1 - y) ∈ Set.Icc 0 0.5` for
`y ∈ Set.Icc 0 1`. -/
theorem gappa_example_3 (y : ℝ) :
    y ∈ Set.Icc (0 : ℝ) 1 → y * (1 - y) ∈ Set.Icc (0 : ℝ) 0.5 := by
  intro hy
  rw [Set.mem_Icc] at hy ⊢
  rcases hy with ⟨hy0, hy1⟩
  have h1y : 0 ≤ 1 - y := by linarith
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_nonneg (y - 1 / 2)]

end Papers.arxiv_2602_18657
