module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W{\l}odzimierz Fechner, "A note on two
   functional inequalities", arXiv:2611.11403 (v1), https://arxiv.org/abs/2611.11403. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Definitions and Basic Consequences for Composite Functional Inequalities

This module defines the two composite functional inequalities studied by Fechner and establishes
the elementary substitutions ($f(0) = 0$ and the derived two-variable inequalities).

## Main declarations

- `Papers.«arxiv-2611.11403».SolvesIneqPlus`: the inequality
  $f(x^2 + y f(z)) \ge x f(x) + z f(y)$ for all $x, y, z \in \mathbb{R}$.
- `Papers.«arxiv-2611.11403».SolvesIneqMinus`: the inequality
  $f(x^2 + y f(z)) \le x f(x) + z f(y)$ for all $x, y, z \in \mathbb{R}$.

## Source correspondence

- Inequality $(I_+)$ (`main_arxiv_2.tex:64`, `\label{P}`): `SolvesIneqPlus`.
- Inequality $(I_-)$ (`main_arxiv_2.tex:67`, `\label{M}`): `SolvesIneqMinus`.
- Zero evaluation and derived inequalities (`main_arxiv_2.tex:80-85`, `\label{1}`, `\label{2}`).
- Compiled source version: `arXiv:2611.11403v1`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2611_11403

public section

/-- A function `f : ℝ → ℝ` solves the composite functional inequality $(I_+)$ if
`x * f x + z * f y ≤ f (x ^ 2 + y * f z)` for all `x, y, z : ℝ`. -/
def SolvesIneqPlus (f : ℝ → ℝ) : Prop :=
  ∀ x y z : ℝ, x * f x + z * f y ≤ f (x ^ 2 + y * f z)

/-- A function `f : ℝ → ℝ` solves the composite functional inequality $(I_-)$ if
`f (x ^ 2 + y * f z) ≤ x * f x + z * f y` for all `x, y, z : ℝ`. -/
def SolvesIneqMinus (f : ℝ → ℝ) : Prop :=
  ∀ x y z : ℝ, f (x ^ 2 + y * f z) ≤ x * f x + z * f y

theorem solvesIneqPlus_def (f : ℝ → ℝ) :
    SolvesIneqPlus f ↔ ∀ x y z : ℝ, x * f x + z * f y ≤ f (x ^ 2 + y * f z) :=
  Iff.rfl

theorem solvesIneqMinus_def (f : ℝ → ℝ) :
    SolvesIneqMinus f ↔ ∀ x y z : ℝ, f (x ^ 2 + y * f z) ≤ x * f x + z * f y :=
  Iff.rfl

@[simp]
theorem solvesIneqPlus_apply {f : ℝ → ℝ} (hf : SolvesIneqPlus f) (x y z : ℝ) :
    x * f x + z * f y ≤ f (x ^ 2 + y * f z) :=
  hf x y z

@[simp]
theorem solvesIneqMinus_apply {f : ℝ → ℝ} (hf : SolvesIneqMinus f) (x y z : ℝ) :
    f (x ^ 2 + y * f z) ≤ x * f x + z * f y :=
  hf x y z

@[simp]
theorem solvesIneqPlus_zero : SolvesIneqPlus (0 : ℝ → ℝ) := by
  intro x y z
  simp

@[simp]
theorem solvesIneqPlus_id : SolvesIneqPlus id := by
  intro x y z
  simp [sq, mul_comm y z]

@[simp]
theorem solvesIneqMinus_zero : SolvesIneqMinus (0 : ℝ → ℝ) := by
  intro x y z
  simp

@[simp]
theorem solvesIneqMinus_id : SolvesIneqMinus id := by
  intro x y z
  simp [sq, mul_comm y z]

/-- Any solution to $(I_+)$ vanishes at `0`. -/
theorem map_zero_of_solvesIneqPlus {f : ℝ → ℝ} (hf : SolvesIneqPlus f) : f 0 = 0 := by
  have h0 : 0 * f 0 + 0 * f 0 ≤ f (0 ^ 2 + 0 * f 0) := hf 0 0 0
  have h2 : 0 * f 0 + 2 * f 0 ≤ f (0 ^ 2 + 0 * f 2) := hf 0 0 2
  simp only [zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] at h0 h2
  linarith

/-- Any solution to $(I_-)$ vanishes at `0`. -/
theorem map_zero_of_solvesIneqMinus {f : ℝ → ℝ} (hf : SolvesIneqMinus f) : f 0 = 0 := by
  have h0 : f (0 ^ 2 + 0 * f 0) ≤ 0 * f 0 + 0 * f 0 := hf 0 0 0
  have h2 : f (0 ^ 2 + 0 * f 2) ≤ 0 * f 0 + 2 * f 0 := hf 0 0 2
  simp only [zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] at h0 h2
  linarith

/-- First derived inequality for $(I_+)$: `x * f x ≤ f (x ^ 2)` for all `x : ℝ`. -/
theorem mul_self_le_map_sq_of_plus {f : ℝ → ℝ} (hf : SolvesIneqPlus f) (x : ℝ) :
    x * f x ≤ f (x ^ 2) := by
  have h := hf x 0 0
  simpa [map_zero_of_solvesIneqPlus hf] using h

/-- Second derived inequality for $(I_+)$: `z * f y ≤ f (y * f z)` for all `y, z : ℝ`. -/
theorem mul_le_map_mul_of_plus {f : ℝ → ℝ} (hf : SolvesIneqPlus f) (y z : ℝ) :
    z * f y ≤ f (y * f z) := by
  have h := hf 0 y z
  simpa [map_zero_of_solvesIneqPlus hf] using h

/-- First derived inequality for $(I_-)$: `f (x ^ 2) ≤ x * f x` for all `x : ℝ`. -/
theorem map_sq_le_mul_self_of_minus {f : ℝ → ℝ} (hf : SolvesIneqMinus f) (x : ℝ) :
    f (x ^ 2) ≤ x * f x := by
  have h := hf x 0 0
  simpa [map_zero_of_solvesIneqMinus hf] using h

/-- Second derived inequality for $(I_-)$: `f (y * f z) ≤ z * f y` for all `y, z : ℝ`. -/
theorem map_mul_le_mul_of_minus {f : ℝ → ℝ} (hf : SolvesIneqMinus f) (y z : ℝ) :
    f (y * f z) ≤ z * f y := by
  have h := hf 0 y z
  simpa [map_zero_of_solvesIneqMinus hf] using h

end

end Papers.arxiv_2611_11403
