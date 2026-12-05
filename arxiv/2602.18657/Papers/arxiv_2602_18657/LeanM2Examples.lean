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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-!
# Section 5.3 Case Study: `lean_m2` Ring Ideal Membership Examples

This module formalizes all eight ring ideal membership examples from Section 5.3
(`main.tex:486-539`) of Tate Rowney, Riyaz Ahuja, Jeremy Avigad, and Sean Welleck, *"DSLean: A
Framework for Type-Correct Interoperability Between Lean 4 and External DSLs"*
(`arXiv:2602.18657`), including all seven positive ideal-membership goals (`main.tex:492-511`) and
both the universal-in-`ℝ` refutation and multivariate polynomial non-membership proof for the
eighth unsatisfiable goal (`main.tex:513-517`).

## Main results

* `lean_m2_example_1`: `2 * x + 3 * y ∈ Ideal.span {x, y}` over `ℤ` (`main.tex:492`).
* `lean_m2_example_2`: degree-4 ideal membership over `ℚ` (`main.tex:494-496`).
* `lean_m2_example_3`: `x ^ 3 + y ^ 3 ∈ Ideal.span {x + y}` over `ZMod 5` (`main.tex:498`).
* `lean_m2_example_4`: `x ^ 2 + y ^ 2 ∈ Ideal.span {x - Complex.I * y}` over `ℂ` (`main.tex:500`).
* `lean_m2_example_5`: `p ^ 2 * q + p * q ^ 2 ∈ Ideal.span {p * q}` over `Polynomial ℤ`
  (`main.tex:502`).
* `lean_m2_example_6`: `x * y ∈ Ideal.span {x ^ 3, y}` over `ℚ[X] ⧸ Ideal.span {X ^ 2}`
  (`main.tex:504-505`).
* `lean_m2_example_7`: `x + y = 0 → x ^ 3 + y ^ 3 = 0` over `ℚ` via ideal membership
  (`main.tex:507-511`).
* `lean_m2_example_8_not_universal` and `lean_m2_example_8_poly_not_mem`: non-membership of
  `x ^ 2 * y + z ^ 3` in `Ideal.span {x, y}` (`main.tex:513-517`).
-/

public section

namespace Papers.arxiv_2602_18657

open scoped Polynomial

/-- First `lean_m2` example (`main.tex:492`): `2 * x + 3 * y ∈ Ideal.span {x, y}` over `ℤ`. -/
theorem lean_m2_example_1 (x y : ℤ) :
    2 * x + 3 * y ∈ Ideal.span ({x, y} : Set ℤ) := by
  rw [Ideal.mem_span_pair]
  exact ⟨2, 3, rfl⟩

/-- Second `lean_m2` example (`main.tex:494-496`): degree-4 polynomial ideal membership over `ℚ`. -/
theorem lean_m2_example_2 (a b c d e f : ℚ) :
    a ^ 4 + a ^ 2 * b * c - a ^ 2 * d * e +
      a * b ^ 3 + b ^ 2 * c * d - b ^ 2 * e * f +
      a * c ^ 3 + b * c ^ 2 * d - c ^ 2 * f ^ 2 ∈
    Ideal.span ({a ^ 2 + b * c - d * e, a * b + c * d - e * f, a * c + b * d - f ^ 2} : Set ℚ) := by
  let S : Set ℚ := {a ^ 2 + b * c - d * e, a * b + c * d - e * f, a * c + b * d - f ^ 2}
  have h1 : a ^ 2 + b * c - d * e ∈ Ideal.span S := Ideal.subset_span (by simp [S])
  have h2 : a * b + c * d - e * f ∈ Ideal.span S := Ideal.subset_span (by simp [S])
  have h3 : a * c + b * d - f ^ 2 ∈ Ideal.span S := Ideal.subset_span (by simp [S])
  have hcomb :
      a ^ 2 * (a ^ 2 + b * c - d * e) +
      b ^ 2 * (a * b + c * d - e * f) +
      c ^ 2 * (a * c + b * d - f ^ 2) ∈ Ideal.span S :=
    add_mem (add_mem (Ideal.mul_mem_left _ (a ^ 2) h1) (Ideal.mul_mem_left _ (b ^ 2) h2))
      (Ideal.mul_mem_left _ (c ^ 2) h3)
  convert hcomb using 1
  ring

/-- Third `lean_m2` example (`main.tex:498`): `x ^ 3 + y ^ 3 ∈ Ideal.span {x + y}` over `ZMod 5`. -/
theorem lean_m2_example_3 (x y : ZMod 5) :
    x ^ 3 + y ^ 3 ∈ Ideal.span ({x + y} : Set (ZMod 5)) := by
  rw [Ideal.mem_span_singleton']
  refine ⟨x ^ 2 - x * y + y ^ 2, ?_⟩
  ring

/-- Fourth `lean_m2` example (`main.tex:500`): `x ^ 2 + y ^ 2 ∈ Ideal.span {x - Complex.I * y}`
over `ℂ`. -/
theorem lean_m2_example_4 (x y : ℂ) :
    x ^ 2 + y ^ 2 ∈ Ideal.span ({x - Complex.I * y} : Set ℂ) := by
  rw [Ideal.mem_span_singleton']
  refine ⟨x + Complex.I * y, ?_⟩
  calc
    (x + Complex.I * y) * (x - Complex.I * y)
        = x ^ 2 - (Complex.I ^ 2) * y ^ 2 := by ring
    _ = x ^ 2 - (-1) * y ^ 2 := by rw [Complex.I_sq]
    _ = x ^ 2 + y ^ 2 := by ring

/-- Fifth `lean_m2` example (`main.tex:502`): `p ^ 2 * q + p * q ^ 2 ∈ Ideal.span {p * q}` over
`Polynomial ℤ`. -/
theorem lean_m2_example_5 (p q : Polynomial ℤ) :
    p ^ 2 * q + p * q ^ 2 ∈ Ideal.span ({p * q} : Set (Polynomial ℤ)) := by
  rw [Ideal.mem_span_singleton']
  refine ⟨p + q, ?_⟩
  ring

/-- Sixth `lean_m2` example (`main.tex:504-505`): `x * y ∈ Ideal.span {x ^ 3, y}` over the quotient
ring `ℚ[X] ⧸ Ideal.span {(X : ℚ[X]) ^ 2}`. -/
theorem lean_m2_example_6
    (x y : ℚ[X] ⧸ Ideal.span ({(Polynomial.X : ℚ[X]) ^ 2} : Set ℚ[X])) :
    x * y ∈ Ideal.span
      ({x ^ 3, y} : Set (ℚ[X] ⧸ Ideal.span ({(Polynomial.X : ℚ[X]) ^ 2} : Set ℚ[X]))) := by
  rw [Ideal.mem_span_pair]
  refine ⟨0, x, ?_⟩
  ring

/-- Seventh `lean_m2` example (`main.tex:507-511`): `x + y = 0 → x ^ 3 + y ^ 3 = 0` over `ℚ`,
proved via `x ^ 3 + y ^ 3 ∈ Ideal.span {x + y}` as in the paper. -/
theorem lean_m2_example_7 (x y : ℚ) (h_sum : x + y = 0) : x ^ 3 + y ^ 3 = 0 := by
  have h : x ^ 3 + y ^ 3 ∈ Ideal.span ({x + y} : Set ℚ) := by
    rw [Ideal.mem_span_singleton']
    exact ⟨x ^ 2 - x * y + y ^ 2, by ring⟩
  rw [h_sum, Ideal.span_singleton_zero, Ideal.mem_bot] at h
  exact h

/-- Eighth `lean_m2` example, negative universal claim (`main.tex:513-517`):
`x ^ 2 * y + z ^ 3 ∈ Ideal.span {x, y}` fails in general over `ℝ` (witnessed by `x = 0, y = 0,
z = 1`). -/
theorem lean_m2_example_8_not_universal :
    ¬ ∀ x y z : ℝ, x ^ 2 * y + z ^ 3 ∈ Ideal.span ({x, y} : Set ℝ) := by
  intro hall
  have h := hall 0 0 1
  rw [Ideal.mem_span_pair] at h
  rcases h with ⟨r, s, hrs⟩
  norm_num at hrs

/-- Eighth `lean_m2` example, polynomial-ring form (`main.tex:513-517`): in
`MvPolynomial (Fin 3) ℝ`, the polynomial `X₀² X₁ + X₂³` has nonzero remainder `X₂³` modulo
`⟨X₀, X₁⟩` and hence does not belong to `Ideal.span {X₀, X₁}`. -/
theorem lean_m2_example_8_poly_not_mem :
    (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.X 2 ^ 3 : MvPolynomial (Fin 3) ℝ) ∉
      Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 3) ℝ)) := by
  intro hmem
  rw [Ideal.mem_span_pair] at hmem
  rcases hmem with ⟨r, s, hrs⟩
  let f : Fin 3 → ℝ := ![0, 0, 1]
  have heval := congrArg (MvPolynomial.eval f) hrs
  simp only [map_add, map_mul, map_pow, MvPolynomial.eval_X, f, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at heval
  norm_num at heval

end Papers.arxiv_2602_18657
