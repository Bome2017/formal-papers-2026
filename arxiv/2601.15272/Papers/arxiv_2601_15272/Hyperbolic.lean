module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Lucas-Pantograph
   Type Exponential, Trigonometric, and Hyperbolic Functions", arXiv:2601.15272,
   https://arxiv.org/abs/2601.15272. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15272.TrigonometricIdentities

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Section 6: Hyperbolic-Lucas Functions & Addition Identities

This file formalizes Section 6 of Ronald Orozco López, *Lucas-Pantograph Type Exponential,
Trigonometric, and Hyperbolic Functions* (`arXiv:2601.15272`, v1, 2026-01-21) under standard
Lean axioms:

* Definitions of the Lucas-Pantograph hyperbolic functions `sinh_{s,t}(z, u)`,
  `cosh_{s,t}(z, u)`, `tanh_{s,t}(z, u)`, `coth_{s,t}(z, u)`, `sech_{s,t}(z, u)`, and
  `csch_{s,t}(z, u)`, their unified series representations valid for all `u : ℂ`, and odd/even
  parity (lines 1091–1110);
* Theorem 18 (`\label{theo_trigo-hyp}`, lines 1112–1118): imaginary-argument and
  negative-parameter bridges between `sin_{s,t}`, `cos_{s,t}`, `tan_{s,t}` and `sinh_{s,t}`,
  `cosh_{s,t}`, `tanh_{s,t}`, together with exponential decompositions and Lucas derivatives;
* Definitions of the `(u, v)`-binomial hyperbolic-Lucas functions `sinh_{s,t}(x ⊕_{u,v} y)`,
  `cosh_{s,t}(x ⊕_{u,v} y)`, `tanh_{s,t}(x ⊕_{u,v} y)`, `coth_{s,t}(x ⊕_{u,v} y)`,
  `sech_{s,t}(x ⊕_{u,v} y)`, `csch_{s,t}(x ⊕_{u,v} y)` and their difference variants
  `x ⊖_{u,v} y` (lines 1120–1131);
* Theorem 19 (`\label{theo_bin_trigo-hyp}`, lines 1133–1138): negative-parameter bridges
  `sin_{s,t}(x ⊕_{-u,-v} y) = sinh_{s,t}(x ⊕_{u,v} y)` and
  `cos_{s,t}(x ⊕_{-u,-v} y) = cosh_{s,t}(x ⊖_{u,v} y)`;
* Theorem 20 (`\label{theo_add_hyp}`, lines 1140–1151): addition and subtraction formulas for
  `sinh_{s,t}` and `cosh_{s,t}`;
* Theorem 21 (lines 1153–1165): addition and subtraction formulas for `tanh_{s,t}`, accompanied
  by intended-domain non-vacuity witnesses on non-degenerate Fibonacci parameters `(s, t) = (1, 1)`.

## Main declarations

* `Papers.arxiv_2601_15272.lucasSinh`, `Papers.arxiv_2601_15272.lucasCosh`,
  `Papers.arxiv_2601_15272.lucasTanh`, `Papers.arxiv_2601_15272.lucasCoth`,
  `Papers.arxiv_2601_15272.lucasSech`, `Papers.arxiv_2601_15272.lucasCsch`
* `Papers.arxiv_2601_15272.lucasSin_I_mul`, `Papers.arxiv_2601_15272.lucasSin_neg_param`,
  `Papers.arxiv_2601_15272.lucasCos_I_mul`, `Papers.arxiv_2601_15272.lucasCos_neg_param`,
  `Papers.arxiv_2601_15272.lucasTan_I_mul`, `Papers.arxiv_2601_15272.lucasTan_neg_param`
* `Papers.arxiv_2601_15272.lucasSinhBinomAdd`, `Papers.arxiv_2601_15272.lucasCoshBinomAdd`,
  `Papers.arxiv_2601_15272.lucasTanhBinomAdd`, `Papers.arxiv_2601_15272.lucasSinhBinomSub`,
  `Papers.arxiv_2601_15272.lucasCoshBinomSub`, `Papers.arxiv_2601_15272.lucasTanhBinomSub`
* `Papers.arxiv_2601_15272.lucasSinBinomAdd_neg_params_eq_sinh`,
  `Papers.arxiv_2601_15272.lucasCosBinomAdd_neg_params_eq_coshSub`
* `Papers.arxiv_2601_15272.lucasSinhBinomAdd_eq`,
  `Papers.arxiv_2601_15272.lucasSinhBinomSub_eq`,
  `Papers.arxiv_2601_15272.lucasCoshBinomAdd_eq`,
  `Papers.arxiv_2601_15272.lucasCoshBinomSub_eq`
* `Papers.arxiv_2601_15272.lucasTanhBinomAdd_eq`,
  `Papers.arxiv_2601_15272.lucasTanhBinomSub_eq`

## Source correspondence

* `main.tex` (Section 6, lines 1089–1166):
  * Definition of hyperbolic-Lucas functions (lines 1091–1110): `lucasSinh`, `lucasCosh`,
    `lucasTanh`, `lucasCoth`, `lucasSech`, `lucasCsch`
  * Theorem 18 (`\label{theo_trigo-hyp}`, lines 1112–1118): `lucasSin_I_mul`,
    `lucasSin_neg_param`, `lucasCos_I_mul`, `lucasCos_neg_param`, `lucasTan_I_mul`,
    `lucasTan_neg_param`
  * Definition of `(u, v)`-binomial hyperbolic-Lucas functions (lines 1120–1131):
    `lucasSinhBinomAdd`, `lucasCoshBinomAdd`, `lucasTanhBinomAdd`, `lucasCothBinomAdd`,
    `lucasSechBinomAdd`, `lucasCschBinomAdd`, `lucasSinhBinomSub`, `lucasCoshBinomSub`,
    `lucasTanhBinomSub`, `lucasCothBinomSub`, `lucasSechBinomSub`, `lucasCschBinomSub`
  * Theorem 19 (`\label{theo_bin_trigo-hyp}`, lines 1133–1138):
    `lucasSinBinomAdd_neg_params_eq_sinh`, `lucasCosBinomAdd_neg_params_eq_coshSub`,
    `lucasCosBinomSub_neg_params_eq_coshAdd`, `lucasSinBinomSub_neg_params_eq_sinhSub`
  * Theorem 20 (`\label{theo_add_hyp}`, lines 1140–1151): `lucasSinhBinomAdd_eq`,
    `lucasSinhBinomSub_eq`, `lucasCoshBinomAdd_eq`, `lucasCoshBinomSub_eq`
  * Theorem 21 (lines 1153–1165): `lucasTanhBinomAdd_eq`, `lucasTanhBinomSub_eq`

## Formalization Notes

* Section 6 Definition (line 1108) prints `\sinh_{s,t}(z, u) / \cosh_{s,t}(z, u)` and
  `\cosh_{s,t}(z, u) / \sinh_{s,t}(z, u)` for `\sech_{s,t}(z, u)` and `\csch_{s,t}(z, u)`,
  duplicating the `\tanh_{s,t}` and `\coth_{s,t}` quotients from line 1107; `lucasSech` and
  `lucasCsch` formalize the reciprocal definitions `1 / lucasCosh s t u z` and
  `1 / lucasSinh s t u z`, matching `\sech_{s,t}(x \oplus_{u,v} y) =`
  `1 / \cosh_{s,t}(x \oplus_{u,v} y)` and `\csch_{s,t}(x \oplus_{u,v} y) =`
  `1 / \sinh_{s,t}(x \oplus_{u,v} y)` in line 1129. See `README.md#formalization-notes` and
  `Errata.lean`.
-/

public section

namespace Papers.arxiv_2601_15272

open LinearRecurrence

/-! ### 1. Definitions, Series Representations & Parity of Hyperbolic-Lucas Functions -/

section HyperbolicDefs

/-- The Lucas-Pantograph hyperbolic sine function `sinh_{s,t}(z, u)`, equal to `z` when `u = 0`
and `∑' n : ℕ, u ^ ((2n+1).choose 2) * (z ^ (2n+1) / {2n+1}_{s,t}!)` when `u ≠ 0`. -/
noncomputable def lucasSinh (s t u z : ℂ) : ℂ :=
  if u = 0 then z
  else ∑' n : ℕ, u ^ ((2 * n + 1).choose 2) *
    (z ^ (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1))

/-- The Lucas-Pantograph hyperbolic cosine function `cosh_{s,t}(z, u)`, equal to `1` when `u = 0`
and `∑' n : ℕ, u ^ ((2n).choose 2) * (z ^ (2n) / {2n}_{s,t}!)` when `u ≠ 0`. -/
noncomputable def lucasCosh (s t u z : ℂ) : ℂ :=
  if u = 0 then 1
  else ∑' n : ℕ, u ^ ((2 * n).choose 2) *
    (z ^ (2 * n) / lucasFactorial s (-t) (2 * n))

/-- The Lucas-Pantograph hyperbolic tangent function `tanh_{s,t}(z, u)`. -/
noncomputable def lucasTanh (s t u z : ℂ) : ℂ :=
  lucasSinh s t u z / lucasCosh s t u z

/-- The Lucas-Pantograph hyperbolic cotangent function `coth_{s,t}(z, u)`. -/
noncomputable def lucasCoth (s t u z : ℂ) : ℂ :=
  lucasCosh s t u z / lucasSinh s t u z

/-- The Lucas-Pantograph hyperbolic secant function `sech_{s,t}(z, u) = 1 / cosh_{s,t}(z, u)`. -/
noncomputable def lucasSech (s t u z : ℂ) : ℂ :=
  1 / lucasCosh s t u z

/-- The Lucas-Pantograph hyperbolic cosecant function `csch_{s,t}(z, u) = 1 / sinh_{s,t}(z, u)`. -/
noncomputable def lucasCsch (s t u z : ℂ) : ℂ :=
  1 / lucasSinh s t u z

/-- Piecewise definitional formula for `lucasSinh`. -/
theorem lucasSinh_def (s t u z : ℂ) :
    lucasSinh s t u z =
      if u = 0 then z
      else ∑' n : ℕ, u ^ ((2 * n + 1).choose 2) *
        (z ^ (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1)) := by
  unfold lucasSinh; rfl

/-- Piecewise definitional formula for `lucasCosh`. -/
theorem lucasCosh_def (s t u z : ℂ) :
    lucasCosh s t u z =
      if u = 0 then 1
      else ∑' n : ℕ, u ^ ((2 * n).choose 2) *
        (z ^ (2 * n) / lucasFactorial s (-t) (2 * n)) := by
  unfold lucasCosh; rfl

/-- Evaluation of `lucasSinh` at deformation parameter `u = 0`. -/
@[simp]
theorem lucasSinh_zero_param (s t z : ℂ) : lucasSinh s t 0 z = z := by
  simp [lucasSinh]

/-- Series representation of `lucasSinh s t u z` when `u ≠ 0`. -/
theorem lucasSinh_of_ne_zero (s t : ℂ) {u : ℂ} (hu : u ≠ 0) (z : ℂ) :
    lucasSinh s t u z =
      ∑' n : ℕ, u ^ ((2 * n + 1).choose 2) *
        (z ^ (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1)) := by
  simp [lucasSinh, hu]

/-- Unified series representation of `lucasSinh s t u z` valid for all `u : ℂ`. -/
theorem lucasSinh_eq_tsum (s t u z : ℂ) :
    lucasSinh s t u z =
      ∑' n : ℕ, u ^ ((2 * n + 1).choose 2) *
        (z ^ (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1)) := by
  by_cases hu : u = 0
  · subst hu
    rw [lucasSinh_zero_param, tsum_eq_single 0]
    · simp [lucasFactorial_one]
    · intro n hn
      have hc : 1 ≤ (2 * n + 1).choose 2 := by
        rw [choose_two_odd]
        exact Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hn)
      rw [zero_pow (by omega : (2 * n + 1).choose 2 ≠ 0), zero_mul]
  · exact lucasSinh_of_ne_zero s t hu z

/-- Evaluation of `lucasSinh s t u z` at `z = 0`. -/
@[simp]
theorem lucasSinh_zero (s t u : ℂ) : lucasSinh s t u 0 = 0 := by
  rw [lucasSinh_eq_tsum]
  have h0 :
      (fun n : ℕ ↦ u ^ ((2 * n + 1).choose 2) *
        ((0 : ℂ) ^ (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1))) = fun _ ↦ 0 := by
    funext n
    simp
  rw [h0, tsum_zero]

/-- Evaluation of `lucasCosh` at deformation parameter `u = 0`. -/
@[simp]
theorem lucasCosh_zero_param (s t z : ℂ) : lucasCosh s t 0 z = 1 := by
  simp [lucasCosh]

/-- Series representation of `lucasCosh s t u z` when `u ≠ 0`. -/
theorem lucasCosh_of_ne_zero (s t : ℂ) {u : ℂ} (hu : u ≠ 0) (z : ℂ) :
    lucasCosh s t u z =
      ∑' n : ℕ, u ^ ((2 * n).choose 2) *
        (z ^ (2 * n) / lucasFactorial s (-t) (2 * n)) := by
  simp [lucasCosh, hu]

/-- Unified series representation of `lucasCosh s t u z` valid for all `u : ℂ`. -/
theorem lucasCosh_eq_tsum (s t u z : ℂ) :
    lucasCosh s t u z =
      ∑' n : ℕ, u ^ ((2 * n).choose 2) *
        (z ^ (2 * n) / lucasFactorial s (-t) (2 * n)) := by
  by_cases hu : u = 0
  · subst hu
    rw [lucasCosh_zero_param, tsum_eq_single 0]
    · simp
    · intro n hn
      have hc : 1 ≤ (2 * n).choose 2 := by
        rw [choose_two_even]
        exact Nat.mul_pos (Nat.pos_of_ne_zero hn) (by omega)
      rw [zero_pow (by omega : (2 * n).choose 2 ≠ 0), zero_mul]
  · exact lucasCosh_of_ne_zero s t hu z

/-- Evaluation of `lucasCosh s t u z` at `z = 0`. -/
@[simp]
theorem lucasCosh_zero (s t u : ℂ) : lucasCosh s t u 0 = 1 := by
  rw [lucasCosh_eq_tsum, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- Definitional quotient formula for `lucasTanh`. -/
theorem lucasTanh_def (s t u z : ℂ) :
    lucasTanh s t u z = lucasSinh s t u z / lucasCosh s t u z := by
  unfold lucasTanh; rfl

/-- Definitional quotient formula for `lucasCoth`. -/
theorem lucasCoth_def (s t u z : ℂ) :
    lucasCoth s t u z = lucasCosh s t u z / lucasSinh s t u z := by
  unfold lucasCoth; rfl

/-- Definitional reciprocal formula for `lucasSech`. -/
theorem lucasSech_def (s t u z : ℂ) :
    lucasSech s t u z = 1 / lucasCosh s t u z := by
  unfold lucasSech; rfl

/-- Definitional reciprocal formula for `lucasCsch`. -/
theorem lucasCsch_def (s t u z : ℂ) :
    lucasCsch s t u z = 1 / lucasSinh s t u z := by
  unfold lucasCsch; rfl

/-- Odd parity `sinh_{s,t}(-z, u) = -sinh_{s,t}(z, u)`. -/
theorem lucasSinh_neg (s t u z : ℂ) : lucasSinh s t u (-z) = -lucasSinh s t u z := by
  rw [lucasSinh_eq_tsum, lucasSinh_eq_tsum, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  have hneg2n : (-z) ^ (2 * n) = z ^ (2 * n) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [pow_succ, hneg2n]
  ring

/-- Even parity `cosh_{s,t}(-z, u) = cosh_{s,t}(z, u)`. -/
theorem lucasCosh_neg (s t u z : ℂ) : lucasCosh s t u (-z) = lucasCosh s t u z := by
  rw [lucasCosh_eq_tsum, lucasCosh_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  have hneg2n : (-z) ^ (2 * n) = z ^ (2 * n) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [hneg2n]

/-- Odd parity `tanh_{s,t}(-z, u) = -tanh_{s,t}(z, u)`. -/
theorem lucasTanh_neg (s t u z : ℂ) : lucasTanh s t u (-z) = -lucasTanh s t u z := by
  rw [lucasTanh_def, lucasTanh_def, lucasSinh_neg, lucasCosh_neg, neg_div]

/-- Odd parity `coth_{s,t}(-z, u) = -coth_{s,t}(z, u)`. -/
theorem lucasCoth_neg (s t u z : ℂ) : lucasCoth s t u (-z) = -lucasCoth s t u z := by
  rw [lucasCoth_def, lucasCoth_def, lucasCosh_neg, lucasSinh_neg, div_neg]

/-- Even parity `sech_{s,t}(-z, u) = sech_{s,t}(z, u)`. -/
theorem lucasSech_neg (s t u z : ℂ) : lucasSech s t u (-z) = lucasSech s t u z := by
  rw [lucasSech_def, lucasSech_def, lucasCosh_neg]

/-- Odd parity `csch_{s,t}(-z, u) = -csch_{s,t}(z, u)`. -/
theorem lucasCsch_neg (s t u z : ℂ) : lucasCsch s t u (-z) = -lucasCsch s t u z := by
  rw [lucasCsch_def, lucasCsch_def, lucasSinh_neg, div_neg]

end HyperbolicDefs

/-! ### 2. Trigonometric-Hyperbolic Bridges (Theorem 18) -/

section TrigHypBridges

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow]

/-- Imaginary-argument bridge `sin_{s,t}(I * x, u) = I * sinh_{s,t}(x, u)`. -/
theorem lucasSin_I_mul (s t u x : ℂ) :
    lucasSin s t u (Complex.I * x) = Complex.I * lucasSinh s t u x := by
  rw [lucasSin_eq_tsum, lucasSinh_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hI : (Complex.I * x) ^ (2 * n + 1) = (-1 : ℂ) ^ n * Complex.I * x ^ (2 * n + 1) := by
    rw [mul_pow, pow_succ, pow_mul, Complex.I_sq]
  calc
    (-1 : ℂ) ^ n * u ^ ((2 * n + 1).choose 2) *
        ((Complex.I * x) ^ (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1))
      = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (Complex.I * (u ^ ((2 * n + 1).choose 2) *
          (x ^ (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1)))) := by
        rw [hI]
        ring
    _ = Complex.I * (u ^ ((2 * n + 1).choose 2) *
          (x ^ (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1))) := by
        rw [neg_one_pow_mul_self, one_mul]

/-- Negative-parameter bridge `sin_{s,t}(x, -u) = sinh_{s,t}(x, u)`. -/
theorem lucasSin_neg_param (s t u x : ℂ) :
    lucasSin s t (-u) x = lucasSinh s t u x := by
  rw [lucasSin_eq_tsum, lucasSinh_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  have hu : (-u) ^ ((2 * n + 1).choose 2) = (-1 : ℂ) ^ n * u ^ ((2 * n + 1).choose 2) := by
    rw [neg_eq_neg_one_mul, mul_pow, neg_one_pow_choose_two_odd]
  calc
    (-1 : ℂ) ^ n * (-u) ^ ((2 * n + 1).choose 2) *
        (x ^ (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1))
      = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (u ^ ((2 * n + 1).choose 2) *
          (x ^ (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1))) := by
        rw [hu]
        ring
    _ = u ^ ((2 * n + 1).choose 2) *
          (x ^ (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1)) := by
        rw [neg_one_pow_mul_self, one_mul]

/-- Imaginary-argument bridge `cos_{s,t}(I * x, u) = cosh_{s,t}(x, u)`. -/
theorem lucasCos_I_mul (s t u x : ℂ) :
    lucasCos s t u (Complex.I * x) = lucasCosh s t u x := by
  rw [lucasCos_eq_tsum, lucasCosh_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  have hI : (Complex.I * x) ^ (2 * n) = (-1 : ℂ) ^ n * x ^ (2 * n) := by
    rw [mul_pow, pow_mul, Complex.I_sq]
  calc
    (-1 : ℂ) ^ n * u ^ ((2 * n).choose 2) *
        ((Complex.I * x) ^ (2 * n) / lucasFactorial s (-t) (2 * n))
      = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (u ^ ((2 * n).choose 2) *
          (x ^ (2 * n) / lucasFactorial s (-t) (2 * n))) := by
        rw [hI]
        ring
    _ = u ^ ((2 * n).choose 2) * (x ^ (2 * n) / lucasFactorial s (-t) (2 * n)) := by
        rw [neg_one_pow_mul_self, one_mul]

/-- Negative-parameter bridge `cos_{s,t}(x, -u) = cosh_{s,t}(x, u)`. -/
theorem lucasCos_neg_param (s t u x : ℂ) :
    lucasCos s t (-u) x = lucasCosh s t u x := by
  rw [lucasCos_eq_tsum, lucasCosh_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  have hu : (-u) ^ ((2 * n).choose 2) = (-1 : ℂ) ^ n * u ^ ((2 * n).choose 2) := by
    rw [neg_eq_neg_one_mul, mul_pow, neg_one_pow_choose_two_even]
  calc
    (-1 : ℂ) ^ n * (-u) ^ ((2 * n).choose 2) *
        (x ^ (2 * n) / lucasFactorial s (-t) (2 * n))
      = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (u ^ ((2 * n).choose 2) *
          (x ^ (2 * n) / lucasFactorial s (-t) (2 * n))) := by
        rw [hu]
        ring
    _ = u ^ ((2 * n).choose 2) * (x ^ (2 * n) / lucasFactorial s (-t) (2 * n)) := by
        rw [neg_one_pow_mul_self, one_mul]

/-- Imaginary-argument bridge `tan_{s,t}(I * x, u) = I * tanh_{s,t}(x, u)`. -/
theorem lucasTan_I_mul (s t u x : ℂ) :
    lucasTan s t u (Complex.I * x) = Complex.I * lucasTanh s t u x := by
  rw [lucasTan_eq_div, lucasTanh_def, lucasSin_I_mul, lucasCos_I_mul, mul_div_assoc]

/-- Negative-parameter bridge `tan_{s,t}(x, -u) = tanh_{s,t}(x, u)`. -/
theorem lucasTan_neg_param (s t u x : ℂ) :
    lucasTan s t (-u) x = lucasTanh s t u x := by
  rw [lucasTan_eq_div, lucasTanh_def, lucasSin_neg_param, lucasCos_neg_param]

/-- Exponential decomposition `exp_{s,t}(z, u) = cosh_{s,t}(z, u) + sinh_{s,t}(z, u)` for
`‖u‖ < ‖φ‖`. -/
theorem lucasExp_eq_lucasCosh_add_lucasSinh {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (z : ℂ) :
    lucasExp s t u z = lucasCosh s t u z + lucasSinh s t u z := by
  have h := lucasExp_neg_param_of_norm_lt hsum hprod hφ hlt (u := -u) (by simpa using hu) z
  simpa [neg_neg, lucasCos_neg_param, lucasSin_neg_param] using h

/-- Exponential representation `sinh_{s,t}(x, u) = (exp_{s,t}(x, u) - exp_{s,t}(-x, u)) / 2`
for `‖u‖ < ‖φ‖`. -/
theorem lucasSinh_eq_sub_lucasExp {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (x : ℂ) :
    lucasSinh s t u x = (lucasExp s t u x - lucasExp s t u (-x)) / 2 := by
  rw [← lucasSin_neg_param,
    lucasSin_eq_sub_lucasExp_neg_param hsum hprod hφ hlt (by simpa using hu) x, neg_neg]

/-- Exponential representation `cosh_{s,t}(x, u) = (exp_{s,t}(x, u) + exp_{s,t}(-x, u)) / 2`
for `‖u‖ < ‖φ‖`. -/
theorem lucasCosh_eq_add_lucasExp {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (x : ℂ) :
    lucasCosh s t u x = (lucasExp s t u x + lucasExp s t u (-x)) / 2 := by
  rw [← lucasCos_neg_param,
    lucasCos_eq_add_lucasExp_neg_param hsum hprod hφ hlt (by simpa using hu) x, neg_neg]

end TrigHypBridges

/-! ### 3. `(u, v)`-Binomial Hyperbolic Functions & Theorem 19 -/

section BinomialHyperbolic

/-- `(u, v)`-binomial hyperbolic sine-Lucas function `sinh_{s,t}(x ⊕_{u,v} y)`. -/
noncomputable def lucasSinhBinomAdd (s t u v x y : ℂ) : ℂ :=
  ∑' n : ℕ, lucasBinomAdd s t u v x y (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1)

/-- `(u, v)`-binomial hyperbolic cosine-Lucas function `cosh_{s,t}(x ⊕_{u,v} y)`. -/
noncomputable def lucasCoshBinomAdd (s t u v x y : ℂ) : ℂ :=
  ∑' n : ℕ, lucasBinomAdd s t u v x y (2 * n) / lucasFactorial s (-t) (2 * n)

/-- `(u, v)`-binomial hyperbolic tangent-Lucas function `tanh_{s,t}(x ⊕_{u,v} y)`. -/
noncomputable def lucasTanhBinomAdd (s t u v x y : ℂ) : ℂ :=
  lucasSinhBinomAdd s t u v x y / lucasCoshBinomAdd s t u v x y

/-- `(u, v)`-binomial hyperbolic cotangent-Lucas function `coth_{s,t}(x ⊕_{u,v} y)`. -/
noncomputable def lucasCothBinomAdd (s t u v x y : ℂ) : ℂ :=
  lucasCoshBinomAdd s t u v x y / lucasSinhBinomAdd s t u v x y

/-- `(u, v)`-binomial hyperbolic secant-Lucas function `sech_{s,t}(x ⊕_{u,v} y)`. -/
noncomputable def lucasSechBinomAdd (s t u v x y : ℂ) : ℂ :=
  1 / lucasCoshBinomAdd s t u v x y

/-- `(u, v)`-binomial hyperbolic cosecant-Lucas function `csch_{s,t}(x ⊕_{u,v} y)`. -/
noncomputable def lucasCschBinomAdd (s t u v x y : ℂ) : ℂ :=
  1 / lucasSinhBinomAdd s t u v x y

/-- `(u, v)`-binomial difference hyperbolic sine-Lucas function `sinh_{s,t}(x ⊖_{u,v} y)`. -/
noncomputable def lucasSinhBinomSub (s t u v x y : ℂ) : ℂ :=
  lucasSinhBinomAdd s t u v x (-y)

/-- `(u, v)`-binomial difference hyperbolic cosine-Lucas function `cosh_{s,t}(x ⊖_{u,v} y)`. -/
noncomputable def lucasCoshBinomSub (s t u v x y : ℂ) : ℂ :=
  lucasCoshBinomAdd s t u v x (-y)

/-- `(u, v)`-binomial difference hyperbolic tangent-Lucas function `tanh_{s,t}(x ⊖_{u,v} y)`. -/
noncomputable def lucasTanhBinomSub (s t u v x y : ℂ) : ℂ :=
  lucasTanhBinomAdd s t u v x (-y)

/-- `(u, v)`-binomial difference hyperbolic cotangent-Lucas function `coth_{s,t}(x ⊖_{u,v} y)`. -/
noncomputable def lucasCothBinomSub (s t u v x y : ℂ) : ℂ :=
  lucasCothBinomAdd s t u v x (-y)

/-- `(u, v)`-binomial difference hyperbolic secant-Lucas function `sech_{s,t}(x ⊖_{u,v} y)`. -/
noncomputable def lucasSechBinomSub (s t u v x y : ℂ) : ℂ :=
  lucasSechBinomAdd s t u v x (-y)

/-- `(u, v)`-binomial difference hyperbolic cosecant-Lucas function `csch_{s,t}(x ⊖_{u,v} y)`. -/
noncomputable def lucasCschBinomSub (s t u v x y : ℂ) : ℂ :=
  lucasCschBinomAdd s t u v x (-y)

/-- Definitional series formula for `lucasSinhBinomAdd`. -/
theorem lucasSinhBinomAdd_def (s t u v x y : ℂ) :
    lucasSinhBinomAdd s t u v x y =
      ∑' n : ℕ, lucasBinomAdd s t u v x y (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1) := by
  unfold lucasSinhBinomAdd; rfl

/-- Definitional series formula for `lucasCoshBinomAdd`. -/
theorem lucasCoshBinomAdd_def (s t u v x y : ℂ) :
    lucasCoshBinomAdd s t u v x y =
      ∑' n : ℕ, lucasBinomAdd s t u v x y (2 * n) / lucasFactorial s (-t) (2 * n) := by
  unfold lucasCoshBinomAdd; rfl

/-- Definitional quotient formula for `lucasTanhBinomAdd`. -/
theorem lucasTanhBinomAdd_def (s t u v x y : ℂ) :
    lucasTanhBinomAdd s t u v x y =
      lucasSinhBinomAdd s t u v x y / lucasCoshBinomAdd s t u v x y := by
  unfold lucasTanhBinomAdd; rfl

/-- Definitional quotient formula for `lucasCothBinomAdd`. -/
theorem lucasCothBinomAdd_def (s t u v x y : ℂ) :
    lucasCothBinomAdd s t u v x y =
      lucasCoshBinomAdd s t u v x y / lucasSinhBinomAdd s t u v x y := by
  unfold lucasCothBinomAdd; rfl

/-- Definitional reciprocal formula for `lucasSechBinomAdd`. -/
theorem lucasSechBinomAdd_def (s t u v x y : ℂ) :
    lucasSechBinomAdd s t u v x y = 1 / lucasCoshBinomAdd s t u v x y := by
  unfold lucasSechBinomAdd; rfl

/-- Definitional reciprocal formula for `lucasCschBinomAdd`. -/
theorem lucasCschBinomAdd_def (s t u v x y : ℂ) :
    lucasCschBinomAdd s t u v x y = 1 / lucasSinhBinomAdd s t u v x y := by
  unfold lucasCschBinomAdd; rfl

/-- Definitional formula for `lucasSinhBinomSub`. -/
theorem lucasSinhBinomSub_def (s t u v x y : ℂ) :
    lucasSinhBinomSub s t u v x y = lucasSinhBinomAdd s t u v x (-y) := by
  unfold lucasSinhBinomSub; rfl

/-- Definitional formula for `lucasCoshBinomSub`. -/
theorem lucasCoshBinomSub_def (s t u v x y : ℂ) :
    lucasCoshBinomSub s t u v x y = lucasCoshBinomAdd s t u v x (-y) := by
  unfold lucasCoshBinomSub; rfl

/-- Definitional formula for `lucasTanhBinomSub`. -/
theorem lucasTanhBinomSub_def (s t u v x y : ℂ) :
    lucasTanhBinomSub s t u v x y = lucasTanhBinomAdd s t u v x (-y) := by
  unfold lucasTanhBinomSub; rfl

/-- Definitional formula for `lucasCothBinomSub`. -/
theorem lucasCothBinomSub_def (s t u v x y : ℂ) :
    lucasCothBinomSub s t u v x y = lucasCothBinomAdd s t u v x (-y) := by
  unfold lucasCothBinomSub; rfl

/-- Definitional formula for `lucasSechBinomSub`. -/
theorem lucasSechBinomSub_def (s t u v x y : ℂ) :
    lucasSechBinomSub s t u v x y = lucasSechBinomAdd s t u v x (-y) := by
  unfold lucasSechBinomSub; rfl

/-- Definitional formula for `lucasCschBinomSub`. -/
theorem lucasCschBinomSub_def (s t u v x y : ℂ) :
    lucasCschBinomSub s t u v x y = lucasCschBinomAdd s t u v x (-y) := by
  unfold lucasCschBinomSub; rfl

/-- Negative-parameter binomial bridge `sin_{s,t}(x ⊕_{-u,-v} y) = sinh_{s,t}(x ⊕_{u,v} y)`. -/
theorem lucasSinBinomAdd_neg_params_eq_sinh (s t u v x y : ℂ) :
    lucasSinBinomAdd s t (-u) (-v) x y = lucasSinhBinomAdd s t u v x y := by
  rw [lucasSinBinomAdd_def, lucasSinhBinomAdd_def]
  refine tsum_congr fun n ↦ ?_
  rw [lucasBinomAdd_neg_odd]
  calc
    (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * lucasBinomAdd s t u v x y (2 * n + 1) /
        lucasFactorial s (-t) (2 * n + 1))
      = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
          (lucasBinomAdd s t u v x y (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1)) := by ring
    _ = lucasBinomAdd s t u v x y (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1) := by
        rw [neg_one_pow_mul_self, one_mul]

/-- Negative-parameter binomial difference bridge
`sin_{s,t}(x ⊖_{-u,-v} y) = sinh_{s,t}(x ⊖_{u,v} y)`. -/
theorem lucasSinBinomSub_neg_params_eq_sinhSub (s t u v x y : ℂ) :
    lucasSinBinomSub s t (-u) (-v) x y = lucasSinhBinomSub s t u v x y := by
  rw [lucasSinBinomSub_def, lucasSinBinomAdd_neg_params_eq_sinh, lucasSinhBinomSub_def]

/-- Negative-parameter binomial bridge `cos_{s,t}(x ⊕_{-u,-v} y) = cosh_{s,t}(x ⊖_{u,v} y)`. -/
theorem lucasCosBinomAdd_neg_params_eq_coshSub (s t u v x y : ℂ) :
    lucasCosBinomAdd s t (-u) (-v) x y = lucasCoshBinomSub s t u v x y := by
  rw [lucasCosBinomAdd_def, lucasCoshBinomSub_def, lucasCoshBinomAdd_def]
  refine tsum_congr fun n ↦ ?_
  rw [lucasBinomAdd_neg_even, lucasBinomSub_def]
  calc
    (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * lucasBinomAdd s t u v x (-y) (2 * n) /
        lucasFactorial s (-t) (2 * n))
      = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
          (lucasBinomAdd s t u v x (-y) (2 * n) / lucasFactorial s (-t) (2 * n)) := by ring
    _ = lucasBinomAdd s t u v x (-y) (2 * n) / lucasFactorial s (-t) (2 * n) := by
        rw [neg_one_pow_mul_self, one_mul]

/-- Symmetric negative-parameter binomial bridge
`cos_{s,t}(x ⊖_{-u,-v} y) = cosh_{s,t}(x ⊕_{u,v} y)`. -/
theorem lucasCosBinomSub_neg_params_eq_coshAdd (s t u v x y : ℂ) :
    lucasCosBinomSub s t (-u) (-v) x y = lucasCoshBinomAdd s t u v x y := by
  rw [lucasCosBinomSub_def, lucasCosBinomAdd_neg_params_eq_coshSub,
    lucasCoshBinomSub_def, neg_neg]

end BinomialHyperbolic

/-! ### 4. Addition & Subtraction Identities for Hyperbolic-Lucas Functions (Theorems 20–21) -/

section HyperbolicAddition

/-- Addition formula for `sinh_{s,t}`: `sinh_{s,t}(x ⊕_{u,v} y) =`
`sinh_{s,t}(x, u) * cosh_{s,t}(y, v) + cosh_{s,t}(x, u) * sinh_{s,t}(y, v)`
when `φ + ϕ = s`, `φ * ϕ = -t`, `φ ≠ 0`, `‖ϕ‖ < ‖φ‖`, `‖u‖ < ‖φ‖`, and `‖v‖ < ‖φ‖`. -/
theorem lucasSinhBinomAdd_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖) (x y : ℂ) :
    lucasSinhBinomAdd s t u v x y =
      lucasSinh s t u x * lucasCosh s t v y + lucasCosh s t u x * lucasSinh s t v y := by
  rw [← lucasSinBinomAdd_neg_params_eq_sinh,
    lucasSinBinomAdd_eq hsum hprod hφ hlt (by simpa using hu) (by simpa using hv),
    lucasSin_neg_param, lucasCos_neg_param, lucasCos_neg_param, lucasSin_neg_param]

/-- Subtraction formula for `sinh_{s,t}`: `sinh_{s,t}(x ⊖_{u,v} y) =`
`sinh_{s,t}(x, u) * cosh_{s,t}(y, v) - cosh_{s,t}(x, u) * sinh_{s,t}(y, v)`
when `φ + ϕ = s`, `φ * ϕ = -t`, `φ ≠ 0`, `‖ϕ‖ < ‖φ‖`, `‖u‖ < ‖φ‖`, and `‖v‖ < ‖φ‖`. -/
theorem lucasSinhBinomSub_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖) (x y : ℂ) :
    lucasSinhBinomSub s t u v x y =
      lucasSinh s t u x * lucasCosh s t v y - lucasCosh s t u x * lucasSinh s t v y := by
  rw [← lucasSinBinomSub_neg_params_eq_sinhSub,
    lucasSinBinomSub_eq hsum hprod hφ hlt (by simpa using hu) (by simpa using hv),
    lucasSin_neg_param, lucasCos_neg_param, lucasCos_neg_param, lucasSin_neg_param]

/-- Addition formula for `cosh_{s,t}`: `cosh_{s,t}(x ⊕_{u,v} y) =`
`cosh_{s,t}(x, u) * cosh_{s,t}(y, v) + sinh_{s,t}(x, u) * sinh_{s,t}(y, v)`
when `φ + ϕ = s`, `φ * ϕ = -t`, `φ ≠ 0`, `‖ϕ‖ < ‖φ‖`, `‖u‖ < ‖φ‖`, and `‖v‖ < ‖φ‖`. -/
theorem lucasCoshBinomAdd_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖) (x y : ℂ) :
    lucasCoshBinomAdd s t u v x y =
      lucasCosh s t u x * lucasCosh s t v y + lucasSinh s t u x * lucasSinh s t v y := by
  rw [← lucasCosBinomSub_neg_params_eq_coshAdd,
    lucasCosBinomSub_eq hsum hprod hφ hlt (by simpa using hu) (by simpa using hv),
    lucasCos_neg_param, lucasCos_neg_param, lucasSin_neg_param, lucasSin_neg_param]

/-- Subtraction formula for `cosh_{s,t}`: `cosh_{s,t}(x ⊖_{u,v} y) =`
`cosh_{s,t}(x, u) * cosh_{s,t}(y, v) - sinh_{s,t}(x, u) * sinh_{s,t}(y, v)`
when `φ + ϕ = s`, `φ * ϕ = -t`, `φ ≠ 0`, `‖ϕ‖ < ‖φ‖`, `‖u‖ < ‖φ‖`, and `‖v‖ < ‖φ‖`. -/
theorem lucasCoshBinomSub_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖) (x y : ℂ) :
    lucasCoshBinomSub s t u v x y =
      lucasCosh s t u x * lucasCosh s t v y - lucasSinh s t u x * lucasSinh s t v y := by
  rw [← lucasCosBinomAdd_neg_params_eq_coshSub,
    lucasCosBinomAdd_eq hsum hprod hφ hlt (by simpa using hu) (by simpa using hv),
    lucasCos_neg_param, lucasCos_neg_param, lucasSin_neg_param, lucasSin_neg_param]

/-- Addition formula for `tanh_{s,t}`: `tanh_{s,t}(x ⊕_{u,v} y) =`
`(tanh_{s,t}(x, u) + tanh_{s,t}(y, v)) / (1 + tanh_{s,t}(x, u) * tanh_{s,t}(y, v))`
under nonvanishing of `cosh_{s,t}(x, u)`, `cosh_{s,t}(y, v)`, and the denominator. -/
theorem lucasTanhBinomAdd_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖) {x y : ℂ}
    (hcx : lucasCosh s t u x ≠ 0) (hcy : lucasCosh s t v y ≠ 0)
    (hden : 1 + lucasTanh s t u x * lucasTanh s t v y ≠ 0) :
    lucasTanhBinomAdd s t u v x y =
      (lucasTanh s t u x + lucasTanh s t v y) /
        (1 + lucasTanh s t u x * lucasTanh s t v y) := by
  rw [lucasTanhBinomAdd_def, lucasSinhBinomAdd_eq hsum hprod hφ hlt hu hv,
    lucasCoshBinomAdd_eq hsum hprod hφ hlt hu hv, lucasTanh_def, lucasTanh_def]
  rw [lucasTanh_def, lucasTanh_def] at hden
  have hden' :
      lucasCosh s t u x * lucasCosh s t v y + lucasSinh s t u x * lucasSinh s t v y ≠ 0 := by
    intro hz
    apply hden
    field_simp [hcx, hcy]
    simp [hz]
  field_simp [hcx, hcy, hden, hden']

/-- Subtraction formula for `tanh_{s,t}`: `tanh_{s,t}(x ⊖_{u,v} y) =`
`(tanh_{s,t}(x, u) - tanh_{s,t}(y, v)) / (1 - tanh_{s,t}(x, u) * tanh_{s,t}(y, v))`
under nonvanishing of `cosh_{s,t}(x, u)`, `cosh_{s,t}(y, v)`, and the denominator. -/
theorem lucasTanhBinomSub_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖) {x y : ℂ}
    (hcx : lucasCosh s t u x ≠ 0) (hcy : lucasCosh s t v y ≠ 0)
    (hden : 1 - lucasTanh s t u x * lucasTanh s t v y ≠ 0) :
    lucasTanhBinomSub s t u v x y =
      (lucasTanh s t u x - lucasTanh s t v y) /
        (1 - lucasTanh s t u x * lucasTanh s t v y) := by
  rw [lucasTanhBinomSub_def, lucasTanhBinomAdd_eq hsum hprod hφ hlt hu hv hcx
    (by rwa [lucasCosh_neg]) (by rwa [lucasTanh_neg, mul_neg, ← sub_eq_add_neg]),
    lucasTanh_neg]
  ring

end HyperbolicAddition

/-! ### 5. Intended-Domain Non-Vacuity Witnesses on Fibonacci Parameters -/

section NonVacuity

private lemma lucasFactorial_ofReal_pos {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (n : ℕ) :
    0 < lucasFactorial s (-t) n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [lucasFactorial_succ]
    exact mul_pos ih (lucasU_pos_of_pos_of_nonpos hs (neg_nonpos.mpr ht) (Nat.succ_pos m))

private lemma fib_roots_norm_lt :
    ‖lucasRootMinus 1 1‖ < ‖lucasRootPlus 1 1‖ ∧ (1 : ℝ) < ‖lucasRootPlus 1 1‖ := by
  have hΔ : (0 : ℝ) ≤ (1 : ℝ) ^ 2 + 4 * 1 := by norm_num
  have hp := lucasRootPlus_ofReal (s := 1) (t := 1) hΔ
  have hm := lucasRootMinus_ofReal (s := 1) (t := 1) hΔ
  simp only [Complex.ofReal_one] at hp hm
  rw [hp, hm, Complex.norm_real, Complex.norm_real, horadamRootPlus_def, horadamRootMinus_def,
    show (1 : ℝ) ^ 2 + 4 * 1 = 5 by norm_num]
  have hs5_gt : (2 : ℝ) < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs5_lt : Real.sqrt 5 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < (1 + Real.sqrt 5) / 2 := by linarith
  have hneg : (1 - Real.sqrt 5) / 2 < 0 := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_of_neg hneg]
  constructor <;> linarith

private lemma lucasCosh_fib_real_pos {u x : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hx : 0 ≤ x) :
    ∃ r : ℝ, 1 ≤ r ∧ lucasCosh 1 1 (u : ℂ) (x : ℂ) = r := by
  let g : ℕ → ℝ := fun n ↦
    u ^ ((2 * n).choose 2) * (x ^ (2 * n) / lucasFactorial 1 (-1) (2 * n))
  have hcast : ∀ n : ℕ,
      (u : ℂ) ^ ((2 * n).choose 2) *
        ((x : ℂ) ^ (2 * n) / lucasFactorial (1 : ℂ) (-(1 : ℂ)) (2 * n)) = ((g n : ℝ) : ℂ) := by
    intro n
    have hfac : lucasFactorial (1 : ℂ) (-(1 : ℂ)) (2 * n) =
        ((lucasFactorial (1 : ℝ) (-1) (2 * n) : ℝ) : ℂ) := by
      simpa using (map_lucasFactorial Complex.ofRealHom (1 : ℝ) (-1 : ℝ) (2 * n)).symm
    dsimp only [g]
    rw [hfac]
    push_cast
    rfl
  have hlt := fib_roots_norm_lt
  have hu_lt : ‖(u : ℂ)‖ < ‖lucasRootPlus 1 1‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
    linarith [hlt.2, hu1]
  have hsumm_c : Summable fun n : ℕ ↦ ‖((g n : ℝ) : ℂ)‖ := by
    have hs := (summable_norm_lucasExp_entire (z := (x : ℂ))
      (lucasRootPlus_add_lucasRootMinus 1 1) (lucasRootPlus_mul_lucasRootMinus 1 1)
      (lucasRootPlus_ne_zero one_ne_zero) hlt.1 hu_lt).comp_injective
        (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0))
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs
    dsimp only [Function.comp_apply]
    rw [hcast n]
  have hsumm_r : Summable g := by
    refine Summable.of_norm ?_
    simpa [Complex.norm_real] using hsumm_c
  have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := fun n ↦
    mul_nonneg (pow_nonneg hu0 _)
      (div_nonneg (pow_nonneg hx _) (lucasFactorial_ofReal_pos one_pos zero_le_one _).le)
  refine ⟨∑' n : ℕ, g n, ?_, ?_⟩
  · have hg0 : g 0 = 1 := by simp [g]
    rw [← hg0]
    exact hsumm_r.le_tsum 0 fun k _ ↦ hg_nonneg k
  · rw [lucasCosh_eq_tsum]
    simp_rw [hcast]
    exact (Complex.ofReal_tsum g).symm

private lemma lucasSinh_fib_real_nonneg {u x : ℝ} (hu0 : 0 ≤ u) (hx : 0 ≤ x) :
    ∃ r : ℝ, 0 ≤ r ∧ lucasSinh 1 1 (u : ℂ) (x : ℂ) = r := by
  let g : ℕ → ℝ := fun n ↦
    u ^ ((2 * n + 1).choose 2) * (x ^ (2 * n + 1) / lucasFactorial 1 (-1) (2 * n + 1))
  have hcast : ∀ n : ℕ,
      (u : ℂ) ^ ((2 * n + 1).choose 2) *
        ((x : ℂ) ^ (2 * n + 1) / lucasFactorial (1 : ℂ) (-(1 : ℂ)) (2 * n + 1)) =
          ((g n : ℝ) : ℂ) := by
    intro n
    have hfac : lucasFactorial (1 : ℂ) (-(1 : ℂ)) (2 * n + 1) =
        ((lucasFactorial (1 : ℝ) (-1) (2 * n + 1) : ℝ) : ℂ) := by
      simpa using (map_lucasFactorial Complex.ofRealHom (1 : ℝ) (-1 : ℝ) (2 * n + 1)).symm
    dsimp only [g]
    rw [hfac]
    push_cast
    rfl
  have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := fun n ↦
    mul_nonneg (pow_nonneg hu0 _)
      (div_nonneg (pow_nonneg hx _) (lucasFactorial_ofReal_pos one_pos zero_le_one _).le)
  refine ⟨∑' n : ℕ, g n, tsum_nonneg hg_nonneg, ?_⟩
  rw [lucasSinh_eq_tsum]
  simp_rw [hcast]
  exact (Complex.ofReal_tsum g).symm

/-- Intended-domain non-vacuity witness: on Fibonacci parameters `(s, t) = (1, 1)` with distinct
nonzero deformation parameters `(u, v) = (1, 1 / 2)` and nonzero arguments `(x, y) = (1, 2)`
(and `(1, -2)`), all hypotheses of the hyperbolic sine, cosine, and tangent addition and
subtraction identities hold simultaneously. -/
example :
    lucasSinhBinomAdd 1 1 1 (1 / 2) 1 2 =
        lucasSinh 1 1 1 1 * lucasCosh 1 1 (1 / 2) 2 +
          lucasCosh 1 1 1 1 * lucasSinh 1 1 (1 / 2) 2 ∧
      lucasTanhBinomAdd 1 1 1 (1 / 2) 1 2 =
        (lucasTanh 1 1 1 1 + lucasTanh 1 1 (1 / 2) 2) /
          (1 + lucasTanh 1 1 1 1 * lucasTanh 1 1 (1 / 2) 2) ∧
      lucasTanhBinomSub 1 1 1 (1 / 2) 1 (-2) =
        (lucasTanh 1 1 1 1 - lucasTanh 1 1 (1 / 2) (-2)) /
          (1 - lucasTanh 1 1 1 1 * lucasTanh 1 1 (1 / 2) (-2)) := by
  have hsum := lucasRootPlus_add_lucasRootMinus 1 1
  have hprod := lucasRootPlus_mul_lucasRootMinus 1 1
  have hφ : lucasRootPlus 1 1 ≠ 0 := lucasRootPlus_ne_zero one_ne_zero
  have hlt := fib_roots_norm_lt
  have hu : ‖(1 : ℂ)‖ < ‖lucasRootPlus 1 1‖ := by simpa using hlt.2
  have hv : ‖(1 / 2 : ℂ)‖ < ‖lucasRootPlus 1 1‖ := by
    have hv_norm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    linarith [hlt.2, hv_norm]
  obtain ⟨cx, hcx1, hcx_eq⟩ :=
    lucasCosh_fib_real_pos (u := 1) (x := 1) zero_le_one le_rfl zero_le_one
  obtain ⟨cy, hcy1, hcy_eq⟩ :=
    lucasCosh_fib_real_pos (u := 1 / 2) (x := 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨sx, hsx0, hsx_eq⟩ := lucasSinh_fib_real_nonneg (u := 1) (x := 1) zero_le_one zero_le_one
  obtain ⟨sy, hsy0, hsy_eq⟩ :=
    lucasSinh_fib_real_nonneg (u := 1 / 2) (x := 2) (by norm_num) (by norm_num)
  norm_num at hcx_eq hcy_eq hsx_eq hsy_eq
  have hcx : lucasCosh 1 1 1 1 ≠ 0 := by
    rw [hcx_eq]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hcy : lucasCosh 1 1 (1 / 2) 2 ≠ 0 := by
    rw [hcy_eq]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hden_add : 1 + lucasTanh 1 1 1 1 * lucasTanh 1 1 (1 / 2) 2 ≠ 0 := by
    rw [lucasTanh_def, lucasTanh_def, hcx_eq, hcy_eq, hsx_eq, hsy_eq]
    have hpos : 0 < 1 + (sx / cx) * (sy / cy) :=
      add_pos_of_pos_of_nonneg one_pos
        (mul_nonneg (div_nonneg hsx0 (by linarith)) (div_nonneg hsy0 (by linarith)))
    exact_mod_cast hpos.ne'
  refine ⟨lucasSinhBinomAdd_eq hsum hprod hφ hlt.1 hu hv 1 2,
    lucasTanhBinomAdd_eq hsum hprod hφ hlt.1 hu hv hcx hcy hden_add,
    lucasTanhBinomSub_eq hsum hprod hφ hlt.1 hu hv hcx
      (by simpa [lucasCosh_neg] using hcy)
      (by simpa [lucasTanh_neg, mul_neg, sub_neg_eq_add] using hden_add)⟩

end NonVacuity

end Papers.arxiv_2601_15272
