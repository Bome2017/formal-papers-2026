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

public import Papers.arxiv_2601_15272.ExponentialBinomial

import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Section 5 (Part I): Lucas-Pantograph Trigonometric Functions, Derivatives & Euler Formula

This file formalizes Sections 5.1–5.3 of Ronald Orozco López, *Lucas-Pantograph Type
Exponential, Trigonometric, and Hyperbolic Functions* (`arXiv:2601.15272`, v1, 2026-01-21):

* Definitions of `sin_{s,t}(z, u)`, `cos_{s,t}(z, u)`, `tan_{s,t}(z, u)`, `cot_{s,t}(z, u)`,
  `sec_{s,t}(z, u)`, `csc_{s,t}(z, u)` and their canonical specializations `u ∈ {1, -t, φ, ϕ}`,
  together with repaired `q`-calculus specializations (Eqs. (53)–(56), `\label{eqn_sin_ext}`–
  `\label{eqn_cos_fit}`) (Section 5.1, lines 602–728);
* Theorem 8: Lucas-Pantograph-Euler formulas
  `exp_{s,t}(I * x, u) = cos_{s,t}(x, u) + I * sin_{s,t}(x, u)` and
  `exp_{s,t}(z, -u) = cos_{s,t}(z, u) + sin_{s,t}(z, u)`, together with the Euler inversion
  identities (lines 791–797, repairing the sign of `-u` in the second cosine inversion formula);
* Theorem 9 (lines 803–812): `exp_{s,t}(x ⊕_{u,v} I * y)` and `exp_{s,t}(x ⊕_{u,-v} y)`;
* Proposition 3: odd/even parity of all six trigonometric functions
  (repairing `cot_{s,t}(-z, u) = -cot_{s,t}(z, u)`);
* Entire convergence, complex differentiability for `‖u‖ < ‖φ‖`, Theorem 7 on the Lucas
  derivatives `D_{s,t}` of all six trigonometric
  functions, and Corollary 1 (Eq. (57), lines 742–752) on the second-order proportional
  functional-differential equation `D_{s,t}^2 f(x) = -u * f(u^2 * x)`.

## Source correspondence

* `main.tex` (Sections 5.1–5.3, lines 598–826):
  * Definitions of trigonometric functions & specializations (lines 602–728): `lucasSin`,
    `lucasSinOne`, `lucasSinNegT`, `lucasSinPlus`, `lucasSinMinus`, `lucasCos`, `lucasCosOne`,
    `lucasCosNegT`, `lucasCosPlus`, `lucasCosMinus`, `lucasFactorial_one_add_q`,
    `lucasSin_qAnalogue`, `lucasCos_qAnalogue`, `lucasSin_qAnalogue_sqrt`,
    `lucasCos_qAnalogue_sqrt`, `lucasSin_qAnalogue_sq`, `lucasCos_qAnalogue_sq`, `lucasTan`,
    `lucasCot`, `lucasSec`, `lucasCsc`, `lucasTanOne`..`lucasCscMinus`
  * Theorem 7 (`\label{theo_der_trigo}`, lines 730–740): `lucasDerivST_lucasSin`,
    `lucasDerivST_lucasCos`, `lucasDerivST_lucasTan`, `lucasDerivST_lucasCot`,
    `lucasDerivST_lucasSec`, `lucasDerivST_lucasCsc`
  * Corollary 1 (Eq. (57), lines 742–752): `iterate_two_lucasDerivST_lucasSin`,
    `iterate_two_lucasDerivST_lucasCos`
  * Theorem 8 (`\label{prop_exp_complex_neg}`, lines 762–768) & Euler inversion (lines 791–797):
    `lucasExp_I_mul`, `lucasExp_I_mul_of_norm_lt`, `lucasExp_neg_param`,
    `lucasExp_neg_param_of_norm_lt`, `lucasSin_eq_sub_lucasExp_I`,
    `lucasSin_eq_sub_lucasExp_neg_param`, `lucasCos_eq_add_lucasExp_I`,
    `lucasCos_eq_add_lucasExp_neg_param`
  * Theorem 9 (lines 803–812): `lucasExpBinomAdd_I_mul`, `lucasExpBinomAdd_neg_snd`
  * Proposition 3 (`\label{prop_sym_trigo}`, lines 816–826): `lucasSin_neg`, `lucasCos_neg`,
    `lucasTan_neg`, `lucasCot_neg`, `lucasSec_neg`, `lucasCsc_neg`

## Formalization Notes

* Section 5.1, Definition of `Cos_{s,t}(z)` (line 632) writes `Cos_{s,t}(z) = cos_{s,t}(x, 1)`
  before the `(-t)^{\binom{2n}{2}}` series; `lucasCosNegT` formalizes `cos_{s,t}(z, -t)`.
* Section 5.1, Eqs. (53)–(56) (`\label{eqn_sin_ext}`–`\label{eqn_cos_fit}`, lines 640–647) write
  subscript `(1, q)` instead of `(1 + q, -q)`, omit the alternating sign `(-1)^n`, and write
  `\binom{n}{2}` instead of `\binom{2n+1}{2}` / `\binom{2n}{2}`; `lucasSin_qAnalogue_sqrt`,
  `lucasCos_qAnalogue_sqrt`, `lucasSin_qAnalogue_sq`, and `lucasCos_qAnalogue_sq` state the true
  `q`-specializations at `(s, t) = (1 + q, -q)`.
* Section 5.2 (line 796) writes `(exp_{s,t}(x, u) + exp_{s,t}(-x, u)) / 2` for `cos_{s,t}(x, u)`;
  that average equals `cosh_{s,t}(x, u) = cos_{s,t}(x, -u)`, while the true real-parameter
  inversion is `(exp_{s,t}(x, -u) + exp_{s,t}(-x, -u)) / 2` (`lucasCos_eq_add_lucasExp_neg_param`).
* Proposition 3 (`\label{prop_sym_trigo}`, line 820) states `cot_{s,t}(-z, u) = cot_{s,t}(z, u)`;
  since `cos_{s,t}` is even and `sin_{s,t}` is odd, `cot_{s,t}(-z, u) = -cot_{s,t}(z, u)`
  (`lucasCot_neg`). See `README.md#formalization-notes` and `Errata.lean`.
-/

public section

namespace Papers.arxiv_2601_15272

open LinearRecurrence

/-! ### 1. Combinatorial Binomial Helpers for Even and Odd Indices -/

section ParityBinomHelpers

/-- Odd binomial-two formula `(2 * n + 1).choose 2 = (2 * n + 1) * n`. -/
theorem choose_two_odd (n : ℕ) : (2 * n + 1).choose 2 = (2 * n + 1) * n := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, show 2 * n = n * 2 by ring, ← mul_assoc]
  exact Nat.mul_div_left _ two_pos

/-- Even binomial-two formula `(2 * n).choose 2 = n * (2 * n - 1)`. -/
theorem choose_two_even (n : ℕ) : (2 * n).choose 2 = n * (2 * n - 1) := by
  rw [Nat.choose_two_right, mul_assoc]
  exact Nat.mul_div_right (n * (2 * n - 1)) two_pos

/-- Sign identity `(-1 : ℂ) ^ ((2 * n + 1).choose 2) = (-1 : ℂ) ^ n`. -/
theorem neg_one_pow_choose_two_odd (n : ℕ) :
    (-1 : ℂ) ^ ((2 * n + 1).choose 2) = (-1 : ℂ) ^ n := by
  rw [choose_two_odd, show (2 * n + 1) * n = 2 * (n * n) + n by ring, pow_add, pow_mul,
    show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul]

/-- Sign identity `(-1 : ℂ) ^ ((2 * n).choose 2) = (-1 : ℂ) ^ n`. -/
theorem neg_one_pow_choose_two_even (n : ℕ) :
    (-1 : ℂ) ^ ((2 * n).choose 2) = (-1 : ℂ) ^ n := by
  have hsum : (2 * n).choose 2 + n = 2 * (n * n) := by
    rcases n with _ | m
    · simp
    · rw [choose_two_even]
      have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hsub]
      ring
  have hpow : (-1 : ℂ) ^ ((2 * n).choose 2 + n) = 1 := by
    rw [hsum, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow]
  rw [pow_add] at hpow
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow]
  calc
    (-1 : ℂ) ^ ((2 * n).choose 2)
      = (-1 : ℂ) ^ ((2 * n).choose 2) * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) := by rw [hsq, mul_one]
    _ = ((-1 : ℂ) ^ ((2 * n).choose 2) * (-1 : ℂ) ^ n) * (-1 : ℂ) ^ n := by ring
    _ = 1 * (-1 : ℂ) ^ n := by rw [hpow]
    _ = (-1 : ℂ) ^ n := one_mul _

end ParityBinomHelpers

/-! ### 2. Definitions of Lucas-Pantograph Trigonometric Functions -/

section TrigDefs

/-- The Lucas-Pantograph sine function `sin_{s,t}(z, u)`, equal to `z` when `u = 0` and
`∑' n : ℕ, (-1)^n * u ^ ((2n+1).choose 2) * (z ^ (2n+1) / {2n+1}_{s,t}!)` when `u ≠ 0`. -/
noncomputable def lucasSin (s t u z : ℂ) : ℂ :=
  if u = 0 then z
  else ∑' n : ℕ, (-1 : ℂ) ^ n * u ^ ((2 * n + 1).choose 2) *
    (z ^ (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1))

/-- Definitional formula for `lucasSin`. -/
theorem lucasSin_def (s t u z : ℂ) :
    lucasSin s t u z =
      if u = 0 then z
      else ∑' n : ℕ, (-1 : ℂ) ^ n * u ^ ((2 * n + 1).choose 2) *
        (z ^ (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1)) := by
  unfold lucasSin; rfl

/-- Zero-parameter evaluation `lucasSin s t 0 z = z`. -/
@[simp]
theorem lucasSin_zero_param (s t z : ℂ) : lucasSin s t 0 z = z := by
  simp [lucasSin]

/-- Nonzero-parameter series formula for `lucasSin`. -/
theorem lucasSin_of_ne_zero (s t : ℂ) {u : ℂ} (hu : u ≠ 0) (z : ℂ) :
    lucasSin s t u z =
      ∑' n : ℕ, (-1 : ℂ) ^ n * u ^ ((2 * n + 1).choose 2) *
        (z ^ (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1)) := by
  simp [lucasSin, hu]

/-- Unified series representation of `lucasSin s t u z` valid for all `u : ℂ`. -/
theorem lucasSin_eq_tsum (s t u z : ℂ) :
    lucasSin s t u z =
      ∑' n : ℕ, (-1 : ℂ) ^ n * u ^ ((2 * n + 1).choose 2) *
        (z ^ (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1)) := by
  by_cases hu : u = 0
  · subst hu
    rw [lucasSin_zero_param, tsum_eq_single 0]
    · simp [lucasFactorial_one]
    · intro n hn
      have hc : 1 ≤ (2 * n + 1).choose 2 := by
        rw [choose_two_odd]
        exact Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hn)
      rw [zero_pow (by omega : (2 * n + 1).choose 2 ≠ 0), mul_zero, zero_mul]
  · exact lucasSin_of_ne_zero s t hu z

/-- Zero-argument evaluation `lucasSin s t u 0 = 0`. -/
@[simp]
theorem lucasSin_zero (s t u : ℂ) : lucasSin s t u 0 = 0 := by
  rw [lucasSin_eq_tsum]
  have h0 :
      (fun n : ℕ ↦ (-1 : ℂ) ^ n * u ^ ((2 * n + 1).choose 2) *
        ((0 : ℂ) ^ (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1))) = fun _ ↦ 0 := by
    funext n
    simp
  rw [h0, tsum_zero]

/-- Specialization `sin_{s,t}(z) = sin_{s,t}(z, 1)`. -/
noncomputable def lucasSinOne (s t z : ℂ) : ℂ := lucasSin s t 1 z

/-- Specialization `Sin_{s,t}(z) = sin_{s,t}(z, -t)`. -/
noncomputable def lucasSinNegT (s t z : ℂ) : ℂ := lucasSin s t (-t) z

/-- Specialization `φS_{s,t}(z) = sin_{s,t}(z, φ)`. -/
noncomputable def lucasSinPlus (s t z : ℂ) : ℂ := lucasSin s t (lucasRootPlus s t) z

/-- Specialization `ϕS_{s,t}(z) = sin_{s,t}(z, ϕ)`. -/
noncomputable def lucasSinMinus (s t z : ℂ) : ℂ := lucasSin s t (lucasRootMinus s t) z

/-- The Lucas-Pantograph cosine function `cos_{s,t}(z, u)`, equal to `1` when `u = 0` and
`∑' n : ℕ, (-1)^n * u ^ ((2n).choose 2) * (z ^ (2n) / {2n}_{s,t}!)` when `u ≠ 0`. -/
noncomputable def lucasCos (s t u z : ℂ) : ℂ :=
  if u = 0 then 1
  else ∑' n : ℕ, (-1 : ℂ) ^ n * u ^ ((2 * n).choose 2) *
    (z ^ (2 * n) / lucasFactorial s (-t) (2 * n))

/-- Definitional formula for `lucasCos`. -/
theorem lucasCos_def (s t u z : ℂ) :
    lucasCos s t u z =
      if u = 0 then 1
      else ∑' n : ℕ, (-1 : ℂ) ^ n * u ^ ((2 * n).choose 2) *
        (z ^ (2 * n) / lucasFactorial s (-t) (2 * n)) := by
  unfold lucasCos; rfl

/-- Zero-parameter evaluation `lucasCos s t 0 z = 1`. -/
@[simp]
theorem lucasCos_zero_param (s t z : ℂ) : lucasCos s t 0 z = 1 := by
  simp [lucasCos]

/-- Nonzero-parameter series formula for `lucasCos`. -/
theorem lucasCos_of_ne_zero (s t : ℂ) {u : ℂ} (hu : u ≠ 0) (z : ℂ) :
    lucasCos s t u z =
      ∑' n : ℕ, (-1 : ℂ) ^ n * u ^ ((2 * n).choose 2) *
        (z ^ (2 * n) / lucasFactorial s (-t) (2 * n)) := by
  simp [lucasCos, hu]

/-- Unified series representation of `lucasCos s t u z` valid for all `u : ℂ`. -/
theorem lucasCos_eq_tsum (s t u z : ℂ) :
    lucasCos s t u z =
      ∑' n : ℕ, (-1 : ℂ) ^ n * u ^ ((2 * n).choose 2) *
        (z ^ (2 * n) / lucasFactorial s (-t) (2 * n)) := by
  by_cases hu : u = 0
  · subst hu
    rw [lucasCos_zero_param, tsum_eq_single 0]
    · simp
    · intro n hn
      have hc : 1 ≤ (2 * n).choose 2 := by
        rw [choose_two_even]
        exact Nat.mul_pos (Nat.pos_of_ne_zero hn) (by omega)
      rw [zero_pow (by omega : (2 * n).choose 2 ≠ 0), mul_zero, zero_mul]
  · exact lucasCos_of_ne_zero s t hu z

/-- Zero-argument evaluation `lucasCos s t u 0 = 1`. -/
@[simp]
theorem lucasCos_zero (s t u : ℂ) : lucasCos s t u 0 = 1 := by
  rw [lucasCos_eq_tsum, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- Specialization `cos_{s,t}(z) = cos_{s,t}(z, 1)`. -/
noncomputable def lucasCosOne (s t z : ℂ) : ℂ := lucasCos s t 1 z

/-- Specialization `Cos_{s,t}(z) = cos_{s,t}(z, -t)`. -/
noncomputable def lucasCosNegT (s t z : ℂ) : ℂ := lucasCos s t (-t) z

/-- Specialization `φC_{s,t}(z) = cos_{s,t}(z, φ)`. -/
noncomputable def lucasCosPlus (s t z : ℂ) : ℂ := lucasCos s t (lucasRootPlus s t) z

/-- Specialization `ϕC_{s,t}(z) = cos_{s,t}(z, ϕ)`. -/
noncomputable def lucasCosMinus (s t z : ℂ) : ℂ := lucasCos s t (lucasRootMinus s t) z

/-- The Lucas-Pantograph tangent function `tan_{s,t}(z, u)`. -/
noncomputable def lucasTan (s t u z : ℂ) : ℂ :=
  if u = 0 then z else lucasSin s t u z / lucasCos s t u z

/-- The Lucas-Pantograph cotangent function `cot_{s,t}(z, u)`. -/
noncomputable def lucasCot (s t u z : ℂ) : ℂ :=
  if u = 0 then 1 / z else lucasCos s t u z / lucasSin s t u z

/-- The Lucas-Pantograph secant function `sec_{s,t}(z, u)`. -/
noncomputable def lucasSec (s t u z : ℂ) : ℂ :=
  if u = 0 then 1 else 1 / lucasCos s t u z

/-- The Lucas-Pantograph cosecant function `csc_{s,t}(z, u)`. -/
noncomputable def lucasCsc (s t u z : ℂ) : ℂ :=
  if u = 0 then 1 / z else 1 / lucasSin s t u z

/-- Definitional formula for `lucasTan`. -/
theorem lucasTan_def (s t u z : ℂ) :
    lucasTan s t u z = if u = 0 then z else lucasSin s t u z / lucasCos s t u z := by
  unfold lucasTan; rfl

/-- Definitional formula for `lucasCot`. -/
theorem lucasCot_def (s t u z : ℂ) :
    lucasCot s t u z = if u = 0 then 1 / z else lucasCos s t u z / lucasSin s t u z := by
  unfold lucasCot; rfl

/-- Definitional formula for `lucasSec`. -/
theorem lucasSec_def (s t u z : ℂ) :
    lucasSec s t u z = if u = 0 then 1 else 1 / lucasCos s t u z := by
  unfold lucasSec; rfl

/-- Definitional formula for `lucasCsc`. -/
theorem lucasCsc_def (s t u z : ℂ) :
    lucasCsc s t u z = if u = 0 then 1 / z else 1 / lucasSin s t u z := by
  unfold lucasCsc; rfl

/-- Unified quotient representation `lucasTan s t u z = lucasSin s t u z / lucasCos s t u z`. -/
theorem lucasTan_eq_div (s t u z : ℂ) :
    lucasTan s t u z = lucasSin s t u z / lucasCos s t u z := by
  by_cases hu : u = 0 <;> simp [lucasTan, hu]

/-- Unified quotient representation `lucasCot s t u z = lucasCos s t u z / lucasSin s t u z`. -/
theorem lucasCot_eq_div (s t u z : ℂ) :
    lucasCot s t u z = lucasCos s t u z / lucasSin s t u z := by
  by_cases hu : u = 0 <;> simp [lucasCot, hu]

/-- Unified reciprocal representation `lucasSec s t u z = 1 / lucasCos s t u z`. -/
theorem lucasSec_eq_inv (s t u z : ℂ) :
    lucasSec s t u z = 1 / lucasCos s t u z := by
  by_cases hu : u = 0 <;> simp [lucasSec, hu]

/-- Unified reciprocal representation `lucasCsc s t u z = 1 / lucasSin s t u z`. -/
theorem lucasCsc_eq_inv (s t u z : ℂ) :
    lucasCsc s t u z = 1 / lucasSin s t u z := by
  by_cases hu : u = 0 <;> simp [lucasCsc, hu]

/-- Specialization `tan_{s,t}(z) = tan_{s,t}(z, 1)`. -/
noncomputable def lucasTanOne (s t z : ℂ) : ℂ := lucasTan s t 1 z
/-- Specialization `Tan_{s,t}(z) = tan_{s,t}(z, -t)`. -/
noncomputable def lucasTanNegT (s t z : ℂ) : ℂ := lucasTan s t (-t) z
/-- Specialization `φT_{s,t}(z) = tan_{s,t}(z, φ)`. -/
noncomputable def lucasTanPlus (s t z : ℂ) : ℂ := lucasTan s t (lucasRootPlus s t) z
/-- Specialization `ϕT_{s,t}(z) = tan_{s,t}(z, ϕ)`. -/
noncomputable def lucasTanMinus (s t z : ℂ) : ℂ := lucasTan s t (lucasRootMinus s t) z

/-- Specialization `cot_{s,t}(z) = cot_{s,t}(z, 1)`. -/
noncomputable def lucasCotOne (s t z : ℂ) : ℂ := lucasCot s t 1 z
/-- Specialization `Cot_{s,t}(z) = cot_{s,t}(z, -t)`. -/
noncomputable def lucasCotNegT (s t z : ℂ) : ℂ := lucasCot s t (-t) z
/-- Specialization `φCot_{s,t}(z) = cot_{s,t}(z, φ)`. -/
noncomputable def lucasCotPlus (s t z : ℂ) : ℂ := lucasCot s t (lucasRootPlus s t) z
/-- Specialization `ϕCot_{s,t}(z) = cot_{s,t}(z, ϕ)`. -/
noncomputable def lucasCotMinus (s t z : ℂ) : ℂ := lucasCot s t (lucasRootMinus s t) z

/-- Specialization `sec_{s,t}(z) = sec_{s,t}(z, 1)`. -/
noncomputable def lucasSecOne (s t z : ℂ) : ℂ := lucasSec s t 1 z
/-- Specialization `Sec_{s,t}(z) = sec_{s,t}(z, -t)`. -/
noncomputable def lucasSecNegT (s t z : ℂ) : ℂ := lucasSec s t (-t) z
/-- Specialization `φSec_{s,t}(z) = sec_{s,t}(z, φ)`. -/
noncomputable def lucasSecPlus (s t z : ℂ) : ℂ := lucasSec s t (lucasRootPlus s t) z
/-- Specialization `ϕSec_{s,t}(z) = sec_{s,t}(z, ϕ)`. -/
noncomputable def lucasSecMinus (s t z : ℂ) : ℂ := lucasSec s t (lucasRootMinus s t) z

/-- Specialization `csc_{s,t}(z) = csc_{s,t}(z, 1)`. -/
noncomputable def lucasCscOne (s t z : ℂ) : ℂ := lucasCsc s t 1 z
/-- Specialization `Csc_{s,t}(z) = csc_{s,t}(z, -t)`. -/
noncomputable def lucasCscNegT (s t z : ℂ) : ℂ := lucasCsc s t (-t) z
/-- Specialization `φCsc_{s,t}(z) = csc_{s,t}(z, φ)`. -/
noncomputable def lucasCscPlus (s t z : ℂ) : ℂ := lucasCsc s t (lucasRootPlus s t) z
/-- Specialization `ϕCsc_{s,t}(z) = csc_{s,t}(z, ϕ)`. -/
noncomputable def lucasCscMinus (s t z : ℂ) : ℂ := lucasCsc s t (lucasRootMinus s t) z

/-- Definitional unfolding of `lucasSinOne`. -/
@[simp] theorem lucasSinOne_apply (s t z : ℂ) : lucasSinOne s t z = lucasSin s t 1 z := by
  unfold lucasSinOne; rfl

/-- Definitional unfolding of `lucasSinNegT`. -/
@[simp] theorem lucasSinNegT_apply (s t z : ℂ) : lucasSinNegT s t z = lucasSin s t (-t) z := by
  unfold lucasSinNegT; rfl

/-- Definitional unfolding of `lucasSinPlus`. -/
@[simp] theorem lucasSinPlus_apply (s t z : ℂ) :
    lucasSinPlus s t z = lucasSin s t (lucasRootPlus s t) z := by
  unfold lucasSinPlus; rfl

/-- Definitional unfolding of `lucasSinMinus`. -/
@[simp] theorem lucasSinMinus_apply (s t z : ℂ) :
    lucasSinMinus s t z = lucasSin s t (lucasRootMinus s t) z := by
  unfold lucasSinMinus; rfl

/-- Definitional unfolding of `lucasCosOne`. -/
@[simp] theorem lucasCosOne_apply (s t z : ℂ) : lucasCosOne s t z = lucasCos s t 1 z := by
  unfold lucasCosOne; rfl

/-- Definitional unfolding of `lucasCosNegT`. -/
@[simp] theorem lucasCosNegT_apply (s t z : ℂ) : lucasCosNegT s t z = lucasCos s t (-t) z := by
  unfold lucasCosNegT; rfl

/-- Definitional unfolding of `lucasCosPlus`. -/
@[simp] theorem lucasCosPlus_apply (s t z : ℂ) :
    lucasCosPlus s t z = lucasCos s t (lucasRootPlus s t) z := by
  unfold lucasCosPlus; rfl

/-- Definitional unfolding of `lucasCosMinus`. -/
@[simp] theorem lucasCosMinus_apply (s t z : ℂ) :
    lucasCosMinus s t z = lucasCos s t (lucasRootMinus s t) z := by
  unfold lucasCosMinus; rfl

/-- Definitional unfolding of `lucasTanOne`. -/
@[simp] theorem lucasTanOne_apply (s t z : ℂ) : lucasTanOne s t z = lucasTan s t 1 z := by
  unfold lucasTanOne; rfl

/-- Definitional unfolding of `lucasTanNegT`. -/
@[simp] theorem lucasTanNegT_apply (s t z : ℂ) : lucasTanNegT s t z = lucasTan s t (-t) z := by
  unfold lucasTanNegT; rfl

/-- Definitional unfolding of `lucasTanPlus`. -/
@[simp] theorem lucasTanPlus_apply (s t z : ℂ) :
    lucasTanPlus s t z = lucasTan s t (lucasRootPlus s t) z := by
  unfold lucasTanPlus; rfl

/-- Definitional unfolding of `lucasTanMinus`. -/
@[simp] theorem lucasTanMinus_apply (s t z : ℂ) :
    lucasTanMinus s t z = lucasTan s t (lucasRootMinus s t) z := by
  unfold lucasTanMinus; rfl

/-- Definitional unfolding of `lucasCotOne`. -/
@[simp] theorem lucasCotOne_apply (s t z : ℂ) : lucasCotOne s t z = lucasCot s t 1 z := by
  unfold lucasCotOne; rfl

/-- Definitional unfolding of `lucasCotNegT`. -/
@[simp] theorem lucasCotNegT_apply (s t z : ℂ) : lucasCotNegT s t z = lucasCot s t (-t) z := by
  unfold lucasCotNegT; rfl

/-- Definitional unfolding of `lucasCotPlus`. -/
@[simp] theorem lucasCotPlus_apply (s t z : ℂ) :
    lucasCotPlus s t z = lucasCot s t (lucasRootPlus s t) z := by
  unfold lucasCotPlus; rfl

/-- Definitional unfolding of `lucasCotMinus`. -/
@[simp] theorem lucasCotMinus_apply (s t z : ℂ) :
    lucasCotMinus s t z = lucasCot s t (lucasRootMinus s t) z := by
  unfold lucasCotMinus; rfl

/-- Definitional unfolding of `lucasSecOne`. -/
@[simp] theorem lucasSecOne_apply (s t z : ℂ) : lucasSecOne s t z = lucasSec s t 1 z := by
  unfold lucasSecOne; rfl

/-- Definitional unfolding of `lucasSecNegT`. -/
@[simp] theorem lucasSecNegT_apply (s t z : ℂ) : lucasSecNegT s t z = lucasSec s t (-t) z := by
  unfold lucasSecNegT; rfl

/-- Definitional unfolding of `lucasSecPlus`. -/
@[simp] theorem lucasSecPlus_apply (s t z : ℂ) :
    lucasSecPlus s t z = lucasSec s t (lucasRootPlus s t) z := by
  unfold lucasSecPlus; rfl

/-- Definitional unfolding of `lucasSecMinus`. -/
@[simp] theorem lucasSecMinus_apply (s t z : ℂ) :
    lucasSecMinus s t z = lucasSec s t (lucasRootMinus s t) z := by
  unfold lucasSecMinus; rfl

/-- Definitional unfolding of `lucasCscOne`. -/
@[simp] theorem lucasCscOne_apply (s t z : ℂ) : lucasCscOne s t z = lucasCsc s t 1 z := by
  unfold lucasCscOne; rfl

/-- Definitional unfolding of `lucasCscNegT`. -/
@[simp] theorem lucasCscNegT_apply (s t z : ℂ) : lucasCscNegT s t z = lucasCsc s t (-t) z := by
  unfold lucasCscNegT; rfl

/-- Definitional unfolding of `lucasCscPlus`. -/
@[simp] theorem lucasCscPlus_apply (s t z : ℂ) :
    lucasCscPlus s t z = lucasCsc s t (lucasRootPlus s t) z := by
  unfold lucasCscPlus; rfl

/-- Definitional unfolding of `lucasCscMinus`. -/
@[simp] theorem lucasCscMinus_apply (s t z : ℂ) :
    lucasCscMinus s t z = lucasCsc s t (lucasRootMinus s t) z := by
  unfold lucasCscMinus; rfl

/-- At `q`-calculus parameters `(s, t) = (1 + q, -q)` (`p = 1 + q`, `q_L = q`), the Lucastorial
`lucasFactorial (1 + q) q n` coincides with `QAnalogue.qFactorial q n`. -/
theorem lucasFactorial_one_add_q (q : ℂ) (n : ℕ) :
    lucasFactorial (1 + q) q n = QAnalogue.qFactorial q n := by
  simpa using lucasFactorial_eq_pow_mul_qFactorial (α := (1 : ℂ)) (β := q) one_ne_zero n

/-- `q`-calculus specialization of `lucasSin` at `(s, t) = (1 + q, -q)`. -/
theorem lucasSin_qAnalogue (q u x : ℂ) :
    lucasSin (1 + q) (-q) u x =
      ∑' n : ℕ, (-1 : ℂ) ^ n * u ^ ((2 * n + 1).choose 2) *
        (x ^ (2 * n + 1) / QAnalogue.qFactorial q (2 * n + 1)) := by
  rw [lucasSin_eq_tsum]
  simp only [neg_neg, lucasFactorial_one_add_q]

/-- `q`-calculus specialization of `lucasCos` at `(s, t) = (1 + q, -q)`. -/
theorem lucasCos_qAnalogue (q u x : ℂ) :
    lucasCos (1 + q) (-q) u x =
      ∑' n : ℕ, (-1 : ℂ) ^ n * u ^ ((2 * n).choose 2) *
        (x ^ (2 * n) / QAnalogue.qFactorial q (2 * n)) := by
  rw [lucasCos_eq_tsum]
  simp only [neg_neg, lucasFactorial_one_add_q]

/-- Exton-type `q`-sine specialization at `(s, t) = (1 + q, -q)` and `u = √q`. -/
theorem lucasSin_qAnalogue_sqrt (q x : ℂ) :
    lucasSin (1 + q) (-q) (Complex.sqrt q) x =
      ∑' n : ℕ, (-1 : ℂ) ^ n * (Complex.sqrt q) ^ ((2 * n + 1).choose 2) *
        (x ^ (2 * n + 1) / QAnalogue.qFactorial q (2 * n + 1)) :=
  lucasSin_qAnalogue q (Complex.sqrt q) x

/-- Exton-type `q`-cosine specialization at `(s, t) = (1 + q, -q)` and `u = √q`. -/
theorem lucasCos_qAnalogue_sqrt (q x : ℂ) :
    lucasCos (1 + q) (-q) (Complex.sqrt q) x =
      ∑' n : ℕ, (-1 : ℂ) ^ n * (Complex.sqrt q) ^ ((2 * n).choose 2) *
        (x ^ (2 * n) / QAnalogue.qFactorial q (2 * n)) :=
  lucasCos_qAnalogue q (Complex.sqrt q) x

/-- `q`-sine specialization at `(s, t) = (1 + q, -q)` and `u = q ^ 2`. -/
theorem lucasSin_qAnalogue_sq (q x : ℂ) :
    lucasSin (1 + q) (-q) (q ^ 2) x =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (2 * (2 * n + 1).choose 2) *
        (x ^ (2 * n + 1) / QAnalogue.qFactorial q (2 * n + 1)) := by
  rw [lucasSin_qAnalogue]
  refine tsum_congr fun n ↦ ?_
  rw [← pow_mul]

/-- `q`-cosine specialization at `(s, t) = (1 + q, -q)` and `u = q ^ 2`. -/
theorem lucasCos_qAnalogue_sq (q x : ℂ) :
    lucasCos (1 + q) (-q) (q ^ 2) x =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (2 * (2 * n).choose 2) *
        (x ^ (2 * n) / QAnalogue.qFactorial q (2 * n)) := by
  rw [lucasCos_qAnalogue]
  refine tsum_congr fun n ↦ ?_
  rw [← pow_mul]

end TrigDefs

/-! ### 3. Lucas-Pantograph-Euler Formula, Inversion, Theorem 9 & Parity -/

section EulerAndParity

private lemma odd_index_injective : Function.Injective (fun n : ℕ ↦ 2 * n + 1) :=
  fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega

/-- Complex Lucas-Pantograph-Euler formula:
`exp_{s,t}(I * x, u) = cos_{s,t}(x, u) + I * sin_{s,t}(x, u)`. -/
theorem lucasExp_I_mul {s t u x : ℂ}
    (hsumm : Summable fun n : ℕ ↦
      ‖u ^ (n.choose 2) * ((Complex.I * x) ^ n / lucasFactorial s (-t) n)‖) :
    lucasExp s t u (Complex.I * x) = lucasCos s t u x + Complex.I * lucasSin s t u x := by
  rw [lucasExp_eq_tsum, lucasCos_eq_tsum, lucasSin_eq_tsum, ← tsum_mul_left]
  have hpt :
      Summable fun n : ℕ ↦ u ^ (n.choose 2) * ((Complex.I * x) ^ n / lucasFactorial s (-t) n) :=
    Summable.of_norm hsumm
  have hpt_e := hpt.comp_injective (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0))
  have hpt_o := hpt.comp_injective odd_index_injective
  rw [← tsum_even_add_odd hpt_e hpt_o]
  congr 1
  · refine tsum_congr fun n ↦ ?_
    have hI2 : (Complex.I * x) ^ (2 * n) = (-1 : ℂ) ^ n * x ^ (2 * n) := by
      rw [mul_pow, pow_mul, Complex.I_sq]
    rw [hI2]
    ring
  · refine tsum_congr fun n ↦ ?_
    have hI21 : (Complex.I * x) ^ (2 * n + 1) = Complex.I * ((-1 : ℂ) ^ n * x ^ (2 * n + 1)) := by
      rw [pow_succ, mul_pow, pow_mul, Complex.I_sq]
      ring
    rw [hI21]
    ring

/-- Entire-parameter specialization of the complex Lucas-Pantograph-Euler formula (`‖u‖ < ‖φ‖`). -/
theorem lucasExp_I_mul_of_norm_lt {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (x : ℂ) :
    lucasExp s t u (Complex.I * x) = lucasCos s t u x + Complex.I * lucasSin s t u x :=
  lucasExp_I_mul (summable_norm_lucasExp_entire hsum hprod hφ hlt hu)

/-- Negative-parameter Lucas-Pantograph-Euler formula:
`exp_{s,t}(z, -u) = cos_{s,t}(z, u) + sin_{s,t}(z, u)`. -/
theorem lucasExp_neg_param {s t u z : ℂ}
    (hsumm : Summable fun n : ℕ ↦ ‖(-u) ^ (n.choose 2) * (z ^ n / lucasFactorial s (-t) n)‖) :
    lucasExp s t (-u) z = lucasCos s t u z + lucasSin s t u z := by
  rw [lucasExp_eq_tsum, lucasCos_eq_tsum, lucasSin_eq_tsum]
  have hpt : Summable fun n : ℕ ↦ (-u) ^ (n.choose 2) * (z ^ n / lucasFactorial s (-t) n) :=
    Summable.of_norm hsumm
  have hpt_e := hpt.comp_injective (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0))
  have hpt_o := hpt.comp_injective odd_index_injective
  rw [← tsum_even_add_odd hpt_e hpt_o]
  congr 1
  · refine tsum_congr fun n ↦ ?_
    rw [neg_eq_neg_one_mul u, mul_pow, neg_one_pow_choose_two_even]
  · refine tsum_congr fun n ↦ ?_
    rw [neg_eq_neg_one_mul, mul_pow, neg_one_pow_choose_two_odd]

/-- Entire-parameter specialization of `exp_{s,t}(z, -u) = cos_{s,t}(z, u) + sin_{s,t}(z, u)`. -/
theorem lucasExp_neg_param_of_norm_lt {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (z : ℂ) :
    lucasExp s t (-u) z = lucasCos s t u z + lucasSin s t u z :=
  lucasExp_neg_param (summable_norm_lucasExp_entire hsum hprod hφ hlt (by simpa using hu))

/-- Odd parity `sin_{s,t}(-z, u) = -sin_{s,t}(z, u)`. -/
theorem lucasSin_neg (s t u z : ℂ) : lucasSin s t u (-z) = -lucasSin s t u z := by
  rw [lucasSin_eq_tsum, lucasSin_eq_tsum, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  have hneg2n : (-z) ^ (2 * n) = z ^ (2 * n) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [pow_succ, hneg2n]
  ring

/-- Even parity `cos_{s,t}(-z, u) = cos_{s,t}(z, u)`. -/
theorem lucasCos_neg (s t u z : ℂ) : lucasCos s t u (-z) = lucasCos s t u z := by
  rw [lucasCos_eq_tsum, lucasCos_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  have hneg2n : (-z) ^ (2 * n) = z ^ (2 * n) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [hneg2n]

/-- Odd parity `tan_{s,t}(-z, u) = -tan_{s,t}(z, u)`. -/
theorem lucasTan_neg (s t u z : ℂ) : lucasTan s t u (-z) = -lucasTan s t u z := by
  rw [lucasTan_eq_div, lucasTan_eq_div, lucasSin_neg, lucasCos_neg, neg_div]

/-- Repaired odd parity `cot_{s,t}(-z, u) = -cot_{s,t}(z, u)`. -/
theorem lucasCot_neg (s t u z : ℂ) : lucasCot s t u (-z) = -lucasCot s t u z := by
  rw [lucasCot_eq_div, lucasCot_eq_div, lucasCos_neg, lucasSin_neg, div_neg]

/-- Even parity `sec_{s,t}(-z, u) = sec_{s,t}(z, u)`. -/
theorem lucasSec_neg (s t u z : ℂ) : lucasSec s t u (-z) = lucasSec s t u z := by
  rw [lucasSec_eq_inv, lucasSec_eq_inv, lucasCos_neg]

/-- Odd parity `csc_{s,t}(-z, u) = -csc_{s,t}(z, u)`. -/
theorem lucasCsc_neg (s t u z : ℂ) : lucasCsc s t u (-z) = -lucasCsc s t u z := by
  rw [lucasCsc_eq_inv, lucasCsc_eq_inv, lucasSin_neg, div_neg]

/-- Complex Euler inversion formula for `sin_{s,t}(x, u)`:
`sin_{s,t}(x, u) = (exp_{s,t}(I * x, u) - exp_{s,t}(-(I * x), u)) / (2 * I)`. -/
theorem lucasSin_eq_sub_lucasExp_I {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (x : ℂ) :
    lucasSin s t u x =
      (lucasExp s t u (Complex.I * x) - lucasExp s t u (-(Complex.I * x))) / (2 * Complex.I) := by
  have hneg : -(Complex.I * x) = Complex.I * (-x) := by ring
  rw [hneg, lucasExp_I_mul_of_norm_lt hsum hprod hφ hlt hu x,
    lucasExp_I_mul_of_norm_lt hsum hprod hφ hlt hu (-x), lucasCos_neg, lucasSin_neg]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

/-- Negative-parameter Euler inversion formula for `sin_{s,t}(x, u)`:
`sin_{s,t}(x, u) = (exp_{s,t}(x, -u) - exp_{s,t}(-x, -u)) / 2`. -/
theorem lucasSin_eq_sub_lucasExp_neg_param {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (x : ℂ) :
    lucasSin s t u x = (lucasExp s t (-u) x - lucasExp s t (-u) (-x)) / 2 := by
  rw [lucasExp_neg_param_of_norm_lt hsum hprod hφ hlt hu x,
    lucasExp_neg_param_of_norm_lt hsum hprod hφ hlt hu (-x), lucasCos_neg, lucasSin_neg]
  ring

/-- Complex Euler inversion formula for `cos_{s,t}(x, u)`:
`cos_{s,t}(x, u) = (exp_{s,t}(I * x, u) + exp_{s,t}(-(I * x), u)) / 2`. -/
theorem lucasCos_eq_add_lucasExp_I {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (x : ℂ) :
    lucasCos s t u x =
      (lucasExp s t u (Complex.I * x) + lucasExp s t u (-(Complex.I * x))) / 2 := by
  have hneg : -(Complex.I * x) = Complex.I * (-x) := by ring
  rw [hneg, lucasExp_I_mul_of_norm_lt hsum hprod hφ hlt hu x,
    lucasExp_I_mul_of_norm_lt hsum hprod hφ hlt hu (-x), lucasCos_neg, lucasSin_neg]
  ring

/-- Repaired negative-parameter Euler inversion formula for `cos_{s,t}(x, u)`:
`cos_{s,t}(x, u) = (exp_{s,t}(x, -u) + exp_{s,t}(-x, -u)) / 2`. -/
theorem lucasCos_eq_add_lucasExp_neg_param {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (x : ℂ) :
    lucasCos s t u x = (lucasExp s t (-u) x + lucasExp s t (-u) (-x)) / 2 := by
  rw [lucasExp_neg_param_of_norm_lt hsum hprod hφ hlt hu x,
    lucasExp_neg_param_of_norm_lt hsum hprod hφ hlt hu (-x), lucasCos_neg, lucasSin_neg]
  ring

/-- Binomial Euler expansion `exp_{s,t}(x ⊕_{u,v} I * y) =`
`exp_{s,t}(x, u) * (cos_{s,t}(y, v) + I * sin_{s,t}(y, v))`. -/
theorem lucasExpBinomAdd_I_mul {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖) (x y : ℂ) :
    lucasExpBinomAdd s t u v x (Complex.I * y) =
      lucasExp s t u x * (lucasCos s t v y + Complex.I * lucasSin s t v y) := by
  rw [lucasExpBinomAdd_eq_mul_of_norm_lt hsum hprod hφ hlt hu hv,
    lucasExp_I_mul_of_norm_lt hsum hprod hφ hlt hv y]

/-- Negative-parameter binomial Euler expansion `exp_{s,t}(x ⊕_{u,-v} y) =`
`exp_{s,t}(x, u) * (cos_{s,t}(y, v) + sin_{s,t}(y, v))`. -/
theorem lucasExpBinomAdd_neg_snd {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖) (x y : ℂ) :
    lucasExpBinomAdd s t u (-v) x y =
      lucasExp s t u x * (lucasCos s t v y + lucasSin s t v y) := by
  rw [lucasExpBinomAdd_eq_mul_of_norm_lt hsum hprod hφ hlt hu (by simpa using hv),
    lucasExp_neg_param_of_norm_lt hsum hprod hφ hlt hv y]

end EulerAndParity

/-! ### 4. Convergence, Analyticity, Lucas Derivatives & Second-Order FDE -/

section TrigCalculus

/-- Absolute summability of the defining series of `lucasSin s t u z` for `‖u‖ < ‖φ‖`. -/
theorem summable_norm_lucasSin_entire {s t φ ϕ u z : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) :
    Summable fun n : ℕ ↦
      ‖(-1 : ℂ) ^ n * u ^ ((2 * n + 1).choose 2) *
        (z ^ (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1))‖ := by
  have hexp := (summable_norm_lucasExp_entire (z := z) hsum hprod hφ hlt hu).comp_injective
    odd_index_injective
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hexp
  dsimp only [Function.comp_apply]
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← norm_mul]

/-- Absolute summability of the defining series of `lucasCos s t u z` for `‖u‖ < ‖φ‖`. -/
theorem summable_norm_lucasCos_entire {s t φ ϕ u z : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) :
    Summable fun n : ℕ ↦
      ‖(-1 : ℂ) ^ n * u ^ ((2 * n).choose 2) *
        (z ^ (2 * n) / lucasFactorial s (-t) (2 * n))‖ := by
  have hexp := (summable_norm_lucasExp_entire (z := z) hsum hprod hφ hlt hu).comp_injective
    (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hexp
  dsimp only [Function.comp_apply]
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← norm_mul]

/-- `lucasSin s t u` is an entire complex function whenever `‖u‖ < ‖φ‖` and `‖ϕ‖ < ‖φ‖`. -/
theorem differentiable_lucasSin {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) :
    Differentiable ℂ (lucasSin s t u) := by
  have heq : lucasSin s t u = fun x : ℂ ↦
      (lucasExp s t u (Complex.I * x) - lucasExp s t u ((-Complex.I) * x)) / (2 * Complex.I) := by
    funext x
    simpa [neg_mul] using lucasSin_eq_sub_lucasExp_I hsum hprod hφ hlt hu x
  rw [heq]
  have hd := differentiable_lucasExp hsum hprod hφ hlt hu
  exact ((hd.comp (differentiable_id.const_mul Complex.I)).sub
    (hd.comp (differentiable_id.const_mul (-Complex.I)))).div_const (2 * Complex.I)

/-- `lucasCos s t u` is an entire complex function whenever `‖u‖ < ‖φ‖` and `‖ϕ‖ < ‖φ‖`. -/
theorem differentiable_lucasCos {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) :
    Differentiable ℂ (lucasCos s t u) := by
  have heq : lucasCos s t u = fun x : ℂ ↦
      (lucasExp s t u (Complex.I * x) + lucasExp s t u ((-Complex.I) * x)) / 2 := by
    funext x
    simpa [neg_mul] using lucasCos_eq_add_lucasExp_I hsum hprod hφ hlt hu x
  rw [heq]
  have hd := differentiable_lucasExp hsum hprod hφ hlt hu
  exact ((hd.comp (differentiable_id.const_mul Complex.I)).add
    (hd.comp (differentiable_id.const_mul (-Complex.I)))).div_const 2

/-- Scaled Lucas derivative of `lucasSin`:
`D_{s,t}(w ↦ sin_{s,t}(a * w, u)) x = a * cos_{s,t}(a * u * x, u)`. -/
theorem lucasDerivST_lucasSin_mul {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (a x : ℂ) :
    lucasDerivST s t (fun w : ℂ ↦ lucasSin s t u (a * w)) x =
      a * lucasCos s t u (a * u * x) := by
  have heq : (fun w : ℂ ↦ lucasSin s t u (a * w)) = fun w : ℂ ↦
      (2 * Complex.I)⁻¹ *
        (lucasExp s t u ((Complex.I * a) * w) - lucasExp s t u ((-(Complex.I * a)) * w)) := by
    funext w
    rw [lucasSin_eq_sub_lucasExp_I hsum hprod hφ hlt hu (a * w), div_eq_inv_mul,
      show Complex.I * a * w = Complex.I * (a * w) by ring,
      show -(Complex.I * a) * w = -(Complex.I * (a * w)) by ring]
  have hd := differentiable_lucasExp hsum hprod hφ hlt hu
  have hf1 : DifferentiableAt ℂ (fun w : ℂ ↦ lucasExp s t u ((Complex.I * a) * w)) 0 :=
    (hd.comp (differentiable_id.const_mul (Complex.I * a))) 0
  have hf2 : DifferentiableAt ℂ (fun w : ℂ ↦ lucasExp s t u ((-(Complex.I * a)) * w)) 0 :=
    (hd.comp (differentiable_id.const_mul (-(Complex.I * a)))) 0
  rw [heq, lucasDerivST_def, lucasDeriv_const_mul, lucasDeriv_sub _ _ hf1 hf2,
    ← lucasDerivST_def, ← lucasDerivST_def,
    lucasDerivST_lucasExp_mul hsum hprod hφ hlt hu (Complex.I * a) x,
    lucasDerivST_lucasExp_mul hsum hprod hφ hlt hu (-(Complex.I * a)) x,
    lucasCos_eq_add_lucasExp_I hsum hprod hφ hlt hu (a * u * x),
    show Complex.I * a * u * x = Complex.I * (a * u * x) by ring,
    show -(Complex.I * a) * u * x = -(Complex.I * (a * u * x)) by ring]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

/-- Lucas derivative of `sin_{s,t}(x, u)`:
`D_{s,t} sin_{s,t}(x, u) = cos_{s,t}(u * x, u)`. -/
theorem lucasDerivST_lucasSin {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (x : ℂ) :
    lucasDerivST s t (lucasSin s t u) x = lucasCos s t u (u * x) := by
  simpa using lucasDerivST_lucasSin_mul hsum hprod hφ hlt hu 1 x

/-- Scaled Lucas derivative of `lucasCos`:
`D_{s,t}(w ↦ cos_{s,t}(a * w, u)) x = -a * sin_{s,t}(a * u * x, u)`. -/
theorem lucasDerivST_lucasCos_mul {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (a x : ℂ) :
    lucasDerivST s t (fun w : ℂ ↦ lucasCos s t u (a * w)) x =
      -a * lucasSin s t u (a * u * x) := by
  have heq : (fun w : ℂ ↦ lucasCos s t u (a * w)) = fun w : ℂ ↦
      (2 : ℂ)⁻¹ *
        (lucasExp s t u ((Complex.I * a) * w) + lucasExp s t u ((-(Complex.I * a)) * w)) := by
    funext w
    rw [lucasCos_eq_add_lucasExp_I hsum hprod hφ hlt hu (a * w), div_eq_inv_mul,
      show Complex.I * a * w = Complex.I * (a * w) by ring,
      show -(Complex.I * a) * w = -(Complex.I * (a * w)) by ring]
  have hd := differentiable_lucasExp hsum hprod hφ hlt hu
  have hf1 : DifferentiableAt ℂ (fun w : ℂ ↦ lucasExp s t u ((Complex.I * a) * w)) 0 :=
    (hd.comp (differentiable_id.const_mul (Complex.I * a))) 0
  have hf2 : DifferentiableAt ℂ (fun w : ℂ ↦ lucasExp s t u ((-(Complex.I * a)) * w)) 0 :=
    (hd.comp (differentiable_id.const_mul (-(Complex.I * a)))) 0
  rw [heq, lucasDerivST_def, lucasDeriv_const_mul, lucasDeriv_add _ _ hf1 hf2,
    ← lucasDerivST_def, ← lucasDerivST_def,
    lucasDerivST_lucasExp_mul hsum hprod hφ hlt hu (Complex.I * a) x,
    lucasDerivST_lucasExp_mul hsum hprod hφ hlt hu (-(Complex.I * a)) x,
    lucasSin_eq_sub_lucasExp_I hsum hprod hφ hlt hu (a * u * x),
    show Complex.I * a * u * x = Complex.I * (a * u * x) by ring,
    show -(Complex.I * a) * u * x = -(Complex.I * (a * u * x)) by ring]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  rw [Complex.I_sq]
  ring

/-- Lucas derivative of `cos_{s,t}(x, u)`:
`D_{s,t} cos_{s,t}(x, u) = -sin_{s,t}(u * x, u)`. -/
theorem lucasDerivST_lucasCos {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (x : ℂ) :
    lucasDerivST s t (lucasCos s t u) x = -lucasSin s t u (u * x) := by
  simpa using lucasDerivST_lucasCos_mul hsum hprod hφ hlt hu 1 x

/-- Lucas derivative of `tan_{s,t}(x, u)`:
`D_{s,t} tan_{s,t}(x, u) = cos_{s,t}(u * x, u) / cos_{s,t}(φ * x, u) +`
`tan_{s,t}(ϕ * x, u) * (sin_{s,t}(u * x, u) / cos_{s,t}(φ * x, u))`. -/
theorem lucasDerivST_lucasTan {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) {x : ℂ}
    (hcφ : lucasCos s t u (φ * x) ≠ 0) (hcϕ : lucasCos s t u (ϕ * x) ≠ 0) :
    lucasDerivST s t (lucasTan s t u) x =
      lucasCos s t u (u * x) / lucasCos s t u (φ * x) +
        lucasTan s t u (ϕ * x) * (lucasSin s t u (u * x) / lucasCos s t u (φ * x)) := by
  have hfun : lucasTan s t u = fun w ↦ lucasSin s t u w / lucasCos s t u w :=
    funext (lucasTan_eq_div s t u)
  conv_lhs => rw [hfun]
  rw [← lucasDeriv_eq_lucasDerivST hsum hprod,
    lucasDeriv_div_snd φ ϕ
      ((differentiable_lucasSin hsum hprod hφ hlt hu) 0)
      ((differentiable_lucasCos hsum hprod hφ hlt hu) 0) hcφ hcϕ,
    lucasDeriv_eq_lucasDerivST hsum hprod, lucasDeriv_eq_lucasDerivST hsum hprod,
    lucasDerivST_lucasSin hsum hprod hφ hlt hu x,
    lucasDerivST_lucasCos hsum hprod hφ hlt hu x,
    lucasTan_eq_div]
  field_simp [hcφ, hcϕ]
  ring

/-- Lucas derivative of `cot_{s,t}(x, u)`:
`D_{s,t} cot_{s,t}(x, u) = -sin_{s,t}(u * x, u) / sin_{s,t}(φ * x, u) -`
`cot_{s,t}(ϕ * x, u) * (cos_{s,t}(u * x, u) / sin_{s,t}(φ * x, u))`. -/
theorem lucasDerivST_lucasCot {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) {x : ℂ}
    (hsφ : lucasSin s t u (φ * x) ≠ 0) (hsϕ : lucasSin s t u (ϕ * x) ≠ 0) :
    lucasDerivST s t (lucasCot s t u) x =
      -lucasSin s t u (u * x) / lucasSin s t u (φ * x) -
        lucasCot s t u (ϕ * x) * (lucasCos s t u (u * x) / lucasSin s t u (φ * x)) := by
  have hfun : lucasCot s t u = fun w ↦ lucasCos s t u w / lucasSin s t u w :=
    funext (lucasCot_eq_div s t u)
  conv_lhs => rw [hfun]
  rw [← lucasDeriv_eq_lucasDerivST hsum hprod,
    lucasDeriv_div_snd φ ϕ
      ((differentiable_lucasCos hsum hprod hφ hlt hu) 0)
      ((differentiable_lucasSin hsum hprod hφ hlt hu) 0) hsφ hsϕ,
    lucasDeriv_eq_lucasDerivST hsum hprod, lucasDeriv_eq_lucasDerivST hsum hprod,
    lucasDerivST_lucasCos hsum hprod hφ hlt hu x,
    lucasDerivST_lucasSin hsum hprod hφ hlt hu x,
    lucasCot_eq_div]
  field_simp [hsφ, hsϕ]

/-- Lucas derivative of `sec_{s,t}(x, u)`:
`D_{s,t} sec_{s,t}(x, u) = sin_{s,t}(u * x, u) / (cos_{s,t}(φ * x, u) * cos_{s,t}(ϕ * x, u))`. -/
theorem lucasDerivST_lucasSec {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) {x : ℂ}
    (hcφ : lucasCos s t u (φ * x) ≠ 0) (hcϕ : lucasCos s t u (ϕ * x) ≠ 0) :
    lucasDerivST s t (lucasSec s t u) x =
      lucasSin s t u (u * x) / (lucasCos s t u (φ * x) * lucasCos s t u (ϕ * x)) := by
  have hfun : lucasSec s t u = fun w ↦ (1 : ℂ) / lucasCos s t u w :=
    funext (lucasSec_eq_inv s t u)
  conv_lhs => rw [hfun]
  rw [← lucasDeriv_eq_lucasDerivST hsum hprod,
    lucasDeriv_div_snd φ ϕ
      (differentiableAt_const (1 : ℂ))
      ((differentiable_lucasCos hsum hprod hφ hlt hu) 0) hcφ hcϕ,
    lucasDeriv_const, lucasDeriv_eq_lucasDerivST hsum hprod,
    lucasDerivST_lucasCos hsum hprod hφ hlt hu x]
  field_simp [hcφ, hcϕ]
  ring

/-- Lucas derivative of `csc_{s,t}(x, u)`:
`D_{s,t} csc_{s,t}(x, u) = -cos_{s,t}(u * x, u) / (sin_{s,t}(φ * x, u) * sin_{s,t}(ϕ * x, u))`. -/
theorem lucasDerivST_lucasCsc {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) {x : ℂ}
    (hsφ : lucasSin s t u (φ * x) ≠ 0) (hsϕ : lucasSin s t u (ϕ * x) ≠ 0) :
    lucasDerivST s t (lucasCsc s t u) x =
      -lucasCos s t u (u * x) / (lucasSin s t u (φ * x) * lucasSin s t u (ϕ * x)) := by
  have hfun : lucasCsc s t u = fun w ↦ (1 : ℂ) / lucasSin s t u w :=
    funext (lucasCsc_eq_inv s t u)
  conv_lhs => rw [hfun]
  rw [← lucasDeriv_eq_lucasDerivST hsum hprod,
    lucasDeriv_div_snd φ ϕ
      (differentiableAt_const (1 : ℂ))
      ((differentiable_lucasSin hsum hprod hφ hlt hu) 0) hsφ hsϕ,
    lucasDeriv_const, lucasDeriv_eq_lucasDerivST hsum hprod,
    lucasDerivST_lucasSin hsum hprod hφ hlt hu x]
  field_simp [hsφ, hsϕ]
  ring

/-- Second iterated Lucas derivative of `sin_{s,t}(x, u)`:
`D_{s,t}^2 sin_{s,t}(x, u) = -u * sin_{s,t}(u^2 * x, u)`. -/
theorem iterate_two_lucasDerivST_lucasSin {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (x : ℂ) :
    (lucasDerivST s t)^[2] (lucasSin s t u) x = -u * lucasSin s t u (u ^ 2 * x) := by
  rw [Function.iterate_succ_apply, Function.iterate_one]
  have h1 : lucasDerivST s t (lucasSin s t u) = fun w : ℂ ↦ lucasCos s t u (u * w) :=
    funext (lucasDerivST_lucasSin hsum hprod hφ hlt hu)
  rw [h1, lucasDerivST_lucasCos_mul hsum hprod hφ hlt hu u x, sq]

/-- Second iterated Lucas derivative of `cos_{s,t}(x, u)`:
`D_{s,t}^2 cos_{s,t}(x, u) = -u * cos_{s,t}(u^2 * x, u)`. -/
theorem iterate_two_lucasDerivST_lucasCos {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (x : ℂ) :
    (lucasDerivST s t)^[2] (lucasCos s t u) x = -u * lucasCos s t u (u ^ 2 * x) := by
  rw [Function.iterate_succ_apply, Function.iterate_one]
  have h1 : lucasDerivST s t (lucasCos s t u) = fun w : ℂ ↦ -lucasSin s t u (u * w) :=
    funext (lucasDerivST_lucasCos hsum hprod hφ hlt hu)
  rw [h1, lucasDerivST_def, lucasDeriv_neg, ← lucasDerivST_def,
    lucasDerivST_lucasSin_mul hsum hprod hφ hlt hu u x, sq]
  ring

end TrigCalculus

end Papers.arxiv_2601_15272

