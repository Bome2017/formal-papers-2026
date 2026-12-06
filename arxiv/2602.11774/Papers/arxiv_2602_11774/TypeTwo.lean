module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Bradford, "A solution to the Straus
   Erdős Conjecture", arXiv:2602.11774 (v1), https://arxiv.org/abs/2602.11774v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.ErdosStraus.Basic

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Type II Solutions, Proposition 2 Discrepancy, and Repair (`arXiv:2602.11774v1`)

This module formalizes the Type II parametrization of the Erdős–Straus equation
$$\frac{4}{p} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z},
  \qquad 1 \le x \le y \le z, \quad p \mid y,$$
from `Perhaps.tex` (lines 109–115, `arXiv:2602.11774v1`), together
with counterexamples documenting statement discrepancies in literal Proposition 2 and the sharp
repaired formulation for primes `p ≡ 1 (mod 4)`.

## Main declarations

- `Papers.arxiv_2602_11774.ceil_div_four_le_fst`: lower bound `p < 4 * x` and `(p + 3) / 4 ≤ x`
  for any Erdős–Straus solution at a prime `p`.
- `Papers.arxiv_2602_11774.proposition_two_counterexample_two`,
  `Papers.arxiv_2602_11774.proposition_two_counterexample_three`,
  `Papers.arxiv_2602_11774.proposition_two_counterexample_five`,
  `Papers.arxiv_2602_11774.proposition_two_no_pos_k_at_five`: counterexamples to literal
  Proposition 2 at `p = 2, 3, 5`, and impossibility of `k > 0` for Type II solutions at `p = 5`.
- `Papers.arxiv_2602_11774.proposition_two_repaired`,
  `Papers.arxiv_2602_11774.proposition_two_repaired_rat`: repaired existence of `k : ℕ` with
  `4 * x = p + (4 * k + 3)` (and rational form) for Type II solutions when `p.Prime` and
  `p % 4 = 1`.
- `Papers.arxiv_2602_11774.typeII_fixed_k_iff_mul`,
  `Papers.arxiv_2602_11774.typeII_fixed_k_iff_two_unit_fractions`: fixed-`(p, k)` reduction of
  Type II solutions to two-unit-fraction decompositions of `(4 * k + 3) / (p * x)` subject to
  `x ≤ y ≤ z` and `p ∣ y`, `p ∣ z`.
- `Papers.arxiv_2602_11774.typeII_two_fraction_typeI_witness_five`: witness `(2, 4, 20)` at
  `p = 5`, `k = 0` showing that the divisibility condition `p ∣ y` cannot be omitted in the
  two-unit-fraction reduction.

## Source correspondence

- `Perhaps.tex` (`arXiv:2602.11774v1`, lines 109–115):
  - Lower bound `x ≥ ⌈p / 4⌉` (line 113): `Papers.arxiv_2602_11774.ceil_div_four_le_fst`.
  - Proposition 2 (lines 109–111) and repair:
    `Papers.arxiv_2602_11774.proposition_two_counterexample_two`,
    `Papers.arxiv_2602_11774.proposition_two_counterexample_three`,
    `Papers.arxiv_2602_11774.proposition_two_counterexample_five`,
    `Papers.arxiv_2602_11774.proposition_two_no_pos_k_at_five`,
    `Papers.arxiv_2602_11774.proposition_two_repaired`,
    `Papers.arxiv_2602_11774.proposition_two_repaired_rat`.
  - Fixed-`(p, k)` two-unit-fraction reduction (lines 113–115):
    `Papers.arxiv_2602_11774.typeII_fixed_k_iff_mul`,
    `Papers.arxiv_2602_11774.typeII_fixed_k_iff_two_unit_fractions`,
    `Papers.arxiv_2602_11774.typeII_two_fraction_typeI_witness_five`.

## Formalization Notes

Literal Proposition 2 (`Perhaps.tex`, lines 109–111 of `arXiv:2602.11774v1`) exhibits two
statement discrepancies:
1. It omits the congruence condition `p ≡ 1 (mod 4)` (which is mentioned only later on line 121):
   at `p = 2` the unique solution `(1, 2, 2)` is Type II (`2 ∣ 2`), and at `p = 3` the triple
   `(1, 6, 6)` is Type II (`3 ∣ 6`), yet neither satisfies `4 * x = p + (4 * k + 3)` for any
   integer `k : ℤ`.
2. Even when `p ≡ 1 (mod 4)`, it requires `k` to be a *positive* integer (`k > 0`) rather than a
   nonnegative integer (`k ≥ 0`): at `p = 5`, the Type II solution `(2, 5, 10)` has `x = 2`,
   requiring `k = 0`, and no Type II solution at `p = 5` admits `k > 0`.
-/

public section

namespace Papers.arxiv_2602_11774

open Nat PaperLib

/-- Lower bound on the smallest denominator: for any prime `p` and Erdős–Straus solution
`(x, y, z)` for `p`, one has `p < 4 * x` and consequently `(p + 3) / 4 ≤ x`. -/
theorem ceil_div_four_le_fst {p x y z : ℕ} (hp : p.Prime)
    (h : Nat.IsErdosStrausSolution p x y z) :
    p < 4 * x ∧ (p + 3) / 4 ≤ x := by
  have hyz : 0 < y * z := Nat.mul_pos h.pos_snd h.pos_thd
  have hpos : 0 < p * (x * z + x * y) :=
    Nat.mul_pos hp.pos (Nat.add_pos_left (Nat.mul_pos h.pos_fst h.pos_thd) _)
  have hlt : p * (y * z) < 4 * x * (y * z) := by
    calc p * (y * z) < p * (y * z) + p * (x * z + x * y) := Nat.lt_add_of_pos_right hpos
      _ = 4 * x * (y * z) := by linear_combination -h.eq_mul
  have hp4x : p < 4 * x := (Nat.mul_lt_mul_right hyz).mp hlt
  exact ⟨hp4x, by omega⟩

/-- Counterexample at `p = 2`: `2` is prime and `(1, 2, 2)` is a Type II Erdős–Straus solution
for `2`, yet `(1 : ℚ) ≠ (2 + (4 * k + 3)) / 4` for every `k : ℤ`. -/
theorem proposition_two_counterexample_two :
    Nat.Prime 2 ∧ Nat.IsErdosStrausSolution.IsTypeII 2 1 2 2 ∧
      ∀ k : ℤ, (1 : ℚ) ≠ (2 + (4 * k + 3)) / 4 := by
  refine ⟨Nat.prime_two, ?_, fun k hk ↦ ?_⟩
  · simp [Nat.IsErdosStrausSolution.isTypeII_iff, Nat.isErdosStrausSolution_iff]
  · have hq : (4 : ℚ) * k + 1 = 0 := by linarith
    have hz : 4 * k + 1 = 0 := by exact_mod_cast hq
    omega

/-- Counterexample at `p = 3`: `3` is prime and `(1, 6, 6)` is a Type II Erdős–Straus solution
for `3`, yet `(1 : ℚ) ≠ (3 + (4 * k + 3)) / 4` for every `k : ℤ`. -/
theorem proposition_two_counterexample_three :
    Nat.Prime 3 ∧ Nat.IsErdosStrausSolution.IsTypeII 3 1 6 6 ∧
      ∀ k : ℤ, (1 : ℚ) ≠ (3 + (4 * k + 3)) / 4 := by
  refine ⟨Nat.prime_three, ?_, fun k hk ↦ ?_⟩
  · simp [Nat.IsErdosStrausSolution.isTypeII_iff, Nat.isErdosStrausSolution_iff]
  · have hq : (4 : ℚ) * k + 2 = 0 := by linarith
    have hz : 4 * k + 2 = 0 := by exact_mod_cast hq
    omega

/-- Counterexample at `p = 5`: `5` is prime with `5 % 4 = 1` and `(2, 5, 10)` is a Type II
Erdős–Straus solution for `5`, yet `(2 : ℚ) ≠ (5 + (4 * k + 3)) / 4` for every positive
`k : ℕ`. -/
theorem proposition_two_counterexample_five :
    Nat.Prime 5 ∧ 5 % 4 = 1 ∧ Nat.IsErdosStrausSolution.IsTypeII 5 2 5 10 ∧
      ∀ k : ℕ, 0 < k → (2 : ℚ) ≠ (5 + (4 * k + 3)) / 4 := by
  refine ⟨by decide, rfl, Nat.isErdosStrausSolution_five_typeII, fun k hk heq ↦ ?_⟩
  have hq : (k : ℚ) = 0 := by linarith
  have hk0 : k = 0 := by exact_mod_cast hq
  omega

/-- No Type II Erdős–Straus solution at `p = 5` satisfies `4 * x = 5 + (4 * k + 3)` with `0 < k`,
because writing `y = 5 * b` and `z = 5 * c` forces `2 * x ≤ 5`, contradicting `4 * x ≥ 12`. -/
theorem proposition_two_no_pos_k_at_five :
    ¬ ∃ x y z k : ℕ,
      0 < k ∧ Nat.IsErdosStrausSolution.IsTypeII 5 x y z ∧ 4 * x = 5 + (4 * k + 3) := by
  rintro ⟨x, y, z, k, hk, hII, hx⟩
  have hsol : Nat.IsErdosStrausSolution 5 x y z :=
    (Nat.IsErdosStrausSolution.isTypeII_iff.mp hII).1
  have h5 : Nat.Prime 5 := by decide
  rcases hII.dvd_snd with ⟨b, rfl⟩
  rcases hII.dvd_thd h5 with ⟨c, rfl⟩
  have hb : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by
    have := hsol.pos_snd; rw [h0, mul_zero] at this; omega
  have hc : 0 < c := Nat.pos_of_ne_zero fun h0 ↦ by
    have := hsol.pos_thd; rw [h0, mul_zero] at this; omega
  have heq : 4 * x * (b * c) = 5 * (b * c) + x * (b + c) := by
    refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 25) ?_
    linear_combination hsol.eq_mul
  have hbc : b + c ≤ 2 * (b * c) := by
    have hb_le : b ≤ b * c := Nat.le_mul_of_pos_right b hc
    have hc_le : c ≤ b * c := Nat.le_mul_of_pos_left c hb
    omega
  have hle : 2 * x * (b * c) ≤ 5 * (b * c) := by
    have hmul : x * (b + c) ≤ x * (2 * (b * c)) := Nat.mul_le_mul_left x hbc
    linarith
  have hx2 : 2 * x ≤ 5 := Nat.le_of_mul_le_mul_right hle (Nat.mul_pos hb hc)
  omega

/-- Repaired Type II first-denominator parametrization: for any prime `p` with `p % 4 = 1` and any
Type II Erdős–Straus solution `(x, y, z)` for `p`, there exists a nonnegative integer `k : ℕ`
such that `4 * x = p + (4 * k + 3)`. -/
theorem proposition_two_repaired {p x y z : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : Nat.IsErdosStrausSolution.IsTypeII p x y z) :
    ∃ k : ℕ, 4 * x = p + (4 * k + 3) := by
  have hsol : Nat.IsErdosStrausSolution p x y z :=
    (Nat.IsErdosStrausSolution.isTypeII_iff.mp h).1
  have hlt : p < 4 * x := (ceil_div_four_le_fst hp hsol).1
  refine ⟨x - (p / 4 + 1), ?_⟩
  omega

/-- Rational form of the repaired Type II first-denominator parametrization: for any prime `p` with
`p % 4 = 1` and any Type II Erdős–Straus solution `(x, y, z)` for `p`, there exists `k : ℕ`
such that `(x : ℚ) = (p + (4 * k + 3 : ℚ)) / 4`. -/
theorem proposition_two_repaired_rat {p x y z : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : Nat.IsErdosStrausSolution.IsTypeII p x y z) :
    ∃ k : ℕ, (x : ℚ) = (p + (4 * k + 3 : ℚ)) / 4 := by
  obtain ⟨k, hk⟩ := proposition_two_repaired hp hp4 h
  have hkQ : (4 : ℚ) * x = p + (4 * k + 3 : ℚ) := by exact_mod_cast hk
  exact ⟨k, by linarith⟩

/-- Fixed-`(p, k)` cleared-denominator characterization of Type II solutions: for a prime `p`
with `p % 4 = 1` and `k : ℕ`, setting `x := (p + (4 * k + 3)) / 4` gives `4 * x = p + (4 * k + 3)`,
and `(x, y, z)` is a Type II Erdős–Straus solution for `p` if and only if `x ≤ y ≤ z`, `p ∣ y`,
`p ∣ z`, and `(4 * k + 3) * y * z = p * x * (y + z)`. -/
theorem typeII_fixed_k_iff_mul {p y z : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (k : ℕ) :
    4 * ((p + (4 * k + 3)) / 4) = p + (4 * k + 3) ∧
      (Nat.IsErdosStrausSolution.IsTypeII p ((p + (4 * k + 3)) / 4) y z ↔
        (p + (4 * k + 3)) / 4 ≤ y ∧ y ≤ z ∧ p ∣ y ∧ p ∣ z ∧
          (4 * k + 3) * y * z = p * ((p + (4 * k + 3)) / 4) * (y + z)) := by
  set x : ℕ := (p + (4 * k + 3)) / 4
  have h4x : 4 * x = p + (4 * k + 3) := by omega
  refine ⟨h4x, ⟨fun hII ↦ ?_, ?_⟩⟩
  · have hsol : Nat.IsErdosStrausSolution p x y z :=
      (Nat.IsErdosStrausSolution.isTypeII_iff.mp hII).1
    refine ⟨hsol.le_fst_snd, hsol.le_snd_thd, hII.dvd_snd, hII.dvd_thd hp, ?_⟩
    have hadd : p * (y * z) + (4 * k + 3) * y * z = p * (y * z) + p * x * (y + z) := by
      calc p * (y * z) + (4 * k + 3) * y * z
          = (p + (4 * k + 3)) * y * z := by ring
        _ = 4 * x * y * z := by rw [← h4x]
        _ = p * (y * z + x * z + x * y) := hsol.eq_mul
        _ = p * (y * z) + p * x * (y + z) := by ring
    exact Nat.add_left_cancel hadd
  · rintro ⟨hxy, hyz, hpy, -, hmul⟩
    have hx_pos : 0 < x := by have := hp.pos; omega
    refine Nat.IsErdosStrausSolution.isTypeII_iff.mpr
      ⟨Nat.isErdosStrausSolution_iff.mpr ⟨hx_pos, hxy, hyz, ?_⟩, hpy⟩
    calc 4 * x * y * z
        = (p + (4 * k + 3)) * y * z := by rw [h4x]
      _ = p * y * z + (4 * k + 3) * y * z := by ring
      _ = p * y * z + p * x * (y + z) := by rw [hmul]
      _ = p * (y * z + x * z + x * y) := by ring

/-- Fixed-`(p, k)` two-unit-fraction reduction for Type II solutions: for a prime `p` with
`p % 4 = 1` and `k : ℕ`, setting `x := (p + (4 * k + 3)) / 4`, the triple `(x, y, z)` is a Type II
Erdős–Straus solution for `p` if and only if `x ≤ y ≤ z`, `p ∣ y`, `p ∣ z`, and
`(4 * k + 3 : ℚ) / (p * x : ℕ) = 1 / y + 1 / z`. -/
theorem typeII_fixed_k_iff_two_unit_fractions {p y z : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (k : ℕ) :
    Nat.IsErdosStrausSolution.IsTypeII p ((p + (4 * k + 3)) / 4) y z ↔
      (p + (4 * k + 3)) / 4 ≤ y ∧ y ≤ z ∧ p ∣ y ∧ p ∣ z ∧
        ((4 * k + 3 : ℚ) / (p * ((p + (4 * k + 3)) / 4) : ℕ) = 1 / y + 1 / z) := by
  set x : ℕ := (p + (4 * k + 3)) / 4
  rw [(typeII_fixed_k_iff_mul (y := y) (z := z) hp hp4 k).2]
  have hx_pos : 0 < x := by have := hp.pos; omega
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
  have hx_ne : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx_pos.ne'
  refine and_congr_right fun hxy ↦ and_congr_right fun hyz ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
  have hz_pos : 0 < z := lt_of_lt_of_le hy_pos hyz
  have hy_ne : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy_pos.ne'
  have hz_ne : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz_pos.ne'
  constructor
  · intro hmul
    have hmulQ : (4 * (k : ℚ) + 3) * y * z = (p : ℚ) * x * (y + z) := by
      exact_mod_cast hmul
    push_cast
    field_simp
    linear_combination hmulQ
  · intro hdiv
    have hmulQ : (4 * (k : ℚ) + 3) * y * z = (p : ℚ) * x * (y + z) := by
      push_cast at hdiv
      field_simp at hdiv
      linear_combination hdiv
    exact_mod_cast hmulQ

/-- Sharpness of the divisibility guard `p ∣ y` in the two-unit-fraction reduction: at `p = 5`,
`k = 0`, `x = 2`, the decomposition `3 / 10 = 1 / 4 + 1 / 20` satisfies `2 ≤ 4 ≤ 20` yet produces
the Type I solution `(2, 4, 20)` rather than a Type II solution. -/
theorem typeII_two_fraction_typeI_witness_five :
    (4 * 0 + 3 : ℚ) / (5 * 2 : ℕ) = 1 / 4 + 1 / 20 ∧ 2 ≤ 4 ∧ 4 ≤ 20 ∧
      ¬ Nat.IsErdosStrausSolution.IsTypeII 5 2 4 20 ∧
      Nat.IsErdosStrausSolution.IsTypeI 5 2 4 20 := by
  have hI : Nat.IsErdosStrausSolution.IsTypeI 5 2 4 20 := Nat.isErdosStrausSolution_five_typeI
  have hnII : ¬ Nat.IsErdosStrausSolution.IsTypeII 5 2 4 20 := fun hII ↦
    Nat.IsErdosStrausSolution.not_isTypeI_and_isTypeII 5 2 4 20 ⟨hI, hII⟩
  exact ⟨by norm_num, by omega, by omega, hnII, hI⟩

end Papers.arxiv_2602_11774
