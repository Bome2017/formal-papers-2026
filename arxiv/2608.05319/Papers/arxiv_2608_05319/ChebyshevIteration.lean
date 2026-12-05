module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Baker, "The sesquicentennial of the
   prime number $2^{127} - 1$", arXiv:2608.05319, https://arxiv.org/abs/2608.05319. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LucasLehmer

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chebyshev Iteration $T(x) = x^2 - 2$ and Modular Arithmetic of Mersenne Numbers

This module formalizes the Chebyshev polynomial $T(x) = x^2 - 2$, its orbit starting at $4$,
the conjugation identity $T(u + u^{-1}) = u^2 + u^{-2}$, the closed-form formula
$T^{\circ k}(4) = \alpha^{2^k} + \alpha^{-2^k}$, and the quadratic-residue properties of $2$,
$3$, and $6$ modulo $M_p = 2^p - 1$ from Matthew Baker, *The sesquicentennial of the prime
number $2^{127} - 1$* (`arXiv:2608.05319`).

## Main declarations

- `chebyshevT`: the polynomial $T(x) = x^2 - 2$ over a commutative ring.
- `lucasLehmerSeq`: the sequence $s_0 = 4$, $s_{n+1} = T(s_n) = s_n^2 - 2$.
- `chebyshevT_add_inv`: equation `eq:ChebyshevProperty`, $T(u + u^{-1}) = u^2 + u^{-2}$.
- `iterate_chebyshevT_four`: equation `eq:alphaformula`,
  $T^{\circ k}(4) = \alpha^{2^k} + \alpha^{-2^k}$ for $\alpha + \alpha^{-1} = 4$.
- `add_inv_eq_two_iff`: equation `eq:u=1`, $u + u^{-1} = 2 \iff u = 1$ for $u \ne 0$ in a field.
- `prime_of_mersenne_prime`: Footnote 2 (line 199), primality of $m$ whenever $M_m = 2^m - 1$ is
  prime.
- `two_pow_modEq_eight_mod_twentyFour` and `mersenne_modEq_seven_mod_twentyFour`: modular
  congruences modulo $24$ for odd exponents $k \ge 3$ and odd primes $p$.
- `not_isSquare_three_zmod_mersenne`, `isSquare_two_zmod_mersenne`, and
  `not_isSquare_six_zmod_mersenne`: quadratic residuosity of $2$, $3$, and $6$ modulo $M_p$.

## Source correspondence

- `Lucas-Lehmer.tex`: Footnote 2 (line 199), Chebyshev orbit
  and congruences modulo $24$ (lines 205–218), equations `eq:ChebyshevProperty`,
  `eq:alphaformula`, and `eq:u=1` (lines 230–248), and quadratic character facts (lines 253,
  299–301).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_05319

open Polynomial

/-- The quadratic Chebyshev polynomial $T(x) = x^2 - 2$ over a commutative ring $R$. -/
noncomputable def chebyshevT (R : Type*) [CommRing R] : Polynomial R :=
  X ^ 2 - C 2

@[simp]
theorem eval_chebyshevT {R : Type*} [CommRing R] (x : R) :
    (chebyshevT R).eval x = x ^ 2 - 2 := by
  simp [chebyshevT]

/-- The Lucas–Lehmer orbit $s_0 = 4$, $s_{n+1} = T(s_n) = s_n^2 - 2$ (`Lucas-Lehmer.tex`
lines 205–208). -/
def lucasLehmerSeq : ℕ → ℤ
  | 0 => 4
  | n + 1 => lucasLehmerSeq n ^ 2 - 2

@[simp]
theorem lucasLehmerSeq_zero : lucasLehmerSeq 0 = 4 := rfl

@[simp]
theorem lucasLehmerSeq_succ (n : ℕ) :
    lucasLehmerSeq (n + 1) = lucasLehmerSeq n ^ 2 - 2 := rfl

/-- `lucasLehmerSeq` coincides with iteration of `T(x) = x^2 - 2` starting at `4`. -/
theorem lucasLehmerSeq_eq_iterate (n : ℕ) :
    lucasLehmerSeq n = ((fun x : ℤ ↦ (chebyshevT ℤ).eval x)^[n]) 4 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, eval_chebyshevT, lucasLehmerSeq_succ]

/-- `lucasLehmerSeq` coincides with Mathlib's `LucasLehmer.s`. -/
theorem lucasLehmerSeq_eq_mathlib (n : ℕ) :
    lucasLehmerSeq n = LucasLehmer.s n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [lucasLehmerSeq, LucasLehmer.s, ih]

/-- Casting `lucasLehmerSeq n` to a commutative ring $R$ gives $T^{\circ n}(4)$ in $R$. -/
theorem intCast_lucasLehmerSeq_eq_iterate {R : Type*} [CommRing R] (n : ℕ) :
    (lucasLehmerSeq n : R) = ((fun x : R ↦ (chebyshevT R).eval x)^[n]) 4 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, eval_chebyshevT, lucasLehmerSeq_succ]
    push_cast
    rfl

/-- Equation `eq:ChebyshevProperty` (line 232): $T(u + u^{-1}) = (u + u^{-1})^2 - 2 = u^2 + u^{-2}$
for every nonzero element $u$ of a field $F$. -/
theorem chebyshevT_add_inv {F : Type*} [Field F] {u : F} (hu : u ≠ 0) :
    (chebyshevT F).eval (u + u⁻¹) = u ^ 2 + u⁻¹ ^ 2 := by
  rw [eval_chebyshevT]
  have hmul : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  calc
    (u + u⁻¹) ^ 2 - 2 = u ^ 2 + 2 * (u * u⁻¹) + u⁻¹ ^ 2 - 2 := by ring
    _ = u ^ 2 + 2 * 1 + u⁻¹ ^ 2 - 2 := by rw [hmul]
    _ = u ^ 2 + u⁻¹ ^ 2 := by ring

/-- Equation `eq:alphaformula` (line 241): if $\alpha \in F$ satisfies $\alpha + \alpha^{-1} = 4$,
then $T^{\circ k}(4) = \alpha^{2^k} + \alpha^{-2^k}$ for all $k \ge 0$. -/
theorem iterate_chebyshevT_four {F : Type*} [Field F] {α : F} (hα : α + α⁻¹ = 4) (k : ℕ) :
    ((fun x : F ↦ (chebyshevT F).eval x)^[k]) 4 = α ^ (2 ^ k) + (α ^ (2 ^ k))⁻¹ := by
  by_cases hα_ne : α = 0
  · subst hα_ne
    simp only [inv_zero, add_zero] at hα
    have htwo : (2 : F) = 0 := by
      have : (2 : F) * 2 = 0 := by linear_combination hα.symm
      exact mul_self_eq_zero.mp this
    induction k with
    | zero => simpa using hα.symm
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, zero_pow (pow_ne_zero _ two_ne_zero), inv_zero,
        add_zero, eval_chebyshevT]
      linear_combination -htwo
  · induction k with
    | zero =>
      simpa using hα.symm
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, chebyshevT_add_inv (pow_ne_zero _ hα_ne)]
      have hpow : α ^ (2 ^ (m + 1)) = (α ^ (2 ^ m)) ^ 2 := by
        rw [pow_succ, pow_mul]
      rw [hpow, inv_pow]

/-- Real specialization (line 243): for $F = \mathbb{R}$, $\alpha = 2 + \sqrt{3}$ satisfies
$\alpha + \alpha^{-1} = 4$. -/
theorem real_two_add_sqrt3_add_inv :
    (2 + Real.sqrt 3) + (2 + Real.sqrt 3)⁻¹ = (4 : ℝ) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hprod : (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 := by
    calc
      (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 4 - Real.sqrt 3 ^ 2 := by ring
      _ = 1 := by rw [hsq]; norm_num
  have hinv : (2 + Real.sqrt 3)⁻¹ = 2 - Real.sqrt 3 :=
    inv_eq_of_mul_eq_one_right hprod
  rw [hinv]
  ring

/-- Real specialization of `eq:alphaformula`:
$T^{\circ k}(4) = (2 + \sqrt{3})^{2^k} + (2 + \sqrt{3})^{-2^k}$ in $\mathbb{R}$. -/
theorem iterate_chebyshevT_four_real (k : ℕ) :
    ((fun x : ℝ ↦ (chebyshevT ℝ).eval x)^[k]) 4 =
      (2 + Real.sqrt 3) ^ (2 ^ k) + ((2 + Real.sqrt 3) ^ (2 ^ k))⁻¹ :=
  iterate_chebyshevT_four real_two_add_sqrt3_add_inv k

/-- Equation `eq:u=1` (line 247): for any nonzero element $u$ of a field $F$,
$u + u^{-1} = 2 \iff u = 1$. -/
theorem add_inv_eq_two_iff {F : Type*} [Field F] {u : F} (hu : u ≠ 0) :
    u + u⁻¹ = 2 ↔ u = 1 := by
  constructor
  · intro h
    have hmul : u * (u + u⁻¹) = u * 2 := congrArg (u * ·) h
    rw [mul_add, mul_inv_cancel₀ hu] at hmul
    have hsq : (u - 1) ^ 2 = 0 := by linear_combination hmul
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    norm_num

/-- Critical point characterization (line 320): in any field $F$, $T(x) = -2 \iff x = 0$. -/
theorem chebyshevT_eq_neg_two_iff {F : Type*} [Field F] (x : F) :
    (chebyshevT F).eval x = -2 ↔ x = 0 := by
  rw [eval_chebyshevT]
  constructor
  · intro h
    have hx2 : x ^ 2 = 0 := by linear_combination h
    exact sq_eq_zero_iff.mp hx2
  · rintro rfl
    norm_num

/-- Footnote 2 (line 199): if $2^m - 1$ is prime, then $m$ is prime. -/
theorem prime_of_mersenne_prime {m : ℕ} (hm : (mersenne m).Prime) : m.Prime :=
  Nat.Prime.of_mersenne hm

/-- Congruence $2^k \equiv 8 \pmod{24}$ for every odd $k \ge 3$ (`Lucas-Lehmer.tex` line 217). -/
theorem two_pow_modEq_eight_mod_twentyFour {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k) :
    2 ^ k ≡ 8 [MOD 24] := by
  obtain ⟨m, rfl⟩ := hk_odd
  have hm1 : 1 ≤ m := by omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm1
  clear hk3 hm1
  induction r with
  | zero =>
    norm_num [Nat.ModEq]
  | succ t ih =>
    have hpow : 2 ^ (2 * (1 + (t + 1)) + 1) = 4 * 2 ^ (2 * (1 + t) + 1) := by ring
    rw [hpow]
    exact (ih.mul_left 4).trans (by decide : 4 * 8 ≡ 8 [MOD 24])

/-- Congruence $q = 2^p - 1 \equiv 7 \pmod{24}$ for every odd prime $p$ (`Lucas-Lehmer.tex`
line 215). -/
theorem mersenne_modEq_seven_mod_twentyFour {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    mersenne p ≡ 7 [MOD 24] := by
  have h2p := two_pow_modEq_eight_mod_twentyFour (hp.odd_of_ne_two (by omega)) hp3
  have hpos : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  rw [Nat.ModEq] at h2p ⊢
  dsimp [mersenne]
  omega

/-- For $q = 2^p - 1$ prime ($p \ge 3$ prime), $3$ is not a quadratic residue modulo $q$
(`Lucas-Lehmer.tex` line 253). -/
theorem not_isSquare_three_zmod_mersenne {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    [Fact (mersenne p).Prime] : ¬ IsSquare (3 : ZMod (mersenne p)) := by
  have hleg := legendreSym_mersenne_three hp3 (hp.odd_of_ne_two (by omega))
  simpa using (legendreSym.eq_neg_one_iff (mersenne p)).mp hleg

/-- For $q = 2^p - 1$ prime ($p \ge 3$), $2$ is a quadratic residue modulo $q$
(`Lucas-Lehmer.tex` line 299). -/
theorem isSquare_two_zmod_mersenne {p : ℕ} (hp3 : 3 ≤ p)
    [Fact (mersenne p).Prime] : IsSquare (2 : ZMod (mersenne p)) := by
  have hleg := legendreSym_mersenne_two hp3
  have hne : ((2 : ℤ) : ZMod (mersenne p)) ≠ 0 := by
    intro h
    have hd : mersenne p ∣ 2 := by
      have : ((2 : ℕ) : ZMod (mersenne p)) = 0 := by exact_mod_cast h
      rwa [ZMod.natCast_eq_zero_iff] at this
    have hle : mersenne p ≤ 2 := Nat.le_of_dvd zero_lt_two hd
    have hmod8 : mersenne p % 8 = 7 := mersenne_mod_eight hp3
    omega
  simpa using (legendreSym.eq_one_iff (mersenne p) hne).mp hleg

/-- Consequently, $6 = 2 \cdot 3$ is not a quadratic residue modulo $q = 2^p - 1$
(`Lucas-Lehmer.tex` line 301). -/
theorem not_isSquare_six_zmod_mersenne {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    [Fact (mersenne p).Prime] : ¬ IsSquare (6 : ZMod (mersenne p)) := by
  have hleg6 : legendreSym (mersenne p) 6 = -1 := by
    rw [show (6 : ℤ) = 2 * 3 by norm_num, legendreSym.mul,
      legendreSym_mersenne_two hp3, legendreSym_mersenne_three hp3 (hp.odd_of_ne_two (by omega))]
    norm_num
  simpa using (legendreSym.eq_neg_one_iff (mersenne p)).mp hleg6

end Papers.arxiv_2608_05319
