module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayat Bensella, "A Note on Carmichael
   Numbers of the form $ N=(d+1)(3d+1)(4d+1)$", arXiv:2610.24042 (v1),
   https://arxiv.org/abs/2610.24042. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24042.Korselt

import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Carmichael Numbers of the Form $N = (d+1)(3d+1)(4d+1)$

Formalization of Section 2 of Hayat Bensella, *A Note on Carmichael Numbers of the form
$N=(d+1)(3d+1)(4d+1)$*, `arXiv:2610.24042v1`:

1. Algebraic expansion $N = (d+1)(3d+1)(4d+1) = 12d^3 + 19d^2 + 8d + 1$, giving
   $N - 1 = d(12d^2 + 19d + 8)$, and the modular divisibility equivalences
   $3d \mid N - 1 \iff d \equiv 1 \pmod 3$ and $4d \mid N - 1 \iff d \equiv 0 \pmod 4$,
   combined via the Chinese remainder theorem into $d \equiv 4 \pmod{12}$.
2. Characterization of Carmichael numbers in the three-factor family
   $N = (d+1)(3d+1)(4d+1)$ when all three factors are prime
   (`Papers.«arxiv-2610.24042».thm_main`, together with the sharpened version
   `Papers.«arxiv-2610.24042».thm_main_of_prime` showing that $d > 0$ and $d$ even follow
   automatically from primality of $d+1$ and $3d+1$).
3. Verification of the three numerical examples from Table 1 ($d \in \{4, 112, 400\}$, giving
   $N \in \{1105, 17098369, 771043201\}$) as joint non-vacuity witnesses
   (`Papers.«arxiv-2610.24042».example_d_eq_4`, `Papers.«arxiv-2610.24042».example_d_eq_112`,
   `Papers.«arxiv-2610.24042».example_d_eq_400`,
   `Papers.«arxiv-2610.24042».table_examples_all`).
4. Complete classification of the power-of-two specialization $d = 2^m$ ($m \ge 1$), proving that
   $N = (2^m + 1)(3 \cdot 2^m + 1)(2^{m+2} + 1)$ with all three factors prime is a Carmichael
   number if and only if $m = 2$, yielding $N = 1105$ (`Papers.«arxiv-2610.24042».cor_power_two`).

## Main declarations

- `Papers.«arxiv-2610.24042».familyN`: the cubic product $(d + 1)(3d + 1)(4d + 1)$.
- `Papers.«arxiv-2610.24042».thm_main`: main characterization $N$ is Carmichael iff
  $d \equiv 4 \pmod{12}$ when $d > 0$ is even and $d + 1, 3d + 1, 4d + 1$ are prime.
- `Papers.«arxiv-2610.24042».thm_main_of_prime`: sharpened characterization without redundant
  positivity and parity hypotheses.
- `Papers.«arxiv-2610.24042».table_examples_all`: verification of all three Carmichael examples
  $1105$, $17098369$, and $771043201$ from Table 1.
- `Papers.«arxiv-2610.24042».cor_power_two`: classification for $d = 2^m$ ($m \ge 1$), showing
  $m = 2$ and $N = 1105$ is the unique Carmichael number in this specialization.

## Source correspondence

- `sn-article.tex`, Section 2 (`\label{thm:main}`, lines 111–226):
  main theorem and proof via polynomial expansion, modular reductions modulo $3$ and $4$, and
  Korselt's criterion.
- `sn-article.tex`, Section 2.1 (`\label{tab:examples}`,
  lines 228–244): Table 1 examples for $d = 4, 112, 400$.
- `sn-article.tex`, Section 2.2 (`\label{cor:power-two}`,
  lines 249–314): special case $d = 2^m$ ($m \ge 1$) and proof via modulo $5$ divisibility.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_24042

open Nat

/-- The three-factor family $N(d) = (d + 1)(3d + 1)(4d + 1)$ for $d \in \mathbb{N}$. -/
@[expose] def familyN (d : ℕ) : ℕ :=
  (d + 1) * (3 * d + 1) * (4 * d + 1)

/-- Unfolding lemma for `familyN`. -/
theorem familyN_def (d : ℕ) :
    familyN d = (d + 1) * (3 * d + 1) * (4 * d + 1) :=
  rfl

/-- Expanded polynomial form $N(d) = 12d^3 + 19d^2 + 8d + 1$. -/
theorem familyN_eq_poly (d : ℕ) :
    familyN d = 12 * d ^ 3 + 19 * d ^ 2 + 8 * d + 1 := by
  rw [familyN_def]
  ring

/-- Factorization of $N(d) - 1$ as $d(12d^2 + 19d + 8)$. -/
theorem familyN_sub_one (d : ℕ) :
    familyN d - 1 = d * (12 * d ^ 2 + 19 * d + 8) := by
  have hpoly := familyN_eq_poly d
  have hfactor : 12 * d ^ 3 + 19 * d ^ 2 + 8 * d + 1 =
      d * (12 * d ^ 2 + 19 * d + 8) + 1 := by ring
  omega

/-- The first Korselt divisibility condition $(d + 1) - 1 \mid N(d) - 1$ holds identically for all
$d \in \mathbb{N}$. -/
theorem first_factor_sub_one_dvd_familyN_sub_one (d : ℕ) :
    (d + 1) - 1 ∣ familyN d - 1 := by
  rw [Nat.add_sub_cancel, familyN_sub_one]
  exact dvd_mul_right d _

/-- Modulo $3$, $3 \mid 12d^2 + 19d + 8$ if and only if $d \equiv 1 \pmod 3$. -/
theorem three_dvd_quadratic_iff (d : ℕ) :
    3 ∣ 12 * d ^ 2 + 19 * d + 8 ↔ d ≡ 1 [MOD 3] := by
  rw [Nat.ModEq, Nat.dvd_iff_mod_eq_zero]
  have hmod : (12 * d ^ 2 + 19 * d + 8) % 3 = (d + 2) % 3 := by
    have hsplit : 12 * d ^ 2 + 19 * d + 8 = 3 * (4 * d ^ 2 + 6 * d + 2) + (d + 2) := by ring
    omega
  omega

/-- For $d > 0$, the second Korselt divisibility condition $(3d + 1) - 1 \mid N(d) - 1$ holds
if and only if $d \equiv 1 \pmod 3$. -/
theorem second_factor_sub_one_dvd_iff {d : ℕ} (hd : 0 < d) :
    (3 * d + 1) - 1 ∣ familyN d - 1 ↔ d ≡ 1 [MOD 3] := by
  rw [Nat.add_sub_cancel, familyN_sub_one, mul_comm 3 d, mul_dvd_mul_iff_left hd.ne',
    three_dvd_quadratic_iff]

/-- Modulo $4$, $4 \mid 12d^2 + 19d + 8$ if and only if $d \equiv 0 \pmod 4$. -/
theorem four_dvd_quadratic_iff (d : ℕ) :
    4 ∣ 12 * d ^ 2 + 19 * d + 8 ↔ d ≡ 0 [MOD 4] := by
  rw [Nat.ModEq, Nat.dvd_iff_mod_eq_zero]
  have hmod : (12 * d ^ 2 + 19 * d + 8) % 4 = (3 * d) % 4 := by
    have hsplit : 12 * d ^ 2 + 19 * d + 8 = 4 * (3 * d ^ 2 + 4 * d + 2) + 3 * d := by ring
    omega
  omega

/-- For $d > 0$, the third Korselt divisibility condition $(4d + 1) - 1 \mid N(d) - 1$ holds
if and only if $d \equiv 0 \pmod 4$. -/
theorem third_factor_sub_one_dvd_iff {d : ℕ} (hd : 0 < d) :
    (4 * d + 1) - 1 ∣ familyN d - 1 ↔ d ≡ 0 [MOD 4] := by
  rw [Nat.add_sub_cancel, familyN_sub_one, mul_comm 4 d, mul_dvd_mul_iff_left hd.ne',
    four_dvd_quadratic_iff]

/-- Chinese remainder equivalence: $d \equiv 4 \pmod{12}$ if and only if $d \equiv 1 \pmod 3$ and
$d \equiv 0 \pmod 4$. -/
theorem mod_twelve_iff_mod_three_and_mod_four (d : ℕ) :
    d ≡ 4 [MOD 12] ↔ d ≡ 1 [MOD 3] ∧ d ≡ 0 [MOD 4] := by
  simp only [Nat.ModEq]
  omega

/-- Primality of $d + 1$ and $3d + 1$ automatically forces $d > 0$ and $d$ to be even. -/
theorem pos_and_even_of_prime_factors {d : ℕ}
    (hp1 : (d + 1).Prime) (hp2 : (3 * d + 1).Prime) :
    0 < d ∧ Even d := by
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    exact Nat.not_prime_one hp1
  have hd_even : Even d := by
    rw [Nat.even_iff]
    by_contra hodd
    have hd1 : d % 2 = 1 := by omega
    by_cases hd_eq1 : d = 1
    · subst hd_eq1
      have h4 : ¬ Nat.Prime 4 := by decide
      exact h4 hp2
    · have h2dvd : 2 ∣ d + 1 := by omega
      have heq2 : d + 1 = 2 := (hp1.dvd_iff_eq (by decide)).mp h2dvd
      omega
  exact ⟨hd_pos, hd_even⟩

/-- **Main Theorem (sharpened)**: if $d + 1$, $3d + 1$, and $4d + 1$ are all prime, then
$N = (d + 1)(3d + 1)(4d + 1)$ is a Carmichael number if and only if $d \equiv 4 \pmod{12}$. -/
theorem thm_main_of_prime {d : ℕ}
    (hp1 : (d + 1).Prime) (hp2 : (3 * d + 1).Prime) (hp3 : (4 * d + 1).Prime) :
    IsCarmichael ((d + 1) * (3 * d + 1) * (4 * d + 1)) ↔ d ≡ 4 [MOD 12] := by
  obtain ⟨hd_pos, _⟩ := pos_and_even_of_prime_factors hp1 hp2
  rw [← familyN_def, familyN_def,
    isCarmichael_mul_three_primes hp1 hp2 hp3 (by omega) (by omega) (by omega),
    ← familyN_def, second_factor_sub_one_dvd_iff hd_pos, third_factor_sub_one_dvd_iff hd_pos,
    mod_twelve_iff_mod_three_and_mod_four]
  exact ⟨fun ⟨_, h3, h4⟩ ↦ ⟨h3, h4⟩,
    fun ⟨h3, h4⟩ ↦ ⟨first_factor_sub_one_dvd_familyN_sub_one d, h3, h4⟩⟩

/-- **Main Theorem**: let $d$ be a positive even integer such that $d + 1$, $3d + 1$, and $4d + 1$
are all prime. Then $N = (d + 1)(3d + 1)(4d + 1)$ is a Carmichael number if and only if
$d \equiv 4 \pmod{12}$. -/
theorem thm_main {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    (hp1 : (d + 1).Prime) (hp2 : (3 * d + 1).Prime) (hp3 : (4 * d + 1).Prime) :
    IsCarmichael ((d + 1) * (3 * d + 1) * (4 * d + 1)) ↔ d ≡ 4 [MOD 12] := by
  have h2dvd : 2 ∣ d := even_iff_two_dvd.mp hd_even
  rw [← familyN_def, familyN_def,
    isCarmichael_mul_three_primes hp1 hp2 hp3 (by omega) (by omega) (by omega),
    ← familyN_def, second_factor_sub_one_dvd_iff hd_pos, third_factor_sub_one_dvd_iff hd_pos,
    mod_twelve_iff_mod_three_and_mod_four]
  refine ⟨fun ⟨_, h3, h4⟩ ↦ ⟨h3, h4⟩,
    fun ⟨h3, h4⟩ ↦ ⟨first_factor_sub_one_dvd_familyN_sub_one d, h3, ?_⟩⟩
  rw [Nat.ModEq] at h4 ⊢
  omega

/-! ### Examples (`d = 4, 112, 400`) -/

/-- Example 1 from Table 1 ($d = 4$): $N = 5 \cdot 13 \cdot 17 = 1105$ is a Carmichael number. -/
theorem example_d_eq_4 : familyN 4 = 1105 ∧ IsCarmichael 1105 := by
  have hval : familyN 4 = 1105 := by decide
  refine ⟨hval, ?_⟩
  rw [← hval, familyN_def]
  refine (thm_main (d := 4) (by decide) (by decide) ?_ ?_ ?_).mpr (by decide) <;>
    norm_num

/-- Example 2 from Table 1 ($d = 112$): $N = 113 \cdot 337 \cdot 449 = 17098369$ is a Carmichael
number. -/
theorem example_d_eq_112 : familyN 112 = 17098369 ∧ IsCarmichael 17098369 := by
  have hval : familyN 112 = 17098369 := by decide
  refine ⟨hval, ?_⟩
  rw [← hval, familyN_def]
  refine (thm_main (d := 112) (by decide) (by decide) ?_ ?_ ?_).mpr (by decide) <;>
    norm_num

/-- Example 3 from Table 1 ($d = 400$): $N = 401 \cdot 1201 \cdot 1601 = 771043201$ is a
Carmichael number. -/
theorem example_d_eq_400 : familyN 400 = 771043201 ∧ IsCarmichael 771043201 := by
  have hval : familyN 400 = 771043201 := by decide
  refine ⟨hval, ?_⟩
  rw [← hval, familyN_def]
  refine (thm_main (d := 400) (by decide) (by decide) ?_ ?_ ?_).mpr (by decide) <;>
    norm_num

/-- Combined verification that all three examples in Table 1 ($1105$, $17098369$, and
$771043201$) are Carmichael numbers. -/
theorem table_examples_all :
    IsCarmichael 1105 ∧ IsCarmichael 17098369 ∧ IsCarmichael 771043201 :=
  ⟨example_d_eq_4.2, example_d_eq_112.2, example_d_eq_400.2⟩

/-! ### The special case $d = 2^m$ -/

/-- Algebraic rewrite for $d = 2^m$:
$(2^m + 1)(3 \cdot 2^m + 1)(2^{m+2} + 1) = N(2^m)$. -/
theorem two_pow_familyN_eq (m : ℕ) :
    (2 ^ m + 1) * (3 * 2 ^ m + 1) * (2 ^ (m + 2) + 1) = familyN (2 ^ m) := by
  rw [familyN_def]
  have hpow : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
  rw [hpow]

private lemma two_pow_mod_three_eq (m : ℕ) :
    2 ^ m % 3 = if Even m then 1 else 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs with hk1 hk2 hk3
    · exact False.elim ((Nat.even_add_one.mp hk2) hk1)
    · decide
    · decide
    · exact False.elim (hk3 (Nat.even_add_one.mpr hk1))

private lemma two_pow_mod_three_eq_one_iff (m : ℕ) :
    2 ^ m % 3 = 1 ↔ Even m := by
  rw [two_pow_mod_three_eq]
  split_ifs with h <;> simp [h]

/-- For $m \ge 1$, $2^m \equiv 4 \pmod{12}$ if and only if $m$ is even and $m \ge 2$. -/
theorem two_pow_modEq_four_mod_twelve_iff {m : ℕ} (hm : 1 ≤ m) :
    2 ^ m ≡ 4 [MOD 12] ↔ Even m ∧ 2 ≤ m := by
  rw [mod_twelve_iff_mod_three_and_mod_four, Nat.ModEq, Nat.ModEq,
    Nat.one_mod, Nat.zero_mod, two_pow_mod_three_eq_one_iff]
  constructor
  · rintro ⟨heven, h4⟩
    refine ⟨heven, ?_⟩
    by_contra hlt
    have hm1 : m = 1 := by omega
    subst hm1
    norm_num at h4
  · rintro ⟨heven, hm2⟩
    refine ⟨heven, ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm2
    have hpow : 2 ^ (2 + k) = 4 * 2 ^ k := by ring
    rw [hpow]
    omega

/-- If $m \equiv 2 \pmod 4$, then $5 \mid 2^m + 1$. -/
theorem five_dvd_two_pow_add_one_of_mod_four_eq_two {m : ℕ} (hm : m % 4 = 2) :
    5 ∣ 2 ^ m + 1 := by
  have hdecomp : m = 4 * (m / 4) + 2 := by omega
  rw [hdecomp, pow_add, pow_mul, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- If $m \equiv 0 \pmod 4$, then $5 \mid 2^{m + 2} + 1$. -/
theorem five_dvd_two_pow_add_two_add_one_of_mod_four_eq_zero {m : ℕ} (hm : m % 4 = 0) :
    5 ∣ 2 ^ (m + 2) + 1 :=
  five_dvd_two_pow_add_one_of_mod_four_eq_two (by omega)

/-- **Corollary 2** (equivalence): let $m \ge 1$ and suppose that $2^m + 1$, $3 \cdot 2^m + 1$,
and $2^{m+2} + 1$ are all prime. Then $N = (2^m + 1)(3 \cdot 2^m + 1)(2^{m+2} + 1)$ is a
Carmichael number if and only if $m = 2$. -/
theorem cor_power_two_iff {m : ℕ} (hm : 1 ≤ m)
    (hp1 : (2 ^ m + 1).Prime) (hp2 : (3 * 2 ^ m + 1).Prime)
    (hp3 : (2 ^ (m + 2) + 1).Prime) :
    IsCarmichael ((2 ^ m + 1) * (3 * 2 ^ m + 1) * (2 ^ (m + 2) + 1)) ↔ m = 2 := by
  have hd_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hd_even : Even (2 ^ m) :=
    (Nat.even_pow (n := m) (m := 2)).mpr ⟨even_two, by omega⟩
  have hp3' : (4 * 2 ^ m + 1).Prime := by
    have hpow : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
    rwa [← hpow]
  rw [two_pow_familyN_eq, familyN_def, thm_main hd_pos hd_even hp1 hp2 hp3',
    two_pow_modEq_four_mod_twelve_iff hm]
  constructor
  · rintro ⟨heven, hm2⟩
    by_contra hne2
    have hgt2 : 2 < m := by omega
    have hmod2 : m % 2 = 0 := Nat.even_iff.mp heven
    have hmod4 : m % 4 = 2 ∨ m % 4 = 0 := by omega
    rcases hmod4 with h42 | h40
    · have h5dvd := five_dvd_two_pow_add_one_of_mod_four_eq_two h42
      have hgt5 : 5 < 2 ^ m + 1 := by
        have h16 : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have heq5 : 2 ^ m + 1 = 5 :=
        (hp1.dvd_iff_eq (by decide)).mp h5dvd
      omega
    · have h5dvd := five_dvd_two_pow_add_two_add_one_of_mod_four_eq_zero h40
      have hgt5 : 5 < 2 ^ (m + 2) + 1 := by
        have h64 : 2 ^ 6 ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have heq5 : 2 ^ (m + 2) + 1 = 5 :=
        (hp3.dvd_iff_eq (by decide)).mp h5dvd
      omega
  · rintro rfl
    exact ⟨even_two, le_rfl⟩

/-- **Corollary 2** (full statement): let $m \ge 1$ and suppose that $2^m + 1$, $3 \cdot 2^m + 1$,
and $2^{m+2} + 1$ are all prime. Then $N = (2^m + 1)(3 \cdot 2^m + 1)(2^{m+2} + 1)$ is a
Carmichael number if and only if $m = 2$, in which case $N = 1105$. -/
theorem cor_power_two {m : ℕ} (hm : 1 ≤ m)
    (hp1 : (2 ^ m + 1).Prime) (hp2 : (3 * 2 ^ m + 1).Prime)
    (hp3 : (2 ^ (m + 2) + 1).Prime) :
    (IsCarmichael ((2 ^ m + 1) * (3 * 2 ^ m + 1) * (2 ^ (m + 2) + 1)) ↔ m = 2) ∧
      (m = 2 → (2 ^ m + 1) * (3 * 2 ^ m + 1) * (2 ^ (m + 2) + 1) = 1105) :=
  ⟨cor_power_two_iff hm hp1 hp2 hp3, fun h ↦ by subst h; decide⟩

end Papers.arxiv_2610_24042
