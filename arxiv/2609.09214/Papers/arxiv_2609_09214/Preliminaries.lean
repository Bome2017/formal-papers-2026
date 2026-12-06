module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pagdame Tiebekabe, "The Diophantine
   equation $p^{x}+6^{y}=z^{2n}$: a complete solution for half of the primes", arXiv:2609.09214
   (v1), https://arxiv.org/abs/2609.09214. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import PaperLib.NumberTheory.ExponentialEquation.Catalan
public import PaperLib.NumberTheory.Cyclotomic.Zsigmondy

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries for $p^x + 6^y = z^{2n}$ (`arXiv:2609.09214v1`, Section 2)

This module formalizes Section 2 (`\label{sec:prelim}`) of Pagdame Tiebekabe,
*The Diophantine equation $p^{x}+6^{y}=z^{2n}$: a complete solution for half of the primes*
(`arXiv:2609.09214v1`):

1. **Residue-class characterization of $\left(\frac{6}{p}\right)$**
   (`legendreSym_six_eq_neg_one_iff`, `legendreSym_six_eq_one_iff`): for a prime $p \ge 5$,
   $\left(\frac{6}{p}\right) = -1$ iff $p \equiv 7, 11, 13, 17 \pmod{24}$, and
   $\left(\frac{6}{p}\right) = 1$ iff $p \equiv 1, 5, 19, 23 \pmod{24}$.
2. **Mihăilescu's theorem and the base-$6$ Catalan obstruction** (`mihailescu_catalan_int`,
   `no_catalan_with_base_six`): derived from `Nat.mihailescu_catalan` in
   `PaperLib.NumberTheory.ExponentialEquation.Catalan`, showing $z^n \ne 6^m + 1$ for
   $n \ge 2$ and $m \ge 1$.
3. **Zsigmondy's primitive prime divisor theorem** (`exists_primitive_prime_divisor_pow_sub_one`):
   derived from `Nat.exists_isZsigmondyPrime_of_three_le` in
   `PaperLib.NumberTheory.Cyclotomic.Zsigmondy`.
4. **Elementary congruence and consecutive-factor lemmas** (`five_dvd_three_pow_sub_two_pow`,
   `no_consecutive_two_three_pow`, `two_mul_six_pow_add_one_modEq_24`).

## Main declarations

- `Papers.«arxiv-2609.09214».legendreSym_six_eq_neg_one_iff`
- `Papers.«arxiv-2609.09214».legendreSym_six_eq_one_iff`
- `Papers.«arxiv-2609.09214».five_le_of_legendreSym_six_eq_neg_one`
- `Papers.«arxiv-2609.09214».mihailescu_catalan_int`
- `Papers.«arxiv-2609.09214».no_catalan_with_base_six`
- `Papers.«arxiv-2609.09214».exists_primitive_prime_divisor_pow_sub_one`
- `Papers.«arxiv-2609.09214».five_dvd_three_pow_sub_two_pow`
- `Papers.«arxiv-2609.09214».no_consecutive_two_three_pow`
- `Papers.«arxiv-2609.09214».two_mul_six_pow_add_one_modEq_24`

## Source correspondence

- `Tiebekabe-Diophantine-px-6y-z2n.tex`, Section 2 (`\label{sec:prelim}`):
  - Lemma 2.1 (`\label{lem:classes}`): `legendreSym_six_eq_neg_one_iff`,
    `legendreSym_six_eq_one_iff`, `five_le_of_legendreSym_six_eq_neg_one`.
  - Theorem 2.2 (`\label{thm:catalan}`): `mihailescu_catalan_int`, `no_catalan_with_base_six`.
  - Theorem 2.3 (`\label{thm:zsigmondy}`): `exists_primitive_prime_divisor_pow_sub_one`.
  - Lemma 2.4 (`\label{lem:mod5}`): `five_dvd_three_pow_sub_two_pow`.
  - Lemma 2.5 (`\label{lem:consecutive}`): `no_consecutive_two_three_pow`.
  - Lemma 2.6 (`\label{lem:mod24}`): `two_mul_six_pow_add_one_modEq_24`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_09214

/-! ### 1. Legendre Symbol $\left(\frac{6}{p}\right)$ Modulo $24$ (`\label{lem:classes}`) -/

private lemma legendreSym_six_eq_formula {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    legendreSym p 6 =
      ZMod.χ₈ p * ((-1) ^ (p / 2) * legendreSym 3 ((p % 3 : ℕ) : ℤ)) := by
  have hp2 : p ≠ 2 := by omega
  have h6 : (6 : ℤ) = 2 * 3 := by norm_num
  have hqr : legendreSym 3 (p : ℤ) = (-1) ^ (p / 2 * (3 / 2)) * legendreSym p 3 :=
    legendreSym.quadratic_reciprocity' hp2 (by decide : 3 ≠ 2)
  have hdiv : 3 / 2 = 1 := by decide
  rw [hdiv, mul_one] at hqr
  have hsq : ((-1 : ℤ) ^ (p / 2)) * ((-1 : ℤ) ^ (p / 2)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hmodZ : (p : ℤ) % ((3 : ℕ) : ℤ) = ((p % 3 : ℕ) : ℤ) := by exact_mod_cast rfl
  have hleg3 : legendreSym p 3 = (-1) ^ (p / 2) * legendreSym 3 ((p % 3 : ℕ) : ℤ) := by
    calc legendreSym p 3 = 1 * legendreSym p 3 := (one_mul _).symm
      _ = ((-1 : ℤ) ^ (p / 2) * (-1 : ℤ) ^ (p / 2)) * legendreSym p 3 := by rw [hsq]
      _ = (-1 : ℤ) ^ (p / 2) * ((-1 : ℤ) ^ (p / 2) * legendreSym p 3) := by ring
      _ = (-1 : ℤ) ^ (p / 2) * legendreSym 3 (p : ℤ) := by rw [← hqr]
      _ = (-1 : ℤ) ^ (p / 2) * legendreSym 3 ((p : ℤ) % ((3 : ℕ) : ℤ)) := by
            rw [legendreSym.mod 3 (p : ℤ)]
      _ = (-1 : ℤ) ^ (p / 2) * legendreSym 3 ((p % 3 : ℕ) : ℤ) := by rw [hmodZ]
  rw [h6, legendreSym.mul, legendreSym.at_two hp2, hleg3]

private lemma coprime_24_of_prime_five_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨
      p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by
  have h2 : ¬ 2 ∣ p := fun h ↦ by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have h3 : ¬ 3 ∣ p := fun h ↦ by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  omega

private lemma legendreSym_six_reduce_mod24 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    legendreSym p 6 =
      (if (p % 24) % 2 = 0 then 0
       else if (p % 24) % 8 = 1 ∨ (p % 24) % 8 = 7 then 1 else -1) *
        ((-1) ^ ((p % 24) / 2) * legendreSym 3 (((p % 24) % 3 : ℕ) : ℤ)) := by
  rw [legendreSym_six_eq_formula hp5, ZMod.χ₈_nat_eq_if_mod_eight]
  have hmod2 : p % 2 = (p % 24) % 2 := by omega
  have hmod8 : p % 8 = (p % 24) % 8 := by omega
  have hmod3 : p % 3 = (p % 24) % 3 := by omega
  have hpar : (-1 : ℤ) ^ (p / 2) = (-1 : ℤ) ^ ((p % 24) / 2) := by
    have hdiv2 : p / 2 = 12 * (p / 24) + (p % 24) / 2 := by omega
    rw [hdiv2, pow_add, show 12 * (p / 24) = 2 * (6 * (p / 24)) by omega, pow_mul]
    norm_num
  rw [hmod2, hmod8, hpar, hmod3]

/-- **Lemma 2.1 (`\label{lem:classes}`, non-residue case)**: for a prime $p \ge 5$,
$\left(\frac{6}{p}\right) = -1$ if and only if $p \equiv 7, 11, 13,$ or $17 \pmod{24}$. -/
theorem legendreSym_six_eq_neg_one_iff {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    legendreSym p 6 = -1 ↔ p % 24 = 7 ∨ p % 24 = 11 ∨ p % 24 = 13 ∨ p % 24 = 17 := by
  have hp : p.Prime := Fact.out
  rw [legendreSym_six_reduce_mod24 hp5]
  rcases coprime_24_of_prime_five_le hp hp5 with
    h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- **Lemma 2.1 (`\label{lem:classes}`, residue case)**: for a prime $p \ge 5$,
$\left(\frac{6}{p}\right) = 1$ if and only if $p \equiv 1, 5, 19,$ or $23 \pmod{24}$. -/
theorem legendreSym_six_eq_one_iff {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    legendreSym p 6 = 1 ↔ p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 19 ∨ p % 24 = 23 := by
  have hp : p.Prime := Fact.out
  rw [legendreSym_six_reduce_mod24 hp5]
  rcases coprime_24_of_prime_five_le hp hp5 with
    h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- Any prime $p$ with $\left(\frac{6}{p}\right) = -1$ satisfies $p \ge 5$. -/
theorem five_le_of_legendreSym_six_eq_neg_one {p : ℕ} [Fact p.Prime]
    (hleg : legendreSym p 6 = -1) : 5 ≤ p := by
  rcases Nat.Prime.eq_two_or_odd (Fact.out : Nat.Prime p) with rfl | hodd
  · have h0 : legendreSym 2 6 = 0 := (legendreSym.eq_zero_iff 2 6).mpr rfl
    rw [h0] at hleg
    exact absurd hleg (by decide)
  · by_cases hp3 : p = 3
    · subst hp3
      have h0 : legendreSym 3 6 = 0 := (legendreSym.eq_zero_iff 3 6).mpr rfl
      rw [h0] at hleg
      exact absurd hleg (by decide)
    · have h2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
      omega

/-! ### 2. Mihăilescu's Theorem and Base-$6$ Catalan Obstruction (`\label{thm:catalan}`) -/

/-- **Theorem 2.2 (`\label{thm:catalan}`, Mihăilescu 2004)**: the only solution of
$u^r - v^s = 1$ in integers $u, v, r, s$ with $\min\{u, v, r, s\} > 1$ is
$(u, v, r, s) = (3, 2, 2, 3)$. Derived directly from `Nat.mihailescu_catalan`. -/
theorem mihailescu_catalan_int {u v r s : ℤ} (hmin : 1 < min (min u v) (min r s))
    (heq : u ^ r.toNat - v ^ s.toNat = 1) :
    u = 3 ∧ v = 2 ∧ r = 2 ∧ s = 3 := by
  have hu : 1 < u := lt_of_lt_of_le hmin (le_trans (min_le_left _ _) (min_le_left _ _))
  have hv : 1 < v := lt_of_lt_of_le hmin (le_trans (min_le_left _ _) (min_le_right _ _))
  have hr : 1 < r := lt_of_lt_of_le hmin (le_trans (min_le_right _ _) (min_le_left _ _))
  have hs : 1 < s := lt_of_lt_of_le hmin (le_trans (min_le_right _ _) (min_le_right _ _))
  have huN : 1 < u.toNat := by
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg (by omega)]; exact hu
  have hvN : 1 < v.toNat := by
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg (by omega)]; exact hv
  have hrN : 1 < r.toNat := by
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg (by omega)]; exact hr
  have hsN : 1 < s.toNat := by
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg (by omega)]; exact hs
  have heqN : u.toNat ^ r.toNat = v.toNat ^ s.toNat + 1 := by
    have hcast : ((u.toNat : ℤ) ^ r.toNat - (v.toNat : ℤ) ^ s.toNat = 1) := by
      simpa [Int.toNat_of_nonneg (by omega : 0 ≤ u),
        Int.toNat_of_nonneg (by omega : 0 ≤ v)] using heq
    have hZ : (u.toNat : ℤ) ^ r.toNat = (v.toNat : ℤ) ^ s.toNat + 1 := by linarith
    exact_mod_cast hZ
  obtain ⟨hu3, hv2, hr2, hs3⟩ := Nat.mihailescu_catalan huN hvN hrN hsN heqN
  have hu_eq : u = 3 := by
    have := congrArg (Nat.cast (R := ℤ)) hu3
    rwa [Int.toNat_of_nonneg (by omega)] at this
  have hv_eq : v = 2 := by
    have := congrArg (Nat.cast (R := ℤ)) hv2
    rwa [Int.toNat_of_nonneg (by omega)] at this
  have hr_eq : r = 2 := by
    have := congrArg (Nat.cast (R := ℤ)) hr2
    rwa [Int.toNat_of_nonneg (by omega)] at this
  have hs_eq : s = 3 := by
    have := congrArg (Nat.cast (R := ℤ)) hs3
    rwa [Int.toNat_of_nonneg (by omega)] at this
  exact ⟨hu_eq, hv_eq, hr_eq, hs_eq⟩

/-- Application of Mihăilescu's theorem in Section 4.2: for $n \ge 2$ and $m \ge 1$, the
equation $z^n - 6^m = 1$ has no solution in positive integers $z$. -/
theorem no_catalan_with_base_six {z n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    z ^ n ≠ 6 ^ m + 1 := by
  intro heq
  by_cases hm1 : m = 1
  · subst hm1
    have hz_ge : 3 ≤ z := by
      by_contra hlt
      by_cases hz0 : z = 0
      · subst hz0; rw [zero_pow (by omega)] at heq; omega
      · by_cases hz1 : z = 1
        · subst hz1; rw [one_pow] at heq; omega
        · have hz2 : z = 2 := by omega
          subst hz2
          by_cases hn2 : n = 2
          · subst hn2; norm_num at heq
          · have hn3 : 3 ≤ n := by omega
            have h8 : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn3
            linarith
    have h9 : 3 ^ 2 ≤ z ^ n :=
      (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hn).trans (Nat.pow_le_pow_left hz_ge n)
    linarith
  · have hm2 : 2 ≤ m := by omega
    have hz2 : 1 < z := by
      by_contra hle
      by_cases hz0 : z = 0
      · subst hz0
        rw [zero_pow (by omega)] at heq
        have hpos : 0 < 6 ^ m := by positivity
        linarith
      · have hz1 : z = 1 := by omega
        subst hz1; rw [one_pow] at heq
        have hpos : 0 < 6 ^ m := by positivity
        linarith
    obtain ⟨_, h62, _, _⟩ :=
      Nat.mihailescu_catalan hz2 (by decide : 1 < 6) (by omega : 1 < n) (by omega : 1 < m) heq
    omega

/-! ### 3. Zsigmondy's Theorem (`\label{thm:zsigmondy}`) -/

/-- **Theorem 2.3 (`\label{thm:zsigmondy}`, Zsigmondy 1892, unit-subtrahend form)**: for every
integer $a \ge 3$ and every exponent $r \ge 3$, $a^r - 1$ admits a prime divisor $\ell$ that
does not divide $a^k - 1$ for any $1 \le k < r$, and any such prime divisor satisfies
$\ell \equiv 1 \pmod{r}$. Derived directly from `Nat.exists_isZsigmondyPrime_of_three_le`. -/
theorem exists_primitive_prime_divisor_pow_sub_one {a r : ℕ} (ha : 3 ≤ a) (hr : 3 ≤ r) :
    ∃ l : ℕ, l.Prime ∧ l ∣ a ^ r - 1 ∧
      (∀ k : ℕ, 1 ≤ k → k < r → ¬ l ∣ a ^ k - 1) ∧ r ∣ l - 1 := by
  obtain ⟨l, hl⟩ := Nat.exists_isZsigmondyPrime_of_three_le ha hr
  exact ⟨l, hl.prime, hl.dvd, fun k hk1 hkr ↦ hl.not_dvd_of_lt hk1 hkr, hl.dvd_sub_one⟩

/-! ### 4. Modular & Factorization Lemmas (`\label{lem:mod5}`, `\label{lem:consecutive}`,
`\label{lem:mod24}`) -/

/-- **Lemma 2.4 (`\label{lem:mod5}`)**: for every odd integer $y \ge 3$,
$5 \mid 3^y - 2^{y - 2}$. -/
theorem five_dvd_three_pow_sub_two_pow {y : ℕ} (hy3 : 3 ≤ y) (hy_odd : Odd y) :
    5 ∣ 3 ^ y - 2 ^ (y - 2) := by
  obtain ⟨k, rfl⟩ := hy_odd
  have hk1 : 1 ≤ k := by omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1
  have hsub : 2 * (1 + d) + 1 - 2 = 2 * d + 1 := by omega
  rw [hsub]
  have hle : 2 ^ (2 * d + 1) ≤ 3 ^ (2 * (1 + d) + 1) := by
    calc 2 ^ (2 * d + 1) ≤ 2 ^ (2 * (1 + d) + 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 3 ^ (2 * (1 + d) + 1) := Nat.pow_le_pow_left (by decide) _
  rw [← Int.natCast_dvd_natCast, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]
  have h1 : ((3 : ℕ) : ℤ) ^ (2 * (1 + d) + 1) - ((2 : ℕ) : ℤ) ^ (2 * d + 1) =
      3 * 9 ^ (d + 1) - 2 * 4 ^ d := by
    have hexp1 : 2 * (1 + d) + 1 = 2 * (d + 1) + 1 := by omega
    have h2d : ((2 : ℕ) : ℤ) ^ (2 * d) = 4 ^ d := by rw [pow_mul]; norm_num
    rw [hexp1, pow_add, pow_add, pow_mul, h2d]
    norm_num
    ring
  rw [h1]
  have h9 : (9 : ℤ) ^ (d + 1) ≡ (-1 : ℤ) ^ (d + 1) [ZMOD 5] :=
    (by decide : (9 : ℤ) ≡ -1 [ZMOD 5]).pow (d + 1)
  have h4 : (4 : ℤ) ^ d ≡ (-1 : ℤ) ^ d [ZMOD 5] :=
    (by decide : (4 : ℤ) ≡ -1 [ZMOD 5]).pow d
  have hcomb : 3 * (9 : ℤ) ^ (d + 1) - 2 * (4 : ℤ) ^ d ≡
      3 * (-1 : ℤ) ^ (d + 1) - 2 * (-1 : ℤ) ^ d [ZMOD 5] :=
    (h9.mul_left 3).sub (h4.mul_left 2)
  have hzero : 3 * (-1 : ℤ) ^ (d + 1) - 2 * (-1 : ℤ) ^ d = -5 * (-1 : ℤ) ^ d := by
    rw [pow_succ']
    ring
  rw [hzero] at hcomb
  exact Int.dvd_of_emod_eq_zero
    (hcomb.trans (Int.modEq_zero_iff_dvd.mpr ⟨-((-1 : ℤ) ^ d), by ring⟩))

/-- **Lemma 2.5 (`\label{lem:consecutive}`)**: there is no pair $(T, m)$ of integers with
$T \ge 2$ and $m \ge 1$ such that $(T - 1)(T + 1) = 2^{m + 1} 3^m$. -/
theorem no_consecutive_two_three_pow {T m : ℕ} (hT : 2 ≤ T) (hm : 1 ≤ m) :
    (T - 1) * (T + 1) ≠ 2 ^ (m + 1) * 3 ^ m := by
  intro heq
  have hT_odd : Odd T := by
    by_contra hnot
    obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hnot
    have hodd_prod : Odd ((k + k - 1) * (k + k + 1)) := by
      refine Odd.mul ⟨k - 1, by omega⟩ ⟨k, by omega⟩
    have heven_rhs : Even (2 ^ (m + 1) * 3 ^ m) := by
      refine Even.mul_right ?_ _
      rw [pow_succ']
      exact even_two_mul _
    exact Nat.not_even_iff_odd.mpr hodd_prod (heq ▸ heven_rhs)
  obtain ⟨u, hu⟩ : ∃ u, T - 1 = 2 * u := by
    obtain ⟨k, rfl⟩ := hT_odd
    exact ⟨k, by omega⟩
  have hv : T + 1 = 2 * (u + 1) := by omega
  have hprod4 : 4 * (u * (u + 1)) = 4 * (2 ^ (m - 1) * 3 ^ m) := by
    have hpow : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
      have hm_eq : m + 1 = 2 + (m - 1) := by omega
      rw [hm_eq, pow_add]
      norm_num
    calc 4 * (u * (u + 1)) = (2 * u) * (2 * (u + 1)) := by ring
      _ = (T - 1) * (T + 1) := by rw [← hu, ← hv]
      _ = 2 ^ (m + 1) * 3 ^ m := heq
      _ = 4 * (2 ^ (m - 1) * 3 ^ m) := by rw [hpow]; ring
  have huv : u * (u + 1) = 2 ^ (m - 1) * 3 ^ m := Nat.mul_left_cancel (by decide : 0 < 4) hprod4
  have hcop : Nat.Coprime u (u + 1) := by simp
  have h2_or_3 : ∀ d : ℕ, d ∣ 2 ^ (m - 1) * 3 ^ m → d.Coprime (2 ^ (m - 1) * 3 ^ m / d) →
      d = 1 ∨ d = 2 ^ (m - 1) ∨ d = 3 ^ m ∨ d = 2 ^ (m - 1) * 3 ^ m := by
    intro d hdvd hcop_d
    by_cases h2d : 2 ∣ d
    · by_cases h3d : 3 ∣ d
      · right; right; right
        have h2_not : ¬ 2 ∣ 2 ^ (m - 1) * 3 ^ m / d := fun h ↦
          Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two, h2d, h⟩ hcop_d
        have h3_not : ¬ 3 ∣ 2 ^ (m - 1) * 3 ^ m / d := fun h ↦
          Nat.Prime.not_coprime_iff_dvd.mpr ⟨3, Nat.prime_three, h3d, h⟩ hcop_d
        have hq1 : 2 ^ (m - 1) * 3 ^ m / d = 1 := by
          by_contra hne1
          obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
          have hq_dvd_prod : q ∣ 2 ^ (m - 1) * 3 ^ m :=
            dvd_trans hq_dvd (Nat.div_dvd_of_dvd hdvd)
          rcases (Nat.Prime.dvd_mul hq_prime).mp hq_dvd_prod with hq2 | hq3
          · have hq_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp
              (hq_prime.dvd_of_dvd_pow hq2)
            exact h2_not (hq_eq ▸ hq_dvd)
          · have hq_eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_three).mp
              (hq_prime.dvd_of_dvd_pow hq3)
            exact h3_not (hq_eq ▸ hq_dvd)
        calc d = d * (2 ^ (m - 1) * 3 ^ m / d) := by rw [hq1, mul_one]
          _ = 2 ^ (m - 1) * 3 ^ m := Nat.mul_div_cancel' hdvd
      · right; left
        have hcop3 : Nat.Coprime d (3 ^ m) :=
          (Nat.prime_three.coprime_iff_not_dvd.mpr h3d).symm.pow_right m
        have hd_dvd2 : d ∣ 2 ^ (m - 1) := hcop3.dvd_of_dvd_mul_right hdvd
        have h2_not : ¬ 2 ∣ 2 ^ (m - 1) / d := by
          intro h
          have h' : 2 ∣ 2 ^ (m - 1) * 3 ^ m / d := by
            rw [Nat.mul_div_right_comm hd_dvd2]
            exact dvd_mul_of_dvd_left h _
          exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two, h2d, h'⟩ hcop_d
        have hq1 : 2 ^ (m - 1) / d = 1 := by
          by_contra hne1
          obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
          have hq_dvd2 : q ∣ 2 ^ (m - 1) :=
            dvd_trans hq_dvd (Nat.div_dvd_of_dvd hd_dvd2)
          have hq_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp
            (hq_prime.dvd_of_dvd_pow hq_dvd2)
          exact h2_not (hq_eq ▸ hq_dvd)
        calc d = d * (2 ^ (m - 1) / d) := by rw [hq1, mul_one]
          _ = 2 ^ (m - 1) := Nat.mul_div_cancel' hd_dvd2
    · by_cases h3d : 3 ∣ d
      · right; right; left
        have hcop2 : Nat.Coprime d (2 ^ (m - 1)) :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm.pow_right (m - 1)
        have hd_dvd3 : d ∣ 3 ^ m := hcop2.dvd_of_dvd_mul_left hdvd
        have h3_not : ¬ 3 ∣ 3 ^ m / d := by
          intro h
          have h' : 3 ∣ 2 ^ (m - 1) * 3 ^ m / d := by
            rw [Nat.mul_div_assoc _ hd_dvd3]
            exact dvd_mul_of_dvd_right h _
          exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨3, Nat.prime_three, h3d, h'⟩ hcop_d
        have hq1 : 3 ^ m / d = 1 := by
          by_contra hne1
          obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
          have hq_dvd3 : q ∣ 3 ^ m :=
            dvd_trans hq_dvd (Nat.div_dvd_of_dvd hd_dvd3)
          have hq_eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_three).mp
            (hq_prime.dvd_of_dvd_pow hq_dvd3)
          exact h3_not (hq_eq ▸ hq_dvd)
        calc d = d * (3 ^ m / d) := by rw [hq1, mul_one]
          _ = 3 ^ m := Nat.mul_div_cancel' hd_dvd3
      · left
        by_contra hne1
        obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
        have hq_dvd_prod : q ∣ 2 ^ (m - 1) * 3 ^ m := dvd_trans hq_dvd hdvd
        rcases (Nat.Prime.dvd_mul hq_prime).mp hq_dvd_prod with hq2 | hq3
        · have hq_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp
            (hq_prime.dvd_of_dvd_pow hq2)
          exact h2d (hq_eq ▸ hq_dvd)
        · have hq_eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_three).mp
            (hq_prime.dvd_of_dvd_pow hq3)
          exact h3d (hq_eq ▸ hq_dvd)
  have hu_pos : 0 < u := by omega
  have hcop_div : u.Coprime (2 ^ (m - 1) * 3 ^ m / u) := by
    rw [← huv, Nat.mul_div_cancel_left _ hu_pos]
    exact hcop
  rcases h2_or_3 u ⟨u + 1, huv.symm⟩ hcop_div with hu1 | hu2 | hu3 | hu_all
  · rw [hu1, one_mul] at huv
    have h3_dvd : 3 ∣ 2 := by
      have : 3 ∣ 2 ^ (m - 1) * 3 ^ m := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
      rw [← huv] at this
      exact this
    omega
  · rw [hu2] at huv
    have h3m_eq : 3 ^ m = 2 ^ (m - 1) + 1 :=
      (Nat.mul_left_cancel (by positivity : 0 < 2 ^ (m - 1)) huv).symm
    by_cases hm1 : m = 1
    · subst hm1; norm_num at h3m_eq
    · have hm2 : 2 ≤ m := by omega
      have hpow2 : 2 ^ (m - 1) ≤ 3 ^ (m - 1) := Nat.pow_le_pow_left (by decide) (m - 1)
      have hpow3 : 3 ^ m = 3 * 3 ^ (m - 1) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        nth_rw 1 [hm_eq]; ring
      have h3_ge : 3 ≤ 3 ^ (m - 1) := le_self_pow₀ (by decide) (by omega)
      omega
  · rw [hu3] at huv
    rw [mul_comm (2 ^ (m - 1)) (3 ^ m)] at huv
    have h2m_eq : 2 ^ (m - 1) = 3 ^ m + 1 :=
      (Nat.mul_left_cancel (by positivity : 0 < 3 ^ m) huv).symm
    have hle : 2 ^ (m - 1) ≤ 3 ^ m := by
      calc 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ 3 ^ m := Nat.pow_le_pow_left (by decide) m
    omega
  · have hu1_eq : u + 1 = 1 := by
      apply Nat.mul_left_cancel (by positivity : 0 < 2 ^ (m - 1) * 3 ^ m)
      calc (2 ^ (m - 1) * 3 ^ m) * (u + 1) = u * (u + 1) := by rw [← hu_all]
        _ = 2 ^ (m - 1) * 3 ^ m := huv
        _ = (2 ^ (m - 1) * 3 ^ m) * 1 := (mul_one _).symm
    omega

/-- **Lemma 2.6 (`\label{lem:mod24}`)**: if $m \ge 2$ is an integer and $p = 2 \cdot 6^m + 1$
is prime, then $p \equiv 1 \pmod{24}$ and in particular $\left(\frac{6}{p}\right) = 1$. -/
theorem two_mul_six_pow_add_one_modEq_24 {m p : ℕ} [Fact p.Prime] (hm : 2 ≤ m)
    (hp_eq : p = 2 * 6 ^ m + 1) :
    p % 24 = 1 ∧ legendreSym p 6 = 1 := by
  have hm_split : m = (m - 2) + 2 := by omega
  have h24_dvd : 24 ∣ 2 * 6 ^ m := by
    rw [hm_split, pow_add]
    exact ⟨6 ^ (m - 2) * 3, by ring⟩
  have hmod24 : p % 24 = 1 := by
    obtain ⟨k, hk⟩ := h24_dvd
    omega
  have hp5 : 5 ≤ p := by
    have : 6 ^ 2 ≤ 6 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  exact ⟨hmod24, (legendreSym_six_eq_one_iff hp5).mpr (Or.inl hmod24)⟩

end Papers.arxiv_2609_09214

end
