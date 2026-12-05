module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurab Bardhan, Nipen Saikia, "Analytic
   proofs of Andrews-Bachraoui identities related to two-color partitions with evens in one
   color", arXiv:2607.07079, https://arxiv.org/abs/2607.07079. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Basic
public import Papers.arxiv_2607_07079.Partitions
public import Papers.arxiv_2607_07079.Preliminaries

/-!
# Modulo-8 Congruences for Odd-Indexed Two-Color Partitions

Formalization of the odd-argument modulo-$8$ congruences in Section 4 of Gaurab Bardhan and
Nipen Saikia, *"Analytic proofs of Andrews-Bachraoui identities related to two-color partitions
with evens in one color"* (`arXiv:2607.07079`), covering $F_0(4n+1)$, $F_1(4n+1)$, $F_0(4n+3)$,
and $F_1(4n+3)$.

## Main declarations

* Pronic indicator and Jacobi divisor sum: `pronicIndicator`, `pronicIndicator_def`,
  `pronicIndicator_eq_one_iff`, `pronicIndicator_eq_zero_iff`,
  `pronicIndicator_eq_one_iff_isSquare`, `jacobiDivisorSum`, `jacobiDivisorSum_def`,
  `even_jacobiDivisorSum`, `jacobiDivisorSum_mod_four_zero_or_two`.
* Generating-function $2$-dissections and mod-$8$ reductions:
  `evenRedSeries_two_mul_add_one_mul`, `evenRedSeries_four_mul_add_one_mul`,
  `evenRedSeries_four_mul_add_three_mul`, `evenRedSeries_four_mul_add_one_zmod_eight`,
  `evenRedCount_four_mul_add_one_eq_sum_r2_zmod_eight`,
  `evenRedSeries_four_mul_add_three_zmod_eight`.
* Divisor parity and pronic representation sets: `r2_zmod_eight`, `pronicOddSqSet`,
  `pronicSqSet`, `pronicTwoSqSet`, `evenRedCount_four_mul_add_one_zmod_eight_eq_pronicOddSqSet`,
  `card_pronicOddSqSet_eq_add`, `r2_four_mul_add_one_eq_pronicSqSet`,
  `r12_four_mul_add_one_eq_pronicTwoSqSet`, `two_mul_card_pronicSqSet`,
  `two_mul_card_pronicTwoSqSet`, `two_mul_card_pronicOddSqSet`.
* Congruences for $F_0(4n+1)$ and $F_1(4n+1)$ modulo $8$:
  `evenRedCount_four_mul_add_one_mod_eight`, `oddRedCount_four_mul_add_one_mod_eight`,
  `evenRedCount_four_mul_add_one_cases_mod_eight`, `oddRedCount_four_mul_add_one_cases_mod_eight`,
  `evenRedCount_four_mul_add_one_modEq_zero_iff`, `oddRedCount_four_mul_add_one_modEq_zero_iff`.
* Congruences for $F_0(4n+3)$ and $F_1(4n+3)$ modulo $8$: `pentagonalReprSet`,
  `mem_pentagonalReprSet_iff`, `evenRedCount_four_mul_add_three_mod_eight`,
  `oddRedCount_four_mul_add_three_mod_eight`, `evenRedCount_four_mul_add_three_mod_eight_parity`,
  `evenRedCount_four_mul_add_three_mod_eight_of_odd`,
  `evenRedCount_four_mul_add_three_mod_eight_of_even`,
  `oddRedCount_four_mul_add_three_mod_eight_parity`.
* Concrete non-vacuity witnesses: `odd_mod_eight_witnesses`.

## Source correspondence

Section 4 of `2-color-ident.tex` (`arXiv:2607.07079`):
definitions `\eqref{e1}` (`pronicIndicator`) and `\eqref{fg2}` (`jacobiDivisorSum`);
dissections `\eqref{e24}` (`evenRedSeries_two_mul_add_one_mul`), `\eqref{e26}`
(`evenRedSeries_four_mul_add_one_mul`), `\eqref{A24}` (`evenRedSeries_four_mul_add_three_mul`),
`\eqref{phps}` (`evenRedSeries_four_mul_add_one_zmod_eight`), `\eqref{fg8}`
(`evenRedCount_four_mul_add_one_eq_sum_r2_zmod_eight`), `\eqref{fg11}` (`r2_zmod_eight`),
`\eqref{fg12}` (`evenRedCount_four_mul_add_one_zmod_eight_eq_pronicOddSqSet`), `\eqref{fg15}`--
`\eqref{fg17}` (`pronicSqSet`, `pronicTwoSqSet`, `card_pronicOddSqSet_eq_add`), `\eqref{ha8}`
(`r2_four_mul_add_one_eq_pronicSqSet`), `\eqref{fg21}` (`two_mul_card_pronicSqSet`),
`\eqref{fg23}` (`r12_four_mul_add_one_eq_pronicTwoSqSet`), `\eqref{fg25}`
(`two_mul_card_pronicTwoSqSet`), `\eqref{fg26}` (`two_mul_card_pronicOddSqSet`),
`\eqref{fg3}`--`\eqref{fg4}` (`evenRedCount_four_mul_add_one_mod_eight`,
`oddRedCount_four_mul_add_one_mod_eight`, `evenRedCount_four_mul_add_one_cases_mod_eight`,
`oddRedCount_four_mul_add_one_cases_mod_eight`), the characterization of $8 \mid F_i(4n+1)$
(`evenRedCount_four_mul_add_one_modEq_zero_iff`, `oddRedCount_four_mul_add_one_modEq_zero_iff`),
`\eqref{A25}` (`evenRedSeries_four_mul_add_three_zmod_eight`), and `\eqref{new1}`--`\eqref{new2}`
(`evenRedCount_four_mul_add_three_mod_eight`, `evenRedCount_four_mul_add_three_mod_eight_parity`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_07079

open PowerSeries

/-! ### Part 1: Pronic Indicator $\varepsilon(n)$ and Jacobi Divisor Sum $\mathcal{D}(n)$ -/

section PronicAndJacobi

/-- Indicator $\varepsilon(n)$ equal to `1` if $n = a(a+1)$ for some $a \in \mathbb{N}$ and `0`
otherwise. -/
def pronicIndicator (n : ℕ) : ℕ :=
  if ∃ a ≤ n, n = a * (a + 1) then 1 else 0

/-- Defining formula for `pronicIndicator`. -/
lemma pronicIndicator_def (n : ℕ) :
    pronicIndicator n = if ∃ a ≤ n, n = a * (a + 1) then 1 else 0 := rfl

private lemma le_mul_succ (a : ℕ) : a ≤ a * (a + 1) := by nlinarith

private lemma mul_succ_strictMono : StrictMono (fun a : ℕ ↦ a * (a + 1)) :=
  strictMono_nat_of_lt_succ fun a ↦ by nlinarith

@[simp, grind =] theorem pronicIndicator_eq_one_iff (n : ℕ) :
    pronicIndicator n = 1 ↔ ∃ a : ℕ, n = a * (a + 1) := by
  rw [pronicIndicator_def]; split_ifs with h
  · obtain ⟨a, _, ha⟩ := h; exact ⟨fun _ ↦ ⟨a, ha⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 (by decide), fun ⟨a, ha⟩ ↦ absurd ⟨a, ha ▸ le_mul_succ a, ha⟩ h⟩

@[simp, grind =] theorem pronicIndicator_eq_zero_iff (n : ℕ) :
    pronicIndicator n = 0 ↔ ¬ ∃ a : ℕ, n = a * (a + 1) := by
  rw [pronicIndicator_def]; split_ifs with h
  · obtain ⟨a, _, ha⟩ := h
    exact ⟨fun h1 ↦ absurd h1 (by decide), fun hnot ↦ absurd ⟨a, ha⟩ hnot⟩
  · exact ⟨fun _ ⟨a, ha⟩ ↦ h ⟨a, ha ▸ le_mul_succ a, ha⟩, fun _ ↦ rfl⟩

/-- `pronicIndicator n` takes values in `{0, 1}`. -/
theorem pronicIndicator_eq_zero_or_one (n : ℕ) :
    pronicIndicator n = 0 ∨ pronicIndicator n = 1 := by
  rw [pronicIndicator_def]; split_ifs <;> simp

@[simp, grind =] theorem pronicIndicator_zero : pronicIndicator 0 = 1 :=
  (pronicIndicator_eq_one_iff 0).mpr ⟨0, by norm_num⟩

/-- Pronic indicator characterization: $\varepsilon(n) = 1 \iff 4n + 1$ is a perfect square. -/
theorem pronicIndicator_eq_one_iff_isSquare (n : ℕ) :
    pronicIndicator n = 1 ↔ IsSquare (4 * n + 1) := by
  rw [pronicIndicator_eq_one_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨2 * a + 1, by nlinarith⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  rcases Nat.even_or_odd' m with ⟨a, rfl | rfl⟩
  · have : 2 * a * (2 * a) = 4 * (a * a) := by ring
    omega
  · exact ⟨a, by nlinarith⟩

/-- Non-square characterization: $\varepsilon(n) = 0 \iff 4n + 1$ is not a perfect square. -/
theorem pronicIndicator_eq_zero_iff_not_isSquare (n : ℕ) :
    pronicIndicator n = 0 ↔ ¬ IsSquare (4 * n + 1) := by
  rw [← pronicIndicator_eq_one_iff_isSquare, pronicIndicator_eq_zero_iff,
    pronicIndicator_eq_one_iff]

/-- Jacobi divisor sum
$\mathcal{D}(n) = \sum_{d \mid 4n + 1} \left(\frac{-1}{d}\right) +
\sum_{d \mid 4n + 1} \left(\frac{-2}{d}\right)$. -/
def jacobiDivisorSum (n : ℕ) : ℤ :=
  (∑ d ∈ (4 * n + 1).divisors, jacobiSym (-1) d) +
    (∑ d ∈ (4 * n + 1).divisors, jacobiSym (-2) d)

/-- Defining formula for `jacobiDivisorSum`. -/
lemma jacobiDivisorSum_def (n : ℕ) :
    jacobiDivisorSum n =
      (∑ d ∈ (4 * n + 1).divisors, jacobiSym (-1) d) +
        (∑ d ∈ (4 * n + 1).divisors, jacobiSym (-2) d) := rfl

@[simp, grind =] theorem jacobiDivisorSum_zero : jacobiDivisorSum 0 = 2 := by
  simp [jacobiDivisorSum_def]

end PronicAndJacobi

/-! ### Part 2: Generating-Function $2$-Dissections for Odd-Indexed $F_0$ -/

section OddDissections

private lemma expand_expand_eq {R : Type*} [CommRing R] {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hab : a * b = c) (f : R⟦X⟧) :
    expand a ha (expand b hb f) = expand c hc f := by
  subst hab; exact (expand_mul a ha b hb f).symm

private lemma map_pentagonalSeries_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n; rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [coeff_pentagonalSeries_eq_zero R hn, coeff_pentagonalSeries_eq_zero S hn, map_zero]

private lemma map_mk_natCast {R : Type*} [CommRing R] (f : ℕ → ℕ) :
    PowerSeries.map (Int.castRingHom R) (mk fun n ↦ (f n : ℤ)) = mk fun n ↦ (f n : R) := by
  ext n; simp

private lemma two_mul_cancel_powerSeries_int {f g : ℤ⟦X⟧} (h : (2 : ℤ⟦X⟧) * f = 2 * g) :
    f = g := by
  ext n; have hn := congrArg (coeff n) h
  rw [show (2 : ℤ⟦X⟧) = C (2 : ℤ) by simp, coeff_C_mul, coeff_C_mul] at hn
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hn

/-- Denominator-free generating function for $F_0(2n + 1)$ over any commutative ring `R`:
$\left(\sum_{n \ge 0} F_0(2n + 1) X^n\right) f_1^4 f_4 = f_2^2 f_8^2$. -/
theorem evenRedSeries_two_mul_add_one_mul (R : Type*) [CommRing R] :
    (mk fun n ↦ (evenRedCount (2 * n + 1) : R)) *
        pentagonalSeries R ^ 4 * expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 := by
  have hZ : (mk fun n ↦ (evenRedCount (2 * n + 1) : ℤ)) *
      pentagonalSeries ℤ ^ 4 * expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) =
      expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries ℤ) ^ 2 := by
    set S := evenRedSeries ℤ; set f1 := pentagonalSeries ℤ
    set f2 := expand 2 (NeZero.ne 2) f1; set f4 := expand 4 (NeZero.ne 4) f1
    set f8 := expand 8 (NeZero.ne 8) f1; set f16 := expand 16 (NeZero.ne 16) f1
    have hE : 2 * S * f1 ^ 2 * f2 ^ 2 = f2 ^ 3 + f1 ^ 2 * f4 := by
      simpa [nsmul_eq_mul] using two_smul_evenRedSeries_mul_pentagonalSeries ℤ
    have hstep : 2 * S * (f2 ^ 5 * f8 * f16 ^ 2) =
        (f2 * f8 ^ 6 + f2 ^ 3 * f4 * f8 * f16 ^ 2) + X * (2 * f2 * f4 ^ 2 * f16 ^ 4) := by
      refine ((isUnit_pentagonalSeries ℤ).pow 2).mul_left_cancel ?_
      calc f1 ^ 2 * (2 * S * (f2 ^ 5 * f8 * f16 ^ 2))
          = (2 * S * f1 ^ 2 * f2 ^ 2) * (f2 ^ 3 * f8 * f16 ^ 2) := by ring
        _ = (f2 ^ 3 + f1 ^ 2 * f4) * (f2 ^ 3 * f8 * f16 ^ 2) := by rw [hE]
        _ = f2 * (f2 ^ 5 * f8 * f16 ^ 2) + f1 ^ 2 * f2 ^ 3 * f4 * f8 * f16 ^ 2 := by ring
        _ = f2 * (f1 ^ 2 * (f8 ^ 6 + 2 * X * f4 ^ 2 * f16 ^ 4)) +
              f1 ^ 2 * f2 ^ 3 * f4 * f8 * f16 ^ 2 := by rw [inv_f1_sq_dissection ℤ]
        _ = f1 ^ 2 * ((f2 * f8 ^ 6 + f2 ^ 3 * f4 * f8 * f16 ^ 2) +
              X * (2 * f2 * f4 ^ 2 * f16 ^ 4)) := by ring
    have he4 : f4 = expand 2 (NeZero.ne 2) f2 :=
      (expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl f1).symm
    have he8 : f8 = expand 2 (NeZero.ne 2) f4 :=
      (expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl f1).symm
    have he16 : f16 = expand 2 (NeZero.ne 2) f8 :=
      (expand_expand_eq (NeZero.ne 2) (NeZero.ne 8) (NeZero.ne 16) rfl f1).symm
    have hdis_eq : (2 * S) * expand 2 (NeZero.ne 2) (f1 ^ 5 * f4 * f8 ^ 2) =
        expand 2 (NeZero.ne 2) (f1 * f4 ^ 6 + f1 ^ 3 * f2 * f4 * f8 ^ 2) +
          X * expand 2 (NeZero.ne 2) (2 * f1 * f2 ^ 2 * f8 ^ 4) := by
      simp only [map_add, map_mul, map_pow, map_ofNat, ← he4, ← he8, ← he16]; exact hstep
    have hodd := congrArg (dissect 2 1) hdis_eq
    rw [dissect_mul_expand (NeZero.ne 2) (by decide), dissect_two_one_of_eq rfl,
      show (2 : ℤ⟦X⟧) * S = C (2 : ℤ) * S by simp, dissect_C_mul,
      show C (2 : ℤ) = (2 : ℤ⟦X⟧) by simp,
      show dissect 2 1 S = mk fun n ↦ (evenRedCount (2 * n + 1) : ℤ) from by ext n; simp [S]]
      at hodd
    have hcan : (mk fun n ↦ (evenRedCount (2 * n + 1) : ℤ)) * (f1 ^ 5 * f4 * f8 ^ 2) =
        f1 * f2 ^ 2 * f8 ^ 4 := two_mul_cancel_powerSeries_int (by linear_combination hodd)
    refine ((isUnit_pentagonalSeries ℤ).mul
      ((isUnit_expand_pentagonalSeries ℤ (NeZero.ne 8)).pow 2)).mul_right_cancel ?_
    linear_combination hcan
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  simpa only [map_mul, map_pow, map_expand, map_pentagonalSeries_eq, map_mk_natCast] using hmap

private lemma evenRedSeries_two_mul_add_one_dissection_int :
    (mk fun n ↦ (evenRedCount (2 * n + 1) : ℤ)) *
        expand 2 (NeZero.ne 2) (pentagonalSeries ℤ ^ 12 *
          expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
          expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 2) =
      expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 14) +
        X * expand 2 (NeZero.ne 2) (4 * pentagonalSeries ℤ ^ 4 *
          expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 *
          expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 8) := by
  set S1 : ℤ⟦X⟧ := mk fun n ↦ (evenRedCount (2 * n + 1) : ℤ)
  set f1 := pentagonalSeries ℤ; set f2 := expand 2 (NeZero.ne 2) f1
  set f4 := expand 4 (NeZero.ne 4) f1; set f8 := expand 8 (NeZero.ne 8) f1
  have he4 : f4 = expand 2 (NeZero.ne 2) f2 :=
    (expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl f1).symm
  have he8 : f8 = expand 2 (NeZero.ne 2) f4 :=
    (expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl f1).symm
  simp only [map_mul, map_pow, map_ofNat, ← he4, ← he8]
  refine ((isUnit_pentagonalSeries ℤ).pow 4).mul_left_cancel ?_
  calc f1 ^ 4 * (S1 * (f2 ^ 12 * f4 * f8 ^ 2))
      = (S1 * f1 ^ 4 * f4) * (f2 ^ 12 * f8 ^ 2) := by ring
    _ = (f2 ^ 2 * f8 ^ 2) * (f2 ^ 12 * f8 ^ 2) := by rw [evenRedSeries_two_mul_add_one_mul ℤ]
    _ = f2 ^ 14 * f8 ^ 4 := by ring
    _ = f1 ^ 4 * (f4 ^ 14 + 4 * X * f2 ^ 4 * f4 ^ 2 * f8 ^ 8) := inv_f1_pow_four_dissection ℤ
    _ = f1 ^ 4 * (f4 ^ 14 + X * (4 * f2 ^ 4 * f4 ^ 2 * f8 ^ 8)) := by ring

/-- Denominator-free generating function for $F_0(4n + 1)$ over any commutative ring `R`:
$\left(\sum_{n \ge 0} F_0(4n + 1) X^n\right) f_1^{12} f_4^2 = f_2^{13}$. -/
theorem evenRedSeries_four_mul_add_one_mul (R : Type*) [CommRing R] :
    (mk fun n ↦ (evenRedCount (4 * n + 1) : R)) *
        pentagonalSeries R ^ 12 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 13 := by
  have hZ : (mk fun n ↦ (evenRedCount (4 * n + 1) : ℤ)) *
      pentagonalSeries ℤ ^ 12 * expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 13 := by
    have h := congrArg (dissect 2 0) evenRedSeries_two_mul_add_one_dissection_int
    rw [dissect_mul_expand (NeZero.ne 2) (by decide), dissect_two_zero_of_eq rfl,
      show dissect 2 0 (mk fun n ↦ (evenRedCount (2 * n + 1) : ℤ)) =
        mk fun n ↦ (evenRedCount (4 * n + 1) : ℤ) from by
          ext n; simp [show 2 * (2 * n) + 1 = 4 * n + 1 by omega]] at h
    refine (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)).mul_right_cancel ?_
    linear_combination h
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  simpa only [map_mul, map_pow, map_expand, map_pentagonalSeries_eq, map_mk_natCast] using hmap

/-- Denominator-free generating function for $F_0(4n + 3)$ over any commutative ring `R`:
$\left(\sum_{n \ge 0} F_0(4n + 3) X^n\right) f_1^8 = 4 f_2 f_4^6$. -/
theorem evenRedSeries_four_mul_add_three_mul (R : Type*) [CommRing R] :
    (mk fun n ↦ (evenRedCount (4 * n + 3) : R)) * pentagonalSeries R ^ 8 =
      4 * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 6 := by
  have hZ : (mk fun n ↦ (evenRedCount (4 * n + 3) : ℤ)) * pentagonalSeries ℤ ^ 8 =
      4 * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
        expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 6 := by
    have h := congrArg (dissect 2 1) evenRedSeries_two_mul_add_one_dissection_int
    rw [dissect_mul_expand (NeZero.ne 2) (by decide), dissect_two_one_of_eq rfl,
      show dissect 2 1 (mk fun n ↦ (evenRedCount (2 * n + 1) : ℤ)) =
        mk fun n ↦ (evenRedCount (4 * n + 3) : ℤ) from by
          ext n; simp [show 2 * (2 * n + 1) + 1 = 4 * n + 3 by omega]] at h
    refine ((((isUnit_pentagonalSeries ℤ).pow 4).mul
        (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2))).mul
        ((isUnit_expand_pentagonalSeries ℤ (NeZero.ne 4)).pow 2)).mul_right_cancel ?_
    linear_combination h
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  simpa only [map_mul, map_pow, map_ofNat, map_expand, map_pentagonalSeries_eq,
    map_mk_natCast] using hmap

/-- Modulo-$8$ theta-series reduction for $F_0(4n + 1)$:
$\sum_{n \ge 0} F_0(4n + 1) X^n = \psi(X^2) \varphi(X)^2$ in `(ZMod 8)⟦X⟧`. -/
theorem evenRedSeries_four_mul_add_one_zmod_eight :
    (mk fun n ↦ (evenRedCount (4 * n + 1) : ZMod 8)) =
      expand 2 (NeZero.ne 2) (ramanujanPsi (ZMod 8)) * ramanujanPhi (ZMod 8) ^ 2 := by
  set f1 := pentagonalSeries (ZMod 8); set f2 := expand 2 (NeZero.ne 2) f1
  set f4 := expand 4 (NeZero.ne 4) f1
  have h8 : f1 ^ 8 = f2 ^ 4 := by
    simpa [f1, f2] using pentagonalSeries_pow_two_pow_zmod (t := 3) (by decide)
  have hpsi2 : f2 * expand 2 (NeZero.ne 2) (ramanujanPsi (ZMod 8)) = f4 ^ 2 := by
    have h := congrArg (expand 2 (NeZero.ne 2)) (pentagonalSeries_mul_ramanujanPsi (R := ZMod 8))
    rw [map_mul, map_pow, expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl f1] at h
    exact h
  have hphi : ramanujanPhi (ZMod 8) * f1 ^ 2 * f4 ^ 2 = f2 ^ 5 :=
    ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := ZMod 8)
  refine ((((isUnit_pentagonalSeries (ZMod 8)).pow 12).mul
      (isUnit_expand_pentagonalSeries (ZMod 8) (NeZero.ne 2))).mul
      ((isUnit_expand_pentagonalSeries (ZMod 8) (NeZero.ne 4)).pow 4)).mul_right_cancel ?_
  calc (mk fun n ↦ (evenRedCount (4 * n + 1) : ZMod 8)) * (f1 ^ 12 * f2 * f4 ^ 4)
      = ((mk fun n ↦ (evenRedCount (4 * n + 1) : ZMod 8)) * f1 ^ 12 * f4 ^ 2) *
          (f2 * f4 ^ 2) := by ring
    _ = f2 ^ 13 * (f2 * f4 ^ 2) := by rw [evenRedSeries_four_mul_add_one_mul (ZMod 8)]
    _ = f4 ^ 2 * (f2 ^ 5) ^ 2 * f2 ^ 4 := by ring
    _ = (f2 * expand 2 (NeZero.ne 2) (ramanujanPsi (ZMod 8))) *
          (ramanujanPhi (ZMod 8) * f1 ^ 2 * f4 ^ 2) ^ 2 * f1 ^ 8 := by rw [hpsi2, hphi, h8]
    _ = expand 2 (NeZero.ne 2) (ramanujanPsi (ZMod 8)) * ramanujanPhi (ZMod 8) ^ 2 *
          (f1 ^ 12 * f2 * f4 ^ 4) := by ring

private lemma coeff_expand_two_ramanujanPsi_pronic (R : Type*) [CommRing R] (a : ℕ) :
    coeff (a * (a + 1)) (expand 2 (NeZero.ne 2) (ramanujanPsi R)) = 1 := by
  have htri : 2 * (a * (a + 1) / 2) = a * (a + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self a))
  rw [← htri, coeff_expand_mul, coeff_ramanujanPsi_tri]

private lemma coeff_expand_two_ramanujanPsi_eq_zero (R : Type*) [CommRing R] {m : ℕ}
    (hm : ∀ a : ℕ, a * (a + 1) ≠ m) :
    coeff m (expand 2 (NeZero.ne 2) (ramanujanPsi R)) = 0 := by
  by_cases hd : 2 ∣ m
  · obtain ⟨k, rfl⟩ := hd
    rw [coeff_expand_mul]
    refine coeff_ramanujanPsi_eq_zero R fun a ha ↦ hm a ?_
    have htri : 2 * (a * (a + 1) / 2) = a * (a + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self a))
    omega
  · exact coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hd

/-- Coefficient-level mod-$8$ convolution formula for $F_0(4n + 1)$ via $r_2$:
$F_0(4n + 1) \equiv \sum_{a \ge 0,\; a(a+1) \le n} r_2(n - a(a+1)) \pmod 8$. -/
theorem evenRedCount_four_mul_add_one_eq_sum_r2_zmod_eight (n : ℕ) :
    (evenRedCount (4 * n + 1) : ZMod 8) =
      ∑ a ∈ (Finset.range (n + 1)).filter (fun a ↦ a * (a + 1) ≤ n),
        (r2 (n - a * (a + 1)) : ZMod 8) := by
  classical
  have h := congrArg (coeff n) evenRedSeries_four_mul_add_one_zmod_eight
  rw [coeff_mk, coeff_mul] at h; rw [h]
  simp_rw [coeff_ramanujanPhi_sq_eq_r2]
  rw [← Finset.sum_filter_of_ne (p := fun kl : ℕ × ℕ ↦ ∃ a : ℕ, a * (a + 1) = kl.1) fun kl _ hne ↦
    by by_contra hnot; push Not at hnot
       exact hne (by rw [coeff_expand_two_ramanujanPsi_eq_zero (ZMod 8) hnot, zero_mul])]
  symm
  refine Finset.sum_nbij (fun a ↦ (a * (a + 1), n - a * (a + 1))) ?_ ?_ ?_ ?_
  · intro a ha; rw [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_antidiagonal.mpr (by omega), ⟨a, rfl⟩⟩
  · intro _ _ _ _ heq; exact mul_succ_strictMono.injective (Prod.mk.inj heq).1
  · intro kl hkl; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hkl
    obtain ⟨hsum, a, ha⟩ := hkl
    refine ⟨a, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := le_mul_succ a; omega), by omega⟩), ?_⟩
    dsimp only; exact Prod.ext ha (by omega)
  · intro a _; dsimp only; rw [coeff_expand_two_ramanujanPsi_pronic, one_mul]

end OddDissections

/-! ### Part 3: Divisor Parity for $r_2(m)$ and Pronic Representation Sets -/

section PronicSetsAndParity

private lemma odd_card_divisors_iff_isSquare {M : ℕ} (hM : M ≠ 0) :
    Odd M.divisors.card ↔ IsSquare M := by
  rw [show M.divisors.card = M.divisorsAntidiagonal.card by
    rw [← Nat.map_div_right_divisors, Finset.card_map]]
  set S := M.divisorsAntidiagonal
  set Seq := S.filter (fun x ↦ x.1 = x.2)
  set Slt := S.filter (fun x ↦ x.1 < x.2)
  set Sgt := S.filter (fun x ↦ x.2 < x.1)
  have hne : S.filter (fun x ↦ ¬ x.1 = x.2) = Slt ∪ Sgt := by
    ext x; simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter]
    by_cases hx : x ∈ S <;> simp [hx]
  have hdisj : Disjoint Slt Sgt := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    rw [Finset.mem_filter] at h1 h2; omega
  have hswap : Slt.card = Sgt.card :=
    Finset.card_bij (fun x _ ↦ x.swap)
      (fun x hx ↦ by
        rw [Finset.mem_filter] at hx ⊢; exact ⟨Nat.swap_mem_divisorsAntidiagonal.mpr hx.1, hx.2⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun x hx ↦ by
        rw [Finset.mem_filter] at hx
        exact ⟨x.swap, Finset.mem_filter.mpr ⟨Nat.swap_mem_divisorsAntidiagonal.mpr hx.1, hx.2⟩,
          Prod.swap_swap x⟩)
  have htot : S.card = Seq.card + 2 * Slt.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := S) (fun x ↦ x.1 = x.2), hne,
      Finset.card_union_of_disjoint hdisj, hswap, two_mul]
  by_cases hsq : IsSquare M
  · obtain ⟨r, hr⟩ := hsq
    have heq : Seq = {(r, r)} := by
      ext ⟨a, b⟩
      simp only [Seq, S, Finset.mem_filter, Nat.mem_divisorsAntidiagonal, Finset.mem_singleton,
        Prod.mk.injEq]
      refine ⟨fun ⟨⟨hab, _⟩, he⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ ⟨⟨by rw [ha, hb, hr], hM⟩, by rw [ha, hb]⟩⟩
      subst he; have ha : a = r := by nlinarith
      exact ⟨ha, ha⟩
    rw [htot, heq, Finset.card_singleton]
    exact iff_of_true ⟨Slt.card, by omega⟩ ⟨r, hr⟩
  · have hemp : Seq = ∅ := by
      ext ⟨a, b⟩
      simp only [Seq, S, Finset.mem_filter, Nat.mem_divisorsAntidiagonal, Finset.notMem_empty,
        iff_false, not_and]
      intro ⟨hab, _⟩ he; subst he; exact hsq ⟨a, hab.symm⟩
    rw [htot, hemp, Finset.card_empty, zero_add]
    exact iff_of_false (Nat.not_odd_iff_even.mpr ⟨Slt.card, by omega⟩) hsq

private lemma divisors_filter_odd_eq_ordCompl {m : ℕ} (hm : m ≠ 0) :
    m.divisors.filter Odd = (ordCompl[2] m).divisors := by
  have hM0 : ordCompl[2] m ≠ 0 := (Nat.ordCompl_pos 2 hm).ne'
  have hnot2 : ¬ 2 ∣ ordCompl[2] m := Nat.not_dvd_ordCompl Nat.prime_two hm
  have hdecomp : 2 ^ m.factorization 2 * ordCompl[2] m = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨fun ⟨⟨hd, _⟩, hodd⟩ ↦ ⟨?_, hM0⟩,
    fun ⟨hd, _⟩ ↦ ⟨⟨hd.trans (Nat.ordCompl_dvd m 2), hm⟩, ?_⟩⟩
  · have hcop : Nat.Coprime d (2 ^ m.factorization 2) :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr fun ⟨k, hk⟩ ↦ by
        obtain ⟨t, ht⟩ := hodd; omega).symm).pow_right _
    rw [← hdecomp] at hd; exact hcop.dvd_of_dvd_mul_left hd
  · rw [Nat.odd_iff]; by_contra h
    exact hnot2 ((Nat.dvd_of_mod_eq_zero (by omega : d % 2 = 0)).trans hd)

private lemma four_mul_natCast_zmod_eight (k : ℕ) :
    (4 : ZMod 8) * (k : ZMod 8) = if Odd k then 4 else 0 := by
  rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr ⟨t, by omega⟩), Nat.cast_mul, ← mul_assoc]
    change (4 * 2 : ZMod 8) * (t : ZMod 8) = 0
    rw [show (4 * 2 : ZMod 8) = 0 by decide, zero_mul]
  · rw [ite_eq_left ⟨t, rfl⟩, Nat.cast_add, Nat.cast_mul, mul_add, ← mul_assoc]
    change (4 * 2 : ZMod 8) * (t : ZMod 8) + 4 * 1 = 4
    rw [show (4 * 2 : ZMod 8) = 0 by decide, zero_mul, zero_add, mul_one]

/-- Modulo-$8$ evaluation of $r_2(m)$ for $m \ge 1$:
$r_2(m) \equiv 4 \pmod 8$ if the odd part `ordCompl[2] m` is a perfect square, and `0` otherwise.
-/
theorem r2_zmod_eight {m : ℕ} (hm : 1 ≤ m) :
    (r2 m : ZMod 8) = if IsSquare (ordCompl[2] m) then 4 else 0 := by
  have hm0 : m ≠ 0 := by omega
  have hM0 : ordCompl[2] m ≠ 0 := (Nat.ordCompl_pos 2 hm0).ne'
  have hz := congrArg (Int.castRingHom (ZMod 8)) (r2_eq_four_sum_odd_negOnePow hm)
  simp only [map_natCast, map_mul, map_ofNat, map_sum, map_pow, map_neg, map_one,
    Finset.mul_sum] at hz
  have hterm : ∀ d ∈ m.divisors.filter Odd, (4 : ZMod 8) * (-1 : ZMod 8) ^ ((d - 1) / 2) = 4 :=
    fun d _ ↦ by
      rcases Nat.even_or_odd ((d - 1) / 2) with hev | hodd
      · rw [hev.neg_one_pow, mul_one]
      · rw [hodd.neg_one_pow]; decide
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm _ (4 : ZMod 8),
    divisors_filter_odd_eq_ordCompl hm0, four_mul_natCast_zmod_eight] at hz
  rw [hz]; by_cases hsq : IsSquare (ordCompl[2] m)
  · simp [hsq, (odd_card_divisors_iff_isSquare hM0).mpr hsq]
  · simp [hsq, mt (odd_card_divisors_iff_isSquare hM0).mp hsq]

private lemma isSquare_ordCompl_two_iff {m : ℕ} (hm : 1 ≤ m) :
    IsSquare (ordCompl[2] m) ↔ ∃ α x : ℕ, 1 ≤ x ∧ m = 2 ^ α * x ^ 2 := by
  have hm0 : m ≠ 0 := by omega
  constructor
  · rintro ⟨x, hx⟩
    have hxpos : 1 ≤ x := by
      have hMpos : 0 < ordCompl[2] m := Nat.ordCompl_pos 2 hm0
      rcases eq_or_ne x 0 with rfl | hx0
      · rw [mul_zero] at hx; exact absurd hx hMpos.ne'
      · omega
    exact ⟨m.factorization 2, x, hxpos, by rw [sq, ← hx, Nat.ordProj_mul_ordCompl_eq_self m 2]⟩
  · rintro ⟨α, x, _, rfl⟩
    rw [Nat.ordCompl_mul, Nat.ordCompl_self_pow Nat.prime_two, one_mul, sq, Nat.ordCompl_mul]
    exact ⟨ordCompl[2] x, rfl⟩

/-- The set $\mathcal{E}(n) = \{a \ge 0 : n - a(a+1) = 2^\alpha x^2 \text{ for some }
\alpha \ge 0,\; x \ge 1\}$. -/
def pronicOddSqSet (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter
    (fun a ↦ a * (a + 1) < n ∧ ∃ α ≤ n, ∃ x ≤ n, 1 ≤ x ∧ n - a * (a + 1) = 2 ^ α * x ^ 2)

/-- Defining formula for `pronicOddSqSet`. -/
lemma pronicOddSqSet_def (n : ℕ) :
    pronicOddSqSet n = (Finset.range (n + 1)).filter
      (fun a ↦ a * (a + 1) < n ∧ ∃ α ≤ n, ∃ x ≤ n, 1 ≤ x ∧ n - a * (a + 1) = 2 ^ α * x ^ 2) :=
  rfl

@[simp, grind =] theorem mem_pronicOddSqSet_iff (n a : ℕ) :
    a ∈ pronicOddSqSet n ↔
      a * (a + 1) < n ∧ ∃ α x : ℕ, 1 ≤ x ∧ n - a * (a + 1) = 2 ^ α * x ^ 2 := by
  rw [pronicOddSqSet_def, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨_, hlt, α, _, x, _, hx1, heq⟩ ↦ ⟨hlt, α, x, hx1, heq⟩,
    fun ⟨hlt, α, x, hx1, heq⟩ ↦ ?_⟩
  have h2α : 1 ≤ 2 ^ α := Nat.one_le_pow α 2 two_pos
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  have hα_le : α ≤ n := by
    have := Nat.lt_two_pow_self (n := α); have := Nat.le_mul_of_pos_right (2 ^ α) hx2; omega
  have hx_le : x ≤ n := by
    have : x ≤ x ^ 2 := by nlinarith
    have := Nat.le_mul_of_pos_left (x ^ 2) h2α; omega
  exact ⟨by have := le_mul_succ a; omega, hlt, α, hα_le, x, hx_le, hx1, heq⟩

/-- The set $\mathcal{E}_1(n) = \{a \ge 0 : n - a(a+1) = y^2 \text{ for some } y \ge 1\}$. -/
def pronicSqSet (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter
    (fun a ↦ a * (a + 1) < n ∧ ∃ y ≤ n, 1 ≤ y ∧ n - a * (a + 1) = y ^ 2)

/-- Defining formula for `pronicSqSet`. -/
lemma pronicSqSet_def (n : ℕ) :
    pronicSqSet n = (Finset.range (n + 1)).filter
      (fun a ↦ a * (a + 1) < n ∧ ∃ y ≤ n, 1 ≤ y ∧ n - a * (a + 1) = y ^ 2) := rfl

@[simp, grind =] theorem mem_pronicSqSet_iff (n a : ℕ) :
    a ∈ pronicSqSet n ↔ a * (a + 1) < n ∧ ∃ y : ℕ, 1 ≤ y ∧ n - a * (a + 1) = y ^ 2 := by
  rw [pronicSqSet_def, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨_, hlt, y, _, hy1, heq⟩ ↦ ⟨hlt, y, hy1, heq⟩, fun ⟨hlt, y, hy1, heq⟩ ↦ ?_⟩
  have hy_le : y ≤ y ^ 2 := by nlinarith
  exact ⟨by have := le_mul_succ a; omega, hlt, y, by omega, hy1, heq⟩

/-- The set $\mathcal{E}_2(n) = \{a \ge 0 : n - a(a+1) = 2 y^2 \text{ for some } y \ge 1\}$. -/
def pronicTwoSqSet (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter
    (fun a ↦ a * (a + 1) < n ∧ ∃ y ≤ n, 1 ≤ y ∧ n - a * (a + 1) = 2 * y ^ 2)

/-- Defining formula for `pronicTwoSqSet`. -/
lemma pronicTwoSqSet_def (n : ℕ) :
    pronicTwoSqSet n = (Finset.range (n + 1)).filter
      (fun a ↦ a * (a + 1) < n ∧ ∃ y ≤ n, 1 ≤ y ∧ n - a * (a + 1) = 2 * y ^ 2) := rfl

@[simp, grind =] theorem mem_pronicTwoSqSet_iff (n a : ℕ) :
    a ∈ pronicTwoSqSet n ↔ a * (a + 1) < n ∧ ∃ y : ℕ, 1 ≤ y ∧ n - a * (a + 1) = 2 * y ^ 2 := by
  rw [pronicTwoSqSet_def, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨_, hlt, y, _, hy1, heq⟩ ↦ ⟨hlt, y, hy1, heq⟩, fun ⟨hlt, y, hy1, heq⟩ ↦ ?_⟩
  have hy_le : y ≤ y ^ 2 := by nlinarith
  exact ⟨by have := le_mul_succ a; omega, hlt, y, by omega, hy1, heq⟩

/-- Modulo-$8$ reduction $F_0(4n + 1) \equiv \varepsilon(n) + 4 |\mathcal{E}(n)| \pmod 8$. -/
theorem evenRedCount_four_mul_add_one_zmod_eight_eq_pronicOddSqSet (n : ℕ) :
    (evenRedCount (4 * n + 1) : ZMod 8) =
      (pronicIndicator n : ZMod 8) + 4 * ((pronicOddSqSet n).card : ZMod 8) := by
  rw [evenRedCount_four_mul_add_one_eq_sum_r2_zmod_eight]
  set A := (Finset.range (n + 1)).filter (fun a ↦ a * (a + 1) ≤ n)
  rw [← Finset.sum_filter_add_sum_filter_not A (fun a ↦ a * (a + 1) = n)]
  congr 1
  · have hcongr : ∑ a ∈ A.filter (fun a ↦ a * (a + 1) = n), (r2 (n - a * (a + 1)) : ZMod 8) =
        ∑ _ ∈ A.filter (fun a ↦ a * (a + 1) = n), (1 : ZMod 8) :=
      Finset.sum_congr rfl fun a ha ↦ by
        rw [Finset.mem_filter] at ha; rw [ha.2, Nat.sub_self, r2_zero, Nat.cast_one]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1
    by_cases hex : ∃ a : ℕ, n = a * (a + 1)
    · obtain ⟨a₀, ha₀⟩ := hex
      rw [(pronicIndicator_eq_one_iff n).mpr ⟨a₀, ha₀⟩]
      have hsing : A.filter (fun a ↦ a * (a + 1) = n) = {a₀} := by
        ext a; simp only [A, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        refine ⟨fun ⟨_, ha⟩ ↦ mul_succ_strictMono.injective (ha.trans ha₀), ?_⟩
        rintro rfl; exact ⟨⟨by have := le_mul_succ a; omega, by omega⟩, ha₀.symm⟩
      rw [hsing, Finset.card_singleton]
    · rw [(pronicIndicator_eq_zero_iff n).mpr hex]
      have hemp : A.filter (fun a ↦ a * (a + 1) = n) = ∅ := by
        ext a; simp only [A, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ ha; exact hex ⟨a, ha.symm⟩
      rw [hemp, Finset.card_empty]
  · have hsum : ∑ a ∈ A.filter (fun a ↦ ¬ a * (a + 1) = n), (r2 (n - a * (a + 1)) : ZMod 8) =
        ∑ a ∈ A.filter (fun a ↦ ¬ a * (a + 1) = n),
          if a ∈ pronicOddSqSet n then (4 : ZMod 8) else 0 := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      simp only [A, Finset.mem_filter] at ha
      have hlt : a * (a + 1) < n := by omega
      rw [r2_zmod_eight (by omega : 1 ≤ n - a * (a + 1))]
      have hiff : IsSquare (ordCompl[2] (n - a * (a + 1))) ↔ a ∈ pronicOddSqSet n := by
        rw [isSquare_ordCompl_two_iff (by omega), mem_pronicOddSqSet_iff, and_iff_right hlt]
      by_cases hm : a ∈ pronicOddSqSet n
      · simp [hm, hiff.mpr hm]
      · simp [hm, mt hiff.mp hm]
    rw [hsum, ← Finset.sum_filter]
    have hfilt : (A.filter (fun a ↦ ¬ a * (a + 1) = n)).filter (fun a ↦ a ∈ pronicOddSqSet n) =
        pronicOddSqSet n := by
      ext a; simp only [A, Finset.mem_filter, Finset.mem_range, mem_pronicOddSqSet_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨⟨by have := le_mul_succ a; omega, h.1.le⟩, h.1.ne⟩, h⟩⟩
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Disjointness of $\mathcal{E}_1(n)$ and $\mathcal{E}_2(n)$. -/
theorem disjoint_pronicSqSet_pronicTwoSqSet (n : ℕ) :
    Disjoint (pronicSqSet n) (pronicTwoSqSet n) := by
  refine Finset.disjoint_left.mpr fun a h1 h2 ↦ ?_
  rw [mem_pronicSqSet_iff] at h1; rw [mem_pronicTwoSqSet_iff] at h2
  obtain ⟨_, y₁, hy₁, heq₁⟩ := h1; obtain ⟨_, y₂, hy₂, heq₂⟩ := h2
  have hfac := congrArg (fun k : ℕ ↦ k.factorization 2) (heq₁.symm.trans heq₂)
  rw [Nat.factorization_pow, Nat.factorization_mul two_ne_zero (pow_ne_zero 2 (by omega)),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    Nat.Prime.factorization_self Nat.prime_two, smul_eq_mul, smul_eq_mul] at hfac
  omega

/-- Partition $\mathcal{E}(n) = \mathcal{E}_1(n) \cup \mathcal{E}_2(n)$. -/
theorem pronicOddSqSet_eq_union (n : ℕ) :
    pronicOddSqSet n = pronicSqSet n ∪ pronicTwoSqSet n := by
  ext a
  simp only [Finset.mem_union, mem_pronicOddSqSet_iff, mem_pronicSqSet_iff, mem_pronicTwoSqSet_iff]
  constructor
  · rintro ⟨hlt, α, x, hx1, heq⟩
    rcases Nat.even_or_odd' α with ⟨k, rfl | rfl⟩
    · have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 two_pos
      exact Or.inl ⟨hlt, 2 ^ k * x, by nlinarith, by
        rw [heq, mul_pow, ← pow_mul, mul_comm k 2]⟩
    · have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 two_pos
      exact Or.inr ⟨hlt, 2 ^ k * x, by nlinarith, by
        rw [heq, mul_pow, ← pow_mul, mul_comm k 2, ← mul_assoc, ← pow_succ']⟩
  · rintro (⟨hlt, y, hy1, heq⟩ | ⟨hlt, y, hy1, heq⟩)
    · exact ⟨hlt, 0, y, hy1, by simpa using heq⟩
    · exact ⟨hlt, 1, y, hy1, by simpa using heq⟩

/-- Cardinality decomposition $|\mathcal{E}(n)| = |\mathcal{E}_1(n)| + |\mathcal{E}_2(n)|$. -/
theorem card_pronicOddSqSet_eq_add (n : ℕ) :
    (pronicOddSqSet n).card = (pronicSqSet n).card + (pronicTwoSqSet n).card := by
  rw [pronicOddSqSet_eq_union,
    Finset.card_union_of_disjoint (disjoint_pronicSqSet_pronicTwoSqSet n)]

private lemma int_odd_iff_natAbs_mod_two (u : ℤ) : Odd u ↔ u.natAbs % 2 = 1 :=
  ⟨fun ⟨k, hk⟩ ↦ by omega, fun h ↦ by
    rcases Int.even_or_odd u with ⟨k, rfl⟩ | hodd
    · omega
    · exact hodd⟩

private lemma int_even_iff_natAbs_mod_two (v : ℤ) : Even v ↔ v.natAbs % 2 = 0 :=
  ⟨fun ⟨k, hk⟩ ↦ by omega, fun h ↦ by
    rcases Int.even_or_odd v with hev | ⟨k, rfl⟩
    · exact hev
    · omega⟩

private lemma int_sign_natAbs_eq (z : ℤ) :
    (if decide (0 ≤ z) then (z.natAbs : ℤ) else -(z.natAbs : ℤ)) = z := by
  split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega

private lemma card_odd_even_repr (w : ℕ) (hw : 1 ≤ w) (n : ℕ) :
    let B := Finset.Icc (-((4 * n + 1 : ℕ) : ℤ)) ((4 * n + 1 : ℕ) : ℤ)
    ((B ×ˢ B).filter
        (fun v ↦ v.1 ^ 2 + (w : ℤ) * v.2 ^ 2 = ((4 * n + 1 : ℕ) : ℤ) ∧
          Odd v.1 ∧ Even v.2)).card =
      2 * pronicIndicator n +
        4 * ((Finset.range (n + 1)).filter
          (fun a ↦ a * (a + 1) < n ∧ ∃ y ≤ n, 1 ≤ y ∧ n - a * (a + 1) = w * y ^ 2)).card := by
  dsimp only
  set B := Finset.Icc (-((4 * n + 1 : ℕ) : ℤ)) ((4 * n + 1 : ℕ) : ℤ)
  set Soe := (B ×ˢ B).filter
    (fun v ↦ v.1 ^ 2 + (w : ℤ) * v.2 ^ 2 = ((4 * n + 1 : ℕ) : ℤ) ∧ Odd v.1 ∧ Even v.2)
  set Ew := (Finset.range (n + 1)).filter
    (fun a ↦ a * (a + 1) < n ∧ ∃ y ≤ n, 1 ≤ y ∧ n - a * (a + 1) = w * y ^ 2)
  rw [← Finset.card_filter_add_card_filter_not (s := Soe) (fun v ↦ v.2 = 0)]
  congr 1
  · by_cases hex : ∃ a : ℕ, n = a * (a + 1)
    · obtain ⟨a, ha⟩ := hex
      rw [(pronicIndicator_eq_one_iff n).mpr ⟨a, ha⟩, mul_one]
      have hpair : Soe.filter (fun v ↦ v.2 = 0) =
          {((2 * (a : ℤ) + 1), (0 : ℤ)), (-(2 * (a : ℤ) + 1), (0 : ℤ))} := by
        ext ⟨u, v⟩
        simp only [Soe, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, hsq, _, _⟩, rfl⟩
          have hu2 : u ^ 2 = (2 * (a : ℤ) + 1) ^ 2 := by
            rw [ha] at hsq; push_cast at hsq; linarith
          exact (sq_eq_sq_iff_eq_or_eq_neg.mp hu2).elim
            (fun h ↦ Or.inl ⟨h, rfl⟩) (fun h ↦ Or.inr ⟨h, rfl⟩)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · refine ⟨⟨⟨⟨by omega, by push_cast; nlinarith⟩, ⟨by omega, by omega⟩⟩, ?_,
              ⟨a, rfl⟩, ⟨0, rfl⟩⟩, rfl⟩
            rw [ha]; push_cast; ring
          · refine ⟨⟨⟨⟨by push_cast; nlinarith, by omega⟩, ⟨by omega, by omega⟩⟩, ?_,
              ⟨-(a : ℤ) - 1, by ring⟩, ⟨0, rfl⟩⟩, rfl⟩
            rw [ha]; push_cast; ring
      rw [hpair, Finset.card_pair (by intro h; have := (Prod.mk.inj h).1; omega)]
    · rw [(pronicIndicator_eq_zero_iff n).mpr hex, mul_zero]
      have hemp : Soe.filter (fun v ↦ v.2 = 0) = ∅ := by
        ext ⟨u, v⟩
        simp only [Soe, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨_, hsq, hodd, _⟩ rfl
        have hm := (int_odd_iff_natAbs_mod_two u).mp hodd
        set a := u.natAbs / 2
        have ha : u.natAbs = 2 * a + 1 := by omega
        have hu2 : u ^ 2 = (2 * (a : ℤ) + 1) ^ 2 := by rw [← Int.natAbs_sq, ha]; push_cast; ring
        push_cast at hsq; exact hex ⟨a, by nlinarith⟩
      rw [hemp, Finset.card_empty]
  · rw [show 4 * Ew.card = ((Finset.univ : Finset (Bool × Bool)) ×ˢ Ew).card by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]]
    symm
    refine Finset.card_nbij'
      (fun x ↦
        let y := Nat.sqrt ((n - x.2 * (x.2 + 1)) / w)
        ((if x.1.1 then (2 * (x.2 : ℤ) + 1) else -(2 * (x.2 : ℤ) + 1)),
          (if x.1.2 then (2 * (y : ℤ)) else -(2 * (y : ℤ)))))
      (fun p ↦ ((decide (0 ≤ p.1), decide (0 ≤ p.2)), p.1.natAbs / 2)) ?_ ?_ ?_ ?_
    · rintro ⟨⟨s1, s2⟩, a⟩ hx
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, Ew,
        Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨_, hlt, y, _, hy1, heq⟩ := hx
      have hsqrt : Nat.sqrt ((n - a * (a + 1)) / w) = y := by
        rw [heq, Nat.mul_div_cancel_left _ (by omega), sq, Nat.sqrt_eq]
      simp only [Finset.mem_coe, Soe, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        hsqrt]
      have hquad : (2 * (a : ℤ) + 1) ^ 2 + (w : ℤ) * (2 * (y : ℤ)) ^ 2 =
          ((4 * n + 1 : ℕ) : ℤ) := by
        have hint : (a : ℤ) * ((a : ℤ) + 1) + (w : ℤ) * (y : ℤ) ^ 2 = (n : ℤ) := by
          exact_mod_cast (by omega : a * (a + 1) + w * y ^ 2 = n)
        push_cast; linarith
      have hbound_a : 2 * (a : ℤ) + 1 ≤ ((4 * n + 1 : ℕ) : ℤ) := by
        have := le_mul_succ a; push_cast; omega
      have hbound_y : 2 * (y : ℤ) ≤ ((4 * n + 1 : ℕ) : ℤ) := by
        have hw1 : (1 : ℤ) ≤ w := by exact_mod_cast hw
        have hy2 : (y : ℤ) ≤ (y : ℤ) ^ 2 := by nlinarith
        push_cast at hquad ⊢; nlinarith
      have hu_sq : (if s1 then 2 * (a : ℤ) + 1 else -(2 * (a : ℤ) + 1)) ^ 2 =
          (2 * (a : ℤ) + 1) ^ 2 := by
        cases s1 <;> simp only [Bool.false_eq_true, ↓reduceIte]; ring
      have hv_sq : (if s2 then 2 * (y : ℤ) else -(2 * (y : ℤ))) ^ 2 = (2 * (y : ℤ)) ^ 2 := by
        cases s2 <;> simp
      refine ⟨⟨⟨⟨by cases s1 <;> simp <;> omega, by cases s1 <;> simp <;> omega⟩,
          ⟨by cases s2 <;> simp <;> omega, by cases s2 <;> simp <;> omega⟩⟩,
        by rw [hu_sq, hv_sq, hquad],
        by cases s1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
           · exact ⟨-(a : ℤ) - 1, by ring⟩
           · exact ⟨a, rfl⟩,
        by cases s2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
           · exact ⟨-(y : ℤ), by ring⟩
           · exact ⟨y, by ring⟩⟩,
        by cases s2 <;> simp <;> omega⟩
    · rintro ⟨u, v⟩ hp
      simp only [Finset.mem_coe, Soe, Finset.mem_filter] at hp
      obtain ⟨⟨_, hsq, hodd, hev⟩, hv0⟩ := hp
      have hm1 := (int_odd_iff_natAbs_mod_two u).mp hodd
      have hm2 := (int_even_iff_natAbs_mod_two v).mp hev
      set a := u.natAbs / 2; set y := v.natAbs / 2
      have ha : u.natAbs = 2 * a + 1 := by omega
      have hy : v.natAbs = 2 * y := by omega
      have hy1 : 1 ≤ y := by omega
      have hu2 : u ^ 2 = (2 * (a : ℤ) + 1) ^ 2 := by rw [← Int.natAbs_sq, ha]; push_cast; ring
      have hv2 : v ^ 2 = (2 * (y : ℤ)) ^ 2 := by rw [← Int.natAbs_sq, hy]; push_cast; ring
      have hquad : (2 * (a : ℤ) + 1) ^ 2 + (w : ℤ) * (2 * (y : ℤ)) ^ 2 =
          4 * (n : ℤ) + 1 := by rw [← hu2, ← hv2]; exact_mod_cast hsq
      have hnat : a * (a + 1) + w * y ^ 2 = n := by
        have hint : (a : ℤ) * ((a : ℤ) + 1) + (w : ℤ) * (y : ℤ) ^ 2 = (n : ℤ) := by linarith
        exact_mod_cast hint
      have hwy_pos : 1 ≤ w * y ^ 2 := by nlinarith
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, Ew,
        Finset.mem_filter, Finset.mem_range]
      change a < n + 1 ∧ a * (a + 1) < n ∧ ∃ y' ≤ n, 1 ≤ y' ∧ n - a * (a + 1) = w * y' ^ 2
      exact ⟨by have := le_mul_succ a; omega, by omega, y, by nlinarith, hy1, by omega⟩
    · rintro ⟨⟨s1, s2⟩, a⟩ hx
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, Ew,
        Finset.mem_filter] at hx
      obtain ⟨_, _, y, _, hy1, heq⟩ := hx
      have hsqrt : Nat.sqrt ((n - a * (a + 1)) / w) = y := by
        rw [heq, Nat.mul_div_cancel_left _ (by omega), sq, Nat.sqrt_eq]
      dsimp only; rw [hsqrt]
      exact Prod.ext
        (Prod.ext
          (by cases s1 <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not,
            decide_eq_true_eq] <;> omega)
          (by cases s2 <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not,
            decide_eq_true_eq] <;> omega))
        (by cases s1 <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg] <;> omega)
    · rintro ⟨u, v⟩ hp
      simp only [Finset.mem_coe, Soe, Finset.mem_filter] at hp
      obtain ⟨⟨_, hsq, hodd, hev⟩, _⟩ := hp
      have hm1 := (int_odd_iff_natAbs_mod_two u).mp hodd
      have hm2 := (int_even_iff_natAbs_mod_two v).mp hev
      set a := u.natAbs / 2; set y := v.natAbs / 2
      have ha : u.natAbs = 2 * a + 1 := by omega
      have hy : v.natAbs = 2 * y := by omega
      have hu2 : u ^ 2 = (2 * (a : ℤ) + 1) ^ 2 := by rw [← Int.natAbs_sq, ha]; push_cast; ring
      have hv2 : v ^ 2 = (2 * (y : ℤ)) ^ 2 := by rw [← Int.natAbs_sq, hy]; push_cast; ring
      have hquad : (2 * (a : ℤ) + 1) ^ 2 + (w : ℤ) * (2 * (y : ℤ)) ^ 2 =
          4 * (n : ℤ) + 1 := by rw [← hu2, ← hv2]; exact_mod_cast hsq
      have hnat : a * (a + 1) + w * y ^ 2 = n := by
        have hint : (a : ℤ) * ((a : ℤ) + 1) + (w : ℤ) * (y : ℤ) ^ 2 = (n : ℤ) := by linarith
        exact_mod_cast hint
      have hsqrt : Nat.sqrt ((n - a * (a + 1)) / w) = y := by
        rw [show n - a * (a + 1) = w * y ^ 2 by omega, Nat.mul_div_cancel_left _ (by omega),
          sq, Nat.sqrt_eq]
      dsimp only; rw [show u.natAbs / 2 = a from rfl, hsqrt]
      rw [show (2 * (a : ℤ) + 1) = (u.natAbs : ℤ) by exact_mod_cast ha.symm,
        show (2 * (y : ℤ)) = (v.natAbs : ℤ) by exact_mod_cast hy.symm]
      exact Prod.ext (int_sign_natAbs_eq u) (int_sign_natAbs_eq v)

/-- Exact relation $r_2(4n + 1) = 4 \varepsilon(n) + 8 |\mathcal{E}_1(n)|$. -/
theorem r2_four_mul_add_one_eq_pronicSqSet (n : ℕ) :
    r2 (4 * n + 1) = 4 * pronicIndicator n + 8 * (pronicSqSet n).card := by
  rw [r2_eq_card_Icc (4 * n + 1)]
  set B := Finset.Icc (-((4 * n + 1 : ℕ) : ℤ)) ((4 * n + 1 : ℕ) : ℤ)
  set S := (B ×ˢ B).filter (fun v ↦ v.1 ^ 2 + v.2 ^ 2 = ((4 * n + 1 : ℕ) : ℤ))
  have hparity : ∀ v ∈ S, (Odd v.1 ∧ Even v.2) ∨ (Even v.1 ∧ Odd v.2) := by
    intro ⟨u, v⟩ hv; rw [Finset.mem_filter] at hv
    have hsq : u ^ 2 + v ^ 2 = 4 * (n : ℤ) + 1 := by exact_mod_cast hv.2
    rcases Int.even_or_odd u with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases Int.even_or_odd v with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exfalso
      have : (j + j) ^ 2 + (k + k) ^ 2 = 4 * (j ^ 2 + k ^ 2) := by ring
      omega
    · exact Or.inr ⟨⟨j, rfl⟩, ⟨k, rfl⟩⟩
    · exact Or.inl ⟨⟨j, rfl⟩, ⟨k, rfl⟩⟩
    · exfalso
      have : (2 * j + 1) ^ 2 + (2 * k + 1) ^ 2 = 4 * (j ^ 2 + j + k ^ 2 + k) + 2 := by ring
      omega
  have hmem_swap : ∀ v ∈ S, v.swap ∈ S := fun v hv ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hv ⊢
    exact ⟨⟨hv.1.2, hv.1.1⟩, by linarith [hv.2]⟩
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun v ↦ Odd v.1)]
  have hswap : (S.filter (fun v ↦ ¬ Odd v.1)).card = (S.filter (fun v ↦ Odd v.1)).card :=
    Finset.card_bij (fun v _ ↦ v.swap)
      (fun v hv ↦ by
        rw [Finset.mem_filter] at hv ⊢
        refine ⟨hmem_swap v hv.1, ?_⟩
        rcases hparity v hv.1 with ⟨hodd, _⟩ | ⟨_, hodd⟩
        · exact absurd hodd hv.2
        · exact hodd)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun v hv ↦ by
        rw [Finset.mem_filter] at hv
        refine ⟨v.swap, Finset.mem_filter.mpr ⟨hmem_swap v hv.1, ?_⟩, Prod.swap_swap v⟩
        rcases hparity v hv.1 with ⟨_, hev⟩ | ⟨hev, _⟩
        · exact Int.not_odd_iff_even.mpr hev
        · exact absurd hv.2 (Int.not_odd_iff_even.mpr hev))
  have hSoe : S.filter (fun v ↦ Odd v.1) = (B ×ˢ B).filter
      (fun v ↦ v.1 ^ 2 + ((1 : ℕ) : ℤ) * v.2 ^ 2 = ((4 * n + 1 : ℕ) : ℤ) ∧
        Odd v.1 ∧ Even v.2) := by
    ext v; simp only [S, Finset.mem_filter, Nat.cast_one, one_mul]
    refine ⟨fun ⟨⟨hB, hsq⟩, hodd⟩ ↦ ⟨hB, hsq, hodd, ?_⟩,
      fun ⟨hB, hsq, hodd, _⟩ ↦ ⟨⟨hB, hsq⟩, hodd⟩⟩
    rcases hparity v (Finset.mem_filter.mpr ⟨hB, hsq⟩) with ⟨_, hev⟩ | ⟨hev, _⟩
    · exact hev
    · exact absurd hodd (Int.not_odd_iff_even.mpr hev)
  have hE1 : pronicSqSet n = (Finset.range (n + 1)).filter
      (fun a ↦ a * (a + 1) < n ∧ ∃ y ≤ n, 1 ≤ y ∧ n - a * (a + 1) = 1 * y ^ 2) := by
    ext a; simp [pronicSqSet_def]
  rw [hswap, ← two_mul, hSoe, card_odd_even_repr 1 le_rfl n, ← hE1]; ring

/-- Exact relation $r_{1,2}(4n + 1) = 2 \varepsilon(n) + 4 |\mathcal{E}_2(n)|$. -/
theorem r12_four_mul_add_one_eq_pronicTwoSqSet (n : ℕ) :
    r12 (4 * n + 1) = 2 * pronicIndicator n + 4 * (pronicTwoSqSet n).card := by
  rw [r12_eq_card_Icc (4 * n + 1)]
  set B := Finset.Icc (-((4 * n + 1 : ℕ) : ℤ)) ((4 * n + 1 : ℕ) : ℤ)
  have hS : (B ×ˢ B).filter (fun v ↦ v.1 ^ 2 + 2 * v.2 ^ 2 = ((4 * n + 1 : ℕ) : ℤ)) =
      (B ×ˢ B).filter
        (fun v ↦ v.1 ^ 2 + ((2 : ℕ) : ℤ) * v.2 ^ 2 = ((4 * n + 1 : ℕ) : ℤ) ∧
          Odd v.1 ∧ Even v.2) := by
    ext ⟨u, v⟩; simp only [Finset.mem_filter]
    refine ⟨fun ⟨hB, hsq⟩ ↦ ⟨hB, hsq, ?_, ?_⟩, fun ⟨hB, hsq, _, _⟩ ↦ ⟨hB, hsq⟩⟩
    · have hsq' : u ^ 2 + 2 * v ^ 2 = 4 * (n : ℤ) + 1 := by exact_mod_cast hsq
      rcases Int.even_or_odd u with ⟨j, rfl⟩ | hodd
      · exfalso
        have : (j + j) ^ 2 + 2 * v ^ 2 = 2 * (2 * j ^ 2 + v ^ 2) := by ring
        omega
      · exact hodd
    · have hsq' : u ^ 2 + 2 * v ^ 2 = 4 * (n : ℤ) + 1 := by exact_mod_cast hsq
      rcases Int.even_or_odd u with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exfalso
        have : (j + j) ^ 2 + 2 * v ^ 2 = 2 * (2 * j ^ 2 + v ^ 2) := by ring
        omega
      · rcases Int.even_or_odd v with hev | ⟨k, rfl⟩
        · exact hev
        · exfalso
          have : (2 * j + 1) ^ 2 + 2 * (2 * k + 1) ^ 2 =
              4 * (j ^ 2 + j + 2 * k ^ 2 + 2 * k) + 3 := by ring
          omega
  rw [hS, card_odd_even_repr 2 (by decide) n, ← pronicTwoSqSet_def]

/-- Jacobi-symbol identity $2 |\mathcal{E}_1(n)| = \sum_{d \mid 4n+1} (-1/d) - \varepsilon(n)$. -/
theorem two_mul_card_pronicSqSet (n : ℕ) :
    2 * ((pronicSqSet n).card : ℤ) =
      (∑ d ∈ (4 * n + 1).divisors, jacobiSym (-1) d) - (pronicIndicator n : ℤ) := by
  have h1 : (r2 (4 * n + 1) : ℤ) =
      4 * (pronicIndicator n : ℤ) + 8 * ((pronicSqSet n).card : ℤ) := by
    exact_mod_cast r2_four_mul_add_one_eq_pronicSqSet n
  have h2 := r2_four_mul_add_one n; omega

/-- Jacobi-symbol identity $2 |\mathcal{E}_2(n)| = \sum_{d \mid 4n+1} (-2/d) - \varepsilon(n)$. -/
theorem two_mul_card_pronicTwoSqSet (n : ℕ) :
    2 * ((pronicTwoSqSet n).card : ℤ) =
      (∑ d ∈ (4 * n + 1).divisors, jacobiSym (-2) d) - (pronicIndicator n : ℤ) := by
  have h1 : (r12 (4 * n + 1) : ℤ) =
      2 * (pronicIndicator n : ℤ) + 4 * ((pronicTwoSqSet n).card : ℤ) := by
    exact_mod_cast r12_four_mul_add_one_eq_pronicTwoSqSet n
  have h2 := r12_four_mul_add_one n; omega

/-- Combined identity $2 |\mathcal{E}(n)| = \mathcal{D}(n) - 2 \varepsilon(n)$. -/
theorem two_mul_card_pronicOddSqSet (n : ℕ) :
    2 * ((pronicOddSqSet n).card : ℤ) = jacobiDivisorSum n - 2 * (pronicIndicator n : ℤ) := by
  have hadd : ((pronicOddSqSet n).card : ℤ) =
      ((pronicSqSet n).card : ℤ) + ((pronicTwoSqSet n).card : ℤ) := by
    exact_mod_cast card_pronicOddSqSet_eq_add n
  rw [jacobiDivisorSum_def]
  linarith [two_mul_card_pronicSqSet n, two_mul_card_pronicTwoSqSet n]

end PronicSetsAndParity

/-! ### Part 4: Modulo-$8$ Congruences for $F_0(4n + 1)$ and $F_1(4n + 1)$ -/

section CongruencesFourAddOne

private lemma oddRedCount_four_mul_add_one_eq (n : ℕ) :
    oddRedCount (4 * n + 1) = evenRedCount (4 * n + 1) := by
  simpa [show 2 * (2 * n) + 1 = 4 * n + 1 by omega] using
    (evenRedCount_two_mul_add_one (2 * n)).symm

/-- The Jacobi divisor sum $\mathcal{D}(n)$ is always even. -/
theorem even_jacobiDivisorSum (n : ℕ) : Even (jacobiDivisorSum n) :=
  ⟨((pronicOddSqSet n).card : ℤ) + (pronicIndicator n : ℤ), by
    linarith [two_mul_card_pronicOddSqSet n]⟩

/-- For every $n \in \mathbb{N}$, $\mathcal{D}(n)$ is congruent to $0$ or $2$ modulo $4$. -/
theorem jacobiDivisorSum_mod_four_zero_or_two (n : ℕ) :
    jacobiDivisorSum n ≡ 0 [ZMOD 4] ∨ jacobiDivisorSum n ≡ 2 [ZMOD 4] := by
  obtain ⟨k, hk⟩ := even_jacobiDivisorSum n
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; rw [Int.ModEq]; omega
  · right; rw [Int.ModEq]; omega

/-- Modulo-$8$ congruence for $F_0(4n + 1)$:
$F_0(4n + 1) \equiv \varepsilon(n) + 2 (\mathcal{D}(n) - 2 \varepsilon(n)) \pmod 8$. -/
theorem evenRedCount_four_mul_add_one_mod_eight (n : ℕ) :
    (evenRedCount (4 * n + 1) : ℤ) ≡
      (pronicIndicator n : ℤ) + 2 * (jacobiDivisorSum n - 2 * (pronicIndicator n : ℤ))
      [ZMOD 8] := by
  rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl, ← ZMod.intCast_eq_intCast_iff]
  have h1 := evenRedCount_four_mul_add_one_zmod_eight_eq_pronicOddSqSet n
  have h2 := congrArg (Int.castRingHom (ZMod 8)) (two_mul_card_pronicOddSqSet n)
  simp only [map_mul, map_sub, map_ofNat, map_natCast, eq_intCast] at h2
  push_cast; rw [h1, ← h2]; ring

/-- Modulo-$8$ congruence for $F_1(4n + 1)$:
$F_1(4n + 1) \equiv \varepsilon(n) + 2 (\mathcal{D}(n) - 2 \varepsilon(n)) \pmod 8$. -/
theorem oddRedCount_four_mul_add_one_mod_eight (n : ℕ) :
    (oddRedCount (4 * n + 1) : ℤ) ≡
      (pronicIndicator n : ℤ) + 2 * (jacobiDivisorSum n - 2 * (pronicIndicator n : ℤ))
      [ZMOD 8] := by
  rw [oddRedCount_four_mul_add_one_eq]; exact evenRedCount_four_mul_add_one_mod_eight n

/-- Complete four-case modulo-$8$ characterization of $F_0(4n + 1)$ in terms of $\varepsilon(n)$
and $\mathcal{D}(n) \bmod 4$. -/
theorem evenRedCount_four_mul_add_one_cases_mod_eight (n : ℕ) :
    (evenRedCount (4 * n + 1) ≡ 0 [MOD 8] ↔
      pronicIndicator n = 0 ∧ jacobiDivisorSum n ≡ 0 [ZMOD 4]) ∧
    (evenRedCount (4 * n + 1) ≡ 4 [MOD 8] ↔
      pronicIndicator n = 0 ∧ jacobiDivisorSum n ≡ 2 [ZMOD 4]) ∧
    (evenRedCount (4 * n + 1) ≡ 1 [MOD 8] ↔
      pronicIndicator n = 1 ∧ jacobiDivisorSum n ≡ 2 [ZMOD 4]) ∧
    (evenRedCount (4 * n + 1) ≡ 5 [MOD 8] ↔
      pronicIndicator n = 1 ∧ jacobiDivisorSum n ≡ 0 [ZMOD 4]) := by
  have hmod := evenRedCount_four_mul_add_one_mod_eight n
  rw [Int.ModEq] at hmod
  have hε := pronicIndicator_eq_zero_or_one n
  have hD := jacobiDivisorSum_mod_four_zero_or_two n
  simp only [Nat.ModEq, Int.ModEq] at hD ⊢
  rcases hε with hε | hε <;> rcases hD with hD | hD <;> rw [hε] at hmod ⊢ <;> omega

/-- Complete four-case modulo-$8$ characterization of $F_1(4n + 1)$ in terms of $\varepsilon(n)$
and $\mathcal{D}(n) \bmod 4$. -/
theorem oddRedCount_four_mul_add_one_cases_mod_eight (n : ℕ) :
    (oddRedCount (4 * n + 1) ≡ 0 [MOD 8] ↔
      pronicIndicator n = 0 ∧ jacobiDivisorSum n ≡ 0 [ZMOD 4]) ∧
    (oddRedCount (4 * n + 1) ≡ 4 [MOD 8] ↔
      pronicIndicator n = 0 ∧ jacobiDivisorSum n ≡ 2 [ZMOD 4]) ∧
    (oddRedCount (4 * n + 1) ≡ 1 [MOD 8] ↔
      pronicIndicator n = 1 ∧ jacobiDivisorSum n ≡ 2 [ZMOD 4]) ∧
    (oddRedCount (4 * n + 1) ≡ 5 [MOD 8] ↔
      pronicIndicator n = 1 ∧ jacobiDivisorSum n ≡ 0 [ZMOD 4]) := by
  rw [oddRedCount_four_mul_add_one_eq]; exact evenRedCount_four_mul_add_one_cases_mod_eight n

/-- Characterization of $F_0(4n + 1) \equiv 0 \pmod 8$: it holds if and only if $4n + 1$ is not a
perfect square and $\mathcal{D}(n) \equiv 0 \pmod 4$. -/
theorem evenRedCount_four_mul_add_one_modEq_zero_iff (n : ℕ) :
    evenRedCount (4 * n + 1) ≡ 0 [MOD 8] ↔
      ¬ IsSquare (4 * n + 1) ∧ jacobiDivisorSum n ≡ 0 [ZMOD 4] := by
  rw [(evenRedCount_four_mul_add_one_cases_mod_eight n).1,
    pronicIndicator_eq_zero_iff_not_isSquare]

/-- Characterization of $F_1(4n + 1) \equiv 0 \pmod 8$: it holds if and only if $4n + 1$ is not a
perfect square and $\mathcal{D}(n) \equiv 0 \pmod 4$. -/
theorem oddRedCount_four_mul_add_one_modEq_zero_iff (n : ℕ) :
    oddRedCount (4 * n + 1) ≡ 0 [MOD 8] ↔
      ¬ IsSquare (4 * n + 1) ∧ jacobiDivisorSum n ≡ 0 [ZMOD 4] := by
  rw [(oddRedCount_four_mul_add_one_cases_mod_eight n).1,
    pronicIndicator_eq_zero_iff_not_isSquare]

end CongruencesFourAddOne

/-! ### Part 5: Modulo-$8$ Congruences for $F_0(4n + 3)$ and $F_1(4n + 3)$ -/

section CongruencesFourAddThree

private lemma oddRedCount_four_mul_add_three_eq (n : ℕ) :
    oddRedCount (4 * n + 3) = evenRedCount (4 * n + 3) := by
  simpa [show 2 * (2 * n + 1) + 1 = 4 * n + 3 by omega] using
    (evenRedCount_two_mul_add_one (2 * n + 1)).symm

private lemma natAbs_le_pentagonal (k : ℤ) : k.natAbs ≤ pentagonal k := by
  zify; have h := two_mul_natCast_pentagonal k
  rcases le_or_gt 0 k with hk | hk
  · rw [abs_of_nonneg hk]; nlinarith
  · rw [abs_of_neg hk]; nlinarith

/-- Finite set of pairs $(r, s) \in \mathbb{Z}^2$ satisfying $2 P_r + 16 P_s = n$, where
$P_j = j(3j-1)/2$. -/
def pentagonalReprSet (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
    (fun p ↦ 2 * pentagonal p.1 + 16 * pentagonal p.2 = n)

/-- Defining formula for `pentagonalReprSet`. -/
lemma pentagonalReprSet_def (n : ℕ) :
    pentagonalReprSet n =
      ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
        (fun p ↦ 2 * pentagonal p.1 + 16 * pentagonal p.2 = n) := rfl

@[simp, grind =] theorem mem_pentagonalReprSet_iff (n : ℕ) (p : ℤ × ℤ) :
    p ∈ pentagonalReprSet n ↔ 2 * pentagonal p.1 + 16 * pentagonal p.2 = n := by
  rw [pentagonalReprSet_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · have := natAbs_le_pentagonal p.1; omega
  · have := natAbs_le_pentagonal p.2; omega

/-- Modulo-$8$ pentagonal-product reduction for $F_0(4n + 3)$:
$\sum_{n \ge 0} F_0(4n + 3) X^n = 4 f_2 f_{16}$ in `(ZMod 8)⟦X⟧`. -/
theorem evenRedSeries_four_mul_add_three_zmod_eight :
    (mk fun n ↦ (evenRedCount (4 * n + 3) : ZMod 8)) =
      4 * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
        expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 8)) := by
  set f1Z := pentagonalSeries ℤ; set f2Z := expand 2 (NeZero.ne 2) f1Z
  set f4Z := expand 4 (NeZero.ne 4) f1Z; set f16Z := expand 16 (NeZero.ne 16) f1Z
  set T : ℤ⟦X⟧ := f2Z * f4Z ^ 6 * Ring.inverse (f1Z ^ 8)
  have hu1 : IsUnit (f1Z ^ 8) := (isUnit_pentagonalSeries ℤ).pow 8
  have hT_mul : T * f1Z ^ 8 = f2Z * f4Z ^ 6 := by
    dsimp only [T]; rw [mul_assoc, Ring.inverse_mul_cancel _ hu1, mul_one]
  have hS43 : (mk fun n ↦ (evenRedCount (4 * n + 3) : ℤ)) = 4 * T := by
    refine hu1.mul_right_cancel ?_
    calc (mk fun n ↦ (evenRedCount (4 * n + 3) : ℤ)) * f1Z ^ 8
        = 4 * f2Z * f4Z ^ 6 := evenRedSeries_four_mul_add_three_mul ℤ
      _ = 4 * (T * f1Z ^ 8) := by rw [hT_mul]; ring
      _ = (4 * T) * f1Z ^ 8 := by ring
  have hmod2 : PowerSeries.map (Int.castRingHom (ZMod 2)) T =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) *
        expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 2)) := by
    set g1 := pentagonalSeries (ZMod 2); set g2 := expand 2 (NeZero.ne 2) g1
    set g4 := expand 4 (NeZero.ne 4) g1; set g8 := expand 8 (NeZero.ne 8) g1
    set g16 := expand 16 (NeZero.ne 16) g1
    have hg2 : g2 = g1 ^ 2 := expand_two_eq_sq_zmod_two g1
    have hg4 : g4 = g2 ^ 2 := by
      rw [← expand_two_eq_sq_zmod_two g2,
        expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl g1]
    have hg8 : g8 = g4 ^ 2 := by
      rw [← expand_two_eq_sq_zmod_two g4,
        expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl g1]
    have hg16 : g16 = g8 ^ 2 := by
      rw [← expand_two_eq_sq_zmod_two g8,
        expand_expand_eq (NeZero.ne 2) (NeZero.ne 8) (NeZero.ne 16) rfl g1]
    have hmap2 := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) hT_mul
    dsimp only [f2Z, f4Z, f1Z] at hmap2
    simp only [map_mul, map_pow, map_expand, map_pentagonalSeries_eq] at hmap2
    refine ((isUnit_pentagonalSeries (ZMod 2)).pow 8).mul_right_cancel ?_
    rw [hmap2]
    calc g2 * g4 ^ 6 = g2 * g4 ^ 4 * g4 ^ 2 := by ring
      _ = g2 * g16 * g1 ^ 8 := by rw [hg16, hg8, hg4, hg2]; ring
  ext n
  have hdvd2 : ((2 : ℕ) : ℤ) ∣ coeff n (T - f2Z * f16Z) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (Int.castRingHom (ZMod 2)) (coeff n (T - f2Z * f16Z)) = 0
    rw [← coeff_map, map_sub, hmod2]
    dsimp only [f2Z, f16Z, f1Z]
    rw [map_mul, map_expand, map_expand, map_pentagonalSeries_eq, sub_self, map_zero]
  have hdvd8 : ((8 : ℕ) : ℤ) ∣ coeff n (4 * T - 4 * f2Z * f16Z) := by
    obtain ⟨q, hq⟩ := hdvd2
    refine ⟨q, ?_⟩
    have hc : coeff n (4 * T - 4 * f2Z * f16Z) = 4 * coeff n (T - f2Z * f16Z) := by
      rw [show 4 * T - 4 * f2Z * f16Z = C (4 : ℤ) * (T - f2Z * f16Z) by simp; ring, coeff_C_mul]
    rw [hc, hq]; norm_num; ring
  have hzero8 : (Int.castRingHom (ZMod 8)) (coeff n (4 * T - 4 * f2Z * f16Z)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hdvd8
  rw [← coeff_map, map_sub, ← hS43] at hzero8
  dsimp only [f2Z, f16Z, f1Z] at hzero8
  rw [map_mul, map_mul, map_ofNat, map_expand, map_expand, map_pentagonalSeries_eq,
    map_mk_natCast, map_sub, sub_eq_zero] at hzero8
  exact hzero8

private lemma coeff_expand_pentagonalSeries_mul {R : Type*} [CommRing R] {c : ℕ} (hc : c ≠ 0)
    (k : ℤ) : coeff (c * pentagonal k) (expand c hc (pentagonalSeries R)) = (k.negOnePow : R) := by
  rw [coeff_expand_mul, coeff_pentagonalSeries_pentagonal]

private lemma coeff_expand_pentagonalSeries_eq_zero {R : Type*} [CommRing R] {c : ℕ} (hc : c ≠ 0)
    {m : ℕ} (hm : ∀ k : ℤ, c * pentagonal k ≠ m) :
    coeff m (expand c hc (pentagonalSeries R)) = 0 := by
  by_cases hd : c ∣ m
  · obtain ⟨q, rfl⟩ := hd
    rw [coeff_expand_mul]
    exact coeff_pentagonalSeries_eq_zero R fun ⟨k, hk⟩ ↦ hm k (by rw [hk])
  · exact coeff_expand_of_not_dvd c hc _ hd

private lemma coeff_expand_two_mul_expand_sixteen_pentagonal (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 16 (NeZero.ne 16) (pentagonalSeries R)) =
      ∑ p ∈ pentagonalReprSet n, (((p.1 + p.2).negOnePow : ℤ) : R) := by
  classical
  rw [coeff_mul]
  rw [← Finset.sum_filter_of_ne
    (p := fun kl : ℕ × ℕ ↦ (∃ r : ℤ, 2 * pentagonal r = kl.1) ∧
      ∃ s : ℤ, 16 * pentagonal s = kl.2)
    fun kl _ hne ↦ by
      by_contra hnot; rw [not_and_or] at hnot; push Not at hnot
      rcases hnot with h1 | h2
      · exact hne (by rw [coeff_expand_pentagonalSeries_eq_zero (NeZero.ne 2) h1, zero_mul])
      · exact hne (by rw [coeff_expand_pentagonalSeries_eq_zero (NeZero.ne 16) h2, mul_zero])]
  symm
  refine Finset.sum_nbij (fun p ↦ (2 * pentagonal p.1, 16 * pentagonal p.2)) ?_ ?_ ?_ ?_
  · intro p hp; rw [mem_pentagonalReprSet_iff] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr hp, ⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩
  · intro _ _ _ _ heq
    have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
    exact Prod.ext (pentagonal_injective (by omega)) (pentagonal_injective (by omega))
  · intro kl hkl; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hkl
    obtain ⟨hsum, ⟨r, hr⟩, ⟨s, hs⟩⟩ := hkl
    exact ⟨(r, s), Finset.mem_coe.mpr ((mem_pentagonalReprSet_iff n (r, s)).mpr
      (by dsimp only; omega)), Prod.ext hr hs⟩
  · intro p _
    dsimp only
    rw [coeff_expand_pentagonalSeries_mul, coeff_expand_pentagonalSeries_mul, Int.negOnePow_add,
      Units.val_mul, Int.cast_mul]

/-- Signed pentagonal representation congruence for $F_0(4n + 3)$ modulo $8$:
$F_0(4n + 3) \equiv 4 \sum_{2 P_r + 16 P_s = n} (-1)^{r + s} \pmod 8$. -/
theorem evenRedCount_four_mul_add_three_mod_eight (n : ℕ) :
    (evenRedCount (4 * n + 3) : ℤ) ≡
      4 * ∑ p ∈ pentagonalReprSet n, ((p.1 + p.2).negOnePow : ℤ) [ZMOD 8] := by
  rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl, ← ZMod.intCast_eq_intCast_iff]
  have h := congrArg (coeff n) evenRedSeries_four_mul_add_three_zmod_eight
  rw [coeff_mk, mul_assoc, (map_ofNat C 4).symm, coeff_C_mul,
    coeff_expand_two_mul_expand_sixteen_pentagonal] at h
  simpa using h

/-- Signed pentagonal representation congruence for $F_1(4n + 3)$ modulo $8$:
$F_1(4n + 3) \equiv 4 \sum_{2 P_r + 16 P_s = n} (-1)^{r + s} \pmod 8$. -/
theorem oddRedCount_four_mul_add_three_mod_eight (n : ℕ) :
    (oddRedCount (4 * n + 3) : ℤ) ≡
      4 * ∑ p ∈ pentagonalReprSet n, ((p.1 + p.2).negOnePow : ℤ) [ZMOD 8] := by
  rw [oddRedCount_four_mul_add_three_eq]; exact evenRedCount_four_mul_add_three_mod_eight n

/-- Parity criterion for $F_0(4n + 3) \pmod 8$ in terms of the number of representations
$n = 2 P_r + 16 P_s$: $F_0(4n + 3) \equiv 4 \pmod 8$ if the count is odd and $0 \pmod 8$ if it is
even. -/
theorem evenRedCount_four_mul_add_three_mod_eight_parity (n : ℕ) :
    evenRedCount (4 * n + 3) ≡ (if Odd (pentagonalReprSet n).card then 4 else 0) [MOD 8] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  have hz := (ZMod.intCast_eq_intCast_iff _ _ 8).mpr (evenRedCount_four_mul_add_three_mod_eight n)
  simp only [Int.cast_natCast, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Finset.mul_sum] at hz
  have hterm : ∀ p ∈ pentagonalReprSet n,
      (4 : ZMod 8) * (((p.1 + p.2).negOnePow : ℤ) : ZMod 8) = 4 := fun p _ ↦ by
    rcases Int.even_or_odd (p.1 + p.2) with hev | hodd
    · rw [Int.negOnePow_even _ hev]; decide
    · rw [Int.negOnePow_odd _ hodd]; decide
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm _ (4 : ZMod 8),
    four_mul_natCast_zmod_eight] at hz
  rw [hz]; split_ifs <;> simp

/-- Odd representation-count branch: if $\#\{(r, s) \in \mathbb{Z}^2 : 2 P_r + 16 P_s = n\}$ is
odd, then $F_0(4n + 3) \equiv 4 \pmod 8$. -/
theorem evenRedCount_four_mul_add_three_mod_eight_of_odd {n : ℕ}
    (h : Odd (pentagonalReprSet n).card) :
    evenRedCount (4 * n + 3) ≡ 4 [MOD 8] := by
  simpa [h] using evenRedCount_four_mul_add_three_mod_eight_parity n

/-- Even representation-count branch: if $\#\{(r, s) \in \mathbb{Z}^2 : 2 P_r + 16 P_s = n\}$ is
even, then $F_0(4n + 3) \equiv 0 \pmod 8$. -/
theorem evenRedCount_four_mul_add_three_mod_eight_of_even {n : ℕ}
    (h : Even (pentagonalReprSet n).card) :
    evenRedCount (4 * n + 3) ≡ 0 [MOD 8] := by
  simpa [Nat.not_odd_iff_even.mpr h] using evenRedCount_four_mul_add_three_mod_eight_parity n

/-- Parity criterion for $F_1(4n + 3) \pmod 8$ in terms of the number of representations
$n = 2 P_r + 16 P_s$. -/
theorem oddRedCount_four_mul_add_three_mod_eight_parity (n : ℕ) :
    oddRedCount (4 * n + 3) ≡ (if Odd (pentagonalReprSet n).card then 4 else 0) [MOD 8] := by
  rw [oddRedCount_four_mul_add_three_eq]; exact evenRedCount_four_mul_add_three_mod_eight_parity n

end CongruencesFourAddThree

/-! ### Part 6: Concrete Non-Vacuity Witnesses -/

section Witnesses

private lemma jacobiSym_neg_one_eval {d : ℕ} (hd : Odd d) :
    jacobiSym (-1) d = if d % 4 = 1 then 1 else -1 := by
  rw [jacobiSym.at_neg_one hd, ZMod.χ₄_nat_eq_if_mod_four]
  have : d % 2 = 1 := Nat.odd_iff.mp hd
  split_ifs <;> omega

private lemma jacobiSym_neg_two_eval {d : ℕ} (hd : Odd d) :
    jacobiSym (-2) d = if d % 8 = 1 ∨ d % 8 = 3 then 1 else -1 := by
  rw [jacobiSym.at_neg_two hd, ZMod.χ₈'_nat_eq_if_mod_eight]
  have : d % 2 = 1 := Nat.odd_iff.mp hd
  split_ifs <;> omega

/-- Concrete witnesses realizing all four modulo-$8$ residue classes of $F_0(4n + 1)$
($n = 4, 1, 0, 2$) and both parity branches of $F_0(4n + 3)$ ($n = 0, 1$). -/
theorem odd_mod_eight_witnesses :
    (evenRedCount 17 ≡ 0 [MOD 8] ∧ oddRedCount 17 ≡ 0 [MOD 8]) ∧
    evenRedCount 5 ≡ 4 [MOD 8] ∧
    evenRedCount 1 ≡ 1 [MOD 8] ∧
    evenRedCount 9 ≡ 5 [MOD 8] ∧
    evenRedCount 3 ≡ 4 [MOD 8] ∧
    evenRedCount 7 ≡ 0 [MOD 8] := by
  have hd17 : (17 : ℕ).divisors = {1, 17} := Nat.Prime.divisors (by decide)
  have hd5 : (5 : ℕ).divisors = {1, 5} := Nat.Prime.divisors (by decide)
  have hd9 : (9 : ℕ).divisors = {1, 3, 9} := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.divisors_prime_pow (by decide : Nat.Prime 3)]
    decide
  have hD17 : jacobiDivisorSum 4 = 4 := by
    rw [jacobiDivisorSum_def, show 4 * 4 + 1 = 17 by norm_num, hd17,
      Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      jacobiSym_neg_one_eval (by decide), jacobiSym_neg_one_eval (by decide),
      jacobiSym_neg_two_eval (by decide), jacobiSym_neg_two_eval (by decide)]
    norm_num
  have hD5 : jacobiDivisorSum 1 = 2 := by
    rw [jacobiDivisorSum_def, show 4 * 1 + 1 = 5 by norm_num, hd5,
      Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      jacobiSym_neg_one_eval (by decide), jacobiSym_neg_one_eval (by decide),
      jacobiSym_neg_two_eval (by decide), jacobiSym_neg_two_eval (by decide)]
    norm_num
  have hD9 : jacobiDivisorSum 2 = 4 := by
    rw [jacobiDivisorSum_def, show 4 * 2 + 1 = 9 by norm_num, hd9]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({3, 9} : Finset ℕ)),
      Finset.sum_pair (by decide : (3 : ℕ) ≠ 9),
      jacobiSym_neg_one_eval (by decide : Odd 1), jacobiSym_neg_one_eval (by decide : Odd 3),
      jacobiSym_neg_one_eval (by decide : Odd 9), jacobiSym_neg_two_eval (by decide : Odd 1),
      jacobiSym_neg_two_eval (by decide : Odd 3), jacobiSym_neg_two_eval (by decide : Odd 9)]
    norm_num
  have h17 : pronicIndicator 4 = 0 ∧ jacobiDivisorSum 4 ≡ 0 [ZMOD 4] :=
    ⟨by decide, by rw [hD17, Int.ModEq]; rfl⟩
  have h5 : pronicIndicator 1 = 0 ∧ jacobiDivisorSum 1 ≡ 2 [ZMOD 4] :=
    ⟨by decide, by rw [hD5, Int.ModEq]⟩
  have h1 : pronicIndicator 0 = 1 ∧ jacobiDivisorSum 0 ≡ 2 [ZMOD 4] :=
    ⟨by decide, by rw [jacobiDivisorSum_zero, Int.ModEq]⟩
  have h9 : pronicIndicator 2 = 1 ∧ jacobiDivisorSum 2 ≡ 0 [ZMOD 4] :=
    ⟨by decide, by rw [hD9, Int.ModEq]; rfl⟩
  have h3 : Odd (pentagonalReprSet 0).card := by
    have hp0 : pentagonal 0 = 0 := by have := two_mul_natCast_pentagonal 0; omega
    have hset : pentagonalReprSet 0 = {(0, 0)} := by
      ext ⟨r, s⟩
      simp only [mem_pentagonalReprSet_iff, Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun h ↦ ⟨pentagonal_injective (by omega : pentagonal r = pentagonal 0),
        pentagonal_injective (by omega : pentagonal s = pentagonal 0)⟩, ?_⟩
      rintro ⟨rfl, rfl⟩; simp [hp0]
    rw [hset, Finset.card_singleton]; exact odd_one
  have h7 : Even (pentagonalReprSet 1).card := by
    have hset : pentagonalReprSet 1 = ∅ := by
      ext ⟨r, s⟩; simp only [mem_pentagonalReprSet_iff, Finset.notMem_empty, iff_false]; omega
    rw [hset, Finset.card_empty]; exact ⟨0, rfl⟩
  exact ⟨⟨(evenRedCount_four_mul_add_one_cases_mod_eight 4).1.mpr h17,
      (oddRedCount_four_mul_add_one_cases_mod_eight 4).1.mpr h17⟩,
    (evenRedCount_four_mul_add_one_cases_mod_eight 1).2.1.mpr h5,
    (evenRedCount_four_mul_add_one_cases_mod_eight 0).2.2.1.mpr h1,
    (evenRedCount_four_mul_add_one_cases_mod_eight 2).2.2.2.mpr h9,
    evenRedCount_four_mul_add_three_mod_eight_of_odd h3,
    evenRedCount_four_mul_add_three_mod_eight_of_even h7⟩

end Witnesses

end Papers.arxiv_2607_07079
