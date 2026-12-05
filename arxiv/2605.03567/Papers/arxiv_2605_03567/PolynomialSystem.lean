module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Bernini, Stefano Bilotta, Elisa
   Pergola, "An Identity for Catalan Numbers via Restricted Dyck Paths", arXiv:2605.03567,
   https://arxiv.org/abs/2605.03567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomials `S^{(r,k)}(x)` and the Almost-Tridiagonal Linear System `A F = b`

This module formalizes the algebraic core of Section 4, Section 4.1, and the
polynomial reindexing identities of Section 5 of `arXiv:2605.03567`.

## Main definitions

- `Papers.arxiv_2605_03567.fibPoly`: the Chebyshev/Fibonacci polynomial
  `P_m(x) = ∑_{j=0}^{⌊m/2⌋} (-1)^j C(m - j, j) x^j`.
- `Papers.arxiv_2605_03567.sFormulaPoly`: the literal closed-form sum in Eq. (`\label{S}`,
  `main.tex:460–470`).
- `Papers.arxiv_2605_03567.sPoly`: the polynomial `S^{(r,k)}(x)` combining the explicit base
  cases `S^{(1,k)}`, `S^{(2,k)}`, `S^{(3,k)}` (`main.tex:452–456`) with Eq..
- `Papers.arxiv_2605_03567.ecoMatrix`: the `h × h` almost-tridiagonal matrix `A` over `ℤ⟦X⟧`
  from Section 4 (`main.tex:422–432`).
- `Papers.arxiv_2605_03567.candidateNum`: the numerator polynomial
  `(-1)^{C(h % 2 + i + 3, 2)} x^{i - 1} S^{(h + 1 - i, k)}(x)` from Eq..

## Main results

- `Papers.arxiv_2605_03567.sFormulaPoly_two_ne_sPoly_two`: witness that Eq. at
  `r = 2` equals `2x - x^{k+1} - 1 ≠ 2x - x^k - 1 = S^{(2,k)}(x)` (`main.tex:454,460–470`).
- `Papers.arxiv_2605_03567.ecoMatrix_mulVec_injective`: `A F = b` has a unique solution in
  `ℤ⟦X⟧`.
- `Papers.arxiv_2605_03567.ecoMatrix_mulVec_candidateNum`: direct verification that the
  candidate numerator vector satisfies `A · candidateNum = S^{(h,k)} · b`
  (Section 4.1, `main.tex:472–817`).
- `Papers.arxiv_2605_03567.firstRhsSum_eq_secMemberBis`: parity simplification (`main.tex:961`)
  and index change (`\label{secMemberBis}`, `main.tex:953–988`).
- `Papers.arxiv_2605_03567.fullRhs_eq_repaired`: exact reindexed closed form of the right-hand
  side of `S^{(h,k)}(x) D^{(h,k)}(x)` (`main.tex:914`), repairing the `O(x^k)` terms of
  `\label{PIPPO}` and `\label{PIPPO2}`.
-/

public section

namespace Papers.arxiv_2605_03567

open Finset Polynomial

/-! ### Sign-parity and binomial helpers -/

private theorem neg_one_pow_eq_of_mod_two {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two (n := a), neg_one_pow_eq_pow_mod_two (n := b), h]

private theorem neg_one_pow_sub_eq_mul {a b : ℕ} (h : b ≤ a) :
    (-1 : ℤ) ^ (a - b) = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b := by
  rw [← pow_add]
  apply neg_one_pow_eq_of_mod_two
  omega

private theorem choose_two_mod_two : ∀ n : ℕ, Nat.choose n 2 % 2 = (n / 2) % 2
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have ih := choose_two_mod_two n
    have hrec : Nat.choose (n + 2) 2 = Nat.choose n 2 + 2 * n + 1 := by
      have h1 : Nat.choose (n + 2) 2 = Nat.choose (n + 1) 1 + Nat.choose (n + 1) 2 :=
        Nat.choose_succ_succ (n + 1) 1
      have h2 : Nat.choose (n + 1) 2 = Nat.choose n 1 + Nat.choose n 2 :=
        Nat.choose_succ_succ n 1
      rw [h1, h2, Nat.choose_one_right, Nat.choose_one_right]
      omega
    have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
    rw [hrec, hdiv]
    clear hrec hdiv
    omega

private theorem half_le_choose_two {m : ℕ} (hm : 2 ≤ m) : m / 2 ≤ Nat.choose m 2 := by
  rw [Nat.choose_two_right]
  exact Nat.div_le_div_right (Nat.le_mul_of_pos_right m (by omega))

private theorem coeff_finset_sum_int {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  have h := map_sum (Polynomial.lcoeff ℤ d) f s
  exact h

/-- Parity identity from `main.tex:961`:
`C(h % 2 + ℓ + 3, 2) + C(h + 2 - ℓ, 2) ≡ ⌊(h + 1) / 2⌋ (mod 2)` for `ℓ ≤ h`. -/
theorem sign_exponent_parity {h ℓ : ℕ} (hℓh : ℓ ≤ h) :
    (Nat.choose (h % 2 + ℓ + 3) 2 + Nat.choose (h + 2 - ℓ) 2) % 2 = ((h + 1) / 2) % 2 := by
  rw [Nat.add_mod, choose_two_mod_two, choose_two_mod_two]
  omega

/-- At `ℓ = 1`, the sign `(-1)^{C(h % 2 + 4, 2)}` is always `1`. -/
theorem neg_one_pow_choose_first (h : ℕ) :
    (-1 : ℤ) ^ Nat.choose (h % 2 + 4) 2 = 1 := by
  have hmod : h % 2 = 0 ∨ h % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

/-- For every `h : ℕ`, `(-1)^{C(h + 1, 2)} = (-1)^{⌊(h + 1) / 2⌋}`. -/
theorem neg_one_pow_choose_succ_eq_half (h : ℕ) :
    (-1 : ℤ) ^ Nat.choose (h + 1) 2 = (-1 : ℤ) ^ ((h + 1) / 2) :=
  neg_one_pow_eq_of_mod_two (choose_two_mod_two (h + 1))

/-! ### Chebyshev / Fibonacci polynomials `P_m(x)` -/

/-- The Fibonacci-type polynomial `P_m(x) = ∑_{j=0}^{⌊m/2⌋} (-1)^j C(m - j, j) x^j`. -/
noncomputable def fibPoly (m : ℕ) : ℤ[X] :=
  ∑ j ∈ range (m / 2 + 1), Polynomial.C ((-1 : ℤ) ^ j * (Nat.choose (m - j) j : ℤ)) * X ^ j

theorem coeff_fibPoly (m d : ℕ) :
    (fibPoly m).coeff d = (-1 : ℤ) ^ d * (Nat.choose (m - d) d : ℤ) := by
  unfold fibPoly
  rw [coeff_finset_sum_int]
  simp only [coeff_C_mul_X_pow]
  by_cases hd : d < m / 2 + 1
  · rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hne
      simp [hne.symm]
    · intro hnot
      exact absurd (mem_range.mpr hd) hnot
  · rw [Finset.sum_eq_zero]
    · have hlt : m - d < d := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    · intro b hb
      have hb' := mem_range.mp hb
      simp [show d ≠ b by omega]

@[simp]
theorem fibPoly_zero : fibPoly 0 = 1 := by
  ext d
  rw [coeff_fibPoly, coeff_one]
  cases d <;> simp

@[simp]
theorem fibPoly_one : fibPoly 1 = 1 := by
  ext d
  rw [coeff_fibPoly, coeff_one]
  cases d with
  | zero => simp
  | succ d =>
    simp only [Nat.succ_ne_zero, ite_false, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero, one_ne_zero,
      false_and, Nat.cast_eq_zero, false_or]
    exact Nat.choose_eq_zero_of_lt (by omega)

theorem fibPoly_two : fibPoly 2 = 1 - X := by
  unfold fibPoly
  rw [show 2 / 2 + 1 = 2 by decide, sum_range_succ, sum_range_one]
  norm_num
  ring

theorem fibPoly_three : fibPoly 3 = 1 - 2 * X := by
  unfold fibPoly
  rw [show 3 / 2 + 1 = 2 by decide, sum_range_succ, sum_range_one]
  norm_num
  ring

theorem fibPoly_four : fibPoly 4 = 1 - 3 * X + X ^ 2 := by
  unfold fibPoly
  rw [show 4 / 2 + 1 = 3 by decide, sum_range_succ, sum_range_succ, sum_range_one]
  norm_num
  ring

theorem fibPoly_five : fibPoly 5 = 1 - 4 * X + 3 * X ^ 2 := by
  unfold fibPoly
  rw [show 5 / 2 + 1 = 3 by decide, sum_range_succ, sum_range_succ, sum_range_one]
  norm_num
  ring

/-- Three-term recurrence for `fibPoly`: `P_{m+2}(x) = P_{m+1}(x) - x P_m(x)`. -/
theorem fibPoly_add_two (m : ℕ) : fibPoly (m + 2) = fibPoly (m + 1) - X * fibPoly m := by
  ext d
  rw [coeff_sub, coeff_fibPoly, coeff_fibPoly]
  cases d with
  | zero => simp
  | succ j =>
    rw [coeff_X_mul, coeff_fibPoly]
    by_cases hjm : j ≤ m
    · have hsub : m + 2 - (j + 1) = (m - j) + 1 := by omega
      have hsub1 : m + 1 - (j + 1) = m - j := by omega
      rw [hsub, hsub1, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring
    · have hsub1 : m + 2 - (j + 1) = m + 1 - j := by omega
      have hsub2 : m + 1 - (j + 1) = m - j := by omega
      rw [hsub1, hsub2, Nat.choose_eq_zero_of_lt (by omega : m + 1 - j < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : m - j < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : m - j < j)]
      simp

/-! ### The polynomials `S^{(r,k)}(x)` and discrepancy at `r = 2` -/

/-- Literal closed-form sum from Eq. (`\label{S}`, `main.tex:460–470`). -/
noncomputable def sFormulaPoly (r k : ℕ) : ℤ[X] :=
  (∑ j ∈ range ((r + 1) / 2 + 1),
    Polynomial.C ((-1 : ℤ) ^ (Nat.choose (r + 1) 2 - j) *
      (Nat.choose (r - j + 1) j : ℤ)) * X ^ j) +
  ∑ j ∈ Icc 1 (r / 2),
    Polynomial.C ((-1 : ℤ) ^ (Nat.choose (r + 1) 2 - j + 1) *
      (Nat.choose (r - j - 1) (j - 1) : ℤ)) * X ^ (k + j)

theorem sFormulaPoly_eq_sum (r k : ℕ) :
    sFormulaPoly r k =
      (∑ j ∈ range ((r + 1) / 2 + 1),
        Polynomial.C ((-1 : ℤ) ^ (Nat.choose (r + 1) 2 - j) *
          (Nat.choose (r - j + 1) j : ℤ)) * X ^ j) +
      ∑ j ∈ Icc 1 (r / 2),
        Polynomial.C ((-1 : ℤ) ^ (Nat.choose (r + 1) 2 - j + 1) *
          (Nat.choose (r - j - 1) (j - 1) : ℤ)) * X ^ (k + j) := by
  rfl

/-- The polynomial `S^{(r,k)}(x)` combining the explicit base case
`S^{(2,k)}(x) = 2x - x^k - 1` (`main.tex:454`) with Eq. (`\label{S}`, `main.tex:460–470`). -/
noncomputable def sPoly (r k : ℕ) : ℤ[X] :=
  if r = 2 then 2 * X - X ^ k - 1 else sFormulaPoly r k

/-- Exact Chebyshev factorization of `sFormulaPoly r k` for `r ≥ 2`. -/
theorem sFormulaPoly_eq_fibPoly {r k : ℕ} (hr : 2 ≤ r) :
    sFormulaPoly r k =
      Polynomial.C ((-1 : ℤ) ^ Nat.choose (r + 1) 2) *
        (fibPoly (r + 1) + X ^ (k + 1) * fibPoly (r - 2)) := by
  unfold sFormulaPoly fibPoly
  have hc_ge : ∀ j ≤ (r + 1) / 2, j ≤ Nat.choose (r + 1) 2 := fun j hj ↦
    hj.trans (half_le_choose_two (by omega))
  rw [mul_add, mul_sum, ← mul_assoc, mul_sum]
  congr 1
  · refine sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ (r + 1) / 2 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hsub : r - j + 1 = r + 1 - j := by omega
    rw [hsub, neg_one_pow_sub_eq_mul (hc_ge j hj')]
    simp only [map_mul]
    ring
  · have hbij :
        ∑ j ∈ Icc 1 (r / 2),
          Polynomial.C ((-1 : ℤ) ^ (Nat.choose (r + 1) 2 - j + 1) *
            (Nat.choose (r - j - 1) (j - 1) : ℤ)) * X ^ (k + j) =
        ∑ t ∈ range ((r - 2) / 2 + 1),
          Polynomial.C ((-1 : ℤ) ^ (Nat.choose (r + 1) 2 - t) *
            (Nat.choose ((r - 2) - t) t : ℤ)) * X ^ (k + (t + 1)) := by
      refine Finset.sum_nbij (fun j ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj
        rcases mem_Icc.mp hj with ⟨h1, h2⟩
        exact mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ heq
        rcases mem_Icc.mp hj₁ with ⟨h1, _⟩
        rcases mem_Icc.mp hj₂ with ⟨h2, _⟩
        dsimp only at heq
        omega
      · intro t ht
        refine ⟨t + 1, mem_Icc.mpr ⟨by omega, ?_⟩, by dsimp only; omega⟩
        have ht' := mem_range.mp ht
        omega
      · intro j hj
        rcases mem_Icc.mp hj with ⟨h1, h2⟩
        have hcle : j ≤ Nat.choose (r + 1) 2 := hc_ge j (by omega)
        have he1 : Nat.choose (r + 1) 2 - j + 1 = Nat.choose (r + 1) 2 - (j - 1) := by omega
        have he2 : r - j - 1 = r - 2 - (j - 1) := by omega
        have he3 : k + j = k + (j - 1 + 1) := by omega
        rw [he1, he2, he3]
    rw [hbij]
    refine sum_congr rfl fun t ht ↦ ?_
    have ht' : t ≤ (r - 2) / 2 := Nat.lt_succ_iff.mp (mem_range.mp ht)
    have hcle : t ≤ Nat.choose (r + 1) 2 := hc_ge t (by omega)
    rw [neg_one_pow_sub_eq_mul hcle]
    have hpow : (X : ℤ[X]) ^ (k + (t + 1)) = X ^ (k + 1) * X ^ t := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    simp only [map_mul]
    ring

theorem sPoly_eq_sFormulaPoly {r k : ℕ} (hr : r ≠ 2) : sPoly r k = sFormulaPoly r k := by
  simp [sPoly, hr]

/-- Base case `S^{(1,k)}(x) = x - 1` (`main.tex:453`). -/
theorem sPoly_one (k : ℕ) : sPoly 1 k = X - 1 := by
  have h1 : sPoly 1 k = sFormulaPoly 1 k := by simp [sPoly]
  rw [h1]
  unfold sFormulaPoly
  have h0 : Icc 1 (1 / 2) = ∅ := by decide
  rw [h0, sum_empty, add_zero]
  rw [show (1 + 1) / 2 + 1 = 2 by decide, sum_range_succ, sum_range_one]
  norm_num
  ring

/-- Base case `S^{(2,k)}(x) = 2x - x^k - 1` (`main.tex:454`). -/
theorem sPoly_two (k : ℕ) : sPoly 2 k = 2 * X - X ^ k - 1 := by
  simp [sPoly]

/-- Base case `S^{(3,k)}(x) = x^2 - 3x + x^{k+1} + 1` (`main.tex:455`). -/
theorem sPoly_three (k : ℕ) : sPoly 3 k = X ^ 2 - 3 * X + X ^ (k + 1) + 1 := by
  rw [sPoly_eq_sFormulaPoly (by decide), sFormulaPoly_eq_fibPoly (by decide)]
  rw [show Nat.choose (3 + 1) 2 = 6 by decide, fibPoly_four, fibPoly_one]
  norm_num
  ring

/-- Discrepancy witness for Eq. (`\label{S}`, `main.tex:460–470`) at `r = 2`:
`sFormulaPoly 2 k = 2x - x^{k+1} - 1 ≠ 2x - x^k - 1 = sPoly 2 k`. -/
theorem sFormulaPoly_two_eq (k : ℕ) : sFormulaPoly 2 k = 2 * X - X ^ (k + 1) - 1 := by
  rw [sFormulaPoly_eq_fibPoly le_rfl]
  rw [show Nat.choose (2 + 1) 2 = 3 by decide, fibPoly_three, fibPoly_zero]
  norm_num
  ring

/-- For every `k : ℕ`, the literal Eq. formula at `r = 2` disagrees with the
explicit base case `S^{(2,k)}(x) = 2x - x^k - 1` (`main.tex:454,460–470`). -/
theorem sFormulaPoly_two_ne_sPoly_two (k : ℕ) : sFormulaPoly 2 k ≠ sPoly 2 k := by
  rw [sFormulaPoly_two_eq, sPoly_two]
  intro heq
  have h := congrArg (fun p : ℤ[X] ↦ p.coeff (k + 1)) heq
  rcases k with _ | k
  · simp [coeff_X, coeff_one] at h
  · simp [coeff_X, coeff_X_pow] at h

/-- Normalized polynomial `Q^{(r,k)}(x) = (-1)^{C(r+1, 2)} S^{(r,k)}(x)` with constant term `1`. -/
noncomputable def qPoly (r k : ℕ) : ℤ[X] :=
  Polynomial.C ((-1 : ℤ) ^ Nat.choose (r + 1) 2) * sPoly r k

theorem sPoly_eq_mul_qPoly (r k : ℕ) :
    sPoly r k = Polynomial.C ((-1 : ℤ) ^ Nat.choose (r + 1) 2) * qPoly r k := by
  unfold qPoly
  rw [← mul_assoc, ← map_mul, ← pow_add, show Nat.choose (r + 1) 2 + Nat.choose (r + 1) 2 =
    2 * Nat.choose (r + 1) 2 by omega, pow_mul, neg_one_sq, one_pow, map_one, one_mul]

theorem qPoly_one (k : ℕ) : qPoly 1 k = 1 - X := by
  unfold qPoly
  rw [sPoly_one, show Nat.choose (1 + 1) 2 = 1 by decide]
  norm_num

theorem qPoly_two (k : ℕ) : qPoly 2 k = 1 - 2 * X + X ^ k := by
  unfold qPoly
  rw [sPoly_two, show Nat.choose (2 + 1) 2 = 3 by decide]
  norm_num
  ring

theorem qPoly_three (k : ℕ) : qPoly 3 k = 1 - 3 * X + X ^ 2 + X ^ (k + 1) := by
  unfold qPoly
  rw [sPoly_three, show Nat.choose (3 + 1) 2 = 6 by decide]
  norm_num
  ring

theorem qPoly_eq_fibPoly {r k : ℕ} (hr : 3 ≤ r) :
    qPoly r k = fibPoly (r + 1) + X ^ (k + 1) * fibPoly (r - 2) := by
  unfold qPoly
  rw [sPoly_eq_sFormulaPoly (by omega), sFormulaPoly_eq_fibPoly (by omega),
    ← mul_assoc, ← map_mul, ← pow_add, show Nat.choose (r + 1) 2 + Nat.choose (r + 1) 2 =
    2 * Nat.choose (r + 1) 2 by omega, pow_mul, neg_one_sq, one_pow, map_one, one_mul]

theorem qPoly_four (k : ℕ) : qPoly 4 k = 1 - 4 * X + 3 * X ^ 2 + X ^ (k + 1) - X ^ (k + 2) := by
  rw [qPoly_eq_fibPoly (by decide), fibPoly_five, fibPoly_two]
  ring

/-- Three-term recurrence for `Q^{(r,k)}(x)` when `r ≥ 3`:
`Q^{(r+2,k)}(x) = Q^{(r+1,k)}(x) - x Q^{(r,k)}(x)`. -/
theorem qPoly_add_two {r k : ℕ} (hr : 3 ≤ r) :
    qPoly (r + 2) k = qPoly (r + 1) k - X * qPoly r k := by
  rw [qPoly_eq_fibPoly (by omega), qPoly_eq_fibPoly (by omega), qPoly_eq_fibPoly hr]
  have h1 : r + 2 + 1 = (r + 1) + 2 := by omega
  have h2 : r + 2 - 2 = (r - 2) + 2 := by omega
  have h3 : r + 1 - 2 = (r - 2) + 1 := by omega
  rw [h1, h2, h3, fibPoly_add_two (r + 1), fibPoly_add_two (r - 2)]
  ring

/-- Constant coefficient of `Q^{(r,k)}(x)` is `1` for `r ≥ 1, k ≥ 1`. -/
theorem coeff_zero_qPoly {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) : (qPoly r k).coeff 0 = 1 := by
  rcases eq_or_ne r 1 with rfl | hr1
  · simp [qPoly_one]
  rcases eq_or_ne r 2 with rfl | hr2
  · simp [qPoly_two, show (0 : ℕ) ≠ k by omega]
  · rw [qPoly_eq_fibPoly (by omega), coeff_add, coeff_fibPoly, coeff_X_pow_mul']
    simp [show ¬ (k + 1 ≤ 0) by omega]

/-- Constant coefficient of `S^{(r,k)}(x)` is `(-1)^{C(r+1, 2)}` for `r ≥ 1, k ≥ 1`. -/
theorem coeff_zero_sPoly {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (sPoly r k).coeff 0 = (-1 : ℤ) ^ Nat.choose (r + 1) 2 := by
  rw [sPoly_eq_mul_qPoly, coeff_C_mul, coeff_zero_qPoly hr hk, mul_one]

/-- `S^{(r,k)}(x)` is a unit in `ℤ⟦X⟧` whenever `r ≥ 1` and `k ≥ 1`. -/
theorem isUnit_sPoly_toPowerSeries {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    IsUnit (sPoly r k : PowerSeries ℤ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    Polynomial.coeff_coe, coeff_zero_sPoly hr hk]
  exact IsUnit.pow _ isUnit_one.neg

/-- Sign simplification tying `(-1)^{C(h % 2 + ℓ + 3, 2)} S^{(h + 1 - ℓ, k)}(x)` to
`(-1)^{⌊(h + 1) / 2⌋} Q^{(h + 1 - ℓ, k)}(x)`. -/
theorem signed_sPoly_eq_qPoly {h k ℓ : ℕ} (hℓh : ℓ ≤ h) :
    Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + ℓ + 3) 2) * sPoly (h + 1 - ℓ) k =
      Polynomial.C ((-1 : ℤ) ^ ((h + 1) / 2)) * qPoly (h + 1 - ℓ) k := by
  rw [sPoly_eq_mul_qPoly (h + 1 - ℓ) k, ← mul_assoc, ← map_mul, ← pow_add]
  congr 2
  have hsub : h + 1 - ℓ + 1 = h + 2 - ℓ := by omega
  rw [hsub]
  exact neg_one_pow_eq_of_mod_two (sign_exponent_parity hℓh)

/-! ### The almost-tridiagonal linear system `A F = b` (Section 4) -/

/-- The geometric polynomial `1 + x + ... + x^{k - 3}` equal to `(1 - x^{k-2}) / (1 - x)`. -/
noncomputable def geomPoly (k : ℕ) : ℤ[X] :=
  ∑ j ∈ range (k - 2), X ^ j

theorem geomPoly_eq_sum (k : ℕ) : geomPoly k = ∑ j ∈ range (k - 2), X ^ j := by
  rfl

theorem one_sub_X_mul_geomPoly (k : ℕ) :
    (1 - X) * geomPoly k = 1 - X ^ (k - 2) := by
  unfold geomPoly
  have h := geom_sum_mul (X : ℤ[X]) (k - 2)
  have h' : ((1 : ℤ[X]) - X) * ∑ j ∈ range (k - 2), X ^ j =
      -((∑ j ∈ range (k - 2), (X : ℤ[X]) ^ j) * (X - 1)) := by
    ring
  rw [h', h]
  ring

theorem coeff_zero_geomPoly {k : ℕ} (hk : 3 ≤ k) : (geomPoly k).coeff 0 = 1 := by
  unfold geomPoly
  rw [coeff_finset_sum_int]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    simp [coeff_X_pow, hb.symm]
  · intro hnot
    exact absurd (mem_range.mpr (by omega)) hnot

/-- The `h × h` almost-tridiagonal matrix `A` over `ℤ⟦X⟧` from Section 4 (`main.tex:422–432`).
Here indices `i, j : Fin h` represent 1-based rows and columns `i + 1, j + 1`. -/
noncomputable def ecoMatrix (h k : ℕ) : Matrix (Fin h) (Fin h) (PowerSeries ℤ) :=
  Matrix.of fun i j ↦
    if i.val = 0 then
      if j.val = 0 then 1 else 0
    else if i.val + 1 = h then
      if j.val + 2 = h then PowerSeries.X
      else if j.val + 1 = h then
        -1 + PowerSeries.X + PowerSeries.X ^ 2 * (geomPoly k : PowerSeries ℤ)
      else 0
    else if i.val + 2 = h then
      if j.val + 3 = h then PowerSeries.X
      else if j.val + 2 = h then -1
      else if j.val + 1 = h then 1 + PowerSeries.X ^ (k - 1)
      else 0
    else if i.val + 3 = h then
      if j.val + 4 = h then PowerSeries.X
      else if j.val + 3 = h then -1
      else if j.val + 2 = h then 1
      else if j.val + 1 = h then -PowerSeries.X ^ (k - 1)
      else 0
    else
      if j.val + 1 = i.val then PowerSeries.X
      else if j.val = i.val then -1
      else if j.val = i.val + 1 then 1
      else 0

/-- The right-hand side vector `b = (1, 0, ..., 0)ᵀ` of the linear system `A F = b`. -/
noncomputable def ecoRhs (h : ℕ) : Fin h → PowerSeries ℤ :=
  fun i ↦ if i.val = 0 then 1 else 0

theorem ecoRhs_apply (h : ℕ) (i : Fin h) : ecoRhs h i = if i.val = 0 then 1 else 0 := by
  rfl

theorem toPowerSeries_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    ((∑ i ∈ s, f i : ℤ[X]) : PowerSeries ℤ) = ∑ i ∈ s, (f i : PowerSeries ℤ) := by
  have h := map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) f s
  simp only [Polynomial.coeToPowerSeries.ringHom_apply] at h
  exact h

/-- Row-by-row characterization of `A F = b` matching Eq. (`\label{F2_hk}`, `main.tex:404–415`). -/
theorem ecoMatrix_mulVec_apply {h k : ℕ} (hh : 4 ≤ h) (v : Fin h → PowerSeries ℤ) (i : Fin h) :
    Matrix.mulVec (ecoMatrix h k) v i =
      if h0 : i.val = 0 then
        v ⟨0, by omega⟩
      else if h1 : i.val + 1 = h then
        PowerSeries.X * v ⟨h - 2, by omega⟩ +
          (-1 + PowerSeries.X + PowerSeries.X ^ 2 * (geomPoly k : PowerSeries ℤ)) *
            v ⟨h - 1, by omega⟩
      else if h2 : i.val + 2 = h then
        PowerSeries.X * v ⟨h - 3, by omega⟩ - v ⟨h - 2, by omega⟩ +
          (1 + PowerSeries.X ^ (k - 1)) * v ⟨h - 1, by omega⟩
      else if h3 : i.val + 3 = h then
        PowerSeries.X * v ⟨h - 4, by omega⟩ - v ⟨h - 3, by omega⟩ +
          v ⟨h - 2, by omega⟩ - PowerSeries.X ^ (k - 1) * v ⟨h - 1, by omega⟩
      else
        PowerSeries.X * v ⟨i.val - 1, by omega⟩ - v i + v ⟨i.val + 1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, ecoMatrix, Matrix.of_apply]
  split_ifs with h0 h1 h2 h3
  · rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro j _ hj
      have : j.val ≠ 0 := fun e ↦ hj (Fin.ext e)
      simp [this]
    · intro hm; exact absurd (mem_univ _) hm
  · let a1 : Fin h := ⟨h - 2, by omega⟩
    let a2 : Fin h := ⟨h - 1, by omega⟩
    rw [← Finset.sum_subset (s₁ := {a1, a2}) (subset_univ _)]
    · rw [Finset.sum_pair (by intro he; have := congrArg Fin.val he; dsimp [a1, a2] at this; omega)]
      simp [a1, a2, show h - 2 + 2 = h by omega, show h - 1 + 2 ≠ h by omega,
        show h - 1 + 1 = h by omega]
    · intro j _ hj
      simp only [mem_insert, mem_singleton, not_or] at hj
      have hne1 : j.val + 2 ≠ h := fun e ↦ hj.1 (Fin.ext (by dsimp [a1]; omega))
      have hne2 : j.val + 1 ≠ h := fun e ↦ hj.2 (Fin.ext (by dsimp [a2]; omega))
      simp [hne1, hne2]
  · let a1 : Fin h := ⟨h - 3, by omega⟩
    let a2 : Fin h := ⟨h - 2, by omega⟩
    let a3 : Fin h := ⟨h - 1, by omega⟩
    let s : Finset (Fin h) := {a1, a2, a3}
    rw [← Finset.sum_subset (s₁ := s) (subset_univ _)]
    · simp only [s]
      rw [Finset.sum_insert (by simp [a1, a2, a3, Fin.ext_iff]; omega),
        Finset.sum_pair (by intro he; have := congrArg Fin.val he; dsimp [a2, a3] at this; omega)]
      simp [a1, a2, a3, show h - 3 + 3 = h by omega, show h - 2 + 3 ≠ h by omega,
        show h - 2 + 2 = h by omega, show h - 1 + 3 ≠ h by omega,
        show h - 1 + 2 ≠ h by omega, show h - 1 + 1 = h by omega]
      ring
    · intro j _ hj
      simp only [s, mem_insert, mem_singleton, not_or] at hj
      have hne1 : j.val + 3 ≠ h := fun e ↦ hj.1 (Fin.ext (by dsimp [a1]; omega))
      have hne2 : j.val + 2 ≠ h := fun e ↦ hj.2.1 (Fin.ext (by dsimp [a2]; omega))
      have hne3 : j.val + 1 ≠ h := fun e ↦ hj.2.2 (Fin.ext (by dsimp [a3]; omega))
      simp [hne1, hne2, hne3]
  · let a1 : Fin h := ⟨h - 4, by omega⟩
    let a2 : Fin h := ⟨h - 3, by omega⟩
    let a3 : Fin h := ⟨h - 2, by omega⟩
    let a4 : Fin h := ⟨h - 1, by omega⟩
    let s : Finset (Fin h) := {a1, a2, a3, a4}
    rw [← Finset.sum_subset (s₁ := s) (subset_univ _)]
    · simp only [s]
      rw [Finset.sum_insert (by simp [a1, a2, a3, a4, Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [a2, a3, a4, Fin.ext_iff]; omega),
        Finset.sum_pair (by intro he; have := congrArg Fin.val he; dsimp [a3, a4] at this; omega)]
      simp [a1, a2, a3, a4, show h - 4 + 4 = h by omega, show h - 3 + 4 ≠ h by omega,
        show h - 3 + 3 = h by omega, show h - 2 + 4 ≠ h by omega,
        show h - 2 + 3 ≠ h by omega, show h - 2 + 2 = h by omega,
        show h - 1 + 4 ≠ h by omega, show h - 1 + 3 ≠ h by omega,
        show h - 1 + 2 ≠ h by omega, show h - 1 + 1 = h by omega]
      ring
    · intro j _ hj
      simp only [s, mem_insert, mem_singleton, not_or] at hj
      have hne1 : j.val + 4 ≠ h := fun e ↦ hj.1 (Fin.ext (by dsimp [a1]; omega))
      have hne2 : j.val + 3 ≠ h := fun e ↦ hj.2.1 (Fin.ext (by dsimp [a2]; omega))
      have hne3 : j.val + 2 ≠ h := fun e ↦ hj.2.2.1 (Fin.ext (by dsimp [a3]; omega))
      have hne4 : j.val + 1 ≠ h := fun e ↦ hj.2.2.2 (Fin.ext (by dsimp [a4]; omega))
      simp [hne1, hne2, hne3, hne4]
  · let a1 : Fin h := ⟨i.val - 1, by omega⟩
    let a3 : Fin h := ⟨i.val + 1, by omega⟩
    let s : Finset (Fin h) := {a1, i, a3}
    rw [← Finset.sum_subset (s₁ := s) (subset_univ _)]
    · simp only [s]
      rw [Finset.sum_insert (by simp [a1, a3, Fin.ext_iff]; omega),
        Finset.sum_pair (by intro he; have := congrArg Fin.val he; dsimp [a3] at this; omega)]
      simp [a1, a3, show i.val - 1 + 1 = i.val by omega, show i.val + 1 + 1 ≠ i.val by omega]
      ring
    · intro j _ hj
      simp only [s, mem_insert, mem_singleton, not_or] at hj
      have hne1 : j.val + 1 ≠ i.val := fun e ↦ hj.1 (Fin.ext (by dsimp [a1]; omega))
      have hne2 : j.val ≠ i.val := fun e ↦ hj.2.1 (Fin.ext e)
      have hne3 : j.val ≠ i.val + 1 := fun e ↦ hj.2.2 (Fin.ext (by dsimp [a3]; omega))
      simp [hne1, hne2, hne3]

private theorem coeff_X_pow_mul_of_lt {n m : ℕ} (hm : 1 ≤ m) {f : PowerSeries ℤ}
    (hprev : ∀ d < n, PowerSeries.coeff d f = 0) :
    PowerSeries.coeff n (PowerSeries.X ^ m * f) = 0 := by
  by_cases hnm : m ≤ n
  · rw [PowerSeries.coeff_X_pow_mul', ite_eq_left hnm]
    exact hprev (n - m) (by omega)
  · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right hnm]

private theorem coeff_X_mul_of_lt {n : ℕ} {f : PowerSeries ℤ}
    (hprev : ∀ d < n, PowerSeries.coeff d f = 0) :
    PowerSeries.coeff n (PowerSeries.X * f) = 0 := by
  simpa using coeff_X_pow_mul_of_lt (m := 1) le_rfl hprev

private theorem coeff_last_row_eq_zero {h k n : ℕ} (hh : 4 ≤ h)
    {w : Fin h → PowerSeries ℤ} (hzero : Matrix.mulVec (ecoMatrix h k) w = 0)
    (hprev : ∀ m < n, ∀ j : Fin h, PowerSeries.coeff m (w j) = 0) :
    PowerSeries.coeff n (w ⟨h - 1, by omega⟩) = 0 := by
  have hrow := congrFun hzero ⟨h - 1, by omega⟩
  rw [ecoMatrix_mulVec_apply hh, Pi.zero_apply] at hrow
  simp only [show h - 1 ≠ 0 by omega, dite_false, show h - 1 + 1 = h by omega, dite_true] at hrow
  have hcoeff := congrArg (PowerSeries.coeff n) hrow
  rw [map_zero, map_add, coeff_X_mul_of_lt (fun m hm ↦ hprev m hm _), zero_add] at hcoeff
  have hexp :
      (-1 + PowerSeries.X + PowerSeries.X ^ 2 * (geomPoly k : PowerSeries ℤ)) *
        w ⟨h - 1, by omega⟩ =
      -(w ⟨h - 1, by omega⟩) + PowerSeries.X * w ⟨h - 1, by omega⟩ +
        PowerSeries.X ^ 2 * ((geomPoly k : PowerSeries ℤ) * w ⟨h - 1, by omega⟩) := by
    ring
  rw [hexp, map_add, map_add, map_neg,
    coeff_X_mul_of_lt (fun m hm ↦ hprev m hm _), add_zero] at hcoeff
  have hmul2 : PowerSeries.coeff n
      (PowerSeries.X ^ 2 * ((geomPoly k : PowerSeries ℤ) * w ⟨h - 1, by omega⟩)) = 0 := by
    apply coeff_X_pow_mul_of_lt (by decide)
    intro m hm
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hp2 : pq.2 < n := by
      have := Finset.mem_antidiagonal.mp hpq
      omega
    rw [hprev pq.2 hp2 _, mul_zero]
  rw [hmul2, add_zero, neg_eq_zero] at hcoeff
  exact hcoeff

/-- The linear system `A F = b` has at most one solution in `ℤ⟦X⟧` whenever `h ≥ 4` and `k ≥ 3`. -/
theorem ecoMatrix_mulVec_injective {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) :
    Function.Injective (Matrix.mulVec (ecoMatrix h k)) := by
  intro u v huv
  have hzero : Matrix.mulVec (ecoMatrix h k) (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  suffices hsub : u - v = 0 from sub_eq_zero.mp hsub
  funext i
  ext n
  rw [Pi.zero_apply, map_zero]
  suffices hall : ∀ n : ℕ, ∀ j : Fin h, PowerSeries.coeff n ((u - v) j) = 0 from hall n i
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hlast : PowerSeries.coeff n ((u - v) ⟨h - 1, by omega⟩) = 0 :=
      coeff_last_row_eq_zero hh hzero ih
    have hdown : ∀ d : ℕ, d < h → PowerSeries.coeff n ((u - v) ⟨h - 1 - d, by omega⟩) = 0 := by
      intro d
      induction d with
      | zero =>
        intro _
        simpa using hlast
      | succ d ihd =>
        intro hd
        set idx : Fin h := ⟨h - 1 - (d + 1), by omega⟩
        have hidx_val : idx.val = h - 1 - (d + 1) := rfl
        have hnext : PowerSeries.coeff n ((u - v) ⟨h - 1 - d, by omega⟩) = 0 := ihd (by omega)
        have hrow := congrFun hzero idx
        rw [ecoMatrix_mulVec_apply hh, Pi.zero_apply] at hrow
        have hcoeff := congrArg (PowerSeries.coeff n) hrow
        rw [map_zero] at hcoeff
        by_cases h0 : idx.val = 0
        · simp only [h0, dite_true] at hcoeff
          have heq : idx = ⟨0, by omega⟩ := Fin.ext h0
          rw [← heq] at hcoeff
          exact hcoeff
        · have hne1 : idx.val + 1 ≠ h := by omega
          by_cases h2 : idx.val + 2 = h
          · simp only [h0, hne1, dite_false, h2, dite_true] at hcoeff
            have hadd : (1 + PowerSeries.X ^ (k - 1)) * (u - v) ⟨h - 1, by omega⟩ =
                (u - v) ⟨h - 1, by omega⟩ +
                  PowerSeries.X ^ (k - 1) * (u - v) ⟨h - 1, by omega⟩ := by ring
            rw [hadd, map_add, map_sub, map_add,
              coeff_X_mul_of_lt (fun m hm ↦ ih m hm _),
              coeff_X_pow_mul_of_lt (by omega) (fun m hm ↦ ih m hm _),
              hlast] at hcoeff
            have heq : idx = ⟨h - 2, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq]
            omega
          · by_cases h3 : idx.val + 3 = h
            · simp only [h0, hne1, h2, dite_false, h3, dite_true] at hcoeff
              rw [map_sub, map_add, map_sub,
                coeff_X_mul_of_lt (fun m hm ↦ ih m hm _),
                coeff_X_pow_mul_of_lt (by omega) (fun m hm ↦ ih m hm _)] at hcoeff
              have heq_next : (⟨h - 2, by omega⟩ : Fin h) = ⟨h - 1 - d, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [heq_next, hnext] at hcoeff
              have heq : idx = ⟨h - 3, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [heq]
              omega
            · simp only [h0, hne1, h2, h3, dite_false] at hcoeff
              rw [map_add, map_sub, coeff_X_mul_of_lt (fun m hm ↦ ih m hm _)] at hcoeff
              have heq_next : (⟨idx.val + 1, by omega⟩ : Fin h) = ⟨h - 1 - d, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [heq_next, hnext] at hcoeff
              omega
    intro j
    have heq : j = ⟨h - 1 - (h - 1 - j.val), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]
    exact hdown (h - 1 - j.val) (by omega)

/-! ### Candidate solution of `A F = b` (Section 4.1) -/

/-- Numerator polynomial `(-1)^{C(h % 2 + (i + 1) + 3, 2)} x^i S^{(h - i, k)}(x)` for
1-indexed entry `i + 1` in Eq. (`\label{candidate}`, `main.tex:445–450`). -/
noncomputable def candidateNum (h k : ℕ) (i : Fin h) : ℤ[X] :=
  Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + (i.val + 1) + 3) 2) * X ^ i.val *
    sPoly (h - i.val) k

theorem candidateNum_apply (h k : ℕ) (i : Fin h) :
    candidateNum h k i =
      Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + (i.val + 1) + 3) 2) * X ^ i.val *
        sPoly (h - i.val) k := by
  rfl

/-- Simplified form of `candidateNum` in terms of `Q^{(h - i, k)}`. -/
theorem candidateNum_eq_qPoly {h k : ℕ} (i : Fin h) :
    candidateNum h k i =
      Polynomial.C ((-1 : ℤ) ^ ((h + 1) / 2)) * X ^ i.val * qPoly (h - i.val) k := by
  unfold candidateNum
  have h1 : Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + (i.val + 1) + 3) 2) * X ^ i.val *
      sPoly (h - i.val) k =
    X ^ i.val * (Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + (i.val + 1) + 3) 2) *
      sPoly (h + 1 - (i.val + 1)) k) := by
    have : h - i.val = h + 1 - (i.val + 1) := by omega
    rw [this]
    ring
  rw [h1, signed_sPoly_eq_qPoly (by omega)]
  have : h + 1 - (i.val + 1) = h - i.val := by omega
  rw [this]
  ring

/-- **Section 4.1 (`main.tex:472–817`)**: The candidate numerator vector satisfies
`A · candidateNum = S^{(h,k)}(x) · b` in `ℤ⟦X⟧` for all `h ≥ 4` and `k ≥ 3`. -/
theorem ecoMatrix_mulVec_candidateNum {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) :
    Matrix.mulVec (ecoMatrix h k) (fun i ↦ (candidateNum h k i : PowerSeries ℤ)) =
      fun i ↦ (sPoly h k : PowerSeries ℤ) * ecoRhs h i := by
  funext i
  rw [ecoMatrix_mulVec_apply hh]
  set sgn : ℤ[X] := Polynomial.C ((-1 : ℤ) ^ ((h + 1) / 2))
  have hcoe : ∀ j : Fin h, (candidateNum h k j : PowerSeries ℤ) =
      ((sgn * (X ^ j.val * qPoly (h - j.val) k) : ℤ[X]) : PowerSeries ℤ) := by
    intro j
    rw [candidateNum_eq_qPoly, mul_assoc]
  simp only [ecoRhs]
  split_ifs with h0 h1 h2 h3
  · rw [mul_one]
    simp only [candidateNum, zero_add, pow_zero, mul_one, Nat.sub_zero,
      neg_one_pow_choose_first, map_one, one_mul]
  · rw [mul_zero, hcoe, hcoe]
    have hcore : qPoly 2 k + (-1 + X + X ^ 2 * geomPoly k) * qPoly 1 k = 0 := by
      rw [qPoly_two, qPoly_one]
      have hgeom : (1 - X) * geomPoly k = 1 - X ^ (k - 2) := one_sub_X_mul_geomPoly k
      have hpowk : (X : ℤ[X]) ^ 2 * X ^ (k - 2) = X ^ k := by
        rw [← pow_add]; congr 1; omega
      calc
        ((1 : ℤ[X]) - 2 * X + X ^ k) + (-1 + X + X ^ 2 * geomPoly k) * (1 - X)
            = 1 - 2 * X + X ^ k + (-1 + X) * (1 - X) + X ^ 2 * ((1 - X) * geomPoly k) := by ring
        _ = 1 - 2 * X + X ^ k + (-1 + X) * (1 - X) + X ^ 2 * (1 - X ^ (k - 2)) := by rw [hgeom]
        _ = 1 - 2 * X + X ^ k + (-1 + X) * (1 - X) + X ^ 2 - X ^ 2 * X ^ (k - 2) := by ring
        _ = 1 - 2 * X + X ^ k + (-1 + X) * (1 - X) + X ^ 2 - X ^ k := by rw [hpowk]
        _ = 0 := by ring
    have hpoly :
        (X : ℤ[X]) * (sgn * (X ^ (h - 2) * qPoly 2 k)) +
          (-1 + X + X ^ 2 * geomPoly k) * (sgn * (X ^ (h - 1) * qPoly 1 k)) = 0 := by
      have hp : (X : ℤ[X]) * X ^ (h - 2) = X ^ (h - 1) := by
        rw [← pow_succ', show h - 2 + 1 = h - 1 by omega]
      calc
        X * (sgn * (X ^ (h - 2) * qPoly 2 k)) +
            (-1 + X + X ^ 2 * geomPoly k) * (sgn * (X ^ (h - 1) * qPoly 1 k))
            = sgn * ((X * X ^ (h - 2)) * qPoly 2 k +
                X ^ (h - 1) * ((-1 + X + X ^ 2 * geomPoly k) * qPoly 1 k)) := by ring
        _ = sgn * (X ^ (h - 1) * (qPoly 2 k + (-1 + X + X ^ 2 * geomPoly k) * qPoly 1 k)) := by
              rw [hp]; ring
        _ = 0 := by rw [hcore, mul_zero, mul_zero]
    have hm1 : h - (h - 2) = 2 := by omega
    have hm2 : h - (h - 1) = 1 := by omega
    dsimp only
    rw [hm1, hm2]
    have hlift := congrArg (Polynomial.toPowerSeries (R := ℤ)) hpoly
    simpa [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
      Polynomial.coe_one, Polynomial.coe_neg] using hlift
  · rw [mul_zero, hcoe, hcoe, hcoe]
    have hcore : qPoly 3 k - qPoly 2 k + X * (1 + X ^ (k - 1)) * qPoly 1 k = 0 := by
      rw [qPoly_three, qPoly_two, qPoly_one]
      have hpow1 : (X : ℤ[X]) * X ^ (k - 1) = X ^ k := by
        rw [← pow_succ', show k - 1 + 1 = k by omega]
      have hpow2 : (X : ℤ[X]) ^ 2 * X ^ (k - 1) = X ^ (k + 1) := by
        rw [← pow_add]; congr 1; omega
      calc
        ((1 : ℤ[X]) - 3 * X + X ^ 2 + X ^ (k + 1)) - (1 - 2 * X + X ^ k) +
            X * (1 + X ^ (k - 1)) * (1 - X)
            = -X ^ k + X ^ (k + 1) + X * X ^ (k - 1) - X ^ 2 * X ^ (k - 1) := by ring
        _ = -X ^ k + X ^ (k + 1) + X ^ k - X ^ (k + 1) := by rw [hpow1, hpow2]
        _ = 0 := by ring
    have hpoly :
        (X : ℤ[X]) * (sgn * (X ^ (h - 3) * qPoly 3 k)) -
          sgn * (X ^ (h - 2) * qPoly 2 k) +
          (1 + X ^ (k - 1)) * (sgn * (X ^ (h - 1) * qPoly 1 k)) = 0 := by
      have hp1 : (X : ℤ[X]) * X ^ (h - 3) = X ^ (h - 2) := by
        rw [← pow_succ', show h - 3 + 1 = h - 2 by omega]
      have hp2 : (X : ℤ[X]) ^ (h - 1) = X ^ (h - 2) * X := by
        rw [← pow_succ, show h - 2 + 1 = h - 1 by omega]
      calc
        X * (sgn * (X ^ (h - 3) * qPoly 3 k)) - sgn * (X ^ (h - 2) * qPoly 2 k) +
            (1 + X ^ (k - 1)) * (sgn * (X ^ (h - 1) * qPoly 1 k))
            = sgn * ((X * X ^ (h - 3)) * qPoly 3 k - X ^ (h - 2) * qPoly 2 k +
                (1 + X ^ (k - 1)) * ((X ^ (h - 2) * X) * qPoly 1 k)) := by rw [hp2]; ring
        _ = sgn * (X ^ (h - 2) * (qPoly 3 k - qPoly 2 k +
              X * (1 + X ^ (k - 1)) * qPoly 1 k)) := by rw [hp1]; ring
        _ = 0 := by rw [hcore, mul_zero, mul_zero]
    have hm1 : h - (h - 3) = 3 := by omega
    have hm2 : h - (h - 2) = 2 := by omega
    have hm3 : h - (h - 1) = 1 := by omega
    dsimp only
    rw [hm1, hm2, hm3]
    have hlift := congrArg (Polynomial.toPowerSeries (R := ℤ)) hpoly
    simpa [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_X, Polynomial.coe_one] using hlift
  · rw [mul_zero, hcoe, hcoe, hcoe, hcoe]
    have hcore : qPoly 4 k - qPoly 3 k + X * qPoly 2 k - X ^ (k + 1) * qPoly 1 k = 0 := by
      rw [qPoly_four, qPoly_three, qPoly_two, qPoly_one]
      have hp1 : (X : ℤ[X]) * X ^ k = X ^ (k + 1) := by rw [← pow_succ']
      have hp2 : (X : ℤ[X]) ^ (k + 1) * X = X ^ (k + 2) := by rw [← pow_succ]
      calc
        ((1 : ℤ[X]) - 4 * X + 3 * X ^ 2 + X ^ (k + 1) - X ^ (k + 2)) -
            (1 - 3 * X + X ^ 2 + X ^ (k + 1)) +
            X * (1 - 2 * X + X ^ k) - X ^ (k + 1) * (1 - X)
            = -X ^ (k + 2) + X * X ^ k - X ^ (k + 1) + X ^ (k + 1) * X := by ring
        _ = -X ^ (k + 2) + X ^ (k + 1) - X ^ (k + 1) + X ^ (k + 2) := by rw [hp1, hp2]
        _ = 0 := by ring
    have hpoly :
        (X : ℤ[X]) * (sgn * (X ^ (h - 4) * qPoly 4 k)) -
          sgn * (X ^ (h - 3) * qPoly 3 k) +
          sgn * (X ^ (h - 2) * qPoly 2 k) -
          X ^ (k - 1) * (sgn * (X ^ (h - 1) * qPoly 1 k)) = 0 := by
      have hp1 : (X : ℤ[X]) * X ^ (h - 4) = X ^ (h - 3) := by
        rw [← pow_succ', show h - 4 + 1 = h - 3 by omega]
      have hp2 : (X : ℤ[X]) ^ (h - 2) = X ^ (h - 3) * X := by
        rw [← pow_succ, show h - 3 + 1 = h - 2 by omega]
      have hp3 : (X : ℤ[X]) ^ (k - 1) * X ^ (h - 1) = X ^ (h - 3) * X ^ (k + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc
        X * (sgn * (X ^ (h - 4) * qPoly 4 k)) - sgn * (X ^ (h - 3) * qPoly 3 k) +
            sgn * (X ^ (h - 2) * qPoly 2 k) -
            X ^ (k - 1) * (sgn * (X ^ (h - 1) * qPoly 1 k))
            = sgn * ((X * X ^ (h - 4)) * qPoly 4 k - X ^ (h - 3) * qPoly 3 k +
                (X ^ (h - 3) * X) * qPoly 2 k -
                (X ^ (k - 1) * X ^ (h - 1)) * qPoly 1 k) := by rw [hp2]; ring
        _ = sgn * (X ^ (h - 3) * (qPoly 4 k - qPoly 3 k + X * qPoly 2 k -
              X ^ (k + 1) * qPoly 1 k)) := by rw [hp1, hp3]; ring
        _ = 0 := by rw [hcore, mul_zero, mul_zero]
    have hm1 : h - (h - 4) = 4 := by omega
    have hm2 : h - (h - 3) = 3 := by omega
    have hm3 : h - (h - 2) = 2 := by omega
    have hm4 : h - (h - 1) = 1 := by omega
    dsimp only
    rw [hm1, hm2, hm3, hm4]
    have hlift := congrArg (Polynomial.toPowerSeries (R := ℤ)) hpoly
    simpa [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_X] using hlift
  · rw [mul_zero, hcoe, hcoe, hcoe]
    set r := h - (i.val + 1)
    have hr3 : 3 ≤ r := by omega
    have hcore : qPoly (r + 2) k - qPoly (r + 1) k + X * qPoly r k = 0 := by
      rw [qPoly_add_two hr3]; ring
    have hpoly :
        (X : ℤ[X]) * (sgn * (X ^ (i.val - 1) * qPoly (r + 2) k)) -
          sgn * (X ^ i.val * qPoly (r + 1) k) +
          sgn * (X ^ (i.val + 1) * qPoly r k) = 0 := by
      have hp1 : (X : ℤ[X]) * X ^ (i.val - 1) = X ^ i.val := by
        rw [← pow_succ', show i.val - 1 + 1 = i.val by omega]
      have hp2 : (X : ℤ[X]) ^ (i.val + 1) = X ^ i.val * X := by rw [pow_succ]
      calc
        X * (sgn * (X ^ (i.val - 1) * qPoly (r + 2) k)) -
            sgn * (X ^ i.val * qPoly (r + 1) k) +
            sgn * (X ^ (i.val + 1) * qPoly r k)
            = sgn * ((X * X ^ (i.val - 1)) * qPoly (r + 2) k -
                X ^ i.val * qPoly (r + 1) k +
                (X ^ i.val * X) * qPoly r k) := by rw [hp2]; ring
        _ = sgn * (X ^ i.val * (qPoly (r + 2) k - qPoly (r + 1) k + X * qPoly r k)) := by
              rw [hp1]; ring
        _ = 0 := by rw [hcore, mul_zero, mul_zero]
    have hm1 : h - (i.val - 1) = r + 2 := by omega
    have hm2 : h - i.val = r + 1 := by omega
    dsimp only
    rw [hm1, hm2]
    have hlift := congrArg (Polynomial.toPowerSeries (R := ℤ)) hpoly
    simpa [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_X] using hlift

/-! ### Section 5 polynomial reindexing identities -/

/-- The first RHS polynomial sum in Eq. (`\label{secondMember}`, `main.tex:953–955`). -/
noncomputable def firstRhsSum (h : ℕ) : ℤ[X] :=
  ∑ ℓ ∈ Icc 1 h, ∑ j ∈ range ((h + 2 - ℓ) / 2 + 1),
    Polynomial.C ((-1 : ℤ) ^ (Nat.choose (h % 2 + ℓ + 3) 2 + Nat.choose (h + 2 - ℓ) 2 - j) *
      (Nat.choose (h + 2 - ℓ - j) j : ℤ)) * X ^ (ℓ - 1 + j)

/-- Reindexed first RHS polynomial sum from Eq. (`\label{secMemberBis}`, `main.tex:986–988`). -/
noncomputable def secMemberBisPoly (h : ℕ) : ℤ[X] :=
  ∑ n ∈ range (h + 1),
    Polynomial.C (∑ t ∈ Icc (n / h) (min n (h - n + 1)),
      (-1 : ℤ) ^ ((h + 1) / 2 - t) * (Nat.choose (h - n + 1) t : ℤ)) * X ^ n

/-- Reindexing identity `firstRhsSum h = secMemberBisPoly h` (`main.tex:953–988`). -/
theorem firstRhsSum_eq_secMemberBis {h : ℕ} (hh : 1 ≤ h) :
    firstRhsSum h = secMemberBisPoly h := by
  ext n
  unfold firstRhsSum secMemberBisPoly
  rw [coeff_finset_sum_int, coeff_finset_sum_int]
  simp only [coeff_finset_sum_int, coeff_C_mul_X_pow]
  have hrhs :
      ∑ m ∈ range (h + 1),
        (if n = m then
          ∑ t ∈ Icc (m / h) (min m (h - m + 1)),
            (-1 : ℤ) ^ ((h + 1) / 2 - t) * (Nat.choose (h - m + 1) t : ℤ)
         else 0) =
      if n ≤ h then
        ∑ t ∈ Icc (n / h) (min n (h - n + 1)),
          (-1 : ℤ) ^ ((h + 1) / 2 - t) * (Nat.choose (h - n + 1) t : ℤ)
      else 0 := by
    by_cases hn : n ≤ h
    · rw [ite_eq_left hn, Finset.sum_eq_single n]
      · simp
      · intro m _ hm; simp [hm.symm]
      · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hn, Finset.sum_eq_zero]
      intro m hm
      have hm' := mem_range.mp hm
      simp [show n ≠ m by omega]
  rw [hrhs]
  by_cases hn : n ≤ h
  · rw [ite_eq_left hn]
    have hsig_eq :
        (∑ ℓ ∈ Icc 1 h, ∑ j ∈ range ((h + 2 - ℓ) / 2 + 1),
          if n = ℓ - 1 + j then
            (-1 : ℤ) ^ (Nat.choose (h % 2 + ℓ + 3) 2 + Nat.choose (h + 2 - ℓ) 2 - j) *
              (Nat.choose (h + 2 - ℓ - j) j : ℤ)
          else 0) =
        ∑ p ∈ ((Icc 1 h).sigma (fun ℓ ↦ range ((h + 2 - ℓ) / 2 + 1))).filter
            (fun p ↦ n = p.1 - 1 + p.2),
          (-1 : ℤ) ^ (Nat.choose (h % 2 + p.1 + 3) 2 + Nat.choose (h + 2 - p.1) 2 - p.2) *
            (Nat.choose (h + 2 - p.1 - p.2) p.2 : ℤ) := by
      rw [Finset.sum_filter, Finset.sum_sigma]
    rw [hsig_eq]
    refine Finset.sum_nbij (fun p ↦ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases mem_filter.mp hp with ⟨hsig, hne⟩
      rcases mem_sigma.mp hsig with ⟨hℓ, hj⟩
      rcases mem_Icc.mp hℓ with ⟨hℓ1, hℓh⟩
      have hj' := mem_range.mp hj
      refine mem_Icc.mpr ⟨?_, ?_⟩
      · have hdiv : n / h = if n = h then 1 else 0 := by
          by_cases he : n = h
          · rw [ite_eq_left he, he, Nat.div_self hh]
          · rw [ite_eq_right he, Nat.div_eq_of_lt (by omega)]
        rw [hdiv]
        split_ifs <;> omega
      · exact le_min (by omega) (by omega)
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases mem_filter.mp hp₁ with ⟨hsig1, hne1⟩
      rcases mem_filter.mp hp₂ with ⟨hsig2, hne2⟩
      rcases mem_sigma.mp hsig1 with ⟨hℓ1, _⟩
      rcases mem_sigma.mp hsig2 with ⟨hℓ2, _⟩
      rcases mem_Icc.mp hℓ1 with ⟨_, _⟩
      rcases mem_Icc.mp hℓ2 with ⟨_, _⟩
      dsimp only at heq
      ext
      · omega
      · exact heq_of_eq heq
    · intro t ht
      rcases mem_Icc.mp ht with ⟨htlo, hthi⟩
      have ht1 : t ≤ n := (le_min_iff.mp hthi).1
      have ht2 : t ≤ h - n + 1 := (le_min_iff.mp hthi).2
      have hdiv : n / h = if n = h then 1 else 0 := by
        by_cases he : n = h
        · rw [ite_eq_left he, he, Nat.div_self hh]
        · rw [ite_eq_right he, Nat.div_eq_of_lt (by omega)]
      rw [hdiv] at htlo
      have hℓ_ub : n + 1 - t ≤ h := by
        split_ifs at htlo <;> omega
      refine ⟨⟨n + 1 - t, t⟩, ?_, rfl⟩
      rw [Finset.mem_coe, mem_filter, mem_sigma, mem_Icc, mem_range]
      dsimp only
      exact ⟨⟨⟨by omega, hℓ_ub⟩, by omega⟩, by omega⟩
    · intro p hp
      rcases mem_filter.mp hp with ⟨hsig, hne⟩
      rcases mem_sigma.mp hsig with ⟨hℓ, hj⟩
      rcases mem_Icc.mp hℓ with ⟨hℓ1, hℓh⟩
      have hj' := mem_range.mp hj
      have hsub : h + 2 - p.1 - p.2 = h - n + 1 := by omega
      rw [hsub]
      congr 1
      have hle1 : p.2 ≤ Nat.choose (h % 2 + p.1 + 3) 2 + Nat.choose (h + 2 - p.1) 2 := by
        have hch : p.2 ≤ Nat.choose (h + 2 - p.1) 2 :=
          (by omega : p.2 ≤ (h + 2 - p.1) / 2).trans (half_le_choose_two (by omega))
        omega
      have hle2 : p.2 ≤ (h + 1) / 2 := by omega
      rw [neg_one_pow_sub_eq_mul hle1, neg_one_pow_sub_eq_mul hle2]
      congr 1
      exact neg_one_pow_eq_of_mod_two (sign_exponent_parity hℓh)
  · rw [ite_eq_right hn]
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    rcases mem_Icc.mp hℓ with ⟨hℓ1, hℓh⟩
    have hj' := mem_range.mp hj
    have hlt : ℓ - 1 + j ≤ h := by omega
    simp [show n ≠ ℓ - 1 + j by omega]

/-- Exact reindexed `x^{k+n}` polynomial sum in `S^{(h,k)}(x) D^{(h,k)}(x)`, repairing the
`O(x^k)` terms of Eq. (`\label{PIPPO2}`, `main.tex:994,1007`). -/
noncomputable def secondRhsRepairedPoly (h k : ℕ) : ℤ[X] :=
  X ^ k * ∑ n ∈ Icc 1 (h - 2),
    Polynomial.C (∑ t ∈ Icc (max 1 (n + 3 - h)) (min n (h - n)),
      (-1 : ℤ) ^ ((h + 1) / 2 - t + 1) * (Nat.choose (h - n - 1) (t - 1) : ℤ)) * X ^ n

theorem secondRhsRepairedPoly_eq_sum (h k : ℕ) :
    secondRhsRepairedPoly h k =
      X ^ k * ∑ n ∈ Icc 1 (h - 2),
        Polynomial.C (∑ t ∈ Icc (max 1 (n + 3 - h)) (min n (h - n)),
          (-1 : ℤ) ^ ((h + 1) / 2 - t + 1) * (Nat.choose (h - n - 1) (t - 1) : ℤ)) * X ^ n := by
  rfl

/-- Full exact closed form of the right-hand side of `main.tex:914`:
`∑_{ℓ=1}^h (-1)^{C(h%2+ℓ+3,2)} x^{ℓ-1} S^{(h+1-ℓ,k)}(x) + x^h(x^{k-2}-1)(-1)^{C(h%2+h+3,2)}`.
Notice that the `x^h` term of `secMemberBisPoly h` and the `x^{k+h-2}` term of `ℓ = h - 1`
cancel identically against `x^h (x^{k-2} - 1) (-1)^{C(h%2+h+3,2)}`. -/
theorem fullRhs_eq_repaired {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) :
    (∑ ℓ ∈ Icc 1 h,
        Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + ℓ + 3) 2) * X ^ (ℓ - 1) *
          sPoly (h + 1 - ℓ) k) +
      X ^ h * (X ^ (k - 2) - 1) * Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + h + 3) 2) =
    (∑ n ∈ range h,
        Polynomial.C (∑ t ∈ Icc 0 (min n (h - n + 1)),
          (-1 : ℤ) ^ ((h + 1) / 2 - t) * (Nat.choose (h - n + 1) t : ℤ)) * X ^ n) +
      secondRhsRepairedPoly h k := by
  have hsplit_sPoly : ∀ ℓ ∈ Icc 1 h,
      Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + ℓ + 3) 2) * X ^ (ℓ - 1) *
        sPoly (h + 1 - ℓ) k =
      (∑ j ∈ range ((h + 2 - ℓ) / 2 + 1),
        Polynomial.C ((-1 : ℤ) ^ (Nat.choose (h % 2 + ℓ + 3) 2 + Nat.choose (h + 2 - ℓ) 2 - j) *
          (Nat.choose (h + 2 - ℓ - j) j : ℤ)) * X ^ (ℓ - 1 + j)) +
      (if ℓ = h then 0
       else if ℓ = h - 1 then
         -Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + (h - 1) + 3) 2) * X ^ (h + k - 2)
       else
         ∑ j ∈ Icc 1 ((h + 1 - ℓ) / 2),
           Polynomial.C ((-1 : ℤ) ^ (Nat.choose (h % 2 + ℓ + 3) 2 +
             Nat.choose (h + 2 - ℓ) 2 - j + 1) *
             (Nat.choose (h - ℓ - j) (j - 1) : ℤ)) * X ^ (k + (ℓ - 1 + j))) := by
    intro ℓ hℓ
    rcases mem_Icc.mp hℓ with ⟨hℓ1, hℓh⟩
    by_cases hℓ_h : ℓ = h
    · rw [hℓ_h]
      simp only [ite_true, add_zero, show h + 1 - h = 1 by omega, sPoly_one,
        show h + 2 - h = 2 by omega, show (2 : ℕ) / 2 + 1 = 2 by decide,
        sum_range_succ, range_zero, sum_empty, zero_add]
      have hpar : (-1 : ℤ) ^ (Nat.choose (h % 2 + h + 3) 2 + 1) =
          -(-1 : ℤ) ^ Nat.choose (h % 2 + h + 3) 2 := by rw [pow_succ]; ring
      have hpar0 : (-1 : ℤ) ^ (Nat.choose (h % 2 + h + 3) 2 + 1 - 1) =
          (-1 : ℤ) ^ Nat.choose (h % 2 + h + 3) 2 := by simp
      have hpow : (X : ℤ[X]) ^ (h - 1 + 1) = X ^ (h - 1) * X := by rw [pow_succ]
      simp only [Nat.choose_self, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        show (2 : ℕ) - 1 = 1 by decide]
      rw [hpar, hpar0, hpow, map_neg]
      ring
    · rw [ite_eq_right hℓ_h]
      by_cases hℓ_hm1 : ℓ = h - 1
      · rw [hℓ_hm1]
        simp only [ite_true, show h + 1 - (h - 1) = 2 by omega, sPoly_two,
          show h + 2 - (h - 1) = 3 by omega, show (3 : ℕ) / 2 + 1 = 2 by decide,
          sum_range_succ, range_zero, sum_empty, zero_add]
        have hc3 : Nat.choose 3 2 = 3 := by decide
        have hpar0 : (-1 : ℤ) ^ (Nat.choose (h % 2 + (h - 1) + 3) 2 + 3) =
            -(-1 : ℤ) ^ Nat.choose (h % 2 + (h - 1) + 3) 2 := by
          rw [pow_add]; norm_num
        have hpar1 : (-1 : ℤ) ^ (Nat.choose (h % 2 + (h - 1) + 3) 2 + 3 - 1) =
            (-1 : ℤ) ^ Nat.choose (h % 2 + (h - 1) + 3) 2 := by
          rw [show Nat.choose (h % 2 + (h - 1) + 3) 2 + 3 - 1 =
            Nat.choose (h % 2 + (h - 1) + 3) 2 + 2 by omega, pow_add]; norm_num
        have hpow1 : (X : ℤ[X]) ^ (h - 1 - 1 + 1) = X ^ (h - 1 - 1) * X := by rw [pow_succ]
        have hpow2 : (X : ℤ[X]) ^ (h - 1 - 1) * X ^ k = X ^ (h + k - 2) := by
          rw [← pow_add]; congr 1; omega
        simp only [hc3, Nat.sub_zero, Nat.choose_zero_right, show (3 : ℕ) - 1 = 2 by decide,
          show Nat.choose 2 1 = 2 by decide, add_zero, Nat.cast_one, Nat.cast_ofNat, mul_one]
        rw [hpar0, hpar1, hpow1, map_neg, map_mul]
        calc
          Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + (h - 1) + 3) 2) * X ^ (h - 1 - 1) *
              (2 * X - X ^ k - 1)
              = -Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + (h - 1) + 3) 2) * X ^ (h - 1 - 1) +
                  Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + (h - 1) + 3) 2) *
                    Polynomial.C 2 * (X ^ (h - 1 - 1) * X) -
                  Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + (h - 1) + 3) 2) *
                    (X ^ (h - 1 - 1) * X ^ k) := by
                simp only [map_ofNat]; ring
          _ = _ := by rw [hpow2]; simp only [map_ofNat]; ring
      · rw [ite_eq_right hℓ_hm1]
        have hr3 : 3 ≤ h + 1 - ℓ := by omega
        rw [sPoly_eq_sFormulaPoly (by omega)]
        unfold sFormulaPoly
        rw [mul_add, mul_sum, mul_sum]
        have hsub1 : h + 1 - ℓ + 1 = h + 2 - ℓ := by omega
        congr 1
        · refine sum_congr (by rw [hsub1]) fun j hj ↦ ?_
          have hj' : j ≤ (h + 2 - ℓ) / 2 := Nat.lt_succ_iff.mp (mem_range.mp hj)
          have hcle : j ≤ Nat.choose (h + 2 - ℓ) 2 :=
            hj'.trans (half_le_choose_two (by omega))
          have hexp : Nat.choose (h % 2 + ℓ + 3) 2 + (Nat.choose (h + 2 - ℓ) 2 - j) =
              Nat.choose (h % 2 + ℓ + 3) 2 + Nat.choose (h + 2 - ℓ) 2 - j := by omega
          have hch : h + 1 - ℓ - j + 1 = h + 2 - ℓ - j := by omega
          rw [hsub1, hch]
          calc
            Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + ℓ + 3) 2) * X ^ (ℓ - 1) *
                (Polynomial.C ((-1 : ℤ) ^ (Nat.choose (h + 2 - ℓ) 2 - j) *
                  (Nat.choose (h + 2 - ℓ - j) j : ℤ)) * X ^ j)
                = Polynomial.C (((-1 : ℤ) ^ Nat.choose (h % 2 + ℓ + 3) 2 *
                    (-1 : ℤ) ^ (Nat.choose (h + 2 - ℓ) 2 - j)) *
                    (Nat.choose (h + 2 - ℓ - j) j : ℤ)) * (X ^ (ℓ - 1) * X ^ j) := by
                  simp only [map_mul]; ring
            _ = _ := by rw [← pow_add, hexp, ← pow_add]
        · refine sum_congr rfl fun j hj ↦ ?_
          rcases mem_Icc.mp hj with ⟨hj1, hj2⟩
          have hcle : j ≤ Nat.choose (h + 2 - ℓ) 2 :=
            (by omega : j ≤ (h + 2 - ℓ) / 2).trans (half_le_choose_two (by omega))
          have hexp : Nat.choose (h % 2 + ℓ + 3) 2 + (Nat.choose (h + 2 - ℓ) 2 - j + 1) =
              Nat.choose (h % 2 + ℓ + 3) 2 + Nat.choose (h + 2 - ℓ) 2 - j + 1 := by omega
          have hch : h + 1 - ℓ - j - 1 = h - ℓ - j := by omega
          rw [hsub1, hch]
          calc
            Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + ℓ + 3) 2) * X ^ (ℓ - 1) *
                (Polynomial.C ((-1 : ℤ) ^ (Nat.choose (h + 2 - ℓ) 2 - j + 1) *
                  (Nat.choose (h - ℓ - j) (j - 1) : ℤ)) * X ^ (k + j))
                = Polynomial.C (((-1 : ℤ) ^ Nat.choose (h % 2 + ℓ + 3) 2 *
                    (-1 : ℤ) ^ (Nat.choose (h + 2 - ℓ) 2 - j + 1)) *
                    (Nat.choose (h - ℓ - j) (j - 1) : ℤ)) * (X ^ (ℓ - 1) * X ^ (k + j)) := by
                  simp only [map_mul]; ring
            _ = _ := by
              rw [← pow_add, hexp, ← pow_add, show ℓ - 1 + (k + j) = k + (ℓ - 1 + j) by omega]
  rw [Finset.sum_congr rfl hsplit_sPoly, Finset.sum_add_distrib]
  change firstRhsSum h + _ + _ = _
  rw [firstRhsSum_eq_secMemberBis (by omega)]
  have hsec_peel :
      secMemberBisPoly h =
        (∑ n ∈ range h,
          Polynomial.C (∑ t ∈ Icc 0 (min n (h - n + 1)),
            (-1 : ℤ) ^ ((h + 1) / 2 - t) * (Nat.choose (h - n + 1) t : ℤ)) * X ^ n) +
        Polynomial.C ((-1 : ℤ) ^ ((h + 1) / 2 - 1)) * X ^ h := by
    unfold secMemberBisPoly
    rw [sum_range_succ]
    congr 1
    · refine sum_congr rfl fun n hn ↦ ?_
      have hn' := mem_range.mp hn
      rw [Nat.div_eq_of_lt hn']
    · have hdiv : h / h = 1 := Nat.div_self (by omega)
      have hmin : min h (h - h + 1) = 1 := by omega
      rw [hdiv, hmin, Icc_self, sum_singleton]
      simp
  rw [hsec_peel]
  have hIcc_split :
      ∑ ℓ ∈ Icc 1 h,
        (if ℓ = h then (0 : ℤ[X])
         else if ℓ = h - 1 then
           -Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + (h - 1) + 3) 2) * X ^ (h + k - 2)
         else
           ∑ j ∈ Icc 1 ((h + 1 - ℓ) / 2),
             Polynomial.C ((-1 : ℤ) ^ (Nat.choose (h % 2 + ℓ + 3) 2 +
               Nat.choose (h + 2 - ℓ) 2 - j + 1) *
               (Nat.choose (h - ℓ - j) (j - 1) : ℤ)) * X ^ (k + (ℓ - 1 + j))) =
      (∑ ℓ ∈ Icc 1 (h - 2),
        ∑ j ∈ Icc 1 ((h + 1 - ℓ) / 2),
          Polynomial.C ((-1 : ℤ) ^ (Nat.choose (h % 2 + ℓ + 3) 2 +
            Nat.choose (h + 2 - ℓ) 2 - j + 1) *
            (Nat.choose (h - ℓ - j) (j - 1) : ℤ)) * X ^ (k + (ℓ - 1 + j))) -
        Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + (h - 1) + 3) 2) * X ^ (h + k - 2) := by
    have hmem_h : h ∈ Icc 1 h := mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hmem_hm1 : h - 1 ∈ (Icc 1 h).erase h :=
      mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    rw [← Finset.add_sum_erase _ _ hmem_h, ite_eq_left rfl, zero_add,
      ← Finset.add_sum_erase _ _ hmem_hm1, ite_eq_right (by omega), ite_eq_left rfl]
    have herase : ((Icc 1 h).erase h).erase (h - 1) = Icc 1 (h - 2) := by
      ext x
      simp only [mem_erase, mem_Icc]
      omega
    rw [herase]
    have hclean :
        ∑ ℓ ∈ Icc 1 (h - 2),
          (if ℓ = h then (0 : ℤ[X])
           else if ℓ = h - 1 then
             -Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + (h - 1) + 3) 2) * X ^ (h + k - 2)
           else
             ∑ j ∈ Icc 1 ((h + 1 - ℓ) / 2),
               Polynomial.C ((-1 : ℤ) ^ (Nat.choose (h % 2 + ℓ + 3) 2 +
                 Nat.choose (h + 2 - ℓ) 2 - j + 1) *
                 (Nat.choose (h - ℓ - j) (j - 1) : ℤ)) * X ^ (k + (ℓ - 1 + j))) =
        ∑ ℓ ∈ Icc 1 (h - 2),
          ∑ j ∈ Icc 1 ((h + 1 - ℓ) / 2),
            Polynomial.C ((-1 : ℤ) ^ (Nat.choose (h % 2 + ℓ + 3) 2 +
              Nat.choose (h + 2 - ℓ) 2 - j + 1) *
              (Nat.choose (h - ℓ - j) (j - 1) : ℤ)) * X ^ (k + (ℓ - 1 + j)) := by
      refine sum_congr rfl fun ℓ hℓ ↦ ?_
      rcases mem_Icc.mp hℓ with ⟨_, h2⟩
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hclean]
    ring
  rw [hIcc_split]
  have hcancel :
      Polynomial.C ((-1 : ℤ) ^ ((h + 1) / 2 - 1)) * X ^ h -
        Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + (h - 1) + 3) 2) * X ^ (h + k - 2) +
        X ^ h * (X ^ (k - 2) - 1) * Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + h + 3) 2) = 0 := by
    have hs1 : (-1 : ℤ) ^ Nat.choose (h % 2 + (h - 1) + 3) 2 =
        (-1 : ℤ) ^ Nat.choose (h % 2 + h + 3) 2 := by
      apply neg_one_pow_eq_of_mod_two
      rw [choose_two_mod_two, choose_two_mod_two]
      omega
    have hs2 : (-1 : ℤ) ^ ((h + 1) / 2 - 1) =
        (-1 : ℤ) ^ Nat.choose (h % 2 + h + 3) 2 := by
      have hp := sign_exponent_parity (h := h) (ℓ := h) le_rfl
      have hc2 : Nat.choose (h + 2 - h) 2 = 1 := by
        rw [show h + 2 - h = 2 by omega]; decide
      rw [hc2] at hp
      apply neg_one_pow_eq_of_mod_two
      omega
    have hpow : (X : ℤ[X]) ^ h * X ^ (k - 2) = X ^ (h + k - 2) := by
      rw [← pow_add]; congr 1; omega
    rw [hs1, hs2]
    calc
      Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + h + 3) 2) * X ^ h -
          Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + h + 3) 2) * X ^ (h + k - 2) +
          X ^ h * (X ^ (k - 2) - 1) * Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + h + 3) 2)
          = Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + h + 3) 2) *
              (X ^ h * X ^ (k - 2) - X ^ (h + k - 2)) := by ring
      _ = 0 := by rw [hpow, sub_self, mul_zero]
  have hsecond :
      ∑ ℓ ∈ Icc 1 (h - 2),
        ∑ j ∈ Icc 1 ((h + 1 - ℓ) / 2),
          Polynomial.C ((-1 : ℤ) ^ (Nat.choose (h % 2 + ℓ + 3) 2 +
            Nat.choose (h + 2 - ℓ) 2 - j + 1) *
            (Nat.choose (h - ℓ - j) (j - 1) : ℤ)) * X ^ (k + (ℓ - 1 + j)) =
      secondRhsRepairedPoly h k := by
    unfold secondRhsRepairedPoly
    ext d
    rw [coeff_finset_sum_int, coeff_X_pow_mul']
    simp only [coeff_finset_sum_int, coeff_C_mul_X_pow]
    by_cases hd : k ≤ d
    · rw [ite_eq_left hd]
      set n := d - k
      have hrhs :
          ∑ m ∈ Icc 1 (h - 2),
            (if n = m then
              ∑ t ∈ Icc (max 1 (m + 3 - h)) (min m (h - m)),
                (-1 : ℤ) ^ ((h + 1) / 2 - t + 1) * (Nat.choose (h - m - 1) (t - 1) : ℤ)
             else 0) =
          if 1 ≤ n ∧ n ≤ h - 2 then
            ∑ t ∈ Icc (max 1 (n + 3 - h)) (min n (h - n)),
              (-1 : ℤ) ^ ((h + 1) / 2 - t + 1) * (Nat.choose (h - n - 1) (t - 1) : ℤ)
          else 0 := by
        by_cases hnm : 1 ≤ n ∧ n ≤ h - 2
        · rw [ite_eq_left hnm, Finset.sum_eq_single n]
          · simp
          · intro m _ hm; simp [hm.symm]
          · intro hnot; exact absurd (mem_Icc.mpr hnm) hnot
        · rw [ite_eq_right hnm, Finset.sum_eq_zero]
          intro m hm
          rcases mem_Icc.mp hm with ⟨hm1, hm2⟩
          simp [show n ≠ m by omega]
      rw [hrhs]
      by_cases hnm : 1 ≤ n ∧ n ≤ h - 2
      · rw [ite_eq_left hnm]
        have hsig_eq :
            (∑ ℓ ∈ Icc 1 (h - 2), ∑ j ∈ Icc 1 ((h + 1 - ℓ) / 2),
              if d = k + (ℓ - 1 + j) then
                (-1 : ℤ) ^ (Nat.choose (h % 2 + ℓ + 3) 2 + Nat.choose (h + 2 - ℓ) 2 - j + 1) *
                  (Nat.choose (h - ℓ - j) (j - 1) : ℤ)
              else 0) =
            ∑ p ∈ ((Icc 1 (h - 2)).sigma (fun ℓ ↦ Icc 1 ((h + 1 - ℓ) / 2))).filter
                (fun p ↦ d = k + (p.1 - 1 + p.2)),
              (-1 : ℤ) ^ (Nat.choose (h % 2 + p.1 + 3) 2 + Nat.choose (h + 2 - p.1) 2 - p.2 + 1) *
                (Nat.choose (h - p.1 - p.2) (p.2 - 1) : ℤ) := by
          rw [Finset.sum_filter, Finset.sum_sigma]
        rw [hsig_eq]
        refine Finset.sum_nbij (fun p ↦ p.2) ?_ ?_ ?_ ?_
        · intro p hp
          rcases mem_filter.mp hp with ⟨hsig, hdeq⟩
          rcases mem_sigma.mp hsig with ⟨hℓ, hj⟩
          rcases mem_Icc.mp hℓ with ⟨hℓ1, hℓ2⟩
          rcases mem_Icc.mp hj with ⟨hj1, hj2⟩
          refine mem_Icc.mpr ⟨max_le hj1 (by omega), le_min (by omega) (by omega)⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          rcases mem_filter.mp hp₁ with ⟨hsig1, hdeq1⟩
          rcases mem_filter.mp hp₂ with ⟨hsig2, hdeq2⟩
          rcases mem_sigma.mp hsig1 with ⟨hℓ1, _⟩
          rcases mem_sigma.mp hsig2 with ⟨hℓ2, _⟩
          rcases mem_Icc.mp hℓ1 with ⟨_, _⟩
          rcases mem_Icc.mp hℓ2 with ⟨_, _⟩
          dsimp only at heq
          ext
          · omega
          · exact heq_of_eq heq
        · intro t ht
          rcases mem_Icc.mp ht with ⟨htlo, hthi⟩
          have ht1 : 1 ≤ t := (max_le_iff.mp htlo).1
          have ht2 : n + 3 - h ≤ t := (max_le_iff.mp htlo).2
          have ht3 : t ≤ n := (le_min_iff.mp hthi).1
          have ht4 : t ≤ h - n := (le_min_iff.mp hthi).2
          refine ⟨⟨n + 1 - t, t⟩, ?_, rfl⟩
          rw [Finset.mem_coe, mem_filter, mem_sigma, mem_Icc, mem_Icc]
          dsimp only
          exact ⟨⟨⟨by omega, by omega⟩, ⟨ht1, by omega⟩⟩, by omega⟩
        · intro p hp
          rcases mem_filter.mp hp with ⟨hsig, hdeq⟩
          rcases mem_sigma.mp hsig with ⟨hℓ, hj⟩
          rcases mem_Icc.mp hℓ with ⟨hℓ1, hℓ2⟩
          rcases mem_Icc.mp hj with ⟨hj1, hj2⟩
          have hsub : h - p.1 - p.2 = h - n - 1 := by omega
          rw [hsub]
          congr 1
          have hle1 : p.2 ≤ Nat.choose (h % 2 + p.1 + 3) 2 + Nat.choose (h + 2 - p.1) 2 := by
            have hch : p.2 ≤ Nat.choose (h + 2 - p.1) 2 :=
              (by omega : p.2 ≤ (h + 2 - p.1) / 2).trans (half_le_choose_two (by omega))
            omega
          have hle2 : p.2 ≤ (h + 1) / 2 := by omega
          rw [pow_succ, pow_succ, neg_one_pow_sub_eq_mul hle1, neg_one_pow_sub_eq_mul hle2]
          congr 2
          exact neg_one_pow_eq_of_mod_two (sign_exponent_parity (by omega))
      · rw [ite_eq_right hnm]
        refine Finset.sum_eq_zero fun ℓ hℓ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
        rcases mem_Icc.mp hℓ with ⟨hℓ1, hℓ2⟩
        rcases mem_Icc.mp hj with ⟨hj1, hj2⟩
        have hlo : 1 ≤ ℓ - 1 + j := by omega
        have hhi : ℓ - 1 + j ≤ h - 2 := by omega
        simp [show d ≠ k + (ℓ - 1 + j) by omega]
    · rw [ite_eq_right hd]
      refine Finset.sum_eq_zero fun ℓ hℓ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      simp [show d ≠ k + (ℓ - 1 + j) by omega]
  rw [hsecond]
  calc
    (∑ n ∈ range h,
        Polynomial.C (∑ t ∈ Icc 0 (min n (h - n + 1)),
          (-1 : ℤ) ^ ((h + 1) / 2 - t) * (Nat.choose (h - n + 1) t : ℤ)) * X ^ n) +
      Polynomial.C ((-1 : ℤ) ^ ((h + 1) / 2 - 1)) * X ^ h +
      (secondRhsRepairedPoly h k -
        Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + (h - 1) + 3) 2) * X ^ (h + k - 2)) +
      X ^ h * (X ^ (k - 2) - 1) * Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + h + 3) 2)
      = (∑ n ∈ range h,
          Polynomial.C (∑ t ∈ Icc 0 (min n (h - n + 1)),
            (-1 : ℤ) ^ ((h + 1) / 2 - t) * (Nat.choose (h - n + 1) t : ℤ)) * X ^ n) +
        secondRhsRepairedPoly h k +
        (Polynomial.C ((-1 : ℤ) ^ ((h + 1) / 2 - 1)) * X ^ h -
          Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + (h - 1) + 3) 2) * X ^ (h + k - 2) +
          X ^ h * (X ^ (k - 2) - 1) * Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + h + 3) 2)) := by
        ring
    _ = _ := by rw [hcancel, add_zero]

end Papers.arxiv_2605_03567
