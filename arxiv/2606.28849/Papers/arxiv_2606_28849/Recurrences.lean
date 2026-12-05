module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Csaba Sándor and Quan-Hui Yang,
"On the Monotonicity of Higher-Fold Representation Functions", arXiv:2606.28849,
https://arxiv.org/abs/2606.28849 (2026-06-27).
Original paper copyright © 2026 Csaba Sándor, Quan-Hui Yang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See README.md. -/

public import Papers.arxiv_2606_28849.Defs

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

/-!
# Base-4 Generating-Series Identities and Two- and Three-Fold Recurrences

This module establishes the generating-series identities in `ℤ⟦X⟧` and the exact base-4
recurrences for the two-fold and three-fold ordered representation sequences (`bSeq`, `aSeq`)
and their first forward differences (`betaSeq`, `alphaSeq`) associated with `baseFourSet` in
Sándor and Yang (`arXiv:2606.28849`, Section 2):

1. **Generating-series identities in `ℤ⟦X⟧`**:
   coefficient extraction `coeff_poly_mul_expand_four` for products of bounded-degree polynomials
   with `PowerSeries.expand 4`, together with the squared and cubed functional equations
   `genSeries_baseFourSet_sq` and `genSeries_baseFourSet_cube`.
2. **Two-fold recurrences (`bSeq` and `betaSeq`)**:
   exact base-4 recurrences `bSeq_four_mul`, `bSeq_four_mul_add_one`, `bSeq_four_mul_add_two`,
   `bSeq_four_mul_add_three` and first-difference recurrences `betaSeq_four_mul`,
   `betaSeq_four_mul_add_one`, `betaSeq_four_mul_add_two`, `betaSeq_four_mul_add_three`.
3. **Three-fold recurrences (`aSeq` and `alphaSeq`)**:
   exact base-4 recurrences `aSeq_four_mul`, `aSeq_four_mul_add_one`, `aSeq_four_mul_add_two`,
   `aSeq_four_mul_add_three` and first-difference recurrences `alphaSeq_four_mul`,
   `alphaSeq_four_mul_add_one`, `alphaSeq_four_mul_add_two`, `alphaSeq_four_mul_add_three`.
4. **Initial values**:
   explicit evaluations `cSeq_one` through `cSeq_three`, `betaSeq_zero` through `betaSeq_three`,
   and `alphaSeq_zero` through `alphaSeq_seven`.

## Main declarations

- `Papers.arxiv_2606_28849.coeff_poly_mul_expand_four`,
  `Papers.arxiv_2606_28849.genSeries_baseFourSet_sq`,
  `Papers.arxiv_2606_28849.genSeries_baseFourSet_cube`:
  bounded-degree base-4 coefficient extraction and squared/cubed generating-series equations.
- `Papers.arxiv_2606_28849.bSeq_four_mul`, `bSeq_four_mul_add_one`,
  `bSeq_four_mul_add_two`, `bSeq_four_mul_add_three`, `betaSeq_four_mul`,
  `betaSeq_four_mul_add_one`, `betaSeq_four_mul_add_two`, `betaSeq_four_mul_add_three`:
  base-4 recurrences for `bSeq` and `betaSeq`.
- `Papers.arxiv_2606_28849.aSeq_four_mul`, `aSeq_four_mul_add_one`,
  `aSeq_four_mul_add_two`, `aSeq_four_mul_add_three`, `alphaSeq_four_mul`,
  `alphaSeq_four_mul_add_one`, `alphaSeq_four_mul_add_two`, `alphaSeq_four_mul_add_three`:
  base-4 recurrences for `aSeq` and `alphaSeq`.
- `cSeq_one`, `cSeq_two`, `cSeq_three`, `betaSeq_zero`, `betaSeq_one`, `betaSeq_two`,
  `betaSeq_three`, `alphaSeq_zero`, `alphaSeq_one`, `alphaSeq_two`, `alphaSeq_three`,
  `alphaSeq_four`, `alphaSeq_five`, `alphaSeq_six`, `alphaSeq_seven`:
  initial values of `cSeq`, `betaSeq`, and `alphaSeq`.

## Source correspondence

Corresponds to Section 2 (lines 241–315) and the initial values in Section 3 (lines 329–332 and
406–408) of `CsabaYang-FinalVersion.tex` (`arXiv:2606.28849`):

- `\label{eq:C2}`: `genSeries_baseFourSet_sq`
- `\label{lem:beta-rec}` (and proof equations): `bSeq_four_mul`, `bSeq_four_mul_add_one`,
  `bSeq_four_mul_add_two`, `bSeq_four_mul_add_three`, `betaSeq_four_mul`,
  `betaSeq_four_mul_add_one`, `betaSeq_four_mul_add_two`, `betaSeq_four_mul_add_three`
- `\label{lem:alpha-rec}` (and proof equations): `genSeries_baseFourSet_cube`, `aSeq_four_mul`,
  `aSeq_four_mul_add_one`, `aSeq_four_mul_add_two`, `aSeq_four_mul_add_three`,
  `alphaSeq_four_mul`, `alphaSeq_four_mul_add_one`, `alphaSeq_four_mul_add_two`,
  `alphaSeq_four_mul_add_three`
- Section 3 initial values: `cSeq_one`–`cSeq_three`, `betaSeq_zero`–`betaSeq_three`,
  `alphaSeq_zero`–`alphaSeq_seven`
-/

@[expose] public section

namespace Papers.arxiv_2606_28849

/-! ### 1. Algebraic identities in `ℤ⟦X⟧` -/

/-- Coefficient of `X ^ (4 * n + s)` (`s < 4`) in `(Q : PowerSeries ℤ) * expand 4 F` when
`Q.natDegree < 12`. -/
theorem coeff_poly_mul_expand_four {Q : Polynomial ℤ} (F : PowerSeries ℤ) (n : ℕ) {s : ℕ}
    (hs : s < 4) (hQ : Q.natDegree < 12) :
    PowerSeries.coeff (4 * n + s)
        ((Q : PowerSeries ℤ) * PowerSeries.expand 4 (by decide) F) =
      Q.coeff s * PowerSeries.coeff n F +
        (if 1 ≤ n then Q.coeff (s + 4) * PowerSeries.coeff (n - 1) F else 0) +
        (if 2 ≤ n then Q.coeff (s + 8) * PowerSeries.coeff (n - 2) F else 0) := by
  set m := 4 * n + s
  let term : ℕ → ℤ := fun i ↦
    if i ≤ m then Q.coeff i * PowerSeries.coeff (m - i) (PowerSeries.expand 4 (by decide) F)
    else 0
  rw [PowerSeries.coeff_mul_eq_cauchyConv, TauCeti.cauchyConv_def]
  have h1 :
      ∑ i ∈ Finset.range (m + 1),
          PowerSeries.coeff i (Q : PowerSeries ℤ) *
            PowerSeries.coeff (m - i) (PowerSeries.expand 4 (by decide) F) =
        ∑ i ∈ Finset.range (m + 1), term i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    dsimp only [term]
    rw [ite_eq_left (by omega), Polynomial.coeff_coe]
  have h2 : ∑ i ∈ Finset.range (m + 1), term i = ∑ i ∈ Finset.range (m + 12), term i := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi12 hi1 ↦ ?_
    simp only [Finset.mem_range] at hi12 hi1
    dsimp only [term]
    exact ite_eq_right (by omega)
  have h3 :
      ∑ i ∈ Finset.range (m + 12), term i =
        ∑ i ∈ ({s, s + 4, s + 8} : Finset ℕ), term i := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_range]
      omega
    · intro i _ hi_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi_not
      dsimp only [term]
      split_ifs with him
      · by_cases hi12 : 12 ≤ i
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < i), zero_mul]
        · have hndvd : ¬ 4 ∣ (m - i) := by
            intro hdvd
            have hmod := Nat.mod_eq_zero_of_dvd hdvd
            omega
          rw [PowerSeries.coeff_expand_of_not_dvd 4 (by decide) F hndvd, mul_zero]
      · rfl
  rw [h1, h2, h3, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton, ← add_assoc]
  have ts : term s = Q.coeff s * PowerSeries.coeff n F := by
    dsimp only [term]
    rw [ite_eq_left (by omega : s ≤ m), show m - s = 4 * n by omega,
      PowerSeries.coeff_expand_mul]
  have ts4 :
      term (s + 4) = if 1 ≤ n then Q.coeff (s + 4) * PowerSeries.coeff (n - 1) F else 0 := by
    dsimp only [term]
    by_cases hn1 : 1 ≤ n
    · rw [ite_eq_left (by omega : s + 4 ≤ m), ite_eq_left hn1,
        show m - (s + 4) = 4 * (n - 1) by omega, PowerSeries.coeff_expand_mul]
    · rw [ite_eq_right (by omega : ¬ s + 4 ≤ m), ite_eq_right hn1]
  have ts8 :
      term (s + 8) = if 2 ≤ n then Q.coeff (s + 8) * PowerSeries.coeff (n - 2) F else 0 := by
    dsimp only [term]
    by_cases hn2 : 2 ≤ n
    · rw [ite_eq_left (by omega : s + 8 ≤ m), ite_eq_left hn2,
        show m - (s + 8) = 4 * (n - 2) by omega, PowerSeries.coeff_expand_mul]
    · rw [ite_eq_right (by omega : ¬ s + 8 ≤ m), ite_eq_right hn2]
  rw [ts, ts4, ts8]

/-- Squared generating-series functional equation in `ℤ⟦X⟧`:
`C(X)^2 = P(X)^2 C(X^4)^2 - 2 X^3 P(X) C(X^4) + X^6`. -/
theorem genSeries_baseFourSet_sq :
    baseFourSet.genSeries ℤ ^ 2 =
      (polyP ^ 2 : PowerSeries ℤ) *
          PowerSeries.expand 4 (by decide) (baseFourSet.genSeries ℤ ^ 2) -
        2 * PowerSeries.X ^ 3 * (polyP : PowerSeries ℤ) *
          PowerSeries.expand 4 (by decide) (baseFourSet.genSeries ℤ) +
        PowerSeries.X ^ 6 := by
  conv_lhs => rw [genSeries_baseFourSet_eq]
  rw [map_pow]
  ring

/-- Cubed generating-series functional equation in `ℤ⟦X⟧`:
`C(X)^3 = P(X)^3 C(X^4)^3 - 3 X^3 P(X)^2 C(X^4)^2 + 3 X^6 P(X) C(X^4) - X^9`. -/
theorem genSeries_baseFourSet_cube :
    baseFourSet.genSeries ℤ ^ 3 =
      (polyP ^ 3 : PowerSeries ℤ) *
          PowerSeries.expand 4 (by decide) (baseFourSet.genSeries ℤ ^ 3) -
        3 * PowerSeries.X ^ 3 * (polyP ^ 2 : PowerSeries ℤ) *
          PowerSeries.expand 4 (by decide) (baseFourSet.genSeries ℤ ^ 2) +
        3 * PowerSeries.X ^ 6 * (polyP : PowerSeries ℤ) *
          PowerSeries.expand 4 (by decide) (baseFourSet.genSeries ℤ) -
        PowerSeries.X ^ 9 := by
  conv_lhs => rw [genSeries_baseFourSet_eq]
  rw [map_pow, map_pow]
  ring

private lemma coeff_poly_mul_expand_genSeries_pow {Q : Polynomial ℤ} (h n : ℕ) {s : ℕ}
    (hs : s < 4) (hQ : Q.natDegree < 12) :
    PowerSeries.coeff (4 * n + s)
        ((Q : PowerSeries ℤ) *
          PowerSeries.expand 4 (by decide) (baseFourSet.genSeries ℤ ^ h)) =
      Q.coeff s * repB h n + Q.coeff (s + 4) * repB h (n - 1) +
        Q.coeff (s + 8) * repB h (n - 2) := by
  rw [coeff_poly_mul_expand_four _ n hs hQ, coeff_genSeries_baseFourSet_pow]
  have h1 :
      (if 1 ≤ n then
          Q.coeff (s + 4) * PowerSeries.coeff (n - 1) (baseFourSet.genSeries ℤ ^ h)
        else 0) =
        Q.coeff (s + 4) * repB h (n - 1) := by
    by_cases hn1 : 1 ≤ n
    · rw [ite_eq_left hn1, coeff_genSeries_baseFourSet_pow,
        show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega]
    · rw [ite_eq_right hn1, repB_of_neg (by omega), mul_zero]
  have h2 :
      (if 2 ≤ n then
          Q.coeff (s + 8) * PowerSeries.coeff (n - 2) (baseFourSet.genSeries ℤ ^ h)
        else 0) =
        Q.coeff (s + 8) * repB h (n - 2) := by
    by_cases hn2 : 2 ≤ n
    · rw [ite_eq_left hn2, coeff_genSeries_baseFourSet_pow,
        show ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 by omega]
    · rw [ite_eq_right hn2, repB_of_neg (by omega), mul_zero]
  rw [h1, h2]

private lemma polyP_sq_eq :
    polyP ^ 2 = 1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 +
      3 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
  rw [polyP_def]
  ring

private lemma two_mul_X_cube_mul_polyP_eq :
    2 * Polynomial.X ^ 3 * polyP =
      2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 5 +
        2 * Polynomial.X ^ 6 := by
  rw [polyP_def]
  ring

private lemma polyP_cube_eq :
    polyP ^ 3 = 1 + 3 * Polynomial.X + 6 * Polynomial.X ^ 2 + 10 * Polynomial.X ^ 3 +
      12 * Polynomial.X ^ 4 + 12 * Polynomial.X ^ 5 + 10 * Polynomial.X ^ 6 +
      6 * Polynomial.X ^ 7 + 3 * Polynomial.X ^ 8 + Polynomial.X ^ 9 := by
  rw [polyP_def]
  ring

private lemma three_mul_X_cube_mul_polyP_sq_eq :
    3 * Polynomial.X ^ 3 * polyP ^ 2 =
      3 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 4 + 9 * Polynomial.X ^ 5 +
        12 * Polynomial.X ^ 6 + 9 * Polynomial.X ^ 7 + 6 * Polynomial.X ^ 8 +
        3 * Polynomial.X ^ 9 := by
  rw [polyP_def]
  ring

private lemma three_mul_X_pow_six_mul_polyP_eq :
    3 * Polynomial.X ^ 6 * polyP =
      3 * Polynomial.X ^ 6 + 3 * Polynomial.X ^ 7 + 3 * Polynomial.X ^ 8 +
        3 * Polynomial.X ^ 9 := by
  rw [polyP_def]
  ring

/-! ### 2. Two-fold recurrences (`bSeq` and `betaSeq`) -/

private lemma bSeq_four_mul_add_eq (n : ℕ) {s : ℕ} (hs : s < 4) :
    bSeq (4 * n + s) =
      (polyP ^ 2).coeff s * bSeq n + (polyP ^ 2).coeff (s + 4) * bSeq (n - 1) +
        (polyP ^ 2).coeff (s + 8) * bSeq (n - 2) -
        ((2 * Polynomial.X ^ 3 * polyP).coeff s * cSeq n +
          (2 * Polynomial.X ^ 3 * polyP).coeff (s + 4) * cSeq (n - 1) +
          (2 * Polynomial.X ^ 3 * polyP).coeff (s + 8) * cSeq (n - 2)) +
        if 4 * n + s = 6 then 1 else 0 := by
  have hcast : (4 * (n : ℤ) + s) = ((4 * n + s : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, bSeq_def, ← coeff_genSeries_baseFourSet_pow, genSeries_baseFourSet_sq]
  have hcoe1 : (polyP ^ 2 : PowerSeries ℤ) = ((polyP ^ 2 : Polynomial ℤ) : PowerSeries ℤ) := by
    rw [Polynomial.coe_pow]
  have hcoe2 :
      2 * PowerSeries.X ^ 3 * (polyP : PowerSeries ℤ) =
        ((2 * Polynomial.X ^ 3 * polyP : Polynomial ℤ) : PowerSeries ℤ) := by
    rw [show (2 : Polynomial ℤ) = 1 + 1 by ring]
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X]
    ring
  have hpow1 : baseFourSet.genSeries ℤ = baseFourSet.genSeries ℤ ^ 1 := (pow_one _).symm
  have hdeg1 : (polyP ^ 2).natDegree < 12 := by rw [polyP_def]; compute_degree!
  have hdeg2 : (2 * Polynomial.X ^ 3 * polyP).natDegree < 12 := by
    rw [polyP_def]; compute_degree!
  rw [hcoe1, hcoe2, map_add, map_sub, coeff_poly_mul_expand_genSeries_pow 2 n hs hdeg1]
  conv_lhs =>
    arg 1; arg 2; arg 2; arg 2
    rw [hpow1]
  rw [coeff_poly_mul_expand_genSeries_pow 1 n hs hdeg2, PowerSeries.coeff_X_pow]
  simp only [← bSeq_def, ← cSeq_def]

/-- Base-4 recurrence for `bSeq` at `4 * n`. -/
theorem bSeq_four_mul (n : ℕ) :
    bSeq (4 * n) = bSeq n + 3 * bSeq (n - 1) - 2 * cSeq (n - 1) := by
  have h := bSeq_four_mul_add_eq n (s := 0) (by decide)
  rw [ite_eq_right (by omega : 4 * n + 0 ≠ 6), polyP_sq_eq, two_mul_X_cube_mul_polyP_eq] at h
  simp only [Nat.cast_zero, add_zero, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul] at h
  norm_num only [↓reduceIte] at h
  linear_combination h

/-- Base-4 recurrence for `bSeq` at `4 * n + 1`. -/
theorem bSeq_four_mul_add_one (n : ℕ) :
    bSeq (4 * n + 1) = 2 * bSeq n + 2 * bSeq (n - 1) - 2 * cSeq (n - 1) := by
  have h := bSeq_four_mul_add_eq n (s := 1) (by decide)
  rw [ite_eq_right (by omega : 4 * n + 1 ≠ 6), polyP_sq_eq, two_mul_X_cube_mul_polyP_eq] at h
  simp only [Nat.cast_one, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul] at h
  norm_num only [↓reduceIte] at h
  linear_combination h

/-- Base-4 recurrence for `bSeq` at `4 * n + 2`. -/
theorem bSeq_four_mul_add_two (n : ℕ) :
    bSeq (4 * n + 2) =
      3 * bSeq n + bSeq (n - 1) - 2 * cSeq (n - 1) + if n = 1 then 1 else 0 := by
  have h := bSeq_four_mul_add_eq n (s := 2) (by decide)
  have hite : (if 4 * n + 2 = 6 then (1 : ℤ) else 0) = if n = 1 then 1 else 0 := by
    by_cases hn : n = 1
    · subst hn; rfl
    · rw [ite_eq_right (by omega), ite_eq_right hn]
  rw [hite, polyP_sq_eq, two_mul_X_cube_mul_polyP_eq] at h
  simp only [Nat.cast_ofNat, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul] at h
  norm_num only [↓reduceIte] at h
  linear_combination h

/-- Base-4 recurrence for `bSeq` at `4 * n + 3`. -/
theorem bSeq_four_mul_add_three (n : ℕ) :
    bSeq (4 * n + 3) = 4 * bSeq n - 2 * cSeq n := by
  have h := bSeq_four_mul_add_eq n (s := 3) (by decide)
  rw [ite_eq_right (by omega : 4 * n + 3 ≠ 6), polyP_sq_eq, two_mul_X_cube_mul_polyP_eq] at h
  simp only [Nat.cast_ofNat, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul] at h
  norm_num only [↓reduceIte] at h
  linear_combination h

/-- Base-4 recurrence for `betaSeq` at `4 * n`. -/
theorem betaSeq_four_mul (n : ℕ) : betaSeq (4 * n) = betaSeq (n - 1) := by
  rw [betaSeq_def, betaSeq_def, show (n : ℤ) - 1 + 1 = n by ring,
    bSeq_four_mul_add_one, bSeq_four_mul]
  ring

/-- Base-4 recurrence for `betaSeq` at `4 * n + 1`. -/
theorem betaSeq_four_mul_add_one (n : ℕ) :
    betaSeq (4 * n + 1) = betaSeq (n - 1) + if n = 1 then 1 else 0 := by
  rw [betaSeq_def, betaSeq_def, show (4 * (n : ℤ) + 1) + 1 = 4 * n + 2 by ring,
    show (n : ℤ) - 1 + 1 = n by ring, bSeq_four_mul_add_two, bSeq_four_mul_add_one]
  ring

/-- Base-4 recurrence for `betaSeq` at `4 * n + 2`. -/
theorem betaSeq_four_mul_add_two (n : ℕ) :
    betaSeq (4 * n + 2) =
      betaSeq (n - 1) - 2 * cSeq n + 2 * cSeq (n - 1) - if n = 1 then 1 else 0 := by
  rw [betaSeq_def, betaSeq_def, show (4 * (n : ℤ) + 2) + 1 = 4 * n + 3 by ring,
    show (n : ℤ) - 1 + 1 = n by ring, bSeq_four_mul_add_three, bSeq_four_mul_add_two]
  ring

/-- Base-4 recurrence for `betaSeq` at `4 * n + 3`. -/
theorem betaSeq_four_mul_add_three (n : ℕ) : betaSeq (4 * n + 3) = betaSeq n := by
  have h1 : (4 * (n : ℤ) + 3) + 1 = 4 * ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  have h2 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
  rw [betaSeq_def, betaSeq_def, h1, bSeq_four_mul (n + 1), h2, bSeq_four_mul_add_three]
  push_cast
  ring

/-! ### 3. Three-fold recurrences (`aSeq` and `alphaSeq`) -/

private lemma aSeq_four_mul_add_eq (n : ℕ) {s : ℕ} (hs : s < 4) :
    aSeq (4 * n + s) =
      (polyP ^ 3).coeff s * aSeq n + (polyP ^ 3).coeff (s + 4) * aSeq (n - 1) +
        (polyP ^ 3).coeff (s + 8) * aSeq (n - 2) -
        ((3 * Polynomial.X ^ 3 * polyP ^ 2).coeff s * bSeq n +
          (3 * Polynomial.X ^ 3 * polyP ^ 2).coeff (s + 4) * bSeq (n - 1) +
          (3 * Polynomial.X ^ 3 * polyP ^ 2).coeff (s + 8) * bSeq (n - 2)) +
        ((3 * Polynomial.X ^ 6 * polyP).coeff s * cSeq n +
          (3 * Polynomial.X ^ 6 * polyP).coeff (s + 4) * cSeq (n - 1) +
          (3 * Polynomial.X ^ 6 * polyP).coeff (s + 8) * cSeq (n - 2)) -
        if 4 * n + s = 9 then 1 else 0 := by
  have hcast : (4 * (n : ℤ) + s) = ((4 * n + s : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, aSeq_def, ← coeff_genSeries_baseFourSet_pow, genSeries_baseFourSet_cube]
  have hcoe1 : (polyP ^ 3 : PowerSeries ℤ) = ((polyP ^ 3 : Polynomial ℤ) : PowerSeries ℤ) := by
    rw [Polynomial.coe_pow]
  have hcoe2 :
      3 * PowerSeries.X ^ 3 * (polyP ^ 2 : PowerSeries ℤ) =
        ((3 * Polynomial.X ^ 3 * polyP ^ 2 : Polynomial ℤ) : PowerSeries ℤ) := by
    rw [show (3 : Polynomial ℤ) = 1 + 1 + 1 by ring]
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X]
    ring
  have hcoe3 :
      3 * PowerSeries.X ^ 6 * (polyP : PowerSeries ℤ) =
        ((3 * Polynomial.X ^ 6 * polyP : Polynomial ℤ) : PowerSeries ℤ) := by
    rw [show (3 : Polynomial ℤ) = 1 + 1 + 1 by ring]
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X]
    ring
  have hpow1 : baseFourSet.genSeries ℤ = baseFourSet.genSeries ℤ ^ 1 := (pow_one _).symm
  have hdeg1 : (polyP ^ 3).natDegree < 12 := by rw [polyP_def]; compute_degree!
  have hdeg2 : (3 * Polynomial.X ^ 3 * polyP ^ 2).natDegree < 12 := by
    rw [polyP_def]; compute_degree!
  have hdeg3 : (3 * Polynomial.X ^ 6 * polyP).natDegree < 12 := by
    rw [polyP_def]; compute_degree!
  rw [hcoe1, hcoe2, hcoe3, map_sub, map_add, map_sub,
    coeff_poly_mul_expand_genSeries_pow 3 n hs hdeg1,
    coeff_poly_mul_expand_genSeries_pow 2 n hs hdeg2]
  conv_lhs =>
    arg 1; arg 2; arg 2; arg 2
    rw [hpow1]
  rw [coeff_poly_mul_expand_genSeries_pow 1 n hs hdeg3, PowerSeries.coeff_X_pow]
  simp only [← aSeq_def, ← bSeq_def, ← cSeq_def]

/-- Base-4 recurrence for `aSeq` at `4 * n`. -/
theorem aSeq_four_mul (n : ℕ) :
    aSeq (4 * n) =
      aSeq n + 12 * aSeq (n - 1) + 3 * aSeq (n - 2) - 6 * bSeq (n - 1) - 6 * bSeq (n - 2) +
        3 * cSeq (n - 2) := by
  have h := aSeq_four_mul_add_eq n (s := 0) (by decide)
  rw [ite_eq_right (by omega : 4 * n + 0 ≠ 9), polyP_cube_eq,
    three_mul_X_cube_mul_polyP_sq_eq, three_mul_X_pow_six_mul_polyP_eq] at h
  simp only [Nat.cast_zero, add_zero, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul] at h
  norm_num only [↓reduceIte] at h
  linear_combination h

/-- Base-4 recurrence for `aSeq` at `4 * n + 1`. -/
theorem aSeq_four_mul_add_one (n : ℕ) :
    aSeq (4 * n + 1) =
      3 * aSeq n + 12 * aSeq (n - 1) + aSeq (n - 2) - 9 * bSeq (n - 1) - 3 * bSeq (n - 2) +
        3 * cSeq (n - 2) - if n = 2 then 1 else 0 := by
  have h := aSeq_four_mul_add_eq n (s := 1) (by decide)
  have hite : (if 4 * n + 1 = 9 then (1 : ℤ) else 0) = if n = 2 then 1 else 0 := by
    by_cases hn : n = 2
    · subst hn; rfl
    · rw [ite_eq_right (by omega), ite_eq_right hn]
  rw [hite, polyP_cube_eq, three_mul_X_cube_mul_polyP_sq_eq,
    three_mul_X_pow_six_mul_polyP_eq] at h
  simp only [Nat.cast_one, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul] at h
  norm_num only [↓reduceIte] at h
  linear_combination h

/-- Base-4 recurrence for `aSeq` at `4 * n + 2`. -/
theorem aSeq_four_mul_add_two (n : ℕ) :
    aSeq (4 * n + 2) = 6 * aSeq n + 10 * aSeq (n - 1) - 12 * bSeq (n - 1) + 3 * cSeq (n - 1) := by
  have h := aSeq_four_mul_add_eq n (s := 2) (by decide)
  rw [ite_eq_right (by omega : 4 * n + 2 ≠ 9), polyP_cube_eq,
    three_mul_X_cube_mul_polyP_sq_eq, three_mul_X_pow_six_mul_polyP_eq] at h
  simp only [Nat.cast_ofNat, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul] at h
  norm_num only [↓reduceIte] at h
  linear_combination h

/-- Base-4 recurrence for `aSeq` at `4 * n + 3`. -/
theorem aSeq_four_mul_add_three (n : ℕ) :
    aSeq (4 * n + 3) =
      10 * aSeq n + 6 * aSeq (n - 1) - 3 * bSeq n - 9 * bSeq (n - 1) + 3 * cSeq (n - 1) := by
  have h := aSeq_four_mul_add_eq n (s := 3) (by decide)
  rw [ite_eq_right (by omega : 4 * n + 3 ≠ 9), polyP_cube_eq,
    three_mul_X_cube_mul_polyP_sq_eq, three_mul_X_pow_six_mul_polyP_eq] at h
  simp only [Nat.cast_ofNat, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul] at h
  norm_num only [↓reduceIte] at h
  linear_combination h

/-- Base-4 recurrence for `alphaSeq` at `4 * n`. -/
theorem alphaSeq_four_mul (n : ℕ) :
    alphaSeq (4 * n) =
      2 * alphaSeq (n - 2) + 2 * alphaSeq (n - 1) - 3 * betaSeq (n - 2) -
        if n = 2 then 1 else 0 := by
  rw [alphaSeq_def, alphaSeq_def, alphaSeq_def, betaSeq_def,
    show (n : ℤ) - 2 + 1 = (n : ℤ) - 1 by ring, show (n : ℤ) - 1 + 1 = n by ring,
    aSeq_four_mul_add_one, aSeq_four_mul]
  ring

/-- Base-4 recurrence for `alphaSeq` at `4 * n + 1`. -/
theorem alphaSeq_four_mul_add_one (n : ℕ) :
    alphaSeq (4 * n + 1) =
      3 * alphaSeq (n - 1) + alphaSeq (n - 2) - 3 * betaSeq (n - 2) +
        3 * (cSeq (n - 1) - cSeq (n - 2)) + if n = 2 then 1 else 0 := by
  rw [alphaSeq_def, alphaSeq_def, alphaSeq_def, betaSeq_def,
    show (4 * (n : ℤ) + 1) + 1 = 4 * n + 2 by ring,
    show (n : ℤ) - 2 + 1 = (n : ℤ) - 1 by ring, show (n : ℤ) - 1 + 1 = n by ring,
    aSeq_four_mul_add_two, aSeq_four_mul_add_one]
  ring

/-- Base-4 recurrence for `alphaSeq` at `4 * n + 2`. -/
theorem alphaSeq_four_mul_add_two (n : ℕ) :
    alphaSeq (4 * n + 2) = 4 * alphaSeq (n - 1) - 3 * betaSeq (n - 1) := by
  rw [alphaSeq_def, alphaSeq_def, betaSeq_def,
    show (4 * (n : ℤ) + 2) + 1 = 4 * n + 3 by ring, show (n : ℤ) - 1 + 1 = n by ring,
    aSeq_four_mul_add_three, aSeq_four_mul_add_two]
  ring

/-- Base-4 recurrence for `alphaSeq` at `4 * n + 3`. -/
theorem alphaSeq_four_mul_add_three (n : ℕ) :
    alphaSeq (4 * n + 3) = alphaSeq n + 3 * alphaSeq (n - 1) - 3 * betaSeq (n - 1) := by
  have h1 : (4 * (n : ℤ) + 3) + 1 = 4 * ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  have h2 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
  have h3 : ((n + 1 : ℕ) : ℤ) - 2 = (n : ℤ) - 1 := by push_cast; ring
  rw [alphaSeq_def, alphaSeq_def, alphaSeq_def, betaSeq_def, h1, aSeq_four_mul (n + 1),
    h2, h3, show (n : ℤ) - 1 + 1 = n by ring, aSeq_four_mul_add_three]
  push_cast
  ring

/-! ### 4. Initial values -/

/-- Value of `cSeq` at `1`. -/
@[simp]
theorem cSeq_one : cSeq 1 = 1 := by
  simpa using cSeq_four_mul_add_one 0

/-- Value of `cSeq` at `2`. -/
@[simp]
theorem cSeq_two : cSeq 2 = 1 := by
  simpa using cSeq_four_mul_add_two 0

/-- Value of `cSeq` at `3`. -/
@[simp]
theorem cSeq_three : cSeq 3 = 0 := by
  simpa using cSeq_four_mul_add_three 0

/-- Value of `betaSeq` at `0`. -/
@[simp]
theorem betaSeq_zero : betaSeq 0 = 1 := by
  simpa using betaSeq_four_mul 0

/-- Value of `betaSeq` at `1`. -/
@[simp]
theorem betaSeq_one : betaSeq 1 = 1 := by
  simpa using betaSeq_four_mul_add_one 0

/-- Value of `betaSeq` at `2`. -/
@[simp]
theorem betaSeq_two : betaSeq 2 = -1 := by
  have h := betaSeq_four_mul_add_two 0
  norm_num [cSeq_of_neg] at h
  exact h

/-- Value of `betaSeq` at `3`. -/
@[simp]
theorem betaSeq_three : betaSeq 3 = 1 := by
  simpa using betaSeq_four_mul_add_three 0

/-- Value of `alphaSeq` at `0`. -/
@[simp]
theorem alphaSeq_zero : alphaSeq 0 = 2 := by
  have h := alphaSeq_four_mul 0
  norm_num at h
  exact h

/-- Value of `alphaSeq` at `1`. -/
@[simp]
theorem alphaSeq_one : alphaSeq 1 = 3 := by
  have h := alphaSeq_four_mul_add_one 0
  norm_num [cSeq_of_neg] at h
  exact h

/-- Value of `alphaSeq` at `2`. -/
@[simp]
theorem alphaSeq_two : alphaSeq 2 = 1 := by
  have h := alphaSeq_four_mul_add_two 0
  norm_num at h
  exact h

/-- Value of `alphaSeq` at `3`. -/
@[simp]
theorem alphaSeq_three : alphaSeq 3 = 2 := by
  have h := alphaSeq_four_mul_add_three 0
  norm_num at h
  exact h

/-- Value of `alphaSeq` at `4`. -/
@[simp]
theorem alphaSeq_four : alphaSeq 4 = 3 := by
  have h := alphaSeq_four_mul 1
  norm_num at h
  exact h

/-- Value of `alphaSeq` at `5`. -/
@[simp]
theorem alphaSeq_five : alphaSeq 5 = 7 := by
  have h := alphaSeq_four_mul_add_one 1
  norm_num [cSeq_of_neg] at h
  exact h

/-- Value of `alphaSeq` at `6`. -/
@[simp]
theorem alphaSeq_six : alphaSeq 6 = 5 := by
  have h := alphaSeq_four_mul_add_two 1
  norm_num at h
  exact h

/-- Value of `alphaSeq` at `7`. -/
@[simp]
theorem alphaSeq_seven : alphaSeq 7 = 6 := by
  have h := alphaSeq_four_mul_add_three 1
  norm_num at h
  exact h

end Papers.arxiv_2606_28849
