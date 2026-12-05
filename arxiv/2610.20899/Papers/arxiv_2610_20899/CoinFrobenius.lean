module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Aldrich, Daniel Gulbrandsen, Clara
   Keddy, "Enumerating Integral Points on Triangles in $\mathbb{R}^3$", arXiv:2610.20899,
   https://arxiv.org/abs/2610.20899. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.FrobeniusNumber
public import Papers.arxiv_2610_20899.QuasiPolyBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coin-Change Specializations, Bound Sharpness, and Generalized Frobenius Thresholds

This module formalizes the `{5, 10, 25}` coin-change reduction and `{1, 2, 5}` parity
specializations, the `{1, 2, c}` floor and ceiling rounding formulas, the leading quadratic
approximation bound `denumerantBoundN` with its divisibility sharpness criterion, and the
generalized Frobenius threshold inequality, sublevel and fiber boundedness, existence criteria, and
equivalence with `FrobeniusNumber` at `k = 0` from Section `\label{subsec:bounds}` of Aldrich,
Gulbrandsen, and Keddy (`arXiv:2610.20899`), proved under standard Lean axioms.

## Main declarations

- **Coin-change example and `{1, 2, c}` rounding**:
  `Papers.arxiv_2610_20899.denumerant_five_ten_twentyfive`,
  `Papers.arxiv_2610_20899.denumerantUpperBound_one_two_five`,
  `Papers.arxiv_2610_20899.denumerantLowerBound_one_two_five`,
  `Papers.arxiv_2610_20899.denumerantBoundGap_one_two_five`,
  `Papers.arxiv_2610_20899.denumerantBounds_one_two_five_of_odd_div`,
  `Papers.arxiv_2610_20899.denumerantBounds_one_two_five_of_even_div`,
  `Papers.arxiv_2610_20899.denumerantBoundGap_one_two_le`,
  `Papers.arxiv_2610_20899.ceil_denumerantLowerBound_one_two`,
  `Papers.arxiv_2610_20899.floor_denumerantUpperBound_one_two`.
- **Leading quadratic bound and divisibility sharpness**:
  `Papers.arxiv_2610_20899.denumerant_le_denumerantBoundN`,
  `Papers.arxiv_2610_20899.denumerant_eq_denumerantBoundN_of_dvd`.
- **Generalized Frobenius thresholds**:
  `Papers.arxiv_2610_20899.frobenius_bound_ineq`,
  `Papers.arxiv_2610_20899.bddAbove_denumerant_le`,
  `Papers.arxiv_2610_20899.bddAbove_denumerant_eq`,
  `Papers.arxiv_2610_20899.exists_isGreatest_denumerant_le`,
  `Papers.arxiv_2610_20899.exists_isGreatest_denumerant_eq_iff`,
  `Papers.arxiv_2610_20899.isGreatest_denumerant_zero_iff_frobeniusNumber`.

## Source correspondence

`main.tex` (`arXiv:2610.20899`), lines `46`, `59`, `110`, and
Section `\label{subsec:bounds}` (`L800-822`).

## Formalization Notes

- **Coprimality hypothesis for `denumerantBoundN` (`L811-813`)**: Remark 3.6 omits `a.Coprime b`,
  which is required both for `(Nat.denumerant ![a, b, c] n : ℚ) ≤ denumerantBoundN a b c n` and
  for equality under `a ∣ n`, `b ∣ n`, `a ∣ c`, `b ∣ c`
  (`Papers.arxiv_2610_20899.denumerant_le_denumerantBoundN`,
  `Papers.arxiv_2610_20899.denumerant_eq_denumerantBoundN_of_dvd`).
- **Existence of generalized Frobenius numbers (`L46`, `L110`, `L815-820`)**: Remark
  `\label{rmk:Frob number}` requires overall coprimality `Nat.gcd a (Nat.gcd b c) = 1` for fiber
  boundedness (`Papers.arxiv_2610_20899.bddAbove_denumerant_eq`) and nonemptiness of the exact
  fiber `{n | Nat.denumerant ![a, b, c] n = k}` for existence of a largest element
  (`Papers.arxiv_2610_20899.exists_isGreatest_denumerant_eq_iff`), whereas the sublevel set
  `{n | Nat.denumerant ![a, b, c] n ≤ k}` always has a greatest element for `1 ≤ k`
  (`Papers.arxiv_2610_20899.exists_isGreatest_denumerant_le`).
-/

public section

namespace Papers.arxiv_2610_20899

/-! ### Section 1: Coin-Change Example and `{1, 2, c}` Rounding -/

/-- Coin-change reduction for `{5, 10, 25}`: `Nat.denumerant ![5, 10, 25] N` vanishes unless
`5 ∣ N`, in which case it equals `Nat.denumerant ![1, 2, 5] (N / 5)`. -/
theorem denumerant_five_ten_twentyfive (N : ℕ) :
    Nat.denumerant ![5, 10, 25] N =
      if 5 ∣ N then Nat.denumerant ![1, 2, 5] (N / 5) else 0 := by
  have h := denumerant_gcd_reduction 5 10 25 N
  have hd : Nat.gcd 5 (Nat.gcd 10 25) = 5 := by decide
  dsimp only at h; rw [hd] at h; norm_num at h; exact h

/-- Closed-form specialization of `denumerantUpperBound` to `{1, 2, 5}`. -/
theorem denumerantUpperBound_one_two_five (n : ℕ) :
    denumerantUpperBound 1 2 5 n =
      ((n / 5 + 1 : ℕ) : ℚ) * (((n : ℚ) + ((n % 5 : ℕ) : ℚ)) / 4 + 1) -
        (1 / 2 : ℚ) * (((n / 10 : ℕ) : ℚ) + ((n / 5 % 2 : ℕ) : ℚ)) := by
  rw [denumerantUpperBound_def, denumerantBoundN_def]
  have hmod1 : n / 5 % 1 = 0 := Nat.mod_one _
  have hlt : n / 5 % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [hmod1, show n / (2 * 5) = n / 10 from rfl]
  rcases (by omega : n / 5 % 2 = 0 ∨ n / 5 % 2 = 1) with hr0 | hr1
  · rw [hr0]; push_cast; ring
  · rw [hr1]; push_cast; ring

/-- Closed-form specialization of `denumerantLowerBound` to `{1, 2, 5}`. -/
theorem denumerantLowerBound_one_two_five (n : ℕ) :
    denumerantLowerBound 1 2 5 n =
      ((n / 5 + 1 : ℕ) : ℚ) * (((n : ℚ) + ((n % 5 : ℕ) : ℚ)) / 4 + 1) -
        (1 / 2 : ℚ) * (((n / 10 : ℕ) : ℚ) + 1) := by
  rw [denumerantLowerBound_def, denumerantBoundN_def]
  have hmod1 : n / 5 % 1 = 0 := Nat.mod_one _
  have hlt : n / 5 % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [hmod1, show n / (2 * 5) = n / 10 from rfl]
  rcases (by omega : n / 5 % 2 = 0 ∨ n / 5 % 2 = 1) with hr0 | hr1
  · rw [hr0]; push_cast; ring
  · rw [hr1]; push_cast; ring

/-- Closed-form specialization of `denumerantBoundGap` to `{1, 2, 5}`. -/
theorem denumerantBoundGap_one_two_five (n : ℕ) :
    denumerantBoundGap 1 2 5 n = (1 - ((n / 5 % 2 : ℕ) : ℚ)) / 2 := by
  rw [denumerantBoundGap_def, denumerantUpperBound_one_two_five, denumerantLowerBound_one_two_five]
  ring

/-- When `n / 5` is odd, both `denumerantUpperBound 1 2 5 n` and `denumerantLowerBound 1 2 5 n`
equal `(Nat.denumerant ![1, 2, 5] n : ℚ)`. -/
theorem denumerantBounds_one_two_five_of_odd_div {n : ℕ} (hn : n / 5 % 2 = 1) :
    denumerantUpperBound 1 2 5 n = (Nat.denumerant ![1, 2, 5] n : ℚ) ∧
      denumerantLowerBound 1 2 5 n = (Nat.denumerant ![1, 2, 5] n : ℚ) := by
  have hlo := denumerantLowerBound_le (a := 1) (b := 2) (c := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n
  have hhi := le_denumerantUpperBound (a := 1) (b := 2) (c := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n
  have hgap := denumerantBoundGap_one_two_five n
  rw [denumerantBoundGap_def, hn] at hgap
  norm_num at hgap
  exact ⟨by linarith, by linarith⟩

/-- When `n / 5` is even, the gap is `1 / 2`, one of `denumerantUpperBound 1 2 5 n` or
`denumerantLowerBound 1 2 5 n` equals `(Nat.denumerant ![1, 2, 5] n : ℚ)`, and whichever of the
two bounds is an integer equals the denumerant. -/
theorem denumerantBounds_one_two_five_of_even_div {n : ℕ} (hn : n / 5 % 2 = 0) :
    denumerantBoundGap 1 2 5 n = 1 / 2 ∧
      (denumerantUpperBound 1 2 5 n = (Nat.denumerant ![1, 2, 5] n : ℚ) ∨
        denumerantLowerBound 1 2 5 n = (Nat.denumerant ![1, 2, 5] n : ℚ)) ∧
      ((∀ m : ℤ, denumerantUpperBound 1 2 5 n = m →
          denumerantUpperBound 1 2 5 n = (Nat.denumerant ![1, 2, 5] n : ℚ)) ∧
        (∀ m : ℤ, denumerantLowerBound 1 2 5 n = m →
          denumerantLowerBound 1 2 5 n = (Nat.denumerant ![1, 2, 5] n : ℚ))) := by
  have hlo := denumerantLowerBound_le (a := 1) (b := 2) (c := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n
  have hhi := le_denumerantUpperBound (a := 1) (b := 2) (c := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n
  have hgap : denumerantBoundGap 1 2 5 n = 1 / 2 := by
    rw [denumerantBoundGap_one_two_five, hn]; norm_num
  have hdiff : denumerantUpperBound 1 2 5 n - denumerantLowerBound 1 2 5 n = 1 / 2 := by
    rwa [← denumerantBoundGap_def]
  have h_sandwich : ∀ m : ℤ,
      (denumerantUpperBound 1 2 5 n = m →
        denumerantUpperBound 1 2 5 n = (Nat.denumerant ![1, 2, 5] n : ℚ)) ∧
      (denumerantLowerBound 1 2 5 n = m →
        denumerantLowerBound 1 2 5 n = (Nat.denumerant ![1, 2, 5] n : ℚ)) := fun m ↦ by
    refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · have h1 : m - 1 < (Nat.denumerant ![1, 2, 5] n : ℤ) := by
        have h1q : ((m - 1 : ℤ) : ℚ) < (Nat.denumerant ![1, 2, 5] n : ℚ) := by
          push_cast; linarith
        exact_mod_cast h1q
      have h2 : (Nat.denumerant ![1, 2, 5] n : ℤ) ≤ m := by
        exact_mod_cast (by linarith : (Nat.denumerant ![1, 2, 5] n : ℚ) ≤ (m : ℚ))
      have h3 : (Nat.denumerant ![1, 2, 5] n : ℚ) = (m : ℚ) := by
        exact_mod_cast (by omega : (Nat.denumerant ![1, 2, 5] n : ℤ) = m)
      linarith
    · have h1 : m ≤ (Nat.denumerant ![1, 2, 5] n : ℤ) := by
        exact_mod_cast (by linarith : (m : ℚ) ≤ (Nat.denumerant ![1, 2, 5] n : ℚ))
      have h2 : (Nat.denumerant ![1, 2, 5] n : ℤ) < m + 1 := by
        have h2q : (Nat.denumerant ![1, 2, 5] n : ℚ) < ((m + 1 : ℤ) : ℚ) := by
          push_cast; linarith
        exact_mod_cast h2q
      have h3 : (Nat.denumerant ![1, 2, 5] n : ℚ) = (m : ℚ) := by
        exact_mod_cast (by omega : (Nat.denumerant ![1, 2, 5] n : ℤ) = m)
      linarith
  have hU_int := fun m ↦ (h_sandwich m).1
  have hL_int := fun m ↦ (h_sandwich m).2
  refine ⟨hgap, ?_, hU_int, hL_int⟩
  set k := n / 10
  set r := n % 5
  have hdiv5 : n / 5 = 2 * k := by
    have hk : k = (n / 5) / 2 := (Nat.div_div_eq_div_mul n 5 2).symm
    have hdm := Nat.div_add_mod (n / 5) 2
    omega
  have hn_eq : n = 10 * k + r := by have hdm := Nat.div_add_mod n 5; omega
  have hU_expr : denumerantUpperBound 1 2 5 n =
      ((5 * k ^ 2 + 4 * k + k * r + 1 : ℕ) : ℚ) + (r : ℚ) / 2 := by
    rw [denumerantUpperBound_one_two_five, hn, hdiv5, show n / 10 = k from rfl,
      show n % 5 = r from rfl, show (n : ℚ) = ((10 * k + r : ℕ) : ℚ) by exact_mod_cast hn_eq]
    push_cast; ring
  have hL_expr : denumerantLowerBound 1 2 5 n =
      ((5 * k ^ 2 + 4 * k + k * r + 1 : ℕ) : ℚ) + ((r : ℚ) - 1) / 2 := by
    rw [hU_expr] at hdiff; linarith
  rcases (by omega : r % 2 = 0 ∨ r % 2 = 1) with hr0 | hr1
  · left
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hr0
    have hr_q : (r : ℚ) / 2 = (t : ℚ) := by
      have : (r : ℚ) = 2 * (t : ℚ) := by exact_mod_cast ht
      linarith
    refine hU_int ((5 * k ^ 2 + 4 * k + k * r + 1 + t : ℕ) : ℤ) ?_
    rw [hU_expr, hr_q]; push_cast; ring
  · right
    set q := r / 2
    have hr_q : ((r : ℚ) - 1) / 2 = (q : ℚ) := by
      have : (r : ℚ) = 2 * (q : ℚ) + 1 := by exact_mod_cast (by omega : r = 2 * q + 1)
      linarith
    refine hL_int ((5 * k ^ 2 + 4 * k + k * r + 1 + q : ℕ) : ℤ) ?_
    rw [hL_expr, hr_q]; push_cast; ring

/-- Gap bound for `{1, 2, c}`: `denumerantBoundGap 1 2 c n ≤ 3 / 4`. -/
theorem denumerantBoundGap_one_two_le (c n : ℕ) :
    denumerantBoundGap 1 2 c n ≤ 3 / 4 := by
  simpa using denumerantBoundGap_le (a := 1) (b := 2) (by decide) (by decide) c n

private lemma one_two_c_sandwich {c : ℕ} (hc : 0 < c) (hc2 : Nat.Coprime 2 c) (n : ℕ) :
    denumerantLowerBound 1 2 c n ≤ (Nat.denumerant ![1, 2, c] n : ℚ) ∧
      (Nat.denumerant ![1, 2, c] n : ℚ) ≤ denumerantUpperBound 1 2 c n ∧
      denumerantUpperBound 1 2 c n - denumerantLowerBound 1 2 c n ≤ 3 / 4 := by
  have hlo := denumerantLowerBound_le (a := 1) (b := 2) (c := c) Nat.one_pos (by decide) hc
    (by decide) (Nat.coprime_one_left c) hc2 n
  have hhi := le_denumerantUpperBound (a := 1) (b := 2) (c := c) Nat.one_pos (by decide) hc
    (by decide) (Nat.coprime_one_left c) hc2 n
  have hgap := denumerantBoundGap_one_two_le c n
  rw [denumerantBoundGap_def] at hgap
  exact ⟨hlo, hhi, hgap⟩

/-- Rounding formula from the lower bound for `{1, 2, c}` when `0 < c` and `Nat.Coprime 2 c`. -/
theorem ceil_denumerantLowerBound_one_two {c : ℕ} (hc : 0 < c) (hc2 : Nat.Coprime 2 c) (n : ℕ) :
    Int.ceil (denumerantLowerBound 1 2 c n) = (Nat.denumerant ![1, 2, c] n : ℤ) := by
  obtain ⟨hlo, hhi, hgap⟩ := one_two_c_sandwich hc hc2 n
  rw [Int.ceil_eq_iff]; constructor <;> push_cast <;> linarith

/-- Rounding formula from the upper bound for `{1, 2, c}` when `0 < c` and `Nat.Coprime 2 c`. -/
theorem floor_denumerantUpperBound_one_two {c : ℕ} (hc : 0 < c) (hc2 : Nat.Coprime 2 c) (n : ℕ) :
    Int.floor (denumerantUpperBound 1 2 c n) = (Nat.denumerant ![1, 2, c] n : ℤ) := by
  obtain ⟨hlo, hhi, hgap⟩ := one_two_c_sandwich hc hc2 n
  rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith

/-! ### Section 2: Leading Quadratic Approximation Bound and Sharpness -/

/-- Upper bound by `denumerantBoundN`: for `0 < a, b, c` with `a.Coprime b`,
`(Nat.denumerant ![a, b, c] n : ℚ) ≤ denumerantBoundN a b c n` for all `n : ℕ`. -/
theorem denumerant_le_denumerantBoundN {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a.Coprime b) (n : ℕ) :
    (Nat.denumerant ![a, b, c] n : ℚ) ≤ denumerantBoundN a b c n := by
  obtain ⟨β, α, hβ, hα⟩ := Nat.exists_popoviciu_inverses (a := a) (b := b) (Or.inl ha)
  have hgcd : Nat.gcd a b = 1 := hab
  simp only [hgcd, Nat.div_one] at hβ hα
  rw [denumerant_fin_three_popoviciu_decomp ha hb hc hab hβ hα n]
  have ha_nn : 0 ≤ ∑ i ∈ Finset.range (n / c + 1),
      (((β * ((n : ℤ) - (i : ℤ) * c)) % (a : ℤ) : ℤ) : ℚ) / (a : ℚ) :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg
      (by exact_mod_cast Int.emod_nonneg _ (by exact_mod_cast ha.ne')) (Nat.cast_nonneg a)
  have hb_nn : 0 ≤ ∑ i ∈ Finset.range (n / c + 1),
      (((α * ((n : ℤ) - (i : ℤ) * c)) % (b : ℤ) : ℤ) : ℚ) / (b : ℚ) :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg
      (by exact_mod_cast Int.emod_nonneg _ (by exact_mod_cast hb.ne')) (Nat.cast_nonneg b)
  linarith

/-- Sharpness of `denumerantBoundN`: for `0 < a, b, c` with `a.Coprime b`,
if `a ∣ n`, `b ∣ n`, `a ∣ c`, and `b ∣ c`, then
`(Nat.denumerant ![a, b, c] n : ℚ) = denumerantBoundN a b c n`. -/
theorem denumerant_eq_denumerantBoundN_of_dvd {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a.Coprime b) {n : ℕ} (han : a ∣ n) (hbn : b ∣ n) (hac : a ∣ c) (hbc : b ∣ c) :
    (Nat.denumerant ![a, b, c] n : ℚ) = denumerantBoundN a b c n := by
  obtain ⟨β, α, hβ, hα⟩ := Nat.exists_popoviciu_inverses (a := a) (b := b) (Or.inl ha)
  have hgcd : Nat.gcd a b = 1 := hab
  simp only [hgcd, Nat.div_one] at hβ hα
  rw [denumerant_fin_three_popoviciu_decomp ha hb hc hab hβ hα n]
  have ha_z : (a : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr han
  have hac_z : (a : ℤ) ∣ (c : ℤ) := Int.natCast_dvd_natCast.mpr hac
  have hb_z : (b : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hbn
  have hbc_z : (b : ℤ) ∣ (c : ℤ) := Int.natCast_dvd_natCast.mpr hbc
  have hsum_a : ∑ i ∈ Finset.range (n / c + 1),
      (((β * ((n : ℤ) - (i : ℤ) * c)) % (a : ℤ) : ℤ) : ℚ) / (a : ℚ) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hdvd : (a : ℤ) ∣ β * ((n : ℤ) - (i : ℤ) * c) :=
      dvd_mul_of_dvd_right (dvd_sub ha_z (dvd_mul_of_dvd_right hac_z (i : ℤ))) β
    rw [Int.emod_eq_zero_of_dvd hdvd]; simp
  have hsum_b : ∑ i ∈ Finset.range (n / c + 1),
      (((α * ((n : ℤ) - (i : ℤ) * c)) % (b : ℤ) : ℤ) : ℚ) / (b : ℚ) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hdvd : (b : ℤ) ∣ α * ((n : ℤ) - (i : ℤ) * c) :=
      dvd_mul_of_dvd_right (dvd_sub hb_z (dvd_mul_of_dvd_right hbc_z (i : ℤ))) α
    rw [Int.emod_eq_zero_of_dvd hdvd]; simp
  rw [hsum_a, hsum_b]; ring

/-! ### Section 3: Generalized Frobenius Thresholds -/

/-- Frobenius threshold lower-bound inequality: for pairwise coprime positive integers
`a, b, c`, any `n : ℕ` with `Nat.denumerant ![a, b, c] n = k` satisfies
`0 ≤ k + R_a + R_b + (a + b) / 4 - denumerantBoundN a b c n`. -/
theorem frobenius_bound_ineq {a b c n k : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hk : Nat.denumerant ![a, b, c] n = k) :
    0 ≤ (k : ℚ) +
      (((a : ℚ) - 1) / 2 * ((n / (a * c) : ℕ) : ℚ) +
        ((n / c % a : ℕ) : ℚ) * (((n / c % a : ℕ) : ℚ) + 1) / (2 * (a : ℚ))) +
      (((b : ℚ) - 1) / 2 * ((n / (b * c) : ℕ) : ℚ) +
        ((n / c % b : ℕ) : ℚ) * (((n / c % b : ℕ) : ℚ) + 1) / (2 * (b : ℚ))) +
      ((a + b : ℕ) : ℚ) / 4 - denumerantBoundN a b c n := by
  have hlo := denumerantLowerBound_le ha hb hc hab hac hbc n
  have hgap := denumerantBoundGap_le ha hb c n
  rw [denumerantBoundGap_def, denumerantUpperBound_def] at hgap
  rw [hk] at hlo
  linarith

private lemma lowerBound_quadratic_gt {A B C k N : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hAB : A.Coprime B) (hAC : A.Coprime C) (hBC : B.Coprime C)
    (hN : 2 * A * B * C * (k + A + B + 3) ≤ N) :
    k < Nat.denumerant ![A, B, C] N := by
  have hlo := denumerantLowerBound_le hA hB hC hAB hAC hBC N
  have hA_pos : (0 : ℚ) < A := by exact_mod_cast hA
  have hB_pos : (0 : ℚ) < B := by exact_mod_cast hB
  have hC_pos : (0 : ℚ) < C := by exact_mod_cast hC
  have hABC_pos : (0 : ℚ) < 2 * (A : ℚ) * (B : ℚ) * (C : ℚ) := by positivity
  have hN_ge_one : 1 ≤ N := by
    have hpos : 0 < 2 * A * B * C * (k + A + B + 3) := by positivity
    omega
  have hNC_div : (N : ℚ) / (C : ℚ) ≤ ((N / C + 1 : ℕ) : ℚ) := (div_le_iff₀ hC_pos).mpr <| by
    have h1 := Nat.div_add_mod N C
    have h2 := Nat.mod_lt N hC
    exact_mod_cast (by nlinarith : N ≤ (N / C + 1) * C)
  have hAB_fac : (N : ℚ) / (2 * (A : ℚ) * (B : ℚ)) ≤
      ((N : ℚ) + ((N % C : ℕ) : ℚ)) / (2 * (A : ℚ) * (B : ℚ)) + 1 := by
    have h2 : (N : ℚ) / (2 * (A : ℚ) * (B : ℚ)) ≤
        ((N : ℚ) + ((N % C : ℕ) : ℚ)) / (2 * (A : ℚ) * (B : ℚ)) :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg (N % C))) (by positivity)
    linarith
  have hBN : (N : ℚ) ^ 2 / (2 * (A : ℚ) * (B : ℚ) * (C : ℚ)) ≤ denumerantBoundN A B C N := by
    rw [denumerantBoundN_def]
    have hmul := mul_le_mul hNC_div hAB_fac (by positivity) (by positivity)
    have heq : (N : ℚ) ^ 2 / (2 * (A : ℚ) * (B : ℚ) * (C : ℚ)) =
        ((N : ℚ) / (C : ℚ)) * ((N : ℚ) / (2 * (A : ℚ) * (B : ℚ))) := by
      field_simp [hA_pos.ne', hB_pos.ne', hC_pos.ne']
    linarith [heq]
  have hpen_bound : ∀ {D E : ℕ} (hD : 0 < D) (hE : 0 < E),
      ((D : ℚ) - 1) / 2 * ((N / (D * E) : ℕ) : ℚ) +
        ((((N / E % D : ℕ) : ℚ) + 1) * (2 * (D : ℚ) - ((N / E % D : ℕ) : ℚ) - 2)) /
          (2 * (D : ℚ)) ≤ (N : ℚ) + (D : ℚ) := fun {D E} hD hE ↦ by
    have hD_pos : (0 : ℚ) < D := by exact_mod_cast hD
    have h1 : ((D : ℚ) - 1) / 2 * ((N / (D * E) : ℕ) : ℚ) ≤ (N : ℚ) := by
      have hmul : ((N / (D * E) : ℕ) : ℚ) * ((D : ℚ) * (E : ℚ)) ≤ (N : ℚ) := by
        exact_mod_cast Nat.div_mul_le_self N (D * E)
      have hE1 : (1 : ℚ) ≤ E := by exact_mod_cast hE
      have hD1 : (1 : ℚ) ≤ D := by exact_mod_cast hD
      nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (D : ℚ) - 1)
        (Nat.cast_nonneg (α := ℚ) (N / (D * E)))]
    set r := N / E % D
    have hr1 : (r : ℚ) + 1 ≤ (D : ℚ) := by exact_mod_cast Nat.mod_lt (N / E) hD
    have hr2_nn : 0 ≤ 2 * (D : ℚ) - (r : ℚ) - 2 := by
      have : (1 : ℚ) ≤ D := by exact_mod_cast hD
      linarith
    have h2 : (((r : ℚ) + 1) * (2 * (D : ℚ) - (r : ℚ) - 2)) / (2 * (D : ℚ)) ≤ (D : ℚ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℚ) r]
    linarith
  have hpenA := hpen_bound hA hC
  have hpenB := hpen_bound hB hC
  have hL_ge : (N : ℚ) ^ 2 / (2 * (A : ℚ) * (B : ℚ) * (C : ℚ)) -
      2 * (N : ℚ) - (A : ℚ) - (B : ℚ) ≤ denumerantLowerBound A B C N := by
    rw [denumerantLowerBound_def]; linarith
  have hNq : (2 * (A : ℚ) * (B : ℚ) * (C : ℚ)) * ((k : ℚ) + (A : ℚ) + (B : ℚ) + 3) ≤ (N : ℚ) := by
    exact_mod_cast hN
  have hN1q : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN_ge_one
  have hquad : (k : ℚ) + 1 ≤
      (N : ℚ) ^ 2 / (2 * (A : ℚ) * (B : ℚ) * (C : ℚ)) - 2 * (N : ℚ) - (A : ℚ) - (B : ℚ) := by
    have hmul : ((k : ℚ) + 1 + 2 * (N : ℚ) + (A : ℚ) + (B : ℚ)) *
        (2 * (A : ℚ) * (B : ℚ) * (C : ℚ)) ≤ (N : ℚ) ^ 2 := by
      have h1 : (2 * (A : ℚ) * (B : ℚ) * (C : ℚ)) * ((k : ℚ) + (A : ℚ) + (B : ℚ) + 3) *
          (N : ℚ) ≤ (N : ℚ) ^ 2 := by nlinarith
      have h2 : 0 ≤ (2 * (A : ℚ) * (B : ℚ) * (C : ℚ)) *
          ((k : ℚ) + (A : ℚ) + (B : ℚ) + 1) * ((N : ℚ) - 1) :=
        mul_nonneg (mul_nonneg hABC_pos.le (by positivity)) (by linarith)
      linarith
    have hdiv := (le_div_iff₀ hABC_pos).mpr hmul
    linarith
  have hlt_q : (k : ℚ) < (Nat.denumerant ![A, B, C] N : ℚ) := by linarith
  exact_mod_cast hlt_q

/-- Boundedness of sublevel sets of ternary denumerants:
for positive `a, b, c` with `Nat.gcd a (Nat.gcd b c) = 1` and any `k : ℕ`,
`{n : ℕ | Nat.denumerant ![a, b, c] n ≤ k}` is `BddAbove`. -/
theorem bddAbove_denumerant_le {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hgcd : Nat.gcd a (Nat.gcd b c) = 1) (k : ℕ) :
    BddAbove {n : ℕ | Nat.denumerant ![a, b, c] n ≤ k} := by
  have hgcd' : Nat.gcd (Nat.gcd a b) c = 1 := (Nat.gcd_assoc a b c).trans hgcd
  set g₁ := b.gcd c; set g₂ := a.gcd c; set g₃ := a.gcd b
  set A := a / (g₂ * g₃); set B := b / (g₃ * g₁); set C := c / (g₁ * g₂)
  obtain ⟨hA, hB, hC, hAB, hAC, hBC⟩ := Nat.binner_reduced_pairwise_coprime ha hb hc hgcd'
  obtain ⟨a', b', c', ha', hb', hc'⟩ := Nat.exists_binner_inverses hgcd'
  have hg₁ : 0 < g₁ := Nat.gcd_pos_of_pos_left c hb
  have hg₂ : 0 < g₂ := Nat.gcd_pos_of_pos_right a hc
  have hg₃ : 0 < g₃ := Nat.gcd_pos_of_pos_left b ha
  set M₀ := a * g₁ + b * g₂ + c * g₃
  set N₀ := 2 * A * B * C * (k + A + B + 3)
  refine ⟨g₁ * g₂ * g₃ * N₀ + M₀, fun n hn ↦ ?_⟩
  by_contra hlt
  have hge : g₁ * g₂ * g₃ * N₀ + M₀ < n := Nat.lt_of_not_ge hlt
  have hred := Nat.denumerant_binner_reduction ha hb hc hgcd' ha' hb' hc' n
  dsimp only at hred
  set n₁ := ((n : ℤ) * a') % (g₁ : ℤ)
  set n₂ := ((n : ℤ) * b') % (g₂ : ℤ)
  set n₃ := ((n : ℤ) * c') % (g₃ : ℤ)
  set G : ℕ := g₁ * g₂ * g₃
  have hG_pos : 0 < G := Nat.mul_pos (Nat.mul_pos hg₁ hg₂) hg₃
  have hn1_lt : n₁ < (g₁ : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hg₁)
  have hn2_lt : n₂ < (g₂ : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hg₂)
  have hn3_lt : n₃ < (g₃ : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hg₃)
  set S : ℤ := (n : ℤ) - a * n₁ - b * n₂ - c * n₃
  have hdvd : (G : ℤ) ∣ S := Int.binner_dvd_sub hgcd' ha' hb' hc' n
  have hS_ge : (G : ℤ) * (N₀ : ℤ) ≤ S := by
    have h1 : (a : ℤ) * n₁ ≤ (a : ℤ) * (g₁ : ℤ) :=
      mul_le_mul_of_nonneg_left hn1_lt.le (by positivity)
    have h2 : (b : ℤ) * n₂ ≤ (b : ℤ) * (g₂ : ℤ) :=
      mul_le_mul_of_nonneg_left hn2_lt.le (by positivity)
    have h3 : (c : ℤ) * n₃ ≤ (c : ℤ) * (g₃ : ℤ) :=
      mul_le_mul_of_nonneg_left hn3_lt.le (by positivity)
    have hU : (G : ℤ) * (N₀ : ℤ) + (M₀ : ℤ) ≤ (n : ℤ) := by exact_mod_cast hge.le
    dsimp only [S, M₀] at *; push_cast at *; linarith
  set N_int : ℤ := S / (G : ℤ)
  have hGN : (G : ℤ) * N_int = S := Int.mul_ediv_cancel' hdvd
  have hN_ge_z : (N₀ : ℤ) ≤ N_int :=
    le_of_mul_le_mul_left (by linarith : (G : ℤ) * (N₀ : ℤ) ≤ (G : ℤ) * N_int)
      (by exact_mod_cast hG_pos)
  have hN_nonneg : 0 ≤ N_int := le_trans (Nat.cast_nonneg N₀) hN_ge_z
  set N : ℕ := N_int.toNat
  have hN_eq : (N : ℤ) = N_int := Int.toNat_of_nonneg hN_nonneg
  have hN_ge : N₀ ≤ N := by exact_mod_cast (hN_eq ▸ hN_ge_z)
  have hden_eq : Nat.denumerant ![a, b, c] n = Nat.denumerant ![A, B, C] N := by
    rw [hred, ← hN_eq]
  have hgt := lowerBound_quadratic_gt hA hB hC hAB hAC hBC hN_ge
  have hle : Nat.denumerant ![a, b, c] n ≤ k := hn
  rw [hden_eq] at hle
  exact absurd hle (Nat.not_le_of_gt hgt)

/-- Boundedness of exact fibers of ternary denumerants:
for positive `a, b, c` with `Nat.gcd a (Nat.gcd b c) = 1` and any `k : ℕ`,
`{n : ℕ | Nat.denumerant ![a, b, c] n = k}` is `BddAbove`. -/
theorem bddAbove_denumerant_eq {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hgcd : Nat.gcd a (Nat.gcd b c) = 1) (k : ℕ) :
    BddAbove {n : ℕ | Nat.denumerant ![a, b, c] n = k} := by
  exact (bddAbove_denumerant_le ha hb hc hgcd k).mono fun _ hn ↦ le_of_eq hn

private lemma exists_isGreatest_of_bddAbove_nat {s : Set ℕ} (hne : s.Nonempty)
    (hbdd : BddAbove s) : ∃ N : ℕ, IsGreatest s N := by
  obtain ⟨M, hM⟩ := hbdd
  have hfin : s.Finite := (Finset.finite_toSet (Finset.range (M + 1))).subset fun n hn ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hM hn))
  let F := hfin.toFinset
  have hF_ne : F.Nonempty := by simpa [F] using hne
  exact ⟨F.max' hF_ne, by simpa [F] using Finset.max'_mem F hF_ne,
    fun n hn ↦ Finset.le_max' F n (by simpa [F] using hn)⟩

/-- Existence of the `≤ k` generalized Frobenius threshold:
for positive `a, b, c` with `Nat.gcd a (Nat.gcd b c) = 1` and `1 ≤ k`, there exists a largest
`N : ℕ` with `Nat.denumerant ![a, b, c] N ≤ k`. -/
theorem exists_isGreatest_denumerant_le {a b c k : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hgcd : Nat.gcd a (Nat.gcd b c) = 1) (hk : 1 ≤ k) :
    ∃ N : ℕ, IsGreatest {n : ℕ | Nat.denumerant ![a, b, c] n ≤ k} N := by
  have h0 : 0 ∈ {n : ℕ | Nat.denumerant ![a, b, c] n ≤ k} := by
    have hdz := Nat.denumerant_zero (a := ![a, b, c]) (fun i ↦ by fin_cases i <;> assumption)
    simpa [Set.mem_ofPred_eq, hdz] using hk
  exact exists_isGreatest_of_bddAbove_nat ⟨0, h0⟩ (bddAbove_denumerant_le ha hb hc hgcd k)

/-- **Existence criterion for the `k`-th Frobenius number**:
for positive `a, b, c` with `Nat.gcd a (Nat.gcd b c) = 1` and any `k : ℕ`, a largest `N` with
`Nat.denumerant ![a, b, c] N = k` exists if and only if
`{n : ℕ | Nat.denumerant ![a, b, c] n = k}` is nonempty. -/
theorem exists_isGreatest_denumerant_eq_iff {a b c k : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hgcd : Nat.gcd a (Nat.gcd b c) = 1) :
    (∃ N : ℕ, IsGreatest {n : ℕ | Nat.denumerant ![a, b, c] n = k} N) ↔
      {n : ℕ | Nat.denumerant ![a, b, c] n = k}.Nonempty := by
  exact ⟨fun ⟨N, hN⟩ ↦ ⟨N, hN.1⟩,
    fun hne ↦ exists_isGreatest_of_bddAbove_nat hne (bddAbove_denumerant_eq ha hb hc hgcd k)⟩

/-- **Bridge to Mathlib's `FrobeniusNumber`**: for positive `a, b, c`,
`IsGreatest {n : ℕ | Nat.denumerant ![a, b, c] n = 0} N` is equivalent to
`FrobeniusNumber N {a, b, c}`. -/
theorem isGreatest_denumerant_zero_iff_frobeniusNumber {a b c N : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsGreatest {n : ℕ | Nat.denumerant ![a, b, c] n = 0} N ↔ FrobeniusNumber N {a, b, c} := by
  have hpos : ∀ i : Fin 3, 0 < ![a, b, c] i := fun i ↦ by fin_cases i <;> assumption
  have hrange : Set.range ![a, b, c] = ({a, b, c} : Set ℕ) := by
    ext m; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi], ?_⟩
    rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
  have hset : {n : ℕ | Nat.denumerant ![a, b, c] n = 0} =
      {k : ℕ | k ∉ AddSubmonoid.closure ({a, b, c} : Set ℕ)} := by
    ext n; simp only [Set.mem_ofPred_eq]
    rw [← hrange, ← Nat.natCast_mem_coinRepresentableSet_iff_mem_closure,
      Nat.mem_coinRepresentableSet_iff_pos_denumerant hpos]
    omega
  rw [FrobeniusNumber, hset]

end Papers.arxiv_2610_20899

end
