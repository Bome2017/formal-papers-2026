module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keita Ishizuka, "Classification of binary,
   ternary and quaternary Hermitian LCD codes", arXiv:2610.30561 (v1),
   https://arxiv.org/abs/2610.30561. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30561.CountingAndBounds
public import Papers.arxiv_2610_30561.MassFormulasBinary
public import Papers.arxiv_2610_30561.MassFormulasQuaternary
public import Papers.arxiv_2610_30561.MassFormulasTernary

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Order.Ring

/-!
# Section 4 Next-Length Classification Lower Bounds

This file combines Proposition 4.1 (`CountingAndBounds`) with the closed-form mass formulas `L_2`,
`L_3`, and `L_4` (`MassFormulasBinary`, `MassFormulasTernary`, `MassFormulasQuaternary`) to derive
the Section 4 numerical lower bounds directly on the equivalence-class counts `numEquivLCD` for the
next unclassified lengths:

* Binary Euclidean LCD codes of length `20` (`1 ≤ k ≤ 10`): at least `1.18 × 10^{12}` inequivalent
  codes (`> 3.5 TB` at 3 bytes per code).
* Ternary Euclidean LCD codes of length `16` (`1 ≤ k ≤ 8`): at least `7.68 × 10^{12}` inequivalent
  codes (`> 23 TB` at 3 bytes per code).
* Quaternary Hermitian LCD codes of length `14` (`1 ≤ k ≤ 7`): at least `2.3 × 10^{12}`
  inequivalent codes (`> 7 TB` at 3 bytes per code).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_30561

/-- **Section 4 lower bound (binary, `n = 20`)**: the total number of inequivalent binary Euclidean
LCD codes of length `20` and dimension `1 ≤ k ≤ 10` is at least `1.18 × 10^{12}`. -/
theorem binary_len20_numEquivLCD_lower_bound :
    118 * 10 ^ 10 ≤ ∑ k ∈ Finset.Icc 1 10, numEquivLCD (RingEquiv.refl (ZMod 2)) 20 k := by
  have hrat :
      (118 : ℚ) * 10 ^ 10 ≤
        ∑ k ∈ Finset.Icc 1 10, (numEquivLCD (RingEquiv.refl (ZMod 2)) 20 k : ℚ) := by
    refine le_trans binary_len20_rat_lower_bound (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk1 : 0 < k := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    have hk2 : k < 20 := by
      have := (Finset.mem_Icc.mp hk).2
      omega
    rw [← numAllLCD_binary_eq hk1 hk2]
    exact numAllLCD_div_le_numEquivLCD_zmod_two hk1 hk2
  exact_mod_cast hrat

/-- **Section 4 storage lower bound (binary, `n = 20`)**: storing `∑_{k=1}^{10} N_{20, k}` binary
LCD equivalence classes at `3` bytes per code requires at least `3.5 TB` (`3.5 × 10^{12}` bytes). -/
theorem binary_len20_numEquivLCD_storage_lower_bound :
    35 * 10 ^ 11 ≤ 3 * ∑ k ∈ Finset.Icc 1 10, numEquivLCD (RingEquiv.refl (ZMod 2)) 20 k := by
  have hrat :
      (35 : ℚ) * 10 ^ 11 ≤
        3 * ∑ k ∈ Finset.Icc 1 10, (numEquivLCD (RingEquiv.refl (ZMod 2)) 20 k : ℚ) := by
    refine le_trans binary_len20_storage_lower_bound ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by norm_num)
    have hk1 : 0 < k := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    have hk2 : k < 20 := by
      have := (Finset.mem_Icc.mp hk).2
      omega
    rw [← numAllLCD_binary_eq hk1 hk2]
    exact numAllLCD_div_le_numEquivLCD_zmod_two hk1 hk2
  exact_mod_cast hrat

private local instance instFactPrimeThreeNLB : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- **Section 4 lower bound (ternary, `n = 16`)**: the total number of inequivalent ternary
Euclidean LCD codes of length `16` and dimension `1 ≤ k ≤ 8` is at least `7.68 × 10^{12}`. -/
theorem ternary_len16_numEquivLCD_lower_bound :
    768 * 10 ^ 10 ≤ ∑ k ∈ Finset.Icc 1 8, numEquivLCD (RingEquiv.refl (ZMod 3)) 16 k := by
  have hrat :
      (768 : ℚ) * 10 ^ 10 ≤
        ∑ k ∈ Finset.Icc 1 8, (numEquivLCD (RingEquiv.refl (ZMod 3)) 16 k : ℚ) := by
    refine le_trans ternary_len16_rat_lower_bound (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk1 : 0 < k := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    have hk2 : k < 16 := by
      have := (Finset.mem_Icc.mp hk).2
      omega
    rw [← numAllLCD_ternary_eq hk1 hk2]
    have h := numAllLCD_div_le_numEquivLCD_zmod_three hk1 hk2
    push_cast at h
    exact h
  exact_mod_cast hrat

/-- **Section 4 storage lower bound (ternary, `n = 16`)**: storing `∑_{k=1}^{8} N_{16, k}` ternary
LCD equivalence classes at `3` bytes per code requires at least `23 TB` (`2.3 × 10^{13}` bytes). -/
theorem ternary_len16_numEquivLCD_storage_lower_bound :
    23 * 10 ^ 12 ≤ 3 * ∑ k ∈ Finset.Icc 1 8, numEquivLCD (RingEquiv.refl (ZMod 3)) 16 k := by
  have hrat :
      (23 : ℚ) * 10 ^ 12 ≤
        3 * ∑ k ∈ Finset.Icc 1 8, (numEquivLCD (RingEquiv.refl (ZMod 3)) 16 k : ℚ) := by
    refine le_trans ternary_len16_storage_lower_bound ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by norm_num)
    have hk1 : 0 < k := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    have hk2 : k < 16 := by
      have := (Finset.mem_Icc.mp hk).2
      omega
    rw [← numAllLCD_ternary_eq hk1 hk2]
    have h := numAllLCD_div_le_numEquivLCD_zmod_three hk1 hk2
    push_cast at h
    exact h
  exact_mod_cast hrat

/-- **Section 4 lower bound (quaternary Hermitian, `n = 14`)**: the total number of inequivalent
quaternary Hermitian LCD codes of length `14` and dimension `1 ≤ k ≤ 7` is at least
`2.3 × 10^{12}`. -/
theorem quaternary_len14_numEquivLCD_lower_bound {F : Type*} [Field F] [Finite F] [CharP F 2]
    (hF : Nat.card F = 4) :
    23 * 10 ^ 11 ≤ ∑ k ∈ Finset.Icc 1 7, numEquivLCD (frobeniusEquiv F 2) 14 k := by
  have hrat :
      (23 : ℚ) * 10 ^ 11 ≤
        ∑ k ∈ Finset.Icc 1 7, (numEquivLCD (frobeniusEquiv F 2) 14 k : ℚ) := by
    refine le_trans quaternary_len14_rat_lower_bound (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk1 : 0 < k := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    have hk2 : k < 14 := by
      have := (Finset.mem_Icc.mp hk).2
      omega
    rw [← numAllLCD_quaternary_eq hF 14 k]
    have h := numAllLCD_div_le_numEquivLCD_quaternary hF hk1 hk2
    push_cast at h
    exact h
  exact_mod_cast hrat

/-- **Section 4 storage lower bound (quaternary Hermitian, `n = 14`)**: storing
`∑_{k=1}^{7} N_{14, k}` quaternary Hermitian LCD equivalence classes at `3` bytes per code
requires at least `7 TB` (`7 × 10^{12}` bytes). -/
theorem quaternary_len14_numEquivLCD_storage_lower_bound {F : Type*} [Field F] [Finite F]
    [CharP F 2] (hF : Nat.card F = 4) :
    7 * 10 ^ 12 ≤ 3 * ∑ k ∈ Finset.Icc 1 7, numEquivLCD (frobeniusEquiv F 2) 14 k := by
  have hrat :
      (7 : ℚ) * 10 ^ 12 ≤
        3 * ∑ k ∈ Finset.Icc 1 7, (numEquivLCD (frobeniusEquiv F 2) 14 k : ℚ) := by
    refine le_trans quaternary_len14_storage_lower_bound ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by norm_num)
    have hk1 : 0 < k := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    have hk2 : k < 14 := by
      have := (Finset.mem_Icc.mp hk).2
      omega
    rw [← numAllLCD_quaternary_eq hF 14 k]
    have h := numAllLCD_div_le_numEquivLCD_quaternary hF hk1 hk2
    push_cast at h
    exact h
  exact_mod_cast hrat

/-! ### Strict upper bounds on the Proposition 4.1 mass-formula sums (`n = 20`, `n = 16`) -/

private lemma binary_len20_sum_lt_nat :
    Nat.factorial 20 + ∑ k ∈ Finset.Icc 1 10, L2Formula 20 k <
      12 * 10 ^ 11 * Nat.factorial 20 := by
  decide

/-- Strict upper bound on the Proposition 4.1 mass-formula sum for binary length `20`
(`0 ≤ k ≤ 10`, with `k = 0` contributing `1`): the exact rational sum is strictly less than
`1.2 × 10^{12}` (approximately `1.1827 × 10^{12}`). -/
theorem binary_len20_mass_sum_lt :
    (1 : ℚ) + ∑ k ∈ Finset.Icc 1 10, (L2Formula 20 k : ℚ) / (Nat.factorial 20 : ℚ) <
      (12 : ℚ) * 10 ^ 11 := by
  have hd : (0 : ℚ) < (Nat.factorial 20 : ℚ) := by positivity
  rw [← Finset.sum_div, one_add_div hd.ne', div_lt_iff₀ hd]
  exact_mod_cast binary_len20_sum_lt_nat

/-- Strict upper bound on the termwise-ceiling Proposition 4.1 sum for binary length `20`
(`0 ≤ k ≤ 10`): `1 + ∑_{k=1}^{10} ⌈L_2[20, k] / 20!⌉ < 1.2 × 10^{12}`. -/
theorem binary_len20_ceil_sum_lt :
    1 + ∑ k ∈ Finset.Icc 1 10, (L2Formula 20 k + Nat.factorial 20 - 1) / Nat.factorial 20 <
      12 * 10 ^ 11 := by
  decide

/-- Strict upper bound stated directly on `numAllLCD` for binary length `20` (`0 ≤ k ≤ 10`):
`1 + ∑_{k=1}^{10} L_2[20, k] / 20! < 1.2 × 10^{12}`. -/
theorem binary_len20_numAllLCD_sum_lt :
    (1 : ℚ) +
        ∑ k ∈ Finset.Icc 1 10,
          (numAllLCD (RingEquiv.refl (ZMod 2)) 20 k : ℚ) / (Nat.factorial 20 : ℚ) <
      (12 : ℚ) * 10 ^ 11 := by
  have hsum :
      ∑ k ∈ Finset.Icc 1 10,
          (numAllLCD (RingEquiv.refl (ZMod 2)) 20 k : ℚ) / (Nat.factorial 20 : ℚ) =
        ∑ k ∈ Finset.Icc 1 10, (L2Formula 20 k : ℚ) / (Nat.factorial 20 : ℚ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 0 < k := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    have hk2 : k < 20 := by
      have := (Finset.mem_Icc.mp hk).2
      omega
    rw [numAllLCD_binary_eq hk1 hk2]
  rw [hsum]
  exact binary_len20_mass_sum_lt

private lemma ternary_len16_sum_lt_nat :
    2 ^ 15 * Nat.factorial 16 + ∑ k ∈ Finset.Icc 1 8, L3Formula 16 k <
      77 * 10 ^ 11 * (2 ^ 15 * Nat.factorial 16) := by
  decide

/-- Strict upper bound on the Proposition 4.1 mass-formula sum for ternary length `16`
(`0 ≤ k ≤ 8`, with `k = 0` contributing `1`): the exact rational sum is strictly less than
`7.7 × 10^{12}` (approximately `7.6881 × 10^{12}`). -/
theorem ternary_len16_mass_sum_lt :
    (1 : ℚ) +
        ∑ k ∈ Finset.Icc 1 8, (L3Formula 16 k : ℚ) / (2 ^ 15 * Nat.factorial 16 : ℚ) <
      (77 : ℚ) * 10 ^ 11 := by
  have hd : (0 : ℚ) < (2 ^ 15 * Nat.factorial 16 : ℚ) := by positivity
  rw [← Finset.sum_div, one_add_div hd.ne', div_lt_iff₀ hd]
  exact_mod_cast ternary_len16_sum_lt_nat

/-- Strict upper bound on the termwise-ceiling Proposition 4.1 sum for ternary length `16`
(`0 ≤ k ≤ 8`): `1 + ∑_{k=1}^{8} ⌈L_3[16, k] / (2^{15} · 16!)⌉ < 7.7 × 10^{12}`. -/
theorem ternary_len16_ceil_sum_lt :
    1 + ∑ k ∈ Finset.Icc 1 8,
        (L3Formula 16 k + 2 ^ 15 * Nat.factorial 16 - 1) / (2 ^ 15 * Nat.factorial 16) <
      77 * 10 ^ 11 := by
  decide

/-- Strict upper bound stated directly on `numAllLCD` for ternary length `16` (`0 ≤ k ≤ 8`):
`1 + ∑_{k=1}^{8} L_3[16, k] / (2^{15} · 16!) < 7.7 × 10^{12}`. -/
theorem ternary_len16_numAllLCD_sum_lt :
    (1 : ℚ) +
        ∑ k ∈ Finset.Icc 1 8,
          (numAllLCD (RingEquiv.refl (ZMod 3)) 16 k : ℚ) / (2 ^ 15 * Nat.factorial 16 : ℚ) <
      (77 : ℚ) * 10 ^ 11 := by
  have hsum :
      ∑ k ∈ Finset.Icc 1 8,
          (numAllLCD (RingEquiv.refl (ZMod 3)) 16 k : ℚ) / (2 ^ 15 * Nat.factorial 16 : ℚ) =
        ∑ k ∈ Finset.Icc 1 8, (L3Formula 16 k : ℚ) / (2 ^ 15 * Nat.factorial 16 : ℚ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 0 < k := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    have hk2 : k < 16 := by
      have := (Finset.mem_Icc.mp hk).2
      omega
    rw [numAllLCD_ternary_eq hk1 hk2]
  rw [hsum]
  exact ternary_len16_mass_sum_lt

end Papers.arxiv_2610_30561
