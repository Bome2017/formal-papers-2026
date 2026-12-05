module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Ota, Takayuki Osa, Tatsuya Harada,
   "Three Improved Lower Bounds for Binary Error-Correcting Codes", arXiv:2610.11609 (v1),
   https://arxiv.org/abs/2610.11609. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_11609.Codes

/-!
# Improved Lower Bounds for Binary Error-Correcting Codes (Proposition 3.1 and Corollaries)

This module establishes the main results of Kazuki Ota, Takayuki Osa, and Tatsuya Harada,
*Three Improved Lower Bounds for Binary Error-Correcting Codes* (`arXiv:2610.11609v1`, Section 3):

1. **Main lower bounds**:
   $A_2(22, 9) \ge 84$, $A_2(24, 9) \ge 196$, and $A_2(25, 11) \ge 65$.
2. **Even-distance parity-extended lower bounds**:
   $A_2(23, 10) \ge 84$, $A_2(25, 10) \ge 196$, and $A_2(26, 12) \ge 65$.
3. **Multi-block compounding lower bounds**:
   $A_2(22 k, 9) \ge 84^k$, $A_2(24 k, 9) \ge 196^k$, and $A_2(25 k, 11) \ge 65^k$.

## Main declarations

* `Papers.arxiv_2610_11609.lower_bound_22_9`,
  `Papers.arxiv_2610_11609.lower_bound_24_9`,
  `Papers.arxiv_2610_11609.lower_bound_25_11`,
  `Papers.arxiv_2610_11609.prop_improved_lower_bounds`.
* `Papers.arxiv_2610_11609.lower_bound_23_10`,
  `Papers.arxiv_2610_11609.lower_bound_25_10`,
  `Papers.arxiv_2610_11609.lower_bound_26_12`.
* `Papers.arxiv_2610_11609.lower_bound_22_mul_9`,
  `Papers.arxiv_2610_11609.lower_bound_24_mul_9`,
  `Papers.arxiv_2610_11609.lower_bound_25_mul_11`.

## Source correspondence

* `code_arxiv.tex` (`arXiv:2610.11609v1`, Section 3):
  * Proposition 3.1 (`\label{prop:improved-lower-bounds}`, lines 150–156): `lower_bound_22_9`,
    `lower_bound_24_9`, `lower_bound_25_11`, `prop_improved_lower_bounds`.
  * Parity-extended even-distance lower bounds (lines 186–188): `lower_bound_23_10`,
    `lower_bound_25_10`, `lower_bound_26_12`.
  * Multi-block message-count scaling (lines 190–195): `lower_bound_22_mul_9`,
    `lower_bound_24_mul_9`, `lower_bound_25_mul_11`.
-/

public section

namespace Papers.arxiv_2610_11609

/-! ### 1. Main lower bounds (Proposition 3.1) -/

/-- Lower bound $A_2(22, 9) \ge 84$, witnessed by `explicitCode22_84_9`. -/
theorem lower_bound_22_9 : 84 ≤ TauCeti.maxHammingCodeCard 2 22 9 :=
  isBinaryCode_explicitCode22_84_9.card_le_maxHammingCodeCard

/-- Lower bound $A_2(24, 9) \ge 196$, witnessed by `explicitCode24_196_9`. -/
theorem lower_bound_24_9 : 196 ≤ TauCeti.maxHammingCodeCard 2 24 9 :=
  isBinaryCode_explicitCode24_196_9.card_le_maxHammingCodeCard

/-- Lower bound $A_2(25, 11) \ge 65$, witnessed by `explicitCode25_65_11`. -/
theorem lower_bound_25_11 : 65 ≤ TauCeti.maxHammingCodeCard 2 25 11 :=
  isBinaryCode_explicitCode25_65_11.card_le_maxHammingCodeCard

/-- Proposition 3.1:
$A_2(22, 9) \ge 84$, $A_2(24, 9) \ge 196$, and $A_2(25, 11) \ge 65$. -/
theorem prop_improved_lower_bounds :
    84 ≤ TauCeti.maxHammingCodeCard 2 22 9 ∧
      196 ≤ TauCeti.maxHammingCodeCard 2 24 9 ∧
      65 ≤ TauCeti.maxHammingCodeCard 2 25 11 :=
  ⟨lower_bound_22_9, lower_bound_24_9, lower_bound_25_11⟩

/-! ### 2. Parity-extended even-distance lower bounds -/

/-- Parity extension of `explicitCode22_84_9` yields $A_2(23, 10) \ge 84$. -/
theorem lower_bound_23_10 : 84 ≤ TauCeti.maxHammingCodeCard 2 23 10 := by
  rw [← maxHammingCodeCard_two_odd_eq_succ (by decide : Odd 9)]
  exact lower_bound_22_9

/-- Parity extension of `explicitCode24_196_9` yields $A_2(25, 10) \ge 196$. -/
theorem lower_bound_25_10 : 196 ≤ TauCeti.maxHammingCodeCard 2 25 10 := by
  rw [← maxHammingCodeCard_two_odd_eq_succ (by decide : Odd 9)]
  exact lower_bound_24_9

/-- Parity extension of `explicitCode25_65_11` yields $A_2(26, 12) \ge 65$. -/
theorem lower_bound_26_12 : 65 ≤ TauCeti.maxHammingCodeCard 2 26 12 := by
  rw [← maxHammingCodeCard_two_odd_eq_succ (by decide : Odd 11)]
  exact lower_bound_25_11

/-! ### 3. Multi-block compounding lower bounds -/

/-- Multi-block concatenation lower bound $A_2(22 k, 9) \ge 84^k$. -/
theorem lower_bound_22_mul_9 (k : ℕ) : 84 ^ k ≤ TauCeti.maxHammingCodeCard 2 (22 * k) 9 :=
  (Nat.pow_le_pow_left lower_bound_22_9 k).trans (pow_maxHammingCodeCard_two_le_mul 22 9 k)

/-- Multi-block concatenation lower bound $A_2(24 k, 9) \ge 196^k$. -/
theorem lower_bound_24_mul_9 (k : ℕ) : 196 ^ k ≤ TauCeti.maxHammingCodeCard 2 (24 * k) 9 :=
  (Nat.pow_le_pow_left lower_bound_24_9 k).trans (pow_maxHammingCodeCard_two_le_mul 24 9 k)

/-- Multi-block concatenation lower bound $A_2(25 k, 11) \ge 65^k$. -/
theorem lower_bound_25_mul_11 (k : ℕ) : 65 ^ k ≤ TauCeti.maxHammingCodeCard 2 (25 * k) 11 :=
  (Nat.pow_le_pow_left lower_bound_25_11 k).trans (pow_maxHammingCodeCard_two_le_mul 25 11 k)

end Papers.arxiv_2610_11609
