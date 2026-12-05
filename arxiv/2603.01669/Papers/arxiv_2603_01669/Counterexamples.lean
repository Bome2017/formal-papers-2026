module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. P. Thejitha, S. N. Fathima, "Overcolored
   Partition Restricted by Parity of the Parts", arXiv:2603.01669 (v3),
   https://arxiv.org/abs/2603.01669. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_01669.Defs
public import Papers.arxiv_2603_01669.ThetaDissection
public import Papers.arxiv_2603_01669.ModFourEight

import Papers.arxiv_2603_01669.TwoPowerFamilies
import Papers.arxiv_2603_01669.PrimeCongruences

/-!
# Statement-Discrepancy Counterexamples and Intended-Domain Non-Vacuity Checks

Provides disproofs under standard Lean axioms (retaining all standing and
local hypotheses) for every compiled source discrepancy in `v3` of
`Paper_4.tex` (`arXiv:2603.01669v3`), together with intended-domain
joint non-vacuity witnesses for `OvercoloredPartition` and Theorems 1.5–1.8.

## Main declarations

- Intended-domain non-vacuity:
  - `Papers.«arxiv-2603.01669».overcoloredPartition_nonempty_of_pos`
  - `Papers.«arxiv-2603.01669».overcoloredPartition_two_three_four_witness`
  - `Papers.«arxiv-2603.01669».intended_domain_congruence_witnesses`
- Discrepancy 1 (Theorems 1.4 `\label{tmod8}` and 1.2 `\label{dasm8}`, overlapping quadratic forms
  and missing `s` factor in `v3` Theorem 1.4):
  - `Papers.«arxiv-2603.01669».sqAddTwoSqRepCount_three`,
    `Papers.«arxiv-2603.01669».sqAddTwoSqRepCount_four`,
    `Papers.«arxiv-2603.01669».sqAddTwoSqRepCount_nine`,
    `Papers.«arxiv-2603.01669».sqAddTwoSqRepCount_eighteen`,
    `Papers.«arxiv-2603.01669».sqAddTwoSqRepCount_twentySeven`,
    `Papers.«arxiv-2603.01669».sqAddTwoSqRepCount_thirtySix`,
    `Papers.«arxiv-2603.01669».sqAddTwoSqRepCount_seventyTwo`
  - `Papers.«arxiv-2603.01669».overcoloredCount_one_two_three_mod8`,
    `Papers.«arxiv-2603.01669».overcoloredCount_one_one_four_mod8`,
    `Papers.«arxiv-2603.01669».overcoloredCount_two_one_nine_mod8`,
    `Papers.«arxiv-2603.01669».overcoloredCount_two_one_eighteen_mod8`,
    `Papers.«arxiv-2603.01669».overcoloredCount_two_one_twentySeven_mod8`,
    `Papers.«arxiv-2603.01669».overcoloredCount_two_one_thirtySix_mod8`,
    `Papers.«arxiv-2603.01669».overcoloredCount_two_one_seventyTwo_mod8`
  - `Papers.«arxiv-2603.01669».tmod8_piecewise_false`,
    `Papers.«arxiv-2603.01669».tmod8_branches_false`,
    `Papers.«arxiv-2603.01669».tmod8_two_mul_even_sq_branch_false`,
    `Papers.«arxiv-2603.01669».dasm8_piecewise_false`,
    `Papers.«arxiv-2603.01669».dasm8_branches_false`
- Discrepancy 2 (Lemma 2.2 `\label{lmodp}`, `L290–297`):
  - `Papers.«arxiv-2603.01669».lmodp_pointwise_false`,
    `Papers.«arxiv-2603.01669».lmodp_mismatched_lengths_false`
- Discrepancy 3 (Section 4 intermediate congruence in proof of Theorem 1.6 at `L477`):
  - `Papers.«arxiv-2603.01669».two_pow_four_mul_add_two_intermediate_false`
- Discrepancy 4 (Theorem 1.7 `\eqref{e1.22}` at `L244`):
  - `Papers.«arxiv-2603.01669».e122_literal_false`

## Source correspondence

Disproves literal statements in `v3` of `Paper_4.tex`:
- `L156–169` (`\label{dasm8}`), `L195–208` (`\label{tmod8}`)
- `L290–297` (`\label{lmodp}`)
- `L477` (Section 4 intermediate congruence; `\eqref{e21n}` at `L379–380` was fixed in `v3`)
- `L244` (`\eqref{e1.22}`)

## Formalization notes

Each disproof retains all standing (`1 ≤ r`, `1 ≤ s`, `1 ≤ n`, positive parameters, `j ≤ k`, etc.)
and local hypotheses of the corresponding compiled statement in `v3` of `Paper_4.tex`.
-/

public section

namespace Papers.arxiv_2603_01669

open PowerSeries

/-! ### 1. Intended-Domain Joint Non-Vacuity Checks -/

section NonVacuity

/-- For all `1 ≤ r` and `1 ≤ s`, `OvercoloredPartition r s n` is nonempty for every `n : ℕ`. -/
theorem overcoloredPartition_nonempty_of_pos {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Nonempty (OvercoloredPartition r s n) := by
  by_cases hn : Even n
  · obtain ⟨m, hm⟩ := hn
    refine ⟨⟨{
      parts := Multiset.replicate m (2, 0)
      parts_pos := fun {p} hp ↦ by
        obtain rfl := Multiset.eq_of_mem_replicate hp
        decide
      parts_color := fun {p} hp ↦ by
        obtain rfl := Multiset.eq_of_mem_replicate hp
        rw [parityPalette_apply]
        simp only [show Even 2 by decide, ↓reduceIte]
        exact hr
      parts_sum := by
        rw [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul]
        omega }, ∅, by simp⟩⟩
  · refine ⟨⟨{
      parts := Multiset.replicate n (1, 0)
      parts_pos := fun {p} hp ↦ by
        obtain rfl := Multiset.eq_of_mem_replicate hp
        decide
      parts_color := fun {p} hp ↦ by
        obtain rfl := Multiset.eq_of_mem_replicate hp
        rw [parityPalette_apply]
        simp only [show ¬ Even 1 by decide, ↓reduceIte]
        exact hs
      parts_sum := by
        rw [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, mul_one] }, ∅, by simp⟩⟩

/-- Explicit nontrivial witness in `OvercoloredPartition 2 3 4` containing both an even part
`(2, 1)` and an odd part `(1, 2)`, with `(2, 1)` overlined, plus distinctness from the
un-overlined partition. -/
theorem overcoloredPartition_two_three_four_witness :
    ∃ Q₁ Q₂ : OvercoloredPartition 2 3 4,
      Q₁ ≠ Q₂ ∧ (2, 1) ∈ Q₁.base.parts ∧ (1, 2) ∈ Q₁.base.parts ∧ (2, 1) ∈ Q₁.overlined := by
  let base4 : ParityColoredPartition 2 3 4 :=
    { parts := (2, 1) ::ₘ (1, 2) ::ₘ (1, 0) ::ₘ 0
      parts_pos := fun {p} hp ↦ by
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> decide
      parts_color := fun {p} hp ↦ by
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · simp [parityPalette_apply]
        · simp [parityPalette_apply]
        · simp [parityPalette_apply]
      parts_sum := by simp }
  let Q₁ : OvercoloredPartition 2 3 4 :=
    { base := base4
      overlined := {(2, 1)}
      overlined_subset := fun p hp ↦ by
        rw [Finset.mem_singleton] at hp
        subst hp
        simp [base4] }
  let Q₂ : OvercoloredPartition 2 3 4 :=
    { base := base4
      overlined := ∅
      overlined_subset := by simp }
  refine ⟨Q₁, Q₂, fun h ↦ ?_, by simp [Q₁, base4], by simp [Q₁, base4], by simp [Q₁]⟩
  have hmem : (2, 1) ∈ Q₂.overlined := h ▸ (by simp [Q₁] : (2, 1) ∈ Q₁.overlined)
  simp [Q₂] at hmem

/-- Joint parameter-domain non-vacuity checks for the main congruence families: all positivity
and side constraints (`1 ≤ r`, `1 ≤ s`, `1 ≤ n`, `j ≤ k`, prime `p ≥ 3`) are simultaneously
inhabited with nontrivial counts (`overcoloredCount 1 1 3 = 8`,
`overcoloredCount 1 1 6 ≡ 0 [ZMOD 4]`) and verified instances of the modulo-$2^k$, modulo-$3$,
and modulo-$p$ congruence families (`\eqref{e1.61}`, `\eqref{e1.68}`, `\eqref{e1.20}`,
`\eqref{e1.23}`, `\eqref{e1.24}`, `Paper_4.tex:184–260`). -/
theorem intended_domain_congruence_witnesses :
    (1 ≤ 1 ∧ 1 ≤ 1 ∧ 1 ≤ 3 ∧ overcoloredCount 1 1 3 = 8 ∧
      (overcoloredCount 1 1 6 : ℤ) ≡ 0 [ZMOD 4]) ∧
    ((overcoloredCount 1 (2 ^ 1) (2 * 0 + 1) : ℤ) ≡ 0 [ZMOD (2 ^ (1 + 1) : ℕ)] ∧
      (overcoloredCount (2 ^ (1 + 1) * 1 + 2 ^ 1) (2 ^ 1 * 1) (8 * 0 + 4) : ℤ) ≡
        0 [ZMOD (2 ^ (1 + 1) : ℕ)]) ∧
    ((overcoloredCount (3 * (1 - 0) + 3) (3 * 1 + 6) (3 * 0 + 1) : ℤ) ≡ 0 [ZMOD 3] ∧
      (overcoloredCount (3 * (1 - 0) + 5) (3 * 1 + 1) (3 * 0 + 2) : ℤ) ≡ 0 [ZMOD 3]) ∧
    ((overcoloredCount (5 * (1 - 0) + 4) (5 * 1 + 6) (5 * 0 + 2) : ℤ) ≡ 0 [ZMOD 5] ∧
      (overcoloredCount (5 * (1 - 0) + 4) (5 * 1 + 5) (5 * 0 + 1) : ℤ) ≡ 0 [ZMOD 5]) := by
  refine ⟨⟨le_rfl, le_rfl, by decide, overcoloredCount_one_one_three, ?_⟩,
    ⟨overcoloredCount_two_pow_odd_modEq 1 1 0,
      overcoloredCount_two_pow_eight_mul_add_four_modEq 1 1 1 0⟩,
    ⟨overcoloredCount_mod_three_one (k := 1) (j := 0) (n := 0) (Nat.zero_le 1),
      overcoloredCount_five_one_mod_three_two (k := 1) (j := 0) (n := 0) (Nat.zero_le 1)⟩,
    ⟨overcoloredCount_mod_five_two_witness (k := 1) (j := 0) (n := 0) (Nat.zero_le 1),
      overcoloredCount_mod_five_one_witness (k := 1) (j := 0) (n := 0) (Nat.zero_le 1)⟩⟩
  have h4 := (overcoloredCount_mod4 (r := 1) (s := 1) (n := 6) (by decide)).2.2
  refine h4 ?_ ?_
  · rintro ⟨k, hk⟩
    norm_num at hk
    have h1 : k ≤ 2 := by nlinarith
    have h2 : -2 ≤ k := by nlinarith
    have h3 : 0 ≤ (2 - k) * (2 + k) := mul_nonneg (by omega) (by omega)
    linarith
  · rintro ⟨k, hk⟩
    norm_num at hk
    have h1 : k ≤ 1 := by nlinarith
    have h2 : -1 ≤ k := by nlinarith
    have h3 : 0 ≤ (1 - k) * (1 + k) := mul_nonneg (by omega) (by omega)
    linarith

end NonVacuity

/-! ### 2. Discrepancy 1: Literal Theorems 1.4 (`\label{tmod8}`) and 1.2 (`\label{dasm8}`) -/

section Discrepancy1Mod8

/-- `sqAddTwoSqRepCount 3 = 1`, with unique positive witness `(1, 1)`. -/
theorem sqAddTwoSqRepCount_three : sqAddTwoSqRepCount 3 = 1 := by
  rw [sqAddTwoSqRepCount_def]
  have hset :
      ((Finset.Icc 1 3 ×ˢ Finset.Icc 1 3).filter (fun p ↦ p.1 ^ 2 + 2 * p.2 ^ 2 = 3)) =
        {(1, 1)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
      Prod.ext_iff]
    constructor
    · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hab⟩
      have hb1' : b = 1 := by nlinarith
      subst hb1'
      exact ⟨by nlinarith, rfl⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  rw [hset, Finset.card_singleton]

/-- `sqAddTwoSqRepCount 4 = 0`. -/
theorem sqAddTwoSqRepCount_four : sqAddTwoSqRepCount 4 = 0 := by
  rw [sqAddTwoSqRepCount_eq_zero_iff]
  rintro ⟨a, b, ha, hb, hab⟩
  have hb1 : b = 1 := by nlinarith
  subst hb1
  have ha1 : a = 1 := by nlinarith
  subst ha1
  norm_num at hab

/-- `sqAddTwoSqRepCount 9 = 1`, with unique positive witness `(1, 2)`. -/
theorem sqAddTwoSqRepCount_nine : sqAddTwoSqRepCount 9 = 1 := by
  rw [sqAddTwoSqRepCount_def]
  have hset :
      ((Finset.Icc 1 9 ×ˢ Finset.Icc 1 9).filter (fun p ↦ p.1 ^ 2 + 2 * p.2 ^ 2 = 9)) =
        {(1, 2)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
      Prod.ext_iff]
    constructor
    · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hab⟩
      have hb_le : b ≤ 2 := by nlinarith
      rcases (by omega : b = 1 ∨ b = 2) with rfl | rfl
      · have ha_le : a ≤ 2 := by nlinarith
        rcases (by omega : a = 1 ∨ a = 2) with rfl | rfl <;> norm_num at hab
      · exact ⟨by nlinarith, rfl⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  rw [hset, Finset.card_singleton]

/-- `sqAddTwoSqRepCount 18 = 1`, with unique positive witness `(4, 1)`. -/
theorem sqAddTwoSqRepCount_eighteen : sqAddTwoSqRepCount 18 = 1 := by
  rw [sqAddTwoSqRepCount_def]
  have hset :
      ((Finset.Icc 1 18 ×ˢ Finset.Icc 1 18).filter (fun p ↦ p.1 ^ 2 + 2 * p.2 ^ 2 = 18)) =
        {(4, 1)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
      Prod.ext_iff]
    constructor
    · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hab⟩
      have hb_le : b ≤ 2 := by nlinarith
      rcases (by omega : b = 1 ∨ b = 2) with rfl | rfl
      · exact ⟨by nlinarith, rfl⟩
      · have ha_le : a ≤ 3 := by nlinarith
        rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl <;> norm_num at hab
    · rintro ⟨rfl, rfl⟩
      norm_num
  rw [hset, Finset.card_singleton]

/-- `sqAddTwoSqRepCount 27 = 2`, with positive witnesses `(5, 1)` and `(3, 3)`. -/
theorem sqAddTwoSqRepCount_twentySeven : sqAddTwoSqRepCount 27 = 2 := by
  rw [sqAddTwoSqRepCount_def]
  have hset :
      ((Finset.Icc 1 27 ×ˢ Finset.Icc 1 27).filter (fun p ↦ p.1 ^ 2 + 2 * p.2 ^ 2 = 27)) =
        {(5, 1), (3, 3)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton, Prod.ext_iff]
    constructor
    · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hab⟩
      have hb_le : b ≤ 3 := by nlinarith
      rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl
      · have ha5 : a = 5 := by nlinarith
        exact Or.inl ⟨ha5, rfl⟩
      · rcases le_or_gt a 4 with hle | hgt <;> nlinarith
      · have ha3 : a = 3 := by nlinarith
        exact Or.inr ⟨ha3, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  rw [hset, Finset.card_pair (by decide)]

/-- `sqAddTwoSqRepCount 36 = 1`, with unique positive witness `(2, 4)`. -/
theorem sqAddTwoSqRepCount_thirtySix : sqAddTwoSqRepCount 36 = 1 := by
  rw [sqAddTwoSqRepCount_def]
  have hset :
      ((Finset.Icc 1 36 ×ˢ Finset.Icc 1 36).filter (fun p ↦ p.1 ^ 2 + 2 * p.2 ^ 2 = 36)) =
        {(2, 4)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
      Prod.ext_iff]
    constructor
    · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hab⟩
      have hb_le : b ≤ 4 := by nlinarith
      rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl
      · rcases le_or_gt a 5 with hle | hgt <;> nlinarith
      · rcases le_or_gt a 5 with hle | hgt <;> nlinarith
      · rcases le_or_gt a 4 with hle | hgt <;> nlinarith
      · exact ⟨by nlinarith, rfl⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  rw [hset, Finset.card_singleton]

/-- `sqAddTwoSqRepCount 72 = 1`, with unique positive witness `(8, 2)`. -/
theorem sqAddTwoSqRepCount_seventyTwo : sqAddTwoSqRepCount 72 = 1 := by
  rw [sqAddTwoSqRepCount_def]
  have hset :
      ((Finset.Icc 1 72 ×ˢ Finset.Icc 1 72).filter (fun p ↦ p.1 ^ 2 + 2 * p.2 ^ 2 = 72)) =
        {(8, 2)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
      Prod.ext_iff]
    constructor
    · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hab⟩
      have hb_le : b ≤ 5 := by nlinarith
      rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) with
        rfl | rfl | rfl | rfl | rfl
      · rcases le_or_gt a 8 with hle | hgt <;> nlinarith
      · exact ⟨by nlinarith, rfl⟩
      · rcases le_or_gt a 7 with hle | hgt <;> nlinarith
      · rcases le_or_gt a 6 with hle | hgt <;> nlinarith
      · rcases le_or_gt a 4 with hle | hgt <;> nlinarith
    · rintro ⟨rfl, rfl⟩
      norm_num
  rw [hset, Finset.card_singleton]

private lemma not_sq_twentySeven : ¬ ∃ k : ℤ, (27 : ℤ) = k ^ 2 := by
  rintro ⟨k, hk⟩
  have h1 : k ≤ 5 := by nlinarith
  have h2 : -5 ≤ k := by nlinarith
  have h3 : 0 ≤ (5 - k) * (5 + k) := mul_nonneg (by omega) (by omega)
  linarith

private lemma three_not_first_four :
    (¬ ∃ k : ℕ, 1 ≤ k ∧ 3 = (2 * k - 1) ^ 2) ∧
    (¬ ∃ k : ℕ, 1 ≤ k ∧ 3 = (2 * k) ^ 2) ∧
    (¬ ∃ k : ℕ, 1 ≤ k ∧ 3 = 2 * (2 * k - 1) ^ 2) ∧
    (¬ ∃ k : ℕ, 1 ≤ k ∧ 3 = 2 * (2 * k) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨k, _, hk⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
    · norm_num at hk
    · norm_num at hk
    · have hge : 3 ≤ 2 * k - 1 := by omega
      nlinarith
  · rintro ⟨k, _, hk⟩
    have hk' : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · rintro ⟨k, _, hk⟩
    omega
  · rintro ⟨k, _, hk⟩
    omega

private lemma twentySeven_not_first_four :
    (¬ ∃ k : ℕ, 1 ≤ k ∧ 27 = (2 * k - 1) ^ 2) ∧
    (¬ ∃ k : ℕ, 1 ≤ k ∧ 27 = (2 * k) ^ 2) ∧
    (¬ ∃ k : ℕ, 1 ≤ k ∧ 27 = 2 * (2 * k - 1) ^ 2) ∧
    (¬ ∃ k : ℕ, 1 ≤ k ∧ 27 = 2 * (2 * k) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨k, _, hk⟩
    exact not_sq_twentySeven ⟨((2 * k - 1 : ℕ) : ℤ), by exact_mod_cast hk⟩
  · rintro ⟨k, _, hk⟩
    have hk' : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · rintro ⟨k, _, hk⟩
    omega
  · rintro ⟨k, _, hk⟩
    omega

/-- Exact residue modulo `8`: `overcoloredCount 1 2 3 ≡ 0 [ZMOD 8]`. -/
theorem overcoloredCount_one_two_three_mod8 : (overcoloredCount 1 2 3 : ℤ) ≡ 0 [ZMOD 8] := by
  classical
  have h := overcoloredCount_mod8 (r := 1) (s := 2) (n := 3) (by decide)
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  have h1 : ¬ ∃ k : ℤ, (3 : ℤ) = k ^ 2 := by
    rintro ⟨k, hk⟩
    have ha : k ≤ 1 := by nlinarith
    have hb : -1 ≤ k := by nlinarith
    have hc : 0 ≤ (1 - k) * (1 + k) := mul_nonneg (by omega) (by omega)
    linarith
  have h2 : ¬ ∃ k : ℤ, (3 : ℤ) = 2 * (2 * k) ^ 2 := by rintro ⟨k, hk⟩; omega
  have h3 : ¬ ∃ k : ℤ, (3 : ℤ) = 2 * (2 * k - 1) ^ 2 := by rintro ⟨k, hk⟩; omega
  have h4 : ¬ ∃ k : ℤ, (3 : ℤ) = 4 * k ^ 2 := by rintro ⟨k, hk⟩; omega
  rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc h2,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc h3,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc h4,
    sqAddTwoSqRepCount_three] at h
  exact h.trans (by decide)

/-- Exact residue modulo `8`: `overcoloredCount 1 1 4 ≡ 6 [ZMOD 8]`. -/
theorem overcoloredCount_one_one_four_mod8 : (overcoloredCount 1 1 4 : ℤ) ≡ 6 [ZMOD 8] := by
  classical
  have h := overcoloredCount_mod8 (r := 1) (s := 1) (n := 4) (by decide)
  simp only [Nat.cast_ofNat] at h
  have h1 : ∃ k : ℤ, (4 : ℤ) = k ^ 2 := ⟨2, by norm_num⟩
  have h2 : ¬ ∃ k : ℤ, (4 : ℤ) = 2 * (2 * k) ^ 2 := by
    rintro ⟨k, hk⟩
    have hk' : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  have h3 : ¬ ∃ k : ℤ, (4 : ℤ) = 2 * (2 * k - 1) ^ 2 := by
    rintro ⟨k, hk⟩
    have ha : (2 * k - 1) ^ 2 = 2 := by linarith
    have hb : 2 * k - 1 ≤ 1 := by nlinarith
    have hc : -1 ≤ 2 * k - 1 := by nlinarith
    have hd : 0 ≤ (1 - (2 * k - 1)) * (1 + (2 * k - 1)) := mul_nonneg (by omega) (by omega)
    linarith
  have h4 : ∃ k : ℤ, (4 : ℤ) = 4 * k ^ 2 := ⟨1, by norm_num⟩
  rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc h2,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc h3,
    ite_eq_left_iff.mpr fun hc ↦ absurd h4 hc,
    sqAddTwoSqRepCount_four] at h
  exact h.trans (by decide)

/-- Exact residue modulo `8`: `overcoloredCount 2 1 9 ≡ 6 [ZMOD 8]`. -/
theorem overcoloredCount_two_one_nine_mod8 : (overcoloredCount 2 1 9 : ℤ) ≡ 6 [ZMOD 8] := by
  classical
  have h := overcoloredCount_mod8 (r := 2) (s := 1) (n := 9) (by decide)
  simp only [Nat.cast_ofNat] at h
  have h1 : ∃ k : ℤ, (9 : ℤ) = k ^ 2 := ⟨3, by norm_num⟩
  have h2 : ¬ ∃ k : ℤ, (9 : ℤ) = 2 * (2 * k) ^ 2 := by rintro ⟨k, hk⟩; omega
  have h3 : ¬ ∃ k : ℤ, (9 : ℤ) = 2 * (2 * k - 1) ^ 2 := by rintro ⟨k, hk⟩; omega
  have h4 : ¬ ∃ k : ℤ, (9 : ℤ) = 4 * k ^ 2 := by rintro ⟨k, hk⟩; omega
  rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc h2,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc h3,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc h4,
    sqAddTwoSqRepCount_nine] at h
  exact h.trans (by decide)

/-- Exact residue modulo `8`: `overcoloredCount 2 1 18 ≡ 2 [ZMOD 8]`. -/
theorem overcoloredCount_two_one_eighteen_mod8 :
    (overcoloredCount 2 1 18 : ℤ) ≡ 2 [ZMOD 8] := by
  classical
  have h := overcoloredCount_mod8 (r := 2) (s := 1) (n := 18) (by decide)
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  have h1 : ¬ ∃ k : ℤ, (18 : ℤ) = k ^ 2 := by
    rintro ⟨k, hk⟩
    have ha : k ≤ 4 := by nlinarith
    have hb : -4 ≤ k := by nlinarith
    have hc : 0 ≤ (4 - k) * (4 + k) := mul_nonneg (by omega) (by omega)
    linarith
  have h2 : ¬ ∃ k : ℤ, (18 : ℤ) = 2 * (2 * k) ^ 2 := by
    rintro ⟨k, hk⟩
    have hk' : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  have h3 : ∃ k : ℤ, (18 : ℤ) = 2 * (2 * k - 1) ^ 2 := ⟨2, by norm_num⟩
  have h4 : ¬ ∃ k : ℤ, (18 : ℤ) = 4 * k ^ 2 := by rintro ⟨k, hk⟩; omega
  rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc h2,
    ite_eq_left_iff.mpr fun hc ↦ absurd h3 hc,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc h4,
    sqAddTwoSqRepCount_eighteen] at h
  exact h.trans (by decide)

/-- Exact residue modulo `8`: `overcoloredCount 2 1 27 ≡ 0 [ZMOD 8]`. -/
theorem overcoloredCount_two_one_twentySeven_mod8 :
    (overcoloredCount 2 1 27 : ℤ) ≡ 0 [ZMOD 8] := by
  classical
  have h := overcoloredCount_mod8 (r := 2) (s := 1) (n := 27) (by decide)
  simp only [Nat.cast_ofNat] at h
  have h2 : ¬ ∃ k : ℤ, (27 : ℤ) = 2 * (2 * k) ^ 2 := by rintro ⟨k, hk⟩; omega
  have h3 : ¬ ∃ k : ℤ, (27 : ℤ) = 2 * (2 * k - 1) ^ 2 := by rintro ⟨k, hk⟩; omega
  have h4 : ¬ ∃ k : ℤ, (27 : ℤ) = 4 * k ^ 2 := by rintro ⟨k, hk⟩; omega
  rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc not_sq_twentySeven,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc h2,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc h3,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc h4,
    sqAddTwoSqRepCount_twentySeven] at h
  exact h.trans (by decide)

/-- Exact residue modulo `8`: `overcoloredCount 2 1 36 ≡ 6 [ZMOD 8]`. -/
theorem overcoloredCount_two_one_thirtySix_mod8 :
    (overcoloredCount 2 1 36 : ℤ) ≡ 6 [ZMOD 8] := by
  classical
  have h := overcoloredCount_mod8 (r := 2) (s := 1) (n := 36) (by decide)
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  have h1 : ∃ k : ℤ, (36 : ℤ) = k ^ 2 := ⟨6, by norm_num⟩
  have h2 : ¬ ∃ k : ℤ, (36 : ℤ) = 2 * (2 * k) ^ 2 := by
    rintro ⟨k, hk⟩
    have hk' : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  have h3 : ¬ ∃ k : ℤ, (36 : ℤ) = 2 * (2 * k - 1) ^ 2 := by
    rintro ⟨k, hk⟩
    have hk' : (2 * k - 1) ^ 2 = 4 * k ^ 2 - 4 * k + 1 := by ring
    omega
  have h4 : ∃ k : ℤ, (36 : ℤ) = 4 * k ^ 2 := ⟨3, by norm_num⟩
  rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc h2,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc h3,
    ite_eq_left_iff.mpr fun hc ↦ absurd h4 hc,
    sqAddTwoSqRepCount_thirtySix] at h
  exact h.trans (by decide)

/-- Exact residue modulo `8`: `overcoloredCount 2 1 72 ≡ 6 [ZMOD 8]`. -/
theorem overcoloredCount_two_one_seventyTwo_mod8 :
    (overcoloredCount 2 1 72 : ℤ) ≡ 6 [ZMOD 8] := by
  classical
  have h := overcoloredCount_mod8 (r := 2) (s := 1) (n := 72) (by decide)
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  have h1 : ¬ ∃ k : ℤ, (72 : ℤ) = k ^ 2 := by
    rintro ⟨k, hk⟩
    have ha : k ≤ 8 := by nlinarith
    have hb : -8 ≤ k := by nlinarith
    have hc : 0 ≤ (8 - k) * (8 + k) := mul_nonneg (by omega) (by omega)
    linarith
  have h2 : ∃ k : ℤ, (72 : ℤ) = 2 * (2 * k) ^ 2 := ⟨3, by norm_num⟩
  have h3 : ¬ ∃ k : ℤ, (72 : ℤ) = 2 * (2 * k - 1) ^ 2 := by
    rintro ⟨k, hk⟩
    have hk' : 2 * (2 * k - 1) ^ 2 = 8 * k ^ 2 - 8 * k + 2 := by ring
    omega
  have h4 : ¬ ∃ k : ℤ, (72 : ℤ) = 4 * k ^ 2 := by
    rintro ⟨k, hk⟩
    have h18 : k ^ 2 = 18 := by omega
    have ha : k ≤ 4 := by nlinarith
    have hb : -4 ≤ k := by nlinarith
    have hc : 0 ≤ (4 - k) * (4 + k) := mul_nonneg (by omega) (by omega)
    linarith
  rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1,
    ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc h3,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc h4,
    sqAddTwoSqRepCount_seventyTwo] at h
  exact h.trans (by decide)

/-- Disproof of the literal `v3` piecewise `if ... else if ... else` modulo-$8$ congruence for
`overcoloredCount r s n` (`\label{tmod8}`, `Paper_4.tex:195–208`), retaining `1 ≤ r`, `1 ≤ s`,
`1 ≤ n`, and `1 ≤ k`, `1 ≤ l` (falsified at `(1, 2, 3)` where the first four branches fail and
`sqAddTwoSqRepCount 3 = 1`). -/
theorem tmod8_piecewise_false :
    ¬ (∀ r s n : ℕ, 1 ≤ r → 1 ≤ s → 1 ≤ n →
      ∀ [Decidable (∃ k : ℕ, 1 ≤ k ∧ n = (2 * k - 1) ^ 2)]
        [Decidable (∃ k : ℕ, 1 ≤ k ∧ n = (2 * k) ^ 2)]
        [Decidable (∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k - 1) ^ 2)]
        [Decidable (∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k) ^ 2)]
        [Decidable (∃ k l : ℕ, 1 ≤ k ∧ 1 ≤ l ∧ n = k ^ 2 + 2 * l ^ 2)],
      (overcoloredCount r s n : ℤ) ≡
        (if ∃ k : ℕ, 1 ≤ k ∧ n = (2 * k - 1) ^ 2 then 2 * (s : ℤ)
         else if ∃ k : ℕ, 1 ≤ k ∧ n = (2 * k) ^ 2 then
           2 * ((s : ℤ) + ((r : ℤ) + s) * ((r : ℤ) + s + 1))
         else if ∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k - 1) ^ 2 then 2 * ((r : ℤ) + s ^ 2)
         else if ∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k) ^ 2 then
           2 * (3 * (r : ℤ) + s ^ 2 + 2 * s)
         else if ∃ k l : ℕ, 1 ≤ k ∧ 1 ≤ l ∧ n = k ^ 2 + 2 * l ^ 2 then 4 * ((r : ℤ) + s)
         else 0) [ZMOD 8]) := by
  classical
  intro h
  have h123 := h 1 2 3 le_rfl (by decide) (by decide)
  simp only [Nat.cast_one, Nat.cast_ofNat] at h123
  obtain ⟨hc1, hc2, hc3, hc4⟩ := three_not_first_four
  have hc5 : ∃ k l : ℕ, 1 ≤ k ∧ 1 ≤ l ∧ 3 = k ^ 2 + 2 * l ^ 2 :=
    ⟨1, 1, le_rfl, le_rfl, by norm_num⟩
  rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hc1,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc hc2,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc hc3,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc hc4,
    ite_eq_left_iff.mpr fun hc ↦ absurd hc5 hc] at h123
  have hfalse : (0 : ℤ) ≡ 4 [ZMOD 8] :=
    overcoloredCount_one_two_three_mod8.symm.trans (h123.trans (by decide))
  exact (by decide : ¬ ((0 : ℤ) ≡ 4 [ZMOD 8])) hfalse

/-- Disproof of the individual modulo-$8$ branch implications for `overcoloredCount r s n` in
`v3` (`\label{tmod8}`, `Paper_4.tex:195–208`), retaining `1 ≤ r`, `1 ≤ s`, `1 ≤ n`, and `1 ≤ k`,
`1 ≤ l`: `(2k-1)^2` fails at `(2, 1, 9)`, `(2k)^2` fails at `(2, 1, 36)`, `2(2k-1)^2` fails at
`(2, 1, 18)`, and `k^2 + 2l^2` (even when the first four conditions fail) fails both by
multiplicity for `s = 1` at `(2, 1, 27)` and by the missing `s` factor under unique
representation (`sqAddTwoSqRepCount 3 = 1`) at `(1, 2, 3)`. -/
theorem tmod8_branches_false :
    (¬ ∀ r s n : ℕ, 1 ≤ r → 1 ≤ s → 1 ≤ n →
      (∃ k : ℕ, 1 ≤ k ∧ n = (2 * k - 1) ^ 2) →
      (overcoloredCount r s n : ℤ) ≡ 2 * (s : ℤ) [ZMOD 8]) ∧
    (¬ ∀ r s n : ℕ, 1 ≤ r → 1 ≤ s → 1 ≤ n →
      (∃ k : ℕ, 1 ≤ k ∧ n = (2 * k) ^ 2) →
      (overcoloredCount r s n : ℤ) ≡
        2 * ((s : ℤ) + ((r : ℤ) + s) * ((r : ℤ) + s + 1)) [ZMOD 8]) ∧
    (¬ ∀ r s n : ℕ, 1 ≤ r → 1 ≤ s → 1 ≤ n →
      (∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k - 1) ^ 2) →
      (overcoloredCount r s n : ℤ) ≡ 2 * ((r : ℤ) + s ^ 2) [ZMOD 8]) ∧
    (¬ ∀ r s n : ℕ, 1 ≤ r → 1 ≤ s → 1 ≤ n →
      (¬ ∃ k : ℕ, 1 ≤ k ∧ n = (2 * k - 1) ^ 2) →
      (¬ ∃ k : ℕ, 1 ≤ k ∧ n = (2 * k) ^ 2) →
      (¬ ∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k - 1) ^ 2) →
      (¬ ∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k) ^ 2) →
      (∃ k l : ℕ, 1 ≤ k ∧ 1 ≤ l ∧ n = k ^ 2 + 2 * l ^ 2) →
      (overcoloredCount r s n : ℤ) ≡ 4 * ((r : ℤ) + s) [ZMOD 8]) ∧
    (¬ ∀ r n : ℕ, 1 ≤ r → 1 ≤ n →
      (¬ ∃ k : ℕ, 1 ≤ k ∧ n = (2 * k - 1) ^ 2) →
      (¬ ∃ k : ℕ, 1 ≤ k ∧ n = (2 * k) ^ 2) →
      (¬ ∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k - 1) ^ 2) →
      (¬ ∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k) ^ 2) →
      (∃ k l : ℕ, 1 ≤ k ∧ 1 ≤ l ∧ n = k ^ 2 + 2 * l ^ 2) →
      (overcoloredCount r 1 n : ℤ) ≡ 4 * ((r : ℤ) + 1) [ZMOD 8]) ∧
    (¬ ∀ r s n : ℕ, 1 ≤ r → 1 ≤ s → 1 ≤ n →
      (¬ ∃ k : ℕ, 1 ≤ k ∧ n = (2 * k - 1) ^ 2) →
      (¬ ∃ k : ℕ, 1 ≤ k ∧ n = (2 * k) ^ 2) →
      (¬ ∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k - 1) ^ 2) →
      (¬ ∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k) ^ 2) →
      sqAddTwoSqRepCount n = 1 →
      (∃ k l : ℕ, 1 ≤ k ∧ 1 ≤ l ∧ n = k ^ 2 + 2 * l ^ 2) →
      (overcoloredCount r s n : ℤ) ≡ 4 * ((r : ℤ) + s) [ZMOD 8]) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h 2 1 9 (by decide) le_rfl (by decide) ⟨2, by decide, by norm_num⟩
    exact (by decide : ¬ ((6 : ℤ) ≡ 2 [ZMOD 8]))
      (overcoloredCount_two_one_nine_mod8.symm.trans (h1.trans (by decide)))
  · have h1 := h 2 1 36 (by decide) le_rfl (by decide) ⟨3, by decide, by norm_num⟩
    exact (by decide : ¬ ((6 : ℤ) ≡ 2 [ZMOD 8]))
      (overcoloredCount_two_one_thirtySix_mod8.symm.trans (h1.trans (by decide)))
  · have h1 := h 2 1 18 (by decide) le_rfl (by decide) ⟨2, by decide, by norm_num⟩
    exact (by decide : ¬ ((2 : ℤ) ≡ 6 [ZMOD 8]))
      (overcoloredCount_two_one_eighteen_mod8.symm.trans (h1.trans (by decide)))
  · obtain ⟨hc1, hc2, hc3, hc4⟩ := three_not_first_four
    have h1 := h 1 2 3 le_rfl (by decide) (by decide) hc1 hc2 hc3 hc4
      ⟨1, 1, le_rfl, le_rfl, by norm_num⟩
    exact (by decide : ¬ ((0 : ℤ) ≡ 4 [ZMOD 8]))
      (overcoloredCount_one_two_three_mod8.symm.trans (h1.trans (by decide)))
  · obtain ⟨hc1, hc2, hc3, hc4⟩ := twentySeven_not_first_four
    have h1 := h 2 27 (by decide) (by decide) hc1 hc2 hc3 hc4 ⟨5, 1, by decide, le_rfl, by norm_num⟩
    exact (by decide : ¬ ((0 : ℤ) ≡ 4 [ZMOD 8]))
      (overcoloredCount_two_one_twentySeven_mod8.symm.trans (h1.trans (by decide)))
  · obtain ⟨hc1, hc2, hc3, hc4⟩ := three_not_first_four
    have h1 := h 1 2 3 le_rfl (by decide) (by decide) hc1 hc2 hc3 hc4
      sqAddTwoSqRepCount_three ⟨1, 1, le_rfl, le_rfl, by norm_num⟩
    exact (by decide : ¬ ((0 : ℤ) ≡ 4 [ZMOD 8]))
      (overcoloredCount_one_two_three_mod8.symm.trans (h1.trans (by decide)))

/-- Disproof of the `2(2k)^2` modulo-$8$ branch implication for `overcoloredCount r s n` in
`v3` (`\label{tmod8}`, `Paper_4.tex:203`), retaining `1 ≤ r`, `1 ≤ s`, `1 ≤ n`, and `1 ≤ k`,
falsified at `(2, 1, 72)` where `72 = 2(2·3)^2 = 8^2 + 2·2^2`
(`sqAddTwoSqRepCount 72 = 1`). -/
theorem tmod8_two_mul_even_sq_branch_false :
    ¬ (∀ r s n : ℕ, 1 ≤ r → 1 ≤ s → 1 ≤ n →
      (∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k) ^ 2) →
      (overcoloredCount r s n : ℤ) ≡ 2 * (3 * (r : ℤ) + s ^ 2 + 2 * s) [ZMOD 8]) := by
  intro h
  have h1 := h 2 1 72 (by decide) le_rfl (by decide) ⟨3, by decide, by norm_num⟩
  exact (by decide : ¬ ((6 : ℤ) ≡ 2 [ZMOD 8]))
    (overcoloredCount_two_one_seventyTwo_mod8.symm.trans (h1.trans (by decide)))

/-- Disproof of the literal piecewise `if ... else if ... else` modulo-$8$ congruence
(`\label{dasm8}`, `Paper_4.tex:156–169`) for `evenOvercoloredCount r n`, retaining `1 ≤ r` and
`1 ≤ n` (falsified at `(1, 4)`). -/
theorem dasm8_piecewise_false :
    ¬ (∀ r n : ℕ, 1 ≤ r → 1 ≤ n →
      ∀ [Decidable (∃ k : ℤ, (n : ℤ) = k ^ 2)]
        [Decidable (∃ k : ℤ, (n : ℤ) = 2 * (2 * k) ^ 2)]
        [Decidable (∃ k : ℤ, (n : ℤ) = 2 * (2 * k - 1) ^ 2)]
        [Decidable (∃ k : ℤ, (n : ℤ) = 4 * k ^ 2)]
        [Decidable (∃ k l : ℤ, (n : ℤ) = k ^ 2 + 2 * l ^ 2)],
      (evenOvercoloredCount r n : ℤ) ≡
        (if ∃ k : ℤ, (n : ℤ) = k ^ 2 then (2 : ℤ)
         else if ∃ k : ℤ, (n : ℤ) = 2 * (2 * k) ^ 2 then 6 * ((r : ℤ) + 1)
         else if ∃ k : ℤ, (n : ℤ) = 2 * (2 * k - 1) ^ 2 then 2 * ((r : ℤ) + 1)
         else if ∃ k : ℤ, (n : ℤ) = 4 * k ^ 2 then 2 * ((r : ℤ) + 1) * ((r : ℤ) + 2)
         else if ∃ k l : ℤ, (n : ℤ) = k ^ 2 + 2 * l ^ 2 then 4 * ((r : ℤ) + 1)
         else 0) [ZMOD 8]) := by
  classical
  intro h
  have h14 := h 1 4 le_rfl (by decide)
  rw [evenOvercoloredCount_apply] at h14
  simp only [Nat.cast_ofNat] at h14
  have hsq : ∃ k : ℤ, (4 : ℤ) = k ^ 2 := ⟨2, by norm_num⟩
  rw [ite_eq_left_iff.mpr fun hc ↦ absurd hsq hc] at h14
  exact (by decide : ¬ ((6 : ℤ) ≡ 2 [ZMOD 8]))
    (overcoloredCount_one_one_four_mod8.symm.trans h14)

/-- Disproof of the individual overlapping modulo-$8$ branch implications (`\label{dasm8}`,
`Paper_4.tex:156–169`) for `evenOvercoloredCount r n`, retaining `1 ≤ r` and `1 ≤ n`, via
`(1, 4)`, `(2, 9)`, and `(2, 27)`. -/
theorem dasm8_branches_false :
    (¬ ∀ r n : ℕ, 1 ≤ r → 1 ≤ n → (∃ k : ℤ, (n : ℤ) = k ^ 2) →
      (evenOvercoloredCount r n : ℤ) ≡ 2 [ZMOD 8]) ∧
    (¬ ∀ r n : ℕ, 1 ≤ r → 1 ≤ n → (∃ k : ℤ, (n : ℤ) = 4 * k ^ 2) →
      (evenOvercoloredCount r n : ℤ) ≡ 2 * ((r : ℤ) + 1) * ((r : ℤ) + 2) [ZMOD 8]) ∧
    (¬ ∀ r n : ℕ, 1 ≤ r → 1 ≤ n → (∃ k l : ℤ, (n : ℤ) = k ^ 2 + 2 * l ^ 2) →
      (evenOvercoloredCount r n : ℤ) ≡ 4 * ((r : ℤ) + 1) [ZMOD 8]) ∧
    (¬ ∀ r n : ℕ, 1 ≤ r → 1 ≤ n →
      (∃ k l : ℕ, 1 ≤ k ∧ 1 ≤ l ∧ n = k ^ 2 + 2 * l ^ 2) →
      (evenOvercoloredCount r n : ℤ) ≡ 4 * ((r : ℤ) + 1) [ZMOD 8]) ∧
    (¬ ∀ r n : ℕ, 1 ≤ r → 1 ≤ n →
      (¬ ∃ k : ℤ, (n : ℤ) = k ^ 2) →
      (¬ ∃ k : ℤ, (n : ℤ) = 2 * (2 * k) ^ 2) →
      (¬ ∃ k : ℤ, (n : ℤ) = 2 * (2 * k - 1) ^ 2) →
      (¬ ∃ k : ℤ, (n : ℤ) = 4 * k ^ 2) →
      (∃ k l : ℕ, 1 ≤ k ∧ 1 ≤ l ∧ n = k ^ 2 + 2 * l ^ 2) →
      (evenOvercoloredCount r n : ℤ) ≡ 4 * ((r : ℤ) + 1) [ZMOD 8]) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h 1 4 le_rfl (by decide) ⟨2, by norm_num⟩
    rw [evenOvercoloredCount_apply] at h1
    exact (by decide : ¬ ((6 : ℤ) ≡ 2 [ZMOD 8]))
      (overcoloredCount_one_one_four_mod8.symm.trans h1)
  · have h1 := h 1 4 le_rfl (by decide) ⟨1, by norm_num⟩
    rw [evenOvercoloredCount_apply] at h1
    exact (by decide : ¬ ((6 : ℤ) ≡ 4 [ZMOD 8]))
      (overcoloredCount_one_one_four_mod8.symm.trans (h1.trans (by decide)))
  · have h1 := h 2 9 (by decide) (by decide) ⟨1, 2, by norm_num⟩
    rw [evenOvercoloredCount_apply] at h1
    exact (by decide : ¬ ((6 : ℤ) ≡ 4 [ZMOD 8]))
      (overcoloredCount_two_one_nine_mod8.symm.trans (h1.trans (by decide)))
  · have h1 := h 2 9 (by decide) (by decide) ⟨1, 2, le_rfl, by decide, by norm_num⟩
    rw [evenOvercoloredCount_apply] at h1
    exact (by decide : ¬ ((6 : ℤ) ≡ 4 [ZMOD 8]))
      (overcoloredCount_two_one_nine_mod8.symm.trans (h1.trans (by decide)))
  · have h1 := h 2 27 (by decide) (by decide) not_sq_twentySeven
      (by rintro ⟨k, hk⟩; omega) (by rintro ⟨k, hk⟩; omega) (by rintro ⟨k, hk⟩; omega)
      ⟨5, 1, by decide, le_rfl, by norm_num⟩
    rw [evenOvercoloredCount_apply] at h1
    exact (by decide : ¬ ((0 : ℤ) ≡ 4 [ZMOD 8]))
      (overcoloredCount_two_one_twentySeven_mod8.symm.trans (h1.trans (by decide)))

end Discrepancy1Mod8

/-! ### 3. Discrepancy 2: Literal Lemma 2.2 (`\label{lmodp}`) -/

section Discrepancy2Lemma22

private lemma coeff_pentagonalSeries_zero (R : Type*) [CommRing R] :
    coeff 0 (pentagonalSeries R) = 1 := by
  have hp0 : pentagonal 0 = 0 := by have := two_mul_natCast_pentagonal 0; omega
  rw [← hp0, coeff_pentagonalSeries_pentagonal]
  simp

private lemma coeff_pentagonalSeries_one (R : Type*) [CommRing R] :
    coeff 1 (pentagonalSeries R) = -1 := by
  have hp1 : pentagonal 1 = 1 := by have := two_mul_natCast_pentagonal 1; omega
  rw [← hp1, coeff_pentagonalSeries_pentagonal]
  simp

private lemma coeff_pentagonalSeries_three (R : Type*) [CommRing R] :
    coeff 3 (pentagonalSeries R) = 0 := by
  refine coeff_pentagonalSeries_eq_zero R ?_
  rintro ⟨k, hk⟩
  have h2 : k * (3 * k - 1) = 6 := by
    rw [← two_mul_natCast_pentagonal k, hk]
    norm_num
  have hle : -(2 : ℤ) ≤ k ∧ k ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  rcases (by omega : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2) with
    rfl | rfl | rfl | rfl | rfl <;> norm_num at h2

private lemma coeff_eulerPow_eq_zero_of_not_dvd (R : Type*) [CommRing R] {m d : ℕ} (hm : m ≠ 0)
    (z : ℤ) (hd : ¬ m ∣ d) :
    coeff d (eulerPow R m hm z) = 0 := by
  rw [← eulerPow_congr_index (mul_ne_zero hm one_ne_zero) hm (mul_one m),
    ← expand_eulerPow R m hm 1 one_ne_zero z]
  exact coeff_expand_of_not_dvd m hm _ hd

private lemma coeff_three_eulerPow_one_three_zmod2 :
    coeff 3 (eulerPow (ZMod 2) 1 one_ne_zero 3) = 1 := by
  have hmul : eulerPow (ZMod 2) 1 one_ne_zero 3 =
      pentagonalSeries (ZMod 2) * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) := by
    rw [show (3 : ℤ) = 1 + 1 * ((2 : ℕ) : ℤ) by norm_num, eulerPow_add, eulerPow_one,
      eulerSeries_one, eulerPow_mul_prime_zmod Nat.prime_two one_ne_zero 1, eulerPow_one,
      eulerSeries_one]
  rw [hmul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ coeff a (pentagonalSeries (ZMod 2)) *
      coeff b (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)))) 3]
  have hsum : (∑ i ∈ Finset.range 4,
      coeff i (pentagonalSeries (ZMod 2)) *
        coeff (3 - i) (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)))) =
      coeff 1 (pentagonalSeries (ZMod 2)) * coeff 1 (pentagonalSeries (ZMod 2)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h0 : coeff (3 - 0) (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2))) = 0 :=
      coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by decide)
    have h1 : coeff (3 - 1) (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2))) =
        coeff 1 (pentagonalSeries (ZMod 2)) := by
      simpa using coeff_expand_mul 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) 1
    have h2 : coeff (3 - 2) (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2))) = 0 :=
      coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by decide)
    have h3 : coeff 3 (pentagonalSeries (ZMod 2)) = 0 := coeff_pentagonalSeries_three (ZMod 2)
    rw [h0, h1, h2, h3, mul_zero, zero_add, mul_zero, add_zero, zero_mul, add_zero]
  rw [hsum, coeff_pentagonalSeries_one (ZMod 2)]
  decide

private lemma coeff_one_eulerPow_one_three_zmod2 :
    coeff 1 (eulerPow (ZMod 2) 1 one_ne_zero 3) = 1 := by
  have hmul : eulerPow (ZMod 2) 1 one_ne_zero 3 =
      pentagonalSeries (ZMod 2) * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) := by
    rw [show (3 : ℤ) = 1 + 1 * ((2 : ℕ) : ℤ) by norm_num, eulerPow_add, eulerPow_one,
      eulerSeries_one, eulerPow_mul_prime_zmod Nat.prime_two one_ne_zero 1, eulerPow_one,
      eulerSeries_one]
  rw [hmul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ coeff a (pentagonalSeries (ZMod 2)) *
      coeff b (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)))) 1]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h1 : coeff (1 - 0) (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2))) = 0 :=
    coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by decide)
  have h0 : coeff (1 - 1) (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2))) = 1 := by
    rw [Nat.sub_self, coeff_zero_eq_constantCoeff_apply, constantCoeff_expand,
      ← coeff_zero_eq_constantCoeff_apply, coeff_pentagonalSeries_zero]
  rw [h1, h0, mul_zero, zero_add, mul_one, coeff_pentagonalSeries_one (ZMod 2)]
  decide

/-- Disproof of the pointwise Euler-product congruence transfer (`\label{lmodp}`,
`Paper_4.tex:290–297`), even when product lengths match (`j = k = l = m = 1`) and all
parameters `α_i, β_i, γ_i, δ_i, a_i, b_i, λ` are positive (`≥ 1`), witnessed by `p = 2`,
`lam = 1`, `C = 1`, `n = 1`, `A = f_1 / f_6`, and `B = f_1^3 / f_6^3`. -/
theorem lmodp_pointwise_false :
    ¬ (∀ p lam j k C n : ℕ, p.Prime → 1 ≤ lam → 1 ≤ j → 1 ≤ k → 1 ≤ C → C ≤ p ^ lam - 1 →
      ∀ (α : Fin j → ℕ) (hα : ∀ i, 1 ≤ α i) (γ a : Fin j → ℤ),
        (∀ i, 1 ≤ γ i) → (∀ i, 1 ≤ a i) →
      ∀ (β : Fin k → ℕ) (hβ : ∀ i, 1 ≤ β i) (δ b : Fin k → ℤ),
        (∀ i, 1 ≤ δ i) → (∀ i, 1 ≤ b i) →
      coeff (p ^ lam * n + C)
        (eulerProd ℤ α (fun i ↦ Nat.ne_of_gt (hα i)) γ
          β (fun i ↦ Nat.ne_of_gt (hβ i)) δ) ≡ 0 [ZMOD (p : ℕ)] →
      coeff (p ^ lam * n + C)
        (eulerProd ℤ α (fun i ↦ Nat.ne_of_gt (hα i)) (fun i ↦ a i * (p ^ lam : ℕ) + γ i)
          β (fun i ↦ Nat.ne_of_gt (hβ i)) (fun i ↦ b i * (p ^ lam : ℕ) + δ i)) ≡
        0 [ZMOD (p : ℕ)]) := by
  intro h
  have h1 := h 2 1 1 1 1 1 Nat.prime_two le_rfl le_rfl le_rfl le_rfl (by decide)
    (fun _ ↦ 1) (fun _ ↦ le_rfl) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ 6) (fun _ ↦ by decide) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  have hA3 : coeff (2 ^ 1 * 1 + 1)
      (eulerProd ℤ (fun _ : Fin 1 ↦ 1) (fun _ ↦ one_ne_zero) (fun _ ↦ 1)
        (fun _ : Fin 1 ↦ 6) (fun _ ↦ NeZero.ne 6) (fun _ ↦ 1)) ≡ 0 [ZMOD (2 : ℕ)] := by
    rw [show 2 ^ 1 * 1 + 1 = 3 by decide, eulerProd_def, Fin.prod_univ_one, Fin.prod_univ_one,
      eulerPow_one, eulerSeries_one, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ coeff a (pentagonalSeries ℤ) * coeff b (eulerPow ℤ 6 (NeZero.ne 6) (-1))) 3]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h6_3 : coeff (3 - 0) (eulerPow ℤ 6 (NeZero.ne 6) (-1)) = 0 :=
      coeff_eulerPow_eq_zero_of_not_dvd ℤ (NeZero.ne 6) (-1) (by decide)
    have h6_2 : coeff (3 - 1) (eulerPow ℤ 6 (NeZero.ne 6) (-1)) = 0 :=
      coeff_eulerPow_eq_zero_of_not_dvd ℤ (NeZero.ne 6) (-1) (by decide)
    have h6_1 : coeff (3 - 2) (eulerPow ℤ 6 (NeZero.ne 6) (-1)) = 0 :=
      coeff_eulerPow_eq_zero_of_not_dvd ℤ (NeZero.ne 6) (-1) (by decide)
    have h1_3 : coeff 3 (pentagonalSeries ℤ) = 0 := coeff_pentagonalSeries_three ℤ
    rw [h6_3, h6_2, h6_1, h1_3, mul_zero, mul_zero, mul_zero, zero_mul, add_zero, add_zero,
      add_zero]
  have hB3 := h1 hA3
  change _ ≡ _ [ZMOD ((2 : ℕ) : ℤ)] at hB3
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero, show 2 ^ 1 * 1 + 1 = 3 by decide] at hB3
  change (Int.castRingHom (ZMod 2)) (coeff 3 _) = 0 at hB3
  rw [← coeff_map, map_eulerProd] at hB3
  rw [eulerProd_def, Fin.prod_univ_one, Fin.prod_univ_one] at hB3
  have hpow1 : (1 : ℤ) * ((2 ^ 1 : ℕ) : ℤ) + 1 = 3 := by norm_num
  rw [hpow1, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ coeff a (eulerPow (ZMod 2) 1 one_ne_zero 3) *
      coeff b (eulerPow (ZMod 2) 6 (NeZero.ne 6) (-3))) 3] at hB3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hB3
  have h6_3 : coeff (3 - 0) (eulerPow (ZMod 2) 6 (NeZero.ne 6) (-3)) = 0 :=
    coeff_eulerPow_eq_zero_of_not_dvd (ZMod 2) (NeZero.ne 6) (-3) (by decide)
  have h6_2 : coeff (3 - 1) (eulerPow (ZMod 2) 6 (NeZero.ne 6) (-3)) = 0 :=
    coeff_eulerPow_eq_zero_of_not_dvd (ZMod 2) (NeZero.ne 6) (-3) (by decide)
  have h6_1 : coeff (3 - 2) (eulerPow (ZMod 2) 6 (NeZero.ne 6) (-3)) = 0 :=
    coeff_eulerPow_eq_zero_of_not_dvd (ZMod 2) (NeZero.ne 6) (-3) (by decide)
  have h6_0 : coeff (3 - 3) (eulerPow (ZMod 2) 6 (NeZero.ne 6) (-3)) = 1 := by
    rw [Nat.sub_self, coeff_zero_eq_constantCoeff_apply, constantCoeff_eulerPow]
  rw [h6_3, h6_2, h6_1, h6_0, mul_zero, mul_zero, mul_zero, add_zero, add_zero, zero_add,
    mul_one, coeff_three_eulerPow_one_three_zmod2] at hB3
  exact (by decide : (1 : ZMod 2) ≠ 0) hB3

/-- Disproof of the mismatched-length Euler-product congruence transfer (`\label{lmodp}`,
`Paper_4.tex:290–297`) even when the congruence for `A` holds for all `q : ℕ`, showing
mismatched product lengths (`l ≠ j`) are unsound: `j = 1, k = 1, l = 2, m = 1`,
`α = [2, 1], β = [4], γ = [1, 1], δ = [1], a = [1, 1], b = [1]` gives `A = f_2 / f_4`
vanishing at all odd degrees modulo `2`, yet
`coeff 1 (f_2^3 f_1^3 / f_4^3) ≡ 1 [ZMOD 2]`. -/
theorem lmodp_mismatched_lengths_false :
    ¬ (∀ p lam j k l m C n : ℕ, p.Prime → 1 ≤ lam → 1 ≤ j → 1 ≤ k →
      ∀ (hjl : j ≤ l) (hkm : k ≤ m), 1 ≤ C → C ≤ p ^ lam - 1 →
      ∀ (α : Fin l → ℕ) (hα : ∀ i, 1 ≤ α i) (γ a : Fin l → ℤ),
        (∀ i, 1 ≤ γ i) → (∀ i, 1 ≤ a i) →
      ∀ (β : Fin m → ℕ) (hβ : ∀ i, 1 ≤ β i) (δ b : Fin m → ℤ),
        (∀ i, 1 ≤ δ i) → (∀ i, 1 ≤ b i) →
      (∀ q : ℕ, coeff (p ^ lam * q + C)
        (eulerProd ℤ (α ∘ Fin.castLE hjl) (fun i ↦ Nat.ne_of_gt (hα (Fin.castLE hjl i)))
          (γ ∘ Fin.castLE hjl) (β ∘ Fin.castLE hkm)
          (fun i ↦ Nat.ne_of_gt (hβ (Fin.castLE hkm i))) (δ ∘ Fin.castLE hkm)) ≡
        0 [ZMOD (p : ℕ)]) →
      coeff (p ^ lam * n + C)
        (eulerProd ℤ α (fun i ↦ Nat.ne_of_gt (hα i)) (fun i ↦ a i * (p ^ lam : ℕ) + γ i)
          β (fun i ↦ Nat.ne_of_gt (hβ i)) (fun i ↦ b i * (p ^ lam : ℕ) + δ i)) ≡
        0 [ZMOD (p : ℕ)]) := by
  intro h
  let α : Fin 2 → ℕ := ![2, 1]
  have hα : ∀ i, 1 ≤ α i := fun i ↦ by fin_cases i <;> decide
  let β : Fin 1 → ℕ := ![4]
  have hβ : ∀ i, 1 ≤ β i := fun i ↦ by fin_cases i; decide
  have hA : ∀ q : ℕ, coeff (2 ^ 1 * q + 1)
      (eulerProd ℤ (α ∘ Fin.castLE (by decide : 1 ≤ 2)) (fun _ ↦ Nat.ne_of_gt (hα _))
        ((fun _ : Fin 2 ↦ (1 : ℤ)) ∘ Fin.castLE (by decide : 1 ≤ 2))
        (β ∘ Fin.castLE (by decide : 1 ≤ 1)) (fun _ ↦ Nat.ne_of_gt (hβ _))
        ((fun _ : Fin 1 ↦ (1 : ℤ)) ∘ Fin.castLE (by decide : 1 ≤ 1))) ≡
      0 [ZMOD (2 : ℕ)] := by
    intro q
    rw [eulerProd_def, Fin.prod_univ_one, Fin.prod_univ_one,
      eulerPow_congr_index _ (NeZero.ne 2) (rfl : (α ∘ Fin.castLE (by decide : 1 ≤ 2)) 0 = 2),
      eulerPow_congr_index _ (NeZero.ne 4) (rfl : (β ∘ Fin.castLE (by decide : 1 ≤ 1)) 0 = 4)]
    have hexp : eulerPow ℤ 2 (NeZero.ne 2) 1 * eulerPow ℤ 4 (NeZero.ne 4) (-1) =
        expand 2 (NeZero.ne 2)
          (eulerPow ℤ 1 one_ne_zero 1 * eulerPow ℤ 2 (NeZero.ne 2) (-1)) := by
      rw [map_mul, expand_eulerPow, expand_eulerPow]
    simp only [Function.comp_apply]
    rw [hexp, coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by omega)]
  have hB := h 2 1 1 1 2 1 1 0 Nat.prime_two le_rfl le_rfl le_rfl (by decide) le_rfl le_rfl
    (by decide) α hα (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    β hβ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hA
  change _ ≡ _ [ZMOD ((2 : ℕ) : ℤ)] at hB
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero, show 2 ^ 1 * 0 + 1 = 1 by decide] at hB
  change (Int.castRingHom (ZMod 2)) (coeff 1 _) = 0 at hB
  rw [← coeff_map, map_eulerProd] at hB
  rw [eulerProd_def, Fin.prod_univ_two, Fin.prod_univ_one] at hB
  have hpow : (1 : ℤ) * ((2 ^ 1 : ℕ) : ℤ) + 1 = 3 := by norm_num
  simp only [hpow] at hB
  have h2_0 : coeff 0 (eulerPow (ZMod 2) 2 (NeZero.ne 2) 3) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_eulerPow]
  have h2_1 : coeff 1 (eulerPow (ZMod 2) 2 (NeZero.ne 2) 3) = 0 :=
    coeff_eulerPow_eq_zero_of_not_dvd (ZMod 2) (NeZero.ne 2) 3 (by decide)
  have h4_0 : coeff 0 (eulerPow (ZMod 2) 4 (NeZero.ne 4) (-3)) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_eulerPow]
  have h4_1 : coeff 1 (eulerPow (ZMod 2) 4 (NeZero.ne 4) (-3)) = 0 :=
    coeff_eulerPow_eq_zero_of_not_dvd (ZMod 2) (NeZero.ne 4) (-3) (by decide)
  have hmul1 : ∀ f g : (ZMod 2)⟦X⟧,
      coeff 1 (f * g) = coeff 0 f * coeff 1 g + coeff 1 f * coeff 0 g :=
    fun f g ↦ by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ coeff a f * coeff b g) 1,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, Nat.sub_zero, Nat.sub_self]
  have hc0 : coeff 0
      (eulerPow (ZMod 2) (α 0) (by decide) 3 * eulerPow (ZMod 2) (α 1) (by decide) 3) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_eulerPow,
      constantCoeff_eulerPow, mul_one]
  have hc1 : coeff 1
      (eulerPow (ZMod 2) (α 0) (by decide) 3 * eulerPow (ZMod 2) (α 1) (by decide) 3) = 1 := by
    rw [hmul1]
    have hα0 : α 0 = 2 := rfl
    have hα1 : α 1 = 1 := rfl
    rw [eulerPow_congr_index _ (NeZero.ne 2) hα0, eulerPow_congr_index _ one_ne_zero hα1,
      h2_0, h2_1, coeff_one_eulerPow_one_three_zmod2]
    ring
  rw [hmul1, hc0, hc1, eulerPow_congr_index _ (NeZero.ne 4) (rfl : β 0 = 4), h4_0, h4_1,
    mul_zero, mul_one, zero_add] at hB
  exact (by decide : (1 : ZMod 2) ≠ 0) hB

end Discrepancy2Lemma22

/-! ### 4. Discrepancy 3: Section 4 Intermediate Congruence (`L477`) -/

section Discrepancy3Section4

/-- Disproof of the intermediate $q$-series congruence printed in the proof of `\eqref{e1.68}`
(`\label{t1.8}`, `Paper_4.tex:477`), retaining all standing parameter conditions `1 ≤ k`,
`1 ≤ j`, `1 ≤ i`: at `k = j = i = 1`, the constant coefficient of the LHS is
`\bar{a}_{6, 2}(2) ≡ 0 [ZMOD 4]`, whereas the constant coefficient of the RHS Euler product
is `1` in `ZMod 4`. -/
theorem two_pow_four_mul_add_two_intermediate_false :
    ¬ (∀ k j i : ℕ, 1 ≤ k → 1 ≤ j → 1 ≤ i →
      PowerSeries.mk (fun n ↦
        (overcoloredCount (2 ^ (k + 1) * j + 2 ^ k) (2 ^ k * i) (4 * n + 2) :
          ZMod (2 ^ (k + 1)))) =
        eulerPow (ZMod (2 ^ (k + 1))) 2 (NeZero.ne 2) (5 * ((2 ^ k * i : ℕ) : ℤ)) *
          eulerPow (ZMod (2 ^ (k + 1))) 4 (NeZero.ne 4)
            (3 * ((2 ^ k * i : ℕ) : ℤ) + 5 * ((2 ^ (k + 1) * j + 2 ^ k : ℕ) : ℤ)) *
          eulerPow (ZMod (2 ^ (k + 1))) 1 one_ne_zero
            (-2 * (3 * ((2 ^ k * i : ℕ) : ℤ) +
              2 * ((2 ^ (k + 1) * j + 2 ^ k : ℕ) : ℤ))) *
          eulerPow (ZMod (2 ^ (k + 1))) 8 (NeZero.ne 8)
            (-2 * (((2 ^ k * i : ℕ) : ℤ) + ((2 ^ (k + 1) * j + 2 ^ k : ℕ) : ℤ)))) := by
  intro h
  have h111 := congrArg (coeff 0) (h 1 1 1 le_rfl le_rfl le_rfl)
  rw [coeff_mk, coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, map_mul,
    constantCoeff_eulerPow, constantCoeff_eulerPow, constantCoeff_eulerPow,
    constantCoeff_eulerPow, mul_one, mul_one, mul_one] at h111
  have hmod := overcoloredCount_two_pow_four_mul_add_two_modEq 1 1 1 0
  simp only [mul_one] at hmod
  change _ ≡ _ [ZMOD ((2 ^ (1 + 1) : ℕ) : ℤ)] at hmod
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero, Int.cast_natCast] at hmod
  rw [hmod] at h111
  exact (by decide : (0 : ZMod (2 ^ (1 + 1))) ≠ 1) h111

end Discrepancy3Section4

/-! ### 5. Discrepancy 4: Literal `\eqref{e1.22}` (`L244`) -/

section Discrepancy4E122

/-- Disproof of the literal modulo-$3$ congruence `\eqref{e1.22}` (`\label{tmod3}`,
`Paper_4.tex:244`), retaining `j ≤ k` and the standing conditions `1 ≤ r`, `1 ≤ s` (falsified
at `k = j = n = 0` since `\bar{a}_{5,1}(1) \not\equiv 0 [ZMOD 3]`). -/
theorem e122_literal_false :
    ¬ (∀ k j n : ℕ, j ≤ k → 1 ≤ 3 * (k - j) + 5 → 1 ≤ 3 * k + 1 →
      (overcoloredCount (3 * (k - j) + 5) (3 * k + 1) (3 * n + 1) : ℤ) ≡ 0 [ZMOD 3]) := by
  intro h
  exact overcoloredCount_five_one_one_not_modEq
    (h 0 0 0 le_rfl (by decide) (by decide))

end Discrepancy4E122

end Papers.arxiv_2603_01669
