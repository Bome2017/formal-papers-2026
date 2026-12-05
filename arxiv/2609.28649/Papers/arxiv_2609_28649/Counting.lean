module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bogdan Dumitru and Mihai Prunescu, "Straight-line programs for the solutions of Pell's equation",
arXiv:2609.28649, https://arxiv.org/abs/2609.28649. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Data.Nat.Popcount
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted Counting of Pell Solutions and Base-`κ` Digit Conversion

This module formalizes the binary digit-packing and weighted counting framework for Pell
residuals on the square `{0, …, K - 1}²`, together with the base-`κ` binary digit-conversion
identity relating `Nat.popcount` to a base-change sum.

## Main declarations

* `signedDigit`, `signedDigit_cast`, `signedDigit_nonneg_lt`,
  `popcount_signedDigit_nonneg`, `signedDigit_pos_and_lt`,
  `popcount_signedDigit`: signed-digit encoding `(2 ^ w - 1) * (2 ^ w + 1 - z)`, its base
  bounds, and its exact binary Hamming weight (`2 * w` at `0`, `w` at positive inputs, and
  `w + (-z).toNat.factorization 2` at negative inputs).
* `popcount_sum_mul_two_pow_pow`, `popcount_packed_signed`,
  `div_popcount_packed_signed_sub`, `popcount_packed_nonneg`,
  `div_popcount_packed_nonneg_sub`: disjoint-block additivity of `Nat.popcount` and exact
  recovery of weighted zero counts by integer division when the `2`-adic error is below `w`.
* `pellResidual`, `boxWeightSum`, `sum_box_fst`, `sum_box_snd`,
  `abs_pellResidual_lt`, `card_sq_eq_odd_mod_two_pow_le_four`,
  `sum_valuation_neg_pellResidual_lt`, `eta_combined_lt_two_mul_pow_four`,
  `eta_fst_lt_two_mul_pow_three`, `eta_snd_lt_two_mul_pow_three`,
  `eta_combined_lt_pow_six`: Pell residual bounds, the four-square-root bound modulo `2 ^ j`
  for `3 ≤ j`, and unweighted/weighted `2`-adic valuation error bounds on `{0, …, K - 1}²`.
* `cellPacking`, `cellPacking_div_eq_repeated_sum`, `repeated_pos_inj`,
  `repeated_pos_lt`, `cellPacking_div_lt`,
  `cellPacking_transpose_div_eq_repeated_sum`, `cellPacking_transpose_div_lt`:
  forming repeated base-`q` digits at distinct positions by division by `q ^ (K ^ 2) - 1`, in
  both combined and transposed coordinate orientations.
* `baseConvertFromBinary`, `two_mul_le_mul_baseConvertFromBinary`,
  `baseConvertFromBinary_sum_div_identity`, `popcount_eq_baseConvertFromBinary_mod`,
  `popcount_lt_sub_one_of_logb_lt`, `popcount_eq_baseConvertFromBinary_mod_of_logb`:
  base-`κ` binary digit-conversion identity and remainder formula for `Nat.popcount`.

## Source correspondence

* `mainnew_3.tex`:
  * `\label{lem:digits}`, `\label{eq:signed-digit}` — `signedDigit`,
    `signedDigit_cast`, `signedDigit_nonneg_lt`, `popcount_signedDigit_nonneg`,
    `signedDigit_pos_and_lt`, `popcount_signedDigit`, `signedDigit_three_zero`,
    `signedDigit_three_two`, `signedDigit_three_neg_four`
  * `\label{lem:signed-count}`, `\label{eq:signed-count}` —
    `popcount_sum_mul_two_pow_pow`, `popcount_packed_signed`,
    `div_popcount_packed_signed_sub`, `popcount_packed_nonneg`,
    `div_popcount_packed_nonneg_sub`
  * `\label{lem:valuation}`, `\label{eq:sigma}` —
    `pellResidual`, `boxWeightSum`, `sum_box_fst`, `sum_box_snd`,
    `abs_pellResidual_lt`, `card_sq_eq_odd_mod_two_pow_le_four`,
    `sum_valuation_neg_pellResidual_lt`, `eta_combined_lt_two_mul_pow_four`,
    `eta_fst_lt_two_mul_pow_three`, `eta_snd_lt_two_mul_pow_three`,
    `eta_combined_lt_pow_six`
  * `\label{lem:quotient}`, `\label{eq:quotient}` — `cellPacking`,
    `cellPacking_div_eq_repeated_sum`, `repeated_pos_inj`, `repeated_pos_lt`,
    `cellPacking_div_lt`, `cellPacking_transpose_div_eq_repeated_sum`,
    `cellPacking_transpose_div_lt`
  * `\label{sec:questions}` (base-`κ` digit-conversion identity) —
    `baseConvertFromBinary`, `two_mul_le_mul_baseConvertFromBinary`,
    `baseConvertFromBinary_sum_div_identity`, `popcount_eq_baseConvertFromBinary_mod`,
    `popcount_lt_sub_one_of_logb_lt`, `popcount_eq_baseConvertFromBinary_mod_of_logb`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28649

/-! ### Bit-block helpers and signed digits -/

private lemma equivBitIndices_subset_range_of_lt {n b : ℕ} (hn : n < 2 ^ b) :
    Finset.equivBitIndices n ⊆ Finset.range b := by
  intro i hi
  simp only [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices] at hi
  rw [Finset.mem_range]
  exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
    (lt_of_le_of_lt (Nat.ge_two_pow_of_testBit hi) hn)

private lemma mem_equivBitIndices_mul_two_pow_iff {n k i : ℕ} :
    i ∈ Finset.equivBitIndices (n * 2 ^ k) ↔ k ≤ i ∧ i - k ∈ Finset.equivBitIndices n := by
  simp only [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices,
    mul_comm n (2 ^ k), Nat.testBit_two_pow_mul]
  by_cases hki : k ≤ i <;> simp [hki]

private lemma disjoint_equivBitIndices_mul_two_pow_of_lt {a b k : ℕ} (ha : a < 2 ^ k) :
    Disjoint (Finset.equivBitIndices a) (Finset.equivBitIndices (b * 2 ^ k)) := by
  rw [Finset.disjoint_left]
  intro i hia hib
  have h1 : i < k := Finset.mem_range.mp (equivBitIndices_subset_range_of_lt ha hia)
  have h2 : k ≤ i := (mem_equivBitIndices_mul_two_pow_iff.mp hib).1
  omega

private lemma popcount_mul_two_pow_add {a b k : ℕ} (ha : a < 2 ^ k) :
    (b * 2 ^ k + a).popcount = b.popcount + a.popcount := by
  have hdisj := (disjoint_equivBitIndices_mul_two_pow_of_lt (b := b) ha).symm
  rw [Nat.popcount_add_eq_iff_land_eq_zero.mpr (Nat.disjoint_equivBitIndices_iff.mp hdisj),
    mul_comm b (2 ^ k), Nat.popcount_two_pow_mul]

private lemma popcount_pred_add_one {a : ℕ} (ha : 1 ≤ a) :
    (a - 1).popcount + 1 = a.popcount + a.factorization 2 := by
  have ha0 : a ≠ 0 := by omega
  set k := a.factorization 2
  obtain ⟨m, hm⟩ := Nat.ordProj_dvd a 2
  have hm_odd : ¬ 2 ∣ m := by
    rintro ⟨t, rfl⟩
    have hpow : 2 ^ (k + 1) ∣ a := ⟨t, by rw [hm, pow_succ]; ring⟩
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mp hpow
    omega
  set q := m / 2
  have hm_eq : m = 2 * q + 1 := by omega
  have ha_eq : a = q * 2 ^ (k + 1) + 2 ^ k := by rw [hm, hm_eq, pow_succ]; ring
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hapred_eq : a - 1 = q * 2 ^ (k + 1) + (2 ^ k - 1) := by omega
  have hlt1 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)
  have hlt2 : 2 ^ k - 1 < 2 ^ (k + 1) := lt_of_le_of_lt (Nat.sub_le _ _) hlt1
  rw [hapred_eq, popcount_mul_two_pow_add hlt2, Nat.popcount_two_pow_sub_one,
    ha_eq, popcount_mul_two_pow_add hlt1, Nat.popcount_two_pow]
  omega

/-- Signed-digit encoding `δ_w(z) = (2 ^ w - 1) * (2 ^ w + 1 - z)` of an integer `z` at bit
width `w`, cast to `ℕ` via `Int.toNat`. -/
def signedDigit (w : ℕ) (z : ℤ) : ℕ :=
  (((2 ^ w : ℤ) - 1) * ((2 ^ w : ℤ) + 1 - z)).toNat

/-- Definitional expansion of `signedDigit`. -/
theorem signedDigit_def (w : ℕ) (z : ℤ) :
    signedDigit w z = (((2 ^ w : ℤ) - 1) * ((2 ^ w : ℤ) + 1 - z)).toNat := by rfl

/-- For `z ≤ 2 ^ w`, `signedDigit w z` casts back to `ℤ` without truncation. -/
theorem signedDigit_cast {w : ℕ} {z : ℤ} (hz : z ≤ 2 ^ w) :
    (signedDigit w z : ℤ) = ((2 ^ w : ℤ) - 1) * ((2 ^ w : ℤ) + 1 - z) := by
  have hpow : (1 : ℤ) ≤ (2 ^ w : ℤ) := by exact_mod_cast Nat.one_le_pow w 2 (by omega)
  exact Int.toNat_of_nonneg (mul_nonneg (by omega) (by omega))

/-- For `1 ≤ w` and `0 ≤ z ≤ 2 ^ w`, `signedDigit w z` is a base-`(2 ^ w) ^ 2` digit. -/
theorem signedDigit_nonneg_lt {w : ℕ} (hw : 1 ≤ w) {z : ℤ} (hz0 : 0 ≤ z) (hz1 : z ≤ 2 ^ w) :
    signedDigit w z < (2 ^ w) ^ 2 := by
  have hP : (2 : ℤ) ≤ (2 ^ w : ℤ) := by
    exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hw)
  zify; rw [signedDigit_cast hz1]; nlinarith

/-- For `1 ≤ w` and `0 ≤ z ≤ 2 ^ w`, the binary Hamming weight of `signedDigit w z` is `2 * w`
when `z = 0` and `w` when `0 < z`. -/
theorem popcount_signedDigit_nonneg {w : ℕ} (hw : 1 ≤ w) {z : ℤ} (hz0 : 0 ≤ z)
    (hz1 : z ≤ 2 ^ w) :
    (signedDigit w z).popcount = if z = 0 then 2 * w else w := by
  have hP : 2 ≤ 2 ^ w := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hw)
  by_cases hz : z = 0
  · subst hz
    have hval : signedDigit w 0 = 2 ^ (2 * w) - 1 := by
      zify [Nat.one_le_pow (2 * w) 2 (by omega)]
      rw [signedDigit_cast hz1, mul_comm 2 w, pow_mul]
      ring
    simp [hval]
  · simp only [hz, ↓reduceIte]
    set a : ℕ := z.toNat
    have ha_cast : (a : ℤ) = z := Int.toNat_of_nonneg hz0
    have ha1 : 1 ≤ a := by omega
    have haP : a ≤ 2 ^ w := by exact_mod_cast (by omega : (a : ℤ) ≤ (2 ^ w : ℤ))
    have hval : signedDigit w z = (2 ^ w - a) * 2 ^ w + (a - 1) := by
      zify [haP, ha1]; rw [signedDigit_cast hz1, ← ha_cast]; ring
    have hlt : a - 1 < 2 ^ w := by omega
    rw [hval, popcount_mul_two_pow_add hlt, show 2 ^ w - a = 2 ^ w - 1 - (a - 1) by omega,
      Nat.popcount_two_pow_sub_one_sub hlt]

/-- For `1 ≤ w` and `|z| < 2 ^ w`, `signedDigit w z` is a positive base-`(2 ^ w) ^ 3` digit. -/
theorem signedDigit_pos_and_lt {w : ℕ} (hw : 1 ≤ w) {z : ℤ} (hz : |z| < 2 ^ w) :
    0 < signedDigit w z ∧ signedDigit w z < (2 ^ w) ^ 3 := by
  have hP : (2 : ℤ) ≤ (2 ^ w : ℤ) := by
    exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hw)
  have habs := abs_lt.mp hz
  have hz1 : z ≤ 2 ^ w := le_of_lt habs.2
  constructor
  · zify; rw [signedDigit_cast hz1]; nlinarith
  · zify; rw [signedDigit_cast hz1]
    have h1 : ((2 ^ w : ℤ) - 1) * ((2 ^ w : ℤ) + 1 - z) < 2 * (2 ^ w : ℤ) ^ 2 := by nlinarith
    have h2 : 2 * (2 ^ w : ℤ) ^ 2 ≤ (2 ^ w : ℤ) ^ 3 := by nlinarith [sq_nonneg (2 ^ w : ℤ)]
    linarith

/-- For `1 ≤ w` and `|z| < 2 ^ w`, the binary Hamming weight of `signedDigit w z` is `2 * w` for
`z = 0`, `w` for `0 < z`, and `w + (-z).toNat.factorization 2` for `z < 0`. -/
theorem popcount_signedDigit {w : ℕ} (hw : 1 ≤ w) {z : ℤ} (hz : |z| < 2 ^ w) :
    (signedDigit w z).popcount =
      if z = 0 then 2 * w else if 0 < z then w else w + (-z).toNat.factorization 2 := by
  have habs := abs_lt.mp hz
  have hz1 : z ≤ 2 ^ w := le_of_lt habs.2
  by_cases hz0 : z = 0
  · rw [popcount_signedDigit_nonneg hw (by omega) hz1]
    simp [hz0]
  · by_cases hpos : 0 < z
    · rw [popcount_signedDigit_nonneg hw (le_of_lt hpos) hz1]
      simp [hz0, hpos]
    · simp only [hz0, hpos, ↓reduceIte]
      set a : ℕ := (-z).toNat
      have ha_cast : (a : ℤ) = -z := Int.toNat_of_nonneg (by omega)
      have ha1 : 1 ≤ a := by omega
      have haP : a < 2 ^ w := by exact_mod_cast (by omega : (a : ℤ) < (2 ^ w : ℤ))
      have hval : signedDigit w z = (2 ^ w + (a - 1)) * 2 ^ w + (2 ^ w - 1 - a) := by
        zify [ha1, (by omega : a ≤ 2 ^ w - 1), (by omega : 1 ≤ 2 ^ w)]
        rw [signedDigit_cast hz1, show z = -(a : ℤ) by omega]; ring
      have hlow : 2 ^ w - 1 - a < 2 ^ w := by omega
      have hmid : a - 1 < 2 ^ w := by omega
      have hhi : (2 ^ w + (a - 1)).popcount = 1 + (a - 1).popcount := by
        simpa [one_mul, Nat.popcount_one] using popcount_mul_two_pow_add (b := 1) hmid
      have hcomp := Nat.popcount_two_pow_sub_one_sub haP
      have hpred := popcount_pred_add_one ha1
      rw [hval, popcount_mul_two_pow_add hlow, hhi]; omega

/-- Concrete example at `w = 3`, `z = 0`: `signedDigit 3 0 = 63` with Hamming weight `6`. -/
theorem signedDigit_three_zero : signedDigit 3 0 = 63 ∧ (signedDigit 3 0).popcount = 6 :=
  ⟨by decide, by simpa using popcount_signedDigit (w := 3) (z := 0) (by omega) (by decide)⟩

/-- Concrete example at `w = 3`, `z = 2`: `signedDigit 3 2 = 49` with Hamming weight `3`. -/
theorem signedDigit_three_two : signedDigit 3 2 = 49 ∧ (signedDigit 3 2).popcount = 3 :=
  ⟨by decide, by simpa using popcount_signedDigit (w := 3) (z := 2) (by omega) (by decide)⟩

/-- Concrete example at `w = 3`, `z = -4`: `signedDigit 3 (-4) = 91` with Hamming weight `5`. -/
theorem signedDigit_three_neg_four :
    signedDigit 3 (-4) = 91 ∧ (signedDigit 3 (-4)).popcount = 5 := by
  refine ⟨by decide, ?_⟩
  have hpc := popcount_signedDigit (w := 3) (z := -4) (by omega) (by decide)
  have hf : (4 : ℕ).factorization 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, Nat.Prime.factorization_pow Nat.prime_two]; simp
  simpa [hf] using hpc

/-! ### Disjoint-block popcount additivity and weighted signed counting -/

private lemma disjoint_equivBitIndices_block {b d₁ d₂ p₁ p₂ : ℕ}
    (hd₁ : d₁ < 2 ^ b) (hd₂ : d₂ < 2 ^ b) (hne : p₁ ≠ p₂) :
    Disjoint (Finset.equivBitIndices (d₁ * (2 ^ b) ^ p₁))
      (Finset.equivBitIndices (d₂ * (2 ^ b) ^ p₂)) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [← pow_mul] at hi₁ hi₂
  obtain ⟨hle₁, hsub₁⟩ := mem_equivBitIndices_mul_two_pow_iff.mp hi₁
  obtain ⟨hle₂, hsub₂⟩ := mem_equivBitIndices_mul_two_pow_iff.mp hi₂
  have hlt₁ : i - b * p₁ < b := Finset.mem_range.mp (equivBitIndices_subset_range_of_lt hd₁ hsub₁)
  have hlt₂ : i - b * p₂ < b := Finset.mem_range.mp (equivBitIndices_subset_range_of_lt hd₂ hsub₂)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : b * p₁ + b ≤ b * p₂ := by nlinarith
    omega
  · have : b * p₂ + b ≤ b * p₁ := by nlinarith
    omega

private lemma equivBitIndices_sum_mul_two_pow_pow {ι : Type*}
    (s : Finset ι) (b : ℕ) (d pos : ι → ℕ)
    (hd : ∀ i ∈ s, d i < 2 ^ b) (hinj : Set.InjOn pos s) :
    Finset.equivBitIndices (∑ i ∈ s, d i * (2 ^ b) ^ pos i) =
      s.biUnion (fun i ↦ Finset.equivBitIndices (d i * (2 ^ b) ^ pos i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hd_a : d a < 2 ^ b := hd a (Finset.mem_insert_self a s)
    have hd_s : ∀ i ∈ s, d i < 2 ^ b := fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)
    have hih := ih hd_s (hinj.mono (Finset.subset_insert a s))
    have hdisj : Disjoint (Finset.equivBitIndices (d a * (2 ^ b) ^ pos a))
        (Finset.equivBitIndices (∑ i ∈ s, d i * (2 ^ b) ^ pos i)) := by
      rw [hih, Finset.disjoint_biUnion_right]
      intro i hi
      have hne : pos a ≠ pos i := fun heq ↦
        ha (hinj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) heq ▸ hi)
      exact disjoint_equivBitIndices_block hd_a (hd_s i hi) hne
    rw [Finset.sum_insert ha,
      Nat.add_eq_lor_iff.mpr (Nat.disjoint_equivBitIndices_iff.mp hdisj),
      Finset.equivBitIndices_lor, hih, Finset.biUnion_insert]

/-- Placing base-`2 ^ b` digits at distinct positions yields a binary Hamming weight equal to the
sum of the individual digit Hamming weights. -/
theorem popcount_sum_mul_two_pow_pow {ι : Type*} (s : Finset ι) (b : ℕ) (d pos : ι → ℕ)
    (hd : ∀ i ∈ s, d i < 2 ^ b) (hinj : Set.InjOn pos s) :
    (∑ i ∈ s, d i * (2 ^ b) ^ pos i).popcount = ∑ i ∈ s, (d i).popcount := by
  rw [Nat.popcount_def, equivBitIndices_sum_mul_two_pow_pow s b d pos hd hinj,
    Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Nat.popcount_def, ← pow_mul, mul_comm (d i), Nat.popcount_two_pow_mul]
  · intro i hi j hj hij
    exact disjoint_equivBitIndices_block (hd i hi) (hd j hj) (fun heq ↦ hij (hinj hi hj heq))

private lemma popcount_double_packed {ι : Type*} (s : Finset ι) (b : ℕ)
    (d : ι → ℕ) (lam : ι → ℕ) (pos : (i : ι) → ℕ → ℕ)
    (hd : ∀ i ∈ s, d i < 2 ^ b)
    (hinj : ∀ i₁ ∈ s, ∀ k₁ < lam i₁, ∀ i₂ ∈ s, ∀ k₂ < lam i₂,
      pos i₁ k₁ = pos i₂ k₂ → i₁ = i₂ ∧ k₁ = k₂) :
    (∑ i ∈ s, ∑ k ∈ Finset.range (lam i), d i * (2 ^ b) ^ pos i k).popcount =
      ∑ i ∈ s, lam i * (d i).popcount := by
  have hsigma : (∑ i ∈ s, ∑ k ∈ Finset.range (lam i), d i * (2 ^ b) ^ pos i k) =
      ∑ p ∈ s.sigma (fun i ↦ Finset.range (lam i)), d p.1 * (2 ^ b) ^ pos p.1 p.2 :=
    (Finset.sum_sigma (s := s) (t := fun i ↦ Finset.range (lam i))
      (f := fun p ↦ d p.1 * (2 ^ b) ^ pos p.1 p.2)).symm
  rw [hsigma, popcount_sum_mul_two_pow_pow (s.sigma fun i ↦ Finset.range (lam i)) b
    (fun p ↦ d p.1) (fun p ↦ pos p.1 p.2)]
  · rw [Finset.sum_sigma (s := s) (t := fun i ↦ Finset.range (lam i))
      (f := fun p ↦ (d p.1).popcount)]
    refine Finset.sum_congr rfl fun i _ ↦ by simp
  · intro p hp
    exact hd p.1 (Finset.mem_sigma.mp hp).1
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    obtain ⟨h1, h2⟩ := hinj p₁.1 hp₁.1 p₁.2 hp₁.2 p₂.1 hp₂.1 p₂.2 hp₂.2 heq
    cases p₁; cases p₂; simp only at h1 h2; subst h1; subst h2; rfl

/-- Weighted signed counting: placing `lam i` copies of `signedDigit w (z i)` in distinct
base-`2 ^ (3 * w)` positions yields total Hamming weight
`w * (W + Z) + η`, where `W = ∑ i ∈ s, lam i`, `Z = ∑ i ∈ s with z i = 0, lam i`, and
`η = ∑ i ∈ s with z i < 0, lam i * (-z i).toNat.factorization 2`. -/
theorem popcount_packed_signed {ι : Type*} (s : Finset ι) (w : ℕ) (hw : 1 ≤ w)
    (z : ι → ℤ) (lam : ι → ℕ) (pos : (i : ι) → ℕ → ℕ)
    (hz : ∀ i ∈ s, |z i| < 2 ^ w)
    (hinj : ∀ i₁ ∈ s, ∀ k₁ < lam i₁, ∀ i₂ ∈ s, ∀ k₂ < lam i₂,
      pos i₁ k₁ = pos i₂ k₂ → i₁ = i₂ ∧ k₁ = k₂) :
    (∑ i ∈ s, ∑ k ∈ Finset.range (lam i),
      signedDigit w (z i) * (2 ^ (3 * w)) ^ pos i k).popcount =
      w * ((∑ i ∈ s, lam i) + (∑ i ∈ s with z i = 0, lam i)) +
        ∑ i ∈ s with z i < 0, lam i * (-z i).toNat.factorization 2 := by
  rw [popcount_double_packed s (3 * w) (fun i ↦ signedDigit w (z i)) lam pos
    (fun i hi ↦ by
      have h := (signedDigit_pos_and_lt hw (hz i hi)).2
      rwa [← pow_mul, mul_comm w 3] at h)
    hinj]
  have hterm : ∀ i ∈ s, lam i * (signedDigit w (z i)).popcount =
      w * lam i + w * (if z i = 0 then lam i else 0) +
        if z i < 0 then lam i * (-z i).toNat.factorization 2 else 0 := by
    intro i hi
    rw [popcount_signedDigit hw (hz i hi)]
    by_cases h0 : z i = 0
    · simp [h0]; ring
    · by_cases hpos : 0 < z i
      · have hnotneg : ¬ z i < 0 := by omega
        simp [h0, hpos, hnotneg]; ring
      · have hneg : z i < 0 := by omega
        simp [h0, hpos, hneg]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Finset.sum_filter, ← Finset.sum_filter]

/-- Under the hypotheses of `popcount_packed_signed`, if the `2`-adic error `η` is strictly less
than `w`, then integer division by `w` removes `η` and recovers the weighted zero count `Z`
with exact subtraction `W ≤ M.popcount / w`. -/
theorem div_popcount_packed_signed_sub {ι : Type*} (s : Finset ι) (w : ℕ)
    (hw : 1 ≤ w) (z : ι → ℤ) (lam : ι → ℕ) (pos : (i : ι) → ℕ → ℕ)
    (hz : ∀ i ∈ s, |z i| < 2 ^ w)
    (hinj : ∀ i₁ ∈ s, ∀ k₁ < lam i₁, ∀ i₂ ∈ s, ∀ k₂ < lam i₂,
      pos i₁ k₁ = pos i₂ k₂ → i₁ = i₂ ∧ k₁ = k₂)
    (heta : (∑ i ∈ s with z i < 0, lam i * (-z i).toNat.factorization 2) < w) :
    (∑ i ∈ s, lam i) ≤
        (∑ i ∈ s, ∑ k ∈ Finset.range (lam i),
          signedDigit w (z i) * (2 ^ (3 * w)) ^ pos i k).popcount / w ∧
      (∑ i ∈ s, ∑ k ∈ Finset.range (lam i),
        signedDigit w (z i) * (2 ^ (3 * w)) ^ pos i k).popcount / w - (∑ i ∈ s, lam i) =
        ∑ i ∈ s with z i = 0, lam i := by
  rw [popcount_packed_signed s w hw z lam pos hz hinj,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt heta, add_zero]
  exact ⟨Nat.le_add_right _ _, Nat.add_sub_cancel_left _ _⟩

/-- Error-free weighted counting for nonnegative values `0 ≤ z i ≤ 2 ^ w` in base `2 ^ (2 * w)`:
the total Hamming weight equals `w * (W + Z)`. -/
theorem popcount_packed_nonneg {ι : Type*} (s : Finset ι) (w : ℕ) (hw : 1 ≤ w)
    (z : ι → ℤ) (lam : ι → ℕ) (pos : (i : ι) → ℕ → ℕ)
    (hz0 : ∀ i ∈ s, 0 ≤ z i) (hz1 : ∀ i ∈ s, z i ≤ 2 ^ w)
    (hinj : ∀ i₁ ∈ s, ∀ k₁ < lam i₁, ∀ i₂ ∈ s, ∀ k₂ < lam i₂,
      pos i₁ k₁ = pos i₂ k₂ → i₁ = i₂ ∧ k₁ = k₂) :
    (∑ i ∈ s, ∑ k ∈ Finset.range (lam i),
      signedDigit w (z i) * (2 ^ (2 * w)) ^ pos i k).popcount =
      w * ((∑ i ∈ s, lam i) + (∑ i ∈ s with z i = 0, lam i)) := by
  rw [popcount_double_packed s (2 * w) (fun i ↦ signedDigit w (z i)) lam pos
    (fun i hi ↦ by
      have h := signedDigit_nonneg_lt hw (hz0 i hi) (hz1 i hi)
      rwa [← pow_mul, mul_comm w 2] at h)
    hinj]
  have hterm : ∀ i ∈ s, lam i * (signedDigit w (z i)).popcount =
      w * lam i + w * (if z i = 0 then lam i else 0) := by
    intro i hi
    rw [popcount_signedDigit_nonneg hw (hz0 i hi) (hz1 i hi)]
    by_cases h0 : z i = 0 <;> simp [h0] <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← mul_add, ← Finset.sum_filter]

/-- Exact recovery of the weighted zero count `Z` from the base-`2 ^ (2 * w)` nonnegative
packing: `W ≤ M.popcount / w` and `M.popcount / w - W = Z`. -/
theorem div_popcount_packed_nonneg_sub {ι : Type*} (s : Finset ι) (w : ℕ)
    (hw : 1 ≤ w) (z : ι → ℤ) (lam : ι → ℕ) (pos : (i : ι) → ℕ → ℕ)
    (hz0 : ∀ i ∈ s, 0 ≤ z i) (hz1 : ∀ i ∈ s, z i ≤ 2 ^ w)
    (hinj : ∀ i₁ ∈ s, ∀ k₁ < lam i₁, ∀ i₂ ∈ s, ∀ k₂ < lam i₂,
      pos i₁ k₁ = pos i₂ k₂ → i₁ = i₂ ∧ k₁ = k₂) :
    (∑ i ∈ s, lam i) ≤
        (∑ i ∈ s, ∑ k ∈ Finset.range (lam i),
          signedDigit w (z i) * (2 ^ (2 * w)) ^ pos i k).popcount / w ∧
      (∑ i ∈ s, ∑ k ∈ Finset.range (lam i),
        signedDigit w (z i) * (2 ^ (2 * w)) ^ pos i k).popcount / w - (∑ i ∈ s, lam i) =
        ∑ i ∈ s with z i = 0, lam i := by
  rw [popcount_packed_nonneg s w hw z lam pos hz0 hz1 hinj, Nat.mul_div_right _ (by omega)]
  exact ⟨Nat.le_add_right _ _, Nat.add_sub_cancel_left _ _⟩

/-! ### Pell residual, coordinate weight sum, and `2`-adic valuation bounds -/

/-- The Pell residual `F(x, y) = x ^ 2 - 1 - d * y ^ 2` on `ℕ × ℕ`. -/
def pellResidual (d x y : ℕ) : ℤ :=
  (x : ℤ) ^ 2 - 1 - (d : ℤ) * (y : ℤ) ^ 2

/-- Definitional expansion of `pellResidual`. -/
@[simp, grind =]
theorem pellResidual_def (d x y : ℕ) :
    pellResidual d x y = (x : ℤ) ^ 2 - 1 - (d : ℤ) * (y : ℤ) ^ 2 := by rfl

/-- Total single-coordinate weight `σ = K ^ 2 * (K - 1) / 2` over `{0, …, K - 1}²`. -/
def boxWeightSum (K : ℕ) : ℕ :=
  K ^ 2 * (K - 1) / 2

/-- Definitional expansion of `boxWeightSum`. -/
theorem boxWeightSum_def (K : ℕ) : boxWeightSum K = K ^ 2 * (K - 1) / 2 := by rfl

/-- Summing the first coordinate `x` over `{0, …, K - 1}²` equals `boxWeightSum K`. -/
theorem sum_box_fst (K : ℕ) :
    ∑ x ∈ Finset.range K, ∑ _y ∈ Finset.range K, x = boxWeightSum K := by
  have hdvd : 2 ∣ K * (K - 1) := (Nat.even_mul_pred_self K).two_dvd
  rw [boxWeightSum_def]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_range_id, ← Nat.mul_div_assoc K hdvd, ← mul_assoc, sq]

/-- Summing the second coordinate `y` over `{0, …, K - 1}²` equals `boxWeightSum K`. -/
theorem sum_box_snd (K : ℕ) :
    ∑ _x ∈ Finset.range K, ∑ y ∈ Finset.range K, y = boxWeightSum K := by
  rw [Finset.sum_comm]; exact sum_box_fst K

/-- On `{0, …, K - 1}²` with `2 ≤ d < K ^ 2`, every Pell residual satisfies `|F(x, y)| < K ^ 4`. -/
theorem abs_pellResidual_lt {d K : ℕ} (hd : 2 ≤ d) (hdK : d < K ^ 2) {x y : ℕ}
    (hx : x < K) (hy : y < K) :
    |pellResidual d x y| < (K : ℤ) ^ 4 := by
  have hK2 : 2 ≤ K := by nlinarith
  rw [pellResidual_def, abs_lt]
  have hxZ : (x : ℤ) ≤ K - 1 := by omega
  have hyZ : (y : ℤ) ≤ K - 1 := by omega
  have hdZ : (d : ℤ) ≤ (K : ℤ) ^ 2 - 1 := by
    have : (d : ℤ) < (K : ℤ) ^ 2 := by exact_mod_cast hdK
    linarith
  have hKZ : (2 : ℤ) ≤ K := by exact_mod_cast hK2
  have hx2 : (x : ℤ) ^ 2 ≤ ((K : ℤ) - 1) ^ 2 := by nlinarith
  have hy2 : (y : ℤ) ^ 2 ≤ ((K : ℤ) - 1) ^ 2 := by nlinarith
  constructor <;> nlinarith

private lemma odd_val_of_isUnit_zmod_two_pow {j : ℕ} (hj : 1 ≤ j) {u : ZMod (2 ^ j)}
    (hu : IsUnit u) : Odd u.val := by
  have hcop : Nat.Coprime u.val (2 ^ j) := (ZMod.isUnit_iff_coprime u.val (2 ^ j)).mp (by simpa)
  have hcop2 : Nat.Coprime u.val 2 := hcop.coprime_dvd_right (dvd_pow_self 2 (by omega))
  refine Nat.odd_iff.mpr ?_
  have hndvd : ¬ 2 ∣ u.val := fun h ↦ by
    have := Nat.dvd_gcd h (dvd_refl 2)
    rw [hcop2.gcd_eq_one] at this; omega
  omega

private lemma eq_or_eq_add_half_of_dvd_sub {j : ℕ} (hj : 1 ≤ j) {u v : ZMod (2 ^ j)}
    (hdvd : (2 ^ (j - 1) : ℤ) ∣ ((u.val : ℤ) - (v.val : ℤ))) :
    u = v ∨ u = v + (2 ^ (j - 1) : ZMod (2 ^ j)) := by
  rcases hdvd with ⟨t, ht⟩
  have h2j : (2 ^ j : ℤ) = 2 * (2 ^ (j - 1) : ℤ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj; simp [pow_succ']
  have hcast : Int.cast (R := ZMod (2 ^ j)) ((u.val : ℤ) - (v.val : ℤ)) = u - v := by simp
  rcases Int.even_or_odd t with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · left
    have hdvd_full : ((2 ^ j : ℕ) : ℤ) ∣ (u.val : ℤ) - (v.val : ℤ) :=
      ⟨q, by push_cast; rw [ht, h2j]; ring⟩
    have hsub : u - v = 0 := by
      rw [← hcast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_full
    exact sub_eq_zero.mp hsub
  · right
    have hdvd_full : ((2 ^ j : ℕ) : ℤ) ∣ ((u.val : ℤ) - (v.val : ℤ)) - (2 ^ (j - 1) : ℤ) :=
      ⟨q, by push_cast; rw [ht, h2j]; ring⟩
    have h0 :
        Int.cast (R := ZMod (2 ^ j)) (((u.val : ℤ) - (v.val : ℤ)) - (2 ^ (j - 1) : ℤ)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_full
    have hsub : u - v = (2 ^ (j - 1) : ZMod (2 ^ j)) := by
      rw [Int.cast_sub, hcast] at h0
      have hhalf :
          Int.cast (R := ZMod (2 ^ j)) (2 ^ (j - 1) : ℤ) = (2 ^ (j - 1) : ZMod (2 ^ j)) := by
        simp
      rw [hhalf] at h0
      exact sub_eq_zero.mp h0
    exact eq_add_of_sub_eq' hsub

private lemma isUnit_of_sq_eq_isUnit {R : Type*} [CommRing R] {u c : R}
    (hc : IsUnit c) (h : u ^ 2 = c) : IsUnit u := by
  have : IsUnit (u * u) := by rwa [← sq, h]
  exact isUnit_of_mul_isUnit_left this

/-- For `3 ≤ j`, every unit (odd residue class) modulo `2 ^ j` has at most four square roots in
`ZMod (2 ^ j)`. -/
theorem card_sq_eq_odd_mod_two_pow_le_four {j : ℕ} (hj : 3 ≤ j) {c : ZMod (2 ^ j)}
    (hc : IsUnit c) :
    (Finset.univ.filter fun u : ZMod (2 ^ j) ↦ u ^ 2 = c).card ≤ 4 := by
  have hj1 : 1 ≤ j := by omega
  by_cases hempty : (Finset.univ.filter fun u : ZMod (2 ^ j) ↦ u ^ 2 = c).Nonempty
  · obtain ⟨v, hv⟩ := hempty
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hv_odd : Odd v.val := odd_val_of_isUnit_zmod_two_pow hj1 (isUnit_of_sq_eq_isUnit hc hv)
    set half : ZMod (2 ^ j) := (2 ^ (j - 1) : ZMod (2 ^ j))
    have hsub : (Finset.univ.filter fun u : ZMod (2 ^ j) ↦ u ^ 2 = c) ⊆
        ({v, v + half, -v, -v + half} : Finset (ZMod (2 ^ j))) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hu_odd : Odd u.val := odd_val_of_isUnit_zmod_two_pow hj1 (isUnit_of_sq_eq_isUnit hc hu)
      have hsq : ((u.val : ℤ) - v.val) * ((u.val : ℤ) + v.val) ≡ 0 [ZMOD (2 ^ j : ℕ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast
        simp only [ZMod.natCast_zmod_val]
        linear_combination hu - hv
      have hdvd : (2 ^ j : ℤ) ∣ ((u.val : ℤ) - v.val) * ((u.val : ℤ) + v.val) := by
        simpa using Int.modEq_zero_iff_dvd.mp hsq
      have hnotboth : ¬ ((4 : ℤ) ∣ (u.val : ℤ) - v.val ∧ (4 : ℤ) ∣ (u.val : ℤ) + v.val) := by
        rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; rcases hv_odd with ⟨kv, hkv⟩; omega
      have h2sub : (2 : ℤ) ∣ (u.val : ℤ) - v.val := by
        rcases hu_odd with ⟨ku, hku⟩; rcases hv_odd with ⟨kv, hkv⟩; exact ⟨(ku : ℤ) - kv, by omega⟩
      have h2add : (2 : ℤ) ∣ (u.val : ℤ) + v.val := by
        rcases hu_odd with ⟨ku, hku⟩; rcases hv_odd with ⟨kv, hkv⟩
        exact ⟨(ku : ℤ) + kv + 1, by omega⟩
      have h2j : (2 ^ j : ℤ) = 2 * (2 ^ (j - 1) : ℤ) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1; simp [pow_succ']
      have hcop_odd : ∀ m : ℤ, ¬ (2 : ℤ) ∣ m → IsCoprime (2 ^ (j - 1) : ℤ) m := by
        intro m hm
        refine IsCoprime.pow_left ?_
        rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact absurd ⟨r, by ring⟩ hm
        · exact ⟨-r, 1, by ring⟩
      have hor : (2 ^ (j - 1) : ℤ) ∣ (u.val : ℤ) - v.val ∨
          (2 ^ (j - 1) : ℤ) ∣ (u.val : ℤ) + v.val := by
        by_cases h4sub : (4 : ℤ) ∣ (u.val : ℤ) - v.val
        · left
          rcases h2add with ⟨m, hm⟩
          have hm_odd : ¬ (2 : ℤ) ∣ m := fun ⟨t, ht⟩ ↦ hnotboth ⟨h4sub, ⟨t, by linarith⟩⟩
          have hdvd' : (2 ^ (j - 1) : ℤ) ∣ ((u.val : ℤ) - v.val) * m := by
            rcases hdvd with ⟨q, hq⟩
            exact ⟨q, by rw [hm, h2j] at hq; linarith⟩
          exact (hcop_odd m hm_odd).dvd_of_dvd_mul_right hdvd'
        · right
          rcases h2sub with ⟨m, hm⟩
          have hm_odd : ¬ (2 : ℤ) ∣ m := fun ⟨t, ht⟩ ↦ h4sub ⟨t, by linarith⟩
          have hdvd' : (2 ^ (j - 1) : ℤ) ∣ m * ((u.val : ℤ) + v.val) := by
            rcases hdvd with ⟨q, hq⟩
            exact ⟨q, by rw [hm, h2j] at hq; linarith⟩
          exact (hcop_odd m hm_odd).dvd_of_dvd_mul_left hdvd'
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hor with hsub_dvd | hadd_dvd
      · rcases eq_or_eq_add_half_of_dvd_sub hj1 hsub_dvd with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have hneg_dvd : (2 ^ (j - 1) : ℤ) ∣ (u.val : ℤ) - ((-v).val : ℤ) := by
          have hmod : ((2 ^ j : ℕ) : ℤ) ∣ ((-v).val : ℤ) + (v.val : ℤ) := by
            rw [← Int.modEq_zero_iff_dvd, ← ZMod.intCast_eq_intCast_iff]; simp
          have hmod' : (2 ^ (j - 1) : ℤ) ∣ ((-v).val : ℤ) + (v.val : ℤ) := by
            push_cast at hmod; exact dvd_trans ⟨2, by linarith⟩ hmod
          rw [show (u.val : ℤ) - ((-v).val : ℤ) =
            ((u.val : ℤ) + (v.val : ℤ)) - (((-v).val : ℤ) + (v.val : ℤ)) by ring]
          exact dvd_sub hadd_dvd hmod'
        rcases eq_or_eq_add_half_of_dvd_sub hj1 hneg_dvd with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    calc (Finset.univ.filter fun u : ZMod (2 ^ j) ↦ u ^ 2 = c).card
        ≤ ({v, v + half, -v, -v + half} : Finset (ZMod (2 ^ j))).card := Finset.card_le_card hsub
      _ ≤ 4 := by
          calc ({v, v + half, -v, -v + half} : Finset (ZMod (2 ^ j))).card
              ≤ ({v + half, -v, -v + half} : Finset (ZMod (2 ^ j))).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ ({-v, -v + half} : Finset (ZMod (2 ^ j))).card + 1 + 1 := by
                gcongr; exact Finset.card_insert_le _ _
            _ ≤ ({-v + half} : Finset (ZMod (2 ^ j))).card + 1 + 1 + 1 := by
                gcongr; exact Finset.card_insert_le _ _
            _ = 4 := by simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty]; simp

private lemma card_range_natCast_eq_le (K j : ℕ) (u : ZMod (2 ^ j)) :
    ((Finset.range K).filter fun x : ℕ ↦ (x : ZMod (2 ^ j)) = u).card ≤ K / 2 ^ j + 1 := by
  have hcard := Finset.card_le_card_of_injOn (fun x : ℕ ↦ x / 2 ^ j)
    (s := (Finset.range K).filter fun x : ℕ ↦ (x : ZMod (2 ^ j)) = u)
    (t := Finset.range (K / 2 ^ j + 1))
    (by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx ⊢
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hx.1)))
    (by
      intro x₁ hx₁ x₂ hx₂ hdiv
      simp only [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
      dsimp only at hdiv
      have hmod : x₁ % 2 ^ j = x₂ % 2 ^ j := by
        have h1 : x₁ % 2 ^ j = u.val := by rw [← ZMod.val_natCast (n := 2 ^ j) x₁, hx₁.2]
        have h2 : x₂ % 2 ^ j = u.val := by rw [← ZMod.val_natCast (n := 2 ^ j) x₂, hx₂.2]
        rw [h1, h2]
      rw [← Nat.div_add_mod x₁ (2 ^ j), ← Nat.div_add_mod x₂ (2 ^ j), hdiv, hmod])
  simpa using hcard

private lemma card_range_sq_eq_odd_le {K j : ℕ} (hj : 3 ≤ j) {c : ZMod (2 ^ j)} (hc : IsUnit c) :
    ((Finset.range K).filter fun x : ℕ ↦ (x : ZMod (2 ^ j)) ^ 2 = c).card ≤
      4 * (K / 2 ^ j + 1) := by
  let R : Finset (ZMod (2 ^ j)) := Finset.univ.filter fun u : ZMod (2 ^ j) ↦ u ^ 2 = c
  have hsub : ((Finset.range K).filter fun x : ℕ ↦ (x : ZMod (2 ^ j)) ^ 2 = c) ⊆
      R.biUnion (fun u ↦ (Finset.range K).filter fun x : ℕ ↦ (x : ZMod (2 ^ j)) = u) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_biUnion, R, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨(x : ZMod (2 ^ j)), hx.2, hx.1, rfl⟩
  calc ((Finset.range K).filter fun x : ℕ ↦ (x : ZMod (2 ^ j)) ^ 2 = c).card
      ≤ (R.biUnion fun u ↦ (Finset.range K).filter fun x : ℕ ↦ (x : ZMod (2 ^ j)) = u).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ R, ((Finset.range K).filter fun x : ℕ ↦ (x : ZMod (2 ^ j)) = u).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ R, (K / 2 ^ j + 1) :=
        Finset.sum_le_sum fun u _ ↦ card_range_natCast_eq_le K j u
    _ = R.card * (K / 2 ^ j + 1) := by simp
    _ ≤ 4 * (K / 2 ^ j + 1) :=
        Nat.mul_le_mul_right _ (card_sq_eq_odd_mod_two_pow_le_four hj hc)

private lemma isUnit_zmod_two_pow_of_odd {j n : ℕ} (hn : Odd n) :
    IsUnit (n : ZMod (2 ^ j)) := by
  rw [ZMod.isUnit_iff_coprime]
  refine Nat.Coprime.pow_right j ?_
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  rcases hn with ⟨k, rfl⟩; omega

private lemma card_neg_pellResidual_dvd_le {d K j : ℕ} (hj : 4 ≤ j) :
    (((Finset.range K ×ˢ Finset.range K).filter fun p ↦ pellResidual d p.1 p.2 < 0).filter
      fun p ↦ 2 ^ j ∣ (-pellResidual d p.1 p.2).toNat).card ≤
      8 * K * (K / 2 ^ j) + 8 * K := by
  classical
  have hj3 : 3 ≤ j := by omega
  set T := ((Finset.range K ×ˢ Finset.range K).filter fun p ↦ pellResidual d p.1 p.2 < 0).filter
    fun p ↦ 2 ^ j ∣ (-pellResidual d p.1 p.2).toNat
  have hzmod : ∀ p ∈ T,
      (p.1 : ZMod (2 ^ j)) ^ 2 = 1 + (d : ZMod (2 ^ j)) * (p.2 : ZMod (2 ^ j)) ^ 2 := by
    intro p hp
    simp only [T, Finset.mem_filter] at hp
    have hdvd : (2 ^ j : ℤ) ∣ -pellResidual d p.1 p.2 := by
      have hcast : ((-pellResidual d p.1 p.2).toNat : ℤ) = -pellResidual d p.1 p.2 :=
        Int.toNat_of_nonneg (by omega)
      rw [← hcast]; exact_mod_cast hp.2
    have h0 : ((-pellResidual d p.1 p.2 : ℤ) : ZMod (2 ^ j)) = 0 := by
      rwa [ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [pellResidual_def] at h0; push_cast at h0; linear_combination -h0
  have h2dvd_of_mem : ∀ p ∈ T, (2 : ℤ) ∣ -pellResidual d p.1 p.2 := by
    intro p hp
    simp only [T, Finset.mem_filter] at hp
    have hcast : ((-pellResidual d p.1 p.2).toNat : ℤ) = -pellResidual d p.1 p.2 :=
      Int.toNat_of_nonneg (by omega)
    rw [← hcast]; exact_mod_cast dvd_trans (dvd_pow_self 2 (by omega)) hp.2
  have hodd_bound : (T.filter fun p ↦ Odd p.1).card ≤ 4 * K * (K / 2 ^ j + 1) := by
    let row : ℕ → Finset (ℕ × ℕ) := fun y ↦
      ((Finset.range K).filter fun x : ℕ ↦
        Odd x ∧ (x : ZMod (2 ^ j)) ^ 2 = 1 + (d : ZMod (2 ^ j)) * (y : ZMod (2 ^ j)) ^ 2).image
        (fun x ↦ (x, y))
    have hsub : (T.filter fun p ↦ Odd p.1) ⊆ (Finset.range K).biUnion row := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hmem : p ∈ Finset.range K ×ˢ Finset.range K := by
        simp only [T, Finset.mem_filter] at hp; exact hp.1.1.1
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmem
      rw [Finset.mem_biUnion]
      refine ⟨p.2, Finset.mem_range.mpr hmem.2, Finset.mem_image.mpr ?_⟩
      exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmem.1, hp.2, hzmod p hp.1⟩,
        Prod.mk.eta⟩
    calc (T.filter fun p ↦ Odd p.1).card
        ≤ ((Finset.range K).biUnion row).card := Finset.card_le_card hsub
      _ ≤ ∑ y ∈ Finset.range K, (row y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ Finset.range K, (4 * (K / 2 ^ j + 1)) := by
          refine Finset.sum_le_sum fun y _ ↦ le_trans Finset.card_image_le ?_
          set c : ZMod (2 ^ j) := 1 + (d : ZMod (2 ^ j)) * (y : ZMod (2 ^ j)) ^ 2
          by_cases hc : IsUnit c
          · exact le_trans (Finset.card_le_card fun x hx ↦ by
              simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.2⟩)
              (card_range_sq_eq_odd_le hj3 hc)
          · have hempty : ((Finset.range K).filter fun x : ℕ ↦
                Odd x ∧ (x : ZMod (2 ^ j)) ^ 2 = c) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro x _ ⟨hox, hsq⟩
              exact hc (hsq ▸ (isUnit_zmod_two_pow_of_odd hox).pow 2)
            rw [hempty, Finset.card_empty]; exact Nat.zero_le _
      _ = 4 * K * (K / 2 ^ j + 1) := by simp; ring
  have heven_bound : (T.filter fun p ↦ ¬ Odd p.1).card ≤ 4 * K * (K / 2 ^ j + 1) := by
    by_cases hd_odd : Odd d
    · obtain ⟨ud, hud⟩ := isUnit_zmod_two_pow_of_odd (j := j) hd_odd
      let col : ℕ → Finset (ℕ × ℕ) := fun x ↦
        ((Finset.range K).filter fun y : ℕ ↦
          Odd y ∧ (y : ZMod (2 ^ j)) ^ 2 =
            (ud⁻¹ : (ZMod (2 ^ j))ˣ) * ((x : ZMod (2 ^ j)) ^ 2 - 1)).image (fun y ↦ (x, y))
      have hsub : (T.filter fun p ↦ ¬ Odd p.1) ⊆ (Finset.range K).biUnion col := by
        intro p hp
        rw [Finset.mem_filter] at hp
        have hmem : p ∈ Finset.range K ×ˢ Finset.range K := by
          simp only [T, Finset.mem_filter] at hp; exact hp.1.1.1
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmem
        have heq := hzmod p hp.1
        have hysq : (p.2 : ZMod (2 ^ j)) ^ 2 =
            (ud⁻¹ : (ZMod (2 ^ j))ˣ) * ((p.1 : ZMod (2 ^ j)) ^ 2 - 1) := by
          have h1 : (ud : ZMod (2 ^ j)) * (p.2 : ZMod (2 ^ j)) ^ 2 =
              (p.1 : ZMod (2 ^ j)) ^ 2 - 1 := by rw [hud]; linear_combination -heq
          rw [← h1, ← mul_assoc, Units.inv_mul, one_mul]
        have hy_odd : Odd p.2 := by
          have h2 := h2dvd_of_mem p hp.1
          rw [pellResidual_def] at h2
          rcases Nat.not_odd_iff_even.mp hp.2 with ⟨kx, hkx⟩
          rcases hd_odd with ⟨kd, hkd⟩
          by_contra hy_nodd
          rcases Nat.not_odd_iff_even.mp hy_nodd with ⟨ky, hky⟩
          rcases h2 with ⟨t, ht⟩
          have : (1 : ℤ) = 2 * (t + (kx : ℤ) * (2 * kx) - (2 * kd + 1) * (ky : ℤ) * (2 * ky)) := by
            push_cast [hkx, hkd, hky] at ht; linarith
          omega
        rw [Finset.mem_biUnion]
        refine ⟨p.1, Finset.mem_range.mpr hmem.1, Finset.mem_image.mpr ?_⟩
        exact ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmem.2, hy_odd, hysq⟩, Prod.mk.eta⟩
      calc (T.filter fun p ↦ ¬ Odd p.1).card
          ≤ ((Finset.range K).biUnion col).card := Finset.card_le_card hsub
        _ ≤ ∑ x ∈ Finset.range K, (col x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ Finset.range K, (4 * (K / 2 ^ j + 1)) := by
            refine Finset.sum_le_sum fun x _ ↦ le_trans Finset.card_image_le ?_
            set c : ZMod (2 ^ j) := (ud⁻¹ : (ZMod (2 ^ j))ˣ) * ((x : ZMod (2 ^ j)) ^ 2 - 1)
            by_cases hc : IsUnit c
            · exact le_trans (Finset.card_le_card fun y hy ↦ by
                simp only [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.2⟩)
                (card_range_sq_eq_odd_le hj3 hc)
            · have hempty : ((Finset.range K).filter fun y : ℕ ↦
                  Odd y ∧ (y : ZMod (2 ^ j)) ^ 2 = c) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro y _ ⟨hoy, hsq⟩
                exact hc (hsq ▸ (isUnit_zmod_two_pow_of_odd hoy).pow 2)
              rw [hempty, Finset.card_empty]; exact Nat.zero_le _
        _ = 4 * K * (K / 2 ^ j + 1) := by simp; ring
    · have hempty : (T.filter fun p ↦ ¬ Odd p.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hnotodd
        have h2 := h2dvd_of_mem p hp
        rw [pellResidual_def] at h2
        rcases Nat.not_odd_iff_even.mp hnotodd with ⟨kx, hkx⟩
        rcases Nat.not_odd_iff_even.mp hd_odd with ⟨kd, hkd⟩
        rcases h2 with ⟨t, ht⟩
        have : (1 : ℤ) = 2 * (t + (kx : ℤ) * (2 * kx) - (kd : ℤ) * (p.2 : ℤ) ^ 2) := by
          push_cast [hkx, hkd] at ht; linarith
        omega
      rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  have hpart := Finset.card_filter_add_card_filter_not (s := T) (p := fun p ↦ Odd p.1)
  have hsum : 4 * K * (K / 2 ^ j + 1) + 4 * K * (K / 2 ^ j + 1) = 8 * K * (K / 2 ^ j) + 8 * K := by
    ring
  omega

private lemma eight_mul_sum_div_two_pow_le (K L : ℕ) :
    8 * ∑ j ∈ Finset.Icc 4 L, K / 2 ^ j ≤ K := by
  by_cases hL : L < 4
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero]; exact Nat.zero_le K
  · push Not at hL
    have hmul : 2 ^ L * (8 * ∑ j ∈ Finset.Icc 4 L, K / 2 ^ j) ≤ 2 ^ L * K := by
      have hsum : 2 ^ L * ∑ j ∈ Finset.Icc 4 L, K / 2 ^ j ≤
          K * ∑ j ∈ Finset.Icc 4 L, 2 ^ (L - j) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjle := (Finset.mem_Icc.mp hj).2
        have hpow : 2 ^ L = 2 ^ (L - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hjle]
        calc 2 ^ L * (K / 2 ^ j) = 2 ^ (L - j) * (2 ^ j * (K / 2 ^ j)) := by rw [hpow]; ring
          _ ≤ 2 ^ (L - j) * K := Nat.mul_le_mul_left _ (Nat.mul_div_le K (2 ^ j))
          _ = K * 2 ^ (L - j) := mul_comm _ _
      have hgeom : ∑ j ∈ Finset.Icc 4 L, 2 ^ (L - j) < 2 ^ (L - 3) := by
        have hbij : ∑ j ∈ Finset.Icc 4 L, 2 ^ (L - j) = ∑ t ∈ Finset.range (L - 3), 2 ^ t := by
          refine Finset.sum_nbij' (fun j ↦ L - j) (fun t ↦ L - t) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
          · intro t ht; simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢; omega
          · intro j hj; simp only [Finset.mem_Icc] at hj; omega
          · intro t ht; simp only [Finset.mem_range] at ht; omega
        rw [hbij]
        have hg : ∑ t ∈ Finset.range (L - 3), 2 ^ t + 1 = 2 ^ (L - 3) := by
          induction (L - 3) with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
        omega
      have h8 : 8 * 2 ^ (L - 3) = 2 ^ L := by
        rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add, show 3 + (L - 3) = L by omega]
      calc 2 ^ L * (8 * ∑ j ∈ Finset.Icc 4 L, K / 2 ^ j)
          = 8 * (2 ^ L * ∑ j ∈ Finset.Icc 4 L, K / 2 ^ j) := by ring
        _ ≤ 8 * (K * ∑ j ∈ Finset.Icc 4 L, 2 ^ (L - j)) := Nat.mul_le_mul_left 8 hsum
        _ ≤ 8 * (K * 2 ^ (L - 3)) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left K (le_of_lt hgeom))
        _ = (8 * 2 ^ (L - 3)) * K := by ring
        _ = 2 ^ L * K := by rw [h8]
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma pow_thirtytwo_le_two_pow_three_mul {K : ℕ} (hK : 64 ≤ K) :
    K ^ 32 ≤ 2 ^ (3 * K) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 32 ≤ 8 * k ^ 32 := by
      have hpow : (64 * (k + 1)) ^ 32 ≤ (65 * k) ^ 32 := Nat.pow_le_pow_left (by omega) 32
      have hnum : 65 ^ 32 ≤ 8 * 64 ^ 32 := by norm_num
      have hmul : 64 ^ 32 * (k + 1) ^ 32 ≤ 64 ^ 32 * (8 * k ^ 32) := by
        calc 64 ^ 32 * (k + 1) ^ 32 = (64 * (k + 1)) ^ 32 := by rw [mul_pow]
          _ ≤ (65 * k) ^ 32 := hpow
          _ = 65 ^ 32 * k ^ 32 := by rw [mul_pow]
          _ ≤ (8 * 64 ^ 32) * k ^ 32 := Nat.mul_le_mul_right _ hnum
          _ = 64 ^ 32 * (8 * k ^ 32) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    calc (k + 1) ^ 32 ≤ 8 * k ^ 32 := hstep
      _ ≤ 8 * 2 ^ (3 * k) := Nat.mul_le_mul_left 8 ih
      _ = 2 ^ (3 * (k + 1)) := by rw [show 3 * (k + 1) = 3 * k + 3 by ring, pow_add]; ring

/-- For `64 ≤ K` and `2 ≤ d < K ^ 2`, the sum of `2`-adic valuations of `-F(x, y)` over all
cells `(x, y) ∈ {0, …, K - 1}²` with `F(x, y) < 0` is strictly less than `7 * K ^ 2`. -/
theorem sum_valuation_neg_pellResidual_lt {d K : ℕ} (hK : 64 ≤ K) (hd : 2 ≤ d) (hdK : d < K ^ 2) :
    ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ pellResidual d p.1 p.2 < 0),
      (-pellResidual d p.1 p.2).toNat.factorization 2 < 7 * K ^ 2 := by
  set S := (Finset.range K ×ˢ Finset.range K).filter fun p ↦ pellResidual d p.1 p.2 < 0
  set L := Nat.log 2 (K ^ 4 - 1)
  have hK4_gt : 16 ≤ K ^ 4 := by
    have : 2 ^ 4 ≤ K ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  have h2L : 2 ^ L < K ^ 4 := by
    have hle : 2 ^ L ≤ K ^ 4 - 1 := Nat.pow_log_le_self 2 (by omega)
    omega
  have h8L : 8 * L < 3 * K := by
    have hpow : 2 ^ (8 * L) < 2 ^ (3 * K) := by
      calc 2 ^ (8 * L) = (2 ^ L) ^ 8 := by rw [← pow_mul, mul_comm]
        _ < (K ^ 4) ^ 8 := Nat.pow_lt_pow_left h2L (by omega)
        _ = K ^ 32 := by ring
        _ ≤ 2 ^ (3 * K) := pow_thirtytwo_le_two_pow_three_mul hK
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow
  have hv_le : ∀ p ∈ S, (-pellResidual d p.1 p.2).toNat.factorization 2 ≤ L := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have hlt := abs_pellResidual_lt hd hdK hp.1.1 hp.1.2
    have hm_pos : 0 < (-pellResidual d p.1 p.2).toNat := by omega
    have hm_lt : (-pellResidual d p.1 p.2).toNat < K ^ 4 := by
      have : ((-pellResidual d p.1 p.2).toNat : ℤ) < (K : ℤ) ^ 4 := by
        rw [Int.toNat_of_nonneg (by omega)]; linarith [neg_le_abs (pellResidual d p.1 p.2)]
      exact_mod_cast this
    exact Nat.le_log_of_pow_le (by omega)
      (le_trans (Nat.le_of_dvd hm_pos (Nat.ordProj_dvd _ 2)) (by omega))
  have hdouble : ∑ p ∈ S, (-pellResidual d p.1 p.2).toNat.factorization 2 =
      ∑ j ∈ Finset.Icc 1 L, (S.filter fun p ↦ 2 ^ j ∣ (-pellResidual d p.1 p.2).toNat).card := by
    have hterm : ∀ p ∈ S, (-pellResidual d p.1 p.2).toNat.factorization 2 =
        ∑ j ∈ Finset.Icc 1 L, if 2 ^ j ∣ (-pellResidual d p.1 p.2).toNat then 1 else 0 := by
      intro p hp
      have hm0 : (-pellResidual d p.1 p.2).toNat ≠ 0 := by
        simp only [S, Finset.mem_filter] at hp; omega
      rw [← Finset.card_filter]
      have hfilt : (Finset.Icc 1 L).filter (fun j ↦ 2 ^ j ∣ (-pellResidual d p.1 p.2).toNat) =
          Finset.Icc 1 ((-pellResidual d p.1 p.2).toNat.factorization 2) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc,
          Nat.prime_two.pow_dvd_iff_le_factorization hm0]
        have hle := hv_le p hp; omega
      rw [hfilt, Nat.card_Icc]; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.card_filter _ _).symm
  have hL3 : 3 ≤ L := Nat.le_log_of_pow_le (by omega) (by omega)
  have hsplit : Finset.Icc 1 L = Finset.Icc 1 3 ∪ Finset.Icc 4 L := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 3) (Finset.Icc 4 L) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
  have hlow : ∑ j ∈ Finset.Icc 1 3,
      (S.filter fun p ↦ 2 ^ j ∣ (-pellResidual d p.1 p.2).toNat).card ≤ 3 * K ^ 2 := by
    calc ∑ j ∈ Finset.Icc 1 3,
            (S.filter fun p ↦ 2 ^ j ∣ (-pellResidual d p.1 p.2).toNat).card
        ≤ ∑ _j ∈ Finset.Icc 1 3, K ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          calc (S.filter fun p ↦ 2 ^ j ∣ (-pellResidual d p.1 p.2).toNat).card
              ≤ S.card := Finset.card_filter_le _ _
            _ ≤ (Finset.range K ×ˢ Finset.range K).card := Finset.card_filter_le _ _
            _ = K ^ 2 := by simp [sq]
      _ = 3 * K ^ 2 := by simp
  have hhigh : ∑ j ∈ Finset.Icc 4 L,
      (S.filter fun p ↦ 2 ^ j ∣ (-pellResidual d p.1 p.2).toNat).card ≤ K ^ 2 + 8 * K * L := by
    calc ∑ j ∈ Finset.Icc 4 L,
            (S.filter fun p ↦ 2 ^ j ∣ (-pellResidual d p.1 p.2).toNat).card
        ≤ ∑ j ∈ Finset.Icc 4 L, (8 * K * (K / 2 ^ j) + 8 * K) :=
          Finset.sum_le_sum fun j hj ↦ card_neg_pellResidual_dvd_le (Finset.mem_Icc.mp hj).1
      _ = K * (8 * ∑ j ∈ Finset.Icc 4 L, K / 2 ^ j) + (Finset.Icc 4 L).card * (8 * K) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]; ring
      _ ≤ K * K + L * (8 * K) := by
          have h1 := Nat.mul_le_mul_left K (eight_mul_sum_div_two_pow_le K L)
          have h2 : (Finset.Icc 4 L).card ≤ L := by rw [Nat.card_Icc]; omega
          have h3 := Nat.mul_le_mul_right (8 * K) h2
          omega
      _ = K ^ 2 + 8 * K * L := by ring
  rw [hdouble, hsplit, Finset.sum_union hdisj]
  have h8KL : 8 * K * L < 3 * K ^ 2 := by
    calc 8 * K * L = K * (8 * L) := by ring
      _ < K * (3 * K) := Nat.mul_lt_mul_of_pos_left h8L (by omega)
      _ = 3 * K ^ 2 := by ring
  omega

/-- For `64 ≤ K` and `2 ≤ d < K ^ 2`, the combined weighted valuation error for `x + 2 * K * y`
is strictly less than `(2 * K) ^ 4`. -/
theorem eta_combined_lt_two_mul_pow_four {d K : ℕ} (hK : 64 ≤ K) (hd : 2 ≤ d) (hdK : d < K ^ 2) :
    ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ pellResidual d p.1 p.2 < 0),
      (p.1 + 2 * K * p.2) * (-pellResidual d p.1 p.2).toNat.factorization 2 < (2 * K) ^ 4 := by
  set S := (Finset.range K ×ˢ Finset.range K).filter fun p ↦ pellResidual d p.1 p.2 < 0
  have hle : ∑ p ∈ S, (p.1 + 2 * K * p.2) * (-pellResidual d p.1 p.2).toNat.factorization 2 ≤
      2 * K ^ 2 * ∑ p ∈ S, (-pellResidual d p.1 p.2).toNat.factorization 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hlt := Nat.mul_lt_mul_of_pos_left (sum_valuation_neg_pellResidual_lt hK hd hdK)
    (by nlinarith : 0 < 2 * K ^ 2)
  exact lt_of_le_of_lt hle (lt_trans hlt (by nlinarith : 2 * K ^ 2 * (7 * K ^ 2) < (2 * K) ^ 4))

/-- For `64 ≤ K` and `2 ≤ d < K ^ 2`, the first-coordinate weighted valuation error for `x`
is strictly less than `(2 * K) ^ 3`. -/
theorem eta_fst_lt_two_mul_pow_three {d K : ℕ} (hK : 64 ≤ K) (hd : 2 ≤ d) (hdK : d < K ^ 2) :
    ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ pellResidual d p.1 p.2 < 0),
      p.1 * (-pellResidual d p.1 p.2).toNat.factorization 2 < (2 * K) ^ 3 := by
  set S := (Finset.range K ×ˢ Finset.range K).filter fun p ↦ pellResidual d p.1 p.2 < 0
  have hle : ∑ p ∈ S, p.1 * (-pellResidual d p.1 p.2).toNat.factorization 2 ≤
      K * ∑ p ∈ S, (-pellResidual d p.1 p.2).toNat.factorization 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact Nat.mul_le_mul_right _ (le_of_lt hp.1.1)
  have hlt := Nat.mul_lt_mul_of_pos_left (sum_valuation_neg_pellResidual_lt hK hd hdK)
    (by omega : 0 < K)
  exact lt_of_le_of_lt hle (lt_trans hlt (by nlinarith : K * (7 * K ^ 2) < (2 * K) ^ 3))

/-- For `64 ≤ K` and `2 ≤ d < K ^ 2`, the second-coordinate weighted valuation error for `y`
is strictly less than `(2 * K) ^ 3`. -/
theorem eta_snd_lt_two_mul_pow_three {d K : ℕ} (hK : 64 ≤ K) (hd : 2 ≤ d) (hdK : d < K ^ 2) :
    ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ pellResidual d p.1 p.2 < 0),
      p.2 * (-pellResidual d p.1 p.2).toNat.factorization 2 < (2 * K) ^ 3 := by
  set S := (Finset.range K ×ˢ Finset.range K).filter fun p ↦ pellResidual d p.1 p.2 < 0
  have hle : ∑ p ∈ S, p.2 * (-pellResidual d p.1 p.2).toNat.factorization 2 ≤
      K * ∑ p ∈ S, (-pellResidual d p.1 p.2).toNat.factorization 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact Nat.mul_le_mul_right _ (le_of_lt hp.1.2)
  have hlt := Nat.mul_lt_mul_of_pos_left (sum_valuation_neg_pellResidual_lt hK hd hdK)
    (by omega : 0 < K)
  exact lt_of_le_of_lt hle (lt_trans hlt (by nlinarith : K * (7 * K ^ 2) < (2 * K) ^ 3))

private lemma pow_four_le_two_pow_two_mul_succ {K : ℕ} (hK : 3 ≤ K) :
    K ^ 4 ≤ 2 ^ (2 * K + 1) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 4 ≤ 4 * k ^ 4 := by
      have hpow : (3 * (k + 1)) ^ 4 ≤ (4 * k) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have hmul : 3 ^ 4 * (k + 1) ^ 4 ≤ 3 ^ 4 * (4 * k ^ 4) := by
        calc 3 ^ 4 * (k + 1) ^ 4 = (3 * (k + 1)) ^ 4 := by rw [mul_pow]
          _ ≤ (4 * k) ^ 4 := hpow
          _ = 4 ^ 4 * k ^ 4 := by rw [mul_pow]
          _ ≤ (3 ^ 4 * 4) * k ^ 4 := Nat.mul_le_mul_right _ (by norm_num)
          _ = 3 ^ 4 * (4 * k ^ 4) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by norm_num)
    calc (k + 1) ^ 4 ≤ 4 * k ^ 4 := hstep
      _ ≤ 4 * 2 ^ (2 * k + 1) := Nat.mul_le_mul_left 4 ih
      _ = 2 ^ (2 * (k + 1) + 1) := by
          rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add]; ring

/-- Small-box remark (`w = K ^ 6`): for every `3 ≤ K` and `2 ≤ d < K ^ 2`, the combined weighted
valuation error for `x + 2 * K * y` is strictly less than `K ^ 6`. -/
theorem eta_combined_lt_pow_six {d K : ℕ} (hK : 3 ≤ K) (hd : 2 ≤ d) (hdK : d < K ^ 2) :
    ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ pellResidual d p.1 p.2 < 0),
      (p.1 + 2 * K * p.2) * (-pellResidual d p.1 p.2).toNat.factorization 2 < K ^ 6 := by
  set S := (Finset.range K ×ˢ Finset.range K).filter fun p ↦ pellResidual d p.1 p.2 < 0
  have hv_le : ∀ p ∈ S, (-pellResidual d p.1 p.2).toNat.factorization 2 ≤ 2 * K := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have hlt := abs_pellResidual_lt hd hdK hp.1.1 hp.1.2
    have hm_pos : 0 < (-pellResidual d p.1 p.2).toNat := by omega
    have hm_lt : (-pellResidual d p.1 p.2).toNat < K ^ 4 := by
      have : ((-pellResidual d p.1 p.2).toNat : ℤ) < (K : ℤ) ^ 4 := by
        rw [Int.toNat_of_nonneg (by omega)]; linarith [neg_le_abs (pellResidual d p.1 p.2)]
      exact_mod_cast this
    have hpow_lt : 2 ^ ((-pellResidual d p.1 p.2).toNat.factorization 2) < 2 ^ (2 * K + 1) :=
      lt_of_le_of_lt (Nat.le_of_dvd hm_pos (Nat.ordProj_dvd _ 2))
        (lt_of_lt_of_le hm_lt (pow_four_le_two_pow_two_mul_succ hK))
    have hlt' := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_lt
    omega
  have hsum_box : ∑ p ∈ Finset.range K ×ˢ Finset.range K, (p.1 + 2 * K * p.2) =
      (2 * K + 1) * boxWeightSum K := by
    rw [Finset.sum_product]
    simp_rw [Finset.sum_add_distrib]
    rw [sum_box_fst]
    have h2 : ∑ _x ∈ Finset.range K, ∑ y ∈ Finset.range K, 2 * K * y =
        2 * K * boxWeightSum K := by
      trans ∑ _x ∈ Finset.range K, (2 * K * ∑ y ∈ Finset.range K, y)
      · exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      · rw [← Finset.mul_sum, sum_box_snd]
    rw [h2]; ring
  have hdvd2 : 2 ∣ K ^ 2 * (K - 1) := by
    simpa [sq, mul_assoc] using dvd_mul_of_dvd_right (Nat.even_mul_pred_self K).two_dvd K
  have hbound : ∑ p ∈ S, (p.1 + 2 * K * p.2) * (-pellResidual d p.1 p.2).toNat.factorization 2 ≤
      (2 * K + 1) * K ^ 3 * (K - 1) := by
    calc ∑ p ∈ S, (p.1 + 2 * K * p.2) * (-pellResidual d p.1 p.2).toNat.factorization 2
        ≤ ∑ p ∈ S, (p.1 + 2 * K * p.2) * (2 * K) :=
          Finset.sum_le_sum fun p hp ↦ Nat.mul_le_mul_left _ (hv_le p hp)
      _ ≤ ∑ p ∈ Finset.range K ×ˢ Finset.range K, (p.1 + 2 * K * p.2) * (2 * K) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = (∑ p ∈ Finset.range K ×ˢ Finset.range K, (p.1 + 2 * K * p.2)) * (2 * K) :=
          (Finset.sum_mul _ _ _).symm
      _ = (2 * K + 1) * K * (2 * (K ^ 2 * (K - 1) / 2)) := by
          rw [hsum_box, boxWeightSum_def]; ring
      _ = (2 * K + 1) * K ^ 3 * (K - 1) := by rw [Nat.mul_div_cancel' hdvd2]; ring
  have hquad : (2 * K + 1) * (K - 1) < K ^ 3 := by
    have : K - 1 + 1 = K := by omega
    nlinarith
  have hlt : (2 * K + 1) * K ^ 3 * (K - 1) < K ^ 6 := by
    calc (2 * K + 1) * K ^ 3 * (K - 1) = K ^ 3 * ((2 * K + 1) * (K - 1)) := by ring
      _ < K ^ 3 * K ^ 3 := Nat.mul_lt_mul_of_pos_left hquad (by positivity)
      _ = K ^ 6 := by ring
  exact lt_of_le_of_lt hbound hlt

/-! ### Forming repeated digits by division -/

/-- The cell-packing sum `∑_{x, y < K} Qx ^ x * Qy ^ y * D x y`. -/
def cellPacking (K Qx Qy : ℕ) (D : ℕ → ℕ → ℕ) : ℕ :=
  ∑ x ∈ Finset.range K, ∑ y ∈ Finset.range K, Qx ^ x * Qy ^ y * D x y

/-- Definitional expansion of `cellPacking`. -/
theorem cellPacking_def (K Qx Qy : ℕ) (D : ℕ → ℕ → ℕ) :
    cellPacking K Qx Qy D =
      ∑ x ∈ Finset.range K, ∑ y ∈ Finset.range K, Qx ^ x * Qy ^ y * D x y := by rfl

private lemma geom_sum_mul_sub_one_add_one {B : ℕ} (hB : 1 ≤ B) (r : ℕ) :
    1 + (B - 1) * ∑ i ∈ Finset.range r, B ^ i = B ^ r := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih, pow_succ]
    have : (B - 1) * B ^ n = B ^ n * B - B ^ n := by rw [Nat.sub_mul, one_mul, mul_comm]
    have hle : B ^ n ≤ B ^ n * B := Nat.le_mul_of_pos_right _ (by omega)
    omega

private lemma geom_sum_mul_sub_one {B : ℕ} (hB : 1 ≤ B) (r : ℕ) :
    (∑ i ∈ Finset.range r, B ^ i * (B - 1)) = B ^ r - 1 := by
  have h := geom_sum_mul_sub_one_add_one hB r
  rw [← Finset.sum_mul, mul_comm]; omega

/-- Injectivity of the repeated-digit position map `(x, y, i) ↦ x * K + y + i * K ^ 2` for
`x, y < K`. -/
theorem repeated_pos_inj {K : ℕ} {x₁ y₁ i₁ x₂ y₂ i₂ : ℕ}
    (hx₁ : x₁ < K) (hy₁ : y₁ < K) (hx₂ : x₂ < K) (hy₂ : y₂ < K)
    (h : x₁ * K + y₁ + i₁ * K ^ 2 = x₂ * K + y₂ + i₂ * K ^ 2) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ i₁ = i₂ := by
  have hK : 0 < K := by omega
  have hK2 : 0 < K ^ 2 := by positivity
  have hlt₁ : x₁ * K + y₁ < K ^ 2 := by nlinarith
  have hlt₂ : x₂ * K + y₂ < K ^ 2 := by nlinarith
  have hi : i₁ = i₂ := by
    have h1 := congrArg (· / K ^ 2) h
    rw [Nat.add_mul_div_right _ _ hK2, Nat.add_mul_div_right _ _ hK2,
      Nat.div_eq_of_lt hlt₁, Nat.div_eq_of_lt hlt₂, zero_add, zero_add] at h1
    exact h1
  subst hi
  have hxy : x₁ * K + y₁ = x₂ * K + y₂ := by omega
  have hx : x₁ = x₂ := by
    have h1 := congrArg (· / K) hxy
    rw [add_comm (x₁ * K), add_comm (x₂ * K),
      Nat.add_mul_div_right _ _ hK, Nat.add_mul_div_right _ _ hK,
      Nat.div_eq_of_lt hy₁, Nat.div_eq_of_lt hy₂, zero_add, zero_add] at h1
    exact h1
  subst hx
  exact ⟨rfl, by omega, rfl⟩

/-- Upper bound on repeated-digit positions: for `x, y < K` and `i < x + C * y`,
`x * K + y + i * K ^ 2 < (C + 1) * K ^ 3`. -/
theorem repeated_pos_lt {K C x y i : ℕ} (hx : x < K) (hy : y < K) (hi : i < x + C * y) :
    x * K + y + i * K ^ 2 < (C + 1) * K ^ 3 := by
  have hxy : x * K + y < K ^ 2 := by nlinarith
  have h2 : x + C * y ≤ (C + 1) * (K - 1) := by
    have : x ≤ K - 1 := by omega
    have : y ≤ K - 1 := by omega
    nlinarith
  have h3 : (i + 1) * K ^ 2 ≤ (C + 1) * (K - 1) * K ^ 2 :=
    Nat.mul_le_mul_right (K ^ 2) (le_trans hi h2)
  have h4 : (C + 1) * (K - 1) * K ^ 2 ≤ (C + 1) * K ^ 3 := by
    have : (K - 1) * K ^ 2 ≤ K ^ 3 := by
      calc (K - 1) * K ^ 2 ≤ K * K ^ 2 := Nat.mul_le_mul_right _ (Nat.sub_le K 1)
        _ = K ^ 3 := by ring
    calc (C + 1) * (K - 1) * K ^ 2 = (C + 1) * ((K - 1) * K ^ 2) := by ring
      _ ≤ (C + 1) * K ^ 3 := Nat.mul_le_mul_left _ this
  calc x * K + y + i * K ^ 2 < K ^ 2 + i * K ^ 2 := by omega
    _ = (i + 1) * K ^ 2 := by ring
    _ ≤ (C + 1) * K ^ 3 := le_trans h3 h4

/-- Dividing `cellPacking K (q ^ (K + K ^ 2)) (q ^ (1 + C * K ^ 2)) D` by `q ^ (K ^ 2) - 1`
produces `x + C * y` copies of each base-`q` digit `D x y` at distinct positions
`x * K + y + i * K ^ 2`. -/
theorem cellPacking_div_eq_repeated_sum {K q C : ℕ} {D : ℕ → ℕ → ℕ}
    (hq : 2 ≤ q) (hD : ∀ x < K, ∀ y < K, D x y < q)
    (hnot : ∃ x < K, ∃ y < K, D x y < q - 1) :
    cellPacking K (q ^ (K + K ^ 2)) (q ^ (1 + C * K ^ 2)) D / (q ^ (K ^ 2) - 1) =
      ∑ x ∈ Finset.range K, ∑ y ∈ Finset.range K, ∑ i ∈ Finset.range (x + C * y),
        q ^ (x * K + y + i * K ^ 2) * D x y := by
  obtain ⟨x₀, hx₀, y₀, hy₀, hD₀⟩ := hnot
  have hKpos : 1 ≤ K := by omega
  have hqK2 : 2 ≤ q ^ (K ^ 2) := le_trans hq (le_self_pow₀ (by omega) (by positivity))
  have hdiv_pos : 0 < q ^ (K ^ 2) - 1 := by omega
  set R := ∑ x ∈ Finset.range K, ∑ y ∈ Finset.range K, q ^ (x * K + y) * D x y
  set Q := ∑ x ∈ Finset.range K, ∑ y ∈ Finset.range K, ∑ i ∈ Finset.range (x + C * y),
    q ^ (x * K + y + i * K ^ 2) * D x y
  have hdecomp : cellPacking K (q ^ (K + K ^ 2)) (q ^ (1 + C * K ^ 2)) D =
      R + (q ^ (K ^ 2) - 1) * Q := by
    rw [cellPacking_def]
    simp only [Q, R, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hexp : (q ^ (K + K ^ 2)) ^ x * (q ^ (1 + C * K ^ 2)) ^ y =
        q ^ (x * K + y) * (q ^ (K ^ 2)) ^ (x + C * y) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add]; congr 1; ring
    rw [hexp, ← geom_sum_mul_sub_one_add_one (by omega : 1 ≤ q ^ (K ^ 2)) (x + C * y),
      mul_add, add_mul, mul_one]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, pow_add]; ring
  have hR_lt : R < q ^ (K ^ 2) - 1 := by
    have hsum_all : ∑ p ∈ Finset.range K ×ˢ Finset.range K, q ^ (p.1 * K + p.2) * (q - 1) =
        q ^ (K ^ 2) - 1 := by
      have hbij : ∑ p ∈ Finset.range K ×ˢ Finset.range K, q ^ (p.1 * K + p.2) * (q - 1) =
          ∑ t ∈ Finset.range (K ^ 2), q ^ t * (q - 1) := by
        refine Finset.sum_nbij' (fun p ↦ p.1 * K + p.2) (fun t ↦ (t / K, t % K))
          ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro p hp; simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; nlinarith
        · intro t ht; simp only [Finset.mem_product, Finset.mem_range] at ht ⊢
          exact ⟨(Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [sq] using ht),
            Nat.mod_lt t (by omega)⟩
        · intro p hp; simp only [Finset.mem_product, Finset.mem_range] at hp
          ext
          · dsimp only
            rw [add_comm (p.1 * K), Nat.add_mul_div_right _ _ (by omega),
              Nat.div_eq_of_lt hp.2, zero_add]
          · dsimp only
            rw [add_comm (p.1 * K), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.2]
        · intro t _; dsimp only; rw [mul_comm (t / K), Nat.div_add_mod]
      rw [hbij, geom_sum_mul_sub_one (by omega)]
    have hR_prod : R = ∑ p ∈ Finset.range K ×ˢ Finset.range K, q ^ (p.1 * K + p.2) * D p.1 p.2 :=
      (Finset.sum_product (s := Finset.range K) (t := Finset.range K)
        (f := fun p : ℕ × ℕ ↦ q ^ (p.1 * K + p.2) * D p.1 p.2)).symm
    rw [hR_prod, ← hsum_all]
    refine Finset.sum_lt_sum ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      exact Nat.mul_le_mul_left _ (by have := hD p.1 hp.1 p.2 hp.2; omega)
    · exact ⟨(x₀, y₀), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx₀,
        Finset.mem_range.mpr hy₀⟩, Nat.mul_lt_mul_of_pos_left hD₀ (by positivity)⟩
  rw [hdecomp, Nat.add_mul_div_left _ _ hdiv_pos, Nat.div_eq_of_lt hR_lt, zero_add]

/-- The quotient in `cellPacking_div_eq_repeated_sum` is strictly less than
`q ^ ((C + 1) * K ^ 3)`. -/
theorem cellPacking_div_lt {K q C : ℕ} {D : ℕ → ℕ → ℕ}
    (hq : 2 ≤ q) (hD : ∀ x < K, ∀ y < K, D x y < q)
    (hnot : ∃ x < K, ∃ y < K, D x y < q - 1) :
    cellPacking K (q ^ (K + K ^ 2)) (q ^ (1 + C * K ^ 2)) D / (q ^ (K ^ 2) - 1) <
      q ^ ((C + 1) * K ^ 3) := by
  rw [cellPacking_div_eq_repeated_sum hq hD hnot]
  let T := (Finset.range K ×ˢ Finset.range K).sigma fun p ↦ Finset.range (p.1 + C * p.2)
  let pos : (Σ _ : ℕ × ℕ, ℕ) → ℕ := fun t ↦ t.1.1 * K + t.1.2 + t.2 * K ^ 2
  have hsum_eq :
      (∑ x ∈ Finset.range K, ∑ y ∈ Finset.range K, ∑ i ∈ Finset.range (x + C * y),
        q ^ (x * K + y + i * K ^ 2) * D x y) =
      ∑ t ∈ T, q ^ pos t * D t.1.1 t.1.2 := by
    calc (∑ x ∈ Finset.range K, ∑ y ∈ Finset.range K, ∑ i ∈ Finset.range (x + C * y),
            q ^ (x * K + y + i * K ^ 2) * D x y)
        = ∑ p ∈ Finset.range K ×ˢ Finset.range K, ∑ i ∈ Finset.range (p.1 + C * p.2),
            q ^ (p.1 * K + p.2 + i * K ^ 2) * D p.1 p.2 :=
          (Finset.sum_product (s := Finset.range K) (t := Finset.range K)
            (f := fun p : ℕ × ℕ ↦ ∑ i ∈ Finset.range (p.1 + C * p.2),
              q ^ (p.1 * K + p.2 + i * K ^ 2) * D p.1 p.2)).symm
      _ = ∑ t ∈ T, q ^ pos t * D t.1.1 t.1.2 :=
          (Finset.sum_sigma (s := Finset.range K ×ˢ Finset.range K)
            (t := fun p ↦ Finset.range (p.1 + C * p.2))
            (f := fun t ↦ q ^ pos t * D t.1.1 t.1.2)).symm
  rw [hsum_eq]
  have hle1 : ∑ t ∈ T, q ^ pos t * D t.1.1 t.1.2 ≤ ∑ t ∈ T, q ^ pos t * (q - 1) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    simp only [T, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at ht
    exact Nat.mul_le_mul_left _ (by have := hD t.1.1 ht.1.1 t.1.2 ht.1.2; omega)
  have hinj : Set.InjOn pos T := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at ht₁ ht₂
    obtain ⟨hx, hy, hi⟩ := repeated_pos_inj ht₁.1.1 ht₁.1.2 ht₂.1.1 ht₂.1.2 heq
    have hp : t₁.1 = t₂.1 := Prod.ext hx hy
    exact Sigma.ext hp (by cases t₁; cases t₂; simp only at hp hi; subst hp; simpa using hi)
  have hsub : T.image pos ⊆ Finset.range ((C + 1) * K ^ 3) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
    simp only [T, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at ht
    exact Finset.mem_range.mpr (repeated_pos_lt ht.1.1 ht.1.2 ht.2)
  have hle2 : ∑ t ∈ T, q ^ pos t * (q - 1) ≤
      ∑ p ∈ Finset.range ((C + 1) * K ^ 3), q ^ p * (q - 1) := by
    rw [← Finset.sum_image (f := fun p ↦ q ^ p * (q - 1)) hinj]
    exact Finset.sum_le_sum_of_subset hsub
  have hgeom := geom_sum_mul_sub_one (B := q) (by omega) ((C + 1) * K ^ 3)
  have hqpow : 1 ≤ q ^ ((C + 1) * K ^ 3) := Nat.one_le_pow _ q (by omega)
  omega

/-- Transposed coordinate-stride variant (`Qx = q`, `Qy = q ^ (K + K ^ 2)`): dividing
`cellPacking K q (q ^ (K + K ^ 2)) D` by `q ^ (K ^ 2) - 1` produces `y` copies of each digit
`D x y` at distinct positions `y * K + x + i * K ^ 2`. -/
theorem cellPacking_transpose_div_eq_repeated_sum {K q : ℕ} {D : ℕ → ℕ → ℕ}
    (hq : 2 ≤ q) (hD : ∀ x < K, ∀ y < K, D x y < q)
    (hnot : ∃ x < K, ∃ y < K, D x y < q - 1) :
    cellPacking K q (q ^ (K + K ^ 2)) D / (q ^ (K ^ 2) - 1) =
      ∑ x ∈ Finset.range K, ∑ y ∈ Finset.range K, ∑ i ∈ Finset.range y,
        q ^ (y * K + x + i * K ^ 2) * D x y := by
  let D' : ℕ → ℕ → ℕ := fun y x ↦ D x y
  have hpack : cellPacking K q (q ^ (K + K ^ 2)) D =
      cellPacking K (q ^ (K + K ^ 2)) (q ^ (1 + 0 * K ^ 2)) D' := by
    rw [cellPacking_def, cellPacking_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    simp [D', mul_comm]
  have hD' : ∀ y < K, ∀ x < K, D' y x < q := fun y hy x hx ↦ hD x hx y hy
  have hnot' : ∃ y < K, ∃ x < K, D' y x < q - 1 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hnot; exact ⟨y, hy, x, hx, hxy⟩
  rw [hpack, cellPacking_div_eq_repeated_sum hq hD' hnot', Finset.sum_comm]
  simp [D']

/-- The quotient in `cellPacking_transpose_div_eq_repeated_sum` is strictly less than
`q ^ (K ^ 3)`. -/
theorem cellPacking_transpose_div_lt {K q : ℕ} {D : ℕ → ℕ → ℕ}
    (hq : 2 ≤ q) (hD : ∀ x < K, ∀ y < K, D x y < q)
    (hnot : ∃ x < K, ∃ y < K, D x y < q - 1) :
    cellPacking K q (q ^ (K + K ^ 2)) D / (q ^ (K ^ 2) - 1) < q ^ (K ^ 3) := by
  let D' : ℕ → ℕ → ℕ := fun y x ↦ D x y
  have hpack : cellPacking K q (q ^ (K + K ^ 2)) D =
      cellPacking K (q ^ (K + K ^ 2)) (q ^ (1 + 0 * K ^ 2)) D' := by
    rw [cellPacking_def, cellPacking_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    simp [D', mul_comm]
  have hD' : ∀ y < K, ∀ x < K, D' y x < q := fun y hy x hx ↦ hD x hx y hy
  have hnot' : ∃ y < K, ∃ x < K, D' y x < q - 1 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hnot; exact ⟨y, hy, x, hx, hxy⟩
  rw [hpack]
  simpa using cellPacking_div_lt (C := 0) hq hD' hnot'

/-! ### Base-`κ` binary digit-conversion identity -/

/-- Reinterpreting the binary digits of `m` as base-`κ` digits:
`D_κ(m) = ∑ j ∈ Finset.equivBitIndices m, κ ^ j`. -/
def baseConvertFromBinary (κ m : ℕ) : ℕ :=
  ∑ j ∈ Finset.equivBitIndices m, κ ^ j

/-- Definitional expansion of `baseConvertFromBinary`. -/
theorem baseConvertFromBinary_def (κ m : ℕ) :
    baseConvertFromBinary κ m = ∑ j ∈ Finset.equivBitIndices m, κ ^ j := by rfl

private lemma div_two_pow_eq_sum_filter_equivBitIndices (m k : ℕ) :
    m / 2 ^ k = ∑ j ∈ (Finset.equivBitIndices m).filter (k ≤ ·), 2 ^ (j - k) := by
  have hm : m = ∑ j ∈ Finset.equivBitIndices m, 2 ^ j :=
    (Finset.equivBitIndices.symm_apply_apply m).symm
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.equivBitIndices m) (k ≤ ·) (2 ^ ·)
  have hlo : ∑ j ∈ (Finset.equivBitIndices m).filter (fun j ↦ ¬ k ≤ j), 2 ^ j < 2 ^ k := by
    have hsub : (Finset.equivBitIndices m).filter (fun j ↦ ¬ k ≤ j) ⊆ Finset.range k := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
    have hle := Finset.sum_le_sum_of_subset (f := fun j ↦ 2 ^ j) hsub
    have hg : ∑ j ∈ Finset.range k, 2 ^ j = 2 ^ k - 1 := by
      simpa using geom_sum_mul_sub_one (B := 2) (by omega) k
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega
  have hhi : ∑ j ∈ (Finset.equivBitIndices m).filter (k ≤ ·), 2 ^ j =
      2 ^ k * ∑ j ∈ (Finset.equivBitIndices m).filter (k ≤ ·), 2 ^ (j - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← pow_add, Nat.add_sub_of_le (Finset.mem_filter.mp hj).2]
  have hm' : m = (∑ j ∈ (Finset.equivBitIndices m).filter (fun j ↦ ¬ k ≤ j), 2 ^ j) +
      2 ^ k * ∑ j ∈ (Finset.equivBitIndices m).filter (k ≤ ·), 2 ^ (j - k) := by
    rw [← hhi, add_comm, hsplit, ← hm]
  conv_lhs => rw [hm']
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add]

private lemma baseConvert_term_identity {κ : ℕ} (hκ : 2 ≤ κ) (j : ℕ) :
    (κ - 2) * ∑ k ∈ Finset.range (j + 1), 2 ^ (j - k) * κ ^ k + 2 * 2 ^ j = κ * κ ^ j := by
  induction j with
  | zero => simp; omega
  | succ n ih =>
    have hsplit : ∑ k ∈ Finset.range (n + 2), 2 ^ (n + 1 - k) * κ ^ k =
        2 * (∑ k ∈ Finset.range (n + 1), 2 ^ (n - k) * κ ^ k) + κ ^ (n + 1) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]; ring
    rw [hsplit, mul_add]
    have h1 : (κ - 2) * (2 * ∑ k ∈ Finset.range (n + 1), 2 ^ (n - k) * κ ^ k) + 2 * 2 ^ (n + 1) =
        2 * ((κ - 2) * (∑ k ∈ Finset.range (n + 1), 2 ^ (n - k) * κ ^ k) + 2 * 2 ^ n) := by
      rw [pow_succ]; ring
    calc (κ - 2) * (2 * ∑ k ∈ Finset.range (n + 1), 2 ^ (n - k) * κ ^ k) +
            (κ - 2) * κ ^ (n + 1) + 2 * 2 ^ (n + 1)
        = ((κ - 2) * (2 * ∑ k ∈ Finset.range (n + 1), 2 ^ (n - k) * κ ^ k) +
            2 * 2 ^ (n + 1)) + (κ - 2) * κ ^ (n + 1) := by ring
      _ = 2 * (κ * κ ^ n) + (κ - 2) * κ ^ (n + 1) := by rw [h1, ih]
      _ = (2 + (κ - 2)) * κ ^ (n + 1) := by rw [pow_succ]; ring
      _ = κ * κ ^ (n + 1) := by rw [Nat.add_sub_of_le hκ]

private lemma baseConvertFromBinary_add_identity {κ m : ℕ} (hκ : 3 ≤ κ) :
    (κ - 2) * ∑ k ∈ Finset.range (Nat.log 2 m + 1), (m / 2 ^ k) * κ ^ k + 2 * m =
      κ * baseConvertFromBinary κ m := by
  have hm : m = ∑ j ∈ Finset.equivBitIndices m, 2 ^ j :=
    (Finset.equivBitIndices.symm_apply_apply m).symm
  have hsub : Finset.equivBitIndices m ⊆ Finset.range (Nat.log 2 m + 1) := by
    intro j hj
    simp only [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices] at hj
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.le_log_of_pow_le (by omega) (Nat.ge_two_pow_of_testBit hj)
  have hswap : ∑ k ∈ Finset.range (Nat.log 2 m + 1), (m / 2 ^ k) * κ ^ k =
      ∑ j ∈ Finset.equivBitIndices m, ∑ k ∈ Finset.range (j + 1), 2 ^ (j - k) * κ ^ k := by
    calc ∑ k ∈ Finset.range (Nat.log 2 m + 1), (m / 2 ^ k) * κ ^ k
        = ∑ k ∈ Finset.range (Nat.log 2 m + 1),
            ∑ j ∈ (Finset.equivBitIndices m).filter (k ≤ ·), 2 ^ (j - k) * κ ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [div_two_pow_eq_sum_filter_equivBitIndices, Finset.sum_mul]
      _ = ∑ k ∈ Finset.range (Nat.log 2 m + 1),
            ∑ j ∈ Finset.equivBitIndices m, if k ≤ j then 2 ^ (j - k) * κ ^ k else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_filter]
      _ = ∑ j ∈ Finset.equivBitIndices m,
            ∑ k ∈ Finset.range (Nat.log 2 m + 1), if k ≤ j then 2 ^ (j - k) * κ ^ k else 0 :=
          Finset.sum_comm
      _ = ∑ j ∈ Finset.equivBitIndices m,
            ∑ k ∈ Finset.range (j + 1), 2 ^ (j - k) * κ ^ k := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range (Nat.log 2 m + 1)).filter (· ≤ j) = Finset.range (j + 1) := by
            ext k
            have hjlt : j < Nat.log 2 m + 1 := Finset.mem_range.mp (hsub hj)
            simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt]
  rw [hswap, baseConvertFromBinary_def, Finset.mul_sum, Finset.mul_sum]
  conv_lhs => enter [2, 2]; rw [hm]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ baseConvert_term_identity (by omega) j

/-- For `3 ≤ κ` and every `m : ℕ`, `2 * m ≤ κ * baseConvertFromBinary κ m`, so the subtraction
in `baseConvertFromBinary_sum_div_identity` is exact. -/
theorem two_mul_le_mul_baseConvertFromBinary {κ m : ℕ} (hκ : 3 ≤ κ) :
    2 * m ≤ κ * baseConvertFromBinary κ m := by
  have h := baseConvertFromBinary_add_identity (m := m) hκ; omega

/-- Base-`κ` binary digit-conversion identity: for `3 ≤ κ`,
`(κ - 2) * ∑_{k ≤ Nat.log 2 m} (m / 2 ^ k) * κ ^ k = κ * baseConvertFromBinary κ m - 2 * m`. -/
theorem baseConvertFromBinary_sum_div_identity {κ m : ℕ} (hκ : 3 ≤ κ) :
    (κ - 2) * ∑ k ∈ Finset.range (Nat.log 2 m + 1), (m / 2 ^ k) * κ ^ k =
      κ * baseConvertFromBinary κ m - 2 * m := by
  have h := baseConvertFromBinary_add_identity (m := m) hκ; omega

/-- For `3 ≤ κ` and `m.popcount < κ - 1`, the binary Hamming weight of `m` equals
`baseConvertFromBinary κ m % (κ - 1)`. -/
theorem popcount_eq_baseConvertFromBinary_mod {κ m : ℕ} (hκ : 3 ≤ κ)
    (hbound : m.popcount < κ - 1) :
    m.popcount = baseConvertFromBinary κ m % (κ - 1) := by
  have hmod1 : ∀ j : ℕ, κ ^ j % (κ - 1) = 1 := by
    intro j
    have hκ1 : κ ≡ 1 [MOD κ - 1] := by
      have hκ_eq : κ = 1 + (κ - 1) := by omega
      rw [Nat.ModEq]
      calc κ % (κ - 1) = (1 + (κ - 1)) % (κ - 1) := by rw [← hκ_eq]
        _ = 1 % (κ - 1) := Nat.add_mod_right 1 (κ - 1)
    have hj := hκ1.pow j
    rwa [Nat.ModEq, one_pow, Nat.mod_eq_of_lt (by omega : 1 < κ - 1)] at hj
  rw [baseConvertFromBinary_def, Finset.sum_nat_mod]
  have hsum : (∑ j ∈ Finset.equivBitIndices m, κ ^ j % (κ - 1)) = m.popcount := by
    rw [Finset.sum_congr rfl fun j _ ↦ hmod1 j]
    simp [Nat.popcount_def]
  rw [hsum, Nat.mod_eq_of_lt hbound]

/-- Logarithmic sufficient condition: if `1 ≤ m` and `Real.logb 2 (m : ℝ) + 1 < (κ - 1 : ℕ)`,
then `m.popcount < κ - 1`. -/
theorem popcount_lt_sub_one_of_logb_lt {κ m : ℕ} (hm : 1 ≤ m)
    (hlog : Real.logb 2 (m : ℝ) + 1 < (κ - 1 : ℕ)) :
    m.popcount < κ - 1 := by
  have hpc : (m.popcount : ℝ) ≤ (Nat.log 2 m : ℝ) + 1 := by
    exact_mod_cast Nat.popcount_le_log_succ m
  have hpow : (2 : ℝ) ^ (Nat.log 2 m) ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_le : (Nat.log 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    have h1 : Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 m)) = (Nat.log 2 m : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    rw [← h1]
    exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
  exact_mod_cast (by linarith : (m.popcount : ℝ) < ((κ - 1 : ℕ) : ℝ))

/-- Remainder formula for `Nat.popcount` under the logarithmic base bound `3 ≤ κ`, `1 ≤ m`, and
`Real.logb 2 (m : ℝ) + 1 < (κ - 1 : ℕ)`. -/
theorem popcount_eq_baseConvertFromBinary_mod_of_logb {κ m : ℕ} (hκ : 3 ≤ κ) (hm : 1 ≤ m)
    (hlog : Real.logb 2 (m : ℝ) + 1 < (κ - 1 : ℕ)) :
    m.popcount = baseConvertFromBinary κ m % (κ - 1) :=
  popcount_eq_baseConvertFromBinary_mod hκ (popcount_lt_sub_one_of_logb_lt hm hlog)

end Papers.arxiv_2609_28649
