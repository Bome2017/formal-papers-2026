module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuvi Etzion, Denis Krotov, Minjia Shi,
   Wenhao Song, "Closed Expressions for the Weight Distributions of Codes Associated with
   Perfect Codes", arXiv:2605.12148v1, https://arxiv.org/abs/2605.12148v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12148.Defs
public import Papers.arxiv_2605_12148.DiamondCorrespondence
public import Papers.arxiv_2605_12148.ParityAndBounds
public import Papers.arxiv_2605_12148.PerfectAndExtendedWD
public import Papers.arxiv_2605_12148.TypeCRealizations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Form Weight Distributions of ENP1CCs and Diamond Codes

This module proves the closed-form weight distributions for all four classes of extended nearly
perfect `1`-covering codes (`IsENP1CC`) and for both zeroed and non-zeroed diamond codes
(`IsDiamondCode`) of length `2 ^ r + 1` (`2 ≤ r`), together with explicit counterexamples for
three sign and value discrepancies in the source preprint, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_12148.thm_WD_ENP1CC_part1`,
  `Papers.arxiv_2605_12148.thm_WD_ENP1CC_part2`,
  `Papers.arxiv_2605_12148.thm_WD_ENP1CC_part3`,
  `Papers.arxiv_2605_12148.thm_WD_ENP1CC_part4`,
  `Papers.arxiv_2605_12148.thm_WD_ENP1CC`.
* `Papers.arxiv_2605_12148.weightDistribution_symm_of_isDiamondCode`,
  `Papers.arxiv_2605_12148.thm_WD_diamond_part1`,
  `Papers.arxiv_2605_12148.thm_WD_diamond_part2`,
  `Papers.arxiv_2605_12148.thm_WD_diamond`.
* `Papers.arxiv_2605_12148.erratum_WD_ENP1CC_part1_counterexample`,
  `Papers.arxiv_2605_12148.erratum_WD_ENP1CC_part3_counterexample`,
  `Papers.arxiv_2605_12148.erratum_WD_diamond_part1_counterexample`.

## Source correspondence

* `WD_PC_AR.tex` (`arXiv:2605.12148v1`):
  * Theorem 8 (lines 725–757): `thm_WD_ENP1CC_part1`, `thm_WD_ENP1CC_part2`,
    `thm_WD_ENP1CC_part3`, `thm_WD_ENP1CC_part4`, `thm_WD_ENP1CC`. In Part 1, evaluating the
    closed formula at `i = n = 2 ^ r` yields `A_n(C*) = 2` (rather than `1`), witnessed by
    `erratum_WD_ENP1CC_part1_counterexample`; in Part 3, the coefficient of
    `(n - 1)(Δ_{i-1} + Δ_{i-2})` is `+` (rather than `-`), witnessed at `r = 2, i = 3` by
    `erratum_WD_ENP1CC_part3_counterexample`.
  * Theorem 9 (Diamond Weight Distribution Theorem, lines 763–794): `thm_WD_diamond_part1`,
    `thm_WD_diamond_part2`, `thm_WD_diamond`. In Part 1, for odd `i > 1`, the coefficient of
    `(n - 1)(Δ_{i-1} + Δ_{i-2})` is `+` (rather than `-`), witnessed at `r = 2, i = 3` by
    `erratum_WD_diamond_part1_counterexample`, and the palindromic identity
    `A_i(Ĉ) = A_{n+1-i}(Ĉ)` carries the explicit guard `i ≤ 2 ^ r + 1`.
-/

public section

namespace Papers.arxiv_2605_12148

open Finset Function Set TauCeti

/-! ### 1. Binomial and `deltaVal` Identities for Extended `NP1CC` Sequences -/

private theorem choose_two_pow_add_one {r i : ℕ} (hi : 2 ≤ i) :
    (2 ^ r - 1).choose (i - 2) + 2 * (2 ^ r - 1).choose (i - 1) + (2 ^ r - 1).choose i =
      (2 ^ r + 1).choose i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  have h1 : (2 ^ r).choose (k + 1) = (2 ^ r - 1).choose k + (2 ^ r - 1).choose (k + 1) := by
    simpa [Nat.sub_add_cancel Nat.one_le_two_pow] using Nat.choose_succ_succ (2 ^ r - 1) k
  have h2 : (2 ^ r).choose (k + 2) =
      (2 ^ r - 1).choose (k + 1) + (2 ^ r - 1).choose (k + 2) := by
    simpa [Nat.sub_add_cancel Nat.one_le_two_pow] using Nat.choose_succ_succ (2 ^ r - 1) (k + 1)
  have h3 : (2 ^ r + 1).choose (k + 2) = (2 ^ r).choose (k + 1) + (2 ^ r).choose (k + 2) :=
    Nat.choose_succ_succ (2 ^ r) (k + 1)
  simp only [show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega]
  omega

private theorem deltaVal_pred_add_pred2_of_even (ν : ℕ) {i : ℕ}
    (hi_ev : Even i) (hi_pos : 0 < i) :
    deltaVal ν (i - 1) + deltaVal ν (i - 2) = 0 := by
  rcases hi_ev with ⟨k, rfl⟩
  have hodd : Odd (k + k - 1) := ⟨k - 1, by omega⟩
  simpa [show k + k - 1 - 1 = k + k - 2 by omega] using deltaVal_add_pred_of_odd ν hodd

private theorem evenExtend_alphaVal_closed {r i : ℕ} (hi_ev : Even i) (hi_pos : 0 < i) :
    (alphaVal r (i - 1) + alphaVal r (i - 2)) + (alphaVal r i + alphaVal r (i - 1)) =
      (((2 ^ r + 1).choose i : ℚ) + ((2 ^ r - 1 : ℕ) : ℚ) *
        ((deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) + (deltaVal (2 ^ (r - 1) - 1) i : ℚ))) /
        (2 ^ r : ℚ) := by
  have hi2 : 2 ≤ i := by rcases hi_ev with ⟨k, rfl⟩; omega
  have hch : ((2 ^ r - 1).choose (i - 2) : ℚ) + 2 * ((2 ^ r - 1).choose (i - 1) : ℚ) +
      ((2 ^ r - 1).choose i : ℚ) = ((2 ^ r + 1).choose i : ℚ) := by
    exact_mod_cast choose_two_pow_add_one hi2
  have hd : (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) +
      (deltaVal (2 ^ (r - 1) - 1) (i - 2) : ℚ) = 0 := by
    exact_mod_cast deltaVal_pred_add_pred2_of_even (2 ^ (r - 1) - 1) hi_ev hi_pos
  simp only [alphaVal_def]
  field_simp [show (2 ^ r : ℚ) ≠ 0 by positivity]
  linear_combination hch + ((2 ^ r - 1 : ℕ) : ℚ) * hd

private theorem oddExtend_alphaBeta_closed {r i : ℕ} (hi_od : Odd i) (hi_gt : 1 < i) :
    (alphaVal r (i - 1) + betaVal r (i - 2)) + (alphaVal r i + betaVal r (i - 1)) =
      (((2 ^ r + 1).choose i : ℚ) -
        ((deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) + (deltaVal (2 ^ (r - 1) - 1) (i - 2) : ℚ))) /
        (2 ^ r : ℚ) := by
  have hi2 : 2 ≤ i := by omega
  have hch : ((2 ^ r - 1).choose (i - 2) : ℚ) + 2 * ((2 ^ r - 1).choose (i - 1) : ℚ) +
      ((2 ^ r - 1).choose i : ℚ) = ((2 ^ r + 1).choose i : ℚ) := by
    exact_mod_cast choose_two_pow_add_one hi2
  have hd : (deltaVal (2 ^ (r - 1) - 1) i : ℚ) +
      (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) = 0 := by
    exact_mod_cast deltaVal_add_pred_of_odd (2 ^ (r - 1) - 1) hi_od
  simp only [alphaVal_def, betaVal_def]
  field_simp [show (2 ^ r : ℚ) ≠ 0 by positivity]
  linear_combination hch + ((2 ^ r - 1 : ℕ) : ℚ) * hd

private theorem oddExtend_alphaVal_closed {r i : ℕ} (hi_od : Odd i) (hi_gt : 1 < i) :
    (alphaVal r (i - 1) + alphaVal r (i - 2)) + (alphaVal r i + alphaVal r (i - 1)) =
      (((2 ^ r + 1).choose i : ℚ) + ((2 ^ r - 1 : ℕ) : ℚ) *
        ((deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) + (deltaVal (2 ^ (r - 1) - 1) (i - 2) : ℚ))) /
        (2 ^ r : ℚ) := by
  have hi2 : 2 ≤ i := by omega
  have hch : ((2 ^ r - 1).choose (i - 2) : ℚ) + 2 * ((2 ^ r - 1).choose (i - 1) : ℚ) +
      ((2 ^ r - 1).choose i : ℚ) = ((2 ^ r + 1).choose i : ℚ) := by
    exact_mod_cast choose_two_pow_add_one hi2
  have hd : (deltaVal (2 ^ (r - 1) - 1) i : ℚ) +
      (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) = 0 := by
    exact_mod_cast deltaVal_add_pred_of_odd (2 ^ (r - 1) - 1) hi_od
  simp only [alphaVal_def]
  field_simp [show (2 ^ r : ℚ) ≠ 0 by positivity]
  linear_combination hch + ((2 ^ r - 1 : ℕ) : ℚ) * hd

private theorem evenExtend_betaVal_closed {r i : ℕ} (hi_ev : Even i) (hi_pos : 0 < i) :
    (betaVal r (i - 1) + betaVal r (i - 2)) + (betaVal r i + betaVal r (i - 1)) =
      (((2 ^ r + 1).choose i : ℚ) -
        ((deltaVal (2 ^ (r - 1) - 1) i : ℚ) + (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ))) /
        (2 ^ r : ℚ) := by
  have hi2 : 2 ≤ i := by rcases hi_ev with ⟨k, rfl⟩; omega
  have hch : ((2 ^ r - 1).choose (i - 2) : ℚ) + 2 * ((2 ^ r - 1).choose (i - 1) : ℚ) +
      ((2 ^ r - 1).choose i : ℚ) = ((2 ^ r + 1).choose i : ℚ) := by
    exact_mod_cast choose_two_pow_add_one hi2
  have hd : (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) +
      (deltaVal (2 ^ (r - 1) - 1) (i - 2) : ℚ) = 0 := by
    exact_mod_cast deltaVal_pred_add_pred2_of_even (2 ^ (r - 1) - 1) hi_ev hi_pos
  simp only [betaVal_def]
  field_simp [show (2 ^ r : ℚ) ≠ 0 by positivity]
  linear_combination hch - hd

private theorem evenExtend_two_pow_eval {r : ℕ} (hr : 2 ≤ r) :
    (((2 ^ r + 1).choose (2 ^ r) : ℚ) + ((2 ^ r - 1 : ℕ) : ℚ) *
      ((deltaVal (2 ^ (r - 1) - 1) (2 ^ r - 1) : ℚ) +
        (deltaVal (2 ^ (r - 1) - 1) (2 ^ r) : ℚ))) / (2 ^ r : ℚ) = 2 := by
  have hev : Even (2 ^ r) := (Nat.even_pow' (by omega)).mpr ⟨1, rfl⟩
  have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
  have hmod4 : 2 ^ r % 4 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    rw [hk, pow_add, show 2 ^ 2 = 4 by decide]
    omega
  have hdiv2 : 2 ^ r / 2 = 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  have hd := deltaVal_add_pred_of_even (2 ^ (r - 1) - 1) hev hpos
  simp only [hmod4, ↓reduceIte, hdiv2, Nat.sub_add_cancel Nat.one_le_two_pow,
    Nat.choose_self, Nat.cast_one] at hd
  have hdq : (deltaVal (2 ^ (r - 1) - 1) (2 ^ r - 1) : ℚ) +
      (deltaVal (2 ^ (r - 1) - 1) (2 ^ r) : ℚ) = 1 := by
    have : (deltaVal (2 ^ (r - 1) - 1) (2 ^ r - 1) : ℚ) +
        (deltaVal (2 ^ (r - 1) - 1) (2 ^ r) : ℚ) =
        ((deltaVal (2 ^ (r - 1) - 1) (2 ^ r) +
          deltaVal (2 ^ (r - 1) - 1) (2 ^ r - 1) : ℤ) : ℚ) := by
      push_cast; ring
    rw [this, hd]; norm_num
  have hch : (2 ^ r + 1).choose (2 ^ r) = 2 ^ r + 1 := Nat.choose_succ_self_right (2 ^ r)
  have h1le : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hm1 : ((2 ^ r - 1 : ℕ) : ℚ) = (2 : ℚ) ^ r - 1 := by
    rw [Nat.cast_sub h1le]
    push_cast
    rfl
  rw [hch, hdq, Nat.cast_add, Nat.cast_one, hm1]
  push_cast
  field_simp [show (2 : ℚ) ^ r ≠ 0 by positivity]
  ring

/-! ### 2. Closed-Form Weight Distributions of ENP1CCs -/

/-- Closed-form weight distribution for any zeroed ENP1CC of length `2 ^ r + 1` (`2 ≤ r`), with
the repaired value `weightDistribution (2 ^ r) = 2`. -/
theorem thm_WD_ENP1CC_part1 {r : ℕ} (hr : 2 ≤ r) {C_star : Set (Fin (2 ^ r + 1) → ZMod 2)}
    (hC_star : IsENP1CC r C_star) (hz : IsZeroedCode C_star) :
    (∀ i, Odd i → C_star.weightDistribution i = 0) ∧
      C_star.weightDistribution 0 = 1 ∧
      C_star.weightDistribution (2 ^ r) = 2 ∧
      (∀ i, Even i → 0 < i →
        (C_star.weightDistribution i : ℚ) =
          (((2 ^ r + 1).choose i : ℚ) + ((2 ^ r - 1 : ℕ) : ℚ) *
            ((deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) +
              (deltaVal (2 ^ (r - 1) - 1) i : ℚ))) / (2 ^ r : ℚ)) := by
  let M : Set (Fin (2 ^ r + 1) → ZMod 2) := evenExtendCode (modelTypeAZeroed r)
  have hM_enp : IsENP1CC r M :=
    (isENP1CC_def r M).mpr ⟨modelTypeAZeroed r, isNP1CC_modelTypeAZeroed hr, Or.inl rfl⟩
  have hM_zero : IsZeroedCode M :=
    isZeroedCode_evenExtendCode.mpr (isZeroedCode_modelTypeAZeroed r)
  have hwd_eq : C_star.weightDistribution = M.weightDistribution :=
    (thm_WD_CR_E_zeroed_ENP1CC hC_star hz hM_enp hM_zero).1
  have hP0 := isPerfectCode_modelZeroedPerfectCode r
  have hzP0 := isZeroedCode_modelZeroedPerfectCode r
  have hformula : ∀ i, Even i → 0 < i →
      (M.weightDistribution i : ℚ) =
        (((2 ^ r + 1).choose i : ℚ) + ((2 ^ r - 1 : ℕ) : ℚ) *
          ((deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) +
            (deltaVal (2 ^ (r - 1) - 1) i : ℚ))) / (2 ^ r : ℚ) := by
    intro i hi_ev hi_pos
    have hi2 : 2 ≤ i := by rcases hi_ev with ⟨k, rfl⟩; omega
    dsimp only [M]
    rw [weightDistribution_evenExtendCode_of_even_pos _ hi_ev hi_pos, modelTypeAZeroed_def,
      weightDistribution_simpConstNP1CC_pos _ _ (by omega),
      weightDistribution_simpConstNP1CC_pos _ _ hi_pos, show (i - 1) - 1 = i - 2 by omega]
    push_cast
    rw [weightDistribution_perfectCode_zeroed hr hP0 hzP0 (i - 1),
      weightDistribution_perfectCode_zeroed hr hP0 hzP0 (i - 2),
      weightDistribution_perfectCode_zeroed hr hP0 hzP0 i]
    exact evenExtend_alphaVal_closed hi_ev hi_pos
  have hev_pow : Even (2 ^ r) := (Nat.even_pow' (by omega)).mpr ⟨1, rfl⟩
  have hpos_pow : 0 < 2 ^ r := Nat.two_pow_pos r
  have hM_pow : M.weightDistribution (2 ^ r) = 2 := by
    have hq := hformula (2 ^ r) hev_pow hpos_pow
    rw [evenExtend_two_pow_eval hr] at hq
    exact_mod_cast hq
  rw [hwd_eq]
  refine ⟨fun i hi ↦ weightDistribution_evenExtendCode_of_odd _ hi, ?_, hM_pow, hformula⟩
  dsimp only [M]
  rw [weightDistribution_evenExtendCode_zero, weightDistribution_modelTypeAZeroed_zero]

/-- Closed-form weight distribution for any non-zeroed ENP1CC of length `2 ^ r + 1` (`2 ≤ r`) with
exactly one codeword of weight `1`. -/
theorem thm_WD_ENP1CC_part2 {r : ℕ} (hr : 2 ≤ r) {C_star : Set (Fin (2 ^ r + 1) → ZMod 2)}
    (hC_star : IsENP1CC r C_star) (hnz : ¬IsZeroedCode C_star)
    (hw1 : C_star.weightDistribution 1 = 1) :
    (∀ i, Even i → C_star.weightDistribution i = 0) ∧
      C_star.weightDistribution 1 = 1 ∧
      (∀ i, Odd i → 1 < i →
        (C_star.weightDistribution i : ℚ) =
          (((2 ^ r + 1).choose i : ℚ) -
            ((deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) +
              (deltaVal (2 ^ (r - 1) - 1) (i - 2) : ℚ))) / (2 ^ r : ℚ)) := by
  let M : Set (Fin (2 ^ r + 1) → ZMod 2) := oddExtendCode (modelTypeBZeroed r)
  have hM_enp : IsENP1CC r M :=
    (isENP1CC_def r M).mpr ⟨modelTypeBZeroed r, isNP1CC_modelTypeBZeroed hr, Or.inr rfl⟩
  have hM_nz : ¬IsZeroedCode M := not_isZeroedCode_oddExtendCode _
  have hM_w1 : M.weightDistribution 1 = 1 := by
    dsimp only [M]
    rw [weightDistribution_oddExtendCode_of_odd _ (by decide),
      weightDistribution_modelTypeBZeroed_zero, weightDistribution_modelTypeBZeroed_one]
  have hwd_eq : C_star.weightDistribution = M.weightDistribution :=
    weightDistribution_eq_of_isENP1CC_nonzeroed_of_weightOne_eq hC_star hnz hM_enp hM_nz
      (hw1.trans hM_w1.symm)
  have hP0 := isPerfectCode_modelZeroedPerfectCode r
  have hzP0 := isZeroedCode_modelZeroedPerfectCode r
  have hP1 := isPerfectCode_modelNonzeroedPerfectCode (by omega : 1 ≤ r)
  have hnzP1 := not_isZeroedCode_modelNonzeroedPerfectCode r
  rw [hwd_eq]
  refine ⟨fun i hi ↦ weightDistribution_oddExtendCode_of_even _ hi, hM_w1, fun i hi_od hi_gt ↦ ?_⟩
  dsimp only [M]
  rw [weightDistribution_oddExtendCode_of_odd _ hi_od, modelTypeBZeroed_def,
    weightDistribution_simpConstNP1CC_pos _ _ (by omega),
    weightDistribution_simpConstNP1CC_pos _ _ (by omega), show (i - 1) - 1 = i - 2 by omega]
  push_cast
  rw [weightDistribution_perfectCode_zeroed hr hP0 hzP0 (i - 1),
    weightDistribution_perfectCode_nonzeroed hr hP1 hnzP1 (i - 2),
    weightDistribution_perfectCode_zeroed hr hP0 hzP0 i,
    weightDistribution_perfectCode_nonzeroed hr hP1 hnzP1 (i - 1)]
  exact oddExtend_alphaBeta_closed hi_od hi_gt

/-- Closed-form weight distribution for any non-zeroed ENP1CC of length `2 ^ r + 1` (`2 ≤ r`) with
exactly two codewords of weight `1`, with the repaired `+(2 ^ r - 1)` sign. -/
theorem thm_WD_ENP1CC_part3 {r : ℕ} (hr : 2 ≤ r) {C_star : Set (Fin (2 ^ r + 1) → ZMod 2)}
    (hC_star : IsENP1CC r C_star) (hnz : ¬IsZeroedCode C_star)
    (hw1 : C_star.weightDistribution 1 = 2) :
    (∀ i, Even i → C_star.weightDistribution i = 0) ∧
      C_star.weightDistribution 1 = 2 ∧
      (∀ i, Odd i → 1 < i →
        (C_star.weightDistribution i : ℚ) =
          (((2 ^ r + 1).choose i : ℚ) + ((2 ^ r - 1 : ℕ) : ℚ) *
            ((deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) +
              (deltaVal (2 ^ (r - 1) - 1) (i - 2) : ℚ))) / (2 ^ r : ℚ)) := by
  let M : Set (Fin (2 ^ r + 1) → ZMod 2) := oddExtendCode (modelTypeAZeroed r)
  have hM_enp : IsENP1CC r M :=
    (isENP1CC_def r M).mpr ⟨modelTypeAZeroed r, isNP1CC_modelTypeAZeroed hr, Or.inr rfl⟩
  have hM_nz : ¬IsZeroedCode M := not_isZeroedCode_oddExtendCode _
  have hM_w1 : M.weightDistribution 1 = 2 := by
    dsimp only [M]
    rw [weightDistribution_oddExtendCode_of_odd _ (by decide),
      weightDistribution_modelTypeAZeroed_zero, weightDistribution_modelTypeAZeroed_one]
  have hwd_eq : C_star.weightDistribution = M.weightDistribution :=
    weightDistribution_eq_of_isENP1CC_nonzeroed_of_weightOne_eq hC_star hnz hM_enp hM_nz
      (hw1.trans hM_w1.symm)
  have hP0 := isPerfectCode_modelZeroedPerfectCode r
  have hzP0 := isZeroedCode_modelZeroedPerfectCode r
  rw [hwd_eq]
  refine ⟨fun i hi ↦ weightDistribution_oddExtendCode_of_even _ hi, hM_w1, fun i hi_od hi_gt ↦ ?_⟩
  dsimp only [M]
  rw [weightDistribution_oddExtendCode_of_odd _ hi_od, modelTypeAZeroed_def,
    weightDistribution_simpConstNP1CC_pos _ _ (by omega),
    weightDistribution_simpConstNP1CC_pos _ _ (by omega), show (i - 1) - 1 = i - 2 by omega]
  push_cast
  rw [weightDistribution_perfectCode_zeroed hr hP0 hzP0 (i - 1),
    weightDistribution_perfectCode_zeroed hr hP0 hzP0 (i - 2),
    weightDistribution_perfectCode_zeroed hr hP0 hzP0 i]
  exact oddExtend_alphaVal_closed hi_od hi_gt

/-- Closed-form weight distribution for any non-zeroed even-weight ENP1CC of length `2 ^ r + 1`
(`2 ≤ r`). -/
theorem thm_WD_ENP1CC_part4 {r : ℕ} (hr : 2 ≤ r) {C_star : Set (Fin (2 ^ r + 1) → ZMod 2)}
    (hC_star : IsENP1CC r C_star) (hnz : ¬IsZeroedCode C_star)
    (hev : ∀ c ∈ C_star, Even (hammingNorm c)) :
    (∀ i, Odd i → C_star.weightDistribution i = 0) ∧
      C_star.weightDistribution 0 = 0 ∧
      (∀ i, Even i → 0 < i →
        (C_star.weightDistribution i : ℚ) =
          (((2 ^ r + 1).choose i : ℚ) -
            ((deltaVal (2 ^ (r - 1) - 1) i : ℚ) +
              (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ))) / (2 ^ r : ℚ)) := by
  let B : Set (Fin (2 ^ r) → ZMod 2) :=
    simpConstNP1CC r (modelNonzeroedPerfectCode r) (modelNonzeroedPerfectCode r)
  let M : Set (Fin (2 ^ r + 1) → ZMod 2) := evenExtendCode B
  have hP1 := isPerfectCode_modelNonzeroedPerfectCode (by omega : 1 ≤ r)
  have hnzP1 := not_isZeroedCode_modelNonzeroedPerfectCode r
  have hB_np : IsNP1CC r B := thm_simpConst hr hP1 hP1
  have hM_enp : IsENP1CC r M := (isENP1CC_def r M).mpr ⟨B, hB_np, Or.inl rfl⟩
  have hM_w0 : M.weightDistribution 0 = 0 := by
    dsimp only [M, B]
    rw [weightDistribution_evenExtendCode_zero, weightDistribution_simpConstNP1CC_zero]
    by_contra hne
    obtain ⟨c, hc, hwc⟩ :=
      (Set.weightDistribution_ne_zero_iff (Set.toFinite (modelNonzeroedPerfectCode r))).mp hne
    exact hnzP1 (isZeroedCode_iff.mpr (hammingNorm_eq_zero.mp hwc ▸ hc))
  have hM_nz : ¬IsZeroedCode M := fun hzM ↦ by
    have h1 : M.weightDistribution 0 = 1 := Set.weightDistribution_zero (isZeroedCode_iff.mp hzM)
    omega
  have hC_w1 : C_star.weightDistribution 1 = 0 := by
    by_contra hne
    obtain ⟨c, hc, hwc⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite C_star)).mp hne
    have hc_ev := hev c hc
    rw [hwc] at hc_ev
    exact absurd hc_ev (by decide)
  have hM_w1 : M.weightDistribution 1 = 0 := weightDistribution_evenExtendCode_of_odd B (by decide)
  have hwd_eq : C_star.weightDistribution = M.weightDistribution :=
    weightDistribution_eq_of_isENP1CC_nonzeroed_of_weightOne_eq hC_star hnz hM_enp hM_nz
      (hC_w1.trans hM_w1.symm)
  rw [hwd_eq]
  refine ⟨fun i hi ↦ weightDistribution_evenExtendCode_of_odd B hi, hM_w0, fun i hi_ev hi_pos ↦ ?_⟩
  have hi2 : 2 ≤ i := by rcases hi_ev with ⟨k, rfl⟩; omega
  dsimp only [M, B]
  rw [weightDistribution_evenExtendCode_of_even_pos _ hi_ev hi_pos,
    weightDistribution_simpConstNP1CC_pos _ _ (by omega),
    weightDistribution_simpConstNP1CC_pos _ _ hi_pos, show (i - 1) - 1 = i - 2 by omega]
  push_cast
  rw [weightDistribution_perfectCode_nonzeroed hr hP1 hnzP1 (i - 1),
    weightDistribution_perfectCode_nonzeroed hr hP1 hnzP1 (i - 2),
    weightDistribution_perfectCode_nonzeroed hr hP1 hnzP1 i]
  exact evenExtend_betaVal_closed hi_ev hi_pos

/-- Combined closed-form weight distribution theorem for all four classes of ENP1CCs of length
`2 ^ r + 1` (`2 ≤ r`), with repaired values in parts 1 and 3. -/
theorem thm_WD_ENP1CC (r : ℕ) (hr : 2 ≤ r) :
    (∀ ⦃C_star : Set (Fin (2 ^ r + 1) → ZMod 2)⦄,
      IsENP1CC r C_star → IsZeroedCode C_star →
        (∀ i, Odd i → C_star.weightDistribution i = 0) ∧
          C_star.weightDistribution 0 = 1 ∧
          C_star.weightDistribution (2 ^ r) = 2 ∧
          (∀ i, Even i → 0 < i →
            (C_star.weightDistribution i : ℚ) =
              (((2 ^ r + 1).choose i : ℚ) + ((2 ^ r - 1 : ℕ) : ℚ) *
                ((deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) +
                  (deltaVal (2 ^ (r - 1) - 1) i : ℚ))) / (2 ^ r : ℚ))) ∧
    (∀ ⦃C_star : Set (Fin (2 ^ r + 1) → ZMod 2)⦄,
      IsENP1CC r C_star → ¬IsZeroedCode C_star → C_star.weightDistribution 1 = 1 →
        (∀ i, Even i → C_star.weightDistribution i = 0) ∧
          C_star.weightDistribution 1 = 1 ∧
          (∀ i, Odd i → 1 < i →
            (C_star.weightDistribution i : ℚ) =
              (((2 ^ r + 1).choose i : ℚ) -
                ((deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) +
                  (deltaVal (2 ^ (r - 1) - 1) (i - 2) : ℚ))) / (2 ^ r : ℚ))) ∧
    (∀ ⦃C_star : Set (Fin (2 ^ r + 1) → ZMod 2)⦄,
      IsENP1CC r C_star → ¬IsZeroedCode C_star → C_star.weightDistribution 1 = 2 →
        (∀ i, Even i → C_star.weightDistribution i = 0) ∧
          C_star.weightDistribution 1 = 2 ∧
          (∀ i, Odd i → 1 < i →
            (C_star.weightDistribution i : ℚ) =
              (((2 ^ r + 1).choose i : ℚ) + ((2 ^ r - 1 : ℕ) : ℚ) *
                ((deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) +
                  (deltaVal (2 ^ (r - 1) - 1) (i - 2) : ℚ))) / (2 ^ r : ℚ))) ∧
    (∀ ⦃C_star : Set (Fin (2 ^ r + 1) → ZMod 2)⦄,
      IsENP1CC r C_star → ¬IsZeroedCode C_star → (∀ c ∈ C_star, Even (hammingNorm c)) →
        (∀ i, Odd i → C_star.weightDistribution i = 0) ∧
          C_star.weightDistribution 0 = 0 ∧
          (∀ i, Even i → 0 < i →
            (C_star.weightDistribution i : ℚ) =
              (((2 ^ r + 1).choose i : ℚ) -
                ((deltaVal (2 ^ (r - 1) - 1) i : ℚ) +
                  (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ))) / (2 ^ r : ℚ))) :=
  ⟨fun _ hC hz ↦ thm_WD_ENP1CC_part1 hr hC hz,
    fun _ hC hnz hw1 ↦ thm_WD_ENP1CC_part2 hr hC hnz hw1,
    fun _ hC hnz hw1 ↦ thm_WD_ENP1CC_part3 hr hC hnz hw1,
    fun _ hC hnz hev ↦ thm_WD_ENP1CC_part4 hr hC hnz hev⟩

/-! ### 3. Closed-Form Weight Distributions of Diamond Codes -/

/-- Every diamond code of length `2 ^ r + 1` (`2 ≤ r`) has a palindromic weight distribution. -/
theorem weightDistribution_symm_of_isDiamondCode {r : ℕ} (hr : 2 ≤ r)
    {C_hat : Set (Fin (2 ^ r + 1) → ZMod 2)} (hD : IsDiamondCode C_hat)
    {i : ℕ} (hi : i ≤ 2 ^ r + 1) :
    C_hat.weightDistribution i = C_hat.weightDistribution (2 ^ r + 1 - i) := by
  have hcomp := codeComplement_eq_self_of_isDiamondCode hr hD
  have hi_card : i ≤ Fintype.card (Fin (2 ^ r + 1)) := by simpa [Fintype.card_fin] using hi
  have hwc := weightDistribution_codeComplement C_hat hi_card
  rw [hcomp, Fintype.card_fin] at hwc
  exact hwc

/-- Closed-form weight distribution for any zeroed diamond code of length `2 ^ r + 1` (`2 ≤ r`),
with the repaired `+(2 ^ r - 1)` sign for odd weights `1 < i`. -/
theorem thm_WD_diamond_part1 {r : ℕ} (hr : 2 ≤ r) {C_hat : Set (Fin (2 ^ r + 1) → ZMod 2)}
    (hD : IsDiamondCode C_hat) (hz : IsZeroedCode C_hat) :
    C_hat.weightDistribution 0 = 1 ∧
      C_hat.weightDistribution (2 ^ r + 1) = 1 ∧
      C_hat.weightDistribution 1 = 2 ∧
      C_hat.weightDistribution (2 ^ r) = 2 ∧
      (∀ i, Even i → 0 < i →
        (C_hat.weightDistribution i : ℚ) =
          (((2 ^ r + 1).choose i : ℚ) + ((2 ^ r - 1 : ℕ) : ℚ) *
            ((deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) +
              (deltaVal (2 ^ (r - 1) - 1) i : ℚ))) / (2 ^ r : ℚ)) ∧
      (∀ i, Odd i → 1 < i → i ≤ 2 ^ r + 1 →
        C_hat.weightDistribution i = C_hat.weightDistribution (2 ^ r + 1 - i)) ∧
      (∀ i, Odd i → 1 < i →
        (C_hat.weightDistribution i : ℚ) =
          (((2 ^ r + 1).choose i : ℚ) + ((2 ^ r - 1 : ℕ) : ℚ) *
            ((deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) +
              (deltaVal (2 ^ (r - 1) - 1) (i - 2) : ℚ))) / (2 ^ r : ℚ)) := by
  let C_ev : Set (Fin (2 ^ r + 1) → ZMod 2) := {c ∈ C_hat | Even (hammingNorm c)}
  let C_od : Set (Fin (2 ^ r + 1) → ZMod 2) := {c ∈ C_hat | Odd (hammingNorm c)}
  have hC_ev : IsENP1CC r C_ev ∧ IsZeroedCode C_ev :=
    (cor_CReqENP_bullet3 hr).mpr ⟨C_hat, hD, hz, rfl⟩
  have hC_od : IsENP1CC r C_od ∧ ¬IsZeroedCode C_od ∧ C_od.weightDistribution 1 = 2 :=
    (cor_CReqENP_bullet4 hr).mpr ⟨C_hat, hD, hz, rfl⟩
  have hP1 := thm_WD_ENP1CC_part1 hr hC_ev.1 hC_ev.2
  have hP3 := thm_WD_ENP1CC_part3 hr hC_od.1 hC_od.2.1 hC_od.2.2
  have h0 : C_hat.weightDistribution 0 = 1 := by
    have h := hP1.2.1
    dsimp only [C_ev] at h
    simpa [weightDistribution_evenSlice] using h
  have hn1 : C_hat.weightDistribution (2 ^ r + 1) = 1 := by
    rw [weightDistribution_symm_of_isDiamondCode hr hD (le_refl _), Nat.sub_self, h0]
  have h1 : C_hat.weightDistribution 1 = 2 := by
    have h := hP3.2.1
    dsimp only [C_od] at h
    simpa [weightDistribution_oddSlice, show Odd 1 by decide] using h
  have hn : C_hat.weightDistribution (2 ^ r) = 2 := by
    have h := hP1.2.2.1
    have hev : Even (2 ^ r) := (Nat.even_pow' (by omega)).mpr ⟨1, rfl⟩
    dsimp only [C_ev] at h
    simpa [weightDistribution_evenSlice, hev] using h
  refine ⟨h0, hn1, h1, hn, fun i hi_ev hi_pos ↦ ?_,
    fun i _ _ hi_le ↦ weightDistribution_symm_of_isDiamondCode hr hD hi_le,
    fun i hi_od hi_gt ↦ ?_⟩
  · have h := hP1.2.2.2 i hi_ev hi_pos
    dsimp only [C_ev] at h
    simpa [weightDistribution_evenSlice, hi_ev] using h
  · have h := hP3.2.2 i hi_od hi_gt
    dsimp only [C_od] at h
    simpa [weightDistribution_oddSlice, hi_od] using h

/-- Closed-form weight distribution for any non-zeroed diamond code of length `2 ^ r + 1`
(`2 ≤ r`). -/
theorem thm_WD_diamond_part2 {r : ℕ} (hr : 2 ≤ r) {C_hat : Set (Fin (2 ^ r + 1) → ZMod 2)}
    (hD : IsDiamondCode C_hat) (hnz : ¬IsZeroedCode C_hat) :
    C_hat.weightDistribution 0 = 0 ∧
      C_hat.weightDistribution 1 = 1 ∧
      (∀ i, Even i → 0 < i →
        (C_hat.weightDistribution i : ℚ) =
          (((2 ^ r + 1).choose i : ℚ) -
            ((deltaVal (2 ^ (r - 1) - 1) i : ℚ) +
              (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ))) / (2 ^ r : ℚ)) ∧
      (∀ i, Odd i → 1 < i →
        (C_hat.weightDistribution i : ℚ) =
          (((2 ^ r + 1).choose i : ℚ) -
            ((deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) +
              (deltaVal (2 ^ (r - 1) - 1) (i - 2) : ℚ))) / (2 ^ r : ℚ)) := by
  let C_ev : Set (Fin (2 ^ r + 1) → ZMod 2) := {c ∈ C_hat | Even (hammingNorm c)}
  let C_od : Set (Fin (2 ^ r + 1) → ZMod 2) := {c ∈ C_hat | Odd (hammingNorm c)}
  have hC_ev : IsENP1CC r C_ev ∧ ¬IsZeroedCode C_ev ∧ ∀ c ∈ C_ev, Even (hammingNorm c) :=
    (cor_CReqENP_bullet6 hr).mpr ⟨C_hat, hD, hnz, rfl⟩
  have hC_od : IsENP1CC r C_od ∧ ¬IsZeroedCode C_od ∧ C_od.weightDistribution 1 = 1 :=
    (cor_CReqENP_bullet5 hr).mpr ⟨C_hat, hD, hnz, rfl⟩
  have hP4 := thm_WD_ENP1CC_part4 hr hC_ev.1 hC_ev.2.1 hC_ev.2.2
  have hP2 := thm_WD_ENP1CC_part2 hr hC_od.1 hC_od.2.1 hC_od.2.2
  have hlow := weightDistribution_diamond_nonzeroed_low (by omega : 1 ≤ r) hD hnz
  refine ⟨hlow.1, hlow.2.1, fun i hi_ev hi_pos ↦ ?_, fun i hi_od hi_gt ↦ ?_⟩
  · have h := hP4.2.2 i hi_ev hi_pos
    dsimp only [C_ev] at h
    simpa [weightDistribution_evenSlice, hi_ev] using h
  · have h := hP2.2.2 i hi_od hi_gt
    dsimp only [C_od] at h
    simpa [weightDistribution_oddSlice, hi_od] using h

/-- Combined closed-form weight distribution theorem for zeroed and non-zeroed diamond codes of
length `2 ^ r + 1` (`2 ≤ r`), with repaired odd-weight sign in the zeroed case. -/
theorem thm_WD_diamond (r : ℕ) (hr : 2 ≤ r) :
    (∀ ⦃C_hat : Set (Fin (2 ^ r + 1) → ZMod 2)⦄,
      IsDiamondCode C_hat → IsZeroedCode C_hat →
        C_hat.weightDistribution 0 = 1 ∧
          C_hat.weightDistribution (2 ^ r + 1) = 1 ∧
          C_hat.weightDistribution 1 = 2 ∧
          C_hat.weightDistribution (2 ^ r) = 2 ∧
          (∀ i, Even i → 0 < i →
            (C_hat.weightDistribution i : ℚ) =
              (((2 ^ r + 1).choose i : ℚ) + ((2 ^ r - 1 : ℕ) : ℚ) *
                ((deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) +
                  (deltaVal (2 ^ (r - 1) - 1) i : ℚ))) / (2 ^ r : ℚ)) ∧
          (∀ i, Odd i → 1 < i → i ≤ 2 ^ r + 1 →
            C_hat.weightDistribution i = C_hat.weightDistribution (2 ^ r + 1 - i)) ∧
          (∀ i, Odd i → 1 < i →
            (C_hat.weightDistribution i : ℚ) =
              (((2 ^ r + 1).choose i : ℚ) + ((2 ^ r - 1 : ℕ) : ℚ) *
                ((deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) +
                  (deltaVal (2 ^ (r - 1) - 1) (i - 2) : ℚ))) / (2 ^ r : ℚ))) ∧
    (∀ ⦃C_hat : Set (Fin (2 ^ r + 1) → ZMod 2)⦄,
      IsDiamondCode C_hat → ¬IsZeroedCode C_hat →
        C_hat.weightDistribution 0 = 0 ∧
          C_hat.weightDistribution 1 = 1 ∧
          (∀ i, Even i → 0 < i →
            (C_hat.weightDistribution i : ℚ) =
              (((2 ^ r + 1).choose i : ℚ) -
                ((deltaVal (2 ^ (r - 1) - 1) i : ℚ) +
                  (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ))) / (2 ^ r : ℚ)) ∧
          (∀ i, Odd i → 1 < i →
            (C_hat.weightDistribution i : ℚ) =
              (((2 ^ r + 1).choose i : ℚ) -
                ((deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) +
                  (deltaVal (2 ^ (r - 1) - 1) (i - 2) : ℚ))) / (2 ^ r : ℚ))) :=
  ⟨fun _ hD hz ↦ thm_WD_diamond_part1 hr hD hz,
    fun _ hD hnz ↦ thm_WD_diamond_part2 hr hD hnz⟩

/-! ### 4. Explicit Counterexamples for Sign and Value Discrepancies -/

/-- Counterexample witnessing that a zeroed ENP1CC of length `2 ^ 2 + 1` has `A_{2 ^ 2} = 2 ≠ 1`,
refuting the printed `A_n(C*) = 1` claim. -/
theorem erratum_WD_ENP1CC_part1_counterexample :
    let C_star : Set (Fin (2 ^ 2 + 1) → ZMod 2) := evenExtendCode (modelTypeAZeroed 2)
    IsENP1CC 2 C_star ∧ IsZeroedCode C_star ∧ C_star.weightDistribution (2 ^ 2) ≠ 1 := by
  let C_star : Set (Fin (2 ^ 2 + 1) → ZMod 2) := evenExtendCode (modelTypeAZeroed 2)
  have hC : IsENP1CC 2 C_star :=
    (isENP1CC_def 2 C_star).mpr ⟨modelTypeAZeroed 2, isNP1CC_modelTypeAZeroed (by decide),
      Or.inl rfl⟩
  have hz : IsZeroedCode C_star :=
    isZeroedCode_evenExtendCode.mpr (isZeroedCode_modelTypeAZeroed 2)
  have hw := (thm_WD_ENP1CC_part1 (by decide) hC hz).2.2.1
  exact ⟨hC, hz, by rw [hw]; decide⟩

/-- Counterexample witnessing that for a non-zeroed ENP1CC of length `2 ^ 2 + 1` with `A_1 = 2`,
the printed `-(n - 1)` sign disagrees with `A_3 = 1`. -/
theorem erratum_WD_ENP1CC_part3_counterexample :
    let C_star : Set (Fin (2 ^ 2 + 1) → ZMod 2) := oddExtendCode (modelTypeAZeroed 2)
    IsENP1CC 2 C_star ∧ ¬IsZeroedCode C_star ∧ C_star.weightDistribution 1 = 2 ∧
      (C_star.weightDistribution 3 : ℚ) ≠
        (((2 ^ 2 + 1).choose 3 : ℚ) - ((2 ^ 2 - 1 : ℕ) : ℚ) *
          ((deltaVal (2 ^ (2 - 1) - 1) (3 - 1) : ℚ) +
            (deltaVal (2 ^ (2 - 1) - 1) (3 - 2) : ℚ))) / (2 ^ 2 : ℚ) := by
  let C_star : Set (Fin (2 ^ 2 + 1) → ZMod 2) := oddExtendCode (modelTypeAZeroed 2)
  have hC : IsENP1CC 2 C_star :=
    (isENP1CC_def 2 C_star).mpr ⟨modelTypeAZeroed 2, isNP1CC_modelTypeAZeroed (by decide),
      Or.inr rfl⟩
  have hnz : ¬IsZeroedCode C_star := not_isZeroedCode_oddExtendCode _
  have hw1 : C_star.weightDistribution 1 = 2 := by
    dsimp only [C_star]
    rw [weightDistribution_oddExtendCode_of_odd _ (by decide),
      weightDistribution_modelTypeAZeroed_zero, weightDistribution_modelTypeAZeroed_one]
  have hw3 := (thm_WD_ENP1CC_part3 (by decide) hC hnz hw1).2.2 3 (by decide) (by decide)
  have hch : (2 ^ 2 + 1).choose 3 = 10 := by decide
  have heval : (C_star.weightDistribution 3 : ℚ) = 1 := by
    rw [hw3, hch]
    simp [deltaVal_def]
    norm_num
  refine ⟨hC, hnz, hw1, ?_⟩
  rw [heval, hch]
  simp [deltaVal_def]
  norm_num

/-- Counterexample witnessing that for a zeroed diamond code of length `2 ^ 2 + 1`, the printed
`-(n - 1)` sign for odd weight `3` disagrees with `A_3 = 1`. -/
theorem erratum_WD_diamond_part1_counterexample :
    let C_star : Set (Fin (2 ^ 2 + 1) → ZMod 2) := evenExtendCode (modelTypeAZeroed 2)
    let C_hat : Set (Fin (2 ^ 2 + 1) → ZMod 2) := C_star ∪ midwordSet C_star
    IsDiamondCode C_hat ∧ IsZeroedCode C_hat ∧
      (C_hat.weightDistribution 3 : ℚ) ≠
        (((2 ^ 2 + 1).choose 3 : ℚ) - ((2 ^ 2 - 1 : ℕ) : ℚ) *
          ((deltaVal (2 ^ (2 - 1) - 1) (3 - 1) : ℚ) +
            (deltaVal (2 ^ (2 - 1) - 1) (3 - 2) : ℚ))) / (2 ^ 2 : ℚ) := by
  let C_star : Set (Fin (2 ^ 2 + 1) → ZMod 2) := evenExtendCode (modelTypeAZeroed 2)
  let C_hat : Set (Fin (2 ^ 2 + 1) → ZMod 2) := C_star ∪ midwordSet C_star
  have hC : IsENP1CC 2 C_star :=
    (isENP1CC_def 2 C_star).mpr ⟨modelTypeAZeroed 2, isNP1CC_modelTypeAZeroed (by decide),
      Or.inl rfl⟩
  have hz_star : IsZeroedCode C_star :=
    isZeroedCode_evenExtendCode.mpr (isZeroedCode_modelTypeAZeroed 2)
  have hD : IsDiamondCode C_hat := isDiamondCode_union_midwordSet_of_isENP1CC hC
  have hz : IsZeroedCode C_hat :=
    (isZeroedCode_union_midwordSet_of_even_isENP1CC
      (even_of_isENP1CC_zeroed hC hz_star)).mpr hz_star
  have hw3 := (thm_WD_diamond_part1 (by decide) hD hz).2.2.2.2.2.2 3 (by decide) (by decide)
  have hch : (2 ^ 2 + 1).choose 3 = 10 := by decide
  have heval : (C_hat.weightDistribution 3 : ℚ) = 1 := by
    rw [hw3, hch]
    simp [deltaVal_def]
    norm_num
  refine ⟨hD, hz, ?_⟩
  rw [heval, hch]
  simp [deltaVal_def]
  norm_num

end Papers.arxiv_2605_12148
