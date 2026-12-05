module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Alcocer, Ana Isabel Gómez, Domingo
   Gomez-Perez, "Correlation Bounds and Markov Analysis for Ring-Oscillator TRNGs: A Joint
   Validation Framework", arXiv:2603.13525 (v1), https://arxiv.org/abs/2603.13525. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13525.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correlation Measures, Normality Discrepancy Bounds, and Computable Checkers

This module proves foundational properties of the Mauduit--Sárközy correlation measures,
autocorrelation measures, and normality measures defined in
`Papers.arxiv_2603_13525.Defs`, using standard Lean axioms only.

## Main declarations

* `Papers.arxiv_2603_13525.correlationMeasureLiteral_eq_one`,
  `Papers.arxiv_2603_13525.normalityMeasureLiteral_ge_inv_two_pow`: degeneracy of the literal
  `1/M`-normalized definitions in Eq. (1) and $N_k(S)$.
* `Papers.arxiv_2603_13525.bitSign_indicator_prod`,
  `Papers.arxiv_2603_13525.bitSign_indicator_powerset_sum`: Rademacher Fourier indicator
  identities on `{0, 1}^k`.
* `Papers.arxiv_2603_13525.not_normalityMeasure_le_correlationMeasure`,
  `Papers.arxiv_2603_13525.not_normalityMeasure_le_msCorrelationMeasure`: refutation of the
  literal claim $N_k(S) \le C_k(S)$ at $k = 3$ via the alternating sequence of length $10$.
* `Papers.arxiv_2603_13525.patternCount_discrepancy_le`,
  `Papers.arxiv_2603_13525.normalityMeasure_le_msCorrelationMeasures`: Mauduit--Sárközy
  Fourier discrepancy and normality bounds in terms of `C_1(S), ..., C_k(S)`.
* `Papers.arxiv_2603_13525.corrSum2D0BoundCheck`,
  `Papers.arxiv_2603_13525.corrSum2MSBoundCheck`,
  `Papers.arxiv_2603_13525.acfBoundCheck`,
  `Papers.arxiv_2603_13525.pearsonAcfBoundCheck` and their soundness theorems
  `correlationMeasure_two_le_of_check`, `msCorrelationMeasure_two_le_of_check`,
  `acfCorrelation_le_of_check`, `pearsonAcfCorrelation_le_of_check`.

## Source correspondence

* `IEEE-conference-template-062824.tex`:
  - Eq. (1) (`L114-117`): `correlationMeasureLiteral_eq_one`.
  - Normality measure (`L121-128`): `normalityMeasureLiteral_ge_inv_two_pow`,
    `not_normalityMeasure_le_correlationMeasure`, `patternCount_discrepancy_le`,
    `normalityMeasure_le_msCorrelationMeasures`.
  - Order-2 correlation (`L134-137`): `acfCorrelation_le_of_check`,
    `pearsonAcfCorrelation_le_of_check`.
-/

public section

namespace Papers.arxiv_2603_13525

open scoped BigOperators

/-! ### Nonnegativity and Upper-Bound API -/

theorem correlationMeasure_nonneg {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) :
    0 ≤ correlationMeasure S k := by
  rw [correlationMeasure_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨M, D, _, rfl⟩
  exact corrTermNorm_nonneg S k M D

theorem msCorrelationMeasure_nonneg {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) :
    0 ≤ msCorrelationMeasure S k := by
  rw [msCorrelationMeasure_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨M, D, _, rfl⟩
  positivity

theorem acfCorrelation_nonneg {N : ℕ} (S : Fin N → Fin 2) :
    0 ≤ acfCorrelation S := by
  rw [acfCorrelation_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨τ, _, rfl⟩
  exact abs_nonneg _

theorem pearsonAcfCorrelation_nonneg {N : ℕ} (S : Fin N → Fin 2) :
    0 ≤ pearsonAcfCorrelation S := by
  rw [pearsonAcfCorrelation_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨τ, _, rfl⟩
  exact abs_nonneg _

private lemma msCorrelationMeasure_bddAbove {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) :
    BddAbove { r : ℝ | ∃ M : ℕ, ∃ D : Fin k → ℕ,
      IsValidLagMS N k M D ∧ r = (N : ℝ)⁻¹ * |(msCorrSumInt S k M D : ℝ)| } := by
  refine ⟨1, ?_⟩
  rintro r ⟨M, D, hvalid, rfl⟩
  rw [isValidLagMS_iff] at hvalid
  by_cases hN : N = 0
  · subst hN; simp
  · have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [inv_mul_le_one₀ hpos]
    exact (abs_msCorrSumInt_le S k M D).trans (Nat.cast_le.mpr hvalid.2.1)

private lemma correlationMeasure_bddAbove {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) :
    BddAbove { r : ℝ | ∃ M : ℕ, ∃ D : Fin (k - 1) → ℕ,
      IsValidLagLit N k M D ∧ r = corrTermNorm S k M D } := by
  refine ⟨1, ?_⟩
  rintro r ⟨M, D, hvalid, rfl⟩
  rw [isValidLagLit_iff] at hvalid
  exact corrTermNorm_le_one S k M D hvalid.2.1

private lemma normalityMeasure_bddAbove {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) :
    BddAbove { r : ℝ | ∃ M ∈ Finset.Icc 1 N, ∃ V : Fin k → Fin 2,
      r = (N : ℝ)⁻¹ * |(patternCount S k M V : ℝ) - (M : ℝ) * ((2 : ℝ) ^ k)⁻¹| } := by
  refine ⟨2, ?_⟩
  rintro r ⟨M, hM, V, rfl⟩
  have hM1 : 1 ≤ M := (Finset.mem_Icc.mp hM).1
  have hMN : M ≤ N := (Finset.mem_Icc.mp hM).2
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hpc : patternCount S k M V ≤ M := by
    rw [patternCount_def]
    simp only [hMN, ↓reduceIte]
    calc
      ((Finset.Ico 1 (M - k)).filter _).card ≤ (Finset.Ico 1 (M - k)).card :=
        Finset.card_filter_le _ _
      _ = M - k - 1 := Nat.card_Ico 1 (M - k)
      _ ≤ M := by omega
  have h1 : (patternCount S k M V : ℝ) ≤ N := Nat.cast_le.mpr (hpc.trans hMN)
  have h2 : (M : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤ N := by
    have hpow : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    calc
      (M : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤ (M : ℝ) * 1 := by gcongr
      _ = (M : ℝ) := mul_one _
      _ ≤ N := Nat.cast_le.mpr hMN
  have habs : |(patternCount S k M V : ℝ) - (M : ℝ) * ((2 : ℝ) ^ k)⁻¹| ≤ 2 * (N : ℝ) := by
    calc
      |(patternCount S k M V : ℝ) - (M : ℝ) * ((2 : ℝ) ^ k)⁻¹|
        ≤ |(patternCount S k M V : ℝ)| + |(M : ℝ) * ((2 : ℝ) ^ k)⁻¹| := abs_sub _ _
      _ = (patternCount S k M V : ℝ) + (M : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      _ ≤ N + N := add_le_add h1 h2
      _ = 2 * (N : ℝ) := by ring
  calc
    (N : ℝ)⁻¹ * |(patternCount S k M V : ℝ) - (M : ℝ) * ((2 : ℝ) ^ k)⁻¹|
      ≤ (N : ℝ)⁻¹ * (2 * (N : ℝ)) := by gcongr
    _ = 2 := by field_simp [hNpos.ne']

/-! ### Degeneracy of the Literal `1/M`-Normalized Measures -/

/-- The literal `1/M`-normalized correlation measure from Eq. (1) equals `1` for every binary
sequence of length `N > k`, witnessed by `M = 1` and `D j = j + 1`. -/
theorem correlationMeasureLiteral_eq_one {N : ℕ} (S : Fin N → Fin 2) {k : ℕ}
    (hkN : k < N) : correlationMeasureLiteral S k = 1 := by
  rw [correlationMeasureLiteral_def]
  set s : Set ℝ :=
    { r : ℝ | ∃ M : ℕ, ∃ D : Fin (k - 1) → ℕ, IsValidLagLit N k M D ∧ r = corrTermLit S k M D }
  have h1mem : (1 : ℝ) ∈ s := by
    refine ⟨1, fun j ↦ j.1 + 1, ?_, ?_⟩
    · rw [isValidLagLit_iff]
      refine ⟨le_rfl, by omega, fun a b hab ↦ by exact Nat.add_lt_add_right hab 1, fun j ↦ ?_⟩
      exact ⟨Nat.succ_pos _, by omega⟩
    · rw [corrTermLit_def, corrSumLitInt_def]
      have hN : 0 < N := by omega
      simp only [hN, ↓reduceDIte, Finset.range_one, Finset.sum_singleton, Nat.cast_one, inv_one,
        one_mul]
      push_cast
      simp [abs_mul, Finset.abs_prod]
  have hub : ∀ r ∈ s, r ≤ 1 := by
    rintro r ⟨M, D, _, rfl⟩
    exact corrTermLit_le_one S k M D
  exact le_antisymm (csSup_le ⟨1, h1mem⟩ hub) (le_csSup ⟨1, hub⟩ h1mem)

/-- The literal `1/M`-normalized normality measure is always at least `2^(-k)` for `1 ≤ N`,
witnessed by `M = 1` where `patternCount S k 1 V = 0`. -/
theorem normalityMeasureLiteral_ge_inv_two_pow {N : ℕ} (S : Fin N → Fin 2) (k : ℕ)
    (hN : 1 ≤ N) : ((2 : ℝ) ^ k)⁻¹ ≤ normalityMeasureLiteral S k := by
  rw [normalityMeasureLiteral_def]
  set s : Set ℝ :=
    { r : ℝ | ∃ M ∈ Finset.Icc 1 N, ∃ V : Fin k → Fin 2,
      r = |(patternCount S k M V : ℝ) / (M : ℝ) - ((2 : ℝ) ^ k)⁻¹| }
  have hbdd : BddAbove s := by
    refine ⟨2, ?_⟩
    rintro r ⟨M, hM, V, rfl⟩
    have hM1 : 1 ≤ M := (Finset.mem_Icc.mp hM).1
    have hMN : M ≤ N := (Finset.mem_Icc.mp hM).2
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hpc : patternCount S k M V ≤ M := by
      rw [patternCount_def]
      simp only [hMN, ↓reduceIte]
      calc
        ((Finset.Ico 1 (M - k)).filter _).card ≤ (Finset.Ico 1 (M - k)).card :=
          Finset.card_filter_le _ _
        _ = M - k - 1 := Nat.card_Ico 1 (M - k)
        _ ≤ M := by omega
    have hdiv : (patternCount S k M V : ℝ) / (M : ℝ) ≤ 1 := by
      rw [div_le_one hMpos]
      exact Nat.cast_le.mpr hpc
    have hpow : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    calc
      |(patternCount S k M V : ℝ) / (M : ℝ) - ((2 : ℝ) ^ k)⁻¹|
        ≤ |(patternCount S k M V : ℝ) / (M : ℝ)| + |((2 : ℝ) ^ k)⁻¹| := abs_sub _ _
      _ = (patternCount S k M V : ℝ) / (M : ℝ) + ((2 : ℝ) ^ k)⁻¹ := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      _ ≤ 1 + 1 := add_le_add hdiv hpow
      _ = 2 := by norm_num
  have hmem : ((2 : ℝ) ^ k)⁻¹ ∈ s := by
    refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, fun _ ↦ 0, ?_⟩
    have hpc0 : patternCount S k 1 (fun _ ↦ 0) = 0 := by
      rw [patternCount_def]
      simp only [hN, ↓reduceIte]
      have hsub : 1 - k ≤ 1 := Nat.sub_le 1 k
      rw [Finset.Ico_eq_empty (by omega)]
      simp
    rw [hpc0]
    simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹)]
  exact le_csSup hbdd hmem

/-! ### Rademacher Fourier Indicator Identities -/

private lemma bitSign_indicator_single (a b : Fin 2) :
    (1 + bitSign a * bitSign b) / 2 = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num

/-- Product form of the exact indicator function `1_{x = V}` on `Fin k → Fin 2`. -/
theorem bitSign_indicator_prod {k : ℕ} (x V : Fin k → Fin 2) :
    ∏ j : Fin k, (1 + bitSign (x j) * bitSign (V j)) / 2 = if x = V then 1 else 0 := by
  have hrew :
      (∏ j : Fin k, (1 + bitSign (x j) * bitSign (V j)) / 2) =
        ∏ j : Fin k, if x j = V j then (1 : ℝ) else 0 :=
    Finset.prod_congr rfl fun j _ ↦ bitSign_indicator_single (x j) (V j)
  rw [hrew]
  split_ifs with h
  · subst h; simp
  · obtain ⟨j₀, hj₀⟩ : ∃ j : Fin k, x j ≠ V j := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- Fourier expansion of `2^k · 1_{x = V}` as a sum of Rademacher characters over subsets of
`Fin k`. -/
theorem bitSign_indicator_powerset_sum {k : ℕ} (x V : Fin k → Fin 2) :
    ∑ I : Finset (Fin k), ∏ j ∈ I, bitSign (x j) * bitSign (V j) =
      if x = V then (2 : ℝ) ^ k else 0 := by
  have hprod :
      (∏ j ∈ (Finset.univ : Finset (Fin k)), (1 + bitSign (x j) * bitSign (V j))) =
        ∑ I : Finset (Fin k), ∏ j ∈ I, bitSign (x j) * bitSign (V j) := by
    rw [Finset.prod_one_add]
    rfl
  rw [← hprod]
  have hscale :
      (∏ j : Fin k, (1 + bitSign (x j) * bitSign (V j))) =
        (2 : ℝ) ^ k * ∏ j : Fin k, (1 + bitSign (x j) * bitSign (V j)) / 2 := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h2]
  rw [hscale, bitSign_indicator_prod]
  split_ifs <;> simp

/-! ### Refutation of `N_k(S) ≤ C_k(S)` at `k = 3` -/

/-- Alternating length-10 binary sequence `0, 1, 0, 1, 0, 1, 0, 1, 0, 1`. -/
@[expose] def alternatingSeq10 : Fin 10 → Fin 2 :=
  fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩

private lemma bitSignInt_alternatingSeq10 (i : Fin 10) :
    bitSignInt (alternatingSeq10 i) = (-1 : ℤ) ^ i.1 := by
  fin_cases i <;> decide

private lemma abs_sum_neg_one_pow_le_one (M : ℕ) :
    |∑ n ∈ Finset.range M, (-1 : ℤ) ^ n| ≤ 1 := by
  have hval : ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n = if M % 2 = 0 then 0 else 1 := by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · simp [← two_mul, pow_mul]
      · have h2 : (2 * r + 1 + 1) % 2 = 0 := by omega
        simp [pow_add, pow_mul, h2]
  rw [hval]
  split_ifs <;> decide

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- For `alternatingSeq10`, the order-3 normalized correlation satisfies `C_3 ≤ 1/10`. -/
theorem alternatingSeq10_correlationMeasure_three_le :
    correlationMeasure alternatingSeq10 3 ≤ 1 / 10 := by
  rw [correlationMeasure_def]
  refine csSup_le ?_ ?_
  · refine ⟨corrTermNorm alternatingSeq10 3 1 (fun j ↦ j.1 + 1), 1, fun j ↦ j.1 + 1, ?_, rfl⟩
    rw [isValidLagLit_iff]
    exact ⟨le_rfl, by omega, fun a b hab ↦ Nat.add_lt_add_right hab 1, fun j ↦ ⟨by omega, by omega⟩⟩
  · rintro r ⟨M, D, hvalid, rfl⟩
    rw [isValidLagLit_iff] at hvalid
    rcases hvalid with ⟨hM1, hM10, _, hD⟩
    rw [corrTermNorm_def, corrSumLitInt_def]
    simp only [show (0 : ℕ) < 10 by decide, ↓reduceDIte]
    have hsum :
        (∑ n ∈ Finset.range M,
          bitSignInt (alternatingSeq10 ⟨n % 10, Nat.mod_lt n (by decide)⟩) *
            ∏ j : Fin (3 - 1),
              bitSignInt (alternatingSeq10 ⟨(n + D j) % 10, Nat.mod_lt (n + D j) (by decide)⟩)) =
          (-1 : ℤ) ^ (D 0 + D 1) * ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnM : n < M := Finset.mem_range.mp hn
      have hD0 : D 0 < 10 - M := (hD 0).2
      have hD1 : D 1 < 10 - M := (hD 1).2
      rw [Fin.prod_univ_two, bitSignInt_alternatingSeq10, bitSignInt_alternatingSeq10,
        bitSignInt_alternatingSeq10]
      simp only [Nat.mod_eq_of_lt (show n < 10 by omega),
        Nat.mod_eq_of_lt (show n + D 0 < 10 by omega),
        Nat.mod_eq_of_lt (show n + D 1 < 10 by omega)]
      calc
        (-1 : ℤ) ^ n * ((-1 : ℤ) ^ (n + D 0) * (-1 : ℤ) ^ (n + D 1))
          = ((-1 : ℤ) ^ n * (-1 : ℤ) ^ n) * ((-1 : ℤ) ^ (D 0 + D 1) * (-1 : ℤ) ^ n) := by
            simp only [pow_add]; ring
        _ = (-1 : ℤ) ^ (D 0 + D 1) * (-1 : ℤ) ^ n := by
            rw [neg_one_pow_mul_self, one_mul]
    rw [hsum]
    have habsZ : |(-1 : ℤ) ^ (D 0 + D 1) * ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n| ≤ 1 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact abs_sum_neg_one_pow_le_one M
    have habsR : |(((-1 : ℤ) ^ (D 0 + D 1) * ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast habsZ
    calc
      ((10 : ℕ) : ℝ)⁻¹ *
          |(((-1 : ℤ) ^ (D 0 + D 1) * ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n : ℤ) : ℝ)|
        ≤ ((10 : ℕ) : ℝ)⁻¹ * 1 := by gcongr
      _ = 1 / 10 := by norm_num

/-- For `alternatingSeq10`, the standard Mauduit--Sárközy order-3 correlation satisfies
`C_3^{MS} ≤ 1/10`. -/
theorem alternatingSeq10_msCorrelationMeasure_three_le :
    msCorrelationMeasure alternatingSeq10 3 ≤ 1 / 10 := by
  rw [msCorrelationMeasure_def]
  refine csSup_le ?_ ?_
  · refine ⟨((10 : ℕ) : ℝ)⁻¹ * |(msCorrSumInt alternatingSeq10 3 1 (fun j ↦ j.1) : ℝ)|,
      1, fun j ↦ j.1, ?_, rfl⟩
    rw [isValidLagMS_iff]
    exact ⟨le_rfl, by omega, fun a b hab ↦ hab, fun j ↦ by omega⟩
  · rintro r ⟨M, D, hvalid, rfl⟩
    rw [isValidLagMS_iff] at hvalid
    rcases hvalid with ⟨hM1, hM10, _, hD⟩
    rw [msCorrSumInt_def]
    simp only [show (0 : ℕ) < 10 by decide, ↓reduceDIte]
    have hsum :
        (∑ n ∈ Finset.range M,
          ∏ j : Fin 3,
            bitSignInt (alternatingSeq10 ⟨(n + D j) % 10, Nat.mod_lt (n + D j) (by decide)⟩)) =
          (-1 : ℤ) ^ (D 0 + D 1 + D 2) * ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnM : n < M := Finset.mem_range.mp hn
      have hD0 : D 0 ≤ 10 - M := hD 0
      have hD1 : D 1 ≤ 10 - M := hD 1
      have hD2 : D 2 ≤ 10 - M := hD 2
      rw [Fin.prod_univ_three, bitSignInt_alternatingSeq10, bitSignInt_alternatingSeq10,
        bitSignInt_alternatingSeq10]
      simp only [Nat.mod_eq_of_lt (show n + D 0 < 10 by omega),
        Nat.mod_eq_of_lt (show n + D 1 < 10 by omega),
        Nat.mod_eq_of_lt (show n + D 2 < 10 by omega)]
      calc
        (-1 : ℤ) ^ (n + D 0) * (-1 : ℤ) ^ (n + D 1) * (-1 : ℤ) ^ (n + D 2)
          = ((-1 : ℤ) ^ n * (-1 : ℤ) ^ n) * ((-1 : ℤ) ^ (D 0 + D 1 + D 2) * (-1 : ℤ) ^ n) := by
            simp only [pow_add]; ring
        _ = (-1 : ℤ) ^ (D 0 + D 1 + D 2) * (-1 : ℤ) ^ n := by
            rw [neg_one_pow_mul_self, one_mul]
    rw [hsum]
    have habsZ : |(-1 : ℤ) ^ (D 0 + D 1 + D 2) * ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n| ≤ 1 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact abs_sum_neg_one_pow_le_one M
    have habsR :
        |(((-1 : ℤ) ^ (D 0 + D 1 + D 2) * ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast habsZ
    calc
      ((10 : ℕ) : ℝ)⁻¹ *
          |(((-1 : ℤ) ^ (D 0 + D 1 + D 2) * ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n : ℤ) : ℝ)|
        ≤ ((10 : ℕ) : ℝ)⁻¹ * 1 := by gcongr
      _ = 1 / 10 := by norm_num

/-- For `alternatingSeq10`, the order-3 normality measure satisfies `N_3 ≥ 7/40`, witnessed by
`M = 10` and `V = ![1, 0, 1]`. -/
theorem alternatingSeq10_normalityMeasure_three_ge :
    (7 : ℝ) / 40 ≤ normalityMeasure alternatingSeq10 3 := by
  rw [normalityMeasure_def]
  have hcount : patternCount alternatingSeq10 3 10 ![1, 0, 1] = 3 := by decide
  have hmem :
      (7 : ℝ) / 40 ∈ { r : ℝ | ∃ M ∈ Finset.Icc 1 10, ∃ V : Fin 3 → Fin 2,
        r = ((10 : ℕ) : ℝ)⁻¹ *
          |(patternCount alternatingSeq10 3 M V : ℝ) - (M : ℝ) * ((2 : ℝ) ^ 3)⁻¹| } := by
    refine ⟨10, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ![1, 0, 1], ?_⟩
    rw [hcount]
    norm_num
  exact le_csSup (normalityMeasure_bddAbove alternatingSeq10 3) hmem

/-- Refutation of the paper's claim `N_k(S) ≤ C_k(S)` (`IEEE-conference-template-062824.tex:128`)
for the normalized Eq. (1) correlation measure at `k = 3`. -/
theorem not_normalityMeasure_le_correlationMeasure :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (k : ℕ), 1 ≤ k → k < N →
      normalityMeasure S k ≤ correlationMeasure S k := by
  intro h
  have hle := h alternatingSeq10 3 (by omega) (by omega)
  have h1 := alternatingSeq10_correlationMeasure_three_le
  have h2 := alternatingSeq10_normalityMeasure_three_ge
  linarith

/-- Refutation of `N_k(S) ≤ C_k^{MS}(S)` at `k = 3`. -/
theorem not_normalityMeasure_le_msCorrelationMeasure :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (k : ℕ), 1 ≤ k → k < N →
      normalityMeasure S k ≤ msCorrelationMeasure S k := by
  intro h
  have hle := h alternatingSeq10 3 (by omega) (by omega)
  have h1 := alternatingSeq10_msCorrelationMeasure_three_le
  have h2 := alternatingSeq10_normalityMeasure_three_ge
  linarith

private lemma alternatingSeq10_correlationMeasure_two_le :
    correlationMeasure alternatingSeq10 2 ≤ 4 / 5 := by
  rw [correlationMeasure_def]
  refine csSup_le ?_ ?_
  · refine ⟨corrTermNorm alternatingSeq10 2 1 (fun _ ↦ 1), 1, fun _ ↦ 1, ?_, rfl⟩
    rw [isValidLagLit_iff]
    refine ⟨le_rfl, by omega, ?_, fun _ ↦ ⟨by omega, by omega⟩⟩
    intro a b hab
    exact absurd (Fin.lt_def.mp hab) (by have ha := a.2; have hb := b.2; omega)
  · rintro r ⟨M, D, hvalid, rfl⟩
    rw [isValidLagLit_iff] at hvalid
    have hD0 := hvalid.2.2.2 0
    have hM8 : M ≤ 8 := by omega
    rw [corrTermNorm_def]
    have habs := abs_corrSumLitInt_le alternatingSeq10 2 M D
    have hM8R : (M : ℝ) ≤ 8 := Nat.cast_le.mpr hM8
    calc
      ((10 : ℕ) : ℝ)⁻¹ * |(corrSumLitInt alternatingSeq10 2 M D : ℝ)|
        ≤ ((10 : ℕ) : ℝ)⁻¹ * (M : ℝ) := by gcongr
      _ ≤ ((10 : ℕ) : ℝ)⁻¹ * 8 := by gcongr
      _ = 4 / 5 := by norm_num

private lemma alternatingSeq10_msCorrelationMeasure_two_le :
    msCorrelationMeasure alternatingSeq10 2 ≤ 9 / 10 := by
  rw [msCorrelationMeasure_def]
  refine csSup_le ?_ ?_
  · refine ⟨((10 : ℕ) : ℝ)⁻¹ * |(msCorrSumInt alternatingSeq10 2 1 (fun j ↦ j.1) : ℝ)|,
      1, fun j ↦ j.1, ?_, rfl⟩
    rw [isValidLagMS_iff]
    exact ⟨le_rfl, by omega, fun a b hab ↦ hab, fun j ↦ by omega⟩
  · rintro r ⟨M, D, hvalid, rfl⟩
    rw [isValidLagMS_iff] at hvalid
    have hD01 : D 0 < D 1 := hvalid.2.2.1 (show (0 : Fin 2) < 1 by decide)
    have hD1 := hvalid.2.2.2 1
    have hM9 : M ≤ 9 := by omega
    have habs := abs_msCorrSumInt_le alternatingSeq10 2 M D
    have hM9R : (M : ℝ) ≤ 9 := Nat.cast_le.mpr hM9
    calc
      ((10 : ℕ) : ℝ)⁻¹ * |(msCorrSumInt alternatingSeq10 2 M D : ℝ)|
        ≤ ((10 : ℕ) : ℝ)⁻¹ * (M : ℝ) := by gcongr
      _ ≤ ((10 : ℕ) : ℝ)⁻¹ * 9 := by gcongr
      _ = 9 / 10 := by norm_num

private lemma alternatingSeq10_pearsonAcfCorrelation_ge :
    (1 : ℝ) ≤ pearsonAcfCorrelation alternatingSeq10 := by
  have hfin :
      Set.Finite { r : ℝ | ∃ τ ∈ Finset.Ico 1 10, r = |pearsonAcf alternatingSeq10 τ| } := by
    refine ((Finset.Ico 1 10).finite_toSet.image
      (fun τ ↦ |pearsonAcf alternatingSeq10 τ|)).subset ?_
    rintro r ⟨τ, hτ, rfl⟩
    exact ⟨τ, hτ, rfl⟩
  have h1mem : |pearsonAcf alternatingSeq10 1| ∈
      { r : ℝ | ∃ τ ∈ Finset.Ico 1 10, r = |pearsonAcf alternatingSeq10 τ| } :=
    ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩
  have hge : |pearsonAcf alternatingSeq10 1| ≤ pearsonAcfCorrelation alternatingSeq10 := by
    rw [pearsonAcfCorrelation_def]
    exact le_csSup hfin.bddAbove h1mem
  have hval : |pearsonAcf alternatingSeq10 1| = 1 := by
    have hs0 : (∑ n : Fin 10, bitSign (alternatingSeq10 n)) = 0 := by
      have hs : (∑ n : Fin 10, bitSignInt (alternatingSeq10 n)) = 0 := by decide
      have hcast : (∑ n : Fin 10, bitSign (alternatingSeq10 n)) =
          ((∑ n : Fin 10, bitSignInt (alternatingSeq10 n) : ℤ) : ℝ) := by
        push_cast; simp
      rw [hcast, hs, Int.cast_zero]
    have hc : (∑ n : Fin 10, bitSign (alternatingSeq10 n) *
        bitSign (alternatingSeq10 ⟨(n.1 + 1) % 10, Nat.mod_lt _ (by decide)⟩)) = -10 := by
      have hci : (∑ n : Fin 10, bitSignInt (alternatingSeq10 n) *
          bitSignInt (alternatingSeq10 ⟨(n.1 + 1) % 10, Nat.mod_lt _ (by decide)⟩)) = -10 := by
        decide
      have hcast : (∑ n : Fin 10, bitSign (alternatingSeq10 n) *
          bitSign (alternatingSeq10 ⟨(n.1 + 1) % 10, Nat.mod_lt _ (by decide)⟩)) =
          ((∑ n : Fin 10, bitSignInt (alternatingSeq10 n) *
            bitSignInt (alternatingSeq10 ⟨(n.1 + 1) % 10, Nat.mod_lt _ (by decide)⟩) : ℤ) : ℝ) := by
        push_cast; simp
      rw [hcast, hci]
      norm_num
    rw [pearsonAcf_def, dite_eq_left_of_eq_true (eq_true (by decide : 0 < 10))]
    simp only [hs0, mul_zero, sub_zero, bitSign_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hc]
    norm_num
  linarith

/-- Refutation of the background claim (`IEEE-conference-template-062824.tex:117`) that `C₂(S)`
coincides with `pearsonAcfCorrelation S`. -/
theorem not_correlationMeasure_two_eq_pearsonAcfCorrelation :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2), 2 < N →
      correlationMeasure S 2 = pearsonAcfCorrelation S := by
  intro h
  have heq := h alternatingSeq10 (by omega)
  have hle := alternatingSeq10_correlationMeasure_two_le
  have hge := alternatingSeq10_pearsonAcfCorrelation_ge
  linarith

/-- Refutation of the background claim (`IEEE-conference-template-062824.tex:117`) for standard
Mauduit--Sárközy order-2 correlation `msCorrelationMeasure S 2` vs `pearsonAcfCorrelation S`. -/
theorem not_msCorrelationMeasure_two_eq_pearsonAcfCorrelation :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2), 2 < N →
      msCorrelationMeasure S 2 = pearsonAcfCorrelation S := by
  intro h
  have heq := h alternatingSeq10 (by omega)
  have hle := alternatingSeq10_msCorrelationMeasure_two_le
  have hge := alternatingSeq10_pearsonAcfCorrelation_ge
  linarith

/-! ### Mauduit--Sárközy Fourier Discrepancy and Normality Bounds -/

private lemma abs_msCorrSumInt_le_mul_msCorrelationMeasure {N : ℕ} (S : Fin N → Fin 2)
    {k M : ℕ} {D : Fin k → ℕ} (hvalid : IsValidLagMS N k M D) :
    |(msCorrSumInt S k M D : ℝ)| ≤ msCorrelationMeasure S k * (N : ℝ) := by
  have hN : 0 < N := by
    rw [isValidLagMS_iff] at hvalid
    omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmem :
      (N : ℝ)⁻¹ * |(msCorrSumInt S k M D : ℝ)| ≤ msCorrelationMeasure S k := by
    rw [msCorrelationMeasure_def]
    exact le_csSup (msCorrelationMeasure_bddAbove S k) ⟨M, D, hvalid, rfl⟩
  calc
    |(msCorrSumInt S k M D : ℝ)|
      = ((N : ℝ)⁻¹ * |(msCorrSumInt S k M D : ℝ)|) * (N : ℝ) := by field_simp [hNpos.ne']
    _ ≤ msCorrelationMeasure S k * (N : ℝ) := by gcongr

/-- Mauduit--Sárközy Fourier discrepancy bound for `patternCount S k M V` on `k + 1 ≤ M ≤ N` in
terms of all correlation measures `msCorrelationMeasure S t` for `1 ≤ t ≤ k`. -/
theorem patternCount_discrepancy_le {N : ℕ} (S : Fin N → Fin 2) {k M : ℕ}
    (hkM : k + 1 ≤ M) (hMN : M ≤ N) (V : Fin k → Fin 2) :
    |(patternCount S k M V : ℝ) - ((M - 1 - k : ℕ) : ℝ) / (2 : ℝ) ^ k| ≤
      ((2 : ℝ) ^ k)⁻¹ *
        ∑ t ∈ Finset.Icc 1 k, (Nat.choose k t : ℝ) * msCorrelationMeasure S t * (N : ℝ) := by
  by_cases hMsmall : M = k + 1
  · subst hMsmall
    have hpc0 : patternCount S k (k + 1) V = 0 := by
      rw [patternCount_def]
      simp only [hMN, ↓reduceIte, show k + 1 - k = 1 by omega, Finset.Ico_self, Finset.filter_empty,
        Finset.card_empty]
    have hsub0 : k + 1 - 1 - k = 0 := by omega
    rw [hpc0, hsub0]
    simp only [Nat.cast_zero, zero_div, sub_zero, abs_zero]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ ?_)
    have hms := msCorrelationMeasure_nonneg S t
    positivity
  · have hkM2 : k + 2 ≤ M := by omega
    have hN : 0 < N := by omega
    set M' : ℕ := M - k - 1
    have hM'1 : 1 ≤ M' := by omega
    have hM'eq : M - 1 - k = M' := by omega
    have hpc_eq :
        (patternCount S k M V : ℝ) =
          ∑ n ∈ Finset.Ico 1 (M - k),
            if (fun j : Fin k ↦ S ⟨(n + j.1) % N, Nat.mod_lt _ hN⟩) = V then (1 : ℝ) else 0 := by
      rw [patternCount_def]
      simp only [hMN, ↓reduceIte, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnlt : n < M - k := (Finset.mem_Ico.mp hn).2
      have hiff :
          (∀ j : Fin k, (h : n + j.1 < N) → S ⟨n + j.1, h⟩ = V j) ↔
            (fun j : Fin k ↦ S ⟨(n + j.1) % N, Nat.mod_lt _ hN⟩) = V := by
        constructor
        · intro h
          funext j
          have hj : n + j.1 < N := by omega
          simpa only [Nat.mod_eq_of_lt hj] using h j hj
        · intro h j hj
          have := congrFun h j
          simpa only [Nat.mod_eq_of_lt hj] using this
      by_cases hcond : (fun j : Fin k ↦ S ⟨(n + j.1) % N, Nat.mod_lt _ hN⟩) = V
      · simp [hiff.mpr hcond, hcond]
      · simp [mt hiff.mp hcond, hcond]
    have hfourier :
        (patternCount S k M V : ℝ) - ((M - 1 - k : ℕ) : ℝ) / (2 : ℝ) ^ k =
          ((2 : ℝ) ^ k)⁻¹ *
            ∑ I ∈ Finset.univ.erase (∅ : Finset (Fin k)),
              (∏ j ∈ I, bitSign (V j)) *
                ∑ n ∈ Finset.Ico 1 (M - k),
                  ∏ j ∈ I, bitSign (S ⟨(n + j.1) % N, Nat.mod_lt _ hN⟩) := by
      rw [hpc_eq]
      have h1 :
          (∑ n ∈ Finset.Ico 1 (M - k),
            if (fun j : Fin k ↦ S ⟨(n + j.1) % N, Nat.mod_lt _ hN⟩) = V then (1 : ℝ) else 0) =
            ((2 : ℝ) ^ k)⁻¹ *
              ∑ I : Finset (Fin k),
                (∏ j ∈ I, bitSign (V j)) *
                  ∑ n ∈ Finset.Ico 1 (M - k),
                    ∏ j ∈ I, bitSign (S ⟨(n + j.1) % N, Nat.mod_lt _ hN⟩) := by
        have hstep :
            (∑ n ∈ Finset.Ico 1 (M - k),
              if (fun j : Fin k ↦ S ⟨(n + j.1) % N, Nat.mod_lt _ hN⟩) = V then (1 : ℝ) else 0) =
              ∑ n ∈ Finset.Ico 1 (M - k),
                ((2 : ℝ) ^ k)⁻¹ *
                  ∑ I : Finset (Fin k),
                    ∏ j ∈ I, bitSign (S ⟨(n + j.1) % N, Nat.mod_lt _ hN⟩) * bitSign (V j) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [bitSign_indicator_powerset_sum]
          split_ifs
          · have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [h2]
          · simp
        rw [hstep, ← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.prod_mul_distrib, mul_comm]
      rw [h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin k)))]
      simp only [Finset.prod_empty, one_mul, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
        mul_add, hM'eq, M']
      ring
    rw [hfourier, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹)]
    gcongr
    calc
      |∑ I ∈ Finset.univ.erase (∅ : Finset (Fin k)),
          (∏ j ∈ I, bitSign (V j)) *
            ∑ n ∈ Finset.Ico 1 (M - k),
              ∏ j ∈ I, bitSign (S ⟨(n + j.1) % N, Nat.mod_lt _ hN⟩)|
        ≤ ∑ I ∈ Finset.univ.erase (∅ : Finset (Fin k)),
            |(∏ j ∈ I, bitSign (V j)) *
              ∑ n ∈ Finset.Ico 1 (M - k),
                ∏ j ∈ I, bitSign (S ⟨(n + j.1) % N, Nat.mod_lt _ hN⟩)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ I ∈ Finset.univ.erase (∅ : Finset (Fin k)),
            msCorrelationMeasure S I.card * (N : ℝ) := by
          refine Finset.sum_le_sum fun I hI ↦ ?_
          rw [abs_mul, Finset.abs_prod]
          simp only [abs_bitSign, Finset.prod_const_one, one_mul]
          set t : ℕ := I.card
          set e : Fin t ↪o Fin k := I.orderEmbOfFin rfl
          set D : Fin t → ℕ := fun i ↦ (e i).1 + 1
          have hvalid : IsValidLagMS N t M' D := by
            rw [isValidLagMS_iff]
            refine ⟨hM'1, by dsimp only [M']; omega, fun a b hab ↦ ?_, fun i ↦ ?_⟩
            · exact Nat.add_lt_add_right (Fin.lt_def.mp (e.strictMono hab)) 1
            · have he : (e i).1 < k := (e i).2
              dsimp only [D, M']
              omega
          have hsum_eq :
              (∑ n ∈ Finset.Ico 1 (M - k),
                ∏ j ∈ I, bitSign (S ⟨(n + j.1) % N, Nat.mod_lt _ hN⟩)) =
                (msCorrSumInt S t M' D : ℝ) := by
            rw [msCorrSumInt_def]
            simp only [hN, ↓reduceDIte]
            push_cast
            rw [Finset.sum_Ico_eq_sum_range]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            symm
            refine Finset.prod_bij (fun (i : Fin t) _ ↦ e i) (fun i _ ↦ I.orderEmbOfFin_mem rfl i)
              (fun _ _ _ _ h ↦ e.injective h) ?_ ?_
            · intro j hj
              have hmem : j ∈ Set.range e := by
                rw [Finset.range_orderEmbOfFin]
                exact hj
              rcases hmem with ⟨i, rfl⟩
              exact ⟨i, Finset.mem_univ i, rfl⟩
            · intro i _
              simp only [bitSignInt_cast, D]
              congr 2
              exact Fin.ext (by rw [show 1 + m + (e i).1 = m + ((e i).1 + 1) by omega])
          rw [hsum_eq]
          exact abs_msCorrSumInt_le_mul_msCorrelationMeasure S hvalid
      _ = ∑ t ∈ Finset.Icc 1 k, (Nat.choose k t : ℝ) * msCorrelationMeasure S t * (N : ℝ) := by
          have hmaps : ∀ I ∈ Finset.univ.erase (∅ : Finset (Fin k)),
              I.card ∈ Finset.Icc 1 k := by
            intro I hI
            have hne : I ≠ ∅ := (Finset.mem_erase.mp hI).1
            exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne),
              by simpa using I.card_le_univ⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
          have hfib :
              (Finset.univ.erase (∅ : Finset (Fin k))).filter (fun I ↦ I.card = t) =
                Finset.powersetCard t (Finset.univ : Finset (Fin k)) := by
            ext I
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
              Finset.mem_powersetCard, Finset.subset_univ, true_and]
            constructor
            · exact fun h ↦ h.2
            · intro hcard
              refine ⟨?_, hcard⟩
              intro hI
              subst hI
              simp at hcard
              omega
          rw [Finset.sum_congr rfl fun I hI ↦ by
            rw [(Finset.mem_filter.mp hI).2]]
          rw [Finset.sum_const, hfib, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_assoc]

/-- Normality measure bound in terms of the Mauduit--Sárközy correlation measures of orders
`1 ≤ t ≤ k` plus the boundary term `(k + 1) / (N · 2^k)`. -/
theorem normalityMeasure_le_msCorrelationMeasures {N : ℕ} (S : Fin N → Fin 2) (k : ℕ)
    (hN : 1 ≤ N) :
    normalityMeasure S k ≤
      ((2 : ℝ) ^ k)⁻¹ *
        ∑ t ∈ Finset.Icc 1 k, (Nat.choose k t : ℝ) * msCorrelationMeasure S t +
      (k + 1 : ℝ) / ((N : ℝ) * (2 : ℝ) ^ k) := by
  rw [normalityMeasure_def]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsum_nonneg :
      0 ≤ ((2 : ℝ) ^ k)⁻¹ *
        ∑ t ∈ Finset.Icc 1 k, (Nat.choose k t : ℝ) * msCorrelationMeasure S t := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ ?_)
    exact mul_nonneg (Nat.cast_nonneg _) (msCorrelationMeasure_nonneg S t)
  refine csSup_le ?_ ?_
  · refine ⟨(N : ℝ)⁻¹ * |(patternCount S k 1 (fun _ ↦ 0) : ℝ) - (1 : ℝ) * ((2 : ℝ) ^ k)⁻¹|,
      1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, fun _ ↦ 0, by simp⟩
  · rintro r ⟨M, hM, V, rfl⟩
    have hMN : M ≤ N := (Finset.mem_Icc.mp hM).2
    by_cases hkM : k + 1 ≤ M
    · have hdisc := patternCount_discrepancy_le S hkM hMN V
      have hcast : ((M - 1 - k : ℕ) : ℝ) = (M : ℝ) - (k + 1 : ℝ) := by
        have hnat : (M - 1 - k) + (k + 1) = M := by omega
        have hreal : ((M - 1 - k : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) = (M : ℝ) := by
          exact_mod_cast hnat
        push_cast at hreal
        linarith
      have htri :
          |(patternCount S k M V : ℝ) - (M : ℝ) * ((2 : ℝ) ^ k)⁻¹| ≤
            |(patternCount S k M V : ℝ) - ((M - 1 - k : ℕ) : ℝ) / (2 : ℝ) ^ k| +
            (k + 1 : ℝ) / (2 : ℝ) ^ k := by
        have hdiff :
            (patternCount S k M V : ℝ) - (M : ℝ) * ((2 : ℝ) ^ k)⁻¹ =
              ((patternCount S k M V : ℝ) - ((M - 1 - k : ℕ) : ℝ) / (2 : ℝ) ^ k) -
              (k + 1 : ℝ) / (2 : ℝ) ^ k := by
          rw [hcast]
          ring
        rw [hdiff]
        calc
          |((patternCount S k M V : ℝ) - ((M - 1 - k : ℕ) : ℝ) / (2 : ℝ) ^ k) -
              (k + 1 : ℝ) / (2 : ℝ) ^ k|
            ≤ |(patternCount S k M V : ℝ) - ((M - 1 - k : ℕ) : ℝ) / (2 : ℝ) ^ k| +
              |(k + 1 : ℝ) / (2 : ℝ) ^ k| := abs_sub _ _
          _ = |(patternCount S k M V : ℝ) - ((M - 1 - k : ℕ) : ℝ) / (2 : ℝ) ^ k| +
              (k + 1 : ℝ) / (2 : ℝ) ^ k := by
              rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ) / (2 : ℝ) ^ k)]
      have hsum_factor :
          (∑ t ∈ Finset.Icc 1 k, (Nat.choose k t : ℝ) * msCorrelationMeasure S t * (N : ℝ)) =
            (∑ t ∈ Finset.Icc 1 k, (Nat.choose k t : ℝ) * msCorrelationMeasure S t) * (N : ℝ) :=
        (Finset.sum_mul _ _ _).symm
      calc
        (N : ℝ)⁻¹ * |(patternCount S k M V : ℝ) - (M : ℝ) * ((2 : ℝ) ^ k)⁻¹|
          ≤ (N : ℝ)⁻¹ *
              (((2 : ℝ) ^ k)⁻¹ *
                ∑ t ∈ Finset.Icc 1 k, (Nat.choose k t : ℝ) * msCorrelationMeasure S t * (N : ℝ) +
                (k + 1 : ℝ) / (2 : ℝ) ^ k) := by
              gcongr
              linarith [htri, hdisc]
        _ = ((2 : ℝ) ^ k)⁻¹ *
              ∑ t ∈ Finset.Icc 1 k, (Nat.choose k t : ℝ) * msCorrelationMeasure S t +
            (k + 1 : ℝ) / ((N : ℝ) * (2 : ℝ) ^ k) := by
              rw [hsum_factor]
              field_simp [hNpos.ne']
    · have hpc0 : patternCount S k M V = 0 := by
        rw [patternCount_def]
        simp only [hMN, ↓reduceIte, show M - k = 0 by omega]
        rw [Finset.Ico_eq_empty (by omega)]
        simp
      rw [hpc0]
      simp only [Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ) * ((2 : ℝ) ^ k)⁻¹)]
      have hMle : (M : ℝ) ≤ (k + 1 : ℝ) := by
        exact_mod_cast (show M ≤ k + 1 by omega)
      calc
        (N : ℝ)⁻¹ * ((M : ℝ) * ((2 : ℝ) ^ k)⁻¹)
          ≤ (N : ℝ)⁻¹ * ((k + 1 : ℝ) * ((2 : ℝ) ^ k)⁻¹) := by gcongr
        _ = (k + 1 : ℝ) / ((N : ℝ) * (2 : ℝ) ^ k) := by
            field_simp [hNpos.ne']
        _ ≤ ((2 : ℝ) ^ k)⁻¹ *
              ∑ t ∈ Finset.Icc 1 k, (Nat.choose k t : ℝ) * msCorrelationMeasure S t +
            (k + 1 : ℝ) / ((N : ℝ) * (2 : ℝ) ^ k) := by
            linarith

/-! ### Computable `ℤ`-Valued Correlation Bound Checkers -/

/-- Prefix sum `∑_{i=0}^{m-1} (-1)^{S_i + S_{i+d}}` in `ℤ` for lag `d`. -/
@[expose] def lagPrefixSumInt {N : ℕ} (S : Fin N → Fin 2) (d : ℕ) : ℕ → ℤ
  | 0 => 0
  | m + 1 =>
    let prev := lagPrefixSumInt S d m
    if h : m + d < N then
      prev + bitSignInt (S ⟨m, by omega⟩) * bitSignInt (S ⟨m + d, h⟩)
    else prev

/-- Tail-recursive prefix scan checking `|P(m)| ≤ bound` for `m = i + 1, ..., i + rem`, starting
from `acc = P(i)`. -/
@[expose] def corrSum2D0Scan {N : ℕ} (S : Fin N → Fin 2) (d bound : ℕ) :
    ℕ → ℕ → ℤ → Bool
  | 0, _, _ => true
  | rem + 1, i, acc =>
    if h : i + d < N then
      let acc' := acc + bitSignInt (S ⟨i, by omega⟩) * bitSignInt (S ⟨i + d, h⟩)
      decide (acc'.natAbs ≤ bound) && corrSum2D0Scan S d bound rem (i + 1) acc'
    else false

/-- Loop over lags `d = 1, ..., limit` for `corrSum2D0BoundCheck`. -/
@[expose] def corrSum2D0Loop {N : ℕ} (S : Fin N → Fin 2) (bound : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 =>
    corrSum2D0Scan S (d + 1) bound (N - (d + 1) - 1) 0 0 &&
      corrSum2D0Loop S bound d

/-- Computable `ℤ`-valued certificate that `correlationMeasure S 2 ≤ bound / N`. -/
@[expose] def corrSum2D0BoundCheck {N : ℕ} (S : Fin N → Fin 2) (bound : ℕ) : Bool :=
  corrSum2D0Loop S bound (N - 1)

/-- Tail-recursive prefix scan tracking `(acc, lo, hi)` of `lagPrefixSumInt S d` over
`m = i, ..., i + rem`, checking `hi - lo ≤ bound` at termination. -/
@[expose] def corrSum2MSScan {N : ℕ} (S : Fin N → Fin 2) (d bound : ℕ) :
    ℕ → ℕ → ℤ → ℤ → ℤ → Bool
  | 0, _, _, lo, hi => decide ((hi - lo).natAbs ≤ bound)
  | rem + 1, i, acc, lo, hi =>
    if h : i + d < N then
      let acc' := acc + bitSignInt (S ⟨i, by omega⟩) * bitSignInt (S ⟨i + d, h⟩)
      corrSum2MSScan S d bound rem (i + 1) acc' (min lo acc') (max hi acc')
    else false

/-- Loop over lags `d = 1, ..., limit` for `corrSum2MSBoundCheck`. -/
@[expose] def corrSum2MSLoop {N : ℕ} (S : Fin N → Fin 2) (bound : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 =>
    corrSum2MSScan S (d + 1) bound (N - (d + 1)) 0 0 0 0 &&
      corrSum2MSLoop S bound d

/-- Computable `ℤ`-valued certificate that `msCorrelationMeasure S 2 ≤ bound / N`. -/
@[expose] def corrSum2MSBoundCheck {N : ℕ} (S : Fin N → Fin 2) (bound : ℕ) : Bool :=
  corrSum2MSLoop S bound (N - 1)

/-- Tail-recursive cyclic lag-`τ` signed correlation sum over `i = 0, ..., m - 1` in `ℤ`. -/
@[expose] def acfSumScan {N : ℕ} (S : Fin N → Fin 2) (τ : ℕ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | i + 1, acc =>
    if h1 : i < N then
      let j := if i + τ < N then i + τ else i + τ - N
      if h2 : j < N then
        acfSumScan S τ i (acc + bitSignInt (S ⟨i, h1⟩) * bitSignInt (S ⟨j, h2⟩))
      else acc
    else acc

/-- Loop over lags `τ = 1, ..., limit` for `acfBoundCheck`. -/
@[expose] def acfLoop {N : ℕ} (S : Fin N → Fin 2) (bound : ℕ) : ℕ → Bool
  | 0 => true
  | τ + 1 =>
    decide ((acfSumScan S (τ + 1) N 0).natAbs ≤ bound) && acfLoop S bound τ

/-- Computable `ℤ`-valued certificate that `acfCorrelation S ≤ bound / N`. -/
@[expose] def acfBoundCheck {N : ℕ} (S : Fin N → Fin 2) (bound : ℕ) : Bool :=
  acfLoop S bound (N - 1)

/-- Tail-recursive sum `∑_{i=0}^{m-1} (-1)^{S_i}` in `ℤ`. -/
@[expose] def bitSignSumScan {N : ℕ} (S : Fin N → Fin 2) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | i + 1, acc =>
    if h : i < N then bitSignSumScan S i (acc + bitSignInt (S ⟨i, h⟩)) else acc

/-- Loop over lags `τ = 1, ..., limit` for `pearsonAcfBoundCheck`. -/
@[expose] def pearsonAcfLoop {N : ℕ} (S : Fin N → Fin 2) (sSq vInt : ℤ) (num den : ℕ) :
    ℕ → Bool
  | 0 => true
  | τ + 1 =>
    let c := acfSumScan S (τ + 1) N 0
    decide (((N : ℤ) * c - sSq).natAbs * den ≤ num * vInt.natAbs) &&
      pearsonAcfLoop S sSq vInt num den τ

/-- Computable `ℤ`-valued certificate that `pearsonAcfCorrelation S ≤ num / den`. -/
@[expose] def pearsonAcfBoundCheck {N : ℕ} (S : Fin N → Fin 2) (num den : ℕ) : Bool :=
  if N ≤ 1 then true
  else if den = 0 then false
  else
    let s := bitSignSumScan S N 0
    let sSq := s * s
    let vInt : ℤ := (N : ℤ) * (N : ℤ) - sSq
    if vInt = 0 then decide (den ≤ num)
    else pearsonAcfLoop S sSq vInt num den (N - 1)

lemma corrSum2D0Scan_zero {N : ℕ} (S : Fin N → Fin 2) (d bound i : ℕ) (acc : ℤ) :
    corrSum2D0Scan S d bound 0 i acc = true := rfl

lemma corrSum2D0Scan_succ {N : ℕ} (S : Fin N → Fin 2) (d bound rem i : ℕ) (acc : ℤ) :
    corrSum2D0Scan S d bound (rem + 1) i acc =
      if h : i + d < N then
        let acc' := acc + bitSignInt (S ⟨i, by omega⟩) * bitSignInt (S ⟨i + d, h⟩)
        decide (acc'.natAbs ≤ bound) && corrSum2D0Scan S d bound rem (i + 1) acc'
      else false := rfl

lemma corrSum2D0Loop_zero {N : ℕ} (S : Fin N → Fin 2) (bound : ℕ) :
    corrSum2D0Loop S bound 0 = true := rfl

lemma corrSum2D0Loop_succ {N : ℕ} (S : Fin N → Fin 2) (bound d : ℕ) :
    corrSum2D0Loop S bound (d + 1) =
      (corrSum2D0Scan S (d + 1) bound (N - (d + 1) - 1) 0 0 &&
        corrSum2D0Loop S bound d) := rfl

lemma corrSum2MSScan_zero {N : ℕ} (S : Fin N → Fin 2) (d bound i : ℕ) (acc lo hi : ℤ) :
    corrSum2MSScan S d bound 0 i acc lo hi = decide ((hi - lo).natAbs ≤ bound) := rfl

lemma corrSum2MSScan_succ {N : ℕ} (S : Fin N → Fin 2) (d bound rem i : ℕ) (acc lo hi : ℤ) :
    corrSum2MSScan S d bound (rem + 1) i acc lo hi =
      if h : i + d < N then
        let acc' := acc + bitSignInt (S ⟨i, by omega⟩) * bitSignInt (S ⟨i + d, h⟩)
        corrSum2MSScan S d bound rem (i + 1) acc' (min lo acc') (max hi acc')
      else false := rfl

lemma corrSum2MSLoop_zero {N : ℕ} (S : Fin N → Fin 2) (bound : ℕ) :
    corrSum2MSLoop S bound 0 = true := rfl

lemma corrSum2MSLoop_succ {N : ℕ} (S : Fin N → Fin 2) (bound d : ℕ) :
    corrSum2MSLoop S bound (d + 1) =
      (corrSum2MSScan S (d + 1) bound (N - (d + 1)) 0 0 0 0 &&
        corrSum2MSLoop S bound d) := rfl

lemma acfSumScan_zero {N : ℕ} (S : Fin N → Fin 2) (τ : ℕ) (acc : ℤ) :
    acfSumScan S τ 0 acc = acc := rfl

lemma acfSumScan_succ {N : ℕ} (S : Fin N → Fin 2) (τ i : ℕ) (acc : ℤ) :
    acfSumScan S τ (i + 1) acc =
      if h1 : i < N then
        let j := if i + τ < N then i + τ else i + τ - N
        if h2 : j < N then
          acfSumScan S τ i (acc + bitSignInt (S ⟨i, h1⟩) * bitSignInt (S ⟨j, h2⟩))
        else acc
      else acc := rfl

lemma acfLoop_zero {N : ℕ} (S : Fin N → Fin 2) (bound : ℕ) :
    acfLoop S bound 0 = true := rfl

lemma acfLoop_succ {N : ℕ} (S : Fin N → Fin 2) (bound τ : ℕ) :
    acfLoop S bound (τ + 1) =
      (decide ((acfSumScan S (τ + 1) N 0).natAbs ≤ bound) && acfLoop S bound τ) := rfl

lemma bitSignSumScan_zero {N : ℕ} (S : Fin N → Fin 2) (acc : ℤ) :
    bitSignSumScan S 0 acc = acc := rfl

lemma bitSignSumScan_succ {N : ℕ} (S : Fin N → Fin 2) (i : ℕ) (acc : ℤ) :
    bitSignSumScan S (i + 1) acc =
      if h : i < N then bitSignSumScan S i (acc + bitSignInt (S ⟨i, h⟩)) else acc := rfl

lemma pearsonAcfLoop_zero {N : ℕ} (S : Fin N → Fin 2) (sSq vInt : ℤ) (num den : ℕ) :
    pearsonAcfLoop S sSq vInt num den 0 = true := rfl

lemma pearsonAcfLoop_succ {N : ℕ} (S : Fin N → Fin 2) (sSq vInt : ℤ) (num den τ : ℕ) :
    pearsonAcfLoop S sSq vInt num den (τ + 1) =
      (decide (((N : ℤ) * acfSumScan S (τ + 1) N 0 - sSq).natAbs * den ≤ num * vInt.natAbs) &&
        pearsonAcfLoop S sSq vInt num den τ) := rfl

lemma pearsonAcfBoundCheck_def {N : ℕ} (S : Fin N → Fin 2) (num den : ℕ) :
    pearsonAcfBoundCheck S num den =
      if N ≤ 1 then true
      else if den = 0 then false
      else
        let s := bitSignSumScan S N 0
        let sSq := s * s
        let vInt : ℤ := (N : ℤ) * (N : ℤ) - sSq
        if vInt = 0 then decide (den ≤ num)
        else pearsonAcfLoop S sSq vInt num den (N - 1) := rfl

/-! ### Soundness Proofs for the Computable Checkers -/

private lemma lagPrefixSumInt_eq_corrSumLitInt {N : ℕ} (S : Fin N → Fin 2) {M : ℕ}
    {D : Fin 1 → ℕ} (hN : 0 < N) (hM : M + D 0 ≤ N) :
    lagPrefixSumInt S (D 0) M = corrSumLitInt S 2 M D := by
  induction M with
  | zero =>
    simp [lagPrefixSumInt, corrSumLitInt_def, hN]
  | succ m ih =>
    have hm : m + D 0 < N := by omega
    rw [lagPrefixSumInt, dite_eq_left_of_eq_true (eq_true hm), ih (by omega)]
    simp only [corrSumLitInt_def, hN, ↓reduceDIte, Finset.sum_range_succ]
    have hmN : m < N := by omega
    have hprod :
        (∏ j : Fin (2 - 1), bitSignInt (S ⟨(m + D j) % N, Nat.mod_lt _ hN⟩)) =
          bitSignInt (S ⟨m + D 0, hm⟩) := by
      have huniv : (Finset.univ : Finset (Fin (2 - 1))) = {0} := by decide
      rw [huniv, Finset.prod_singleton]
      congr 2
      exact Fin.ext (Nat.mod_eq_of_lt hm)
    have hS : S ⟨m, hmN⟩ = S ⟨m % N, Nat.mod_lt m hN⟩ :=
      congrArg S (Fin.ext (Nat.mod_eq_of_lt hmN).symm)
    rw [hprod, hS]

private lemma lagPrefixSumInt_sub_eq_msCorrSumInt {N : ℕ} (S : Fin N → Fin 2) {M : ℕ}
    {D : Fin 2 → ℕ} (hN : 0 < N) (hD01 : D 0 ≤ D 1) (hM : M + D 1 ≤ N) :
    lagPrefixSumInt S (D 1 - D 0) (D 0 + M) - lagPrefixSumInt S (D 1 - D 0) (D 0) =
      msCorrSumInt S 2 M D := by
  induction M with
  | zero =>
    simp [msCorrSumInt_def, hN]
  | succ m ih =>
    have hm1 : D 0 + m + (D 1 - D 0) < N := by omega
    rw [show D 0 + (m + 1) = (D 0 + m) + 1 by omega, lagPrefixSumInt,
      dite_eq_left_of_eq_true (eq_true hm1)]
    have hih := ih (by omega)
    rw [add_sub_right_comm, hih]
    simp only [msCorrSumInt_def, hN, ↓reduceDIte, Finset.sum_range_succ, Fin.prod_univ_two]
    have ha : (m + D 0) % N = D 0 + m := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hb : (m + D 1) % N = D 0 + m + (D 1 - D 0) := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    congr 1
    congr 1
    · congr 2; exact Fin.ext ha.symm
    · congr 2; exact Fin.ext hb.symm

private lemma corrSum2D0Scan_sound {N : ℕ} (S : Fin N → Fin 2) (d bound : ℕ) :
    ∀ (rem i : ℕ) (acc : ℤ),
      corrSum2D0Scan S d bound rem i acc = true →
      acc = lagPrefixSumInt S d i →
      ∀ m : ℕ, 1 ≤ m → m ≤ rem → (lagPrefixSumInt S d (i + m)).natAbs ≤ bound
  | 0, _, _, _, _, m, hm1, hm0 => by omega
  | rem + 1, i, acc, hscan, hacc, m, hm1, hmle => by
    rw [corrSum2D0Scan] at hscan
    split_ifs at hscan with h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hscan
    have hacc' :
        acc + bitSignInt (S ⟨i, by omega⟩) * bitSignInt (S ⟨i + d, h⟩) =
          lagPrefixSumInt S d (i + 1) := by
      rw [lagPrefixSumInt, dite_eq_left_of_eq_true (eq_true h), hacc]
    by_cases hm : m = 1
    · subst hm
      simpa only [hacc'] using hscan.1
    · have := corrSum2D0Scan_sound S d bound rem (i + 1)
        (acc + bitSignInt (S ⟨i, by omega⟩) * bitSignInt (S ⟨i + d, h⟩))
        hscan.2 hacc' (m - 1) (by omega) (by omega)
      simpa only [show i + 1 + (m - 1) = i + m by omega] using this

private lemma corrSum2D0Loop_sound {N : ℕ} (S : Fin N → Fin 2) (bound : ℕ) :
    ∀ (limit : ℕ), corrSum2D0Loop S bound limit = true →
      ∀ d : ℕ, 1 ≤ d → d ≤ limit →
      ∀ M : ℕ, 1 ≤ M → M ≤ N - d - 1 → (lagPrefixSumInt S d M).natAbs ≤ bound
  | 0, _, d, hd1, hd0, _, _, _ => by omega
  | limit + 1, hloop, d, hd1, hdle, M, hM1, hMle => by
    rw [corrSum2D0Loop, Bool.and_eq_true] at hloop
    by_cases hd : d = limit + 1
    · subst hd
      have := corrSum2D0Scan_sound S (limit + 1) bound (N - (limit + 1) - 1) 0 0 hloop.1 rfl
        M hM1 hMle
      simpa only [Nat.zero_add] using this
    · exact corrSum2D0Loop_sound S bound limit hloop.2 d hd1 (by omega) M hM1 hMle

/-- Soundness of `corrSum2D0BoundCheck`: a `true` return certifies
`correlationMeasure S 2 ≤ bound / N`. -/
theorem correlationMeasure_two_le_of_check {N : ℕ} (S : Fin N → Fin 2) (bound : ℕ)
    (hcheck : corrSum2D0BoundCheck S bound = true) :
    correlationMeasure S 2 ≤ (bound : ℝ) / (N : ℝ) := by
  rw [correlationMeasure_def]
  set s : Set ℝ :=
    { r : ℝ | ∃ M : ℕ, ∃ D : Fin (2 - 1) → ℕ, IsValidLagLit N 2 M D ∧ r = corrTermNorm S 2 M D }
  by_cases hs : s.Nonempty
  · refine csSup_le hs ?_
    rintro r ⟨M, D, hvalid, rfl⟩
    rw [isValidLagLit_iff] at hvalid
    rcases hvalid with ⟨hM1, hMN, _, hD⟩
    have hD0 := hD 0
    have hN : 0 < N := by omega
    have hbound : (lagPrefixSumInt S (D 0) M).natAbs ≤ bound :=
      corrSum2D0Loop_sound S bound (N - 1) hcheck (D 0) hD0.1 (by omega) M hM1 (by omega)
    rw [corrTermNorm_def, ← lagPrefixSumInt_eq_corrSumLitInt S hN (by omega), div_eq_inv_mul]
    gcongr
    have hcast : |(lagPrefixSumInt S (D 0) M : ℝ)| = ((lagPrefixSumInt S (D 0) M).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hcast]
    exact Nat.cast_le.mpr hbound
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, Real.sSup_empty]
    positivity

private lemma corrSum2MSScan_sound {N : ℕ} (S : Fin N → Fin 2) (d bound : ℕ) :
    ∀ (rem i : ℕ) (acc lo hi : ℤ),
      corrSum2MSScan S d bound rem i acc lo hi = true →
      acc = lagPrefixSumInt S d i →
      (∀ m ≤ i, lo ≤ lagPrefixSumInt S d m ∧ lagPrefixSumInt S d m ≤ hi) →
      ∃ lo' hi' : ℤ,
        lo' ≤ hi' ∧ (hi' - lo').natAbs ≤ bound ∧
        ∀ m ≤ i + rem, lo' ≤ lagPrefixSumInt S d m ∧ lagPrefixSumInt S d m ≤ hi'
  | 0, i, _, lo, hi, hscan, _, hinv => by
    rw [corrSum2MSScan, decide_eq_true_eq] at hscan
    have h0 := hinv 0 (Nat.zero_le i)
    exact ⟨lo, hi, h0.1.trans h0.2, hscan, by simpa using hinv⟩
  | rem + 1, i, acc, lo, hi, hscan, hacc, hinv => by
    rw [corrSum2MSScan] at hscan
    split_ifs at hscan with h
    have hacc' :
        acc + bitSignInt (S ⟨i, by omega⟩) * bitSignInt (S ⟨i + d, h⟩) =
          lagPrefixSumInt S d (i + 1) := by
      rw [lagPrefixSumInt, dite_eq_left_of_eq_true (eq_true h), hacc]
    have hinv' :
        ∀ m ≤ i + 1,
          min lo (acc + bitSignInt (S ⟨i, by omega⟩) * bitSignInt (S ⟨i + d, h⟩)) ≤
            lagPrefixSumInt S d m ∧
          lagPrefixSumInt S d m ≤
            max hi (acc + bitSignInt (S ⟨i, by omega⟩) * bitSignInt (S ⟨i + d, h⟩)) := by
      intro m hm
      by_cases hmi : m ≤ i
      · exact ⟨(min_le_left _ _).trans (hinv m hmi).1, (hinv m hmi).2.trans (le_max_left _ _)⟩
      · have hmeq : m = i + 1 := by omega
        subst hmeq
        rw [← hacc']
        exact ⟨min_le_right _ _, le_max_right _ _⟩
    have := corrSum2MSScan_sound S d bound rem (i + 1)
      (acc + bitSignInt (S ⟨i, by omega⟩) * bitSignInt (S ⟨i + d, h⟩))
      (min lo (acc + bitSignInt (S ⟨i, by omega⟩) * bitSignInt (S ⟨i + d, h⟩)))
      (max hi (acc + bitSignInt (S ⟨i, by omega⟩) * bitSignInt (S ⟨i + d, h⟩)))
      hscan hacc' hinv'
    simpa only [show i + 1 + rem = i + (rem + 1) by omega] using this

private lemma corrSum2MSLoop_sound {N : ℕ} (S : Fin N → Fin 2) (bound : ℕ) :
    ∀ (limit : ℕ), corrSum2MSLoop S bound limit = true →
      ∀ d : ℕ, 1 ≤ d → d ≤ limit →
      ∃ lo hi : ℤ, lo ≤ hi ∧ (hi - lo).natAbs ≤ bound ∧
        ∀ m ≤ N - d, lo ≤ lagPrefixSumInt S d m ∧ lagPrefixSumInt S d m ≤ hi
  | 0, _, d, hd1, hd0 => by omega
  | limit + 1, hloop, d, hd1, hdle => by
    rw [corrSum2MSLoop, Bool.and_eq_true] at hloop
    by_cases hd : d = limit + 1
    · subst hd
      have hinv0 : ∀ m ≤ 0, (0 : ℤ) ≤ lagPrefixSumInt S (limit + 1) m ∧
          lagPrefixSumInt S (limit + 1) m ≤ 0 := by
        intro m hm
        have hm0 : m = 0 := by omega
        subst hm0
        simp [lagPrefixSumInt]
      have := corrSum2MSScan_sound S (limit + 1) bound (N - (limit + 1)) 0 0 0 0 hloop.1 rfl hinv0
      simpa only [Nat.zero_add] using this
    · exact corrSum2MSLoop_sound S bound limit hloop.2 d hd1 (by omega)

/-- Soundness of `corrSum2MSBoundCheck`: a `true` return certifies
`msCorrelationMeasure S 2 ≤ bound / N`. -/
theorem msCorrelationMeasure_two_le_of_check {N : ℕ} (S : Fin N → Fin 2) (bound : ℕ)
    (hcheck : corrSum2MSBoundCheck S bound = true) :
    msCorrelationMeasure S 2 ≤ (bound : ℝ) / (N : ℝ) := by
  rw [msCorrelationMeasure_def]
  set s : Set ℝ :=
    { r : ℝ | ∃ M : ℕ, ∃ D : Fin 2 → ℕ,
      IsValidLagMS N 2 M D ∧ r = (N : ℝ)⁻¹ * |(msCorrSumInt S 2 M D : ℝ)| }
  by_cases hs : s.Nonempty
  · refine csSup_le hs ?_
    rintro r ⟨M, D, hvalid, rfl⟩
    rw [isValidLagMS_iff] at hvalid
    rcases hvalid with ⟨hM1, hMN, hmono, hD⟩
    have hD01 : D 0 < D 1 := hmono (show (0 : Fin 2) < 1 by decide)
    have hD1 : D 1 ≤ N - M := hD 1
    have hN : 0 < N := by omega
    set d : ℕ := D 1 - D 0
    have hd1 : 1 ≤ d := by omega
    have hdN : d ≤ N - 1 := by omega
    obtain ⟨lo, hi, hlohi, hdiff, hinv⟩ :=
      corrSum2MSLoop_sound S bound (N - 1) hcheck d hd1 hdN
    have h1 := hinv (D 0 + M) (by omega)
    have h2 := hinv (D 0) (by omega)
    have hhi_lo : hi - lo ≤ (bound : ℤ) := by
      have hnn : 0 ≤ hi - lo := sub_nonneg.mpr hlohi
      omega
    have habsZ : |lagPrefixSumInt S d (D 0 + M) - lagPrefixSumInt S d (D 0)| ≤ (bound : ℤ) := by
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hhi_lo]
    rw [← lagPrefixSumInt_sub_eq_msCorrSumInt S hN (by omega) (by omega), div_eq_inv_mul]
    gcongr
    exact_mod_cast habsZ
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, Real.sSup_empty]
    positivity

private lemma acfSumScan_eq {N : ℕ} (S : Fin N → Fin 2) {τ : ℕ} (hτ : τ < N) :
    ∀ (m : ℕ) (_hm : m ≤ N) (acc : ℤ),
      acfSumScan S τ m acc =
        acc + ∑ i ∈ Finset.range m,
          if hi : i < N then
            bitSignInt (S ⟨i, hi⟩) * bitSignInt (S ⟨(i + τ) % N, Nat.mod_lt _ (by omega)⟩)
          else 0
  | 0, _, acc => by simp [acfSumScan]
  | i + 1, hm, acc => by
    have hi : i < N := by omega
    have hjlt : (if i + τ < N then i + τ else i + τ - N) < N := by
      split_ifs <;> omega
    have hjmod : (if i + τ < N then i + τ else i + τ - N) = (i + τ) % N := by
      split_ifs with hlt
      · exact (Nat.mod_eq_of_lt hlt).symm
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [acfSumScan, dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hjlt)]
    rw [acfSumScan_eq S hτ i (by omega)]
    rw [Finset.sum_range_succ, dite_eq_left_of_eq_true (eq_true hi)]
    simp only [hjmod]
    ring

private lemma acfSumScan_univ {N : ℕ} (S : Fin N → Fin 2) {τ : ℕ} (hτ : τ < N) :
    acfSumScan S τ N 0 =
      ∑ n : Fin N,
        bitSignInt (S n) * bitSignInt (S ⟨(n.1 + τ) % N, Nat.mod_lt _ (by omega)⟩) := by
  rw [acfSumScan_eq S hτ N le_rfl 0, zero_add]
  symm
  have hlhs :
      (∑ n : Fin N,
        bitSignInt (S n) * bitSignInt (S ⟨(n.1 + τ) % N, Nat.mod_lt _ (by omega)⟩)) =
        ∑ i : Fin N,
          if hi : (i : ℕ) < N then
            bitSignInt (S ⟨i.1, hi⟩) * bitSignInt (S ⟨(i.1 + τ) % N, Nat.mod_lt _ (by omega)⟩)
          else 0 :=
    Finset.sum_congr rfl fun n _ ↦ by simp
  rw [hlhs, Fin.sum_univ_eq_sum_range
    (fun i ↦ if hi : i < N then
      bitSignInt (S ⟨i, hi⟩) * bitSignInt (S ⟨(i + τ) % N, Nat.mod_lt _ (by omega)⟩)
    else 0)]

private lemma acfLoop_sound {N : ℕ} (S : Fin N → Fin 2) (bound : ℕ) :
    ∀ (limit : ℕ), acfLoop S bound limit = true →
      ∀ τ : ℕ, 1 ≤ τ → τ ≤ limit → (acfSumScan S τ N 0).natAbs ≤ bound
  | 0, _, τ, h1, h0 => by omega
  | limit + 1, hloop, τ, h1, hle => by
    rw [acfLoop, Bool.and_eq_true, decide_eq_true_eq] at hloop
    by_cases hτ : τ = limit + 1
    · subst hτ; exact hloop.1
    · exact acfLoop_sound S bound limit hloop.2 τ h1 (by omega)

/-- Soundness of `acfBoundCheck`: a `true` return certifies `acfCorrelation S ≤ bound / N`. -/
theorem acfCorrelation_le_of_check {N : ℕ} (S : Fin N → Fin 2) (bound : ℕ)
    (hcheck : acfBoundCheck S bound = true) :
    acfCorrelation S ≤ (bound : ℝ) / (N : ℝ) := by
  rw [acfCorrelation_def]
  set s : Set ℝ := { r : ℝ | ∃ τ ∈ Finset.Ico 1 N, r = |acfUncentered S τ| }
  by_cases hs : s.Nonempty
  · refine csSup_le hs ?_
    rintro r ⟨τ, hτ, rfl⟩
    have hτ1 : 1 ≤ τ := (Finset.mem_Ico.mp hτ).1
    have hτN : τ < N := (Finset.mem_Ico.mp hτ).2
    have hN : 0 < N := by omega
    have hbound := acfLoop_sound S bound (N - 1) hcheck τ hτ1 (by omega)
    rw [acfUncentered_def, dite_eq_left_of_eq_true (eq_true hN), abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹), div_eq_inv_mul]
    gcongr
    have hsum :
        (∑ n : Fin N, bitSign (S n) * bitSign (S ⟨(n.1 + τ) % N, Nat.mod_lt _ hN⟩)) =
          (acfSumScan S τ N 0 : ℝ) := by
      rw [acfSumScan_univ S hτN]
      push_cast
      simp
    rw [hsum]
    have hcast : |(acfSumScan S τ N 0 : ℝ)| = ((acfSumScan S τ N 0).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hcast]
    exact Nat.cast_le.mpr hbound
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, Real.sSup_empty]
    positivity

private lemma bitSignSumScan_eq {N : ℕ} (S : Fin N → Fin 2) :
    ∀ (m : ℕ) (_hm : m ≤ N) (acc : ℤ),
      bitSignSumScan S m acc =
        acc + ∑ i ∈ Finset.range m, if hi : i < N then bitSignInt (S ⟨i, hi⟩) else 0
  | 0, _, acc => by simp [bitSignSumScan]
  | i + 1, hm, acc => by
    have hi : i < N := by omega
    rw [bitSignSumScan, dite_eq_left_of_eq_true (eq_true hi), bitSignSumScan_eq S i (by omega),
      Finset.sum_range_succ, dite_eq_left_of_eq_true (eq_true hi)]
    ring

private lemma bitSignSumScan_univ {N : ℕ} (S : Fin N → Fin 2) :
    bitSignSumScan S N 0 = ∑ n : Fin N, bitSignInt (S n) := by
  rw [bitSignSumScan_eq S N le_rfl 0, zero_add]
  symm
  have hlhs : (∑ n : Fin N, bitSignInt (S n)) =
      ∑ i : Fin N, if hi : (i : ℕ) < N then bitSignInt (S ⟨i.1, hi⟩) else 0 :=
    Finset.sum_congr rfl fun n _ ↦ by simp
  rw [hlhs, Fin.sum_univ_eq_sum_range (fun i ↦ if hi : i < N then bitSignInt (S ⟨i, hi⟩) else 0)]

private lemma sum_cyclic_shift {N : ℕ} (f : Fin N → ℝ) (τ : ℕ) (hN : 0 < N) :
    ∑ n : Fin N, f ⟨(n.1 + τ) % N, Nat.mod_lt _ hN⟩ = ∑ n : Fin N, f n := by
  have : NeZero N := ⟨by omega⟩
  refine Fintype.sum_equiv (Equiv.addRight (⟨τ % N, Nat.mod_lt τ hN⟩ : Fin N)) _ _ fun n ↦ ?_
  congr 1
  ext
  change (n.1 + τ) % N = (n.1 + τ % N) % N
  rw [Nat.add_mod_mod]

private lemma pearsonAcfLoop_sound {N : ℕ} (S : Fin N → Fin 2) (sSq vInt : ℤ) (num den : ℕ) :
    ∀ (limit : ℕ), pearsonAcfLoop S sSq vInt num den limit = true →
      ∀ τ : ℕ, 1 ≤ τ → τ ≤ limit →
        ((N : ℤ) * acfSumScan S τ N 0 - sSq).natAbs * den ≤ num * vInt.natAbs
  | 0, _, τ, h1, h0 => by omega
  | limit + 1, hloop, τ, h1, hle => by
    rw [pearsonAcfLoop, Bool.and_eq_true, decide_eq_true_eq] at hloop
    by_cases hτ : τ = limit + 1
    · subst hτ; exact hloop.1
    · exact pearsonAcfLoop_sound S sSq vInt num den limit hloop.2 τ h1 (by omega)

/-- Soundness of `pearsonAcfBoundCheck`: a `true` return certifies
`pearsonAcfCorrelation S ≤ num / den`. -/
theorem pearsonAcfCorrelation_le_of_check {N : ℕ} (S : Fin N → Fin 2) (num den : ℕ)
    (hcheck : pearsonAcfBoundCheck S num den = true) :
    pearsonAcfCorrelation S ≤ (num : ℝ) / (den : ℝ) := by
  rw [pearsonAcfCorrelation_def]
  set sSet : Set ℝ := { r : ℝ | ∃ τ ∈ Finset.Ico 1 N, r = |pearsonAcf S τ| }
  by_cases hN1 : N ≤ 1
  · have hempty : sSet = ∅ := by
      ext r
      simp only [sSet, Set.mem_ofPred_eq, Finset.mem_Ico, Set.mem_empty_iff_false, iff_false,
        not_exists, not_and]
      intro τ hτ
      omega
    rw [hempty, Real.sSup_empty]
    positivity
  · have hN : 0 < N := by omega
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [pearsonAcfBoundCheck, ite_eq_right_of_eq_false _ _ (eq_false hN1)] at hcheck
    have hden0 : den ≠ 0 := by
      intro h0
      rw [ite_eq_left_of_eq_true _ _ (eq_true h0)] at hcheck
      exact Bool.false_ne_true hcheck
    rw [ite_eq_right_of_eq_false _ _ (eq_false hden0)] at hcheck
    have hdenPos : (0 : ℝ) < den := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hden0)
    have hne : sSet.Nonempty := ⟨|pearsonAcf S 1|, 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩
    refine csSup_le hne ?_
    rintro r ⟨τ, hτ, rfl⟩
    have hτ1 : 1 ≤ τ := (Finset.mem_Ico.mp hτ).1
    have hτN : τ < N := (Finset.mem_Ico.mp hτ).2
    set s : ℤ := bitSignSumScan S N 0
    set vInt : ℤ := (N : ℤ) * (N : ℤ) - s * s
    set x : Fin N → ℝ := fun n ↦ bitSign (S n)
    set μ : ℝ := (N : ℝ)⁻¹ * ∑ n : Fin N, x n
    set v : ℝ := ∑ n : Fin N, (x n - μ) ^ 2
    have hs_eq : ∑ n : Fin N, x n = (s : ℝ) := by
      simp only [x, s, bitSignSumScan_univ]
      push_cast
      simp
    have hμ_eq : μ = (s : ℝ) / (N : ℝ) := by
      simp only [μ, hs_eq, div_eq_inv_mul]
    have hv_eq : v = (vInt : ℝ) / (N : ℝ) := by
      have hexp :
          v = ∑ n : Fin N, ((1 : ℝ) - 2 * μ * x n + μ ^ 2) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hx2 : x n ^ 2 = 1 := bitSign_sq (S n)
        linarith [show (x n - μ) ^ 2 = x n ^ 2 - 2 * μ * x n + μ ^ 2 by ring]
      rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        nsmul_eq_mul, mul_one, hs_eq, hμ_eq]
      simp only [vInt]
      push_cast
      field_simp [hNpos.ne']
      ring
    have hv_nonneg : 0 ≤ v := Finset.sum_nonneg fun n _ ↦ sq_nonneg _
    have hvInt_nonneg : 0 ≤ vInt := by
      have : (0 : ℝ) ≤ (vInt : ℝ) := by
        have := mul_nonneg hv_nonneg hNpos.le
        rw [hv_eq] at this
        simpa [hNpos.ne'] using this
      exact_mod_cast this
    rw [pearsonAcf_def, dite_eq_left_of_eq_true (eq_true hN)]
    change |if v = 0 then (1 : ℝ)
      else (∑ n : Fin N, (x n - μ) * (x ⟨(n.1 + τ) % N, Nat.mod_lt _ hN⟩ - μ)) / v| ≤
        (num : ℝ) / (den : ℝ)
    by_cases hvInt0 : vInt = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hvInt0), decide_eq_true_eq] at hcheck
      have hv0 : v = 0 := by rw [hv_eq, hvInt0]; simp
      rw [ite_eq_left_of_eq_true _ _ (eq_true hv0), abs_one, one_le_div hdenPos]
      exact Nat.cast_le.mpr hcheck
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hvInt0)] at hcheck
      have hvIntPos : (0 : ℝ) < (vInt : ℝ) := by
        have : (0 : ℤ) < vInt := lt_of_le_of_ne hvInt_nonneg (Ne.symm hvInt0)
        exact_mod_cast this
      have hv0 : v ≠ 0 := by
        rw [hv_eq]
        exact div_ne_zero hvIntPos.ne' hNpos.ne'
      rw [ite_eq_right_of_eq_false _ _ (eq_false hv0)]
      set c : ℤ := acfSumScan S τ N 0
      have hc_eq :
          (∑ n : Fin N, x n * x ⟨(n.1 + τ) % N, Nat.mod_lt _ hN⟩) = (c : ℝ) := by
        simp only [x, c, acfSumScan_univ S hτN]
        push_cast
        simp
      have hcov_eq :
          (∑ n : Fin N, (x n - μ) * (x ⟨(n.1 + τ) % N, Nat.mod_lt _ hN⟩ - μ)) =
            (((N : ℤ) * c - s * s : ℤ) : ℝ) / (N : ℝ) := by
        have hexp :
            (∑ n : Fin N, (x n - μ) * (x ⟨(n.1 + τ) % N, Nat.mod_lt _ hN⟩ - μ)) =
              (∑ n : Fin N, x n * x ⟨(n.1 + τ) % N, Nat.mod_lt _ hN⟩) -
              μ * (∑ n : Fin N, x ⟨(n.1 + τ) % N, Nat.mod_lt _ hN⟩) -
              μ * (∑ n : Fin N, x n) +
              (N : ℝ) * μ ^ 2 := by
          have h1 :
              (∑ n : Fin N, (x n - μ) * (x ⟨(n.1 + τ) % N, Nat.mod_lt _ hN⟩ - μ)) =
                ∑ n : Fin N, (x n * x ⟨(n.1 + τ) % N, Nat.mod_lt _ hN⟩ -
                  μ * x ⟨(n.1 + τ) % N, Nat.mod_lt _ hN⟩ - μ * x n + μ ^ 2) := by
            refine Finset.sum_congr rfl fun n _ ↦ by ring
          rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        rw [hexp, sum_cyclic_shift x τ hN, hc_eq, hs_eq, hμ_eq]
        push_cast
        field_simp [hNpos.ne']
        ring
      have hratio :
          (∑ n : Fin N, (x n - μ) * (x ⟨(n.1 + τ) % N, Nat.mod_lt _ hN⟩ - μ)) / v =
            (((N : ℤ) * c - s * s : ℤ) : ℝ) / (vInt : ℝ) := by
        rw [hcov_eq, hv_eq, div_div_div_cancel_right₀ hNpos.ne']
      rw [hratio, abs_div, abs_of_pos hvIntPos, div_le_div_iff₀ hvIntPos hdenPos]
      have hloop := pearsonAcfLoop_sound S (s * s) vInt num den (N - 1) hcheck τ hτ1 (by omega)
      have habs_cov :
          |(((N : ℤ) * c - s * s : ℤ) : ℝ)| = (((N : ℤ) * c - s * s).natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have habs_v : (vInt : ℝ) = (vInt.natAbs : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hvInt_nonneg]
      rw [habs_cov, habs_v]
      exact_mod_cast hloop

end Papers.arxiv_2603_13525
