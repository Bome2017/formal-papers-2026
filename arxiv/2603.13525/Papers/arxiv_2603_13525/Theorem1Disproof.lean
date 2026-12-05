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

public import Papers.arxiv_2603_13525.Correlation

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case-2 Disproof of Theorem 1 and Proof Claim L223

This module formalizes the Case-2 disproof of Theorem 1 (`IEEE-conference-template-062824.tex:
204-230`) and the intermediate proof claim `2 * N_{k-1}(S) ≤ N_k(S)` (`L223`), together with
non-vacuity witnesses showing that all standing and local hypotheses are jointly satisfiable.

## Main declarations

* `Papers.arxiv_2603_13525.Theorem1Inequality`: inequality claimed in Theorem 1.
* `Papers.arxiv_2603_13525.not_theorem1_empirical_correlationMeasure`,
  `not_theorem1_empirical_msCorrelationMeasure`, `not_theorem1_window_correlationMeasure`,
  `not_theorem1_window_msCorrelationMeasure`, `not_theorem1_cyclic_correlationMeasure`,
  `not_theorem1_cyclic_msCorrelationMeasure`: order-3 refutations via `alternatingSeq10`.
* `Papers.arxiv_2603_13525.mseq15`, `not_theorem1_empirical_acfCorrelation`,
  `not_theorem1_empirical_pearsonAcfCorrelation`, `not_theorem1_window_acfCorrelation`,
  `not_theorem1_window_pearsonAcfCorrelation`: order-2 autocorrelation refutations with all
  1-bit prefixes strictly positive.
* `Papers.arxiv_2603_13525.sparse16`, `not_theorem1_k2_empirical_correlationMeasure`,
  `not_theorem1_k2_empirical_msCorrelationMeasure`,
  `not_theorem1_k2_window_correlationMeasure`, `not_theorem1_k2_window_msCorrelationMeasure`,
  `not_theorem1_k2_cyclic_correlationMeasure`, `not_theorem1_k2_cyclic_msCorrelationMeasure`:
  order-2 correlation refutations with all 1-bit prefixes strictly positive.
* `Papers.arxiv_2603_13525.constZero10`, `not_two_mul_normalityMeasure_pred_le`,
  `not_two_mul_normalityMeasureLiteral_pred_le`: refutation of the proof claim
  `2 * N_{k-1}(S) ≤ N_k(S)` (`L223`).
* `Papers.arxiv_2603_13525.theorem1_hypotheses_nonvacuous`,
  `Papers.arxiv_2603_13525.theorem1_k2_acf_hypotheses_nonvacuous`: non-vacuity witnesses.

## Source correspondence

* `IEEE-conference-template-062824.tex`:
  - Theorem 1 (`L204-211`): `Theorem1Inequality`, refutations across transition models and
    correlation measures.
  - Proof inequality `2 N_{k-1}(S) ≤ N_k(S)` (`L223`): `not_two_mul_normalityMeasure_pred_le`,
    `not_two_mul_normalityMeasureLiteral_pred_le`.
-/

public section

namespace Papers.arxiv_2603_13525

/-! ### Theorem 1 Inequality Predicate and Helpers -/

/-- Inequality relating an empirical Markov transition probability `prob` to the order-`k`
correlation measure `corr`. -/
def Theorem1Inequality (k : ℕ) (corr prob : ℝ) : Prop :=
  |prob - 1 / 2| ≤ ((2 : ℝ) ^ (k - 2) * corr) / (1 - (2 : ℝ) ^ (k - 2) * corr)

/-- Unfolding equivalence for `Theorem1Inequality`. -/
@[simp]
theorem theorem1Inequality_iff (k : ℕ) (corr prob : ℝ) :
    Theorem1Inequality k corr prob ↔
      |prob - 1 / 2| ≤ ((2 : ℝ) ^ (k - 2) * corr) / (1 - (2 : ℝ) ^ (k - 2) * corr) := by
  rfl

private lemma not_theorem1Inequality_of_le {k : ℕ} {corr bound prob : ℝ}
    (hcorr : corr ≤ bound) (hlt : (2 : ℝ) ^ (k - 2) * bound < 1)
    (hprob : ((2 : ℝ) ^ (k - 2) * bound) / (1 - (2 : ℝ) ^ (k - 2) * bound) < |prob - 1 / 2|) :
    ¬ Theorem1Inequality k corr prob := by
  rw [theorem1Inequality_iff]
  intro hle
  set a : ℝ := (2 : ℝ) ^ (k - 2) * corr
  set b : ℝ := (2 : ℝ) ^ (k - 2) * bound
  have hab : a ≤ b := mul_le_mul_of_nonneg_left hcorr (by positivity)
  have hden_a : 0 < 1 - a := by linarith
  have hden_b : 0 < 1 - b := by linarith
  have hfrac : a / (1 - a) ≤ b / (1 - b) := by
    rw [div_le_div_iff₀ hden_a hden_b]
    nlinarith
  linarith

private lemma theorem1Inequality_of_half {k : ℕ} {corr prob : ℝ}
    (hcorr0 : 0 ≤ corr) (hlt : (2 : ℝ) ^ (k - 2) * corr < 1) (hprob : prob = 1 / 2) :
    Theorem1Inequality k corr prob := by
  rw [theorem1Inequality_iff, hprob, sub_self, abs_zero]
  have hnum : 0 ≤ (2 : ℝ) ^ (k - 2) * corr := by positivity
  have hden : 0 < 1 - (2 : ℝ) ^ (k - 2) * corr := by linarith
  exact div_nonneg hnum hden.le

private lemma fin1_fun_eq_const (V' : Fin 1 → Fin 2) : V' = fun _ ↦ V' 0 := by
  ext j
  rw [Fin.eq_zero j]

private lemma prefixVec_fin2_eq (V : Fin 2 → Fin 2) : prefixVec V = fun _ ↦ V 0 := by
  ext j
  rw [prefixVec_apply, Fin.eq_zero j]
  rfl

/-! ### Order-3 Refutations via `alternatingSeq10` -/

private lemma prefixVec_zero_one_zero :
    prefixVec (![0, 1, 0] : Fin 3 → Fin 2) = ![0, 1] := by
  ext j
  fin_cases j <;> rfl

/-- The 2-bit prefix `![0, 1]` occurs positively in `alternatingSeq10` for `patternCount`. -/
theorem alternatingSeq10_patternCount_two_pos :
    0 < patternCount alternatingSeq10 2 10 ![0, 1] := by
  decide

/-- The 2-bit prefix `![0, 1]` occurs positively in `alternatingSeq10` for `windowCount`. -/
theorem alternatingSeq10_windowCount_two_pos :
    0 < windowCount alternatingSeq10 2 ![0, 1] := by
  decide

/-- The 2-bit prefix `![0, 1]` occurs positively in `alternatingSeq10` for `cyclicCount`. -/
theorem alternatingSeq10_cyclicCount_two_pos :
    0 < cyclicCount alternatingSeq10 2 ![0, 1] := by
  decide

/-- Empirical Markov transition probability of `![0, 1, 0]` in `alternatingSeq10` equals `1`. -/
theorem alternatingSeq10_empiricalTransitionProb :
    empiricalTransitionProb alternatingSeq10 3 ![0, 1, 0] = 1 := by
  rw [empiricalTransitionProb_def, prefixVec_zero_one_zero]
  have h3 : patternCount alternatingSeq10 3 10 ![0, 1, 0] = 3 := by decide
  have h2 : patternCount alternatingSeq10 2 10 ![0, 1] = 3 := by decide
  rw [h3, h2]
  norm_num

/-- Sliding-window Markov transition probability of `![0, 1, 0]` in `alternatingSeq10` equals
`9 / 10`. -/
theorem alternatingSeq10_windowTransitionProb :
    windowTransitionProb alternatingSeq10 3 ![0, 1, 0] = 9 / 10 := by
  rw [windowTransitionProb_def, prefixVec_zero_one_zero]
  have h3 : windowCount alternatingSeq10 3 ![0, 1, 0] = 4 := by decide
  have h2 : windowCount alternatingSeq10 2 ![0, 1] = 5 := by decide
  rw [h3, h2]
  norm_num

/-- Cyclic Markov transition probability of `![0, 1, 0]` in `alternatingSeq10` equals `1`. -/
theorem alternatingSeq10_cyclicTransitionProb :
    cyclicTransitionProb alternatingSeq10 3 ![0, 1, 0] = 1 := by
  rw [cyclicTransitionProb_def, prefixVec_zero_one_zero]
  have h3 : cyclicCount alternatingSeq10 3 ![0, 1, 0] = 5 := by decide
  have h2 : cyclicCount alternatingSeq10 2 ![0, 1] = 5 := by decide
  rw [h3, h2]
  norm_num

private lemma alternatingSeq10_two_mul_corr_lt_one :
    (2 : ℝ) ^ (3 - 2) * correlationMeasure alternatingSeq10 3 < 1 := by
  have hpow : (2 : ℝ) ^ (3 - 2) = 2 := by norm_num
  rw [hpow]
  linarith [alternatingSeq10_correlationMeasure_three_le]

private lemma alternatingSeq10_two_mul_ms_lt_one :
    (2 : ℝ) ^ (3 - 2) * msCorrelationMeasure alternatingSeq10 3 < 1 := by
  have hpow : (2 : ℝ) ^ (3 - 2) = 2 := by norm_num
  rw [hpow]
  linarith [alternatingSeq10_msCorrelationMeasure_three_le]

private lemma not_theorem1_alt_corr {prob : ℝ} (hprob : prob = 1 ∨ prob = 9 / 10) :
    ¬ Theorem1Inequality 3 (correlationMeasure alternatingSeq10 3) prob := by
  refine not_theorem1Inequality_of_le alternatingSeq10_correlationMeasure_three_le
    (by norm_num) ?_
  rcases hprob with rfl | rfl <;> norm_num

private lemma not_theorem1_alt_ms {prob : ℝ} (hprob : prob = 1 ∨ prob = 9 / 10) :
    ¬ Theorem1Inequality 3 (msCorrelationMeasure alternatingSeq10 3) prob := by
  refine not_theorem1Inequality_of_le alternatingSeq10_msCorrelationMeasure_three_le
    (by norm_num) ?_
  rcases hprob with rfl | rfl <;> norm_num

/-- Refutation of the empirical transition inequality for `correlationMeasure` at order `3`. -/
theorem not_theorem1_empirical_correlationMeasure :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) (V : Fin k → Fin 2),
      2 ≤ k → k < N →
      0 < patternCount S (k - 1) N (prefixVec V) →
      (2 : ℝ) ^ (k - 2) * correlationMeasure S k < 1 →
      Theorem1Inequality k (correlationMeasure S k) (empiricalTransitionProb S k V) := by
  intro h
  have hpos : 0 < patternCount alternatingSeq10 (3 - 1) 10 (prefixVec ![0, 1, 0]) := by
    rw [prefixVec_zero_one_zero]
    exact alternatingSeq10_patternCount_two_pos
  exact not_theorem1_alt_corr (Or.inl alternatingSeq10_empiricalTransitionProb)
    (h alternatingSeq10 3 ![0, 1, 0] (by omega) (by omega) hpos
      alternatingSeq10_two_mul_corr_lt_one)

/-- Refutation of the empirical transition inequality for `msCorrelationMeasure` at order `3`. -/
theorem not_theorem1_empirical_msCorrelationMeasure :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) (V : Fin k → Fin 2),
      2 ≤ k → k < N →
      0 < patternCount S (k - 1) N (prefixVec V) →
      (2 : ℝ) ^ (k - 2) * msCorrelationMeasure S k < 1 →
      Theorem1Inequality k (msCorrelationMeasure S k) (empiricalTransitionProb S k V) := by
  intro h
  have hpos : 0 < patternCount alternatingSeq10 (3 - 1) 10 (prefixVec ![0, 1, 0]) := by
    rw [prefixVec_zero_one_zero]
    exact alternatingSeq10_patternCount_two_pos
  exact not_theorem1_alt_ms (Or.inl alternatingSeq10_empiricalTransitionProb)
    (h alternatingSeq10 3 ![0, 1, 0] (by omega) (by omega) hpos alternatingSeq10_two_mul_ms_lt_one)

/-- Refutation of the sliding-window transition inequality for `correlationMeasure` at order `3`.
-/
theorem not_theorem1_window_correlationMeasure :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) (V : Fin k → Fin 2),
      2 ≤ k → k < N →
      0 < windowCount S (k - 1) (prefixVec V) →
      (2 : ℝ) ^ (k - 2) * correlationMeasure S k < 1 →
      Theorem1Inequality k (correlationMeasure S k) (windowTransitionProb S k V) := by
  intro h
  have hpos : 0 < windowCount alternatingSeq10 (3 - 1) (prefixVec ![0, 1, 0]) := by
    rw [prefixVec_zero_one_zero]
    exact alternatingSeq10_windowCount_two_pos
  exact not_theorem1_alt_corr (Or.inr alternatingSeq10_windowTransitionProb)
    (h alternatingSeq10 3 ![0, 1, 0] (by omega) (by omega) hpos
      alternatingSeq10_two_mul_corr_lt_one)

/-- Refutation of the sliding-window transition inequality for `msCorrelationMeasure` at
order `3`. -/
theorem not_theorem1_window_msCorrelationMeasure :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) (V : Fin k → Fin 2),
      2 ≤ k → k < N →
      0 < windowCount S (k - 1) (prefixVec V) →
      (2 : ℝ) ^ (k - 2) * msCorrelationMeasure S k < 1 →
      Theorem1Inequality k (msCorrelationMeasure S k) (windowTransitionProb S k V) := by
  intro h
  have hpos : 0 < windowCount alternatingSeq10 (3 - 1) (prefixVec ![0, 1, 0]) := by
    rw [prefixVec_zero_one_zero]
    exact alternatingSeq10_windowCount_two_pos
  exact not_theorem1_alt_ms (Or.inr alternatingSeq10_windowTransitionProb)
    (h alternatingSeq10 3 ![0, 1, 0] (by omega) (by omega) hpos alternatingSeq10_two_mul_ms_lt_one)

/-- Refutation of the cyclic transition inequality for `correlationMeasure` at order `3`. -/
theorem not_theorem1_cyclic_correlationMeasure :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) (V : Fin k → Fin 2),
      2 ≤ k → k < N →
      0 < cyclicCount S (k - 1) (prefixVec V) →
      (2 : ℝ) ^ (k - 2) * correlationMeasure S k < 1 →
      Theorem1Inequality k (correlationMeasure S k) (cyclicTransitionProb S k V) := by
  intro h
  have hpos : 0 < cyclicCount alternatingSeq10 (3 - 1) (prefixVec ![0, 1, 0]) := by
    rw [prefixVec_zero_one_zero]
    exact alternatingSeq10_cyclicCount_two_pos
  exact not_theorem1_alt_corr (Or.inl alternatingSeq10_cyclicTransitionProb)
    (h alternatingSeq10 3 ![0, 1, 0] (by omega) (by omega) hpos
      alternatingSeq10_two_mul_corr_lt_one)

/-- Refutation of the cyclic transition inequality for `msCorrelationMeasure` at order `3`. -/
theorem not_theorem1_cyclic_msCorrelationMeasure :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) (V : Fin k → Fin 2),
      2 ≤ k → k < N →
      0 < cyclicCount S (k - 1) (prefixVec V) →
      (2 : ℝ) ^ (k - 2) * msCorrelationMeasure S k < 1 →
      Theorem1Inequality k (msCorrelationMeasure S k) (cyclicTransitionProb S k V) := by
  intro h
  have hpos : 0 < cyclicCount alternatingSeq10 (3 - 1) (prefixVec ![0, 1, 0]) := by
    rw [prefixVec_zero_one_zero]
    exact alternatingSeq10_cyclicCount_two_pos
  exact not_theorem1_alt_ms (Or.inl alternatingSeq10_cyclicTransitionProb)
    (h alternatingSeq10 3 ![0, 1, 0] (by omega) (by omega) hpos alternatingSeq10_two_mul_ms_lt_one)

/-! ### Order-2 Refutations with All 1-Bit Prefixes Nonzero -/

/-- Length-15 binary LFSR `m`-sequence (`x^4 + x + 1`). -/
@[expose] def mseq15 : Fin 15 → Fin 2 :=
  ![1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1]

/-- Uncentered cyclic autocorrelation measure of `mseq15` is at most `1 / 15`. -/
theorem mseq15_acfCorrelation_le : acfCorrelation mseq15 ≤ 1 / 15 := by
  have hchk : acfBoundCheck mseq15 1 = true := by decide
  simpa using acfCorrelation_le_of_check mseq15 1 hchk

/-- Circular Pearson autocorrelation measure of `mseq15` is at most `1 / 14`. -/
theorem mseq15_pearsonAcfCorrelation_le : pearsonAcfCorrelation mseq15 ≤ 1 / 14 := by
  have hchk : pearsonAcfBoundCheck mseq15 1 14 = true := by decide
  simpa using pearsonAcfCorrelation_le_of_check mseq15 1 14 hchk

/-- Order-2 normalized correlation measure of `mseq15` is at most `4 / 15`. -/
theorem mseq15_correlationMeasure_two_le : correlationMeasure mseq15 2 ≤ 4 / 15 := by
  have hchk : corrSum2D0BoundCheck mseq15 4 = true := by decide
  simpa using correlationMeasure_two_le_of_check mseq15 4 hchk

/-- Order-2 Mauduit--Sárközy correlation measure of `mseq15` is at most `5 / 15`. -/
theorem mseq15_msCorrelationMeasure_two_le : msCorrelationMeasure mseq15 2 ≤ 5 / 15 := by
  have hchk : corrSum2MSBoundCheck mseq15 5 = true := by decide
  simpa using msCorrelationMeasure_two_le_of_check mseq15 5 hchk

/-- Every 1-bit prefix occurs positively in `mseq15` under `patternCount`. -/
theorem mseq15_patternCount_one_pos (b : Fin 2) :
    0 < patternCount mseq15 1 15 (fun _ ↦ b) := by
  fin_cases b <;> decide

/-- Every 1-bit prefix occurs positively in `mseq15` under `windowCount`. -/
theorem mseq15_windowCount_one_pos (b : Fin 2) :
    0 < windowCount mseq15 1 (fun _ ↦ b) := by
  fin_cases b <;> decide

/-- Every 1-bit prefix occurs positively in `mseq15` under `cyclicCount`. -/
theorem mseq15_cyclicCount_one_pos (b : Fin 2) :
    0 < cyclicCount mseq15 1 (fun _ ↦ b) := by
  fin_cases b <;> decide

private lemma mseq15_empiricalTransitionProb_one_one :
    empiricalTransitionProb mseq15 2 ![1, 1] = 1 / 3 := by
  rw [empiricalTransitionProb_def, prefixVec_fin2_eq]
  have h2 : patternCount mseq15 2 15 ![1, 1] = 2 := by decide
  have h1 : patternCount mseq15 1 15 (fun _ ↦ 1) = 6 := by decide
  change (patternCount mseq15 2 15 ![1, 1] : ℝ) /
      (patternCount mseq15 1 15 (fun _ ↦ 1) : ℝ) = 1 / 3
  rw [h2, h1]
  norm_num

private lemma mseq15_windowTransitionProb_zero_one :
    windowTransitionProb mseq15 2 ![0, 1] = 30 / 49 := by
  rw [windowTransitionProb_def, prefixVec_fin2_eq]
  have h2 : windowCount mseq15 2 ![0, 1] = 4 := by decide
  have h1 : windowCount mseq15 1 (fun _ ↦ 0) = 7 := by decide
  change ((windowCount mseq15 2 ![0, 1] : ℝ) / ((15 + 1 - 2 : ℕ) : ℝ)) /
      ((windowCount mseq15 1 (fun _ ↦ 0) : ℝ) / ((15 + 1 - 1 : ℕ) : ℝ)) = 30 / 49
  rw [h2, h1]
  norm_num

/-- Order-2 refutation of the empirical transition inequality for `acfCorrelation` with all 1-bit
prefixes occurring positively. -/
theorem not_theorem1_empirical_acfCorrelation :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (V : Fin 2 → Fin 2),
      2 < N →
      (∀ V' : Fin 1 → Fin 2, 0 < patternCount S 1 N V') →
      acfCorrelation S < 1 →
      Theorem1Inequality 2 (acfCorrelation S) (empiricalTransitionProb S 2 V) := by
  intro h
  have hpos : ∀ V' : Fin 1 → Fin 2, 0 < patternCount mseq15 1 15 V' := fun V' ↦ by
    rw [fin1_fun_eq_const V']
    exact mseq15_patternCount_one_pos (V' 0)
  have hcorr := mseq15_acfCorrelation_le
  have hlt : acfCorrelation mseq15 < 1 := by linarith
  have hineq := h mseq15 ![1, 1] (by omega) hpos hlt
  refine not_theorem1Inequality_of_le hcorr
    (by norm_num) ?_ hineq
  rw [mseq15_empiricalTransitionProb_one_one]
  norm_num

/-- Order-2 refutation of the empirical transition inequality for `pearsonAcfCorrelation` with all
1-bit prefixes occurring positively. -/
theorem not_theorem1_empirical_pearsonAcfCorrelation :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (V : Fin 2 → Fin 2),
      2 < N →
      (∀ V' : Fin 1 → Fin 2, 0 < patternCount S 1 N V') →
      pearsonAcfCorrelation S < 1 →
      Theorem1Inequality 2 (pearsonAcfCorrelation S) (empiricalTransitionProb S 2 V) := by
  intro h
  have hpos : ∀ V' : Fin 1 → Fin 2, 0 < patternCount mseq15 1 15 V' := fun V' ↦ by
    rw [fin1_fun_eq_const V']
    exact mseq15_patternCount_one_pos (V' 0)
  have hcorr := mseq15_pearsonAcfCorrelation_le
  have hlt : pearsonAcfCorrelation mseq15 < 1 := by linarith
  have hineq := h mseq15 ![1, 1] (by omega) hpos hlt
  refine not_theorem1Inequality_of_le hcorr
    (by norm_num) ?_ hineq
  rw [mseq15_empiricalTransitionProb_one_one]
  norm_num

/-- Order-2 refutation of the sliding-window transition inequality for `acfCorrelation` with all
1-bit prefixes occurring positively. -/
theorem not_theorem1_window_acfCorrelation :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (V : Fin 2 → Fin 2),
      2 < N →
      (∀ V' : Fin 1 → Fin 2, 0 < windowCount S 1 V') →
      acfCorrelation S < 1 →
      Theorem1Inequality 2 (acfCorrelation S) (windowTransitionProb S 2 V) := by
  intro h
  have hpos : ∀ V' : Fin 1 → Fin 2, 0 < windowCount mseq15 1 V' := fun V' ↦ by
    rw [fin1_fun_eq_const V']
    exact mseq15_windowCount_one_pos (V' 0)
  have hcorr := mseq15_acfCorrelation_le
  have hlt : acfCorrelation mseq15 < 1 := by linarith
  have hineq := h mseq15 ![0, 1] (by omega) hpos hlt
  refine not_theorem1Inequality_of_le hcorr
    (by norm_num) ?_ hineq
  rw [mseq15_windowTransitionProb_zero_one]
  norm_num

/-- Order-2 refutation of the sliding-window transition inequality for `pearsonAcfCorrelation`
with all 1-bit prefixes occurring positively. -/
theorem not_theorem1_window_pearsonAcfCorrelation :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (V : Fin 2 → Fin 2),
      2 < N →
      (∀ V' : Fin 1 → Fin 2, 0 < windowCount S 1 V') →
      pearsonAcfCorrelation S < 1 →
      Theorem1Inequality 2 (pearsonAcfCorrelation S) (windowTransitionProb S 2 V) := by
  intro h
  have hpos : ∀ V' : Fin 1 → Fin 2, 0 < windowCount mseq15 1 V' := fun V' ↦ by
    rw [fin1_fun_eq_const V']
    exact mseq15_windowCount_one_pos (V' 0)
  have hcorr := mseq15_pearsonAcfCorrelation_le
  have hlt : pearsonAcfCorrelation mseq15 < 1 := by linarith
  have hineq := h mseq15 ![0, 1] (by omega) hpos hlt
  refine not_theorem1Inequality_of_le hcorr
    (by norm_num) ?_ hineq
  rw [mseq15_windowTransitionProb_zero_one]
  norm_num

/-- Length-16 binary sequence with four non-adjacent `1`s (linearly and cyclically) and
`C_2^{MS}(S) ≤ 5 / 16 < 1 / 3`. -/
@[expose] def sparse16 : Fin 16 → Fin 2 :=
  ![1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0]

/-- Order-2 normalized correlation measure of `sparse16` is at most `1 / 4`. -/
theorem sparse16_correlationMeasure_two_le : correlationMeasure sparse16 2 ≤ 4 / 16 := by
  have hchk : corrSum2D0BoundCheck sparse16 4 = true := by decide
  simpa using correlationMeasure_two_le_of_check sparse16 4 hchk

/-- Order-2 Mauduit--Sárközy correlation measure of `sparse16` is at most `5 / 16`. -/
theorem sparse16_msCorrelationMeasure_two_le : msCorrelationMeasure sparse16 2 ≤ 5 / 16 := by
  have hchk : corrSum2MSBoundCheck sparse16 5 = true := by decide
  simpa using msCorrelationMeasure_two_le_of_check sparse16 5 hchk

/-- Every 1-bit prefix occurs positively in `sparse16` under `patternCount`. -/
theorem sparse16_patternCount_one_pos (b : Fin 2) :
    0 < patternCount sparse16 1 16 (fun _ ↦ b) := by
  fin_cases b <;> decide

/-- Every 1-bit prefix occurs positively in `sparse16` under `windowCount`. -/
theorem sparse16_windowCount_one_pos (b : Fin 2) :
    0 < windowCount sparse16 1 (fun _ ↦ b) := by
  fin_cases b <;> decide

/-- Every 1-bit prefix occurs positively in `sparse16` under `cyclicCount`. -/
theorem sparse16_cyclicCount_one_pos (b : Fin 2) :
    0 < cyclicCount sparse16 1 (fun _ ↦ b) := by
  fin_cases b <;> decide

private lemma sparse16_empiricalTransitionProb_one_one :
    empiricalTransitionProb sparse16 2 ![1, 1] = 0 := by
  rw [empiricalTransitionProb_def]
  have h2 : patternCount sparse16 2 16 ![1, 1] = 0 := by decide
  rw [h2, Nat.cast_zero, zero_div]

private lemma sparse16_windowTransitionProb_one_one :
    windowTransitionProb sparse16 2 ![1, 1] = 0 := by
  rw [windowTransitionProb_def]
  have h2 : windowCount sparse16 2 ![1, 1] = 0 := by decide
  rw [h2, Nat.cast_zero, zero_div, zero_div]

private lemma sparse16_cyclicTransitionProb_one_one :
    cyclicTransitionProb sparse16 2 ![1, 1] = 0 := by
  rw [cyclicTransitionProb_def]
  have h2 : cyclicCount sparse16 2 ![1, 1] = 0 := by decide
  rw [h2, Nat.cast_zero, zero_div]

private lemma sparse16_corr_lt_one : correlationMeasure sparse16 2 < 1 := by
  linarith [sparse16_correlationMeasure_two_le]

private lemma sparse16_ms_lt_one : msCorrelationMeasure sparse16 2 < 1 := by
  linarith [sparse16_msCorrelationMeasure_two_le]

private lemma not_theorem1_sparse_corr {prob : ℝ} (hprob : prob = 0) :
    ¬ Theorem1Inequality 2 (correlationMeasure sparse16 2) prob := by
  refine not_theorem1Inequality_of_le sparse16_correlationMeasure_two_le (by norm_num) ?_
  rw [hprob]
  norm_num

private lemma not_theorem1_sparse_ms {prob : ℝ} (hprob : prob = 0) :
    ¬ Theorem1Inequality 2 (msCorrelationMeasure sparse16 2) prob := by
  refine not_theorem1Inequality_of_le sparse16_msCorrelationMeasure_two_le (by norm_num) ?_
  rw [hprob]
  norm_num

/-- Order-2 refutation of the empirical transition inequality for `correlationMeasure` with all
1-bit prefixes occurring positively. -/
theorem not_theorem1_k2_empirical_correlationMeasure :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (V : Fin 2 → Fin 2),
      2 < N →
      (∀ V' : Fin 1 → Fin 2, 0 < patternCount S 1 N V') →
      correlationMeasure S 2 < 1 →
      Theorem1Inequality 2 (correlationMeasure S 2) (empiricalTransitionProb S 2 V) := by
  intro h
  have hpos : ∀ V' : Fin 1 → Fin 2, 0 < patternCount sparse16 1 16 V' := fun V' ↦ by
    rw [fin1_fun_eq_const V']
    exact sparse16_patternCount_one_pos (V' 0)
  exact not_theorem1_sparse_corr sparse16_empiricalTransitionProb_one_one
    (h sparse16 ![1, 1] (by omega) hpos sparse16_corr_lt_one)

/-- Order-2 refutation of the empirical transition inequality for `msCorrelationMeasure` with all
1-bit prefixes occurring positively. -/
theorem not_theorem1_k2_empirical_msCorrelationMeasure :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (V : Fin 2 → Fin 2),
      2 < N →
      (∀ V' : Fin 1 → Fin 2, 0 < patternCount S 1 N V') →
      msCorrelationMeasure S 2 < 1 →
      Theorem1Inequality 2 (msCorrelationMeasure S 2) (empiricalTransitionProb S 2 V) := by
  intro h
  have hpos : ∀ V' : Fin 1 → Fin 2, 0 < patternCount sparse16 1 16 V' := fun V' ↦ by
    rw [fin1_fun_eq_const V']
    exact sparse16_patternCount_one_pos (V' 0)
  exact not_theorem1_sparse_ms sparse16_empiricalTransitionProb_one_one
    (h sparse16 ![1, 1] (by omega) hpos sparse16_ms_lt_one)

/-- Order-2 refutation of the sliding-window transition inequality for `correlationMeasure` with
all 1-bit prefixes occurring positively. -/
theorem not_theorem1_k2_window_correlationMeasure :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (V : Fin 2 → Fin 2),
      2 < N →
      (∀ V' : Fin 1 → Fin 2, 0 < windowCount S 1 V') →
      correlationMeasure S 2 < 1 →
      Theorem1Inequality 2 (correlationMeasure S 2) (windowTransitionProb S 2 V) := by
  intro h
  have hpos : ∀ V' : Fin 1 → Fin 2, 0 < windowCount sparse16 1 V' := fun V' ↦ by
    rw [fin1_fun_eq_const V']
    exact sparse16_windowCount_one_pos (V' 0)
  exact not_theorem1_sparse_corr sparse16_windowTransitionProb_one_one
    (h sparse16 ![1, 1] (by omega) hpos sparse16_corr_lt_one)

/-- Order-2 refutation of the sliding-window transition inequality for `msCorrelationMeasure` with
all 1-bit prefixes occurring positively. -/
theorem not_theorem1_k2_window_msCorrelationMeasure :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (V : Fin 2 → Fin 2),
      2 < N →
      (∀ V' : Fin 1 → Fin 2, 0 < windowCount S 1 V') →
      msCorrelationMeasure S 2 < 1 →
      Theorem1Inequality 2 (msCorrelationMeasure S 2) (windowTransitionProb S 2 V) := by
  intro h
  have hpos : ∀ V' : Fin 1 → Fin 2, 0 < windowCount sparse16 1 V' := fun V' ↦ by
    rw [fin1_fun_eq_const V']
    exact sparse16_windowCount_one_pos (V' 0)
  exact not_theorem1_sparse_ms sparse16_windowTransitionProb_one_one
    (h sparse16 ![1, 1] (by omega) hpos sparse16_ms_lt_one)

/-- Order-2 refutation of the cyclic transition inequality for `correlationMeasure` with all 1-bit
prefixes occurring positively. -/
theorem not_theorem1_k2_cyclic_correlationMeasure :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (V : Fin 2 → Fin 2),
      2 < N →
      (∀ V' : Fin 1 → Fin 2, 0 < cyclicCount S 1 V') →
      correlationMeasure S 2 < 1 →
      Theorem1Inequality 2 (correlationMeasure S 2) (cyclicTransitionProb S 2 V) := by
  intro h
  have hpos : ∀ V' : Fin 1 → Fin 2, 0 < cyclicCount sparse16 1 V' := fun V' ↦ by
    rw [fin1_fun_eq_const V']
    exact sparse16_cyclicCount_one_pos (V' 0)
  exact not_theorem1_sparse_corr sparse16_cyclicTransitionProb_one_one
    (h sparse16 ![1, 1] (by omega) hpos sparse16_corr_lt_one)

/-- Order-2 refutation of the cyclic transition inequality for `msCorrelationMeasure` with all
1-bit prefixes occurring positively. -/
theorem not_theorem1_k2_cyclic_msCorrelationMeasure :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (V : Fin 2 → Fin 2),
      2 < N →
      (∀ V' : Fin 1 → Fin 2, 0 < cyclicCount S 1 V') →
      msCorrelationMeasure S 2 < 1 →
      Theorem1Inequality 2 (msCorrelationMeasure S 2) (cyclicTransitionProb S 2 V) := by
  intro h
  have hpos : ∀ V' : Fin 1 → Fin 2, 0 < cyclicCount sparse16 1 V' := fun V' ↦ by
    rw [fin1_fun_eq_const V']
    exact sparse16_cyclicCount_one_pos (V' 0)
  exact not_theorem1_sparse_ms sparse16_cyclicTransitionProb_one_one
    (h sparse16 ![1, 1] (by omega) hpos sparse16_ms_lt_one)

/-! ### Refutation of the Proof Claim `2 * N_{k-1}(S) ≤ N_k(S)` -/

/-- Constant-zero binary sequence of length `10`. -/
@[expose] def constZero10 : Fin 10 → Fin 2 := fun _ ↦ 0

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

/-- Lower bound `N_1(constZero10) ≥ 3 / 10`. -/
theorem constZero10_normalityMeasure_one_ge :
    (3 : ℝ) / 10 ≤ normalityMeasure constZero10 1 := by
  rw [normalityMeasure_def]
  have hcount : patternCount constZero10 1 10 (fun _ ↦ 0) = 8 := by decide
  have hmem :
      (3 : ℝ) / 10 ∈ { r : ℝ | ∃ M ∈ Finset.Icc 1 10, ∃ V : Fin 1 → Fin 2,
        r = ((10 : ℕ) : ℝ)⁻¹ *
          |(patternCount constZero10 1 M V : ℝ) - (M : ℝ) * ((2 : ℝ) ^ 1)⁻¹| } := by
    refine ⟨10, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, fun _ ↦ 0, ?_⟩
    rw [hcount]
    norm_num
  exact le_csSup (normalityMeasure_bddAbove constZero10 1) hmem

/-- Upper bound `N_2(constZero10) ≤ 9 / 20`. -/
theorem constZero10_normalityMeasure_two_le :
    normalityMeasure constZero10 2 ≤ 9 / 20 := by
  rw [normalityMeasure_def]
  refine csSup_le ?_ ?_
  · refine ⟨((10 : ℕ) : ℝ)⁻¹ *
        |(patternCount constZero10 2 1 (fun _ ↦ 0) : ℝ) - (1 : ℝ) * ((2 : ℝ) ^ 2)⁻¹|,
      1, Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩, fun _ ↦ 0, by simp⟩
  · rintro r ⟨M, hM, V, rfl⟩
    have hM10 : M ≤ 10 := (Finset.mem_Icc.mp hM).2
    have hpc : patternCount constZero10 2 M V ≤ M - 3 := by
      rw [patternCount_def]
      simp only [hM10, ↓reduceIte]
      calc
        ((Finset.Ico 1 (M - 2)).filter _).card ≤ (Finset.Ico 1 (M - 2)).card :=
          Finset.card_filter_le _ _
        _ = M - 2 - 1 := Nat.card_Ico 1 (M - 2)
        _ = M - 3 := by omega
    by_cases hM3 : M ≤ 3
    · have hpc0 : patternCount constZero10 2 M V = 0 := by omega
      have hM3R : (M : ℝ) ≤ 3 := Nat.cast_le.mpr hM3
      rw [hpc0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      norm_num
      linarith
    · have hpcR : (patternCount constZero10 2 M V : ℝ) ≤ (M : ℝ) - 3 := by
        have hnat : patternCount constZero10 2 M V + 3 ≤ M := by omega
        have hreal : (patternCount constZero10 2 M V : ℝ) + 3 ≤ (M : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hM10R : (M : ℝ) ≤ 10 := Nat.cast_le.mpr hM10
      have hM0R : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have hpc0 : (0 : ℝ) ≤ patternCount constZero10 2 M V := Nat.cast_nonneg _
      have habs :
          |(patternCount constZero10 2 M V : ℝ) - (M : ℝ) * ((2 : ℝ) ^ 2)⁻¹| ≤ 9 / 2 := by
        rw [abs_le]
        constructor <;> linarith
      calc
        ((10 : ℕ) : ℝ)⁻¹ *
            |(patternCount constZero10 2 M V : ℝ) - (M : ℝ) * ((2 : ℝ) ^ 2)⁻¹|
          ≤ ((10 : ℕ) : ℝ)⁻¹ * (9 / 2) := by gcongr
        _ = 9 / 20 := by norm_num

/-- Refutation of `2 * N_{k-1}(S) ≤ N_k(S)` for the repaired normality measure at `k = 2`. -/
theorem not_two_mul_normalityMeasure_pred_le :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (k : ℕ), 2 ≤ k → k < N →
      2 * normalityMeasure S (k - 1) ≤ normalityMeasure S k := by
  intro h
  have hle := h constZero10 2 (by omega) (by omega)
  have h1 := constZero10_normalityMeasure_one_ge
  have h2 := constZero10_normalityMeasure_two_le
  linarith

/-- Refutation of `2 * N_{k-1}(S) ≤ N_k(S)` for the literal normality measure at `k = 2`. -/
theorem not_two_mul_normalityMeasureLiteral_pred_le :
    ¬ ∀ {N : ℕ} (S : Fin N → Fin 2) (k : ℕ), 2 ≤ k → k < N →
      2 * normalityMeasureLiteral S (k - 1) ≤ normalityMeasureLiteral S k := by
  intro h
  have hle := h constZero10 2 (by omega) (by omega)
  have h1 : (1 : ℝ) / 2 ≤ normalityMeasureLiteral constZero10 1 := by
    simpa using normalityMeasureLiteral_ge_inv_two_pow constZero10 1 (by decide)
  have h2 : normalityMeasureLiteral constZero10 2 ≤ 3 / 4 := by
    rw [normalityMeasureLiteral_def]
    refine csSup_le ?_ ?_
    · refine ⟨|(patternCount constZero10 2 1 (fun _ ↦ 0) : ℝ) / (1 : ℝ) - ((2 : ℝ) ^ 2)⁻¹|,
        1, Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩, fun _ ↦ 0, by simp⟩
    · rintro r ⟨M, hM, V, rfl⟩
      have hM1 : 1 ≤ M := (Finset.mem_Icc.mp hM).1
      have hMN : M ≤ 10 := (Finset.mem_Icc.mp hM).2
      have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
      have hpc : patternCount constZero10 2 M V ≤ M := by
        rw [patternCount_def]
        simp only [hMN, ↓reduceIte]
        calc
          ((Finset.Ico 1 (M - 2)).filter _).card ≤ (Finset.Ico 1 (M - 2)).card :=
            Finset.card_filter_le _ _
          _ = M - 2 - 1 := Nat.card_Ico 1 (M - 2)
          _ ≤ M := by omega
      have hdiv0 : 0 ≤ (patternCount constZero10 2 M V : ℝ) / (M : ℝ) := by positivity
      have hdiv1 : (patternCount constZero10 2 M V : ℝ) / (M : ℝ) ≤ 1 := by
        rw [div_le_one hMpos]
        exact Nat.cast_le.mpr hpc
      rw [abs_le]
      constructor <;> norm_num <;> linarith
  linarith

/-! ### Non-Vacuity Witnesses -/

/-- Joint satisfiability of all Theorem 1 hypotheses, both on the order-3 counterexample
`alternatingSeq10` and on `mseq15` where the inequality holds. -/
theorem theorem1_hypotheses_nonvacuous :
    (∃ (N : ℕ) (S : Fin N → Fin 2) (k : ℕ) (V : Fin k → Fin 2),
      2 ≤ k ∧ k < N ∧
      0 < patternCount S (k - 1) N (prefixVec V) ∧
      0 < windowCount S (k - 1) (prefixVec V) ∧
      0 < cyclicCount S (k - 1) (prefixVec V) ∧
      (2 : ℝ) ^ (k - 2) * correlationMeasure S k < 1 ∧
      (2 : ℝ) ^ (k - 2) * msCorrelationMeasure S k < 1) ∧
    (∃ (N : ℕ) (S : Fin N → Fin 2) (k : ℕ) (V : Fin k → Fin 2),
      2 ≤ k ∧ k < N ∧
      (∀ V' : Fin (k - 1) → Fin 2, 0 < patternCount S (k - 1) N V') ∧
      (2 : ℝ) ^ (k - 2) * correlationMeasure S k < 1 ∧
      (2 : ℝ) ^ (k - 2) * msCorrelationMeasure S k < 1 ∧
      Theorem1Inequality k (correlationMeasure S k) (empiricalTransitionProb S k V) ∧
      Theorem1Inequality k (msCorrelationMeasure S k) (empiricalTransitionProb S k V)) := by
  constructor
  · refine ⟨10, alternatingSeq10, 3, ![0, 1, 0], by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [prefixVec_zero_one_zero]; exact alternatingSeq10_patternCount_two_pos
    · rw [prefixVec_zero_one_zero]; exact alternatingSeq10_windowCount_two_pos
    · rw [prefixVec_zero_one_zero]; exact alternatingSeq10_cyclicCount_two_pos
    · have hpow : (2 : ℝ) ^ (3 - 2) = 2 := by norm_num
      rw [hpow]
      linarith [alternatingSeq10_correlationMeasure_three_le]
    · have hpow : (2 : ℝ) ^ (3 - 2) = 2 := by norm_num
      rw [hpow]
      linarith [alternatingSeq10_msCorrelationMeasure_three_le]
  · refine ⟨15, mseq15, 2, ![1, 0], by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro V'
      rw [fin1_fun_eq_const V']
      exact mseq15_patternCount_one_pos (V' 0)
    · have hpow : (2 : ℝ) ^ (2 - 2) = 1 := by norm_num
      rw [hpow]
      linarith [mseq15_correlationMeasure_two_le]
    · have hpow : (2 : ℝ) ^ (2 - 2) = 1 := by norm_num
      rw [hpow]
      linarith [mseq15_msCorrelationMeasure_two_le]
    · have hemp : empiricalTransitionProb mseq15 2 ![1, 0] = 1 / 2 := by
        rw [empiricalTransitionProb_def, prefixVec_fin2_eq]
        have h2 : patternCount mseq15 2 15 ![1, 0] = 3 := by decide
        have h1 : patternCount mseq15 1 15 (fun _ ↦ 1) = 6 := by decide
        change (patternCount mseq15 2 15 ![1, 0] : ℝ) /
            (patternCount mseq15 1 15 (fun _ ↦ 1) : ℝ) = 1 / 2
        rw [h2, h1]
        norm_num
      have hlt : (2 : ℝ) ^ (2 - 2) * correlationMeasure mseq15 2 < 1 := by
        have hpow : (2 : ℝ) ^ (2 - 2) = 1 := by norm_num
        rw [hpow]
        linarith [mseq15_correlationMeasure_two_le]
      exact theorem1Inequality_of_half (correlationMeasure_nonneg mseq15 2) hlt hemp
    · have hemp : empiricalTransitionProb mseq15 2 ![1, 0] = 1 / 2 := by
        rw [empiricalTransitionProb_def, prefixVec_fin2_eq]
        have h2 : patternCount mseq15 2 15 ![1, 0] = 3 := by decide
        have h1 : patternCount mseq15 1 15 (fun _ ↦ 1) = 6 := by decide
        change (patternCount mseq15 2 15 ![1, 0] : ℝ) /
            (patternCount mseq15 1 15 (fun _ ↦ 1) : ℝ) = 1 / 2
        rw [h2, h1]
        norm_num
      have hlt : (2 : ℝ) ^ (2 - 2) * msCorrelationMeasure mseq15 2 < 1 := by
        have hpow : (2 : ℝ) ^ (2 - 2) = 1 := by norm_num
        rw [hpow]
        linarith [mseq15_msCorrelationMeasure_two_le]
      exact theorem1Inequality_of_half (msCorrelationMeasure_nonneg mseq15 2) hlt hemp

/-- Non-vacuity of the order-2 autocorrelation hypotheses on `mseq15`, including a vector
`![1, 0]` satisfying `Theorem1Inequality` for both empirical and cyclic transition models. -/
theorem theorem1_k2_acf_hypotheses_nonvacuous :
    (∀ V' : Fin 1 → Fin 2, 0 < patternCount mseq15 1 15 V') ∧
    (∀ V' : Fin 1 → Fin 2, 0 < windowCount mseq15 1 V') ∧
    (∀ V' : Fin 1 → Fin 2, 0 < cyclicCount mseq15 1 V') ∧
    acfCorrelation mseq15 < 1 ∧
    pearsonAcfCorrelation mseq15 < 1 ∧
    (∃ V : Fin 2 → Fin 2,
      Theorem1Inequality 2 (acfCorrelation mseq15) (empiricalTransitionProb mseq15 2 V) ∧
      Theorem1Inequality 2 (pearsonAcfCorrelation mseq15) (empiricalTransitionProb mseq15 2 V) ∧
      Theorem1Inequality 2 (acfCorrelation mseq15) (cyclicTransitionProb mseq15 2 V) ∧
      Theorem1Inequality 2 (pearsonAcfCorrelation mseq15) (cyclicTransitionProb mseq15 2 V)) := by
  have hacf_lt : acfCorrelation mseq15 < 1 := by linarith [mseq15_acfCorrelation_le]
  have hpacf_lt : pearsonAcfCorrelation mseq15 < 1 := by
    linarith [mseq15_pearsonAcfCorrelation_le]
  refine ⟨?_, ?_, ?_, hacf_lt, hpacf_lt, ![1, 0], ?_, ?_, ?_, ?_⟩
  · intro V'; rw [fin1_fun_eq_const V']; exact mseq15_patternCount_one_pos (V' 0)
  · intro V'; rw [fin1_fun_eq_const V']; exact mseq15_windowCount_one_pos (V' 0)
  · intro V'; rw [fin1_fun_eq_const V']; exact mseq15_cyclicCount_one_pos (V' 0)
  · have hemp : empiricalTransitionProb mseq15 2 ![1, 0] = 1 / 2 := by
      rw [empiricalTransitionProb_def, prefixVec_fin2_eq]
      have h2 : patternCount mseq15 2 15 ![1, 0] = 3 := by decide
      have h1 : patternCount mseq15 1 15 (fun _ ↦ 1) = 6 := by decide
      change (patternCount mseq15 2 15 ![1, 0] : ℝ) /
          (patternCount mseq15 1 15 (fun _ ↦ 1) : ℝ) = 1 / 2
      rw [h2, h1]; norm_num
    exact theorem1Inequality_of_half (acfCorrelation_nonneg mseq15) (by simpa using hacf_lt) hemp
  · have hemp : empiricalTransitionProb mseq15 2 ![1, 0] = 1 / 2 := by
      rw [empiricalTransitionProb_def, prefixVec_fin2_eq]
      have h2 : patternCount mseq15 2 15 ![1, 0] = 3 := by decide
      have h1 : patternCount mseq15 1 15 (fun _ ↦ 1) = 6 := by decide
      change (patternCount mseq15 2 15 ![1, 0] : ℝ) /
          (patternCount mseq15 1 15 (fun _ ↦ 1) : ℝ) = 1 / 2
      rw [h2, h1]; norm_num
    exact theorem1Inequality_of_half (pearsonAcfCorrelation_nonneg mseq15)
      (by simpa using hpacf_lt) hemp
  · have hcyc : cyclicTransitionProb mseq15 2 ![1, 0] = 1 / 2 := by
      rw [cyclicTransitionProb_def, prefixVec_fin2_eq]
      have h2 : cyclicCount mseq15 2 ![1, 0] = 4 := by decide
      have h1 : cyclicCount mseq15 1 (fun _ ↦ 1) = 8 := by decide
      change (cyclicCount mseq15 2 ![1, 0] : ℝ) /
          (cyclicCount mseq15 1 (fun _ ↦ 1) : ℝ) = 1 / 2
      rw [h2, h1]; norm_num
    exact theorem1Inequality_of_half (acfCorrelation_nonneg mseq15) (by simpa using hacf_lt) hcyc
  · have hcyc : cyclicTransitionProb mseq15 2 ![1, 0] = 1 / 2 := by
      rw [cyclicTransitionProb_def, prefixVec_fin2_eq]
      have h2 : cyclicCount mseq15 2 ![1, 0] = 4 := by decide
      have h1 : cyclicCount mseq15 1 (fun _ ↦ 1) = 8 := by decide
      change (cyclicCount mseq15 2 ![1, 0] : ℝ) /
          (cyclicCount mseq15 1 (fun _ ↦ 1) : ℝ) = 1 / 2
      rw [h2, h1]; norm_num
    exact theorem1Inequality_of_half (pearsonAcfCorrelation_nonneg mseq15)
      (by simpa using hpacf_lt) hcyc

end Papers.arxiv_2603_13525
