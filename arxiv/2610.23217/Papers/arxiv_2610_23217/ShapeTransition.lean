module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satya N. Majumdar, Sanjib Sabhapandit,
   Gregory Schehr, "Emergence of Correlations Between Records and Maximum in Random Time
   Series", arXiv:2610.23217 (v1), https://arxiv.org/abs/2610.23217. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23217.Defs
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Shape Transition and Small-`n` Record-Maximum Covariance

This module formalizes the exact small-`n` covariance formulas, strict positivity for all
`n ≥ 1`, the critical dry-day threshold `q_c` separating monotonic from non-monotonic behavior,
the large-`n` convergence `C_q(n) → 0`, and the exact exponential and uniform parent distributions
in Majumdar, Sabhapandit, and Schehr (`arXiv:2610.23217v1`). Large-`n` asymptotic power-law decay
rates are formalized in `Papers.«arxiv-2610.23217».TailDecay`.

## Main declarations

- `Papers.«arxiv-2610.23217».explicitRecordMaxCov`: explicit series representation
  `C_q(n) = ∑_{k=1}^n (q^k / k) ∫_{0}^{∞} (g(M)^{n - k} - g(M)^n) dM` (`\label{explicit_Cq}`).
- `Papers.«arxiv-2610.23217».explicitRecordMaxCov_one`,
  `Papers.«arxiv-2610.23217».explicitRecordMaxCov_two_integral`,
  `Papers.«arxiv-2610.23217».explicitRecordMaxCov_two`,
  `Papers.«arxiv-2610.23217».explicitRecordMaxCov_two_sub_one`: exact formulas for `C_q(1)`,
  `C_q(2)`, and `C_q(2) - C_q(1)` (`\label{Cq1}`, `\label{Cq_2_1}`, `\label{Cq_2_2}`,
  `\label{Cq_diff}`).
- `Papers.«arxiv-2610.23217».explicitRecordMaxCov_one_lt_two_iff`,
  `Papers.«arxiv-2610.23217».explicitRecordMaxCov_two_lt_one_iff`,
  `Papers.«arxiv-2610.23217».explicitRecordMaxCov_two_eq_one_iff`,
  `Papers.«arxiv-2610.23217».explicitRecordMaxCov_nonmonotone_of_gt_criticalDryProb`: critical
  dry-day threshold `q_c` and global non-monotonicity (`\label{cond_qc}`, `\label{cond_qc_em}`).
- `Papers.«arxiv-2610.23217».explicitRecordMaxCov_pos`,
  `Papers.«arxiv-2610.23217».explicitRecordMaxCov_one_pos`: strict positivity `0 < C_q(n)` for
  all `n ≥ 1` (`0 < q < 1`, `0 < μ_1`) and for `n = 1` (`0 < μ_2`).
- `Papers.«arxiv-2610.23217».tendsto_explicitRecordMaxCov_zero`: large-`n` decay `C_q(n) → 0`.
- `Papers.«arxiv-2610.23217».integrableOn_exponentialPDFReal_Ioi`,
  `Papers.«arxiv-2610.23217».wetSurvival_exponentialPDFReal`,
  `Papers.«arxiv-2610.23217».criticalDryProb_exponentialPDFReal`,
  `Papers.«arxiv-2610.23217».explicitRecordMaxCov_exponentialPDFReal`: exact formulas and
  `q_c = (√33 - 5) / 2` for `ProbabilityTheory.exponentialPDFReal 1`.
- `Papers.«arxiv-2610.23217».integrableOn_uniformPDFReal_Ioi`,
  `Papers.«arxiv-2610.23217».wetSurvival_uniformPDFReal`,
  `Papers.«arxiv-2610.23217».criticalDryProb_uniformPDFReal`: exact formulas and
  `q_c = √6 - 2` for `TauCeti.Probability.uniformPDFReal 0 1`.

## Source correspondence

- `Draft_prl_sub.tex`, Main Text (lines 58–60, 118–122, `\label{explicit_Cq}`, `\label{cond_qc}`,
  lines 161–172, 231) and End Matter §1C (`\label{Cq1}`–`\label{cond_qc_em}`, lines 386–428):
  exact series, positivity `0 < C_q(n)` for `n ≥ 1`, critical threshold `q_c`, and exact
  evaluations for `ProbabilityTheory.exponentialPDFReal 1` and
  `TauCeti.Probability.uniformPDFReal 0 1`.

-/

public section

noncomputable section

open Finset Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_23217

/-! ### 1. Explicit Series Representation and Small-`n` Formulas -/

/-- Explicit series representation of the record-maximum covariance
`C_q(n) = ∑_{k=1}^n (q^k / k) ∫_{M > 0} (g(M)^{n - k} - g(M)^n) dM` (`\label{explicit_Cq}`). -/
def explicitRecordMaxCov (q : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) *
    ∫ M in Set.Ioi 0, (mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n)

/-- Definitional unfolding of `explicitRecordMaxCov`. -/
theorem explicitRecordMaxCov_def (q : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    explicitRecordMaxCov q f n =
      ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) *
        ∫ M in Set.Ioi 0, (mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n) := by
  rw [explicitRecordMaxCov]

/-- At `n = 0`, `explicitRecordMaxCov q f 0 = 0`. -/
@[simp]
theorem explicitRecordMaxCov_zero (q : ℝ) (f : ℝ → ℝ) :
    explicitRecordMaxCov q f 0 = 0 := by
  simp [explicitRecordMaxCov]

private lemma integrableOn_wetSurvival_sq {f : ℝ → ℝ}
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0)) :
    IntegrableOn (fun M ↦ (wetSurvival f M) ^ 2) (Set.Ioi 0) := by
  refine hint.mono' (hint.aestronglyMeasurable.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
  have hs0 := hnonneg M hM; have hs1 := hle1 M hM
  rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith

private lemma secondTailMoment_le_firstTailMoment {f : ℝ → ℝ}
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0)) :
    secondTailMoment f ≤ firstTailMoment f := by
  rw [secondTailMoment_def, firstTailMoment_def]
  refine setIntegral_mono_on (integrableOn_wetSurvival_sq hnonneg hle1 hint) hint
    measurableSet_Ioi fun M hM ↦ ?_
  have hs0 := hnonneg M hM; have hs1 := hle1 M hM; nlinarith

/-- Exact covariance at `n = 1`: `C_q(1) = q (1 - q) μ_1` (`\label{Cq1}`). -/
theorem explicitRecordMaxCov_one (q : ℝ) (f : ℝ → ℝ)
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1) :
    explicitRecordMaxCov q f 1 = q * (1 - q) * firstTailMoment f := by
  rw [explicitRecordMaxCov_def, show Finset.Icc 1 1 = ({1} : Finset ℕ) by decide,
    Finset.sum_singleton, Nat.cast_one, pow_one, div_one, Nat.sub_self, firstTailMoment_def]
  have hcongr : ∫ M in Set.Ioi (0 : ℝ), (mixedCdf q f M ^ 0 - mixedCdf q f M ^ 1) =
      ∫ M in Set.Ioi (0 : ℝ), (1 - q) * wetSurvival f M :=
    setIntegral_congr_fun measurableSet_Ioi fun M hM ↦ by
      rw [pow_zero, pow_one, mixedCdf_eq_one_sub (hsum M hM)]; ring
  rw [hcongr, MeasureTheory.integral_const_mul]; ring

/-- Integral decomposition of `C_q(2)` (`\label{Cq_2_1}`). -/
theorem explicitRecordMaxCov_two_integral (q : ℝ) (f : ℝ → ℝ) :
    explicitRecordMaxCov q f 2 =
      q * (∫ M in Set.Ioi 0, mixedCdf q f M * (1 - mixedCdf q f M)) +
        (q ^ 2 / 2) * (∫ M in Set.Ioi 0, (1 - mixedCdf q f M ^ 2)) := by
  rw [explicitRecordMaxCov_def, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
    Finset.sum_pair (by decide)]
  simp only [Nat.cast_one, pow_one, div_one, Nat.reduceSub, Nat.cast_ofNat, Nat.sub_self, pow_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi fun M (_ : M ∈ Set.Ioi (0 : ℝ)) ↦
    (by ring : mixedCdf q f M - mixedCdf q f M ^ 2 = mixedCdf q f M * (1 - mixedCdf q f M))]

/-- Exact covariance at `n = 2` in terms of `μ_1` and `μ_2` (`\label{Cq_2_2}`). -/
theorem explicitRecordMaxCov_two (q : ℝ) (f : ℝ → ℝ)
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0)) :
    explicitRecordMaxCov q f 2 =
      q * (1 - q) *
        ((1 + q) * firstTailMoment f - (1 - q) * (1 + q / 2) * secondTailMoment f) := by
  have hint2 := integrableOn_wetSurvival_sq hnonneg hle1 hint
  have hI1 : ∫ M in Set.Ioi (0 : ℝ), mixedCdf q f M * (1 - mixedCdf q f M) =
      (1 - q) * firstTailMoment f - (1 - q) ^ 2 * secondTailMoment f := by
    have hcongr : ∫ M in Set.Ioi (0 : ℝ), mixedCdf q f M * (1 - mixedCdf q f M) =
        ∫ M in Set.Ioi (0 : ℝ),
          ((1 - q) * wetSurvival f M - (1 - q) ^ 2 * (wetSurvival f M) ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun M hM ↦ by
        rw [mixedCdf_eq_one_sub (hsum M hM)]; ring
    rw [hcongr, integral_sub (hint.const_mul _) (hint2.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      firstTailMoment_def, secondTailMoment_def]
  have hI2 : ∫ M in Set.Ioi (0 : ℝ), (1 - mixedCdf q f M ^ 2) =
      2 * (1 - q) * firstTailMoment f - (1 - q) ^ 2 * secondTailMoment f := by
    have hcongr : ∫ M in Set.Ioi (0 : ℝ), (1 - mixedCdf q f M ^ 2) =
        ∫ M in Set.Ioi (0 : ℝ),
          (2 * (1 - q) * wetSurvival f M - (1 - q) ^ 2 * (wetSurvival f M) ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun M hM ↦ by
        rw [mixedCdf_eq_one_sub (hsum M hM)]; ring
    rw [hcongr, integral_sub (hint.const_mul _) (hint2.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      firstTailMoment_def, secondTailMoment_def]
  rw [explicitRecordMaxCov_two_integral, hI1, hI2]; ring

/-- Difference `C_q(2) - C_q(1)` in terms of `μ_1` and `μ_2` (`\label{Cq_diff}`). -/
theorem explicitRecordMaxCov_two_sub_one (q : ℝ) (f : ℝ → ℝ)
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0)) :
    explicitRecordMaxCov q f 2 - explicitRecordMaxCov q f 1 =
      q * (1 - q) * (q * firstTailMoment f - (1 - q) * (1 + q / 2) * secondTailMoment f) := by
  rw [explicitRecordMaxCov_two q f hsum hnonneg hle1 hint, explicitRecordMaxCov_one q f hsum]; ring

/-! ### 2. Critical Dry-Day Probability `q_c` and Shape Transition -/

/-- Exact quadratic identity relating `q μ_1 - (1 - q)(1 + q/2) μ_2` to `q^2 + b q - 2`
(`\label{cond_inc}`–`\label{cond_inc2}`). -/
theorem tailMoment_diff_eq_quadratic (q : ℝ) (f : ℝ → ℝ)
    (hμ2 : secondTailMoment f ≠ 0) :
    q * firstTailMoment f - (1 - q) * (1 + q / 2) * secondTailMoment f =
      (secondTailMoment f / 2) * (q ^ 2 + transitionParamB f * q - 2) := by
  rw [transitionParamB_def]; field_simp [hμ2]; ring

/-- Algebraic positivity equivalence (`\label{cond_inc}`–`\label{cond_inc2}`). -/
theorem tailMoment_diff_pos_iff (q : ℝ) (f : ℝ → ℝ)
    (hμ2 : 0 < secondTailMoment f) :
    0 < q * firstTailMoment f - (1 - q) * (1 + q / 2) * secondTailMoment f ↔
      0 < q ^ 2 + transitionParamB f * q - 2 := by
  rw [tailMoment_diff_eq_quadratic q f (ne_of_gt hμ2)]
  exact mul_pos_iff_of_pos_left (half_pos hμ2)

/-- Factorization `q^2 + b q - 2 = (q - q_+)(q - q_-)` where `q_+ = criticalDryProb f` and
`q_- = (-b - √(b^2 + 8)) / 2` (`\label{qpm}`, `\label{cond_inc3}`). -/
theorem transitionQuadratic_factor (q : ℝ) (f : ℝ → ℝ) :
    q ^ 2 + transitionParamB f * q - 2 =
      (q - criticalDryProb f) *
        (q - (-transitionParamB f - Real.sqrt ((transitionParamB f) ^ 2 + 8)) / 2) := by
  have hsq : Real.sqrt ((transitionParamB f) ^ 2 + 8) ^ 2 = (transitionParamB f) ^ 2 + 8 :=
    Real.sq_sqrt (by positivity)
  rw [criticalDryProb_def]
  calc
    q ^ 2 + transitionParamB f * q - 2
      = q ^ 2 + transitionParamB f * q +
          ((transitionParamB f) ^ 2 - Real.sqrt ((transitionParamB f) ^ 2 + 8) ^ 2) / 4 := by
        rw [hsq]; ring
    _ = (q - (-transitionParamB f + Real.sqrt ((transitionParamB f) ^ 2 + 8)) / 2) *
          (q - (-transitionParamB f - Real.sqrt ((transitionParamB f) ^ 2 + 8)) / 2) := by ring

private lemma abs_lt_sqrt_sq_add_eight (b : ℝ) :
    |b| < Real.sqrt (b ^ 2 + 8) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg b) (by linarith)

private lemma neg_root_lt_zero (b : ℝ) :
    (-b - Real.sqrt (b ^ 2 + 8)) / 2 < 0 := by
  linarith [abs_lt_sqrt_sq_add_eight b, neg_le_abs b]

/-- The critical dry-day probability `q_c` is strictly positive for any `f`. -/
theorem criticalDryProb_pos (f : ℝ → ℝ) :
    0 < criticalDryProb f := by
  rw [criticalDryProb_def]
  linarith [abs_lt_sqrt_sq_add_eight (transitionParamB f), le_abs_self (transitionParamB f)]

/-- Whenever `0 < μ_2 ≤ μ_1`, the critical dry-day probability satisfies `q_c < 1`. -/
theorem criticalDryProb_lt_one {f : ℝ → ℝ}
    (hμ2 : 0 < secondTailMoment f) (hle : secondTailMoment f ≤ firstTailMoment f) :
    criticalDryProb f < 1 := by
  rw [criticalDryProb_def]
  have hdiv : 1 ≤ firstTailMoment f / secondTailMoment f := (one_le_div hμ2).mpr hle
  set b : ℝ := transitionParamB f
  have hb : 3 ≤ b := by dsimp only [b]; rw [transitionParamB_def, mul_div_assoc]; linarith
  have hsqrt : Real.sqrt (b ^ 2 + 8) < b + 2 := by rw [Real.sqrt_lt' (by linarith)]; nlinarith
  linarith

/-- Bounds `0 < q_c < 1` when `0 < μ_2 ≤ μ_1`. -/
theorem criticalDryProb_mem_Ioo {f : ℝ → ℝ}
    (hμ2 : 0 < secondTailMoment f) (hle : secondTailMoment f ≤ firstTailMoment f) :
    0 < criticalDryProb f ∧ criticalDryProb f < 1 :=
  ⟨criticalDryProb_pos f, criticalDryProb_lt_one hμ2 hle⟩

private lemma explicitRecordMaxCov_two_sub_one_factored (q : ℝ) (f : ℝ → ℝ)
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hμ2 : secondTailMoment f ≠ 0) :
    explicitRecordMaxCov q f 2 - explicitRecordMaxCov q f 1 =
      q * (1 - q) * (secondTailMoment f / 2) * (q - criticalDryProb f) *
        (q - (-transitionParamB f - Real.sqrt ((transitionParamB f) ^ 2 + 8)) / 2) := by
  rw [explicitRecordMaxCov_two_sub_one q f hsum hnonneg hle1 hint,
    tailMoment_diff_eq_quadratic q f hμ2, transitionQuadratic_factor]; ring

/-- Above `q_c`, covariance increases from `n = 1` to `n = 2` (`\label{cond_qc}`). -/
theorem explicitRecordMaxCov_one_lt_two_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℝ → ℝ}
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hμ2 : 0 < secondTailMoment f) :
    explicitRecordMaxCov q f 1 < explicitRecordMaxCov q f 2 ↔ criticalDryProb f < q := by
  rw [← sub_pos, explicitRecordMaxCov_two_sub_one_factored q f hsum hnonneg hle1 hint
    (ne_of_gt hμ2)]
  have hc : 0 < q * (1 - q) * (secondTailMoment f / 2) := by
    have : 0 < 1 - q := sub_pos.mpr hq1; positivity
  have hneg : 0 < q - (-transitionParamB f - Real.sqrt ((transitionParamB f) ^ 2 + 8)) / 2 := by
    linarith [neg_root_lt_zero (transitionParamB f)]
  have hpos := mul_pos hc hneg
  refine ⟨fun h ↦ by by_contra hle; push Not at hle; nlinarith [sub_nonpos.mpr hle],
    fun hgt ↦ by have : 0 < q - criticalDryProb f := sub_pos.mpr hgt; positivity⟩

/-- At `q = q_c`, `C_q(2) = C_q(1)` (`\label{cond_qc}`). -/
theorem explicitRecordMaxCov_two_eq_one_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℝ → ℝ}
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hμ2 : 0 < secondTailMoment f) :
    explicitRecordMaxCov q f 2 = explicitRecordMaxCov q f 1 ↔ q = criticalDryProb f := by
  rw [← sub_eq_zero, explicitRecordMaxCov_two_sub_one_factored q f hsum hnonneg hle1 hint
    (ne_of_gt hμ2)]
  have hc : q * (1 - q) * (secondTailMoment f / 2) ≠ 0 := by
    have : 0 < 1 - q := sub_pos.mpr hq1; positivity
  have hneg : q - (-transitionParamB f - Real.sqrt ((transitionParamB f) ^ 2 + 8)) / 2 ≠ 0 := by
    linarith [neg_root_lt_zero (transitionParamB f)]
  simp [hc, hneg, sub_eq_zero]

/-- Below `q_c`, covariance decreases from `n = 1` to `n = 2` (`\label{cond_qc}`). -/
theorem explicitRecordMaxCov_two_lt_one_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℝ → ℝ}
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hμ2 : 0 < secondTailMoment f) :
    explicitRecordMaxCov q f 2 < explicitRecordMaxCov q f 1 ↔ q < criticalDryProb f := by
  have hgt := explicitRecordMaxCov_one_lt_two_iff hq0 hq1 hsum hnonneg hle1 hint hμ2
  have heq := explicitRecordMaxCov_two_eq_one_iff hq0 hq1 hsum hnonneg hle1 hint hμ2
  constructor
  · intro h; rcases lt_trichotomy q (criticalDryProb f) with h1 | h1 | h1
    · exact h1
    · linarith [heq.mpr h1]
    · linarith [hgt.mpr h1]
  · intro h; rcases lt_trichotomy (explicitRecordMaxCov q f 2) (explicitRecordMaxCov q f 1) with
      h1 | h1 | h1
    · exact h1
    · linarith [heq.mp h1]
    · linarith [hgt.mp h1]

private lemma wetCdf_eq_wetSurvival_zero_sub {f : ℝ → ℝ} (hint : IntegrableOn f (Set.Ioi 0))
    {M : ℝ} (hM : 0 ≤ M) :
    wetCdf f M = wetSurvival f 0 - wetSurvival f M := by
  rw [wetCdf_def, wetSurvival_def, wetSurvival_def, (Set.Ioc_union_Ioi_eq_Ioi hM).symm,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hM))]
  ring

private lemma one_sub_mul_le_pow_real {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    calc
      1 - ((m + 1 : ℕ) : ℝ) * x ≤ (1 - (m : ℝ) * x) * (1 - x) := by
        push_cast; nlinarith [sq_nonneg x]
      _ ≤ (1 - x) ^ m * (1 - x) := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)
      _ = (1 - x) ^ (m + 1) := (pow_succ _ _).symm

private lemma one_sub_pow_eq_sum_Icc_mul (s : ℝ) (m : ℕ) :
    1 - s ^ m = (∑ j ∈ Finset.Icc 1 m, s ^ (j - 1)) * (1 - s) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_mul, ← ih, Nat.add_sub_cancel, pow_succ]; ring

private lemma pow_sub_pow_bounds {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) {n k : ℕ} (hkn : k ≤ n) :
    0 ≤ g ^ (n - k) - g ^ n ∧ g ^ (n - k) - g ^ n ≤ (k : ℝ) * (1 - g) := by
  have hdiff : g ^ (n - k) - g ^ n = g ^ (n - k) * (1 - g ^ k) := by
    rw [show g ^ n = g ^ (n - k) * g ^ k by rw [← pow_add, Nat.sub_add_cancel hkn]]; ring
  have h1gk : 0 ≤ 1 - g ^ k := sub_nonneg.mpr (pow_le_one₀ hg0 hg1)
  have hber : 1 - g ^ k ≤ (k : ℝ) * (1 - g) := by
    have h := one_sub_mul_le_pow_real (x := 1 - g) (by linarith) k
    rw [sub_sub_cancel] at h; linarith
  refine ⟨by rw [hdiff]; exact mul_nonneg (pow_nonneg hg0 _) h1gk, ?_⟩
  rw [hdiff]
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_one₀ hg0 hg1) h1gk) (by linarith)

private lemma mixedCdf_mem_Icc_of_survival {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ} {M : ℝ}
    (hsum : wetCdf f M + wetSurvival f M = 1)
    (hs0 : 0 ≤ wetSurvival f M) (hs1 : wetSurvival f M ≤ 1) :
    mixedCdf q f M = 1 - (1 - q) * wetSurvival f M ∧
      0 ≤ mixedCdf q f M ∧ mixedCdf q f M ≤ 1 := by
  have hg_eq := mixedCdf_eq_one_sub (q := q) hsum
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  refine ⟨hg_eq, ?_, ?_⟩ <;> rw [hg_eq] <;> nlinarith

private lemma integrableOn_mixedCdf_pow_diff {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0)) {n k : ℕ} (hkn : k ≤ n) :
    IntegrableOn (fun M ↦ mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n) (Set.Ioi 0) := by
  have heq : ∀ᵐ M ∂(volume.restrict (Set.Ioi 0)),
      mixedCdf q f M = 1 - (1 - q) * wetSurvival f M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
    exact mixedCdf_eq_one_sub (hsum M hM)
  have hmix := (aestronglyMeasurable_const.sub (hint.aestronglyMeasurable.const_mul _)).congr
    (EventuallyEq.symm heq)
  refine (hint.const_mul ((k : ℝ) * (1 - q))).mono' ((hmix.pow _).sub (hmix.pow _)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
  obtain ⟨hg_eq, hg0, hg1⟩ :=
    mixedCdf_mem_Icc_of_survival hq0 hq1 (hsum M hM) (hnonneg M hM) (hle1 M hM)
  obtain ⟨hlo, hhi⟩ := pow_sub_pow_bounds hg0 hg1 hkn
  rw [Real.norm_of_nonneg hlo]
  calc
    mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n ≤ (k : ℝ) * (1 - mixedCdf q f M) := hhi
    _ = (k : ℝ) * (1 - q) * wetSurvival f M := by rw [hg_eq]; ring

/-- Positivity `0 < C_q(n)` for all `n ≥ 1`, `0 < q < 1`, and positive first tail moment
`0 < μ_1` (`Draft_prl_sub.tex`, lines 59, 231). -/
theorem explicitRecordMaxCov_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℝ → ℝ}
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hμ1 : 0 < firstTailMoment f) {n : ℕ} (hn : 1 ≤ n) :
    0 < explicitRecordMaxCov q f n := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hterm_nonneg : ∀ k ∈ Finset.Icc 1 n,
      0 ≤ (q ^ k / (k : ℝ)) *
        ∫ M in Set.Ioi 0, (mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n) := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun M hM ↦ ?_)
    obtain ⟨_, hg0, hg1⟩ :=
      mixedCdf_mem_Icc_of_survival hq0.le hq1.le (hsum M hM) (hnonneg M hM) (hle1 M hM)
    exact (pow_sub_pow_bounds hg0 hg1 hkn).1
  have hsingle := Finset.single_le_sum hterm_nonneg (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  rw [← explicitRecordMaxCov_def] at hsingle
  simp only [Nat.sub_self, pow_zero] at hsingle
  have hpt : ∀ M ∈ Set.Ioi (0 : ℝ), (1 - q) * wetSurvival f M ≤ 1 - mixedCdf q f M ^ n := by
    intro M hM
    obtain ⟨hg_eq, hg0, hg1⟩ :=
      mixedCdf_mem_Icc_of_survival hq0.le hq1.le (hsum M hM) (hnonneg M hM) (hle1 M hM)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hpow_le : mixedCdf q f M ^ n ≤ mixedCdf q f M := by
      rw [hm, pow_succ]
      exact mul_le_of_le_one_left hg0 (pow_le_one₀ hg0 hg1)
    linarith [hg_eq, hpow_le]
  have hint_n := integrableOn_mixedCdf_pow_diff hq0.le hq1.le hsum hnonneg hle1 hint (k := n) le_rfl
  simp only [Nat.sub_self, pow_zero] at hint_n
  have hmono : (1 - q) * firstTailMoment f ≤ ∫ M in Set.Ioi 0, (1 - mixedCdf q f M ^ n) := by
    rw [firstTailMoment_def, ← MeasureTheory.integral_const_mul]
    exact setIntegral_mono_on (hint.const_mul (1 - q)) hint_n measurableSet_Ioi hpt
  have hqn : 0 < q ^ n / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  have hlow : 0 < (q ^ n / (n : ℝ)) * ((1 - q) * firstTailMoment f) := by positivity
  exact lt_of_lt_of_le hlow (le_trans (mul_le_mul_of_nonneg_left hmono hqn.le) hsingle)

/-- Positivity of `C_q(1)` when `0 < q < 1` and `0 < μ_2`. -/
theorem explicitRecordMaxCov_one_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℝ → ℝ}
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hμ2 : 0 < secondTailMoment f) :
    0 < explicitRecordMaxCov q f 1 :=
  explicitRecordMaxCov_pos hq0 hq1 hsum hnonneg hle1 hint
    (lt_of_lt_of_le hμ2 (secondTailMoment_le_firstTailMoment hnonneg hle1 hint)) le_rfl

private lemma integrableOn_finset_sum_mem {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hint : ∀ i ∈ s, IntegrableOn (g i) (Set.Ioi 0)) :
    IntegrableOn (fun M ↦ ∑ i ∈ s, g i M) (Set.Ioi 0) ∧
      ∫ M in Set.Ioi (0 : ℝ), ∑ i ∈ s, g i M = ∑ i ∈ s, ∫ M in Set.Ioi (0 : ℝ), g i M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hint i (Finset.mem_insert.mpr (Or.inr hi))
    exact ⟨(hint a (Finset.mem_insert_self a s)).add h1,
      by rw [integral_add (hint a (Finset.mem_insert_self a s)) h1, h2]⟩

private lemma sum_geom_Icc_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, q ^ k ≤ q / (1 - q) := by
  have hid : (1 - q) * ∑ k ∈ Finset.Icc 1 n, q ^ k = q - q ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add, ih, pow_succ]; ring
  rw [le_div_iff₀' (sub_pos.mpr hq1)]; linarith [pow_nonneg hq0 (n + 1)]

private def covTermSum (q : ℝ) (f : ℝ → ℝ) (n : ℕ) (M : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) * (mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n)

private lemma explicitRecordMaxCov_eq_integral_covTermSum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {f : ℝ → ℝ} (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0)) (n : ℕ) :
    IntegrableOn (covTermSum q f n) (Set.Ioi 0) ∧
      explicitRecordMaxCov q f n = ∫ M in Set.Ioi 0, covTermSum q f n M := by
  obtain ⟨hi1, hi2⟩ := integrableOn_finset_sum_mem (Finset.Icc 1 n) _ fun k hk ↦
    (integrableOn_mixedCdf_pow_diff hq0 hq1 hsum hnonneg hle1 hint
      (Finset.mem_Icc.mp hk).2).const_mul _
  refine ⟨hi1, ?_⟩
  rw [explicitRecordMaxCov_def]; dsimp only [covTermSum]
  rw [hi2]
  exact Finset.sum_congr rfl fun k _ ↦ (MeasureTheory.integral_const_mul _ _).symm

private lemma covTermSum_nonneg_and_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {f : ℝ → ℝ} {M : ℝ}
    (hsum : wetCdf f M + wetSurvival f M = 1)
    (hs0 : 0 ≤ wetSurvival f M) (hs1 : wetSurvival f M ≤ 1) (n : ℕ) :
    0 ≤ covTermSum q f n M ∧ covTermSum q f n M ≤ q * wetSurvival f M := by
  obtain ⟨hg_eq, hg0, hg1⟩ := mixedCdf_mem_Icc_of_survival hq0 (le_of_lt hq1) hsum hs0 hs1
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr (le_of_lt hq1)
  refine ⟨Finset.sum_nonneg fun k hk ↦ mul_nonneg (by positivity)
    (pow_sub_pow_bounds hg0 hg1 (Finset.mem_Icc.mp hk).2).1, ?_⟩
  calc
    covTermSum q f n M
      ≤ ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) * ((k : ℝ) * (1 - mixedCdf q f M)) :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (pow_sub_pow_bounds hg0 hg1 (Finset.mem_Icc.mp hk).2).2 (by positivity)
    _ = (1 - q) * wetSurvival f M * ∑ k ∈ Finset.Icc 1 n, q ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
        rw [hg_eq]; field_simp [hkne]; ring
    _ ≤ (1 - q) * wetSurvival f M * (q / (1 - q)) :=
        mul_le_mul_of_nonneg_left (sum_geom_Icc_le hq0 hq1 n) (mul_nonneg h1q hs0)
    _ = q * wetSurvival f M := by field_simp [sub_ne_zero.mpr (ne_of_gt hq1)]

/-- Decay `C_q(n) → 0` as `n → ∞` for any `0 < q < 1` and integrable survival function. -/
theorem tendsto_explicitRecordMaxCov_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℝ → ℝ}
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0)) :
    Tendsto (explicitRecordMaxCov q f) atTop (nhds 0) := by
  have hint_eq := fun n ↦ explicitRecordMaxCov_eq_integral_covTermSum (le_of_lt hq0) (le_of_lt hq1)
    hsum hnonneg hle1 hint n
  rw [funext fun n ↦ (hint_eq n).2]
  conv_rhs => rw [show (0 : ℝ) = ∫ _M in Set.Ioi (0 : ℝ), (0 : ℝ) by simp]
  refine tendsto_integral_of_dominated_convergence (F := covTermSum q f)
    (fun M ↦ q * wetSurvival f M) (fun n ↦ (hint_eq n).1.aestronglyMeasurable)
    (hint.const_mul q) ?_ ?_
  · intro n; filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
    obtain ⟨h0, _⟩ :=
      covTermSum_nonneg_and_le (le_of_lt hq0) hq1 (hsum M hM) (hnonneg M hM) (hle1 M hM) n
    rwa [Real.norm_of_nonneg h0]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
    obtain ⟨hg_eq, hg0, hg1⟩ := mixedCdf_mem_Icc_of_survival (le_of_lt hq0) (le_of_lt hq1)
      (hsum M hM) (hnonneg M hM) (hle1 M hM)
    by_cases hs_zero : wetSurvival f M = 0
    · simp [covTermSum, show mixedCdf q f M = 1 by rw [hg_eq, hs_zero]; ring]
    · have hs_pos : 0 < wetSurvival f M := lt_of_le_of_ne (hnonneg M hM) (Ne.symm hs_zero)
      have h1q : 0 < 1 - q := sub_pos.mpr hq1
      let r : ℝ := max q (mixedCdf q f M)
      have hr0 : 0 ≤ r := le_max_of_le_left (le_of_lt hq0)
      have hr1 : r < 1 := max_lt hq1 (by rw [hg_eq]; nlinarith)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_self_mul_const_pow_of_lt_one hr0 hr1)
        (fun n ↦ (covTermSum_nonneg_and_le (le_of_lt hq0) hq1
          (hsum M hM) (hnonneg M hM) (hle1 M hM) n).1) fun n ↦ ?_
      calc
        covTermSum q f n M ≤ ∑ _k ∈ Finset.Icc 1 n, r ^ n := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
          calc
            (q ^ k / (k : ℝ)) * (mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n)
              ≤ q ^ k * mixedCdf q f M ^ (n - k) := mul_le_mul
                (div_le_self (pow_nonneg (le_of_lt hq0) _) (Nat.one_le_cast.mpr hk1))
                (sub_le_self _ (pow_nonneg hg0 _))
                (pow_sub_pow_bounds hg0 hg1 hkn).1 (pow_nonneg (le_of_lt hq0) _)
            _ ≤ r ^ k * r ^ (n - k) := mul_le_mul
                (pow_le_pow_left₀ (le_of_lt hq0) (le_max_left _ _) _)
                (pow_le_pow_left₀ hg0 (le_max_right _ _) _)
                (pow_nonneg hg0 _) (pow_nonneg hr0 _)
            _ = r ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
        _ = (n : ℝ) * r ^ n := by simp

/-- Global non-monotonicity above `q_c`: for `q_c < q < 1`, `C_q(1) > 0`, `C_q(2) > C_q(1)`, and
`C_q(n) → 0` as `n → ∞` (`\label{cond_qc}`). -/
theorem explicitRecordMaxCov_nonmonotone_of_gt_criticalDryProb {f : ℝ → ℝ}
    {q : ℝ} (hq_crit : criticalDryProb f < q) (hq1 : q < 1)
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hμ2 : 0 < secondTailMoment f) :
    0 < explicitRecordMaxCov q f 1 ∧
      explicitRecordMaxCov q f 1 < explicitRecordMaxCov q f 2 ∧
      Tendsto (explicitRecordMaxCov q f) atTop (nhds 0) := by
  have hq0 : 0 < q := lt_trans (criticalDryProb_pos f) hq_crit
  exact ⟨explicitRecordMaxCov_one_pos hq0 hq1 hsum hnonneg hle1 hint hμ2,
    (explicitRecordMaxCov_one_lt_two_iff hq0 hq1 hsum hnonneg hle1 hint hμ2).mpr hq_crit,
    tendsto_explicitRecordMaxCov_zero hq0 hq1 hsum hnonneg hle1 hint⟩

/-! ### 3. Exact Special Distributions: Exponential and Uniform -/

private lemma exponentialPDFReal_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ProbabilityTheory.exponentialPDFReal 1 x = Real.exp (-x) := by
  simp [ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal, hx]

/-- Integrability of `ProbabilityTheory.exponentialPDFReal 1` on `(0, ∞)`. -/
theorem integrableOn_exponentialPDFReal_Ioi :
    IntegrableOn (ProbabilityTheory.exponentialPDFReal 1) (Set.Ioi 0) :=
  (integrableOn_exp_neg_Ioi 0).congr_fun
    (fun _ hx ↦ (exponentialPDFReal_one_of_nonneg (le_of_lt hx.out)).symm) measurableSet_Ioi

/-- Survival function `F̄(M) = e^{-M}` for `ProbabilityTheory.exponentialPDFReal 1`
(`M ≥ 0`). -/
theorem wetSurvival_exponentialPDFReal {M : ℝ} (hM : 0 ≤ M) :
    wetSurvival (ProbabilityTheory.exponentialPDFReal 1) M = Real.exp (-M) := by
  rw [wetSurvival_def]
  have hcongr :
      ∫ x in Set.Ioi M, ProbabilityTheory.exponentialPDFReal 1 x =
        ∫ x in Set.Ioi M, Real.exp (-x) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hx ↦
      exponentialPDFReal_one_of_nonneg (le_trans hM (le_of_lt hx))
  rw [hcongr, integral_exp_neg_Ioi]

/-- Cumulative distribution `F(M) = 1 - e^{-M}` for `ProbabilityTheory.exponentialPDFReal 1`
(`M ≥ 0`). -/
theorem wetCdf_exponentialPDFReal {M : ℝ} (hM : 0 ≤ M) :
    wetCdf (ProbabilityTheory.exponentialPDFReal 1) M = 1 - Real.exp (-M) := by
  rw [wetCdf_eq_wetSurvival_zero_sub integrableOn_exponentialPDFReal_Ioi hM,
    wetSurvival_exponentialPDFReal le_rfl, wetSurvival_exponentialPDFReal hM]
  simp

/-- Normalization `F(M) + F̄(M) = 1` for `ProbabilityTheory.exponentialPDFReal 1` (`M ≥ 0`). -/
theorem wetCdf_add_wetSurvival_exponentialPDFReal {M : ℝ} (hM : 0 ≤ M) :
    wetCdf (ProbabilityTheory.exponentialPDFReal 1) M +
      wetSurvival (ProbabilityTheory.exponentialPDFReal 1) M = 1 := by
  rw [wetCdf_exponentialPDFReal hM, wetSurvival_exponentialPDFReal hM]; ring

/-- Integrability of `wetSurvival (ProbabilityTheory.exponentialPDFReal 1)` on `(0, ∞)`. -/
theorem integrableOn_wetSurvival_exponentialPDFReal :
    IntegrableOn (wetSurvival (ProbabilityTheory.exponentialPDFReal 1)) (Set.Ioi 0) :=
  (integrableOn_exp_neg_Ioi 0).congr_fun
    (fun _ hM ↦ (wetSurvival_exponentialPDFReal (le_of_lt hM)).symm) measurableSet_Ioi

/-- First tail moment `μ_1 = 1` for `ProbabilityTheory.exponentialPDFReal 1`. -/
theorem firstTailMoment_exponentialPDFReal :
    firstTailMoment (ProbabilityTheory.exponentialPDFReal 1) = 1 := by
  rw [firstTailMoment_def, setIntegral_congr_fun measurableSet_Ioi fun M hM ↦
    wetSurvival_exponentialPDFReal (le_of_lt hM), integral_exp_neg_Ioi_zero]

/-- Second tail moment `μ_2 = 1 / 2` for `ProbabilityTheory.exponentialPDFReal 1`. -/
theorem secondTailMoment_exponentialPDFReal :
    secondTailMoment (ProbabilityTheory.exponentialPDFReal 1) = 1 / 2 := by
  rw [secondTailMoment_def, setIntegral_congr_fun measurableSet_Ioi fun M hM ↦ by
      rw [wetSurvival_exponentialPDFReal (le_of_lt hM), ← Real.exp_nat_mul,
        show ((2 : ℕ) : ℝ) * -M = -(2 * M) by push_cast; ring],
    MeasureTheory.integral_comp_mul_left_Ioi (fun x ↦ Real.exp (-x)) 0 (by norm_num),
    mul_zero, integral_exp_neg_Ioi_zero]
  norm_num

/-- Shape-transition parameter `b = 5` for `ProbabilityTheory.exponentialPDFReal 1`. -/
theorem transitionParamB_exponentialPDFReal :
    transitionParamB (ProbabilityTheory.exponentialPDFReal 1) = 5 := by
  rw [transitionParamB_def, firstTailMoment_exponentialPDFReal,
    secondTailMoment_exponentialPDFReal]
  norm_num

/-- Critical dry-day probability `q_c = (√33 - 5) / 2` for
`ProbabilityTheory.exponentialPDFReal 1`. -/
theorem criticalDryProb_exponentialPDFReal :
    criticalDryProb (ProbabilityTheory.exponentialPDFReal 1) = (Real.sqrt 33 - 5) / 2 := by
  rw [criticalDryProb_def, transitionParamB_exponentialPDFReal]; norm_num; ring

private lemma integrableOn_one_sub_mixedCdf_exponentialPDFReal_pow (q : ℝ) (m : ℕ) :
    IntegrableOn (fun M ↦ 1 - mixedCdf q (ProbabilityTheory.exponentialPDFReal 1) M ^ m)
      (Set.Ioi 0) := by
  have heq :
      EqOn (fun M ↦ 1 - mixedCdf q (ProbabilityTheory.exponentialPDFReal 1) M ^ m)
        (fun M ↦ ∑ j ∈ Finset.Icc 1 m,
          ((1 - q) * Real.exp (-M)) * (1 - (1 - q) * Real.exp (-M)) ^ (j - 1))
        (Set.Ioi 0) :=
    fun M hM ↦ by
      dsimp only
      rw [mixedCdf_eq_one_sub (wetCdf_add_wetSurvival_exponentialPDFReal (le_of_lt hM)),
        wetSurvival_exponentialPDFReal (le_of_lt hM), one_sub_pow_eq_sum_Icc_mul,
        ← Finset.mul_sum]
      ring
  refine IntegrableOn.congr_fun ?_ heq.symm measurableSet_Ioi
  refine (integrableOn_finset_sum_mem _ _ fun j _ ↦ ?_).1
  have hpow := (integrableOn_exp_neg_Ioi 0).aestronglyMeasurable
  have hbase : AEStronglyMeasurable (fun x : ℝ ↦ 1 - (1 - q) * Real.exp (-x))
      (volume.restrict (Set.Ioi 0)) := aestronglyMeasurable_const.sub (hpow.const_mul (1 - q))
  refine ((integrableOn_exp_neg_Ioi 0).const_mul (|1 - q| * (1 + |1 - q|) ^ (j - 1))).mono'
    ((hpow.const_mul (1 - q)).mul (hbase.pow (j - 1))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
  have he1 : Real.exp (-M) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hM.out])
  have habs : |1 - (1 - q) * Real.exp (-M)| ≤ 1 + |1 - q| := by
    calc |1 - (1 - q) * Real.exp (-M)| ≤ |1| + |(1 - q) * Real.exp (-M)| := abs_sub _ _
      _ = 1 + |1 - q| * Real.exp (-M) := by rw [abs_one, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ 1 + |1 - q| := by nlinarith [abs_nonneg (1 - q)]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
  calc
    |1 - q| * Real.exp (-M) * |1 - (1 - q) * Real.exp (-M)| ^ (j - 1)
      ≤ |1 - q| * Real.exp (-M) * (1 + |1 - q|) ^ (j - 1) := by gcongr
    _ = |1 - q| * (1 + |1 - q|) ^ (j - 1) * Real.exp (-M) := by ring

private lemma integral_one_sub_mixedCdf_exponentialPDFReal_pow (q : ℝ) (m : ℕ) :
    ∫ M in Set.Ioi (0 : ℝ), (1 - mixedCdf q (ProbabilityTheory.exponentialPDFReal 1) M ^ m) =
      ∑ j ∈ Finset.Icc 1 m, (1 - q ^ j) / (j : ℝ) := by
  have hcongr :
      ∫ M in Set.Ioi (0 : ℝ), (1 - mixedCdf q (ProbabilityTheory.exponentialPDFReal 1) M ^ m) =
        ∫ M in Set.Ioi (0 : ℝ), (1 - (1 - (1 - q) * Real.exp (-M)) ^ m) :=
    setIntegral_congr_fun measurableSet_Ioi fun M hM ↦ by
      rw [mixedCdf_eq_one_sub (wetCdf_add_wetSurvival_exponentialPDFReal (le_of_lt hM)),
        wetSurvival_exponentialPDFReal (le_of_lt hM)]
  rw [hcongr]
  let Φ : ℝ → ℝ := fun M ↦
    -∑ j ∈ Finset.Icc 1 m, (1 - (1 - (1 - q) * Real.exp (-M)) ^ j) / (j : ℝ)
  have hderiv : ∀ M ∈ Set.Ici (0 : ℝ),
      HasDerivAt Φ (1 - (1 - (1 - q) * Real.exp (-M)) ^ m) M := by
    intro M _
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-M)) M := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-M)).comp M (hasDerivAt_neg M)
    have hg : HasDerivAt (fun x ↦ 1 - (1 - q) * Real.exp (-x)) ((1 - q) * Real.exp (-M)) M := by
      simpa [sub_eq_add_neg] using (hexp.const_mul (1 - q)).const_sub 1
    have hsum := HasDerivAt.fun_sum (u := Finset.Icc 1 m) fun j _ ↦
      ((hg.pow j).const_sub 1).div_const (j : ℝ)
    convert hsum.neg using 1
    rw [one_sub_pow_eq_sum_Icc_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
    field_simp [hjne]; ring
  have hint_fn : IntegrableOn (fun M ↦ 1 - (1 - (1 - q) * Real.exp (-M)) ^ m) (Set.Ioi 0) :=
    (integrableOn_one_sub_mixedCdf_exponentialPDFReal_pow q m).congr_fun (fun M hM ↦ by
      dsimp only
      rw [mixedCdf_eq_one_sub (wetCdf_add_wetSurvival_exponentialPDFReal (le_of_lt hM)),
        wetSurvival_exponentialPDFReal (le_of_lt hM)]) measurableSet_Ioi
  have htendsto : Tendsto Φ atTop (nhds 0) := by
    have hexp0 : Tendsto (fun M : ℝ ↦ Real.exp (-M)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hterm : ∀ j : ℕ, Tendsto
        (fun M ↦ (1 - (1 - (1 - q) * Real.exp (-M)) ^ j) / (j : ℝ)) atTop (nhds 0) := fun j ↦ by
      have hb : Tendsto (fun M : ℝ ↦ 1 - (1 - q) * Real.exp (-M)) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hexp0.const_mul (1 - q))
      have hn : Tendsto (fun M : ℝ ↦ 1 - (1 - (1 - q) * Real.exp (-M)) ^ j) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hb.pow j)
      simpa using hn.div_const (j : ℝ)
    have hlim : Tendsto (fun M ↦ ∑ j ∈ Finset.Icc 1 m,
        (1 - (1 - (1 - q) * Real.exp (-M)) ^ j) / (j : ℝ)) atTop (nhds 0) := by
      induction Finset.Icc 1 m using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp only [Finset.sum_insert ha]; simpa using (hterm a).add ih
    simpa [Φ] using hlim.neg
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_fn htendsto]; simp [Φ]

/-- Closed-form finite double sum for `C_q(n)` under `ProbabilityTheory.exponentialPDFReal 1`
(line 172). -/
theorem explicitRecordMaxCov_exponentialPDFReal (q : ℝ) (n : ℕ) :
    explicitRecordMaxCov q (ProbabilityTheory.exponentialPDFReal 1) n =
      ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) *
        ∑ j ∈ Finset.Icc (n - k + 1) n, (1 - q ^ j) / (j : ℝ) := by
  rw [explicitRecordMaxCov_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  congr 1
  have hcongr :
      ∫ M in Set.Ioi (0 : ℝ),
          (mixedCdf q (ProbabilityTheory.exponentialPDFReal 1) M ^ (n - k) -
            mixedCdf q (ProbabilityTheory.exponentialPDFReal 1) M ^ n) =
        ∫ M in Set.Ioi (0 : ℝ),
          ((1 - mixedCdf q (ProbabilityTheory.exponentialPDFReal 1) M ^ n) -
            (1 - mixedCdf q (ProbabilityTheory.exponentialPDFReal 1) M ^ (n - k))) :=
    setIntegral_congr_fun measurableSet_Ioi fun M _ ↦ by ring
  rw [hcongr, integral_sub (integrableOn_one_sub_mixedCdf_exponentialPDFReal_pow q n)
      (integrableOn_one_sub_mixedCdf_exponentialPDFReal_pow q (n - k)),
    integral_one_sub_mixedCdf_exponentialPDFReal_pow,
    integral_one_sub_mixedCdf_exponentialPDFReal_pow]
  have hIcc_union : Finset.Icc 1 n = Finset.Icc 1 (n - k) ∪ Finset.Icc (n - k + 1) n := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hIcc_disj : Disjoint (Finset.Icc 1 (n - k)) (Finset.Icc (n - k + 1) n) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
  rw [hIcc_union, Finset.sum_union hIcc_disj, add_sub_cancel_left]

private lemma integrableOn_Ioc_uniformPDFReal {a b : ℝ} (ha : 0 ≤ a) (hb1 : b ≤ 1) :
    IntegrableOn (TauCeti.Probability.uniformPDFReal 0 1) (Set.Ioc a b) ∧
      ∫ x in Set.Ioc a b, TauCeti.Probability.uniformPDFReal 0 1 x = max 0 (b - a) := by
  by_cases hab : a ≤ b
  · have heq : Set.EqOn (TauCeti.Probability.uniformPDFReal 0 1) (fun _ ↦ (1 : ℝ))
        (Set.Ioc a b) := fun x hx ↦ by
      have hx01 : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha hx.1, le_trans hx.2 hb1⟩
      rw [TauCeti.Probability.uniformPDFReal_of_mem hx01]
      norm_num
    refine ⟨(integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).congr_fun
      heq.symm measurableSet_Ioc, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioc heq, setIntegral_const, Measure.real,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
      max_eq_right (sub_nonneg.mpr hab), smul_eq_mul, mul_one]
  · push Not at hab
    simp [Set.Ioc_eq_empty (not_lt.mpr (le_of_lt hab)),
      max_eq_left (sub_nonpos.mpr (le_of_lt hab))]

/-- Integrability of `TauCeti.Probability.uniformPDFReal 0 1` on `(0, ∞)`. -/
theorem integrableOn_uniformPDFReal_Ioi :
    IntegrableOn (TauCeti.Probability.uniformPDFReal 0 1) (Set.Ioi 0) := by
  rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  refine (integrableOn_Ioc_uniformPDFReal le_rfl le_rfl).1.union ?_
  refine integrableOn_zero.congr_fun (fun _ hx ↦ ?_) measurableSet_Ioi
  exact (TauCeti.Probability.uniformPDFReal_of_notMem (fun h ↦ not_lt.mpr h.2 hx.out)).symm

private lemma integral_Ioc_one_sub_pow (k : ℕ) :
    ∫ M in Set.Ioc (0 : ℝ) 1, (1 - M) ^ k = 1 / ((k + 1 : ℕ) : ℝ) := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hkne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hderiv : ∀ M ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ -(1 - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) ((1 - M) ^ k) M := fun M _ ↦ by
    convert ((((hasDerivAt_id' M).const_sub 1).pow (k + 1)).neg.div_const ((k + 1 : ℕ) : ℝ)) using 1
    rw [Nat.add_sub_cancel]; field_simp [hkne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.sub continuous_id).pow k).intervalIntegrable 0 1)]
  simp only [sub_self, zero_pow (Nat.succ_ne_zero k), neg_zero, zero_div, sub_zero, one_pow]; ring

/-- Survival function `F̄(M) = max 0 (1 - M)` for `TauCeti.Probability.uniformPDFReal 0 1`
(`M ≥ 0`). -/
theorem wetSurvival_uniformPDFReal {M : ℝ} (hM : 0 ≤ M) :
    wetSurvival (TauCeti.Probability.uniformPDFReal 0 1) M = max 0 (1 - M) := by
  rw [wetSurvival_def]
  have hzero : ∀ {c : ℝ}, 1 ≤ c →
      ∫ x in Set.Ioi c, TauCeti.Probability.uniformPDFReal 0 1 x = 0 := fun {_} hc ↦
    setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦
      TauCeti.Probability.uniformPDFReal_of_notMem (fun h ↦ not_lt.mpr h.2 (lt_of_le_of_lt hc hx))
  by_cases hM1 : 1 ≤ M
  · rw [hzero hM1, max_eq_left (sub_nonpos.mpr hM1)]
  · push Not at hM1
    obtain ⟨hint1, hI1⟩ := integrableOn_Ioc_uniformPDFReal hM le_rfl
    have hint2 : IntegrableOn (TauCeti.Probability.uniformPDFReal 0 1) (Set.Ioi 1) :=
      integrableOn_zero.congr_fun (fun _ hx ↦
        (TauCeti.Probability.uniformPDFReal_of_notMem (fun h ↦ not_lt.mpr h.2 hx.out)).symm)
        measurableSet_Ioi
    rw [(Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hM1)).symm,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2,
      hI1, hzero le_rfl, add_zero]

/-- Cumulative distribution `F(M) = min 1 M` for `TauCeti.Probability.uniformPDFReal 0 1`
(`M ≥ 0`). -/
theorem wetCdf_uniformPDFReal {M : ℝ} (hM : 0 ≤ M) :
    wetCdf (TauCeti.Probability.uniformPDFReal 0 1) M = min 1 M := by
  rw [wetCdf_eq_wetSurvival_zero_sub integrableOn_uniformPDFReal_Ioi hM,
    wetSurvival_uniformPDFReal le_rfl, wetSurvival_uniformPDFReal hM]
  by_cases hM1 : M ≤ 1
  · rw [sub_zero, max_eq_right zero_le_one, max_eq_right (sub_nonneg.mpr hM1),
      min_eq_right hM1]; ring
  · push Not at hM1
    rw [sub_zero, max_eq_right zero_le_one, max_eq_left (sub_nonpos.mpr (le_of_lt hM1)),
      min_eq_left (le_of_lt hM1)]; ring

/-- Normalization `F(M) + F̄(M) = 1` for `TauCeti.Probability.uniformPDFReal 0 1` (`M ≥ 0`). -/
theorem wetCdf_add_wetSurvival_uniformPDFReal {M : ℝ} (hM : 0 ≤ M) :
    wetCdf (TauCeti.Probability.uniformPDFReal 0 1) M +
      wetSurvival (TauCeti.Probability.uniformPDFReal 0 1) M = 1 := by
  rw [wetCdf_uniformPDFReal hM, wetSurvival_uniformPDFReal hM]
  by_cases hM1 : M ≤ 1
  · rw [min_eq_right hM1, max_eq_right (sub_nonneg.mpr hM1)]; ring
  · push Not at hM1
    rw [min_eq_left (le_of_lt hM1), max_eq_left (sub_nonpos.mpr (le_of_lt hM1))]; ring

/-- Integrability of `wetSurvival (TauCeti.Probability.uniformPDFReal 0 1)` on `(0, ∞)`. -/
theorem integrableOn_wetSurvival_uniformPDFReal :
    IntegrableOn (wetSurvival (TauCeti.Probability.uniformPDFReal 0 1)) (Set.Ioi 0) := by
  rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  refine IntegrableOn.union ?_ ?_
  · refine ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).sub
      continuous_id.integrableOn_Ioc).congr_fun (fun M hM ↦ ?_) measurableSet_Ioc
    simp [wetSurvival_uniformPDFReal (le_of_lt hM.1), max_eq_right (sub_nonneg.mpr hM.2)]
  · refine integrableOn_zero.congr_fun (fun M hM ↦ ?_) measurableSet_Ioi
    rw [wetSurvival_uniformPDFReal (le_trans zero_le_one (le_of_lt hM)),
      max_eq_left (sub_nonpos.mpr (le_of_lt hM))]

/-- First tail moment `μ_1 = 1 / 2` for `TauCeti.Probability.uniformPDFReal 0 1`. -/
theorem firstTailMoment_uniformPDFReal :
    firstTailMoment (TauCeti.Probability.uniformPDFReal 0 1) = 1 / 2 := by
  rw [firstTailMoment_def, (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (integrableOn_wetSurvival_uniformPDFReal.mono_set Set.Ioc_subset_Ioi_self)
      (integrableOn_wetSurvival_uniformPDFReal.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  have hI1 :
      ∫ M in Set.Ioc (0 : ℝ) 1, wetSurvival (TauCeti.Probability.uniformPDFReal 0 1) M = 1 / 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun M hM ↦ by
        rw [wetSurvival_uniformPDFReal (le_of_lt hM.1), max_eq_right (sub_nonneg.mpr hM.2),
          ← pow_one (1 - M)],
      integral_Ioc_one_sub_pow 1]; norm_num
  have hI2 :
      ∫ M in Set.Ioi (1 : ℝ), wetSurvival (TauCeti.Probability.uniformPDFReal 0 1) M = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun M hM ↦ by
      rw [wetSurvival_uniformPDFReal (le_trans zero_le_one (le_of_lt hM)),
        max_eq_left (sub_nonpos.mpr (le_of_lt hM))]
  rw [hI1, hI2, add_zero]

/-- Second tail moment `μ_2 = 1 / 3` for `TauCeti.Probability.uniformPDFReal 0 1`. -/
theorem secondTailMoment_uniformPDFReal :
    secondTailMoment (TauCeti.Probability.uniformPDFReal 0 1) = 1 / 3 := by
  rw [secondTailMoment_def]
  have hint_all :
      IntegrableOn (fun M ↦ (wetSurvival (TauCeti.Probability.uniformPDFReal 0 1) M) ^ 2)
        (Set.Ioi 0) :=
    integrableOn_wetSurvival_sq
      (fun M hM ↦ by rw [wetSurvival_uniformPDFReal (le_of_lt hM)]; exact le_max_left _ _)
      (fun M hM ↦ by
        rw [wetSurvival_uniformPDFReal (le_of_lt hM)]
        exact max_le zero_le_one (by linarith [hM.out]))
      integrableOn_wetSurvival_uniformPDFReal
  rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_all.mono_set Set.Ioc_subset_Ioi_self)
      (hint_all.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  have hI1 :
      ∫ M in Set.Ioc (0 : ℝ) 1,
          (wetSurvival (TauCeti.Probability.uniformPDFReal 0 1) M) ^ 2 = 1 / 3 := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun M hM ↦ by
        rw [wetSurvival_uniformPDFReal (le_of_lt hM.1), max_eq_right (sub_nonneg.mpr hM.2)],
      integral_Ioc_one_sub_pow 2]; norm_num
  have hI2 :
      ∫ M in Set.Ioi (1 : ℝ),
          (wetSurvival (TauCeti.Probability.uniformPDFReal 0 1) M) ^ 2 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun M hM ↦ by
      rw [wetSurvival_uniformPDFReal (le_trans zero_le_one (le_of_lt hM)),
        max_eq_left (sub_nonpos.mpr (le_of_lt hM))]; norm_num
  rw [hI1, hI2, add_zero]

/-- Shape-transition parameter `b = 4` for `TauCeti.Probability.uniformPDFReal 0 1`. -/
theorem transitionParamB_uniformPDFReal :
    transitionParamB (TauCeti.Probability.uniformPDFReal 0 1) = 4 := by
  rw [transitionParamB_def, firstTailMoment_uniformPDFReal,
    secondTailMoment_uniformPDFReal]
  norm_num

/-- Critical dry-day probability `q_c = √6 - 2` for `TauCeti.Probability.uniformPDFReal 0 1`. -/
theorem criticalDryProb_uniformPDFReal :
    criticalDryProb (TauCeti.Probability.uniformPDFReal 0 1) = Real.sqrt 6 - 2 := by
  rw [criticalDryProb_def, transitionParamB_uniformPDFReal]
  have h24 : Real.sqrt (4 ^ 2 + 8) = 2 * Real.sqrt 6 := by
    rw [show (4 : ℝ) ^ 2 + 8 = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h24]; ring

end Papers.arxiv_2610_23217
