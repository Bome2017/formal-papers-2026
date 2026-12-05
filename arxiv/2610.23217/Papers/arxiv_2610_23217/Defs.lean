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

public import PaperLib.Probability.ExtremeValue.RecordPointProcess.RenyiRecords
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Definitions and Basic API for Records and Maximum in Random Time Series

This module defines the fundamental observables, probability distributions, covariance
functionals, critical dry-day threshold, and random-record-model special functions studied in
Majumdar, Sabhapandit, and Schehr (`arXiv:2610.23217v1`).

## Main declarations

- `Papers.«arxiv-2610.23217».prefixMax`: global maximum `M = max {X_0, ..., X_{n-1}}` over `n`
  entries (with `M = 0` for `n = 0`).
- `Papers.«arxiv-2610.23217».recordCount`: number of strict upper records in the first `n` entries.
- `Papers.«arxiv-2610.23217».IsWetRecord`, `Papers.«arxiv-2610.23217».wetRecordIndicator`,
  `Papers.«arxiv-2610.23217».wetRecordCount`: strict upper records restricted to positive (wet-day)
  observations (`X_j > 0`), yielding `K = M = 0` when all `n` days are dry (`X_j = 0`).
- `Papers.«arxiv-2610.23217».dryDayMixture`: dry-day mixture law `q * δ_0 + (1 - q) * μ_f`.
- `Papers.«arxiv-2610.23217».wetCdf`, `Papers.«arxiv-2610.23217».wetSurvival`,
  `Papers.«arxiv-2610.23217».mixedCdf`: cumulative distribution `F(M) = ∫_{0}^{M} f(x) dx`,
  survival function `F̄(M) = ∫_{M}^{∞} f(x) dx`, and mixed CDF `g(M) = q + (1 - q) F(M)`.
- `Papers.«arxiv-2610.23217».recordMaxCov`: covariance `C_q(n) = Cov(M_n, K_n)` between the
  global maximum and the wet-day record count.
- `Papers.«arxiv-2610.23217».firstTailMoment`, `Papers.«arxiv-2610.23217».secondTailMoment`,
  `Papers.«arxiv-2610.23217».transitionParamB`, `Papers.«arxiv-2610.23217».criticalDryProb`:
  tail moments `μ_1`, `μ_2`, parameter `b = 1 + 2 μ_1 / μ_2`, and critical dry-day probability
  `q_c = (-b + √(b^2 + 8)) / 2`.
- `Papers.«arxiv-2610.23217».einFunc`,
  `Papers.«arxiv-2610.23217».randomRecordCov`: complementary exponential integral `ℋ(x)` and
  random-record-model covariance scaling function `C(t)`.

## Source correspondence

- `Draft_prl_sub.tex`, Introduction & continuous IID section (`\label{eq:mixed}`,
  `\label{eq:defCN}`, `\label{cond_qc}`): `prefixMax`, `recordCount`, `IsWetRecord`,
  `wetRecordCount`, `dryDayMixture`, `wetCdf`, `wetSurvival`, `mixedCdf`, `recordMaxCov`,
  `firstTailMoment`, `secondTailMoment`, `transitionParamB`, `criticalDryProb`.
- `Draft_prl_sub.tex`, End Matter §1D (`\label{Ct_H}`, `\label{Hdef}`): `einFunc`,
  `randomRecordCov`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2610_23217

/-! ### 1. Global Maximum and Record Counts -/

/-- Global maximum `M = max {X 0, ..., X (n - 1)}` of the first `n` entries of a real sequence `X`,
with `prefixMax X 0 = 0`. -/
def prefixMax (X : ℕ → ℝ) (n : ℕ) : ℝ :=
  if h : 0 < n then
    (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt h)) X
  else
    0

/-- Definitional unfolding of `prefixMax`. -/
theorem prefixMax_def (X : ℕ → ℝ) (n : ℕ) :
    prefixMax X n =
      if h : 0 < n then
        (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt h)) X
      else 0 := by
  rw [prefixMax]

/-- At `n = 0`, `prefixMax X 0 = 0`. -/
@[simp]
theorem prefixMax_zero (X : ℕ → ℝ) : prefixMax X 0 = 0 := by
  simp [prefixMax]

/-- For `n > 0`, `prefixMax X n` equals the `Finset.sup'` of `X` over `Finset.range n`. -/
theorem prefixMax_of_pos (X : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    prefixMax X n =
      (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn)) X := by
  simp [prefixMax, hn]

/-- If `0 ≤ X i` for all `i < n`, then `0 ≤ prefixMax X n`. -/
theorem prefixMax_nonneg {X : ℕ → ℝ} {n : ℕ} (hX : ∀ i < n, 0 ≤ X i) :
    0 ≤ prefixMax X n := by
  by_cases hn : 0 < n
  · rw [prefixMax_of_pos X hn]
    exact le_trans (hX 0 hn) (Finset.le_sup' X (Finset.mem_range.mpr hn))
  · simp [prefixMax, hn]

/-- For `0 < n`, `prefixMax X n ≤ m` holds iff `X i ≤ m` for every `i < n`. -/
theorem prefixMax_le_iff {X : ℕ → ℝ} {n : ℕ} (hn : 0 < n) {m : ℝ} :
    prefixMax X n ≤ m ↔ ∀ i < n, X i ≤ m := by
  rw [prefixMax_of_pos X hn, Finset.sup'_le_iff]
  simp only [Finset.mem_range]

/-- Number of strict upper records among the first `n` entries `{X 0, ..., X (n - 1)}`. -/
def recordCount (X : ℕ → ℝ) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, ProbabilityTheory.recordIndicator X j

/-- Definitional unfolding of `recordCount`. -/
theorem recordCount_def (X : ℕ → ℝ) (n : ℕ) :
    recordCount X n = ∑ j ∈ Finset.range n, ProbabilityTheory.recordIndicator X j := by
  rw [recordCount]

/-- At `n = 0`, `recordCount X 0 = 0`. -/
@[simp]
theorem recordCount_zero (X : ℕ → ℝ) : recordCount X 0 = 0 := by
  simp [recordCount]

/-- Index `j : ℕ` is a **wet-day strict record** of `X : ℕ → ℝ` if `0 < X j` (a wet day) and
`X m < X j` for every strictly earlier index `m < j`. -/
def IsWetRecord (X : ℕ → ℝ) (j : ℕ) : Prop :=
  0 < X j ∧ ProbabilityTheory.IsStrictRecord X j

/-- Logical characterization of `IsWetRecord`. -/
theorem isWetRecord_iff (X : ℕ → ℝ) (j : ℕ) :
    IsWetRecord X j ↔ 0 < X j ∧ ProbabilityTheory.IsStrictRecord X j := by
  rw [IsWetRecord]

/-- Indicator in `ℕ` (`1` at a wet-day strict record, `0` otherwise). -/
def wetRecordIndicator (X : ℕ → ℝ) (j : ℕ) : ℕ := by
  classical exact if IsWetRecord X j then 1 else 0

/-- Definitional unfolding of `wetRecordIndicator`. -/
theorem wetRecordIndicator_def (X : ℕ → ℝ) (j : ℕ) :
    wetRecordIndicator X j = (by classical exact if IsWetRecord X j then 1 else 0) := by
  rw [wetRecordIndicator]

/-- `wetRecordIndicator X j = 1` if and only if `IsWetRecord X j`. -/
@[simp, grind =]
theorem wetRecordIndicator_eq_one_iff (X : ℕ → ℝ) (j : ℕ) :
    wetRecordIndicator X j = 1 ↔ IsWetRecord X j := by
  classical
  simp [wetRecordIndicator]

/-- `wetRecordIndicator X j = 0` if and only if `¬ IsWetRecord X j`. -/
@[simp, grind =]
theorem wetRecordIndicator_eq_zero_iff (X : ℕ → ℝ) (j : ℕ) :
    wetRecordIndicator X j = 0 ↔ ¬ IsWetRecord X j := by
  classical
  simp [wetRecordIndicator]

/-- Number of wet-day strict records among the first `n` entries `{X 0, ..., X (n - 1)}`. When all
`n` days are dry (`X j = 0`), `wetRecordCount X n = 0`. -/
def wetRecordCount (X : ℕ → ℝ) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, wetRecordIndicator X j

/-- Definitional unfolding of `wetRecordCount`. -/
theorem wetRecordCount_def (X : ℕ → ℝ) (n : ℕ) :
    wetRecordCount X n = ∑ j ∈ Finset.range n, wetRecordIndicator X j := by
  rw [wetRecordCount]

/-- At `n = 0`, `wetRecordCount X 0 = 0`. -/
@[simp]
theorem wetRecordCount_zero (X : ℕ → ℝ) : wetRecordCount X 0 = 0 := by
  simp [wetRecordCount]

/-- When all entries `X j` (`j < n`) are strictly positive, `wetRecordCount X n` coincides with
`recordCount X n`. -/
theorem wetRecordCount_eq_recordCount_of_pos {X : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ j < n, 0 < X j) :
    wetRecordCount X n = recordCount X n := by
  classical
  simp only [wetRecordCount, recordCount]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : 0 < X j := hpos j (Finset.mem_range.mp hj)
  rw [wetRecordIndicator, ProbabilityTheory.recordIndicator_def]
  simp [IsWetRecord, hj']

/-- When all entries `X j` (`j < n`) vanish (all `n` days are dry), both `wetRecordCount X n`
and `prefixMax X n` equal `0`. -/
theorem wetRecordCount_and_prefixMax_eq_zero_of_all_dry {X : ℕ → ℝ} {n : ℕ}
    (hdry : ∀ j < n, X j = 0) :
    wetRecordCount X n = 0 ∧ prefixMax X n = 0 := by
  refine ⟨?_, ?_⟩
  · classical
    simp only [wetRecordCount]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj0 : X j = 0 := hdry j (Finset.mem_range.mp hj)
    simp [wetRecordIndicator, IsWetRecord, hj0]
  · by_cases hn : 0 < n
    · refine le_antisymm ?_ (prefixMax_nonneg fun i hi ↦ le_of_eq (hdry i hi).symm)
      exact (prefixMax_le_iff hn).mpr fun i hi ↦ le_of_eq (hdry i hi)
    · simp [prefixMax, hn]

/-! ### 2. Dry-Day Mixture Distribution, CDFs, and Covariance -/

/-- Dry-day Bernoulli mixture law `q * δ_0 + (1 - q) * μf` on `ℝ` (`\label{eq:mixed}`). -/
def dryDayMixture (q : ℝ) (μf : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal q • Measure.dirac 0 + ENNReal.ofReal (1 - q) • μf

/-- Definitional unfolding of `dryDayMixture`. -/
theorem dryDayMixture_def (q : ℝ) (μf : Measure ℝ) :
    dryDayMixture q μf =
      ENNReal.ofReal q • Measure.dirac 0 + ENNReal.ofReal (1 - q) • μf := by
  rw [dryDayMixture]

/-- For `0 ≤ q ≤ 1` and a probability measure `μf`, `dryDayMixture q μf` is a probability
measure. -/
theorem isProbabilityMeasure_dryDayMixture {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μf : Measure ℝ) [IsProbabilityMeasure μf] :
    IsProbabilityMeasure (dryDayMixture q μf) := by
  refine ⟨?_⟩
  simp only [dryDayMixture, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one]

/-- Cumulative distribution function `F(M) = ∫_{x ∈ Ioc 0 M} f(x)` of a wet-day density `f`. -/
def wetCdf (f : ℝ → ℝ) (M : ℝ) : ℝ :=
  ∫ x in Set.Ioc 0 M, f x

/-- Definitional unfolding of `wetCdf`. -/
theorem wetCdf_def (f : ℝ → ℝ) (M : ℝ) :
    wetCdf f M = ∫ x in Set.Ioc 0 M, f x := by
  rw [wetCdf]

/-- At `M ≤ 0`, `wetCdf f M = 0`. -/
theorem wetCdf_of_nonpos (f : ℝ → ℝ) {M : ℝ} (hM : M ≤ 0) :
    wetCdf f M = 0 := by
  simp [wetCdf, Set.Ioc_eq_empty_of_le hM]

/-- Survival function `F̄(M) = ∫_{x ∈ Ioi M} f(x)` of a wet-day density `f`. -/
def wetSurvival (f : ℝ → ℝ) (M : ℝ) : ℝ :=
  ∫ x in Set.Ioi M, f x

/-- Definitional unfolding of `wetSurvival`. -/
theorem wetSurvival_def (f : ℝ → ℝ) (M : ℝ) :
    wetSurvival f M = ∫ x in Set.Ioi M, f x := by
  rw [wetSurvival]

/-- Mixed cumulative distribution function `g(M) = q + (1 - q) * F(M)` (`\label{def_GF3}`). -/
def mixedCdf (q : ℝ) (f : ℝ → ℝ) (M : ℝ) : ℝ :=
  q + (1 - q) * wetCdf f M

/-- Definitional unfolding of `mixedCdf`. -/
theorem mixedCdf_def (q : ℝ) (f : ℝ → ℝ) (M : ℝ) :
    mixedCdf q f M = q + (1 - q) * wetCdf f M := by
  rw [mixedCdf]

/-- When `wetCdf f M + wetSurvival f M = 1`, `mixedCdf q f M = 1 - (1 - q) * wetSurvival f M`. -/
theorem mixedCdf_eq_one_sub {q : ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hsum : wetCdf f M + wetSurvival f M = 1) :
    mixedCdf q f M = 1 - (1 - q) * wetSurvival f M := by
  have hcdf : wetCdf f M = 1 - wetSurvival f M := eq_sub_of_add_eq hsum
  rw [mixedCdf_def, hcdf]
  ring

/-- Covariance `C_q(n) = Cov(M_n, K_n; P)` between the global maximum `prefixMax` and the
wet-day record count `wetRecordCount` over `n` steps (`\label{eq:defCN}`). -/
def recordMaxCov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) : ℝ :=
  ProbabilityTheory.covariance
    (fun ω ↦ prefixMax (fun m ↦ X m ω) n)
    (fun ω ↦ (wetRecordCount (fun m ↦ X m ω) n : ℝ)) P

/-- Definitional unfolding of `recordMaxCov`. -/
theorem recordMaxCov_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) :
    recordMaxCov P X n =
      ProbabilityTheory.covariance
        (fun ω ↦ prefixMax (fun m ↦ X m ω) n)
        (fun ω ↦ (wetRecordCount (fun m ↦ X m ω) n : ℝ)) P := by
  rw [recordMaxCov]

/-- At `n = 0`, `recordMaxCov P X 0 = 0`. -/
@[simp]
theorem recordMaxCov_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) :
    recordMaxCov P X 0 = 0 := by
  simp [recordMaxCov]

/-! ### 3. Tail Moments and Critical Dry-Day Probability -/

/-- First tail moment `μ_1 = ∫_{M ∈ Ioi 0} F̄(M)` (`\label{Cq1}`). -/
def firstTailMoment (f : ℝ → ℝ) : ℝ :=
  ∫ M in Set.Ioi 0, wetSurvival f M

/-- Definitional unfolding of `firstTailMoment`. -/
theorem firstTailMoment_def (f : ℝ → ℝ) :
    firstTailMoment f = ∫ M in Set.Ioi 0, wetSurvival f M := by
  rw [firstTailMoment]

/-- Second tail moment `μ_2 = ∫_{M ∈ Ioi 0} F̄(M)^2` (`\label{Cq_2_2}`). -/
def secondTailMoment (f : ℝ → ℝ) : ℝ :=
  ∫ M in Set.Ioi 0, (wetSurvival f M) ^ 2

/-- Definitional unfolding of `secondTailMoment`. -/
theorem secondTailMoment_def (f : ℝ → ℝ) :
    secondTailMoment f = ∫ M in Set.Ioi 0, (wetSurvival f M) ^ 2 := by
  rw [secondTailMoment]

/-- Dimensionless shape-transition parameter `b = 1 + 2 μ_1 / μ_2` (`\label{cond_qc}`). -/
def transitionParamB (f : ℝ → ℝ) : ℝ :=
  1 + 2 * firstTailMoment f / secondTailMoment f

/-- Definitional unfolding of `transitionParamB`. -/
theorem transitionParamB_def (f : ℝ → ℝ) :
    transitionParamB f = 1 + 2 * firstTailMoment f / secondTailMoment f := by
  rw [transitionParamB]

/-- Critical dry-day probability `q_c = (-b + √(b^2 + 8)) / 2` separating monotone (`q < q_c`)
from non-monotone (`q > q_c`) covariance behavior (`\label{cond_qc}`). -/
def criticalDryProb (f : ℝ → ℝ) : ℝ :=
  (-transitionParamB f + Real.sqrt ((transitionParamB f) ^ 2 + 8)) / 2

/-- Definitional unfolding of `criticalDryProb`. -/
theorem criticalDryProb_def (f : ℝ → ℝ) :
    criticalDryProb f =
      (-transitionParamB f + Real.sqrt ((transitionParamB f) ^ 2 + 8)) / 2 := by
  rw [criticalDryProb]

/-! ### 4. Random Record Model Special Functions and Scaling Covariance -/

/-- Complementary exponential integral `ℋ(x) = ∫_{u ∈ Ioc 0 x} (1 - exp(-u)) / u`
(`\label{Hdef}`). -/
def einFunc (x : ℝ) : ℝ :=
  ∫ u in Set.Ioc 0 x, (1 - Real.exp (-u)) / u

/-- Definitional unfolding of `einFunc`. -/
theorem einFunc_def (x : ℝ) :
    einFunc x = ∫ u in Set.Ioc 0 x, (1 - Real.exp (-u)) / u := by
  rw [einFunc]

/-- At `x ≤ 0`, `einFunc x = 0`. -/
theorem einFunc_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    einFunc x = 0 := by
  simp [einFunc, Set.Ioc_eq_empty_of_le hx]

/-- Scaling covariance function `C(t)` in the random record limit `q → 1`, `n → ∞`, `t = n(1 - q)`
(`\label{Ct_H}`). -/
def randomRecordCov (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ M in Set.Ioi 0,
    Real.exp (-t * wetSurvival f M) *
      (einFunc t - einFunc ((1 - wetSurvival f M) * t))

/-- Definitional unfolding of `randomRecordCov`. -/
theorem randomRecordCov_def (f : ℝ → ℝ) (t : ℝ) :
    randomRecordCov f t =
      ∫ M in Set.Ioi 0,
        Real.exp (-t * wetSurvival f M) *
          (einFunc t - einFunc ((1 - wetSurvival f M) * t)) := by
  rw [randomRecordCov]

/-- At `t = 0`, `randomRecordCov f 0 = 0`. -/
@[simp]
theorem randomRecordCov_zero (f : ℝ → ℝ) :
    randomRecordCov f 0 = 0 := by
  simp [randomRecordCov, einFunc_of_nonpos le_rfl]

end Papers.arxiv_2610_23217
