module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, "Feature Normalization under
   Finite Training Budgets", arXiv:2610.16845 (v1), https://arxiv.org/abs/2610.16845. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16845.FinitePrevalenceCert
public import Papers.arxiv_2610_16845.StochasticMoments

/-!
# Stochastic Finite-Prevalence Oracle Gaps (Theorem 3.1, Table 1, Corollary A.1)

Transfer of the certified interval bounds in `FinitePrevalenceCert` to the genuine
probability-space binary SGD model `IsFreshBinarySGD` (`oracleRareRisk` and `stableOracleRareRisk`)
via `oracleRareRisk_eq_deterministicOracleRisk` and
`stableOracleRareRisk_eq_deterministicStableOracleRisk`:

* Theorem 3.1 (`thm:conference-predictive`): uniform gaps `σ² / 1000` (rare-dominant) and
  `σ² / 50` (common-dominant) for `0 < q ≤ 0.04` and `1 ≤ M q (1 - q) ≤ 4`.
* Corollary A.1 (`Small prevalence`): sharper gaps `11 σ² / 1000` and `11 σ² / 200` for
  `0 < q ≤ 10^{-4}`.
* Stochastic Table 1 rows (`q ≤ 1/20`, `q ≤ 1/50`) and point bounds at `q = 1/50, M = 102`.
* Joint-satisfiability witness `exists_thm_conference_predictive_witness` instantiating
  `IsFreshBinarySGD` on `Measure.infinitePi` at `(q, σ², M) = (1/50, 1, 102)`.

## Source correspondence

* Section 3.1 (`thm:conference-predictive`, `main.tex:391-407`), Appendix A.2–A.5 (`Table 1`,
  Corollary `Small prevalence`, `main.tex:865-1126`) of `arXiv:2610.16845v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

open MeasureTheory

section StochasticGaps

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {I J ε : ℕ → Ω → ℝ} {ITest JTest : Ω → ℝ} {q σSq : ℝ}

private lemma oracle_rare_gap_of_delta {c : ℝ} {βStar : Fin 2 → ℝ} {M : ℕ}
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (hσ : 0 < σSq) (hq1 : q ≤ 1 / 16) (hτ1 : 1 ≤ (M : ℝ) * rareVar q)
    (hr : (βStar 1) ^ 2 = σSq) (hs : (βStar 0) ^ 2 ≤ σSq / 100)
    (hc : c ≤ deltaRare q ((M : ℝ) * rareVar q)) :
    c * σSq ≤ oracleRareRisk P .unscaled q I J ε ITest JTest βStar M -
      oracleRareRisk P .standardized q I J ε ITest JTest βStar M ∧
    c * σSq ≤ stableOracleRareRisk P .unscaled q I J ε ITest JTest βStar M -
      stableOracleRareRisk P .standardized q I J ε ITest JTest βStar M := by
  rw [oracleRareRisk_eq_deterministicOracleRisk h, oracleRareRisk_eq_deterministicOracleRisk h,
    stableOracleRareRisk_eq_deterministicStableOracleRisk h,
    stableOracleRareRisk_eq_deterministicStableOracleRisk h]
  have hmul : c * σSq ≤ σSq * deltaRare q ((M : ℝ) * rareVar q) := by
    nlinarith [mul_le_mul_of_nonneg_left hc hσ.le]
  exact ⟨hmul.trans (deterministicOracleRisk_gap_rare h.hq_pos hq1 hσ hτ1 (sq_nonneg _) hs hr),
    hmul.trans (deterministicStableOracleRisk_gap_rare h.hq_pos hq1 hσ hτ1 (sq_nonneg _) hs hr)⟩

private lemma oracle_common_gap_of_delta {c : ℝ} {βStar : Fin 2 → ℝ} {M : ℕ}
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (hσ : 0 < σSq) (hq1 : q ≤ 1 / 16) (hτ1 : 1 ≤ (M : ℝ) * rareVar q)
    (hs : (βStar 0) ^ 2 = σSq) (hr : (βStar 1) ^ 2 ≤ σSq / 100)
    (hc : c ≤ deltaCommon q ((M : ℝ) * rareVar q)) :
    c * σSq ≤ oracleRareRisk P .standardized q I J ε ITest JTest βStar M -
      oracleRareRisk P .unscaled q I J ε ITest JTest βStar M ∧
    c * σSq ≤ stableOracleRareRisk P .standardized q I J ε ITest JTest βStar M -
      stableOracleRareRisk P .unscaled q I J ε ITest JTest βStar M := by
  rw [oracleRareRisk_eq_deterministicOracleRisk h, oracleRareRisk_eq_deterministicOracleRisk h,
    stableOracleRareRisk_eq_deterministicStableOracleRisk h,
    stableOracleRareRisk_eq_deterministicStableOracleRisk h]
  have hmul : c * σSq ≤ σSq * deltaCommon q ((M : ℝ) * rareVar q) := by
    nlinarith [mul_le_mul_of_nonneg_left hc hσ.le]
  exact ⟨hmul.trans (deterministicOracleRisk_gap_common h.hq_pos hq1 hσ hτ1 hs (sq_nonneg _) hr),
    hmul.trans (deterministicStableOracleRisk_gap_common h.hq_pos hq1 hσ hτ1 hs (sq_nonneg _) hr)⟩

/-- Theorem 3.1, part 1 (`thm:conference-predictive`, rare-dominant family):
`R_U*(M) - R_S*(M) ≥ σ² / 1000` for `0 < q ≤ 0.04` and `1 ≤ M q (1 - q) ≤ 4`. -/
theorem thm_conference_predictive_rare
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (hσ : 0 < σSq) (hq1 : q ≤ 1 / 25) {M : ℕ}
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hτ4 : (M : ℝ) * rareVar q ≤ 4)
    {βStar : Fin 2 → ℝ} (hr : (βStar 1) ^ 2 = σSq) (hs : (βStar 0) ^ 2 ≤ σSq / 100) :
    σSq / 1000 ≤ oracleRareRisk P .unscaled q I J ε ITest JTest βStar M -
      oracleRareRisk P .standardized q I J ε ITest JTest βStar M := by
  rw [oracleRareRisk_eq_deterministicOracleRisk h, oracleRareRisk_eq_deterministicOracleRisk h]
  exact deterministicOracleRisk_gap_rare_thm31 h.hq_pos hq1 hσ hτ1 hτ4 (sq_nonneg _) hs hr

/-- Stable-rate counterpart of Theorem 3.1, part 1 (`main.tex:403-406`). -/
theorem thm_conference_predictive_rare_stable
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (hσ : 0 < σSq) (hq1 : q ≤ 1 / 25) {M : ℕ}
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hτ4 : (M : ℝ) * rareVar q ≤ 4)
    {βStar : Fin 2 → ℝ} (hr : (βStar 1) ^ 2 = σSq) (hs : (βStar 0) ^ 2 ≤ σSq / 100) :
    σSq / 1000 ≤ stableOracleRareRisk P .unscaled q I J ε ITest JTest βStar M -
      stableOracleRareRisk P .standardized q I J ε ITest JTest βStar M := by
  rw [stableOracleRareRisk_eq_deterministicStableOracleRisk h,
    stableOracleRareRisk_eq_deterministicStableOracleRisk h]
  exact deterministicStableOracleRisk_gap_rare_thm31 h.hq_pos hq1 hσ hτ1 hτ4 (sq_nonneg _) hs hr

/-- Theorem 3.1, part 2 (`thm:conference-predictive`, common-dominant family):
`R_S*(M) - R_U*(M) ≥ σ² / 50` for `0 < q ≤ 0.04` and `1 ≤ M q (1 - q) ≤ 4`. -/
theorem thm_conference_predictive_common
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (hσ : 0 < σSq) (hq1 : q ≤ 1 / 25) {M : ℕ}
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hτ4 : (M : ℝ) * rareVar q ≤ 4)
    {βStar : Fin 2 → ℝ} (hs : (βStar 0) ^ 2 = σSq) (hr : (βStar 1) ^ 2 ≤ σSq / 100) :
    σSq / 50 ≤ oracleRareRisk P .standardized q I J ε ITest JTest βStar M -
      oracleRareRisk P .unscaled q I J ε ITest JTest βStar M := by
  rw [oracleRareRisk_eq_deterministicOracleRisk h, oracleRareRisk_eq_deterministicOracleRisk h]
  exact deterministicOracleRisk_gap_common_thm31 h.hq_pos hq1 hσ hτ1 hτ4 hs (sq_nonneg _) hr

/-- Stable-rate counterpart of Theorem 3.1, part 2 (`main.tex:403-406`). -/
theorem thm_conference_predictive_common_stable
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (hσ : 0 < σSq) (hq1 : q ≤ 1 / 25) {M : ℕ}
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hτ4 : (M : ℝ) * rareVar q ≤ 4)
    {βStar : Fin 2 → ℝ} (hs : (βStar 0) ^ 2 = σSq) (hr : (βStar 1) ^ 2 ≤ σSq / 100) :
    σSq / 50 ≤ stableOracleRareRisk P .standardized q I J ε ITest JTest βStar M -
      stableOracleRareRisk P .unscaled q I J ε ITest JTest βStar M := by
  rw [stableOracleRareRisk_eq_deterministicStableOracleRisk h,
    stableOracleRareRisk_eq_deterministicStableOracleRisk h]
  exact deterministicStableOracleRisk_gap_common_thm31 h.hq_pos hq1 hσ hτ1 hτ4 hs (sq_nonneg _) hr

/-- Theorem 3.1 (`thm:conference-predictive`, `main.tex:391-401`): opposite oracle rare-risk
orderings for the rare-dominant and common-dominant families when `σ² > 0`, `0 < q ≤ 0.04`,
and `1 ≤ M q (1 - q) ≤ 4`. -/
theorem thm_conference_predictive
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (hσ : 0 < σSq) (hq1 : q ≤ 1 / 25) {M : ℕ}
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hτ4 : (M : ℝ) * rareVar q ≤ 4)
    (βStar : Fin 2 → ℝ) :
    ((βStar 1) ^ 2 = σSq → (βStar 0) ^ 2 ≤ σSq / 100 →
      σSq / 1000 ≤ oracleRareRisk P .unscaled q I J ε ITest JTest βStar M -
        oracleRareRisk P .standardized q I J ε ITest JTest βStar M) ∧
    ((βStar 0) ^ 2 = σSq → (βStar 1) ^ 2 ≤ σSq / 100 →
      σSq / 50 ≤ oracleRareRisk P .standardized q I J ε ITest JTest βStar M -
        oracleRareRisk P .unscaled q I J ε ITest JTest βStar M) :=
  ⟨fun hr hs ↦ thm_conference_predictive_rare h hσ hq1 hτ1 hτ4 hr hs,
   fun hs hr ↦ thm_conference_predictive_common h hσ hq1 hτ1 hτ4 hs hr⟩

/-- Stable-rate counterpart of Theorem 3.1 (`main.tex:403-406`). -/
theorem thm_conference_predictive_stable
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (hσ : 0 < σSq) (hq1 : q ≤ 1 / 25) {M : ℕ}
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hτ4 : (M : ℝ) * rareVar q ≤ 4)
    (βStar : Fin 2 → ℝ) :
    ((βStar 1) ^ 2 = σSq → (βStar 0) ^ 2 ≤ σSq / 100 →
      σSq / 1000 ≤ stableOracleRareRisk P .unscaled q I J ε ITest JTest βStar M -
        stableOracleRareRisk P .standardized q I J ε ITest JTest βStar M) ∧
    ((βStar 0) ^ 2 = σSq → (βStar 1) ^ 2 ≤ σSq / 100 →
      σSq / 50 ≤ stableOracleRareRisk P .standardized q I J ε ITest JTest βStar M -
        stableOracleRareRisk P .unscaled q I J ε ITest JTest βStar M) :=
  ⟨fun hr hs ↦ thm_conference_predictive_rare_stable h hσ hq1 hτ1 hτ4 hr hs,
   fun hs hr ↦ thm_conference_predictive_common_stable h hσ hq1 hτ1 hτ4 hs hr⟩

/-- Corollary A.1 (`Small prevalence`, `main.tex:1116-1120`) for unrestricted oracles:
when `0 < q ≤ 10^{-4}` and `1 ≤ M q (1 - q) ≤ 4`, the rare-dominant gap is at least
`11 σ² / 1000` and the common-dominant gap is at least `11 σ² / 200`. -/
theorem cor_small_prevalence
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (hσ : 0 < σSq) (hq1 : q ≤ 1 / 10000) {M : ℕ}
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hτ4 : (M : ℝ) * rareVar q ≤ 4)
    (βStar : Fin 2 → ℝ) :
    ((βStar 1) ^ 2 = σSq → (βStar 0) ^ 2 ≤ σSq / 100 →
      11 * σSq / 1000 ≤ oracleRareRisk P .unscaled q I J ε ITest JTest βStar M -
        oracleRareRisk P .standardized q I J ε ITest JTest βStar M) ∧
    ((βStar 0) ^ 2 = σSq → (βStar 1) ^ 2 ≤ σSq / 100 →
      11 * σSq / 200 ≤ oracleRareRisk P .standardized q I J ε ITest JTest βStar M -
        oracleRareRisk P .unscaled q I J ε ITest JTest βStar M) := by
  refine ⟨fun hr hs ↦ ?_, fun hs hr ↦ ?_⟩
  · rw [oracleRareRisk_eq_deterministicOracleRisk h, oracleRareRisk_eq_deterministicOracleRisk h]
    exact deterministicOracleRisk_gap_rare_corA1 h.hq_pos hq1 hσ hτ1 hτ4 (sq_nonneg _) hs hr
  · rw [oracleRareRisk_eq_deterministicOracleRisk h, oracleRareRisk_eq_deterministicOracleRisk h]
    exact deterministicOracleRisk_gap_common_corA1 h.hq_pos hq1 hσ hτ1 hτ4 hs (sq_nonneg _) hr

/-- Stable-rate counterpart of Corollary A.1 (`Small prevalence`). -/
theorem cor_small_prevalence_stable
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (hσ : 0 < σSq) (hq1 : q ≤ 1 / 10000) {M : ℕ}
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hτ4 : (M : ℝ) * rareVar q ≤ 4)
    (βStar : Fin 2 → ℝ) :
    ((βStar 1) ^ 2 = σSq → (βStar 0) ^ 2 ≤ σSq / 100 →
      11 * σSq / 1000 ≤ stableOracleRareRisk P .unscaled q I J ε ITest JTest βStar M -
        stableOracleRareRisk P .standardized q I J ε ITest JTest βStar M) ∧
    ((βStar 0) ^ 2 = σSq → (βStar 1) ^ 2 ≤ σSq / 100 →
      11 * σSq / 200 ≤ stableOracleRareRisk P .standardized q I J ε ITest JTest βStar M -
        stableOracleRareRisk P .unscaled q I J ε ITest JTest βStar M) := by
  refine ⟨fun hr hs ↦ ?_, fun hs hr ↦ ?_⟩
  · rw [stableOracleRareRisk_eq_deterministicStableOracleRisk h,
      stableOracleRareRisk_eq_deterministicStableOracleRisk h]
    exact deterministicStableOracleRisk_gap_rare_corA1 h.hq_pos hq1 hσ hτ1 hτ4 (sq_nonneg _) hs hr
  · rw [stableOracleRareRisk_eq_deterministicStableOracleRisk h,
      stableOracleRareRisk_eq_deterministicStableOracleRisk h]
    exact deterministicStableOracleRisk_gap_common_corA1 h.hq_pos hq1 hσ hτ1 hτ4 hs (sq_nonneg _) hr

/-- Stochastic Table 1, Row 1: for `0 < q ≤ 1/20` and `1 ≤ M q (1 - q) ≤ 4`, the rare-dominant
gap is at least `σ² / 1000` (both unrestricted and stable-rate oracles). -/
theorem oracleRareRisk_gap_rare_q20
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (hσ : 0 < σSq) (hq1 : q ≤ 1 / 20) {M : ℕ}
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hτ4 : (M : ℝ) * rareVar q ≤ 4)
    {βStar : Fin 2 → ℝ} (hr : (βStar 1) ^ 2 = σSq) (hs : (βStar 0) ^ 2 ≤ σSq / 100) :
    σSq / 1000 ≤ oracleRareRisk P .unscaled q I J ε ITest JTest βStar M -
      oracleRareRisk P .standardized q I J ε ITest JTest βStar M ∧
    σSq / 1000 ≤ stableOracleRareRisk P .unscaled q I J ε ITest JTest βStar M -
      stableOracleRareRisk P .standardized q I J ε ITest JTest βStar M := by
  have hg := oracle_rare_gap_of_delta h hσ (hq1.trans (by norm_num)) hτ1 hr hs
    (deltaRare_ge_one_thousandth h.hq_pos hq1 hτ1 hτ4)
  rwa [show (1 : ℝ) / 1000 * σSq = σSq / 1000 by ring] at hg

/-- Stochastic Table 1, Row 3: for `0 < q ≤ 1/50` and `1 ≤ M q (1 - q) ≤ 4`, the rare-dominant
gap is at least `7 σ² / 1000` (both unrestricted and stable-rate oracles). -/
theorem oracleRareRisk_gap_rare_q50
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (hσ : 0 < σSq) (hq1 : q ≤ 1 / 50) {M : ℕ}
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hτ4 : (M : ℝ) * rareVar q ≤ 4)
    {βStar : Fin 2 → ℝ} (hr : (βStar 1) ^ 2 = σSq) (hs : (βStar 0) ^ 2 ≤ σSq / 100) :
    7 * σSq / 1000 ≤ oracleRareRisk P .unscaled q I J ε ITest JTest βStar M -
      oracleRareRisk P .standardized q I J ε ITest JTest βStar M ∧
    7 * σSq / 1000 ≤ stableOracleRareRisk P .unscaled q I J ε ITest JTest βStar M -
      stableOracleRareRisk P .standardized q I J ε ITest JTest βStar M := by
  have hg := oracle_rare_gap_of_delta h hσ (hq1.trans (by norm_num)) hτ1 hr hs
    (deltaRare_ge_seven_thousandths h.hq_pos hq1 hτ1 hτ4)
  simpa [show (7 : ℝ) / 1000 * σSq = 7 * σSq / 1000 by ring] using hg

/-- Stochastic Table 1, Row 4: for `0 < q ≤ 1/50` and `1 ≤ M q (1 - q) ≤ 4`, the common-dominant
gap is at least `9 σ² / 200` (both unrestricted and stable-rate oracles). -/
theorem oracleRareRisk_gap_common_q50
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (hσ : 0 < σSq) (hq1 : q ≤ 1 / 50) {M : ℕ}
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hτ4 : (M : ℝ) * rareVar q ≤ 4)
    {βStar : Fin 2 → ℝ} (hs : (βStar 0) ^ 2 = σSq) (hr : (βStar 1) ^ 2 ≤ σSq / 100) :
    9 * σSq / 200 ≤ oracleRareRisk P .standardized q I J ε ITest JTest βStar M -
      oracleRareRisk P .unscaled q I J ε ITest JTest βStar M ∧
    9 * σSq / 200 ≤ stableOracleRareRisk P .standardized q I J ε ITest JTest βStar M -
      stableOracleRareRisk P .unscaled q I J ε ITest JTest βStar M := by
  have hg := oracle_common_gap_of_delta h hσ (hq1.trans (by norm_num)) hτ1 hs hr
    (deltaCommon_ge_nine_two_hundredths h.hq_pos hq1 hτ1 hτ4)
  simpa [show (9 : ℝ) / 200 * σSq = 9 * σSq / 200 by ring] using hg

/-- Stochastic point bound at `q = 1/50, M = 102` (`main.tex:1109-1112`): rare-dominant gap
exceeds `0.0092472 σ²` for both unrestricted and stable-rate oracles. -/
theorem oracleRareRisk_point_rare_gt
    (h : IsFreshBinarySGD P I J ε ITest JTest (1 / 50) σSq)
    (hσ : 0 < σSq) {βStar : Fin 2 → ℝ} (hr : (βStar 1) ^ 2 = σSq) (hs : (βStar 0) ^ 2 ≤ σSq / 100) :
    (92472 : ℝ) / 10000000 * σSq < oracleRareRisk P .unscaled (1 / 50) I J ε ITest JTest βStar 102 -
      oracleRareRisk P .standardized (1 / 50) I J ε ITest JTest βStar 102 ∧
    (92472 : ℝ) / 10000000 * σSq <
      stableOracleRareRisk P .unscaled (1 / 50) I J ε ITest JTest βStar 102 -
      stableOracleRareRisk P .standardized (1 / 50) I J ε ITest JTest βStar 102 := by
  have hτ1 : 1 ≤ ((102 : ℕ) : ℝ) * rareVar (1 / 50) := by rw [rareVar_def]; norm_num
  have hlt : (92472 : ℝ) / 10000000 * σSq < deltaRare (1 / 50) (102 * rareVar (1 / 50)) * σSq :=
    mul_lt_mul_of_pos_right deltaRare_point_gt hσ
  have hg := oracle_rare_gap_of_delta h hσ (by norm_num) hτ1 hr hs (le_refl _)
  refine ⟨lt_of_lt_of_le hlt ?_, lt_of_lt_of_le hlt ?_⟩
  · simpa using hg.1
  · simpa using hg.2

/-- Stochastic point bound at `q = 1/50, M = 102` (`main.tex:1109-1112`): common-dominant gap
exceeds `0.0641380 σ²` for both unrestricted and stable-rate oracles. -/
theorem oracleRareRisk_point_common_gt
    (h : IsFreshBinarySGD P I J ε ITest JTest (1 / 50) σSq)
    (hσ : 0 < σSq) {βStar : Fin 2 → ℝ} (hs : (βStar 0) ^ 2 = σSq) (hr : (βStar 1) ^ 2 ≤ σSq / 100) :
    (64138 : ℝ) / 1000000 * σSq <
      oracleRareRisk P .standardized (1 / 50) I J ε ITest JTest βStar 102 -
      oracleRareRisk P .unscaled (1 / 50) I J ε ITest JTest βStar 102 ∧
    (64138 : ℝ) / 1000000 * σSq <
      stableOracleRareRisk P .standardized (1 / 50) I J ε ITest JTest βStar 102 -
      stableOracleRareRisk P .unscaled (1 / 50) I J ε ITest JTest βStar 102 := by
  have hτ1 : 1 ≤ ((102 : ℕ) : ℝ) * rareVar (1 / 50) := by rw [rareVar_def]; norm_num
  have hlt : (64138 : ℝ) / 1000000 * σSq < deltaCommon (1 / 50) (102 * rareVar (1 / 50)) * σSq :=
    mul_lt_mul_of_pos_right deltaCommon_point_gt hσ
  have hg := oracle_common_gap_of_delta h hσ (by norm_num) hτ1 hs hr (le_refl _)
  refine ⟨lt_of_lt_of_le hlt ?_, lt_of_lt_of_le hlt ?_⟩
  · simpa using hg.1
  · simpa using hg.2

/-- Joint-satisfiability witness for Theorem 3.1: at `(q, σ², M) = (1/50, 1, 102)`, there exists a
genuine probability-space realization `IsFreshBinarySGD` satisfying every standing hypothesis of
`thm_conference_predictive` (`0 < σ²`, `0 < q ≤ 0.04`, `1 ≤ M q (1 - q) ≤ 4`) simultaneously with
non-trivial separations for both `(1/10, 1)` and `(1, 1/10)`. -/
theorem exists_thm_conference_predictive_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (I J ε : ℕ → Ω → ℝ) (ITest JTest : Ω → ℝ),
      IsFreshBinarySGD P I J ε ITest JTest (1 / 50) 1 ∧
      (1 : ℝ) ≤ (102 : ℝ) * rareVar (1 / 50) ∧
      (102 : ℝ) * rareVar (1 / 50) ≤ 4 ∧
      (1 : ℝ) / 1000 ≤
        oracleRareRisk P .unscaled (1 / 50) I J ε ITest JTest ![1 / 10, 1] 102 -
        oracleRareRisk P .standardized (1 / 50) I J ε ITest JTest ![1 / 10, 1] 102 ∧
      (1 : ℝ) / 50 ≤
        oracleRareRisk P .standardized (1 / 50) I J ε ITest JTest ![1, 1 / 10] 102 -
        oracleRareRisk P .unscaled (1 / 50) I J ε ITest JTest ![1, 1 / 10] 102 := by
  obtain ⟨Ω, mΩ, P, hP, I, J, ε, ITest, JTest, hsgd⟩ :=
    exists_isFreshBinarySGD (q := 1 / 50) (σSq := 1) (by norm_num) (by norm_num) (by norm_num)
  have hτ1 : (1 : ℝ) ≤ (102 : ℝ) * rareVar (1 / 50) := by rw [rareVar_def]; norm_num
  have hτ4 : (102 : ℝ) * rareVar (1 / 50) ≤ 4 := by rw [rareVar_def]; norm_num
  have hr := thm_conference_predictive_rare hsgd zero_lt_one (by norm_num) hτ1 hτ4
    (βStar := ![1 / 10, 1]) (by norm_num) (by norm_num)
  have hc := thm_conference_predictive_common hsgd zero_lt_one (by norm_num) hτ1 hτ4
    (βStar := ![1, 1 / 10]) (by norm_num) (by norm_num)
  exact ⟨Ω, mΩ, P, hP, I, J, ε, ITest, JTest, hsgd, hτ1, hτ4, hr, hc⟩

end StochasticGaps

end Papers.arxiv_2610_16845
