module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ying Wai Lee, "Quantitative longest-run laws for
partial quotients", arXiv:2602.11462 (v1), https://arxiv.org/abs/2602.11462. Original paper
copyright (c) 2026 Ying Wai Lee, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2602_11462.GaussMixingBridge
public import Papers.arxiv_2602_11462.LongestRunLaw

/-!
# Quantitative Longest-Run Laws for Continued-Fraction Partial Quotients

This module establishes the quantitative almost-sure longest-run laws and first-order logarithmic
ratio laws for continued-fraction partial quotients on `UnitIrrational` (`[0, 1) \ ℚ`) from
Ying Wai Lee, *Quantitative longest-run laws for partial quotients* (`arXiv:2602.11462v1`).
Combining the abstract mixing longest-run laws of `Papers.arxiv_2602_11462.LongestRunLaw` with
the Gauss `ψ`-mixing and constant-word cylinder scale estimates instantiated in
`Papers.arxiv_2602_11462.GaussMixingBridge`, we derive eventual two-sided double-logarithmic
error bounds around $\frac{\log n}{2 \log \tau(m)}$ for the fixed-digit longest-run statistic
`cfLongestRun n m x` ($m \ge 1$) and around $\frac{\log n}{2 \log \varphi}$ for the maximised
longest-run statistic `cfMaxLongestRun n x`, under both `unitGaussMeasure` and
`unitLebesgueMeasure`, together with the first-order logarithmic ratio laws of Song–Zhou and
Wang–Wu.

## Main declarations

- `Papers.arxiv_2602_11462.ae_unitGaussMeasure_eventually_abs_cfLongestRun_sub_le_of_ge_three`,
  `Papers.arxiv_2602_11462.ae_unitGaussMeasure_eventually_abs_cfLongestRun_sub_le`: fixed-digit
  quantitative longest-run concentration bounds under `unitGaussMeasure` with metallic-ratio base
  `cfMetallicRatio m`.
- `Papers.arxiv_2602_11462.ae_unitGaussMeasure_eventually_abs_cfMaxLongestRun_sub_le_of_ge_three`,
  `Papers.arxiv_2602_11462.ae_unitGaussMeasure_eventually_abs_cfMaxLongestRun_sub_le`: maximised
  quantitative longest-run concentration bounds under `unitGaussMeasure` with golden-ratio base
  `Real.goldenRatio`.
- `Papers.arxiv_2602_11462.ae_unitGaussMeasure_eventually_cfLongestRun_and_cfMaxLongestRun`:
  simultaneous `unitGaussMeasure`-almost-everywhere quantitative longest-run law across all digits
  `m ≥ 1` and the maximised statistic.
- `Papers.arxiv_2602_11462.ae_unitLebesgueMeasure_eventually_abs_cfLongestRun_sub_le_of_ge_three`,
  `Papers.arxiv_2602_11462.ae_unitLebesgueMeasure_eventually_abs_cfLongestRun_sub_le`,
  `Papers.arxiv_2602_11462.ae_unitLebesgueMeasure_eventually_abs_cfMaxLongestRun_sub_le_of_ge_three`
  and `Papers.arxiv_2602_11462.ae_unitLebesgueMeasure_eventually_abs_cfMaxLongestRun_sub_le`,
  `Papers.arxiv_2602_11462.ae_unitLebesgueMeasure_eventually_cfLongestRun_and_cfMaxLongestRun`:
  corresponding quantitative longest-run laws under `unitLebesgueMeasure`.
- `Papers.arxiv_2602_11462.ae_unitGaussMeasure_tendsto_cfLongestRun_div_log`,
  `Papers.arxiv_2602_11462.ae_unitLebesgueMeasure_tendsto_cfLongestRun_div_log`,
  `Papers.arxiv_2602_11462.ae_unitGaussMeasure_tendsto_cfMaxLongestRun_div_log`,
  `Papers.arxiv_2602_11462.ae_unitLebesgueMeasure_tendsto_cfMaxLongestRun_div_log`: first-order
  almost-sure logarithmic ratio laws for `cfLongestRun` and `cfMaxLongestRun` under Gauss and
  Lebesgue measures.

## Source correspondence

- Source file: `main_0108.tex` (`arXiv:2602.11462v1`)
  - Section 2 (Eq. (3), Song–Zhou):
    `Papers.arxiv_2602_11462.ae_unitGaussMeasure_tendsto_cfLongestRun_div_log`,
    `Papers.arxiv_2602_11462.ae_unitLebesgueMeasure_tendsto_cfLongestRun_div_log`.
  - Section 2 (Eq. (4), Wang–Wu):
    `Papers.arxiv_2602_11462.ae_unitGaussMeasure_tendsto_cfMaxLongestRun_div_log`,
    `Papers.arxiv_2602_11462.ae_unitLebesgueMeasure_tendsto_cfMaxLongestRun_div_log`.
  - Section 3 (Theorem 2, Eqs. (8)–(9)) and Section 5:
    `Papers.arxiv_2602_11462.ae_unitGaussMeasure_eventually_abs_cfLongestRun_sub_le_of_ge_three`,
    `Papers.arxiv_2602_11462.ae_unitGaussMeasure_eventually_abs_cfLongestRun_sub_le`,
    `Papers.arxiv_2602_11462.ae_unitGaussMeasure_eventually_abs_cfMaxLongestRun_sub_le_of_ge_three`,
    `Papers.arxiv_2602_11462.ae_unitGaussMeasure_eventually_abs_cfMaxLongestRun_sub_le`,
    `Papers.arxiv_2602_11462.ae_unitGaussMeasure_eventually_cfLongestRun_and_cfMaxLongestRun`,
    `Papers.arxiv_2602_11462.ae_unitLebesgueMeasure_eventually_abs_cfLongestRun_sub_le_of_ge_three`,
    `Papers.arxiv_2602_11462.ae_unitLebesgueMeasure_eventually_abs_cfLongestRun_sub_le`,
    `ae_unitLebesgueMeasure_eventually_abs_cfMaxLongestRun_sub_le_of_ge_three`
    and `Papers.arxiv_2602_11462.ae_unitLebesgueMeasure_eventually_abs_cfMaxLongestRun_sub_le`,
    `Papers.arxiv_2602_11462.ae_unitLebesgueMeasure_eventually_cfLongestRun_and_cfMaxLongestRun`.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_2602_11462

open GenContFract

/-! ### 1. Quantitative longest-run laws under the Gauss measure -/

section GaussMeasureQuantitative

private lemma hasConstCylinderScale_unitGaussMeasure_one :
    HasConstCylinderScale unitGaussMeasure unitGaussMap unitFirstDigit
      Real.goldenRatio 1 := by
  simpa only [cfMetallicRatio_one] using hasConstCylinderScale_unitGaussMeasure le_rfl

/-- For every digit `m ≥ 1` and constant `c > 1 / 2`, for `unitGaussMeasure`-almost every
`x ∈ [0, 1) \ ℚ`, there exists a threshold `n₀ ≥ 3` such that for all `n ≥ n₀`, the fixed-digit
continued-fraction longest-run statistic `cfLongestRun n m x` lies within
`c * Real.log (Real.log n) / Real.log (cfMetallicRatio m)` of
`Real.log n / (2 * Real.log (cfMetallicRatio m))`. -/
theorem ae_unitGaussMeasure_eventually_abs_cfLongestRun_sub_le_of_ge_three {m : ℕ}
    (hm : 1 ≤ m) {c : ℝ} (hc : 1 / 2 < c) :
    ∀ᵐ x ∂unitGaussMeasure, ∃ n₀ ≥ 3, ∀ n ≥ n₀,
      |(cfLongestRun n m x : ℝ) -
          Real.log n / (2 * Real.log (cfMetallicRatio m))| ≤
        c * Real.log (Real.log n) / Real.log (cfMetallicRatio m) := by
  simpa only [cfLongestRun_def] using
    ae_eventually_abs_longestRun_sub_le_of_ge_three
      measurePreserving_unitGaussMap measurable_unitFirstDigit (one_lt_cfMetallicRatio hm)
      isExpPsiMixing_unitGaussMeasure (hasConstCylinderScale_unitGaussMeasure hm) hc

/-- For every digit `m ≥ 1` and constant `c > 1 / 2`, for `unitGaussMeasure`-almost every
`x ∈ [0, 1) \ ℚ`, there exists `n₀ ≥ 1` such that for all `n ≥ n₀`, `cfLongestRun n m x` lies
within `c * Real.log (Real.log n) / Real.log (cfMetallicRatio m)` of
`Real.log n / (2 * Real.log (cfMetallicRatio m))`. -/
theorem ae_unitGaussMeasure_eventually_abs_cfLongestRun_sub_le {m : ℕ}
    (hm : 1 ≤ m) {c : ℝ} (hc : 1 / 2 < c) :
    ∀ᵐ x ∂unitGaussMeasure, ∃ n₀ ≥ 1, ∀ n ≥ n₀,
      |(cfLongestRun n m x : ℝ) -
          Real.log n / (2 * Real.log (cfMetallicRatio m))| ≤
        c * Real.log (Real.log n) / Real.log (cfMetallicRatio m) := by
  simpa only [cfLongestRun_def] using
    ae_eventually_abs_longestRun_sub_le
      measurePreserving_unitGaussMap measurable_unitFirstDigit (one_lt_cfMetallicRatio hm)
      isExpPsiMixing_unitGaussMeasure (hasConstCylinderScale_unitGaussMeasure hm) hc

/-- For every constant `c > 1 / 2`, for `unitGaussMeasure`-almost every `x ∈ [0, 1) \ ℚ`, there
exists a threshold `n₀ ≥ 3` such that for all `n ≥ n₀`, the maximised continued-fraction
longest-run statistic `cfMaxLongestRun n x` lies within
`c * Real.log (Real.log n) / Real.log Real.goldenRatio` of
`Real.log n / (2 * Real.log Real.goldenRatio)`. -/
theorem ae_unitGaussMeasure_eventually_abs_cfMaxLongestRun_sub_le_of_ge_three {c : ℝ}
    (hc : 1 / 2 < c) :
    ∀ᵐ x ∂unitGaussMeasure, ∃ n₀ ≥ 3, ∀ n ≥ n₀,
      |(cfMaxLongestRun n x : ℝ) -
          Real.log n / (2 * Real.log Real.goldenRatio)| ≤
        c * Real.log (Real.log n) / Real.log Real.goldenRatio := by
  simpa only [cfMaxLongestRun_def] using
    ae_eventually_abs_maxLongestRun_sub_le_of_ge_three
      measurePreserving_unitGaussMap measurable_unitFirstDigit Real.one_lt_goldenRatio
      isExpPsiMixing_unitGaussMeasure hasConstCylinderScale_unitGaussMeasure_one
      hasSummedConstCylinderBound_unitGaussMeasure hc

/-- For every constant `c > 1 / 2`, for `unitGaussMeasure`-almost every `x ∈ [0, 1) \ ℚ`, there
exists `n₀ ≥ 1` such that for all `n ≥ n₀`, `cfMaxLongestRun n x` lies within
`c * Real.log (Real.log n) / Real.log Real.goldenRatio` of
`Real.log n / (2 * Real.log Real.goldenRatio)`. -/
theorem ae_unitGaussMeasure_eventually_abs_cfMaxLongestRun_sub_le {c : ℝ}
    (hc : 1 / 2 < c) :
    ∀ᵐ x ∂unitGaussMeasure, ∃ n₀ ≥ 1, ∀ n ≥ n₀,
      |(cfMaxLongestRun n x : ℝ) -
          Real.log n / (2 * Real.log Real.goldenRatio)| ≤
        c * Real.log (Real.log n) / Real.log Real.goldenRatio := by
  simpa only [cfMaxLongestRun_def] using
    ae_eventually_abs_maxLongestRun_sub_le
      measurePreserving_unitGaussMap measurable_unitFirstDigit Real.one_lt_goldenRatio
      isExpPsiMixing_unitGaussMeasure hasConstCylinderScale_unitGaussMeasure_one
      hasSummedConstCylinderBound_unitGaussMeasure hc

/-- Simultaneous quantitative longest-run law under `unitGaussMeasure`: for every constant
`c > 1 / 2`, `unitGaussMeasure`-almost every `x ∈ [0, 1) \ ℚ` simultaneously satisfies the
eventual two-sided double-logarithmic bound for `cfLongestRun n m x` at every digit `m ≥ 1` (with
digit-dependent threshold `n₀ ≥ 1`) and the eventual two-sided double-logarithmic bound for
`cfMaxLongestRun n x` around `Real.log n / (2 * Real.log Real.goldenRatio)`. -/
theorem ae_unitGaussMeasure_eventually_cfLongestRun_and_cfMaxLongestRun {c : ℝ}
    (hc : 1 / 2 < c) :
    ∀ᵐ x ∂unitGaussMeasure,
      (∀ m ≥ 1, ∃ n₀ ≥ 1, ∀ n ≥ n₀,
        |(cfLongestRun n m x : ℝ) -
            Real.log n / (2 * Real.log (cfMetallicRatio m))| ≤
          c * Real.log (Real.log n) / Real.log (cfMetallicRatio m)) ∧
      (∃ n₀ ≥ 1, ∀ n ≥ n₀,
        |(cfMaxLongestRun n x : ℝ) -
            Real.log n / (2 * Real.log Real.goldenRatio)| ≤
          c * Real.log (Real.log n) / Real.log Real.goldenRatio) := by
  have hall : ∀ᵐ x ∂unitGaussMeasure, ∀ m ≥ 1, ∃ n₀ ≥ 1, ∀ n ≥ n₀,
      |(cfLongestRun n m x : ℝ) -
          Real.log n / (2 * Real.log (cfMetallicRatio m))| ≤
        c * Real.log (Real.log n) / Real.log (cfMetallicRatio m) := by
    rw [ae_all_iff]
    intro m
    by_cases hm : 1 ≤ m
    · filter_upwards [ae_unitGaussMeasure_eventually_abs_cfLongestRun_sub_le hm hc] with x hx _
      exact hx
    · exact Eventually.of_forall fun _ h ↦ absurd h hm
  exact hall.and (ae_unitGaussMeasure_eventually_abs_cfMaxLongestRun_sub_le hc)

end GaussMeasureQuantitative

/-! ### 2. Quantitative longest-run laws under Lebesgue measure -/

section LebesgueMeasureQuantitative

/-- For every digit `m ≥ 1` and constant `c > 1 / 2`, for `unitLebesgueMeasure`-almost every
`x ∈ [0, 1) \ ℚ`, there exists a threshold `n₀ ≥ 3` such that for all `n ≥ n₀`, the fixed-digit
continued-fraction longest-run statistic `cfLongestRun n m x` lies within
`c * Real.log (Real.log n) / Real.log (cfMetallicRatio m)` of
`Real.log n / (2 * Real.log (cfMetallicRatio m))`. -/
theorem ae_unitLebesgueMeasure_eventually_abs_cfLongestRun_sub_le_of_ge_three {m : ℕ}
    (hm : 1 ≤ m) {c : ℝ} (hc : 1 / 2 < c) :
    ∀ᵐ x ∂unitLebesgueMeasure, ∃ n₀ ≥ 3, ∀ n ≥ n₀,
      |(cfLongestRun n m x : ℝ) -
          Real.log n / (2 * Real.log (cfMetallicRatio m))| ≤
        c * Real.log (Real.log n) / Real.log (cfMetallicRatio m) := by
  rw [← ae_unitGaussMeasure_eq_ae_unitLebesgueMeasure]
  exact ae_unitGaussMeasure_eventually_abs_cfLongestRun_sub_le_of_ge_three hm hc

/-- For every digit `m ≥ 1` and constant `c > 1 / 2`, for `unitLebesgueMeasure`-almost every
`x ∈ [0, 1) \ ℚ`, there exists `n₀ ≥ 1` such that for all `n ≥ n₀`, `cfLongestRun n m x` lies
within `c * Real.log (Real.log n) / Real.log (cfMetallicRatio m)` of
`Real.log n / (2 * Real.log (cfMetallicRatio m))`. -/
theorem ae_unitLebesgueMeasure_eventually_abs_cfLongestRun_sub_le {m : ℕ}
    (hm : 1 ≤ m) {c : ℝ} (hc : 1 / 2 < c) :
    ∀ᵐ x ∂unitLebesgueMeasure, ∃ n₀ ≥ 1, ∀ n ≥ n₀,
      |(cfLongestRun n m x : ℝ) -
          Real.log n / (2 * Real.log (cfMetallicRatio m))| ≤
        c * Real.log (Real.log n) / Real.log (cfMetallicRatio m) := by
  rw [← ae_unitGaussMeasure_eq_ae_unitLebesgueMeasure]
  exact ae_unitGaussMeasure_eventually_abs_cfLongestRun_sub_le hm hc

/-- For every constant `c > 1 / 2`, for `unitLebesgueMeasure`-almost every `x ∈ [0, 1) \ ℚ`, there
exists a threshold `n₀ ≥ 3` such that for all `n ≥ n₀`, the maximised continued-fraction
longest-run statistic `cfMaxLongestRun n x` lies within
`c * Real.log (Real.log n) / Real.log Real.goldenRatio` of
`Real.log n / (2 * Real.log Real.goldenRatio)`. -/
theorem ae_unitLebesgueMeasure_eventually_abs_cfMaxLongestRun_sub_le_of_ge_three {c : ℝ}
    (hc : 1 / 2 < c) :
    ∀ᵐ x ∂unitLebesgueMeasure, ∃ n₀ ≥ 3, ∀ n ≥ n₀,
      |(cfMaxLongestRun n x : ℝ) -
          Real.log n / (2 * Real.log Real.goldenRatio)| ≤
        c * Real.log (Real.log n) / Real.log Real.goldenRatio := by
  rw [← ae_unitGaussMeasure_eq_ae_unitLebesgueMeasure]
  exact ae_unitGaussMeasure_eventually_abs_cfMaxLongestRun_sub_le_of_ge_three hc

/-- For every constant `c > 1 / 2`, for `unitLebesgueMeasure`-almost every `x ∈ [0, 1) \ ℚ`, there
exists `n₀ ≥ 1` such that for all `n ≥ n₀`, `cfMaxLongestRun n x` lies within
`c * Real.log (Real.log n) / Real.log Real.goldenRatio` of
`Real.log n / (2 * Real.log Real.goldenRatio)`. -/
theorem ae_unitLebesgueMeasure_eventually_abs_cfMaxLongestRun_sub_le {c : ℝ}
    (hc : 1 / 2 < c) :
    ∀ᵐ x ∂unitLebesgueMeasure, ∃ n₀ ≥ 1, ∀ n ≥ n₀,
      |(cfMaxLongestRun n x : ℝ) -
          Real.log n / (2 * Real.log Real.goldenRatio)| ≤
        c * Real.log (Real.log n) / Real.log Real.goldenRatio := by
  rw [← ae_unitGaussMeasure_eq_ae_unitLebesgueMeasure]
  exact ae_unitGaussMeasure_eventually_abs_cfMaxLongestRun_sub_le hc

/-- Simultaneous quantitative longest-run law under `unitLebesgueMeasure`: for every constant
`c > 1 / 2`, `unitLebesgueMeasure`-almost every `x ∈ [0, 1) \ ℚ` simultaneously satisfies the
eventual two-sided double-logarithmic bound for `cfLongestRun n m x` at every digit `m ≥ 1` (with
digit-dependent threshold `n₀ ≥ 1`) and the eventual two-sided double-logarithmic bound for
`cfMaxLongestRun n x` around `Real.log n / (2 * Real.log Real.goldenRatio)`. -/
theorem ae_unitLebesgueMeasure_eventually_cfLongestRun_and_cfMaxLongestRun {c : ℝ}
    (hc : 1 / 2 < c) :
    ∀ᵐ x ∂unitLebesgueMeasure,
      (∀ m ≥ 1, ∃ n₀ ≥ 1, ∀ n ≥ n₀,
        |(cfLongestRun n m x : ℝ) -
            Real.log n / (2 * Real.log (cfMetallicRatio m))| ≤
          c * Real.log (Real.log n) / Real.log (cfMetallicRatio m)) ∧
      (∃ n₀ ≥ 1, ∀ n ≥ n₀,
        |(cfMaxLongestRun n x : ℝ) -
            Real.log n / (2 * Real.log Real.goldenRatio)| ≤
          c * Real.log (Real.log n) / Real.log Real.goldenRatio) := by
  rw [← ae_unitGaussMeasure_eq_ae_unitLebesgueMeasure]
  exact ae_unitGaussMeasure_eventually_cfLongestRun_and_cfMaxLongestRun hc

end LebesgueMeasureQuantitative

/-! ### 3. First-order logarithmic ratio laws -/

section FirstOrderRatioLaws

/-- Song–Zhou first-order logarithmic ratio law under `unitGaussMeasure`: for every digit `m ≥ 1`
and `unitGaussMeasure`-almost every `x ∈ [0, 1) \ ℚ`, the normalized fixed-digit longest-run ratio
`(cfLongestRun n m x : ℝ) / (Real.log n / Real.log (cfMetallicRatio m))` converges to `1 / 2` as
`n → ∞`. -/
theorem ae_unitGaussMeasure_tendsto_cfLongestRun_div_log {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ x ∂unitGaussMeasure, Filter.Tendsto
      (fun n : ℕ ↦ (cfLongestRun n m x : ℝ) / (Real.log n / Real.log (cfMetallicRatio m)))
      Filter.atTop (nhds (1 / 2)) := by
  simpa only [cfLongestRun_def] using
    ae_tendsto_longestRun_div_log
      measurePreserving_unitGaussMap measurable_unitFirstDigit (one_lt_cfMetallicRatio hm)
      isExpPsiMixing_unitGaussMeasure (hasConstCylinderScale_unitGaussMeasure hm)

/-- Song–Zhou first-order logarithmic ratio law under `unitLebesgueMeasure`: for every digit `m ≥ 1`
and `unitLebesgueMeasure`-almost every `x ∈ [0, 1) \ ℚ`, the normalized fixed-digit longest-run
ratio `(cfLongestRun n m x : ℝ) / (Real.log n / Real.log (cfMetallicRatio m))` converges to `1 / 2`
as `n → ∞`. -/
theorem ae_unitLebesgueMeasure_tendsto_cfLongestRun_div_log {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ x ∂unitLebesgueMeasure, Filter.Tendsto
      (fun n : ℕ ↦ (cfLongestRun n m x : ℝ) / (Real.log n / Real.log (cfMetallicRatio m)))
      Filter.atTop (nhds (1 / 2)) := by
  rw [← ae_unitGaussMeasure_eq_ae_unitLebesgueMeasure]
  exact ae_unitGaussMeasure_tendsto_cfLongestRun_div_log hm

/-- Wang–Wu first-order logarithmic ratio law under `unitGaussMeasure`: for
`unitGaussMeasure`-almost every `x ∈ [0, 1) \ ℚ`, the normalized maximised longest-run ratio
`(cfMaxLongestRun n x : ℝ) / (Real.log n / Real.log Real.goldenRatio)` converges to `1 / 2` as
`n → ∞`. -/
theorem ae_unitGaussMeasure_tendsto_cfMaxLongestRun_div_log :
    ∀ᵐ x ∂unitGaussMeasure, Filter.Tendsto
      (fun n : ℕ ↦ (cfMaxLongestRun n x : ℝ) / (Real.log n / Real.log Real.goldenRatio))
      Filter.atTop (nhds (1 / 2)) := by
  simpa only [cfMaxLongestRun_def] using
    ae_tendsto_maxLongestRun_div_log
      measurePreserving_unitGaussMap measurable_unitFirstDigit Real.one_lt_goldenRatio
      isExpPsiMixing_unitGaussMeasure hasConstCylinderScale_unitGaussMeasure_one
      hasSummedConstCylinderBound_unitGaussMeasure

/-- Wang–Wu first-order logarithmic ratio law under `unitLebesgueMeasure`: for
`unitLebesgueMeasure`-almost every `x ∈ [0, 1) \ ℚ`, the normalized maximised longest-run ratio
`(cfMaxLongestRun n x : ℝ) / (Real.log n / Real.log Real.goldenRatio)` converges to `1 / 2` as
`n → ∞`. -/
theorem ae_unitLebesgueMeasure_tendsto_cfMaxLongestRun_div_log :
    ∀ᵐ x ∂unitLebesgueMeasure, Filter.Tendsto
      (fun n : ℕ ↦ (cfMaxLongestRun n x : ℝ) / (Real.log n / Real.log Real.goldenRatio))
      Filter.atTop (nhds (1 / 2)) := by
  rw [← ae_unitGaussMeasure_eq_ae_unitLebesgueMeasure]
  exact ae_unitGaussMeasure_tendsto_cfMaxLongestRun_div_log

end FirstOrderRatioLaws

end Papers.arxiv_2602_11462

end
