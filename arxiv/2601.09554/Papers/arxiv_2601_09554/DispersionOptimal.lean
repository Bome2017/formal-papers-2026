module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Rayan Chouity, Charbel Hannoun, Jihad Fahs, Ibrahim Abou-Faycal,
  "On Linear Estimators for some Stable Vectors",
  arXiv:2601.09554 (v1), https://arxiv.org/abs/2601.09554.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2601_09554/README.md for full attribution and scope. -/

public import Papers.arxiv_2601_09554.DispersionOptimalGtOne

/-!
# Dispersion-Optimal Linear Estimator for Linear-Mix Stable Models

This module completes the formalization of Section III-B ("The Dispersion-Optimal Linear
Estimator") of Chouity, Hannoun, Fahs, and Abou-Faycal, *On Linear Estimators for some Stable
Vectors* (`arXiv:2601.09554v1`), building on `Papers.arxiv_2601_09554.DispersionOptimalGtOne`.

We establish global optimality, strict uniqueness, and exact tie-case minimizer sets in the
heavy-tailed regime `0 < α ≤ 1` (distinguishing `0 < α < 1` from the Cauchy case `α = 1`),
combine both regimes into the unified dispersion-optimal linear estimator theorem, compare the
dispersion-optimal coefficient with the conditional expectation coefficient
`linearMixCondExpCoeff` (strict discrepancy for `1 < α < 2` and coincidence at `α = 2`), and
provide a concrete non-degenerate intended-domain witness covering `α = 3 / 2`, `α = 1 / 2`,
and `α = 1`.

## Main declarations

* `Papers.arxiv_2601_09554.isMinOn_linearMixErrorObj_of_le_one_of_gt`,
  `Papers.arxiv_2601_09554.isMinOn_linearMixErrorDispersion_of_le_one_of_gt`,
  `Papers.arxiv_2601_09554.linearMixErrorDispersion_gt_of_ne_of_le_one_of_gt`,
  `Papers.arxiv_2601_09554.isMinOn_linearMixErrorObj_of_le_one_of_lt`,
  `Papers.arxiv_2601_09554.isMinOn_linearMixErrorDispersion_of_le_one_of_lt`,
  `Papers.arxiv_2601_09554.linearMixErrorDispersion_gt_of_ne_of_le_one_of_lt`,
  `Papers.arxiv_2601_09554.isMinOn_linearMixErrorDispersion_fst_of_le_one_of_eq`,
  `Papers.arxiv_2601_09554.isMinOn_linearMixErrorDispersion_snd_of_le_one_of_eq`,
  `Papers.arxiv_2601_09554.isMinOn_linearMixErrorDispersion_iff_of_lt_one_of_eq`,
  `Papers.arxiv_2601_09554.isMinOn_linearMixErrorDispersion_one_iff_of_eq`, and
  `Papers.arxiv_2601_09554.exists_interior_min_linearMixErrorDispersion_one_of_eq`: global
  optimality, strict uniqueness, and tie-case minimizer characterizations for `0 < α ≤ 1`.
* `Papers.arxiv_2601_09554.optimal_linearMix_dispersion_estimator`: unified statement
  covering all branches of the dispersion-optimal linear estimator.
* `Papers.arxiv_2601_09554.linearMixOptCoeffGtOne_ne_condExpCoeff`,
  `Papers.arxiv_2601_09554.linearMixOptCoeffGtOne_additive_ne_condExpCoeff`, and
  `Papers.arxiv_2601_09554.linearMixOptCoeffGtOne_two_eq`: strict discrepancy with
  `linearMixCondExpCoeff` for `1 < α < 2` (including the additive-noise special case) and equality
  at `α = 2`.
* `Papers.arxiv_2601_09554.linearMixDispersion_intendedDomain_witness`: non-degenerate
  intended-domain witness on `ℝ × ℝ` covering `α = 3 / 2`, `α = 1 / 2`, and `α = 1`.

## Source correspondence

* Theorem `\label{thm:optimal_a_unified}` ->
  `Papers.arxiv_2601_09554.isMinOn_linearMixErrorDispersion_of_le_one_of_gt`,
  `Papers.arxiv_2601_09554.isMinOn_linearMixErrorDispersion_of_le_one_of_lt`,
  `Papers.arxiv_2601_09554.isMinOn_linearMixErrorDispersion_fst_of_le_one_of_eq`,
  `Papers.arxiv_2601_09554.isMinOn_linearMixErrorDispersion_snd_of_le_one_of_eq`,
  `Papers.arxiv_2601_09554.isMinOn_linearMixErrorDispersion_iff_of_lt_one_of_eq`,
  `Papers.arxiv_2601_09554.isMinOn_linearMixErrorDispersion_one_iff_of_eq`,
  `Papers.arxiv_2601_09554.exists_interior_min_linearMixErrorDispersion_one_of_eq`,
  `Papers.arxiv_2601_09554.optimal_linearMix_dispersion_estimator`
* Comparison with conditional expectation (`\eqref{eq:condexpct}` vs.
  `\label{thm:optimal_a_unified}`) ->
  `Papers.arxiv_2601_09554.linearMixOptCoeffGtOne_ne_condExpCoeff`,
  `Papers.arxiv_2601_09554.linearMixOptCoeffGtOne_additive_ne_condExpCoeff`,
  `Papers.arxiv_2601_09554.linearMixOptCoeffGtOne_two_eq`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped NNReal Topology

namespace Papers.arxiv_2601_09554

section RegimeLeOne

private theorem rpow_add_le_add_rpow {α u v : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ α ≤ u ^ α + v ^ α := by
  rcases hu.eq_or_lt with rfl | hu'
  · simp [Real.zero_rpow hα0.ne']
  rcases hv.eq_or_lt with rfl | hv'
  · simp [Real.zero_rpow hα0.ne']
  have huv : 0 < u + v := add_pos hu' hv'
  have ht₁ : u / (u + v) ≤ (u / (u + v)) ^ α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (div_pos hu' huv)
        (div_le_one_of_le₀ (by linarith) huv.le) hα1
  have ht₂ : v / (u + v) ≤ (v / (u + v)) ^ α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (div_pos hv' huv)
        (div_le_one_of_le₀ (by linarith) huv.le) hα1
  have hsum : 1 ≤ (u ^ α + v ^ α) / (u + v) ^ α := by
    calc (1 : ℝ)
        = u / (u + v) + v / (u + v) := by rw [← add_div, div_self huv.ne']
      _ ≤ (u / (u + v)) ^ α + (v / (u + v)) ^ α := add_le_add ht₁ ht₂
      _ = (u ^ α + v ^ α) / (u + v) ^ α := by
          rw [Real.div_rpow hu'.le huv.le, Real.div_rpow hv'.le huv.le, add_div]
  simpa only [one_mul] using (le_div_iff₀ (Real.rpow_pos_of_pos huv α)).mp hsum

private theorem rpow_add_lt_add_rpow {α u v : ℝ} (hα1 : α < 1)
    (hu : 0 < u) (hv : 0 < v) :
    (u + v) ^ α < u ^ α + v ^ α := by
  have huv : 0 < u + v := add_pos hu hv
  have ht₁ : u / (u + v) < (u / (u + v)) ^ α := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt (div_pos hu huv)
        ((div_lt_one huv).mpr (by linarith)) hα1
  have ht₂ : v / (u + v) < (v / (u + v)) ^ α := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt (div_pos hv huv)
        ((div_lt_one huv).mpr (by linarith)) hα1
  have hsum : 1 < (u ^ α + v ^ α) / (u + v) ^ α := by
    calc (1 : ℝ)
        = u / (u + v) + v / (u + v) := by rw [← add_div, div_self huv.ne']
      _ < (u / (u + v)) ^ α + (v / (u + v)) ^ α := add_lt_add ht₁ ht₂
      _ = (u ^ α + v ^ α) / (u + v) ^ α := by
          rw [Real.div_rpow hu.le huv.le, Real.div_rpow hv.le huv.le, add_div]
  simpa only [one_mul] using (lt_div_iff₀ (Real.rpow_pos_of_pos huv α)).mp hsum

private theorem abs_sub_rpow_le_add {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (k₁ k₂ a : ℝ) :
    |k₁ - k₂| ^ α ≤ |a - k₁| ^ α + |a - k₂| ^ α := by
  have htri : |k₁ - k₂| ≤ |a - k₁| + |a - k₂| := by
    calc |k₁ - k₂| = |(a - k₂) - (a - k₁)| := by ring_nf
      _ ≤ |a - k₂| + |a - k₁| := abs_sub _ _
      _ = |a - k₁| + |a - k₂| := add_comm _ _
  exact (Real.rpow_le_rpow (abs_nonneg _) htri hα0.le).trans
    (rpow_add_le_add_rpow hα0 hα1 (abs_nonneg _) (abs_nonneg _))

private theorem linearMixErrorObj_eq_mul_abs_sub {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) (γ₁ γ₂ : ℝ≥0) (a : ℝ) :
    linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a =
      |a₂₁ * (γ₁ : ℝ)| ^ α * |a - a₁₁ / a₂₁| ^ α +
        |a₂₂ * (γ₂ : ℝ)| ^ α * |a - a₁₂ / a₂₂| ^ α := by
  rw [linearMixErrorObj_eq_factored ha₂₁ ha₂₂]
  simp only [abs_mul, NNReal.abs_eq, Real.mul_rpow (abs_nonneg _) (NNReal.coe_nonneg _)]
  ring

private theorem linearMixErrorObj_apply_fst_div {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hα0 : 0 < α)
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) (γ₁ γ₂ : ℝ≥0) :
    linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ (a₁₁ / a₂₁) =
      |a₂₂ * (γ₂ : ℝ)| ^ α * |a₁₁ / a₂₁ - a₁₂ / a₂₂| ^ α := by
  rw [linearMixErrorObj_eq_mul_abs_sub ha₂₁ ha₂₂]
  simp [Real.zero_rpow hα0.ne']

private theorem linearMixErrorObj_apply_snd_div {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hα0 : 0 < α)
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) (γ₁ γ₂ : ℝ≥0) :
    linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ (a₁₂ / a₂₂) =
      |a₂₁ * (γ₁ : ℝ)| ^ α * |a₁₁ / a₂₁ - a₁₂ / a₂₂| ^ α := by
  rw [linearMixErrorObj_eq_mul_abs_sub ha₂₁ ha₂₂]
  have habs : |a₁₂ / a₂₂ - a₁₁ / a₂₁| = |a₁₁ / a₂₁ - a₁₂ / a₂₂| := abs_sub_comm _ _
  simp [Real.zero_rpow hα0.ne', habs]

/-- For `0 < α ≤ 1` and `|a₂₂ * γ₂| < |a₂₁ * γ₁|`, `a₁₁ / a₂₁` globally minimizes
`linearMixErrorObj` over `ℝ`. -/
theorem isMinOn_linearMixErrorObj_of_le_one_of_gt {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0}
    (hgt : |a₂₂ * (γ₂ : ℝ)| < |a₂₁ * (γ₁ : ℝ)|) :
    IsMinOn (linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) univ (a₁₁ / a₂₁) := by
  intro a _
  change linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ (a₁₁ / a₂₁) ≤
    linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a
  rw [linearMixErrorObj_apply_fst_div hα0 ha₂₁ ha₂₂,
    linearMixErrorObj_eq_mul_abs_sub ha₂₁ ha₂₂]
  have hw : |a₂₂ * (γ₂ : ℝ)| ^ α ≤ |a₂₁ * (γ₁ : ℝ)| ^ α :=
    Real.rpow_le_rpow (abs_nonneg _) hgt.le hα0.le
  have htri := mul_le_mul_of_nonneg_left
    (abs_sub_rpow_le_add hα0 hα1 (a₁₁ / a₂₁) (a₁₂ / a₂₂) a)
    (by positivity : 0 ≤ |a₂₂ * (γ₂ : ℝ)| ^ α)
  have hdom := mul_le_mul_of_nonneg_right hw
    (by positivity : 0 ≤ |a - a₁₁ / a₂₁| ^ α)
  linarith

/-- For `0 < α ≤ 1` and `|a₂₂ * γ₂| < |a₂₁ * γ₁|`, `a₁₁ / a₂₁` globally minimizes
`linearMixErrorDispersion` over `ℝ`. -/
theorem isMinOn_linearMixErrorDispersion_of_le_one_of_gt {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0}
    (hgt : |a₂₂ * (γ₂ : ℝ)| < |a₂₁ * (γ₁ : ℝ)|) :
    IsMinOn (linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) univ (a₁₁ / a₂₁) :=
  (isMinOn_linearMixErrorDispersion_iff hα0 a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ univ _).mpr
    (isMinOn_linearMixErrorObj_of_le_one_of_gt hα0 hα1 ha₂₁ ha₂₂ hgt)

/-- Strict uniqueness of the dispersion minimizer `a₁₁ / a₂₁` when `0 < α ≤ 1` and
`|a₂₂ * γ₂| < |a₂₁ * γ₁|`. -/
theorem linearMixErrorDispersion_gt_of_ne_of_le_one_of_gt {α a₁₁ a₁₂ a₂₁ a₂₂ a : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0}
    (hgt : |a₂₂ * (γ₂ : ℝ)| < |a₂₁ * (γ₁ : ℝ)|) (ha : a ≠ a₁₁ / a₂₁) :
    linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ (a₁₁ / a₂₁) <
      linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a := by
  rw [linearMixErrorDispersion_lt_iff hα0,
    linearMixErrorObj_apply_fst_div hα0 ha₂₁ ha₂₂,
    linearMixErrorObj_eq_mul_abs_sub ha₂₁ ha₂₂]
  have hw : |a₂₂ * (γ₂ : ℝ)| ^ α < |a₂₁ * (γ₁ : ℝ)| ^ α :=
    Real.rpow_lt_rpow (abs_nonneg _) hgt hα0
  have htri := mul_le_mul_of_nonneg_left
    (abs_sub_rpow_le_add hα0 hα1 (a₁₁ / a₂₁) (a₁₂ / a₂₂) a)
    (by positivity : 0 ≤ |a₂₂ * (γ₂ : ℝ)| ^ α)
  have hpos : 0 < |a - a₁₁ / a₂₁| ^ α :=
    Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr ha)) α
  have hdom := mul_lt_mul_of_pos_right hw hpos
  linarith

/-- For `0 < α ≤ 1` and `|a₂₁ * γ₁| < |a₂₂ * γ₂|`, `a₁₂ / a₂₂` globally minimizes
`linearMixErrorObj` over `ℝ`. -/
theorem isMinOn_linearMixErrorObj_of_le_one_of_lt {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0}
    (hlt : |a₂₁ * (γ₁ : ℝ)| < |a₂₂ * (γ₂ : ℝ)|) :
    IsMinOn (linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) univ (a₁₂ / a₂₂) := by
  intro a _
  change linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ (a₁₂ / a₂₂) ≤
    linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a
  rw [linearMixErrorObj_apply_snd_div hα0 ha₂₁ ha₂₂,
    linearMixErrorObj_eq_mul_abs_sub ha₂₁ ha₂₂]
  have hw : |a₂₁ * (γ₁ : ℝ)| ^ α ≤ |a₂₂ * (γ₂ : ℝ)| ^ α :=
    Real.rpow_le_rpow (abs_nonneg _) hlt.le hα0.le
  have htri := mul_le_mul_of_nonneg_left
    (abs_sub_rpow_le_add hα0 hα1 (a₁₁ / a₂₁) (a₁₂ / a₂₂) a)
    (by positivity : 0 ≤ |a₂₁ * (γ₁ : ℝ)| ^ α)
  have hdom := mul_le_mul_of_nonneg_right hw
    (by positivity : 0 ≤ |a - a₁₂ / a₂₂| ^ α)
  linarith

/-- For `0 < α ≤ 1` and `|a₂₁ * γ₁| < |a₂₂ * γ₂|`, `a₁₂ / a₂₂` globally minimizes
`linearMixErrorDispersion` over `ℝ`. -/
theorem isMinOn_linearMixErrorDispersion_of_le_one_of_lt {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0}
    (hlt : |a₂₁ * (γ₁ : ℝ)| < |a₂₂ * (γ₂ : ℝ)|) :
    IsMinOn (linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) univ (a₁₂ / a₂₂) :=
  (isMinOn_linearMixErrorDispersion_iff hα0 a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ univ _).mpr
    (isMinOn_linearMixErrorObj_of_le_one_of_lt hα0 hα1 ha₂₁ ha₂₂ hlt)

/-- Strict uniqueness of the dispersion minimizer `a₁₂ / a₂₂` when `0 < α ≤ 1` and
`|a₂₁ * γ₁| < |a₂₂ * γ₂|`. -/
theorem linearMixErrorDispersion_gt_of_ne_of_le_one_of_lt {α a₁₁ a₁₂ a₂₁ a₂₂ a : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0}
    (hlt : |a₂₁ * (γ₁ : ℝ)| < |a₂₂ * (γ₂ : ℝ)|) (ha : a ≠ a₁₂ / a₂₂) :
    linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ (a₁₂ / a₂₂) <
      linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a := by
  rw [linearMixErrorDispersion_lt_iff hα0,
    linearMixErrorObj_apply_snd_div hα0 ha₂₁ ha₂₂,
    linearMixErrorObj_eq_mul_abs_sub ha₂₁ ha₂₂]
  have hw : |a₂₁ * (γ₁ : ℝ)| ^ α < |a₂₂ * (γ₂ : ℝ)| ^ α :=
    Real.rpow_lt_rpow (abs_nonneg _) hlt hα0
  have htri := mul_le_mul_of_nonneg_left
    (abs_sub_rpow_le_add hα0 hα1 (a₁₁ / a₂₁) (a₁₂ / a₂₂) a)
    (by positivity : 0 ≤ |a₂₁ * (γ₁ : ℝ)| ^ α)
  have hpos : 0 < |a - a₁₂ / a₂₂| ^ α :=
    Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr ha)) α
  have hdom := mul_lt_mul_of_pos_right hw hpos
  linarith

/-- In the tie case `|a₂₁ * γ₁| = |a₂₂ * γ₂|` with `0 < α ≤ 1`, the first endpoint `a₁₁ / a₂₁`
globally minimizes `linearMixErrorDispersion` over `ℝ`. -/
theorem isMinOn_linearMixErrorDispersion_fst_of_le_one_of_eq {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0}
    (heq : |a₂₁ * (γ₁ : ℝ)| = |a₂₂ * (γ₂ : ℝ)|) :
    IsMinOn (linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) univ (a₁₁ / a₂₁) := by
  rw [isMinOn_linearMixErrorDispersion_iff hα0]
  intro a _
  change linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ (a₁₁ / a₂₁) ≤
    linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a
  rw [linearMixErrorObj_apply_fst_div hα0 ha₂₁ ha₂₂,
    linearMixErrorObj_eq_mul_abs_sub ha₂₁ ha₂₂, heq]
  have htri := mul_le_mul_of_nonneg_left
    (abs_sub_rpow_le_add hα0 hα1 (a₁₁ / a₂₁) (a₁₂ / a₂₂) a)
    (by positivity : 0 ≤ |a₂₂ * (γ₂ : ℝ)| ^ α)
  linarith

/-- In the tie case `|a₂₁ * γ₁| = |a₂₂ * γ₂|` with `0 < α ≤ 1`, the second endpoint `a₁₂ / a₂₂`
globally minimizes `linearMixErrorDispersion` over `ℝ`. -/
theorem isMinOn_linearMixErrorDispersion_snd_of_le_one_of_eq {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0}
    (heq : |a₂₁ * (γ₁ : ℝ)| = |a₂₂ * (γ₂ : ℝ)|) :
    IsMinOn (linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) univ (a₁₂ / a₂₂) := by
  rw [isMinOn_linearMixErrorDispersion_iff hα0]
  intro a _
  change linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ (a₁₂ / a₂₂) ≤
    linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a
  rw [linearMixErrorObj_apply_snd_div hα0 ha₂₁ ha₂₂,
    linearMixErrorObj_eq_mul_abs_sub ha₂₁ ha₂₂, ← heq]
  have htri := mul_le_mul_of_nonneg_left
    (abs_sub_rpow_le_add hα0 hα1 (a₁₁ / a₂₁) (a₁₂ / a₂₂) a)
    (by positivity : 0 ≤ |a₂₁ * (γ₁ : ℝ)| ^ α)
  linarith

/-- Exact characterization of the global minimizers in the tie case `|a₂₁ * γ₁| = |a₂₂ * γ₂|`
for `0 < α < 1`: a coefficient `a` minimizes `linearMixErrorDispersion` if and only if
`a = a₁₁ / a₂₁ ∨ a = a₁₂ / a₂₂`. -/
theorem isMinOn_linearMixErrorDispersion_iff_of_lt_one_of_eq {α a₁₁ a₁₂ a₂₁ a₂₂ a : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0}
    (hγ₁ : 0 < γ₁) (heq : |a₂₁ * (γ₁ : ℝ)| = |a₂₂ * (γ₂ : ℝ)|) :
    IsMinOn (linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) univ a ↔
      a = a₁₁ / a₂₁ ∨ a = a₁₂ / a₂₂ := by
  constructor
  · intro hmin
    by_contra! hne
    have hmin_obj := (isMinOn_linearMixErrorDispersion_iff hα0 a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ univ a).mp
      hmin
    have hle : linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a ≤
        linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ (a₁₁ / a₂₁) :=
      hmin_obj (mem_univ _)
    rw [linearMixErrorObj_apply_fst_div hα0 ha₂₁ ha₂₂,
      linearMixErrorObj_eq_mul_abs_sub ha₂₁ ha₂₂, ← heq] at hle
    have hw₁_pos : 0 < |a₂₁ * (γ₁ : ℝ)| ^ α := by
      rw [abs_mul, NNReal.abs_eq]
      exact Real.rpow_pos_of_pos (mul_pos (abs_pos.mpr ha₂₁) (NNReal.coe_pos.mpr hγ₁)) α
    have htri : |a₁₁ / a₂₁ - a₁₂ / a₂₂| ≤ |a - a₁₁ / a₂₁| + |a - a₁₂ / a₂₂| := by
      calc |a₁₁ / a₂₁ - a₁₂ / a₂₂|
          = |(a - a₁₂ / a₂₂) - (a - a₁₁ / a₂₁)| := by ring_nf
        _ ≤ |a - a₁₂ / a₂₂| + |a - a₁₁ / a₂₁| := abs_sub _ _
        _ = |a - a₁₁ / a₂₁| + |a - a₁₂ / a₂₂| := add_comm _ _
    have hlt_pow : |a₁₁ / a₂₁ - a₁₂ / a₂₂| ^ α <
        |a - a₁₁ / a₂₁| ^ α + |a - a₁₂ / a₂₂| ^ α :=
      (Real.rpow_le_rpow (abs_nonneg _) htri hα0.le).trans_lt
        (rpow_add_lt_add_rpow hα1
          (abs_pos.mpr (sub_ne_zero.mpr hne.1))
          (abs_pos.mpr (sub_ne_zero.mpr hne.2)))
    have hmul_lt := mul_lt_mul_of_pos_left hlt_pow hw₁_pos
    linarith
  · rintro (rfl | rfl)
    · exact isMinOn_linearMixErrorDispersion_fst_of_le_one_of_eq hα0 hα1.le ha₂₁ ha₂₂ heq
    · exact isMinOn_linearMixErrorDispersion_snd_of_le_one_of_eq hα0 hα1.le ha₂₁ ha₂₂ heq

private theorem abs_sub_add_abs_sub_eq_iff (k₁ k₂ a : ℝ) :
    |a - k₁| + |a - k₂| = |k₁ - k₂| ↔ a ∈ uIcc k₁ k₂ := by
  rw [mem_uIcc]
  constructor
  · intro h
    rcases le_total k₁ a with h1 | h1 <;> rcases le_total a k₂ with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · have ha₁ : |a - k₁| = a - k₁ := abs_of_nonneg (sub_nonneg.mpr h1)
      have ha₂ : |a - k₂| = a - k₂ := abs_of_nonneg (sub_nonneg.mpr h2)
      rcases le_total k₁ k₂ with hk | hk
      · have hk' : |k₁ - k₂| = k₂ - k₁ := by rw [abs_of_nonpos (sub_nonpos.mpr hk)]; ring
        exact Or.inl ⟨h1, by linarith⟩
      · have hk' : |k₁ - k₂| = k₁ - k₂ := abs_of_nonneg (sub_nonneg.mpr hk)
        exact Or.inr ⟨h2, by linarith⟩
    · have ha₁ : |a - k₁| = k₁ - a := by rw [abs_of_nonpos (sub_nonpos.mpr h1)]; ring
      have ha₂ : |a - k₂| = k₂ - a := by rw [abs_of_nonpos (sub_nonpos.mpr h2)]; ring
      rcases le_total k₁ k₂ with hk | hk
      · have hk' : |k₁ - k₂| = k₂ - k₁ := by rw [abs_of_nonpos (sub_nonpos.mpr hk)]; ring
        exact Or.inl ⟨by linarith, h2⟩
      · have hk' : |k₁ - k₂| = k₁ - k₂ := abs_of_nonneg (sub_nonneg.mpr hk)
        exact Or.inr ⟨by linarith, h1⟩
    · exact Or.inr ⟨h2, h1⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have ha₁ : |a - k₁| = a - k₁ := abs_of_nonneg (sub_nonneg.mpr h1)
      have ha₂ : |a - k₂| = k₂ - a := by rw [abs_of_nonpos (sub_nonpos.mpr h2)]; ring
      have hk : |k₁ - k₂| = k₂ - k₁ := by rw [abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]; ring
      linarith
    · have ha₁ : |a - k₁| = k₁ - a := by rw [abs_of_nonpos (sub_nonpos.mpr h2)]; ring
      have ha₂ : |a - k₂| = a - k₂ := abs_of_nonneg (sub_nonneg.mpr h1)
      have hk : |k₁ - k₂| = k₁ - k₂ := abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))
      linarith

/-- Exact characterization of the global minimizers in the Cauchy (`α = 1`) tie case
`|a₂₁ * γ₁| = |a₂₂ * γ₂|`: a coefficient `a` minimizes `linearMixErrorDispersion` if and only if
`a ∈ uIcc (a₁₁ / a₂₁) (a₁₂ / a₂₂)`. -/
theorem isMinOn_linearMixErrorDispersion_one_iff_of_eq {a₁₁ a₁₂ a₂₁ a₂₂ a : ℝ}
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0}
    (hγ₁ : 0 < γ₁) (heq : |a₂₁ * (γ₁ : ℝ)| = |a₂₂ * (γ₂ : ℝ)|) :
    IsMinOn (linearMixErrorDispersion 1 a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) univ a ↔
      a ∈ uIcc (a₁₁ / a₂₁) (a₁₂ / a₂₂) := by
  rw [isMinOn_linearMixErrorDispersion_iff zero_lt_one, ← abs_sub_add_abs_sub_eq_iff]
  have hfst := (isMinOn_linearMixErrorDispersion_iff zero_lt_one a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ univ _).mp
    (isMinOn_linearMixErrorDispersion_fst_of_le_one_of_eq zero_lt_one le_rfl ha₂₁ ha₂₂ heq)
  have hw₁_pos : 0 < |a₂₁ * (γ₁ : ℝ)| := by
    rw [abs_mul, NNReal.abs_eq]
    exact mul_pos (abs_pos.mpr ha₂₁) (NNReal.coe_pos.mpr hγ₁)
  have hobj (x : ℝ) : linearMixErrorObj 1 a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x =
      |a₂₁ * (γ₁ : ℝ)| * (|x - a₁₁ / a₂₁| + |x - a₁₂ / a₂₂|) := by
    rw [linearMixErrorObj_eq_mul_abs_sub ha₂₁ ha₂₂, ← heq]
    simp only [Real.rpow_one]
    ring
  have hobj_fst : linearMixErrorObj 1 a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ (a₁₁ / a₂₁) =
      |a₂₁ * (γ₁ : ℝ)| * |a₁₁ / a₂₁ - a₁₂ / a₂₂| := by
    rw [linearMixErrorObj_apply_fst_div zero_lt_one ha₂₁ ha₂₂, ← heq, Real.rpow_one, Real.rpow_one]
  constructor
  · intro hmin
    have h1 : linearMixErrorObj 1 a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a ≤
        linearMixErrorObj 1 a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ (a₁₁ / a₂₁) := hmin (mem_univ _)
    have h2 : linearMixErrorObj 1 a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ (a₁₁ / a₂₁) ≤
        linearMixErrorObj 1 a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a := hfst (mem_univ _)
    have heq_obj : linearMixErrorObj 1 a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a =
        linearMixErrorObj 1 a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ (a₁₁ / a₂₁) := le_antisymm h1 h2
    rw [hobj a, hobj_fst] at heq_obj
    exact mul_left_cancel₀ hw₁_pos.ne' heq_obj
  · intro hsum x hx
    have hle : linearMixErrorObj 1 a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ (a₁₁ / a₂₁) ≤
        linearMixErrorObj 1 a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x := hfst hx
    change linearMixErrorObj 1 a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a ≤
      linearMixErrorObj 1 a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x
    rwa [hobj a, hsum, ← hobj_fst]

/-- In the Cauchy (`α = 1`) tie case `|a₂₁ * γ₁| = |a₂₂ * γ₂|` with full-rank mixing matrix,
the midpoint `(a₁₁ / a₂₁ + a₁₂ / a₂₂) / 2` is strictly distinct from both endpoints
`a₁₁ / a₂₁` and `a₁₂ / a₂₂` and still achieves the global minimum of
`linearMixErrorDispersion`. -/
theorem exists_interior_min_linearMixErrorDispersion_one_of_eq {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0)
    {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (heq : |a₂₁ * (γ₁ : ℝ)| = |a₂₂ * (γ₂ : ℝ)|) :
    let a_mid : ℝ := (a₁₁ / a₂₁ + a₁₂ / a₂₂) / 2
    a_mid ≠ a₁₁ / a₂₁ ∧ a_mid ≠ a₁₂ / a₂₂ ∧
      IsMinOn (linearMixErrorDispersion 1 a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) univ a_mid := by
  intro a_mid
  have hk_ne : a₁₁ / a₂₁ ≠ a₁₂ / a₂₂ := by
    intro h
    have hsub : a₁₁ / a₂₁ - a₁₂ / a₂₂ = 0 := sub_eq_zero.mpr h
    rw [div_sub_div _ _ ha₂₁ ha₂₂, mul_comm a₂₁ a₁₂] at hsub
    exact hdet ((div_eq_zero_iff.mp hsub).resolve_right (mul_ne_zero ha₂₁ ha₂₂))
  refine ⟨by dsimp only [a_mid]; intro h; apply hk_ne; linarith,
    by dsimp only [a_mid]; intro h; apply hk_ne; linarith, ?_⟩
  refine (isMinOn_linearMixErrorDispersion_one_iff_of_eq ha₂₁ ha₂₂ hγ₁ heq).mpr ?_
  rw [mem_uIcc]
  rcases le_total (a₁₁ / a₂₁) (a₁₂ / a₂₂) with hle | hle
  · exact Or.inl ⟨by dsimp only [a_mid]; linarith, by dsimp only [a_mid]; linarith⟩
  · exact Or.inr ⟨by dsimp only [a_mid]; linarith, by dsimp only [a_mid]; linarith⟩

end RegimeLeOne

section UnifiedTheorem

/-- **Dispersion-Optimal Linear Estimator** (unified statement across all stability regimes
`0 < α ≤ 2`):
* For `1 < α`, `linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂` is a stationary point of
  `linearMixErrorObj` and the unique global minimizer of `linearMixErrorDispersion`.
* For `0 < α ≤ 1` and `|a₂₂ * γ₂| < |a₂₁ * γ₁|`, `a₁₁ / a₂₁` is the unique global minimizer.
* For `0 < α ≤ 1` and `|a₂₁ * γ₁| < |a₂₂ * γ₂|`, `a₁₂ / a₂₂` is the unique global minimizer.
* For `0 < α ≤ 1` and `|a₂₁ * γ₁| = |a₂₂ * γ₂|`, both `a₁₁ / a₂₁` and `a₁₂ / a₂₂` achieve the
  global minimum, with exact minimizer set `{a₁₁ / a₂₁, a₁₂ / a₂₂}` for `0 < α < 1` and
  `uIcc (a₁₁ / a₂₁) (a₁₂ / a₂₂)` for `α = 1`. -/
theorem optimal_linearMix_dispersion_estimator {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hα0 : 0 < α)
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0)
    {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    (1 < α →
      HasDerivAt (linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) 0
        (linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) ∧
      IsMinOn (linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) univ
        (linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) ∧
      ∀ a ≠ linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂,
        linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂
            (linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) <
          linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a) ∧
    (α ≤ 1 →
      (|a₂₂ * (γ₂ : ℝ)| < |a₂₁ * (γ₁ : ℝ)| →
        IsMinOn (linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) univ (a₁₁ / a₂₁) ∧
        ∀ a ≠ a₁₁ / a₂₁,
          linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ (a₁₁ / a₂₁) <
            linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a) ∧
      (|a₂₁ * (γ₁ : ℝ)| < |a₂₂ * (γ₂ : ℝ)| →
        IsMinOn (linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) univ (a₁₂ / a₂₂) ∧
        ∀ a ≠ a₁₂ / a₂₂,
          linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ (a₁₂ / a₂₂) <
            linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a) ∧
      (|a₂₁ * (γ₁ : ℝ)| = |a₂₂ * (γ₂ : ℝ)| →
        IsMinOn (linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) univ (a₁₁ / a₂₁) ∧
        IsMinOn (linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) univ (a₁₂ / a₂₂) ∧
        (α < 1 → ∀ a,
          IsMinOn (linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) univ a ↔
            a = a₁₁ / a₂₁ ∨ a = a₁₂ / a₂₂) ∧
        (α = 1 → ∀ a,
          IsMinOn (linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) univ a ↔
            a ∈ uIcc (a₁₁ / a₂₁) (a₁₂ / a₂₂)))) := by
  refine ⟨fun hα1 ↦ ⟨hasDerivAt_linearMixErrorObj_optCoeffGtOne hα1 ha₂₁ ha₂₂ hdet hγ₁ hγ₂,
      isMinOn_linearMixErrorDispersion_of_one_lt hα1 ha₂₁ ha₂₂ hγ₁ hγ₂,
      fun a ha ↦ linearMixErrorDispersion_gt_of_ne_of_one_lt hα1 ha₂₁ ha₂₂ hγ₁ hγ₂ ha⟩,
    fun hα1 ↦ ⟨fun hgt ↦ ⟨isMinOn_linearMixErrorDispersion_of_le_one_of_gt hα0 hα1 ha₂₁ ha₂₂ hgt,
        fun a ha ↦ linearMixErrorDispersion_gt_of_ne_of_le_one_of_gt hα0 hα1 ha₂₁ ha₂₂ hgt ha⟩,
      fun hlt ↦ ⟨isMinOn_linearMixErrorDispersion_of_le_one_of_lt hα0 hα1 ha₂₁ ha₂₂ hlt,
        fun a ha ↦ linearMixErrorDispersion_gt_of_ne_of_le_one_of_lt hα0 hα1 ha₂₁ ha₂₂ hlt ha⟩,
      fun heq ↦ ⟨isMinOn_linearMixErrorDispersion_fst_of_le_one_of_eq hα0 hα1 ha₂₁ ha₂₂ heq,
        isMinOn_linearMixErrorDispersion_snd_of_le_one_of_eq hα0 hα1 ha₂₁ ha₂₂ heq,
        fun hlt1 a ↦ isMinOn_linearMixErrorDispersion_iff_of_lt_one_of_eq
          hα0 hlt1 ha₂₁ ha₂₂ hγ₁ heq,
        fun heq1 a ↦ by
          subst α
          exact isMinOn_linearMixErrorDispersion_one_iff_of_eq ha₂₁ ha₂₂ hγ₁ heq⟩⟩⟩

end UnifiedTheorem

section ConditionalExpectationComparison

/-- For `1 < α < 2`, a full-rank linear-mix matrix with `a₂₁ ≠ 0` and `a₂₂ ≠ 0`, and asymmetric
component scales `|a₂₁ * γ₁| ≠ |a₂₂ * γ₂|`, the dispersion-optimal coefficient
`linearMixOptCoeffGtOne` is strictly different from the linear conditional expectation
coefficient `linearMixCondExpCoeff`. -/
theorem linearMixOptCoeffGtOne_ne_condExpCoeff {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0)
    (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0) {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hne_scale : |a₂₁ * (γ₁ : ℝ)| ≠ |a₂₂ * (γ₂ : ℝ)|) :
    linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ ≠
      linearMixCondExpCoeff α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ := by
  rw [linearMixOptCoeffGtOne_def, linearMixCondExpCoeff_def]
  set w₁ := |a₂₁| * (γ₁ : ℝ)
  set w₂ := |a₂₂| * (γ₂ : ℝ)
  set q := α / (α - 1)
  set k₁ := a₁₁ / a₂₁
  set k₂ := a₁₂ / a₂₂
  have hw₁ : 0 < w₁ := mul_pos (abs_pos.mpr ha₂₁) (NNReal.coe_pos.mpr hγ₁)
  have hw₂ : 0 < w₂ := mul_pos (abs_pos.mpr ha₂₂) (NNReal.coe_pos.mpr hγ₂)
  have hden₁ : 0 < w₁ ^ q + w₂ ^ q :=
    add_pos (Real.rpow_pos_of_pos hw₁ q) (Real.rpow_pos_of_pos hw₂ q)
  have hden₂ : 0 < w₁ ^ α + w₂ ^ α :=
    add_pos (Real.rpow_pos_of_pos hw₁ α) (Real.rpow_pos_of_pos hw₂ α)
  have hk_ne : k₁ - k₂ ≠ 0 := by
    change a₁₁ / a₂₁ - a₁₂ / a₂₂ ≠ 0
    rw [div_sub_div _ _ ha₂₁ ha₂₂, mul_comm a₂₁ a₁₂]
    exact div_ne_zero hdet (mul_ne_zero ha₂₁ ha₂₂)
  have hw_ne : w₁ ≠ w₂ := by
    simpa only [w₁, w₂, abs_mul, NNReal.abs_eq] using hne_scale
  have hq_gt : 0 < q - α := by
    have : q - α = α * (2 - α) / (α - 1) := by
      change α / (α - 1) - α = _
      rw [div_sub' (sub_ne_zero.mpr hα1.ne')]
      ring
    rw [this]
    exact div_pos (mul_pos (zero_lt_one.trans hα1) (sub_pos.mpr hα2)) (sub_pos.mpr hα1)
  have hpow_ne : w₁ ^ q * w₂ ^ α - w₁ ^ α * w₂ ^ q ≠ 0 := by
    have hfactor : w₁ ^ q * w₂ ^ α - w₁ ^ α * w₂ ^ q =
        w₁ ^ α * w₂ ^ α * (w₁ ^ (q - α) - w₂ ^ (q - α)) := by
      have h1 : w₁ ^ α * w₁ ^ (q - α) = w₁ ^ q := by
        rw [← Real.rpow_add hw₁, add_sub_cancel]
      have h2 : w₂ ^ α * w₂ ^ (q - α) = w₂ ^ q := by
        rw [← Real.rpow_add hw₂, add_sub_cancel]
      linear_combination -w₂ ^ α * h1 + w₁ ^ α * h2
    rw [hfactor]
    refine mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hw₁ α).ne'
      (Real.rpow_pos_of_pos hw₂ α).ne') (sub_ne_zero.mpr ?_)
    rcases lt_or_gt_of_ne hw_ne with hlt | hgt
    · exact (Real.rpow_lt_rpow hw₁.le hlt hq_gt).ne
    · exact (Real.rpow_lt_rpow hw₂.le hgt hq_gt).ne'
  intro heq
  have hdiff : (w₁ ^ q * k₁ + w₂ ^ q * k₂) / (w₁ ^ q + w₂ ^ q) -
      (w₁ ^ α * k₁ + w₂ ^ α * k₂) / (w₁ ^ α + w₂ ^ α) =
      (w₁ ^ q * w₂ ^ α - w₁ ^ α * w₂ ^ q) * (k₁ - k₂) /
        ((w₁ ^ q + w₂ ^ q) * (w₁ ^ α + w₂ ^ α)) := by
    field_simp [hden₁.ne', hden₂.ne']
    ring
  have hzero : (w₁ ^ q * k₁ + w₂ ^ q * k₂) / (w₁ ^ q + w₂ ^ q) -
      (w₁ ^ α * k₁ + w₂ ^ α * k₂) / (w₁ ^ α + w₂ ^ α) = 0 := sub_eq_zero.mpr heq
  rw [hdiff] at hzero
  exact div_ne_zero (mul_ne_zero hpow_ne hk_ne) (mul_ne_zero hden₁.ne' hden₂.ne') hzero

/-- In the additive-noise special case `a₁₁ = 1, a₁₂ = 0` with `1 < α < 2`, `a₂₁ ≠ 0`,
`a₂₂ ≠ 0`, `0 < γ₁`, `0 < γ₂`, and `|a₂₁ * γ₁| ≠ |a₂₂ * γ₂|`, the dispersion-optimal
coefficient strictly differs from the linear conditional expectation coefficient. -/
theorem linearMixOptCoeffGtOne_additive_ne_condExpCoeff {α a₂₁ a₂₂ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0)
    {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hne_scale : |a₂₁ * (γ₁ : ℝ)| ≠ |a₂₂ * (γ₂ : ℝ)|) :
    linearMixOptCoeffGtOne α 1 0 a₂₁ a₂₂ γ₁ γ₂ ≠
      linearMixCondExpCoeff α 1 0 a₂₁ a₂₂ γ₁ γ₂ :=
  linearMixOptCoeffGtOne_ne_condExpCoeff hα1 hα2 ha₂₁ ha₂₂ (by simpa using ha₂₂)
    hγ₁ hγ₂ hne_scale

/-- At the Gaussian boundary `α = 2`, the dispersion-optimal coefficient coincides with the
linear conditional expectation coefficient `linearMixCondExpCoeff`. -/
theorem linearMixOptCoeffGtOne_two_eq (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) :
    linearMixOptCoeffGtOne 2 a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ =
      linearMixCondExpCoeff 2 a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ := by
  rw [linearMixOptCoeffGtOne_def, linearMixCondExpCoeff_def]
  norm_num

end ConditionalExpectationComparison

section IntendedDomainWitness

/-- Concrete non-degenerate intended-domain witness on `Ω = ℝ × ℝ` with full-rank mixing matrix
`a₁₁ = 1, a₁₂ = 1, a₂₁ = 1, a₂₂ = -1` covering all three stability regimes:
* `α = 3 / 2` (`1 < α < 2`): product of `S(3/2, 0, 1, 0)` and `S(3/2, 0, 2, 0)`, unique
  dispersion-optimal coefficient `-7 / 9`, and strict discrepancy with `linearMixCondExpCoeff`.
* `α = 1 / 2` (`0 < α < 1`): product of `S(1/2, 0, 1, 0)` and `S(1/2, 0, 2, 0)` with unique
  minimizer `-1`, plus the symmetric tie case `(γ₁, γ₂) = (1, 1)` with exact minimizer set
  `{1, -1}`.
* `α = 1` (Cauchy): product of `S(1, 0, 2, 0)` and `S(1, 0, 1, 0)` with unique minimizer `1`,
  plus the symmetric tie case `(γ₁, γ₂) = (1, 1)` with exact minimizer set `uIcc 1 (-1)`. -/
theorem linearMixDispersion_intendedDomain_witness :
    let P_gt : Measure (ℝ × ℝ) :=
      (stableMeasure (3 / 2) 0 1 0).prod (stableMeasure (3 / 2) 0 2 0)
    let P_lt : Measure (ℝ × ℝ) :=
      (stableMeasure (1 / 2) 0 1 0).prod (stableMeasure (1 / 2) 0 2 0)
    let P_one : Measure (ℝ × ℝ) :=
      (stableMeasure 1 0 2 0).prod (stableMeasure 1 0 1 0)
    let Z₁ : ℝ × ℝ → ℝ := Prod.fst
    let Z₂ : ℝ × ℝ → ℝ := Prod.snd
    (IsProbabilityMeasure P_gt ∧
      HasLaw Z₁ (stableMeasure (3 / 2) 0 1 0) P_gt ∧
      HasLaw Z₂ (stableMeasure (3 / 2) 0 2 0) P_gt ∧
      IndepFun Z₁ Z₂ P_gt ∧
      (∀ a : ℝ, HasLaw (linearMixEstError 1 1 1 (-1) a Z₁ Z₂)
        (stableMeasure (3 / 2) 0 (linearMixErrorDispersion (3 / 2) 1 1 1 (-1) 1 2 a) 0) P_gt) ∧
      linearMixOptCoeffGtOne (3 / 2) 1 1 1 (-1) 1 2 = -7 / 9 ∧
      IsMinOn (linearMixErrorDispersion (3 / 2) 1 1 1 (-1) 1 2) univ (-7 / 9) ∧
      (∀ a ≠ -7 / 9,
        linearMixErrorDispersion (3 / 2) 1 1 1 (-1) 1 2 (-7 / 9) <
          linearMixErrorDispersion (3 / 2) 1 1 1 (-1) 1 2 a) ∧
      linearMixOptCoeffGtOne (3 / 2) 1 1 1 (-1) 1 2 ≠
        linearMixCondExpCoeff (3 / 2) 1 1 1 (-1) 1 2) ∧
    (IsProbabilityMeasure P_lt ∧
      (∀ a : ℝ, HasLaw (linearMixEstError 1 1 1 (-1) a Z₁ Z₂)
        (stableMeasure (1 / 2) 0 (linearMixErrorDispersion (1 / 2) 1 1 1 (-1) 1 2 a) 0) P_lt) ∧
      IsMinOn (linearMixErrorDispersion (1 / 2) 1 1 1 (-1) 1 2) univ (-1) ∧
      (∀ a ≠ -1,
        linearMixErrorDispersion (1 / 2) 1 1 1 (-1) 1 2 (-1) <
          linearMixErrorDispersion (1 / 2) 1 1 1 (-1) 1 2 a) ∧
      (∀ a : ℝ, IsMinOn (linearMixErrorDispersion (1 / 2) 1 1 1 (-1) 1 1) univ a ↔
        a = 1 ∨ a = -1)) ∧
    (IsProbabilityMeasure P_one ∧
      (∀ a : ℝ, HasLaw (linearMixEstError 1 1 1 (-1) a Z₁ Z₂)
        (stableMeasure 1 0 (linearMixErrorDispersion 1 1 1 1 (-1) 2 1 a) 0) P_one) ∧
      IsMinOn (linearMixErrorDispersion 1 1 1 1 (-1) 2 1) univ 1 ∧
      (∀ a ≠ 1,
        linearMixErrorDispersion 1 1 1 1 (-1) 2 1 1 <
          linearMixErrorDispersion 1 1 1 1 (-1) 2 1 a) ∧
      (∀ a : ℝ, IsMinOn (linearMixErrorDispersion 1 1 1 1 (-1) 1 1) univ a ↔
        a ∈ uIcc (1 : ℝ) (-1))) := by
  dsimp only
  have hβ : |(0 : ℝ)| ≤ 1 := by norm_num
  have ha₂₁ : (1 : ℝ) ≠ 0 := by norm_num
  have ha₂₂ : (-1 : ℝ) ≠ 0 := by norm_num
  have hdet : (1 : ℝ) * (-1) - 1 * 1 ≠ 0 := by norm_num
  have hγ₁ : (0 : ℝ≥0) < 1 := by norm_num
  have hγ₂ : (0 : ℝ≥0) < 2 := by norm_num
  have hα_gt : (3 / 2 : ℝ) ∈ Ioc 0 2 := ⟨by norm_num, by norm_num⟩
  have hα_lt : (1 / 2 : ℝ) ∈ Ioc 0 2 := ⟨by norm_num, by norm_num⟩
  have hα_one : (1 : ℝ) ∈ Ioc 0 2 := ⟨by norm_num, by norm_num⟩
  let _ : IsProbabilityMeasure (stableMeasure (3 / 2) 0 1 0) :=
    isProbabilityMeasure_stableMeasure hα_gt hβ 1 0
  let _ : IsProbabilityMeasure (stableMeasure (3 / 2) 0 2 0) :=
    isProbabilityMeasure_stableMeasure hα_gt hβ 2 0
  let _ : IsProbabilityMeasure (stableMeasure (1 / 2) 0 1 0) :=
    isProbabilityMeasure_stableMeasure hα_lt hβ 1 0
  let _ : IsProbabilityMeasure (stableMeasure (1 / 2) 0 2 0) :=
    isProbabilityMeasure_stableMeasure hα_lt hβ 2 0
  let _ : IsProbabilityMeasure (stableMeasure 1 0 2 0) :=
    isProbabilityMeasure_stableMeasure hα_one hβ 2 0
  let _ : IsProbabilityMeasure (stableMeasure 1 0 1 0) :=
    isProbabilityMeasure_stableMeasure hα_one hβ 1 0
  let P_gt : Measure (ℝ × ℝ) :=
    (stableMeasure (3 / 2) 0 1 0).prod (stableMeasure (3 / 2) 0 2 0)
  let P_lt : Measure (ℝ × ℝ) :=
    (stableMeasure (1 / 2) 0 1 0).prod (stableMeasure (1 / 2) 0 2 0)
  let P_one : Measure (ℝ × ℝ) :=
    (stableMeasure 1 0 2 0).prod (stableMeasure 1 0 1 0)
  have hZ₁_gt : HasLaw Prod.fst (stableMeasure (3 / 2) 0 1 0) P_gt :=
    MeasureTheory.measurePreserving_fst.hasLaw
  have hZ₂_gt : HasLaw Prod.snd (stableMeasure (3 / 2) 0 2 0) P_gt :=
    MeasureTheory.measurePreserving_snd.hasLaw
  have hind_gt : IndepFun Prod.fst Prod.snd P_gt :=
    (indepFun_iff_hasLaw_prodMk_prod hZ₁_gt hZ₂_gt).mpr HasLaw.id
  have hZ₁_lt : HasLaw Prod.fst (stableMeasure (1 / 2) 0 1 0) P_lt :=
    MeasureTheory.measurePreserving_fst.hasLaw
  have hZ₂_lt : HasLaw Prod.snd (stableMeasure (1 / 2) 0 2 0) P_lt :=
    MeasureTheory.measurePreserving_snd.hasLaw
  have hind_lt : IndepFun Prod.fst Prod.snd P_lt :=
    (indepFun_iff_hasLaw_prodMk_prod hZ₁_lt hZ₂_lt).mpr HasLaw.id
  have hZ₁_one : HasLaw Prod.fst (stableMeasure 1 0 2 0) P_one :=
    MeasureTheory.measurePreserving_fst.hasLaw
  have hZ₂_one : HasLaw Prod.snd (stableMeasure 1 0 1 0) P_one :=
    MeasureTheory.measurePreserving_snd.hasLaw
  have hind_one : IndepFun Prod.fst Prod.snd P_one :=
    (indepFun_iff_hasLaw_prodMk_prod hZ₁_one hZ₂_one).mpr HasLaw.id
  have hopt_val : linearMixOptCoeffGtOne (3 / 2) 1 1 1 (-1) 1 2 = -7 / 9 := by
    rw [linearMixOptCoeffGtOne_def]
    norm_num
  have hα1 : (1 : ℝ) < 3 / 2 := by norm_num
  have hα2 : (3 / 2 : ℝ) < 2 := by norm_num
  have hscale_ne : |(1 : ℝ) * ((1 : ℝ≥0) : ℝ)| ≠ |(-1 : ℝ) * ((2 : ℝ≥0) : ℝ)| := by norm_num
  have hscale_lt : |(1 : ℝ) * ((1 : ℝ≥0) : ℝ)| < |(-1 : ℝ) * ((2 : ℝ≥0) : ℝ)| := by norm_num
  have hscale_gt : |(-1 : ℝ) * ((1 : ℝ≥0) : ℝ)| < |(1 : ℝ) * ((2 : ℝ≥0) : ℝ)| := by norm_num
  have hscale_eq : |(1 : ℝ) * ((1 : ℝ≥0) : ℝ)| = |(-1 : ℝ) * ((1 : ℝ≥0) : ℝ)| := by norm_num
  refine ⟨⟨inferInstance, hZ₁_gt, hZ₂_gt, hind_gt,
      fun a ↦ hasLaw_linearMixEstError hα_gt hZ₁_gt hZ₂_gt hind_gt 1 1 1 (-1) a,
      hopt_val, ?_, ?_,
      linearMixOptCoeffGtOne_ne_condExpCoeff hα1 hα2 ha₂₁ ha₂₂ hdet hγ₁ hγ₂ hscale_ne⟩,
    ⟨inferInstance,
      fun a ↦ hasLaw_linearMixEstError hα_lt hZ₁_lt hZ₂_lt hind_lt 1 1 1 (-1) a,
      ?_, ?_, ?_⟩,
    ⟨inferInstance,
      fun a ↦ hasLaw_linearMixEstError hα_one hZ₁_one hZ₂_one hind_one 1 1 1 (-1) a,
      ?_, ?_, ?_⟩⟩
  · rw [← hopt_val]
    exact isMinOn_linearMixErrorDispersion_of_one_lt hα1 ha₂₁ ha₂₂ hγ₁ hγ₂
  · intro a ha
    rw [← hopt_val] at ha ⊢
    exact linearMixErrorDispersion_gt_of_ne_of_one_lt hα1 ha₂₁ ha₂₂ hγ₁ hγ₂ ha
  · simpa using isMinOn_linearMixErrorDispersion_of_le_one_of_lt (a₁₁ := 1) (a₁₂ := 1)
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num) ha₂₁ ha₂₂ hscale_lt
  · intro a ha
    simpa using linearMixErrorDispersion_gt_of_ne_of_le_one_of_lt (a₁₁ := 1) (a₁₂ := 1) (a := a)
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num) ha₂₁ ha₂₂ hscale_lt
      (by simpa using ha)
  · intro a
    simpa using isMinOn_linearMixErrorDispersion_iff_of_lt_one_of_eq (a₁₁ := 1) (a₁₂ := 1) (a := a)
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num) ha₂₁ ha₂₂ hγ₁ hscale_eq
  · simpa using isMinOn_linearMixErrorDispersion_of_le_one_of_gt (a₁₁ := 1) (a₁₂ := 1)
      zero_lt_one le_rfl ha₂₁ ha₂₂ hscale_gt
  · intro a ha
    simpa using linearMixErrorDispersion_gt_of_ne_of_le_one_of_gt (a₁₁ := 1) (a₁₂ := 1) (a := a)
      zero_lt_one le_rfl ha₂₁ ha₂₂ hscale_gt (by simpa using ha)
  · intro a
    simpa using isMinOn_linearMixErrorDispersion_one_iff_of_eq (a₁₁ := 1) (a₁₂ := 1) (a := a)
      ha₂₁ ha₂₂ hγ₁ hscale_eq

end IntendedDomainWitness

end Papers.arxiv_2601_09554
