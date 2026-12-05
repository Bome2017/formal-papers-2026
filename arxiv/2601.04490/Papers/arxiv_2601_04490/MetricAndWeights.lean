module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen Petrosyan, "A Weighted Kolmogorov
   Metric under Sub-Cubic Moments: Admissible Parameters and an Obstruction", arXiv:2601.04490
   (v2), https://arxiv.org/abs/2601.04490. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04490.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import TauCeti.Probability.Distributions.Dirac

/-!
# Metric Properties, Local Uniform Control, and Weight Equivalence

This module establishes the metric properties of the weighted Kolmogorov distance `d_{K,h,q}`,
pointwise tail-sensitivity bounds, local uniform control on symmetric central windows `[-R, R]`,
and weight/metric equivalence under regular exhaustions and coarse asymptotic comparability,
together with counterexamples showing the necessity of local boundedness (made explicit in
`arXiv:2601.04490v2` Assumption 1.2).

## Main declarations

* `Papers.arxiv_2601_04490.weightedKolmogorovDist_nonneg`,
  `Papers.arxiv_2601_04490.weightedKolmogorovDist_le_one`,
  `Papers.arxiv_2601_04490.weightedKolmogorovDist_self`,
  `Papers.arxiv_2601_04490.weightedKolmogorovDist_comm`,
  `Papers.arxiv_2601_04490.weightedKolmogorovDist_triangle`,
  `Papers.arxiv_2601_04490.weightedKolmogorovDist_eq_zero_iff`,
  `Papers.arxiv_2601_04490.weightedKolmogorovMeasureDist_eq_zero_iff`,
  `Papers.arxiv_2601_04490.weightedKolmogorovCdfMetricSpace`,
  `Papers.arxiv_2601_04490.weightedKolmogorovProbabilityMeasureMetricSpace`,
  `Papers.arxiv_2601_04490.weightedKolmogorovMeasureDist_abs_dirac_zero_dirac_one`:
  metric axioms on `[0, 1]`-valued functions and probability measures, plus `MetricSpace`
  definitions on `{F : ℝ → ℝ // IsCdf F}` and `ProbabilityMeasure ℝ`.
* `Papers.arxiv_2601_04490.weightedKolmogorovDist_term_pos_of_ne`,
  `Papers.arxiv_2601_04490.weightedKolmogorovDist_pos_of_ne`,
  `Papers.arxiv_2601_04490.weightedKolmogorovMeasureDist_pos_of_ne`:
  strict tail-sensitivity and smoothness positivity bounds.
* `Papers.arxiv_2601_04490.abs_sub_le_inv_mul_weightedKolmogorovDist`,
  `Papers.arxiv_2601_04490.sSup_abs_sub_le_inv_mul_weightedKolmogorovDist`,
  `Papers.arxiv_2601_04490.unboundedNearZeroExhaustion`,
  `Papers.arxiv_2601_04490.exists_isRegularExhaustion_not_locallyBounded`,
  `Papers.arxiv_2601_04490.localMinWeight`,
  `Papers.arxiv_2601_04490.exists_pos_const_mul_le_localMinWeight`:
  local uniform control on `[-R, R]`, counterexample without local boundedness, and repaired
  `c_R` bound under `IsLocallyBoundedExhaustion`.
* `Papers.arxiv_2601_04490.isRegularExhaustion_abs`,
  `Papers.arxiv_2601_04490.IsRegularExhaustion.asympInf`,
  `Papers.arxiv_2601_04490.not_weight_equiv_of_isRegularExhaustion`,
  `Papers.arxiv_2601_04490.bumpExhaustion`,
  `Papers.arxiv_2601_04490.not_weight_equiv_const_indep_of_continuous`,
  `Papers.arxiv_2601_04490.weightEquivLowerConst`,
  `Papers.arxiv_2601_04490.weightEquivUpperConst`,
  `Papers.arxiv_2601_04490.weightEquiv_of_isRegularExhaustion_of_bdd`,
  `Papers.arxiv_2601_04490.weightedKolmogorovDist_equiv_abs_of_isRegularExhaustion`:
  weight equivalence counterexamples and sharp explicit-constant theorems.
* `Papers.arxiv_2601_04490.not_weight_or_metric_equiv_unboundedNearZeroExhaustion`,
  `Papers.arxiv_2601_04490.not_metric_equiv_const_indep_of_continuous`,
  `Papers.arxiv_2601_04490.weight_equiv_of_asympInf`,
  `Papers.arxiv_2601_04490.weightedKolmogorovDist_equiv_of_asympInf`,
  `Papers.arxiv_2601_04490.weightedKolmogorovMeasureDist_equiv_of_asympInf`:
  coarse exhaustion equivalence counterexamples and equivalence theorems.

## Source correspondence

Staged source: `esson_born.tex` (`arXiv:2601.04490v2`).
* Proposition 1.3 (`\label{prop:metric}`, `esson_born.tex:157-159`; `v1` Proposition 2.4):
  `weightedKolmogorovDist_*`, `weightedKolmogorovMeasureDist_*`,
  `weightedKolmogorovCdfMetricSpace`, `weightedKolmogorovProbabilityMeasureMetricSpace`.
* Lemma 1.4 (`\label{lem:weight-equiv}`, `esson_born.tex:161-166`; `v1` Lemma 3.3 / Proposition 5.1,
  kept in Appendix A Item 8, `esson_born.tex:602-606`): `IsRegularExhaustion.asympInf`,
  `weightEquiv_of_isRegularExhaustion_of_bdd`,
  `weightedKolmogorovDist_equiv_abs_of_isRegularExhaustion`, `weight_equiv_of_asympInf`,
  `weightedKolmogorovDist_equiv_of_asympInf`, `weightedKolmogorovMeasureDist_equiv_of_asympInf`.
* Retained `arXiv:2601.04490v1` local-control and necessity analyses (`v1` Remark 2.2, `c_R` local
  uniform control, and necessity of local boundedness now made explicit in `v2` Assumption 1.2,
  `esson_born.tex:147-155`): `weightedKolmogorovDist_term_pos_of_ne`,
  `abs_sub_le_inv_mul_weightedKolmogorovDist`, `unboundedNearZeroExhaustion`, `bumpExhaustion`,
  `not_weight_equiv_of_isRegularExhaustion`, `not_weight_equiv_const_indep_of_continuous`,
  `not_weight_or_metric_equiv_unboundedNearZeroExhaustion`,
  `not_metric_equiv_const_indep_of_continuous`.

## Formalization notes

In `arXiv:2601.04490v2` (`esson_born.tex:147-155`), local boundedness (`IsLocallyBoundedExhaustion`)
is stated explicitly in Assumption 1.2 (`ass:h`), matching the counterexamples
`unboundedNearZeroExhaustion` and `bumpExhaustion` retained from the `v1` analysis.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2601_04490

/-! ### 1. Metric Properties and Tail Sensitivity -/

section MetricProperties

/-- Nonnegativity of `weightedKolmogorovDist` whenever `0 ≤ h t` everywhere. -/
theorem weightedKolmogorovDist_nonneg {h : ℝ → ℝ} (hh : ∀ t : ℝ, 0 ≤ h t)
    (q : ℝ) (F G : ℝ → ℝ) :
    0 ≤ weightedKolmogorovDist h q F G := by
  rw [weightedKolmogorovDist_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨t, rfl⟩
  exact weightedKolmogorovDist_term_nonneg hh q F G t

/-- Boundedness of `weightedKolmogorovDist` by `1` for `[0, 1]`-valued functions and `0 ≤ q`. -/
theorem weightedKolmogorovDist_le_one {h : ℝ → ℝ} (hh : ∀ t : ℝ, 0 ≤ h t) {q : ℝ} (hq : 0 ≤ q)
    {F G : ℝ → ℝ} (hF0 : ∀ t, 0 ≤ F t) (hF1 : ∀ t, F t ≤ 1)
    (hG0 : ∀ t, 0 ≤ G t) (hG1 : ∀ t, G t ≤ 1) :
    weightedKolmogorovDist h q F G ≤ 1 := by
  rw [weightedKolmogorovDist_le_iff hh hq hF0 hF1 hG0 hG1]
  intro t
  have hdiff : |F t - G t| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [hF1 t, hG0 t], by linarith [hG1 t, hF0 t]⟩
  exact (mul_le_mul (exhaustionWeight_le_one (hh t) hq) hdiff (abs_nonneg _)
    zero_le_one).trans_eq (mul_one 1)

/-- Reflexivity of `weightedKolmogorovDist`. -/
@[simp]
theorem weightedKolmogorovDist_self (h : ℝ → ℝ) (q : ℝ) (F : ℝ → ℝ) :
    weightedKolmogorovDist h q F F = 0 := by
  rw [weightedKolmogorovDist_def]
  have hrange : (Set.range fun t : ℝ ↦ exhaustionWeight h q t * |F t - F t|) = {0} := by
    ext x
    simp
  rw [hrange, csSup_singleton]

/-- Symmetry of `weightedKolmogorovDist`. -/
theorem weightedKolmogorovDist_comm (h : ℝ → ℝ) (q : ℝ) (F G : ℝ → ℝ) :
    weightedKolmogorovDist h q F G = weightedKolmogorovDist h q G F := by
  simp_rw [weightedKolmogorovDist_def, abs_sub_comm]

/-- Triangle inequality for `weightedKolmogorovDist` on `[0, 1]`-valued functions when
`0 ≤ h t` and `0 ≤ q`. -/
theorem weightedKolmogorovDist_triangle {h : ℝ → ℝ} (hh : ∀ t : ℝ, 0 ≤ h t) {q : ℝ} (hq : 0 ≤ q)
    {F G H : ℝ → ℝ} (hF0 : ∀ t, 0 ≤ F t) (hF1 : ∀ t, F t ≤ 1)
    (hG0 : ∀ t, 0 ≤ G t) (hG1 : ∀ t, G t ≤ 1)
    (hH0 : ∀ t, 0 ≤ H t) (hH1 : ∀ t, H t ≤ 1) :
    weightedKolmogorovDist h q F H ≤
      weightedKolmogorovDist h q F G + weightedKolmogorovDist h q G H := by
  rw [weightedKolmogorovDist_le_iff hh hq hF0 hF1 hH0 hH1]
  intro t
  have hw : 0 ≤ exhaustionWeight h q t := (exhaustionWeight_pos (hh t) q).le
  have hbddFG := bddAbove_weightedKolmogorovDist_range hh hq hF0 hF1 hG0 hG1
  have hbddGH := bddAbove_weightedKolmogorovDist_range hh hq hG0 hG1 hH0 hH1
  calc exhaustionWeight h q t * |F t - H t|
      ≤ exhaustionWeight h q t * (|F t - G t| + |G t - H t|) :=
        mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) hw
    _ = exhaustionWeight h q t * |F t - G t| + exhaustionWeight h q t * |G t - H t| :=
        mul_add _ _ _
    _ ≤ weightedKolmogorovDist h q F G + weightedKolmogorovDist h q G H :=
        add_le_add (mul_abs_sub_le_weightedKolmogorovDist q hbddFG t)
          (mul_abs_sub_le_weightedKolmogorovDist q hbddGH t)

/-- Identity of indiscernibles for `weightedKolmogorovDist` on `[0, 1]`-valued functions when
`0 ≤ h t` and `0 ≤ q`. -/
theorem weightedKolmogorovDist_eq_zero_iff {h : ℝ → ℝ} (hh : ∀ t : ℝ, 0 ≤ h t) {q : ℝ}
    (hq : 0 ≤ q) {F G : ℝ → ℝ} (hF0 : ∀ t, 0 ≤ F t) (hF1 : ∀ t, F t ≤ 1)
    (hG0 : ∀ t, 0 ≤ G t) (hG1 : ∀ t, G t ≤ 1) :
    weightedKolmogorovDist h q F G = 0 ↔ F = G := by
  refine ⟨fun h0 ↦ funext fun t ↦ ?_, fun hEq ↦ hEq ▸ weightedKolmogorovDist_self h q F⟩
  have hbdd := bddAbove_weightedKolmogorovDist_range hh hq hF0 hF1 hG0 hG1
  have hle : exhaustionWeight h q t * |F t - G t| ≤ 0 :=
    (mul_abs_sub_le_weightedKolmogorovDist q hbdd t).trans_eq h0
  have hpos : 0 < exhaustionWeight h q t := exhaustionWeight_pos (hh t) q
  have habs : |F t - G t| ≤ 0 := nonpos_of_mul_nonpos_right hle hpos
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)

/-- Nonnegativity of `weightedKolmogorovMeasureDist` whenever `0 ≤ h t` everywhere. -/
theorem weightedKolmogorovMeasureDist_nonneg {h : ℝ → ℝ} (hh : ∀ t : ℝ, 0 ≤ h t)
    (q : ℝ) (μ ν : Measure ℝ) :
    0 ≤ weightedKolmogorovMeasureDist h q μ ν := by
  rw [weightedKolmogorovMeasureDist_def]
  exact weightedKolmogorovDist_nonneg hh q (cdf μ) (cdf ν)

/-- Boundedness of `weightedKolmogorovMeasureDist` by `1` whenever `0 ≤ h t` and `0 ≤ q`. -/
theorem weightedKolmogorovMeasureDist_le_one {h : ℝ → ℝ} (hh : ∀ t : ℝ, 0 ≤ h t) {q : ℝ}
    (hq : 0 ≤ q) (μ ν : Measure ℝ) :
    weightedKolmogorovMeasureDist h q μ ν ≤ 1 := by
  rw [weightedKolmogorovMeasureDist_def]
  exact weightedKolmogorovDist_le_one hh hq (cdf_nonneg μ) (cdf_le_one μ)
    (cdf_nonneg ν) (cdf_le_one ν)

/-- Reflexivity of `weightedKolmogorovMeasureDist`. -/
@[simp]
theorem weightedKolmogorovMeasureDist_self (h : ℝ → ℝ) (q : ℝ) (μ : Measure ℝ) :
    weightedKolmogorovMeasureDist h q μ μ = 0 := by
  rw [weightedKolmogorovMeasureDist_def]
  exact weightedKolmogorovDist_self h q (cdf μ)

/-- Symmetry of `weightedKolmogorovMeasureDist`. -/
theorem weightedKolmogorovMeasureDist_comm (h : ℝ → ℝ) (q : ℝ) (μ ν : Measure ℝ) :
    weightedKolmogorovMeasureDist h q μ ν = weightedKolmogorovMeasureDist h q ν μ := by
  rw [weightedKolmogorovMeasureDist_def, weightedKolmogorovMeasureDist_def]
  exact weightedKolmogorovDist_comm h q (cdf μ) (cdf ν)

/-- Triangle inequality for `weightedKolmogorovMeasureDist` whenever `0 ≤ h t` and `0 ≤ q`. -/
theorem weightedKolmogorovMeasureDist_triangle {h : ℝ → ℝ} (hh : ∀ t : ℝ, 0 ≤ h t) {q : ℝ}
    (hq : 0 ≤ q) (μ ν ρ : Measure ℝ) :
    weightedKolmogorovMeasureDist h q μ ρ ≤
      weightedKolmogorovMeasureDist h q μ ν + weightedKolmogorovMeasureDist h q ν ρ := by
  simp only [weightedKolmogorovMeasureDist_def]
  exact weightedKolmogorovDist_triangle hh hq (cdf_nonneg μ) (cdf_le_one μ)
    (cdf_nonneg ν) (cdf_le_one ν) (cdf_nonneg ρ) (cdf_le_one ρ)

/-- Identity of indiscernibles for `weightedKolmogorovMeasureDist` on Borel probability measures
on `ℝ` when `0 ≤ h t` and `0 ≤ q`. -/
theorem weightedKolmogorovMeasureDist_eq_zero_iff {h : ℝ → ℝ} (hh : ∀ t : ℝ, 0 ≤ h t) {q : ℝ}
    (hq : 0 ≤ q) (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    weightedKolmogorovMeasureDist h q μ ν = 0 ↔ μ = ν := by
  rw [weightedKolmogorovMeasureDist_def,
    weightedKolmogorovDist_eq_zero_iff hh hq (cdf_nonneg μ) (cdf_le_one μ)
      (cdf_nonneg ν) (cdf_le_one ν)]
  exact ⟨fun hEq ↦ (Measure.cdf_eq_iff μ ν).mp (StieltjesFunction.ext (congr_fun hEq)),
    fun hEq ↦ congrArg (fun m : Measure ℝ ↦ (cdf m : ℝ → ℝ)) hEq⟩

/-- Explicit `MetricSpace` structure on `{F : ℝ → ℝ // IsCdf F}` induced by
`weightedKolmogorovDist h q`, for any `h ≥ 0` and `q ≥ 0`. -/
@[instance_reducible]
def weightedKolmogorovCdfMetricSpace (h : ℝ → ℝ) (hh : ∀ t : ℝ, 0 ≤ h t) (q : ℝ)
    (hq : 0 ≤ q) :
    MetricSpace {F : ℝ → ℝ // IsCdf F} where
  dist F G := weightedKolmogorovDist h q F.1 G.1
  dist_self F := weightedKolmogorovDist_self h q F.1
  dist_comm F G := weightedKolmogorovDist_comm h q F.1 G.1
  dist_triangle F G H := weightedKolmogorovDist_triangle hh hq
    F.2.nonneg F.2.le_one G.2.nonneg G.2.le_one H.2.nonneg H.2.le_one
  eq_of_dist_eq_zero {F G} hdist := Subtype.ext
    ((weightedKolmogorovDist_eq_zero_iff hh hq
      F.2.nonneg F.2.le_one G.2.nonneg G.2.le_one).mp hdist)

/-- Distance formula for `weightedKolmogorovCdfMetricSpace`. -/
theorem weightedKolmogorovCdfMetricSpace_dist (h : ℝ → ℝ) (hh : ∀ t : ℝ, 0 ≤ h t) (q : ℝ)
    (hq : 0 ≤ q) (F G : {F : ℝ → ℝ // IsCdf F}) :
    @Dist.dist _ (weightedKolmogorovCdfMetricSpace h hh q hq).toDist F G =
      weightedKolmogorovDist h q F.1 G.1 := by
  rfl

/-- Explicit `MetricSpace` structure on `ProbabilityMeasure ℝ` induced by
`weightedKolmogorovMeasureDist h q`, for any `h ≥ 0` and `q ≥ 0`. -/
@[instance_reducible]
def weightedKolmogorovProbabilityMeasureMetricSpace (h : ℝ → ℝ) (hh : ∀ t : ℝ, 0 ≤ h t) (q : ℝ)
    (hq : 0 ≤ q) :
    MetricSpace (ProbabilityMeasure ℝ) where
  dist μ ν := weightedKolmogorovMeasureDist h q (μ : Measure ℝ) (ν : Measure ℝ)
  dist_self μ := weightedKolmogorovMeasureDist_self h q (μ : Measure ℝ)
  dist_comm μ ν := weightedKolmogorovMeasureDist_comm h q (μ : Measure ℝ) (ν : Measure ℝ)
  dist_triangle μ ν ρ := weightedKolmogorovMeasureDist_triangle hh hq
    (μ : Measure ℝ) (ν : Measure ℝ) (ρ : Measure ℝ)
  eq_of_dist_eq_zero {μ ν} hdist := ProbabilityMeasure.toMeasure_injective
    ((weightedKolmogorovMeasureDist_eq_zero_iff hh hq (μ : Measure ℝ) (ν : Measure ℝ)).mp hdist)

/-- Distance formula for `weightedKolmogorovProbabilityMeasureMetricSpace`. -/
theorem weightedKolmogorovProbabilityMeasureMetricSpace_dist (h : ℝ → ℝ) (hh : ∀ t : ℝ, 0 ≤ h t)
    (q : ℝ) (hq : 0 ≤ q) (μ ν : ProbabilityMeasure ℝ) :
    @Dist.dist _ (weightedKolmogorovProbabilityMeasureMetricSpace h hh q hq).toDist μ ν =
      weightedKolmogorovMeasureDist h q (μ : Measure ℝ) (ν : Measure ℝ) := by
  rfl

/-- Smooth tail sensitivity: whenever `0 ≤ h t` and `F t ≠ G t`, the weighted pointwise
discrepancy `exhaustionWeight h q t * |F t - G t|` is strictly positive. -/
theorem weightedKolmogorovDist_term_pos_of_ne {h : ℝ → ℝ} {t : ℝ} (hh : 0 ≤ h t) (q : ℝ)
    {F G : ℝ → ℝ} (hne : F t ≠ G t) :
    0 < exhaustionWeight h q t * |F t - G t| :=
  mul_pos (exhaustionWeight_pos hh q) (abs_pos.mpr (sub_ne_zero.mpr hne))

/-- Pointwise dominance for `[0, 1]`-valued functions when `0 ≤ h s` and `0 ≤ q`. -/
theorem exhaustionWeight_mul_abs_sub_le_weightedKolmogorovDist {h : ℝ → ℝ} (hh : ∀ s : ℝ, 0 ≤ h s)
    {q : ℝ} (hq : 0 ≤ q) {F G : ℝ → ℝ} (hF0 : ∀ s, 0 ≤ F s) (hF1 : ∀ s, F s ≤ 1)
    (hG0 : ∀ s, 0 ≤ G s) (hG1 : ∀ s, G s ≤ 1) (t : ℝ) :
    exhaustionWeight h q t * |F t - G t| ≤ weightedKolmogorovDist h q F G :=
  mul_abs_sub_le_weightedKolmogorovDist q
    (bddAbove_weightedKolmogorovDist_range hh hq hF0 hF1 hG0 hG1) t

/-- Strict positivity and lower domination of `weightedKolmogorovDist` when `F t ≠ G t` at a
single point `t` (with `[0, 1]`-valued `F, G`, `0 ≤ h`, `0 ≤ q`). -/
theorem weightedKolmogorovDist_pos_of_ne {h : ℝ → ℝ} (hh : ∀ s : ℝ, 0 ≤ h s) {q : ℝ} (hq : 0 ≤ q)
    {F G : ℝ → ℝ} (hF0 : ∀ s, 0 ≤ F s) (hF1 : ∀ s, F s ≤ 1) (hG0 : ∀ s, 0 ≤ G s)
    (hG1 : ∀ s, G s ≤ 1) {t : ℝ} (hne : F t ≠ G t) :
    0 < weightedKolmogorovDist h q F G ∧
      exhaustionWeight h q t * |F t - G t| ≤ weightedKolmogorovDist h q F G := by
  have hle := exhaustionWeight_mul_abs_sub_le_weightedKolmogorovDist hh hq hF0 hF1 hG0 hG1 t
  exact ⟨(weightedKolmogorovDist_term_pos_of_ne (hh t) q hne).trans_le hle, hle⟩

/-- Strict positivity of `weightedKolmogorovMeasureDist` when `cdf μ t ≠ cdf ν t`. -/
theorem weightedKolmogorovMeasureDist_pos_of_cdf_ne {h : ℝ → ℝ} (hh : ∀ s : ℝ, 0 ≤ h s) {q : ℝ}
    (hq : 0 ≤ q) {μ ν : Measure ℝ} {t : ℝ} (hne : cdf μ t ≠ cdf ν t) :
    0 < weightedKolmogorovMeasureDist h q μ ν ∧
      exhaustionWeight h q t * |cdf μ t - cdf ν t| ≤ weightedKolmogorovMeasureDist h q μ ν := by
  rw [weightedKolmogorovMeasureDist_def]
  exact weightedKolmogorovDist_pos_of_ne hh hq (cdf_nonneg μ) (cdf_le_one μ)
    (cdf_nonneg ν) (cdf_le_one ν) hne

/-- Strict positivity of `weightedKolmogorovMeasureDist` between distinct probability measures. -/
theorem weightedKolmogorovMeasureDist_pos_of_ne {h : ℝ → ℝ} (hh : ∀ s : ℝ, 0 ≤ h s) {q : ℝ}
    (hq : 0 ≤ q) {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hne : μ ≠ ν) :
    0 < weightedKolmogorovMeasureDist h q μ ν :=
  lt_of_le_of_ne (weightedKolmogorovMeasureDist_nonneg hh q μ ν)
    (Ne.symm ((weightedKolmogorovMeasureDist_eq_zero_iff hh hq μ ν).not.mpr hne))

/-- Non-degeneracy witness: the Dirac measures at `0` and `1` achieve distance `1` under
`weightedKolmogorovMeasureDist abs q` for any `q ≥ 0`. -/
theorem weightedKolmogorovMeasureDist_abs_dirac_zero_dirac_one {q : ℝ} (hq : 0 ≤ q) :
    weightedKolmogorovMeasureDist abs q (Measure.dirac 0) (Measure.dirac 1) = 1 := by
  refine le_antisymm (weightedKolmogorovMeasureDist_le_one (fun _ ↦ abs_nonneg _) hq _ _) ?_
  have h1 := (weightedKolmogorovMeasureDist_pos_of_cdf_ne (h := abs) (fun _ ↦ abs_nonneg _) hq
    (μ := Measure.dirac 0) (ν := Measure.dirac 1) (t := 0) (by simp)).2
  simpa [exhaustionWeight_apply, show ¬ ((1 : ℝ) ≤ 0) by norm_num] using h1

end MetricProperties

/-! ### 2. Local Uniform Control, Counterexample, and Repaired `c_R` -/

section LocalUniformControl

/-- Pointwise local uniform control: if `0 < cR ≤ exhaustionWeight h q s` for all `|s| ≤ R`,
then `|F t - G t| ≤ cR⁻¹ * weightedKolmogorovDist h q F G` for every `t` with `|t| ≤ R`. -/
theorem abs_sub_le_inv_mul_weightedKolmogorovDist {h : ℝ → ℝ} (hh : ∀ s : ℝ, 0 ≤ h s) {q : ℝ}
    (hq : 0 ≤ q) {F G : ℝ → ℝ} (hF0 : ∀ s, 0 ≤ F s) (hF1 : ∀ s, F s ≤ 1)
    (hG0 : ∀ s, 0 ≤ G s) (hG1 : ∀ s, G s ≤ 1) {R cR t : ℝ} (hcR : 0 < cR)
    (hlow : ∀ s : ℝ, |s| ≤ R → cR ≤ exhaustionWeight h q s) (ht : |t| ≤ R) :
    |F t - G t| ≤ cR⁻¹ * weightedKolmogorovDist h q F G := by
  have h1 : cR * |F t - G t| ≤ exhaustionWeight h q t * |F t - G t| :=
    mul_le_mul_of_nonneg_right (hlow t ht) (abs_nonneg _)
  have h2 : exhaustionWeight h q t * |F t - G t| ≤ weightedKolmogorovDist h q F G :=
    exhaustionWeight_mul_abs_sub_le_weightedKolmogorovDist hh hq hF0 hF1 hG0 hG1 t
  calc |F t - G t|
      = cR⁻¹ * (cR * |F t - G t|) := by rw [← mul_assoc, inv_mul_cancel₀ hcR.ne', one_mul]
    _ ≤ cR⁻¹ * weightedKolmogorovDist h q F G :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hcR.le)

/-- Supremum local uniform control on `[-R, R]`: if `0 ≤ R` and `0 < cR ≤ exhaustionWeight h q s`
for `|s| ≤ R`, then `sup_{t ∈ [-R, R]} |F t - G t| ≤ cR⁻¹ * weightedKolmogorovDist h q F G`. -/
theorem sSup_abs_sub_le_inv_mul_weightedKolmogorovDist {h : ℝ → ℝ} (hh : ∀ s : ℝ, 0 ≤ h s)
    {q : ℝ} (hq : 0 ≤ q) {F G : ℝ → ℝ} (hF0 : ∀ s, 0 ≤ F s) (hF1 : ∀ s, F s ≤ 1)
    (hG0 : ∀ s, 0 ≤ G s) (hG1 : ∀ s, G s ≤ 1) {R cR : ℝ} (hR : 0 ≤ R) (hcR : 0 < cR)
    (hlow : ∀ s : ℝ, |s| ≤ R → cR ≤ exhaustionWeight h q s) :
    sSup ((fun t : ℝ ↦ |F t - G t|) '' Set.Icc (-R) R) ≤
      cR⁻¹ * weightedKolmogorovDist h q F G := by
  have hne : ((fun t : ℝ ↦ |F t - G t|) '' Set.Icc (-R) R).Nonempty :=
    ⟨|F 0 - G 0|, 0, ⟨by linarith, hR⟩, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨t, ht, rfl⟩
  exact abs_sub_le_inv_mul_weightedKolmogorovDist hh hq hF0 hF1 hG0 hG1 hcR hlow
    (abs_le.mpr ht)

/-- Measure-level pointwise local uniform control on `[-R, R]`. -/
theorem abs_cdf_sub_le_inv_mul_weightedKolmogorovMeasureDist {h : ℝ → ℝ} (hh : ∀ s : ℝ, 0 ≤ h s)
    {q : ℝ} (hq : 0 ≤ q) (μ ν : Measure ℝ) {R cR t : ℝ} (hcR : 0 < cR)
    (hlow : ∀ s : ℝ, |s| ≤ R → cR ≤ exhaustionWeight h q s) (ht : |t| ≤ R) :
    |cdf μ t - cdf ν t| ≤ cR⁻¹ * weightedKolmogorovMeasureDist h q μ ν := by
  rw [weightedKolmogorovMeasureDist_def]
  exact abs_sub_le_inv_mul_weightedKolmogorovDist hh hq (cdf_nonneg μ) (cdf_le_one μ)
    (cdf_nonneg ν) (cdf_le_one ν) hcR hlow ht

/-- Measure-level supremum local uniform control on `[-R, R]`. -/
theorem sSup_abs_cdf_sub_le_inv_mul_weightedKolmogorovMeasureDist {h : ℝ → ℝ}
    (hh : ∀ s : ℝ, 0 ≤ h s) {q : ℝ} (hq : 0 ≤ q) (μ ν : Measure ℝ) {R cR : ℝ} (hR : 0 ≤ R)
    (hcR : 0 < cR) (hlow : ∀ s : ℝ, |s| ≤ R → cR ≤ exhaustionWeight h q s) :
    sSup ((fun t : ℝ ↦ |cdf μ t - cdf ν t|) '' Set.Icc (-R) R) ≤
      cR⁻¹ * weightedKolmogorovMeasureDist h q μ ν := by
  rw [weightedKolmogorovMeasureDist_def]
  exact sSup_abs_sub_le_inv_mul_weightedKolmogorovDist hh hq (cdf_nonneg μ) (cdf_le_one μ)
    (cdf_nonneg ν) (cdf_le_one ν) hR hcR hlow

/-- Exhaustion function equal to `|t|` for `|t| ≥ 1`, `0` at `t = 0`, and `|t|⁻¹` on
`0 < |t| < 1`. It satisfies `IsRegularExhaustion ... 1 1 1` while blowing up near `0`. -/
def unboundedNearZeroExhaustion (t : ℝ) : ℝ :=
  if t = 0 then 0 else if |t| < 1 then |t|⁻¹ else |t|

/-- Function-level unfolding identity for `unboundedNearZeroExhaustion`. -/
lemma unboundedNearZeroExhaustion_def :
    unboundedNearZeroExhaustion =
      fun t : ℝ ↦ if t = 0 then 0 else if |t| < 1 then |t|⁻¹ else |t| := by
  rfl

/-- Evaluation lemma for `unboundedNearZeroExhaustion`. -/
@[simp]
lemma unboundedNearZeroExhaustion_apply (t : ℝ) :
    unboundedNearZeroExhaustion t =
      if t = 0 then 0 else if |t| < 1 then |t|⁻¹ else |t| := by
  rfl

private lemma unboundedNearZeroExhaustion_eq_abs_of_one_le {t : ℝ} (ht : 1 ≤ |t|) :
    unboundedNearZeroExhaustion t = |t| := by
  have hne : t ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at ht
    linarith
  have hnot : ¬ |t| < 1 := not_lt.mpr ht
  simp only [unboundedNearZeroExhaustion_apply, hne, hnot, ↓reduceIte]

private lemma unboundedNearZeroExhaustion_nonneg (t : ℝ) :
    0 ≤ unboundedNearZeroExhaustion t := by
  rw [unboundedNearZeroExhaustion_apply]
  split_ifs
  · exact le_rfl
  · exact inv_nonneg.mpr (abs_nonneg t)
  · exact abs_nonneg t

private lemma measurable_unboundedNearZeroExhaustion :
    Measurable unboundedNearZeroExhaustion := by
  rw [unboundedNearZeroExhaustion_def]
  refine Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const ?_
  exact Measurable.ite (isOpen_lt continuous_abs continuous_const).measurableSet
    continuous_abs.measurable.inv continuous_abs.measurable

private lemma tendsto_abs_cocompact_atTop :
    Tendsto (fun t : ℝ ↦ |t|) (cocompact ℝ) atTop := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  refine ⟨?_, ?_⟩
  · exact tendsto_atTop_mono (fun t ↦ neg_le_abs t) tendsto_neg_atBot_atTop
  · exact tendsto_atTop_mono (fun t ↦ le_abs_self t) tendsto_id

private lemma tendsto_unboundedNearZeroExhaustion_cocompact :
    Tendsto unboundedNearZeroExhaustion (cocompact ℝ) atTop := by
  refine tendsto_abs_cocompact_atTop.congr' ?_
  filter_upwards [tendsto_abs_cocompact_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with t ht
  exact (unboundedNearZeroExhaustion_eq_abs_of_one_le ht).symm

/-- `unboundedNearZeroExhaustion` satisfies `IsRegularExhaustion` with `c₁ = 1, c₂ = 1, t₀ = 1`. -/
theorem isRegularExhaustion_unboundedNearZeroExhaustion :
    IsRegularExhaustion unboundedNearZeroExhaustion 1 1 1 := by
  rw [isRegularExhaustion_iff]
  refine ⟨measurable_unboundedNearZeroExhaustion, unboundedNearZeroExhaustion_nonneg,
    tendsto_unboundedNearZeroExhaustion_cocompact, zero_lt_one, zero_lt_one, zero_le_one,
    fun t ht ↦ ?_⟩
  rw [unboundedNearZeroExhaustion_eq_abs_of_one_le ht, one_mul]
  exact ⟨le_rfl, le_rfl⟩

private lemma unboundedNearZeroExhaustion_of_pos_lt_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    unboundedNearZeroExhaustion t = t⁻¹ := by
  rw [unboundedNearZeroExhaustion_apply]
  simp only [ht0.ne', ↓reduceIte, abs_of_pos ht0, ht1]

/-- `unboundedNearZeroExhaustion` fails `IsLocallyBoundedExhaustion` on `[-1, 1]`. -/
theorem not_isLocallyBoundedExhaustion_unboundedNearZeroExhaustion :
    ¬ IsLocallyBoundedExhaustion unboundedNearZeroExhaustion := by
  rw [isLocallyBoundedExhaustion_iff]
  intro hlb
  obtain ⟨M, hM⟩ := hlb 1 zero_le_one
  let K : ℝ := max M 0 + 2
  have hKpos : 0 < K := by positivity
  have hKgt : 1 < K := by linarith [le_max_right M (0 : ℝ)]
  let t : ℝ := K⁻¹
  have htpos : 0 < t := inv_pos.mpr hKpos
  have htlt : t < 1 := inv_lt_one_of_one_lt₀ hKgt
  have htIcc : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, htlt.le⟩
  have hval : unboundedNearZeroExhaustion t = K := by
    rw [unboundedNearZeroExhaustion_of_pos_lt_one htpos htlt, inv_inv]
  have hle := hM ⟨t, htIcc, rfl⟩
  rw [hval] at hle
  linarith [le_max_left M (0 : ℝ)]

/-- For `q > 0`, `unboundedNearZeroExhaustion` admits no positive lower weight bound `cR > 0`
on `[-1, 1]`. -/
theorem not_exists_localLowerBound_unboundedNearZeroExhaustion {q : ℝ} (hq : 0 < q) :
    ¬ ∃ cR > 0, ∀ t : ℝ, |t| ≤ 1 → cR ≤ exhaustionWeight unboundedNearZeroExhaustion q t := by
  rintro ⟨cR, hcR, hlow⟩
  obtain ⟨K, hK⟩ := (tendsto_rpow_atTop hq).eventually (eventually_gt_atTop cR⁻¹)
    |>.exists_forall_of_atTop
  let M : ℝ := max K 2
  have hMpos : 0 < M := by linarith [le_max_right K (2 : ℝ)]
  have hcRlt : cR⁻¹ < M ^ q := hK M (le_max_left K 2)
  let t : ℝ := M⁻¹
  have htpos : 0 < t := inv_pos.mpr hMpos
  have htlt : t < 1 := inv_lt_one_of_one_lt₀ (by linarith [le_max_right K (2 : ℝ)])
  have htabs : |t| ≤ 1 := by rw [abs_of_pos htpos]; exact htlt.le
  have hval : unboundedNearZeroExhaustion t = M := by
    rw [unboundedNearZeroExhaustion_of_pos_lt_one htpos htlt, inv_inv]
  have hwlt : exhaustionWeight unboundedNearZeroExhaustion q t < cR := by
    rw [exhaustionWeight_apply, hval, Real.rpow_neg (by linarith), inv_lt_comm₀
      (Real.rpow_pos_of_pos (by linarith) q) hcR]
    exact hcRlt.trans (Real.rpow_lt_rpow hMpos.le (by linarith) hq)
  exact hwlt.not_ge (hlow t htabs)

/-- Case 1 counterexample: `IsRegularExhaustion` alone does not imply local boundedness or a
positive local lower weight bound `c_R > 0` on `[-1, 1]`. -/
theorem exists_isRegularExhaustion_not_locallyBounded {q : ℝ} (hq : 0 < q) :
    ∃ h : ℝ → ℝ, IsRegularExhaustion h 1 1 1 ∧ ¬ IsLocallyBoundedExhaustion h ∧
      ¬ ∃ cR > 0, ∀ t : ℝ, |t| ≤ 1 → cR ≤ exhaustionWeight h q t :=
  ⟨unboundedNearZeroExhaustion, isRegularExhaustion_unboundedNearZeroExhaustion,
    not_isLocallyBoundedExhaustion_unboundedNearZeroExhaustion,
    not_exists_localLowerBound_unboundedNearZeroExhaustion hq⟩

/-- Minimum weight `c_R := (1 + sup_{|t| ≤ R} h(t))^{-q}` on the central window `[-R, R]`. -/
def localMinWeight (h : ℝ → ℝ) (q R : ℝ) : ℝ :=
  (1 + sSup (h '' Set.Icc (-R) R)) ^ (-q)

/-- Unfolding identity for `localMinWeight`. -/
lemma localMinWeight_def (h : ℝ → ℝ) (q R : ℝ) :
    localMinWeight h q R = (1 + sSup (h '' Set.Icc (-R) R)) ^ (-q) := by
  rfl

private lemma sSup_image_Icc_nonneg {h : ℝ → ℝ} (hh : ∀ t : ℝ, 0 ≤ h t) (R : ℝ) :
    0 ≤ sSup (h '' Set.Icc (-R) R) := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨t, _, rfl⟩
  exact hh t

/-- Positivity of `localMinWeight` whenever `0 ≤ h t` everywhere. -/
theorem localMinWeight_pos {h : ℝ → ℝ} (hh : ∀ t : ℝ, 0 ≤ h t) (q R : ℝ) :
    0 < localMinWeight h q R := by
  rw [localMinWeight_def]
  exact Real.rpow_pos_of_pos (by linarith [sSup_image_Icc_nonneg hh R]) (-q)

/-- On `[-R, R]`, `localMinWeight h q R` bounds `exhaustionWeight h q t` from below when `0 ≤ h`,
`IsLocallyBoundedExhaustion h`, `0 ≤ q`, and `0 ≤ R`. -/
theorem localMinWeight_le_exhaustionWeight {h : ℝ → ℝ} (hh : ∀ t : ℝ, 0 ≤ h t)
    (hlb : IsLocallyBoundedExhaustion h) {q : ℝ} (hq : 0 ≤ q) {R t : ℝ} (hR : 0 ≤ R)
    (ht : |t| ≤ R) :
    localMinWeight h q R ≤ exhaustionWeight h q t := by
  rw [localMinWeight_def, exhaustionWeight_apply]
  have hbdd := (isLocallyBoundedExhaustion_iff.mp hlb) R hR
  have hle : h t ≤ sSup (h '' Set.Icc (-R) R) :=
    le_csSup hbdd ⟨t, abs_le.mp ht, rfl⟩
  exact Real.rpow_le_rpow_of_nonpos (by linarith [hh t]) (by linarith) (neg_nonpos.mpr hq)

/-- Repaired local uniform control on `[-R, R]` using `localMinWeight` under
`IsLocallyBoundedExhaustion`. -/
theorem sSup_abs_sub_le_inv_mul_weightedKolmogorovDist_of_isLocallyBounded {h : ℝ → ℝ}
    (hh : ∀ t : ℝ, 0 ≤ h t) (hlb : IsLocallyBoundedExhaustion h) {q : ℝ} (hq : 0 ≤ q)
    {F G : ℝ → ℝ} (hF0 : ∀ s, 0 ≤ F s) (hF1 : ∀ s, F s ≤ 1)
    (hG0 : ∀ s, 0 ≤ G s) (hG1 : ∀ s, G s ≤ 1) {R : ℝ} (hR : 0 ≤ R) :
    sSup ((fun t : ℝ ↦ |F t - G t|) '' Set.Icc (-R) R) ≤
      (localMinWeight h q R)⁻¹ * weightedKolmogorovDist h q F G :=
  sSup_abs_sub_le_inv_mul_weightedKolmogorovDist hh hq hF0 hF1 hG0 hG1 hR
    (localMinWeight_pos hh q R)
    (fun _ ht ↦ localMinWeight_le_exhaustionWeight hh hlb hq hR ht)

/-- Measure-level repaired local uniform control on `[-R, R]` using `localMinWeight` under
`IsLocallyBoundedExhaustion`. -/
theorem sSup_abs_cdf_sub_le_inv_mul_weightedKolmogorovMeasureDist_of_isLocallyBounded {h : ℝ → ℝ}
    (hh : ∀ t : ℝ, 0 ≤ h t) (hlb : IsLocallyBoundedExhaustion h) {q : ℝ} (hq : 0 ≤ q)
    (μ ν : Measure ℝ) {R : ℝ} (hR : 0 ≤ R) :
    sSup ((fun t : ℝ ↦ |cdf μ t - cdf ν t|) '' Set.Icc (-R) R) ≤
      (localMinWeight h q R)⁻¹ * weightedKolmogorovMeasureDist h q μ ν := by
  rw [weightedKolmogorovMeasureDist_def]
  exact sSup_abs_sub_le_inv_mul_weightedKolmogorovDist_of_isLocallyBounded hh hlb hq
    (cdf_nonneg μ) (cdf_le_one μ) (cdf_nonneg ν) (cdf_le_one ν) hR

/-- Repaired `c_R` growth lower bound: under `IsRegularExhaustion` and
`IsLocallyBoundedExhaustion`, there exists `C > 0` (depending only on `h, q`) such that
`C * (1 + R) ^ (-q) ≤ localMinWeight h q R` for all `R ≥ 0`. -/
theorem exists_pos_const_mul_le_localMinWeight {h : ℝ → ℝ} {c₁ c₂ t₀ : ℝ}
    (hh : IsRegularExhaustion h c₁ c₂ t₀) (hlb : IsLocallyBoundedExhaustion h) {q : ℝ}
    (hq : 0 ≤ q) :
    ∃ C > 0, ∀ R : ℝ, 0 ≤ R → C * (1 + R) ^ (-q) ≤ localMinWeight h q R := by
  obtain ⟨_, hh0, _, _, hc₂, ht₀, htail⟩ := isRegularExhaustion_iff.mp hh
  have hlb' := isLocallyBoundedExhaustion_iff.mp hlb
  let M₀ : ℝ := sSup (h '' Set.Icc (-t₀) t₀)
  have hM₀0 : 0 ≤ M₀ := sSup_image_Icc_nonneg hh0 t₀
  let K : ℝ := max (1 + M₀) c₂
  have hKpos : 0 < K := by positivity
  refine ⟨K ^ (-q), Real.rpow_pos_of_pos hKpos (-q), fun R hR ↦ ?_⟩
  rw [localMinWeight_def]
  have hS_le : sSup (h '' Set.Icc (-R) R) ≤ M₀ + c₂ * R := by
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨t, htIcc, rfl⟩
    have htabs : |t| ≤ R := abs_le.mpr htIcc
    by_cases ht : t₀ ≤ |t|
    · have h1 := (htail t ht).2
      have h2 : c₂ * |t| ≤ c₂ * R := mul_le_mul_of_nonneg_left htabs hc₂.le
      linarith
    · have htlt : |t| ≤ t₀ := (not_le.mp ht).le
      have h1 : h t ≤ M₀ := le_csSup (hlb' t₀ ht₀) ⟨t, abs_le.mp htlt, rfl⟩
      linarith [mul_nonneg hc₂.le hR]
  have hbound : 1 + sSup (h '' Set.Icc (-R) R) ≤ K * (1 + R) := by
    have hK1 : 1 + M₀ ≤ K := le_max_left _ _
    have hK2 : c₂ ≤ K := le_max_right _ _
    calc 1 + sSup (h '' Set.Icc (-R) R)
        ≤ 1 + M₀ + c₂ * R := by linarith
      _ ≤ K + K * R := by nlinarith
      _ = K * (1 + R) := by ring
  have hposS : 0 < 1 + sSup (h '' Set.Icc (-R) R) := by
    linarith [sSup_image_Icc_nonneg hh0 R]
  have hrpow := Real.rpow_le_rpow_of_nonpos hposS hbound (neg_nonpos.mpr hq)
  rwa [Real.mul_rpow hKpos.le (by linarith)] at hrpow

end LocalUniformControl

/-! ### 3. Weight Equivalence: Counterexamples and Sharp Explicit Repair -/

section WeightEquivalence

/-- The standard exhaustion `abs` satisfies `IsRegularExhaustion abs 1 1 1`. -/
theorem isRegularExhaustion_abs : IsRegularExhaustion abs 1 1 1 := by
  rw [isRegularExhaustion_iff]
  refine ⟨continuous_abs.measurable, abs_nonneg, tendsto_abs_cocompact_atTop, zero_lt_one,
    zero_lt_one, zero_le_one, fun t _ ↦ ?_⟩
  rw [one_mul]
  exact ⟨le_rfl, le_rfl⟩

/-- Every regular exhaustion satisfies `AsympInf h abs`. -/
theorem IsRegularExhaustion.asympInf {h : ℝ → ℝ} {c₁ c₂ t₀ : ℝ}
    (hh : IsRegularExhaustion h c₁ c₂ t₀) :
    AsympInf h abs := by
  obtain ⟨_, _, _, hc₁, hc₂, ht₀, htail⟩ := isRegularExhaustion_iff.mp hh
  rw [asympInf_iff]
  refine ⟨c₁, hc₁, c₂, hc₂, 0, le_rfl, 0, le_rfl, t₀, ht₀, fun t ht ↦ ?_⟩
  simpa only [sub_zero, add_zero] using htail t ht

/-- Pointwise weight equivalence fails between `abs` and `unboundedNearZeroExhaustion`. -/
theorem not_weight_equiv_unboundedNearZeroExhaustion {q : ℝ} (hq : 0 < q) :
    ¬ ∃ C₁ > 0, ∀ t : ℝ,
      C₁ * exhaustionWeight abs q t ≤ exhaustionWeight unboundedNearZeroExhaustion q t := by
  rintro ⟨C₁, hC₁, hle⟩
  apply not_exists_localLowerBound_unboundedNearZeroExhaustion hq
  refine ⟨C₁ * 2 ^ (-q), mul_pos hC₁ (Real.rpow_pos_of_pos two_pos (-q)), fun t ht ↦ ?_⟩
  have h2 : (2 : ℝ) ^ (-q) ≤ exhaustionWeight abs q t := by
    rw [exhaustionWeight_apply]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hq.le)
  exact (mul_le_mul_of_nonneg_left h2 hC₁.le).trans (hle t)

/-- Case 1 counterexample: `IsRegularExhaustion` without local boundedness fails pointwise weight
equivalence with `(1 + |t|) ^ (-q)`. -/
theorem not_weight_equiv_of_isRegularExhaustion {q : ℝ} (hq : 0 < q) :
    ∃ h : ℝ → ℝ, IsRegularExhaustion h 1 1 1 ∧
      ¬ ∃ C₁ > 0, ∀ t : ℝ, C₁ * (1 + |t|) ^ (-q) ≤ exhaustionWeight h q t := by
  refine ⟨unboundedNearZeroExhaustion, isRegularExhaustion_unboundedNearZeroExhaustion, ?_⟩
  simpa only [exhaustionWeight_apply] using not_weight_equiv_unboundedNearZeroExhaustion hq

/-- Continuous regular exhaustion with a peak of height `K` at `t = 0`:
`bumpExhaustion K t := max |t| (K * (1 - |t|))`. -/
def bumpExhaustion (K t : ℝ) : ℝ :=
  max |t| (K * (1 - |t|))

/-- Function-level unfolding identity for `bumpExhaustion`. -/
lemma bumpExhaustion_def (K : ℝ) :
    bumpExhaustion K = fun t : ℝ ↦ max |t| (K * (1 - |t|)) := by
  rfl

/-- Evaluation lemma for `bumpExhaustion`. -/
@[simp]
lemma bumpExhaustion_apply (K t : ℝ) :
    bumpExhaustion K t = max |t| (K * (1 - |t|)) := by
  rfl

/-- Continuity of `bumpExhaustion K`. -/
theorem continuous_bumpExhaustion (K : ℝ) : Continuous (bumpExhaustion K) := by
  rw [bumpExhaustion_def]
  exact continuous_abs.max (continuous_const.mul (continuous_const.sub continuous_abs))

private lemma bumpExhaustion_eq_abs_of_one_le {K t : ℝ} (hK : 0 ≤ K) (ht : 1 ≤ |t|) :
    bumpExhaustion K t = |t| := by
  rw [bumpExhaustion_apply, max_eq_left]
  exact (mul_nonpos_of_nonneg_of_nonpos hK (by linarith)).trans (abs_nonneg t)

private lemma bumpExhaustion_nonneg (K t : ℝ) : 0 ≤ bumpExhaustion K t := by
  rw [bumpExhaustion_apply]
  exact le_max_of_le_left (abs_nonneg t)

/-- Evaluation of `bumpExhaustion K` at `t = 0` when `0 ≤ K`. -/
theorem bumpExhaustion_zero {K : ℝ} (hK : 0 ≤ K) : bumpExhaustion K 0 = K := by
  rw [bumpExhaustion_apply, abs_zero, sub_zero, mul_one, max_eq_right hK]

/-- For any `K ≥ 0`, `bumpExhaustion K` satisfies `IsRegularExhaustion` with fixed constants
`c₁ = 1, c₂ = 1, t₀ = 1`. -/
theorem isRegularExhaustion_bumpExhaustion {K : ℝ} (hK : 0 ≤ K) :
    IsRegularExhaustion (bumpExhaustion K) 1 1 1 := by
  rw [isRegularExhaustion_iff]
  refine ⟨(continuous_bumpExhaustion K).measurable, bumpExhaustion_nonneg K, ?_,
    zero_lt_one, zero_lt_one, zero_le_one, fun t ht ↦ ?_⟩
  · refine tendsto_abs_cocompact_atTop.congr' ?_
    filter_upwards [tendsto_abs_cocompact_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with t ht
    exact (bumpExhaustion_eq_abs_of_one_le hK ht).symm
  · rw [bumpExhaustion_eq_abs_of_one_le hK ht, one_mul]
    exact ⟨le_rfl, le_rfl⟩

/-- Case 1 counterexample: even for continuous regular exhaustions with fixed `(c₁, c₂, t₀) =
(1, 1, 1)`, no lower weight constant `C₁ > 0` depending only on `(q, c₁, c₂, t₀)` can hold. -/
theorem not_weight_equiv_const_indep_of_continuous {q C₁ : ℝ} (hq : 0 < q) (hC₁ : 0 < C₁) :
    ∃ h : ℝ → ℝ, Continuous h ∧ IsRegularExhaustion h 1 1 1 ∧
      ¬ (∀ t : ℝ, C₁ * (1 + |t|) ^ (-q) ≤ exhaustionWeight h q t) := by
  obtain ⟨M, hM⟩ := (tendsto_rpow_atTop hq).eventually (eventually_gt_atTop C₁⁻¹)
    |>.exists_forall_of_atTop
  let K : ℝ := max M 1
  have hK1 : 1 ≤ K := le_max_right M 1
  have hKM : M ≤ K := le_max_left M 1
  have hKnonneg : 0 ≤ K := by linarith
  refine ⟨bumpExhaustion K, continuous_bumpExhaustion K,
    isRegularExhaustion_bumpExhaustion hKnonneg, fun hle ↦ ?_⟩
  have h0 := hle 0
  rw [abs_zero, add_zero, Real.one_rpow, mul_one, exhaustionWeight_apply,
    bumpExhaustion_zero hKnonneg, Real.rpow_neg (by linarith)] at h0
  have hlt : C₁⁻¹ < (1 + K) ^ q :=
    (hM K hKM).trans (Real.rpow_lt_rpow (by linarith) (by linarith) hq)
  have hle' : (1 + K) ^ q ≤ C₁⁻¹ :=
    (le_inv_comm₀ (Real.rpow_pos_of_pos (show 0 < 1 + K by linarith) q) hC₁).mpr h0
  linarith

/-- Explicit lower weight-equivalence constant `min ((max 1 c₂)^(-q)) ((1 + M₀)^(-q))`. -/
def weightEquivLowerConst (q c₂ M₀ : ℝ) : ℝ :=
  min ((max 1 c₂) ^ (-q)) ((1 + M₀) ^ (-q))

/-- Unfolding identity for `weightEquivLowerConst`. -/
lemma weightEquivLowerConst_def (q c₂ M₀ : ℝ) :
    weightEquivLowerConst q c₂ M₀ = min ((max 1 c₂) ^ (-q)) ((1 + M₀) ^ (-q)) := by
  rfl

/-- Positivity of `weightEquivLowerConst` when `0 ≤ M₀`. -/
theorem weightEquivLowerConst_pos (q c₂ : ℝ) {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    0 < weightEquivLowerConst q c₂ M₀ := by
  rw [weightEquivLowerConst_def]
  exact lt_min (Real.rpow_pos_of_pos (by positivity) (-q))
    (Real.rpow_pos_of_pos (by linarith) (-q))

/-- Explicit upper weight-equivalence constant `max ((min 1 c₁)^(-q)) ((1 + t₀)^q)`. -/
def weightEquivUpperConst (q c₁ t₀ : ℝ) : ℝ :=
  max ((min 1 c₁) ^ (-q)) ((1 + t₀) ^ q)

/-- Unfolding identity for `weightEquivUpperConst`. -/
lemma weightEquivUpperConst_def (q c₁ t₀ : ℝ) :
    weightEquivUpperConst q c₁ t₀ = max ((min 1 c₁) ^ (-q)) ((1 + t₀) ^ q) := by
  rfl

/-- Positivity of `weightEquivUpperConst` when `0 < c₁`. -/
theorem weightEquivUpperConst_pos (q : ℝ) {c₁ : ℝ} (hc₁ : 0 < c₁) (t₀ : ℝ) :
    0 < weightEquivUpperConst q c₁ t₀ := by
  rw [weightEquivUpperConst_def]
  exact lt_max_of_lt_left (Real.rpow_pos_of_pos (lt_min zero_lt_one hc₁) (-q))

/-- Repaired explicit-constant weight equivalence for regular exhaustions bounded by `M₀` on
`{|t| < t₀}`. -/
theorem weightEquiv_of_isRegularExhaustion_of_bdd {h : ℝ → ℝ} {c₁ c₂ t₀ q M₀ : ℝ}
    (hh : IsRegularExhaustion h c₁ c₂ t₀) (hq : 0 ≤ q) (hM₀ : 0 ≤ M₀)
    (hbdd : ∀ t : ℝ, |t| < t₀ → h t ≤ M₀) (t : ℝ) :
    weightEquivLowerConst q c₂ M₀ * (1 + |t|) ^ (-q) ≤ exhaustionWeight h q t ∧
      exhaustionWeight h q t ≤ weightEquivUpperConst q c₁ t₀ * (1 + |t|) ^ (-q) := by
  obtain ⟨_, hh0, _, hc₁, hc₂, ht₀, htail⟩ := isRegularExhaustion_iff.mp hh
  rw [exhaustionWeight_apply, weightEquivLowerConst_def, weightEquivUpperConst_def]
  have hpos_t : 0 < 1 + |t| := by positivity
  have hpos_ht : 0 < 1 + h t := by linarith [hh0 t]
  have hqneg : -q ≤ 0 := neg_nonpos.mpr hq
  refine ⟨?_, ?_⟩
  · by_cases ht : t₀ ≤ |t|
    · have h1 : 1 + h t ≤ max 1 c₂ * (1 + |t|) := by
        have hle1 : 1 ≤ max 1 c₂ := le_max_left 1 c₂
        have hle2 : c₂ ≤ max 1 c₂ := le_max_right 1 c₂
        nlinarith [(htail t ht).2, abs_nonneg t]
      have h2 := Real.rpow_le_rpow_of_nonpos hpos_ht h1 hqneg
      rw [Real.mul_rpow (by positivity) hpos_t.le] at h2
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.rpow_nonneg hpos_t.le _)).trans h2
    · have h1 : 1 + h t ≤ (1 + M₀) * (1 + |t|) := by
        have hlt := hbdd t (not_le.mp ht)
        nlinarith [abs_nonneg t]
      have h2 := Real.rpow_le_rpow_of_nonpos hpos_ht h1 hqneg
      rw [Real.mul_rpow (by linarith) hpos_t.le] at h2
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Real.rpow_nonneg hpos_t.le _)).trans h2
  · by_cases ht : t₀ ≤ |t|
    · have hmpos : 0 < min 1 c₁ := lt_min zero_lt_one hc₁
      have h1 : min 1 c₁ * (1 + |t|) ≤ 1 + h t := by
        have hm1 : min 1 c₁ ≤ 1 := min_le_left 1 c₁
        have hm2 : min 1 c₁ ≤ c₁ := min_le_right 1 c₁
        nlinarith [(htail t ht).1, abs_nonneg t]
      have h2 := Real.rpow_le_rpow_of_nonpos (mul_pos hmpos hpos_t) h1 hqneg
      rw [Real.mul_rpow hmpos.le hpos_t.le] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hpos_t.le _))
    · have h1 : (1 + h t) ^ (-q) ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one
          (by linarith [hh0 t]) hqneg
      have h2 : (1 + t₀) ^ (-q) ≤ (1 + |t|) ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos hpos_t (by linarith [not_le.mp ht]) hqneg
      have h3 : 1 ≤ (1 + t₀) ^ q * (1 + |t|) ^ (-q) := by
        have hmul := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (show 0 ≤ 1 + t₀ by linarith) q)
        rwa [← Real.rpow_add (show 0 < 1 + t₀ by linarith), add_neg_cancel, Real.rpow_zero] at hmul
      exact h1.trans (h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg hpos_t.le _)))

/-- Repaired weight equivalence under `IsRegularExhaustion` and `IsLocallyBoundedExhaustion`. -/
theorem exists_weightEquiv_of_isRegularExhaustion_of_isLocallyBounded {h : ℝ → ℝ}
    {c₁ c₂ t₀ q : ℝ} (hh : IsRegularExhaustion h c₁ c₂ t₀) (hlb : IsLocallyBoundedExhaustion h)
    (hq : 0 ≤ q) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ t : ℝ,
      C₁ * (1 + |t|) ^ (-q) ≤ exhaustionWeight h q t ∧
        exhaustionWeight h q t ≤ C₂ * (1 + |t|) ^ (-q) := by
  obtain ⟨_, hh0, _, hc₁, _, ht₀, _⟩ := isRegularExhaustion_iff.mp hh
  have hlb' := isLocallyBoundedExhaustion_iff.mp hlb
  let M₀ : ℝ := sSup (h '' Set.Icc (-t₀) t₀)
  have hM₀0 : 0 ≤ M₀ := sSup_image_Icc_nonneg hh0 t₀
  refine ⟨weightEquivLowerConst q c₂ M₀, weightEquivLowerConst_pos q c₂ hM₀0,
    weightEquivUpperConst q c₁ t₀, weightEquivUpperConst_pos q hc₁ t₀,
    fun t ↦ weightEquiv_of_isRegularExhaustion_of_bdd hh hq hM₀0 (fun s hs ↦ ?_) t⟩
  exact le_csSup (hlb' t₀ ht₀) ⟨s, abs_le.mp hs.le, rfl⟩

/-- General metric comparison from a pointwise weight upper bound `w₂ t ≤ C * w₁ t` (`0 ≤ C`). -/
theorem weightedKolmogorovDist_le_mul_of_weight_le {h₁ h₂ : ℝ → ℝ} (hh₁ : ∀ t : ℝ, 0 ≤ h₁ t)
    (hh₂ : ∀ t : ℝ, 0 ≤ h₂ t) {q C : ℝ} (hq : 0 ≤ q) (hC : 0 ≤ C)
    (hw : ∀ t : ℝ, exhaustionWeight h₂ q t ≤ C * exhaustionWeight h₁ q t)
    {F G : ℝ → ℝ} (hF0 : ∀ t, 0 ≤ F t) (hF1 : ∀ t, F t ≤ 1)
    (hG0 : ∀ t, 0 ≤ G t) (hG1 : ∀ t, G t ≤ 1) :
    weightedKolmogorovDist h₂ q F G ≤ C * weightedKolmogorovDist h₁ q F G := by
  rw [weightedKolmogorovDist_le_iff hh₂ hq hF0 hF1 hG0 hG1]
  intro t
  calc exhaustionWeight h₂ q t * |F t - G t|
      ≤ (C * exhaustionWeight h₁ q t) * |F t - G t| :=
        mul_le_mul_of_nonneg_right (hw t) (abs_nonneg _)
    _ = C * (exhaustionWeight h₁ q t * |F t - G t|) := mul_assoc _ _ _
    _ ≤ C * weightedKolmogorovDist h₁ q F G :=
        mul_le_mul_of_nonneg_left
          (exhaustionWeight_mul_abs_sub_le_weightedKolmogorovDist hh₁ hq hF0 hF1 hG0 hG1 t) hC

private theorem mul_weightedKolmogorovDist_le_of_le_weight {h₁ h₂ : ℝ → ℝ}
    (hh₁ : ∀ t : ℝ, 0 ≤ h₁ t) (hh₂ : ∀ t : ℝ, 0 ≤ h₂ t) {q C : ℝ} (hq : 0 ≤ q) (hC : 0 < C)
    (hw : ∀ t : ℝ, C * exhaustionWeight h₁ q t ≤ exhaustionWeight h₂ q t)
    {F G : ℝ → ℝ} (hF0 : ∀ t, 0 ≤ F t) (hF1 : ∀ t, F t ≤ 1)
    (hG0 : ∀ t, 0 ≤ G t) (hG1 : ∀ t, G t ≤ 1) :
    C * weightedKolmogorovDist h₁ q F G ≤ weightedKolmogorovDist h₂ q F G := by
  have hw' : ∀ t : ℝ, exhaustionWeight h₁ q t ≤ C⁻¹ * exhaustionWeight h₂ q t := fun t ↦ by
    calc exhaustionWeight h₁ q t
        = C⁻¹ * (C * exhaustionWeight h₁ q t) := by
          rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
      _ ≤ C⁻¹ * exhaustionWeight h₂ q t := mul_le_mul_of_nonneg_left (hw t) (inv_nonneg.mpr hC.le)
  have hdist := weightedKolmogorovDist_le_mul_of_weight_le hh₂ hh₁ hq (inv_nonneg.mpr hC.le) hw'
    hF0 hF1 hG0 hG1
  calc C * weightedKolmogorovDist h₁ q F G
      ≤ C * (C⁻¹ * weightedKolmogorovDist h₂ q F G) := mul_le_mul_of_nonneg_left hdist hC.le
    _ = weightedKolmogorovDist h₂ q F G := by rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]

/-- Repaired metric equivalence between `weightedKolmogorovDist h q` and
`weightedKolmogorovDist abs q` on `[0, 1]`-valued functions under `IsRegularExhaustion` and
`IsLocallyBoundedExhaustion`. -/
theorem weightedKolmogorovDist_equiv_abs_of_isRegularExhaustion {h : ℝ → ℝ} {c₁ c₂ t₀ q : ℝ}
    (hh : IsRegularExhaustion h c₁ c₂ t₀) (hlb : IsLocallyBoundedExhaustion h) (hq : 0 ≤ q) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ F G : ℝ → ℝ,
      (∀ t, 0 ≤ F t) → (∀ t, F t ≤ 1) → (∀ t, 0 ≤ G t) → (∀ t, G t ≤ 1) →
      C₁ * weightedKolmogorovDist abs q F G ≤ weightedKolmogorovDist h q F G ∧
        weightedKolmogorovDist h q F G ≤ C₂ * weightedKolmogorovDist abs q F G := by
  obtain ⟨_, hh0, _⟩ := isRegularExhaustion_iff.mp hh
  obtain ⟨C₁, hC₁, C₂, hC₂, hw⟩ :=
    exists_weightEquiv_of_isRegularExhaustion_of_isLocallyBounded hh hlb hq
  have hw' : ∀ t : ℝ, C₁ * exhaustionWeight abs q t ≤ exhaustionWeight h q t ∧
      exhaustionWeight h q t ≤ C₂ * exhaustionWeight abs q t := fun t ↦ by
    simpa only [exhaustionWeight_apply] using hw t
  refine ⟨C₁, hC₁, C₂, hC₂, fun F G hF0 hF1 hG0 hG1 ↦ ⟨?_, ?_⟩⟩
  · exact mul_weightedKolmogorovDist_le_of_le_weight (fun _ ↦ abs_nonneg _) hh0 hq hC₁
      (fun t ↦ (hw' t).1) hF0 hF1 hG0 hG1
  · exact weightedKolmogorovDist_le_mul_of_weight_le (fun _ ↦ abs_nonneg _) hh0 hq hC₂.le
      (fun t ↦ (hw' t).2) hF0 hF1 hG0 hG1

/-- Measure-level repaired metric equivalence between `weightedKolmogorovMeasureDist h q` and
`weightedKolmogorovMeasureDist abs q`. -/
theorem weightedKolmogorovMeasureDist_equiv_abs_of_isRegularExhaustion {h : ℝ → ℝ}
    {c₁ c₂ t₀ q : ℝ} (hh : IsRegularExhaustion h c₁ c₂ t₀) (hlb : IsLocallyBoundedExhaustion h)
    (hq : 0 ≤ q) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ μ ν : Measure ℝ,
      C₁ * weightedKolmogorovMeasureDist abs q μ ν ≤ weightedKolmogorovMeasureDist h q μ ν ∧
        weightedKolmogorovMeasureDist h q μ ν ≤ C₂ * weightedKolmogorovMeasureDist abs q μ ν := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hdist⟩ :=
    weightedKolmogorovDist_equiv_abs_of_isRegularExhaustion hh hlb hq
  refine ⟨C₁, hC₁, C₂, hC₂, fun μ ν ↦ ?_⟩
  rw [weightedKolmogorovMeasureDist_def, weightedKolmogorovMeasureDist_def]
  exact hdist (cdf μ) (cdf ν) (cdf_nonneg μ) (cdf_le_one μ) (cdf_nonneg ν) (cdf_le_one ν)

end WeightEquivalence

/-! ### 4. Coarse Change of Exhaustion: Counterexamples and Sharp Repair -/

section CoarseMetricEquivalence

private lemma cdf_dirac_apply (a t : ℝ) :
    cdf (Measure.dirac a) t = if a ≤ t then 1 else 0 := by
  rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
  split_ifs with h
  · simp [Set.mem_Iic, h]
  · simp [Set.mem_Iic, h]

private lemma abs_cdf_dirac_sub {a b t : ℝ} (hab : a ≤ b) :
    |cdf (Measure.dirac a) t - cdf (Measure.dirac b) t| = if t ∈ Set.Ico a b then 1 else 0 := by
  rw [cdf_dirac_apply, cdf_dirac_apply]
  by_cases ha : a ≤ t <;> by_cases hb : b ≤ t
  · have hnot : t ∉ Set.Ico a b := fun h ↦ h.2.not_ge hb
    simp [ha, hb, hnot]
  · have hmem : t ∈ Set.Ico a b := ⟨ha, lt_of_not_ge hb⟩
    simp [ha, hb, hmem]
  · have hnotb : ¬ b ≤ t := fun h ↦ ha (hab.trans h)
    have hnot : t ∉ Set.Ico a b := fun h ↦ ha h.1
    simp [ha, hnotb, hnot]
  · have hnot : t ∉ Set.Ico a b := fun h ↦ ha h.1
    simp [ha, hb, hnot]

/-- Case 1 counterexample (a) to coarse metric equivalence without local boundedness:
`unboundedNearZeroExhaustion` and `abs` satisfy `AsympInf ... abs` (with `a₁ = a₂ = 1`,
`b₁ = b₂ = 0`, `t₀ = 1`) and `Tendsto ... (cocompact ℝ) atTop`, yet both pointwise weight
equivalence and `weightedKolmogorovDist` equivalence fail on `IsCdf`. -/
theorem not_weight_or_metric_equiv_unboundedNearZeroExhaustion {q : ℝ} (hq : 0 < q) :
    AsympInf unboundedNearZeroExhaustion abs ∧
      (¬ ∃ C₁ > 0, ∀ t : ℝ,
        C₁ * exhaustionWeight abs q t ≤ exhaustionWeight unboundedNearZeroExhaustion q t) ∧
      ¬ ∃ C₁ > 0, ∀ F G : ℝ → ℝ, IsCdf F → IsCdf G →
        C₁ * weightedKolmogorovDist abs q F G ≤
          weightedKolmogorovDist unboundedNearZeroExhaustion q F G := by
  refine ⟨isRegularExhaustion_unboundedNearZeroExhaustion.asympInf,
    not_weight_equiv_unboundedNearZeroExhaustion hq, ?_⟩
  rintro ⟨C₁, hC₁, hmet⟩
  let T : ℝ := C₁⁻¹ * (2 : ℝ) ^ q
  obtain ⟨M, hM⟩ := (tendsto_rpow_atTop hq).eventually (eventually_gt_atTop T)
    |>.exists_forall_of_atTop
  let K : ℝ := max M 2
  have hK2 : 2 ≤ K := le_max_right M 2
  have hKM : M ≤ K := le_max_left M 2
  have hKpos : 0 < K := by linarith
  let ε : ℝ := K⁻¹
  have hεpos : 0 < ε := inv_pos.mpr hKpos
  have hεlt : ε < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let F : ℝ → ℝ := cdf (Measure.dirac (ε / 2))
  let G : ℝ → ℝ := cdf (Measure.dirac ε)
  have hle : ε / 2 ≤ ε := by linarith
  have hF0 : F (ε / 2) = 1 := by simp [F]
  have hG0 : G (ε / 2) = 0 := by simp [G, hεpos]
  have hd_abs : (2 : ℝ) ^ (-q) ≤ weightedKolmogorovDist abs q F G := by
    have h1 : exhaustionWeight abs q (ε / 2) * |F (ε / 2) - G (ε / 2)| ≤
        weightedKolmogorovDist abs q F G :=
      exhaustionWeight_mul_abs_sub_le_weightedKolmogorovDist (h := abs) (fun _ ↦ abs_nonneg _)
        hq.le (F := F) (G := G) (cdf_nonneg _) (cdf_le_one _) (cdf_nonneg _) (cdf_le_one _)
        (ε / 2)
    rw [hF0, hG0, sub_zero, abs_one, mul_one, exhaustionWeight_apply,
      abs_of_pos (half_pos hεpos)] at h1
    have h2 : (2 : ℝ) ^ (-q) ≤ (1 + ε / 2) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hq.le)
    exact h2.trans h1
  have hd_u : weightedKolmogorovDist unboundedNearZeroExhaustion q F G ≤ (1 + K) ^ (-q) := by
    rw [weightedKolmogorovDist_le_iff unboundedNearZeroExhaustion_nonneg hq.le
      (cdf_nonneg _) (cdf_le_one _) (cdf_nonneg _) (cdf_le_one _)]
    intro t
    have hdiff : |F t - G t| = if t ∈ Set.Ico (ε / 2) ε then 1 else 0 := abs_cdf_dirac_sub hle
    rw [hdiff]
    split_ifs with ht
    · rw [mul_one, exhaustionWeight_apply]
      have htpos : 0 < t := lt_of_lt_of_le (half_pos hεpos) ht.1
      rw [unboundedNearZeroExhaustion_of_pos_lt_one htpos (ht.2.trans hεlt)]
      have hK_le : K ≤ t⁻¹ := by
        have ht_le : t ≤ K⁻¹ := ht.2.le
        rw [← inv_inv K]
        exact inv_anti₀ htpos ht_le
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hq.le)
    · rw [mul_zero]
      exact Real.rpow_nonneg (by positivity) (-q)
  have hCmet := hmet F G (isCdf_cdf _) (isCdf_cdf _)
  have hlt : (1 + K) ^ (-q) < C₁ * (2 : ℝ) ^ (-q) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg zero_le_two]
    have hpow : T < (1 + K) ^ q :=
      (hM K hKM).trans (Real.rpow_lt_rpow hKpos.le (by linarith) hq)
    have hTpos : 0 < C₁⁻¹ * (2 : ℝ) ^ q :=
      mul_pos (inv_pos.mpr hC₁) (Real.rpow_pos_of_pos zero_lt_two q)
    have hinv := (inv_lt_inv₀ (Real.rpow_pos_of_pos (by linarith) q) hTpos).mpr hpow
    rw [mul_inv, inv_inv] at hinv
    linarith
  linarith [mul_le_mul_of_nonneg_left hd_abs hC₁.le]

/-- Case 1 counterexample (b): even when both `h₁` and `h₂` are continuous regular exhaustions
satisfying `1 * h₁ t - 0 ≤ h₂ t ≤ 1 * h₁ t + 0` for `|t| ≥ 1`, neither `C₁` nor `C₂` in weight
or metric equivalence can depend solely on `(a₁, a₂, b₁, b₂, q, t₀)`. -/
theorem not_metric_equiv_const_indep_of_continuous {q C₁ C₂ : ℝ} (hq : 0 < q) (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) :
    (∃ h₁ h₂ : ℝ → ℝ, Continuous h₁ ∧ Continuous h₂ ∧
        IsRegularExhaustion h₁ 1 1 1 ∧ IsRegularExhaustion h₂ 1 1 1 ∧
        (∀ t : ℝ, 1 ≤ |t| → 1 * h₁ t - 0 ≤ h₂ t ∧ h₂ t ≤ 1 * h₁ t + 0) ∧
        ¬ (C₁ * exhaustionWeight h₁ q 0 ≤ exhaustionWeight h₂ q 0) ∧
        ∃ F G : ℝ → ℝ, IsCdf F ∧ IsCdf G ∧
          ¬ (C₁ * weightedKolmogorovDist h₁ q F G ≤ weightedKolmogorovDist h₂ q F G)) ∧
      (∃ h₁ h₂ : ℝ → ℝ, Continuous h₁ ∧ Continuous h₂ ∧
        IsRegularExhaustion h₁ 1 1 1 ∧ IsRegularExhaustion h₂ 1 1 1 ∧
        (∀ t : ℝ, 1 ≤ |t| → 1 * h₁ t - 0 ≤ h₂ t ∧ h₂ t ≤ 1 * h₁ t + 0) ∧
        ¬ (exhaustionWeight h₂ q 0 ≤ C₂ * exhaustionWeight h₁ q 0) ∧
        ∃ F G : ℝ → ℝ, IsCdf F ∧ IsCdf G ∧
          ¬ (weightedKolmogorovDist h₂ q F G ≤ C₂ * weightedKolmogorovDist h₁ q F G)) := by
  let F : ℝ → ℝ := cdf (Measure.dirac (0 : ℝ))
  let G : ℝ → ℝ := cdf (Measure.dirac (1 / 2 : ℝ))
  have hF0 : F 0 = 1 := by simp [F]
  have hG0 : G 0 = 0 := by simp [G]
  have hd_abs : 1 ≤ weightedKolmogorovDist abs q F G := by
    have h1 := exhaustionWeight_mul_abs_sub_le_weightedKolmogorovDist (h := abs)
      (fun _ ↦ abs_nonneg _) hq.le (F := F) (G := G) (cdf_nonneg _) (cdf_le_one _)
      (cdf_nonneg _) (cdf_le_one _) 0
    simpa only [hF0, hG0, sub_zero, abs_one, mul_one, exhaustionWeight_apply, abs_zero,
      add_zero, Real.one_rpow, one_mul] using h1
  have h_bump_dist : ∀ K : ℝ, 0 ≤ K →
      weightedKolmogorovDist (bumpExhaustion K) q F G ≤ (1 + K / 2) ^ (-q) := by
    intro K hK
    rw [weightedKolmogorovDist_le_iff (bumpExhaustion_nonneg K) hq.le
      (cdf_nonneg _) (cdf_le_one _) (cdf_nonneg _) (cdf_le_one _)]
    intro t
    have hdiff : |F t - G t| = if t ∈ Set.Ico (0 : ℝ) (1 / 2) then 1 else 0 :=
      abs_cdf_dirac_sub (by norm_num)
    rw [hdiff]
    split_ifs with ht
    · rw [mul_one, exhaustionWeight_apply]
      have hK2 : K / 2 ≤ bumpExhaustion K t := by
        rw [bumpExhaustion_apply, abs_of_nonneg ht.1]
        have h1t : 1 / 2 ≤ 1 - t := by linarith [ht.2]
        exact le_max_of_le_right (by linarith [mul_le_mul_of_nonneg_left h1t hK])
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr hq.le)
    · rw [mul_zero]
      exact Real.rpow_nonneg (by linarith [bumpExhaustion_nonneg K t]) (-q)
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM⟩ := (tendsto_rpow_atTop hq).eventually (eventually_gt_atTop C₁⁻¹)
      |>.exists_forall_of_atTop
    let K : ℝ := 2 * max M 1
    have hKnonneg : 0 ≤ K := by linarith [le_max_right M (1 : ℝ)]
    have hK2ge : M ≤ K / 2 := by linarith [le_max_left M (1 : ℝ)]
    have hKge : M ≤ K := by linarith
    have hlt0 : (1 + K) ^ (-q) < C₁ := by
      rw [Real.rpow_neg (by linarith), inv_lt_comm₀ (Real.rpow_pos_of_pos (by linarith) q) hC₁]
      exact (hM K hKge).trans (Real.rpow_lt_rpow (by linarith [le_max_right M (1 : ℝ)])
        (by linarith) hq)
    have hlt2 : (1 + K / 2) ^ (-q) < C₁ := by
      rw [Real.rpow_neg (by linarith), inv_lt_comm₀ (Real.rpow_pos_of_pos (by linarith) q) hC₁]
      exact (hM (K / 2) hK2ge).trans (Real.rpow_lt_rpow (by linarith [le_max_right M (1 : ℝ)])
        (by linarith) hq)
    refine ⟨abs, bumpExhaustion K, continuous_abs, continuous_bumpExhaustion K,
      isRegularExhaustion_abs, isRegularExhaustion_bumpExhaustion hKnonneg, fun t ht ↦ ?_,
      ?_, F, G, isCdf_cdf _, isCdf_cdf _, ?_⟩
    · rw [bumpExhaustion_eq_abs_of_one_le hKnonneg ht, one_mul, sub_zero, add_zero]
      exact ⟨le_rfl, le_rfl⟩
    · rw [exhaustionWeight_apply, exhaustionWeight_apply, abs_zero, add_zero, Real.one_rpow,
        mul_one, bumpExhaustion_zero hKnonneg]
      exact hlt0.not_ge
    · have := h_bump_dist K hKnonneg
      linarith [mul_le_mul_of_nonneg_left hd_abs hC₁.le]
  · obtain ⟨M, hM⟩ := (tendsto_rpow_atTop hq).eventually (eventually_gt_atTop C₂)
      |>.exists_forall_of_atTop
    let K : ℝ := 2 * max M 1
    have hKnonneg : 0 ≤ K := by linarith [le_max_right M (1 : ℝ)]
    have hK2ge : M ≤ K / 2 := by linarith [le_max_left M (1 : ℝ)]
    have hKge : M ≤ K := by linarith
    have hlt0 : C₂ * (1 + K) ^ (-q) < 1 := by
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv,
        div_lt_one (Real.rpow_pos_of_pos (by linarith) q)]
      exact (hM K hKge).trans (Real.rpow_lt_rpow (by linarith [le_max_right M (1 : ℝ)])
        (by linarith) hq)
    have hlt2 : C₂ * (1 + K / 2) ^ (-q) < 1 := by
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv,
        div_lt_one (Real.rpow_pos_of_pos (by linarith) q)]
      exact (hM (K / 2) hK2ge).trans (Real.rpow_lt_rpow (by linarith [le_max_right M (1 : ℝ)])
        (by linarith) hq)
    refine ⟨bumpExhaustion K, abs, continuous_bumpExhaustion K, continuous_abs,
      isRegularExhaustion_bumpExhaustion hKnonneg, isRegularExhaustion_abs, fun t ht ↦ ?_,
      ?_, F, G, isCdf_cdf _, isCdf_cdf _, ?_⟩
    · rw [bumpExhaustion_eq_abs_of_one_le hKnonneg ht, one_mul, sub_zero, add_zero]
      exact ⟨le_rfl, le_rfl⟩
    · rw [exhaustionWeight_apply, exhaustionWeight_apply, abs_zero, add_zero, Real.one_rpow,
        bumpExhaustion_zero hKnonneg]
      exact hlt0.not_ge
    · have := mul_le_mul_of_nonneg_left (h_bump_dist K hKnonneg) hC₂.le
      linarith

/-- Divergence `h₁ → ∞` along `cocompact ℝ` transfers across `AsympInf h₂ h₁`. -/
theorem AsympInf.tendsto_cocompact {h₁ h₂ : ℝ → ℝ} (ha : AsympInf h₂ h₁)
    (ht₁ : Tendsto h₁ (cocompact ℝ) atTop) :
    Tendsto h₂ (cocompact ℝ) atTop := by
  obtain ⟨a₁, ha₁, _, _, b₁, _, _, _, t₀, _, htail⟩ := asympInf_iff.mp ha
  have ht_lin : Tendsto (fun t : ℝ ↦ a₁ * h₁ t - b₁) (cocompact ℝ) atTop :=
    (ht₁.const_mul_atTop ha₁).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ ht_lin
  filter_upwards [tendsto_abs_cocompact_atTop.eventually (eventually_ge_atTop t₀)] with t ht
  exact (htail t ht).1

/-- Repaired pointwise weight equivalence under `AsympInf h₂ h₁`, nonnegativity, and
`IsLocallyBoundedExhaustion` on both exhaustions. -/
theorem weight_equiv_of_asympInf {h₁ h₂ : ℝ → ℝ} (ha : AsympInf h₂ h₁) (hh₁ : ∀ t : ℝ, 0 ≤ h₁ t)
    (hh₂ : ∀ t : ℝ, 0 ≤ h₂ t) (hlb₁ : IsLocallyBoundedExhaustion h₁)
    (hlb₂ : IsLocallyBoundedExhaustion h₂) {q : ℝ} (hq : 0 ≤ q) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ t : ℝ,
      C₁ * exhaustionWeight h₁ q t ≤ exhaustionWeight h₂ q t ∧
        exhaustionWeight h₂ q t ≤ C₂ * exhaustionWeight h₁ q t := by
  obtain ⟨a₁, ha₁, a₂, _, b₁, hb₁, b₂, hb₂, t₀, ht₀, htail⟩ := asympInf_iff.mp ha
  have hlb₁' := isLocallyBoundedExhaustion_iff.mp hlb₁
  have hlb₂' := isLocallyBoundedExhaustion_iff.mp hlb₂
  let M₁ : ℝ := sSup (h₁ '' Set.Icc (-t₀) t₀)
  let M₂ : ℝ := sSup (h₂ '' Set.Icc (-t₀) t₀)
  have hM₁ : 0 ≤ M₁ := sSup_image_Icc_nonneg hh₁ t₀
  have hM₂ : 0 ≤ M₂ := sSup_image_Icc_nonneg hh₂ t₀
  let β : ℝ := max (max (1 + b₂) a₂) (1 + M₂)
  have hβpos : 0 < β := by positivity
  let α : ℝ := min (min (min 1 (a₁ / 2)) (1 + 2 * b₁ / a₁)⁻¹) (1 + M₁)⁻¹
  have hαpos : 0 < α := by
    refine lt_min (lt_min (lt_min zero_lt_one (half_pos ha₁)) ?_) ?_
    · exact inv_pos.mpr (by positivity)
    · exact inv_pos.mpr (by linarith)
  refine ⟨β ^ (-q), Real.rpow_pos_of_pos hβpos (-q),
    α ^ (-q), Real.rpow_pos_of_pos hαpos (-q), fun t ↦ ?_⟩
  have h1pos : 0 < 1 + h₁ t := by linarith [hh₁ t]
  have h2pos : 0 < 1 + h₂ t := by linarith [hh₂ t]
  have hqneg : -q ≤ 0 := neg_nonpos.mpr hq
  rw [exhaustionWeight_apply, exhaustionWeight_apply]
  refine ⟨?_, ?_⟩
  · have hup : 1 + h₂ t ≤ β * (1 + h₁ t) := by
      by_cases ht : t₀ ≤ |t|
      · have hle1 : 1 + b₂ ≤ β := (le_max_left _ _).trans (le_max_left _ _)
        have hle2 : a₂ ≤ β := (le_max_right _ _).trans (le_max_left _ _)
        nlinarith [(htail t ht).2, hh₁ t]
      · have hle : h₂ t ≤ M₂ := le_csSup (hlb₂' t₀ ht₀) ⟨t, abs_le.mp (not_le.mp ht).le, rfl⟩
        have hle3 : 1 + M₂ ≤ β := le_max_right _ _
        nlinarith [hh₁ t]
    have hpow := Real.rpow_le_rpow_of_nonpos h2pos hup hqneg
    rwa [Real.mul_rpow hβpos.le h1pos.le] at hpow
  · have hlow : α * (1 + h₁ t) ≤ 1 + h₂ t := by
      by_cases ht : t₀ ≤ |t|
      · by_cases hcut : 2 * b₁ / a₁ ≤ h₁ t
        · have hbd : b₁ ≤ (a₁ / 2) * h₁ t := by
            have hmul := mul_le_mul_of_nonneg_left hcut ha₁.le
            have hcancel : a₁ * (2 * b₁ / a₁) = 2 * b₁ := mul_div_cancel₀ _ ha₁.ne'
            linarith
          have h2 : 1 + (a₁ / 2) * h₁ t ≤ 1 + h₂ t := by linarith [(htail t ht).1]
          have hα1 : α ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
          have hα2 : α ≤ a₁ / 2 :=
            (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
          nlinarith [hh₁ t]
        · have hlt : h₁ t < 2 * b₁ / a₁ := not_le.mp hcut
          have hden : 0 < 1 + 2 * b₁ / a₁ := by positivity
          have hα3 : α ≤ (1 + 2 * b₁ / a₁)⁻¹ := (min_le_left _ _).trans (min_le_right _ _)
          have hinv1 : α * (1 + h₁ t) ≤ (1 + 2 * b₁ / a₁)⁻¹ * (1 + 2 * b₁ / a₁) :=
            mul_le_mul hα3 (by linarith) h1pos.le (by positivity)
          rw [inv_mul_cancel₀ hden.ne'] at hinv1
          linarith [hh₂ t]
      · have hle : h₁ t ≤ M₁ := le_csSup (hlb₁' t₀ ht₀) ⟨t, abs_le.mp (not_le.mp ht).le, rfl⟩
        have hα4 : α ≤ (1 + M₁)⁻¹ := min_le_right _ _
        have hinv2 : α * (1 + h₁ t) ≤ (1 + M₁)⁻¹ * (1 + M₁) :=
          mul_le_mul hα4 (by linarith) h1pos.le (by positivity)
        rw [inv_mul_cancel₀ (by linarith)] at hinv2
        linarith [hh₂ t]
    have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hαpos h1pos) hlow hqneg
    rwa [Real.mul_rpow hαpos.le h1pos.le] at hpow

/-- Repaired metric equivalence for `weightedKolmogorovDist` on `[0, 1]`-valued functions under
`AsympInf h₂ h₁`, nonnegativity, and `IsLocallyBoundedExhaustion` on both exhaustions. -/
theorem weightedKolmogorovDist_equiv_of_asympInf {h₁ h₂ : ℝ → ℝ} (ha : AsympInf h₂ h₁)
    (hh₁ : ∀ t : ℝ, 0 ≤ h₁ t) (hh₂ : ∀ t : ℝ, 0 ≤ h₂ t)
    (hlb₁ : IsLocallyBoundedExhaustion h₁) (hlb₂ : IsLocallyBoundedExhaustion h₂)
    {q : ℝ} (hq : 0 ≤ q) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ F G : ℝ → ℝ,
      (∀ t, 0 ≤ F t) → (∀ t, F t ≤ 1) → (∀ t, 0 ≤ G t) → (∀ t, G t ≤ 1) →
      C₁ * weightedKolmogorovDist h₁ q F G ≤ weightedKolmogorovDist h₂ q F G ∧
        weightedKolmogorovDist h₂ q F G ≤ C₂ * weightedKolmogorovDist h₁ q F G := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hw⟩ := weight_equiv_of_asympInf ha hh₁ hh₂ hlb₁ hlb₂ hq
  refine ⟨C₁, hC₁, C₂, hC₂, fun F G hF0 hF1 hG0 hG1 ↦ ⟨?_, ?_⟩⟩
  · exact mul_weightedKolmogorovDist_le_of_le_weight hh₁ hh₂ hq hC₁ (fun t ↦ (hw t).1)
      hF0 hF1 hG0 hG1
  · exact weightedKolmogorovDist_le_mul_of_weight_le hh₁ hh₂ hq hC₂.le (fun t ↦ (hw t).2)
      hF0 hF1 hG0 hG1

/-- Measure-level repaired metric equivalence for `weightedKolmogorovMeasureDist` under
`AsympInf h₂ h₁`, nonnegativity, and `IsLocallyBoundedExhaustion` on both exhaustions. -/
theorem weightedKolmogorovMeasureDist_equiv_of_asympInf {h₁ h₂ : ℝ → ℝ} (ha : AsympInf h₂ h₁)
    (hh₁ : ∀ t : ℝ, 0 ≤ h₁ t) (hh₂ : ∀ t : ℝ, 0 ≤ h₂ t)
    (hlb₁ : IsLocallyBoundedExhaustion h₁) (hlb₂ : IsLocallyBoundedExhaustion h₂)
    {q : ℝ} (hq : 0 ≤ q) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ μ ν : Measure ℝ,
      C₁ * weightedKolmogorovMeasureDist h₁ q μ ν ≤ weightedKolmogorovMeasureDist h₂ q μ ν ∧
        weightedKolmogorovMeasureDist h₂ q μ ν ≤ C₂ * weightedKolmogorovMeasureDist h₁ q μ ν := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hdist⟩ :=
    weightedKolmogorovDist_equiv_of_asympInf ha hh₁ hh₂ hlb₁ hlb₂ hq
  refine ⟨C₁, hC₁, C₂, hC₂, fun μ ν ↦ ?_⟩
  rw [weightedKolmogorovMeasureDist_def, weightedKolmogorovMeasureDist_def]
  exact hdist (cdf μ) (cdf ν) (cdf_nonneg μ) (cdf_le_one μ) (cdf_nonneg ν) (cdf_le_one ν)

end CoarseMetricEquivalence

end Papers.arxiv_2601_04490
