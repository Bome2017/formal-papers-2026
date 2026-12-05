module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Attila Lovas and Marcell Tukora,
"Robust Nonparametric Methods for α-Mixing Sequences via Median-of-Means",
arXiv:2610.15974 (v1), https://arxiv.org/abs/2610.15974. Original paper copyright
(c) 2026 Attila Lovas and Marcell Tukora, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Probability.Decision.RiskMeasure

/-!
# Rockafellar–Uryasev Subgradient Bracketing and Variational Formula

Formalizes Lemma 5.3 (`lem:RU`) of `arXiv:2610.15974v1`: subgradient bracketing of the
Rockafellar–Uryasev objective around any $\alpha$-quantile, attainment of Expected Shortfall
($\mathrm{CVaR}_\alpha$) on any interval $[a, b]$ containing $q_\alpha$, and quadratic upper
bounds under local CDF Lipschitz regularity.

## Main declarations

* `Papers.«arxiv-2610.15974».rockafellarUryasevObj_sub_bounds`
* `Papers.«arxiv-2610.15974».sInf_rockafellarUryasevObj_Icc_eq_expectedShortfall`
* `Papers.«arxiv-2610.15974».rockafellarUryasevObj_sub_valueAtRisk_le_sq`

## Source correspondence

Corresponds to `MoM.tex` (`arXiv:2610.15974v1`), Section 5.1
(`\label{lem:RU}`).

-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

section RockafellarUryasevBracketing

private lemma posPart_sub_lower_upper_of_ge (x c ξ : ℝ) (hc : ξ ≤ c) :
    max (x - ξ) 0 - (c - ξ) * (Set.Ioi ξ).indicator (fun _ ↦ (1 : ℝ)) x ≤ max (x - c) 0 ∧
      max (x - c) 0 ≤ max (x - ξ) 0 - (c - ξ) * (Set.Ioi c).indicator (fun _ ↦ (1 : ℝ)) x := by
  constructor
  · by_cases hxξ : ξ < x
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hxξ), mul_one,
        max_eq_left (by linarith : 0 ≤ x - ξ)]
      exact (by ring : x - ξ - (c - ξ) = x - c).trans_le (le_max_left _ _)
    · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hxξ), mul_zero, sub_zero,
        max_eq_right (by linarith : x - ξ ≤ 0), max_eq_right (by linarith : x - c ≤ 0)]
  · by_cases hxc : c < x
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hxc), mul_one,
        max_eq_left (by linarith : 0 ≤ x - c), max_eq_left (by linarith : 0 ≤ x - ξ)]
      linarith
    · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hxc), mul_zero, sub_zero,
        max_eq_right (by linarith : x - c ≤ 0)]
      exact le_max_right _ _

private lemma posPart_sub_lower_upper_of_le (x c ξ : ℝ) (hc : c ≤ ξ) :
    max (x - ξ) 0 + (ξ - c) * (Set.Ici ξ).indicator (fun _ ↦ (1 : ℝ)) x ≤ max (x - c) 0 ∧
      max (x - c) 0 ≤ max (x - ξ) 0 - (c - ξ) * (Set.Ioi c).indicator (fun _ ↦ (1 : ℝ)) x := by
  constructor
  · by_cases hxξ : ξ ≤ x
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hxξ), mul_one,
        max_eq_left (by linarith : 0 ≤ x - ξ), max_eq_left (by linarith : 0 ≤ x - c)]
      linarith
    · rw [Set.indicator_of_notMem (Set.mem_Ici.not.mpr hxξ), mul_zero, add_zero,
        max_eq_right (by linarith : x - ξ ≤ 0)]
      exact le_max_right _ _
  · by_cases hxc : c < x
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hxc), mul_one,
        max_eq_left (by linarith : 0 ≤ x - c)]
      have h1 : x - ξ ≤ max (x - ξ) 0 := le_max_left _ _
      linarith
    · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hxc), mul_zero, sub_zero,
        max_eq_right (by linarith : x - c ≤ 0)]
      exact le_max_right _ _

private lemma measureReal_Ici_eq_one_sub_Iio (ν : Measure ℝ) [IsProbabilityMeasure ν] (ξ : ℝ) :
    ν.real (Set.Ici ξ) = 1 - ν.real (Set.Iio ξ) := by
  rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]

/-- Two-sided Rockafellar–Uryasev subgradient bracketing around any `α`-quantile `ξ` of a Borel
probability measure `ν` with finite first moment (`ν.real (Set.Iio ξ) ≤ α ≤ ν.real (Set.Iic ξ)`):
for every `c : ℝ`,
`0 ≤ rockafellarUryasevObj ν α c - rockafellarUryasevObj ν α ξ ≤ |c - ξ| * |cdf ν c - α| / (1 - α)`.
-/
theorem rockafellarUryasevObj_sub_bounds {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable id ν) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {ξ : ℝ}
    (hξ_lo : ν.real (Set.Iio ξ) ≤ α) (hξ_hi : α ≤ ν.real (Set.Iic ξ)) (c : ℝ) :
    0 ≤ rockafellarUryasevObj ν α c - rockafellarUryasevObj ν α ξ ∧
      rockafellarUryasevObj ν α c - rockafellarUryasevObj ν α ξ ≤
        |c - ξ| * |cdf ν c - α| / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hcall_c : Integrable (fun x ↦ max (x - c) 0) ν := by
    simpa only [callPayoff_def] using integrable_callPayoff_of_integrable_id hν c
  have hcall_ξ : Integrable (fun x ↦ max (x - ξ) 0) ν := by
    simpa only [callPayoff_def] using integrable_callPayoff_of_integrable_id hν ξ
  have hind_Ioi_c : Integrable ((Set.Ioi c).indicator (fun _ : ℝ ↦ (1 : ℝ))) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hind_Ioi_ξ : Integrable ((Set.Ioi ξ).indicator (fun _ : ℝ ↦ (1 : ℝ))) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hind_Ici_ξ : Integrable ((Set.Ici ξ).indicator (fun _ : ℝ ↦ (1 : ℝ))) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  have hdiff : rockafellarUryasevObj ν α c - rockafellarUryasevObj ν α ξ =
      (c - ξ) + (1 - α)⁻¹ * (∫ x, max (x - c) 0 ∂ν - ∫ x, max (x - ξ) 0 ∂ν) := by
    rw [rockafellarUryasevObj_apply, rockafellarUryasevObj_apply]; ring
  have hupper_raw : rockafellarUryasevObj ν α c - rockafellarUryasevObj ν α ξ ≤
      (c - ξ) * (cdf ν c - α) / (1 - α) := by
    have hpt : ∀ x, max (x - c) 0 ≤
        max (x - ξ) 0 - (c - ξ) * (Set.Ioi c).indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
      rcases le_total ξ c with hle | hge
      · exact (posPart_sub_lower_upper_of_ge x c ξ hle).2
      · exact (posPart_sub_lower_upper_of_le x c ξ hge).2
    have hint_le : ∫ x, max (x - c) 0 ∂ν ≤
        ∫ x, max (x - ξ) 0 ∂ν - (c - ξ) * (1 - cdf ν c) := by
      refine (integral_mono hcall_c (hcall_ξ.sub (hind_Ioi_c.const_mul (c - ξ))) hpt).trans_eq ?_
      change ∫ x, (max (x - ξ) 0 - (c - ξ) * (Set.Ioi c).indicator (fun _ ↦ (1 : ℝ)) x) ∂ν = _
      rw [integral_sub hcall_ξ (hind_Ioi_c.const_mul (c - ξ)), integral_const_mul,
        integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
        Measure.measureReal_Ioi_eq_one_sub_cdf]
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : ∫ x, max (x - c) 0 ∂ν - ∫ x, max (x - ξ) 0 ∂ν ≤ -(c - ξ) * (1 - cdf ν c))
      (inv_nonneg.mpr h1α.le)
    rw [hdiff]
    have hident : (c - ξ) + (1 - α)⁻¹ * (-(c - ξ) * (1 - cdf ν c)) =
        (c - ξ) * (cdf ν c - α) / (1 - α) := by
      field_simp [h1α.ne']; ring
    linarith
  have hupper : rockafellarUryasevObj ν α c - rockafellarUryasevObj ν α ξ ≤
      |c - ξ| * |cdf ν c - α| / (1 - α) :=
    hupper_raw.trans <| div_le_div_of_nonneg_right
      ((le_abs_self ((c - ξ) * (cdf ν c - α))).trans_eq (abs_mul _ _)) h1α.le
  refine ⟨?_, hupper⟩
  rcases le_total ξ c with hle | hge
  · have hpt : ∀ x,
        max (x - ξ) 0 - (c - ξ) * (Set.Ioi ξ).indicator (fun _ ↦ (1 : ℝ)) x ≤ max (x - c) 0 :=
      fun x ↦ (posPart_sub_lower_upper_of_ge x c ξ hle).1
    have hint_ge : ∫ x, max (x - ξ) 0 ∂ν - (c - ξ) * (1 - cdf ν ξ) ≤ ∫ x, max (x - c) 0 ∂ν := by
      have heq_int : ∫ x, max (x - ξ) 0 ∂ν - (c - ξ) * (1 - cdf ν ξ) =
          ∫ x, (max (x - ξ) 0 - (c - ξ) * (Set.Ioi ξ).indicator (fun _ ↦ (1 : ℝ)) x) ∂ν := by
        rw [integral_sub hcall_ξ (hind_Ioi_ξ.const_mul (c - ξ)), integral_const_mul,
          integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
          Measure.measureReal_Ioi_eq_one_sub_cdf]
      exact heq_int.trans_le
        (integral_mono (hcall_ξ.sub (hind_Ioi_ξ.const_mul (c - ξ))) hcall_c hpt)
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : -(c - ξ) * (1 - cdf ν ξ) ≤ ∫ x, max (x - c) 0 ∂ν - ∫ x, max (x - ξ) 0 ∂ν)
      (inv_nonneg.mpr h1α.le)
    have hident : (c - ξ) + (1 - α)⁻¹ * (-(c - ξ) * (1 - cdf ν ξ)) =
        (c - ξ) * (cdf ν ξ - α) / (1 - α) := by
      field_simp [h1α.ne']; ring
    have hFξ : α ≤ cdf ν ξ := by rwa [cdf_eq_real]
    have hnn : 0 ≤ (c - ξ) * (cdf ν ξ - α) / (1 - α) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hFξ)) h1α.le
    rw [hdiff]; linarith
  · have hpt : ∀ x,
        max (x - ξ) 0 + (ξ - c) * (Set.Ici ξ).indicator (fun _ ↦ (1 : ℝ)) x ≤ max (x - c) 0 :=
      fun x ↦ (posPart_sub_lower_upper_of_le x c ξ hge).1
    have hint_ge : ∫ x, max (x - ξ) 0 ∂ν + (ξ - c) * (1 - ν.real (Set.Iio ξ)) ≤
        ∫ x, max (x - c) 0 ∂ν := by
      have heq_int : ∫ x, max (x - ξ) 0 ∂ν + (ξ - c) * (1 - ν.real (Set.Iio ξ)) =
          ∫ x, (max (x - ξ) 0 + (ξ - c) * (Set.Ici ξ).indicator (fun _ ↦ (1 : ℝ)) x) ∂ν := by
        rw [integral_add hcall_ξ (hind_Ici_ξ.const_mul (ξ - c)), integral_const_mul,
          integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one,
          measureReal_Ici_eq_one_sub_Iio]
      exact heq_int.trans_le
        (integral_mono (hcall_ξ.add (hind_Ici_ξ.const_mul (ξ - c))) hcall_c hpt)
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : (ξ - c) * (1 - ν.real (Set.Iio ξ)) ≤
        ∫ x, max (x - c) 0 ∂ν - ∫ x, max (x - ξ) 0 ∂ν)
      (inv_nonneg.mpr h1α.le)
    have hident : (c - ξ) + (1 - α)⁻¹ * ((ξ - c) * (1 - ν.real (Set.Iio ξ))) =
        (ξ - c) * (α - ν.real (Set.Iio ξ)) / (1 - α) := by
      field_simp [h1α.ne']; ring
    have hnn : 0 ≤ (ξ - c) * (α - ν.real (Set.Iio ξ)) / (1 - α) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr hξ_lo)) h1α.le
    rw [hdiff]; linarith

/-- Every `valueAtRisk ν α` at an interior level `α ∈ (0, 1)` satisfies the two-sided `α`-quantile
characterization `ν.real (Set.Iio (valueAtRisk ν α)) ≤ α ∧ α ≤ cdf ν (valueAtRisk ν α)`. -/
theorem isAlphaQuantile_valueAtRisk (ν : Measure ℝ) [IsProbabilityMeasure ν] {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ν.real (Set.Iio (valueAtRisk ν α)) ≤ α ∧ α ≤ cdf ν (valueAtRisk ν α) := by
  rw [valueAtRisk_apply]
  exact ⟨ν.measureReal_Iio_quantile_le hα.1, ν.le_cdf_quantile hα.2⟩

/-- Any two `α`-quantiles of an integrable probability measure `ν` achieve the exact same value
`expectedShortfall ν α` of the Rockafellar–Uryasev objective. -/
theorem rockafellarUryasevObj_eq_expectedShortfall_of_isAlphaQuantile {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : Integrable id ν) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {ξ : ℝ} (hξ_lo : ν.real (Set.Iio ξ) ≤ α) (hξ_hi : α ≤ ν.real (Set.Iic ξ)) :
    rockafellarUryasevObj ν α ξ = expectedShortfall ν α := by
  obtain ⟨hq_lo, hq_hi_cdf⟩ := isAlphaQuantile_valueAtRisk ν hα
  have hq_hi : α ≤ ν.real (Set.Iic (valueAtRisk ν α)) := by rwa [← cdf_eq_real]
  have h1 := (rockafellarUryasevObj_sub_bounds hν hα hξ_lo hξ_hi (valueAtRisk ν α)).1
  have h2 := (rockafellarUryasevObj_sub_bounds hν hα hq_lo hq_hi ξ).1
  linarith [rockafellarUryasevObj_valueAtRisk hν hα]

/-- Variational attainment on any compact interval `[a, b]` containing `valueAtRisk ν α`:
`sInf (rockafellarUryasevObj ν α '' Set.Icc a b) = expectedShortfall ν α`. -/
theorem sInf_rockafellarUryasevObj_Icc_eq_expectedShortfall {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : Integrable id ν) {α a b : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ha : a ≤ valueAtRisk ν α) (hb : valueAtRisk ν α ≤ b) :
    sInf (rockafellarUryasevObj ν α '' Set.Icc a b) = expectedShortfall ν α := by
  have hmem : expectedShortfall ν α ∈ rockafellarUryasevObj ν α '' Set.Icc a b :=
    ⟨valueAtRisk ν α, ⟨ha, hb⟩, rockafellarUryasevObj_valueAtRisk hν hα⟩
  have hlb : ∀ y ∈ rockafellarUryasevObj ν α '' Set.Icc a b, expectedShortfall ν α ≤ y := by
    rintro y ⟨c, _, rfl⟩
    exact expectedShortfall_le_rockafellarUryasevObj hν hα c
  exact le_antisymm (csInf_le ⟨expectedShortfall ν α, hlb⟩ hmem)
    (le_csInf ⟨expectedShortfall ν α, hmem⟩ hlb)

/-- Quadratic local Rockafellar–Uryasev upper bound: if `|cdf ν c - α| ≤ L * |c - valueAtRisk ν α|`
at a point `c`, then
`rockafellarUryasevObj ν α c - expectedShortfall ν α ≤ L * (c - valueAtRisk ν α) ^ 2 / (1 - α)`. -/
theorem rockafellarUryasevObj_sub_valueAtRisk_le_sq {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable id ν) {α c L : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hlip : |cdf ν c - α| ≤ L * |c - valueAtRisk ν α|) :
    rockafellarUryasevObj ν α c - expectedShortfall ν α ≤
      L * (c - valueAtRisk ν α) ^ 2 / (1 - α) := by
  obtain ⟨hq_lo, hq_hi_cdf⟩ := isAlphaQuantile_valueAtRisk ν hα
  have hq_hi : α ≤ ν.real (Set.Iic (valueAtRisk ν α)) := by rwa [← cdf_eq_real]
  have hub := (rockafellarUryasevObj_sub_bounds hν hα hq_lo hq_hi c).2
  rw [rockafellarUryasevObj_valueAtRisk hν hα] at hub
  have hmul : |c - valueAtRisk ν α| * |cdf ν c - α| ≤ L * (c - valueAtRisk ν α) ^ 2 :=
    (mul_le_mul_of_nonneg_left hlip (abs_nonneg _)).trans_eq
      (by rw [← mul_assoc, mul_comm |c - valueAtRisk ν α| L, mul_assoc, ← sq, sq_abs])
  exact hub.trans (div_le_div_of_nonneg_right hmul (sub_pos.mpr hα.2).le)

/-- Random-variable specialization of `rockafellarUryasevObj_sub_bounds` for `ν = μ.map Y` around
`rvValueAtRisk μ α Y`. -/
theorem rockafellarUryasevObj_map_sub_rvExpectedShortfall_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Integrable Y μ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (c : ℝ) :
    0 ≤ rockafellarUryasevObj (μ.map Y) α c - rvExpectedShortfall μ α Y ∧
      rockafellarUryasevObj (μ.map Y) α c - rvExpectedShortfall μ α Y ≤
        |c - rvValueAtRisk μ α Y| * |cdf (μ.map Y) c - α| / (1 - α) := by
  let _ : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr ‹_›
  have hid : Integrable id (μ.map Y) :=
    (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).mpr hY
  obtain ⟨hq_lo, hq_hi_cdf⟩ := isAlphaQuantile_valueAtRisk (μ.map Y) hα
  have hq_hi : α ≤ (μ.map Y).real (Set.Iic (valueAtRisk (μ.map Y) α)) := by rwa [← cdf_eq_real]
  simpa only [rvExpectedShortfall_apply, rvValueAtRisk_apply,
    rockafellarUryasevObj_valueAtRisk hid hα] using
    rockafellarUryasevObj_sub_bounds hid hα hq_lo hq_hi c

/-- Random-variable specialization of `sInf_rockafellarUryasevObj_Icc_eq_expectedShortfall` for
`ν = μ.map Y`. -/
theorem sInf_rockafellarUryasevObj_map_Icc_eq_rvExpectedShortfall {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Integrable Y μ)
    {α a b : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ≤ rvValueAtRisk μ α Y) (hb : rvValueAtRisk μ α Y ≤ b) :
    sInf (rockafellarUryasevObj (μ.map Y) α '' Set.Icc a b) = rvExpectedShortfall μ α Y := by
  let _ : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr ‹_›
  have hid : Integrable id (μ.map Y) :=
    (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).mpr hY
  rw [rvValueAtRisk_apply] at ha hb
  rw [rvExpectedShortfall_apply]
  exact sInf_rockafellarUryasevObj_Icc_eq_expectedShortfall hid hα ha hb

/-- Random-variable specialization of `rockafellarUryasevObj_sub_valueAtRisk_le_sq` for
`ν = μ.map Y`. -/
theorem rockafellarUryasevObj_map_sub_rvExpectedShortfall_le_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Integrable Y μ)
    {α c L : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hlip : |cdf (μ.map Y) c - α| ≤ L * |c - rvValueAtRisk μ α Y|) :
    rockafellarUryasevObj (μ.map Y) α c - rvExpectedShortfall μ α Y ≤
      L * (c - rvValueAtRisk μ α Y) ^ 2 / (1 - α) := by
  let _ : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr ‹_›
  have hid : Integrable id (μ.map Y) :=
    (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).mpr hY
  rw [rvValueAtRisk_apply] at hlip ⊢
  rw [rvExpectedShortfall_apply]
  exact rockafellarUryasevObj_sub_valueAtRisk_le_sq hid hα hlip

end RockafellarUryasevBracketing

end Papers.arxiv_2610_15974
