module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Eduardo Nakano, Chang C. Y.
   Dorea, "Unified formulas for conditional quantities and transportation functionals",
   arXiv:2606.06346, https://arxiv.org/abs/2606.06346. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ConvexOrder.QuantileTransport
public import PaperLib.Probability.ConvexOrder.UpperWasserstein
public import Papers.arxiv_2606_06346.SupermodularCouplings

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional

/-!
# Transportation Functionals, Moment Bounds, and Bivariate Gini Dispersion

Formalization of the first half of Section 4.1 (`\label{Moment bounds via coupling functionals}`,
lines 1523–1990) of Vila, Nakano, and Dorea (*Unified formulas for conditional quantities and
transportation functionals*, `arXiv:2606.06346`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2606.06346»`:

* `wassersteinDist`, `wassersteinDist_le_upperWassersteinDist`,
  `wassersteinDist_triangle`,
  `not_metric_wassersteinDist_of_lt_one`,
  `not_metric_upperWassersteinDist_of_lt_one`: lower transportation functional
  `W_r`, metric properties (`1 ≤ r`), and non-metric counterexamples (`0 < r < 1`).
* `integral_quantile_rpow_abs_sub_le_of_hasLaw`,
  `lintegral_quantile_enorm_sub_rpow_le_of_hasLaw`,
  `lintegral_enorm_quantile_sub_one_sub_eq_lintegral_one_sub_survival`,
  `lintegral_enorm_quantile_sub_eq_lintegral_enorm_survival_sub`,
  `lintegral_survival_sub_le_and_le_one_sub_survival_of_hasLaw`,
  `integral_abs_survival_sub_le_and_le_one_sub_survival_of_hasLaw`: quantile
  moment bounds (`1 ≤ r`) and repaired `r = 1` survival identities and moment bounds.
* `bivariateGmd`, `bivariateGmdRV`,
  `bivariateGiniIndex`, `bivariateGiniIndexRV`,
  `bivariateGmd_bounds_of_survival`,
  `bivariateGiniIndex_bounds_of_survival`: bivariate Gini mean difference,
  bivariate Gini index, and Capaldo–Navarro survival-function bounds.

## Source correspondence

* `On_conditional_expectations.tex` (`arXiv:2606.06346`),
  Section 4.1 (`\label{Moment bounds via coupling functionals}`, L1523–1990):
  * Functionals & Remark (L1526–1547): `wassersteinDist`, `not_metric_wassersteinDist_of_lt_one`,
    `not_metric_upperWassersteinDist_of_lt_one`.
  * Propositions `\label{bounds-expectation}` & `\label{ine-geral-r}` (L1712–1868, repaired at
    `r = 1`): `integral_quantile_rpow_abs_sub_le_of_hasLaw`,
    `lintegral_enorm_quantile_sub_one_sub_eq_lintegral_one_sub_survival`,
    `lintegral_enorm_quantile_sub_eq_lintegral_enorm_survival_sub`,
    `integral_abs_survival_sub_le_and_le_one_sub_survival_of_hasLaw`.
  * Definition 2 & Remark (L1878–1927): `bivariateGmd`, `bivariateGiniIndex`,
    `bivariateGmd_bounds_of_survival`, `bivariateGiniIndex_bounds_of_survival`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory ProbabilityTheory unitInterval

namespace Papers.arxiv_2606_06346

/-! ### 1. Lower and Upper Transportation Functionals (`r > 0`) and Non-Metric Remark -/

section TransportationFunctionals

/-- Real-valued **lower `r`-Wasserstein transportation functional**
`wassersteinDist r μ ν := (TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν).toReal`. -/
def wassersteinDist (r : ℝ) (μ ν : Measure ℝ) : ℝ :=
  (TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν).toReal

/-- Definitional unfolding of `ProbabilityTheory.wassersteinDist`. -/
theorem wassersteinDist_def (r : ℝ) (μ ν : Measure ℝ) :
    wassersteinDist r μ ν = (TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν).toReal := (rfl)

/-- Nonnegativity of `ProbabilityTheory.wassersteinDist`. -/
theorem wassersteinDist_nonneg (r : ℝ) (μ ν : Measure ℝ) : 0 ≤ wassersteinDist r μ ν :=
  ENNReal.toReal_nonneg

/-- `ProbabilityTheory.wassersteinDist` vanishes on the diagonal. -/
@[simp]
theorem wassersteinDist_self (r : ℝ) (μ : Measure ℝ) : wassersteinDist r μ μ = 0 := by
  rw [wassersteinDist_def, TauCeti.wassersteinEDist_self, ENNReal.toReal_zero]

/-- Symmetry of `ProbabilityTheory.wassersteinDist`. -/
theorem wassersteinDist_comm (r : ℝ) (μ ν : Measure ℝ) :
    wassersteinDist r μ ν = wassersteinDist r ν μ := by
  rw [wassersteinDist_def, TauCeti.wassersteinEDist_comm measurable_edist, ← wassersteinDist_def]

private lemma lintegral_edist_rpow_le_of_memLp {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν) {r : ℝ} (hr : 0 < r) :
    ∫⁻ z, edist z.1 z.2 ^ r ∂π ≤
      ENNReal.ofReal (2 ^ r) * ((∫⁻ x : ℝ, ‖x‖ₑ ^ r ∂μ) + ∫⁻ y : ℝ, ‖y‖ₑ ^ r ∂ν) := by
  have _ := hπ.isProbabilityMeasure; have _ := hπ.isProbabilityMeasure_right
  have hpw : ∀ z : ℝ × ℝ, edist z.1 z.2 ^ r ≤
      ENNReal.ofReal (2 ^ r) * (‖z.1‖ₑ ^ r + ‖z.2‖ₑ ^ r) := fun z ↦ by
    have htri : |z.1 - z.2| ≤ 2 * max |z.1| |z.2| := by
      have h1 : |z.1 - z.2| ≤ |z.1| + |z.2| := abs_sub _ _
      linarith [le_max_left |z.1| |z.2|, le_max_right |z.1| |z.2|]
    have hrpow : |z.1 - z.2| ^ r ≤ (2 * max |z.1| |z.2|) ^ r :=
      Real.rpow_le_rpow (abs_nonneg _) htri hr.le
    have hmax : (max |z.1| |z.2|) ^ r ≤ |z.1| ^ r + |z.2| ^ r := by
      rcases le_total |z.1| |z.2| with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) r)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) r)
    have hmul : (2 * max |z.1| |z.2|) ^ r ≤ 2 ^ r * (|z.1| ^ r + |z.2| ^ r) := by
      rw [Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg zero_le_two r)
    have hfin := ENNReal.ofReal_le_ofReal (hrpow.trans hmul)
    simpa only [edist_dist, Real.dist_eq, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two r),
      ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) r)
        (Real.rpow_nonneg (abs_nonneg _) r)] using hfin
  have hf1 : ∫⁻ z : ℝ × ℝ, ‖z.1‖ₑ ^ r ∂π = ∫⁻ x : ℝ, ‖x‖ₑ ^ r ∂μ := by
    conv_rhs => rw [← hπ.fst_eq, Measure.fst]
    exact (lintegral_map (measurable_eNorm.pow_const r) measurable_fst).symm
  have hf2 : ∫⁻ z : ℝ × ℝ, ‖z.2‖ₑ ^ r ∂π = ∫⁻ y : ℝ, ‖y‖ₑ ^ r ∂ν := by
    conv_rhs => rw [← hπ.snd_eq, Measure.snd]
    exact (lintegral_map (measurable_eNorm.pow_const r) measurable_snd).symm
  calc ∫⁻ z, edist z.1 z.2 ^ r ∂π
      ≤ ∫⁻ z, ENNReal.ofReal (2 ^ r) * (‖z.1‖ₑ ^ r + ‖z.2‖ₑ ^ r) ∂π :=
        lintegral_mono hpw
    _ = ENNReal.ofReal (2 ^ r) * ∫⁻ z, (‖z.1‖ₑ ^ r + ‖z.2‖ₑ ^ r) ∂π :=
        lintegral_const_mul _ ((measurable_eNorm.comp measurable_fst).pow_const r |>.add
          ((measurable_eNorm.comp measurable_snd).pow_const r))
    _ = ENNReal.ofReal (2 ^ r) * ((∫⁻ x : ℝ, ‖x‖ₑ ^ r ∂μ) + (∫⁻ y : ℝ, ‖y‖ₑ ^ r ∂ν)) := by
        rw [lintegral_add_left (f := fun z : ℝ × ℝ ↦ ‖z.1‖ₑ ^ r)
          ((measurable_eNorm.comp measurable_fst).pow_const r), hf1, hf2]

/-- Finiteness of `upperWassersteinEDist (ENNReal.ofReal r) μ ν` under marginal `L^r`
integrability (`r : ℝ`). -/
theorem upperWassersteinEDist_ne_top_of_memLp {r : ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ]
    (hμ : MemLp id (ENNReal.ofReal r) μ) (hν : MemLp id (ENNReal.ofReal r) ν) :
    upperWassersteinEDist (ENNReal.ofReal r) μ ν ≠ ∞ := by
  rcases le_or_gt r 0 with hr | hr
  · have hr0 : ENNReal.ofReal r = 0 := ENNReal.ofReal_eq_zero.mpr hr
    rw [hr0]
    refine ne_top_of_le_ne_top ENNReal.zero_ne_top (upperWassersteinEDist_le fun π _ ↦ ?_)
    exact (eLpNorm_exponent_zero measurable_edist.aestronglyMeasurable).le
  · have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
    have hIμ : ∫⁻ x : ℝ, ‖x‖ₑ ^ r ∂μ < ∞ := by
      simpa only [id_eq, ENNReal.toReal_ofReal hr.le] using
        (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 ENNReal.ofReal_ne_top
          hμ.aestronglyMeasurable).mp hμ.eLpNorm_lt_top
    have hIν : ∫⁻ y : ℝ, ‖y‖ₑ ^ r ∂ν < ∞ := by
      simpa only [id_eq, ENNReal.toReal_ofReal hr.le] using
        (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 ENNReal.ofReal_ne_top
          hν.aestronglyMeasurable).mp hν.eLpNorm_lt_top
    let B : ℝ≥0∞ := (ENNReal.ofReal (2 ^ r) *
      ((∫⁻ x : ℝ, ‖x‖ₑ ^ r ∂μ) + (∫⁻ y : ℝ, ‖y‖ₑ ^ r ∂ν))) ^ (1 / r)
    have hB : B ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hIμ.ne, hIν.ne⟩))
    refine ne_top_of_le_ne_top hB (upperWassersteinEDist_le fun π hπ ↦ ?_)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      measurable_edist.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le]
    simp only [eNorm_eq_self]
    exact ENNReal.rpow_le_rpow (lintegral_edist_rpow_le_of_memLp hπ hr) (by positivity)

/-- Finiteness of `TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν` under marginal `L^r`
integrability (`r : ℝ`). -/
theorem wassersteinEDist_ne_top_of_memLp {r : ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id (ENNReal.ofReal r) μ) (hν : MemLp id (ENNReal.ofReal r) ν) :
    TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν ≠ ∞ :=
  ne_top_of_le_ne_top (upperWassersteinEDist_ne_top_of_memLp hμ hν)
    (wassersteinEDist_le_upperWassersteinEDist _ μ ν)

/-- Ordering `wassersteinDist r μ ν ≤ upperWassersteinDist r μ ν` guarded by finiteness of
`upperWassersteinEDist`. -/
theorem wassersteinDist_le_upperWassersteinDist_of_ne_top (r : ℝ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : upperWassersteinEDist (ENNReal.ofReal r) μ ν ≠ ∞) :
    wassersteinDist r μ ν ≤ upperWassersteinDist r μ ν := by
  rw [wassersteinDist_def, upperWassersteinDist_def]
  exact ENNReal.toReal_mono hfin (wassersteinEDist_le_upperWassersteinEDist _ μ ν)

/-- Ordering `wassersteinDist r μ ν ≤ upperWassersteinDist r μ ν` under marginal `L^r`
integrability. -/
theorem wassersteinDist_le_upperWassersteinDist {r : ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id (ENNReal.ofReal r) μ) (hν : MemLp id (ENNReal.ofReal r) ν) :
    wassersteinDist r μ ν ≤ upperWassersteinDist r μ ν :=
  wassersteinDist_le_upperWassersteinDist_of_ne_top r μ ν
    (upperWassersteinEDist_ne_top_of_memLp hμ hν)

/-- Triangle inequality for `ProbabilityTheory.wassersteinDist` when `1 ≤ r`, guarded by finiteness
of the two extended distances. -/
theorem wassersteinDist_triangle_of_ne_top {r : ℝ} (hr : 1 ≤ r) (μ ν ρ : Measure ℝ)
    [IsFiniteMeasure ν]
    (hμν : TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν ≠ ∞)
    (hνρ : TauCeti.wassersteinEDist (ENNReal.ofReal r) ν ρ ≠ ∞) :
    wassersteinDist r μ ρ ≤ wassersteinDist r μ ν + wassersteinDist r ν ρ := by
  rw [wassersteinDist_def, wassersteinDist_def, wassersteinDist_def,
    ← ENNReal.toReal_add hμν hνρ]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hμν, hνρ⟩)
    (TauCeti.wassersteinEDist_triangle measurable_edist (ENNReal.one_le_ofReal.mpr hr) μ ν ρ)

/-- Triangle inequality for `ProbabilityTheory.wassersteinDist` when `1 ≤ r` under marginal `L^r`
integrability. -/
theorem wassersteinDist_triangle {r : ℝ} (hr : 1 ≤ r) {μ ν ρ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hμ : MemLp id (ENNReal.ofReal r) μ) (hν : MemLp id (ENNReal.ofReal r) ν)
    (hρ : MemLp id (ENNReal.ofReal r) ρ) :
    wassersteinDist r μ ρ ≤ wassersteinDist r μ ν + wassersteinDist r ν ρ :=
  wassersteinDist_triangle_of_ne_top hr μ ν ρ
    (wassersteinEDist_ne_top_of_memLp hμ hν) (wassersteinEDist_ne_top_of_memLp hν hρ)

private lemma twoPointMeasure_ae_mem_zero_one :
    ∀ᵐ x ∂(twoPointMeasure 0 1), x ∈ ({0, 1} : Set ℝ) := by
  rw [ae_iff, twoPointMeasure_def]
  simp

private lemma eLpNorm_twoPointMeasure_zero_one_toReal {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hf01 : f 0 ^ r + f 1 ^ r = 1) :
    (eLpNorm f (ENNReal.ofReal r) (twoPointMeasure 0 1)).toReal = (1 / 2 : ℝ) ^ (1 / r) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le]
  simp only [eNorm_eq_self]
  rw [twoPointMeasure_def, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (hf.pow_const r), lintegral_dirac' _ (hf.pow_const r), smul_eq_mul,
    smul_eq_mul, ← mul_add, hf01, mul_one, ← ENNReal.toReal_rpow]
  norm_num

/-- Exact value `wassersteinDist r (Measure.dirac 0) (twoPointMeasure 0 1) = (1 / 2) ^ (1 / r)`. -/
theorem wassersteinDist_dirac_twoPointMeasure_zero_one {r : ℝ} (hr : 0 < r) :
    wassersteinDist r (Measure.dirac 0) (twoPointMeasure 0 1) = (1 / 2 : ℝ) ^ (1 / r) := by
  rw [wassersteinDist_def, TauCeti.wassersteinEDist_dirac_left measurable_edist]
  refine eLpNorm_twoPointMeasure_zero_one_toReal hr measurable_edist_right ?_
  simp [edist_self, ENNReal.zero_rpow_of_pos hr, edist_dist, Real.dist_eq]

/-- Exact value `wassersteinDist r (twoPointMeasure 0 1) (Measure.dirac 1) = (1 / 2) ^ (1 / r)`. -/
theorem wassersteinDist_twoPointMeasure_dirac_one {r : ℝ} (hr : 0 < r) :
    wassersteinDist r (twoPointMeasure 0 1) (Measure.dirac 1) = (1 / 2 : ℝ) ^ (1 / r) := by
  rw [wassersteinDist_def, TauCeti.wassersteinEDist_dirac_right measurable_edist]
  refine eLpNorm_twoPointMeasure_zero_one_toReal hr measurable_edist_left ?_
  simp [edist_self, ENNReal.zero_rpow_of_pos hr, edist_dist, Real.dist_eq]

/-- Exact value `wassersteinDist r (Measure.dirac 0) (Measure.dirac 1) = 1` for `0 < r`. -/
theorem wassersteinDist_dirac_zero_dirac_one {r : ℝ} (hr : 0 < r) :
    wassersteinDist r (Measure.dirac 0) (Measure.dirac 1) = 1 := by
  rw [wassersteinDist_def,
    TauCeti.wassersteinEDist_dirac_dirac (ENNReal.ofReal_pos.mpr hr).ne', edist_dist, Real.dist_eq]
  simp

/-- Strict triangle inequality violation for `wassersteinDist r` when `0 < r < 1` on
`Measure.dirac 0`, `twoPointMeasure 0 1`, and `Measure.dirac 1`. -/
theorem wassersteinDist_twoPointMeasure_triangle_lt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    wassersteinDist r (Measure.dirac 0) (twoPointMeasure 0 1) +
        wassersteinDist r (twoPointMeasure 0 1) (Measure.dirac 1) <
      wassersteinDist r (Measure.dirac 0) (Measure.dirac 1) := by
  rw [wassersteinDist_dirac_twoPointMeasure_zero_one hr0,
    wassersteinDist_twoPointMeasure_dirac_one hr0, wassersteinDist_dirac_zero_dirac_one hr0]
  have hpow : (1 / 2 : ℝ) ^ (1 / r) < (1 / 2 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (one_lt_one_div hr0 hr1)
  rw [Real.rpow_one] at hpow; linarith

/-- For every `0 < r < 1`, `wassersteinDist r` is not a metric on Borel probability measures on `ℝ`
(Remark, L1540–1547). -/
theorem not_metric_wassersteinDist_of_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ¬ ∃ (m : MetricSpace (ProbabilityMeasure ℝ)),
      ∀ μ ν : ProbabilityMeasure ℝ,
        @dist _ m.toDist μ ν = wassersteinDist r (μ : Measure ℝ) (ν : Measure ℝ) := by
  rintro ⟨m, hm⟩
  let μ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  let μ₁ : ProbabilityMeasure ℝ := ⟨twoPointMeasure 0 1, inferInstance⟩
  let μ₂ : ProbabilityMeasure ℝ := ⟨Measure.dirac 1, inferInstance⟩
  have htri := @dist_triangle _ m.toPseudoMetricSpace μ₀ μ₁ μ₂
  rw [hm μ₀ μ₂, hm μ₀ μ₁, hm μ₁ μ₂] at htri
  exact (wassersteinDist_twoPointMeasure_triangle_lt hr0 hr1).not_ge htri

private lemma quantile_twoPointMeasure_zero_one {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    (twoPointMeasure 0 1).quantile v = if v ≤ 1 / 2 then 0 else 1 := by
  by_cases hv : v ≤ 1 / 2
  · rw [ite_eq_left hv]
    refine le_antisymm ((Measure.quantile_le_iff _ hv0 hv1).mpr ?_) (not_lt.mp fun hlt ↦ ?_)
    · rw [cdf_twoPointMeasure zero_lt_one]; simp; linarith
    · have hc : cdf (twoPointMeasure 0 1) ((twoPointMeasure 0 1).quantile v) = 0 := by
        rw [cdf_twoPointMeasure zero_lt_one]; simp [hlt]
      exact hv0.not_ge (hc ▸ Measure.le_cdf_quantile _ hv1)
  · push Not at hv; rw [ite_eq_right (not_le.mpr hv)]
    refine le_antisymm ((Measure.quantile_le_iff _ hv0 hv1).mpr ?_) (not_lt.mp fun hlt ↦ ?_)
    · rw [cdf_twoPointMeasure zero_lt_one]; norm_num [hv1.le]
    · have hc : cdf (twoPointMeasure 0 1) ((twoPointMeasure 0 1).quantile v) ≤ 1 / 2 := by
        rw [cdf_twoPointMeasure zero_lt_one]; split_ifs <;> norm_num [hlt]
      exact hv.not_ge ((Measure.le_cdf_quantile _ hv1).trans hc)

/-- Exact self-distance `upperWassersteinDist r (twoPointMeasure 0 1) (twoPointMeasure 0 1) = 1`
for every `0 < r`. -/
theorem upperWassersteinDist_twoPointMeasure_zero_one_eq_one {r : ℝ} (hr : 0 < r) :
    upperWassersteinDist r (twoPointMeasure 0 1) (twoPointMeasure 0 1) = 1 := by
  let μ := twoPointMeasure 0 1
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hle : upperWassersteinEDist (ENNReal.ofReal r) μ μ ≤ 1 := by
    refine upperWassersteinEDist_le fun π hπ ↦ ?_
    have _ := hπ.isProbabilityMeasure
    have h1 := hπ.measurePreserving_fst.quasiMeasurePreserving.ae twoPointMeasure_ae_mem_zero_one
    have h2 := hπ.measurePreserving_snd.quasiMeasurePreserving.ae twoPointMeasure_ae_mem_zero_one
    have hae : ∀ᵐ z : ℝ × ℝ ∂π, edist z.1 z.2 ≤ 1 := by
      filter_upwards [h1, h2] with z hz1 hz2
      simp only [mem_insert_iff, mem_singleton_iff] at hz1 hz2
      rw [edist_dist, Real.dist_eq]
      rcases hz1 with hz1 | hz1 <;> rcases hz2 with hz2 | hz2 <;> simp [hz1, hz2]
    calc eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) (ENNReal.ofReal r) π
        ≤ eLpNorm (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞)) (ENNReal.ofReal r) π :=
          eLpNorm_mono_eNorm_ae measurable_edist.aestronglyMeasurable
            (hae.mono fun _ hz ↦ by simpa using hz)
      _ = 1 := by rw [eLpNorm_const (1 : ℝ≥0∞) hp0 (IsProbabilityMeasure.ne_zero π)]; simp
  have hge : 1 ≤ upperWassersteinEDist (ENNReal.ofReal r) μ μ := by
    refine le_trans ?_ (le_upperWassersteinEDist (μ.isCoupling_antitheticCoupling μ) _)
    rw [eLpNorm_edist_antitheticCoupling]
    have hnot_half : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), u ≠ (1 / 2 : ℝ) := by
      rw [← unitUniformMeasure_eq_Ioo, ae_iff]; simp
    have hae_eq : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        ‖μ.quantile u - μ.quantile (1 - u)‖ₑ = (1 : ℝ≥0∞) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hnot_half] with u hu hne
      rw [show μ = twoPointMeasure 0 1 from rfl, quantile_twoPointMeasure_zero_one hu.1 hu.2,
        quantile_twoPointMeasure_zero_one (by linarith [hu.2]) (by linarith [hu.1])]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ite_eq_left hlt.le, ite_eq_right (by linarith : ¬ (1 - u ≤ 1 / 2))]; simp
      · rw [ite_eq_right (not_le.mpr hgt), ite_eq_left (by linarith : 1 - u ≤ 1 / 2)]; simp
    have hconst : eLpNorm (fun t ↦ μ.quantile t - μ.quantile (1 - t)) (ENNReal.ofReal r)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) =
        eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal r)
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      eLpNorm_congr_eNorm_ae ((Measure.measurable_quantile μ).sub
        ((Measure.measurable_quantile μ).comp
          (measurable_const.sub measurable_id))).aestronglyMeasurable
        aestronglyMeasurable_const (hae_eq.mono fun _ hu ↦ by simpa using hu)
    rw [hconst, eLpNorm_const (1 : ℝ) hp0]
    · simp
    · intro h0; have h1 : (volume.restrict (Set.Ioo (0 : ℝ) 1)) Set.univ = 0 := by rw [h0]; simp
      simp at h1
  rw [upperWassersteinDist_def, le_antisymm hle hge, ENNReal.toReal_one]

/-- For every `0 < r`, `upperWassersteinDist r` is not a metric on Borel probability measures on
`ℝ` since `0 < upperWassersteinDist r μ μ` on `μ = twoPointMeasure 0 1`. -/
theorem not_metric_upperWassersteinDist_of_pos {r : ℝ} (hr : 0 < r) :
    ¬ ∃ (m : MetricSpace (ProbabilityMeasure ℝ)),
      ∀ μ ν : ProbabilityMeasure ℝ,
        @dist _ m.toDist μ ν = upperWassersteinDist r (μ : Measure ℝ) (ν : Measure ℝ) := by
  rintro ⟨m, hm⟩
  let μ : ProbabilityMeasure ℝ := ⟨twoPointMeasure 0 1, inferInstance⟩
  have hself : upperWassersteinDist r (μ : Measure ℝ) (μ : Measure ℝ) = 0 := by
    rw [← hm μ μ]; exact @dist_self _ m.toPseudoMetricSpace μ
  change upperWassersteinDist r (twoPointMeasure 0 1) (twoPointMeasure 0 1) = 0 at hself
  rw [upperWassersteinDist_twoPointMeasure_zero_one_eq_one hr] at hself
  norm_num at hself

/-- For every `0 < r < 1`, `upperWassersteinDist r` is not a metric on Borel probability measures
on `ℝ` (Remark, L1540–1547). -/
theorem not_metric_upperWassersteinDist_of_lt_one {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ (m : MetricSpace (ProbabilityMeasure ℝ)),
      ∀ μ ν : ProbabilityMeasure ℝ,
        @dist _ m.toDist μ ν = upperWassersteinDist r (μ : Measure ℝ) (ν : Measure ℝ) :=
  not_metric_upperWassersteinDist_of_pos hr.1

end TransportationFunctionals

/-! ### 2. Quantile and `r = 1` Survival Moment Bounds (`\label{bounds-expectation}`,
`\label{ine-geral-r}`) -/

section MomentBounds

private lemma isCoupling_map_prodMk_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {μ ν : Measure ℝ} (hX : HasLaw X μ P) (hY : HasLaw Y ν P) :
    TauCeti.IsCoupling (P.map fun ω ↦ (X ω, Y ω)) μ ν where
  fst_eq := by
    rw [Measure.fst,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        (hX.aemeasurable.prodMk hY.aemeasurable)]
    exact hX.map_eq
  snd_eq := by
    rw [Measure.snd,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
        (hX.aemeasurable.prodMk hY.aemeasurable)]
    exact hY.map_eq

private lemma abs_sub_rpow_polyGrowth {r : ℝ} (hr : 0 ≤ r) (x y : ℝ) :
    |(|x - y| ^ r)| ≤ 2 ^ r * (1 + |x| ^ r + |y| ^ r) := by
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
  have htri : |x - y| ≤ 2 * max |x| |y| := by
    have h1 : |x - y| ≤ |x| + |y| := abs_sub _ _
    linarith [le_max_left |x| |y|, le_max_right |x| |y|]
  have hrpow : |x - y| ^ r ≤ (2 * max |x| |y|) ^ r :=
    Real.rpow_le_rpow (abs_nonneg _) htri hr
  have hmax : (max |x| |y|) ^ r ≤ 1 + |x| ^ r + |y| ^ r := by
    rcases le_total |x| |y| with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg x) r]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg y) r]
  calc |x - y| ^ r ≤ (2 * max |x| |y|) ^ r := hrpow
    _ = 2 ^ r * (max |x| |y|) ^ r :=
        Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg _))
    _ ≤ 2 ^ r * (1 + |x| ^ r + |y| ^ r) :=
        mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg zero_le_two r)

/-- **Proposition `\label{bounds-expectation}` (Bochner form)**: for `1 ≤ r` and random variables
`X, Y` in `L^r(P)` with laws `μ, ν`,
`∫ u in 0..1, |μ.quantile u - ν.quantile u| ^ r ≤ ∫ ω, |X ω - Y ω| ^ r ∂P ≤
∫ u in 0..1, |μ.quantile u - ν.quantile (1 - u)| ^ r`. -/
theorem integral_quantile_rpow_abs_sub_le_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) {r : ℝ} (hr : 1 ≤ r)
    (hXLp : MemLp X (ENNReal.ofReal r) P) (hYLp : MemLp Y (ENNReal.ofReal r) P) :
    (∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile u| ^ r) ≤ (∫ ω, |X ω - Y ω| ^ r ∂P) ∧
      (∫ ω, |X ω - Y ω| ^ r ∂P) ≤
        ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile (1 - u)| ^ r := by
  have hr0 : 0 ≤ r := by linarith
  have hfc : Continuous (Function.uncurry fun x y : ℝ ↦ |x - y| ^ r) :=
    (continuous_fst.sub continuous_snd).abs.rpow_const fun _ ↦ Or.inr hr0
  exact integral_quantile_le_and_le_quantile_one_sub_of_hasLaw_neg_memLp hX hY hfc
    (isDeltaAntitonic_neg_abs_sub_rpow hr) hr0 hXLp hYLp (abs_sub_rpow_polyGrowth hr0)

private lemma lintegral_enorm_sub_rpow_eq_lintegral_edist_map {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (r : ℝ) :
    ∫⁻ ω, ‖X ω - Y ω‖ₑ ^ r ∂P =
      ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ r ∂(P.map fun ω ↦ (X ω, Y ω)) := by
  have hmeas : Measurable fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ r := measurable_edist.pow_const r
  rw [lintegral_map' hmeas.aemeasurable (hX.prodMk hY)]
  exact lintegral_congr fun ω ↦ by simp [eDist_eq_eNorm_sub]

/-- **Proposition `\label{bounds-expectation}` (unconditional `ℝ≥0∞` form)**: for every `1 ≤ r`
and random variables `X, Y` with laws `μ, ν` (with no moment assumptions),
`∫⁻ u in Ioo 0 1, ‖μ.quantile u - ν.quantile u‖ₑ ^ r ≤ ∫⁻ ω, ‖X ω - Y ω‖ₑ ^ r ∂P ≤
∫⁻ u in Ioo 0 1, ‖μ.quantile u - ν.quantile (1 - u)‖ₑ ^ r`. -/
theorem lintegral_quantile_enorm_sub_rpow_le_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μ.quantile u - ν.quantile u‖ₑ ^ r) ≤
        (∫⁻ ω, ‖X ω - Y ω‖ₑ ^ r ∂P) ∧
      (∫⁻ ω, ‖X ω - Y ω‖ₑ ^ r ∂P) ≤
        ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μ.quantile u - ν.quantile (1 - u)‖ₑ ^ r := by
  have _ := hX.isProbabilityMeasure_iff.mp inferInstance
  have _ := hY.isProbabilityMeasure_iff.mp inferInstance
  have hcoup := isCoupling_map_prodMk_of_hasLaw hX hY
  have hlo := TauCeti.lintegral_edist_rpow_quantileCoupling_le hcoup hr
  have hhi := lintegral_edist_rpow_le_antitheticCoupling hcoup hr
  have hq : ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ r ∂(μ.quantileCoupling ν) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μ.quantile u - ν.quantile u‖ₑ ^ r := by
    rw [Measure.quantileCoupling_def,
      lintegral_map (measurable_edist.pow_const r) (by fun_prop)]
    exact lintegral_congr fun u ↦ by simp [eDist_eq_eNorm_sub]
  have ha : ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ r ∂(μ.antitheticCoupling ν) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μ.quantile u - ν.quantile (1 - u)‖ₑ ^ r := by
    rw [Measure.antitheticCoupling_def,
      lintegral_map (measurable_edist.pow_const r) (by fun_prop)]
    exact lintegral_congr fun u ↦ by simp [eDist_eq_eNorm_sub]
  rw [hq, ← lintegral_enorm_sub_rpow_eq_lintegral_edist_map hX.aemeasurable hY.aemeasurable] at hlo
  rw [ha, ← lintegral_enorm_sub_rpow_eq_lintegral_edist_map hX.aemeasurable hY.aemeasurable] at hhi
  exact ⟨hlo, hhi⟩

/-- Identity `\eqref{1-id}` at `r = 1` in unconditional `ℝ≥0∞` survival form. -/
theorem lintegral_enorm_quantile_sub_one_sub_eq_lintegral_one_sub_survival (μ ν : Measure ℝ) :
    ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μ.quantile u - ν.quantile (1 - u)‖ₑ =
      ∫⁻ t, ENNReal.ofReal (1 - |(1 - cdf μ t) + (1 - cdf ν t) - 1|) := by
  rw [lintegral_enorm_quantile_sub_one_sub_eq_lintegral_one_sub_cdf_add]
  exact lintegral_congr fun t ↦ by
    rw [show (1 - cdf μ t) + (1 - cdf ν t) - 1 = -(cdf μ t + cdf ν t - 1) by ring, abs_neg]

/-- Identity `\eqref{2-id}` at `r = 1` in unconditional `ℝ≥0∞` survival form. -/
theorem lintegral_enorm_quantile_sub_eq_lintegral_enorm_survival_sub (μ ν : Measure ℝ) :
    ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μ.quantile u - ν.quantile u‖ₑ =
      ∫⁻ t, ‖(1 - cdf μ t) - (1 - cdf ν t)‖ₑ := by
  rw [TauCeti.lintegral_enorm_quantile_sub_eq_lintegral_enorm_cdf_sub]
  exact lintegral_congr fun t ↦ by
    rw [show (1 - cdf μ t) - (1 - cdf ν t) = -(cdf μ t - cdf ν t) by ring, eNorm_neg]

/-- Identity `\eqref{1-id}` at `r = 1` in Bochner survival form. -/
theorem intervalIntegral_abs_quantile_sub_one_sub_eq_integral_one_sub_survival
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile (1 - u)| =
      ∫ t, (1 - |(1 - cdf μ t) + (1 - cdf ν t) - 1|) :=
  intervalIntegral_abs_quantile_sub_one_sub_eq_integral_one_sub_abs_one_sub_cdf_add hμ hν

/-- Identity `\eqref{2-id}` at `r = 1` in Bochner survival form. -/
theorem intervalIntegral_abs_quantile_sub_eq_integral_abs_survival_sub
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile u| =
      ∫ t, |(1 - cdf μ t) - (1 - cdf ν t)| :=
  intervalIntegral_abs_quantile_sub_eq_integral_abs_one_sub_cdf hμ hν

/-- **Proposition `\label{ine-geral-r}` repaired at `r = 1` (`ℝ≥0∞` `lintegral` form)**. -/
theorem lintegral_survival_sub_le_and_le_one_sub_survival_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) :
    (∫⁻ t, ‖(1 - cdf μ t) - (1 - cdf ν t)‖ₑ) ≤ (∫⁻ ω, ‖X ω - Y ω‖ₑ ∂P) ∧
      (∫⁻ ω, ‖X ω - Y ω‖ₑ ∂P) ≤
        ∫⁻ t, ENNReal.ofReal (1 - |(1 - cdf μ t) + (1 - cdf ν t) - 1|) := by
  have h := lintegral_quantile_enorm_sub_rpow_le_of_hasLaw hX hY (r := 1) le_rfl
  simp only [ENNReal.rpow_one] at h
  rwa [lintegral_enorm_quantile_sub_eq_lintegral_enorm_survival_sub,
    lintegral_enorm_quantile_sub_one_sub_eq_lintegral_one_sub_survival] at h

/-- **Proposition `\label{ine-geral-r}` repaired at `r = 1` (Bochner form)**. -/
theorem integral_abs_survival_sub_le_and_le_one_sub_survival_of_hasLaw {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (hXInt : Integrable X P) (hYInt : Integrable Y P) :
    (∫ t, |(1 - cdf μ t) - (1 - cdf ν t)|) ≤ (∫ ω, |X ω - Y ω| ∂P) ∧
      (∫ ω, |X ω - Y ω| ∂P) ≤ ∫ t, (1 - |(1 - cdf μ t) + (1 - cdf ν t) - 1|) := by
  have _ := hX.isProbabilityMeasure_iff.mp inferInstance
  have _ := hY.isProbabilityMeasure_iff.mp inferInstance
  have hμ := hX.map_eq ▸ (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hXInt
  have hν := hY.map_eq ▸ (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).mpr hYInt
  have hXLp : MemLp X (ENNReal.ofReal 1) P := by rwa [ENNReal.ofReal_one, memLp_one_iff_integrable]
  have hYLp : MemLp Y (ENNReal.ofReal 1) P := by rwa [ENNReal.ofReal_one, memLp_one_iff_integrable]
  have h := integral_quantile_rpow_abs_sub_le_of_hasLaw hX hY le_rfl hXLp hYLp
  simp only [Real.rpow_one] at h
  rwa [intervalIntegral_abs_quantile_sub_eq_integral_abs_survival_sub hμ hν,
    intervalIntegral_abs_quantile_sub_one_sub_eq_integral_one_sub_survival hμ hν] at h

end MomentBounds

/-! ### 3. Bivariate Gini Mean Difference and Gini Index (Definition 2 & Capaldo–Navarro Remark) -/

section BivariateGini

/-- **Bivariate Gini mean difference** `bivariateGmd π := ∫ z, |z.1 - z.2| ∂π` (Definition 2). -/
def bivariateGmd (π : Measure (ℝ × ℝ)) : ℝ := ∫ z : ℝ × ℝ, |z.1 - z.2| ∂π

/-- Definitional unfolding of `ProbabilityTheory.bivariateGmd`. -/
theorem bivariateGmd_def (π : Measure (ℝ × ℝ)) : bivariateGmd π = ∫ z : ℝ × ℝ, |z.1 - z.2| ∂π :=
  (rfl)

/-- Nonnegativity of `ProbabilityTheory.bivariateGmd`. -/
theorem bivariateGmd_nonneg (π : Measure (ℝ × ℝ)) : 0 ≤ bivariateGmd π :=
  integral_nonneg fun _ ↦ abs_nonneg _

/-- Coordinate-swap invariance of `ProbabilityTheory.bivariateGmd`. -/
theorem bivariateGmd_map_swap (π : Measure (ℝ × ℝ)) :
    bivariateGmd (π.map Prod.swap) = bivariateGmd π := by
  rw [bivariateGmd_def, bivariateGmd_def, integral_map measurable_swap.aemeasurable (by fun_prop)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ abs_sub_comm _ _)

/-- Random-variable **bivariate Gini mean difference**
`bivariateGmdRV P X Y := ∫ ω, |X ω - Y ω| ∂P` (Definition 2). -/
def bivariateGmdRV {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  ∫ ω, |X ω - Y ω| ∂P

/-- Definitional unfolding of `ProbabilityTheory.bivariateGmdRV`. -/
theorem bivariateGmdRV_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) :
    bivariateGmdRV P X Y = ∫ ω, |X ω - Y ω| ∂P := (rfl)

/-- Nonnegativity of `ProbabilityTheory.bivariateGmdRV`. -/
theorem bivariateGmdRV_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) :
    0 ≤ bivariateGmdRV P X Y :=
  integral_nonneg fun _ ↦ abs_nonneg _

/-- Symmetry of `ProbabilityTheory.bivariateGmdRV`. -/
theorem bivariateGmdRV_comm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) :
    bivariateGmdRV P X Y = bivariateGmdRV P Y X := by
  rw [bivariateGmdRV_def, bivariateGmdRV_def]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ abs_sub_comm _ _)

/-- Bridge from `bivariateGmdRV` to `bivariateGmd` of the joint pushforward law. -/
theorem bivariateGmdRV_eq_bivariateGmd_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    bivariateGmdRV P X Y = bivariateGmd (P.map fun ω ↦ (X ω, Y ω)) := by
  rw [bivariateGmdRV_def, bivariateGmd_def]
  exact (integral_map (hX.prodMk hY)
    (continuous_fst.sub continuous_snd).abs.aestronglyMeasurable).symm

/-- **Bivariate Gini index** `bivariateGiniIndex π` (Definition 2). -/
def bivariateGiniIndex (π : Measure (ℝ × ℝ)) : ℝ :=
  bivariateGmd π / ((∫ z : ℝ × ℝ, z.1 ∂π) + ∫ z : ℝ × ℝ, z.2 ∂π)

/-- Definitional unfolding of `ProbabilityTheory.bivariateGiniIndex`. -/
theorem bivariateGiniIndex_def (π : Measure (ℝ × ℝ)) :
    bivariateGiniIndex π = bivariateGmd π / ((∫ z : ℝ × ℝ, z.1 ∂π) + ∫ z : ℝ × ℝ, z.2 ∂π) := (rfl)

/-- Nonnegativity of `ProbabilityTheory.bivariateGiniIndex` on nonnegative joint laws. -/
theorem bivariateGiniIndex_nonneg {π : Measure (ℝ × ℝ)}
    (h1 : 0 ≤ᵐ[π] Prod.fst) (h2 : 0 ≤ᵐ[π] Prod.snd) :
    0 ≤ bivariateGiniIndex π :=
  div_nonneg (bivariateGmd_nonneg π)
    (add_nonneg (integral_nonneg_of_ae h1) (integral_nonneg_of_ae h2))

/-- Range `[0, 1]` of `ProbabilityTheory.bivariateGiniIndex` for nonnegative integrable pairs. -/
theorem bivariateGiniIndex_mem_Icc {π : Measure (ℝ × ℝ)}
    (h1 : 0 ≤ᵐ[π] Prod.fst) (h2 : 0 ≤ᵐ[π] Prod.snd)
    (hi1 : Integrable Prod.fst π) (hi2 : Integrable Prod.snd π) :
    bivariateGiniIndex π ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨bivariateGiniIndex_nonneg h1 h2, ?_⟩
  have hden_nn : 0 ≤ (∫ z : ℝ × ℝ, z.1 ∂π) + ∫ z : ℝ × ℝ, z.2 ∂π :=
    add_nonneg (integral_nonneg_of_ae h1) (integral_nonneg_of_ae h2)
  rcases eq_or_lt_of_le hden_nn with h0 | hpos
  · rw [bivariateGiniIndex_def, ← h0, div_zero]; exact zero_le_one
  · rw [bivariateGiniIndex_def, div_le_one hpos, bivariateGmd_def, ← integral_add hi1 hi2]
    refine integral_mono_ae (hi1.sub hi2).abs (hi1.add hi2) ?_
    filter_upwards [h1, h2] with z hz1 hz2
    exact (abs_sub z.1 z.2).trans (by rw [abs_of_nonneg hz1, abs_of_nonneg hz2])

/-- Random-variable **bivariate Gini index** `bivariateGiniIndexRV P X Y` (Definition 2). -/
def bivariateGiniIndexRV {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  bivariateGmdRV P X Y / ((∫ ω, X ω ∂P) + ∫ ω, Y ω ∂P)

/-- Definitional unfolding of `ProbabilityTheory.bivariateGiniIndexRV`. -/
theorem bivariateGiniIndexRV_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) :
    bivariateGiniIndexRV P X Y = bivariateGmdRV P X Y / ((∫ ω, X ω ∂P) + ∫ ω, Y ω ∂P) := (rfl)

/-- Nonnegativity of `ProbabilityTheory.bivariateGiniIndexRV` for nonnegative variables. -/
theorem bivariateGiniIndexRV_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : 0 ≤ᵐ[P] X) (hY : 0 ≤ᵐ[P] Y) :
    0 ≤ bivariateGiniIndexRV P X Y :=
  div_nonneg (bivariateGmdRV_nonneg P X Y)
    (add_nonneg (integral_nonneg_of_ae hX) (integral_nonneg_of_ae hY))

/-- Symmetry of `ProbabilityTheory.bivariateGiniIndexRV`. -/
theorem bivariateGiniIndexRV_comm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) :
    bivariateGiniIndexRV P X Y = bivariateGiniIndexRV P Y X := by
  rw [bivariateGiniIndexRV_def, bivariateGiniIndexRV_def, bivariateGmdRV_comm, add_comm]

/-- Bridge from `bivariateGiniIndexRV` to `bivariateGiniIndex` of the joint pushforward law. -/
theorem bivariateGiniIndexRV_eq_bivariateGiniIndex_map {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    bivariateGiniIndexRV P X Y = bivariateGiniIndex (P.map fun ω ↦ (X ω, Y ω)) := by
  rw [bivariateGiniIndexRV_def, bivariateGiniIndex_def, bivariateGmdRV_eq_bivariateGmd_map hX hY,
    integral_map (hX.prodMk hY) measurable_fst.aestronglyMeasurable,
    integral_map (hX.prodMk hY) measurable_snd.aestronglyMeasurable]

/-- Range `[0, 1]` of `ProbabilityTheory.bivariateGiniIndexRV` for nonnegative integrable variables.
-/
theorem bivariateGiniIndexRV_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : 0 ≤ᵐ[P] X) (hY : 0 ≤ᵐ[P] Y)
    (hX_int : Integrable X P) (hY_int : Integrable Y P) :
    bivariateGiniIndexRV P X Y ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : 0 ≤ᵐ[P.map fun ω ↦ (X ω, Y ω)] Prod.fst :=
    (ae_map_iff (hX_int.aemeasurable.prodMk hY_int.aemeasurable)
      (measurableSet_le measurable_const measurable_fst)).mpr hX
  have h2 : 0 ≤ᵐ[P.map fun ω ↦ (X ω, Y ω)] Prod.snd :=
    (ae_map_iff (hX_int.aemeasurable.prodMk hY_int.aemeasurable)
      (measurableSet_le measurable_const measurable_snd)).mpr hY
  have hi1 : Integrable Prod.fst (P.map fun ω ↦ (X ω, Y ω)) :=
    (integrable_map_measure measurable_fst.aestronglyMeasurable
      (hX_int.aemeasurable.prodMk hY_int.aemeasurable)).mpr hX_int
  have hi2 : Integrable Prod.snd (P.map fun ω ↦ (X ω, Y ω)) :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable
      (hX_int.aemeasurable.prodMk hY_int.aemeasurable)).mpr hY_int
  rw [bivariateGiniIndexRV_eq_bivariateGiniIndex_map hX_int.aemeasurable hY_int.aemeasurable]
  exact bivariateGiniIndex_mem_Icc h1 h2 hi1 hi2

private lemma integrable_fst_snd_of_isCoupling {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : Integrable id μ) (hν : Integrable id ν) :
    Integrable Prod.fst π ∧ Integrable Prod.snd π :=
  ⟨(integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mp
      (by rwa [← Measure.fst, hπ.fst_eq]),
    (integrable_map_measure aestronglyMeasurable_id measurable_snd.aemeasurable).mp
      (by rwa [← Measure.snd, hπ.snd_eq])⟩

private lemma integral_fst_snd_of_isCoupling {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    (hπ : TauCeti.IsCoupling π μ ν) :
    (∫ z : ℝ × ℝ, z.1 ∂π) = (∫ x : ℝ, x ∂μ) ∧ (∫ z : ℝ × ℝ, z.2 ∂π) = ∫ y : ℝ, y ∂ν :=
  ⟨by rw [← hπ.fst_eq, Measure.fst]; exact (integral_map measurable_fst.aemeasurable
      aestronglyMeasurable_id).symm,
    by rw [← hπ.snd_eq, Measure.snd]; exact (integral_map measurable_snd.aemeasurable
      aestronglyMeasurable_id).symm⟩

/-- **Capaldo–Navarro survival bounds on `bivariateGmd`** (measure-level, Remark L1893–1927). -/
theorem bivariateGmd_bounds_of_survival {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν)
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    (∫ t, |(1 - cdf μ t) - (1 - cdf ν t)|) ≤ bivariateGmd π ∧
      bivariateGmd π ≤ ∫ t, (1 - |(1 - cdf μ t) + (1 - cdf ν t) - 1|) := by
  have _ := hπ.isProbabilityMeasure; have _ := hπ.isProbabilityMeasure_right
  obtain ⟨hi1, hi2⟩ := integrable_fst_snd_of_isCoupling hπ hμ hν
  simpa only [bivariateGmd_def] using integral_abs_survival_sub_le_and_le_one_sub_survival_of_hasLaw
    ⟨measurable_fst.aemeasurable, hπ.fst_eq⟩ ⟨measurable_snd.aemeasurable, hπ.snd_eq⟩ hi1 hi2

/-- **Capaldo–Navarro survival bounds on `bivariateGmdRV`** (random-variable level,
Remark L1893–1927). -/
theorem bivariateGmdRV_bounds_of_survival {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (hXInt : Integrable X P) (hYInt : Integrable Y P) :
    (∫ t, |(1 - cdf μ t) - (1 - cdf ν t)|) ≤ bivariateGmdRV P X Y ∧
      bivariateGmdRV P X Y ≤ ∫ t, (1 - |(1 - cdf μ t) + (1 - cdf ν t) - 1|) := by
  simpa only [bivariateGmdRV_def] using
    integral_abs_survival_sub_le_and_le_one_sub_survival_of_hasLaw hX hY hXInt hYInt

/-- **Capaldo–Navarro survival bounds on `bivariateGiniIndex`** (measure-level,
Remark L1893–1927). -/
theorem bivariateGiniIndex_bounds_of_survival {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν)
    (h1 : 0 ≤ᵐ[π] Prod.fst) (h2 : 0 ≤ᵐ[π] Prod.snd)
    (hμ : Integrable id μ) (hν : Integrable id ν)
    (hpos : 0 < (∫ z : ℝ × ℝ, z.1 ∂π) + ∫ z : ℝ × ℝ, z.2 ∂π) :
    ((∫ t, |(1 - cdf μ t) - (1 - cdf ν t)|) /
        ((∫ z : ℝ × ℝ, z.1 ∂π) + ∫ z : ℝ × ℝ, z.2 ∂π) ≤ bivariateGiniIndex π ∧
      bivariateGiniIndex π ≤
        (∫ t, (1 - |(1 - cdf μ t) + (1 - cdf ν t) - 1|)) /
          ((∫ z : ℝ × ℝ, z.1 ∂π) + ∫ z : ℝ × ℝ, z.2 ∂π)) ∧
      bivariateGiniIndex π ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hi1, hi2⟩ := integrable_fst_snd_of_isCoupling hπ hμ hν
  obtain ⟨hlo, hhi⟩ := bivariateGmd_bounds_of_survival hπ hμ hν
  rw [bivariateGiniIndex_def]
  exact ⟨⟨div_le_div_of_nonneg_right hlo hpos.le, div_le_div_of_nonneg_right hhi hpos.le⟩,
    bivariateGiniIndex_mem_Icc h1 h2 hi1 hi2⟩

/-- **Capaldo–Navarro survival bounds on `bivariateGiniIndexRV`** (random-variable level,
Remark L1893–1927). -/
theorem bivariateGiniIndexRV_bounds_of_survival {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P)
    (hX_nn : 0 ≤ᵐ[P] X) (hY_nn : 0 ≤ᵐ[P] Y)
    (hX_int : Integrable X P) (hY_int : Integrable Y P)
    (hpos : 0 < (∫ ω, X ω ∂P) + ∫ ω, Y ω ∂P) :
    ((∫ t, |(1 - cdf μ t) - (1 - cdf ν t)|) / ((∫ ω, X ω ∂P) + ∫ ω, Y ω ∂P) ≤
        bivariateGiniIndexRV P X Y ∧
      bivariateGiniIndexRV P X Y ≤
        (∫ t, (1 - |(1 - cdf μ t) + (1 - cdf ν t) - 1|)) /
          ((∫ ω, X ω ∂P) + ∫ ω, Y ω ∂P)) ∧
      bivariateGiniIndexRV P X Y ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hlo, hhi⟩ := bivariateGmdRV_bounds_of_survival hX hY hX_int hY_int
  rw [bivariateGiniIndexRV_def]
  exact ⟨⟨div_le_div_of_nonneg_right hlo hpos.le, div_le_div_of_nonneg_right hhi hpos.le⟩,
    bivariateGiniIndexRV_mem_Icc hX_nn hY_nn hX_int hY_int⟩

end BivariateGini

end Papers.arxiv_2606_06346
end
end
