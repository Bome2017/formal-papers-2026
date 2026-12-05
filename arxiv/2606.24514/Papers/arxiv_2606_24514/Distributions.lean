module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Dahlqvist, Mohamed Hamza Bandukara,
   Niki Omidvari, "Exact Evaluation of Probabilistic Programs with Cylindrical Algebraic
   Decomposition", arXiv:2606.24514 (v1), https://arxiv.org/abs/2606.24514v1, DOI:
   https://doi.org/10.1007/978-3-032-35298-9_5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.BetaDensity
public import PaperLib.Probability.Distributions.FourParamBeta
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Triangular.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Input Probability Distributions and Kolmogorov–Smirnov Grid Estimator

This module formalizes the input probability distributions on $[a, b]$ and the Kolmogorov–Smirnov
distance and finite percentile-grid estimator of Section 5 (`sections/experiment.tex`, lines 5–25
and Footnote 3) of *Exact Evaluation of Probabilistic Programs with Cylindrical Algebraic
Decomposition* (`arXiv:2606.24514v1`) in Lean with standard axioms, using canonical shared
carriers:

1. **Uniform distribution $\mathrm{U}(a, b)$**:
   `TauCeti.Probability.uniformPDFReal` and `TauCeti.Probability.uniformMeasure` with piecewise
   formula `uniformPDFReal_eq_div`, density representation `uniformMeasure_eq_withDensity_ofReal`,
   Lebesgue evaluation `uniformMeasure_real_apply`, and normalization `integral_uniformPDFReal`.
2. **Symmetric triangular distribution $\mathrm{T}(a, b)$ and printed split-point erratum**:
   `TauCeti.Probability.triangularPDFReal` and `TauCeti.Probability.triangularMeasure` at mode
   $(a + b) / 2$ (`triangularPDFReal_midpoint_eq`,
   `isProbabilityMeasure_triangularMeasure_midpoint`, `integral_triangularPDFReal_midpoint`),
   together with the literal printed formula `paperTriangularPdf` with split point
   $a + (a + b) / 2$, agreement when $a = 0$ (`paperTriangularPdf_zero_eq`), and non-unit
   integrals on $[1, 2]$ (`setIntegral_paperTriangularPdf_one_two_Ioc_ne_one` and
   `integral_paperTriangularPdf_one_two_ne_one`).
3. **$\mathrm{Beta}(2, 2, a, b)$ distribution**:
   `ProbabilityTheory.fourParamBetaPDFReal 2 2` and `ProbabilityTheory.fourParamBetaMeasure 2 2`
   with $\mathrm{B}(2, 2) = 1 / 6$ (`real_beta_two_two`), closed-form polynomial density
   `fourParamBetaPDFReal_two_two_eq`, probability measure certification
   `isProbabilityMeasure_fourParamBetaMeasure_two_two`, and unit integral
   `integral_fourParamBetaPDFReal_two_two`.
4. **Kolmogorov–Smirnov distance and finite percentile-grid estimator**:
   `ProbabilityTheory.kolmogorovSmirnovDist` and `ksGridEstimate` with lower-bound theorem
   `ksGridEstimate_le_kolmogorovSmirnovDist`, `equidistantGrid`, and empirical measure
   specialization `ksGridEstimate_empirical_le` on `TauCeti.Probability.empiricalMeasureOfFintype`.

## Main declarations

- `Papers.arxiv_2606_24514.uniformPDFReal_eq_div`,
  `Papers.arxiv_2606_24514.uniformMeasure_eq_withDensity_ofReal`,
  `Papers.arxiv_2606_24514.uniformMeasure_real_apply`,
  `Papers.arxiv_2606_24514.integral_uniformPDFReal`: uniform distribution $\mathrm{U}(a, b)$.
- `Papers.arxiv_2606_24514.triangularPDFReal_midpoint_eq`,
  `Papers.arxiv_2606_24514.isProbabilityMeasure_triangularMeasure_midpoint`,
  `Papers.arxiv_2606_24514.integral_triangularPDFReal_midpoint`,
  `Papers.arxiv_2606_24514.paperTriangularPdf`,
  `Papers.arxiv_2606_24514.paperTriangularPdf_zero_eq`,
  `Papers.arxiv_2606_24514.integral_paperTriangularPdf_one_two_ne_one`: symmetric triangular
  distribution $\mathrm{T}(a, b)$ and printed split-point analysis.
- `Papers.arxiv_2606_24514.real_beta_two_two`,
  `Papers.arxiv_2606_24514.fourParamBetaPDFReal_two_two_eq`,
  `Papers.arxiv_2606_24514.isProbabilityMeasure_fourParamBetaMeasure_two_two`,
  `Papers.arxiv_2606_24514.integral_fourParamBetaPDFReal_two_two`: $\mathrm{Beta}(2, 2, a, b)$
  distribution.
- `Papers.arxiv_2606_24514.ksGridEstimate`, `Papers.arxiv_2606_24514.ksGridEstimate_nonneg`,
  `Papers.arxiv_2606_24514.ksGridEstimate_le_kolmogorovSmirnovDist`,
  `Papers.arxiv_2606_24514.equidistantGrid`,
  `Papers.arxiv_2606_24514.ksGridEstimate_empirical_le`: finite percentile-grid Kolmogorov–Smirnov
  estimator and lower bound.

## Source correspondence

- Section 5 (`\label{sec:experiments}` in `sections/experiment.tex`):
  - Input distributions on $[a, b]$ (lines 5–14): `uniformPDFReal_eq_div`,
    `uniformMeasure_real_apply`, `triangularPDFReal_midpoint_eq`,
    `isProbabilityMeasure_triangularMeasure_midpoint`, `paperTriangularPdf`,
    `fourParamBetaPDFReal_two_two_eq`, `isProbabilityMeasure_fourParamBetaMeasure_two_two`.
  - Kolmogorov–Smirnov distance and 1000-percentile grid estimator (lines 20–25 and Footnote 3):
    `ksGridEstimate`, `ksGridEstimate_le_kolmogorovSmirnovDist`, `equidistantGrid`,
    `ksGridEstimate_empirical_le`.

## Formalization Notes

- In Section 5 (`sections/experiment.tex`, lines 7–10, in `arXiv:2606.24514v1`), the displayed
  piecewise PDF $f_{\mathrm{T}}(x)$ of the symmetric triangular distribution $\mathrm{T}(a, b)$
  writes the midpoint threshold as $a + \tfrac{a + b}{2}$ rather than $\tfrac{a + b}{2}$ (which
  equals $a + \tfrac{b - a}{2}$). When $a = 0$, the two expressions agree
  (`paperTriangularPdf_zero_eq`). When $a = 1$ and $b = 2$ (as in the `sum` benchmark on
  $\mathrm{T}(1, 2)$ in `sections/appendix.tex`, line 131), the threshold $a + \tfrac{a + b}{2} =
  \tfrac{5}{2}$ exceeds $b = 2$, so the printed formula integrates to $2 \ne 1$ on $(1, 2]$
  (`setIntegral_paperTriangularPdf_one_two_Ioc_ne_one`) and to $\tfrac{9}{2} \ne 1$ on $\mathbb{R}$
  (`integral_paperTriangularPdf_one_two_ne_one`), whereas
  `TauCeti.Probability.triangularPDFReal a b ((a + b) / 2)` integrates to $1$ for all $a < b$
  (`integral_triangularPDFReal_midpoint`).
-/

public section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2606_24514

/-! ### Uniform Distribution $\mathrm{U}(a, b)$ -/

/-- `TauCeti.Probability.uniformPDFReal a b x` equals `1 / (b - a)` on $(a, b]$ and `0` outside. -/
theorem uniformPDFReal_eq_div (a b x : ℝ) :
    TauCeti.Probability.uniformPDFReal a b x = if a < x ∧ x ≤ b then 1 / (b - a) else 0 := by
  by_cases hx : a < x ∧ x ≤ b
  · rw [TauCeti.Probability.uniformPDFReal_of_mem hx, ite_eq_left hx, one_div]
  · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx, ite_eq_right hx]

/-- `TauCeti.Probability.uniformMeasure a b` is Lebesgue measure weighted by
`ENNReal.ofReal ∘ TauCeti.Probability.uniformPDFReal a b`. -/
theorem uniformMeasure_eq_withDensity_ofReal (a b : ℝ) :
    TauCeti.Probability.uniformMeasure a b =
      volume.withDensity (fun x ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal a b x)) := by
  rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal x

/-- Explicit real-valued evaluation of `TauCeti.Probability.uniformMeasure a b` on any measurable
set $S \subseteq \mathbb{R}$ for $a < b$. -/
theorem uniformMeasure_real_apply {a b : ℝ} (hab : a < b) {S : Set ℝ} (hS : MeasurableSet S) :
    (TauCeti.Probability.uniformMeasure a b).real S =
      (volume (Set.Ioc a b ∩ S)).toReal / (b - a) := by
  have hpos : 0 ≤ 1 / (b - a) := div_nonneg zero_le_one (sub_nonneg.mpr hab.le)
  have hfun : (fun x ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal a b x)) =
      (Set.Ioc a b).indicator (fun _ ↦ ENNReal.ofReal (1 / (b - a))) := by
    ext x
    rw [uniformPDFReal_eq_div, Set.indicator_apply]
    by_cases hx : a < x ∧ x ≤ b
    · have hx' : x ∈ Set.Ioc a b := hx
      rw [ite_eq_left hx, ite_eq_left hx']
    · have hx' : x ∉ Set.Ioc a b := hx
      rw [ite_eq_right hx, ite_eq_right hx', ENNReal.ofReal_zero]
  rw [Measure.real, uniformMeasure_eq_withDensity_ofReal, hfun,
    withDensity_indicator measurableSet_Ioc, withDensity_apply _ hS,
    setLIntegral_const, Measure.restrict_apply hS, Set.inter_comm,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos, one_div_mul_eq_div]

/-- For $a < b$, the Lebesgue integral of `TauCeti.Probability.uniformPDFReal a b` over $\mathbb{R}$
is $1$. -/
theorem integral_uniformPDFReal {a b : ℝ} (hab : a < b) :
    ∫ x, TauCeti.Probability.uniformPDFReal a b x = 1 := by
  have hsub : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hfun : TauCeti.Probability.uniformPDFReal a b =
      (Set.Ioc a b).indicator (fun _ ↦ (b - a)⁻¹) := by
    ext x
    by_cases hx : x ∈ Set.Ioc a b
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hx, Set.indicator_of_mem hx]
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx, Set.indicator_of_notMem hx]
  rw [hfun, integral_indicator measurableSet_Ioc, setIntegral_const, Measure.real,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul,
    mul_inv_cancel₀ hsub]

/-! ### Symmetric Triangular Distribution $\mathrm{T}(a, b)$ and Printed Split-Point Erratum -/

/-- For $a < b$, `TauCeti.Probability.triangularPDFReal a b ((a + b) / 2)` matches the symmetric
piecewise linear tent density with split point $(a + b) / 2$. -/
theorem triangularPDFReal_midpoint_eq {a b : ℝ} (hab : a < b) (x : ℝ) :
    TauCeti.Probability.triangularPDFReal a b ((a + b) / 2) x =
      if a < x ∧ x < (a + b) / 2 then 4 * (x - a) / (b - a) ^ 2
      else if (a + b) / 2 ≤ x ∧ x < b then 4 * (b - x) / (b - a) ^ 2
      else 0 := by
  have hsub : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hmid1 : a ≤ (a + b) / 2 := by linarith
  have hmid2 : (a + b) / 2 ≤ b := by linarith
  by_cases h1 : a < x ∧ x < (a + b) / 2
  · rw [ite_eq_left h1, TauCeti.Probability.triangularPDFReal_of_mem_Ioo_left hmid2 h1]
    have hca : (a + b) / 2 - a = (b - a) / 2 := by ring
    rw [hca]
    field_simp
    ring
  · rw [ite_eq_right h1]
    by_cases h2 : (a + b) / 2 ≤ x ∧ x < b
    · have hax : a < x := lt_of_lt_of_le (by linarith) h2.1
      rw [ite_eq_left h2, TauCeti.Probability.triangularPDFReal_of_mem_Ico_right hmid1 hax h2]
      have hbc : b - (a + b) / 2 = (b - a) / 2 := by ring
      rw [hbc]
      field_simp
      ring
    · have hx_not_mem : x ∉ Set.Ioo a b := by
        rintro ⟨hax, hxb⟩
        rcases lt_or_ge x ((a + b) / 2) with hlt | hge
        · exact h1 ⟨hax, hlt⟩
        · exact h2 ⟨hge, hxb⟩
      rw [ite_eq_right h2, TauCeti.Probability.triangularPDFReal_of_notMem_Ioo hx_not_mem]

/-- For $a < b$, `TauCeti.Probability.triangularMeasure a b ((a + b) / 2)` is a probability
measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_triangularMeasure_midpoint {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (TauCeti.Probability.triangularMeasure a b ((a + b) / 2)) :=
  TauCeti.Probability.isProbabilityMeasure_triangularMeasure hab (by linarith) (by linarith)

/-- For $a < b$, `TauCeti.Probability.triangularPDFReal a b ((a + b) / 2)` integrates to $1$ over
$\mathbb{R}$. -/
theorem integral_triangularPDFReal_midpoint {a b : ℝ} (hab : a < b) :
    ∫ x, TauCeti.Probability.triangularPDFReal a b ((a + b) / 2) x = 1 :=
  TauCeti.Probability.integral_triangularPDFReal hab (by linarith) (by linarith)

/-- The literal piecewise function printed for $f_{\mathrm{T}}(x)$ in Section 5, where the split
threshold is written $a + (a + b) / 2$. -/
noncomputable def paperTriangularPdf (a b x : ℝ) : ℝ :=
  if a < x ∧ x ≤ a + (a + b) / 2 then 4 * (x - a) / (b - a) ^ 2
  else if a + (a + b) / 2 < x ∧ x ≤ b then 4 * (b - x) / (b - a) ^ 2
  else 0

/-- Explicit definitional formula for `paperTriangularPdf`. -/
theorem paperTriangularPdf_def (a b x : ℝ) :
    paperTriangularPdf a b x =
      if a < x ∧ x ≤ a + (a + b) / 2 then 4 * (x - a) / (b - a) ^ 2
      else if a + (a + b) / 2 < x ∧ x ≤ b then 4 * (b - x) / (b - a) ^ 2
      else 0 := by rfl

/-- When $a = 0$, the printed formula `paperTriangularPdf 0 b x` agrees identically with the
symmetric triangular density `TauCeti.Probability.triangularPDFReal 0 b ((0 + b) / 2) x`. -/
theorem paperTriangularPdf_zero_eq (b x : ℝ) :
    paperTriangularPdf 0 b x = TauCeti.Probability.triangularPDFReal 0 b ((0 + b) / 2) x := by
  rcases le_or_gt b 0 with hb | hb
  · have h1 : ¬ ((0 : ℝ) < x ∧ x ≤ 0 + (0 + b) / 2) := by
      rintro ⟨hx0, hxb⟩
      linarith
    have h2 : ¬ ((0 : ℝ) + (0 + b) / 2 < x ∧ x ≤ b) := by
      rintro ⟨hbx, hxb⟩
      linarith
    have hx_not_mem : x ∉ Set.Ioo (0 : ℝ) b := by
      rintro ⟨hx0, hxb⟩
      linarith
    rw [paperTriangularPdf_def, ite_eq_right h1, ite_eq_right h2,
      TauCeti.Probability.triangularPDFReal_of_notMem_Ioo hx_not_mem]
  · rw [paperTriangularPdf_def, triangularPDFReal_midpoint_eq hb]
    simp only [zero_add, sub_zero]
    rcases lt_trichotomy x (b / 2) with hlt | rfl | hgt
    · by_cases hx0 : 0 < x
      · rw [ite_eq_left ⟨hx0, hlt.le⟩, ite_eq_left ⟨hx0, hlt⟩]
      · have h1 : ¬ (0 < x ∧ x ≤ b / 2) := fun h ↦ hx0 h.1
        have h1' : ¬ (0 < x ∧ x < b / 2) := fun h ↦ hx0 h.1
        have h2 : ¬ (b / 2 < x ∧ x ≤ b) := fun h ↦ hlt.not_gt h.1
        have h2' : ¬ (b / 2 ≤ x ∧ x < b) := fun h ↦ hlt.not_ge h.1
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1', ite_eq_right h2']
    · have h1 : 0 < b / 2 ∧ b / 2 ≤ b / 2 := ⟨half_pos hb, le_rfl⟩
      have h1' : ¬ (0 < b / 2 ∧ b / 2 < b / 2) := fun h ↦ lt_irrefl _ h.2
      have h2' : b / 2 ≤ b / 2 ∧ b / 2 < b := ⟨le_rfl, half_lt_self hb⟩
      rw [ite_eq_left h1, ite_eq_right h1', ite_eq_left h2']
      ring
    · have h1 : ¬ (0 < x ∧ x ≤ b / 2) := fun h ↦ hgt.not_ge h.2
      have h1' : ¬ (0 < x ∧ x < b / 2) := fun h ↦ hgt.not_gt h.2
      rw [ite_eq_right h1, ite_eq_right h1']
      rcases lt_trichotomy x b with hxb | rfl | hxb
      · rw [ite_eq_left ⟨hgt, hxb.le⟩, ite_eq_left ⟨hgt.le, hxb⟩]
      · rw [ite_eq_left ⟨hgt, le_rfl⟩, ite_eq_right (fun h ↦ lt_irrefl _ h.2)]
        ring
      · rw [ite_eq_right (fun h ↦ hxb.not_ge h.2), ite_eq_right (fun h ↦ hxb.not_gt h.2)]

/-- When $a = 1$ and $b = 2$ (as in the `sum` benchmark on $\mathrm{T}(1, 2)$), the first branch
$4(x - 1) / (2 - 1)^2$ of `paperTriangularPdf 1 2` active on all of $(1, 2]$ integrates to $2$
over $(1, 2]$. -/
theorem integral_Ioc_one_two_triangular_branch :
    ∫ x in Set.Ioc (1 : ℝ) 2, (4 * (x - 1) / (2 - 1) ^ 2 : ℝ) = 2 := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (fun x : ℝ ↦ 2 * (x - 1) ^ 2) (4 * (x - 1) / (2 - 1) ^ 2) x := by
    intro x _
    have hd : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2) (2 * (x - 1) ^ (2 - 1) * 1) x :=
      ((hasDerivAt_id x).sub_const (1 : ℝ)).pow 2
    convert hd.const_mul 2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ 4 * (x - 1) / (2 - 1) ^ 2).intervalIntegrable _ _)]
  norm_num

/-- On the interval $(1, 2]$, `paperTriangularPdf 1 2` integrates to $2$. -/
theorem setIntegral_paperTriangularPdf_one_two_Ioc :
    ∫ x in Set.Ioc (1 : ℝ) 2, paperTriangularPdf 1 2 x = 2 := by
  have hcongr : EqOn (paperTriangularPdf 1 2)
      (fun x : ℝ ↦ 4 * (x - 1) / (2 - 1) ^ 2) (Set.Ioc 1 2) := by
    intro x hx
    rcases hx with ⟨hx1, hx2⟩
    have hle : x ≤ 1 + (1 + 2) / 2 := by linarith
    rw [paperTriangularPdf_def, ite_eq_left ⟨hx1, hle⟩]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_Ioc_one_two_triangular_branch]

/-- On the interval $(1, 2]$, the integral of `paperTriangularPdf 1 2` is not equal to $1$. -/
theorem setIntegral_paperTriangularPdf_one_two_Ioc_ne_one :
    ∫ x in Set.Ioc (1 : ℝ) 2, paperTriangularPdf 1 2 x ≠ 1 := by
  rw [setIntegral_paperTriangularPdf_one_two_Ioc]
  norm_num

/-- Over all of $\mathbb{R}$, `paperTriangularPdf 1 2` is supported on $(1, 5 / 2]$ and integrates
to $9 / 2$. -/
theorem integral_paperTriangularPdf_one_two :
    ∫ x, paperTriangularPdf 1 2 x = 9 / 2 := by
  have hfun : paperTriangularPdf 1 2 =
      (Set.Ioc (1 : ℝ) (5 / 2)).indicator (fun x : ℝ ↦ 4 * (x - 1)) := by
    ext x
    rw [paperTriangularPdf_def]
    by_cases hx : x ∈ Set.Ioc (1 : ℝ) (5 / 2)
    · have h1 : (1 : ℝ) < x ∧ x ≤ 1 + (1 + 2) / 2 := ⟨hx.1, by linarith [hx.2]⟩
      rw [ite_eq_left h1, Set.indicator_of_mem hx]
      ring
    · have h1 : ¬ ((1 : ℝ) < x ∧ x ≤ 1 + (1 + 2) / 2) := by
        rintro ⟨ha, hb⟩
        exact hx ⟨ha, by linarith⟩
      have h2 : ¬ ((1 : ℝ) + (1 + 2) / 2 < x ∧ x ≤ 2) := by
        rintro ⟨ha, hb⟩
        linarith
      rw [ite_eq_right h1, ite_eq_right h2, Set.indicator_of_notMem hx]
  rw [hfun, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 5 / 2)]
  have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) (5 / 2),
      HasDerivAt (fun x : ℝ ↦ 2 * (x - 1) ^ 2) (4 * (x - 1)) x := by
    intro x _
    have hd : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2) (2 * (x - 1) ^ (2 - 1) * 1) x :=
      ((hasDerivAt_id x).sub_const (1 : ℝ)).pow 2
    convert hd.const_mul 2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ 4 * (x - 1)).intervalIntegrable _ _)]
  norm_num

/-- The literal formula `paperTriangularPdf 1 2` does not integrate to $1$ over $\mathbb{R}$. -/
theorem integral_paperTriangularPdf_one_two_ne_one :
    ∫ x, paperTriangularPdf 1 2 x ≠ 1 := by
  rw [integral_paperTriangularPdf_one_two]
  norm_num

/-! ### $\mathrm{Beta}(2, 2, a, b)$ Distribution -/

/-- Exact Beta function value $\mathrm{B}(2, 2) = 1 / 6$. -/
theorem real_beta_two_two : ProbabilityTheory.beta 2 2 = 1 / 6 := by
  rw [ProbabilityTheory.beta]
  have hg2 : Real.Gamma (2 : ℝ) = (Nat.factorial 1 : ℝ) := by
    simpa only [Nat.cast_one, one_add_one_eq_two] using Real.Gamma_nat_eq_factorial 1
  have hg4 : Real.Gamma (2 + 2 : ℝ) = (Nat.factorial 3 : ℝ) := by
    have h4 : (2 : ℝ) + 2 = ((3 : ℕ) : ℝ) + 1 := by norm_num
    rw [h4, Real.Gamma_nat_eq_factorial 3]
  rw [hg2, hg4]
  norm_num [Nat.factorial]

/-- `ProbabilityTheory.fourParamBetaPDFReal 2 2 a b x` equals `6 * (x - a) * (b - x) / (b - a) ^ 3`
on $[a, b]$ and `0` outside. -/
theorem fourParamBetaPDFReal_two_two_eq (a b x : ℝ) :
    ProbabilityTheory.fourParamBetaPDFReal 2 2 a b x =
      if a ≤ x ∧ x ≤ b then 6 * (x - a) * (b - x) / (b - a) ^ 3 else 0 := by
  by_cases hx : x ∈ Set.Ioo a b
  · have hsub : b - a ≠ 0 := sub_ne_zero.mpr (hx.1.trans hx.2).ne'
    rw [ProbabilityTheory.fourParamBetaPDFReal_of_mem_Ioo hx,
      ProbabilityTheory.fourParamBetaKernel_def, real_beta_two_two,
      ite_eq_left ⟨hx.1.le, hx.2.le⟩]
    have hp1 : (x - a) ^ ((2 : ℝ) - 1) = x - a := by norm_num
    have hq1 : (b - x) ^ ((2 : ℝ) - 1) = b - x := by norm_num
    have hpq : (b - a) ^ ((2 : ℝ) + 2 - 1) = (b - a) ^ 3 := by
      rw [show (2 : ℝ) + 2 - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    rw [hp1, hq1, hpq]
    field_simp
  · have hzero : ProbabilityTheory.fourParamBetaPDFReal 2 2 a b x = 0 := by
      rcases le_or_gt x a with hxa | hax
      · exact ProbabilityTheory.fourParamBetaPDFReal_eq_zero_of_le_left hxa
      · have hbx : b ≤ x := not_lt.mp fun hxb ↦ hx ⟨hax, hxb⟩
        exact ProbabilityTheory.fourParamBetaPDFReal_eq_zero_of_right_le hbx
    rw [hzero]
    by_cases hIcc : a ≤ x ∧ x ≤ b
    · rw [ite_eq_left hIcc]
      rcases hIcc.1.eq_or_lt with rfl | hax
      · simp
      · have hbx : x = b := le_antisymm hIcc.2 (not_lt.mp fun hxb ↦ hx ⟨hax, hxb⟩)
        subst hbx
        simp
    · rw [ite_eq_right hIcc]

/-- `ProbabilityTheory.fourParamBetaMeasure 2 2 a b` is a probability measure on $\mathbb{R}$ for
all $a, b : \mathbb{R}$. -/
theorem isProbabilityMeasure_fourParamBetaMeasure_two_two (a b : ℝ) :
    IsProbabilityMeasure (ProbabilityTheory.fourParamBetaMeasure 2 2 a b) :=
  ProbabilityTheory.isProbabilityMeasure_fourParamBetaMeasure (by norm_num) (by norm_num) a b

/-- For $a < b$, the Lebesgue integral of `ProbabilityTheory.fourParamBetaPDFReal 2 2 a b` over
$\mathbb{R}$ is $1$. -/
theorem integral_fourParamBetaPDFReal_two_two {a b : ℝ} (hab : a < b) :
    ∫ x, ProbabilityTheory.fourParamBetaPDFReal 2 2 a b x = 1 :=
  ProbabilityTheory.integral_fourParamBetaPDFReal_eq_one (by norm_num) (by norm_num) hab

/-! ### Kolmogorov–Smirnov Distance and Finite Percentile-Grid Estimator -/

/-- Finite percentile-grid estimator
$\max_{0 \le i \le n} |F_{\mu}(\mathrm{pts}_i) - F_{\nu}(\mathrm{pts}_i)|$ for the
Kolmogorov–Smirnov distance between two measures $\mu, \nu$ on $\mathbb{R}$ over $n + 1$
evaluation points (e.g., $1000$ equidistant percentiles). -/
noncomputable def ksGridEstimate {n : ℕ} (μ ν : Measure ℝ) (pts : Fin (n + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i ↦ |ProbabilityTheory.cdf μ (pts i) - ProbabilityTheory.cdf ν (pts i)|)

/-- Explicit definitional formula for `ksGridEstimate`. -/
theorem ksGridEstimate_def {n : ℕ} (μ ν : Measure ℝ) (pts : Fin (n + 1) → ℝ) :
    ksGridEstimate μ ν pts =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ |ProbabilityTheory.cdf μ (pts i) - ProbabilityTheory.cdf ν (pts i)|) := by rfl

/-- The finite grid Kolmogorov–Smirnov estimator is nonnegative. -/
theorem ksGridEstimate_nonneg {n : ℕ} (μ ν : Measure ℝ) (pts : Fin (n + 1) → ℝ) :
    0 ≤ ksGridEstimate μ ν pts := by
  rw [ksGridEstimate_def]
  exact le_trans (abs_nonneg _)
    (Finset.le_sup'
      (fun i : Fin (n + 1) ↦ |ProbabilityTheory.cdf μ (pts i) - ProbabilityTheory.cdf ν (pts i)|)
      (Finset.mem_univ 0))

/-- The finite grid Kolmogorov–Smirnov estimator over any finite sample of points is bounded above
by `ProbabilityTheory.kolmogorovSmirnovDist μ ν`. -/
theorem ksGridEstimate_le_kolmogorovSmirnovDist {n : ℕ} (μ ν : Measure ℝ)
    (pts : Fin (n + 1) → ℝ) :
    ksGridEstimate μ ν pts ≤ ProbabilityTheory.kolmogorovSmirnovDist μ ν := by
  rw [ksGridEstimate_def]
  exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
    ProbabilityTheory.abs_cdf_sub_le_kolmogorovSmirnovDist μ ν (pts i)

/-- Equidistant $(n + 1)$-point evaluation grid $a + \frac{i}{n}(b - a)$ on $[a, b]$. -/
noncomputable def equidistantGrid (a b : ℝ) (n : ℕ) : Fin (n + 1) → ℝ :=
  fun i ↦ a + (i : ℝ) / (n : ℝ) * (b - a)

/-- Explicit definitional formula for `equidistantGrid`. -/
theorem equidistantGrid_def (a b : ℝ) (n : ℕ) :
    equidistantGrid a b n = fun i : Fin (n + 1) ↦ a + (i : ℝ) / (n : ℝ) * (b - a) := by rfl

/-- Pointwise evaluation of `equidistantGrid`. -/
theorem equidistantGrid_apply (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    equidistantGrid a b n i = a + (i : ℝ) / (n : ℝ) * (b - a) := by rfl

/-- The initial point of `equidistantGrid a b n` is $a$. -/
@[simp]
theorem equidistantGrid_zero (a b : ℝ) (n : ℕ) :
    equidistantGrid a b n 0 = a := by
  rw [equidistantGrid_apply, Fin.val_zero, Nat.cast_zero, zero_div, zero_mul, add_zero]

/-- For $n \ne 0$, the final point of `equidistantGrid a b n` is $b$. -/
theorem equidistantGrid_last (a b : ℝ) {n : ℕ} (hn : n ≠ 0) :
    equidistantGrid a b n (Fin.last n) = b := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [equidistantGrid_apply, Fin.val_last, div_self hn', one_mul]
  ring

/-- The finite grid Kolmogorov–Smirnov estimator comparing a distribution $\mu$ against the
empirical measure `TauCeti.Probability.empiricalMeasureOfFintype sample` of an $(n + 1)$-point
Monte-Carlo sample is bounded above by the true Kolmogorov–Smirnov distance
`ProbabilityTheory.kolmogorovSmirnovDist`. -/
theorem ksGridEstimate_empirical_le {n : ℕ} (μ : Measure ℝ) (sample : Fin (n + 1) → ℝ)
    (pts : Fin (n + 1) → ℝ) :
    ksGridEstimate μ (TauCeti.Probability.empiricalMeasureOfFintype sample : Measure ℝ) pts ≤
      ProbabilityTheory.kolmogorovSmirnovDist μ
        (TauCeti.Probability.empiricalMeasureOfFintype sample : Measure ℝ) :=
  ksGridEstimate_le_kolmogorovSmirnovDist μ
    (TauCeti.Probability.empiricalMeasureOfFintype sample : Measure ℝ) pts

end Papers.arxiv_2606_24514
