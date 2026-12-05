module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yiqi Tian and Bo Zeng, "A Primal Perspective on Distributionally Robust Optimization: An
Investigation on Modeling and Solution Strategies", arXiv:2608.04123 (2026-08-04),
https://arxiv.org/abs/2608.04123. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.MeasureTheory.Function.EssSup

import TauCeti.Probability.Quantile.Finite

/-!
# Risk Treatments, Conservatism Ordering, and Discrete Comparison

Lean 4 formalization of Section 2, Subsection 2.2 ("A Discussion on Risk Treatments",
`\eqref{eq_demo}`, `Table 1` `\label{tab:risk_treatments}`, `Example 1`, and Figure 1
`\label{Risk Measure Comparison}`) of Yiqi Tian and Bo Zeng, *A Primal Perspective on
Distributionally Robust Optimization: An Investigation on Modeling and Solution Strategies*,
`arXiv:2608.04123`.

## Main declarations

- **Table 1 risk treatments (`tab:risk_treatments`)**:
  - `Papers.«arxiv-2608.04123».supRisk`: supremum (worst-case) risk treatment
    $\sup_{\omega} a(\omega)$, with finite maximum characterization `supRisk_fintype_eq_sup'`.
  - `Papers.«arxiv-2608.04123».essSupRisk`: essential supremum $\mathrm{ess.sup}_P(a)$, with
    infimum characterization `essSupRisk_eq_sInf_measure_gt_zero`, attained least-element form
    `isLeast_essSupRisk_measure_gt_zero`, and finite-support characterization
    `isGreatest_essSupRisk_fintype`.
  - `Papers.«arxiv-2608.04123».cvarRisk`: Conditional Value-at-Risk
    $\mathrm{CVaR}_{1-\varepsilon}(a)$ via `ProbabilityTheory.rvExpectedShortfall`, with
    Rockafellar–Uryasev characterization `isLeast_cvarRisk_rockafellarUryasev`.
  - `Papers.«arxiv-2608.04123».varRisk`: Value-at-Risk $\mathrm{VaR}_{1-\varepsilon}(a)$ via
    `ProbabilityTheory.rvValueAtRisk`, with CDF infimum characterization `varRisk_eq_sInf_cdf_ge`
    and finite-law characterization `varRisk_finite_eq_iff`.
  - `Papers.«arxiv-2608.04123».expectationRisk`: expectation $\mathbb{E}_P[a]$, with finite-sum
    formula `expectationRisk_fintype_eq_sum`.
- **Conservatism spectrum**:
  - `Papers.«arxiv-2608.04123».expectationRisk_le_cvarRisk`,
    `Papers.«arxiv-2608.04123».varRisk_le_cvarRisk`,
    `Papers.«arxiv-2608.04123».cvarRisk_le_essSupRisk`,
    `Papers.«arxiv-2608.04123».varRisk_le_essSupRisk`,
    `Papers.«arxiv-2608.04123».expectationRisk_le_essSupRisk`,
    `Papers.«arxiv-2608.04123».essSupRisk_le_supRisk`, and bundled chain
    `Papers.«arxiv-2608.04123».riskTreatment_conservatism_chain`.
- **Single-variable demo problem (`eq_demo`)**:
  - `Papers.«arxiv-2608.04123».demoFeasible`,
    `Papers.«arxiv-2608.04123».demoFeasible_antitone_risk`,
    `Papers.«arxiv-2608.04123».isMaxOn_demoObj`,
    `Papers.«arxiv-2608.04123».isGreatest_demoObj`,
    `Papers.«arxiv-2608.04123».demoOptVal_lt_of_lt`.
- **Example 1 (`Fin 9` discrete comparison)**:
  - `Papers.«arxiv-2608.04123».exampleOneLoss`, `Papers.«arxiv-2608.04123».exampleOneWeights`,
    `Papers.«arxiv-2608.04123».exampleOneMeasure`, exact evaluations (`5`, `7`, `15 / 2`, `8`, `9`),
    strict inequality chain `Papers.«arxiv-2608.04123».exampleOne_strict_conservatism`, and
    optimal-value separation `Papers.«arxiv-2608.04123».exampleOne_demo_separation`.

## Source correspondence

- `main.tex` (Section 2.2, lines 137–210):
  - `\label{eq_demo}`: `demoFeasible`, `demoFeasible_antitone_risk`, `isMaxOn_demoObj`,
    `isGreatest_demoObj`, `demoOptVal_lt_of_lt`.
  - `\label{tab:risk_treatments}`: `supRisk`, `essSupRisk`, `cvarRisk`, `varRisk`,
    `expectationRisk`, and the conservatism inequalities.
  - `Example 1` and `\label{Risk Measure Comparison}`: `exampleOneLoss`, `exampleOneWeights`,
    `exampleOneMeasure`, `expectationRisk_exampleOne`, `varRisk_exampleOne`, `cvarRisk_exampleOne`,
    `essSupRisk_exampleOne`, `supRisk_exampleOne`, `exampleOne_strict_conservatism`,
    `exampleOne_demo_separation`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2608_04123

/-! ### 1. Table 1 risk treatments -/

section RiskTreatments

/-- **Supremum (worst-case) risk treatment**: $\sup_{\omega \in \Omega} a(\omega)$. -/
noncomputable def supRisk {Ω : Type*} (a : Ω → ℝ) : ℝ :=
  sSup (Set.range a)

/-- Definitional equality for `Papers.«arxiv-2608.04123».supRisk`. -/
lemma supRisk_def (Ω : Type*) : (supRisk (Ω := Ω)) = fun a ↦ sSup (Set.range a) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2608.04123».supRisk`. -/
@[simp, grind =] lemma supRisk_apply {Ω : Type*} (a : Ω → ℝ) :
    supRisk a = sSup (Set.range a) := rfl

/-- On a nonempty finite sample space, `supRisk a` equals the finite maximum of `a`. -/
theorem supRisk_fintype_eq_sup' {Ω : Type*} [Fintype Ω] [Nonempty Ω] (a : Ω → ℝ) :
    supRisk a = Finset.univ.sup' Finset.univ_nonempty a := by
  rw [supRisk_apply]
  obtain ⟨ω₀, _, hω₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
  refine IsGreatest.csSup_eq ⟨⟨ω₀, hω₀.symm⟩, ?_⟩
  rintro _ ⟨ω, rfl⟩
  exact Finset.le_sup' a (Finset.mem_univ ω)

/-- **Essential supremum risk treatment**: $\mathrm{ess.sup}_P(a)$. -/
noncomputable def essSupRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a : Ω → ℝ) : ℝ :=
  essSup a P

/-- Definitional equality for `Papers.«arxiv-2608.04123».essSupRisk`. -/
lemma essSupRisk_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    essSupRisk P = fun a ↦ essSup a P := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2608.04123».essSupRisk`. -/
@[simp, grind =] lemma essSupRisk_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a : Ω → ℝ) : essSupRisk P a = essSup a P := rfl

/-- Infimum characterization of `essSupRisk`: $\inf \{\eta \in \mathbb{R} : P(a > \eta) = 0\}$. -/
theorem essSupRisk_eq_sInf_measure_gt_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (a : Ω → ℝ) :
    essSupRisk P a = sInf {η : ℝ | P {ω | η < a ω} = 0} := by
  rw [essSupRisk_apply, essSup_eq_sInf]

private lemma isCoboundedUnder_le_ae_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (a : Ω → ℝ) :
    IsCoboundedUnder (· ≤ ·) (ae P) a := by
  have huniv : (⋃ n : ℕ, {ω : Ω | -(n : ℝ) < a ω}) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (-a ω)
    exact ⟨n, by linarith⟩
  have hne : ∃ n : ℕ, P {ω : Ω | -(n : ℝ) < a ω} ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : P Set.univ = 0 := by rw [← huniv, measure_iUnion_null hall]
    exact (IsProbabilityMeasure.ne_zero P) (Measure.measure_univ_eq_zero.mp h0)
  obtain ⟨n, hn⟩ := hne
  refine ⟨-(n : ℝ), fun y hy ↦ ?_⟩
  rw [eventually_map] at hy
  have hy0 : P {ω : Ω | y < a ω} = 0 := by
    simpa only [← not_le, ae_iff] using hy
  by_contra! hlt
  have hsub : {ω : Ω | -(n : ℝ) < a ω} ⊆ {ω : Ω | y < a ω} := fun ω hω ↦ hlt.trans hω
  exact hn (measure_mono_null hsub hy0)

private lemma isBoundedUnder_le_ae_of_bddAbove {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {a : Ω → ℝ} (ha : BddAbove (Set.range a)) :
    IsBoundedUnder (· ≤ ·) (ae P) a := by
  obtain ⟨M, hM⟩ := ha
  exact ⟨M, ae_of_all P fun ω ↦ hM ⟨ω, rfl⟩⟩

/-- When `P` is a probability measure and `a` is bounded above, `essSupRisk P a` is the least
threshold `η` satisfying `P {ω | η < a ω} = 0`. -/
theorem isLeast_essSupRisk_measure_gt_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {a : Ω → ℝ} (ha_bdd : BddAbove (Set.range a)) :
    IsLeast {η : ℝ | P {ω | η < a ω} = 0} (essSupRisk P a) := by
  have hbdd : IsBoundedUnder (· ≤ ·) (ae P) a := isBoundedUnder_le_ae_of_bddAbove P ha_bdd
  have hcobdd : IsCoboundedUnder (· ≤ ·) (ae P) a :=
    isCoboundedUnder_le_ae_of_isProbabilityMeasure P a
  refine ⟨?_, fun η hη ↦ ?_⟩
  · rw [essSupRisk_apply]
    exact meas_essSup_lt hbdd
  · rw [essSupRisk_apply]
    refine essSup_le_of_ae_le η ?_ hcobdd
    rw [Filter.EventuallyLE, ae_iff]
    rw [Set.mem_ofPred_eq] at hη
    simpa only [not_le] using hη

/-- On a finite probability space, `essSupRisk P a` is the greatest value of `a` attained on
scenarios of positive probability mass. -/
theorem isGreatest_essSupRisk_fintype {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (a : Ω → ℝ) :
    IsGreatest (a '' {ω : Ω | P {ω} ≠ 0}) (essSupRisk P a) := by
  classical
  let _ := Fintype.ofFinite Ω
  have ha_bdd : BddAbove (Set.range a) := (Set.finite_range a).bddAbove
  have hbdd : IsBoundedUnder (· ≤ ·) (ae P) a := isBoundedUnder_le_ae_of_bddAbove P ha_bdd
  have hcobdd : IsCoboundedUnder (· ≤ ·) (ae P) a :=
    isCoboundedUnder_le_ae_of_isProbabilityMeasure P a
  let posFin : Finset Ω := Finset.univ.filter fun ω : Ω ↦ P {ω} ≠ 0
  have hpos_ne : posFin.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ ω : Ω, P {ω} = 0 := fun ω ↦ by
      by_contra hne
      exact Finset.notMem_empty ω (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hne⟩)
    have huniv : P Set.univ = 0 := by
      rw [← Set.biUnion_of_singleton (Set.univ : Set Ω)]
      exact (measure_biUnion_null_iff (Set.to_countable _)).mpr fun ω _ ↦ hall ω
    exact IsProbabilityMeasure.ne_zero P (Measure.measure_univ_eq_zero.mp huniv)
  obtain ⟨ω_max, hω_max_mem, hω_max_eq⟩ := Finset.exists_mem_eq_sup' hpos_ne a
  have hω_max_pos : P {ω_max} ≠ 0 := (Finset.mem_filter.mp hω_max_mem).2
  have hM_le : a ω_max ≤ essSupRisk P a := by
    by_contra! hlt
    have hnull : P {ω : Ω | essSup a P < a ω} = 0 := meas_essSup_lt hbdd
    exact hω_max_pos (measure_mono_null (Set.singleton_subset_iff.mpr hlt) hnull)
  have hle_M : essSupRisk P a ≤ a ω_max := by
    rw [essSupRisk_apply]
    refine essSup_le_of_ae_le (a ω_max) ?_ hcobdd
    rw [Filter.EventuallyLE, ae_iff]
    have hsub : {ω : Ω | ¬ a ω ≤ a ω_max} ⊆ {ω : Ω | P {ω} = 0} := fun ω hω ↦ by
      by_contra hne
      have hmem : ω ∈ posFin := Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hne⟩
      have hle : a ω ≤ a ω_max := hω_max_eq ▸ Finset.le_sup' a hmem
      exact hω hle
    refine measure_mono_null hsub ?_
    have hfin_eq : {ω : Ω | P {ω} = 0} = ⋃ ω ∈ {ω : Ω | P {ω} = 0}, ({ω} : Set Ω) := by
      ext ω; simp
    rw [hfin_eq]
    exact (measure_biUnion_null_iff (Set.to_countable _)).mpr fun ω hω ↦ hω
  have heq : essSupRisk P a = a ω_max := le_antisymm hle_M hM_le
  refine ⟨⟨ω_max, hω_max_pos, heq.symm⟩, ?_⟩
  rintro _ ⟨ω, hω, rfl⟩
  exact heq ▸ hω_max_eq ▸ Finset.le_sup' a (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hω⟩)

/-- **Conditional Value-at-Risk (CVaR) risk treatment**:
$\mathrm{CVaR}_{1-\varepsilon}(a) = \mathrm{ES}_{1-\varepsilon}(a)$. -/
noncomputable def cvarRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℝ)
    (a : Ω → ℝ) : ℝ :=
  ProbabilityTheory.rvExpectedShortfall P (1 - ε) a

/-- Definitional equality for `Papers.«arxiv-2608.04123».cvarRisk`. -/
lemma cvarRisk_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℝ) :
    cvarRisk P ε = fun a ↦ ProbabilityTheory.rvExpectedShortfall P (1 - ε) a := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2608.04123».cvarRisk`. -/
@[simp, grind =] lemma cvarRisk_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε : ℝ) (a : Ω → ℝ) :
    cvarRisk P ε a = ProbabilityTheory.rvExpectedShortfall P (1 - ε) a := rfl

/-- **Rockafellar–Uryasev characterization of `cvarRisk`**: for `ε ∈ (0, 1)` and integrable `a`,
`cvarRisk P ε a` is the least value of `η + ε⁻¹ * ∫ ω, max (a ω - η) 0 ∂P`. -/
theorem isLeast_cvarRisk_rockafellarUryasev {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {a : Ω → ℝ} (ha : Integrable a P) :
    IsLeast (Set.range fun η : ℝ ↦ η + ε⁻¹ * ∫ ω, max (a ω - η) 0 ∂P) (cvarRisk P ε a) := by
  have h1ε : 1 - ε ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
  have hmap_prob : IsProbabilityMeasure (P.map a) :=
    (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).mpr ‹_›
  have hmap_int : Integrable id (P.map a) :=
    (integrable_map_measure aestronglyMeasurable_id ha.aemeasurable).mpr ha
  have hleast := isLeast_range_rockafellarUryasevObj hmap_int h1ε
  have hrange : Set.range (rockafellarUryasevObj (P.map a) (1 - ε)) =
      Set.range fun η : ℝ ↦ η + ε⁻¹ * ∫ ω, max (a ω - η) 0 ∂P := by
    ext y
    simp only [Set.mem_range, rockafellarUryasevObj_apply, sub_sub_cancel]
    have hrew : ∀ η : ℝ, ∫ x, max (x - η) 0 ∂P.map a = ∫ ω, max (a ω - η) 0 ∂P := fun η ↦
      integral_map ha.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))
    simp_rw [hrew]
  rw [cvarRisk_apply, rvExpectedShortfall_apply, ← hrange]
  exact hleast

/-- Infimum formula for `cvarRisk` matching Table 1:
$\mathrm{CVaR}_{1-\varepsilon}(a) = \inf_{\eta \in \mathbb{R}}
\left\{\eta + \varepsilon^{-1} \mathbb{E}[(a - \eta)^+]\right\}$. -/
theorem cvarRisk_eq_sInf_rockafellarUryasev {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {a : Ω → ℝ} (ha : Integrable a P) :
    cvarRisk P ε a = sInf (Set.range fun η : ℝ ↦ η + ε⁻¹ * ∫ ω, max (a ω - η) 0 ∂P) :=
  (isLeast_cvarRisk_rockafellarUryasev P hε ha).csInf_eq.symm

/-- **Value-at-Risk (VaR) risk treatment**:
$\mathrm{VaR}_{1-\varepsilon}(a) = \mathrm{VaR}_{1-\varepsilon}(P \circ a^{-1})$. -/
noncomputable def varRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℝ)
    (a : Ω → ℝ) : ℝ :=
  ProbabilityTheory.rvValueAtRisk P (1 - ε) a

/-- Definitional equality for `Papers.«arxiv-2608.04123».varRisk`. -/
lemma varRisk_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℝ) :
    varRisk P ε = fun a ↦ ProbabilityTheory.rvValueAtRisk P (1 - ε) a := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2608.04123».varRisk`. -/
@[simp, grind =] lemma varRisk_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε : ℝ) (a : Ω → ℝ) :
    varRisk P ε a = ProbabilityTheory.rvValueAtRisk P (1 - ε) a := rfl

/-- Infimum characterization of `varRisk` matching Table 1:
$\mathrm{VaR}_{1-\varepsilon}(a) =
\inf \{\eta \in \mathbb{R} : P(a \le \eta) \ge 1 - \varepsilon\}$. -/
theorem varRisk_eq_sInf_cdf_ge {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ε : ℝ)
    {a : Ω → ℝ} (ha : AEMeasurable a P) :
    varRisk P ε a = sInf {η : ℝ | 1 - ε ≤ (P.map a).real (Set.Iic η)} := by
  have hmap_prob : IsProbabilityMeasure (P.map a) :=
    (Measure.isProbabilityMeasure_map_iff ha).mpr ‹_›
  rw [varRisk_apply, rvValueAtRisk_apply, valueAtRisk_apply, Measure.quantile_def]
  congr 1
  ext η
  simp only [Set.mem_ofPred_eq, cdf_eq_real]

/-- On a finite space with measurable singletons, `varRisk P ε a = η` iff the mass strictly below
`η` is `< 1 - ε` and the mass at or below `η` is `≥ 1 - ε`. -/
theorem varRisk_finite_eq_iff {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : Ω → ℝ) {ε η : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    varRisk P ε a = η ↔
      P.real (a ⁻¹' Set.Iio η) < 1 - ε ∧ 1 - ε ≤ P.real (a ⁻¹' Set.Iic η) := by
  have h1ε : 1 - ε ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
  rw [varRisk_apply, rvValueAtRisk_apply, valueAtRisk_apply,
    Measure.quantile_map_finite_eq_iff P a h1ε]

/-- **Expectation risk treatment**: $\mathbb{E}_P[a] = \int a \, dP$. -/
noncomputable def expectationRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a : Ω → ℝ) : ℝ :=
  ∫ ω, a ω ∂P

/-- Definitional equality for `Papers.«arxiv-2608.04123».expectationRisk`. -/
lemma expectationRisk_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    expectationRisk P = fun a ↦ ∫ ω, a ω ∂P := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2608.04123».expectationRisk`. -/
@[simp, grind =] lemma expectationRisk_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a : Ω → ℝ) : expectationRisk P a = ∫ ω, a ω ∂P := rfl

/-- On a finite measurable space with measurable singletons and finite measure `P`,
`expectationRisk P a = ∑ ω, a ω * P.real {ω}`. -/
theorem expectationRisk_fintype_eq_sum {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) [IsFiniteMeasure P] (a : Ω → ℝ) :
    expectationRisk P a = ∑ ω : Ω, a ω * P.real {ω} := by
  rw [expectationRisk_apply, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

end RiskTreatments

/-! ### 2. Conservatism ordering across the risk-treatment spectrum -/

section ConservatismOrdering

/-- Expectation is bounded above by CVaR: $\mathbb{E}_P[a] \le \mathrm{CVaR}_{1-\varepsilon}(a)$
for `ε ∈ (0, 1)`. -/
theorem expectationRisk_le_cvarRisk {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {a : Ω → ℝ} (ha_int : Integrable a P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    expectationRisk P a ≤ cvarRisk P ε a := by
  have h1ε : 1 - ε ∈ Set.Ico 0 1 := ⟨(sub_pos.mpr hε.2).le, sub_lt_self 1 hε.1⟩
  have hmap_prob : IsProbabilityMeasure (P.map a) :=
    (Measure.isProbabilityMeasure_map_iff ha_int.aemeasurable).mpr ‹_›
  have hmap_int : Integrable id (P.map a) :=
    (integrable_map_measure aestronglyMeasurable_id ha_int.aemeasurable).mpr ha_int
  have hle := integral_le_expectedShortfall hmap_int h1ε
  have hid : ∫ x : ℝ, x ∂P.map a = ∫ ω, a ω ∂P := by
    simpa only [id_eq] using integral_map ha_int.aemeasurable aestronglyMeasurable_id
  rw [hid] at hle
  simpa only [expectationRisk_apply, cvarRisk_apply, rvExpectedShortfall_apply] using hle

/-- Value-at-Risk is bounded above by CVaR:
$\mathrm{VaR}_{1-\varepsilon}(a) \le \mathrm{CVaR}_{1-\varepsilon}(a)$ for `ε ∈ (0, 1)`. -/
theorem varRisk_le_cvarRisk {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {a : Ω → ℝ} (ha_int : Integrable a P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    varRisk P ε a ≤ cvarRisk P ε a := by
  have h1ε : 1 - ε ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
  have hmap_prob : IsProbabilityMeasure (P.map a) :=
    (Measure.isProbabilityMeasure_map_iff ha_int.aemeasurable).mpr ‹_›
  have hmap_int : Integrable id (P.map a) :=
    (integrable_map_measure aestronglyMeasurable_id ha_int.aemeasurable).mpr ha_int
  simpa only [varRisk_apply, rvValueAtRisk_apply, cvarRisk_apply, rvExpectedShortfall_apply] using
    valueAtRisk_le_expectedShortfall hmap_int h1ε

/-- CVaR is bounded above by the essential supremum:
$\mathrm{CVaR}_{1-\varepsilon}(a) \le \mathrm{ess.sup}_P(a)$ for `ε ∈ (0, 1)`. -/
theorem cvarRisk_le_essSupRisk {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {a : Ω → ℝ} (ha_int : Integrable a P)
    (ha_bdd : BddAbove (Set.range a)) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    cvarRisk P ε a ≤ essSupRisk P a := by
  have hleast := isLeast_cvarRisk_rockafellarUryasev P hε ha_int
  have hbdd : IsBoundedUnder (· ≤ ·) (ae P) a := isBoundedUnder_le_ae_of_bddAbove P ha_bdd
  have hae : ∀ᵐ ω ∂P, max (a ω - essSup a P) 0 = 0 := by
    filter_upwards [ae_le_essSup hbdd] with ω hω
    exact max_eq_right (sub_nonpos.mpr hω)
  have hint0 : ∫ ω, max (a ω - essSup a P) 0 ∂P = 0 := integral_eq_zero_of_ae hae
  have hle := hleast.2 ⟨essSup a P, rfl⟩
  dsimp only at hle
  rw [hint0, mul_zero, add_zero] at hle
  simpa only [essSupRisk_apply] using hle

/-- Value-at-Risk is bounded above by the essential supremum:
$\mathrm{VaR}_{1-\varepsilon}(a) \le \mathrm{ess.sup}_P(a)$ for `ε ∈ (0, 1)`. -/
theorem varRisk_le_essSupRisk {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {a : Ω → ℝ} (ha_int : Integrable a P)
    (ha_bdd : BddAbove (Set.range a)) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    varRisk P ε a ≤ essSupRisk P a :=
  (varRisk_le_cvarRisk P ha_int hε).trans (cvarRisk_le_essSupRisk P ha_int ha_bdd hε)

/-- Expectation is bounded above by the essential supremum:
$\mathbb{E}_P[a] \le \mathrm{ess.sup}_P(a)$. -/
theorem expectationRisk_le_essSupRisk {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {a : Ω → ℝ} (ha_int : Integrable a P)
    (ha_bdd : BddAbove (Set.range a)) :
    expectationRisk P a ≤ essSupRisk P a := by
  have hbdd : IsBoundedUnder (· ≤ ·) (ae P) a := isBoundedUnder_le_ae_of_bddAbove P ha_bdd
  have hle := integral_mono_ae ha_int (integrable_const (essSup a P)) (ae_le_essSup hbdd)
  simpa only [expectationRisk_apply, essSupRisk_apply, integral_const, probReal_univ, one_smul]
    using hle

/-- Essential supremum is bounded above by the pointwise supremum:
$\mathrm{ess.sup}_P(a) \le \sup_{\omega} a(\omega)$. -/
theorem essSupRisk_le_supRisk {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {a : Ω → ℝ} (ha_bdd : BddAbove (Set.range a)) :
    essSupRisk P a ≤ supRisk a := by
  rw [essSupRisk_apply, supRisk_apply]
  exact essSup_le_of_ae_le (sSup (Set.range a))
    (ae_of_all P fun ω ↦ le_csSup ha_bdd ⟨ω, rfl⟩)
    (isCoboundedUnder_le_ae_of_isProbabilityMeasure P a)

/-- Full conservatism ordering across the Table 1 risk-treatment spectrum for `ε ∈ (0, 1)`. -/
theorem riskTreatment_conservatism_chain {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {a : Ω → ℝ} (ha_int : Integrable a P)
    (ha_bdd : BddAbove (Set.range a)) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    expectationRisk P a ≤ cvarRisk P ε a ∧
      varRisk P ε a ≤ cvarRisk P ε a ∧
      cvarRisk P ε a ≤ essSupRisk P a ∧
      varRisk P ε a ≤ essSupRisk P a ∧
      expectationRisk P a ≤ essSupRisk P a ∧
      essSupRisk P a ≤ supRisk a :=
  ⟨expectationRisk_le_cvarRisk P ha_int hε,
    varRisk_le_cvarRisk P ha_int hε,
    cvarRisk_le_essSupRisk P ha_int ha_bdd hε,
    varRisk_le_essSupRisk P ha_int ha_bdd hε,
    expectationRisk_le_essSupRisk P ha_int ha_bdd,
    essSupRisk_le_supRisk P ha_bdd⟩

end ConservatismOrdering

/-! ### 3. Single-variable demo problem (`eq_demo`) -/

section DemoProblem

/-- Feasible predicate for the single-variable demonstration problem `\eqref{eq_demo}`:
$x \in \mathbb{R}_+$ and $\rho x \le b$. -/
def demoFeasible (ρ b x : ℝ) : Prop :=
  0 ≤ x ∧ ρ * x ≤ b

/-- Definitional equality for `Papers.«arxiv-2608.04123».demoFeasible`. -/
lemma demoFeasible_def (ρ b x : ℝ) :
    demoFeasible ρ b x = (0 ≤ x ∧ ρ * x ≤ b) := rfl

/-- Characterization of `Papers.«arxiv-2608.04123».demoFeasible`. -/
@[simp, grind =] lemma demoFeasible_iff {ρ b x : ℝ} :
    demoFeasible ρ b x ↔ 0 ≤ x ∧ ρ * x ≤ b := Iff.rfl

/-- Increasing the risk value `ρ` shrinks the feasible set of `\eqref{eq_demo}` (higher
conservatism). -/
theorem demoFeasible_antitone_risk {ρ₁ ρ₂ b : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    {x : ℝ | demoFeasible ρ₂ b x} ⊆ {x : ℝ | demoFeasible ρ₁ b x} := by
  rintro x hx
  rw [Set.mem_ofPred_eq, demoFeasible_iff] at hx ⊢
  exact ⟨hx.1, (mul_le_mul_of_nonneg_right hρ hx.1).trans hx.2⟩

/-- For `0 < ρ`, `0 < b`, and `0 < c`, `b / ρ` maximizes `x ↦ c * x` over `{x | demoFeasible ρ b x}`
with maximum objective value `c * (b / ρ)`. -/
theorem isMaxOn_demoObj {ρ b c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) :
    IsMaxOn (fun x ↦ c * x) {x : ℝ | demoFeasible ρ b x} (b / ρ) := by
  intro x hx
  rw [Set.mem_ofPred_eq, demoFeasible_iff] at hx
  have hx_le : x ≤ b / ρ := (le_div_iff₀' hρ).mpr hx.2
  exact mul_le_mul_of_nonneg_left hx_le hc.le

/-- Full feasibility and attainment characterization for `\eqref{eq_demo}` when `0 < ρ, b, c`. -/
theorem isGreatest_demoObj {ρ b c : ℝ} (hρ : 0 < ρ) (hb : 0 < b) (hc : 0 < c) :
    b / ρ ∈ {x : ℝ | demoFeasible ρ b x} ∧
      IsMaxOn (fun x ↦ c * x) {x : ℝ | demoFeasible ρ b x} (b / ρ) ∧
      IsGreatest ((fun x ↦ c * x) '' {x : ℝ | demoFeasible ρ b x}) (c * (b / ρ)) := by
  have hmem : b / ρ ∈ {x : ℝ | demoFeasible ρ b x} := by
    rw [Set.mem_ofPred_eq, demoFeasible_iff]
    exact ⟨(div_pos hb hρ).le, (mul_div_cancel₀ b hρ.ne').le⟩
  have hmax := isMaxOn_demoObj (b := b) hρ hc
  refine ⟨hmem, hmax, ⟨⟨b / ρ, hmem, rfl⟩, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hmax hx

/-- Strictly larger positive risk value yields strictly smaller optimal value in
`\eqref{eq_demo}`. -/
theorem demoOptVal_lt_of_lt {ρ₁ ρ₂ b c : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂)
    (hb : 0 < b) (hc : 0 < c) :
    c * (b / ρ₂) < c * (b / ρ₁) :=
  mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hb hρ₁ hρ) hc

end DemoProblem

/-! ### 4. Discrete Example 1 (`Fin 9` risk measure comparison) -/

section ExampleOne

/-- Random loss values `1, 2, ..., 9` in Example 1 on `Fin 9`. -/
def exampleOneLoss (k : Fin 9) : ℝ :=
  (k : ℝ) + 1

/-- Definitional equality for `Papers.«arxiv-2608.04123».exampleOneLoss`. -/
lemma exampleOneLoss_def : exampleOneLoss = fun k : Fin 9 ↦ (k : ℝ) + 1 := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2608.04123».exampleOneLoss`. -/
@[simp, grind =] lemma exampleOneLoss_apply (k : Fin 9) :
    exampleOneLoss k = (k : ℝ) + 1 := rfl

/-- Probability mass vector `(0, 0.05, 0.1, 0.2, 0.3, 0.2, 0.1, 0.05, 0)` in Example 1. -/
noncomputable def exampleOneWeights : Fin 9 → ℝ :=
  ![0, 1 / 20, 1 / 10, 1 / 5, 3 / 10, 1 / 5, 1 / 10, 1 / 20, 0]

/-- Definitional equality for `Papers.«arxiv-2608.04123».exampleOneWeights`. -/
lemma exampleOneWeights_def :
    exampleOneWeights = ![0, 1 / 20, 1 / 10, 1 / 5, 3 / 10, 1 / 5, 1 / 10, 1 / 20, 0] := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2608.04123».exampleOneWeights`. -/
@[simp, grind =] lemma exampleOneWeights_apply (k : Fin 9) :
    exampleOneWeights k =
      (![0, 1 / 20, 1 / 10, 1 / 5, 3 / 10, 1 / 5, 1 / 10, 1 / 20, 0] : Fin 9 → ℝ) k := rfl

/-- `exampleOneWeights` is a normalized nonnegative weight vector. -/
theorem isWeightVec_exampleOneWeights : IsWeightVec exampleOneWeights := by
  rw [isWeightVec_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · fin_cases k <;> norm_num [exampleOneWeights_apply]
  · simp [exampleOneWeights_apply, Fin.sum_univ_succ]
    norm_num

/-- Discrete probability measure on `Fin 9` for Example 1. -/
noncomputable def exampleOneMeasure : Measure (Fin 9) :=
  finiteProbMeasure id exampleOneWeights

/-- Definitional equality for `Papers.«arxiv-2608.04123».exampleOneMeasure`. -/
lemma exampleOneMeasure_def :
    exampleOneMeasure = finiteProbMeasure id exampleOneWeights := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2608.04123».exampleOneMeasure`. -/
@[simp, grind =] lemma exampleOneMeasure_apply (s : Set (Fin 9)) :
    exampleOneMeasure s = ∑ k : Fin 9, ENNReal.ofReal (exampleOneWeights k) * s.indicator 1 k := by
  rw [exampleOneMeasure_def, finiteProbMeasure_apply_of_measurableSingletonClass]
  rfl

/-- `exampleOneMeasure` is a probability measure. -/
instance instIsProbabilityMeasureExampleOneMeasure :
    IsProbabilityMeasure exampleOneMeasure := by
  rw [exampleOneMeasure_def]
  exact isProbabilityMeasure_finiteProbMeasure id isWeightVec_exampleOneWeights

private lemma exampleOneMeasure_real_eq_sum (s : Set (Fin 9)) :
    exampleOneMeasure.real s = ∑ k : Fin 9, s.indicator exampleOneWeights k := by
  rw [measureReal_def, exampleOneMeasure_apply]
  have hterm : ∀ k : Fin 9,
      ENNReal.ofReal (exampleOneWeights k) * s.indicator 1 k =
        ENNReal.ofReal (s.indicator exampleOneWeights k) := fun k ↦ by
    by_cases hk : k ∈ s <;> simp [hk]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
    Set.indicator_nonneg (fun j _ ↦ isWeightVec_exampleOneWeights.nonneg j) k]
  exact ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦
    Set.indicator_nonneg (fun j _ ↦ isWeightVec_exampleOneWeights.nonneg j) k)

/-- In Example 1, $\mathbb{E}_P[a] = 5$. -/
theorem expectationRisk_exampleOne :
    expectationRisk exampleOneMeasure exampleOneLoss = 5 := by
  rw [expectationRisk_apply, exampleOneMeasure_def,
    integral_finiteProbMeasure id isWeightVec_exampleOneWeights.nonneg]
  simp only [id_eq, smul_eq_mul, exampleOneWeights_apply, exampleOneLoss_apply, Fin.sum_univ_succ]
  norm_num

/-- In Example 1 at $\varepsilon = 1/10$, $\mathrm{VaR}_{0.9}(a) = 7$. -/
theorem varRisk_exampleOne :
    varRisk exampleOneMeasure (1 / 10) exampleOneLoss = 7 := by
  rw [varRisk_finite_eq_iff exampleOneMeasure exampleOneLoss (by constructor <;> norm_num),
    exampleOneMeasure_real_eq_sum, exampleOneMeasure_real_eq_sum]
  constructor
  · have hsum : (∑ k : Fin 9, (exampleOneLoss ⁻¹' Set.Iio 7).indicator exampleOneWeights k) =
        17 / 20 := by
      simp only [Fin.sum_univ_succ]
      simp [exampleOneLoss_apply, exampleOneWeights_apply]
      norm_num
    rw [hsum]; norm_num
  · have hsum : (∑ k : Fin 9, (exampleOneLoss ⁻¹' Set.Iic 7).indicator exampleOneWeights k) =
        19 / 20 := by
      simp only [Fin.sum_univ_succ]
      simp [exampleOneLoss_apply, exampleOneWeights_apply]
      norm_num
    rw [hsum]; norm_num

/-- In Example 1 at $\varepsilon = 1/10$, $\mathrm{CVaR}_{0.9}(a) = 15/2$. -/
theorem cvarRisk_exampleOne :
    cvarRisk exampleOneMeasure (1 / 10) exampleOneLoss = 15 / 2 := by
  have h1ε : (1 - (1 / 10 : ℝ)) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have ha_int : Integrable exampleOneLoss exampleOneMeasure := Integrable.of_finite
  have hmap_prob : IsProbabilityMeasure (exampleOneMeasure.map exampleOneLoss) :=
    (Measure.isProbabilityMeasure_map_iff ha_int.aemeasurable).mpr inferInstance
  have hmap_int : Integrable id (exampleOneMeasure.map exampleOneLoss) :=
    (integrable_map_measure aestronglyMeasurable_id ha_int.aemeasurable).mpr ha_int
  have hru := rockafellarUryasevObj_valueAtRisk hmap_int h1ε
  have hvar : valueAtRisk (exampleOneMeasure.map exampleOneLoss) (1 - 1 / 10) = 7 := by
    simpa only [varRisk_apply, rvValueAtRisk_apply] using varRisk_exampleOne
  rw [cvarRisk_apply, rvExpectedShortfall_apply, ← hru, rockafellarUryasevObj_apply, hvar,
    integral_map ha_int.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
    exampleOneMeasure_def, integral_finiteProbMeasure id isWeightVec_exampleOneWeights.nonneg]
  simp only [id_eq, smul_eq_mul, exampleOneWeights_apply, exampleOneLoss_apply, Fin.sum_univ_succ]
  norm_num

/-- In Example 1, $\mathrm{ess.sup}_P(a) = 8$. -/
theorem essSupRisk_exampleOne :
    essSupRisk exampleOneMeasure exampleOneLoss = 8 := by
  have hgreat := isGreatest_essSupRisk_fintype exampleOneMeasure exampleOneLoss
  have hsing : ∀ k : Fin 9,
      exampleOneMeasure {k} ≠ 0 ↔ exampleOneWeights k ≠ 0 := fun k ↦ by
    rw [exampleOneMeasure_apply]
    have hsum : (∑ j : Fin 9,
          ENNReal.ofReal (exampleOneWeights j) * ({k} : Set (Fin 9)).indicator 1 j) =
        ENNReal.ofReal (exampleOneWeights k) := by
      rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (by simp)]
      simp
    rw [hsum, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (isWeightVec_exampleOneWeights.nonneg k) h.symm⟩
  have h8_mem : (8 : ℝ) ∈ exampleOneLoss '' {k : Fin 9 | exampleOneMeasure {k} ≠ 0} := by
    refine ⟨7, ?_, by norm_num [exampleOneLoss_apply]⟩
    rw [Set.mem_ofPred_eq, hsing]
    norm_num [exampleOneWeights_apply]
  have hle8 : essSupRisk exampleOneMeasure exampleOneLoss ≤ 8 := by
    rcases hgreat.1 with ⟨k, hk, hkeq⟩
    rw [← hkeq]
    rw [Set.mem_ofPred_eq, hsing] at hk
    fin_cases k <;> simp [exampleOneWeights_apply] at hk <;> norm_num [exampleOneLoss_apply]
  exact le_antisymm hle8 (hgreat.2 h8_mem)

/-- In Example 1, $\sup_{\omega \in \Omega} a(\omega) = 9$. -/
theorem supRisk_exampleOne :
    supRisk exampleOneLoss = 9 := by
  rw [supRisk_fintype_eq_sup']
  refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) ?_
  · fin_cases k <;> norm_num [exampleOneLoss_apply]
  · exact (show (9 : ℝ) = exampleOneLoss 8 by norm_num [exampleOneLoss_apply]) ▸
      Finset.le_sup' exampleOneLoss (Finset.mem_univ (8 : Fin 9))

/-- Strict conservatism chain in Example 1:
$\mathbb{E}_P[a] < \mathrm{VaR}_{0.9}(a) < \mathrm{CVaR}_{0.9}(a) <
\mathrm{ess.sup}_P(a) < \sup(a)$. -/
theorem exampleOne_strict_conservatism :
    expectationRisk exampleOneMeasure exampleOneLoss <
        varRisk exampleOneMeasure (1 / 10) exampleOneLoss ∧
      varRisk exampleOneMeasure (1 / 10) exampleOneLoss <
        cvarRisk exampleOneMeasure (1 / 10) exampleOneLoss ∧
      cvarRisk exampleOneMeasure (1 / 10) exampleOneLoss <
        essSupRisk exampleOneMeasure exampleOneLoss ∧
      essSupRisk exampleOneMeasure exampleOneLoss <
        supRisk exampleOneLoss := by
  rw [expectationRisk_exampleOne, varRisk_exampleOne, cvarRisk_exampleOne,
    essSupRisk_exampleOne, supRisk_exampleOne]
  norm_num

/-- Optimal-value separation across the five risk treatments in `\eqref{eq_demo}` for Example 1. -/
theorem exampleOne_demo_separation {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    c * (b / supRisk exampleOneLoss) <
        c * (b / essSupRisk exampleOneMeasure exampleOneLoss) ∧
      c * (b / essSupRisk exampleOneMeasure exampleOneLoss) <
        c * (b / cvarRisk exampleOneMeasure (1 / 10) exampleOneLoss) ∧
      c * (b / cvarRisk exampleOneMeasure (1 / 10) exampleOneLoss) <
        c * (b / varRisk exampleOneMeasure (1 / 10) exampleOneLoss) ∧
      c * (b / varRisk exampleOneMeasure (1 / 10) exampleOneLoss) <
        c * (b / expectationRisk exampleOneMeasure exampleOneLoss) := by
  have h := exampleOne_strict_conservatism
  have hexp_pos : 0 < expectationRisk exampleOneMeasure exampleOneLoss := by
    rw [expectationRisk_exampleOne]; norm_num
  have hvar_pos : 0 < varRisk exampleOneMeasure (1 / 10) exampleOneLoss := hexp_pos.trans h.1
  have hcvar_pos : 0 < cvarRisk exampleOneMeasure (1 / 10) exampleOneLoss := hvar_pos.trans h.2.1
  have hess_pos : 0 < essSupRisk exampleOneMeasure exampleOneLoss := hcvar_pos.trans h.2.2.1
  exact ⟨demoOptVal_lt_of_lt hess_pos h.2.2.2 hb hc,
    demoOptVal_lt_of_lt hcvar_pos h.2.2.1 hb hc,
    demoOptVal_lt_of_lt hvar_pos h.2.1 hb hc,
    demoOptVal_lt_of_lt hexp_pos h.1 hb hc⟩

end ExampleOne

end Papers.arxiv_2608_04123
