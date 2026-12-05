module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Roberto Esposito, Adrien
   Vandenbroucque, Michael Gastpar, "Distribution-Dependent Improvements of McDiarmid's
   Inequality via Rényi Divergence", arXiv:2610.17736 (v1), https://arxiv.org/abs/2610.17736.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
public import PaperLib.Probability.Concentration.BoundedDifferences
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_17736.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Additive Functions and Concentration via Rényi Divergence (Section 4)

Formalization of Section 4 (Proposition 1, Remark 1) and Section 4.2 (product factorization of
exponential tilts, tilt calculus identities, Theorem 2, KL comparison, and tilted-variance lower
bounds) of *Distribution-Dependent Improvements of McDiarmid's Inequality via Rényi Divergence*
(`arXiv:2610.17736v1`, lines 262–304, 416–521, and 544–556).

## Main declarations

* `additiveSum`, `hasBoundedDifferences_additiveSum`: additive observable
  $f(x) = \sum_i f_i(x_i)$ (`eq:additive`) and Remark 1.
* `abs_integral_additiveSum_sub_le_renyiDiv`: **Proposition 1**
  (`prop:boundedDifferencesOfMeans` / `thm:product-transport`, `eq:product-transport`), plus
  `abs_integral_additiveSum_sub_le_renyiDiv_of_ne_top` and `abs_integral_additiveSum_sub_le_klDiv`.
* `mgf_additiveSum_pi`, `cgf_additiveSum_pi`, `tilted_pi_additiveSum`,
  `renyiCorrection_additiveSum_pi`: product factorization of MGFs and exponential tilts and
  coordinate additivity of CGFs and $E_\alpha$.
* `integral_tilted_eq_deriv_cgf`, `toReal_klDiv_tilted`, `toReal_renyiDiv_tilted`,
  `renyiCorrection_eq_cgf`: tilt calculus identities (`eq:tilt-mean`, `eq:tilt-kl`,
  `eq:tilt-renyi`, `eq:correction`, `eq:correction-divergence`).
* `cgf_additiveSum_le`, `measureReal_additiveSum_ge_le_exp_of_pos`,
  `measureReal_additiveSum_ge_le`, `measureReal_additiveSum_ge_le_sInf`,
  `measureReal_additiveSum_sub_integral_ge_le`: **Theorem 2** (`thm:mgf`, `eq:mgf-bound`,
  `eq:tail-bound`), proved generally for all `0 < α` (covering `0 < α < 1`, `α = 1`, and `α > 1`)
  and arbitrary `l, t : ℝ`.
* `cgf_additiveSum_le_kl`, `renyi_bound_lt_kl_bound_iff`,
  `renyiCorrection_eq_integral_variance_tilted`, `mul_inf_variance_le_renyiCorrection`,
  `cgf_additiveSum_le_sub_inf_variance`: KL quadratic comparison (`eq:improvement-condition`)
  and tilted-variance lower bound (`eq:variance-correction`).

## Source correspondence

* `main.tex` (`arXiv:2610.17736v1`):
  - `eq:additive`, Remark 1: `additiveSum`, `hasBoundedDifferences_additiveSum`.
  - `prop:boundedDifferencesOfMeans` / `thm:product-transport` (`eq:product-transport`):
    `abs_integral_additiveSum_sub_le_renyiDiv`.
  - `eq:tilt-mean`, `eq:tilt-kl`, `eq:tilt-renyi`, `eq:correction`, `eq:correction-divergence`:
    `integral_tilted_eq_deriv_cgf`, `toReal_klDiv_tilted`, `toReal_renyiDiv_tilted`,
    `renyiCorrection_eq_cgf`.
  - `thm:mgf` (`eq:mgf-bound`, `eq:tail-bound`): `cgf_additiveSum_le`,
    `measureReal_additiveSum_ge_le`, `measureReal_additiveSum_ge_le_sInf`,
    `measureReal_additiveSum_sub_integral_ge_le`.
  - `eq:improvement-condition`, `eq:variance-correction`: `renyi_bound_lt_kl_bound_iff`,
    `renyiCorrection_eq_integral_variance_tilted`, `mul_inf_variance_le_renyiCorrection`,
    `cgf_additiveSum_le_sub_inf_variance`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_17736

/-! ### 1. Additive observables, bounded differences, and Proposition 1 -/

section ProductTransport

/-- **Additive observable** $f(x) = \sum_i f_i(x_i)$ on a finite product space (`eq:additive`). -/
def additiveSum {ι : Type*} [Fintype ι] {X : ι → Type*}
    (f : ∀ i, X i → ℝ) (x : ∀ i, X i) : ℝ :=
  ∑ i : ι, f i (x i)

/-- Unapplied definitional unfolding of `additiveSum`. -/
theorem additiveSum_def {ι : Type*} [Fintype ι] {X : ι → Type*} (f : ∀ i, X i → ℝ) :
    additiveSum f = fun x ↦ ∑ i : ι, f i (x i) := by rfl

/-- Pointwise coordinate-sum evaluation of `additiveSum f x`. -/
@[simp, grind =]
theorem additiveSum_apply {ι : Type*} [Fintype ι] {X : ι → Type*}
    (f : ∀ i, X i → ℝ) (x : ∀ i, X i) :
    additiveSum f x = ∑ i : ι, f i (x i) := by rfl

/-- Measurability of `additiveSum f` when every coordinate summand `f i` is measurable. -/
theorem measurable_additiveSum {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {f : ∀ i, X i → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable (additiveSum f) := by
  rw [additiveSum_def]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (hf i).comp (measurable_pi_apply i)

/-- Range bound for `additiveSum f` when each `f i` takes values in `[a i, b i]`. -/
theorem additiveSum_mem_Icc {ι : Type*} [Fintype ι] {X : ι → Type*} {f : ∀ i, X i → ℝ}
    {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i)) (x : ∀ i, X i) :
    additiveSum f x ∈ Set.Icc (∑ i : ι, a i) (∑ i : ι, b i) :=
  ⟨Finset.sum_le_sum fun i _ ↦ (hab i (x i)).1, Finset.sum_le_sum fun i _ ↦ (hab i (x i)).2⟩

/-- **Remark 1 (lines 295–304)**: bounded summands `f i x ∈ [a i, b i]` satisfy McDiarmid's
bounded-differences condition `HasBoundedDifferences (additiveSum f) (b - a)`. -/
theorem hasBoundedDifferences_additiveSum {ι : Type*} [Fintype ι] {X : ι → Type*}
    {f : ∀ i, X i → ℝ} {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i)) :
    ProbabilityTheory.HasBoundedDifferences (additiveSum f) (fun i ↦ b i - a i) := by
  rw [additiveSum_def]
  refine ProbabilityTheory.hasBoundedDifferences_sum_coord fun i y y' ↦ abs_le.mpr ⟨?_, ?_⟩
  · linarith [(hab i y).1, (hab i y').2]
  · linarith [(hab i y).2, (hab i y').1]

/-- Expectation of `additiveSum f` under `Measure.pi η` equals `∑ i, ∫ xi, f i xi ∂(η i)`. -/
theorem integral_additiveSum_pi {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (η : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (η i)] {f : ∀ i, X i → ℝ}
    (hf : ∀ i, Measurable (f i)) {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i)) :
    ∫ x, additiveSum f x ∂Measure.pi η = ∑ i : ι, ∫ xi, f i xi ∂(η i) := by
  simp only [additiveSum_apply]
  rw [MeasureTheory.integral_finsetSum Finset.univ (f := fun i (x : ∀ j, X j) ↦ f i (x i))
    fun i _ ↦ integrable_of_mem_Icc ((hf i).comp (measurable_pi_apply i)) fun x ↦ hab i (x i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (MeasureTheory.measurePreserving_eval η i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable (hf i).aestronglyMeasurable]

/-- **Product Rényi transportation inequality for `0 < α`** (`eq:product-transport`, general order):
if `∀ i, ρ i ≪ μ i`, `0 < α`, and `renyiDiv (ENNReal.ofReal α) (Measure.pi ρ) (Measure.pi μ) ≠ ∞`,
then `|∫ additiveSum f ∂Measure.pi ρ - ∫ additiveSum f ∂Measure.pi μ| ≤ √(2 * C_α * D_α(ρ ‖ μ))`. -/
theorem abs_integral_additiveSum_sub_le_renyiDiv_of_ne_top {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ ρ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ρ i)]
    (hρμ : ∀ i, ρ i ≪ μ i) {α : ℝ} (hα : 0 < α)
    (hfin : InformationTheory.renyiDiv (ENNReal.ofReal α) (Measure.pi ρ) (Measure.pi μ) ≠ ∞)
    {f : ∀ i, X i → ℝ} (hf : ∀ i, Measurable (f i))
    {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i)) :
    |∫ x, additiveSum f x ∂Measure.pi ρ - ∫ x, additiveSum f x ∂Measure.pi μ| ≤
      √(2 * totalTransportConst α μ f *
        (InformationTheory.renyiDiv (ENNReal.ofReal α) (Measure.pi ρ) (Measure.pi μ)).toReal) := by
  have hpi : InformationTheory.renyiDiv (ENNReal.ofReal α) (Measure.pi ρ) (Measure.pi μ) =
      ∑ i : ι, InformationTheory.renyiDiv (ENNReal.ofReal α) (ρ i) (μ i) :=
    InformationTheory.renyiDiv_pi ρ μ (ENNReal.ofReal_pos.mpr hα).ne'
  have hfin_i (i : ι) : InformationTheory.renyiDiv (ENNReal.ofReal α) (ρ i) (μ i) ≠ ∞ := by
    refine ((Finset.single_le_sum (f := fun j ↦
      InformationTheory.renyiDiv (ENNReal.ofReal α) (ρ j) (μ j))
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans_lt ?_).ne
    exact hpi ▸ hfin.lt_top
  have hsum_real :
      (InformationTheory.renyiDiv (ENNReal.ofReal α) (Measure.pi ρ) (Measure.pi μ)).toReal =
        ∑ i : ι, (InformationTheory.renyiDiv (ENNReal.ofReal α) (ρ i) (μ i)).toReal := by
    rw [hpi, ENNReal.toReal_sum fun i _ ↦ hfin_i i]
  rw [integral_additiveSum_pi ρ hf hab, integral_additiveSum_pi μ hf hab, ← Finset.sum_sub_distrib]
  calc |∑ i : ι, (∫ xi, f i xi ∂(ρ i) - ∫ xi, f i xi ∂(μ i))|
      ≤ ∑ i : ι, |∫ xi, f i xi ∂(ρ i) - ∫ xi, f i xi ∂(μ i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, √(2 * coordTransportConst α (μ i) (f i)) *
          √((InformationTheory.renyiDiv (ENNReal.ofReal α) (ρ i) (μ i)).toReal) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hc := abs_integral_sub_le_sqrt_two_mul_coordTransportConst (hρμ i) hα (hfin_i i)
          (hf i) (hab i)
        rwa [Real.sqrt_mul (mul_nonneg zero_le_two (coordTransportConst_nonneg α (μ i) (f i)))]
          at hc
    _ ≤ √(∑ i : ι, √(2 * coordTransportConst α (μ i) (f i)) ^ 2) *
          √(∑ i : ι, √((InformationTheory.renyiDiv (ENNReal.ofReal α) (ρ i) (μ i)).toReal) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ = √(2 * totalTransportConst α μ f *
          (InformationTheory.renyiDiv (ENNReal.ofReal α)
            (Measure.pi ρ) (Measure.pi μ)).toReal) := by
        have hsq₁ : ∑ i : ι, √(2 * coordTransportConst α (μ i) (f i)) ^ 2 =
            2 * totalTransportConst α μ f := by
          rw [totalTransportConst_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦
            Real.sq_sqrt (mul_nonneg zero_le_two (coordTransportConst_nonneg α (μ i) (f i)))
        have hsq₂ :
            ∑ i : ι, √((InformationTheory.renyiDiv (ENNReal.ofReal α) (ρ i) (μ i)).toReal) ^ 2 =
              (InformationTheory.renyiDiv (ENNReal.ofReal α)
                (Measure.pi ρ) (Measure.pi μ)).toReal := by
          rw [hsum_real]
          exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg
        rw [hsq₁, hsq₂,
          ← Real.sqrt_mul (mul_nonneg zero_le_two (totalTransportConst_nonneg α μ f))]

/-- Squared form of `abs_integral_additiveSum_sub_le_renyiDiv_of_ne_top` for any `0 < α`. -/
theorem sq_integral_additiveSum_sub_le_renyiDiv_of_ne_top {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ ρ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ρ i)]
    (hρμ : ∀ i, ρ i ≪ μ i) {α : ℝ} (hα : 0 < α)
    (hfin : InformationTheory.renyiDiv (ENNReal.ofReal α) (Measure.pi ρ) (Measure.pi μ) ≠ ∞)
    {f : ∀ i, X i → ℝ} (hf : ∀ i, Measurable (f i))
    {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i)) :
    (∫ x, additiveSum f x ∂Measure.pi ρ - ∫ x, additiveSum f x ∂Measure.pi μ) ^ 2 ≤
      2 * totalTransportConst α μ f *
        (InformationTheory.renyiDiv (ENNReal.ofReal α) (Measure.pi ρ) (Measure.pi μ)).toReal := by
  have hsq := pow_le_pow_left₀ (abs_nonneg _)
    (abs_integral_additiveSum_sub_le_renyiDiv_of_ne_top hρμ hα hfin hf hab) 2
  rwa [sq_abs, Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two (totalTransportConst_nonneg α μ f))
    ENNReal.toReal_nonneg)] at hsq

/-- **Proposition 1 (`prop:boundedDifferencesOfMeans` / `thm:product-transport`,
`eq:product-transport`)**: for `0 < α < 1`, bounded measurable summands `f i`, and `∀ i, ρ i ≪ μ i`,
`|∫ additiveSum f ∂Measure.pi ρ - ∫ additiveSum f ∂Measure.pi μ| ≤ √(2 * C_α * D_α(ρ ‖ μ))`. -/
theorem abs_integral_additiveSum_sub_le_renyiDiv {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ ρ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ρ i)]
    (hρμ : ∀ i, ρ i ≪ μ i) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {f : ∀ i, X i → ℝ} (hf : ∀ i, Measurable (f i))
    {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i)) :
    |∫ x, additiveSum f x ∂Measure.pi ρ - ∫ x, additiveSum f x ∂Measure.pi μ| ≤
      √(2 * totalTransportConst α μ f *
        (InformationTheory.renyiDiv (ENNReal.ofReal α) (Measure.pi ρ) (Measure.pi μ)).toReal) := by
  have hfin : InformationTheory.renyiDiv (ENNReal.ofReal α) (Measure.pi ρ) (Measure.pi μ) ≠ ∞ := by
    rw [InformationTheory.renyiDiv_pi ρ μ (ENNReal.ofReal_pos.mpr hα₀).ne']
    exact (ENNReal.sum_lt_top.mpr fun i _ ↦
      (renyiDiv_ofReal_ne_top_of_ac (hρμ i) hα₁).lt_top).ne
  exact abs_integral_additiveSum_sub_le_renyiDiv_of_ne_top hρμ hα₀ hfin hf hab

/-- **KL counterpart of Proposition 1 (`α = 1`)**: when `klDiv (Measure.pi ρ) (Measure.pi μ) ≠ ∞`,
`|∫ additiveSum f ∂Measure.pi ρ - ∫ additiveSum f ∂Measure.pi μ| ≤ √(2 * C_1 * D(ρ ‖ μ))`. -/
theorem abs_integral_additiveSum_sub_le_klDiv {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ ρ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ρ i)] (hρμ : ∀ i, ρ i ≪ μ i)
    (hfin : InformationTheory.klDiv (Measure.pi ρ) (Measure.pi μ) ≠ ∞)
    {f : ∀ i, X i → ℝ} (hf : ∀ i, Measurable (f i))
    {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i)) :
    |∫ x, additiveSum f x ∂Measure.pi ρ - ∫ x, additiveSum f x ∂Measure.pi μ| ≤
      √(2 * totalTransportConst 1 μ f *
        (InformationTheory.klDiv (Measure.pi ρ) (Measure.pi μ)).toReal) := by
  have hfin' : InformationTheory.renyiDiv (ENNReal.ofReal 1) (Measure.pi ρ) (Measure.pi μ) ≠ ∞ := by
    simpa using hfin
  simpa using abs_integral_additiveSum_sub_le_renyiDiv_of_ne_top hρμ one_pos hfin' hf hab

end ProductTransport

/-! ### 2. Product factorization of MGF, CGF, and exponential tilts -/

section ProductTilts

/-- For measurable `F` taking values in `[a, b]` on a finite measure space,
`integrableExpSet F η = Set.univ`. -/
theorem integrableExpSet_eq_univ_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {η : Measure Ω}
    [IsFiniteMeasure η] {F : Ω → ℝ} (hF : Measurable F) {a b : ℝ} (hab : ∀ ω, F ω ∈ Set.Icc a b) :
    ProbabilityTheory.integrableExpSet F η = Set.univ := by
  ext l
  simp only [Set.mem_univ, iff_true]
  exact ProbabilityTheory.integrable_exp_mul_of_mem_Icc hF.aemeasurable (ae_of_all _ hab)

/-- Every `l : ℝ` lies in `interior (integrableExpSet F η)` for measurable `F` bounded in `[a, b]`.
-/
theorem mem_interior_integrableExpSet_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {η : Measure Ω}
    [IsFiniteMeasure η] {F : Ω → ℝ} (hF : Measurable F) {a b : ℝ}
    (hab : ∀ ω, F ω ∈ Set.Icc a b) (l : ℝ) :
    l ∈ interior (ProbabilityTheory.integrableExpSet F η) := by
  rw [integrableExpSet_eq_univ_of_mem_Icc hF hab, interior_univ]
  exact Set.mem_univ l

/-- Exponential-integrability domain of `additiveSum f` under `Measure.pi μ` is `Set.univ`. -/
theorem integrableExpSet_additiveSum_eq_univ {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : ∀ i, X i → ℝ} (hf : ∀ i, Measurable (f i))
    {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i)) :
    ProbabilityTheory.integrableExpSet (additiveSum f) (Measure.pi μ) = Set.univ :=
  integrableExpSet_eq_univ_of_mem_Icc (measurable_additiveSum hf) (additiveSum_mem_Icc hab)

/-- Every `l : ℝ` lies in `interior (integrableExpSet (additiveSum f) (Measure.pi μ))`. -/
theorem mem_interior_integrableExpSet_additiveSum {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : ∀ i, X i → ℝ} (hf : ∀ i, Measurable (f i))
    {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i)) (l : ℝ) :
    l ∈ interior (ProbabilityTheory.integrableExpSet (additiveSum f) (Measure.pi μ)) :=
  mem_interior_integrableExpSet_of_mem_Icc (measurable_additiveSum hf) (additiveSum_mem_Icc hab) l

/-- **MGF product factorization (line 428)**:
`mgf (additiveSum f) (Measure.pi μ) l = ∏ i, mgf (f i) (μ i) l`. -/
theorem mgf_additiveSum_pi {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : ∀ i, X i → ℝ} (hf : ∀ i, Measurable (f i)) (l : ℝ) :
    ProbabilityTheory.mgf (additiveSum f) (Measure.pi μ) l =
      ∏ i : ι, ProbabilityTheory.mgf (f i) (μ i) l := by
  have hindep : ProbabilityTheory.iIndepFun (fun i (x : ∀ j, X j) ↦ f i (x i)) (Measure.pi μ) :=
    ProbabilityTheory.iIndepFun_pi fun i ↦ (hf i).aemeasurable
  have hsum_eq : additiveSum f = ∑ i : ι, fun x : ∀ j, X j ↦ f i (x i) := by
    ext x; simp [additiveSum_apply]
  rw [hsum_eq, hindep.mgf_sum (fun i ↦ (hf i).comp (measurable_pi_apply i)) Finset.univ]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmp := (MeasureTheory.measurePreserving_eval μ i).map_eq
  have hexp : AEStronglyMeasurable (fun y ↦ Real.exp (l * f i y))
      ((Measure.pi μ).map (Function.eval i)) := by
    rw [hmp]
    exact (Real.continuous_exp.measurable.comp (measurable_const.mul (hf i))).aestronglyMeasurable
  simpa [hmp, Function.comp_def] using
    (ProbabilityTheory.mgf_map (measurable_pi_apply i).aemeasurable hexp).symm

/-- **CGF additivity on product measures**:
`cgf (additiveSum f) (Measure.pi μ) l = ∑ i, cgf (f i) (μ i) l`. -/
theorem cgf_additiveSum_pi {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {f : ∀ i, X i → ℝ}
    (hf : ∀ i, Measurable (f i)) {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i)) (l : ℝ) :
    ProbabilityTheory.cgf (additiveSum f) (Measure.pi μ) l =
      ∑ i : ι, ProbabilityTheory.cgf (f i) (μ i) l := by
  refine Real.exp_injective ?_
  rw [ProbabilityTheory.exp_cgf
      (interior_subset (mem_interior_integrableExpSet_additiveSum μ hf hab l)),
    mgf_additiveSum_pi μ hf l, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ (ProbabilityTheory.exp_cgf
    (ProbabilityTheory.integrable_exp_mul_of_mem_Icc (hf i).aemeasurable
      (ae_of_all _ (hab i)))).symm

/-- **Product tensorization of exponential tilts (line 428)**:
`(Measure.pi μ).tilted (l * additiveSum f ·) = Measure.pi (fun i ↦ (μ i).tilted (l * f i ·))`. -/
theorem tilted_pi_additiveSum {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {f : ∀ i, X i → ℝ}
    (hf : ∀ i, Measurable (f i)) {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i)) (l : ℝ) :
    (Measure.pi μ).tilted (fun x ↦ l * additiveSum f x) =
      Measure.pi (fun i ↦ (μ i).tilted (fun xi ↦ l * f i xi)) := by
  classical
  have _ (i : ι) : IsProbabilityMeasure ((μ i).tilted (fun xi ↦ l * f i xi)) :=
    isProbabilityMeasure_tilted
      (ProbabilityTheory.integrable_exp_mul_of_mem_Icc (hf i).aemeasurable (ae_of_all _ (hab i)))
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [ProbabilityTheory.tilted_mul_apply_mgf' (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  let g : ∀ i, X i → ℝ≥0∞ := fun i ↦ (s i).indicator fun xi ↦
    ENNReal.ofReal (Real.exp (l * f i xi) / ProbabilityTheory.mgf (f i) (μ i) l)
  have hg_meas (i : ι) : Measurable (g i) :=
    (ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp (measurable_const.mul (hf i))).div_const _)).indicator
      (hs i)
  have hpoint (x : ∀ i, X i) :
      (Set.univ.pi s).indicator (fun y ↦
        ENNReal.ofReal (Real.exp (l * additiveSum f y) /
          ProbabilityTheory.mgf (additiveSum f) (Measure.pi μ) l)) x = ∏ i : ι, g i (x i) := by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, additiveSum_apply, mgf_additiveSum_pi μ hf l, Finset.mul_sum,
        Real.exp_sum, ← Finset.prod_div_distrib,
        ENNReal.ofReal_prod_of_nonneg fun i _ ↦
          div_nonneg (Real.exp_nonneg _) ProbabilityTheory.mgf_nonneg]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp [g]
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  simp_rw [hpoint]
  rw [TauCeti.lintegral_fintype_prod_eq_prod μ hg_meas]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp [g]
  rw [lintegral_indicator (hs i), ← ProbabilityTheory.tilted_mul_apply_mgf' (hs i)]

/-- Shift invariance of multiplicative exponential tilts under adding a constant `c`. -/
theorem tilted_mul_add_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ)
    (l c : ℝ) :
    μ.tilted (fun ω ↦ l * (F ω + c)) = μ.tilted (fun ω ↦ l * F ω) := by
  ext s hs
  rw [ProbabilityTheory.tilted_mul_apply_mgf' (X := fun ω ↦ F ω + c) hs,
    ProbabilityTheory.tilted_mul_apply_mgf' (X := F) hs]
  refine setLIntegral_congr_fun hs fun ω _ ↦ ?_
  rw [ProbabilityTheory.mgf_add_const, mul_add, Real.exp_add,
    mul_div_mul_right _ _ (Real.exp_pos (l * c)).ne']

/-- Shift invariance of `renyiCorrection` under adding a constant `c` to `F`. -/
@[simp]
theorem renyiCorrection_add_const (α : ℝ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → ℝ) (c l : ℝ) :
    renyiCorrection α μ (fun ω ↦ F ω + c) l = renyiCorrection α μ F l := by
  rw [renyiCorrection_def, renyiCorrection_def, tilted_mul_add_const]

/-- Shift invariance of `renyiCorrection` under subtracting a constant `c` from `F`. -/
@[simp]
theorem renyiCorrection_sub_const (α : ℝ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → ℝ) (c l : ℝ) :
    renyiCorrection α μ (fun ω ↦ F ω - c) l = renyiCorrection α μ F l := by
  simp [sub_eq_add_neg]

end ProductTilts

/-! ### 3. Exponential-tilt calculus identities -/

section TiltCalculus

/-- **`eq:tilt-mean` (line 456)**: `∫ ω, F ω ∂(μ.tilted (l * F ·)) = deriv (cgf F μ) l`. -/
theorem integral_tilted_eq_deriv_cgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → ℝ} {l : ℝ} (hl : l ∈ interior (ProbabilityTheory.integrableExpSet F μ)) :
    ∫ ω, F ω ∂(μ.tilted (fun ω ↦ l * F ω)) = deriv (ProbabilityTheory.cgf F μ) l :=
  ProbabilityTheory.integral_tilted_mul_self hl

private lemma klDiv_tilted_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} {l : ℝ}
    (hl : l ∈ interior (ProbabilityTheory.integrableExpSet F μ)) :
    let ν := μ.tilted (fun ω ↦ l * F ω)
    ν ≪ μ ∧ Integrable (llr ν μ) ν ∧
      ∫ ω, llr ν μ ω ∂ν =
        l * deriv (ProbabilityTheory.cgf F μ) l - ProbabilityTheory.cgf F μ l := by
  dsimp only
  set ν := μ.tilted (fun ω ↦ l * F ω)
  have hl_int : Integrable (fun ω ↦ Real.exp (l * F ω)) μ := interior_subset hl
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hl_int
  have hac : ν ≪ μ := tilted_absolutelyContinuous μ _
  have hllr_ν : llr ν μ =ᵐ[ν] fun ω ↦ l * F ω - ProbabilityTheory.cgf F μ l :=
    hac.ae_eq (MeasureTheory.log_rnDeriv_tilted_left_self hl_int)
  have hF_int : Integrable F ν := (ProbabilityTheory.memLp_tilted_mul hl 1).integrable le_rfl
  have hllr_int : Integrable (llr ν μ) ν :=
    (integrable_congr hllr_ν).mpr ((hF_int.const_mul l).sub (integrable_const _))
  refine ⟨hac, hllr_int, ?_⟩
  rw [integral_congr_ae hllr_ν, integral_sub (hF_int.const_mul l) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul,
    ProbabilityTheory.integral_tilted_mul_self hl]

/-- Finiteness of `klDiv (μ.tilted (fun ω ↦ l * F ω)) μ` on `interior (integrableExpSet F μ)`. -/
theorem klDiv_tilted_ne_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → ℝ} {l : ℝ} (hl : l ∈ interior (ProbabilityTheory.integrableExpSet F μ)) :
    InformationTheory.klDiv (μ.tilted (fun ω ↦ l * F ω)) μ ≠ ∞ := by
  obtain ⟨hac, hllr_int, _⟩ := klDiv_tilted_aux hl
  rw [InformationTheory.klDiv_of_ac_of_integrable hac hllr_int]
  exact ENNReal.ofReal_ne_top

/-- **`eq:tilt-kl` (line 468)**:
`(klDiv (μ.tilted (l * F ·)) μ).toReal = l * deriv (cgf F μ) l - cgf F μ l`. -/
theorem toReal_klDiv_tilted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → ℝ} {l : ℝ} (hl : l ∈ interior (ProbabilityTheory.integrableExpSet F μ)) :
    (InformationTheory.klDiv (μ.tilted (fun ω ↦ l * F ω)) μ).toReal =
      l * deriv (ProbabilityTheory.cgf F μ) l - ProbabilityTheory.cgf F μ l := by
  have _ : IsProbabilityMeasure (μ.tilted (fun ω ↦ l * F ω)) :=
    isProbabilityMeasure_tilted (interior_subset hl)
  obtain ⟨hac, hllr_int, heq⟩ := klDiv_tilted_aux hl
  rw [InformationTheory.toReal_klDiv hac hllr_int, probReal_univ, probReal_univ,
    add_sub_cancel_right, heq]

/-- Hellinger integral of `μ.tilted (l * F ·)` against `μ` for `0 < α`:
`hellingerIntegral α (μ.tilted (l * F ·)) μ = ofReal (mgf F μ (α * l) / mgf F μ l ^ α)`. -/
theorem hellingerIntegral_tilted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} {α l : ℝ} (hα : 0 < α)
    (hl : Integrable (fun ω ↦ Real.exp (l * F ω)) μ)
    (hαl : Integrable (fun ω ↦ Real.exp ((α * l) * F ω)) μ) :
    InformationTheory.hellingerIntegral α (μ.tilted (fun ω ↦ l * F ω)) μ =
      ENNReal.ofReal (ProbabilityTheory.mgf F μ (α * l) / (ProbabilityTheory.mgf F μ l) ^ α) := by
  set ν := μ.tilted (fun ω ↦ l * F ω)
  have hf_aem : AEMeasurable (fun ω ↦ l * F ω) μ := by
    simpa [Function.comp_def, Real.log_exp] using
      Real.measurable_log.comp_aemeasurable hl.aestronglyMeasurable.aemeasurable
  have hmgf_pos : 0 < ProbabilityTheory.mgf F μ l := ProbabilityTheory.mgf_pos hl
  have hrpow_pos : 0 < (ProbabilityTheory.mgf F μ l) ^ α := Real.rpow_pos_of_pos hmgf_pos α
  rw [InformationTheory.hellingerIntegral_of_pos_of_ac hα (tilted_absolutelyContinuous μ _)]
  have hae : (fun ω ↦ ν.rnDeriv μ ω ^ α) =ᵐ[μ] fun ω ↦
      ENNReal.ofReal (Real.exp ((α * l) * F ω) / (ProbabilityTheory.mgf F μ l) ^ α) := by
    refine (MeasureTheory.rnDeriv_tilted_left_self hf_aem).mono fun ω hω ↦ ?_
    dsimp at hω ⊢
    rw [hω, show (∫ x, Real.exp (l * F x) ∂μ) = ProbabilityTheory.mgf F μ l from rfl,
      ENNReal.ofReal_rpow_of_pos (div_pos (Real.exp_pos _) hmgf_pos),
      Real.div_rpow (Real.exp_nonneg _) hmgf_pos.le α, ← Real.exp_mul,
      show l * F ω * α = (α * l) * F ω by ring]
  rw [lintegral_congr_ae hae,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hαl.div_const _)
      (ae_of_all _ fun _ ↦ div_nonneg (Real.exp_nonneg _) hrpow_pos.le),
    integral_div]
  rfl

/-- Closed-form `ℝ≥0∞` evaluation of `renyiDiv (ENNReal.ofReal α) (μ.tilted (l * F ·)) μ` for
`0 < α` with `α ≠ 1`. -/
theorem renyiDiv_tilted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → ℝ} {α l : ℝ} (hα : 0 < α) (hα₁ : α ≠ 1)
    (hl : Integrable (fun ω ↦ Real.exp (l * F ω)) μ)
    (hαl : Integrable (fun ω ↦ Real.exp ((α * l) * F ω)) μ) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (μ.tilted (fun ω ↦ l * F ω)) μ =
      ENNReal.ofReal ((α * ProbabilityTheory.cgf F μ l - ProbabilityTheory.cgf F μ (α * l)) /
        (1 - α)) := by
  have hmgf_pos : 0 < ProbabilityTheory.mgf F μ l := ProbabilityTheory.mgf_pos hl
  have hmgf_αl_pos : 0 < ProbabilityTheory.mgf F μ (α * l) := ProbabilityTheory.mgf_pos hαl
  have hrpow_pos : 0 < (ProbabilityTheory.mgf F μ l) ^ α := Real.rpow_pos_of_pos hmgf_pos α
  have hr_pos : 0 < ProbabilityTheory.mgf F μ (α * l) / (ProbabilityTheory.mgf F μ l) ^ α :=
    div_pos hmgf_αl_pos hrpow_pos
  have hlog : Real.log (ProbabilityTheory.mgf F μ (α * l) / (ProbabilityTheory.mgf F μ l) ^ α) =
      ProbabilityTheory.cgf F μ (α * l) - α * ProbabilityTheory.cgf F μ l := by
    rw [Real.log_div hmgf_αl_pos.ne' hrpow_pos.ne', Real.log_rpow hmgf_pos]; rfl
  have halg : (α - 1)⁻¹ *
      (ProbabilityTheory.cgf F μ (α * l) - α * ProbabilityTheory.cgf F μ l) =
      (α * ProbabilityTheory.cgf F μ l - ProbabilityTheory.cgf F μ (α * l)) / (1 - α) := by
    have : α - 1 ≠ 0 := sub_ne_zero.mpr hα₁
    have : 1 - α ≠ 0 := sub_ne_zero.mpr hα₁.symm
    field_simp; ring
  rw [InformationTheory.renyiDiv_ofReal hα hα₁, hellingerIntegral_tilted hα hl hαl,
    ENNReal.log_ofReal_of_pos hr_pos, ← EReal.coe_mul, EReal.real_coe_toENNReal, hlog, halg]

/-- Finiteness of `renyiDiv (ENNReal.ofReal α) (μ.tilted (l * F ·)) μ` for `0 < α`, `α ≠ 1`. -/
theorem renyiDiv_tilted_ne_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} {α l : ℝ} (hα : 0 < α) (hα₁ : α ≠ 1)
    (hl : Integrable (fun ω ↦ Real.exp (l * F ω)) μ)
    (hαl : Integrable (fun ω ↦ Real.exp ((α * l) * F ω)) μ) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (μ.tilted (fun ω ↦ l * F ω)) μ ≠ ∞ := by
  rw [renyiDiv_tilted hα hα₁ hl hαl]; exact ENNReal.ofReal_ne_top

/-- **`eq:tilt-renyi` (line 461)**: for all `0 < α` with `α ≠ 1` (covering both `0 < α < 1` and
`α > 1`), `(renyiDiv (ENNReal.ofReal α) (μ.tilted (l * F ·)) μ).toReal =
(α * cgf F μ l - cgf F μ (α * l)) / (1 - α)`. -/
theorem toReal_renyiDiv_tilted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} {α l : ℝ} (hα : 0 < α) (hα₁ : α ≠ 1)
    (hl : Integrable (fun ω ↦ Real.exp (l * F ω)) μ)
    (hαl : Integrable (fun ω ↦ Real.exp ((α * l) * F ω)) μ) :
    (InformationTheory.renyiDiv (ENNReal.ofReal α) (μ.tilted (fun ω ↦ l * F ω)) μ).toReal =
      (α * ProbabilityTheory.cgf F μ l - ProbabilityTheory.cgf F μ (α * l)) / (1 - α) := by
  set ν := μ.tilted (fun ω ↦ l * F ω)
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hl
  have hmgf_pos : 0 < ProbabilityTheory.mgf F μ l := ProbabilityTheory.mgf_pos hl
  have hmgf_αl_pos : 0 < ProbabilityTheory.mgf F μ (α * l) := ProbabilityTheory.mgf_pos hαl
  have hrpow_pos : 0 < (ProbabilityTheory.mgf F μ l) ^ α := Real.rpow_pos_of_pos hmgf_pos α
  set r : ℝ := ProbabilityTheory.mgf F μ (α * l) / (ProbabilityTheory.mgf F μ l) ^ α
  have hr_pos : 0 < r := div_pos hmgf_αl_pos hrpow_pos
  have hH : InformationTheory.hellingerIntegral α ν μ = ENNReal.ofReal r :=
    hellingerIntegral_tilted hα hl hαl
  have hlog : Real.log r = ProbabilityTheory.cgf F μ (α * l) - α * ProbabilityTheory.cgf F μ l := by
    dsimp [r]; rw [Real.log_div hmgf_αl_pos.ne' hrpow_pos.ne', Real.log_rpow hmgf_pos]; rfl
  have hnonneg : 0 ≤ (α * ProbabilityTheory.cgf F μ l - ProbabilityTheory.cgf F μ (α * l)) /
      (1 - α) := by
    rw [show (α * ProbabilityTheory.cgf F μ l - ProbabilityTheory.cgf F μ (α * l)) / (1 - α) =
      (-Real.log r) / (1 - α) by rw [hlog]; ring]
    rcases lt_or_gt_of_ne hα₁ with hlt | hgt
    · have hr_le : r ≤ 1 := ENNReal.ofReal_le_one.mp
        (hH ▸ InformationTheory.hellingerIntegral_le_one (μ := ν) (ν := μ) hlt.le)
      exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hr_pos.le hr_le)) (sub_nonneg.mpr hlt.le)
    · have h1_le : 1 ≤ r := by
        have hge := InformationTheory.one_le_hellingerIntegral (μ := ν) (ν := μ) hgt
        rw [hH, ← ENNReal.ofReal_one] at hge
        exact (ENNReal.ofReal_le_ofReal_iff hr_pos.le).mp hge
      exact div_nonneg_of_nonpos (neg_nonpos.mpr (Real.log_nonneg h1_le)) (sub_nonpos.mpr hgt.le)
  rw [renyiDiv_tilted hα hα₁ hl hαl, ENNReal.toReal_ofReal hnonneg]

/-- **`eq:correction-divergence` (line 431)**: for `α ≤ 1`, `0 ≤ renyiCorrection α μ F l`. -/
theorem renyiCorrection_nonneg_of_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} {α l : ℝ} (hα₁ : α ≤ 1)
    (hl : l ∈ interior (ProbabilityTheory.integrableExpSet F μ)) :
    0 ≤ renyiCorrection α μ F l := by
  have _ : IsProbabilityMeasure (μ.tilted (fun ω ↦ l * F ω)) :=
    isProbabilityMeasure_tilted (interior_subset hl)
  have hmono : InformationTheory.renyiDiv (ENNReal.ofReal α) (μ.tilted (fun ω ↦ l * F ω)) μ ≤
      InformationTheory.klDiv (μ.tilted (fun ω ↦ l * F ω)) μ := by
    simpa [InformationTheory.renyiDiv_one] using
      InformationTheory.renyiDiv_mono (μ := μ.tilted (fun ω ↦ l * F ω)) (ν := μ)
        (ENNReal.ofReal_le_one.mpr hα₁)
  rw [renyiCorrection_def, sub_nonneg]
  exact ENNReal.toReal_mono (klDiv_tilted_ne_top hl) hmono

/-- Dual monotonicity of `renyiCorrection` for `1 ≤ α`: `renyiCorrection α μ F l ≤ 0`. -/
theorem renyiCorrection_nonpos_of_one_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} {α l : ℝ} (hα₁ : 1 ≤ α)
    (hl : Integrable (fun ω ↦ Real.exp (l * F ω)) μ)
    (hαl : Integrable (fun ω ↦ Real.exp ((α * l) * F ω)) μ) :
    renyiCorrection α μ F l ≤ 0 := by
  rcases hα₁.eq_or_lt with rfl | hgt
  · simp [renyiCorrection_def]
  · have _ : IsProbabilityMeasure (μ.tilted (fun ω ↦ l * F ω)) := isProbabilityMeasure_tilted hl
    have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal α := by simpa using ENNReal.ofReal_le_ofReal hgt.le
    have hmono : InformationTheory.klDiv (μ.tilted (fun ω ↦ l * F ω)) μ ≤
        InformationTheory.renyiDiv (ENNReal.ofReal α) (μ.tilted (fun ω ↦ l * F ω)) μ := by
      simpa [InformationTheory.renyiDiv_one] using
        InformationTheory.renyiDiv_mono (μ := μ.tilted (fun ω ↦ l * F ω)) (ν := μ) hle
    rw [renyiCorrection_def, sub_nonpos]
    exact ENNReal.toReal_mono (renyiDiv_tilted_ne_top (zero_lt_one.trans hgt) hgt.ne' hl hαl) hmono

/-- At `α = 1`, `renyiCorrection 1 μ F l = 0`. -/
@[simp, grind =]
theorem renyiCorrection_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ) (l : ℝ) :
    renyiCorrection 1 μ F l = 0 := by simp [renyiCorrection_def]

/-- **`eq:correction` (line 474)**: for `0 < α` with `α ≠ 1`,
`renyiCorrection α μ F l = l * deriv (cgf F μ) l - (cgf F μ l - cgf F μ (α * l)) / (1 - α)`. -/
theorem renyiCorrection_eq_cgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} {α l : ℝ} (hα : 0 < α) (hα₁ : α ≠ 1)
    (hl : l ∈ interior (ProbabilityTheory.integrableExpSet F μ))
    (hαl : Integrable (fun ω ↦ Real.exp ((α * l) * F ω)) μ) :
    renyiCorrection α μ F l =
      l * deriv (ProbabilityTheory.cgf F μ) l -
        (ProbabilityTheory.cgf F μ l - ProbabilityTheory.cgf F μ (α * l)) / (1 - α) := by
  rw [renyiCorrection_def, toReal_klDiv_tilted hl,
    toReal_renyiDiv_tilted hα hα₁ (interior_subset hl) hαl]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα₁.symm
  field_simp [h1α]; ring

/-- Coordinate additivity of `renyiCorrection` on `Measure.pi μ` for `0 < α`. -/
theorem renyiCorrection_additiveSum_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {α : ℝ} (hα : 0 < α) {f : ∀ i, X i → ℝ} (hf : ∀ i, Measurable (f i))
    {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i)) (l : ℝ) :
    renyiCorrection α (Measure.pi μ) (additiveSum f) l =
      ∑ i : ι, renyiCorrection α (μ i) (f i) l := by
  by_cases hα₁ : α = 1
  · subst hα₁; simp
  · have hl_i (i : ι) : l ∈ interior (ProbabilityTheory.integrableExpSet (f i) (μ i)) :=
      mem_interior_integrableExpSet_of_mem_Icc (hf i) (hab i) l
    have hαl_i (i : ι) : Integrable (fun xi ↦ Real.exp ((α * l) * f i xi)) (μ i) :=
      interior_subset (mem_interior_integrableExpSet_of_mem_Icc (hf i) (hab i) (α * l))
    have _ (i : ι) : IsProbabilityMeasure ((μ i).tilted (fun xi ↦ l * f i xi)) :=
      isProbabilityMeasure_tilted (interior_subset (hl_i i))
    rw [renyiCorrection_def, tilted_pi_additiveSum μ hf hab l, InformationTheory.klDiv_pi_eq_sum,
      InformationTheory.renyiDiv_pi _ _ (ENNReal.ofReal_pos.mpr hα).ne',
      ENNReal.toReal_sum fun i _ ↦ klDiv_tilted_ne_top (hl_i i),
      ENNReal.toReal_sum fun i _ ↦
        renyiDiv_tilted_ne_top hα hα₁ (interior_subset (hl_i i)) (hαl_i i),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (renyiCorrection_def α (μ i) (f i) l).symm

end TiltCalculus

/-! ### 4. Theorem 2: Log-MGF and tail bounds (`thm:mgf`, `eq:mgf-bound`, `eq:tail-bound`) -/

section Concentration

/-- **`eq:mean-divergence` (line 481)**: for centered `additiveSum f` and `0 < α`,
`K'(l)^2 ≤ 2 * C_α * D_α(ν_l ‖ μ)`. -/
theorem sq_deriv_cgf_additiveSum_le_renyiDiv {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {α : ℝ} (hα : 0 < α) {f : ∀ i, X i → ℝ} (hf : ∀ i, Measurable (f i))
    {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i))
    (hmean : ∫ x, additiveSum f x ∂Measure.pi μ = 0) (l : ℝ) :
    (deriv (ProbabilityTheory.cgf (additiveSum f) (Measure.pi μ)) l) ^ 2 ≤
      2 * totalTransportConst α μ f *
        (InformationTheory.renyiDiv (ENNReal.ofReal α)
          ((Measure.pi μ).tilted (fun x ↦ l * additiveSum f x)) (Measure.pi μ)).toReal := by
  have hl := mem_interior_integrableExpSet_additiveSum μ hf hab l
  have hαl := interior_subset (mem_interior_integrableExpSet_additiveSum μ hf hab (α * l))
  let ν : ∀ i, Measure (X i) := fun i ↦ (μ i).tilted (fun xi ↦ l * f i xi)
  have _ (i : ι) : IsProbabilityMeasure (ν i) := isProbabilityMeasure_tilted
    (interior_subset (mem_interior_integrableExpSet_of_mem_Icc (hf i) (hab i) l))
  have htilt : (Measure.pi μ).tilted (fun x ↦ l * additiveSum f x) = Measure.pi ν :=
    tilted_pi_additiveSum μ hf hab l
  have hfin : InformationTheory.renyiDiv (ENNReal.ofReal α) (Measure.pi ν) (Measure.pi μ) ≠ ∞ := by
    rw [← htilt]
    by_cases hα₁ : α = 1
    · subst hα₁; simpa using klDiv_tilted_ne_top hl
    · exact renyiDiv_tilted_ne_top hα hα₁ (interior_subset hl) hαl
  have hderiv : deriv (ProbabilityTheory.cgf (additiveSum f) (Measure.pi μ)) l =
      ∫ x, additiveSum f x ∂Measure.pi ν - ∫ x, additiveSum f x ∂Measure.pi μ := by
    rw [hmean, sub_zero, ← htilt, integral_tilted_eq_deriv_cgf hl]
  rw [hderiv, htilt]
  exact sq_integral_additiveSum_sub_le_renyiDiv_of_ne_top
    (fun i ↦ tilted_absolutelyContinuous (μ i) _) hα hfin hf hab

/-- **Intermediate completion-of-square bound (`eq:complete-square`, line 493)**: when `0 < C_α`,
`K(l) ≤ l * K'(l) - K'(l)^2 / (2 * C_α) - E_α(l)`. -/
theorem cgf_additiveSum_le_sub_sq_div {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {α : ℝ} (hα : 0 < α) {f : ∀ i, X i → ℝ} (hf : ∀ i, Measurable (f i))
    {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i))
    (hmean : ∫ x, additiveSum f x ∂Measure.pi μ = 0)
    (hC : 0 < totalTransportConst α μ f) (l : ℝ) :
    ProbabilityTheory.cgf (additiveSum f) (Measure.pi μ) l ≤
      l * deriv (ProbabilityTheory.cgf (additiveSum f) (Measure.pi μ)) l -
        (deriv (ProbabilityTheory.cgf (additiveSum f) (Measure.pi μ)) l) ^ 2 /
          (2 * totalTransportConst α μ f) -
        renyiCorrection α (Measure.pi μ) (additiveSum f) l := by
  have hl := mem_interior_integrableExpSet_additiveSum μ hf hab l
  have hmd := sq_deriv_cgf_additiveSum_le_renyiDiv μ hα hf hab hmean l
  have hcorr : (InformationTheory.renyiDiv (ENNReal.ofReal α)
      ((Measure.pi μ).tilted (fun x ↦ l * additiveSum f x)) (Measure.pi μ)).toReal =
      l * deriv (ProbabilityTheory.cgf (additiveSum f) (Measure.pi μ)) l -
        ProbabilityTheory.cgf (additiveSum f) (Measure.pi μ) l -
        renyiCorrection α (Measure.pi μ) (additiveSum f) l := by
    rw [renyiCorrection_def, toReal_klDiv_tilted hl]; ring
  rw [hcorr] at hmd
  have hdiv : (deriv (ProbabilityTheory.cgf (additiveSum f) (Measure.pi μ)) l) ^ 2 /
      (2 * totalTransportConst α μ f) ≤
      l * deriv (ProbabilityTheory.cgf (additiveSum f) (Measure.pi μ)) l -
        ProbabilityTheory.cgf (additiveSum f) (Measure.pi μ) l -
        renyiCorrection α (Measure.pi μ) (additiveSum f) l :=
    (div_le_iff₀ (mul_pos two_pos hC)).mpr (by linarith)
  linarith

/-- **Theorem 2 (`thm:mgf`, `eq:mgf-bound`, lines 437–443)**: for centered `additiveSum f`,
every `0 < α` (including `0 < α < 1`, `α = 1`, and `α > 1` for Remark 3) and every `l : ℝ`
satisfy `K(l) ≤ C_α * l^2 / 2 - E_α(l)`. -/
theorem cgf_additiveSum_le {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {α : ℝ} (hα : 0 < α) {f : ∀ i, X i → ℝ} (hf : ∀ i, Measurable (f i))
    {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i))
    (hmean : ∫ x, additiveSum f x ∂Measure.pi μ = 0) (l : ℝ) :
    ProbabilityTheory.cgf (additiveSum f) (Measure.pi μ) l ≤
      totalTransportConst α μ f * l ^ 2 / 2 -
        renyiCorrection α (Measure.pi μ) (additiveSum f) l := by
  rcases (totalTransportConst_nonneg α μ f).eq_or_lt with hC0 | hC_pos
  · have hderiv_zero (u : ℝ) :
        deriv (ProbabilityTheory.cgf (additiveSum f) (Measure.pi μ)) u = 0 := by
      have hsq := sq_deriv_cgf_additiveSum_le_renyiDiv μ hα hf hab hmean u
      rw [← hC0] at hsq
      nlinarith [sq_nonneg (deriv (ProbabilityTheory.cgf (additiveSum f) (Measure.pi μ)) u)]
    have hdiff : Differentiable ℝ (ProbabilityTheory.cgf (additiveSum f) (Measure.pi μ)) :=
      fun u ↦ (ProbabilityTheory.analyticAt_cgf
        (mem_interior_integrableExpSet_additiveSum μ hf hab u)).differentiableAt
    have hcgf_zero (u : ℝ) : ProbabilityTheory.cgf (additiveSum f) (Measure.pi μ) u = 0 := by
      rw [is_const_of_deriv_eq_zero hdiff hderiv_zero u 0, ProbabilityTheory.cgf_zero]
    have hcorr_zero : renyiCorrection α (Measure.pi μ) (additiveSum f) l = 0 := by
      by_cases hα₁ : α = 1
      · subst hα₁; simp
      · rw [renyiCorrection_eq_cgf hα hα₁
          (mem_interior_integrableExpSet_additiveSum μ hf hab l)
          (interior_subset (mem_interior_integrableExpSet_additiveSum μ hf hab (α * l))),
          hderiv_zero l, hcgf_zero l, hcgf_zero (α * l)]
        simp
    rw [← hC0, hcgf_zero l, hcorr_zero]; simp
  · have hsub := cgf_additiveSum_le_sub_sq_div μ hα hf hab hmean hC_pos l
    set K' := deriv (ProbabilityTheory.cgf (additiveSum f) (Measure.pi μ)) l
    set C := totalTransportConst α μ f
    have hcomp : l * K' - K' ^ 2 / (2 * C) ≤ C * l ^ 2 / 2 := by
      suffices 2 * C * (l * K' - K' ^ 2 / (2 * C)) ≤ 2 * C * (C * l ^ 2 / 2) from
        le_of_mul_le_mul_left this (mul_pos two_pos hC_pos)
      have h1 : 2 * C * (l * K' - K' ^ 2 / (2 * C)) = 2 * C * l * K' - K' ^ 2 := by
        field_simp [hC_pos.ne']
      nlinarith [sq_nonneg (C * l - K')]
    linarith

/-- Single-parameter Chernoff tail bound for any `0 < α` and `0 ≤ l`. -/
theorem measureReal_additiveSum_ge_le_exp_of_pos {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {α : ℝ} (hα : 0 < α) {f : ∀ i, X i → ℝ} (hf : ∀ i, Measurable (f i))
    {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i))
    (hmean : ∫ x, additiveSum f x ∂Measure.pi μ = 0) (t : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    (Measure.pi μ).real {x | t ≤ additiveSum f x} ≤
      Real.exp (-l * t + totalTransportConst α μ f * l ^ 2 / 2 -
        renyiCorrection α (Measure.pi μ) (additiveSum f) l) := by
  refine (ProbabilityTheory.measure_ge_le_exp_cgf t hl
    (interior_subset (mem_interior_integrableExpSet_additiveSum μ hf hab l))).trans
    (Real.exp_le_exp.mpr ?_)
  linarith [cgf_additiveSum_le μ hα hf hab hmean l]

/-- **Theorem 2 (`thm:mgf`, `eq:tail-bound`, lines 444–450, `⨅` form)**: holds for every `0 < α`
(covering `0 < α < 1` and `α > 1`) and every `t : ℝ`. -/
theorem measureReal_additiveSum_ge_le {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {α : ℝ} (hα : 0 < α) {f : ∀ i, X i → ℝ} (hf : ∀ i, Measurable (f i))
    {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i))
    (hmean : ∫ x, additiveSum f x ∂Measure.pi μ = 0) (t : ℝ) :
    (Measure.pi μ).real {x | t ≤ additiveSum f x} ≤
      ⨅ l : {l : ℝ // 0 < l},
        Real.exp (-l.1 * t + totalTransportConst α μ f * l.1 ^ 2 / 2 -
          renyiCorrection α (Measure.pi μ) (additiveSum f) l.1) := by
  have _ : Nonempty {l : ℝ // 0 < l} := ⟨⟨1, one_pos⟩⟩
  exact le_ciInf fun l ↦ measureReal_additiveSum_ge_le_exp_of_pos μ hα hf hab hmean t l.2.le

/-- **Theorem 2 (`thm:mgf`, `eq:tail-bound`, lines 444–450, `sInf` form)** over `Set.Ioi 0`. -/
theorem measureReal_additiveSum_ge_le_sInf {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {α : ℝ} (hα : 0 < α) {f : ∀ i, X i → ℝ} (hf : ∀ i, Measurable (f i))
    {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i))
    (hmean : ∫ x, additiveSum f x ∂Measure.pi μ = 0) (t : ℝ) :
    (Measure.pi μ).real {x | t ≤ additiveSum f x} ≤
      sInf ((fun l : ℝ ↦
        Real.exp (-l * t + totalTransportConst α μ f * l ^ 2 / 2 -
          renyiCorrection α (Measure.pi μ) (additiveSum f) l)) '' Set.Ioi 0) := by
  refine le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) ?_
  rintro _ ⟨l, hl, rfl⟩
  exact measureReal_additiveSum_ge_le_exp_of_pos μ hα hf hab hmean t hl.le

/-- **Uncentered Theorem 2 tail bound (`thm:mgf`, lines 417 & 502)** for every `0 < α` and
`t : ℝ`. -/
theorem measureReal_additiveSum_sub_integral_ge_le {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {α : ℝ} (hα : 0 < α) {f : ∀ i, X i → ℝ} (hf : ∀ i, Measurable (f i))
    {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i)) (t : ℝ) :
    (Measure.pi μ).real {x | t ≤ additiveSum f x - ∫ y, additiveSum f y ∂Measure.pi μ} ≤
      ⨅ l : {l : ℝ // 0 < l},
        Real.exp (-l.1 * t + totalTransportConst α μ f * l.1 ^ 2 / 2 -
          renyiCorrection α (Measure.pi μ) (additiveSum f) l.1) := by
  let fc : ∀ i, X i → ℝ := fun i xi ↦ f i xi - ∫ y, f i y ∂(μ i)
  have hfc_meas (i : ι) : Measurable (fc i) := (hf i).sub_const _
  have hfc_Icc (i : ι) (xi : X i) :
      fc i xi ∈ Set.Icc (a i - ∫ y, f i y ∂(μ i)) (b i - ∫ y, f i y ∂(μ i)) :=
    ⟨sub_le_sub_right (hab i xi).1 _, sub_le_sub_right (hab i xi).2 _⟩
  have hsum_eq (x : ∀ i, X i) :
      additiveSum fc x = additiveSum f x - ∫ y, additiveSum f y ∂Measure.pi μ := by
    rw [integral_additiveSum_pi μ hf hab, additiveSum_apply, additiveSum_apply,
      Finset.sum_sub_distrib]
  have hmean_fc : ∫ x, additiveSum fc x ∂Measure.pi μ = 0 := by
    rw [integral_additiveSum_pi μ hfc_meas hfc_Icc]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    dsimp [fc]
    rw [integral_sub (integrable_of_mem_Icc (hf i) (hab i)) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self]
  have hC_eq : totalTransportConst α μ fc = totalTransportConst α μ f := by
    rw [totalTransportConst_def, totalTransportConst_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [fc, sub_eq_add_neg] using
      coordTransportConst_add_const_of_mem_Icc α (μ i) (hf i) (hab i) (-∫ y, f i y ∂(μ i))
  have hE_eq (l : ℝ) :
      renyiCorrection α (Measure.pi μ) (additiveSum fc) l =
        renyiCorrection α (Measure.pi μ) (additiveSum f) l := by
    rw [funext hsum_eq, renyiCorrection_sub_const]
  simpa only [hsum_eq, hC_eq, hE_eq] using
    measureReal_additiveSum_ge_le μ hα hfc_meas hfc_Icc hmean_fc t

end Concentration

/-! ### 5. KL quadratic comparison and tilted-variance lower bound -/

section KLAndVarianceComparison

/-- **KL quadratic log-MGF bound (line 513)**: `K(l) ≤ C_1 * l^2 / 2`. -/
theorem cgf_additiveSum_le_kl {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {f : ∀ i, X i → ℝ}
    (hf : ∀ i, Measurable (f i)) {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i))
    (hmean : ∫ x, additiveSum f x ∂Measure.pi μ = 0) (l : ℝ) :
    ProbabilityTheory.cgf (additiveSum f) (Measure.pi μ) l ≤
      totalTransportConst 1 μ f * l ^ 2 / 2 := by
  simpa using cgf_additiveSum_le μ one_pos hf hab hmean l

/-- **Pinsker bound on the KL coordinate constant (line 521)**:
`coordTransportConst 1 μ g ≤ (b - a) ^ 2 / 4`. -/
theorem coordTransportConst_one_le_span_sq_div_four {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {g : X → ℝ} (hg : Measurable g) {a b : ℝ}
    (hab : ∀ x, g x ∈ Set.Icc a b) :
    coordTransportConst 1 μ g ≤ (b - a) ^ 2 / 4 := by
  refine coordTransportConst_le_of_forall (div_nonneg (sq_nonneg _) (by norm_num))
    fun ρ hρ _ _ hfin ↦ ?_
  have _ : IsProbabilityMeasure ρ := hρ
  have hfin_kl : InformationTheory.klDiv ρ μ ≠ ∞ := by simpa using hfin
  have hpinsker : 2 * probTvDist ρ μ ^ 2 ≤ (InformationTheory.klDiv ρ μ).toReal := by
    have hetv := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := ρ) (ν := μ)
    have htv_eq : ENNReal.ofReal (4 * probTvDist ρ μ ^ 2) = etvDist ρ μ ^ 2 := by
      rw [probTvDist_def, tvDist, show 4 * (1 / 2 * (etvDist ρ μ).toReal) ^ 2 =
          (etvDist ρ μ).toReal ^ 2 by ring,
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (etvDist_ne_top ρ μ)]
    have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (2 * probTvDist ρ μ ^ 2) ≤
        2 * InformationTheory.klDiv ρ μ := by
      calc (2 : ℝ≥0∞) * ENNReal.ofReal (2 * probTvDist ρ μ ^ 2)
          = ENNReal.ofReal (4 * probTvDist ρ μ ^ 2) := by
              rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
              congr 1; ring
        _ ≤ 2 * InformationTheory.klDiv ρ μ := by rwa [htv_eq]
    have hmul := (ENNReal.mul_le_mul_iff_right (by norm_num) ENNReal.ofNat_ne_top).mp h2
    have hreal := ENNReal.toReal_mono hfin_kl hmul
    rwa [ENNReal.toReal_ofReal (by positivity)] at hreal
  have hsq : (∫ x, g x ∂ρ - ∫ x, g x ∂μ) ^ 2 ≤ (b - a) ^ 2 * probTvDist ρ μ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _)
      (abs_integral_sub_le_span_mul_probTvDist (ρ := ρ) (μ := μ) hg hab) 2
    rwa [sq_abs, mul_pow] at h1
  rw [show (InformationTheory.renyiDiv (ENNReal.ofReal 1) ρ μ).toReal =
    (InformationTheory.klDiv ρ μ).toReal by simp]
  nlinarith [mul_le_mul_of_nonneg_left hpinsker (sq_nonneg (b - a))]

/-- **Total KL constant bound via Pinsker (line 521)**:
`totalTransportConst 1 μ f ≤ ∑ i, (b i - a i) ^ 2 / 4`. -/
theorem totalTransportConst_one_le_sum_span_sq_div_four {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : ∀ i, X i → ℝ} (hf : ∀ i, Measurable (f i))
    {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i)) :
    totalTransportConst 1 μ f ≤ ∑ i : ι, (b i - a i) ^ 2 / 4 := by
  rw [totalTransportConst_def]
  exact Finset.sum_le_sum fun i _ ↦ coordTransportConst_one_le_span_sq_div_four (μ i) (hf i) (hab i)

/-- **`eq:improvement-condition` (line 516)**: `C_α * l^2 / 2 - E_α(l) < C_1 * l^2 / 2` iff
`(C_α - C_1) * l^2 / 2 < E_α(l)`. -/
theorem renyi_bound_lt_kl_bound_iff {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) (f : ∀ i, X i → ℝ) (α l : ℝ) :
    totalTransportConst α μ f * l ^ 2 / 2 -
        renyiCorrection α (Measure.pi μ) (additiveSum f) l <
      totalTransportConst 1 μ f * l ^ 2 / 2 ↔
    (totalTransportConst α μ f - totalTransportConst 1 μ f) * l ^ 2 / 2 <
      renyiCorrection α (Measure.pi μ) (additiveSum f) l := by
  constructor <;> intro h <;> linarith

/-- **Tilted-variance integral identity (`eq:variance-correction`, lines 547–549)**: for `0 < α`
with `α ≠ 1`, `renyiCorrection α μ F l` equals
`(1 / (1 - α)) * ∫ u in (α * l)..l, (u - α * l) * Var[F; μ.tilted (u * F ·)]`. -/
theorem renyiCorrection_eq_integral_variance_tilted {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → ℝ}
    (hint : ∀ u : ℝ, u ∈ interior (ProbabilityTheory.integrableExpSet F μ))
    {α : ℝ} (hα : 0 < α) (hα₁ : α ≠ 1) (l : ℝ) :
    renyiCorrection α μ F l =
      (1 / (1 - α)) * ∫ u in (α * l)..l,
        (u - α * l) * ProbabilityTheory.variance F (μ.tilted (fun ω ↦ u * F ω)) := by
  set K : ℝ → ℝ := ProbabilityTheory.cgf F μ
  have hK_an (u : ℝ) : AnalyticAt ℝ K u := ProbabilityTheory.analyticAt_cgf (hint u)
  have hd1 (u : ℝ) : HasDerivAt K (deriv K u) u := (hK_an u).differentiableAt.hasDerivAt
  have hd2 (u : ℝ) : HasDerivAt (deriv K) (deriv (deriv K) u) u :=
    (hK_an u).deriv.differentiableAt.hasDerivAt
  have hvar_eq (u : ℝ) :
      ProbabilityTheory.variance F (μ.tilted (fun ω ↦ u * F ω)) = deriv (deriv K) u := by
    rw [ProbabilityTheory.variance_tilted_mul (hint u), iteratedDeriv_succ, iteratedDeriv_one]
  let G : ℝ → ℝ := fun u ↦ (u - α * l) * deriv K u - K u
  have hG_deriv (u : ℝ) : HasDerivAt G
      ((u - α * l) * ProbabilityTheory.variance F (μ.tilted (fun ω ↦ u * F ω))) u := by
    refine ((((hasDerivAt_id u).sub_const (α * l)).mul (hd2 u)).sub (hd1 u)).congr_deriv ?_
    rw [hvar_eq u]; simp only [id_eq]; ring
  have hcont : Continuous (fun u ↦
      (u - α * l) * ProbabilityTheory.variance F (μ.tilted (fun ω ↦ u * F ω))) := by
    refine (continuous_id.sub continuous_const).mul ?_
    simp_rw [hvar_eq]
    exact continuous_iff_continuousAt.mpr fun u ↦ (hK_an u).deriv.deriv.continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hG_deriv u)
      (hcont.intervalIntegrable (α * l) l),
    renyiCorrection_eq_cgf hα hα₁ (hint l) (interior_subset (hint (α * l)))]
  dsimp [G, K]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα₁.symm
  field_simp [h1α]; ring

/-- **Infimum-variance lower bound (`eq:variance-correction`, line 550)**: for `0 < α < 1` and
`0 ≤ l`, `(1 - α) * v_λ * l ^ 2 / 2 ≤ renyiCorrection α μ F l`. -/
theorem mul_inf_variance_le_renyiCorrection {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ}
    (hint : ∀ u : ℝ, u ∈ interior (ProbabilityTheory.integrableExpSet F μ))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {l : ℝ} (hl : 0 ≤ l) :
    (1 - α) *
        sInf ((fun u ↦ ProbabilityTheory.variance F (μ.tilted (fun ω ↦ u * F ω))) ''
          Set.Icc (α * l) l) *
        l ^ 2 / 2 ≤
      renyiCorrection α μ F l := by
  set v : ℝ := sInf ((fun u ↦ ProbabilityTheory.variance F (μ.tilted (fun ω ↦ u * F ω))) ''
    Set.Icc (α * l) l)
  have hbdd : BddBelow ((fun u ↦ ProbabilityTheory.variance F (μ.tilted (fun ω ↦ u * F ω))) ''
      Set.Icc (α * l) l) := by
    refine ⟨0, ?_⟩; rintro _ ⟨u, _, rfl⟩; exact ProbabilityTheory.variance_nonneg _ _
  have hcont_var : Continuous (fun u ↦
      ProbabilityTheory.variance F (μ.tilted (fun ω ↦ u * F ω))) := by
    have hvar_eq (u : ℝ) : ProbabilityTheory.variance F (μ.tilted (fun ω ↦ u * F ω)) =
        deriv (deriv (ProbabilityTheory.cgf F μ)) u := by
      rw [ProbabilityTheory.variance_tilted_mul (hint u), iteratedDeriv_succ, iteratedDeriv_one]
    simp_rw [hvar_eq]
    exact continuous_iff_continuousAt.mpr fun u ↦
      (ProbabilityTheory.analyticAt_cgf (hint u)).deriv.deriv.continuousAt
  have hmono : ∫ u in (α * l)..l, (u - α * l) * v ≤
      ∫ u in (α * l)..l,
        (u - α * l) * ProbabilityTheory.variance F (μ.tilted (fun ω ↦ u * F ω)) :=
    intervalIntegral.integral_mono_on (by nlinarith)
      (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable _ _)
      (((continuous_id.sub continuous_const).mul hcont_var).intervalIntegrable _ _)
      fun u hu ↦ mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨u, hu, rfl⟩) (sub_nonneg.mpr hu.1)
  have heval : ∫ u in (α * l)..l, (u - α * l) * v = (1 - α) ^ 2 * v * l ^ 2 / 2 := by
    let H : ℝ → ℝ := fun u ↦ (u - α * l) ^ 2 * v / 2
    have hH (u : ℝ) : HasDerivAt H ((u - α * l) * v) u := by
      refine (((((hasDerivAt_id u).sub_const (α * l)).pow 2).mul_const v).div_const 2).congr_deriv
        ?_
      simp only [id_eq]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hH u)
      (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable _ _)]
    dsimp [H]; ring
  rw [renyiCorrection_eq_integral_variance_tilted hint hα₀ hα₁.ne l]
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα₁
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (heval ▸ hmono) (one_div_pos.mpr h1α_pos).le)
  field_simp [h1α_pos.ne']

/-- **Variance-corrected quadratic CGF bound (lines 553–556)**: for `0 < α < 1`, centered
`additiveSum f`, and `0 ≤ l`, `K(l) ≤ (C_α - (1 - α) * v_λ) * l ^ 2 / 2`. -/
theorem cgf_additiveSum_le_sub_inf_variance {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {f : ∀ i, X i → ℝ} (hf : ∀ i, Measurable (f i))
    {a b : ι → ℝ} (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i))
    (hmean : ∫ x, additiveSum f x ∂Measure.pi μ = 0) {l : ℝ} (hl : 0 ≤ l) :
    ProbabilityTheory.cgf (additiveSum f) (Measure.pi μ) l ≤
      (totalTransportConst α μ f -
        (1 - α) * sInf ((fun u ↦ ProbabilityTheory.variance (additiveSum f)
          ((Measure.pi μ).tilted (fun x ↦ u * additiveSum f x))) '' Set.Icc (α * l) l)) *
        l ^ 2 / 2 := by
  have hcgf := cgf_additiveSum_le μ hα₀ hf hab hmean l
  have hvar := mul_inf_variance_le_renyiCorrection
    (mem_interior_integrableExpSet_additiveSum μ hf hab) hα₀ hα₁ hl
  linarith

/-- **Variance-bound strict improvement criterion over KL (lines 555–556)**: for `l ≠ 0`,
`(C_α - (1 - α) * v) * l ^ 2 / 2 < C_1 * l ^ 2 / 2 ↔ C_α - C_1 < (1 - α) * v`. -/
theorem variance_bound_lt_kl_bound_iff {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) (f : ∀ i, X i → ℝ)
    (α v : ℝ) {l : ℝ} (hl : l ≠ 0) :
    (totalTransportConst α μ f - (1 - α) * v) * l ^ 2 / 2 <
        totalTransportConst 1 μ f * l ^ 2 / 2 ↔
      totalTransportConst α μ f - totalTransportConst 1 μ f < (1 - α) * v := by
  have hl2 : 0 < l ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hl) two_pos
  constructor <;> intro h
  · have hmul : (totalTransportConst α μ f - (1 - α) * v) * (l ^ 2 / 2) <
        totalTransportConst 1 μ f * (l ^ 2 / 2) := by linarith
    linarith [lt_of_mul_lt_mul_right hmul hl2.le]
  · nlinarith

end KLAndVarianceComparison

end Papers.arxiv_2610_17736
