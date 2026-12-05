module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor J. Maciá, "Wiman-Valiron
   inequalities in the unit disk outside sets of finite logarithmic measure", arXiv:2609.28814
   (v3), https://arxiv.org/abs/2609.28814v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.IteratedLog
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2609_28814.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Logarithmic Measure, Admissible Auxiliary Functions, and Radius Rescaling

This module develops the logarithmic measure on `[0, 1)`, iterated-logarithm auxiliary functions,
admissibility, and general-radius rescaling for `arXiv:2609.28814v3`.

## Main declarations

- `Papers.arxiv_2609_28814.diskLogMeasure`, `Papers.arxiv_2609_28814.HasFiniteLogMeasure`,
  `Papers.arxiv_2609_28814.logDensity`, `Papers.arxiv_2609_28814.tendsto_logDensity_zero`,
  `Papers.arxiv_2609_28814.counterexampleLogDensitySet`,
  `Papers.arxiv_2609_28814.counterexampleLogDensitySet_infinite_logMeasure`,
  `Papers.arxiv_2609_28814.tendsto_logDensity_counterexample`: logarithmic measure vs.
  logarithmic density on `[0, 1)`.
- `Papers.arxiv_2609_28814.iteratedLogAux`, `Papers.arxiv_2609_28814.iteratedLogFactorProd`,
  `Papers.arxiv_2609_28814.IsAdmissibleAux.tendsto_atTop`: admissible auxiliary functions and
  iterated-logarithm identities.
- `Papers.arxiv_2609_28814.diskDilateRadius`,
  `Papers.arxiv_2609_28814.normGrowthCoeffRadius`,
  `Papers.arxiv_2609_28814.diskLogMeasureRadius`,
  `Papers.arxiv_2609_28814.diskLogMeasureRadius_image_mul`: general-radius `0 < R < ∞`
  rescaling and measure invariance.

## Source correspondence

- Section 1 (`eq:log_measure`, L72–81, 98–111): `diskLogMeasure`, `HasFiniteLogMeasure`,
  `logDensity`, `tendsto_logDensity_zero`, `counterexampleLogDensitySet`,
  `counterexampleLogDensitySet_infinite_logMeasure`, `tendsto_logDensity_counterexample`,
  `iteratedLogFactorProd`.
- Section 3 (L383–394): `IsAdmissibleAux.tendsto_atTop`, `iteratedLogAux`,
  `sqrt_log_mul_iteratedLogAux_eq`.
- Section 5.2 (L817–823): `diskDilateRadius`, `diskMaxModulus_diskDilateRadius`,
  `maxTerm_diskDilateRadius`, `normGrowthCoeffRadius`, `normGrowthCoeff_diskDilateRadius`,
  `diskLogMeasureRadius`, `diskLogMeasureRadius_image_mul`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2609_28814

/-! ### 1. Logarithmic measure and logarithmic density on `[0, 1)` -/

/-- The logarithmic measure on `[0, 1)` with density `(1 - t)⁻¹` with respect to Lebesgue
measure (`eq:log_measure`). -/
noncomputable def diskLogMeasure : Measure ℝ :=
  (volume.restrict (Set.Ico (0 : ℝ) 1)).withDensity (fun t ↦ ENNReal.ofReal (1 - t)⁻¹)

/-- Definitional formula for `diskLogMeasure`. -/
theorem diskLogMeasure_def :
    diskLogMeasure =
      (volume.restrict (Set.Ico (0 : ℝ) 1)).withDensity (fun t ↦ ENNReal.ofReal (1 - t)⁻¹) := rfl

/-- Evaluation of `diskLogMeasure E` for a measurable set `E : Set ℝ`. -/
theorem diskLogMeasure_apply {E : Set ℝ} (hE : MeasurableSet E) :
    diskLogMeasure E = ∫⁻ t in E ∩ Set.Ico (0 : ℝ) 1, ENNReal.ofReal (1 - t)⁻¹ := by
  rw [diskLogMeasure_def, withDensity_apply _ hE, Measure.restrict_restrict hE]

/-- Predicate asserting that `E` is measurable, `E ⊆ [0, 1)`, and `diskLogMeasure E < ∞`. -/
def HasFiniteLogMeasure (E : Set ℝ) : Prop :=
  MeasurableSet E ∧ E ⊆ Set.Ico (0 : ℝ) 1 ∧ diskLogMeasure E < ⊤

/-- Characterization of `HasFiniteLogMeasure`. -/
@[simp, grind =]
theorem hasFiniteLogMeasure_iff {E : Set ℝ} :
    HasFiniteLogMeasure E ↔ MeasurableSet E ∧ E ⊆ Set.Ico (0 : ℝ) 1 ∧ diskLogMeasure E < ⊤ :=
  Iff.rfl

/-- Adding an initial subinterval `[0, t₀]` (`t₀ < 1`) preserves `HasFiniteLogMeasure`. -/
theorem HasFiniteLogMeasure.union_Icc {E : Set ℝ} (hE : HasFiniteLogMeasure E)
    {t₀ : ℝ} (ht₀ : t₀ < 1) :
    HasFiniteLogMeasure (Set.Icc (0 : ℝ) t₀ ∪ E) := by
  have hm : MeasurableSet (Set.Icc (0 : ℝ) t₀ ∪ E) := measurableSet_Icc.union hE.1
  have hsub : Set.Icc (0 : ℝ) t₀ ∪ E ⊆ Set.Ico (0 : ℝ) 1 :=
    Set.union_subset (fun _ ht ↦ ⟨ht.1, ht.2.trans_lt ht₀⟩) hE.2.1
  refine ⟨hm, hsub, ?_⟩
  have hle : diskLogMeasure (Set.Icc (0 : ℝ) t₀ ∪ E) ≤
      diskLogMeasure (Set.Icc (0 : ℝ) t₀) + diskLogMeasure E := measure_union_le _ _
  refine hle.trans_lt (ENNReal.add_lt_top.mpr ⟨?_, hE.2.2⟩)
  rw [diskLogMeasure_apply measurableSet_Icc]
  have hdom : ∫⁻ t in Set.Icc (0 : ℝ) t₀ ∩ Set.Ico (0 : ℝ) 1, ENNReal.ofReal (1 - t)⁻¹ ≤
      ∫⁻ _ : ℝ in Set.Icc (0 : ℝ) t₀ ∩ Set.Ico (0 : ℝ) 1, ENNReal.ofReal (1 - t₀)⁻¹ := by
    refine setLIntegral_mono_ae' (measurableSet_Icc.inter measurableSet_Ico) ?_
    filter_upwards with t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) t₀ := ht.1
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ (sub_pos.mpr ht₀) (by linarith [ht_icc.2]))
  have hinter : Set.Icc (0 : ℝ) t₀ ∩ Set.Ico (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) t₀ :=
    Set.inter_subset_left
  have hdom2 : ∫⁻ t in Set.Icc (0 : ℝ) t₀ ∩ Set.Ico (0 : ℝ) 1, ENNReal.ofReal (1 - t)⁻¹ ≤
      ∫⁻ _ : ℝ in Set.Icc (0 : ℝ) t₀, ENNReal.ofReal (1 - t₀)⁻¹ :=
    hdom.trans (lintegral_mono_set hinter)
  refine hdom2.trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top

/-- Countable union of sets of finite logarithmic measure with summable bounds has finite
logarithmic measure. -/
theorem hasFiniteLogMeasure_iUnion {ι : Type*} [Countable ι] {E : ι → Set ℝ}
    (hE_meas : ∀ i, MeasurableSet (E i)) (hE_sub : ∀ i, E i ⊆ Set.Ico (0 : ℝ) 1)
    {b : ι → ℝ≥0∞} (hb : ∀ i, diskLogMeasure (E i) ≤ b i) (hbsum : (∑' i, b i) < ⊤) :
    HasFiniteLogMeasure (⋃ i, E i) := by
  refine ⟨MeasurableSet.iUnion hE_meas, Set.iUnion_subset hE_sub, ?_⟩
  exact (measure_iUnion_le E).trans_lt ((tsum_le_tsum hb).trans_lt hbsum)

/-- Monotonicity of `diskLogMeasure` under inclusion, preserving `HasFiniteLogMeasure`. -/
theorem HasFiniteLogMeasure.mono {E F : Set ℝ} (hF : HasFiniteLogMeasure F)
    (hEm : MeasurableSet E) (hsub : E ⊆ F) : HasFiniteLogMeasure E :=
  ⟨hEm, hsub.trans hF.2.1, (measure_mono hsub).trans_lt hF.2.2⟩

/-- Evaluation of `diskLogMeasure (Set.Ico a b)` for `0 ≤ a ≤ b < 1`:
`diskLogMeasure (Set.Ico a b) = ENNReal.ofReal (Real.log ((1 - a) / (1 - b)))`. -/
theorem diskLogMeasure_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    diskLogMeasure (Set.Ico a b) = ENNReal.ofReal (Real.log ((1 - a) / (1 - b))) := by
  have hinter : Set.Ico a b ∩ Set.Ico (0 : ℝ) 1 = Set.Ico a b := by
    ext t
    simp only [mem_inter_iff, mem_Ico, and_iff_left_iff_imp]
    intro ht
    exact ⟨ha.trans ht.1, ht.2.trans hb⟩
  rw [diskLogMeasure_apply measurableSet_Ico, hinter]
  have hcongr : ∫⁻ t in Set.Ico a b, ENNReal.ofReal (1 - t)⁻¹ =
      ∫⁻ t in Set.Icc a b, ENNReal.ofReal (1 - t)⁻¹ :=
    MeasureTheory.setLIntegral_congr Ico_ae_eq_Icc
  rw [hcongr]
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t)⁻¹) (Set.Icc a b) :=
    continuousOn_const.sub continuousOn_id |>.inv₀ fun t ht ↦
      (sub_pos.mpr (ht.2.trans_lt hb)).ne'
  have hint_pos : ∀ t ∈ Set.Icc a b, 0 ≤ (1 - t)⁻¹ := fun t ht ↦
    inv_nonneg.mpr (sub_pos.mpr (ht.2.trans_lt hb)).le
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
    (ae_restrict_of_forall_mem measurableSet_Icc hint_pos)]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) (1 - t)⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht1 : 1 - t ≠ 0 := (sub_pos.mpr (ht.2.trans_lt hb)).ne'
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
      (hasDerivAt_id t).const_sub 1
    have hlog := (hsub.log ht1).neg
    convert hlog using 1
    field_simp [ht1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab)]
  congr 1
  have ha1 : 0 < 1 - a := sub_pos.mpr (hab.trans_lt hb)
  have hb1 : 0 < 1 - b := sub_pos.mpr hb
  rw [Real.log_div ha1.ne' hb1.ne']
  ring

/-- Evaluation of `diskLogMeasure (Set.Icc a b)` for `0 ≤ a ≤ b < 1`. -/
theorem diskLogMeasure_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    diskLogMeasure (Set.Icc a b) = ENNReal.ofReal (Real.log ((1 - a) / (1 - b))) := by
  have hinter₁ : Set.Icc a b ∩ Set.Ico (0 : ℝ) 1 = Set.Icc a b := by
    ext t; simp only [mem_inter_iff, mem_Icc, mem_Ico, and_iff_left_iff_imp]
    intro ht; exact ⟨ha.trans ht.1, ht.2.trans_lt hb⟩
  have hinter₂ : Set.Ico a b ∩ Set.Ico (0 : ℝ) 1 = Set.Ico a b := by
    ext t; simp only [mem_inter_iff, mem_Ico, and_iff_left_iff_imp]
    intro ht; exact ⟨ha.trans ht.1, ht.2.trans hb⟩
  rw [← diskLogMeasure_Ico ha hab hb, diskLogMeasure_apply measurableSet_Icc,
    diskLogMeasure_apply measurableSet_Ico, hinter₁, hinter₂]
  exact MeasureTheory.setLIntegral_congr Ico_ae_eq_Icc.symm

/-- Logarithmic density ratio `ℓ(E ∩ [0, r]) / log (1 / (1 - r))` (`eq:log_measure` discussion). -/
noncomputable def logDensity (E : Set ℝ) (r : ℝ) : ℝ :=
  (diskLogMeasure (E ∩ Set.Icc (0 : ℝ) r)).toReal / Real.log (1 / (1 - r))

/-- Definitional formula for `logDensity`. -/
theorem logDensity_def (E : Set ℝ) (r : ℝ) :
    logDensity E r = (diskLogMeasure (E ∩ Set.Icc (0 : ℝ) r)).toReal / Real.log (1 / (1 - r)) :=
  rfl

/-- Finite logarithmic measure implies logarithmic density zero (`r ↑ 1`). -/
theorem tendsto_logDensity_zero {E : Set ℝ} (hE : HasFiniteLogMeasure E) :
    Tendsto (logDensity E) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hbound : ∀ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 →
      0 ≤ logDensity E r ∧
        logDensity E r ≤ (diskLogMeasure E).toReal / Real.log (1 / (1 - r)) := by
    intro r hr
    have hlog_pos : 0 < Real.log (1 / (1 - r)) := by
      rw [one_div, Real.log_inv]
      exact neg_pos.mpr (Real.log_neg (sub_pos.mpr hr.2) (by linarith [hr.1]))
    have hle_m : diskLogMeasure (E ∩ Set.Icc 0 r) ≤ diskLogMeasure E :=
      measure_mono Set.inter_subset_left
    have hle_real : (diskLogMeasure (E ∩ Set.Icc 0 r)).toReal ≤ (diskLogMeasure E).toReal :=
      ENNReal.toReal_mono hE.2.2.ne hle_m
    exact ⟨div_nonneg ENNReal.toReal_nonneg hlog_pos.le,
      div_le_div_of_nonneg_right hle_real hlog_pos.le⟩
  have hlim_log : Tendsto (fun r : ℝ ↦ Real.log (1 / (1 - r))) (𝓝[<] (1 : ℝ)) atTop := by
    have hden : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) - 1)) :=
          (continuous_const.sub continuous_id).tendsto 1
        simpa using hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact sub_pos.mpr hr
    have hinv : Tendsto (fun r : ℝ ↦ (1 - r)⁻¹) (𝓝[<] (1 : ℝ)) atTop :=
      tendsto_inv_nhdsGT_zero.comp hden
    have hinv' : Tendsto (fun r : ℝ ↦ 1 / (1 - r)) (𝓝[<] (1 : ℝ)) atTop := by
      simpa only [one_div] using hinv
    exact Real.tendsto_log_atTop.comp hinv'
  have hlim_rhs : Tendsto (fun r : ℝ ↦ (diskLogMeasure E).toReal / Real.log (1 / (1 - r)))
      (𝓝[<] (1 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlim_log
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact (hbound r hr).1
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact (hbound r hr).2

/-- Counterexample set `E = ⋃_{n ≥ 1} [1 - e^{-n^2}, 1 - e^{-(n^2 + 1)}]` having logarithmic
density zero while having infinite logarithmic measure (Section 1, L80). -/
noncomputable def counterexampleLogDensitySet : Set ℝ :=
  ⋃ n : ℕ, Set.Icc (1 - Real.exp (-((n + 1 : ℝ) ^ 2)))
    (1 - Real.exp (-(((n + 1 : ℝ) ^ 2) + 1)))

/-- Measurability and containment of `counterexampleLogDensitySet` inside `[0, 1)`. -/
theorem counterexampleLogDensitySet_measurable_and_subset :
    MeasurableSet counterexampleLogDensitySet ∧
      counterexampleLogDensitySet ⊆ Set.Ico (0 : ℝ) 1 := by
  refine ⟨MeasurableSet.iUnion fun _ ↦ measurableSet_Icc, Set.iUnion_subset fun n t ht ↦ ?_⟩
  have hexp_le : Real.exp (-((n + 1 : ℝ) ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [sq_nonneg (n + 1 : ℝ)]
  exact ⟨by linarith [ht.1], by linarith [ht.2, Real.exp_pos (-(((n + 1 : ℝ) ^ 2) + 1))]⟩

/-- Each block `[1 - e^{-n^2}, 1 - e^{-(n^2 + 1)}]` has logarithmic measure `1`, so
`counterexampleLogDensitySet` has infinite logarithmic measure. -/
theorem counterexampleLogDensitySet_infinite_logMeasure :
    diskLogMeasure counterexampleLogDensitySet = ⊤ := by
  let I : ℕ → Set ℝ := fun n ↦
    Set.Icc (1 - Real.exp (-((n + 1 : ℝ) ^ 2))) (1 - Real.exp (-(((n + 1 : ℝ) ^ 2) + 1)))
  have hdisj : Pairwise (fun m n ↦ Disjoint (I m) (I n)) := by
    intro m n hmn
    wlog hlt : m < n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    refine Set.disjoint_left.mpr fun t htm htn ↦ ?_
    have hsq : ((m + 1 : ℝ) ^ 2 + 1) < (n + 1 : ℝ) ^ 2 := by
      have hm1 : (m : ℝ) + 1 + 1 ≤ (n : ℝ) + 1 := by
        exact_mod_cast (by omega : (m + 1) + 1 ≤ n + 1)
      have hm0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      nlinarith
    have hnot_le : ¬ ((n + 1 : ℝ) ^ 2 ≤ ((m + 1 : ℝ) ^ 2 + 1)) := by linarith
    have hexp :
        Real.exp (-((n + 1 : ℝ) ^ 2)) < Real.exp (-(((m + 1 : ℝ) ^ 2) + 1)) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith [htm.2, htn.1]
  have hmeas_sum : diskLogMeasure (⋃ n, I n) = ∑' n : ℕ, diskLogMeasure (I n) :=
    measure_iUnion hdisj (fun _ ↦ measurableSet_Icc)
  have hblock : ∀ n : ℕ, diskLogMeasure (I n) = 1 := fun n ↦ by
    have ha : 0 ≤ 1 - Real.exp (-((n + 1 : ℝ) ^ 2)) := by
      linarith [Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (n + 1 : ℝ)] :
        -((n + 1 : ℝ) ^ 2) ≤ 0)]
    have hab : 1 - Real.exp (-((n + 1 : ℝ) ^ 2)) ≤ 1 - Real.exp (-(((n + 1 : ℝ) ^ 2) + 1)) := by
      linarith [Real.exp_le_exp.mpr
        (show -(((n + 1 : ℝ) ^ 2) + 1) ≤ -((n + 1 : ℝ) ^ 2) by linarith)]
    have hb : 1 - Real.exp (-(((n + 1 : ℝ) ^ 2) + 1)) < 1 := by
      linarith [Real.exp_pos (-(((n + 1 : ℝ) ^ 2) + 1))]
    rw [diskLogMeasure_Icc ha hab hb]
    have hdiv : (1 - (1 - Real.exp (-((n + 1 : ℝ) ^ 2)))) /
        (1 - (1 - Real.exp (-(((n + 1 : ℝ) ^ 2) + 1)))) = Real.exp 1 := by
      have hpos : 0 < Real.exp (-(((n + 1 : ℝ) ^ 2) + 1)) := Real.exp_pos _
      rw [sub_sub_cancel, sub_sub_cancel, div_eq_iff hpos.ne', ← Real.exp_add]
      ring_nf
    rw [hdiv, Real.log_exp, ENNReal.ofReal_one]
  change diskLogMeasure (⋃ n, I n) = ⊤
  rw [hmeas_sum]
  simp only [hblock]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- Yet `counterexampleLogDensitySet` has logarithmic density `0` as `r ↑ 1`. -/
theorem tendsto_logDensity_counterexample :
    Tendsto (logDensity counterexampleLogDensitySet) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  let I : ℕ → Set ℝ := fun n ↦
    Set.Icc (1 - Real.exp (-((n + 1 : ℝ) ^ 2))) (1 - Real.exp (-(((n + 1 : ℝ) ^ 2) + 1)))
  have hbound : ∀ {r : ℝ}, 1 - Real.exp (-1) < r → r < 1 →
      0 ≤ logDensity counterexampleLogDensitySet r ∧
        logDensity counterexampleLogDensitySet r ≤
          (Real.sqrt (Real.log (1 / (1 - r))) + 1) / Real.log (1 / (1 - r)) := by
    intro r hr0 hr1
    set S : ℝ := Real.log (1 / (1 - r))
    have h1mr : 0 < 1 - r := sub_pos.mpr hr1
    have hS_ge1 : 1 ≤ S := by
      have hle : 1 - r ≤ Real.exp (-1) := by linarith
      have hge : Real.exp 1 ≤ 1 / (1 - r) := by
        rw [le_div_iff₀ h1mr]
        calc Real.exp 1 * (1 - r) ≤ Real.exp 1 * Real.exp (-1) := by gcongr
          _ = 1 := by rw [← Real.exp_add]; simp
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (1 / (1 - r)) := Real.log_le_log (Real.exp_pos 1) hge
    have hS_pos : 0 < S := zero_lt_one.trans_le hS_ge1
    have hlog_nonneg : 0 ≤ logDensity counterexampleLogDensitySet r :=
      div_nonneg ENNReal.toReal_nonneg hS_pos.le
    refine ⟨hlog_nonneg, ?_⟩
    rw [logDensity_def]
    refine div_le_div_of_nonneg_right ?_ hS_pos.le
    set N : ℕ := Nat.floor (Real.sqrt S)
    have hsub : counterexampleLogDensitySet ∩ Set.Icc 0 r ⊆ ⋃ n ∈ Finset.range N, I n := by
      rintro t ⟨htE, _, htr⟩
      rcases mem_iUnion.mp htE with ⟨n, htn⟩
      refine mem_biUnion (Finset.mem_range.mpr ?_) htn
      by_contra! hge
      have hn1 : Real.sqrt S < (n + 1 : ℝ) := by
        have hlt := Nat.lt_of_floor_lt (by omega : N < n + 1)
        exact_mod_cast hlt
      have hsq : S < (n + 1 : ℝ) ^ 2 := by
        have h0 : 0 ≤ Real.sqrt S := Real.sqrt_nonneg S
        calc S = (Real.sqrt S) ^ 2 := (Real.sq_sqrt hS_pos.le).symm
          _ < (n + 1 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hn1
      have hexp_lt : Real.exp (-((n + 1 : ℝ) ^ 2)) < 1 - r := by
        have h1 : Real.exp (-S) = 1 - r := by
          rw [show -S = Real.log (1 - r) by simp [S, one_div, Real.log_inv]]
          exact Real.exp_log h1mr
        rw [← h1]
        exact Real.exp_lt_exp.mpr (by linarith)
      linarith [htn.1]
    have hmeas_le : diskLogMeasure (counterexampleLogDensitySet ∩ Set.Icc 0 r) ≤ N := by
      calc diskLogMeasure (counterexampleLogDensitySet ∩ Set.Icc 0 r)
          ≤ diskLogMeasure (⋃ n ∈ Finset.range N, I n) := measure_mono hsub
        _ ≤ ∑ n ∈ Finset.range N, diskLogMeasure (I n) := measure_biUnion_finset_le _ _
        _ = ∑ _n ∈ Finset.range N, (1 : ℝ≥0∞) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            have ha : 0 ≤ 1 - Real.exp (-((n + 1 : ℝ) ^ 2)) := by
              linarith [Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (n + 1 : ℝ)] :
                -((n + 1 : ℝ) ^ 2) ≤ 0)]
            have hab : 1 - Real.exp (-((n + 1 : ℝ) ^ 2)) ≤
                1 - Real.exp (-(((n + 1 : ℝ) ^ 2) + 1)) := by
              linarith [Real.exp_le_exp.mpr
                (show -(((n + 1 : ℝ) ^ 2) + 1) ≤ -((n + 1 : ℝ) ^ 2) by linarith)]
            have hb : 1 - Real.exp (-(((n + 1 : ℝ) ^ 2) + 1)) < 1 := by
              linarith [Real.exp_pos (-(((n + 1 : ℝ) ^ 2) + 1))]
            rw [diskLogMeasure_Icc ha hab hb]
            have hdiv : (1 - (1 - Real.exp (-((n + 1 : ℝ) ^ 2)))) /
                (1 - (1 - Real.exp (-(((n + 1 : ℝ) ^ 2) + 1)))) = Real.exp 1 := by
              have hpos : 0 < Real.exp (-(((n + 1 : ℝ) ^ 2) + 1)) := Real.exp_pos _
              rw [sub_sub_cancel, sub_sub_cancel, div_eq_iff hpos.ne', ← Real.exp_add]
              ring_nf
            rw [hdiv, Real.log_exp, ENNReal.ofReal_one]
        _ = N := by simp
    have htoReal_le : (diskLogMeasure (counterexampleLogDensitySet ∩ Set.Icc 0 r)).toReal ≤ N := by
      have hne : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
      have := ENNReal.toReal_mono hne hmeas_le
      simpa using this
    exact htoReal_le.trans (by linarith [Nat.floor_le (Real.sqrt_nonneg S)])
  have hlim_S : Tendsto (fun r : ℝ ↦ Real.log (1 / (1 - r))) (𝓝[<] (1 : ℝ)) atTop := by
    have hden : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) - 1)) :=
          (continuous_const.sub continuous_id).tendsto 1
        simpa using hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr; exact sub_pos.mpr hr
    have hinv : Tendsto (fun r : ℝ ↦ (1 - r)⁻¹) (𝓝[<] (1 : ℝ)) atTop :=
      tendsto_inv_nhdsGT_zero.comp hden
    have hinv' : Tendsto (fun r : ℝ ↦ 1 / (1 - r)) (𝓝[<] (1 : ℝ)) atTop := by
      simpa only [one_div] using hinv
    exact Real.tendsto_log_atTop.comp hinv'
  have hlim_top : Tendsto (fun S : ℝ ↦ (Real.sqrt S + 1) / S) atTop (𝓝 0) := by
    have h1 : Tendsto (fun S : ℝ ↦ Real.sqrt S / S) atTop (𝓝 0) := by
      have hinv : Tendsto (fun S : ℝ ↦ (Real.sqrt S)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
      have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS.le
      have hne : Real.sqrt S ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
      calc (Real.sqrt S)⁻¹ = (Real.sqrt S) / (Real.sqrt S * Real.sqrt S) := by field_simp [hne]
        _ = Real.sqrt S / S := by rw [hsq]
    have h2 : Tendsto (fun S : ℝ ↦ (1 : ℝ) / S) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [add_div] using h1.add h2
  have hlim_rhs : Tendsto (fun r : ℝ ↦ (Real.sqrt (Real.log (1 / (1 - r))) + 1) /
      Real.log (1 / (1 - r))) (𝓝[<] (1 : ℝ)) (𝓝 0) := hlim_top.comp hlim_S
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT (show 1 - Real.exp (-1) < 1 by linarith [Real.exp_pos (-1)])]
      with r hr
    exact (hbound hr.1 hr.2).1
  · filter_upwards [Ioo_mem_nhdsLT (show 1 - Real.exp (-1) < 1 by linarith [Real.exp_pos (-1)])]
      with r hr
    exact (hbound hr.1 hr.2).2

/-! ### 2. Iterated logarithms and admissible auxiliary functions -/

/-- The `j`-fold iterated logarithm `log_j y` (reusing `Real.iteratedLog`). -/
noncomputable abbrev iteratedLog (j : ℕ) (y : ℝ) : ℝ :=
  Real.iteratedLog j y

/-- Product `∏_{j=2}^{n-1} log_j y` appearing in the disk Wiman-Valiron theorem
(`eq:disk_iterated`, empty product = `1` for `n = 2`). -/
noncomputable def iteratedLogFactorProd (n : ℕ) (y : ℝ) : ℝ :=
  ∏ j ∈ Finset.Icc 2 (n - 1), Real.iteratedLog j y

/-- Definitional formula for `iteratedLogFactorProd`. -/
theorem iteratedLogFactorProd_def (n : ℕ) (y : ℝ) :
    iteratedLogFactorProd n y = ∏ j ∈ Finset.Icc 2 (n - 1), Real.iteratedLog j y := rfl

/-- For `n = 2`, the product `∏_{j=2}^1 log_j y` is empty and equals `1`. -/
@[simp, grind =]
theorem iteratedLogFactorProd_two (y : ℝ) : iteratedLogFactorProd 2 y = 1 := by
  simp [iteratedLogFactorProd_def]

/-- Iterated-logarithm auxiliary function `L(y) = (∏_{j=1}^{n-2} log_j y) (log_{n-1} y)^{1+δ}`
for `n ≥ 2` and `δ > 0` (`eq:auxiliary_logarithms`). -/
noncomputable def iteratedLogAux (n : ℕ) (δ y : ℝ) : ℝ :=
  (∏ j ∈ Finset.Icc 1 (n - 2), Real.iteratedLog j y) * (Real.iteratedLog (n - 1) y) ^ (1 + δ)

/-- Definitional formula for `iteratedLogAux`. -/
theorem iteratedLogAux_def (n : ℕ) (δ y : ℝ) :
    iteratedLogAux n δ y =
      (∏ j ∈ Finset.Icc 1 (n - 2), Real.iteratedLog j y) *
        (Real.iteratedLog (n - 1) y) ^ (1 + δ) := rfl

/-- Relating `(log A)^{1/2} * iteratedLogAux n δ (log A)` to the displayed iterated-logarithm
product in `eq:disk_iterated`. -/
theorem sqrt_log_mul_iteratedLogAux_eq {n : ℕ} (hn : 2 ≤ n) (δ : ℝ) (A : ℝ) :
    Real.sqrt (Real.log A) * iteratedLogAux n δ (Real.log A) =
      (Real.log A) ^ ((1 : ℝ) / 2) * iteratedLogFactorProd n A *
        (Real.iteratedLog n A) ^ (1 + δ) := by
  have hshift : ∀ k : ℕ, Real.iteratedLog k (Real.log A) = Real.iteratedLog (k + 1) A := fun k ↦ by
    rw [← Real.iteratedLog_one A, ← Real.iteratedLog_add]
  have hprod : ∏ j ∈ Finset.Icc 1 (n - 2), Real.iteratedLog j (Real.log A) =
      iteratedLogFactorProd n A := by
    rw [iteratedLogFactorProd_def]
    refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    · intro j₁ _ j₂ _ h; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _; exact hshift j
  have hlast : Real.iteratedLog (n - 1) (Real.log A) = Real.iteratedLog n A := by
    have := hshift (n - 1)
    rwa [show n - 1 + 1 = n by omega] at this
  rw [iteratedLogAux_def, hprod, hlast, Real.sqrt_eq_rpow]
  ring

/-- An admissible auxiliary function diverges to `+∞` as `y → +∞` (`def:admissible` remark). -/
theorem IsAdmissibleAux.tendsto_atTop {L : ℝ → ℝ} {y₀ K : ℝ} (hL : IsAdmissibleAux L y₀ K) :
    Tendsto L atTop atTop := by
  have hmono : MonotoneOn L (Set.Ici y₀) := hL.monotoneOn_L
  rw [Filter.tendsto_atTop_atTop]
  intro M
  by_contra! hnot
  set B : ℝ := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hy0_pos : 0 < y₀ := zero_lt_one.trans hL.one_lt_y₀
  have hbd : ∀ y ≥ y₀, L y ≤ B := fun y hy ↦ by
    obtain ⟨y', hy', hLy'⟩ := hnot (max y y₀)
    have hy0' : y₀ ≤ y' := (le_max_right y y₀).trans hy'
    have hyy' : y ≤ y' := (le_max_left y y₀).trans hy'
    exact (hmono hy hy0' hyy').trans (hLy'.le.trans (le_max_left M 1))
  have hint_lower : IntegrableOn (fun y : ℝ ↦ B⁻¹ * y⁻¹) (Set.Ioi y₀) := by
    refine hL.integrableOn_inv.mono' ?_ ?_
    · refine (continuousOn_const.mul (continuousOn_inv₀.mono fun y hy ↦ ?_)).aestronglyMeasurable
        measurableSet_Ioi
      exact (hy0_pos.trans hy).ne'
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_
      have hy_pos : 0 < y := hy0_pos.trans hy
      have hLy_pos : 0 < L y := lt_of_lt_of_le zero_lt_one (hL.one_le_L hy.le)
      have h1 : B⁻¹ * y⁻¹ ≤ (y * L y)⁻¹ := by
        rw [mul_inv, mul_comm y⁻¹]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hLy_pos (hbd y hy.le))
          (inv_nonneg.mpr hy_pos.le)
      have h2 : 0 ≤ B⁻¹ * y⁻¹ := mul_nonneg (inv_nonneg.mpr hB_pos.le) (inv_nonneg.mpr hy_pos.le)
      have h3 : 0 ≤ (y * L y)⁻¹ := inv_nonneg.mpr (mul_pos hy_pos hLy_pos).le
      simpa [Real.norm_of_nonneg h2, Real.norm_of_nonneg h3] using h1
  have hint_inv : IntegrableOn (fun y : ℝ ↦ y⁻¹) (Set.Ioi y₀) := by
    have hsm : IntegrableOn (fun y : ℝ ↦ B * (B⁻¹ * y⁻¹)) (Set.Ioi y₀) := hint_lower.const_mul B
    refine hsm.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ hB_pos.ne', one_mul]
  have hnot_inv : ¬ IntegrableOn (fun y : ℝ ↦ y⁻¹) (Set.Ioi y₀) := by
    intro h
    have h2 : IntegrableOn (fun y : ℝ ↦ y ^ (-1 : ℝ)) (Set.Ioi y₀) :=
      h.congr_fun (fun y _ ↦ (Real.rpow_neg_one y).symm) measurableSet_Ioi
    exact ((integrableOn_Ioi_rpow_iff (s := (-1 : ℝ)) hy0_pos).mp h2).ne rfl
  exact hnot_inv hint_inv

/-! ### 3. General-radius rescaling reduction (Section 5.2) -/

/-- Rescaling `g(z) = f(R * z)` mapping the unit disk to `Metric.ball 0 R` (`0 < R < ∞`,
Section 5.2). -/
def diskDilateRadius (f : ℂ → ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  f ((R : ℂ) * z)

/-- Definitional formula for `diskDilateRadius`. -/
theorem diskDilateRadius_def (f : ℂ → ℂ) (R : ℝ) :
    diskDilateRadius f R = fun z ↦ f ((R : ℂ) * z) := rfl

/-- Evaluation formula for `diskDilateRadius`. -/
@[simp, grind =]
theorem diskDilateRadius_apply (f : ℂ → ℂ) (R : ℝ) (z : ℂ) :
    diskDilateRadius f R z = f ((R : ℂ) * z) := rfl

/-- Holomorphicity transfer: if `f` is holomorphic on `Metric.ball 0 R` (`0 < R`), then
`diskDilateRadius f R` is holomorphic on `Metric.ball 0 1`. -/
theorem differentiableOn_diskDilateRadius {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) :
    DifferentiableOn ℂ (diskDilateRadius f R) (Metric.ball (0 : ℂ) 1) := by
  have hmul : DifferentiableOn ℂ (fun z : ℂ ↦ (R : ℂ) * z) (Metric.ball (0 : ℂ) 1) :=
    (differentiable_const (R : ℂ) |>.mul differentiable_id).differentiableOn
  refine hf.comp hmul fun z hz ↦ ?_
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.mp hz)

/-- Unboundedness transfer under rescaling `g(z) = f(R * z)`. -/
theorem not_bddAbove_diskDilateRadius {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hub : ¬ BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) R)) :
    ¬ BddAbove ((fun z ↦ ‖diskDilateRadius f R z‖) '' Metric.ball (0 : ℂ) 1) := by
  intro ⟨M, hM⟩
  apply hub
  refine ⟨M, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have hmem : (w / (R : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le,
      div_lt_one hR]
    exact mem_ball_zero_iff.mp hw
  have hle := hM ⟨w / (R : ℂ), hmem, rfl⟩
  have hR_c : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  simpa [diskDilateRadius_apply, mul_div_cancel₀ _ hR_c] using hle

/-- Taylor coefficients of `diskDilateRadius f R` satisfy `a_k(g) = R^k * a_k(f)`. -/
@[simp]
theorem taylorCoeffAtZero_diskDilateRadius {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (k : ℕ) :
    taylorCoeffAtZero (diskDilateRadius f R) k = (R : ℂ) ^ k * taylorCoeffAtZero f k := by
  refine taylorCoeffAtZero_eq_of_hasSum_on_ball (f := diskDilateRadius f R)
    (a := fun m ↦ (R : ℂ) ^ m * taylorCoeffAtZero f m) one_pos (fun z hz ↦ ?_) k
  have hmem : (R : ℂ) * z ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.mp hz)
  refine (hasSum_taylorCoeffAtZero_mul_pow_of_ball hf hmem).congr_fun fun m ↦ ?_
  rw [mul_pow]
  ring

/-- Maximum modulus invariance: `M(g, r) = M(f, R * r)`. -/
theorem diskMaxModulus_diskDilateRadius {f : ℂ → ℂ} {R r : ℝ} (hR : 0 < R) :
    diskMaxModulus (diskDilateRadius f R) r = diskMaxModulus f (R * r) := by
  have hR_c : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have himg : (fun z : ℂ ↦ ‖diskDilateRadius f R z‖) '' Metric.sphere (0 : ℂ) r =
      (fun w : ℂ ↦ ‖f w‖) '' Metric.sphere (0 : ℂ) (R * r) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(R : ℂ) * z, ?_, rfl⟩
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
        mem_sphere_zero_iff_norm.mp hz]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w / (R : ℂ), ?_, by simp [mul_div_cancel₀ _ hR_c]⟩
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le,
        mem_sphere_zero_iff_norm.mp hw, mul_div_cancel_left₀ _ hR.ne']
  rw [diskMaxModulus_def, diskMaxModulus_def, Complex.circleMaxNorm_def,
    Complex.circleMaxNorm_def, himg]

/-- Maximum term invariance: `μ(g, r) = μ(f, R * r)`. -/
theorem maxTerm_diskDilateRadius {f : ℂ → ℂ} {R r : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) :
    maxTerm (diskDilateRadius f R) r = maxTerm f (R * r) := by
  simp only [maxTerm_def, taylorCoeffAtZero_diskDilateRadius hR hf, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hR.le]
  congr 1 with k
  rw [mul_pow]
  ring

/-- Normalized growth coefficient on `B(0, R)`: `A_R(f, t) = μ(f, t) / (1 - t / R)` (`t < R`). -/
noncomputable def normGrowthCoeffRadius (f : ℂ → ℂ) (R t : ℝ) : ℝ :=
  maxTerm f t / (1 - t / R)

/-- Equality `normGrowthCoeff (diskDilateRadius f R) r = normGrowthCoeffRadius f R (R * r)`. -/
theorem normGrowthCoeff_diskDilateRadius {f : ℂ → ℂ} {R r : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) :
    normGrowthCoeff (diskDilateRadius f R) r = normGrowthCoeffRadius f R (R * r) := by
  rw [normGrowthCoeff_def, maxTerm_diskDilateRadius hR hf, normGrowthCoeffRadius,
    mul_div_cancel_left₀ _ hR.ne']

/-- Weighted logarithmic measure on `[0, R)` with density `(R - t)⁻¹` (Section 5.2). -/
noncomputable def diskLogMeasureRadius (R : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ico (0 : ℝ) R)).withDensity (fun t ↦ ENNReal.ofReal (R - t)⁻¹)

/-- Measure preservation under `t = R * r`:
`diskLogMeasureRadius R ((fun r ↦ R * r) '' E) = diskLogMeasure E` for measurable `E ⊆ [0, 1)`. -/
theorem diskLogMeasureRadius_image_mul {R : ℝ} (hR : 0 < R) {E : Set ℝ}
    (hE : MeasurableSet E) (hsub : E ⊆ Set.Ico (0 : ℝ) 1) :
    diskLogMeasureRadius R ((fun r : ℝ ↦ R * r) '' E) = diskLogMeasure E := by
  have himg_meas : MeasurableSet ((fun r : ℝ ↦ R * r) '' E) :=
    (Homeomorph.mulLeft₀ R hR.ne').measurableEmbedding.measurableSet_image.mpr hE
  have hinter₁ : ((fun r : ℝ ↦ R * r) '' E) ∩ Set.Ico (0 : ℝ) R = (fun r : ℝ ↦ R * r) '' E := by
    refine Set.inter_eq_left.mpr ?_
    rintro _ ⟨r, hr, rfl⟩
    have hr01 := hsub hr
    exact ⟨mul_nonneg hR.le hr01.1, mul_lt_of_lt_one_right hR hr01.2⟩
  have hinter₂ : E ∩ Set.Ico (0 : ℝ) 1 = E := Set.inter_eq_left.mpr hsub
  rw [diskLogMeasureRadius, withDensity_apply _ himg_meas, Measure.restrict_restrict himg_meas,
    hinter₁, diskLogMeasure_apply hE, hinter₂]
  have hderiv : ∀ r ∈ E, HasDerivAt (fun x : ℝ ↦ R * x) R r := fun r _ ↦ by
    simpa using (hasDerivAt_id r).const_mul R
  have hmono : MonotoneOn (fun x : ℝ ↦ R * x) E := fun _ _ _ _ hxy ↦
    mul_le_mul_of_nonneg_left hxy hR.le
  rw [MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hE
    (fun r hr ↦ (hderiv r hr).hasDerivWithinAt) hmono]
  refine setLIntegral_congr_fun hE fun r hr ↦ ?_
  have hr1 : 0 < 1 - r := sub_pos.mpr (hsub hr).2
  have hR_sub : R - R * r = R * (1 - r) := by ring
  rw [hR_sub, mul_inv, ← ENNReal.ofReal_mul hR.le]
  congr 1
  field_simp [hR.ne', hr1.ne']

end Papers.arxiv_2609_28814
