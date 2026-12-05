module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximiliano Vazquez, "Default-Distance
   Entropy and Metric Dimension in Finite Geometries", arXiv:2608.27788,
   https://arxiv.org/abs/2608.27788. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.ClassDimension
public import PaperLib.Combinatorics.AssociationScheme.Defs
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import PaperLib.InformationTheory.Entropy.Conditional
import Mathlib.Basic.Real.Basic

/-!
# Entropy of Distance and Relation Codes

This module formalizes the information-theoretic framework for distance and relation codes from
Maximiliano Vazquez, *Default-Distance Entropy and Metric Dimension in Finite Geometries*
(`arXiv:2608.27788`), under standard Lean axioms:

1. **Base-2 Shannon entropy, binary entropy, and uniform probability measures**:
   `shannonEntropyBaseTwo`, `binEntropyBaseTwo`, and `uniformMeasure`, together with pushforward
   invariance under injective and bijective post-composition, the uniform cardinality bound
   `shannonEntropyBaseTwo_le_logb_card`, monotonicity of `binEntropyBaseTwo` on `[0, 1 / 2]`, and
   the explicit upper bound `binEntropyBaseTwo_le_mul_logb_inv_add`.
2. **Localized entropy subadditivity for injective distance and relation codes**:
   `shannonEntropyBaseTwo_le_sum_of_injective_code`, `localized_dist_code_entropy_le`,
   `localized_rel_code_entropy_le`, and `fiber_uniform_rel_code_entropy_le`.
3. **Vertex-transitive distance-entropy lower bound for metric dimension**:
   `vt_entropy_metricDim_ge_of_law` and `vt_entropy_metricDim_ge`.
4. **Class dimension of symmetric association schemes and distance schemes**:
   `isClassResolving_iff_injective_relIndex`, `classDim_distanceScheme_eq_metricDim`, and
   `classDim_fin_distanceScheme_eq_metricDim`.
5. **Default-value Fano entropy estimate**:
   `default_value_entropy_le`, `default_value_entropy_le_explicit`,
   `default_value_entropy_le_bigO`, and bounded natural-number specializations, together with
   finite non-vacuity witnesses.

## Source correspondence

* `default_distance.tex`:
  * Distance-code subadditivity: `shannonEntropyBaseTwo_le_sum_of_injective_code`,
    `localized_dist_code_entropy_le`.
  * : `vt_entropy_metricDim_ge_of_law`, `vt_entropy_metricDim_ge`.
  * : `isClassResolving_iff_injective_relIndex`,
    `classDim_distanceScheme_eq_metricDim`, `classDim_fin_distanceScheme_eq_metricDim`.
  * Localized relation-code subadditivity: `localized_rel_code_entropy_le`,
    `fiber_uniform_rel_code_entropy_le`.
  * : `default_value_entropy_le`, `default_value_entropy_le_explicit`,
    `default_value_entropy_le_bigO`, `default_value_entropy_le_nat_le`,
    `default_value_entropy_le_explicit_nat_le`.
-/

public section

namespace Papers.arxiv_2608_27788

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-! ### Base-2 discrete Shannon entropy -/

section BaseTwoEntropy

/-- Base-2 discrete Shannon entropy `H(X) = H_e(X) / ln 2` of a random variable `X : Ω → Y`
under a measure `P` on `Ω`. -/
noncomputable def shannonEntropyBaseTwo {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (X : Ω → Y) (P : Measure Ω) : ℝ :=
  (InformationTheory.shannonEntropyRV X P).toReal / Real.log 2

/-- Definitional expansion of `shannonEntropyBaseTwo`. -/
theorem shannonEntropyBaseTwo_def {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (X : Ω → Y) (P : Measure Ω) :
    shannonEntropyBaseTwo X P =
      (InformationTheory.shannonEntropyRV X P).toReal / Real.log 2 := by rfl

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h; rw [not_nonempty_iff] at h
  exact IsProbabilityMeasure.ne_zero P (by ext s; simp [Set.eq_empty_of_isEmpty s])

private lemma isProbabilityMeasure_map_any {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (X : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (P.map X) := by
  by_cases hX : AEMeasurable X P
  · exact (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  · have hneΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    have : Nonempty Y := ⟨X hneΩ.some⟩
    rw [Measure.map_of_not_aemeasurable_of_ne_zero hX (IsProbabilityMeasure.ne_zero P)]
    infer_instance

/-- For a finite codomain `Y` and probability measure `P`, `shannonEntropyBaseTwo X P` equals
`InformationTheory.shannonEntropyRVReal X P / Real.log 2`. -/
theorem shannonEntropyBaseTwo_eq_shannonEntropyRVReal_div_log_two {Ω Y : Type*}
    [MeasurableSpace Ω] [Fintype Y] [MeasurableSpace Y] (X : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    shannonEntropyBaseTwo X P = InformationTheory.shannonEntropyRVReal X P / Real.log 2 := by
  have : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_any X P
  rw [shannonEntropyBaseTwo_def, InformationTheory.shannonEntropyRV_def,
    InformationTheory.shannonEntropyRVReal_def,
    InformationTheory.shannonEntropy_eq_ofReal_shannonEntropyReal (P.map X),
    ENNReal.toReal_ofReal (InformationTheory.shannonEntropyReal_nonneg (P.map X))]

/-- Base-2 discrete Shannon entropy is always nonnegative. -/
theorem shannonEntropyBaseTwo_nonneg {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (X : Ω → Y) (P : Measure Ω) : 0 ≤ shannonEntropyBaseTwo X P := by
  rw [shannonEntropyBaseTwo_def]
  exact div_nonneg ENNReal.toReal_nonneg (Real.log_pos one_lt_two).le

/-- Base-2 discrete Shannon entropy of a constant random variable under a probability measure
vanishes. -/
@[simp] theorem shannonEntropyBaseTwo_const {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (c : Y) (P : Measure Ω) [IsProbabilityMeasure P] :
    shannonEntropyBaseTwo (fun _ : Ω ↦ c) P = 0 := by
  rw [shannonEntropyBaseTwo_def, InformationTheory.shannonEntropyRV_const,
    ENNReal.toReal_zero, zero_div]

/-- Random variables with identical pushforward laws have equal base-2 Shannon entropy. -/
theorem shannonEntropyBaseTwo_congr_map {Ω₁ Ω₂ Y : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace Y] {X₁ : Ω₁ → Y} {X₂ : Ω₂ → Y}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} (hmap : P₁.map X₁ = P₂.map X₂) :
    shannonEntropyBaseTwo X₁ P₁ = shannonEntropyBaseTwo X₂ P₂ := by
  rw [shannonEntropyBaseTwo_def, shannonEntropyBaseTwo_def,
    InformationTheory.shannonEntropyRV_def, InformationTheory.shannonEntropyRV_def, hmap]

private lemma shannonEntropy_map_of_injective {Y Z : Type*} [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (μ : Measure Y) {f : Y → Z} (hf : Function.Injective f) :
    InformationTheory.shannonEntropy (μ.map f) = InformationTheory.shannonEntropy μ := by
  have hfm : Measurable f := Measurable.of_discrete
  rw [InformationTheory.shannonEntropy_def, InformationTheory.shannonEntropy_def]; symm
  refine (tsum_congr fun y ↦ ?_).trans (hf.tsum_eq fun z hz ↦ ?_)
  · have hpre : f ⁻¹' ({f y} : Set Z) = {y} := by ext y'; simp [hf.eq_iff]
    rw [Measure.real, Measure.real, Measure.map_apply hfm (measurableSet_singleton (f y)), hpre]
  · by_contra hnr; apply hz
    have hpre : f ⁻¹' ({z} : Set Z) = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hy ↦ hnr ⟨y, hy⟩
    simp [Measure.real, Measure.map_apply hfm (measurableSet_singleton z), hpre]

/-- Injective post-composition from a discrete measurable space into a measurable singleton space
preserves base-2 discrete Shannon entropy. -/
theorem shannonEntropyBaseTwo_comp_inj {Ω Y Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {X : Ω → Y} {P : Measure Ω} {f : Y → Z}
    (hf : Function.Injective f) (hX : Measurable X) :
    shannonEntropyBaseTwo (fun ω ↦ f (X ω)) P = shannonEntropyBaseTwo X P := by
  have hfm : Measurable f := Measurable.of_discrete
  rw [shannonEntropyBaseTwo_def, shannonEntropyBaseTwo_def,
    InformationTheory.shannonEntropyRV_def, InformationTheory.shannonEntropyRV_def,
    show (fun ω ↦ f (X ω)) = f ∘ X from rfl, ← Measure.map_map hfm hX,
    shannonEntropy_map_of_injective (P.map X) hf]

/-- Bijective post-composition along an equivalence from a discrete measurable space into a
measurable singleton space preserves base-2 discrete Shannon entropy. -/
theorem shannonEntropyBaseTwo_comp_equiv {Ω Y Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {X : Ω → Y} {P : Measure Ω} (e : Y ≃ Z) (hX : Measurable X) :
    shannonEntropyBaseTwo (fun ω ↦ e (X ω)) P = shannonEntropyBaseTwo X P :=
  shannonEntropyBaseTwo_comp_inj e.injective hX

/-- Base-2 discrete Shannon entropy of any random variable into a finite measurable singleton
space `Y` under a probability measure `P` is at most `log₂ |Y|`. -/
theorem shannonEntropyBaseTwo_le_logb_card {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (X : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    shannonEntropyBaseTwo X P ≤ Real.logb 2 (Fintype.card Y) := by
  have : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_any X P
  rw [shannonEntropyBaseTwo_eq_shannonEntropyRVReal_div_log_two, Real.logb,
    div_le_div_iff_of_pos_right (Real.log_pos one_lt_two),
    InformationTheory.shannonEntropyRVReal_def]
  exact InformationTheory.shannonEntropyReal_le_log_card (P.map X)

end BaseTwoEntropy

/-! ### Base-2 binary entropy function -/

section BinaryEntropyBaseTwo

/-- Base-2 binary entropy function `H₂(p) = h_e(p) / ln 2 = -p log₂ p - (1 - p) log₂ (1 - p)`. -/
noncomputable def binEntropyBaseTwo (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Definitional expansion of `binEntropyBaseTwo`. -/
theorem binEntropyBaseTwo_def (p : ℝ) :
    binEntropyBaseTwo p = Real.binEntropy p / Real.log 2 := by rfl

/-- Expansion of `binEntropyBaseTwo p` in base-2 logarithms. -/
theorem binEntropyBaseTwo_eq_logb (p : ℝ) :
    binEntropyBaseTwo p = -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p) := by
  rw [binEntropyBaseTwo_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def, Real.logb]; ring

/-- `binEntropyBaseTwo` agrees with `Real.qaryEntropyBase 2`. -/
theorem binEntropyBaseTwo_eq_qaryEntropyBase (p : ℝ) :
    binEntropyBaseTwo p = Real.qaryEntropyBase 2 p := by
  rw [binEntropyBaseTwo_eq_logb, Real.qaryEntropyBase_eq_logb]; norm_num

/-- `binEntropyBaseTwo 0 = 0`. -/
@[simp, grind =] theorem binEntropyBaseTwo_zero : binEntropyBaseTwo 0 = 0 := by
  rw [binEntropyBaseTwo_def, Real.binEntropy_zero, zero_div]

/-- `binEntropyBaseTwo 1 = 0`. -/
@[simp, grind =] theorem binEntropyBaseTwo_one : binEntropyBaseTwo 1 = 0 := by
  rw [binEntropyBaseTwo_def, Real.binEntropy_one, zero_div]

/-- `binEntropyBaseTwo 2⁻¹ = 1`. -/
@[simp, grind =] theorem binEntropyBaseTwo_two_inv : binEntropyBaseTwo 2⁻¹ = 1 := by
  simpa [one_div] using
    (binEntropyBaseTwo_eq_qaryEntropyBase (1 / 2)).trans Real.qaryEntropyBase_two_half

/-- `binEntropyBaseTwo (1 / 2) = 1`. -/
theorem binEntropyBaseTwo_half : binEntropyBaseTwo (1 / 2) = 1 := by
  rw [one_div, binEntropyBaseTwo_two_inv]

/-- `binEntropyBaseTwo p` is nonnegative for `p ∈ [0, 1]`. -/
theorem binEntropyBaseTwo_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ binEntropyBaseTwo p := by
  rw [binEntropyBaseTwo_def]
  exact div_nonneg (Real.binEntropy_nonneg hp₀ hp₁) (Real.log_pos one_lt_two).le

/-- `binEntropyBaseTwo` is strictly increasing on `[0, 1 / 2]`. -/
theorem binEntropyBaseTwo_strictMonoOn_half :
    StrictMonoOn binEntropyBaseTwo (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  rw [binEntropyBaseTwo_eq_qaryEntropyBase, binEntropyBaseTwo_eq_qaryEntropyBase]
  exact Real.qaryEntropyBase_strictMonoOn (q := 2) (by decide)
    (by norm_num; exact hx) (by norm_num; exact hy) hxy

/-- `binEntropyBaseTwo` is monotone nondecreasing on `[0, 1 / 2]`. -/
theorem binEntropyBaseTwo_monoOn_half :
    MonotoneOn binEntropyBaseTwo (Set.Icc 0 (1 / 2)) :=
  binEntropyBaseTwo_strictMonoOn_half.monotoneOn

/-- Explicit small-parameter upper bound `H₂(δ) ≤ δ log₂(1 / δ) + (1 / ln 2) δ` for all
`δ ∈ [0, 1]`. -/
theorem binEntropyBaseTwo_le_mul_logb_inv_add {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    binEntropyBaseTwo δ ≤ δ * Real.logb 2 (1 / δ) + (1 / Real.log 2) * δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases eq_or_lt_of_le hδ₁ with rfl | hlt
  · simp only [binEntropyBaseTwo_one, div_one, Real.logb_one, mul_zero, zero_add, mul_one]
    exact (one_div_pos.mpr hlog2).le
  · have h1mδ : 0 < 1 - δ := sub_pos.mpr hlt
    have hlog_bound : -(1 - δ) * Real.log (1 - δ) ≤ δ := by
      have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1mδ)
      rw [one_div, Real.log_inv] at h
      have hmul := mul_le_mul_of_nonneg_left h h1mδ.le
      have hne : 1 - δ ≠ 0 := h1mδ.ne'
      have hrhs : (1 - δ) * ((1 - δ)⁻¹ - 1) = δ := by field_simp; ring
      linarith
    have hbin : Real.binEntropy δ ≤ δ * Real.log (1 / δ) + δ := by
      simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def,
        one_div, Real.log_inv]
      linarith
    rw [binEntropyBaseTwo_def]
    refine (div_le_div_of_nonneg_right hbin hlog2.le).trans_eq ?_
    simp only [Real.logb]
    ring

end BinaryEntropyBaseTwo

/-! ### Uniform probability measure on a finite nonempty type -/

section UniformMeasure

/-- Canonical uniform probability measure on a finite nonempty measurable space `V`, induced by
`PMF.uniformFintype V`. -/
noncomputable def uniformMeasure (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V] :
    Measure V :=
  (PMF.uniformFintype V).toMeasure

/-- Definitional expansion of `uniformMeasure`. -/
theorem uniformMeasure_def (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V] :
    uniformMeasure V = (PMF.uniformFintype V).toMeasure := by
  rfl

/-- `uniformMeasure V` is a probability measure. -/
instance isProbabilityMeasure_uniformMeasure (V : Type*) [Fintype V] [Nonempty V]
    [MeasurableSpace V] : IsProbabilityMeasure (uniformMeasure V) := by
  rw [uniformMeasure_def]
  infer_instance

/-- Every singleton `{v}` has measure `(|V|)⁻¹` under `uniformMeasure V`. -/
@[simp, grind =]
theorem uniformMeasure_apply_singleton {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (v : V) :
    uniformMeasure V {v} = (Fintype.card V : ℝ≥0∞)⁻¹ := by
  rw [uniformMeasure_def,
    (PMF.uniformFintype V).toMeasure_apply_singleton v (measurableSet_singleton v),
    PMF.uniformFintype_apply]

/-- Real-valued singleton mass under `uniformMeasure V`. -/
@[simp, grind =]
theorem uniformMeasure_real_singleton {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (v : V) :
    (uniformMeasure V).real {v} = (Fintype.card V : ℝ)⁻¹ := by
  rw [Measure.real, uniformMeasure_apply_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- On a discrete measurable space `V`, `(uniformMeasure V).real s` equals the fraction of
elements of `V` belonging to `s`. -/
theorem uniformMeasure_real_set {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (s : Set V) [DecidablePred (· ∈ s)] :
    (uniformMeasure V).real s =
      ((Finset.univ.filter (· ∈ s)).card : ℝ) / (Fintype.card V : ℝ) := by
  rw [Measure.real, uniformMeasure_def,
    (PMF.uniformFintype V).toMeasure_apply MeasurableSet.of_discrete, tsum_fintype]
  have hsum :
      (∑ x : V, s.indicator (PMF.uniformFintype V) x) =
        ((Finset.univ.filter (· ∈ s)).card : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_indicator_eq_sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]

/-- On a discrete measurable space `V`, `(uniformMeasure V).real (t : Set V)` equals
`t.card / Fintype.card V` for any `t : Finset V`. -/
theorem uniformMeasure_real_finset {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (t : Finset V) :
    (uniformMeasure V).real (t : Set V) = (t.card : ℝ) / (Fintype.card V : ℝ) := by
  classical
  rw [uniformMeasure_real_set, show Finset.univ.filter (· ∈ (t : Set V)) = t by ext x; simp]

/-- Base-2 Shannon entropy of the identity random variable under `uniformMeasure V` is
`log₂ |V|`. -/
@[simp, grind =]
theorem shannonEntropyBaseTwo_id_uniformMeasure (V : Type*) [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] :
    shannonEntropyBaseTwo (id : V → V) (uniformMeasure V) = Real.logb 2 (Fintype.card V) := by
  rw [shannonEntropyBaseTwo_eq_shannonEntropyRVReal_div_log_two,
    InformationTheory.shannonEntropyRVReal_def, Measure.map_id, uniformMeasure_def,
    InformationTheory.shannonEntropyReal_toMeasure,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype V)).mpr rfl,
    Real.logb]

/-- Pushing `uniformMeasure V` forward along a bijection `e : V ≃ W` from a discrete finite
nonempty space into a finite nonempty measurable space yields `uniformMeasure W`. -/
theorem map_equiv_uniformMeasure_of_equiv {V W : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] [Fintype W] [Nonempty W]
    [MeasurableSpace W] (e : V ≃ W) :
    (uniformMeasure V).map e = uniformMeasure W := by
  have hem : Measurable (e : V → W) := Measurable.of_discrete
  rw [uniformMeasure_def, uniformMeasure_def, PMF.toMeasure_map (e : V → W) _ hem]
  congr 1; ext w
  rw [PMF.map_apply, tsum_eq_single (e.symm w)]
  · simp [Fintype.card_congr e]
  · intro v hv
    simp [show w ≠ e v from fun h ↦ hv (by simp [h])]

/-- Pushing `uniformMeasure V` forward along a permutation `e : V ≃ V` on a discrete finite
nonempty space leaves `uniformMeasure V` invariant. -/
@[simp]
theorem map_equiv_uniformMeasure {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (e : V ≃ V) :
    (uniformMeasure V).map e = uniformMeasure V :=
  map_equiv_uniformMeasure_of_equiv e

end UniformMeasure

/-! ### Localized entropy subadditivity for injective distance and relation codes -/

section Subadditivity

/-- **Entropy subadditivity for localized injective codes**: if a random variable `X : Ω → V`
takes values in a subset `T ⊆ V` on which `(c s)_{s ∈ S}` is injective, then
`H(X) ≤ ∑ s ∈ S, H(c s (X))`. -/
theorem shannonEntropyBaseTwo_le_sum_of_injective_code {Ω V ι Y : Type*} [MeasurableSpace Ω]
    [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → V} (hX : Measurable X)
    (S : Finset ι) (c : ι → V → Y) {T : Set V}
    (hXT : ∀ ω, X ω ∈ T)
    (hinj : ∀ x ∈ T, ∀ y ∈ T, (∀ s ∈ S, c s x = c s y) → x = y) :
    shannonEntropyBaseTwo X P ≤
      ∑ s ∈ S, shannonEntropyBaseTwo (fun ω ↦ c s (X ω)) P := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let c' : ∀ s : ι, V → {y : Y // y ∈ Finset.univ.image (c s)} :=
    fun s v ↦ ⟨c s v, Finset.mem_image_of_mem (c s) (Finset.mem_univ v)⟩
  let XT : Ω → {v : V // v ∈ T} := fun ω ↦ ⟨X ω, hXT ω⟩
  have hXTm : Measurable XT := hX.subtype_mk
  have hX_eq : shannonEntropyBaseTwo X P = shannonEntropyBaseTwo XT P :=
    shannonEntropyBaseTwo_comp_inj (P := P) (X := XT) (f := Subtype.val)
      Subtype.val_injective hXTm
  let Φ : {v : V // v ∈ T} →
      ∀ k : Fin S.card, {y : Y // y ∈ Finset.univ.image (c (S.equivFin.symm k).1)} :=
    fun v k ↦ c' (S.equivFin.symm k).1 v.1
  have hΦ_inj : Function.Injective Φ := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    refine Subtype.ext (hinj x hx y hy fun s hs ↦ ?_)
    have hk := congrFun hxy (S.equivFin ⟨s, hs⟩)
    have hsymm : (S.equivFin.symm (S.equivFin ⟨s, hs⟩)).1 = s := by simp
    have hval : (c' (S.equivFin.symm (S.equivFin ⟨s, hs⟩)).1 x).1 =
        (c' (S.equivFin.symm (S.equivFin ⟨s, hs⟩)).1 y).1 := congrArg Subtype.val hk
    simpa [c', hsymm] using hval
  have hXT_eq_Φ : shannonEntropyBaseTwo XT P = shannonEntropyBaseTwo (fun ω ↦ Φ (XT ω)) P :=
    (shannonEntropyBaseTwo_comp_inj (P := P) (X := XT) (f := Φ) hΦ_inj hXTm).symm
  let U : ∀ k : Fin S.card, Ω →
      {y : Y // y ∈ Finset.univ.image (c (S.equivFin.symm k).1)} :=
    fun k ω ↦ c' (S.equivFin.symm k).1 (X ω)
  have hUm : ∀ k : Fin S.card, Measurable (U k) :=
    fun k ↦ (Measurable.of_discrete (f := c' (S.equivFin.symm k).1)).comp hX
  have hchain : InformationTheory.shannonEntropyRVReal (fun ω ↦ Φ (XT ω)) P ≤
      ∑ k : Fin S.card, InformationTheory.shannonEntropyRVReal (U k) P := by
    change InformationTheory.shannonEntropyRVReal (fun ω (k : Fin S.card) ↦ U k ω) P ≤ _
    rw [InformationTheory.shannonEntropyRVReal_pi_fin (fun k ↦ (hUm k).aemeasurable)]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact InformationTheory.condEntropyRVReal_le_shannonEntropyRVReal (hUm k).aemeasurable
      (AEMeasurable.of_eval fun j : Fin k.val ↦ (hUm ⟨j.val, j.isLt.trans k.isLt⟩).aemeasurable)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [hX_eq, hXT_eq_Φ, shannonEntropyBaseTwo_eq_shannonEntropyRVReal_div_log_two]
  refine (div_le_div_of_nonneg_right hchain hlog2.le).trans_eq ?_
  rw [Finset.sum_div, S.equivFin.symm.sum_comp
    (fun s : {s // s ∈ S} ↦
      InformationTheory.shannonEntropyRVReal (fun ω ↦ c' s.1 (X ω)) P / Real.log 2)]
  rw [Finset.sum_coe_sort S
    (fun s ↦ InformationTheory.shannonEntropyRVReal (fun ω ↦ c' s (X ω)) P / Real.log 2)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← shannonEntropyBaseTwo_eq_shannonEntropyRVReal_div_log_two]
  exact (shannonEntropyBaseTwo_comp_inj (P := P) (X := fun ω ↦ c' s (X ω)) (f := Subtype.val)
    Subtype.val_injective ((Measurable.of_discrete (f := c' s)).comp hX)).symm

/-- **Localized distance-code entropy inequality**: if `X : Ω → V` takes values in `T ⊆ V` and the
distance code `x ↦ (G.dist s x)_{s ∈ S}` is injective on `T`, then
`H(X) ≤ ∑ s ∈ S, H(G.dist s (X))`. -/
theorem localized_dist_code_entropy_le {Ω V : Type*} [MeasurableSpace Ω]
    [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : SimpleGraph V) (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → V} (hX : Measurable X) (S : Finset V) {T : Set V}
    (hXT : ∀ ω, X ω ∈ T)
    (hinj : ∀ x ∈ T, ∀ y ∈ T, (∀ s ∈ S, G.dist s x = G.dist s y) → x = y) :
    shannonEntropyBaseTwo X P ≤
      ∑ s ∈ S, shannonEntropyBaseTwo (fun ω ↦ G.dist s (X ω)) P :=
  shannonEntropyBaseTwo_le_sum_of_injective_code P hX S G.dist hXT hinj

/-- Global distance-code entropy inequality for any resolving set `S` of a finite connected graph
`G`. -/
theorem dist_code_entropy_le_of_isMetricGenerator {Ω V : Type*} [MeasurableSpace Ω]
    [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {G : SimpleGraph V} (hconn : G.Connected) (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → V} (hX : Measurable X) {S : Finset V} (hS : G.IsMetricGenerator (S : Set V)) :
    shannonEntropyBaseTwo X P ≤
      ∑ s ∈ S, shannonEntropyBaseTwo (fun ω ↦ G.dist s (X ω)) P := by
  refine localized_dist_code_entropy_le G P hX S (fun _ ↦ Set.mem_univ _) fun x _ y _ hxy ↦ ?_
  by_contra hne
  obtain ⟨s, hs, hdist⟩ := (hconn.isMetricGenerator_iff_dist (S : Set V)).mp hS hne
  exact hdist (hxy s hs)

/-- **Localized relation-code entropy inequality**: for any partition `R : I → Set (V × V)` of
`V × V` and subset `T ⊆ V` on which `x ↦ (relIndex R hpart s x)_{s ∈ S}` is injective, any
random variable `X : Ω → V` supported on `T` satisfies
`H(X) ≤ ∑ s ∈ S, H(relIndex R hpart s (X))`. -/
theorem localized_rel_code_entropy_le {Ω V I : Type*} [MeasurableSpace Ω]
    [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {R : I → Set (V × V)} (hpart : ∀ x y : V, ∃! i : I, (x, y) ∈ R i)
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → V} (hX : Measurable X)
    (S : Finset V) {T : Set V} (hXT : ∀ ω, X ω ∈ T)
    (hinj : ∀ x ∈ T, ∀ y ∈ T,
      (∀ s ∈ S, AssociationScheme.relIndex R hpart s x =
        AssociationScheme.relIndex R hpart s y) → x = y) :
    shannonEntropyBaseTwo X P ≤
      ∑ s ∈ S,
        shannonEntropyBaseTwo (fun ω ↦ AssociationScheme.relIndex R hpart s (X ω)) P :=
  shannonEntropyBaseTwo_le_sum_of_injective_code P hX S (AssociationScheme.relIndex R hpart)
    hXT hinj

/-- Relation-code entropy inequality for a symmetric association scheme `R` and class-resolving
set `S`. -/
theorem symmScheme_rel_code_entropy_le {Ω V I : Type*} [MeasurableSpace Ω]
    [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {i₀ : I} {R : I → Set (V × V)} (hR : IsSymmRelAssociationScheme i₀ R)
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → V} (hX : Measurable X)
    {S : Finset V} (hS : AssociationScheme.IsClassResolving R (S : Set V)) :
    shannonEntropyBaseTwo X P ≤
      ∑ s ∈ S,
        shannonEntropyBaseTwo (fun ω ↦ AssociationScheme.relIndex R hR.1.2.1 s (X ω)) P := by
  refine localized_rel_code_entropy_le hR.1.2.1 P hX S (fun _ ↦ Set.mem_univ _)
    fun x _ y _ hxy ↦ ?_
  by_contra hne
  obtain ⟨s, hs, hrel⟩ := (AssociationScheme.isClassResolving_iff_relIndex hR.1.2.1 _).mp hS hne
  exact hrel (hxy s hs)

/-- **Fiberwise uniform relation-code entropy inequality**: for a nonempty finite subset
`F : Finset X` on which the relation code of `S` is injective, a uniform element of `F` satisfies
`log₂ |F| ≤ ∑ s ∈ S, H(relIndex R hpart s (x))`. -/
theorem fiber_uniform_rel_code_entropy_le {X I : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {R : I → Set (X × X)} (hpart : ∀ x y : X, ∃! i : I, (x, y) ∈ R i)
    {F : Finset X} (hF : F.Nonempty) (S : Finset X)
    (hinj : ∀ x ∈ F, ∀ y ∈ F,
      (∀ s ∈ S, AssociationScheme.relIndex R hpart s x =
        AssociationScheme.relIndex R hpart s y) → x = y) :
    Real.logb 2 F.card ≤
      ∑ s ∈ S,
        shannonEntropyBaseTwo (fun x : F ↦ AssociationScheme.relIndex R hpart s x.1)
          (@uniformMeasure F _ hF.to_subtype _) := by
  let _ : Nonempty F := hF.to_subtype
  have hid := shannonEntropyBaseTwo_id_uniformMeasure F
  rw [Fintype.card_coe] at hid
  rw [← hid]
  exact shannonEntropyBaseTwo_le_sum_of_injective_code (uniformMeasure F) measurable_id S
    (fun s (x : F) ↦ AssociationScheme.relIndex R hpart s x.1) (T := Set.univ)
    (fun _ ↦ Set.mem_univ _)
    (fun x _ y _ hxy ↦ Subtype.ext (hinj x.1 x.2 y.1 y.2 hxy))

/-- Fiberwise uniform relation-code entropy inequality for any globally class-resolving finite
subset `S` on a nonempty finite set `F : Set X`. -/
theorem fiber_set_uniform_rel_code_entropy_le_of_isClassResolving {X I : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] {R : I → Set (X × X)}
    (hpart : ∀ x y : X, ∃! i : I, (x, y) ∈ R i)
    (F : Set X) [Fintype F] [Nonempty F] {S : Finset X}
    (hS : AssociationScheme.IsClassResolving R (S : Set X)) :
    Real.logb 2 (Fintype.card F) ≤
      ∑ s ∈ S,
        shannonEntropyBaseTwo (fun x : F ↦ AssociationScheme.relIndex R hpart s x.1)
          (uniformMeasure F) := by
  rw [← shannonEntropyBaseTwo_id_uniformMeasure F]
  refine shannonEntropyBaseTwo_le_sum_of_injective_code (uniformMeasure F) measurable_id S
    (fun s (x : F) ↦ AssociationScheme.relIndex R hpart s x.1) (T := Set.univ)
    (fun _ ↦ Set.mem_univ _) fun x _ y _ hxy ↦ Subtype.ext ?_
  by_contra hne
  obtain ⟨s, hs, hrel⟩ := (AssociationScheme.isClassResolving_iff_relIndex hpart _).mp hS hne
  exact hrel (hxy s hs)

end Subadditivity

/-! ### Vertex-transitive distance-entropy lower bound for metric dimension -/

section VertexTransitiveBound

/-- **Vertex-transitive distance-entropy lower bound** (arbitrary probability space realization):
if `G` is a finite connected vertex-transitive graph and `X : Ω → V` has uniform law on `V`, then
`log₂ |V| / H(G.dist s₀ (X)) ≤ G.metricDim` whenever the denominator is strictly positive. -/
theorem vt_entropy_metricDim_ge_of_law {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (G : SimpleGraph V) (hconn : G.Connected)
    (hvt : G.IsVertexTransitive) (s₀ : V) (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → V} (hX : Measurable X) (hlaw : P.map X = @uniformMeasure V _ ⟨s₀⟩ _)
    (hpos : 0 < shannonEntropyBaseTwo (fun ω ↦ G.dist s₀ (X ω)) P) :
    Real.logb 2 (Fintype.card V) /
        shannonEntropyBaseTwo (fun ω ↦ G.dist s₀ (X ω)) P ≤
      (G.metricDim : ℝ) := by
  let _ : Nonempty V := ⟨s₀⟩
  obtain ⟨S, hScard, hSgen⟩ := G.exists_finset_card_eq_metricDim
  have hX_ent : shannonEntropyBaseTwo X P = Real.logb 2 (Fintype.card V) := by
    rw [shannonEntropyBaseTwo_congr_map (X₂ := (id : V → V)) (P₂ := uniformMeasure V)
      (by rw [Measure.map_id]; exact hlaw), shannonEntropyBaseTwo_id_uniformMeasure]
  have hsub := dist_code_entropy_le_of_isMetricGenerator hconn P hX hSgen
  have hterm : ∀ s ∈ S,
      shannonEntropyBaseTwo (fun ω ↦ G.dist s (X ω)) P =
        shannonEntropyBaseTwo (fun ω ↦ G.dist s₀ (X ω)) P := by
    intro s _
    obtain ⟨g, hgs⟩ := SimpleGraph.isVertexTransitive_iff.mp hvt s₀ s
    have hdist_eq : (fun ω ↦ G.dist s (X ω)) = fun ω ↦ G.dist s₀ (g.symm (X ω)) := by
      funext ω
      rw [← hgs, ← g.symm.dist_eq]
      simp
    rw [hdist_eq]
    have hgm : Measurable (g.symm.toEquiv : V → V) := Measurable.of_discrete
    have hdm : Measurable (G.dist s₀ : V → ℕ) := Measurable.of_discrete
    refine shannonEntropyBaseTwo_congr_map ?_
    calc
      P.map (fun ω ↦ G.dist s₀ (g.symm (X ω)))
          = ((P.map X).map g.symm.toEquiv).map (G.dist s₀) := by
            rw [Measure.map_map hgm hX, Measure.map_map hdm (hgm.comp hX)]
            rfl
      _ = (uniformMeasure V).map (G.dist s₀) := by
            rw [hlaw, map_equiv_uniformMeasure]
      _ = P.map (fun ω ↦ G.dist s₀ (X ω)) := by
            rw [← hlaw, Measure.map_map hdm hX]
            rfl
  rw [hX_ent, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hScard] at hsub
  exact (div_le_iff₀ hpos).mpr hsub

/-- **Vertex-transitive distance-entropy lower bound** (canonical uniform vertex space): for any
finite connected vertex-transitive graph `G` and landmark `s₀ : V`, if
`0 < H(v ↦ G.dist s₀ v)` under `uniformMeasure V`, then
`log₂ |V| / H(v ↦ G.dist s₀ v) ≤ G.metricDim`. -/
theorem vt_entropy_metricDim_ge {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : SimpleGraph V) (hconn : G.Connected)
    (hvt : G.IsVertexTransitive) (s₀ : V)
    (hpos : 0 < shannonEntropyBaseTwo (fun v : V ↦ G.dist s₀ v) (@uniformMeasure V _ ⟨s₀⟩ _)) :
    Real.logb 2 (Fintype.card V) /
        shannonEntropyBaseTwo (fun v : V ↦ G.dist s₀ v) (@uniformMeasure V _ ⟨s₀⟩ _) ≤
      (G.metricDim : ℝ) := by
  let _ : Nonempty V := ⟨s₀⟩
  exact vt_entropy_metricDim_ge_of_law G hconn hvt s₀ (uniformMeasure V) measurable_id
    Measure.map_id hpos

end VertexTransitiveBound

/-! ### Class dimension of symmetric association schemes and distance schemes -/

section ClassDimensionBridge

/-- A subset `S ⊆ X` is class-resolving for a symmetric association scheme `R : I → Set (X × X)`
if and only if the relation-code map `x ↦ (s ↦ relIndex R hR.1.2.1 s.1 x)` is injective. -/
theorem isClassResolving_iff_injective_relIndex {X I : Type*} [Finite X] {i₀ : I}
    {R : I → Set (X × X)} (hR : IsSymmRelAssociationScheme i₀ R) (S : Set X) :
    AssociationScheme.IsClassResolving R S ↔
      Function.Injective (fun (x : X) (s : S) ↦ AssociationScheme.relIndex R hR.1.2.1 s.1 x) := by
  rw [AssociationScheme.isClassResolving_iff_relIndex hR.1.2.1]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hne ↦ ?_⟩
  · by_contra hne
    obtain ⟨s, hs, hdiff⟩ := h hne
    exact hdiff (congrFun hxy ⟨s, hs⟩)
  · by_contra hall
    push Not at hall
    exact hne (h (funext fun ⟨s, hs⟩ ↦ hall s hs))

/-- For any connected graph `G`, the class dimension of its distance relation partition
`G.distClassRel` coincides with the graph metric dimension `G.metricDim`. -/
theorem classDim_distanceScheme_eq_metricDim {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) :
    AssociationScheme.classDim G.distClassRel = G.metricDim :=
  SimpleGraph.classDim_distClassRel_eq_metricDim hconn

/-- For a connected graph `G` whose pairwise distances are bounded by `D`, the class dimension of
the finite relation family `{0, ..., D}` (`Fin (D + 1)`) equals `G.metricDim`. -/
theorem classDim_fin_distanceScheme_eq_metricDim {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {D : ℕ} (hdiam : ∀ x y : V, G.dist x y ≤ D) :
    AssociationScheme.classDim (fun i : Fin (D + 1) ↦ G.distClassRel i.1) = G.metricDim := by
  have heq : ∀ S : Set V,
      AssociationScheme.IsClassResolving (fun i : Fin (D + 1) ↦ G.distClassRel i.1) S ↔
        AssociationScheme.IsClassResolving G.distClassRel S := by
    intro S
    rw [AssociationScheme.isClassResolving_iff, AssociationScheme.isClassResolving_iff]
    refine ⟨fun h x y hxy ↦ h fun s hs i ↦ hxy s hs i.1, fun h x y hxy ↦ h fun s hs n ↦ ?_⟩
    by_cases hn : n ≤ D
    · exact hxy s hs ⟨n, Nat.lt_succ_of_le hn⟩
    · simp only [SimpleGraph.mem_distClassRel]
      exact ⟨fun h1 ↦ absurd (h1 ▸ hdiam s x) hn, fun h2 ↦ absurd (h2 ▸ hdiam s y) hn⟩
  rw [AssociationScheme.classDim_def, ← classDim_distanceScheme_eq_metricDim hconn,
    AssociationScheme.classDim_def]
  congr 1
  ext k
  exact exists_congr fun S ↦ and_congr_right fun _ ↦ heq (S : Set V)

end ClassDimensionBridge

/-! ### Default-value entropy estimate (constant-estimator Fano inequality) -/

section DefaultValueEntropy

/-- **Default-value entropy inequality**: for a random variable `R : Ω → A` into a finite discrete
alphabet `A` with `2 ≤ |A|` and a default value `a : A`, setting `ε = P.real {ω | R ω ≠ a}`, one
has `H(R) ≤ H₂(ε) + ε log₂(|A| - 1)`. -/
theorem default_value_entropy_le {Ω A : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [Fintype A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (hM : 2 ≤ Fintype.card A) {R : Ω → A} (hR : Measurable R) (a : A) :
    shannonEntropyBaseTwo R P ≤
      binEntropyBaseTwo (P.real {ω | R ω ≠ a}) +
        P.real {ω | R ω ≠ a} * Real.logb 2 ((Fintype.card A : ℝ) - 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hfano := InformationTheory.condEntropyRVReal_le_binEntropy_add_mul_log hM
    (P := P) hR.aemeasurable (V := fun _ : Ω ↦ ()) measurable_const.aemeasurable
    (gHat := fun _ : Unit ↦ a) measurable_const
  rw [InformationTheory.condEntropyRVReal_const_right (P := P) () hR.aemeasurable,
    show {ω : Ω | a ≠ R ω} = {ω : Ω | R ω ≠ a} by ext ω; exact ne_comm] at hfano
  rw [shannonEntropyBaseTwo_eq_shannonEntropyRVReal_div_log_two, binEntropyBaseTwo_def, Real.logb]
  refine (div_le_div_of_nonneg_right hfano hlog2.le).trans_eq ?_
  ring

/-- **Explicit small-deviation default-value entropy inequality**: if `P.real {ω | R ω ≠ a} ≤ δ`
and `δ ≤ 1 / 2` for `2 ≤ |A|`, then
`H(R) ≤ δ log₂(1 / δ) + (1 / ln 2 + log₂(|A| - 1)) δ`. -/
theorem default_value_entropy_le_explicit {Ω A : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [Fintype A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (hM : 2 ≤ Fintype.card A) {R : Ω → A} (hR : Measurable R) (a : A) {δ : ℝ}
    (hεδ : P.real {ω | R ω ≠ a} ≤ δ) (hδ : δ ≤ 1 / 2) :
    shannonEntropyBaseTwo R P ≤
      δ * Real.logb 2 (1 / δ) +
        (1 / Real.log 2 + Real.logb 2 ((Fintype.card A : ℝ) - 1)) * δ := by
  set ε : ℝ := P.real {ω | R ω ≠ a}
  have hε₀ : 0 ≤ ε := measureReal_nonneg
  have hδ₀ : 0 ≤ δ := hε₀.trans hεδ
  have hmono : binEntropyBaseTwo ε ≤ binEntropyBaseTwo δ :=
    binEntropyBaseTwo_monoOn_half ⟨hε₀, hεδ.trans hδ⟩ ⟨hδ₀, hδ⟩ hεδ
  have hbin : binEntropyBaseTwo δ ≤ δ * Real.logb 2 (1 / δ) + (1 / Real.log 2) * δ :=
    binEntropyBaseTwo_le_mul_logb_inv_add hδ₀ (hδ.trans (by norm_num))
  have hM1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast hM
    linarith
  have hlog_nonneg : 0 ≤ Real.logb 2 ((Fintype.card A : ℝ) - 1) :=
    Real.logb_nonneg one_lt_two hM1
  have hmul : ε * Real.logb 2 ((Fintype.card A : ℝ) - 1) ≤
      δ * Real.logb 2 ((Fintype.card A : ℝ) - 1) :=
    mul_le_mul_of_nonneg_right hεδ hlog_nonneg
  have hbase := default_value_entropy_le P hM hR a
  linarith

/-- **Asymptotic `O_M(δ)` default-value entropy inequality**: for each alphabet size `M ≥ 2`,
there exists a positive constant `C > 0` depending only on `M` such that every discrete random
variable `R : Ω → A` into an alphabet of size `M` with `P.real {ω | R ω ≠ a} ≤ δ ≤ 1 / 2`
satisfies `H(R) ≤ δ log₂(1 / δ) + C δ`. -/
theorem default_value_entropy_le_bigO.{u, v} (M : ℕ) (hM : 2 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (A : Type v) [Fintype A] [MeasurableSpace A] [DiscreteMeasurableSpace A],
        Fintype.card A = M →
        ∀ (R : Ω → A), Measurable R → ∀ (a : A) (δ : ℝ),
          P.real {ω | R ω ≠ a} ≤ δ → δ ≤ 1 / 2 →
          shannonEntropyBaseTwo R P ≤ δ * Real.logb 2 (1 / δ) + C * δ := by
  refine ⟨1 / Real.log 2 + Real.logb 2 ((M : ℝ) - 1), ?_, ?_⟩
  · have h1 : 0 < 1 / Real.log 2 := one_div_pos.mpr (Real.log_pos one_lt_two)
    have h2 : 0 ≤ Real.logb 2 ((M : ℝ) - 1) := by
      refine Real.logb_nonneg one_lt_two ?_
      have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    linarith
  · intro Ω _ P _ A _ _ _ hcard R hR a δ hεδ hδ
    rw [← hcard]
    exact default_value_entropy_le_explicit P (hcard ▸ hM) hR a hεδ hδ

private lemma measurable_lift_fin {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {R : Ω → ℕ}
    (hR : Measurable R) (hbound : ∀ ω, R ω ≤ k) :
    Measurable (fun ω ↦ (⟨R ω, Nat.lt_succ_of_le (hbound ω)⟩ : Fin (k + 1))) := by
  have hsub : Measurable (fun ω ↦ (⟨R ω, Nat.lt_succ_of_le (hbound ω)⟩ :
      {n : ℕ // n < k + 1})) := hR.subtype_mk
  exact (Measurable.of_discrete (f := fun x : {n : ℕ // n < k + 1} ↦
    (⟨x.1, x.2⟩ : Fin (k + 1)))).comp hsub

/-- Default-value entropy inequality for a natural-number random variable `R : Ω → ℕ` taking
values in `{0, 1, ..., k}` (`1 ≤ k`), with default value `a ≤ k`. -/
theorem default_value_entropy_le_nat_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k) {R : Ω → ℕ} (hR : Measurable R)
    (hbound : ∀ ω, R ω ≤ k) {a : ℕ} (ha : a ≤ k) :
    shannonEntropyBaseTwo R P ≤
      binEntropyBaseTwo (P.real {ω | R ω ≠ a}) + P.real {ω | R ω ≠ a} * Real.logb 2 k := by
  let R' : Ω → Fin (k + 1) := fun ω ↦ ⟨R ω, Nat.lt_succ_of_le (hbound ω)⟩
  let a' : Fin (k + 1) := ⟨a, Nat.lt_succ_of_le ha⟩
  have hR'm : Measurable R' := measurable_lift_fin hR hbound
  have hent := shannonEntropyBaseTwo_comp_inj (P := P) (X := R') (f := Fin.val) Fin.val_injective
    hR'm
  change shannonEntropyBaseTwo R P = shannonEntropyBaseTwo R' P at hent
  have hev : {ω : Ω | R' ω ≠ a'} = {ω : Ω | R ω ≠ a} := by ext ω; simp [R', a', Fin.ext_iff]
  have h := default_value_entropy_le P (by rw [Fintype.card_fin]; omega) hR'm a'
  rwa [← hent, hev, Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h

/-- Explicit small-deviation default-value entropy inequality for a natural-number random variable
`R : Ω → ℕ` taking values in `{0, 1, ..., k}` (`1 ≤ k`), with default value `a ≤ k`. -/
theorem default_value_entropy_le_explicit_nat_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k) {R : Ω → ℕ} (hR : Measurable R)
    (hbound : ∀ ω, R ω ≤ k) {a : ℕ} (ha : a ≤ k) {δ : ℝ}
    (hεδ : P.real {ω | R ω ≠ a} ≤ δ) (hδ : δ ≤ 1 / 2) :
    shannonEntropyBaseTwo R P ≤
      δ * Real.logb 2 (1 / δ) + (1 / Real.log 2 + Real.logb 2 k) * δ := by
  let R' : Ω → Fin (k + 1) := fun ω ↦ ⟨R ω, Nat.lt_succ_of_le (hbound ω)⟩
  let a' : Fin (k + 1) := ⟨a, Nat.lt_succ_of_le ha⟩
  have hR'm : Measurable R' := measurable_lift_fin hR hbound
  have hent := shannonEntropyBaseTwo_comp_inj (P := P) (X := R') (f := Fin.val) Fin.val_injective
    hR'm
  change shannonEntropyBaseTwo R P = shannonEntropyBaseTwo R' P at hent
  have hev : {ω : Ω | R' ω ≠ a'} = {ω : Ω | R ω ≠ a} := by ext ω; simp [R', a', Fin.ext_iff]
  have h := default_value_entropy_le_explicit P (by rw [Fintype.card_fin]; omega) hR'm a'
    (hev.symm ▸ hεδ) hδ
  rwa [← hent, Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h

end DefaultValueEntropy

/-! ### Finite non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness for `vt_entropy_metricDim_ge` on the complete graph `K₃` (`Fin 3`): all
hypotheses (connectedness, vertex transitivity, and strictly positive landmark distance entropy)
hold simultaneously and yield a strictly positive lower bound on `metricDim`. -/
theorem exists_vt_entropy_metricDim_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    G.Connected ∧ G.IsVertexTransitive ∧
      0 < shannonEntropyBaseTwo (fun v : Fin 3 ↦ G.dist 0 v) (uniformMeasure (Fin 3)) ∧
      Real.logb 2 (Fintype.card (Fin 3)) /
          shannonEntropyBaseTwo (fun v : Fin 3 ↦ G.dist 0 v) (uniformMeasure (Fin 3)) ≤
        (G.metricDim : ℝ) := by
  intro G
  have hconn : G.Connected := SimpleGraph.connected_top
  have hvt : G.IsVertexTransitive := by
    rw [SimpleGraph.isVertexTransitive_iff]
    intro u v
    refine ⟨⟨Equiv.swap u v, ?_⟩, Equiv.swap_apply_left u v⟩
    intro x y; simp [G, (Equiv.swap u v).injective.ne_iff]
  have hpos :
      0 < shannonEntropyBaseTwo (fun v : Fin 3 ↦ G.dist 0 v) (uniformMeasure (Fin 3)) := by
    let f : Fin 3 → Bool := fun v ↦ decide (v ≠ 0)
    have hf_eq : (fun v : Fin 3 ↦ G.dist 0 v) = fun v ↦ cond (f v) 1 0 := by
      funext v; fin_cases v <;> simp [G, f]
    have hinj : Function.Injective (fun b : Bool ↦ (cond b 1 0 : ℕ)) := by
      intro b₁ b₂ h; cases b₁ <;> cases b₂ <;> simp at h ⊢
    rw [hf_eq, shannonEntropyBaseTwo_comp_inj hinj Measurable.of_discrete,
      shannonEntropyBaseTwo_eq_shannonEntropyRVReal_div_log_two]
    refine div_pos ?_ (Real.log_pos one_lt_two)
    rw [InformationTheory.shannonEntropyRVReal_def]
    refine lt_of_le_of_ne
      (InformationTheory.shannonEntropyReal_nonneg ((uniformMeasure (Fin 3)).map f)) fun h0 ↦ ?_
    obtain ⟨b, hb⟩ := (InformationTheory.shannonEntropyReal_eq_zero_iff _).mp h0.symm
    cases b
    · have h1 := congrArg (fun μ : Measure Bool ↦ μ.real {true}) hb
      have hlhs : ((uniformMeasure (Fin 3)).map f).real {true} = 2 / 3 := by
        rw [Measure.real,
          Measure.map_apply Measurable.of_discrete (measurableSet_singleton true),
          ← Measure.real, show f ⁻¹' {true} = {v : Fin 3 | f v = true} from rfl,
          uniformMeasure_real_set]
        rw [show (Finset.univ.filter (· ∈ {v : Fin 3 | f v = true})).card = 2 by decide,
          Fintype.card_fin]
        norm_num
      have hrhs : (Measure.dirac false : Measure Bool).real {true} = 0 := by
        simp [Measure.real, Measure.dirac_apply' false (measurableSet_singleton true)]
      linarith
    · have h1 := congrArg (fun μ : Measure Bool ↦ μ.real {false}) hb
      have hlhs : ((uniformMeasure (Fin 3)).map f).real {false} = 1 / 3 := by
        rw [Measure.real,
          Measure.map_apply Measurable.of_discrete (measurableSet_singleton false),
          ← Measure.real, show f ⁻¹' {false} = {v : Fin 3 | f v = false} from rfl,
          uniformMeasure_real_set]
        rw [show (Finset.univ.filter (· ∈ {v : Fin 3 | f v = false})).card = 1 by decide,
          Fintype.card_fin]
        norm_num
      have hrhs : (Measure.dirac true : Measure Bool).real {false} = 0 := by
        simp [Measure.real, Measure.dirac_apply' true (measurableSet_singleton false)]
      linarith
  exact ⟨hconn, hvt, hpos, vt_entropy_metricDim_ge G hconn hvt 0 hpos⟩

/-- Non-vacuity witness for `default_value_entropy_le` and `default_value_entropy_le_explicit` on
`Fin 4 → Fin 3`: the non-default probability is `1 / 4 ∈ (0, 1 / 2]` and the entropy is strictly
positive. -/
theorem exists_default_value_entropy_witness :
    ∃ (P : Measure (Fin 4)) (_ : IsProbabilityMeasure P) (R : Fin 4 → Fin 3),
      Measurable R ∧ 0 < P.real {ω | R ω ≠ 0} ∧ P.real {ω | R ω ≠ 0} ≤ 1 / 2 ∧
      0 < shannonEntropyBaseTwo R P ∧
      shannonEntropyBaseTwo R P ≤
        (1 / 4 : ℝ) * Real.logb 2 (1 / (1 / 4 : ℝ)) +
          (1 / Real.log 2 + Real.logb 2 ((Fintype.card (Fin 3) : ℝ) - 1)) * (1 / 4 : ℝ) := by
  let P : Measure (Fin 4) := uniformMeasure (Fin 4)
  let R : Fin 4 → Fin 3 := fun i ↦ if i = 3 then 1 else 0
  have hRm : Measurable R := Measurable.of_discrete
  have herr : P.real {ω : Fin 4 | R ω ≠ 0} = 1 / 4 := by
    rw [uniformMeasure_real_set,
      show (Finset.univ.filter (· ∈ {ω : Fin 4 | R ω ≠ 0})).card = 1 by decide, Fintype.card_fin]
    norm_num
  have hpos : 0 < shannonEntropyBaseTwo R P := by
    rw [shannonEntropyBaseTwo_eq_shannonEntropyRVReal_div_log_two]
    refine div_pos ?_ (Real.log_pos one_lt_two)
    rw [InformationTheory.shannonEntropyRVReal_def]
    refine lt_of_le_of_ne (InformationTheory.shannonEntropyReal_nonneg (P.map R)) fun h0 ↦ ?_
    obtain ⟨a, ha⟩ := (InformationTheory.shannonEntropyReal_eq_zero_iff _).mp h0.symm
    have h0 := congrArg (fun μ : Measure (Fin 3) ↦ μ.real {0}) ha
    have h1 := congrArg (fun μ : Measure (Fin 3) ↦ μ.real {1}) ha
    have hlhs0 : (P.map R).real {0} = 3 / 4 := by
      rw [Measure.real, Measure.map_apply hRm (measurableSet_singleton 0), ← Measure.real,
        show R ⁻¹' {0} = {ω : Fin 4 | R ω = 0} from rfl, uniformMeasure_real_set,
        show (Finset.univ.filter (· ∈ {ω : Fin 4 | R ω = 0})).card = 3 by decide,
        Fintype.card_fin]
      norm_num
    have hlhs1 : (P.map R).real {1} = 1 / 4 := by
      rw [Measure.real, Measure.map_apply hRm (measurableSet_singleton 1), ← Measure.real,
        show R ⁻¹' {1} = {ω : Fin 4 | R ω = 1} from rfl, uniformMeasure_real_set,
        show (Finset.univ.filter (· ∈ {ω : Fin 4 | R ω = 1})).card = 1 by decide,
        Fintype.card_fin]
      norm_num
    fin_cases a <;> dsimp at h0 h1
    · have hrhs1 : (Measure.dirac (0 : Fin 3)).real {1} = 0 := by
        simp [Measure.real, Measure.dirac_apply' (0 : Fin 3) (measurableSet_singleton 1)]
      linarith
    · have hrhs0 : (Measure.dirac (1 : Fin 3)).real {0} = 0 := by
        simp [Measure.real, Measure.dirac_apply' (1 : Fin 3) (measurableSet_singleton 0)]
      linarith
    · have hrhs0 : (Measure.dirac (2 : Fin 3)).real {0} = 0 := by
        simp [Measure.real, Measure.dirac_apply' (2 : Fin 3) (measurableSet_singleton 0)]
      linarith
  refine ⟨P, inferInstance, R, hRm, by linarith, by linarith, hpos, ?_⟩
  exact default_value_entropy_le_explicit P (by decide) hRm 0 (by linarith) (by norm_num)

end NonVacuityWitnesses

end Papers.arxiv_2608_27788
