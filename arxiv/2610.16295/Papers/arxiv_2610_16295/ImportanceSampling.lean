module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanjian Zhou, Taiji Suzuki, "On the
   Complexity of Finding Stationary Points of p-th Order Hölder Smooth Functions in One
   Dimension", arXiv:2610.16295 (v1), https://arxiv.org/abs/2610.16295. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2610_16295.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Inverse-CDF Importance Sampling and Independent Sample Hit Bounds

This module formalizes the inverse-CDF quantile sampler for continuous nonnegative weight functions
on `[0, T]`, its pushforward density law under the uniform distribution on `[0, 1]`, and the
`N`-sample product probability lower bound (`≥ 1 / 2`) for independent draws on the unit cube
`[0, 1]^N`, proved under standard Lean axioms (`arXiv:2610.16295v1`,
`arxiv.tex`).

## Main declarations

- `unitIntervalMeasure`, `isProbabilityMeasure_unitIntervalMeasure`, `uniformCubeMeasure`,
  `isProbabilityMeasure_uniformCubeMeasure`, `RandQueryAlgorithm.ofUniformCube`: uniform seed
  probability spaces on `[0, 1]` and `Fin N → ℝ`.
- `weightTotal`, `weightCDF`, `continuous_weightCDF`, `monotone_weightCDF`: total weight and
  clamped cumulative distribution function on `ℝ`.
- `quantileSample`, `quantileSample_mem_Icc`, `monotone_quantileSample`,
  `measurable_quantileSample`, `weightCDF_quantileSample`, `quantileSample_le_iff`: generalized
  inverse-CDF sampler, right-inverse identity, and exact Galois connection.
- `map_quantileSample_unitIntervalMeasure`, `unitIntervalMeasure_real_quantileSample_mem`:
  `withDensity` pushforward law and single-sample hit probability identity.
- `weightTotal_eq_add_diff`, `one_le_weightTotal`, `weightTotal_pos_of_one_le_setIntegral`,
  `measurableSet_exists_quantileSample_mem`, `uniformCubeMeasure_real_exists_quantileSample_mem`,
  `uniformCubeMeasure_exists_hit_ge_half`, `uniformCubeMeasure_exists_hit_ge_half_two_div`:
  `N`-sample hit probability formula and `1 / 2` lower bound.

## Source correspondence

- `arxiv.tex` (`arXiv:2610.16295v1`):
  - Section 5, `DerivativeSearch` (`alg:derivative-search`, lines 1274–1286): importance density
    `ρ = w / ∫_0^T w(x) dx` and `N = ⌈(1 + 4 / ε) log 2⌉` independent draws.
  - Appendix `app:derivative-only-upper` (`Randomized algorithm`, lines 2334–2368): single-sample
    hit probability `ℙ(X ∈ G) = A / (A + B) ≥ 1 / (1 + 2 T)` and `N`-sample miss bound `≤ 1 / 2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16295

open MeasureTheory Set

/-! ### 1. Uniform Seed Spaces on `[0, 1]` and `[0, 1]^N` -/

section UniformSeedSpace

/-- Uniform probability measure on `[0, 1]`, given by Lebesgue measure restricted to `[0, 1]`. -/
noncomputable def unitIntervalMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

/-- Definitional unfolding of `unitIntervalMeasure`. -/
theorem unitIntervalMeasure_def : unitIntervalMeasure = volume.restrict (Icc (0 : ℝ) 1) := by rfl

@[simp, grind =]
theorem unitIntervalMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    unitIntervalMeasure s = volume (s ∩ Icc (0 : ℝ) 1) := by
  rw [unitIntervalMeasure_def, Measure.restrict_apply hs]

/-- `unitIntervalMeasure` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_unitIntervalMeasure : IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by
    rw [unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one]

/-- Product uniform probability measure on `[0, 1]^N`, modeled on `Fin N → ℝ`. -/
noncomputable def uniformCubeMeasure (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi (fun _ : Fin N ↦ unitIntervalMeasure)

/-- Definitional unfolding of `uniformCubeMeasure`. -/
theorem uniformCubeMeasure_def (N : ℕ) :
    uniformCubeMeasure N = Measure.pi (fun _ : Fin N ↦ unitIntervalMeasure) := by rfl

@[simp, grind =]
theorem uniformCubeMeasure_pi (N : ℕ) (s : Fin N → Set ℝ) :
    uniformCubeMeasure N (univ.pi s) = ∏ i : Fin N, unitIntervalMeasure (s i) := by
  rw [uniformCubeMeasure_def, Measure.pi_pi]

/-- `uniformCubeMeasure N` is a probability measure on `Fin N → ℝ`. -/
instance isProbabilityMeasure_uniformCubeMeasure (N : ℕ) :
    IsProbabilityMeasure (uniformCubeMeasure N) where
  measure_univ := by rw [uniformCubeMeasure_def, measure_univ]

/-- Randomized adaptive query algorithm driven by `N` independent uniform `[0, 1]` seeds on
`Fin N → ℝ`. -/
@[expose] noncomputable def RandQueryAlgorithm.ofUniformCube {Y : Type*} (N : ℕ)
    (run : (Fin N → ℝ) → QueryAlgorithm Y) : RandQueryAlgorithm Y where
  Seed := Fin N → ℝ
  measSpace := inferInstance
  prob := uniformCubeMeasure N
  isProb := inferInstance
  run := run

/-- Definitional unfolding of `RandQueryAlgorithm.ofUniformCube`. -/
theorem RandQueryAlgorithm.ofUniformCube_def {Y : Type*} (N : ℕ)
    (run : (Fin N → ℝ) → QueryAlgorithm Y) :
    RandQueryAlgorithm.ofUniformCube N run =
      { Seed := Fin N → ℝ, measSpace := inferInstance, prob := uniformCubeMeasure N,
        isProb := inferInstance, run := run } := rfl

@[simp, grind =]
theorem RandQueryAlgorithm.ofUniformCube_prob {Y : Type*} (N : ℕ)
    (run : (Fin N → ℝ) → QueryAlgorithm Y) :
    (RandQueryAlgorithm.ofUniformCube N run).prob = uniformCubeMeasure N := rfl

@[simp, grind =]
theorem RandQueryAlgorithm.ofUniformCube_run {Y : Type*} (N : ℕ)
    (run : (Fin N → ℝ) → QueryAlgorithm Y) (ω : Fin N → ℝ) :
    (RandQueryAlgorithm.ofUniformCube N run).run ω = run ω := rfl

end UniformSeedSpace

/-! ### 2. Inverse-CDF Quantile Sampler on `[0, T]` -/

section QuantileSampler

/-- Total weight `∫ t in Set.Icc 0 T, w t` of `w` over `[0, T]`. -/
noncomputable def weightTotal (w : ℝ → ℝ) (T : ℝ) : ℝ := ∫ t in Icc (0 : ℝ) T, w t

/-- Definitional unfolding of `weightTotal`. -/
theorem weightTotal_def (w : ℝ → ℝ) (T : ℝ) : weightTotal w T = ∫ t in Icc (0 : ℝ) T, w t := by rfl

/-- For `0 ≤ T`, `weightTotal w T` agrees with the oriented interval integral `∫ t in 0..T, w t`. -/
theorem weightTotal_eq_intervalIntegral (w : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    weightTotal w T = ∫ t in (0 : ℝ)..T, w t := by
  rw [weightTotal_def, intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc]

@[simp, grind =]
theorem weightTotal_zero (w : ℝ → ℝ) : weightTotal w 0 = 0 := by
  rw [weightTotal_eq_intervalIntegral w le_rfl, intervalIntegral.integral_same]

/-- Normalized cumulative distribution function of `w` on `[0, T]`, clamped to `0` on `(-∞, 0]`
and `1` on `[T, ∞)`. -/
noncomputable def weightCDF (w : ℝ → ℝ) (T x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if T ≤ x then 1 else (∫ t in (0 : ℝ)..x, w t) / weightTotal w T

/-- Definitional unfolding of `weightCDF`. -/
theorem weightCDF_def (w : ℝ → ℝ) (T x : ℝ) :
    weightCDF w T x =
      if x ≤ 0 then 0 else if T ≤ x then 1 else (∫ t in (0 : ℝ)..x, w t) / weightTotal w T := by
  rfl

/-- For `x ≤ 0`, `weightCDF w T x` vanishes. -/
theorem weightCDF_of_nonpos (w : ℝ → ℝ) (T : ℝ) {x : ℝ} (hx : x ≤ 0) : weightCDF w T x = 0 := by
  rw [weightCDF_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

@[simp, grind =]
theorem weightCDF_zero (w : ℝ → ℝ) (T : ℝ) : weightCDF w T 0 = 0 := weightCDF_of_nonpos w T le_rfl

/-- For `0 < T` and `T ≤ x`, `weightCDF w T x = 1`. -/
theorem weightCDF_of_le (w : ℝ → ℝ) {T x : ℝ} (hT : 0 < T) (hx : T ≤ x) :
    weightCDF w T x = 1 := by
  have hxpos : ¬ x ≤ 0 := not_le.mpr (lt_of_lt_of_le hT hx)
  rw [weightCDF_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hxpos),
    ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

/-- For `0 < T`, `weightCDF w T T = 1`. -/
theorem weightCDF_self (w : ℝ → ℝ) {T : ℝ} (hT : 0 < T) : weightCDF w T T = 1 :=
  weightCDF_of_le w hT le_rfl

/-- When `0 < T` and `weightTotal w T ≠ 0`, `weightCDF w T x` equals
`(∫ t in 0..x, w t) / weightTotal w T` throughout `[0, T]`. -/
theorem weightCDF_eq_div_of_mem_Icc {w : ℝ → ℝ} {T x : ℝ} (hT : 0 < T)
    (hW : weightTotal w T ≠ 0) (hx : x ∈ Icc (0 : ℝ) T) :
    weightCDF w T x = (∫ t in (0 : ℝ)..x, w t) / weightTotal w T := by
  rw [weightCDF_def]
  split_ifs with hx0 hxT
  · obtain rfl := le_antisymm hx0 hx.1; simp
  · obtain rfl := le_antisymm hx.2 hxT
    rw [← weightTotal_eq_intervalIntegral w hT.le, div_self hW]
  · rfl

private lemma weightCDF_eq_clamped_div {w : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hW : weightTotal w T ≠ 0) (x : ℝ) :
    weightCDF w T x = (∫ t in (0 : ℝ)..max 0 (min T x), w t) / weightTotal w T := by
  have hmem : max (0 : ℝ) (min T x) ∈ Icc (0 : ℝ) T :=
    ⟨le_max_left 0 _, max_le hT.le (min_le_left T x)⟩
  rw [← weightCDF_eq_div_of_mem_Icc hT hW hmem]
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [min_eq_right (hx0.trans hT.le), max_eq_left hx0, weightCDF_of_nonpos w T hx0,
      weightCDF_zero]
  · rcases le_or_gt T x with hxT | hxT
    · rw [min_eq_left hxT, max_eq_right hT.le, weightCDF_of_le w hT hxT, weightCDF_self w hT]
    · rw [min_eq_right hxT.le, max_eq_right hx0.le]

/-- Under `0 < T`, continuity of `w` on `[0, T]`, and `0 < weightTotal w T`, `weightCDF w T` is
globally continuous on `ℝ`. -/
theorem continuous_weightCDF {w : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hw_cont : ContinuousOn w (Icc 0 T))
    (hW : 0 < weightTotal w T) : Continuous (weightCDF w T) := by
  rw [funext (weightCDF_eq_clamped_div hT hW.ne')]
  have hint : IntegrableOn w (uIcc (0 : ℝ) T) volume := by
    rw [uIcc_of_le hT.le]; exact hw_cont.integrableOn_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval hint
  have hclamp : Continuous (fun x : ℝ ↦ max (0 : ℝ) (min T x)) :=
    continuous_const.max (continuous_const.min continuous_id)
  refine (hprim.comp_continuous hclamp (fun x ↦ ?_)).div_const (weightTotal w T)
  rw [uIcc_of_le hT.le]
  exact ⟨le_max_left 0 _, max_le hT.le (min_le_left T x)⟩

/-- Under `0 < T`, continuity and nonnegativity of `w` on `[0, T]`, and `0 < weightTotal w T`,
`weightCDF w T` is monotone on `ℝ`. -/
theorem monotone_weightCDF {w : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hw_cont : ContinuousOn w (Icc 0 T))
    (hw_nonneg : ∀ x ∈ Icc 0 T, 0 ≤ w x) (hW : 0 < weightTotal w T) : Monotone (weightCDF w T) := by
  intro x₁ x₂ hx
  rw [weightCDF_eq_clamped_div hT hW.ne' x₁, weightCDF_eq_clamped_div hT hW.ne' x₂]
  set y₁ := max (0 : ℝ) (min T x₁)
  set y₂ := max (0 : ℝ) (min T x₂)
  have hy₁ : y₁ ∈ Icc (0 : ℝ) T := ⟨le_max_left 0 _, max_le hT.le (min_le_left T x₁)⟩
  have hy₂ : y₂ ∈ Icc (0 : ℝ) T := ⟨le_max_left 0 _, max_le hT.le (min_le_left T x₂)⟩
  have hy₁₂ : y₁ ≤ y₂ := max_le_max_left 0 (min_le_min_left T hx)
  refine div_le_div_of_nonneg_right ?_ hW.le
  have hint₁ : IntervalIntegrable w volume 0 y₁ :=
    (hw_cont.mono (by rw [uIcc_of_le hy₁.1]; exact Icc_subset_Icc_right hy₁.2)).intervalIntegrable
  have hint₂ : IntervalIntegrable w volume y₁ y₂ :=
    (hw_cont.mono (by rw [uIcc_of_le hy₁₂]; exact Icc_subset_Icc hy₁.1 hy₂.2)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hy₁₂
    (fun t ht ↦ hw_nonneg t ⟨hy₁.1.trans ht.1, ht.2.trans hy₂.2⟩))

/-- Generalized inverse-CDF quantile sampler on `[0, T]` associated with weight `w`, clamping `u`
to `[0, 1]` and returning `0` in degenerate cases `¬ (0 < T ∧ 0 < weightTotal w T)`. -/
noncomputable def quantileSample (w : ℝ → ℝ) (T u : ℝ) : ℝ :=
  if 0 < T ∧ 0 < weightTotal w T then
    let u' := max (0 : ℝ) (min 1 u)
    sInf {x ∈ Icc (0 : ℝ) T | u' ≤ weightCDF w T x}
  else 0

/-- Definitional unfolding of `quantileSample`. -/
theorem quantileSample_def (w : ℝ → ℝ) (T u : ℝ) :
    quantileSample w T u =
      if 0 < T ∧ 0 < weightTotal w T then
        let u' := max (0 : ℝ) (min 1 u)
        sInf {x ∈ Icc (0 : ℝ) T | u' ≤ weightCDF w T x}
      else 0 := by rfl

private lemma bddBelow_quantileSet (w : ℝ → ℝ) (T u' : ℝ) :
    BddBelow {x ∈ Icc (0 : ℝ) T | u' ≤ weightCDF w T x} := ⟨0, fun _ hx ↦ hx.1.1⟩

private lemma mem_quantileSet_self (w : ℝ → ℝ) {T u : ℝ} (hT : 0 < T) :
    T ∈ {x ∈ Icc (0 : ℝ) T | max (0 : ℝ) (min 1 u) ≤ weightCDF w T x} :=
  ⟨⟨hT.le, le_rfl⟩, by rw [weightCDF_self w hT]; exact max_le zero_le_one (min_le_left 1 u)⟩

@[simp, grind =]
theorem quantileSample_zero (w : ℝ → ℝ) (T : ℝ) : quantileSample w T 0 = 0 := by
  rw [quantileSample_def]
  split_ifs with h
  · dsimp only; rw [min_eq_right zero_le_one, max_self]
    have h0 : (0 : ℝ) ∈ {x ∈ Icc (0 : ℝ) T | 0 ≤ weightCDF w T x} :=
      ⟨⟨le_rfl, h.1.le⟩, by rw [weightCDF_zero]⟩
    exact le_antisymm (csInf_le (bddBelow_quantileSet w T 0) h0)
      (le_csInf ⟨0, h0⟩ (fun _ hx ↦ hx.1.1))
  · rfl

/-- Unconditionally for all `w : ℝ → ℝ`, `0 ≤ T`, and `u : ℝ`, `quantileSample w T u ∈ [0, T]`. -/
theorem quantileSample_mem_Icc (w : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) (u : ℝ) :
    quantileSample w T u ∈ Icc (0 : ℝ) T := by
  rw [quantileSample_def]
  split_ifs with h
  · have hT_mem := mem_quantileSet_self w (u := u) h.1
    exact ⟨le_csInf ⟨T, hT_mem⟩ (fun _ hx ↦ hx.1.1),
      csInf_le (bddBelow_quantileSet w T _) hT_mem⟩
  · exact ⟨le_rfl, hT⟩

/-- Unconditionally for all `w : ℝ → ℝ` and `T : ℝ`, `quantileSample w T` is monotone on `ℝ`. -/
theorem monotone_quantileSample (w : ℝ → ℝ) (T : ℝ) : Monotone (quantileSample w T) := by
  intro u₁ u₂ hu
  rw [quantileSample_def, quantileSample_def]
  split_ifs with h
  · have hu' : max (0 : ℝ) (min 1 u₁) ≤ max (0 : ℝ) (min 1 u₂) :=
      max_le_max_left 0 (min_le_min_left 1 hu)
    exact csInf_le_csInf (bddBelow_quantileSet w T _)
      ⟨T, mem_quantileSet_self w (u := u₂) h.1⟩ (fun x hx ↦ ⟨hx.1, hu'.trans hx.2⟩)
  · exact le_rfl

/-- Unconditionally for all `w : ℝ → ℝ` and `T : ℝ`, `quantileSample w T` is Borel-measurable. -/
theorem measurable_quantileSample (w : ℝ → ℝ) (T : ℝ) : Measurable (quantileSample w T) :=
  (monotone_quantileSample w T).measurable

/-- Right-inverse identity: for continuous `w` on `[0, T]` with `0 < T` and `0 < weightTotal w T`,
`weightCDF w T (quantileSample w T u) = u` for every `u ∈ [0, 1]`. -/
theorem weightCDF_quantileSample {w : ℝ → ℝ} {T u : ℝ} (hT : 0 < T)
    (hw_cont : ContinuousOn w (Icc 0 T)) (hW : 0 < weightTotal w T) (hu : u ∈ Icc (0 : ℝ) 1) :
    weightCDF w T (quantileSample w T u) = u := by
  have hu' : max (0 : ℝ) (min 1 u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
  have hq : quantileSample w T u = sInf {x ∈ Icc (0 : ℝ) T | u ≤ weightCDF w T x} := by
    rw [quantileSample_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hT, hW⟩ h)]; dsimp only; rw [hu']
  set S := {x ∈ Icc (0 : ℝ) T | u ≤ weightCDF w T x}
  have hcont : Continuous (weightCDF w T) := continuous_weightCDF hT hw_cont hW
  have hclosed : IsClosed S := isClosed_Icc.inter (isClosed_Ici.preimage hcont)
  have hT_mem : T ∈ S := ⟨⟨hT.le, le_rfl⟩, by rw [weightCDF_self w hT]; exact hu.2⟩
  have hmem : sInf S ∈ S := hclosed.csInf_mem ⟨T, hT_mem⟩ (bddBelow_quantileSet w T u)
  rw [hq]
  refine le_antisymm ?_ hmem.2
  by_contra hnotle
  have hlt : u < weightCDF w T (sInf S) := lt_of_not_ge hnotle
  have hu_mem : u ∈ Icc (weightCDF w T 0) (weightCDF w T (sInf S)) := by
    rw [weightCDF_zero]; exact ⟨hu.1, hlt.le⟩
  obtain ⟨y, hy_Icc, hy_eq⟩ := intermediate_value_Icc hmem.1.1 hcont.continuousOn hu_mem
  have hy_S : y ∈ S := ⟨⟨hy_Icc.1, hy_Icc.2.trans hmem.1.2⟩, hy_eq.ge⟩
  have hy_eq_sInf : y = sInf S :=
    le_antisymm hy_Icc.2 (csInf_le (bddBelow_quantileSet w T u) hy_S)
  rw [← hy_eq_sInf, hy_eq] at hlt
  exact lt_irrefl u hlt

/-- Exact Galois connection between `quantileSample w T` on `[0, 1]` and `weightCDF w T` on
`[0, T]`. -/
theorem quantileSample_le_iff {w : ℝ → ℝ} {T u b : ℝ} (hT : 0 < T)
    (hw_cont : ContinuousOn w (Icc 0 T)) (hw_nonneg : ∀ x ∈ Icc 0 T, 0 ≤ w x)
    (hW : 0 < weightTotal w T) (hu : u ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) T) :
    quantileSample w T u ≤ b ↔ u ≤ weightCDF w T b := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · rw [← weightCDF_quantileSample hT hw_cont hW hu]
    exact monotone_weightCDF hT hw_cont hw_nonneg hW hle
  · rw [quantileSample_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hT, hW⟩ h)]
    dsimp only; rw [min_eq_right hu.2, max_eq_right hu.1]
    exact csInf_le (bddBelow_quantileSet w T u) ⟨hb, hle⟩

private lemma lintegral_density_on_subset {w : ℝ → ℝ} {T : ℝ}
    (hw_cont : ContinuousOn w (Icc 0 T)) (hw_nonneg : ∀ x ∈ Icc 0 T, 0 ≤ w x)
    (hW : 0 < weightTotal w T) {s : Set ℝ} (hs_sub : s ⊆ Icc (0 : ℝ) T)
    (hs_meas : MeasurableSet s) :
    ∫⁻ x in s, ENNReal.ofReal (w x / weightTotal w T) =
      ENNReal.ofReal ((∫ x in s, w x) / weightTotal w T) := by
  have hint_div : Integrable (fun x ↦ w x / weightTotal w T) (volume.restrict s) :=
    (hw_cont.integrableOn_Icc.mono_set hs_sub).integrable.div_const (weightTotal w T)
  have hnn : 0 ≤ᵐ[volume.restrict s] fun x ↦ w x / weightTotal w T := by
    filter_upwards [ae_restrict_mem hs_meas] with x hx
    exact div_nonneg (hw_nonneg x (hs_sub hx)) hW.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint_div hnn, integral_div]

private lemma lintegral_density_Icc_eq_weightCDF {w : ℝ → ℝ} {T b : ℝ} (hT : 0 < T)
    (hw_cont : ContinuousOn w (Icc 0 T)) (hw_nonneg : ∀ x ∈ Icc 0 T, 0 ≤ w x)
    (hW : 0 < weightTotal w T) (hb : b ∈ Icc (0 : ℝ) T) :
    ∫⁻ x in Icc (0 : ℝ) b, ENNReal.ofReal (w x / weightTotal w T) =
      ENNReal.ofReal (weightCDF w T b) := by
  rw [lintegral_density_on_subset hw_cont hw_nonneg hW (Icc_subset_Icc_right hb.2)
    measurableSet_Icc, weightCDF_eq_div_of_mem_Icc hT hW.ne' hb,
    intervalIntegral.integral_of_le hb.1, integral_Icc_eq_integral_Ioc]

/-- Pushforward law of `quantileSample w T` under `unitIntervalMeasure`: the image measure equals
Lebesgue measure on `[0, T]` weighted by density `x ↦ ENNReal.ofReal (w x / weightTotal w T)`. -/
theorem map_quantileSample_unitIntervalMeasure {w : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hw_cont : ContinuousOn w (Icc 0 T)) (hw_nonneg : ∀ x ∈ Icc 0 T, 0 ≤ w x)
    (hW : 0 < weightTotal w T) :
    unitIntervalMeasure.map (quantileSample w T) =
      (volume.restrict (Icc (0 : ℝ) T)).withDensity
        (fun x ↦ ENNReal.ofReal (w x / weightTotal w T)) := by
  refine Measure.ext_of_Iic _ _ (fun b ↦ ?_)
  rw [Measure.map_apply (measurable_quantileSample w T) measurableSet_Iic,
    unitIntervalMeasure_apply (measurableSet_Iic.preimage (measurable_quantileSample w T)),
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  rcases lt_or_ge b 0 with hb0 | hb0
  · have hpre : (quantileSample w T ⁻¹' Iic b) ∩ Icc (0 : ℝ) 1 = ∅ := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, mem_empty_iff_false,
        iff_false, not_and]
      exact fun hle _ _ ↦
        absurd (hle.trans_lt hb0) (not_lt.mpr (quantileSample_mem_Icc w hT.le u).1)
    have hinter : Iic b ∩ Icc (0 : ℝ) T = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro hxb hx0 _; linarith
    rw [hpre, hinter, measure_empty, Measure.restrict_empty, lintegral_zero_measure]
  · rcases le_or_gt T b with hbT | hbT
    · have hpre : (quantileSample w T ⁻¹' Iic b) ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 :=
        inter_eq_right.mpr (fun u _ ↦ (quantileSample_mem_Icc w hT.le u).2.trans hbT)
      have hinter : Iic b ∩ Icc (0 : ℝ) T = Icc (0 : ℝ) T :=
        inter_eq_right.mpr (fun _ hx ↦ hx.2.trans hbT)
      rw [hpre, hinter, Real.volume_Icc, sub_zero,
        lintegral_density_Icc_eq_weightCDF hT hw_cont hw_nonneg hW ⟨hT.le, le_rfl⟩,
        weightCDF_self w hT]
    · have hb_mem : b ∈ Icc (0 : ℝ) T := ⟨hb0, hbT.le⟩
      have hcdf_le_one : weightCDF w T b ≤ 1 := by
        rw [← weightCDF_self w hT]; exact monotone_weightCDF hT hw_cont hw_nonneg hW hbT.le
      have hpre :
          (quantileSample w T ⁻¹' Iic b) ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) (weightCDF w T b) := by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc]
        refine ⟨fun ⟨hqle, hu0, hu1⟩ ↦
          ⟨hu0, (quantileSample_le_iff hT hw_cont hw_nonneg hW ⟨hu0, hu1⟩ hb_mem).mp hqle⟩, ?_⟩
        rintro ⟨hu0, hule⟩
        have hu1 : u ≤ 1 := hule.trans hcdf_le_one
        exact ⟨(quantileSample_le_iff hT hw_cont hw_nonneg hW ⟨hu0, hu1⟩ hb_mem).mpr hule,
          hu0, hu1⟩
      have hinter : Iic b ∩ Icc (0 : ℝ) T = Icc (0 : ℝ) b := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun ⟨hxb, hx0, _⟩ ↦ ⟨hx0, hxb⟩, fun ⟨hx0, hxb⟩ ↦ ⟨hxb, hx0, hxb.trans hbT.le⟩⟩
      rw [hpre, hinter, Real.volume_Icc, sub_zero,
        lintegral_density_Icc_eq_weightCDF hT hw_cont hw_nonneg hW hb_mem]

/-- Single-sample hit probability identity: for any measurable set `G ⊆ [0, T]`, the uniform
measure of `{u ∈ [0, 1] | quantileSample w T u ∈ G}` equals `(∫ x in G, w x) / weightTotal w T`. -/
theorem unitIntervalMeasure_real_quantileSample_mem {w : ℝ → ℝ} {T : ℝ} {G : Set ℝ}
    (hT : 0 < T) (hw_cont : ContinuousOn w (Icc 0 T)) (hw_nonneg : ∀ x ∈ Icc 0 T, 0 ≤ w x)
    (hW : 0 < weightTotal w T) (hG_sub : G ⊆ Icc (0 : ℝ) T) (hG_meas : MeasurableSet G) :
    unitIntervalMeasure.real {u : ℝ | quantileSample w T u ∈ G} =
      (∫ x in G, w x) / weightTotal w T := by
  have hpre : {u : ℝ | quantileSample w T u ∈ G} = quantileSample w T ⁻¹' G := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply (measurable_quantileSample w T) hG_meas,
    map_quantileSample_unitIntervalMeasure hT hw_cont hw_nonneg hW, withDensity_apply _ hG_meas,
    Measure.restrict_restrict hG_meas, inter_eq_left.mpr hG_sub,
    lintegral_density_on_subset hw_cont hw_nonneg hW hG_sub hG_meas]
  exact ENNReal.toReal_ofReal
    (div_nonneg (setIntegral_nonneg hG_meas (fun x hx ↦ hw_nonneg x (hG_sub hx))) hW.le)

end QuantileSampler

/-! ### 3. Multi-Sample Hit Probability Lower Bounds on `[0, 1]^N` -/

section MultiSampleHitBound

/-- Decomposition of `weightTotal w T` across a measurable subset `G ⊆ [0, T]` and `[0, T] \ G`. -/
theorem weightTotal_eq_add_diff {w : ℝ → ℝ} {T : ℝ} {G : Set ℝ}
    (hw_cont : ContinuousOn w (Icc 0 T)) (hG_sub : G ⊆ Icc (0 : ℝ) T)
    (hG_meas : MeasurableSet G) :
    weightTotal w T = (∫ x in G, w x) + ∫ x in Icc (0 : ℝ) T \ G, w x := by
  have hint : IntegrableOn w (Icc (0 : ℝ) T) volume := hw_cont.integrableOn_Icc
  have hunion : G ∪ (Icc (0 : ℝ) T \ G) = Icc (0 : ℝ) T := union_sdiff_cancel hG_sub
  rw [weightTotal_def, ← setIntegral_union disjoint_sdiff_self_right
    (measurableSet_Icc.diff hG_meas) (hint.mono_set hG_sub) (hint.mono_set sdiff_subset), hunion]

/-- If `w` is continuous and nonnegative on `[0, T]` and `1 ≤ ∫ x in G, w x` on a measurable subset
`G ⊆ [0, T]`, then `1 ≤ weightTotal w T`. -/
theorem one_le_weightTotal {w : ℝ → ℝ} {T : ℝ} {G : Set ℝ}
    (hw_cont : ContinuousOn w (Icc 0 T)) (hw_nonneg : ∀ x ∈ Icc 0 T, 0 ≤ w x)
    (hG_sub : G ⊆ Icc (0 : ℝ) T) (hG_meas : MeasurableSet G) (hG_lower : 1 ≤ ∫ x in G, w x) :
    1 ≤ weightTotal w T := by
  rw [weightTotal_eq_add_diff hw_cont hG_sub hG_meas]
  have hdiff : 0 ≤ ∫ x in Icc (0 : ℝ) T \ G, w x :=
    setIntegral_nonneg (measurableSet_Icc.diff hG_meas) (fun x hx ↦ hw_nonneg x hx.1)
  linarith

/-- Positivity of `weightTotal w T` when `1 ≤ ∫ x in G, w x` for measurable `G ⊆ [0, T]`. -/
theorem weightTotal_pos_of_one_le_setIntegral {w : ℝ → ℝ} {T : ℝ} {G : Set ℝ}
    (hw_cont : ContinuousOn w (Icc 0 T)) (hw_nonneg : ∀ x ∈ Icc 0 T, 0 ≤ w x)
    (hG_sub : G ⊆ Icc (0 : ℝ) T) (hG_meas : MeasurableSet G) (hG_lower : 1 ≤ ∫ x in G, w x) :
    0 < weightTotal w T :=
  lt_of_lt_of_le zero_lt_one (one_le_weightTotal hw_cont hw_nonneg hG_sub hG_meas hG_lower)

/-- For any measurable target set `G ⊆ ℝ`, the event that at least one of `N` quantile samples hits
`G` is measurable on `Fin N → ℝ`. -/
theorem measurableSet_exists_quantileSample_mem (w : ℝ → ℝ) (T : ℝ) (N : ℕ) {G : Set ℝ}
    (hG_meas : MeasurableSet G) :
    MeasurableSet {ω : Fin N → ℝ | ∃ i : Fin N, quantileSample w T (ω i) ∈ G} := by
  have heq : {ω : Fin N → ℝ | ∃ i : Fin N, quantileSample w T (ω i) ∈ G} =
      ⋃ i : Fin N, (fun ω : Fin N → ℝ ↦ quantileSample w T (ω i)) ⁻¹' G := by ext ω; simp
  rw [heq]
  exact MeasurableSet.iUnion (fun i ↦
    hG_meas.preimage ((measurable_quantileSample w T).comp (measurable_pi_apply i)))

/-- Exact `N`-sample hit probability formula on `[0, 1]^N`: for any measurable set `G ⊆ ℝ`, the
probability that at least one of `N` independent samples hits `G` equals
`1 - (1 - unitIntervalMeasure.real {u | quantileSample w T u ∈ G}) ^ N`. -/
theorem uniformCubeMeasure_real_exists_quantileSample_mem (w : ℝ → ℝ) (T : ℝ) (N : ℕ) {G : Set ℝ}
    (hG_meas : MeasurableSet G) :
    (uniformCubeMeasure N).real {ω : Fin N → ℝ | ∃ i : Fin N, quantileSample w T (ω i) ∈ G} =
      1 - (1 - unitIntervalMeasure.real {u : ℝ | quantileSample w T u ∈ G}) ^ N := by
  set H : Set ℝ := {u : ℝ | quantileSample w T u ∈ G}
  set Hit : Set (Fin N → ℝ) := {ω : Fin N → ℝ | ∃ i : Fin N, quantileSample w T (ω i) ∈ G}
  have hH_meas : MeasurableSet H := hG_meas.preimage (measurable_quantileSample w T)
  have hHit_meas : MeasurableSet Hit := measurableSet_exists_quantileSample_mem w T N hG_meas
  have hcompl_eq : Hitᶜ = univ.pi (fun _ : Fin N ↦ Hᶜ) := by ext ω; simp [Hit, H]
  have hHit_compl_real :
      (uniformCubeMeasure N).real Hitᶜ = (1 - unitIntervalMeasure.real H) ^ N := by
    rw [hcompl_eq, measureReal_def, uniformCubeMeasure_pi, Finset.prod_const, Finset.card_fin,
      ENNReal.toReal_pow, ← measureReal_def, probReal_compl_eq_one_sub hH_meas]
  have hsum := probReal_add_probReal_compl (μ := uniformCubeMeasure N) hHit_meas
  linarith

/-- Independent `N`-sample importance-sampling hit bound: if `0 < T`, `w` is continuous and
nonnegative on `[0, T]`, `G ⊆ [0, T]` is measurable with `1 ≤ ∫ x in G, w x` and
`∫ x in [0, T] \ G, w x ≤ 2 * T`, and `(1 + 2 * T) * Real.log 2 ≤ N`, then `N` independent
quantile samples hit `G` with probability at least `1 / 2`. -/
theorem uniformCubeMeasure_exists_hit_ge_half {w : ℝ → ℝ} {T : ℝ} {G : Set ℝ} {N : ℕ}
    (hT : 0 < T) (hw_cont : ContinuousOn w (Icc 0 T)) (hw_nonneg : ∀ x ∈ Icc 0 T, 0 ≤ w x)
    (hG_sub : G ⊆ Icc (0 : ℝ) T) (hG_meas : MeasurableSet G)
    (hG_lower : 1 ≤ ∫ x in G, w x) (hG_compl : ∫ x in Icc (0 : ℝ) T \ G, w x ≤ 2 * T)
    (hN : (1 + 2 * T) * Real.log 2 ≤ (N : ℝ)) :
    (1 / 2 : ℝ) ≤
      (uniformCubeMeasure N).real {ω : Fin N → ℝ | ∃ i : Fin N, quantileSample w T (ω i) ∈ G} := by
  have hW_pos : 0 < weightTotal w T :=
    weightTotal_pos_of_one_le_setIntegral hw_cont hw_nonneg hG_sub hG_meas hG_lower
  have hW_eq := weightTotal_eq_add_diff hw_cont hG_sub hG_meas
  have hB_nn : 0 ≤ ∫ x in Icc (0 : ℝ) T \ G, w x :=
    setIntegral_nonneg (measurableSet_Icc.diff hG_meas) (fun x hx ↦ hw_nonneg x hx.1)
  set p := unitIntervalMeasure.real {u : ℝ | quantileSample w T u ∈ G}
  have hp_eq : p = (∫ x in G, w x) / weightTotal w T :=
    unitIntervalMeasure_real_quantileSample_mem hT hw_cont hw_nonneg hW_pos hG_sub hG_meas
  have h12T_pos : 0 < 1 + 2 * T := by linarith
  have hp_ge : 1 / (1 + 2 * T) ≤ p := by rw [hp_eq, div_le_div_iff₀ h12T_pos hW_pos]; nlinarith
  have hp_le_one : p ≤ 1 := by rw [hp_eq, div_le_one hW_pos]; linarith
  have h_sub_le : 1 - p ≤ Real.exp (-(1 / (1 + 2 * T))) :=
    (sub_le_sub_left hp_ge 1).trans (Real.one_sub_le_exp_neg (1 / (1 + 2 * T)))
  have h_pow_le : (1 - p) ^ N ≤ Real.exp (-((N : ℝ) / (1 + 2 * T))) := by
    calc
      (1 - p) ^ N ≤ (Real.exp (-(1 / (1 + 2 * T)))) ^ N :=
        pow_le_pow_left₀ (sub_nonneg.mpr hp_le_one) h_sub_le N
      _ = Real.exp ((N : ℝ) * (-(1 / (1 + 2 * T)))) := (Real.exp_nat_mul _ N).symm
      _ = Real.exp (-((N : ℝ) / (1 + 2 * T))) := by ring_nf
  have h_log_le : Real.log 2 ≤ (N : ℝ) / (1 + 2 * T) := by rwa [le_div_iff₀ h12T_pos, mul_comm]
  have h_exp_le : Real.exp (-((N : ℝ) / (1 + 2 * T))) ≤ 1 / 2 := by
    calc
      Real.exp (-((N : ℝ) / (1 + 2 * T))) ≤ Real.exp (-Real.log 2) :=
        Real.exp_le_exp.mpr (neg_le_neg h_log_le)
      _ = (Real.exp (Real.log 2))⁻¹ := Real.exp_neg (Real.log 2)
      _ = 1 / 2 := by rw [Real.exp_log zero_lt_two]; norm_num
  rw [uniformCubeMeasure_real_exists_quantileSample_mem w T N hG_meas]
  linarith

/-- Specialization of the `N`-sample hit lower bound to `T = 2 / ε` and
`N = Nat.ceil ((1 + 4 / ε) * Real.log 2)` for `0 < ε`. -/
theorem uniformCubeMeasure_exists_hit_ge_half_two_div {w : ℝ → ℝ} {ε : ℝ} {G : Set ℝ}
    (hε : 0 < ε) (hw_cont : ContinuousOn w (Icc 0 (2 / ε)))
    (hw_nonneg : ∀ x ∈ Icc 0 (2 / ε), 0 ≤ w x) (hG_sub : G ⊆ Icc (0 : ℝ) (2 / ε))
    (hG_meas : MeasurableSet G) (hG_lower : 1 ≤ ∫ x in G, w x)
    (hG_compl : ∫ x in Icc (0 : ℝ) (2 / ε) \ G, w x ≤ 4 / ε) :
    (1 / 2 : ℝ) ≤
      (uniformCubeMeasure (Nat.ceil ((1 + 4 / ε) * Real.log 2))).real
        {ω : Fin (Nat.ceil ((1 + 4 / ε) * Real.log 2)) → ℝ |
          ∃ i, quantileSample w (2 / ε) (ω i) ∈ G} := by
  have h2T : 2 * (2 / ε) = 4 / ε := by ring
  refine uniformCubeMeasure_exists_hit_ge_half (div_pos zero_lt_two hε) hw_cont hw_nonneg hG_sub
    hG_meas hG_lower (by rwa [h2T]) ?_
  rw [h2T]
  exact Nat.le_ceil _

end MultiSampleHitBound

end Papers.arxiv_2610_16295
