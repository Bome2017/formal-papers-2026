module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs, "The
   Liouville property for entire local minimizers from the space $BV_{\mathrm{loc}}(\R^2,\R^N)$
   of variational integrals with linear growth", arXiv:2610.14321,
   https://arxiv.org/abs/2610.14321. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.14321/README.md.
-/

public import PaperLib.Analysis.BoundedDeformation.LebesgueDecomposition
public import PaperLib.Analysis.BoundedDeformation.StrainMeasure
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2610_14321.Integrand
public import Papers.arxiv_2610_14321.MeasureHelpers
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

import PaperLib.Analysis.BoundedDeformation.Operations
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# `BV_loc(ℝ², ℝᴺ)` Decomposition, Relaxed Variational Functional, and Entire Local Minimizers

This module defines the local bounded variation space `MemBVLoc`, the distributional gradient
measure `gradMeasure`, its absolutely continuous and singular parts `acGrad`, `globalAcGrad`,
`singularGrad`, `singularGradVar`, and `singularPolar` with restriction compatibility across
nested open sets, the relaxed variational functional `relaxedEnergy`, and `IsEntireLocalMinimizer`
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.14321».MemBVLoc`: local bounded variation space on `ℝ²` with values in `ℝᴺ`.
* `Papers.«arxiv-2610.14321».gradMeasure`, `acGrad`, `globalAcGrad`, `singularGrad`,
  `singularGradVar`, `singularPolar`: Lebesgue–Radon–Nikodym and polar decompositions of `∇u`.
* `Papers.«arxiv-2610.14321».relaxedEnergy`, `Papers.«arxiv-2610.14321».IsEntireLocalMinimizer`:
  the relaxed variational functional `Ĵ[u, Ω]` and entire local minimizers.

## Source correspondence

Read against `main.tex`: Equations `(1.7)`–`(1.9)` and Definition
`1.1`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2610_14321

/-! ### Section 3: Vector-Valued `BV_loc(ℝ², ℝᴺ)` and Lebesgue–Polar Decomposition -/

section BVLocDecomposition

theorem measurableEmbedding_opens_inclusion
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω₁ ≤ Ω₂) :
    MeasurableEmbedding (Set.inclusion hΩ) :=
  ⟨Set.inclusion_injective hΩ,
    Continuous.measurable (continuous_induced_rng.mpr continuous_subtype_val),
    fun s hs ↦ by
      have h1 := (MeasurableEmbedding.subtype_coe Ω₁.isOpen.measurableSet).measurableSet_image.2 hs
      exact (MeasurableEmbedding.subtype_coe Ω₂.isOpen.measurableSet).measurableSet_image.1
        (by rwa [← Set.image_comp])⟩

private lemma exists_pos_ball_superset {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ R : ℝ, 0 < R ∧ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R := by
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
  exact ⟨max R 1, by positivity, fun x hx ↦ Metric.mem_ball.2
    ((Metric.mem_ball.1 (hR hx)).trans_le (le_max_left R 1))⟩

private lemma variation_withDensityᵥ_of_eq {α : Type*} [MeasurableSpace α] {N n : ℕ}
    (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ))
    {ν : Measure α} {H : α → Matrix (Fin N) (Fin n) ℝ} (hH : Integrable H ν)
    (hμ : μ = ν.withDensityᵥ H) :
    μ.variation = ν.withDensity (fun x ↦ ‖H x‖ₑ) := by
  obtain rfl := hμ
  exact Measure.variation_withDensityᵥ hH

private lemma measurable_matrixRnDeriv {α : Type*} [MeasurableSpace α] {N n : ℕ}
    (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) (ν : Measure α) :
    Measurable (matrixRnDeriv μ ν) :=
  measurable_pi_iff.2 fun _ ↦ measurable_pi_iff.2 fun _ ↦ SignedMeasure.measurable_rnDeriv _ _

private lemma integrable_finset_sum_measure {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {ν : Measure α}
    (t : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ t, Integrable (f i) ν) :
    Integrable (∑ i ∈ t, f i) ν := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma integrable_matrixRnDeriv {α : Type*} [MeasurableSpace α] {N n : ℕ}
    (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) (ν : Measure α) :
    Integrable (matrixRnDeriv μ ν) ν := by
  classical
  have hdecomp : matrixRnDeriv μ ν = ∑ j : Fin N, ∑ k : Fin n,
      fun x : α ↦ ((μ.matrixEntry j k).rnDeriv ν x) • Matrix.single j k (1 : ℝ) := by
    ext x j k
    simp only [matrixRnDeriv_apply, Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.single_apply, mul_ite, mul_one, mul_zero, ite_and]
    simp [Finset.sum_ite_eq']
  rw [hdecomp]
  exact integrable_finset_sum_measure Finset.univ _ fun j _ ↦
    integrable_finset_sum_measure Finset.univ _ fun k _ ↦
      (SignedMeasure.integrable_rnDeriv (μ.matrixEntry j k) ν).smul_const _

/-- Pullback of a vector measure along a measurable embedding `ι : α → β`. -/
@[expose] noncomputable def comapVectorMeasure {α β M : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace M] [AddCommMonoid M]
    {ι : α → β} (hι : MeasurableEmbedding ι) (μ : VectorMeasure β M) : VectorMeasure α M where
  measureOf' s := by
    classical
    exact if MeasurableSet s then μ (ι '' s) else 0
  empty' := by simp
  not_measurable' s hs := by simp [hs]
  m_iUnion' f hf hd := by
    classical
    have h := μ.m_iUnion (fun i ↦ hι.measurableSet_image.2 (hf i))
      (fun i j hij ↦ Set.disjoint_image_of_injective hι.injective (hd hij))
    rw [Set.image_iUnion]
    simpa [hf, MeasurableSet.iUnion hf] using h

private lemma comapVectorMeasure_apply {α β M : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace M] [AddCommMonoid M]
    {ι : α → β} (hι : MeasurableEmbedding ι) (μ : VectorMeasure β M)
    {s : Set α} (hs : MeasurableSet s) :
    comapVectorMeasure hι μ s = μ (ι '' s) := by
  classical
  simp [comapVectorMeasure, hs]

private lemma matrixEntry_comapVectorMeasure {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {N n : ℕ}
    {ι : α → β} (hι : MeasurableEmbedding ι)
    (μ : VectorMeasure β (Matrix (Fin N) (Fin n) ℝ)) (j : Fin N) (k : Fin n) :
    (comapVectorMeasure hι μ).matrixEntry j k = comapVectorMeasure hι (μ.matrixEntry j k) := by
  ext s hs
  rw [VectorMeasure.matrixEntry_apply, comapVectorMeasure_apply hι μ hs,
    comapVectorMeasure_apply hι (μ.matrixEntry j k) hs, VectorMeasure.matrixEntry_apply]

private lemma matrixTranspose_comapVectorMeasure {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {N n : ℕ}
    {ι : α → β} (hι : MeasurableEmbedding ι)
    (μ : VectorMeasure β (Matrix (Fin N) (Fin n) ℝ)) :
    (comapVectorMeasure hι μ).matrixTranspose = comapVectorMeasure hι μ.matrixTranspose := by
  ext s
  by_cases hs : MeasurableSet s
  · simp [VectorMeasure.matrixTranspose_apply, comapVectorMeasure_apply hι _ hs]
  · simp [VectorMeasure.not_measurable _ hs]

private lemma map_comapVectorMeasure {α β M : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace M] [AddCommMonoid M]
    {ι : α → β} (hι : MeasurableEmbedding ι) (μ : VectorMeasure β M) :
    (comapVectorMeasure hι μ).map ι = μ.restrict (Set.range ι) := by
  ext s hs
  rw [VectorMeasure.map_apply _ hι.measurable hs,
    VectorMeasure.restrict_apply μ hι.measurableSet_range hs,
    comapVectorMeasure_apply hι μ (hι.measurable hs), Set.image_preimage_eq_inter_range]

private lemma variation_comapVectorMeasure {α β M : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup M]
    {ι : α → β} (hι : MeasurableEmbedding ι) (μ : VectorMeasure β M) :
    (comapVectorMeasure hι μ).variation = μ.variation.comap ι := by
  ext s hs
  rw [hι.comap_apply,
    ← Set.inter_eq_left.2 (Set.image_subset_range ι s),
    ← Measure.restrict_apply (hι.measurableSet_image.2 hs),
    ← VectorMeasure.variation_restrict hι.measurableSet_range,
    ← map_comapVectorMeasure hι μ, hι.variation_map,
    Measure.map_apply hι.measurable (hι.measurableSet_image.2 hs),
    Set.preimage_image_eq _ hι.injective]

private lemma setIntegral_comap_eq {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : α → β} (hι : MeasurableEmbedding ι)
    (ν : Measure β) (f : β → E) {s : Set α} (hs : MeasurableSet s) :
    ∫ x in s, f (ι x) ∂(ν.comap ι) = ∫ y in ι '' s, f y ∂ν := by
  have h1 : ∫ y in ι '' s, f y ∂((ν.comap ι).map ι) = ∫ x in s, f (ι x) ∂(ν.comap ι) := by
    rw [hι.setIntegral_map, Set.preimage_image_eq s hι.injective]
  rw [← h1, hι.map_comap ν, Measure.restrict_restrict (hι.measurableSet_image.2 hs),
    Set.inter_eq_left.2 (Set.image_subset_range ι s)]

private lemma hasDistributionalDeriv_mono {N : ℕ} {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω₁ ≤ Ω₂) {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    {Du : VectorMeasure Ω₂ (Matrix (Fin N) (Fin 2) ℝ)}
    (h : MeasureTheory.HasDistributionalDeriv Ω₂ u Du) :
    MeasureTheory.HasDistributionalDeriv Ω₁ u
      (comapVectorMeasure (measurableEmbedding_opens_inclusion hΩ) Du) := by
  let ι : Ω₁ → Ω₂ := Set.inclusion hΩ
  have hι : MeasurableEmbedding ι := measurableEmbedding_opens_inclusion hΩ
  obtain ⟨hu_int, hu_ibp⟩ := MeasureTheory.hasDistributionalDeriv_def.1 h
  refine MeasureTheory.hasDistributionalDeriv_def.2 ⟨hu_int.mono_set hΩ, fun φ k j ↦ ?_⟩
  let φ₂ : 𝓓^{1}(Ω₂, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ⟩
  have hlhs :
      ∫ x in Ω₁, u x k *
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j 1) =
        ∫ x in Ω₂, u x k *
          lineDeriv ℝ (φ₂ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j 1) := by
    rw [← integral_indicator Ω₁.isOpen.measurableSet, ← integral_indicator Ω₂.isOpen.measurableSet]
    congr 1 with x
    by_cases hx₁ : x ∈ Ω₁
    · simp only [indicator_of_mem hx₁, indicator_of_mem (hΩ hx₁)]; rfl
    · have hld : lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j 1) =
          0 := by
        have hev := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hx₁ (φ.tsupport_subset hm)
        rw [(φ.contDiff.differentiable one_ne_zero x).lineDeriv_eq_fderiv,
          hev.fderiv_eq, fderiv_zero]; simp
      rw [indicator_of_notMem hx₁]
      by_cases hx₂ : x ∈ Ω₂ <;> simp [hx₂, φ₂, hld]
  have hrhs :
      ∫ᵛ x : Ω₁, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; (comapVectorMeasure hι Du).matrixEntry k j] =
        ∫ᵛ y : Ω₂, φ₂ y ∂[ContinuousLinearMap.mul ℝ ℝ; Du.matrixEntry k j] := by
    let σ : SignedMeasure Ω₂ := Du.matrixEntry k j
    change _ = ∫ᵛ y : Ω₂, φ₂ y ∂[ContinuousLinearMap.mul ℝ ℝ; σ]
    rw [matrixEntry_comapVectorMeasure hι Du k j]
    have hint₂ : σ.Integrable (fun y : Ω₂ ↦ φ₂ y) := by
      obtain ⟨C, hC⟩ := φ₂.continuous.bounded_above_of_compact_support φ₂.hasCompactSupport
      exact Integrable.of_bound (φ₂.continuous.comp continuous_subtype_val).aestronglyMeasurable
        C (ae_of_all _ fun y ↦ hC y.1)
    have hmap_int :
        ∫ᵛ y : Ω₂, φ₂ y ∂[ContinuousLinearMap.mul ℝ ℝ; σ.restrict (Set.range ι)] =
          ∫ᵛ x : Ω₁, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; comapVectorMeasure hι σ] := by
      rw [← map_comapVectorMeasure hι σ]
      exact hι.integral_map_vectorMeasure (f := fun y : Ω₂ ↦ φ₂ y)
    have hcompl :
        ∫ᵛ y : Ω₂, φ₂ y ∂[ContinuousLinearMap.mul ℝ ℝ; σ.restrict (Set.range ι)ᶜ] = 0 := by
      have hae : (fun y : Ω₂ ↦ φ₂ y) =ᵐ[(σ.restrict (Set.range ι)ᶜ).variation]
          fun _ ↦ (0 : ℝ) := by
        rw [VectorMeasure.variation_restrict hι.measurableSet_range.compl]
        exact (ae_restrict_iff' hι.measurableSet_range.compl).2 (Eventually.of_forall fun y hy ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hy ⟨⟨y.1, φ.tsupport_subset hm⟩, rfl⟩)
      rw [VectorMeasure.integral_congr_ae hae, VectorMeasure.integral_zero]
    rw [← hmap_int]
    conv_rhs => rw [(σ.restrict_add_restrict_compl hι.measurableSet_range).symm]
    have hle₁ : (σ.restrict (Set.range ι)).variation ≤ σ.variation := by
      rw [VectorMeasure.variation_restrict hι.measurableSet_range]
      exact Measure.restrict_le_self
    have hle₂ : (σ.restrict (Set.range ι)ᶜ).variation ≤ σ.variation := by
      rw [VectorMeasure.variation_restrict hι.measurableSet_range.compl]
      exact Measure.restrict_le_self
    rw [VectorMeasure.integral_add_vectorMeasure (hint₂.mono_measure hle₁)
      (hint₂.mono_measure hle₂), hcompl, add_zero]
  rw [hlhs, hrhs, hu_ibp φ₂ k j]

private lemma hasDistributionalDeriv_const {N : ℕ} (c : EuclideanSpace ℝ (Fin N))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    MeasureTheory.HasDistributionalDeriv Ω (fun _ ↦ c) 0 := by
  refine MeasureTheory.hasDistributionalDeriv_def.2
    ⟨integrableOn_const (hs := hΩ.measure_lt_top.ne), fun φ k j ↦ ?_⟩
  simp only [VectorMeasure.matrixEntry_zero]
  have hzero_int :
      ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; (0 : SignedMeasure Ω)] = 0 :=
    VectorMeasure.integral_eq_zero_of_ae
      (Filter.eventuallyEq_iff_exists_mem.2
        ⟨∅, by simp [VectorMeasure.variation_zero], fun _ hx ↦ False.elim hx⟩)
  rw [hzero_int, neg_zero]
  have hline : ∀ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j 1) =
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j 1) :=
    fun x ↦ (φ.contDiff.differentiable one_ne_zero x).lineDeriv_eq_fderiv
  simp_rw [hline]
  have hset :
      ∫ x in Ω, fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j 1) = 0 := by
    have h0 : ∫ x : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j 1) = 0 :=
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
        (φ.contDiff.of_le (by norm_num)) φ.hasCompactSupport (EuclideanSpace.single j 1)
    have hset_eq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j 1)) =
        ∫ x : EuclideanSpace ℝ (Fin 2),
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j 1) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hev := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hx (φ.tsupport_subset hm)
      rw [hev.fderiv_eq, fderiv_zero]; simp
    exact hset_eq.trans h0
  rw [integral_const_mul, hset, mul_zero]

/-- A vector-valued function `u : ℝ² → ℝᴺ` belongs to `BV_loc(ℝ², ℝᴺ)` if its restriction to every
bounded open subset `Ω ⊂ ℝ²` has finite total variation (`MeasureTheory.MemBVVec Ω u`). -/
@[expose] def MemBVLoc {N : ℕ} (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
    Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) → MeasureTheory.MemBVVec Ω u

/-- Definitional equality expanding `MemBVLoc u`. -/
theorem memBVLoc_def {N : ℕ} (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    MemBVLoc u = (∀ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) → MeasureTheory.MemBVVec Ω u) := rfl

/-- Characterization of `BV_loc(ℝ², ℝᴺ)` via open balls `Metric.ball 0 R` for `R > 0`. -/
theorem memBVLoc_iff_ball {N : ℕ} (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    MemBVLoc u ↔
      ∀ R : ℝ, 0 < R → MeasureTheory.MemBVVec ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ u := by
  refine ⟨fun hu R _ ↦ hu ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ Metric.isBounded_ball,
    fun hball Ω hΩ ↦ ?_⟩
  obtain ⟨R, hRpos, hsub⟩ := exists_pos_ball_superset hΩ
  exact (hasDistributionalDeriv_mono hsub (hball R hRpos).hasDistributionalDeriv).memBVVec

namespace MemBVLoc

variable {N : ℕ} {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}

/-- Every `u ∈ BV_loc(ℝ², ℝᴺ)` belongs to `BV(Ω; ℝᴺ)` on each bounded open set `Ω`. -/
theorem memBVVec (hu : MemBVLoc u) {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    MeasureTheory.MemBVVec Ω u := hu Ω hΩ

/-- Every `u ∈ BV_loc(ℝ², ℝᴺ)` is integrable on each bounded open set `Ω`. -/
theorem integrableOn (hu : MemBVLoc u) {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    IntegrableOn u Ω volume := (hu Ω hΩ).integrableOn

/-- The zero function belongs to `BV_loc(ℝ², ℝᴺ)`. -/
@[simp]
theorem zero : MemBVLoc (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :=
  fun Ω _ ↦ MeasureTheory.MemBVVec.zero Ω

/-- Closure of `BV_loc(ℝ², ℝᴺ)` under addition. -/
theorem add (hu : MemBVLoc u) (hv : MemBVLoc v) : MemBVLoc (u + v) :=
  fun Ω hΩ ↦ (hu Ω hΩ).add (hv Ω hΩ)

/-- Closure of `BV_loc(ℝ², ℝᴺ)` under negation. -/
theorem neg (hu : MemBVLoc u) : MemBVLoc (-u) := fun Ω hΩ ↦ (hu Ω hΩ).neg

/-- Closure of `BV_loc(ℝ², ℝᴺ)` under subtraction. -/
theorem sub (hu : MemBVLoc u) (hv : MemBVLoc v) : MemBVLoc (u - v) :=
  fun Ω hΩ ↦ (hu Ω hΩ).sub (hv Ω hΩ)

/-- Closure of `BV_loc(ℝ², ℝᴺ)` under scalar multiplication. -/
theorem smul (c : ℝ) (hu : MemBVLoc u) : MemBVLoc (c • u) := fun Ω hΩ ↦ (hu Ω hΩ).smul c

/-- Every constant function belongs to `BV_loc(ℝ², ℝᴺ)`. -/
theorem const (c : EuclideanSpace ℝ (Fin N)) : MemBVLoc (fun _ ↦ c) :=
  fun Ω hΩ ↦ (hasDistributionalDeriv_const c Ω hΩ).memBVVec

/-- Invariance of `BV_loc(ℝ², ℝᴺ)` under `volume`-almost-everywhere equality. -/
theorem congr_ae (hu : MemBVLoc u) (huv : u =ᵐ[volume] v) : MemBVLoc v :=
  fun Ω hΩ ↦ (hu Ω hΩ).congr_ae (ae_restrict_of_ae huv)

end MemBVLoc

/-- The `(2 × N)`-matrix-valued distributional gradient measure `∇u` on an open set `Ω ⊂ ℝ²`. -/
@[expose] noncomputable def gradMeasure {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    VectorMeasure Ω (Matrix (Fin 2) (Fin N) ℝ) :=
  (MeasureTheory.distributionalDeriv Ω u).matrixTranspose

/-- Definitional equality expanding `gradMeasure Ω u`. -/
theorem gradMeasure_def {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    gradMeasure Ω u = (MeasureTheory.distributionalDeriv Ω u).matrixTranspose := rfl

/-- The absolutely continuous Radon–Nikodym gradient density `∇ᵃu : ℝ² → ℝ^{2 × N}` of
`gradMeasure Ω u` with respect to `volumeΩ Ω`, extended by `0` outside `Ω`. -/
@[expose] noncomputable def acGrad {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin N) ℝ := by
  classical
  exact if hx : x ∈ Ω then matrixRnDeriv (gradMeasure Ω u) (MeasureTheory.volumeΩ Ω) ⟨x, hx⟩ else 0

/-- Definitional equality expanding `acGrad Ω u x`. -/
theorem acGrad_def {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin 2)) :
    acGrad Ω u x =
      let _ := Classical.propDecidable (x ∈ Ω)
      if hx : x ∈ Ω then
        matrixRnDeriv (gradMeasure Ω u) (MeasureTheory.volumeΩ Ω) ⟨x, hx⟩
      else 0 := rfl

/-- Outside `Ω`, `acGrad Ω u` vanishes identically. -/
@[simp]
theorem acGrad_of_notMem {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ Ω) : acGrad Ω u x = 0 := by
  classical simp [acGrad_def, hx]

/-- Entrywise evaluation of `acGrad Ω u` at interior points `x : Ω`. -/
@[simp, grind =]
theorem acGrad_coe_apply {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) (x : Ω) (j : Fin 2) (k : Fin N) :
    acGrad Ω u x.1 j k =
      ((gradMeasure Ω u).matrixEntry j k).rnDeriv (MeasureTheory.volumeΩ Ω) x := by
  classical simp [acGrad_def, x.2]

/-- Open ball of radius `m + 1` centered at the origin in `ℝ²`. -/
@[expose] noncomputable def ballOpens (m : ℕ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 (m + 1 : ℝ), Metric.isOpen_ball⟩

/-- Definitional equality expanding `ballOpens m`. -/
theorem ballOpens_def (m : ℕ) :
    ballOpens m = ⟨Metric.ball 0 (m + 1 : ℝ), Metric.isOpen_ball⟩ := rfl

/-- Membership criterion for `ballOpens m`. -/
@[simp]
theorem mem_ballOpens_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ballOpens m ↔ ‖x‖ < (m : ℝ) + 1 := by
  simp [ballOpens, Metric.mem_ball, dist_zero_right]

private lemma mem_ballOpens_floor (x : EuclideanSpace ℝ (Fin 2)) : x ∈ ballOpens ⌊‖x‖⌋₊ :=
  mem_ballOpens_iff.2 (Nat.lt_floor_add_one ‖x‖)

/-- Global Lebesgue-density representative `∇ᵃu : ℝ² → ℝ^{2 × N}` assembled across exhausted
centered open balls. -/
@[expose] noncomputable def globalAcGrad {N : ℕ}
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin N) ℝ :=
  acGrad (ballOpens ⌊‖x‖⌋₊) u x

/-- Definitional equality expanding `globalAcGrad u x`. -/
theorem globalAcGrad_def {N : ℕ} (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin 2)) :
    globalAcGrad u x = acGrad (ballOpens ⌊‖x‖⌋₊) u x := rfl

/-- The singular part `∇ˢu` of `gradMeasure Ω u` with respect to `volumeΩ Ω`. -/
@[expose] noncomputable def singularGrad {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    VectorMeasure Ω (Matrix (Fin 2) (Fin N) ℝ) :=
  matrixSingularPart (gradMeasure Ω u) (MeasureTheory.volumeΩ Ω)

/-- Definitional equality expanding `singularGrad Ω u`. -/
theorem singularGrad_def {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    singularGrad Ω u = matrixSingularPart (gradMeasure Ω u) (MeasureTheory.volumeΩ Ω) := rfl

/-- Coordinate signed measure extraction on `singularGrad Ω u`. -/
@[simp]
theorem matrixEntry_singularGrad {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) (j : Fin 2) (k : Fin N) :
    (singularGrad Ω u).matrixEntry j k =
      ((gradMeasure Ω u).matrixEntry j k).singularPart (MeasureTheory.volumeΩ Ω) :=
  matrixEntry_matrixSingularPart (gradMeasure Ω u) (MeasureTheory.volumeΩ Ω) j k

/-- The total variation measure `|∇ˢu|` of `singularGrad Ω u` on `Ω`. -/
@[expose] noncomputable def singularGradVar {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) : Measure Ω :=
  (singularGrad Ω u).variation

/-- Definitional equality expanding `singularGradVar Ω u`. -/
theorem singularGradVar_def {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    singularGradVar Ω u = (singularGrad Ω u).variation := rfl

private lemma isFiniteMeasure_finset_sum {α ι : Type*} [MeasurableSpace α]
    (t : Finset ι) (m : ι → Measure α) (hm : ∀ i ∈ t, IsFiniteMeasure (m i)) :
    IsFiniteMeasure (∑ i ∈ t, m i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; infer_instance
  | insert a t ha ih =>
      refine ⟨?_⟩
      rw [Finset.sum_insert ha, add_apply]
      exact ENNReal.add_lt_top.2
        ⟨@measure_lt_top _ _ _ (hm a (Finset.mem_insert_self a t)) Set.univ,
          @measure_lt_top _ _ _ (ih fun x hx ↦ hm x (Finset.mem_insert_of_mem hx)) Set.univ⟩

/-- `singularGradVar Ω u` is a finite measure on `Ω`. -/
instance instIsFiniteMeasureSingularGradVar {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    IsFiniteMeasure (singularGradVar Ω u) := by
  let μBound : Measure Ω := ∑ j : Fin 2, ∑ k : Fin N,
    ‖VectorMeasure.singleMatrixCLM (N := 2) (n := N) j k‖₊ •
      (((gradMeasure Ω u).matrixEntry j k).singularPart (MeasureTheory.volumeΩ Ω)).variation
  have hle : singularGradVar Ω u ≤ μBound := by
    rw [singularGradVar_def, singularGrad_def, matrixSingularPart_def]
    exact (VectorMeasure.variation_finsetSum_le Finset.univ _).trans
      (Finset.sum_le_sum fun j _ ↦ (VectorMeasure.variation_finsetSum_le Finset.univ _).trans
        (Finset.sum_le_sum fun k _ ↦ VectorMeasure.variation_mapRangeL_le _ _))
  have : IsFiniteMeasure μBound :=
    isFiniteMeasure_finset_sum Finset.univ _ fun j _ ↦
      isFiniteMeasure_finset_sum Finset.univ _ fun k _ ↦ inferInstance
  exact isFiniteMeasure_of_le μBound hle

/-- Polar Radon–Nikodym density `∇ˢu / |∇ˢu| : Ω → ℝ^{2 × N}` of `singularGrad Ω u` with respect to
its Frobenius total variation `singularGradVar Ω u`. -/
@[expose] noncomputable def singularPolar {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N))
    (x : Ω) : Matrix (Fin 2) (Fin N) ℝ :=
  matrixRnDeriv (singularGrad Ω u) (singularGradVar Ω u) x

/-- Definitional equality expanding `singularPolar Ω u x`. -/
theorem singularPolar_def {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) (x : Ω) :
    singularPolar Ω u x = matrixRnDeriv (singularGrad Ω u) (singularGradVar Ω u) x := rfl

/-- Entrywise evaluation of `singularPolar Ω u`. -/
@[simp, grind =]
theorem singularPolar_apply {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) (x : Ω) (j : Fin 2) (k : Fin N) :
    singularPolar Ω u x j k =
      ((singularGrad Ω u).matrixEntry j k).rnDeriv (singularGradVar Ω u) x := rfl

/-- Measurability of `acGrad Ω u` on `ℝ²`. -/
@[fun_prop]
theorem measurable_acGrad {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) : Measurable (acGrad Ω u) := by
  have hin : Measurable (fun x : Ω ↦ acGrad Ω u x.1) := by
    have heq : (fun x : Ω ↦ acGrad Ω u x.1) =
        matrixRnDeriv (gradMeasure Ω u) (MeasureTheory.volumeΩ Ω) := by
      ext x j k; simp
    rw [heq]; exact measurable_matrixRnDeriv _ _
  have hcomb : acGrad Ω u = Function.extend Subtype.val (fun x : Ω ↦ acGrad Ω u x.1) 0 := by
    ext x j k
    by_cases hx : x ∈ Ω
    · simp [Subtype.val_injective.extend_apply (fun x : Ω ↦ acGrad Ω u x.1) 0 ⟨x, hx⟩]
    · rw [acGrad_of_notMem Ω u hx,
        Function.extend_apply' _ _ _ (fun ⟨y, hy⟩ ↦ hx (hy ▸ y.2))]
      rfl
  rw [hcomb]
  exact (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet).measurable_extend
    hin measurable_const

/-- Measurability of `globalAcGrad u` on `ℝ²`. -/
@[fun_prop]
theorem measurable_globalAcGrad {N : ℕ} (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    Measurable (globalAcGrad u) := by
  refine measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun k ↦ measurable_of_Ioi fun r ↦ ?_
  have hpre : (fun x : EuclideanSpace ℝ (Fin 2) ↦ globalAcGrad u x j k) ⁻¹' Ioi r =
      ⋃ m : ℕ, {x | ⌊‖x‖⌋₊ = m} ∩ {x | acGrad (ballOpens m) u x j k ∈ Ioi r} := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_inter_iff, mem_ofPred_eq, globalAcGrad_def]
    exact ⟨fun hx ↦ ⟨⌊‖x‖⌋₊, rfl, hx⟩, fun ⟨m, hm, hx⟩ ↦ hm ▸ hx⟩
  rw [hpre]
  have hfloor : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⌊‖x‖⌋₊) :=
    Nat.floor_mono.measurable.comp continuous_norm.measurable
  refine MeasurableSet.iUnion fun m ↦
    (MeasurableSet.preimage (measurableSet_singleton m) hfloor).inter ?_
  exact ((measurable_pi_iff.1 ((measurable_pi_iff.1 (measurable_acGrad (ballOpens m) u)) j)) k)
    measurableSet_Ioi

private lemma integrable_acGrad_volumeΩ {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    Integrable (fun x : Ω ↦ acGrad Ω u x.1) (MeasureTheory.volumeΩ Ω) :=
  (integrable_matrixRnDeriv (gradMeasure Ω u) (MeasureTheory.volumeΩ Ω)).congr
    (Eventually.of_forall fun x ↦ by ext j k; simp)

/-- Integrability of `acGrad Ω u` on `Ω` with respect to Lebesgue measure. -/
theorem integrableOn_acGrad {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    IntegrableOn (acGrad Ω u) Ω volume := by
  have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
    MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
  rw [IntegrableOn, ← MeasureTheory.map_subtype_val_volumeΩ Ω]
  exact hincl.integrable_map_iff.2 (integrable_acGrad_volumeΩ Ω u)

/-- Lebesgue decomposition of `gradMeasure Ω u` into its absolutely continuous part `acGrad Ω u`
and singular part `singularGrad Ω u`. -/
theorem gradMeasure_eq_add {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    gradMeasure Ω u =
      (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ acGrad Ω u x.1) + singularGrad Ω u := by
  let w : VectorMeasure Ω (Matrix (Fin 2) (Fin N) ℝ) :=
    (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ acGrad Ω u x.1)
  have hw : gradMeasure Ω u = w + singularGrad Ω u := by
    have hint := integrable_acGrad_volumeΩ Ω u
    refine VectorMeasure.ext_matrixEntry fun j k ↦ ?_
    rw [VectorMeasure.matrixEntry_add,
      show w.matrixEntry j k =
          (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ acGrad Ω u x.1 j k)
        from VectorMeasure.matrixEntry_withDensityᵥ hint j k,
      matrixEntry_singularGrad]
    simp_rw [acGrad_coe_apply]
    rw [add_comm]
    exact (((gradMeasure Ω u).matrixEntry j k).singularPart_add_withDensity_rnDeriv_eq
      (MeasureTheory.volumeΩ Ω)).symm
  exact hw

/-- Measurability of `singularPolar Ω u` on `Ω`. -/
@[fun_prop]
theorem measurable_singularPolar {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    Measurable (singularPolar Ω u) :=
  measurable_matrixRnDeriv (singularGrad Ω u) (singularGradVar Ω u)

/-- Integrability of `singularPolar Ω u` with respect to `singularGradVar Ω u`. -/
theorem integrable_singularPolar {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    Integrable (singularPolar Ω u) (singularGradVar Ω u) :=
  integrable_matrixRnDeriv (singularGrad Ω u) (singularGradVar Ω u)

/-- Polar reconstruction `∇ˢu = (∇ˢu / |∇ˢu|) |∇ˢu|`. -/
theorem singularGrad_eq_withDensityᵥ {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    singularGrad Ω u = (singularGradVar Ω u).withDensityᵥ (singularPolar Ω u) := by
  have hint := integrable_singularPolar Ω u
  refine VectorMeasure.ext_matrixEntry fun j k ↦ ?_
  have hw : ((singularGradVar Ω u).withDensityᵥ (singularPolar Ω u) :
      VectorMeasure Ω (Matrix (Fin 2) (Fin N) ℝ)).matrixEntry j k =
      (singularGradVar Ω u).withDensityᵥ (fun x ↦ singularPolar Ω u x j k) :=
    VectorMeasure.matrixEntry_withDensityᵥ hint j k
  rw [hw]
  simp_rw [singularPolar_apply]
  exact (SignedMeasure.withDensityᵥ_rnDeriv_eq_of_variation
    ((singularGrad Ω u).matrixEntry j k) (singularGradVar Ω u)
    (Measure.absolutelyContinuous_of_le
      (VectorMeasure.variation_matrixEntry_le (singularGrad Ω u) j k))).symm

/-- The polar density `singularPolar Ω u` has unit Frobenius norm `singularGradVar Ω u`-almost
everywhere on `Ω`. -/
theorem ae_norm_singularPolar_eq_one {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    ∀ᵐ x ∂singularGradVar Ω u, ‖singularPolar Ω u x‖ = 1 := by
  have hvar : (singularGradVar Ω u).withDensity (fun x ↦ ‖singularPolar Ω u x‖ₑ) =
      (singularGradVar Ω u).withDensity 1 := by
    rw [← variation_withDensityᵥ_of_eq (singularGrad Ω u) (integrable_singularPolar Ω u)
      (singularGrad_eq_withDensityᵥ Ω u), ← singularGradVar_def, withDensity_one]
  have hae := (withDensity_eq_iff_of_sigmaFinite
    (integrable_singularPolar Ω u).aestronglyMeasurable.eNorm measurable_const.aemeasurable).1 hvar
  filter_upwards [hae] with x hx
  simpa using congrArg ENNReal.toReal hx

/-- Mutual singularity of `singularGradVar Ω u` with respect to `volumeΩ Ω`. -/
theorem mutuallySingular_singularGradVar {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    singularGradVar Ω u ⟂ₘ MeasureTheory.volumeΩ Ω := by
  have hvar_le : singularGradVar Ω u ≤ ∑ j : Fin 2, ∑ k : Fin N,
      (((gradMeasure Ω u).matrixEntry j k).singularPart (MeasureTheory.volumeΩ Ω)).variation := by
    rw [singularGradVar_def, singularGrad_def, matrixSingularPart_def]
    refine (VectorMeasure.variation_finsetSum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      (VectorMeasure.variation_finsetSum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
    refine VectorMeasure.variation_le_of_forall_eNorm_le fun s _ ↦ ?_
    rw [VectorMeasure.mapRangeL_apply, VectorMeasure.singleMatrixCLM_apply]
    set c := (((gradMeasure Ω u).matrixEntry j k).singularPart (MeasureTheory.volumeΩ Ω)) s
    exact (ofReal_norm _).symm.trans_le ((ENNReal.ofReal_le_ofReal
      (norm_matrix_single_eq j k c).le).trans
      ((ofReal_norm _).trans_le (VectorMeasure.eNorm_measure_le_variation _ s)))
  have hfin_sing : ∀ {ι : Type} (t : Finset ι) (m : ι → Measure Ω),
      (∀ i ∈ t, m i ⟂ₘ MeasureTheory.volumeΩ Ω) → (∑ i ∈ t, m i) ⟂ₘ MeasureTheory.volumeΩ Ω := by
    classical
    intro ι t m hm
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        exact (hm a (Finset.mem_insert_self a t)).add_left
          (ih fun x hx ↦ hm x (Finset.mem_insert_of_mem hx))
  have hsum_sing := hfin_sing Finset.univ _ fun j _ ↦ hfin_sing Finset.univ _ fun k _ ↦ by
    have hs := SignedMeasure.mutuallySingular_singularPart
      ((gradMeasure Ω u).matrixEntry j k) (MeasureTheory.volumeΩ Ω)
    rwa [SignedMeasure.mutuallySingular_ennreal_iff, SignedMeasure.totalVariation_eq_variation,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at hs
  exact hsum_sing.mono hvar_le le_rfl

/-- Mutual singularity of the pushforward `(singularGradVar Ω u).map Subtype.val` with respect to
Lebesgue measure on `ℝ²`. -/
theorem mutuallySingular_map_singularGradVar {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    (singularGradVar Ω u).map Subtype.val ⟂ₘ volume := by
  obtain ⟨S, hS_meas, hS_var, hS_vol⟩ := mutuallySingular_singularGradVar Ω u
  have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
    MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
  have hN_meas : MeasurableSet (Subtype.val '' Sᶜ) := hincl.measurableSet_image.2 hS_meas.compl
  refine ⟨(Subtype.val '' Sᶜ)ᶜ, hN_meas.compl, ?_, ?_⟩
  · rw [Measure.map_apply hincl.measurable hN_meas.compl, Set.preimage_compl,
      Set.preimage_image_eq _ hincl.injective, compl_compl]
    exact hS_var
  · have hcomap : (volume : Measure (EuclideanSpace ℝ (Fin 2))).comap Subtype.val Sᶜ =
        volume (Subtype.val '' Sᶜ) := hincl.comap_apply volume Sᶜ
    rw [compl_compl, ← hcomap]
    simpa only [MeasureTheory.volumeΩ_def] using hS_vol

/-! #### Restriction compatibility across nested bounded open sets -/

private lemma volumeΩ_comap_inclusion {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω₁ ≤ Ω₂) :
    (MeasureTheory.volumeΩ Ω₂).comap (Set.inclusion hΩ) = MeasureTheory.volumeΩ Ω₁ := by
  have hincl₁ : MeasurableEmbedding (Subtype.val : Ω₁ → EuclideanSpace ℝ (Fin 2)) :=
    MeasurableEmbedding.subtype_coe Ω₁.isOpen.measurableSet
  have hincl₂ : MeasurableEmbedding (Subtype.val : Ω₂ → EuclideanSpace ℝ (Fin 2)) :=
    MeasurableEmbedding.subtype_coe Ω₂.isOpen.measurableSet
  have hι := measurableEmbedding_opens_inclusion hΩ
  ext s hs
  rw [MeasureTheory.volumeΩ_def, MeasureTheory.volumeΩ_def, hι.comap_apply,
    hincl₂.comap_apply, hincl₁.comap_apply, ← Set.image_comp]
  rfl

private lemma mutuallySingular_comap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ι : α → β} (hι : MeasurableEmbedding ι) {μ ν : Measure β} (h : μ ⟂ₘ ν) :
    μ.comap ι ⟂ₘ ν.comap ι := by
  obtain ⟨S, hS_meas, hSμ, hSν⟩ := h
  refine ⟨ι ⁻¹' S, hι.measurable hS_meas, ?_, ?_⟩
  · rw [hι.comap_apply]; exact measure_mono_null (Set.image_preimage_subset ι S) hSμ
  · rw [← Set.preimage_compl, hι.comap_apply]
    exact measure_mono_null (Set.image_preimage_subset ι Sᶜ) hSν

/-- Restriction compatibility of `gradMeasure` under open inclusion `Ω₁ ≤ Ω₂`. -/
theorem gradMeasure_eq_comap_of_le {N : ℕ} {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω₁ ≤ Ω₂) {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : MeasureTheory.MemBVVec Ω₂ u) :
    gradMeasure Ω₁ u =
      comapVectorMeasure (measurableEmbedding_opens_inclusion hΩ) (gradMeasure Ω₂ u) := by
  rw [gradMeasure_def, gradMeasure_def, ← matrixTranspose_comapVectorMeasure]
  congr 1
  exact MeasureTheory.distributionalDeriv_eq
    (hasDistributionalDeriv_mono hΩ hu.hasDistributionalDeriv)

/-- Pushforward restriction identity for `gradMeasure` under open inclusion `Ω₁ ≤ Ω₂`. -/
theorem map_gradMeasure_eq_restrict {N : ℕ} {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω₁ ≤ Ω₂) {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : MeasureTheory.MemBVVec Ω₂ u) :
    (gradMeasure Ω₁ u).map (Set.inclusion hΩ) =
      (gradMeasure Ω₂ u).restrict (Set.range (Set.inclusion hΩ)) := by
  rw [gradMeasure_eq_comap_of_le hΩ hu, map_comapVectorMeasure]

private lemma entry_decomposition_of_le {N : ℕ} {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω₁ ≤ Ω₂) {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : MeasureTheory.MemBVVec Ω₂ u) (j : Fin 2) (k : Fin N) :
    ((gradMeasure Ω₁ u).matrixEntry j k).rnDeriv (MeasureTheory.volumeΩ Ω₁) =ᵐ[
        MeasureTheory.volumeΩ Ω₁]
        (fun x : Ω₁ ↦ acGrad Ω₂ u (Set.inclusion hΩ x) j k) ∧
      ((gradMeasure Ω₁ u).matrixEntry j k).singularPart (MeasureTheory.volumeΩ Ω₁) =
        comapVectorMeasure (measurableEmbedding_opens_inclusion hΩ)
          (((gradMeasure Ω₂ u).matrixEntry j k).singularPart (MeasureTheory.volumeΩ Ω₂)) := by
  let ι : Ω₁ → Ω₂ := Set.inclusion hΩ
  have hι : MeasurableEmbedding ι := measurableEmbedding_opens_inclusion hΩ
  let σ₂ : SignedMeasure Ω₂ := (gradMeasure Ω₂ u).matrixEntry j k
  let f₂ : Ω₂ → ℝ := σ₂.rnDeriv (MeasureTheory.volumeΩ Ω₂)
  let s₂ : SignedMeasure Ω₂ := σ₂.singularPart (MeasureTheory.volumeΩ Ω₂)
  let f₁ : Ω₁ → ℝ := fun x ↦ f₂ (ι x)
  let s₁ : SignedMeasure Ω₁ := comapVectorMeasure hι s₂
  have hf₂_int : Integrable f₂ (MeasureTheory.volumeΩ Ω₂) := SignedMeasure.integrable_rnDeriv _ _
  have hf₁_int : Integrable f₁ (MeasureTheory.volumeΩ Ω₁) := by
    rw [← volumeΩ_comap_inclusion hΩ]
    change Integrable (f₂ ∘ ι) ((MeasureTheory.volumeΩ Ω₂).comap ι)
    rw [← hι.integrable_map_iff, hι.map_comap]; exact hf₂_int.restrict
  have hs₁_sing : s₁ ⟂ᵥ (MeasureTheory.volumeΩ Ω₁).toENNRealVectorMeasure := by
    rw [SignedMeasure.mutuallySingular_ennreal_iff, SignedMeasure.totalVariation_eq_variation,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure, variation_comapVectorMeasure hι s₂,
      ← volumeΩ_comap_inclusion hΩ]
    have hs₂ := SignedMeasure.mutuallySingular_singularPart σ₂ (MeasureTheory.volumeΩ Ω₂)
    rw [SignedMeasure.mutuallySingular_ennreal_iff, SignedMeasure.totalVariation_eq_variation,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at hs₂
    exact mutuallySingular_comap hι hs₂
  have hsum :
      (gradMeasure Ω₁ u).matrixEntry j k = s₁ + (MeasureTheory.volumeΩ Ω₁).withDensityᵥ f₁ := by
    ext A hA
    rw [gradMeasure_eq_comap_of_le hΩ hu, matrixEntry_comapVectorMeasure,
      comapVectorMeasure_apply hι σ₂ hA, add_apply,
      comapVectorMeasure_apply hι s₂ hA, withDensityᵥ_apply hf₁_int hA,
      ← volumeΩ_comap_inclusion hΩ, setIntegral_comap_eq hι (MeasureTheory.volumeΩ Ω₂) f₂ hA,
      ← withDensityᵥ_apply (μ := MeasureTheory.volumeΩ Ω₂) hf₂_int (hι.measurableSet_image.2 hA),
      ← add_apply, σ₂.singularPart_add_withDensity_rnDeriv_eq (MeasureTheory.volumeΩ Ω₂)]
  refine ⟨?_, (SignedMeasure.eq_singularPart s₁ f₁ hs₁_sing hsum).symm⟩
  filter_upwards [SignedMeasure.eq_rnDeriv s₁ f₁ hf₁_int hs₁_sing hsum] with x hx
  change ((gradMeasure Ω₁ u).matrixEntry j k).rnDeriv (MeasureTheory.volumeΩ Ω₁) x =
    acGrad Ω₂ u (Set.inclusion hΩ x).1 j k
  rw [acGrad_coe_apply]; exact hx.symm

/-- Restriction compatibility of `acGrad` under open inclusion `Ω₁ ≤ Ω₂`. -/
theorem acGrad_ae_eq_of_le {N : ℕ} {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω₁ ≤ Ω₂)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} (hu : MeasureTheory.MemBVVec Ω₂ u) :
    acGrad Ω₁ u =ᵐ[volume.restrict Ω₁] acGrad Ω₂ u := by
  have hall : ∀ᵐ x : Ω₁ ∂MeasureTheory.volumeΩ Ω₁,
      ∀ (j : Fin 2) (k : Fin N), acGrad Ω₁ u x.1 j k = acGrad Ω₂ u (Set.inclusion hΩ x) j k :=
    eventually_all.2 fun j ↦ eventually_all.2 fun k ↦ by
      filter_upwards [(entry_decomposition_of_le hΩ hu j k).1] with x hx
      rw [acGrad_coe_apply]; exact hx
  have hincl : MeasurableEmbedding (Subtype.val : Ω₁ → EuclideanSpace ℝ (Fin 2)) :=
    MeasurableEmbedding.subtype_coe Ω₁.isOpen.measurableSet
  rw [← MeasureTheory.map_subtype_val_volumeΩ Ω₁, Filter.EventuallyEq]
  refine hincl.ae_map_iff.2 ?_
  filter_upwards [hall] with x hx; ext j k; exact hx j k

/-- Restriction compatibility of `singularGrad` under open inclusion `Ω₁ ≤ Ω₂`. -/
theorem singularGrad_eq_comap_of_le {N : ℕ} {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω₁ ≤ Ω₂) {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : MeasureTheory.MemBVVec Ω₂ u) :
    singularGrad Ω₁ u =
      comapVectorMeasure (measurableEmbedding_opens_inclusion hΩ) (singularGrad Ω₂ u) := by
  refine VectorMeasure.ext_matrixEntry fun j k ↦ ?_
  rw [matrixEntry_comapVectorMeasure, matrixEntry_singularGrad, matrixEntry_singularGrad]
  exact (entry_decomposition_of_le hΩ hu j k).2

/-- Pushforward restriction identity for `singularGrad` under open inclusion `Ω₁ ≤ Ω₂`. -/
theorem map_singularGrad_eq_restrict {N : ℕ} {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω₁ ≤ Ω₂) {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : MeasureTheory.MemBVVec Ω₂ u) :
    (singularGrad Ω₁ u).map (Set.inclusion hΩ) =
      (singularGrad Ω₂ u).restrict (Set.range (Set.inclusion hΩ)) := by
  rw [singularGrad_eq_comap_of_le hΩ hu, map_comapVectorMeasure]

/-- Restriction compatibility of `singularGradVar` under open inclusion `Ω₁ ≤ Ω₂`. -/
theorem singularGradVar_eq_comap_of_le {N : ℕ} {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω₁ ≤ Ω₂) {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : MeasureTheory.MemBVVec Ω₂ u) :
    singularGradVar Ω₁ u = (singularGradVar Ω₂ u).comap (Set.inclusion hΩ) := by
  rw [singularGradVar_def, singularGradVar_def, singularGrad_eq_comap_of_le hΩ hu,
    variation_comapVectorMeasure]

/-- Pushforward restriction identity for `singularGradVar` under open inclusion `Ω₁ ≤ Ω₂`. -/
theorem map_singularGradVar_eq_restrict {N : ℕ} {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω₁ ≤ Ω₂) {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : MeasureTheory.MemBVVec Ω₂ u) :
    (singularGradVar Ω₁ u).map (Set.inclusion hΩ) =
      (singularGradVar Ω₂ u).restrict (Set.range (Set.inclusion hΩ)) := by
  rw [singularGradVar_eq_comap_of_le hΩ hu, (measurableEmbedding_opens_inclusion hΩ).map_comap]

/-- Measure of measurable images under `singularGradVar` across open inclusions `Ω₁ ≤ Ω₂`. -/
theorem singularGradVar_image_of_le {N : ℕ} {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω₁ ≤ Ω₂) {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : MeasureTheory.MemBVVec Ω₂ u)
    (s : Set Ω₁) : singularGradVar Ω₁ u s = singularGradVar Ω₂ u (Set.inclusion hΩ '' s) := by
  rw [singularGradVar_eq_comap_of_le hΩ hu, (measurableEmbedding_opens_inclusion hΩ).comap_apply]

/-- Restriction compatibility of `singularPolar` under open inclusion `Ω₁ ≤ Ω₂`. -/
theorem singularPolar_ae_eq_of_le {N : ℕ} {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω₁ ≤ Ω₂) {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : MeasureTheory.MemBVVec Ω₂ u) :
    ∀ᵐ x ∂singularGradVar Ω₁ u,
      singularPolar Ω₁ u x = singularPolar Ω₂ u (Set.inclusion hΩ x) := by
  let ι : Ω₁ → Ω₂ := Set.inclusion hΩ
  have hι : MeasurableEmbedding ι := measurableEmbedding_opens_inclusion hΩ
  have hentry : ∀ (j : Fin 2) (k : Fin N),
      ∀ᵐ x ∂singularGradVar Ω₁ u, singularPolar Ω₁ u x j k = singularPolar Ω₂ u (ι x) j k := by
    intro j k
    let p₂ : Ω₁ → ℝ := fun x ↦ singularPolar Ω₂ u (ι x) j k
    have hp₂_int : Integrable p₂ (singularGradVar Ω₁ u) := by
      rw [singularGradVar_eq_comap_of_le hΩ hu]
      change Integrable ((fun y ↦ singularPolar Ω₂ u y j k) ∘ ι) ((singularGradVar Ω₂ u).comap ι)
      rw [← hι.integrable_map_iff, hι.map_comap]
      exact (SignedMeasure.integrable_rnDeriv ((singularGrad Ω₂ u).matrixEntry j k)
        (singularGradVar Ω₂ u)).restrict
    have hwith : (singularGradVar Ω₁ u).withDensityᵥ p₂ = (singularGrad Ω₁ u).matrixEntry j k := by
      ext A hA
      rw [withDensityᵥ_apply hp₂_int hA, singularGrad_eq_comap_of_le hΩ hu,
        matrixEntry_comapVectorMeasure, comapVectorMeasure_apply hι _ hA,
        singularGradVar_eq_comap_of_le hΩ hu,
        setIntegral_comap_eq hι (singularGradVar Ω₂ u) (fun y ↦ singularPolar Ω₂ u y j k) hA]
      simp_rw [singularPolar_apply]
      rw [← withDensityᵥ_apply (μ := singularGradVar Ω₂ u)
        (SignedMeasure.integrable_rnDeriv ((singularGrad Ω₂ u).matrixEntry j k)
          (singularGradVar Ω₂ u)) (hι.measurableSet_image.2 hA)]
      congr 1
      exact SignedMeasure.withDensityᵥ_rnDeriv_eq_of_variation
        ((singularGrad Ω₂ u).matrixEntry j k) (singularGradVar Ω₂ u)
        (Measure.absolutelyContinuous_of_le
          (VectorMeasure.variation_matrixEntry_le (singularGrad Ω₂ u) j k))
    filter_upwards [SignedMeasure.eq_rnDeriv 0 p₂ hp₂_int VectorMeasure.MutuallySingular.zero_left
      (by rw [zero_add, hwith])] with x hx
    exact hx.symm
  filter_upwards [eventually_all.2 fun j ↦ eventually_all.2 fun k ↦ hentry j k] with x hx
  ext j k; exact hx j k

/-- On every bounded open set `Ω`, `globalAcGrad u` agrees `volume`-almost everywhere on `Ω`
with `acGrad Ω u` whenever `u ∈ BV_loc(ℝ², ℝᴺ)`. -/
theorem globalAcGrad_ae_eq_acGrad {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} (hu : MemBVLoc u) :
    globalAcGrad u =ᵐ[volume.restrict Ω] acGrad Ω u := by
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
  let M : ℕ := ⌊max R 0⌋₊
  have hΩM : Ω ≤ ballOpens M := fun x hx ↦ by
    have hxR : ‖x‖ < R := by simpa [Metric.mem_ball] using hR hx
    have hlt : ‖x‖ < (M + 1 : ℝ) :=
      lt_of_lt_of_le (lt_of_lt_of_le hxR (le_max_left R 0)) (Nat.lt_floor_add_one _).le
    simpa [ballOpens, Metric.mem_ball] using hlt
  have hae_piece : ∀ m : ℕ,
      ∀ᵐ x ∂volume, x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ {y | ⌊‖y‖⌋₊ = m} →
        globalAcGrad u x = acGrad Ω u x := fun m ↦ by
    let K := max M m
    have hΩK : Ω ≤ ballOpens K := hΩM.trans fun x hx ↦ by
      rw [ballOpens, Opens.mem_mk, Metric.mem_ball, dist_zero_right] at hx ⊢
      exact lt_of_lt_of_le hx (by exact_mod_cast Nat.add_le_add_right (le_max_left M m) 1)
    have hmK : ballOpens m ≤ ballOpens K := fun x hx ↦ by
      rw [ballOpens, Opens.mem_mk, Metric.mem_ball, dist_zero_right] at hx ⊢
      exact lt_of_lt_of_le hx (by exact_mod_cast Nat.add_le_add_right (le_max_right M m) 1)
    have h1 := (ae_restrict_iff' Ω.isOpen.measurableSet).1
      (acGrad_ae_eq_of_le hΩK (hu (ballOpens K) Metric.isBounded_ball))
    have h2 := (ae_restrict_iff' (ballOpens m).isOpen.measurableSet).1
      (acGrad_ae_eq_of_le hmK (hu (ballOpens K) Metric.isBounded_ball))
    filter_upwards [h1, h2] with x hx1 hx2 ⟨hxΩ, hxm⟩
    rw [globalAcGrad_def, hxm, hx2 (hxm ▸ mem_ballOpens_floor x), ← hx1 hxΩ]
  rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [ae_all_iff.2 hae_piece] with x hx hxΩ
  exact hx ⌊‖x‖⌋₊ ⟨hxΩ, rfl⟩

/-- On every bounded open set `Ω`, `globalAcGrad u` is integrable on `Ω` whenever
`u ∈ BV_loc(ℝ², ℝᴺ)`. -/
theorem integrableOn_globalAcGrad {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} (hu : MemBVLoc u) :
    IntegrableOn (globalAcGrad u) Ω volume :=
  (integrableOn_acGrad Ω u).congr_fun_ae (globalAcGrad_ae_eq_acGrad hΩ hu).symm

end BVLocDecomposition

/-! ### Section 4: Relaxed Variational Functional and Entire Local Minimizers -/

section RelaxedFunctional

/-- The relaxed variational functional
`Ĵ[u, Ω] = ∫_Ω f(∇ᵃu) dx + ∫_Ω f_∞(∇ˢu / |∇ˢu|) d|∇ˢu|`. -/
@[expose] noncomputable def relaxedEnergy {N : ℕ} (f : Matrix (Fin 2) (Fin N) ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) : ℝ :=
  (∫ x in Ω, f (acGrad Ω u x)) +
    ∫ x : Ω, recessionIntegrand f (singularPolar Ω u x) ∂(singularGradVar Ω u)

/-- Definitional equality expanding `relaxedEnergy f Ω u`. -/
theorem relaxedEnergy_def {N : ℕ} (f : Matrix (Fin 2) (Fin N) ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    relaxedEnergy f Ω u =
      (∫ x in Ω, f (acGrad Ω u x)) +
        ∫ x : Ω, recessionIntegrand f (singularPolar Ω u x) ∂(singularGradVar Ω u) := rfl

/-- Nonnegativity of `relaxedEnergy f Ω u` for any admissible integrand `f`. -/
theorem relaxedEnergy_nonneg {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [hf : IsAdmissibleIntegrand f] (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    0 ≤ relaxedEnergy f Ω u :=
  add_nonneg (integral_nonneg fun x ↦ hf.nonneg (acGrad Ω u x))
    (integral_nonneg fun x ↦ recessionIntegrand_nonneg (singularPolar Ω u x))

/-- Integrability of `x ↦ f (acGrad Ω u x)` on bounded open sets `Ω`. -/
theorem integrableOn_comp_acGrad {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [hf : IsAdmissibleIntegrand f] {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    IntegrableOn (fun x ↦ f (acGrad Ω u x)) Ω volume := by
  obtain ⟨_, _, _, _, A, _, B, _, hgrowth⟩ := hf.linearGrowth
  refine (((integrableOn_acGrad Ω u).norm.const_mul A).add
    (integrableOn_const (C := B) (hs := hΩ.measure_lt_top.ne))).mono'
    (hf.contDiff.continuous.comp_aestronglyMeasurable
      (measurable_acGrad Ω u).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg _)]; exact (hgrowth (acGrad Ω u x)).2

/-- Integrability of `x ↦ recessionIntegrand f (singularPolar Ω u x)` with respect to
`singularGradVar Ω u`. -/
theorem integrable_comp_singularPolar {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [IsAdmissibleIntegrand f] (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    Integrable (fun x : Ω ↦ recessionIntegrand f (singularPolar Ω u x)) (singularGradVar Ω u) := by
  obtain ⟨_, _, A, _, hb⟩ := recessionIntegrand_bounds (f := f)
  refine ((integrable_singularPolar Ω u).norm.const_mul A).mono'
    ((recessionIntegrand_continuous (f := f)).comp_aestronglyMeasurable
      (measurable_singularPolar Ω u).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (recessionIntegrand_nonneg _)]
  exact (hb (singularPolar Ω u x)).2

private lemma relaxedEnergy_split_of_le {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [hf : IsAdmissibleIntegrand f] {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω₁ ≤ Ω₂)
    (hΩ₂ : Bornology.IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))))
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} (hu : MeasureTheory.MemBVVec Ω₂ u) :
    relaxedEnergy f Ω₂ u =
      relaxedEnergy f Ω₁ u +
        (∫ x in (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))) \ Ω₁, f (acGrad Ω₂ u x)) +
        ∫ y in (Set.range (Set.inclusion hΩ))ᶜ,
          recessionIntegrand f (singularPolar Ω₂ u y) ∂(singularGradVar Ω₂ u) := by
  let ι : Ω₁ → Ω₂ := Set.inclusion hΩ
  have hι : MeasurableEmbedding ι := measurableEmbedding_opens_inclusion hΩ
  have hac_split :
      ∫ x in Ω₂, f (acGrad Ω₂ u x) =
        (∫ x in Ω₁, f (acGrad Ω₂ u x)) +
          ∫ x in (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))) \ Ω₁, f (acGrad Ω₂ u x) := by
    have h1 := integral_inter_add_sdiff Ω₁.isOpen.measurableSet
      (integrableOn_comp_acGrad (f := f) hΩ₂ u)
    rw [Set.inter_eq_right.2 hΩ] at h1; exact h1.symm
  have hac₁ : ∫ x in Ω₁, f (acGrad Ω₂ u x) = ∫ x in Ω₁, f (acGrad Ω₁ u x) :=
    integral_congr_ae ((acGrad_ae_eq_of_le hΩ hu).symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hsing_split :
      (∫ y : Ω₂, recessionIntegrand f (singularPolar Ω₂ u y) ∂(singularGradVar Ω₂ u)) =
        (∫ y in Set.range ι, recessionIntegrand f (singularPolar Ω₂ u y) ∂(singularGradVar Ω₂ u)) +
          ∫ y in (Set.range ι)ᶜ,
            recessionIntegrand f (singularPolar Ω₂ u y) ∂(singularGradVar Ω₂ u) := by
    have hadd := integral_add_compl hι.measurableSet_range
      ((integrable_comp_singularPolar (f := f) Ω₂ u).integrableOn (s := Set.univ))
    simpa only [Measure.restrict_univ] using hadd.symm
  have hsing₁ :
      (∫ y in Set.range ι, recessionIntegrand f (singularPolar Ω₂ u y) ∂(singularGradVar Ω₂ u)) =
        ∫ x : Ω₁, recessionIntegrand f (singularPolar Ω₁ u x) ∂(singularGradVar Ω₁ u) := by
    have hmap : (singularGradVar Ω₁ u).map ι = (singularGradVar Ω₂ u).restrict (Set.range ι) :=
      map_singularGradVar_eq_restrict hΩ hu
    change ∫ y : Ω₂, recessionIntegrand f (singularPolar Ω₂ u y)
        ∂((singularGradVar Ω₂ u).restrict (Set.range ι)) = _
    rw [← hmap, hι.integral_map]
    exact integral_congr_ae (Eventually.mono (singularPolar_ae_eq_of_le hΩ hu) fun x hx ↦ by
      dsimp only; rw [← hx])
  rw [relaxedEnergy_def, relaxedEnergy_def, hac_split, hac₁, hsing_split, hsing₁]; ring

/-- Monotonicity of `relaxedEnergy f Ω u` under domain inclusion `Ω₁ ≤ Ω₂` on bounded open
sets. -/
theorem relaxedEnergy_mono {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [hf : IsAdmissibleIntegrand f] {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω₁ ≤ Ω₂)
    (hΩ₂ : Bornology.IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))))
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} (hu : MeasureTheory.MemBVVec Ω₂ u) :
    relaxedEnergy f Ω₁ u ≤ relaxedEnergy f Ω₂ u := by
  rw [relaxedEnergy_split_of_le hΩ hΩ₂ hu]
  have h1 : 0 ≤ ∫ x in (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))) \ Ω₁, f (acGrad Ω₂ u x) :=
    integral_nonneg fun x ↦ hf.nonneg _
  have h2 : 0 ≤ ∫ y in (Set.range (Set.inclusion hΩ))ᶜ,
      recessionIntegrand f (singularPolar Ω₂ u y) ∂(singularGradVar Ω₂ u) :=
    integral_nonneg fun y ↦ recessionIntegrand_nonneg _
  linarith

private lemma relaxedEnergy_eq_of_gradMeasure_eq {N : ℕ}
    (f : Matrix (Fin 2) (Fin N) ℝ → ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hgrad : gradMeasure Ω u₁ = gradMeasure Ω u₂) :
    relaxedEnergy f Ω u₁ = relaxedEnergy f Ω u₂ := by
  have hac : acGrad Ω u₁ = acGrad Ω u₂ := by
    ext x j k
    by_cases hx : x ∈ Ω
    · simp only [acGrad_def, hx, ↓reduceDIte, matrixRnDeriv_apply, hgrad]
    · simp only [acGrad_of_notMem Ω _ hx]
  have hsing : singularGrad Ω u₁ = singularGrad Ω u₂ := by simp only [singularGrad_def, hgrad]
  have hvar : singularGradVar Ω u₁ = singularGradVar Ω u₂ := by
    simp only [singularGradVar_def, hsing]
  have hpol : singularPolar Ω u₁ = singularPolar Ω u₂ := by
    ext x j k; simp only [singularPolar_def, matrixRnDeriv_apply, hsing, hvar]
  simp only [relaxedEnergy_def, hac, hvar, hpol]

private lemma relaxedEnergy_eq_of_ae_eq {N : ℕ}
    (f : Matrix (Fin 2) (Fin N) ℝ → ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (huv : u =ᵐ[volume.restrict Ω] v) :
    relaxedEnergy f Ω u = relaxedEnergy f Ω v := by
  refine relaxedEnergy_eq_of_gradMeasure_eq f Ω ?_
  rw [gradMeasure_def, gradMeasure_def]
  by_cases hu : MeasureTheory.MemBVVec Ω u
  · rw [MeasureTheory.distributionalDeriv_eq (hu.hasDistributionalDeriv.congr_ae huv)]
  · have hv : ¬ MeasureTheory.MemBVVec Ω v := fun hv ↦ hu (hv.congr_ae huv.symm)
    rw [MeasureTheory.distributionalDeriv_of_not_memBVVec hu,
      MeasureTheory.distributionalDeriv_of_not_memBVVec hv]

private lemma relaxedEnergy_sub_eq_of_eq_outside_compact {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [IsAdmissibleIntegrand f]
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω₁ ≤ Ω₂)
    (hΩ₂ : Bornology.IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))))
    {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : MeasureTheory.MemBVVec Ω₂ u) (hv : MeasureTheory.MemBVVec Ω₂ v)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hKΩ₁ : K ⊆ Ω₁)
    (heq : ∀ x ∉ K, u x = v x) :
    relaxedEnergy f Ω₂ u - relaxedEnergy f Ω₁ u =
      relaxedEnergy f Ω₂ v - relaxedEnergy f Ω₁ v := by
  let U : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨(Ω₂ : Set (EuclideanSpace ℝ (Fin 2))) \ K, Ω₂.isOpen.sdiff hK.isClosed⟩
  have hU : U ≤ Ω₂ := Set.sdiff_subset
  have huv_U : u =ᵐ[volume.restrict U] v :=
    (ae_restrict_iff' U.isOpen.measurableSet).2 (Eventually.of_forall fun x hx ↦ heq x hx.2)
  have huU : MeasureTheory.MemBVVec U u :=
    (hasDistributionalDeriv_mono hU hu.hasDistributionalDeriv).memBVVec
  have hgradU : gradMeasure U u = gradMeasure U v := by
    rw [gradMeasure_def, gradMeasure_def,
      MeasureTheory.distributionalDeriv_eq (huU.hasDistributionalDeriv.congr_ae huv_U)]
  have hac_U : acGrad Ω₂ u =ᵐ[volume.restrict U] acGrad Ω₂ v := by
    have hacU : acGrad U u = acGrad U v := by
      ext x j k
      by_cases hx : x ∈ U
      · simp only [acGrad_def, hx, ↓reduceDIte, matrixRnDeriv_apply, hgradU]
      · simp only [acGrad_of_notMem U _ hx]
    exact (acGrad_ae_eq_of_le hU hu).symm.trans (by rw [hacU]; exact acGrad_ae_eq_of_le hU hv)
  have hac_diff :
      (∫ x in (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))) \ Ω₁, f (acGrad Ω₂ u x)) =
        ∫ x in (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))) \ Ω₁, f (acGrad Ω₂ v x) :=
    integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (Set.sdiff_subset_sdiff_right hKΩ₁)
      hac_U).mono fun x hx ↦ by dsimp only; rw [hx])
  let ιU : U → Ω₂ := Set.inclusion hU
  have hιU : MeasurableEmbedding ιU := measurableEmbedding_opens_inclusion hU
  have hι₁ : MeasurableEmbedding (Set.inclusion hΩ) := measurableEmbedding_opens_inclusion hΩ
  have hsingU : singularGrad U u = singularGrad U v := by simp only [singularGrad_def, hgradU]
  have hvarU : singularGradVar U u = singularGradVar U v := by
    rw [singularGradVar_def, singularGradVar_def, hsingU]
  have hvar_res :
      (singularGradVar Ω₂ u).restrict (Set.range ιU) =
        (singularGradVar Ω₂ v).restrict (Set.range ιU) := by
    rw [← map_singularGradVar_eq_restrict hU hu, ← map_singularGradVar_eq_restrict hU hv, hvarU]
  have hpol_res :
      singularPolar Ω₂ u =ᵐ[(singularGradVar Ω₂ u).restrict (Set.range ιU)]
        singularPolar Ω₂ v := by
    have hpolU : singularPolar U u = singularPolar U v := by
      ext x j k; simp only [singularPolar_def, matrixRnDeriv_apply, hsingU, singularGradVar_def]
    have hae_u := singularPolar_ae_eq_of_le (u := u) hU hu
    have hae_v : ∀ᵐ x ∂singularGradVar U u, singularPolar U v x = singularPolar Ω₂ v (ιU x) := by
      have h1 := singularPolar_ae_eq_of_le (u := v) hU hv
      rwa [hvarU]
    have hcomb : ∀ᵐ x ∂singularGradVar U u,
        singularPolar Ω₂ u (ιU x) = singularPolar Ω₂ v (ιU x) := by
      filter_upwards [hae_u, hae_v] with x hx1 hx2
      exact hx1.symm.trans ((congrFun hpolU x).trans hx2)
    rw [← map_singularGradVar_eq_restrict hU hu, Filter.EventuallyEq]
    exact hιU.ae_map_iff.2 hcomb
  have hsub_range : (Set.range (Set.inclusion hΩ))ᶜ ⊆ Set.range ιU := by
    rintro ⟨y, hy⟩ hy1
    have hyΩ₁ : y ∉ Ω₁ := fun hmem ↦ hy1 ⟨⟨y, hmem⟩, rfl⟩
    exact ⟨⟨y, hy, fun hyK ↦ hyΩ₁ (hKΩ₁ hyK)⟩, rfl⟩
  let S : Set Ω₂ := (Set.range (Set.inclusion hΩ))ᶜ
  have hvar_compl : (singularGradVar Ω₂ u).restrict S = (singularGradVar Ω₂ v).restrict S :=
    calc (singularGradVar Ω₂ u).restrict S
        = ((singularGradVar Ω₂ u).restrict (Set.range ιU)).restrict S :=
          (Measure.restrict_restrict_of_subset hsub_range).symm
      _ = ((singularGradVar Ω₂ v).restrict (Set.range ιU)).restrict S :=
          congrArg (fun m ↦ m.restrict S) hvar_res
      _ = (singularGradVar Ω₂ v).restrict S :=
          Measure.restrict_restrict_of_subset hsub_range
  have hpol_compl :
      singularPolar Ω₂ u =ᵐ[(singularGradVar Ω₂ v).restrict S] singularPolar Ω₂ v := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub_range hpol_res
    rwa [hvar_compl] at h1
  have hsing_compl :
      (∫ y in S, recessionIntegrand f (singularPolar Ω₂ u y) ∂(singularGradVar Ω₂ u)) =
        ∫ y in S, recessionIntegrand f (singularPolar Ω₂ v y) ∂(singularGradVar Ω₂ v) := by
    rw [hvar_compl]
    exact integral_congr_ae (hpol_compl.mono fun y hy ↦ by dsimp only; rw [hy])
  have hs1 := relaxedEnergy_split_of_le (f := f) hΩ hΩ₂ hu
  have hs2 := relaxedEnergy_split_of_le (f := f) hΩ hΩ₂ hv
  linarith [hs1, hs2, hac_diff, hsing_compl]

/-- A function `u : ℝ² → ℝᴺ` is an entire local minimizer of `relaxedEnergy f` if `u ∈ BV_loc` and
`Ĵ[u, Ω] ≤ Ĵ[v, Ω]` for every bounded connected open set `Ω ⊂ ℝ²` and every competitor `v ∈ BV_loc`
agreeing with `u` outside a compact subset of `Ω`. -/
@[expose] def IsEntireLocalMinimizer {N : ℕ} (f : Matrix (Fin 2) (Fin N) ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) : Prop :=
  MemBVLoc u ∧
    ∀ (Ω : Opens (EuclideanSpace ℝ (Fin 2))),
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)),
        MemBVLoc v →
        ∀ (K : Set (EuclideanSpace ℝ (Fin 2))),
          IsCompact K → K ⊆ Ω → (∀ x ∉ K, u x = v x) →
          relaxedEnergy f Ω u ≤ relaxedEnergy f Ω v

/-- Definitional equality expanding `IsEntireLocalMinimizer f u`. -/
theorem isEntireLocalMinimizer_def {N : ℕ} (f : Matrix (Fin 2) (Fin N) ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    IsEntireLocalMinimizer f u =
      (MemBVLoc u ∧
        ∀ (Ω : Opens (EuclideanSpace ℝ (Fin 2))),
          Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
          IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
          ∀ (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)),
            MemBVLoc v →
            ∀ (K : Set (EuclideanSpace ℝ (Fin 2))),
              IsCompact K → K ⊆ Ω → (∀ x ∉ K, u x = v x) →
              relaxedEnergy f Ω u ≤ relaxedEnergy f Ω v) := rfl

/-- Characterization of `IsEntireLocalMinimizer f u`. -/
theorem isEntireLocalMinimizer_iff {N : ℕ} (f : Matrix (Fin 2) (Fin N) ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    IsEntireLocalMinimizer f u ↔
      MemBVLoc u ∧
        ∀ (Ω : Opens (EuclideanSpace ℝ (Fin 2))),
          Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
          IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
          ∀ (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)),
            MemBVLoc v →
            ∀ (K : Set (EuclideanSpace ℝ (Fin 2))),
              IsCompact K → K ⊆ Ω → (∀ x ∉ K, u x = v x) →
              relaxedEnergy f Ω u ≤ relaxedEnergy f Ω v := Iff.rfl

/-- Every entire local minimizer belongs to `BV_loc(ℝ², ℝᴺ)`. -/
theorem IsEntireLocalMinimizer.memBVLoc {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : IsEntireLocalMinimizer f u) : MemBVLoc u := hu.1

private lemma relaxedEnergy_le_of_ball {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [IsAdmissibleIntegrand f] {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : MemBVLoc u) (hv : MemBVLoc v)
    (hball : ∀ R : ℝ, 0 < R →
      let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      ∀ (K : Set (EuclideanSpace ℝ (Fin 2))),
        IsCompact K → K ⊆ Ω → (∀ x ∉ K, u x = v x) →
        relaxedEnergy f Ω u ≤ relaxedEnergy f Ω v)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (heq : ∀ x ∉ K, u x = v x) :
    relaxedEnergy f Ω u ≤ relaxedEnergy f Ω v := by
  obtain ⟨R, hRpos, hΩB⟩ := exists_pos_ball_superset hΩ
  let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  have hleB := hball R hRpos K hK (hKΩ.trans hΩB) heq
  have hdiff := relaxedEnergy_sub_eq_of_eq_outside_compact (f := f) hΩB Metric.isBounded_ball
    (hu B Metric.isBounded_ball) (hv B Metric.isBounded_ball) hK hKΩ heq
  linarith

/-- Equivalence of `IsEntireLocalMinimizer` with local minimality over all bounded open sets. -/
theorem isEntireLocalMinimizer_iff_isBounded {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [IsAdmissibleIntegrand f] (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    IsEntireLocalMinimizer f u ↔
      MemBVLoc u ∧
        ∀ (Ω : Opens (EuclideanSpace ℝ (Fin 2))),
          Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
          ∀ (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)),
            MemBVLoc v →
            ∀ (K : Set (EuclideanSpace ℝ (Fin 2))),
              IsCompact K → K ⊆ Ω → (∀ x ∉ K, u x = v x) →
              relaxedEnergy f Ω u ≤ relaxedEnergy f Ω v := by
  refine ⟨fun ⟨hu, hmin⟩ ↦ ⟨hu, fun Ω hΩ v hv K hK hKΩ heq ↦
    relaxedEnergy_le_of_ball hu hv (fun R hRpos ↦ hmin ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      Metric.isBounded_ball ((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) R).isConnected
      ⟨0, Metric.mem_ball_self hRpos⟩) v hv) hΩ hK hKΩ heq⟩,
    fun ⟨hu, hmin⟩ ↦ ⟨hu, fun Ω hΩ _ v hv K hK hKΩ heq ↦ hmin Ω hΩ v hv K hK hKΩ heq⟩⟩

/-- Equivalence of `IsEntireLocalMinimizer` with local minimality over centered open balls
`Metric.ball 0 R` for `R > 0`. -/
theorem isEntireLocalMinimizer_iff_ball {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [IsAdmissibleIntegrand f] (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    IsEntireLocalMinimizer f u ↔
      MemBVLoc u ∧
        ∀ (R : ℝ), 0 < R →
          let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
          ∀ (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)),
            MemBVLoc v →
            ∀ (K : Set (EuclideanSpace ℝ (Fin 2))),
              IsCompact K → K ⊆ Ω → (∀ x ∉ K, u x = v x) →
              relaxedEnergy f Ω u ≤ relaxedEnergy f Ω v := by
  rw [isEntireLocalMinimizer_iff_isBounded]
  exact ⟨fun ⟨hu, hmin⟩ ↦ ⟨hu, fun R _ ↦ hmin _ Metric.isBounded_ball⟩,
    fun ⟨hu, hball⟩ ↦ ⟨hu, fun Ω hΩ v hv K hK hKΩ heq ↦
      relaxedEnergy_le_of_ball hu hv (fun R hRpos ↦ hball R hRpos v hv) hΩ hK hKΩ heq⟩⟩

namespace IsEntireLocalMinimizer

variable {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
  {u u' v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}

/-- An entire local minimizer `u` satisfies `Ĵ[u, Ω] ≤ Ĵ[v, Ω]` whenever `v ∈ BV_loc` agrees with
`u` `volume`-almost everywhere outside a compact subset `K ⊆ Ω`. -/
theorem le_of_ae_eq_outside_compact [IsAdmissibleIntegrand f] (hu : IsEntireLocalMinimizer f u)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hv : MemBVLoc v) {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hae : ∀ᵐ x ∂volume, x ∉ K → u x = v x) :
    relaxedEnergy f Ω u ≤ relaxedEnergy f Ω v := by
  classical
  let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N) := fun x ↦ if x ∈ K then v x else u x
  have hvw : v =ᵐ[volume] w := by
    filter_upwards [hae] with x hx
    by_cases hxK : x ∈ K <;> simp [w, hxK, hx]
  have hmin := ((isEntireLocalMinimizer_iff_isBounded u).1 hu).2 Ω hΩ w (hv.congr_ae hvw)
    K hK hKΩ fun x hxK ↦ by simp [w, hxK]
  rwa [relaxedEnergy_eq_of_ae_eq f Ω (ae_restrict_of_ae hvw)]

/-- Invariance of `IsEntireLocalMinimizer` under `volume`-almost-everywhere equality. -/
theorem congr_ae [IsAdmissibleIntegrand f] (hu : IsEntireLocalMinimizer f u)
    (huu' : u =ᵐ[volume] u') : IsEntireLocalMinimizer f u' := by
  rw [isEntireLocalMinimizer_iff_isBounded]
  refine ⟨hu.memBVLoc.congr_ae huu', fun Ω hΩ v hv K hK hKΩ heq ↦ ?_⟩
  rw [← relaxedEnergy_eq_of_ae_eq f Ω (ae_restrict_of_ae huu')]
  exact hu.le_of_ae_eq_outside_compact hΩ hv hK hKΩ
    (huu'.mono fun x hx hxK ↦ hx.trans (heq x hxK))

private lemma relaxedEnergy_add_const (f : Matrix (Fin 2) (Fin N) ℝ → ℝ)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) (c : EuclideanSpace ℝ (Fin N)) :
    relaxedEnergy f Ω (fun x ↦ w x + c) = relaxedEnergy f Ω w := by
  refine relaxedEnergy_eq_of_gradMeasure_eq f Ω ?_
  rw [gradMeasure_def, gradMeasure_def]
  have hadd : (fun x ↦ w x + c) = w + fun _ ↦ c := rfl
  by_cases hw : MeasureTheory.MemBVVec Ω w
  · rw [hadd, MeasureTheory.distributionalDeriv_eq
      (hw.hasDistributionalDeriv.add (hasDistributionalDeriv_const c Ω hΩ)), add_zero]
  · have hwc : ¬ MeasureTheory.MemBVVec Ω (fun x ↦ w x + c) := fun hwc ↦ by
      have hsub : w = (fun x ↦ w x + c) - (fun _ ↦ c) := by ext x; simp
      exact hw (hsub ▸ hwc.sub (MemBVLoc.const c Ω hΩ))
    rw [MeasureTheory.distributionalDeriv_of_not_memBVVec hw,
      MeasureTheory.distributionalDeriv_of_not_memBVVec hwc]

/-- Adding a constant vector `c : ℝᴺ` preserves entire local minimizers. -/
theorem add_const [IsAdmissibleIntegrand f] (hu : IsEntireLocalMinimizer f u)
    (c : EuclideanSpace ℝ (Fin N)) : IsEntireLocalMinimizer f (fun x ↦ u x + c) := by
  rw [isEntireLocalMinimizer_iff_isBounded]
  refine ⟨hu.memBVLoc.add (MemBVLoc.const c), fun Ω hΩ v hv K hK hKΩ heq ↦ ?_⟩
  let v' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N) := fun x ↦ v x - c
  have hmin := ((isEntireLocalMinimizer_iff_isBounded u).1 hu).2 Ω hΩ v'
    (hv.sub (MemBVLoc.const c)) K hK hKΩ
    fun x hxK ↦ by have hx := heq x hxK; simp [v', ← hx]
  have hv_eq : v = fun x ↦ v' x + c := by ext x; simp [v']
  rw [relaxedEnergy_add_const f hΩ u c, hv_eq, relaxedEnergy_add_const f hΩ v' c]
  exact hmin

private lemma singularPart_neg_eq {α : Type*} [MeasurableSpace α]
    (σ : SignedMeasure α) (ν : Measure α) [SigmaFinite ν] :
    (-σ).singularPart ν = -(σ.singularPart ν) := by
  have hs := SignedMeasure.mutuallySingular_singularPart σ ν
  rw [SignedMeasure.mutuallySingular_ennreal_iff, SignedMeasure.totalVariation_eq_variation,
    VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at hs
  have hneg_sing : (-(σ.singularPart ν)).totalVariation ⟂ₘ ν := by
    rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_neg]; exact hs
  have hneg_v : -(σ.singularPart ν) ⟂ᵥ ν.toENNRealVectorMeasure :=
    (SignedMeasure.mutuallySingular_ennreal_iff _ _).2
      (by simpa only [VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] using hneg_sing)
  have hsum : -σ = -(σ.singularPart ν) + ν.withDensityᵥ (-(σ.rnDeriv ν)) := by
    rw [withDensityᵥ_neg, ← neg_add, σ.singularPart_add_withDensity_rnDeriv_eq ν]
  exact (SignedMeasure.eq_singularPart (-(σ.singularPart ν)) (-(σ.rnDeriv ν))
    hneg_v hsum).symm

private lemma relaxedEnergy_neg {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [IsAdmissibleIntegrand f] (heven : ∀ p, f (-p) = f p)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    relaxedEnergy f Ω (-w) = relaxedEnergy f Ω w := by
  have hgrad : gradMeasure Ω (-w) = -gradMeasure Ω w := by
    rw [gradMeasure_def, gradMeasure_def]
    by_cases hw : MeasureTheory.MemBVVec Ω w
    · rw [MeasureTheory.distributionalDeriv_neg hw]; ext s; simp
    · have hnw : ¬ MeasureTheory.MemBVVec Ω (-w) := fun hnw ↦ hw (by simpa using hnw.neg)
      rw [MeasureTheory.distributionalDeriv_of_not_memBVVec hw,
        MeasureTheory.distributionalDeriv_of_not_memBVVec hnw]
      ext s; simp
  have hac : acGrad Ω (-w) =ᵐ[volume.restrict Ω] fun x ↦ -acGrad Ω w x := by
    have hall : ∀ᵐ x : Ω ∂MeasureTheory.volumeΩ Ω,
        ∀ (j : Fin 2) (k : Fin N), acGrad Ω (-w) x.1 j k = (-acGrad Ω w x.1) j k := by
      rw [eventually_all]; intro j; rw [eventually_all]; intro k
      simp only [acGrad_coe_apply, Matrix.neg_apply, hgrad, VectorMeasure.matrixEntry_neg]
      exact SignedMeasure.rnDeriv_neg ((gradMeasure Ω w).matrixEntry j k) (MeasureTheory.volumeΩ Ω)
    have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
      MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
    rw [← MeasureTheory.map_subtype_val_volumeΩ Ω, Filter.EventuallyEq]
    refine hincl.ae_map_iff.2 ?_
    filter_upwards [hall] with x hx; ext j k; exact hx j k
  have hsing : singularGrad Ω (-w) = -singularGrad Ω w := by
    refine VectorMeasure.ext_matrixEntry fun j k ↦ ?_
    rw [VectorMeasure.matrixEntry_neg, matrixEntry_singularGrad, matrixEntry_singularGrad, hgrad,
      VectorMeasure.matrixEntry_neg, singularPart_neg_eq]
  have hvar : singularGradVar Ω (-w) = singularGradVar Ω w := by
    rw [singularGradVar_def, singularGradVar_def, hsing, VectorMeasure.variation_neg]
  have hpol : singularPolar Ω (-w) =ᵐ[singularGradVar Ω w] fun x ↦ -singularPolar Ω w x := by
    have hall : ∀ᵐ x ∂singularGradVar Ω w,
        ∀ (j : Fin 2) (k : Fin N), singularPolar Ω (-w) x j k = (-singularPolar Ω w x) j k := by
      rw [eventually_all]; intro j; rw [eventually_all]; intro k
      simp only [singularPolar_apply, Matrix.neg_apply, hvar, hsing, VectorMeasure.matrixEntry_neg]
      exact SignedMeasure.rnDeriv_neg ((singularGrad Ω w).matrixEntry j k) (singularGradVar Ω w)
    filter_upwards [hall] with x hx; ext j k; exact hx j k
  have h1 : (∫ x in Ω, f (acGrad Ω (-w) x)) = ∫ x in Ω, f (acGrad Ω w x) :=
    integral_congr_ae (hac.mono fun x hx ↦ by dsimp only; rw [hx, heven])
  have h2 : (∫ x : Ω, recessionIntegrand f (singularPolar Ω (-w) x) ∂(singularGradVar Ω (-w))) =
      ∫ x : Ω, recessionIntegrand f (singularPolar Ω w x) ∂(singularGradVar Ω w) := by
    rw [hvar]
    exact integral_congr_ae (hpol.mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hx, recessionIntegrand_even heven])
  rw [relaxedEnergy_def, relaxedEnergy_def, h1, h2]

/-- Negation preserves entire local minimizers when the integrand `f` is even. -/
theorem neg [IsAdmissibleIntegrand f] (heven : ∀ p, f (-p) = f p)
    (hu : IsEntireLocalMinimizer f u) : IsEntireLocalMinimizer f (-u) := by
  rw [isEntireLocalMinimizer_iff_isBounded]
  refine ⟨hu.memBVLoc.neg, fun Ω hΩ v hv K hK hKΩ heq ↦ ?_⟩
  have hmin := ((isEntireLocalMinimizer_iff_isBounded u).1 hu).2 Ω hΩ (-v) hv.neg K hK hKΩ
    fun x hxK ↦ neg_eq_iff_eq_neg.1 (heq x hxK)
  have hneg_v : relaxedEnergy f Ω (-v) = relaxedEnergy f Ω v := relaxedEnergy_neg heven Ω v
  rw [relaxedEnergy_neg heven Ω u, ← hneg_v]
  exact hmin

end IsEntireLocalMinimizer

end RelaxedFunctional


end Papers.arxiv_2610_14321

end
