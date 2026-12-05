module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lazarev, "A Structural
   Characterization of Entropy Functionals", arXiv:2608.13917 (v1),
   https://arxiv.org/abs/2608.13917v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuasiArithmeticMean.Measure
public import PaperLib.Analysis.QuasiArithmeticMean.Interval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Reference-Measure Operations and Radon–Nikodym Identities

This module formalizes the foundational measure-theoretic operations and normalized Radon–Nikodym
identities from Section 2.1–2.2 and Section 4 of Daniel Lazarev, *"A Structural Characterization of
Entropy Functionals"* (`arXiv:2608.13917v1`):

* `normRnDeriv`: the normalized Radon–Nikodym density `(μ univ)⁻¹ * (dμ/dν)(x)` and its scaling,
  self-reference, disjoint-sum, product, measurable-equivalence, and effective-support identities.
* `disjointSum` and `disjointSumRef`: disjoint union `μ₁ ⊕ μ₂` on `X ⊕ Y` and mass-weighted
  reference union `(m₁ / (m₁ + m₂)) • ν₁ ⊕ (m₂ / (m₁ + m₂)) • ν₂`.
* `effectiveSupport`, `effectiveMeasure`, and `effectiveRefMeasure`: restriction to
  `{x | 0 < (dμ/dν)(x).toReal}`, establishing pushforward recovery, mutual absolute continuity,
  and normalized density invariance.

## Main declarations

* `Papers.arxiv_2608_13917.normRnDeriv`, `Papers.arxiv_2608_13917.normRnDeriv_def`,
  `Papers.arxiv_2608_13917.measurable_normRnDeriv`,
  `Papers.arxiv_2608_13917.ae_normRnDeriv_pos`,
  `Papers.arxiv_2608_13917.normRnDeriv_smul_self`,
  `Papers.arxiv_2608_13917.normRnDeriv_smul_self_ae`,
  `Papers.arxiv_2608_13917.normRnDeriv_self`.
* `Papers.arxiv_2608_13917.disjointSum`, `Papers.arxiv_2608_13917.disjointSum_def`,
  `Papers.arxiv_2608_13917.disjointSumRef`, `Papers.arxiv_2608_13917.disjointSumRef_def`,
  `Papers.arxiv_2608_13917.disjointSum_real_univ`,
  `Papers.arxiv_2608_13917.disjointSum_neZero_left`,
  `Papers.arxiv_2608_13917.disjointSumRef_neZero`, `Papers.arxiv_2608_13917.disjointSum_ac`,
  `Papers.arxiv_2608_13917.normRnDeriv_disjointSum_inl`,
  `Papers.arxiv_2608_13917.normRnDeriv_disjointSum_inr`,
  `Papers.arxiv_2608_13917.rnDeriv_prod`, `Papers.arxiv_2608_13917.normRnDeriv_prod`,
  `Papers.arxiv_2608_13917.normRnDeriv_map`.
* `Papers.arxiv_2608_13917.effectiveSupport`,
  `Papers.arxiv_2608_13917.effectiveSupport_def`,
  `Papers.arxiv_2608_13917.measurableSet_effectiveSupport`,
  `Papers.arxiv_2608_13917.effectiveMeasure`, `Papers.arxiv_2608_13917.effectiveMeasure_def`,
  `Papers.arxiv_2608_13917.effectiveRefMeasure`,
  `Papers.arxiv_2608_13917.effectiveRefMeasure_def`,
  `Papers.arxiv_2608_13917.map_subtype_val_effectiveMeasure`,
  `Papers.arxiv_2608_13917.effectiveMeasure_real_univ`,
  `Papers.arxiv_2608_13917.effectiveMeasure_isFinite`,
  `Papers.arxiv_2608_13917.effectiveRefMeasure_isFinite`,
  `Papers.arxiv_2608_13917.effectiveMeasure_neZero`,
  `Papers.arxiv_2608_13917.effectiveMeasure_ac`,
  `Papers.arxiv_2608_13917.effectiveRefMeasure_ac`,
  `Papers.arxiv_2608_13917.effectiveRefMeasure_neZero`,
  `Papers.arxiv_2608_13917.normRnDeriv_effective`.

## Source correspondence

Read against `stat-ent-char.tex` (`arXiv:2608.13917v1`,
Sections 2.1–2.2 and Section 4):

* Section 2.1 (`Disjoint sum`, `Product`, `rem:ent-notation`): `disjointSum`, `disjointSumRef`,
  `normRnDeriv`, `normRnDeriv_disjointSum_inl`, `normRnDeriv_disjointSum_inr`, `normRnDeriv_prod`,
  `normRnDeriv_map`.
* Section 2.2 & Section 5 (`Effective support`): `effectiveSupport`, `effectiveMeasure`,
  `effectiveRefMeasure`, `effectiveMeasure_ac`, `effectiveRefMeasure_ac`, `normRnDeriv_effective`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_13917

/-! ### Private Measure-Theoretic Helpers -/

section InternalHelpers

private lemma measureReal_univ_pos {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [NeZero μ] [IsFiniteMeasure μ] : 0 < μ.real Set.univ :=
  ENNReal.toReal_pos (NeZero.ne (μ Set.univ)) (measure_ne_top μ Set.univ)

private lemma measureReal_univ_ne_zero {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [NeZero μ] [IsFiniteMeasure μ] : μ.real Set.univ ≠ 0 :=
  (measureReal_univ_pos μ).ne'

private lemma measureReal_smul_univ {X : Type*} [MeasurableSpace X]
    (c : ℝ≥0∞) (μ : Measure X) :
    (c • μ).real Set.univ = c.toReal * μ.real Set.univ := by
  rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul, measureReal_def]

private lemma measurableEmbedding_inl {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] :
    MeasurableEmbedding (Sum.inl : X → X ⊕ Y) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ hs ↦ hs.inl_image⟩

private lemma measurableEmbedding_inr {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] :
    MeasurableEmbedding (Sum.inr : Y → X ⊕ Y) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ hs ↦ hs.inr_image⟩

private lemma mutuallySingular_map_inl_map_inr {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) :
    (μ.map (Sum.inl : X → X ⊕ Y)) ⟂ₘ (ν.map (Sum.inr : Y → X ⊕ Y)) := by
  have hr : MeasurableSet (Set.range (Sum.inr : Y → X ⊕ Y)) := by
    simpa only [Set.image_univ] using MeasurableSet.univ.inr_image
  refine ⟨Set.range (Sum.inr : Y → X ⊕ Y), hr, ?_, ?_⟩
  · rw [Measure.map_apply measurable_inl hr]
    have hpre : (Sum.inl : X → X ⊕ Y) ⁻¹' Set.range (Sum.inr : Y → X ⊕ Y) = ∅ := by
      ext x; simp
    rw [hpre, measure_empty]
  · rw [Measure.map_apply measurable_inr hr.compl]
    have hpre : (Sum.inr : Y → X ⊕ Y) ⁻¹' (Set.range (Sum.inr : Y → X ⊕ Y))ᶜ = ∅ := by
      ext y; simp
    rw [hpre, measure_empty]

private lemma mutuallySingular_prod_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ₁ ν₁ : Measure X} (μ₂ ν₂ : Measure Y) [SFinite μ₂] [SFinite ν₂]
    (h : μ₁ ⟂ₘ ν₁) :
    (μ₁.prod μ₂) ⟂ₘ (ν₁.prod ν₂) := by
  obtain ⟨s, hs, hsμ, hsν⟩ := h
  refine ⟨s ×ˢ Set.univ, hs.prod MeasurableSet.univ, ?_, ?_⟩
  · rw [Measure.prod_prod, hsμ, zero_mul]
  · have hcompl : (s ×ˢ (Set.univ : Set Y))ᶜ = sᶜ ×ˢ (Set.univ : Set Y) := by
      ext ⟨x, y⟩; simp
    rw [hcompl, Measure.prod_prod, hsν, zero_mul]

private lemma mutuallySingular_prod_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) {μ₂ ν₂ : Measure Y} [SFinite μ₂] [SFinite ν₂] (h : μ₂ ⟂ₘ ν₂) :
    (μ₁.prod μ₂) ⟂ₘ (ν₁.prod ν₂) := by
  obtain ⟨t, ht, htμ, htν⟩ := h
  refine ⟨Set.univ ×ˢ t, MeasurableSet.univ.prod ht, ?_, ?_⟩
  · rw [Measure.prod_prod, htμ, mul_zero]
  · have hcompl : ((Set.univ : Set X) ×ˢ t)ᶜ = (Set.univ : Set X) ×ˢ tᶜ := by
      ext ⟨x, y⟩; simp
    rw [hcompl, Measure.prod_prod, htν, mul_zero]

private lemma prod_withDensity_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν₁ : Measure X) (ν₂ : Measure Y) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [IsFiniteMeasure (ν₁.withDensity f)] [IsFiniteMeasure (ν₂.withDensity g)] :
    (ν₁.prod ν₂).withDensity (fun z ↦ f z.1 * g z.2) =
      (ν₁.withDensity f).prod (ν₂.withDensity g) := by
  refine (Measure.ext_prod fun {s t} hs ht ↦ ?_).symm
  rw [Measure.prod_prod, withDensity_apply _ (hs.prod ht), withDensity_apply _ hs,
    withDensity_apply _ ht, ← Measure.prod_restrict s t]
  exact (lintegral_prod_mul hf.aemeasurable hg.aemeasurable).symm

end InternalHelpers

/-! ### 1. Reference-Measure Operations and Radon–Nikodym Identities -/

/-- Normalized Radon–Nikodym derivative `(μ X)⁻¹ * (dμ/dν)(x)` of `μ` with respect to `ν`. -/
noncomputable def normRnDeriv {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (x : X) : ℝ :=
  (μ.real Set.univ)⁻¹ * (μ.rnDeriv ν x).toReal

/-- Definitional expansion of `normRnDeriv`. -/
theorem normRnDeriv_def {X : Type*} [MeasurableSpace X] (μ ν : Measure X) (x : X) :
    normRnDeriv μ ν x = (μ.real Set.univ)⁻¹ * (μ.rnDeriv ν x).toReal := by rfl

/-- Measurability of `normRnDeriv μ ν`. -/
@[fun_prop]
theorem measurable_normRnDeriv {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    Measurable (normRnDeriv μ ν) :=
  measurable_const.mul (Measure.measurable_rnDeriv μ ν).ennreal_toReal

/-- Disjoint sum `μ₁ ⊕ μ₂` of measures `μ₁` on `X` and `μ₂` on `Y`, realized on `X ⊕ Y` as
`μ₁.map Sum.inl + μ₂.map Sum.inr`. -/
noncomputable def disjointSum {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ : Measure X) (μ₂ : Measure Y) : Measure (X ⊕ Y) :=
  μ₁.map Sum.inl + μ₂.map Sum.inr

/-- Definitional expansion of `disjointSum`. -/
theorem disjointSum_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ : Measure X) (μ₂ : Measure Y) :
    disjointSum μ₁ μ₂ = μ₁.map Sum.inl + μ₂.map Sum.inr := by rfl

/-- Disjoint sum of finite measures is finite. -/
scoped instance instIsFiniteMeasureDisjointSum {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ : Measure X) (μ₂ : Measure Y) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    IsFiniteMeasure (disjointSum μ₁ μ₂) := by
  rw [disjointSum_def]
  infer_instance

/-- Disjoint sum of σ-finite measures is σ-finite. -/
scoped instance instSigmaFiniteDisjointSum {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ : Measure X) (μ₂ : Measure Y) [SigmaFinite μ₁] [SigmaFinite μ₂] :
    SigmaFinite (disjointSum μ₁ μ₂) := by
  have h1 : SigmaFinite (μ₁.map (Sum.inl : X → X ⊕ Y)) := measurableEmbedding_inl.sigmaFinite_map
  have h2 : SigmaFinite (μ₂.map (Sum.inr : Y → X ⊕ Y)) := measurableEmbedding_inr.sigmaFinite_map
  rw [disjointSum_def]
  infer_instance

/-- Total real mass of `disjointSum μ₁ μ₂`. -/
theorem disjointSum_real_univ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ : Measure X) (μ₂ : Measure Y) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    (disjointSum μ₁ μ₂).real Set.univ = μ₁.real Set.univ + μ₂.real Set.univ := by
  rw [disjointSum_def, measureReal_add_apply,
    map_measureReal_apply measurable_inl MeasurableSet.univ,
    map_measureReal_apply measurable_inr MeasurableSet.univ,
    Set.preimage_univ, Set.preimage_univ]

/-- Disjoint sum of nonzero measures is nonzero. -/
theorem disjointSum_neZero_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ : Measure X) (μ₂ : Measure Y) [NeZero μ₁] :
    NeZero (disjointSum μ₁ μ₂) := by
  refine ⟨fun h ↦ ?_⟩
  have h1 : (disjointSum μ₁ μ₂) Set.univ = 0 := by rw [h]; rfl
  rw [disjointSum_def, add_apply, Measure.map_apply measurable_inl MeasurableSet.univ,
    Measure.map_apply measurable_inr MeasurableSet.univ, Set.preimage_univ, Set.preimage_univ,
    add_eq_zero] at h1
  exact NeZero.ne μ₁ (Measure.measure_univ_eq_zero.mp h1.1)

/-- Normalized disjoint sum reference measure
`(m₁ / (m₁ + m₂)) • ν₁ ⊕ (m₂ / (m₁ + m₂)) • ν₂`, where `mᵢ = μᵢ(Xᵢ)`. -/
noncomputable def disjointSumRef {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y) : Measure (X ⊕ Y) :=
  disjointSum
    ((ENNReal.ofReal (μ₁.real Set.univ / (μ₁.real Set.univ + μ₂.real Set.univ))) • ν₁)
    ((ENNReal.ofReal (μ₂.real Set.univ / (μ₁.real Set.univ + μ₂.real Set.univ))) • ν₂)

/-- Definitional expansion of `disjointSumRef`. -/
theorem disjointSumRef_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y) :
    disjointSumRef μ₁ ν₁ μ₂ ν₂ =
      disjointSum
        ((ENNReal.ofReal (μ₁.real Set.univ / (μ₁.real Set.univ + μ₂.real Set.univ))) • ν₁)
        ((ENNReal.ofReal (μ₂.real Set.univ / (μ₁.real Set.univ + μ₂.real Set.univ))) • ν₂) := by
  rfl

/-- `disjointSumRef` is a finite measure when `ν₁` and `ν₂` are finite. -/
scoped instance instIsFiniteMeasureDisjointSumRef {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y) [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] : IsFiniteMeasure (disjointSumRef μ₁ ν₁ μ₂ ν₂) := by
  have h1 : IsFiniteMeasure
      ((ENNReal.ofReal (μ₁.real Set.univ / (μ₁.real Set.univ + μ₂.real Set.univ))) • ν₁) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have h2 : IsFiniteMeasure
      ((ENNReal.ofReal (μ₂.real Set.univ / (μ₁.real Set.univ + μ₂.real Set.univ))) • ν₂) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [disjointSumRef_def]
  exact instIsFiniteMeasureDisjointSum _ _

/-- `disjointSumRef` is nonzero when `μ₁` is nonzero finite and `ν₁` is nonzero. -/
theorem disjointSumRef_neZero {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y) [NeZero μ₁] [NeZero ν₁] [IsFiniteMeasure μ₁] :
    NeZero (disjointSumRef μ₁ ν₁ μ₂ ν₂) := by
  rw [disjointSumRef_def]
  have hm₁ : 0 < μ₁.real Set.univ := measureReal_univ_pos μ₁
  have hm₂ : 0 ≤ μ₂.real Set.univ := ENNReal.toReal_nonneg
  have hpos : 0 < μ₁.real Set.univ / (μ₁.real Set.univ + μ₂.real Set.univ) :=
    div_pos hm₁ (by linarith)
  have hne : ENNReal.ofReal (μ₁.real Set.univ / (μ₁.real Set.univ + μ₂.real Set.univ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpos).ne'
  have hsmul : NeZero
      ((ENNReal.ofReal (μ₁.real Set.univ / (μ₁.real Set.univ + μ₂.real Set.univ))) • ν₁) :=
    ⟨fun h ↦ by
      have h0 :
          ((ENNReal.ofReal (μ₁.real Set.univ / (μ₁.real Set.univ + μ₂.real Set.univ))) • ν₁)
            Set.univ = 0 := by rw [h]; rfl
      rw [smul_apply, smul_eq_mul] at h0
      exact mul_ne_zero hne (NeZero.ne (ν₁ Set.univ)) h0⟩
  exact disjointSum_neZero_left _ _

/-- `disjointSum μ₁ μ₂ ≪ disjointSumRef μ₁ ν₁ μ₂ ν₂` for nonzero finite `μᵢ ≪ νᵢ`. -/
theorem disjointSum_ac {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ₁ ν₁ : Measure X} {μ₂ ν₂ : Measure Y} [NeZero μ₁] [NeZero μ₂]
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (h₁ : μ₁ ≪ ν₁) (h₂ : μ₂ ≪ ν₂) :
    disjointSum μ₁ μ₂ ≪ disjointSumRef μ₁ ν₁ μ₂ ν₂ := by
  rw [disjointSum_def, disjointSumRef_def, disjointSum_def]
  have hm₁ : 0 < μ₁.real Set.univ := measureReal_univ_pos μ₁
  have hm₂ : 0 < μ₂.real Set.univ := measureReal_univ_pos μ₂
  have hc₁ : ENNReal.ofReal (μ₁.real Set.univ / (μ₁.real Set.univ + μ₂.real Set.univ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (div_pos hm₁ (by linarith))).ne'
  have hc₂ : ENNReal.ofReal (μ₂.real Set.univ / (μ₁.real Set.univ + μ₂.real Set.univ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (div_pos hm₂ (by linarith))).ne'
  have hac₁ : μ₁ ≪
      (ENNReal.ofReal (μ₁.real Set.univ / (μ₁.real Set.univ + μ₂.real Set.univ))) • ν₁ :=
    h₁.trans (Measure.absolutelyContinuous_smul hc₁)
  have hac₂ : μ₂ ≪
      (ENNReal.ofReal (μ₂.real Set.univ / (μ₁.real Set.univ + μ₂.real Set.univ))) • ν₂ :=
    h₂.trans (Measure.absolutelyContinuous_smul hc₂)
  exact (hac₁.map measurable_inl).add (hac₂.map measurable_inr)

/-- Effective support `{x | 0 < (dμ/dν)(x).toReal}` of `μ` with respect to `ν`. -/
def effectiveSupport {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : Set X :=
  {x : X | 0 < (μ.rnDeriv ν x).toReal}

/-- Definitional expansion of `effectiveSupport`. -/
theorem effectiveSupport_def {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    effectiveSupport μ ν = {x : X | 0 < (μ.rnDeriv ν x).toReal} := by rfl

/-- Measurability of `effectiveSupport μ ν`. -/
theorem measurableSet_effectiveSupport {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    MeasurableSet (effectiveSupport μ ν) :=
  measurableSet_lt measurable_const (Measure.measurable_rnDeriv μ ν).ennreal_toReal

/-- Restriction of `μ` to `effectiveSupport μ ν`. -/
noncomputable def effectiveMeasure {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) : Measure (effectiveSupport μ ν) :=
  μ.comap Subtype.val

/-- Definitional expansion of `effectiveMeasure`. -/
theorem effectiveMeasure_def {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    effectiveMeasure μ ν = μ.comap Subtype.val := by rfl

/-- Restriction of the reference measure `ν` to `effectiveSupport μ ν`. -/
noncomputable def effectiveRefMeasure {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) : Measure (effectiveSupport μ ν) :=
  ν.comap Subtype.val

/-- Definitional expansion of `effectiveRefMeasure`. -/
theorem effectiveRefMeasure_def {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    effectiveRefMeasure μ ν = ν.comap Subtype.val := by rfl

/-- On a nonzero finite reference structure `μ ≪ ν`, `normRnDeriv μ ν x > 0` `μ`-a.e. -/
theorem ae_normRnDeriv_pos {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν) :
    ∀ᵐ x ∂μ, 0 < normRnDeriv μ ν x := by
  have hm : 0 < (μ.real Set.univ)⁻¹ := inv_pos.mpr (measureReal_univ_pos μ)
  filter_upwards [Measure.rnDeriv_pos hμν, hμν (Measure.rnDeriv_lt_top μ ν)] with x hx0 hxtop
  rw [normRnDeriv_def]
  exact mul_pos hm (ENNReal.toReal_pos hx0.ne' hxtop.ne)

/-- Normalized Radon–Nikodym derivative of a positive scalar multiple `c • ν` with respect to
`ν` equals `(ν univ)⁻¹` `ν`-a.e. -/
theorem normRnDeriv_smul_self {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] {c : ℝ} (hc : 0 < c) :
    ∀ᵐ x ∂ν, normRnDeriv ((ENNReal.ofReal c) • ν) ν x = (ν.real Set.univ)⁻¹ := by
  have h_rn : ((ENNReal.ofReal c) • ν).rnDeriv ν =ᵐ[ν] fun _ ↦ ENNReal.ofReal c := by
    filter_upwards [Measure.rnDeriv_smul_left_of_ne_top ν ν ENNReal.ofReal_ne_top,
      ν.rnDeriv_self] with x hx1 hx2
    rw [hx1, Pi.smul_apply, hx2, smul_eq_mul, mul_one]
  have h_univ : ((ENNReal.ofReal c) • ν).real Set.univ = c * ν.real Set.univ := by
    rw [measureReal_smul_univ, ENNReal.toReal_ofReal hc.le]
  filter_upwards [h_rn] with x hx
  rw [normRnDeriv_def, h_univ, hx, ENNReal.toReal_ofReal hc.le, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hc.ne', mul_one]

/-- Normalized Radon–Nikodym derivative of a positive scalar multiple `c • ν` with respect to
`ν` equals `(ν univ)⁻¹` `(c • ν)`-a.e. -/
theorem normRnDeriv_smul_self_ae {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] {c : ℝ} (hc : 0 < c) :
    ∀ᵐ x ∂((ENNReal.ofReal c) • ν),
      normRnDeriv ((ENNReal.ofReal c) • ν) ν x = (ν.real Set.univ)⁻¹ :=
  Measure.smul_absolutelyContinuous (normRnDeriv_smul_self ν hc)

/-- Normalized Radon–Nikodym derivative of `ν` with respect to `ν` equals `(ν univ)⁻¹` `ν`-a.e. -/
theorem normRnDeriv_self {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν] :
    ∀ᵐ x ∂ν, normRnDeriv ν ν x = (ν.real Set.univ)⁻¹ := by
  filter_upwards [ν.rnDeriv_self] with x hx
  rw [normRnDeriv_def, hx, ENNReal.toReal_one, mul_one]

private lemma rnDeriv_disjointSum_inl {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y) [SigmaFinite μ₁] [SigmaFinite ν₁]
    [SigmaFinite μ₂] [SigmaFinite ν₂] :
    (fun x ↦ (disjointSum μ₁ μ₂).rnDeriv (disjointSum ν₁ ν₂) (Sum.inl x)) =ᵐ[ν₁]
      μ₁.rnDeriv ν₁ := by
  have hemb₁ : MeasurableEmbedding (Sum.inl : X → X ⊕ Y) := measurableEmbedding_inl
  have hemb₂ : MeasurableEmbedding (Sum.inr : Y → X ⊕ Y) := measurableEmbedding_inr
  have h1s : SigmaFinite (μ₁.map (Sum.inl : X → X ⊕ Y)) := hemb₁.sigmaFinite_map
  have h2s : SigmaFinite (ν₁.map (Sum.inl : X → X ⊕ Y)) := hemb₁.sigmaFinite_map
  have h3s : SigmaFinite (μ₂.map (Sum.inr : Y → X ⊕ Y)) := hemb₂.sigmaFinite_map
  have h4s : SigmaFinite (ν₂.map (Sum.inr : Y → X ⊕ Y)) := hemb₂.sigmaFinite_map
  have h1 : (disjointSum μ₁ μ₂).rnDeriv (disjointSum ν₁ ν₂) =ᵐ[ν₁.map Sum.inl]
      (disjointSum μ₁ μ₂).rnDeriv (ν₁.map Sum.inl) :=
    Measure.rnDeriv_add_right_of_mutuallySingular (mutuallySingular_map_inl_map_inr ν₁ ν₂)
  have h2 : (disjointSum μ₁ μ₂).rnDeriv (ν₁.map Sum.inl) =ᵐ[ν₁.map Sum.inl]
      (μ₁.map Sum.inl).rnDeriv (ν₁.map Sum.inl) :=
    Measure.rnDeriv_add_of_mutuallySingular (μ₁.map Sum.inl) (μ₂.map Sum.inr) (ν₁.map Sum.inl)
      (mutuallySingular_map_inl_map_inr ν₁ μ₂).symm
  have h12 : (disjointSum μ₁ μ₂).rnDeriv (disjointSum ν₁ ν₂) =ᵐ[ν₁.map Sum.inl]
      (μ₁.map Sum.inl).rnDeriv (ν₁.map Sum.inl) := h1.trans h2
  rw [Filter.EventuallyEq, hemb₁.ae_map_iff] at h12
  exact Filter.EventuallyEq.trans h12 (hemb₁.rnDeriv_map μ₁ ν₁)

private lemma rnDeriv_disjointSum_inr {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y) [SigmaFinite μ₁] [SigmaFinite ν₁]
    [SigmaFinite μ₂] [SigmaFinite ν₂] :
    (fun y ↦ (disjointSum μ₁ μ₂).rnDeriv (disjointSum ν₁ ν₂) (Sum.inr y)) =ᵐ[ν₂]
      μ₂.rnDeriv ν₂ := by
  have hemb₁ : MeasurableEmbedding (Sum.inl : X → X ⊕ Y) := measurableEmbedding_inl
  have hemb₂ : MeasurableEmbedding (Sum.inr : Y → X ⊕ Y) := measurableEmbedding_inr
  have h1s : SigmaFinite (μ₁.map (Sum.inl : X → X ⊕ Y)) := hemb₁.sigmaFinite_map
  have h2s : SigmaFinite (ν₁.map (Sum.inl : X → X ⊕ Y)) := hemb₁.sigmaFinite_map
  have h3s : SigmaFinite (μ₂.map (Sum.inr : Y → X ⊕ Y)) := hemb₂.sigmaFinite_map
  have h4s : SigmaFinite (ν₂.map (Sum.inr : Y → X ⊕ Y)) := hemb₂.sigmaFinite_map
  have h1 : (disjointSum μ₁ μ₂).rnDeriv (disjointSum ν₁ ν₂) =ᵐ[ν₂.map Sum.inr]
      (disjointSum μ₁ μ₂).rnDeriv (ν₂.map Sum.inr) := by
    rw [disjointSum_def, disjointSum_def, add_comm (ν₁.map Sum.inl)]
    exact Measure.rnDeriv_add_right_of_mutuallySingular
      (mutuallySingular_map_inl_map_inr ν₁ ν₂).symm
  have h2 : (disjointSum μ₁ μ₂).rnDeriv (ν₂.map Sum.inr) =ᵐ[ν₂.map Sum.inr]
      (μ₂.map Sum.inr).rnDeriv (ν₂.map Sum.inr) := by
    rw [disjointSum_def, add_comm (μ₁.map Sum.inl)]
    exact Measure.rnDeriv_add_of_mutuallySingular (μ₂.map Sum.inr) (μ₁.map Sum.inl) (ν₂.map Sum.inr)
      (mutuallySingular_map_inl_map_inr μ₁ ν₂)
  have h12 : (disjointSum μ₁ μ₂).rnDeriv (disjointSum ν₁ ν₂) =ᵐ[ν₂.map Sum.inr]
      (μ₂.map Sum.inr).rnDeriv (ν₂.map Sum.inr) := h1.trans h2
  rw [Filter.EventuallyEq, hemb₂.ae_map_iff] at h12
  exact Filter.EventuallyEq.trans h12 (hemb₂.rnDeriv_map μ₂ ν₂)

/-- Disjoint union preserves the normalized Radon–Nikodym derivative on the left summand. -/
theorem normRnDeriv_disjointSum_inl {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [NeZero μ₁] [NeZero μ₂] [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁]
    [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂] :
    ∀ᵐ x ∂ν₁,
      normRnDeriv (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) (Sum.inl x) =
        normRnDeriv μ₁ ν₁ x := by
  set m₁ := μ₁.real Set.univ
  set m₂ := μ₂.real Set.univ
  have hm₁ : 0 < m₁ := measureReal_univ_pos μ₁
  have hm₂ : 0 < m₂ := measureReal_univ_pos μ₂
  have hm : 0 < m₁ + m₂ := add_pos hm₁ hm₂
  set w₁ := m₁ / (m₁ + m₂)
  have hw₁_pos : 0 < w₁ := div_pos hm₁ hm
  set c₁ := ENNReal.ofReal w₁
  have hc₁_ne0 : c₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hw₁_pos).ne'
  have hc₁_top : c₁ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfin₁ : IsFiniteMeasure (c₁ • ν₁) := Measure.smul_finite _ hc₁_top
  have hfin₂ : IsFiniteMeasure ((ENNReal.ofReal (m₂ / (m₁ + m₂))) • ν₂) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have h_sum := rnDeriv_disjointSum_inl μ₁ (c₁ • ν₁) μ₂
    ((ENNReal.ofReal (m₂ / (m₁ + m₂))) • ν₂)
  rw [Filter.EventuallyEq, Measure.ae_ennreal_smul_measure_eq hc₁_ne0] at h_sum
  have h_smul := Measure.rnDeriv_smul_right_of_ne_top' μ₁ ν₁ hc₁_ne0 hc₁_top
  filter_upwards [h_sum, h_smul] with x hx1 hx2
  rw [normRnDeriv_def, disjointSumRef_def]
  change ((disjointSum μ₁ μ₂).real Set.univ)⁻¹ *
      ((disjointSum μ₁ μ₂).rnDeriv
        (disjointSum (c₁ • ν₁) ((ENNReal.ofReal (m₂ / (m₁ + m₂))) • ν₂)) (Sum.inl x)).toReal =
    normRnDeriv μ₁ ν₁ x
  rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hw₁_pos.le, disjointSum_real_univ]
  change (m₁ + m₂)⁻¹ * (w₁⁻¹ * (μ₁.rnDeriv ν₁ x).toReal) = m₁⁻¹ * (μ₁.rnDeriv ν₁ x).toReal
  have hcoef : (m₁ + m₂)⁻¹ * w₁⁻¹ = m₁⁻¹ := by
    dsimp [w₁]
    field_simp [hm₁.ne', hm.ne']
  rw [← mul_assoc, hcoef]

/-- Disjoint union preserves the normalized Radon–Nikodym derivative on the right summand. -/
theorem normRnDeriv_disjointSum_inr {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [NeZero μ₁] [NeZero μ₂] [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁]
    [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂] :
    ∀ᵐ y ∂ν₂,
      normRnDeriv (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) (Sum.inr y) =
        normRnDeriv μ₂ ν₂ y := by
  set m₁ := μ₁.real Set.univ
  set m₂ := μ₂.real Set.univ
  have hm₁ : 0 < m₁ := measureReal_univ_pos μ₁
  have hm₂ : 0 < m₂ := measureReal_univ_pos μ₂
  have hm : 0 < m₁ + m₂ := add_pos hm₁ hm₂
  set w₂ := m₂ / (m₁ + m₂)
  have hw₂_pos : 0 < w₂ := div_pos hm₂ hm
  set c₂ := ENNReal.ofReal w₂
  have hc₂_ne0 : c₂ ≠ 0 := (ENNReal.ofReal_pos.mpr hw₂_pos).ne'
  have hc₂_top : c₂ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfin₁ : IsFiniteMeasure ((ENNReal.ofReal (m₁ / (m₁ + m₂))) • ν₁) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hfin₂ : IsFiniteMeasure (c₂ • ν₂) := Measure.smul_finite _ hc₂_top
  have h_sum := rnDeriv_disjointSum_inr μ₁ ((ENNReal.ofReal (m₁ / (m₁ + m₂))) • ν₁)
    μ₂ (c₂ • ν₂)
  rw [Filter.EventuallyEq, Measure.ae_ennreal_smul_measure_eq hc₂_ne0] at h_sum
  have h_smul := Measure.rnDeriv_smul_right_of_ne_top' μ₂ ν₂ hc₂_ne0 hc₂_top
  filter_upwards [h_sum, h_smul] with y hy1 hy2
  rw [normRnDeriv_def, disjointSumRef_def]
  change ((disjointSum μ₁ μ₂).real Set.univ)⁻¹ *
      ((disjointSum μ₁ μ₂).rnDeriv
        (disjointSum ((ENNReal.ofReal (m₁ / (m₁ + m₂))) • ν₁) (c₂ • ν₂)) (Sum.inr y)).toReal =
    normRnDeriv μ₂ ν₂ y
  rw [hy1, hy2, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hw₂_pos.le, disjointSum_real_univ]
  change (m₁ + m₂)⁻¹ * (w₂⁻¹ * (μ₂.rnDeriv ν₂ y).toReal) = m₂⁻¹ * (μ₂.rnDeriv ν₂ y).toReal
  have hcoef : (m₁ + m₂)⁻¹ * w₂⁻¹ = m₂⁻¹ := by
    dsimp [w₂]
    field_simp [hm₂.ne', hm.ne']
  rw [← mul_assoc, hcoef]

/-- Radon–Nikodym derivative of a product measure factors as the product of the marginal
Radon–Nikodym derivatives. -/
theorem rnDeriv_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂] :
    (μ₁.prod μ₂).rnDeriv (ν₁.prod ν₂) =ᵐ[ν₁.prod ν₂]
      fun z ↦ μ₁.rnDeriv ν₁ z.1 * μ₂.rnDeriv ν₂ z.2 := by
  let s₁ := μ₁.singularPart ν₁
  let d₁ := ν₁.withDensity (μ₁.rnDeriv ν₁)
  let s₂ := μ₂.singularPart ν₂
  let d₂ := ν₂.withDensity (μ₂.rnDeriv ν₂)
  have hs₁ : IsFiniteMeasure s₁ := isFiniteMeasure_of_le μ₁ (μ₁.singularPart_le ν₁)
  have hd₁ : IsFiniteMeasure d₁ := isFiniteMeasure_of_le μ₁ (μ₁.withDensity_rnDeriv_le ν₁)
  have hs₂ : IsFiniteMeasure s₂ := isFiniteMeasure_of_le μ₂ (μ₂.singularPart_le ν₂)
  have hd₂ : IsFiniteMeasure d₂ := isFiniteMeasure_of_le μ₂ (μ₂.withDensity_rnDeriv_le ν₂)
  have hdecomp : μ₁.prod μ₂ = (s₁.prod μ₂ + d₁.prod s₂) + d₁.prod d₂ := by
    have h1 : μ₁ = s₁ + d₁ := μ₁.haveLebesgueDecomposition_add ν₁
    have h2 : μ₂ = s₂ + d₂ := μ₂.haveLebesgueDecomposition_add ν₂
    have hprod1 : (s₁ + d₁).prod μ₂ = s₁.prod μ₂ + d₁.prod μ₂ := by
      refine Measure.ext_prod fun {U V} _ _ ↦ ?_
      simp [Measure.prod_prod, add_mul]
    have hprod2 : d₁.prod (s₂ + d₂) = d₁.prod s₂ + d₁.prod d₂ := by
      refine Measure.ext_prod fun {U V} _ _ ↦ ?_
      simp [Measure.prod_prod, mul_add]
    calc μ₁.prod μ₂
        = (s₁ + d₁).prod μ₂ := by rw [← h1]
      _ = s₁.prod μ₂ + d₁.prod μ₂ := hprod1
      _ = s₁.prod μ₂ + d₁.prod (s₂ + d₂) := by rw [← h2]
      _ = (s₁.prod μ₂ + d₁.prod s₂) + d₁.prod d₂ := by rw [hprod2, add_assoc]
  have hsing : (s₁.prod μ₂ + d₁.prod s₂) ⟂ₘ (ν₁.prod ν₂) :=
    (mutuallySingular_prod_left μ₂ ν₂ (μ₁.mutuallySingular_singularPart ν₁)).add_left
      (mutuallySingular_prod_right d₁ ν₁ (μ₂.mutuallySingular_singularPart ν₂))
  have hwd : d₁.prod d₂ =
      (ν₁.prod ν₂).withDensity (fun z ↦ μ₁.rnDeriv ν₁ z.1 * μ₂.rnDeriv ν₂ z.2) :=
    (prod_withDensity_eq ν₁ ν₂ (Measure.measurable_rnDeriv μ₁ ν₁)
      (Measure.measurable_rnDeriv μ₂ ν₂)).symm
  have hmeas : Measurable (fun z : X × Y ↦ μ₁.rnDeriv ν₁ z.1 * μ₂.rnDeriv ν₂ z.2) :=
    (Measure.measurable_rnDeriv μ₁ ν₁).comp measurable_fst |>.mul
      ((Measure.measurable_rnDeriv μ₂ ν₂).comp measurable_snd)
  rw [hdecomp, hwd]
  exact (Measure.eq_rnDeriv hmeas hsing rfl).symm

/-- Normalized Radon–Nikodym derivative of a product measure factors as the product of the
marginal normalized Radon–Nikodym derivatives. -/
theorem normRnDeriv_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂] :
    ∀ᵐ z ∂(ν₁.prod ν₂),
      normRnDeriv (μ₁.prod μ₂) (ν₁.prod ν₂) z =
        normRnDeriv μ₁ ν₁ z.1 * normRnDeriv μ₂ ν₂ z.2 := by
  have huniv : (μ₁.prod μ₂).real Set.univ = μ₁.real Set.univ * μ₂.real Set.univ := by
    rw [← Set.univ_prod_univ, measureReal_prod_prod]
  filter_upwards [rnDeriv_prod μ₁ ν₁ μ₂ ν₂] with z hz
  rw [normRnDeriv_def, normRnDeriv_def, normRnDeriv_def, huniv, hz, ENNReal.toReal_mul,
    mul_inv_rev]
  ring

/-- Normalized Radon–Nikodym derivative is invariant under measurable equivalences. -/
theorem normRnDeriv_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : X ≃ᵐ Y) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∀ᵐ x ∂ν, normRnDeriv (μ.map T) (ν.map T) (T x) = normRnDeriv μ ν x := by
  have huniv : (μ.map T).real Set.univ = μ.real Set.univ := by
    rw [map_measureReal_apply T.measurable MeasurableSet.univ, Set.preimage_univ]
  filter_upwards [T.measurableEmbedding.rnDeriv_map μ ν] with x hx
  rw [normRnDeriv_def, normRnDeriv_def, huniv, hx]

private lemma map_subtype_val_comap {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {s : Set X} (hs : MeasurableSet s) :
    (μ.comap (Subtype.val : s → X)).map Subtype.val = μ.restrict s := by
  ext t ht
  rw [Measure.map_apply measurable_subtype_coe ht,
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hu ↦ hs.subtype_image hu) μ (measurable_subtype_coe ht),
    Subtype.image_preimage_coe, Measure.restrict_apply ht, Set.inter_comm]

/-- Pushing forward `effectiveMeasure μ ν` along `Subtype.val` recovers `μ` when `μ ≪ ν`. -/
theorem map_subtype_val_effectiveMeasure {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν) :
    (effectiveMeasure μ ν).map Subtype.val = μ := by
  rw [effectiveMeasure_def, map_subtype_val_comap μ (measurableSet_effectiveSupport μ ν)]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  filter_upwards [Measure.rnDeriv_pos hμν, hμν (Measure.rnDeriv_lt_top μ ν)] with x hx0 hxtop
  exact ENNReal.toReal_pos hx0.ne' hxtop.ne

/-- Total real mass of `effectiveMeasure μ ν` equals `μ.real Set.univ` when `μ ≪ ν`. -/
theorem effectiveMeasure_real_univ {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν) :
    (effectiveMeasure μ ν).real Set.univ = μ.real Set.univ := by
  have h := congrArg (fun m : Measure X ↦ m.real Set.univ)
    (map_subtype_val_effectiveMeasure μ ν hμν)
  rwa [map_measureReal_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ] at h

/-- `effectiveMeasure μ ν` is finite whenever `μ` is finite. -/
theorem effectiveMeasure_isFinite {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] :
    IsFiniteMeasure (effectiveMeasure μ ν) :=
  ⟨lt_of_le_of_lt
    (Measure.comap_apply_le Subtype.val μ MeasurableSet.univ.nullMeasurableSet)
    (measure_lt_top μ _)⟩

/-- `effectiveRefMeasure μ ν` is finite whenever `ν` is finite. -/
theorem effectiveRefMeasure_isFinite {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure ν] :
    IsFiniteMeasure (effectiveRefMeasure μ ν) :=
  ⟨lt_of_le_of_lt
    (Measure.comap_apply_le Subtype.val ν MeasurableSet.univ.nullMeasurableSet)
    (measure_lt_top ν _)⟩

/-- `effectiveMeasure μ ν` is nonzero when `μ` is nonzero finite and `μ ≪ ν`. -/
theorem effectiveMeasure_neZero {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν) :
    NeZero (effectiveMeasure μ ν) := by
  refine ⟨fun h ↦ ?_⟩
  have hmap := map_subtype_val_effectiveMeasure μ ν hμν
  rw [h, Measure.map_zero] at hmap
  exact NeZero.ne μ hmap.symm

/-- `effectiveMeasure μ ν ≪ effectiveRefMeasure μ ν` whenever `μ ≪ ν`. -/
theorem effectiveMeasure_ac {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} (hμν : μ ≪ ν) :
    effectiveMeasure μ ν ≪ effectiveRefMeasure μ ν := by
  have hs := measurableSet_effectiveSupport μ ν
  refine Measure.AbsolutelyContinuous.mk fun s _ hνs ↦ ?_
  let t := toMeasurable (effectiveRefMeasure μ ν) s
  have ht_meas : MeasurableSet t := measurableSet_toMeasurable (effectiveRefMeasure μ ν) s
  have ht_zero : effectiveRefMeasure μ ν t = 0 := by
    rw [measure_toMeasurable]
    exact hνs
  rw [effectiveRefMeasure_def, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hu ↦ hs.subtype_image hu) ν ht_meas] at ht_zero
  have hμ_zero : μ (Subtype.val '' t) = 0 := hμν ht_zero
  rw [← nonpos_iff_eq_zero]
  calc effectiveMeasure μ ν s
      ≤ effectiveMeasure μ ν t := measure_mono (subset_toMeasurable _ s)
    _ = μ (Subtype.val '' t) := by
        rw [effectiveMeasure_def, Measure.comap_apply Subtype.val Subtype.val_injective
          (fun _ hu ↦ hs.subtype_image hu) μ ht_meas]
    _ = 0 := hμ_zero

/-- `effectiveRefMeasure μ ν ≪ effectiveMeasure μ ν` (mutual absolute continuity on the
effective support). -/
theorem effectiveRefMeasure_ac {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    effectiveRefMeasure μ ν ≪ effectiveMeasure μ ν := by
  have hs := measurableSet_effectiveSupport μ ν
  refine Measure.AbsolutelyContinuous.mk fun s _ hμs ↦ ?_
  let t := toMeasurable (effectiveMeasure μ ν) s
  have ht_meas : MeasurableSet t := measurableSet_toMeasurable (effectiveMeasure μ ν) s
  have ht_zero : effectiveMeasure μ ν t = 0 := by
    rw [measure_toMeasurable]
    exact hμs
  rw [effectiveMeasure_def, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hu ↦ hs.subtype_image hu) μ ht_meas] at ht_zero
  let A : Set X := Subtype.val '' t
  have hA_meas : MeasurableSet A := hs.subtype_image ht_meas
  have hlint : ∫⁻ x in A, μ.rnDeriv ν x ∂ν = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.setLIntegral_rnDeriv_le A).trans_eq ht_zero)
  rw [setLIntegral_eq_zero_iff hA_meas (Measure.measurable_rnDeriv μ ν)] at hlint
  have hνA : ν A = 0 := by
    have hnot : ∀ᵐ x ∂ν, x ∉ A := by
      filter_upwards [hlint] with x hx_zero hxA
      rcases hxA with ⟨y, hy, rfl⟩
      have hy_pos : 0 < (μ.rnDeriv ν y.1).toReal := y.2
      have hne : μ.rnDeriv ν y.1 ≠ 0 := fun h0 ↦ by simp [h0] at hy_pos
      exact hne (hx_zero ⟨y, hy, rfl⟩)
    simpa [ae_iff] using hnot
  rw [← nonpos_iff_eq_zero]
  calc effectiveRefMeasure μ ν s
      ≤ effectiveRefMeasure μ ν t := measure_mono (subset_toMeasurable _ s)
    _ = ν A := by
        rw [effectiveRefMeasure_def, Measure.comap_apply Subtype.val Subtype.val_injective
          (fun _ hu ↦ hs.subtype_image hu) ν ht_meas]
    _ = 0 := hνA

/-- `effectiveRefMeasure μ ν` is nonzero when `μ` is nonzero finite and `μ ≪ ν`. -/
theorem effectiveRefMeasure_neZero {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν) :
    NeZero (effectiveRefMeasure μ ν) := by
  have hne := effectiveMeasure_neZero μ ν hμν
  refine ⟨fun h ↦ ?_⟩
  have hac := effectiveMeasure_ac hμν
  rw [h, Measure.absolutelyContinuous_zero_iff] at hac
  exact NeZero.ne (effectiveMeasure μ ν) hac

/-- Normalized Radon–Nikodym derivative on `effectiveSupport μ ν` agrees `effectiveMeasure`-a.e.
with `normRnDeriv μ ν ∘ Subtype.val`. -/
theorem normRnDeriv_effective {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    ∀ᵐ y ∂(effectiveMeasure μ ν),
      normRnDeriv (effectiveMeasure μ ν) (effectiveRefMeasure μ ν) y = normRnDeriv μ ν y.1 := by
  have hs := measurableSet_effectiveSupport μ ν
  have hemb : MeasurableEmbedding (Subtype.val : effectiveSupport μ ν → X) :=
    MeasurableEmbedding.subtype_coe hs
  have hfin_μ : IsFiniteMeasure (effectiveMeasure μ ν) := effectiveMeasure_isFinite μ ν
  have hfin_ν : IsFiniteMeasure (effectiveRefMeasure μ ν) := effectiveRefMeasure_isFinite μ ν
  have hmap_rn : (fun y : effectiveSupport μ ν ↦
      ((effectiveMeasure μ ν).map Subtype.val).rnDeriv
        ((effectiveRefMeasure μ ν).map Subtype.val) y.1) =ᵐ[effectiveRefMeasure μ ν]
      (effectiveMeasure μ ν).rnDeriv (effectiveRefMeasure μ ν) :=
    hemb.rnDeriv_map (effectiveMeasure μ ν) (effectiveRefMeasure μ ν)
  have hmap_μ : (effectiveMeasure μ ν).map Subtype.val = μ.restrict (effectiveSupport μ ν) :=
    map_subtype_val_comap μ hs
  have hmap_ν : (effectiveRefMeasure μ ν).map Subtype.val = ν.restrict (effectiveSupport μ ν) :=
    map_subtype_val_comap ν hs
  have hrn_rest :
      (μ.restrict (effectiveSupport μ ν)).rnDeriv (ν.restrict (effectiveSupport μ ν)) =ᵐ[
        ν.restrict (effectiveSupport μ ν)] μ.rnDeriv ν := by
    have h1 : (μ.restrict (effectiveSupport μ ν)).rnDeriv ν =ᵐ[ν]
        (effectiveSupport μ ν).indicator (μ.rnDeriv ν) :=
      Measure.rnDeriv_restrict μ ν hs
    have hms : (ν.restrict (effectiveSupport μ ν)) ⟂ₘ (ν.restrict (effectiveSupport μ ν)ᶜ) :=
      ⟨(effectiveSupport μ ν)ᶜ, hs.compl,
        by rw [Measure.restrict_apply hs.compl, Set.compl_inter_self, measure_empty],
        by rw [Measure.restrict_apply hs.compl.compl, Set.compl_inter_self, measure_empty]⟩
    have h2 : (μ.restrict (effectiveSupport μ ν)).rnDeriv ν =ᵐ[ν.restrict (effectiveSupport μ ν)]
        (μ.restrict (effectiveSupport μ ν)).rnDeriv (ν.restrict (effectiveSupport μ ν)) := by
      have h2' := Measure.rnDeriv_add_right_of_mutuallySingular
        (μ := μ.restrict (effectiveSupport μ ν)) hms
      rwa [Measure.restrict_add_restrict_compl hs] at h2'
    filter_upwards [ae_restrict_of_ae h1, h2, ae_restrict_mem hs] with x hx1 hx2 hx_mem
    rw [← hx2, hx1, Set.indicator_of_mem hx_mem]
  rw [← hmap_ν] at hrn_rest
  rw [Filter.EventuallyEq, hemb.ae_map_iff] at hrn_rest
  have hrn_eq : (effectiveMeasure μ ν).rnDeriv (effectiveRefMeasure μ ν) =ᵐ[effectiveRefMeasure μ ν]
      fun y : effectiveSupport μ ν ↦ μ.rnDeriv ν y.1 := by
    filter_upwards [hmap_rn, hrn_rest] with y hy1 hy2
    rw [hmap_μ] at hy1
    exact hy1.symm.trans hy2
  have huniv : (effectiveMeasure μ ν).real Set.univ = μ.real Set.univ :=
    effectiveMeasure_real_univ μ ν hμν
  filter_upwards [effectiveMeasure_ac hμν hrn_eq] with y hy
  rw [normRnDeriv_def, normRnDeriv_def, huniv, hy]

end Papers.arxiv_2608_13917
