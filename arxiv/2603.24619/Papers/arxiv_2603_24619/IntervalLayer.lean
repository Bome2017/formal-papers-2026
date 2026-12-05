module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Lela, "The Born Rule as the Unique
   Refinement-Stable Induced Weight on Robust Record Sectors", arXiv:2603.24619 (v1),
   https://arxiv.org/abs/2603.24619. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2603_24619.Examples
public import Papers.arxiv_2603_24619.IntervalSectors

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Order.IntermediateValue

/-!
# Infinite-Dimensional Binary-Saturated Record Layer on $L^2([0, 1))$

This module constructs an infinite-dimensional admissible Hilbert record layer
`intervalRecordLayer` on $L^2([0, 1))$ over $[0, 1) \times \mathbb{R}$ equipped with product
Lebesgue measure, establishing joint non-vacuity of all structural hypotheses of
`arXiv:2603.24619v1` under standard Lean axioms.

## Main declarations

- `unitSubMeasure`, `intervalProdMeasure`, `rectBundle`, `intervalBundle`, and
  `intervalRecordLayer`: Admissible Hilbert record layer on `L2Unit` with subgraph continuation
  bundles `{ (x, y) | x ∈ canonicalSupport R ∧ 0 ≤ y < ‖Ψ x‖ ^ 2 }`.
- `intervalRecordLayer_nondegenerate`, `intervalRecordLayer_hasInternalEquivalence`, and
  `intervalRecordLayer_isBinarySaturated`: Proofs of non-degeneracy, internal equivalence, and
  admissible binary saturation via dominated convergence and the intermediate value theorem.
- `intervalRecordLayer_quadratic_uniqueness`, `intervalRecordLayer_born_rule_of_normalized`, and
  `intervalRecordLayer_born_rule_of_normalized_bundle`: Concrete instantiations of
  `RecordLayer.inducedWeight_eq_const_mul_norm_sq`, `RecordLayer.born_rule_of_normalized`, and
  `RecordLayer.born_rule_of_normalized_bundle`.

## Source correspondence

- `\label{thm:quadratic-uniqueness}`: `intervalRecordLayer`,
  `intervalRecordLayer_nondegenerate`, `intervalRecordLayer_hasInternalEquivalence`,
  `intervalRecordLayer_isBinarySaturated`, and `intervalRecordLayer_quadratic_uniqueness`
- `\label{cor:normalized-quadratic-weight}`: `intervalRecordLayer_born_rule_of_normalized` and
  `intervalRecordLayer_born_rule_of_normalized_bundle`
-/

public section

namespace Papers.arxiv_2603_24619

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

section IntervalRecordLayer

/-- Lebesgue measure comapped to the subtype `Set.Ico (0 : ℝ) 1`. -/
noncomputable def unitSubMeasure : Measure (Set.Ico (0 : ℝ) 1) := Measure.comap Subtype.val volume

/-- Product Lebesgue measure on `Set.Ico (0 : ℝ) 1 × ℝ`. -/
noncomputable def intervalProdMeasure : Measure (Set.Ico (0 : ℝ) 1 × ℝ) :=
  unitSubMeasure.prod volume

/-- Subgraph continuation bundle `{ (x, y) : Set.Ico (0 : ℝ) 1 × ℝ | (x : ℝ) ∈ s ∧ 0 ≤ y < f x }`
over a support set `s : Set ℝ` and height profile `f : ℝ → ℝ`. -/
def rectBundle (s : Set ℝ) (f : ℝ → ℝ) : Set (Set.Ico (0 : ℝ) 1 × ℝ) :=
  { p : Set.Ico (0 : ℝ) 1 × ℝ | (p.1 : ℝ) ∈ s ∧ 0 ≤ p.2 ∧ p.2 < f p.1 }

/-- Membership characterization for `rectBundle`. -/
@[simp]
theorem mem_rectBundle_iff (s : Set ℝ) (f : ℝ → ℝ) (p : Set.Ico (0 : ℝ) 1 × ℝ) :
    p ∈ rectBundle s f ↔ (p.1 : ℝ) ∈ s ∧ 0 ≤ p.2 ∧ p.2 < f p.1 := by
  rfl

/-- `rectBundle s f` is measurable whenever `s` and `f` are measurable. -/
theorem measurableSet_rectBundle {s : Set ℝ} (hs : MeasurableSet s)
    {f : ℝ → ℝ} (hf : Measurable f) : MeasurableSet (rectBundle s f) :=
  (hs.preimage (measurable_subtype_coe.comp measurable_fst)).inter
    ((measurableSet_Ici.preimage measurable_snd).inter
      (measurableSet_lt measurable_snd (hf.comp (measurable_subtype_coe.comp measurable_fst))))

/-- Product measure of `rectBundle s f` equals the lower Lebesgue integral of `f` over `s`. -/
theorem intervalProdMeasure_rectBundle {s : Set ℝ} (hs : MeasurableSet s)
    {f : ℝ → ℝ} (hf : Measurable f) :
    intervalProdMeasure (rectBundle s f) =
      ∫⁻ x in s, ENNReal.ofReal (f x) ∂unitIntervalMeasure := by
  rw [intervalProdMeasure, Measure.prod_apply (measurableSet_rectBundle hs hf)]
  have hFiber : (fun x : Set.Ico (0 : ℝ) 1 ↦ volume (Prod.mk x ⁻¹' rectBundle s f)) =
      fun x : Set.Ico (0 : ℝ) 1 ↦ s.indicator (fun y : ℝ ↦ ENNReal.ofReal (f y)) x := by
    ext x; by_cases hx : (x : ℝ) ∈ s
    · have hPre : Prod.mk x ⁻¹' rectBundle s f = Set.Ico 0 (f x) := by ext y; simp [rectBundle, hx]
      rw [hPre, Real.volume_Ico, sub_zero, Set.indicator_of_mem hx]
    · have hPre : Prod.mk x ⁻¹' rectBundle s f = ∅ := by ext y; simp [rectBundle, hx]
      rw [hPre, measure_empty, Set.indicator_of_notMem hx]
  have hMap : unitSubMeasure.map ((↑) : Set.Ico (0 : ℝ) 1 → ℝ) = unitIntervalMeasure := by
    rw [unitSubMeasure, map_comap_subtype_coe measurableSet_Ico volume, unitIntervalMeasure_def]
  rw [hFiber, ← lintegral_map (hf.ennreal_ofReal.indicator hs) measurable_subtype_coe, hMap,
    lintegral_indicator hs]

/-- Continuation bundle for `intervalRecordLayer` given by `rectBundle (canonicalSupport R)` with
height profile `x ↦ ‖(Ψ : ℝ → ℂ) x‖ ^ 2`. -/
noncomputable def intervalBundle (Ψ : L2Unit) (R : ClosedSubmodule ℂ L2Unit) :
    Set (Set.Ico (0 : ℝ) 1 × ℝ) :=
  rectBundle (canonicalSupport R) (fun x ↦ ‖(Ψ : ℝ → ℂ) x‖ ^ 2)

private lemma integrable_norm_sq_L2Unit (Ψ : L2Unit) :
    Integrable (fun x : ℝ ↦ ‖(Ψ : ℝ → ℂ) x‖ ^ 2) unitIntervalMeasure :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Ψ)).mp (Lp.memLp Ψ)

private lemma intervalProdMeasure_intervalBundle_ne_top (Ψ : L2Unit)
    (R : ClosedSubmodule ℂ L2Unit) : intervalProdMeasure (intervalBundle Ψ R) ≠ ⊤ := by
  rw [intervalBundle, intervalProdMeasure_rectBundle (measurableSet_canonicalSupport R)
    ((Lp.stronglyMeasurable Ψ).measurable.norm.pow_const 2),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_L2Unit Ψ).integrableOn
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

private lemma intervalProdMeasure_real_intervalBundle (Ψ : L2Unit)
    (R : ClosedSubmodule ℂ L2Unit) :
    intervalProdMeasure.real (intervalBundle Ψ R) =
      ∫ x in canonicalSupport R, ‖(Ψ : ℝ → ℂ) x‖ ^ 2 ∂unitIntervalMeasure := by
  rw [measureReal_def, intervalBundle,
    intervalProdMeasure_rectBundle (measurableSet_canonicalSupport R)
      ((Lp.stronglyMeasurable Ψ).measurable.norm.pow_const 2),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_L2Unit Ψ).integrableOn
      (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_canonicalSupport R)
      fun _ _ ↦ sq_nonneg _)]

/-- Admissible Hilbert record layer on `L2Unit` over `Set.Ico (0 : ℝ) 1 × ℝ` with product
Lebesgue measure `intervalProdMeasure`, whose robust record sectors are subspaces supported on
finite unions of half-open subintervals of `[0, 1)`. -/
noncomputable def intervalRecordLayer :
    RecordLayer ℂ L2Unit (Set.Ico (0 : ℝ) 1 × ℝ) where
  states := Set.univ
  smul_mem_states := by intro _ _ _ _; exact Set.mem_univ _
  IsRobustSector R := ∃ s : Set ℝ, IsFiniteHalfOpenUnion s ∧ R = sectorOfSet s
  admissibleBundles :=
    { B : Set (Set.Ico (0 : ℝ) 1 × ℝ) | MeasurableSet B ∧ intervalProdMeasure B ≠ ⊤ }
  bundle := intervalBundle
  bundle_mem := by
    intro Ψ _ R _
    exact ⟨measurableSet_rectBundle (measurableSet_canonicalSupport R)
      ((Lp.stronglyMeasurable Ψ).measurable.norm.pow_const 2),
      intervalProdMeasure_intervalBundle_ne_top Ψ R⟩
  valuation B := intervalProdMeasure.real B
  valuation_nonneg := by intro B _; exact ENNReal.toReal_nonneg
  valuation_union := by
    intro B₁ B₂ hB₁ hB₂ _ hDisj; exact measureReal_union hDisj hB₂.1 hB₁.2 hB₂.2
  IsAdmissibleSplit _ R R₁ R₂ :=
    R₁ ⊔ R₂ = R ∧
      (R₁ : Submodule ℂ L2Unit) ⟂ (R₂ : Submodule ℂ L2Unit) ∧
      (∃ s : Set ℝ, IsFiniteHalfOpenUnion s ∧ R₁ = sectorOfSet s) ∧
      (∃ s : Set ℝ, IsFiniteHalfOpenUnion s ∧ R₂ = sectorOfSet s)
  bundle_subset_of_le := by
    intro Ψ _ R₁ R hR₁ hR hLe p hp
    have hSub : canonicalSupport R₁ ⊆ canonicalSupport R := by
      rw [← sectorOfSet_le_iff_subset (isFiniteHalfOpenUnion_canonicalSupport R₁)
        (isFiniteHalfOpenUnion_canonicalSupport R),
        sectorOfSet_canonicalSupport hR₁, sectorOfSet_canonicalSupport hR]
      exact hLe
    exact ⟨hSub hp.1, hp.2⟩
  disjoint_of_isAdmissibleSplit := by
    intro Ψ _ R R₁ R₂ _ hSplit; rcases hSplit with ⟨_, hOrtho, hR₁, hR₂⟩
    have hEmpty : canonicalSupport R₁ ∩ canonicalSupport R₂ = ∅ := by
      refine eq_empty_of_isFiniteHalfOpenUnion_of_trivial
        ((isFiniteHalfOpenUnion_canonicalSupport R₁).inter
          (isFiniteHalfOpenUnion_canonicalSupport R₂)) fun f hf ↦ ?_
      have hf₁ : f ∈ R₁ := sectorOfSet_canonicalSupport hR₁ ▸
        sectorOfSet_mono ((isFiniteHalfOpenUnion_canonicalSupport R₁).inter
          (isFiniteHalfOpenUnion_canonicalSupport R₂)).measurableSet
          (measurableSet_canonicalSupport R₁) Set.inter_subset_left hf
      have hf₂ : f ∈ R₂ := sectorOfSet_canonicalSupport hR₂ ▸
        sectorOfSet_mono ((isFiniteHalfOpenUnion_canonicalSupport R₁).inter
          (isFiniteHalfOpenUnion_canonicalSupport R₂)).measurableSet
          (measurableSet_canonicalSupport R₂) Set.inter_subset_right hf
      exact inner_self_eq_zero.mp (hOrtho.inner_eq hf₁ hf₂)
    rw [Set.disjoint_left]; intro p hp₁ hp₂
    have hMem : (p.1 : ℝ) ∈ canonicalSupport R₁ ∩ canonicalSupport R₂ := ⟨hp₁.1, hp₂.1⟩
    rw [hEmpty] at hMem; exact hMem
  subset_union_of_isAdmissibleSplit := by
    intro Ψ _ R R₁ R₂ hR hSplit p hp; rcases hSplit with ⟨hSup, _, hR₁, hR₂⟩
    have hUnion := (isFiniteHalfOpenUnion_canonicalSupport R₁).union
      (isFiniteHalfOpenUnion_canonicalSupport R₂)
    have hSub : canonicalSupport R ⊆ canonicalSupport R₁ ∪ canonicalSupport R₂ := by
      rw [← sectorOfSet_le_iff_subset (isFiniteHalfOpenUnion_canonicalSupport R) hUnion,
        sectorOfSet_canonicalSupport hR, ← hSup]
      refine sup_le ?_ ?_
      · conv_lhs => rw [← sectorOfSet_canonicalSupport hR₁]
        rw [sectorOfSet_le_iff_subset (isFiniteHalfOpenUnion_canonicalSupport R₁) hUnion]
        exact Set.subset_union_left
      · conv_lhs => rw [← sectorOfSet_canonicalSupport hR₂]
        rw [sectorOfSet_le_iff_subset (isFiniteHalfOpenUnion_canonicalSupport R₂) hUnion]
        exact Set.subset_union_right
    rcases hSub hp.1 with hMem | hMem
    · exact Or.inl ⟨hMem, hp.2⟩
    · exact Or.inr ⟨hMem, hp.2⟩

/-- Characterization of robust record sectors in `intervalRecordLayer`. -/
@[simp]
theorem intervalRecordLayer_isRobustSector_iff (R : ClosedSubmodule ℂ L2Unit) :
    intervalRecordLayer.IsRobustSector R ↔
      ∃ s : Set ℝ, IsFiniteHalfOpenUnion s ∧ R = sectorOfSet s := by
  rfl

/-- Characterization of admissible splits in `intervalRecordLayer`. -/
@[simp]
theorem intervalRecordLayer_isAdmissibleSplit_iff (Ψ : L2Unit)
    (R R₁ R₂ : ClosedSubmodule ℂ L2Unit) :
    intervalRecordLayer.IsAdmissibleSplit Ψ R R₁ R₂ ↔
      R₁ ⊔ R₂ = R ∧
        (R₁ : Submodule ℂ L2Unit) ⟂ (R₂ : Submodule ℂ L2Unit) ∧
        (∃ s : Set ℝ, IsFiniteHalfOpenUnion s ∧ R₁ = sectorOfSet s) ∧
        (∃ s : Set ℝ, IsFiniteHalfOpenUnion s ∧ R₂ = sectorOfSet s) := by
  rfl

private lemma intervalRecordLayer_inducedWeight_eq (Ψ : L2Unit)
    {R : ClosedSubmodule ℂ L2Unit} (hR : intervalRecordLayer.IsRobustSector R) :
    intervalRecordLayer.inducedWeight Ψ R = ‖projectedComponent R Ψ‖ ^ 2 := by
  rw [RecordLayer.inducedWeight_def]
  change intervalProdMeasure.real (intervalBundle Ψ R) = ‖projectedComponent R Ψ‖ ^ 2
  rw [intervalProdMeasure_real_intervalBundle,
    ← norm_sq_projectedComponent_sectorOfSet (measurableSet_canonicalSupport R) Ψ,
    sectorOfSet_canonicalSupport ((intervalRecordLayer_isRobustSector_iff R).mp hR)]

/-- `intervalRecordLayer` is non-degenerate, witnessed by the constant unit function and `⊤`. -/
theorem intervalRecordLayer_nondegenerate :
    ∃ Ψ₀ ∈ intervalRecordLayer.states, ∃ R₀ : ClosedSubmodule ℂ L2Unit,
      intervalRecordLayer.IsRobustSector R₀ ∧ projectedComponent R₀ Ψ₀ ≠ 0 := by
  let Ψ₀ : L2Unit := Lp.const 2 unitIntervalMeasure (1 : ℂ)
  refine ⟨Ψ₀, Set.mem_univ _, ⊤, (intervalRecordLayer_isRobustSector_iff ⊤).mpr
    ⟨Set.Ico 0 1, isFiniteHalfOpenUnion_Ico le_rfl le_rfl, sectorOfSet_Ico_zero_one.symm⟩, ?_⟩
  rw [projectedComponent_top]; intro hZero
  have hNorm := congrArg norm hZero
  rw [norm_Lp_const_unit, norm_one, norm_zero] at hNorm
  exact one_ne_zero hNorm

/-- `intervalRecordLayer` satisfies the internal equivalence principle. -/
theorem intervalRecordLayer_hasInternalEquivalence :
    intervalRecordLayer.HasInternalEquivalence :=
  intervalRecordLayer.hasInternalEquivalence_of_inducedWeight_eq (g := fun r ↦ r ^ 2)
    fun Ψ _ _ hR ↦ intervalRecordLayer_inducedWeight_eq Ψ hR

private lemma continuous_prefixIntegral (Ψ : L2Unit) {s : Set ℝ} (hs : MeasurableSet s) :
    Continuous fun t : ℝ ↦
      ∫ x, (s ∩ Set.Ico 0 t).indicator (fun y ↦ ‖(Ψ : ℝ → ℂ) y‖ ^ 2) x ∂unitIntervalMeasure := by
  rw [continuous_iff_continuousAt]; intro t₀
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ‖(Ψ : ℝ → ℂ) x‖ ^ 2) ?_ ?_ (integrable_norm_sq_L2Unit Ψ) ?_
  · exact Eventually.of_forall fun t ↦
      (integrable_norm_sq_L2Unit Ψ).aestronglyMeasurable.indicator (hs.inter measurableSet_Ico)
  · refine Eventually.of_forall fun t ↦ Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)]
    exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ sq_nonneg _) x
  · have hNe : ∀ᵐ x ∂unitIntervalMeasure, x ≠ t₀ := by
      rw [ae_iff]
      have hSet : {a : ℝ | ¬ a ≠ t₀} = {t₀} := by ext a; simp
      rw [hSet, unitIntervalMeasure_def, Measure.restrict_apply (measurableSet_singleton t₀)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    filter_upwards [hNe] with x hx; refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne hx with hxt | htx
    · filter_upwards [Ioi_mem_nhds hxt] with t ht
      by_cases hxs : x ∈ s
      · by_cases hx0 : 0 ≤ x
        · rw [Set.indicator_of_mem (s := s ∩ Set.Ico 0 t₀) ⟨hxs, hx0, hxt⟩,
            Set.indicator_of_mem (s := s ∩ Set.Ico 0 t) ⟨hxs, hx0, ht⟩]
        · simp [hxs, hx0]
      · simp [hxs]
    · filter_upwards [Iio_mem_nhds htx] with t ht
      rw [Set.indicator_of_notMem (s := s ∩ Set.Ico 0 t₀) (fun h ↦ (not_le_of_gt h.2.2) htx.le),
        Set.indicator_of_notMem (s := s ∩ Set.Ico 0 t) (fun h ↦ (not_le_of_gt h.2.2) ht.le)]

/-- `intervalRecordLayer` satisfies admissible binary saturation, proved by applying the
intermediate value theorem to the prefix integral `t ↦ ∫_{s ∩ [0, t)} ‖Ψ‖²` via dominated
convergence. -/
theorem intervalRecordLayer_isBinarySaturated :
    intervalRecordLayer.IsBinarySaturated := by
  rw [RecordLayer.isBinarySaturated_iff]; intro Ψ _ R hR r₁ r₂ hr₁ hr₂ hSq
  set s : Set ℝ := canonicalSupport R
  have hsUnion := isFiniteHalfOpenUnion_canonicalSupport R
  have hsMeas := hsUnion.measurableSet
  have hsSub := hsUnion.subset_Ico
  let F : ℝ → ℝ := fun t ↦
    ∫ x, (s ∩ Set.Ico 0 t).indicator (fun y ↦ ‖(Ψ : ℝ → ℂ) y‖ ^ 2) x ∂unitIntervalMeasure
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = ‖projectedComponent R Ψ‖ ^ 2 := by
    have hInter : s ∩ Set.Ico 0 1 = s := Set.inter_eq_self_of_subset_left hsSub
    rw [← sectorOfSet_canonicalSupport ((intervalRecordLayer_isRobustSector_iff R).mp hR),
      norm_sq_projectedComponent_sectorOfSet hsMeas Ψ]
    simp only [F, hInter]; rw [integral_indicator hsMeas]
  have hMemIcc : r₁ ^ 2 ∈ Set.Icc (F 0) (F 1) := by
    rw [hF0, hF1, ← hSq]; exact ⟨sq_nonneg r₁, le_add_of_nonneg_right (sq_nonneg r₂)⟩
  obtain ⟨t, htIcc, htEq⟩ :=
    intermediate_value_Icc zero_le_one (continuous_prefixIntegral Ψ hsMeas).continuousOn hMemIcc
  let s₁ : Set ℝ := s ∩ Set.Ico 0 t
  let s₂ : Set ℝ := s ∩ Set.Ico t 1
  have hs₁Union := hsUnion.inter (isFiniteHalfOpenUnion_Ico le_rfl htIcc.2)
  have hs₂Union := hsUnion.inter (isFiniteHalfOpenUnion_Ico htIcc.1 le_rfl)
  have hDisj : Disjoint s₁ s₂ := by
    rw [Set.disjoint_left]; rintro x ⟨_, _, hxt⟩ ⟨_, htx, _⟩; exact (not_le_of_gt hxt) htx
  have hUnion : s₁ ∪ s₂ = s := by
    ext x; simp only [s₁, s₂, Set.mem_union, Set.mem_inter_iff, Set.mem_Ico]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hxs ↦ ?_⟩
    obtain ⟨hx0, hx1⟩ := hsSub hxs
    by_cases hxt : x < t
    · exact Or.inl ⟨hxs, hx0, hxt⟩
    · exact Or.inr ⟨hxs, not_lt.mp hxt, hx1⟩
  let R₁ : ClosedSubmodule ℂ L2Unit := sectorOfSet s₁
  let R₂ : ClosedSubmodule ℂ L2Unit := sectorOfSet s₂
  have hR₁ : intervalRecordLayer.IsRobustSector R₁ :=
    (intervalRecordLayer_isRobustSector_iff R₁).mpr ⟨s₁, hs₁Union, rfl⟩
  have hR₂ : intervalRecordLayer.IsRobustSector R₂ :=
    (intervalRecordLayer_isRobustSector_iff R₂).mpr ⟨s₂, hs₂Union, rfl⟩
  have hOrtho := sectorOfSet_isOrtho_of_disjoint hs₁Union.measurableSet hs₂Union.measurableSet hDisj
  have hSup : R₁ ⊔ R₂ = R := by
    rw [sectorOfSet_union_of_disjoint hs₁Union.measurableSet hs₂Union.measurableSet hDisj,
      hUnion, sectorOfSet_canonicalSupport ((intervalRecordLayer_isRobustSector_iff R).mp hR)]
  have hRef : intervalRecordLayer.IsAdmissibleRefinement Ψ R R₁ R₂ := by
    rw [RecordLayer.isAdmissibleRefinement_iff, intervalRecordLayer_isAdmissibleSplit_iff]
    exact ⟨hSup, hOrtho, hR₁, hR₂, hSup, hOrtho, ⟨s₁, hs₁Union, rfl⟩, ⟨s₂, hs₂Union, rfl⟩⟩
  have hNorm₁ : ‖projectedComponent R₁ Ψ‖ = r₁ := by
    have hSq₁ : ‖projectedComponent R₁ Ψ‖ ^ 2 = r₁ ^ 2 := by
      rw [norm_sq_projectedComponent_sectorOfSet hs₁Union.measurableSet Ψ,
        ← integral_indicator hs₁Union.measurableSet]
      exact htEq
    exact (sq_eq_sq₀ (norm_nonneg _) hr₁).mp hSq₁
  have hNorm₂ : ‖projectedComponent R₂ Ψ‖ = r₂ := by
    have hPyth := norm_sq_projectedComponent_of_isAdmissibleRefinement intervalRecordLayer hRef
    have hSq₂ : ‖projectedComponent R₂ Ψ‖ ^ 2 = r₂ ^ 2 := by rw [hNorm₁] at hPyth; linarith
    exact (sq_eq_sq₀ (norm_nonneg _) hr₂).mp hSq₂
  exact ⟨R₁, R₂, hRef, hNorm₁, hNorm₂⟩

/-- Instantiation of the structural quadratic uniqueness theorem on `intervalRecordLayer`,
together with uniqueness of the proportionality constant `c = 1`. -/
theorem intervalRecordLayer_quadratic_uniqueness :
    ∃ c : ℝ, 0 ≤ c ∧ c = 1 ∧
      ∀ ⦃Ψ : L2Unit⦄, Ψ ∈ intervalRecordLayer.states →
        ∀ ⦃R : ClosedSubmodule ℂ L2Unit⦄, intervalRecordLayer.IsRobustSector R →
          intervalRecordLayer.inducedWeight Ψ R = c * ‖projectedComponent R Ψ‖ ^ 2 := by
  obtain ⟨c, hc0, hc⟩ := RecordLayer.inducedWeight_eq_const_mul_norm_sq intervalRecordLayer
    intervalRecordLayer_hasInternalEquivalence intervalRecordLayer_isBinarySaturated
  have hc1 : c = 1 :=
    intervalRecordLayer.const_unique_of_nondegenerate intervalRecordLayer_nondegenerate hc
      fun Ψ _ R hR ↦ by rw [intervalRecordLayer_inducedWeight_eq Ψ hR, one_mul]
  exact ⟨c, hc0, hc1, hc⟩

private noncomputable def halfIntervalSector (i : Fin 2) : ClosedSubmodule ℂ L2Unit :=
  if i = 0 then sectorOfSet (Set.Ico 0 (1 / 2)) else sectorOfSet (Set.Ico (1 / 2) 1)

private lemma halfIntervalSector_isRobust (i : Fin 2) :
    intervalRecordLayer.IsRobustSector (halfIntervalSector i) := by
  rw [intervalRecordLayer_isRobustSector_iff]
  fin_cases i
  · exact ⟨Set.Ico 0 (1 / 2), isFiniteHalfOpenUnion_Ico le_rfl (by norm_num), rfl⟩
  · exact ⟨Set.Ico (1 / 2) 1, isFiniteHalfOpenUnion_Ico (by norm_num) le_rfl, rfl⟩

private lemma halfIntervalSector_ortho :
    Pairwise fun i j : Fin 2 ↦ (halfIntervalSector i : Submodule ℂ L2Unit) ⟂
      (halfIntervalSector j : Submodule ℂ L2Unit) := by
  have hDisj : Disjoint (Set.Ico (0 : ℝ) (1 / 2)) (Set.Ico (1 / 2) 1) := by
    rw [Set.disjoint_left]; rintro x ⟨_, hx1⟩ ⟨hx2, _⟩; linarith
  intro i j hij; fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact sectorOfSet_isOrtho_of_disjoint measurableSet_Ico measurableSet_Ico hDisj
  · exact (sectorOfSet_isOrtho_of_disjoint measurableSet_Ico measurableSet_Ico hDisj).symm
  · exact False.elim (hij rfl)

private lemma halfIntervalSector_iSup_eq_top : (⨆ i : Fin 2, halfIntervalSector i) = ⊤ := by
  have hEq : (⨆ i : Fin 2, halfIntervalSector i) = halfIntervalSector 0 ⊔ halfIntervalSector 1 :=
    le_antisymm (iSup_le fun i ↦ by fin_cases i <;> [exact le_sup_left; exact le_sup_right])
      (sup_le (le_iSup halfIntervalSector 0) (le_iSup halfIntervalSector 1))
  have hDisj : Disjoint (Set.Ico (0 : ℝ) (1 / 2)) (Set.Ico (1 / 2) 1) := by
    rw [Set.disjoint_left]; rintro x ⟨_, hx1⟩ ⟨hx2, _⟩; linarith
  rw [hEq]; simp only [halfIntervalSector, Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [sectorOfSet_union_of_disjoint measurableSet_Ico measurableSet_Ico hDisj,
    Set.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num), sectorOfSet_Ico_zero_one]

private lemma intervalRecordLayer_sum_halfInterval :
    ∑ i : Fin 2, intervalRecordLayer.inducedWeight
      (Lp.const 2 unitIntervalMeasure (1 : ℂ)) (halfIntervalSector i) = 1 := by
  have hW : ∀ i : Fin 2, intervalRecordLayer.inducedWeight
      (Lp.const 2 unitIntervalMeasure (1 : ℂ)) (halfIntervalSector i) = 1 / 2 := by
    intro i; rw [intervalRecordLayer_inducedWeight_eq _ (halfIntervalSector_isRobust i)]
    fin_cases i
    · change ‖projectedComponent (sectorOfSet (Set.Ico 0 (1 / 2)))
        (Lp.const 2 unitIntervalMeasure (1 : ℂ))‖ ^ 2 = 1 / 2
      rw [norm_sq_projectedComponent_const_one measurableSet_Ico,
        unitIntervalMeasure_real_Ico le_rfl (by norm_num) (by norm_num), sub_zero]
    · change ‖projectedComponent (sectorOfSet (Set.Ico (1 / 2) 1))
        (Lp.const 2 unitIntervalMeasure (1 : ℂ))‖ ^ 2 = 1 / 2
      rw [norm_sq_projectedComponent_const_one measurableSet_Ico,
        unitIntervalMeasure_real_Ico (by norm_num) (by norm_num) le_rfl]; norm_num
  rw [Fin.sum_univ_two, hW 0, hW 1]; norm_num

/-- Joint non-vacuity witness instantiating `RecordLayer.born_rule_of_normalized` on
`intervalRecordLayer` with the normalized constant state `Ψ₀ = Lp.const 2 unitIntervalMeasure 1`
and the orthogonal partition `[0, 1/2)` and `[1/2, 1)`. -/
theorem intervalRecordLayer_born_rule_of_normalized :
    ∀ ⦃Ψ : L2Unit⦄, Ψ ∈ intervalRecordLayer.states →
      ∀ ⦃S : ClosedSubmodule ℂ L2Unit⦄, intervalRecordLayer.IsRobustSector S →
        intervalRecordLayer.inducedWeight Ψ S = ‖projectedComponent S Ψ‖ ^ 2 := by
  have hΨ₀ : Lp.const 2 unitIntervalMeasure (1 : ℂ) ∈ intervalRecordLayer.states := Set.mem_univ _
  exact RecordLayer.born_rule_of_normalized intervalRecordLayer
    intervalRecordLayer_hasInternalEquivalence intervalRecordLayer_isBinarySaturated hΨ₀
    (by rw [norm_Lp_const_unit, norm_one]) halfIntervalSector halfIntervalSector_isRobust
    halfIntervalSector_ortho halfIntervalSector_iSup_eq_top intervalRecordLayer_sum_halfInterval

/-- Joint non-vacuity witness instantiating `RecordLayer.born_rule_of_normalized_bundle` on
`intervalRecordLayer` with `Ψ₀ = Lp.const 2 unitIntervalMeasure 1` and the orthogonal partition
`[0, 1/2)` and `[1/2, 1)`. -/
theorem intervalRecordLayer_born_rule_of_normalized_bundle :
    ∀ ⦃Ψ : L2Unit⦄, Ψ ∈ intervalRecordLayer.states →
      ∀ ⦃S : ClosedSubmodule ℂ L2Unit⦄, intervalRecordLayer.IsRobustSector S →
        intervalRecordLayer.inducedWeight Ψ S = ‖projectedComponent S Ψ‖ ^ 2 := by
  let Ψ₀ : L2Unit := Lp.const 2 unitIntervalMeasure (1 : ℂ)
  have hΨ₀ : Ψ₀ ∈ intervalRecordLayer.states := Set.mem_univ _
  have hTopRob : intervalRecordLayer.IsRobustSector ⊤ :=
    (intervalRecordLayer_isRobustSector_iff ⊤).mpr
      ⟨Set.Ico 0 1, isFiniteHalfOpenUnion_Ico le_rfl le_rfl, sectorOfSet_Ico_zero_one.symm⟩
  have hDisj : Pairwise fun i j : Fin 2 ↦ Disjoint (intervalRecordLayer.bundle Ψ₀
      (halfIntervalSector i)) (intervalRecordLayer.bundle Ψ₀ (halfIntervalSector j)) := by
    intro i j hij
    have hSup : halfIntervalSector i ⊔ halfIntervalSector j = ⊤ := by
      rw [← halfIntervalSector_iSup_eq_top,
        le_antisymm (iSup_le fun k ↦ by fin_cases k <;> [exact le_sup_left; exact le_sup_right])
          (sup_le (le_iSup halfIntervalSector 0) (le_iSup halfIntervalSector 1))]
      fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · rfl
      · exact sup_comm _ _
      · exact False.elim (hij rfl)
    refine intervalRecordLayer.disjoint_of_isAdmissibleSplit hΨ₀ hTopRob ?_
    rw [intervalRecordLayer_isAdmissibleSplit_iff]
    exact ⟨hSup, halfIntervalSector_ortho hij,
      (intervalRecordLayer_isRobustSector_iff _).mp (halfIntervalSector_isRobust i),
      (intervalRecordLayer_isRobustSector_iff _).mp (halfIntervalSector_isRobust j)⟩
  have hUnionMem : ∀ t : Finset (Fin 2), (⋃ i ∈ t, intervalRecordLayer.bundle Ψ₀
      (halfIntervalSector i)) ∈ intervalRecordLayer.admissibleBundles := fun t ↦
    ⟨Finset.measurableSet_biUnion t fun i _ ↦
      measurableSet_rectBundle (measurableSet_canonicalSupport (halfIntervalSector i))
        ((Lp.stronglyMeasurable Ψ₀).measurable.norm.pow_const 2),
     (measure_biUnion_lt_top (Finset.finite_toSet t) fun i _ ↦
       (intervalProdMeasure_intervalBundle_ne_top Ψ₀ (halfIntervalSector i)).lt_top).ne⟩
  have hTot : intervalRecordLayer.valuation
      (⋃ i : Fin 2, intervalRecordLayer.bundle Ψ₀ (halfIntervalSector i)) = 1 := by
    rw [show (⋃ i : Fin 2, intervalRecordLayer.bundle Ψ₀ (halfIntervalSector i)) =
        ⋃ i ∈ (Finset.univ : Finset (Fin 2)),
          intervalRecordLayer.bundle Ψ₀ (halfIntervalSector i) by simp,
      intervalRecordLayer.valuation_biUnion_of_pairwiseDisjoint hΨ₀ Finset.univ halfIntervalSector
        (fun i _ ↦ halfIntervalSector_isRobust i) hDisj (fun t _ ↦ hUnionMem t)]
    exact intervalRecordLayer_sum_halfInterval
  exact RecordLayer.born_rule_of_normalized_bundle intervalRecordLayer
    intervalRecordLayer_hasInternalEquivalence intervalRecordLayer_isBinarySaturated
    hΨ₀ (by rw [norm_Lp_const_unit, norm_one]) halfIntervalSector halfIntervalSector_isRobust
    halfIntervalSector_ortho halfIntervalSector_iSup_eq_top hDisj hUnionMem hTot

end IntervalRecordLayer

end Papers.arxiv_2603_24619
