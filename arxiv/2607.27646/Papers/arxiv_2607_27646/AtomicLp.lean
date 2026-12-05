/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min-Ruei Lin, "Metric Rigidity in Anchored
   Sobolev Spaces on Intervals", arXiv:2607.27646v1, https://arxiv.org/abs/2607.27646. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.27646/README.md.
-/

public import Papers.arxiv_2607_27646.AnchoredSobolev

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport

/-!
# Atomic $L^p$ Representation, Base-Point Invariance, and Lattice Atoms

This module establishes the core structural results of Section 2 of `arXiv:2607.27646v1`:

1. **Atomic and continuous coordinate embeddings** (`atomCoord`, `contCoord`) into
   `Lp ℂ p (augmentedMeasure k a b)` for `1 ≤ p ≤ ∞`.
2. **Anchored Sobolev norm** (`NormedAddCommGroup`, `NormedSpace ℂ`) on
   `AnchoredSobolev k p hab hx₀` with explicit $p < \infty$ and $p = \infty$ formulas
   (`norm_eq_of_ne_top`, `norm_eq_top`).
3. **Proposition 2.1 (`anchoredSobolevToLpEquiv`, `anchoredSobolevToLpEquiv_isOrderIso`)**:
   explicit complex-linear isometric order isomorphism
   $$J : W^{k,p}(a, b) \simeqₗᵢ[\mathbb{C}] L^p(X, \mathfrak{A}, \mu)$$
   via Taylor polynomials and iterated interval integrals (equation (2.2)).
4. **Remark 2.7 (`basePointChangeOrderIso`)**: independence of the anchored Sobolev space up to
   complex-linear isometric order isomorphism on the choice of base point $x_0 \in (a, b)$.
5. **Proposition 2.2 (`isLatticeAtom_augmentedLp_iff`, `isNormOneLatticeAtom_augmentedLp_iff`)**:
   complete classification of lattice atoms $\{c\,\chi_{\{*^j\}} : c > 0,\, 0 \le j < k\}$ and
   positive norm-one lattice atoms $\{\chi_{\{*^j\}} : 0 \le j < k\}$ of
   $L^p(X, \mathfrak{A}, \mu)$.

## Main declarations

* `Papers.«arxiv-2607.27646».augmentedMeasure_singleton_inl`
* `Papers.«arxiv-2607.27646».atomCoord`, `Papers.«arxiv-2607.27646».norm_atomCoord`
* `Papers.«arxiv-2607.27646».contCoord`
* `Papers.«arxiv-2607.27646».AnchoredSobolev.norm_eq_of_ne_top`
* `Papers.«arxiv-2607.27646».AnchoredSobolev.norm_eq_top`
* `Papers.«arxiv-2607.27646».anchoredSobolevToLpEquiv`
* `Papers.«arxiv-2607.27646».anchoredSobolevToLpEquiv_isOrderIso`
* `Papers.«arxiv-2607.27646».basePointChangeOrderIso`
* `Papers.«arxiv-2607.27646».isLatticeAtom_augmentedLp_iff`
* `Papers.«arxiv-2607.27646».isNormOneLatticeAtom_augmentedLp_iff`

## Source correspondence

* `METRIC_RIGIDITY_IN_ANCHORED_SOBOLEV_SPACES_ON_INTERVALS.tex`
  (`arXiv:2607.27646v1`, Section 2): equation `(2.1)`, `\label{prop:2.1}`,
  equation `(2.2)`, `\label{prop:2.2}`, `\label{rmk:2.7}`.
-/

public section

namespace Papers.arxiv_2607_27646

open MeasureTheory Set Filter TopologicalSpace intervalIntegral TauCeti
open scoped ComplexOrder ENNReal Interval NNReal

section AtomicCoordinates

private lemma measurableSet_singleton_inl (k : ℕ) (j : Fin k) :
    MeasurableSet ({Sum.inl j} : Set (Fin k ⊕ ℝ)) := by
  have hsing : ({Sum.inl j} : Set (Fin k ⊕ ℝ)) = (Sum.inl : Fin k → Fin k ⊕ ℝ) '' {j} := by
    simp
  rw [hsing]
  exact MeasurableEmbedding.inl.measurableSet_image.mpr (measurableSet_singleton j)

/-- Each discrete atom `{Sum.inl j}` has measure `1` under `augmentedMeasure k a b`. -/
theorem augmentedMeasure_singleton_inl (k : ℕ) (a b : ℝ) (j : Fin k) :
    augmentedMeasure k a b {Sum.inl j} = 1 := by
  rw [augmentedMeasure_def]
  rw [add_apply, Measure.map_apply measurable_inl (measurableSet_singleton_inl k j),
    Measure.map_apply measurable_inr (measurableSet_singleton_inl k j)]
  have hpre1 : (Sum.inl (α := Fin k) (β := ℝ)) ⁻¹' {Sum.inl j} = {j} := by
    ext i
    simp
  have hpre2 : (Sum.inr (α := Fin k) (β := ℝ)) ⁻¹' {Sum.inl j} = ∅ := by
    ext x
    simp
  rw [hpre1, hpre2, Measure.count_singleton, measure_empty, add_zero]

/-- Pullback of any measurable subset of `ℝ` under `Sum.inr` preserves measure. -/
theorem augmentedMeasure_image_inr (k : ℕ) (a b : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    augmentedMeasure k a b (Sum.inr '' s) = volume.restrict (intervalOpen a b : Set ℝ) s := by
  rw [augmentedMeasure_def]
  have himg : MeasurableSet ((Sum.inr : ℝ → Fin k ⊕ ℝ) '' s) :=
    MeasurableEmbedding.inr.measurableSet_image.mpr hs
  rw [add_apply, Measure.map_apply measurable_inl himg,
    Measure.map_apply measurable_inr himg]
  have hpre1 : (Sum.inl (α := Fin k) (β := ℝ)) ⁻¹' (Sum.inr '' s) = ∅ := by
    ext i
    simp
  have hpre2 : (Sum.inr (α := Fin k) (β := ℝ)) ⁻¹' (Sum.inr '' s) = s :=
    Set.preimage_image_eq s Sum.inr_injective
  rw [hpre1, hpre2, measure_empty, zero_add]

private noncomputable def atomIndicator (k : ℕ) (j : Fin k) : Fin k ⊕ ℝ → ℂ :=
  Set.indicator {Sum.inl j} (fun _ ↦ (1 : ℂ))

private lemma memLp_atomIndicator (k : ℕ) (a b : ℝ) (p : ℝ≥0∞) (j : Fin k) :
    MemLp (atomIndicator k j) p (augmentedMeasure k a b) :=
  memLp_indicator_const p (measurableSet_singleton_inl k j).nullMeasurableSet (1 : ℂ)
    (Or.inr (by rw [augmentedMeasure_singleton_inl]; exact ENNReal.one_ne_top))

/-- The `j`-th atomic basis element `χ_{{*^{(j)}}}` in `Lp ℂ p (augmentedMeasure k a b)`. -/
noncomputable def atomCoord (k : ℕ) (a b : ℝ) (p : ℝ≥0∞) (j : Fin k) :
    Lp ℂ p (augmentedMeasure k a b) :=
  (memLp_atomIndicator k a b p j).toLp (atomIndicator k j)

theorem coeFn_atomCoord (k : ℕ) (a b : ℝ) (p : ℝ≥0∞) (j : Fin k) :
    (atomCoord k a b p j : Fin k ⊕ ℝ → ℂ) =ᵐ[augmentedMeasure k a b]
      Set.indicator {Sum.inl j} (fun _ ↦ (1 : ℂ)) :=
  MemLp.coeFn_toLp _

theorem atomCoord_apply_inl (k : ℕ) (a b : ℝ) (p : ℝ≥0∞) (j i : Fin k) :
    (atomCoord k a b p j) (Sum.inl i) = if i = j then 1 else 0 := by
  have hae : ∀ᵐ x ∂augmentedMeasure k a b,
      (atomCoord k a b p j) x = Set.indicator {Sum.inl j} (fun _ ↦ (1 : ℂ)) x :=
    coeFn_atomCoord k a b p j
  rw [ae_iff (μ := augmentedMeasure k a b)] at hae
  have hnotmem : Sum.inl i ∉ {x | ¬(atomCoord k a b p j) x =
      Set.indicator {Sum.inl j} (fun _ ↦ (1 : ℂ)) x} := by
    intro hmem
    have hle : augmentedMeasure k a b {Sum.inl i} ≤
        augmentedMeasure k a b {x | ¬(atomCoord k a b p j) x =
          Set.indicator {Sum.inl j} (fun _ ↦ (1 : ℂ)) x} :=
      measure_mono (μ := augmentedMeasure k a b) (Set.singleton_subset_iff.mpr hmem)
    rw [augmentedMeasure_singleton_inl, hae] at hle
    exact not_le_of_gt zero_lt_one hle
  simp only [mem_ofPred_eq, not_not, Set.indicator_singleton] at hnotmem
  rw [hnotmem, Pi.single_apply]
  simp [eq_comm]

theorem norm_atomCoord (k : ℕ) (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : Fin k) :
    ‖atomCoord k a b p j‖ = 1 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_atomCoord k a b p j)]
  by_cases hp_top : p = ⊤
  · subst hp_top
    rw [eLpNorm_exponent_top
      (aestronglyMeasurable_const.indicator (measurableSet_singleton_inl k j))]
    have hess : eLpNormEssSup (Set.indicator ({Sum.inl j} : Set (Fin k ⊕ ℝ)) (fun _ ↦ (1 : ℂ)))
        (augmentedMeasure k a b) = 1 := by
      refine le_antisymm ?_ ?_
      · refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ ({Sum.inl j} : Set (Fin k ⊕ ℝ))
        · simp [hx, eNorm_one]
        · simp [hx]
      · by_contra hlt
        push Not at hlt
        have hae : ∀ᵐ x ∂augmentedMeasure k a b,
            ‖Set.indicator ({Sum.inl j} : Set (Fin k ⊕ ℝ)) (fun _ ↦ (1 : ℂ)) x‖ₑ ≤
              eLpNormEssSup (Set.indicator ({Sum.inl j} : Set (Fin k ⊕ ℝ)) (fun _ ↦ (1 : ℂ)))
                (augmentedMeasure k a b) :=
          ae_le_eLpNormEssSup
        rw [ae_iff (μ := augmentedMeasure k a b)] at hae
        have hnm : (Sum.inl j : Fin k ⊕ ℝ) ∉
            {x : Fin k ⊕ ℝ |
              ¬‖Set.indicator ({Sum.inl j} : Set (Fin k ⊕ ℝ)) (fun _ ↦ (1 : ℂ)) x‖ₑ ≤
                eLpNormEssSup (Set.indicator ({Sum.inl j} : Set (Fin k ⊕ ℝ)) (fun _ ↦ (1 : ℂ)))
                  (augmentedMeasure k a b)} := by
          intro hm
          have hle := measure_mono (μ := augmentedMeasure k a b) (Set.singleton_subset_iff.mpr hm)
          rw [augmentedMeasure_singleton_inl, hae] at hle
          exact not_le_of_gt zero_lt_one hle
        simp only [mem_ofPred_eq, not_not, Set.indicator_of_mem (Set.mem_singleton _),
          eNorm_one] at hnm
        exact not_le_of_gt hlt hnm
    rw [hess, ENNReal.toReal_one]
  · rw [eLpNorm_indicator_const (measurableSet_singleton_inl k j).nullMeasurableSet hp0 hp_top,
      augmentedMeasure_singleton_inl]
    simp [eNorm_one]

theorem atomCoord_nonneg (k : ℕ) (a b : ℝ) (p : ℝ≥0∞) (j : Fin k) :
    0 ≤ atomCoord k a b p j := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [coeFn_atomCoord k a b p j] with x hx
  change (0 : ℂ) ≤ (atomCoord k a b p j) x
  rw [hx]
  by_cases hxj : x ∈ ({Sum.inl j} : Set (Fin k ⊕ ℝ))
  · simp [hxj]
  · simp [hxj]

/-- Extend a function on `ℝ` to `Fin k ⊕ ℝ` by `0` on `Fin k`. -/
def extendInr {k : ℕ} (φ : ℝ → ℂ) : Fin k ⊕ ℝ → ℂ :=
  Sum.elim (fun _ ↦ 0) φ

private lemma aestronglyMeasurable_and_eLpNorm_extendInr (k : ℕ) (a b : ℝ) (p : ℝ≥0∞)
    {φ : ℝ → ℂ} (hφ : AEStronglyMeasurable φ (volume.restrict (intervalOpen a b : Set ℝ))) :
    AEStronglyMeasurable (extendInr (k := k) φ) (augmentedMeasure k a b) ∧
      eLpNorm (extendInr (k := k) φ) p (augmentedMeasure k a b) =
        eLpNorm φ p (volume.restrict (intervalOpen a b : Set ℝ)) := by
  let μ₁ : Measure (Fin k ⊕ ℝ) := (Measure.count : Measure (Fin k)).map Sum.inl
  let μ₂ : Measure (Fin k ⊕ ℝ) := (volume.restrict (intervalOpen a b : Set ℝ)).map Sum.inr
  have hmeas1 : AEStronglyMeasurable (extendInr (k := k) φ) μ₁ :=
    (MeasurableEmbedding.aestronglyMeasurable_map_iff MeasurableEmbedding.inl).mpr
      aestronglyMeasurable_zero
  have hmeas2 : AEStronglyMeasurable (extendInr (k := k) φ) μ₂ :=
    (MeasurableEmbedding.aestronglyMeasurable_map_iff MeasurableEmbedding.inr).mpr hφ
  have hmeas : AEStronglyMeasurable (extendInr (k := k) φ) (augmentedMeasure k a b) :=
    hmeas1.add_measure hmeas2
  have he1 : eLpNorm (extendInr (k := k) φ) p μ₁ = 0 := by
    rw [MeasurableEmbedding.eLpNorm_map_measure MeasurableEmbedding.inl]
    have hcomp : extendInr (k := k) φ ∘ Sum.inl = 0 := by ext i; rfl
    rw [hcomp, eLpNorm_zero]
  have he2 : eLpNorm (extendInr (k := k) φ) p μ₂ =
      eLpNorm φ p (volume.restrict (intervalOpen a b : Set ℝ)) := by
    rw [MeasurableEmbedding.eLpNorm_map_measure MeasurableEmbedding.inr]
    rfl
  refine ⟨hmeas, ?_⟩
  by_cases hp_top : p = ⊤
  · subst hp_top
    rw [eLpNorm_exponent_top hmeas]
    rw [eLpNorm_exponent_top hmeas1] at he1
    rw [eLpNorm_exponent_top hmeas2] at he2
    change eLpNormEssSup (extendInr (k := k) φ) (μ₁ + μ₂) = _
    rw [eLpNormEssSup_add_measure, he1, he2, zero_max, eLpNorm_exponent_top hφ]
  · by_cases hp0 : p = 0
    · subst hp0
      rw [eLpNorm_exponent_zero hmeas, eLpNorm_exponent_zero hφ]
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      have hpow : eLpNorm (extendInr (k := k) φ) p (augmentedMeasure k a b) ^ p.toReal =
          eLpNorm φ p (volume.restrict (intervalOpen a b : Set ℝ)) ^ p.toReal := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas, one_div,
          ENNReal.rpow_inv_rpow hp_pos.ne']
        have hadd_m : ∫⁻ x, ‖extendInr (k := k) φ x‖ₑ ^ p.toReal ∂(μ₁ + μ₂) =
            ∫⁻ x, ‖extendInr (k := k) φ x‖ₑ ^ p.toReal ∂μ₁ +
              ∫⁻ x, ‖extendInr (k := k) φ x‖ₑ ^ p.toReal ∂μ₂ :=
          lintegral_add_measure _ _ _
        change ∫⁻ x, ‖extendInr (k := k) φ x‖ₑ ^ p.toReal ∂(μ₁ + μ₂) = _
        rw [hadd_m]
        have hl1 : ∫⁻ x, ‖extendInr (k := k) φ x‖ₑ ^ p.toReal ∂μ₁ =
            eLpNorm (extendInr (k := k) φ) p μ₁ ^ p.toReal := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas1, one_div,
            ENNReal.rpow_inv_rpow hp_pos.ne']
        have hl2 : ∫⁻ x, ‖extendInr (k := k) φ x‖ₑ ^ p.toReal ∂μ₂ =
            eLpNorm (extendInr (k := k) φ) p μ₂ ^ p.toReal := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas2, one_div,
            ENNReal.rpow_inv_rpow hp_pos.ne']
        rw [hl1, hl2, he1, he2, ENNReal.zero_rpow_of_pos hp_pos, zero_add]
      calc eLpNorm (extendInr (k := k) φ) p (augmentedMeasure k a b)
          = (eLpNorm (extendInr (k := k) φ) p (augmentedMeasure k a b) ^ p.toReal) ^
              (1 / p.toReal) := by
              rw [one_div, ENNReal.rpow_rpow_inv hp_pos.ne']
        _ = (eLpNorm φ p (volume.restrict (intervalOpen a b : Set ℝ)) ^ p.toReal) ^
              (1 / p.toReal) := by rw [hpow]
        _ = eLpNorm φ p (volume.restrict (intervalOpen a b : Set ℝ)) := by
              rw [one_div, ENNReal.rpow_rpow_inv hp_pos.ne']

private lemma memLp_extendInr (k : ℕ) (a b : ℝ) (p : ℝ≥0∞)
    (g : Lp ℂ p (volume.restrict (intervalOpen a b : Set ℝ))) :
    MemLp (extendInr (k := k) g) p (augmentedMeasure k a b) := by
  obtain ⟨_, he⟩ := aestronglyMeasurable_and_eLpNorm_extendInr k a b p (Lp.aestronglyMeasurable g)
  change eLpNorm (extendInr (k := k) g) p (augmentedMeasure k a b) < ⊤
  rw [he]
  exact Lp.memLp g

/-- Isometric embedding `Lp ℂ p (volume.restrict (intervalOpen a b : Set ℝ)) →ₗᵢ[ℂ]
Lp ℂ p (augmentedMeasure k a b)` extending functions by `0` on the discrete atoms. -/
noncomputable def contCoord (k : ℕ) (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (volume.restrict (intervalOpen a b : Set ℝ)) →ₗᵢ[ℂ]
      Lp ℂ p (augmentedMeasure k a b) where
  toFun g := (memLp_extendInr k a b p g).toLp (extendInr (k := k) g)
  map_add' g₁ g₂ := by
    ext1
    have hae_add : extendInr (k := k) (⇑(g₁ + g₂)) =ᵐ[augmentedMeasure k a b]
        extendInr (k := k) g₁ + extendInr (k := k) g₂ := by
      rw [augmentedMeasure_def]
      refine ae_add_measure_iff.mpr ⟨?_, ?_⟩
      · rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inl]
        exact Filter.Eventually.of_forall fun i ↦ by simp [extendInr]
      · rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr]
        filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
        change (⇑(g₁ + g₂)) x = (⇑g₁) x + (⇑g₂) x
        rw [hx, Pi.add_apply]
    exact (MemLp.coeFn_toLp (memLp_extendInr k a b p (g₁ + g₂))).trans (hae_add.trans
      ((Lp.coeFn_add _ _).trans ((MemLp.coeFn_toLp (memLp_extendInr k a b p g₁)).add
        (MemLp.coeFn_toLp (memLp_extendInr k a b p g₂)))).symm)
  map_smul' c g := by
    ext1
    have hae_smul : extendInr (k := k) (⇑(c • g)) =ᵐ[augmentedMeasure k a b]
        c • extendInr (k := k) g := by
      rw [augmentedMeasure_def]
      refine ae_add_measure_iff.mpr ⟨?_, ?_⟩
      · rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inl]
        exact Filter.Eventually.of_forall fun i ↦ by simp [extendInr]
      · rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr]
        filter_upwards [Lp.coeFn_smul c g] with x hx
        change (⇑(c • g)) x = c • (⇑g) x
        rw [hx, Pi.smul_apply]
    exact (MemLp.coeFn_toLp (memLp_extendInr k a b p (c • g))).trans (hae_smul.trans
      ((Lp.coeFn_smul c _).trans
        ((MemLp.coeFn_toLp (memLp_extendInr k a b p g)).const_smul c)).symm)
  norm_map' g := by
    change ‖(memLp_extendInr k a b p g).toLp (extendInr (k := k) g)‖ = ‖g‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_extendInr k a b p g))]
    exact congrArg ENNReal.toReal
      (aestronglyMeasurable_and_eLpNorm_extendInr k a b p (Lp.aestronglyMeasurable g)).2

theorem coeFn_contCoord (k : ℕ) (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp ℂ p (volume.restrict (intervalOpen a b : Set ℝ))) :
    (contCoord k a b p g : Fin k ⊕ ℝ → ℂ) =ᵐ[augmentedMeasure k a b] extendInr (k := k) g :=
  MemLp.coeFn_toLp (memLp_extendInr k a b p g)

theorem contCoord_apply_inl (k : ℕ) (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp ℂ p (volume.restrict (intervalOpen a b : Set ℝ))) (j : Fin k) :
    (contCoord k a b p g) (Sum.inl j) = 0 := by
  have hae : ∀ᵐ x ∂augmentedMeasure k a b, (contCoord k a b p g) x = extendInr (k := k) g x :=
    coeFn_contCoord k a b p g
  rw [ae_iff (μ := augmentedMeasure k a b)] at hae
  have hnotmem : Sum.inl j ∉ {x | ¬(contCoord k a b p g) x = extendInr (k := k) g x} := by
    intro hmem
    have hle : augmentedMeasure k a b {Sum.inl j} ≤
        augmentedMeasure k a b {x | ¬(contCoord k a b p g) x = extendInr (k := k) g x} :=
      measure_mono (Set.singleton_subset_iff.mpr hmem)
    rw [augmentedMeasure_singleton_inl, hae] at hle
    exact not_le_of_gt zero_lt_one hle
  simp only [mem_ofPred_eq, not_not, extendInr, Sum.elim_inl] at hnotmem
  exact hnotmem

theorem contCoord_ae_inr (k : ℕ) (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp ℂ p (volume.restrict (intervalOpen a b : Set ℝ))) :
    ∀ᵐ x ∂volume.restrict (intervalOpen a b : Set ℝ),
      (contCoord k a b p g) (Sum.inr x) = g x := by
  have h3 := (ae_add_measure_iff.mp (coeFn_contCoord k a b p g)).2
  rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at h3
  exact h3

theorem contCoord_nonneg_iff (k : ℕ) (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {g : Lp ℂ p (volume.restrict (intervalOpen a b : Set ℝ))} :
    0 ≤ contCoord k a b p g ↔ 0 ≤ g := by
  rw [← Lp.coeFn_nonneg, ← Lp.coeFn_nonneg]
  have hc_inr : ∀ᵐ x ∂(volume.restrict (intervalOpen a b : Set ℝ)),
      (contCoord k a b p g) (Sum.inr x) = g x := by
    have h3 : ∀ᵐ x ∂((volume.restrict (intervalOpen a b : Set ℝ)).map (Sum.inr (α := Fin k))),
        (contCoord k a b p g) x = extendInr (k := k) g x :=
      (ae_add_measure_iff.mp (coeFn_contCoord k a b p g)).2
    rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at h3
    exact h3
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 : ∀ᵐ x ∂((volume.restrict (intervalOpen a b : Set ℝ)).map (Sum.inr (α := Fin k))),
        (0 : ℂ) ≤ (contCoord k a b p g) x :=
      (ae_add_measure_iff.mp h).2
    rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at h2
    filter_upwards [h2, hc_inr] with x hx1 hx2
    change (0 : ℂ) ≤ g x
    rw [← hx2]
    exact hx1
  · let φ₁ : Fin k ⊕ ℝ → ℂ := ⇑(contCoord k a b p g)
    change (0 : Fin k ⊕ ℝ → ℂ) ≤ᵐ[augmentedMeasure k a b] φ₁
    rw [augmentedMeasure_def]
    refine ae_add_measure_iff.mpr ⟨?_, ?_⟩
    · rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inl]
      refine Filter.Eventually.of_forall fun j ↦ ?_
      change (0 : ℂ) ≤ (contCoord k a b p g) (Sum.inl j)
      rw [contCoord_apply_inl]
    · rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr]
      filter_upwards [h, hc_inr] with x hx1 hx2
      change (0 : ℂ) ≤ (contCoord k a b p g) (Sum.inr x)
      rw [hx2]
      exact hx1

end AtomicCoordinates

section AtomicLpIsomorphism

variable (k : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b x₀ : ℝ}
  (hab : a < b) (hx₀ : x₀ ∈ Set.Ioo a b)

/-- The canonical `ℂ`-linear map `J : AnchoredSobolev k p hab hx₀ →ₗ[ℂ]
Lp ℂ p (augmentedMeasure k a b)` decomposing `f` into its `k` atomic jet coordinates at `x₀` and
its `k`-th weak derivative on `(a, b)`. -/
@[expose] noncomputable def toLpLinear :
    AnchoredSobolev k p hab hx₀ →ₗ[ℂ] Lp ℂ p (augmentedMeasure k a b) where
  toFun f := ∑ j : Fin k, f.derivAt j • atomCoord k a b p j + contCoord k a b p f.topDeriv
  map_add' f g := by
    simp only [AnchoredSobolev.derivAt_add, add_smul, Finset.sum_add_distrib,
      AnchoredSobolev.topDeriv_add, map_add]
    abel
  map_smul' c f := by
    simp only [RingHom.id_apply, AnchoredSobolev.derivAt_smul, mul_smul, Finset.smul_sum,
      AnchoredSobolev.topDeriv_smul, map_smul, smul_add]

theorem toLpLinear_apply (f : AnchoredSobolev k p hab hx₀) :
    toLpLinear k hab hx₀ f =
      ∑ j : Fin k, f.derivAt j • atomCoord k a b p j + contCoord k a b p f.topDeriv :=
  rfl

theorem toLpLinear_apply_inl (f : AnchoredSobolev k p hab hx₀) (i : Fin k) :
    (toLpLinear k hab hx₀ f) (Sum.inl i) = f.derivAt i := by
  have hae : ∀ᵐ x ∂augmentedMeasure k a b,
      (toLpLinear k hab hx₀ f) x =
        (∑ j : Fin k, f.derivAt j • (atomCoord k a b p j) x) +
          (contCoord k a b p f.topDeriv) x := by
    have h1 := Lp.coeFn_add (∑ j : Fin k, f.derivAt j • atomCoord k a b p j)
      (contCoord k a b p f.topDeriv)
    have h2 : ∀ᵐ x ∂augmentedMeasure k a b,
        (∑ j : Fin k, f.derivAt j • atomCoord k a b p j) x =
          ∑ j : Fin k, f.derivAt j • (atomCoord k a b p j) x := by
      refine Finset.induction_on Finset.univ ?_ fun j s _ ih ↦ ?_
      · filter_upwards [Lp.coeFn_zero ℂ p (augmentedMeasure k a b)] with x h0
        exact h0
      · rw [Finset.sum_insert ‹j ∉ s›]
        filter_upwards [Lp.coeFn_add (f.derivAt j • atomCoord k a b p j)
            (∑ i ∈ s, f.derivAt i • atomCoord k a b p i),
          Lp.coeFn_smul (f.derivAt j) (atomCoord k a b p j), ih] with x ha hs hih
        rw [ha, Pi.add_apply, hs, Pi.smul_apply, hih, Finset.sum_insert ‹j ∉ s›]
    filter_upwards [h1, h2] with x hx1 hx2
    rw [toLpLinear_apply, hx1, Pi.add_apply, hx2]
  rw [ae_iff (μ := augmentedMeasure k a b)] at hae
  have hnotmem : Sum.inl i ∉ {x | ¬(toLpLinear k hab hx₀ f) x =
      (∑ j : Fin k, f.derivAt j • (atomCoord k a b p j) x) +
        (contCoord k a b p f.topDeriv) x} := by
    intro hmem
    have hle : augmentedMeasure k a b {Sum.inl i} ≤
        augmentedMeasure k a b {x | ¬(toLpLinear k hab hx₀ f) x =
          (∑ j : Fin k, f.derivAt j • (atomCoord k a b p j) x) +
            (contCoord k a b p f.topDeriv) x} :=
      measure_mono (Set.singleton_subset_iff.mpr hmem)
    rw [augmentedMeasure_singleton_inl, hae] at hle
    exact not_le_of_gt zero_lt_one hle
  simp only [mem_ofPred_eq, not_not, atomCoord_apply_inl, contCoord_apply_inl, add_zero,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, reduceIte]
    at hnotmem
  exact hnotmem

theorem toLpLinear_ae_inr (f : AnchoredSobolev k p hab hx₀) :
    ∀ᵐ x ∂(volume.restrict (intervalOpen a b : Set ℝ)),
      (toLpLinear k hab hx₀ f) (Sum.inr x) = f.topDeriv x := by
  have h_all : ∀ᵐ x ∂augmentedMeasure k a b,
      (toLpLinear k hab hx₀ f) x =
        (∑ j : Fin k, f.derivAt j • atomCoord k a b p j) x +
          (contCoord k a b p f.topDeriv) x := by
    have hadd := Lp.coeFn_add (∑ j : Fin k, f.derivAt j • atomCoord k a b p j)
      (contCoord k a b p f.topDeriv)
    filter_upwards [hadd] with x hx
    rw [toLpLinear_apply, hx, Pi.add_apply]
  have h_inr := (ae_add_measure_iff.mp h_all).2
  rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at h_inr
  have hc_inr := (ae_add_measure_iff.mp (coeFn_contCoord k a b p f.topDeriv)).2
  rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hc_inr
  have ha_inr : ∀ᵐ x ∂(volume.restrict (intervalOpen a b : Set ℝ)),
      (∑ j : Fin k, f.derivAt j • atomCoord k a b p j) (Sum.inr x) = 0 := by
    refine Finset.induction_on Finset.univ ?_ fun j s _ ih ↦ ?_
    · have hz := (ae_add_measure_iff.mp (Lp.coeFn_zero ℂ p (augmentedMeasure k a b))).2
      rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hz
      filter_upwards [hz] with x hx
      exact hx
    · rw [Finset.sum_insert ‹j ∉ s›]
      have hj_inr : ∀ᵐ x ∂(volume.restrict (intervalOpen a b : Set ℝ)),
          (f.derivAt j • atomCoord k a b p j) (Sum.inr x) = 0 := by
        have hsm := (ae_add_measure_iff.mp (Lp.coeFn_smul (f.derivAt j) (atomCoord k a b p j))).2
        have hat := (ae_add_measure_iff.mp (coeFn_atomCoord k a b p j)).2
        rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hsm hat
        filter_upwards [hsm, hat] with x hsmx hatx
        rw [hsmx, Pi.smul_apply, hatx, Set.indicator_of_notMem (by simp), smul_zero]
      have hadd_inr := (ae_add_measure_iff.mp (Lp.coeFn_add (f.derivAt j • atomCoord k a b p j)
        (∑ i ∈ s, f.derivAt i • atomCoord k a b p i))).2
      rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hadd_inr
      filter_upwards [hadd_inr, hj_inr, ih] with x ha hj hi
      rw [ha, Pi.add_apply, hj, hi, add_zero]
  filter_upwards [h_inr, ha_inr, hc_inr] with x h1 h2 h3
  rw [h1, h2, zero_add, h3]
  rfl

theorem toLpLinear_injective : Function.Injective (toLpLinear k (p := p) hab hx₀) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hpts : ∀ j : Fin k, f.derivAt j = (0 : AnchoredSobolev k p hab hx₀).derivAt j := fun j ↦ by
    have hj : (toLpLinear k hab hx₀ f) (Sum.inl j) =
        (0 : Lp ℂ p (augmentedMeasure k a b)) (Sum.inl j) := by
      rw [hf]
    rw [toLpLinear_apply_inl] at hj
    have h0 : (0 : Lp ℂ p (augmentedMeasure k a b)) (Sum.inl j) = 0 := by
      have hae : ∀ᵐ x ∂augmentedMeasure k a b,
          (0 : Lp ℂ p (augmentedMeasure k a b)) x = 0 :=
        Lp.coeFn_zero ℂ p (augmentedMeasure k a b)
      rw [ae_iff (μ := augmentedMeasure k a b)] at hae
      have hnm : Sum.inl j ∉ {x | ¬(0 : Lp ℂ p (augmentedMeasure k a b)) x = 0} := by
        intro hm
        have hle := measure_mono (μ := augmentedMeasure k a b) (Set.singleton_subset_iff.mpr hm)
        rw [augmentedMeasure_singleton_inl, hae] at hle
        exact not_le_of_gt zero_lt_one hle
      simpa using hnm
    have h0' : (0 : AnchoredSobolev k p hab hx₀).derivAt j = 0 := by
      apply Complex.ext <;> simp [realDerivAt_zero hab (Ioo_subset_Icc_self hx₀)]
    rw [hj, h0, h0']
  have hcont_zero : contCoord k a b p f.topDeriv = 0 := by
    have h2 : ∑ j : Fin k, f.derivAt j • atomCoord k a b p j = 0 := by
      apply Finset.sum_eq_zero fun j _ ↦ ?_
      have hj0 : f.derivAt j = 0 := by
        have h0' : (0 : AnchoredSobolev k p hab hx₀).derivAt j = 0 := by
          apply Complex.ext <;> simp [realDerivAt_zero hab (Ioo_subset_Icc_self hx₀)]
        rw [hpts j, h0']
      rw [hj0, zero_smul]
    have hf' := hf
    rw [toLpLinear_apply, h2, zero_add] at hf'
    exact hf'
  have htop : f.topDeriv = (0 : AnchoredSobolev k p hab hx₀).topDeriv := by
    have h0 : f.topDeriv = 0 := (contCoord k a b p).injective (by rw [hcont_zero, map_zero])
    rw [h0, AnchoredSobolev.topDeriv_zero]
  exact AnchoredSobolev.eq_of_derivAt_eq_of_topDeriv_eq hpts htop

/-- Anchored Sobolev norm `‖f‖_{k,p}` induced by the atomic `L^p(X, μ)` embedding. -/
noncomputable instance : NormedAddCommGroup (AnchoredSobolev k p hab hx₀) :=
  NormedAddCommGroup.induced (AnchoredSobolev k p hab hx₀)
    (Lp ℂ p (augmentedMeasure k a b)) (toLpLinear k hab hx₀)
    (toLpLinear_injective k (p := p) hab hx₀)

/-- Complex normed space structure on `AnchoredSobolev k p hab hx₀`. -/
noncomputable instance : NormedSpace ℂ (AnchoredSobolev k p hab hx₀) :=
  NormedSpace.induced ℂ (AnchoredSobolev k p hab hx₀)
    (Lp ℂ p (augmentedMeasure k a b)) (toLpLinear k hab hx₀)

/-- Explicit anchored Sobolev norm formula for `1 ≤ p < ∞`:
`‖f‖ = (∑_{j < k} ‖f.derivAt j‖^p + ‖f.topDeriv‖^p)^{1/p}`. -/
theorem AnchoredSobolev.norm_eq_of_ne_top (hp : p ≠ ⊤) (f : AnchoredSobolev k p hab hx₀) :
    ‖f‖ = (∑ j : Fin k, ‖f.derivAt j‖ ^ p.toReal + ‖f.topDeriv‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  change ‖toLpLinear k hab hx₀ f‖ = _
  let μ₁ : Measure (Fin k ⊕ ℝ) := (Measure.count : Measure (Fin k)).map Sum.inl
  let μ₂ : Measure (Fin k ⊕ ℝ) := (volume.restrict (intervalOpen a b : Set ℝ)).map Sum.inr
  have hmeas_all := Lp.aestronglyMeasurable (toLpLinear k hab hx₀ f)
  have hmeas1 : AEStronglyMeasurable (toLpLinear k hab hx₀ f) μ₁ :=
    hmeas_all.mono_measure (Measure.le_add_right le_rfl)
  have hmeas2 : AEStronglyMeasurable (toLpLinear k hab hx₀ f) μ₂ :=
    hmeas_all.mono_measure (Measure.le_add_left le_rfl)
  have h1 : eLpNorm (toLpLinear k hab hx₀ f) p μ₁ ^ p.toReal =
      ENNReal.ofReal (∑ j : Fin k, ‖f.derivAt j‖ ^ p.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas1, one_div,
      ENNReal.rpow_inv_rpow hp_pos.ne', MeasurableEmbedding.lintegral_map MeasurableEmbedding.inl,
      lintegral_count, tsum_fintype]
    have hsum_ofReal : ∀ s : Finset (Fin k),
        ENNReal.ofReal (∑ j ∈ s, ‖f.derivAt j‖ ^ p.toReal) =
          ∑ j ∈ s, ‖(toLpLinear k hab hx₀ f) (Sum.inl j)‖ₑ ^ p.toReal := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha,
            ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _)
              (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _), ih]
          simp only [toLpLinear_apply_inl]
          rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
    exact (hsum_ofReal Finset.univ).symm
  have h2 : eLpNorm (toLpLinear k hab hx₀ f) p μ₂ =
      eLpNorm f.topDeriv p (volume.restrict (intervalOpen a b : Set ℝ)) := by
    rw [MeasurableEmbedding.eLpNorm_map_measure MeasurableEmbedding.inr]
    exact eLpNorm_congr_ae (toLpLinear_ae_inr k hab hx₀ f)
  have hpow : eLpNorm (toLpLinear k hab hx₀ f) p (augmentedMeasure k a b) ^ p.toReal =
      ENNReal.ofReal (∑ j : Fin k, ‖f.derivAt j‖ ^ p.toReal + ‖f.topDeriv‖ ^ p.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas_all, one_div,
      ENNReal.rpow_inv_rpow hp_pos.ne']
    have hadd_m : ∫⁻ x, ‖(toLpLinear k hab hx₀ f) x‖ₑ ^ p.toReal ∂(μ₁ + μ₂) =
        ∫⁻ x, ‖(toLpLinear k hab hx₀ f) x‖ₑ ^ p.toReal ∂μ₁ +
          ∫⁻ x, ‖(toLpLinear k hab hx₀ f) x‖ₑ ^ p.toReal ∂μ₂ :=
      lintegral_add_measure _ _ _
    change ∫⁻ x, ‖(toLpLinear k hab hx₀ f) x‖ₑ ^ p.toReal ∂(μ₁ + μ₂) = _
    rw [hadd_m]
    have hl1 : ∫⁻ x, ‖(toLpLinear k hab hx₀ f) x‖ₑ ^ p.toReal ∂μ₁ =
        eLpNorm (toLpLinear k hab hx₀ f) p μ₁ ^ p.toReal := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas1, one_div,
        ENNReal.rpow_inv_rpow hp_pos.ne']
    have hl2 : ∫⁻ x, ‖(toLpLinear k hab hx₀ f) x‖ₑ ^ p.toReal ∂μ₂ =
        eLpNorm (toLpLinear k hab hx₀ f) p μ₂ ^ p.toReal := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas2, one_div,
        ENNReal.rpow_inv_rpow hp_pos.ne']
    have htop_pow : eLpNorm f.topDeriv p (volume.restrict (intervalOpen a b : Set ℝ)) ^ p.toReal =
        ENNReal.ofReal (‖f.topDeriv‖ ^ p.toReal) := by
      rw [Lp.norm_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f.topDeriv)]
    rw [hl1, hl2, h1, h2, htop_pow,
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)]
  set S : ℝ := ∑ j : Fin k, ‖f.derivAt j‖ ^ p.toReal + ‖f.topDeriv‖ ^ p.toReal
  have hS : 0 ≤ S :=
    add_nonneg (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  change (eLpNorm (toLpLinear k hab hx₀ f) p (augmentedMeasure k a b)).toReal = S ^ (1 / p.toReal)
  rw [← ENNReal.rpow_rpow_inv hp_pos.ne' (x := eLpNorm _ _ _), hpow, one_div,
    ENNReal.ofReal_rpow_of_nonneg hS (inv_nonneg.mpr hp_pos.le),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hS _)]

/-- Explicit anchored Sobolev norm formula for `p = ∞`:
`‖f‖ = max (sup_{j < k} ‖f.derivAt j‖) ‖f.topDeriv‖`. -/
theorem AnchoredSobolev.norm_eq_top (hp : p = ⊤) (f : AnchoredSobolev k p hab hx₀) :
    ‖f‖ = max ((Finset.univ.sup (fun j : Fin k ↦ ‖f.derivAt j‖₊) : ℝ≥0) : ℝ) ‖f.topDeriv‖ := by
  subst hp
  change ‖toLpLinear k hab hx₀ f‖ = _
  let μ₁ : Measure (Fin k ⊕ ℝ) := (Measure.count : Measure (Fin k)).map Sum.inl
  let μ₂ : Measure (Fin k ⊕ ℝ) := (volume.restrict (intervalOpen a b : Set ℝ)).map Sum.inr
  let M : ℝ≥0 := Finset.univ.sup fun j : Fin k ↦ ‖f.derivAt j‖₊
  have hmeas_all := Lp.aestronglyMeasurable (toLpLinear k hab hx₀ f)
  have hmeas1 : AEStronglyMeasurable (toLpLinear k hab hx₀ f) μ₁ :=
    hmeas_all.mono_measure (Measure.le_add_right le_rfl)
  have hmeas2 : AEStronglyMeasurable (toLpLinear k hab hx₀ f) μ₂ :=
    hmeas_all.mono_measure (Measure.le_add_left le_rfl)
  have h1 : eLpNormEssSup (toLpLinear k hab hx₀ f) μ₁ = (M : ℝ≥0∞) := by
    dsimp [M]
    rw [ENNReal.coe_finset_sup]
    refine le_antisymm ?_ (Finset.sup_le fun j _ ↦ ?_)
    · refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inl]
      refine Filter.Eventually.of_forall fun j ↦ ?_
      rw [toLpLinear_apply_inl]
      exact Finset.le_sup (f := fun j : Fin k ↦ (‖f.derivAt j‖₊ : ℝ≥0∞)) (Finset.mem_univ j)
    · by_contra hlt
      push Not at hlt
      have hae : ∀ᵐ x ∂μ₁, ‖(toLpLinear k hab hx₀ f) x‖ₑ ≤
          eLpNormEssSup (toLpLinear k hab hx₀ f) μ₁ :=
        ae_le_eLpNormEssSup
      rw [ae_iff (μ := μ₁)] at hae
      have hnm : Sum.inl j ∉ {x | ¬‖(toLpLinear k hab hx₀ f) x‖ₑ ≤
          eLpNormEssSup (toLpLinear k hab hx₀ f) μ₁} := by
        intro hm
        have hle := measure_mono (μ := μ₁) (Set.singleton_subset_iff.mpr hm)
        have hμ1 : μ₁ {Sum.inl j} = 1 := by
          dsimp [μ₁]
          rw [Measure.map_apply measurable_inl (measurableSet_singleton_inl k j)]
          have hpre : (Sum.inl (α := Fin k) (β := ℝ)) ⁻¹' {Sum.inl j} = {j} := by ext i; simp
          rw [hpre, Measure.count_singleton]
        rw [hμ1, hae] at hle
        exact not_le_of_gt zero_lt_one hle
      simp only [mem_ofPred_eq, not_not, toLpLinear_apply_inl] at hnm
      exact not_le_of_gt hlt hnm
  have h2 : eLpNormEssSup (toLpLinear k hab hx₀ f) μ₂ =
      eLpNormEssSup f.topDeriv (volume.restrict (intervalOpen a b : Set ℝ)) := by
    rw [← eLpNorm_exponent_top hmeas2,
      ← eLpNorm_exponent_top (Lp.aestronglyMeasurable f.topDeriv)]
    rw [MeasurableEmbedding.eLpNorm_map_measure MeasurableEmbedding.inr]
    exact eLpNorm_congr_ae (toLpLinear_ae_inr k hab hx₀ f)
  have h1_lt : (M : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
  have h2_lt : eLpNormEssSup f.topDeriv (volume.restrict (intervalOpen a b : Set ℝ)) < ⊤ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable f.topDeriv)]
    exact Lp.eLpNorm_lt_top f.topDeriv
  rw [Lp.norm_def, eLpNorm_exponent_top hmeas_all,
    Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f.topDeriv)]
  change (eLpNormEssSup (toLpLinear k hab hx₀ f) (μ₁ + μ₂)).toReal = _
  rw [eLpNormEssSup_add_measure, h1, h2, ENNReal.toReal_max h1_lt.ne h2_lt.ne,
    ENNReal.coe_toReal]

private noncomputable def pullbackInrLp (k : ℕ) (a b : ℝ) (p : ℝ≥0∞)
    (w : Lp ℝ p (augmentedMeasure k a b)) :
    Lp ℝ p (volume.restrict (intervalOpen a b : Set ℝ)) :=
  have hlt : MemLp (⇑w ∘ Sum.inr) p (volume.restrict (intervalOpen a b : Set ℝ)) := by
    change eLpNorm (⇑w ∘ Sum.inr) p (volume.restrict (intervalOpen a b : Set ℝ)) < ⊤
    rw [← MeasurableEmbedding.eLpNorm_map_measure MeasurableEmbedding.inr]
    exact lt_of_le_of_lt (eLpNorm_le_add_measure_left w _ _) (Lp.memLp w)
  MemLp.toLp (⇑w ∘ Sum.inr) hlt

private lemma coeFn_pullbackInrLp (k : ℕ) (a b : ℝ) (p : ℝ≥0∞)
    (w : Lp ℝ p (augmentedMeasure k a b)) :
    (pullbackInrLp k a b p w : ℝ → ℝ) =ᵐ[volume.restrict (intervalOpen a b : Set ℝ)]
      fun x ↦ w (Sum.inr x) := by
  unfold pullbackInrLp
  exact MemLp.coeFn_toLp _

theorem toLpLinear_surjective : Function.Surjective (toLpLinear k (p := p) hab hx₀) := by
  intro h
  let a_pts : Fin k → ℂ := fun j ↦ h (Sum.inl j)
  let g_re : Lp ℝ p (volume.restrict (intervalOpen a b : Set ℝ)) :=
    pullbackInrLp k a b p (Lp.reCLM ℂ p _ h)
  let g_im : Lp ℝ p (volume.restrict (intervalOpen a b : Set ℝ)) :=
    pullbackInrLp k a b p (Lp.imCLM ℂ p _ h)
  obtain ⟨u_poly_re, hpoly_re_pts, hpoly_re_top, _⟩ :=
    exists_wkp_taylorPoly (p := p) hab (Ioo_subset_Icc_self hx₀) k (fun j : Fin k ↦ (a_pts j).re)
  obtain ⟨u_poly_im, hpoly_im_pts, hpoly_im_top, _⟩ :=
    exists_wkp_taylorPoly (p := p) hab (Ioo_subset_Icc_self hx₀) k (fun j : Fin k ↦ (a_pts j).im)
  obtain ⟨u_int_re, hint_re_pts, hint_re_top, _⟩ :=
    exists_wkp_iteratedIntegral (p := p) hab hx₀ k g_re
  obtain ⟨u_int_im, hint_im_pts, hint_im_top, _⟩ :=
    exists_wkp_iteratedIntegral (p := p) hab hx₀ k g_im
  let f : AnchoredSobolev k p hab hx₀ := ⟨u_poly_re + u_int_re, u_poly_im + u_int_im⟩
  refine ⟨f, ?_⟩
  have hf_pts : ∀ j : Fin k, f.derivAt j = a_pts j := fun j ↦ by
    apply Complex.ext
    · change realDerivAt x₀ j.1 j.2 (u_poly_re + u_int_re) = (a_pts j).re
      rw [realDerivAt_add hab (Ioo_subset_Icc_self hx₀), hpoly_re_pts j.1 j.2,
        hint_re_pts j.1 j.2, add_zero]
    · change realDerivAt x₀ j.1 j.2 (u_poly_im + u_int_im) = (a_pts j).im
      rw [realDerivAt_add hab (Ioo_subset_Icc_self hx₀), hpoly_im_pts j.1 j.2,
        hint_im_pts j.1 j.2, add_zero]
  have hf_top : f.topDeriv = Lp.ofRealLI ℂ p _ g_re + Complex.I • Lp.ofRealLI ℂ p _ g_im := by
    rw [AnchoredSobolev.topDeriv_def]
    dsimp [f]
    rw [realWeakDerivLp_add, realWeakDerivLp_add, hpoly_re_top, hpoly_im_top,
      hint_re_top, hint_im_top, zero_add, zero_add]
  ext1
  let φ₁ : Fin k ⊕ ℝ → ℂ := ⇑(toLpLinear k hab hx₀ f)
  let φ₂ : Fin k ⊕ ℝ → ℂ := ⇑h
  change φ₁ =ᵐ[augmentedMeasure k a b] φ₂
  rw [augmentedMeasure_def]
  refine ae_add_measure_iff.mpr ⟨?_, ?_⟩
  · rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inl]
    refine Filter.Eventually.of_forall fun j ↦ ?_
    change (toLpLinear k hab hx₀ f) (Sum.inl j) = h (Sum.inl j)
    rw [toLpLinear_apply_inl, hf_pts j]
  · rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr]
    have h_inr := toLpLinear_ae_inr k hab hx₀ f
    have hgre_ae := coeFn_pullbackInrLp k a b p (Lp.reCLM ℂ p _ h)
    have hgim_ae := coeFn_pullbackInrLp k a b p (Lp.imCLM ℂ p _ h)
    have hre_inr := (ae_add_measure_iff.mp (Lp.coeFn_reCLM h)).2
    have him_inr := (ae_add_measure_iff.mp (Lp.coeFn_imCLM h)).2
    rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hre_inr him_inr
    have htop_ae : (f.topDeriv : ℝ → ℂ) =ᵐ[volume.restrict (intervalOpen a b : Set ℝ)]
        fun x ↦ (g_re x : ℂ) + Complex.I * (g_im x : ℂ) := by
      rw [hf_top]
      filter_upwards [Lp.coeFn_add (Lp.ofRealLI ℂ p _ g_re) (Complex.I • Lp.ofRealLI ℂ p _ g_im),
        Lp.coeFn_ofRealLI (𝕜 := ℂ) g_re, Lp.coeFn_smul Complex.I (Lp.ofRealLI ℂ p _ g_im),
        Lp.coeFn_ofRealLI (𝕜 := ℂ) g_im] with x ha h1 hs h2
      rw [ha, Pi.add_apply, h1, hs, Pi.smul_apply, h2, smul_eq_mul]
      apply Complex.ext <;> simp
    filter_upwards [h_inr, htop_ae, hgre_ae, hgim_ae, hre_inr, him_inr]
      with x h1 h2 h3 h4 h5 h6
    change (toLpLinear k hab hx₀ f) (Sum.inr x) = h (Sum.inr x)
    rw [h1, h2, h3, h4, h5, h6]
    simp only [RCLike.re_to_complex, RCLike.im_to_complex]
    rw [mul_comm Complex.I, Complex.re_add_im]

/-- Complex-linear isometric isomorphism
`J : W^{k,p}(a, b) ≃ₗᵢ[ℂ] Lp ℂ p (augmentedMeasure k a b)`. -/
@[expose] noncomputable def anchoredSobolevToLpEquiv :
    AnchoredSobolev k p hab hx₀ ≃ₗᵢ[ℂ] Lp ℂ p (augmentedMeasure k a b) where
  toLinearEquiv := LinearEquiv.ofBijective (toLpLinear k (p := p) hab hx₀)
    ⟨toLpLinear_injective k (p := p) hab hx₀, toLpLinear_surjective k (p := p) hab hx₀⟩
  norm_map' _ := rfl

@[simp]
theorem anchoredSobolevToLpEquiv_apply (f : AnchoredSobolev k p hab hx₀) :
    anchoredSobolevToLpEquiv k hab hx₀ f = toLpLinear k hab hx₀ f :=
  rfl

/-- `anchoredSobolevToLpEquiv` preserves and reflects the positive cone (`0 ≤ J f ↔ 0 ≤ f`). -/
theorem anchoredSobolevToLpEquiv_isOrderIso :
    NormedSpace.IsComplexLinearIsometricOrderIso (anchoredSobolevToLpEquiv k (p := p) hab hx₀) := by
  intro f
  rw [anchoredSobolevToLpEquiv_apply, AnchoredSobolev.nonneg_iff]
  refine ⟨fun h ↦ ⟨fun j ↦ ?_, ?_⟩, fun ⟨hpts, htop⟩ ↦ ?_⟩
  · rw [← toLpLinear_apply_inl k hab hx₀ f j]
    rw [← Lp.coeFn_nonneg] at h
    have h' : ∀ᵐ x ∂augmentedMeasure k a b, (0 : ℂ) ≤ (toLpLinear k hab hx₀ f) x := h
    rw [ae_iff (μ := augmentedMeasure k a b)] at h'
    have hnm : Sum.inl j ∉ {x | ¬(0 : ℂ) ≤ (toLpLinear k hab hx₀ f) x} := by
      intro hm
      have hle := measure_mono (μ := augmentedMeasure k a b) (Set.singleton_subset_iff.mpr hm)
      rw [augmentedMeasure_singleton_inl, h'] at hle
      exact not_le_of_gt zero_lt_one hle
    simpa using hnm
  · rw [← Lp.coeFn_nonneg] at h ⊢
    have h_inr := (ae_add_measure_iff.mp h).2
    rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at h_inr
    filter_upwards [h_inr, toLpLinear_ae_inr k hab hx₀ f] with x hx1 hx2
    rwa [hx2] at hx1
  · rw [toLpLinear_apply]
    refine add_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) ((contCoord_nonneg_iff k a b p).mpr htop)
    have hj_re : 0 ≤ (f.derivAt j).re := (Complex.nonneg_iff.mp (hpts j)).1
    have hj_im : (f.derivAt j).im = 0 := (Complex.nonneg_iff.mp (hpts j)).2.symm
    have hj_eq : f.derivAt j = ((f.derivAt j).re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa [AnchoredSobolev.derivAt_im] using hj_im
    rw [hj_eq, Complex.coe_smul]
    exact smul_nonneg hj_re (atomCoord_nonneg k a b p j)

end AtomicLpIsomorphism

section BasePointInvariance

variable (k : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b x₁ x₂ : ℝ}
  (hab : a < b) (hx₁ : x₁ ∈ Set.Ioo a b) (hx₂ : x₂ ∈ Set.Ioo a b)

/-- Different choices of base points `x₁, x₂ ∈ (a, b)` induce complex-linear isometric
order-isomorphic anchored Sobolev spaces. -/
noncomputable def basePointChangeOrderIso :
    AnchoredSobolev k p hab hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev k p hab hx₂ :=
  (anchoredSobolevToLpEquiv k (p := p) hab hx₁).trans
    (anchoredSobolevToLpEquiv k (p := p) hab hx₂).symm

theorem basePointChangeOrderIso_isOrderIso :
    NormedSpace.IsComplexLinearIsometricOrderIso
      (basePointChangeOrderIso k (p := p) hab hx₁ hx₂) :=
  (anchoredSobolevToLpEquiv_isOrderIso k (p := p) hab hx₁).trans
    (anchoredSobolevToLpEquiv_isOrderIso k (p := p) hab hx₂).symm

end BasePointInvariance

section AugmentedLpLatticeAtoms

/-- Every positive scalar multiple `c • atomCoord k a b p j` (`c > 0`) is a lattice atom of
`Lp ℂ p (augmentedMeasure k a b)`. -/
theorem isLatticeAtom_smul_atomCoord (k : ℕ) (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {c : ℝ} (hc : 0 < c) (j : Fin k) :
    Order.IsLatticeAtom (c • atomCoord k a b p j) := by
  refine ⟨lt_of_le_of_ne (smul_nonneg hc.le (atomCoord_nonneg k a b p j)) ?_, fun v hv0 hvu ↦ ?_⟩
  · intro h0
    have hn : ‖c • atomCoord k a b p j‖ = 0 := by rw [← h0, norm_zero]
    rw [norm_smul, norm_atomCoord, mul_one, Real.norm_eq_abs, abs_of_pos hc] at hn
    exact hc.ne' hn
  · let r : ℝ := (v (Sum.inl j)).re / c
    have hv_inl : v (Sum.inl j) ≤ (c • atomCoord k a b p j) (Sum.inl j) := by
      rw [← Lp.coeFn_le] at hvu
      have hvu' : ∀ᵐ x ∂augmentedMeasure k a b, v x ≤ (c • atomCoord k a b p j) x := hvu
      rw [ae_iff (μ := augmentedMeasure k a b)] at hvu'
      have hnm : Sum.inl j ∉ {x | ¬v x ≤ (c • atomCoord k a b p j) x} := by
        intro hm
        have hle := measure_mono (μ := augmentedMeasure k a b) (Set.singleton_subset_iff.mpr hm)
        rw [augmentedMeasure_singleton_inl, hvu'] at hle
        exact not_le_of_gt zero_lt_one hle
      simpa using hnm
    have h0_inl : (0 : ℂ) ≤ v (Sum.inl j) := by
      rw [← Lp.coeFn_nonneg] at hv0
      have hv0' : ∀ᵐ x ∂augmentedMeasure k a b, (0 : ℂ) ≤ v x := hv0
      rw [ae_iff (μ := augmentedMeasure k a b)] at hv0'
      have hnm : Sum.inl j ∉ {x | ¬(0 : ℂ) ≤ v x} := by
        intro hm
        have hle := measure_mono (μ := augmentedMeasure k a b) (Set.singleton_subset_iff.mpr hm)
        rw [augmentedMeasure_singleton_inl, hv0'] at hle
        exact not_le_of_gt zero_lt_one hle
      simpa using hnm
    have hat_inl : (c • atomCoord k a b p j) (Sum.inl j) = (c : ℂ) := by
      have hae : ∀ᵐ x ∂augmentedMeasure k a b,
          (c • atomCoord k a b p j) x = (c • (atomCoord k a b p j : Fin k ⊕ ℝ → ℂ)) x :=
        Lp.coeFn_smul c (atomCoord k a b p j)
      rw [ae_iff (μ := augmentedMeasure k a b)] at hae
      have hnm : Sum.inl j ∉ {x | ¬(c • atomCoord k a b p j) x =
          (c • (atomCoord k a b p j : Fin k ⊕ ℝ → ℂ)) x} := by
        intro hm
        have hle := measure_mono (μ := augmentedMeasure k a b) (Set.singleton_subset_iff.mpr hm)
        rw [augmentedMeasure_singleton_inl, hae] at hle
        exact not_le_of_gt zero_lt_one hle
      simp only [mem_ofPred_eq, not_not, Pi.smul_apply, atomCoord_apply_inl, reduceIte,
        Complex.real_smul, mul_one] at hnm
      exact hnm
    rw [hat_inl] at hv_inl
    have hv_re : 0 ≤ (v (Sum.inl j)).re ∧ (v (Sum.inl j)).re ≤ c := by
      refine ⟨(Complex.nonneg_iff.mp h0_inl).1, ?_⟩
      have hsub := Complex.nonneg_iff.mp (sub_nonneg.mpr hv_inl)
      simp only [Complex.sub_re, Complex.ofReal_re, sub_nonneg] at hsub
      exact hsub.1
    have hv_im : (v (Sum.inl j)).im = 0 := (Complex.nonneg_iff.mp h0_inl).2.symm
    refine ⟨r, ⟨div_nonneg hv_re.1 hc.le, (div_le_one hc).mpr hv_re.2⟩, ?_⟩
    ext1
    rw [← Lp.coeFn_nonneg] at hv0
    rw [← Lp.coeFn_le] at hvu
    filter_upwards [hv0, hvu, Lp.coeFn_smul c (atomCoord k a b p j),
      Lp.coeFn_smul r (c • atomCoord k a b p j), coeFn_atomCoord k a b p j]
      with x hx0 hxu hsc hsr hat
    by_cases hxj : x ∈ ({Sum.inl j} : Set (Fin k ⊕ ℝ))
    · simp only [mem_singleton_iff] at hxj
      subst hxj
      rw [hsr, Pi.smul_apply, hsc, Pi.smul_apply, hat, Set.indicator_singleton, Pi.single_eq_same,
        Complex.real_smul, Complex.real_smul, mul_one]
      apply Complex.ext
      · simp [r, div_mul_cancel₀ _ hc.ne']
      · simp [hv_im]
    · have h0x : (c • atomCoord k a b p j) x = 0 := by
        rw [hsc, Pi.smul_apply, hat, Set.indicator_of_notMem hxj, smul_zero]
      rw [h0x] at hxu
      have hvx0 : v x = 0 := le_antisymm hxu hx0
      rw [hvx0, hsr, Pi.smul_apply, h0x, smul_zero]

/-- The lattice atoms of `Lp ℂ p (augmentedMeasure k a b)` are precisely
`{c • atomCoord k a b p j | c > 0, j : Fin k}`. -/
theorem isLatticeAtom_augmentedLp_iff (k : ℕ) (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : Lp ℂ p (augmentedMeasure k a b)) :
    Order.IsLatticeAtom u ↔ ∃ (c : ℝ) (j : Fin k), 0 < c ∧ u = c • atomCoord k a b p j := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · have hu_nonneg : 0 ≤ u := hu.1.le
    have hu_ne : u ≠ 0 := hu.1.ne'
    have hu_eq : u = Lp.ofRealLI ℂ p _ (Lp.reCLM ℂ p _ u) := Lp.eq_ofReal_re_of_nonneg hu_nonneg
    have hre_nonneg : 0 ≤ Lp.reCLM ℂ p _ u :=
      ((Lp.nonneg_iff_re_nonneg_im_eq_zero u).mp hu_nonneg).1
    have hre_ne : Lp.reCLM ℂ p _ u ≠ 0 :=
      fun h0 ↦ hu_ne (by rw [hu_eq, h0, (Lp.ofRealLI ℂ p _).map_zero])
    let A : Set (Fin k ⊕ ℝ) := {x | 0 < (Lp.reCLM ℂ p _ u) x}
    have hA_meas : MeasurableSet A :=
      measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable
    have hA_pos : 0 < augmentedMeasure k a b A := by
      by_contra h0
      rw [not_lt, nonpos_iff_eq_zero] at h0
      apply hre_ne
      ext1
      rw [← Lp.coeFn_nonneg] at hre_nonneg
      have hA_null : ∀ᵐ x ∂augmentedMeasure k a b, x ∉ A := by
        rw [ae_iff (μ := augmentedMeasure k a b)]
        simpa [A] using h0
      filter_upwards [hre_nonneg, Lp.coeFn_zero ℝ p (augmentedMeasure k a b), hA_null]
        with x hx0 h0x hxA
      simp only [A, mem_ofPred_eq, not_lt] at hxA
      rw [h0x, Pi.zero_apply]
      exact le_antisymm hxA hx0
    have hA_atom : ∀ B : Set (Fin k ⊕ ℝ), MeasurableSet B → B ⊆ A →
        augmentedMeasure k a b B = 0 ∨ augmentedMeasure k a b (A \ B) = 0 := by
      intro B hB hBA
      let w : Lp ℝ p (augmentedMeasure k a b) :=
        ((Lp.memLp (Lp.reCLM ℂ p _ u)).indicator hB.nullMeasurableSet).toLp
          (B.indicator (Lp.reCLM ℂ p _ u))
      let v : Lp ℂ p (augmentedMeasure k a b) := Lp.ofRealLI ℂ p _ w
      have hw_ae : (w : Fin k ⊕ ℝ → ℝ) =ᵐ[augmentedMeasure k a b]
          B.indicator (Lp.reCLM ℂ p _ u) :=
        MemLp.coeFn_toLp _
      have hw0 : 0 ≤ w := by
        rw [← Lp.coeFn_nonneg] at hre_nonneg ⊢
        filter_upwards [hw_ae, hre_nonneg] with x h1 h2
        rw [h1]
        by_cases hxB : x ∈ B
        · rw [Set.indicator_of_mem hxB]
          exact h2
        · rw [Set.indicator_of_notMem hxB]
          rfl
      have hwu : w ≤ Lp.reCLM ℂ p _ u := by
        rw [← Lp.coeFn_le]
        rw [← Lp.coeFn_nonneg] at hre_nonneg
        filter_upwards [hw_ae, hre_nonneg] with x h1 h2
        rw [h1]
        by_cases hxB : x ∈ B
        · rw [Set.indicator_of_mem hxB]
        · rw [Set.indicator_of_notMem hxB]
          exact h2
      have hv0 : 0 ≤ v := Lp.ofRealLI_nonneg_iff.mpr hw0
      have hvu : v ≤ u := by
        rw [hu_eq]
        exact Lp.ofRealLI_le_iff.mpr hwu
      obtain ⟨r, _, hreq⟩ := hu.2 v hv0 hvu
      have hw_eq_r : w = r • Lp.reCLM ℂ p _ u := by
        have h1 := congrArg (Lp.reCLM ℂ p _) hreq
        dsimp [v] at h1
        rw [Lp.reCLM_ofRealLI, map_smul] at h1
        exact h1
      have hae_eq : ∀ᵐ x ∂augmentedMeasure k a b,
          B.indicator (⇑(Lp.reCLM ℂ p _ u)) x = r * (Lp.reCLM ℂ p _ u) x := by
        have h1 : (w : Fin k ⊕ ℝ → ℝ) =ᵐ[augmentedMeasure k a b] ⇑(r • Lp.reCLM ℂ p _ u) := by
          rw [hw_eq_r]
        filter_upwards [hw_ae, h1, Lp.coeFn_smul r (Lp.reCLM ℂ p _ u)] with x a1 a2 a3
        rw [← a1, a2, a3, Pi.smul_apply, smul_eq_mul]
      rw [ae_iff (μ := augmentedMeasure k a b)] at hae_eq
      by_cases hr1 : r = 1
      · right
        subst hr1
        refine measure_mono_null (fun x hx ↦ ?_) hae_eq
        simp only [mem_ofPred_eq, Set.indicator_of_notMem hx.2, one_mul]
        exact (ne_of_gt hx.1).symm
      · left
        refine measure_mono_null (fun x hx ↦ ?_) hae_eq
        simp only [mem_ofPred_eq, Set.indicator_of_mem hx]
        intro hmul
        have hpos : (Lp.reCLM ℂ p _ u) x ≠ 0 := ne_of_gt (hBA hx)
        exact hr1 (mul_right_cancel₀ (by simpa using hpos) (by simpa using hmul.symm))
    have hA_inr : augmentedMeasure k a b (A ∩ Set.range Sum.inr) = 0 := by
      by_contra hpos_inr
      have hpos : 0 < augmentedMeasure k a b (A ∩ Set.range Sum.inr) :=
        pos_iff_ne_zero.mpr hpos_inr
      let E : Set ℝ := (Sum.inr (α := Fin k)) ⁻¹' A ∩ (intervalOpen a b : Set ℝ)
      have hE_meas : MeasurableSet E :=
        (measurable_inr hA_meas).inter (intervalOpen a b).isOpen.measurableSet
      have hA_eq_img : A ∩ Set.range Sum.inr =
          (Sum.inr : ℝ → Fin k ⊕ ℝ) '' ((Sum.inr) ⁻¹' A) := by
        ext x
        rcases x with j | t <;> simp
      have hμE : volume E = augmentedMeasure k a b (A ∩ Set.range Sum.inr) := by
        rw [hA_eq_img, augmentedMeasure_image_inr k a b (measurable_inr hA_meas),
          Measure.restrict_apply (measurable_inr hA_meas)]
      have hE_pos : 0 < volume E := hμE ▸ hpos
      have hE_lt_top : volume E < ⊤ := by
        have hsub : E ⊆ (intervalOpen a b : Set ℝ) := Set.inter_subset_right
        calc volume E ≤ volume (intervalOpen a b : Set ℝ) := measure_mono hsub
          _ < ⊤ := by simp [coe_intervalOpen, Real.volume_Ioo]
      have : NullSingletonClass (volume : Measure ℝ) := ⟨fun x ↦ measure_singleton x⟩
      obtain ⟨E', hE'_sub, hE'_meas, hE'_eq⟩ :=
        Measure.exists_subset_measure_eq_of_nullSingleton volume hE_meas hE_lt_top.ne
          (ENNReal.half_le_self)
      have hE'_pos : 0 < volume E' := hE'_eq ▸ ENNReal.div_pos hE_pos.ne' ENNReal.ofNat_ne_top
      have hE'_lt : volume E' < volume E := hE'_eq ▸ ENNReal.half_lt_self hE_pos.ne' hE_lt_top.ne
      let B : Set (Fin k ⊕ ℝ) := (Sum.inr : ℝ → Fin k ⊕ ℝ) '' E'
      have hB_meas : MeasurableSet B :=
        MeasurableEmbedding.inr.measurableSet_image.mpr hE'_meas
      have hBA : B ⊆ A := by
        rintro _ ⟨t, ht, rfl⟩
        exact (hE'_sub ht).1
      have hB_pos : 0 < augmentedMeasure k a b B := by
        rw [augmentedMeasure_image_inr k a b hE'_meas, Measure.restrict_apply hE'_meas]
        have hinter : E' ∩ (intervalOpen a b : Set ℝ) = E' :=
          Set.inter_eq_left.mpr (hE'_sub.trans Set.inter_subset_right)
        rwa [hinter]
      have hAB_pos : 0 < augmentedMeasure k a b (A \ B) := by
        have hsub : (Sum.inr : ℝ → Fin k ⊕ ℝ) '' (E \ E') ⊆ A \ B := by
          rintro _ ⟨t, ⟨htE, htE'⟩, rfl⟩
          refine ⟨htE.1, ?_⟩
          rintro ⟨s, hs, hst⟩
          exact htE' (Sum.inr.inj hst ▸ hs)
        have himg_eq : augmentedMeasure k a b ((Sum.inr : ℝ → Fin k ⊕ ℝ) '' (E \ E')) =
            volume (E \ E') := by
          rw [augmentedMeasure_image_inr k a b (hE_meas.diff hE'_meas),
            Measure.restrict_apply (hE_meas.diff hE'_meas)]
          have hinter : (E \ E') ∩ (intervalOpen a b : Set ℝ) = E \ E' :=
            Set.inter_eq_left.mpr (Set.sdiff_subset.trans Set.inter_subset_right)
          rw [hinter]
        have hdiff_pos : 0 < volume (E \ E') := by
          rw [measure_sdiff hE'_sub hE'_meas.nullMeasurableSet hE'_lt.ne_top]
          exact tsub_pos_of_lt hE'_lt
        exact (himg_eq ▸ hdiff_pos).trans_le (measure_mono hsub)
      rcases hA_atom B hB_meas hBA with h0 | h0
      · exact hB_pos.ne' h0
      · exact hAB_pos.ne' h0
    have hA_inl : 0 < augmentedMeasure k a b (A ∩ Set.range Sum.inl) := by
      have hunion : A = (A ∩ Set.range Sum.inl) ∪ (A ∩ Set.range Sum.inr) := by
        ext x
        rcases x with j | t <;> simp
      have hle : augmentedMeasure k a b A ≤
          augmentedMeasure k a b (A ∩ Set.range Sum.inl) +
            augmentedMeasure k a b (A ∩ Set.range Sum.inr) := by
        conv_lhs => rw [hunion]
        exact measure_union_le _ _
      rw [hA_inr, add_zero] at hle
      exact hA_pos.trans_le hle
    have hex_j : ∃ j : Fin k, Sum.inl j ∈ A := by
      by_contra hnone
      push Not at hnone
      have hemp : A ∩ Set.range (Sum.inl : Fin k → Fin k ⊕ ℝ) = ∅ := by
        ext x
        rcases x with j | t
        · simp [hnone j]
        · simp
      rw [hemp, measure_empty] at hA_inl
      exact lt_irrefl 0 hA_inl
    obtain ⟨j, hjA⟩ := hex_j
    have huniq_j : ∀ i : Fin k, Sum.inl i ∈ A → i = j := by
      intro i hiA
      by_contra hij
      have hB_sub : ({Sum.inl j} : Set (Fin k ⊕ ℝ)) ⊆ A := Set.singleton_subset_iff.mpr hjA
      have hB_pos : 0 < augmentedMeasure k a b {Sum.inl j} := by
        rw [augmentedMeasure_singleton_inl]
        exact zero_lt_one
      have hAB_pos : 0 < augmentedMeasure k a b (A \ {Sum.inl j}) := by
        have hmem : Sum.inl i ∈ A \ {Sum.inl j} := ⟨hiA, by simp [hij]⟩
        exact hB_pos.trans_le (by
          rw [augmentedMeasure_singleton_inl, ← augmentedMeasure_singleton_inl k a b i]
          exact measure_mono (μ := augmentedMeasure k a b) (Set.singleton_subset_iff.mpr hmem))
      rcases hA_atom {Sum.inl j} (measurableSet_singleton_inl k j) hB_sub with h0 | h0
      · exact hB_pos.ne' h0
      · exact hAB_pos.ne' h0
    let c : ℝ := (Lp.reCLM ℂ p _ u) (Sum.inl j)
    have hc : 0 < c := hjA
    refine ⟨c, j, hc, ?_⟩
    rw [hu_eq]
    have hre_eq : Lp.ofRealLI ℂ p _ (Lp.reCLM ℂ p _ u) = c • atomCoord k a b p j := by
      ext1
      change (Lp.ofRealLI ℂ p _ (Lp.reCLM ℂ p _ u) : Fin k ⊕ ℝ → ℂ) =ᵐ[
        (Measure.count : Measure (Fin k)).map Sum.inl +
          (volume.restrict (intervalOpen a b : Set ℝ)).map Sum.inr]
          ((c • atomCoord k a b p j : Lp ℂ p (augmentedMeasure k a b)) : Fin k ⊕ ℝ → ℂ)
      refine ae_add_measure_iff.mpr ⟨?_, ?_⟩
      · rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inl]
        refine Filter.Eventually.of_forall fun i ↦ ?_
        have h1 : (Lp.ofRealLI ℂ p _ (Lp.reCLM ℂ p _ u)) (Sum.inl i) =
            ((Lp.reCLM ℂ p _ u) (Sum.inl i) : ℂ) := by
          have hae : ∀ᵐ x ∂augmentedMeasure k a b,
              (Lp.ofRealLI ℂ p _ (Lp.reCLM ℂ p _ u)) x = ((Lp.reCLM ℂ p _ u) x : ℂ) :=
            Lp.coeFn_ofRealLI (𝕜 := ℂ) (Lp.reCLM ℂ p _ u)
          rw [ae_iff (μ := augmentedMeasure k a b)] at hae
          have hnm : Sum.inl i ∉ {x | ¬(Lp.ofRealLI ℂ p _ (Lp.reCLM ℂ p _ u)) x =
              ((Lp.reCLM ℂ p _ u) x : ℂ)} := by
            intro hm
            have hle := measure_mono (μ := augmentedMeasure k a b) (Set.singleton_subset_iff.mpr hm)
            rw [augmentedMeasure_singleton_inl, hae] at hle
            exact not_le_of_gt zero_lt_one hle
          simpa using hnm
        have h2 : (c • atomCoord k a b p j) (Sum.inl i) =
            if i = j then (c : ℂ) else 0 := by
          have hae : ∀ᵐ x ∂augmentedMeasure k a b,
              (c • atomCoord k a b p j) x = (c • (atomCoord k a b p j : Fin k ⊕ ℝ → ℂ)) x :=
            Lp.coeFn_smul c (atomCoord k a b p j)
          rw [ae_iff (μ := augmentedMeasure k a b)] at hae
          have hnm : Sum.inl i ∉ {x | ¬(c • atomCoord k a b p j) x =
              (c • (atomCoord k a b p j : Fin k ⊕ ℝ → ℂ)) x} := by
            intro hm
            have hle := measure_mono (μ := augmentedMeasure k a b) (Set.singleton_subset_iff.mpr hm)
            rw [augmentedMeasure_singleton_inl, hae] at hle
            exact not_le_of_gt zero_lt_one hle
          simp only [mem_ofPred_eq, not_not, Pi.smul_apply, atomCoord_apply_inl, Complex.real_smul,
            mul_ite, mul_one, mul_zero] at hnm
          exact hnm
        change (Lp.ofRealLI ℂ p _ (Lp.reCLM ℂ p _ u)) (Sum.inl i) =
          (c • atomCoord k a b p j) (Sum.inl i)
        rw [h1, h2]
        by_cases hij : i = j
        · subst hij
          simp [c]
        · simp only [hij, reduceIte, Complex.ofReal_eq_zero]
          have hnotA : Sum.inl i ∉ A := fun hiA ↦ hij (huniq_j i hiA)
          simp only [A, mem_ofPred_eq, not_lt] at hnotA
          have hge0 : 0 ≤ (Lp.reCLM ℂ p _ u) (Sum.inl i) := by
            rw [← Lp.coeFn_nonneg] at hre_nonneg
            have hre_nonneg' : ∀ᵐ x ∂augmentedMeasure k a b, (0 : ℝ) ≤ (Lp.reCLM ℂ p _ u) x :=
              hre_nonneg
            rw [ae_iff (μ := augmentedMeasure k a b)] at hre_nonneg'
            have hnm : Sum.inl i ∉ {x | ¬(0 : ℝ) ≤ (Lp.reCLM ℂ p _ u) x} := by
              intro hm
              have hle := measure_mono (μ := augmentedMeasure k a b)
                (Set.singleton_subset_iff.mpr hm)
              rw [augmentedMeasure_singleton_inl, hre_nonneg'] at hle
              exact not_le_of_gt zero_lt_one hle
            simpa using hnm
          exact le_antisymm hnotA hge0
      · rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr]
        have hnull_inr : augmentedMeasure k a b (A ∩ Set.range Sum.inr) = 0 := hA_inr
        have hvol_null : volume.restrict (intervalOpen a b : Set ℝ)
            ((Sum.inr (α := Fin k)) ⁻¹' A) = 0 := by
          have hA_eq_img : A ∩ Set.range Sum.inr =
              (Sum.inr : ℝ → Fin k ⊕ ℝ) '' ((Sum.inr) ⁻¹' A) := by
            ext x; rcases x with j | t <;> simp
          rw [hA_eq_img, augmentedMeasure_image_inr k a b (measurable_inr hA_meas)] at hnull_inr
          exact hnull_inr
        have hae_notA : ∀ᵐ t ∂volume.restrict (intervalOpen a b : Set ℝ), Sum.inr t ∉ A := by
          rw [ae_iff (μ := volume.restrict (intervalOpen a b : Set ℝ))]
          simpa [Set.preimage] using hvol_null
        have hre0 :=
          (ae_add_measure_iff.mp ((Lp.coeFn_nonneg (f := Lp.reCLM ℂ p _ u)).mpr hre_nonneg)).2
        rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hre0
        have hof := (ae_add_measure_iff.mp (Lp.coeFn_ofRealLI (𝕜 := ℂ) (Lp.reCLM ℂ p _ u))).2
        have hsm := (ae_add_measure_iff.mp (Lp.coeFn_smul c (atomCoord k a b p j))).2
        have hat := (ae_add_measure_iff.mp (coeFn_atomCoord k a b p j)).2
        rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hof hsm hat
        filter_upwards [hae_notA, hre0, hof, hsm, hat] with t ht1 ht2 ht3 ht4 ht5
        simp only [A, mem_ofPred_eq, not_lt] at ht1
        have hret0 : (Lp.reCLM ℂ p _ u) (Sum.inr t) = 0 := le_antisymm ht1 ht2
        change (Lp.ofRealLI ℂ p _ (Lp.reCLM ℂ p _ u)) (Sum.inr t) =
          (c • atomCoord k a b p j) (Sum.inr t)
        rw [ht3, hret0, ht4, Pi.smul_apply, ht5, Set.indicator_of_notMem (by simp), smul_zero]
        simp
    exact hre_eq
  · rintro ⟨c, j, hc, rfl⟩
    exact isLatticeAtom_smul_atomCoord k a b p hc j

/-- The positive norm-one lattice atoms of `Lp ℂ p (augmentedMeasure k a b)` are precisely
`{atomCoord k a b p j | j : Fin k}`. -/
theorem isNormOneLatticeAtom_augmentedLp_iff (k : ℕ) (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : Lp ℂ p (augmentedMeasure k a b)) :
    (u ∈ NormedSpace.positiveUnitSphere (Lp ℂ p (augmentedMeasure k a b)) ∧
        Order.IsLatticeAtom u) ↔
      ∃ j : Fin k, u = atomCoord k a b p j := by
  refine ⟨fun ⟨hu_sph, hu_atom⟩ ↦ ?_, ?_⟩
  · obtain ⟨c, j, hc, rfl⟩ := (isLatticeAtom_augmentedLp_iff k a b p u).mp hu_atom
    have hn : ‖c • atomCoord k a b p j‖ = 1 := hu_sph.1
    rw [norm_smul, norm_atomCoord, mul_one, Real.norm_eq_abs, abs_of_pos hc] at hn
    exact ⟨j, by rw [hn, one_smul]⟩
  · rintro ⟨j, rfl⟩
    refine ⟨⟨norm_atomCoord k a b p j, atomCoord_nonneg k a b p j⟩, ?_⟩
    simpa only [one_smul] using isLatticeAtom_smul_atomCoord k a b p zero_lt_one j

end AugmentedLpLatticeAtoms

end Papers.arxiv_2607_27646
