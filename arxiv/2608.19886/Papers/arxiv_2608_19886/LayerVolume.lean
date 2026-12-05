module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, Qinghong Zhao, "Gap spectra and
   densities of slow Fibonacci walks", arXiv:2608.19886, https://arxiv.org/abs/2608.19886.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19886.PhaseProfile

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Limit Region, Layer Volume, and Vertical-Section Identity

Limit region `Ω_{ℓ, m}`, layer volume `V_{ℓ, m}(s)`, determinant-one change of variables
`L : (x, y) ↦ (u, z)`, vertical section `J(u)`, regularity and growth bounds for `V_{ℓ, m}`,
and the exact series-to-integral identity
`∑_{j ∈ ℤ} φ^{4 j} V_{ℓ, m}(λ φ^{-4 j}) = ∫_0^λ f_{ℓ, m}(v) dv = λ P_{ℓ, m}(λ)`
from Section 4 of Yaping Mao and Qinghong Zhao, *Gap spectra and densities of slow Fibonacci walks*
(`Manuscript.tex`, `arXiv:2608.19886`).

## Main declarations

* **Definitions**: `omegaSet`, `layerVolume`, `verticalSection`, `measurableSet_omegaSet`,
  `measurableSet_verticalSection`.
* **Change of variables**: `measurePreserving_LLimitEquiv`, `mem_TcalOpen_iff_verticalSection`,
  `volume_omegaSet_slice_eq_lintegral`, `layerVolume_eq_integral`.
* **Properties of `V_{ℓ, m}`**: `layerVolume_nonneg`, `layerVolume_eq_zero_of_nonpos`,
  `layerVolume_mono`, `layerVolume_le_sq`, `layerVolume_eq_of_phi_le`,
  `layerVolume_const_of_two_le`, `layerVolume_lipschitz`, `layerVolume_continuous`.
* **Series-to-integral identity**: `verticalSection_scale_pairwiseDisjoint`,
  `iUnion_verticalSection_scale_subset`, `countable_Ioo_sdiff_iUnion_verticalSection_scale`,
  `tsum_volume_verticalSection_inter_phaseEvent`, `summable_layerVolume_scale`,
  `tsum_layerVolume_eq_integral`, `tsum_layerVolume_eq_mul_phaseProfile`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2608.19886`), Section 4:
  `omegaSet`, `layerVolume`, `verticalSection`, `layerVolume_le_sq`, `layerVolume_continuous`,
  `layerVolume_const_of_two_le`, `tsum_layerVolume_eq_integral`,
  `tsum_layerVolume_eq_mul_phaseProfile`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_19886

open Filter Function MeasureTheory Set
open scoped Topology goldenRatio

/-! ### 1. Limit region `Ω_{ℓ, m}`, layer volume `V_{ℓ, m}`, and vertical section `J(u)` -/
section Definitions

/-- Limit region `Ω_{ℓ, m} ⊂ T°` where `(u, z) = L(x, y)` lies in `phaseEvent ℓ m (Θ(u))`. -/
noncomputable def omegaSet (ℓ m : ℕ) : Set (ℝ × ℝ) :=
  {p | p ∈ TcalOpen ∧ (LLimit p).2 ∈ phaseEvent ℓ m (thetaFn (LLimit p).1)}

theorem omegaSet_def (ℓ m : ℕ) :
    omegaSet ℓ m =
      {p | p ∈ TcalOpen ∧ (LLimit p).2 ∈ phaseEvent ℓ m (thetaFn (LLimit p).1)} := by rfl

@[simp] theorem mem_omegaSet_iff {ℓ m : ℕ} {p : ℝ × ℝ} :
    p ∈ omegaSet ℓ m ↔
      p ∈ TcalOpen ∧ (LLimit p).2 ∈ phaseEvent ℓ m (thetaFn (LLimit p).1) := by rfl

theorem omegaSet_subset_TcalOpen (ℓ m : ℕ) : omegaSet ℓ m ⊆ TcalOpen := fun _ hp ↦ hp.1

private lemma measurable_thetaFn : Measurable thetaFn := by
  have hshift : Measurable thetaShift := by
    rw [show thetaShift = fun u ↦ ⌈(-3 - Real.log u / Real.log φ) / 4⌉ from funext thetaShift_def]
    exact Int.measurable_ceil.comp
      ((measurable_const.sub (Real.measurable_log.div_const _)).div_const _)
  have hxi : Measurable thetaXi := by
    rw [show thetaXi = fun u ↦ φ ^ (4 * thetaShift u) * u from funext thetaXi_def]
    exact ((measurable_from_top (f := fun k : ℤ ↦ φ ^ (4 * k))).comp hshift).mul measurable_id
  rw [show thetaFn = fun u ↦ min (φ ^ 2 * thetaXi u / √5) (1 - thetaXi u / √5) from
    funext thetaFn_def]
  exact ((measurable_const.mul hxi).div_const _).min (measurable_const.sub (hxi.div_const _))

private lemma measurableSet_rotInterval_prod (h : ℕ) :
    MeasurableSet {q : ℝ × ℝ | q.2 ∈ rotInterval h (thetaFn q.1)} := by
  rw [show {q : ℝ × ℝ | q.2 ∈ rotInterval h (thetaFn q.1)} =
      {q : ℝ × ℝ | q.2 ∈ Set.Ico (0 : ℝ) 1} ∩
        {q : ℝ × ℝ | Int.fract (q.2 + (h : ℝ) * φ⁻¹) < thetaFn q.1} by
    ext q; simp only [Set.mem_ofPred_eq, mem_rotInterval_iff, Set.mem_inter_iff]]
  exact (measurable_snd measurableSet_Ico).inter
    (measurableSet_lt (measurable_fract.comp (measurable_snd.add measurable_const))
      (measurable_thetaFn.comp measurable_fst))

private lemma measurableSet_phaseEvent_prod (ℓ m : ℕ) :
    MeasurableSet {q : ℝ × ℝ | q.2 ∈ phaseEvent ℓ m (thetaFn q.1)} := by
  have hsum : Measurable (fun q : ℝ × ℝ ↦
      ∑ h ∈ Finset.range (m + 1),
        (rotInterval h (thetaFn q.1)).indicator (fun _ ↦ (1 : ℕ)) q.2) := by
    refine Finset.measurable_sum _ fun h _ ↦ ?_
    rw [show (fun q : ℝ × ℝ ↦ (rotInterval h (thetaFn q.1)).indicator (fun _ ↦ (1 : ℕ)) q.2) =
        {q : ℝ × ℝ | q.2 ∈ rotInterval h (thetaFn q.1)}.indicator (fun _ ↦ (1 : ℕ)) by
      ext q; by_cases hq : q.2 ∈ rotInterval h (thetaFn q.1)
      · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (show q ∈ _ from hq)]
      · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem (show q ∉ _ from hq)]]
    exact measurable_const.indicator (measurableSet_rotInterval_prod h)
  rw [show {q : ℝ × ℝ | q.2 ∈ phaseEvent ℓ m (thetaFn q.1)} =
      {q : ℝ × ℝ | q.2 ∈ rotInterval 0 (thetaFn q.1)} ∩
        ({q : ℝ × ℝ | q.2 ∈ rotInterval m (thetaFn q.1)} ∩
          (fun q : ℝ × ℝ ↦ ∑ h ∈ Finset.range (m + 1),
            (rotInterval h (thetaFn q.1)).indicator (fun _ ↦ (1 : ℕ)) q.2) ⁻¹' {ℓ + 1}) by
    ext q; simp only [Set.mem_ofPred_eq, mem_phaseEvent_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]]
  exact (measurableSet_rotInterval_prod 0).inter
    ((measurableSet_rotInterval_prod m).inter (hsum (measurableSet_singleton (ℓ + 1))))

theorem measurableSet_TcalOpen : MeasurableSet TcalOpen := by
  rw [show TcalOpen = {p : ℝ × ℝ | 0 < p.1} ∩ ({p : ℝ × ℝ | p.1 < p.2} ∩ {p : ℝ × ℝ | p.2 < 1}) by
    ext p; simp [mem_TcalOpen_iff_coords]]
  exact (isOpen_lt continuous_const continuous_fst).measurableSet.inter
    ((isOpen_lt continuous_fst continuous_snd).measurableSet.inter
      (isOpen_lt continuous_snd continuous_const).measurableSet)

theorem measurableSet_omegaSet (ℓ m : ℕ) : MeasurableSet (omegaSet ℓ m) := by
  have hL : Measurable LLimit := by
    rw [show LLimit = LLimitEquiv from funext fun p ↦ (LLimitEquiv_apply p).symm]
    exact LLimitEquiv.continuous.measurable
  exact measurableSet_TcalOpen.inter (hL (measurableSet_phaseEvent_prod ℓ m))

/-- Layer volume `V_{ℓ, m}(s) = area {(x, y) ∈ Ω_{ℓ, m} | u(x, y) ≤ s}`. -/
noncomputable def layerVolume (ℓ m : ℕ) (s : ℝ) : ℝ :=
  (MeasureTheory.volume {p ∈ omegaSet ℓ m | (LLimit p).1 ≤ s}).toReal

theorem layerVolume_def (ℓ m : ℕ) (s : ℝ) :
    layerVolume ℓ m s =
      (MeasureTheory.volume {p ∈ omegaSet ℓ m | (LLimit p).1 ≤ s}).toReal := by rfl

/-- Vertical section `J(u)` of `L(T°)` at horizontal coordinate `u`. -/
noncomputable def verticalSection (u : ℝ) : Set ℝ :=
  if 0 < u ∧ u < Real.goldenRatio then
    Set.Ioo (Real.goldenRatio ^ (-2 : ℤ) * u / √5)
      (min (Real.goldenRatio ^ 2 * u / √5) (1 - u / √5))
  else ∅

theorem verticalSection_def (u : ℝ) :
    verticalSection u =
      if 0 < u ∧ u < Real.goldenRatio then
        Set.Ioo (Real.goldenRatio ^ (-2 : ℤ) * u / √5)
          (min (Real.goldenRatio ^ 2 * u / √5) (1 - u / √5))
      else ∅ := by rfl

theorem verticalSection_of_mem {u : ℝ} (h0 : 0 < u) (hφ : u < Real.goldenRatio) :
    verticalSection u =
      Set.Ioo (Real.goldenRatio ^ (-2 : ℤ) * u / √5)
        (min (Real.goldenRatio ^ 2 * u / √5) (1 - u / √5)) := by
  rw [verticalSection_def]; simp only [h0, hφ, and_self, ↓reduceIte]

theorem verticalSection_of_not_mem {u : ℝ} (h : ¬ (0 < u ∧ u < Real.goldenRatio)) :
    verticalSection u = ∅ := by
  rw [verticalSection_def]; simp only [h, ↓reduceIte]

theorem measurableSet_verticalSection (u : ℝ) : MeasurableSet (verticalSection u) := by
  rw [verticalSection_def]; split_ifs
  · exact measurableSet_Ioo
  · exact MeasurableSet.empty

private lemma measurableSet_verticalSection_prod :
    MeasurableSet {q : ℝ × ℝ | q.2 ∈ verticalSection q.1} := by
  rw [show {q : ℝ × ℝ | q.2 ∈ verticalSection q.1} =
      {q : ℝ × ℝ | q.1 ∈ Set.Ioo 0 φ} ∩
        ({q : ℝ × ℝ | φ ^ (-2 : ℤ) * q.1 / √5 < q.2} ∩
          {q : ℝ × ℝ | q.2 < min (φ ^ 2 * q.1 / √5) (1 - q.1 / √5)}) by
    ext ⟨u, z⟩; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioo]
    by_cases h : 0 < u ∧ u < φ
    · rw [verticalSection_of_mem h.1 h.2, Set.mem_Ioo]; tauto
    · rw [verticalSection_of_not_mem h]; simp [h]]
  exact (measurable_fst measurableSet_Ioo).inter
    ((measurableSet_lt ((measurable_const.mul measurable_fst).div_const _) measurable_snd).inter
      (measurableSet_lt measurable_snd
        (((measurable_const.mul measurable_fst).div_const _).min
          (measurable_const.sub (measurable_fst.div_const _)))))

end Definitions

/-! ### 2. Determinant-one change of variables and Tonelli integral representation -/
section ChangeOfVariables

/-- The limiting linear equivalence `L` preserves Lebesgue measure on `ℝ × ℝ`. -/
theorem measurePreserving_LLimitEquiv :
    MeasurePreserving LLimitEquiv MeasureTheory.volume MeasureTheory.volume := by
  let f : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := (LLimitEquiv : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
  have hdet : LinearMap.det f = 1 := LLimit_det
  refine ⟨LLimitEquiv.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply LLimitEquiv.continuous.measurable hs, Measure.volume_eq_prod]
  have h := Measure.addHaar_preimage_linearMap (μ := MeasureTheory.volume.prod MeasureTheory.volume)
    (f := f) (by rw [hdet]; exact one_ne_zero) s
  rwa [hdet, inv_one, abs_one, ENNReal.ofReal_one, one_mul] at h

/-- The inverse linear equivalence `L⁻¹` preserves Lebesgue measure on `ℝ × ℝ`. -/
theorem measurePreserving_LLimitEquiv_symm :
    MeasurePreserving LLimitEquiv.symm MeasureTheory.volume MeasureTheory.volume :=
  measurePreserving_LLimitEquiv.symm LLimitEquiv.toHomeomorph.toMeasurableEquiv

private lemma phi_inv_sq_mul_div (u : ℝ) : φ ^ (-2 : ℤ) * u / √5 = u / (√5 * φ ^ 2) := by
  rw [zpow_neg, zpow_ofNat, inv_mul_eq_div, div_div, mul_comm (φ ^ 2) √5]

/-- Characterization of `T°` in `(u, z)`-coordinates via `verticalSection`. -/
theorem mem_TcalOpen_iff_verticalSection (p : ℝ × ℝ) :
    p ∈ TcalOpen ↔
      0 < (LLimit p).1 ∧ (LLimit p).1 < Real.goldenRatio ∧
        (LLimit p).2 ∈ verticalSection (LLimit p).1 := by
  have htri : p ∈ TcalOpen ↔
      (LLimit p).1 / (√5 * φ ^ 2) < (LLimit p).2 ∧
        (LLimit p).2 < min (φ ^ 2 * (LLimit p).1 / √5) (1 - (LLimit p).1 / √5) := by
    simpa [LLimitInv_LLimit] using mem_TcalOpen_iff (LLimit p)
  constructor
  · intro hp
    have hc := mem_TcalOpen_iff_coords.mp hp
    have hphi_inv : 0 < φ⁻¹ := inv_pos.mpr Real.goldenRatio_pos
    have hu0 : 0 < (LLimit p).1 := by rw [LLimit_def]; dsimp only; nlinarith
    have huφ : (LLimit p).1 < φ := by
      rw [LLimit_def]; dsimp only
      linarith [goldenRatio_eq_one_add_inv, mul_lt_mul_of_pos_left hc.2.2 hphi_inv]
    refine ⟨hu0, huφ, ?_⟩
    rw [verticalSection_of_mem hu0 huφ, Set.mem_Ioo, phi_inv_sq_mul_div]; exact htri.mp hp
  · rintro ⟨hu0, huφ, hz⟩
    rw [verticalSection_of_mem hu0 huφ, Set.mem_Ioo, phi_inv_sq_mul_div] at hz; exact htri.mpr hz

private lemma measurable_section_volume (ℓ m : ℕ) :
    Measurable fun u : ℝ ↦
      MeasureTheory.volume (verticalSection u ∩ phaseEvent ℓ m (thetaFn u)) :=
  measurable_measure_prodMk_left
    (measurableSet_verticalSection_prod.inter (measurableSet_phaseEvent_prod ℓ m))

/-- Tonelli representation of the `ENNReal` area of `{p ∈ Ω_{ℓ, m} | u ≤ s}` on `(0, s]`. -/
theorem volume_omegaSet_slice_eq_lintegral_Ioc (ℓ m : ℕ) (s : ℝ) :
    MeasureTheory.volume {p ∈ omegaSet ℓ m | (LLimit p).1 ≤ s} =
      ∫⁻ u in Set.Ioc (0 : ℝ) s,
        MeasureTheory.volume (verticalSection u ∩ phaseEvent ℓ m (thetaFn u)) := by
  let F : Set (ℝ × ℝ) :=
    {q | q.1 ∈ Set.Ioc (0 : ℝ) s ∧ q.2 ∈ verticalSection q.1 ∩ phaseEvent ℓ m (thetaFn q.1)}
  have hF_meas : MeasurableSet F :=
    (measurable_fst measurableSet_Ioc).inter
      (measurableSet_verticalSection_prod.inter (measurableSet_phaseEvent_prod ℓ m))
  have hpre : {p ∈ omegaSet ℓ m | (LLimit p).1 ≤ s} = LLimitEquiv ⁻¹' F := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_omegaSet_iff, Set.mem_preimage, LLimitEquiv_apply, F,
      Set.mem_Ioc, Set.mem_inter_iff]
    rw [mem_TcalOpen_iff_verticalSection]
    refine ⟨fun ⟨⟨⟨hu0, _, hv⟩, hp⟩, hus⟩ ↦ ⟨⟨hu0, hus⟩, hv, hp⟩, ?_⟩
    rintro ⟨⟨hu0, hus⟩, hv, hp⟩
    have huφ : (LLimit p).1 < φ := by
      by_contra hge; rw [verticalSection_of_not_mem (fun h ↦ hge h.2)] at hv; exact hv.elim
    exact ⟨⟨⟨hu0, huφ, hv⟩, hp⟩, hus⟩
  rw [hpre, measurePreserving_LLimitEquiv.measure_preimage hF_meas.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hF_meas]
  have hslice : ∀ u : ℝ, MeasureTheory.volume (Prod.mk u ⁻¹' F) =
      (Set.Ioc (0 : ℝ) s).indicator
        (fun u ↦ MeasureTheory.volume (verticalSection u ∩ phaseEvent ℓ m (thetaFn u))) u := by
    intro u; by_cases hu : u ∈ Set.Ioc (0 : ℝ) s
    · rw [Set.indicator_of_mem hu]; congr 1; ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, F, hu, true_and]
    · rw [Set.indicator_of_notMem hu, show Prod.mk u ⁻¹' F = ∅ by
        ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, F, hu, false_and,
          Set.mem_empty_iff_false], measure_empty]
  simp_rw [hslice, lintegral_indicator measurableSet_Ioc]

/-- Tonelli representation of the `ENNReal` area of `{p ∈ Ω_{ℓ, m} | u ≤ s}` on `(0, min s φ]`. -/
theorem volume_omegaSet_slice_eq_lintegral (ℓ m : ℕ) (s : ℝ) :
    MeasureTheory.volume {p ∈ omegaSet ℓ m | (LLimit p).1 ≤ s} =
      ∫⁻ u in Set.Ioc (0 : ℝ) (min s Real.goldenRatio),
        MeasureTheory.volume (verticalSection u ∩ phaseEvent ℓ m (thetaFn u)) := by
  rw [volume_omegaSet_slice_eq_lintegral_Ioc, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_indicator measurableSet_Ioc]
  congr 1; ext u
  by_cases h1 : u ∈ Set.Ioc (0 : ℝ) (min s φ)
  · rw [Set.indicator_of_mem h1,
      Set.indicator_of_mem (show u ∈ Set.Ioc (0 : ℝ) s from ⟨h1.1, h1.2.trans (min_le_left s φ)⟩)]
  · rw [Set.indicator_of_notMem h1]
    by_cases h2 : u ∈ Set.Ioc (0 : ℝ) s
    · rw [Set.indicator_of_mem h2]
      have hge : φ ≤ u := by by_contra hlt; exact h1 ⟨h2.1, le_min h2.2 (le_of_not_ge hlt)⟩
      rw [verticalSection_of_not_mem (fun h ↦ not_lt_of_ge hge h.2), Set.empty_inter, measure_empty]
    · rw [Set.indicator_of_notMem h2]

private lemma volume_verticalSection_inter_le_one (ℓ m : ℕ) (u : ℝ) :
    MeasureTheory.volume (verticalSection u ∩ phaseEvent ℓ m (thetaFn u)) ≤ 1 :=
  (measure_mono Set.inter_subset_right).trans (volume_phaseEvent_le_one ℓ m _)

private lemma volume_omegaSet_slice_ne_top (ℓ m : ℕ) (s : ℝ) :
    MeasureTheory.volume {p ∈ omegaSet ℓ m | (LLimit p).1 ≤ s} ≠ ⊤ := by
  have hsub : {p ∈ omegaSet ℓ m | (LLimit p).1 ≤ s} ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
    intro p hp; have hc := mem_TcalOpen_iff_coords.mp (omegaSet_subset_TcalOpen ℓ m hp.1)
    exact ⟨⟨hc.1, hc.2.1.trans hc.2.2⟩, ⟨hc.1.trans hc.2.1, hc.2.2⟩⟩
  have hlt : MeasureTheory.volume (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]; norm_num
  exact ((measure_mono hsub).trans_lt hlt).ne

/-- Integral representation of `layerVolume ℓ m s`. -/
theorem layerVolume_eq_integral (ℓ m : ℕ) (s : ℝ) :
    layerVolume ℓ m s =
      ∫ u in Set.Ioc (0 : ℝ) (min s Real.goldenRatio),
        (MeasureTheory.volume (verticalSection u ∩ phaseEvent ℓ m (thetaFn u))).toReal := by
  have hofReal : ∀ u,
      ENNReal.ofReal
          (MeasureTheory.volume (verticalSection u ∩ phaseEvent ℓ m (thetaFn u))).toReal =
        MeasureTheory.volume (verticalSection u ∩ phaseEvent ℓ m (thetaFn u)) := fun u ↦
    ENNReal.ofReal_toReal
      (((volume_verticalSection_inter_le_one ℓ m u).trans_lt ENNReal.one_lt_top).ne)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (ENNReal.measurable_toReal.comp (measurable_section_volume ℓ m)).aestronglyMeasurable]
  simp_rw [hofReal]; rw [layerVolume_def, volume_omegaSet_slice_eq_lintegral]

end ChangeOfVariables

/-! ### 3. Basic properties of `layerVolume` -/
section BasicProperties

theorem layerVolume_nonneg (ℓ m : ℕ) (s : ℝ) : 0 ≤ layerVolume ℓ m s := ENNReal.toReal_nonneg

theorem layerVolume_eq_zero_of_nonpos {ℓ m : ℕ} {s : ℝ} (hs : s ≤ 0) : layerVolume ℓ m s = 0 := by
  rw [layerVolume_def, volume_omegaSet_slice_eq_lintegral_Ioc, Set.Ioc_eq_empty (by linarith),
    setLIntegral_empty, ENNReal.toReal_zero]

theorem layerVolume_mono (ℓ m : ℕ) : Monotone (layerVolume ℓ m) := fun _ s₂ hle ↦ by
  rw [layerVolume_def, layerVolume_def]
  exact ENNReal.toReal_mono (volume_omegaSet_slice_ne_top ℓ m s₂)
    (measure_mono fun _ hp ↦ ⟨hp.1, hp.2.trans hle⟩)

private lemma volume_verticalSection_le (u : ℝ) :
    MeasureTheory.volume (verticalSection u) ≤ ENNReal.ofReal u := by
  by_cases h : 0 < u ∧ u < φ
  · rw [verticalSection_of_mem h.1 h.2]
    have hdiff : φ ^ 2 - φ ^ (-2 : ℤ) = √5 := by
      have hadd : φ + φ⁻¹ = √5 := goldenRatio_add_inv_eq_sqrt5
      have hsub : φ - φ⁻¹ = 1 := by linarith [goldenRatio_eq_one_add_inv]
      rw [show φ ^ (-2 : ℤ) = (φ⁻¹) ^ 2 by rw [zpow_neg, zpow_ofNat, inv_pow]]; nlinarith
    calc MeasureTheory.volume (Set.Ioo (φ ^ (-2 : ℤ) * u / √5)
            (min (φ ^ 2 * u / √5) (1 - u / √5)))
        ≤ MeasureTheory.volume (Set.Ioo (φ ^ (-2 : ℤ) * u / √5) (φ ^ 2 * u / √5)) :=
          measure_mono (Set.Ioo_subset_Ioo_right (min_le_left _ _))
      _ = ENNReal.ofReal (φ ^ 2 * u / √5 - φ ^ (-2 : ℤ) * u / √5) := Real.volume_Ioo
      _ = ENNReal.ofReal u := by
          congr 1; have hsqrt : (√5 : ℝ) ≠ 0 := by positivity
          calc φ ^ 2 * u / √5 - φ ^ (-2 : ℤ) * u / √5 = (φ ^ 2 - φ ^ (-2 : ℤ)) * u / √5 := by ring
            _ = √5 * u / √5 := by rw [hdiff]
            _ = u := mul_div_cancel_left₀ u hsqrt
  · rw [verticalSection_of_not_mem h, measure_empty]; exact bot_le

/-- Quadratic upper bound `V_{ℓ, m}(s) ≤ φ ^ 2 * s ^ 2 / 2` for `s ≥ 0`. -/
theorem layerVolume_le_sq (ℓ m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    layerVolume ℓ m s ≤ Real.goldenRatio ^ 2 * s ^ 2 / 2 := by
  have hle_half : layerVolume ℓ m s ≤ s ^ 2 / 2 := by
    rw [layerVolume_def, volume_omegaSet_slice_eq_lintegral_Ioc]
    have h1 : (∫⁻ u in Set.Ioc (0 : ℝ) s,
        MeasureTheory.volume (verticalSection u ∩ phaseEvent ℓ m (thetaFn u))) ≤
        ∫⁻ u in Set.Ioc (0 : ℝ) s, ENNReal.ofReal u :=
      lintegral_mono_ae (Filter.Eventually.of_forall fun u ↦
        (measure_mono Set.inter_subset_left).trans (volume_verticalSection_le u))
    have hne : (∫⁻ u in Set.Ioc (0 : ℝ) s, ENNReal.ofReal u) ≠ ⊤ := by
      refine ne_of_lt ((lintegral_mono_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact ENNReal.ofReal_le_ofReal hu.2)).trans_lt ?_)
      rw [setLIntegral_const, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hint_id : (∫⁻ u in Set.Ioc (0 : ℝ) s, ENNReal.ofReal u) = ENNReal.ofReal (s ^ 2 / 2) := by
      have h := integral_eq_lintegral_of_nonneg_ae (f := fun u : ℝ ↦ u)
        (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) s))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact hu.1.le)
        aestronglyMeasurable_id
      rw [show ∫ u in Set.Ioc (0 : ℝ) s, u = s ^ 2 / 2 by
        rw [← intervalIntegral.integral_of_le hs, integral_id]; ring] at h
      rw [← ENNReal.ofReal_toReal hne, ← h]
    have h2 := ENNReal.toReal_mono (by rw [hint_id]; exact ENNReal.ofReal_ne_top) h1
    rwa [hint_id, ENNReal.toReal_ofReal (by positivity)] at h2
  nlinarith [sq_nonneg s, one_le_pow₀ (n := 2) Real.one_lt_goldenRatio.le]

theorem layerVolume_eq_of_phi_le (ℓ m : ℕ) {s : ℝ} (hs : Real.goldenRatio ≤ s) :
    layerVolume ℓ m s = layerVolume ℓ m Real.goldenRatio := by
  rw [layerVolume_def, layerVolume_def]; congr 2; ext p
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro hp
  have hlt := ((mem_TcalOpen_iff_verticalSection p).mp (omegaSet_subset_TcalOpen ℓ m hp)).2.1
  exact ⟨fun _ ↦ hlt.le, fun _ ↦ hlt.le.trans hs⟩

theorem layerVolume_const_of_two_le (ℓ m : ℕ) {s : ℝ} (hs : 2 ≤ s) :
    layerVolume ℓ m s = layerVolume ℓ m 2 := by
  have hphi_le : φ ≤ 2 := by
    rw [Real.goldenRatio]
    linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (5 : ℝ) < 3 ^ 2)]
  rw [layerVolume_eq_of_phi_le ℓ m (hphi_le.trans hs), layerVolume_eq_of_phi_le ℓ m hphi_le]

/-- `V_{ℓ, m}` is 1-Lipschitz on `ℝ`. -/
theorem layerVolume_lipschitz (ℓ m : ℕ) : LipschitzWith 1 (layerVolume ℓ m) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro s₁ s₂
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  wlog hle : s₁ ≤ s₂ generalizing s₁ s₂ with H
  · rw [abs_sub_comm, abs_sub_comm s₁]; exact H s₂ s₁ (le_of_not_ge hle)
  rw [abs_sub_comm, abs_sub_comm s₁, abs_of_nonneg (sub_nonneg.mpr (layerVolume_mono ℓ m hle)),
    abs_of_nonneg (sub_nonneg.mpr hle)]
  rcases le_or_gt s₂ 0 with hs₂ | hs₂
  · rw [layerVolume_eq_zero_of_nonpos (hle.trans hs₂), layerVolume_eq_zero_of_nonpos hs₂, sub_zero]
    linarith
  · have hsplit : MeasureTheory.volume {p ∈ omegaSet ℓ m | (LLimit p).1 ≤ s₂} =
        MeasureTheory.volume {p ∈ omegaSet ℓ m | (LLimit p).1 ≤ s₁} +
          ∫⁻ u in Set.Ioc (max s₁ 0) s₂,
            MeasureTheory.volume (verticalSection u ∩ phaseEvent ℓ m (thetaFn u)) := by
      rw [volume_omegaSet_slice_eq_lintegral_Ioc, volume_omegaSet_slice_eq_lintegral_Ioc]
      rcases le_or_gt s₁ 0 with hs₁ | hs₁
      · rw [Set.Ioc_eq_empty (not_lt.mpr hs₁), setLIntegral_empty, zero_add, max_eq_right hs₁]
      · rw [max_eq_left hs₁.le, ← lintegral_union measurableSet_Ioc
          (Set.Ioc_disjoint_Ioc_of_le le_rfl), Set.Ioc_union_Ioc_eq_Ioc hs₁.le hle]
    have hbd_en : (∫⁻ u in Set.Ioc (max s₁ 0) s₂,
        MeasureTheory.volume (verticalSection u ∩ phaseEvent ℓ m (thetaFn u))) ≤
        ENNReal.ofReal (s₂ - max s₁ 0) :=
      (lintegral_mono_ae (Filter.Eventually.of_forall fun u ↦
        volume_verticalSection_inter_le_one ℓ m u)).trans_eq
        (by rw [setLIntegral_const, one_mul, Real.volume_Ioc])
    have hbd := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd_en).trans_eq
      (ENNReal.toReal_ofReal (sub_nonneg.mpr (max_le hle hs₂.le)))
    rw [layerVolume_def, layerVolume_def, hsplit,
      ENNReal.toReal_add (volume_omegaSet_slice_ne_top ℓ m s₁)
        (hbd_en.trans_lt ENNReal.ofReal_lt_top).ne]
    linarith [le_max_left s₁ 0]

theorem layerVolume_continuous (ℓ m : ℕ) : Continuous (layerVolume ℓ m) :=
  (layerVolume_lipschitz ℓ m).continuous

end BasicProperties

/-! ### 4. Vertical-section partition and exact series-to-integral identity -/
section SeriesToIntegral

private lemma phi_zpow_add' (a b : ℤ) : φ ^ a * φ ^ b = φ ^ (a + b) :=
  (zpow_add₀ Real.goldenRatio_ne_zero a b).symm

private lemma one_add_phi_sq : 1 + φ ^ 2 = φ * √5 := by
  calc 1 + φ ^ 2 = φ * (φ + φ⁻¹) := by
        rw [mul_add, mul_inv_cancel₀ Real.goldenRatio_ne_zero, add_comm, ← sq]
    _ = φ * √5 := by rw [goldenRatio_add_inv_eq_sqrt5]

private lemma thetaFn_mul_neg_four {v : ℝ} (hv : 0 < v) (j : ℤ) :
    thetaFn (v * φ ^ (-(4 * j))) = thetaFn v := by
  rw [mul_comm, show -(4 * j) = 4 * (-j) by ring]; exact thetaFn_mul_phi_zpow_four (-j) hv

/-- Endpoint sequence `c_n(v) = φ ^ (-4 n - 2) * ξ(v) / √5` partitioning `(0, Θ(v))`. -/
private noncomputable def sectionCut (v : ℝ) (n : ℕ) : ℝ :=
  φ ^ (-4 * (n : ℤ) - 2) * thetaXi v / √5

private lemma sectionCut_pos {v : ℝ} (hv : 0 < v) (n : ℕ) : 0 < sectionCut v n := by
  have hxi : 0 < thetaXi v :=
    lt_of_lt_of_le (zpow_pos Real.goldenRatio_pos _) (thetaXi_mem_Ico hv).1
  unfold sectionCut; positivity [zpow_pos Real.goldenRatio_pos (-4 * (n : ℤ) - 2)]

private lemma sectionCut_strictAnti {v : ℝ} (hv : 0 < v) : StrictAnti (sectionCut v) := by
  intro m n hmn
  have hxi : 0 < thetaXi v :=
    lt_of_lt_of_le (zpow_pos Real.goldenRatio_pos _) (thetaXi_mem_Ico hv).1
  unfold sectionCut
  have hpow : φ ^ (-4 * (n : ℤ) - 2) < φ ^ (-4 * (m : ℤ) - 2) :=
    (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by omega)
  gcongr

private lemma sectionCut_zero_lt_thetaFn {v : ℝ} (hv : 0 < v) : sectionCut v 0 < thetaFn v := by
  have hmem := thetaXi_mem_Ico hv
  have hxi : 0 < thetaXi v := lt_of_lt_of_le (zpow_pos Real.goldenRatio_pos _) hmem.1
  have hsqrt : (0 : ℝ) < √5 := by positivity
  rw [thetaFn_def, lt_min_iff]; unfold sectionCut; simp only [Nat.cast_zero, mul_zero, zero_sub]
  refine ⟨?_, ?_⟩
  · have hlt : φ ^ (-2 : ℤ) < φ ^ 2 := by
      rw [show (φ ^ 2 : ℝ) = φ ^ (2 : ℤ) from (zpow_natCast φ 2).symm]
      exact (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num)
    gcongr
  · have hsum : (φ ^ (-2 : ℤ) + 1) / √5 = φ⁻¹ := by
      have hne := Real.goldenRatio_ne_zero; have hsq : φ ^ 2 ≠ 0 := pow_ne_zero 2 hne
      rw [show φ ^ (-2 : ℤ) = (φ ^ 2)⁻¹ by rw [zpow_neg, zpow_ofNat]]
      calc ((φ ^ 2)⁻¹ + 1) / √5 = (1 + φ ^ 2) / (φ ^ 2 * √5) := by field_simp
        _ = (φ * √5) / (φ ^ 2 * √5) := by rw [one_add_phi_sq]
        _ = φ⁻¹ := by field_simp
    have hprod : (φ ^ (-2 : ℤ) + 1) / √5 * thetaXi v < 1 := by
      rw [hsum]
      calc φ⁻¹ * thetaXi v < φ⁻¹ * φ := by gcongr; exact hmem.2
        _ = 1 := inv_mul_cancel₀ Real.goldenRatio_ne_zero
    linarith [show φ ^ (-2 : ℤ) * thetaXi v / √5 + thetaXi v / √5 =
      (φ ^ (-2 : ℤ) + 1) / √5 * thetaXi v by ring]

private lemma tendsto_sectionCut_zero (v : ℝ) : Tendsto (sectionCut v) atTop (𝓝 0) := by
  have heq : sectionCut v = fun n : ℕ ↦ (φ ^ (-2 : ℤ) * thetaXi v / √5) * (φ ^ (-4 : ℤ)) ^ n := by
    ext n; unfold sectionCut; rw [← zpow_natCast (φ ^ (-4 : ℤ)) n, ← zpow_mul]
    rw [show φ ^ (-4 * (n : ℤ) - 2) = φ ^ (-2 : ℤ) * φ ^ (-4 * (n : ℤ)) by
      rw [phi_zpow_add']; congr 1; ring]; ring
  rw [heq, show (0 : ℝ) = (φ ^ (-2 : ℤ) * thetaXi v / √5) * 0 by ring]
  refine Tendsto.const_mul _ (tendsto_pow_atTop_nhds_zero_of_lt_one
    (zpow_pos Real.goldenRatio_pos _).le ?_)
  rw [← zpow_zero φ]; exact (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num)

private lemma scale_eq_thetaXi {v : ℝ} (j : ℤ) :
    v * φ ^ (-(4 * j)) = φ ^ (-4 * (j + thetaShift v)) * thetaXi v := by
  rw [thetaXi_def]
  calc v * φ ^ (-(4 * j))
      = (φ ^ (-(4 * j)) * φ ^ (-(4 * thetaShift v))) * (φ ^ (4 * thetaShift v) * v) := by
          rw [mul_assoc, ← mul_assoc (φ ^ (-(4 * thetaShift v))), phi_zpow_add', neg_add_cancel,
            zpow_zero, one_mul, mul_comm]
    _ = φ ^ (-4 * (j + thetaShift v)) * (φ ^ (4 * thetaShift v) * v) := by
          rw [phi_zpow_add']; congr 2; ring

private lemma verticalSection_scale_eq_empty {v : ℝ} (hv : 0 < v) {j : ℤ}
    (hj : j < -thetaShift v) : verticalSection (v * φ ^ (-(4 * j))) = ∅ := by
  rw [verticalSection_of_not_mem]; rintro ⟨_, hlt⟩; rw [scale_eq_thetaXi j] at hlt
  have hpow : φ ^ (4 : ℤ) ≤ φ ^ (-4 * (j + thetaShift v)) :=
    (zpow_le_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by omega)
  have hge : φ ≤ φ ^ (-4 * (j + thetaShift v)) * thetaXi v := calc
    φ = φ ^ (4 : ℤ) * φ ^ (-3 : ℤ) := by rw [phi_zpow_add']; norm_num
    _ ≤ φ ^ (-4 * (j + thetaShift v)) * φ ^ (-3 : ℤ) :=
        mul_le_mul_of_nonneg_right hpow (zpow_pos Real.goldenRatio_pos _).le
    _ ≤ φ ^ (-4 * (j + thetaShift v)) * thetaXi v :=
        mul_le_mul_of_nonneg_left (thetaXi_mem_Ico hv).1 (zpow_pos Real.goldenRatio_pos _).le
  linarith

private lemma verticalSection_scale_eq_top {v : ℝ} (hv : 0 < v) :
    verticalSection (v * φ ^ (-(4 * (-thetaShift v)))) = Set.Ioo (sectionCut v 0) (thetaFn v) := by
  have hmem := thetaXi_mem_Ico hv
  have hxi : 0 < thetaXi v := lt_of_lt_of_le (zpow_pos Real.goldenRatio_pos _) hmem.1
  rw [show v * φ ^ (-(4 * (-thetaShift v))) = thetaXi v by rw [scale_eq_thetaXi]; simp,
    verticalSection_of_mem hxi hmem.2, thetaFn_def]
  unfold sectionCut; simp

private lemma verticalSection_scale_eq_step {v : ℝ} (hv : 0 < v) (n : ℕ) :
    verticalSection (v * φ ^ (-(4 * (-thetaShift v + (n + 1 : ℤ))))) =
      Set.Ioo (sectionCut v (n + 1)) (sectionCut v n) := by
  have hmem := thetaXi_mem_Ico hv
  have hxi : 0 < thetaXi v := lt_of_lt_of_le (zpow_pos Real.goldenRatio_pos _) hmem.1
  have hu_eq : v * φ ^ (-(4 * (-thetaShift v + (n + 1 : ℤ)))) =
      φ ^ (-4 * ((n + 1 : ℕ) : ℤ)) * thetaXi v := by
    rw [scale_eq_thetaXi]; congr 2; push_cast; ring
  set u := φ ^ (-4 * ((n + 1 : ℕ) : ℤ)) * thetaXi v
  have hu0 : 0 < u := mul_pos (zpow_pos Real.goldenRatio_pos _) hxi
  have hpow_le : φ ^ (-4 * ((n + 1 : ℕ) : ℤ)) ≤ φ ^ (-4 : ℤ) :=
    (zpow_le_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by omega)
  have hu_lt_inv : u < φ⁻¹ := calc
    u < φ ^ (-4 * ((n + 1 : ℕ) : ℤ)) * φ :=
        mul_lt_mul_of_pos_left hmem.2 (zpow_pos Real.goldenRatio_pos _)
    _ ≤ φ ^ (-4 : ℤ) * φ := mul_le_mul_of_nonneg_right hpow_le Real.goldenRatio_pos.le
    _ = φ ^ (-3 : ℤ) := by
        (conv_lhs => rhs; rw [← zpow_one φ]); rw [phi_zpow_add']; norm_num
    _ < φ⁻¹ := by
        rw [← zpow_neg_one]
        exact (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num)
  have huφ : u < φ :=
    hu_lt_inv.trans ((inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).trans Real.one_lt_goldenRatio)
  have hmin : min (φ ^ 2 * u / √5) (1 - u / √5) = φ ^ 2 * u / √5 := by
    refine min_eq_left ?_
    have hsqrt : (0 : ℝ) < √5 := by positivity
    have h2 : (1 + φ ^ 2) * u ≤ √5 := by
      rw [one_add_phi_sq]
      calc φ * √5 * u = √5 * (φ * u) := by ring
        _ ≤ √5 * (φ * φ⁻¹) := by gcongr
        _ = √5 := by rw [mul_inv_cancel₀ Real.goldenRatio_ne_zero, mul_one]
    have h3 : φ ^ 2 * u / √5 + u / √5 ≤ 1 := by rw [← add_div, div_le_one hsqrt]; linarith
    linarith
  rw [hu_eq, verticalSection_of_mem hu0 huφ, hmin]
  have hlo : φ ^ (-2 : ℤ) * u / √5 = sectionCut v (n + 1) := by
    unfold sectionCut
    rw [show φ ^ (-2 : ℤ) * u = φ ^ (-4 * ((n + 1 : ℕ) : ℤ) - 2) * thetaXi v by
      dsimp only [u]; rw [← mul_assoc, phi_zpow_add']; congr 2; push_cast; ring]
  have hhi : φ ^ 2 * u / √5 = sectionCut v n := by
    unfold sectionCut
    rw [show φ ^ 2 * u = φ ^ (-4 * (n : ℤ) - 2) * thetaXi v by
      dsimp only [u]
      rw [show (φ ^ 2 : ℝ) = φ ^ (2 : ℤ) from (zpow_natCast φ 2).symm, ← mul_assoc, phi_zpow_add']
      congr 2; push_cast; ring]
  rw [hlo, hhi]

/-- For fixed `v > 0`, the rescaled vertical sections `J(v φ^{-4 j})` (`j ∈ ℤ`) are pairwise
disjoint. -/
theorem verticalSection_scale_pairwiseDisjoint {v : ℝ} (hv : 0 < v) :
    Pairwise (Disjoint on fun j : ℤ ↦ verticalSection (v * Real.goldenRatio ^ (-(4 * j)))) := by
  intro j₁ j₂ hne
  wlog hlt : j₁ < j₂ generalizing j₁ j₂ with H
  · exact (H hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)).symm
  change Disjoint (verticalSection (v * φ ^ (-(4 * j₁)))) (verticalSection (v * φ ^ (-(4 * j₂))))
  by_cases h1 : j₁ < -thetaShift v
  · rw [verticalSection_scale_eq_empty hv h1]; exact disjoint_bot_left
  · push Not at h1
    let n₁ : ℕ := (j₁ + thetaShift v).toNat; let n₂ : ℕ := (j₂ + thetaShift v).toNat
    have hj₁ : j₁ = -thetaShift v + (n₁ : ℤ) := by omega
    have hj₂ : j₂ = -thetaShift v + (n₂ : ℤ) := by omega
    obtain ⟨m₂, hm₂⟩ : ∃ m₂ : ℕ, n₂ = m₂ + 1 := ⟨n₂ - 1, by omega⟩
    have h2_eq : verticalSection (v * φ ^ (-(4 * j₂))) =
        Set.Ioo (sectionCut v (m₂ + 1)) (sectionCut v m₂) := by
      rw [hj₂, hm₂]; push_cast; exact verticalSection_scale_eq_step hv m₂
    rw [h2_eq, Set.disjoint_left]; intro z hz1 hz2
    have hlo : sectionCut v n₁ < z := by
      rcases eq_or_ne n₁ 0 with hn1 | hn1
      · rw [hj₁, hn1, Nat.cast_zero, add_zero, verticalSection_scale_eq_top hv] at hz1
        rw [hn1]; exact hz1.1
      · obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℕ, n₁ = m₁ + 1 := ⟨n₁ - 1, by omega⟩
        rw [hj₁, hm₁] at hz1; push_cast at hz1
        rw [verticalSection_scale_eq_step hv m₁] at hz1; rw [hm₁]; exact hz1.1
    linarith [hz2.2, (sectionCut_strictAnti hv).antitone (show n₁ ≤ m₂ by omega)]

/-- For fixed `v > 0`, the union of the rescaled vertical sections lies inside `(0, Θ(v))`. -/
theorem iUnion_verticalSection_scale_subset {v : ℝ} (hv : 0 < v) :
    (⋃ j : ℤ, verticalSection (v * Real.goldenRatio ^ (-(4 * j)))) ⊆ Set.Ioo 0 (thetaFn v) := by
  refine Set.iUnion_subset fun j ↦ ?_
  by_cases hj : j < -thetaShift v
  · rw [verticalSection_scale_eq_empty hv hj]; exact Set.empty_subset _
  · push Not at hj
    let n : ℕ := (j + thetaShift v).toNat
    have hjeq : j = -thetaShift v + (n : ℤ) := by omega
    rcases eq_or_ne n 0 with hn | hn
    · rw [hjeq, hn, Nat.cast_zero, add_zero, verticalSection_scale_eq_top hv]
      exact Set.Ioo_subset_Ioo_left (sectionCut_pos hv 0).le
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hjeq, hm]; push_cast; rw [verticalSection_scale_eq_step hv m]
      exact Set.Ioo_subset_Ioo (sectionCut_pos hv (m + 1)).le
        (((sectionCut_strictAnti hv).antitone (Nat.zero_le m)).trans
          (sectionCut_zero_lt_thetaFn hv).le)

/-- For fixed `v > 0`, `(0, Θ(v)) \ ⋃_{j ∈ ℤ} J(v φ^{-4 j})` is countable. -/
theorem countable_Ioo_sdiff_iUnion_verticalSection_scale {v : ℝ} (hv : 0 < v) :
    (Set.Ioo 0 (thetaFn v) \
      ⋃ j : ℤ, verticalSection (v * Real.goldenRatio ^ (-(4 * j)))).Countable := by
  classical
  refine (Set.countable_range (sectionCut v)).mono ?_
  intro z ⟨⟨hz0, hzθ⟩, hnot⟩
  have hex : ∃ n : ℕ, sectionCut v n < z :=
    ((tendsto_sectionCut_zero v).eventually (gt_mem_nhds hz0)).exists
  let n := Nat.find hex
  have hn_lt : sectionCut v n < z := Nat.find_spec hex
  cases h : n with
  | zero =>
    exfalso; apply hnot; refine Set.mem_iUnion.mpr ⟨-thetaShift v, ?_⟩
    rw [verticalSection_scale_eq_top hv]; exact ⟨h ▸ hn_lt, hzθ⟩
  | succ m =>
    have hm_le : z ≤ sectionCut v m := not_lt.mp (Nat.find_min hex (by omega))
    rcases hm_le.eq_or_lt with rfl | hm_lt
    · exact ⟨m, rfl⟩
    · exfalso; apply hnot; refine Set.mem_iUnion.mpr ⟨-thetaShift v + (m + 1 : ℤ), ?_⟩
      rw [verticalSection_scale_eq_step hv m]; exact ⟨h ▸ hn_lt, hm_lt⟩

/-- Partition identity on vertical slices: for `v > 0`,
`∑_{j ∈ ℤ} vol(J(v φ^{-4 j}) ∩ E_{ℓ, m}(Θ(v))) = vol(E_{ℓ, m}(Θ(v)))`. -/
theorem tsum_volume_verticalSection_inter_phaseEvent (ℓ m : ℕ) {v : ℝ} (hv : 0 < v) :
    (∑' j : ℤ,
      MeasureTheory.volume
        (verticalSection (v * Real.goldenRatio ^ (-(4 * j))) ∩ phaseEvent ℓ m (thetaFn v))) =
      MeasureTheory.volume (phaseEvent ℓ m (thetaFn v)) := by
  let A : ℤ → Set ℝ := fun j ↦ verticalSection (v * φ ^ (-(4 * j)))
  let S : Set ℝ := phaseEvent ℓ m (thetaFn v)
  have hdisj : Pairwise (Disjoint on fun j : ℤ ↦ A j ∩ S) :=
    fun i j hij ↦ (verticalSection_scale_pairwiseDisjoint hv hij).mono
      Set.inter_subset_left Set.inter_subset_left
  rw [← measure_iUnion hdisj fun _ ↦ (measurableSet_verticalSection _).inter
    (measurableSet_phaseEvent ℓ m _), ← Set.iUnion_inter]
  have hsdiff_sub : S \ ((⋃ j : ℤ, A j) ∩ S) ⊆
      ({(0 : ℝ)} ∪ (Set.Ioo 0 (thetaFn v) \ ⋃ j : ℤ, A j)) := by
    intro z ⟨hzS, hnot⟩
    have h0 := (mem_phaseEvent_iff.mp hzS).1; rw [mem_rotInterval_iff] at h0
    have hfr : Int.fract (z + (0 : ℕ) * φ⁻¹) = z := by simpa using Int.fract_eq_self.mpr h0.1
    rcases h0.1.1.eq_or_lt with rfl | hzpos
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨hzpos, hfr ▸ h0.2⟩, fun hzU ↦ hnot ⟨hzU, hzS⟩⟩
  have hnull : MeasureTheory.volume (S \ ((⋃ j : ℤ, A j) ∩ S)) = 0 :=
    measure_mono_null hsdiff_sub (by
      simpa only [A] using
        ((Set.countable_singleton (0 : ℝ)).union
          (countable_Ioo_sdiff_iUnion_verticalSection_scale hv)).measure_zero MeasureTheory.volume)
  refine le_antisymm (measure_mono Set.inter_subset_right) ?_
  calc MeasureTheory.volume S
      ≤ MeasureTheory.volume (((⋃ j : ℤ, A j) ∩ S) ∪ (S \ ((⋃ j : ℤ, A j) ∩ S))) :=
        measure_mono fun z hz ↦ by by_cases h : z ∈ (⋃ j : ℤ, A j) ∩ S <;> tauto
    _ ≤ MeasureTheory.volume ((⋃ j : ℤ, A j) ∩ S) +
          MeasureTheory.volume (S \ ((⋃ j : ℤ, A j) ∩ S)) := measure_union_le _ _
    _ = MeasureTheory.volume ((⋃ j : ℤ, A j) ∩ S) := by rw [hnull, add_zero]

private lemma ofReal_phi_zpow_mul_volume_slice (ℓ m : ℕ) (lam : ℝ) (j : ℤ) :
    ENNReal.ofReal (φ ^ (4 * j)) *
        MeasureTheory.volume {p ∈ omegaSet ℓ m | (LLimit p).1 ≤ lam * φ ^ (-(4 * j))} =
      ∫⁻ v in Set.Ioc (0 : ℝ) lam,
        MeasureTheory.volume
          (verticalSection (v * φ ^ (-(4 * j))) ∩ phaseEvent ℓ m (thetaFn v)) := by
  set c : ℝ := φ ^ (4 * j)
  have hc_pos : 0 < c := zpow_pos Real.goldenRatio_pos _
  have hcinv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
  have hcinv_eq : c⁻¹ = φ ^ (-(4 * j)) := (zpow_neg φ (4 * j)).symm
  rw [volume_omegaSet_slice_eq_lintegral_Ioc, ← lintegral_indicator measurableSet_Ioc]
  let g : ℝ → ENNReal := fun u ↦
    (Set.Ioc (0 : ℝ) (lam * φ ^ (-(4 * j)))).indicator
      (fun u ↦ MeasureTheory.volume (verticalSection u ∩ phaseEvent ℓ m (thetaFn u))) u
  have hl : ∫⁻ u, g u ∂(Measure.map (c⁻¹ * ·) MeasureTheory.volume) =
      ∫⁻ v, g (c⁻¹ * v) ∂MeasureTheory.volume :=
    lintegral_map ((measurable_section_volume ℓ m).indicator measurableSet_Ioc)
      (measurable_const.mul measurable_id)
  rw [Real.map_volume_mul_left hcinv_pos.ne', inv_inv, abs_of_pos hc_pos,
    lintegral_smul_measure, smul_eq_mul] at hl
  rw [show ENNReal.ofReal c * ∫⁻ u, g u ∂MeasureTheory.volume =
    ∫⁻ v, g (c⁻¹ * v) ∂MeasureTheory.volume from hl, ← lintegral_indicator measurableSet_Ioc]
  congr 1; ext v
  by_cases hv : v ∈ Set.Ioc (0 : ℝ) lam
  · have hcv : c⁻¹ * v ∈ Set.Ioc (0 : ℝ) (lam * φ ^ (-(4 * j))) := by
      rw [Set.mem_Ioc, ← hcinv_eq, mul_comm lam c⁻¹]
      exact ⟨mul_pos hcinv_pos hv.1, mul_le_mul_of_nonneg_left hv.2 hcinv_pos.le⟩
    rw [Set.indicator_of_mem hv]; dsimp only [g]
    rw [Set.indicator_of_mem hcv, hcinv_eq, mul_comm (φ ^ (-(4 * j))) v,
      thetaFn_mul_neg_four hv.1 j]
  · have hcv : c⁻¹ * v ∉ Set.Ioc (0 : ℝ) (lam * φ ^ (-(4 * j))) := by
      intro hmem; apply hv; rw [Set.mem_Ioc, ← hcinv_eq, mul_comm lam c⁻¹] at hmem
      exact ⟨(mul_pos_iff_of_pos_left hcinv_pos).mp hmem.1,
        (mul_le_mul_iff_right₀ hcinv_pos).mp (by linarith [hmem.2])⟩
    rw [Set.indicator_of_notMem hv]; dsimp only [g]; rw [Set.indicator_of_notMem hcv]

private lemma tsum_ofReal_layerVolume_eq_lintegral (ℓ m : ℕ) (lam : ℝ) :
    (∑' j : ℤ, ENNReal.ofReal (φ ^ (4 * j) * layerVolume ℓ m (lam * φ ^ (-(4 * j))))) =
      ∫⁻ v in Set.Ioc (0 : ℝ) lam, ENNReal.ofReal (phaseIntegrand ℓ m v) := by
  have hterm : ∀ j : ℤ,
      ENNReal.ofReal (φ ^ (4 * j) * layerVolume ℓ m (lam * φ ^ (-(4 * j)))) =
        ∫⁻ v in Set.Ioc (0 : ℝ) lam,
          MeasureTheory.volume
            (verticalSection (v * φ ^ (-(4 * j))) ∩ phaseEvent ℓ m (thetaFn v)) := fun j ↦ by
    rw [ENNReal.ofReal_mul (zpow_pos Real.goldenRatio_pos _).le, layerVolume_def,
      ENNReal.ofReal_toReal (volume_omegaSet_slice_ne_top ℓ m _),
      ofReal_phi_zpow_mul_volume_slice ℓ m lam j]
  simp_rw [hterm]
  have hmeas_j : ∀ j : ℤ, AEMeasurable
      (fun v : ℝ ↦ MeasureTheory.volume
        (verticalSection (v * φ ^ (-(4 * j))) ∩ phaseEvent ℓ m (thetaFn v)))
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) lam)) := fun j ↦ by
    refine ((measurable_section_volume ℓ m).comp
      (measurable_id.mul_const (φ ^ (-(4 * j))))).aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    dsimp only [Function.comp_apply, id_eq]; rw [thetaFn_mul_neg_four hv.1 j]
  rw [← lintegral_tsum hmeas_j]
  refine setLIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
  rw [tsum_volume_verticalSection_inter_phaseEvent ℓ m hv.1, phaseIntegrand_def, localDensity_def,
    ENNReal.ofReal_toReal (volume_phaseEvent_ne_top ℓ m _)]

/-- Summability of the rescaled layer-volume series `∑_{j ∈ ℤ} φ^{4 j} V_{ℓ, m}(λ φ^{-4 j})`. -/
theorem summable_layerVolume_scale (ℓ m : ℕ) {lam : ℝ} (_hlam : 0 < lam) :
    Summable (fun j : ℤ ↦
      Real.goldenRatio ^ (4 * j) * layerVolume ℓ m (lam * Real.goldenRatio ^ (-(4 * j)))) := by
  have hne : (∑' j : ℤ,
      ENNReal.ofReal (φ ^ (4 * j) * layerVolume ℓ m (lam * φ ^ (-(4 * j))))) ≠ ⊤ := by
    rw [tsum_ofReal_layerVolume_eq_lintegral ℓ m lam]
    refine ne_of_lt ((lintegral_mono_ae (Filter.Eventually.of_forall fun v ↦
      ENNReal.ofReal_le_one.mpr (phaseIntegrand_le_one ℓ m v))).trans_lt ?_)
    rw [setLIntegral_const, one_mul, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  exact (ENNReal.summable_toReal hne).congr fun j ↦
    ENNReal.toReal_ofReal (mul_nonneg (zpow_pos Real.goldenRatio_pos _).le
      (layerVolume_nonneg ℓ m _))

/-- Exact series-to-integral identity
`∑_{j ∈ ℤ} φ^{4 j} V_{ℓ, m}(λ φ^{-4 j}) = ∫_0^λ f_{ℓ, m}(v) dv`. -/
theorem tsum_layerVolume_eq_integral (ℓ m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (∑' j : ℤ,
      Real.goldenRatio ^ (4 * j) * layerVolume ℓ m (lam * Real.goldenRatio ^ (-(4 * j)))) =
      ∫ v in (0 : ℝ)..lam, phaseIntegrand ℓ m v := by
  have htoReal : (∑' j : ℤ,
      ENNReal.ofReal (φ ^ (4 * j) * layerVolume ℓ m (lam * φ ^ (-(4 * j))))).toReal =
      ∑' j : ℤ, φ ^ (4 * j) * layerVolume ℓ m (lam * φ ^ (-(4 * j))) := by
    rw [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top]
    congr 1; ext j
    exact ENNReal.toReal_ofReal (mul_nonneg (zpow_pos Real.goldenRatio_pos _).le
      (layerVolume_nonneg ℓ m _))
  rw [← htoReal, tsum_ofReal_layerVolume_eq_lintegral ℓ m lam,
    intervalIntegral.integral_of_le hlam.le,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun v ↦ phaseIntegrand_nonneg ℓ m v)
      (((phaseIntegrand_continuousOn ℓ m).mono
        fun _ (hx : _ ∈ Set.Ioc (0 : ℝ) lam) ↦ hx.1).aestronglyMeasurable measurableSet_Ioc)]

/-- Phase-profile series identity
`∑_{j ∈ ℤ} φ^{4 j} V_{ℓ, m}(λ φ^{-4 j}) = λ P_{ℓ, m}(λ)`. -/
theorem tsum_layerVolume_eq_mul_phaseProfile (ℓ m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (∑' j : ℤ,
      Real.goldenRatio ^ (4 * j) * layerVolume ℓ m (lam * Real.goldenRatio ^ (-(4 * j)))) =
      lam * phaseProfile ℓ m lam := by
  rw [tsum_layerVolume_eq_integral ℓ m hlam, phaseProfile_def, ← mul_assoc,
    mul_one_div_cancel hlam.ne', one_mul]

end SeriesToIntegral

end Papers.arxiv_2608_19886
