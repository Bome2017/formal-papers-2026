module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn E. Hare, Franklin Mendivil, "The
   attainable almost sure large dimensions", arXiv:2604.09899, https://arxiv.org/abs/2604.09899.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.PhiDimension.Basic
public import Papers.arxiv_2604_09899.GFunctions

import PaperLib.Topology.MetricSpace.PhiDimension.Properties
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Range of Dimensions for Dependent Probabilities

This file formalizes Section 4 of Hare and Mendivil (`arXiv:2604.09899v1`), proving that on any
fixed random Moran IFS family `F : MoranIFSFamily 𝒜` (without assuming any pre-sorted order on the
contraction ratios `a(i, u)`), every value `d ∈ [D, ∞)` is attained as `supG M` and every value
`d ∈ (0, D]` is attained as `infGprime M` by a dependent-probability random Moran model
`M : RandomMoranModel 𝒜 (ProbSimplex F.K)` extending `F` whose random measure `moranMeasure M ω`
is almost surely locally doubling on its support.

## Main declarations

- `maxRatioIndex`, `minRatioIndex`: measurable selectors picking the
  minimal index maximizing or minimizing `F.ratio u j` at each `u : 𝒜`.
- `minLowerDimParam`: threshold parameter
  `-Real.log F.K / ∫ u, Real.log (F.ratio u (minRatioIndex F u)) ∂F.Q`.
- `dependentModelOfUniformLower`,
  `ae_isSupportDoubling_dependentModelOfUniformLower`,
  `ae_infinitePi_of_dependentModelOfUniformLower`: dependent-weight random Moran models
  with uniform positive weight lower bounds, almost sure support doubling, and measure-preserving
  pullback to `Measure.infinitePi (fun _ : ℕ ↦ F.Q)`.
- `gibbsWeight`, `gibbsModel`, `gibbsDimCurve`,
  `supG_gibbsModel_eq`, `infGprime_gibbsModel_eq`,
  `tendsto_gibbsDimCurve_atTop`: power-law dependent probability models
  `p_t(u, j) = a(j, u)^t / ∑ i, a(i, u)^t` and exact formulas for `supG` and `infGprime`.
- `biasedWeight`, `biasedModel`,
  `infGprime_biasedModel_minRatioIndex`,
  `supG_biasedModel_equicontractive`: selector-biased dependent probability models
  attaining `(0, minLowerDimParam]` and the equicontractive `[D, ∞)` range.
- `exists_dependentModel_supG_eq`, `exists_dependentModel_infGprime_eq`,
  `sInf_dependent_supG_eq_hausdorffDimParam`,
  `sSup_dependent_infGprime_eq_hausdorffDimParam`,
  `phiDimSet_moranSet_eq_of_measure_eq`: full attainment of `[D, ∞)` and `(0, D]` with
  support-doubling measures, variational extrema at `D`, and set-dimension pinch lemma.

## Source correspondence

Formalizes Section 4 (`\label{sec:range}`, `\label{eq:UpperP}`, `\label{thm:upper_dependent}`,
`\label{thm:lower_dependent}`, `\label{cor:asdimF}`) of
`RangeLargeDimFunc_arxiv.tex` (`arXiv:2604.09899v1`).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Metric Set

namespace Papers.arxiv_2604_09899

/-! ### Measurable argmax and argmin of contraction ratios -/

section RatioSelectors

variable {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)

lemma exists_max_ratio (u : 𝒜) :
    ∃ i : Fin F.K, ∀ j : Fin F.K, F.ratio u j ≤ F.ratio u i := by
  have hne : (Finset.univ : Finset (Fin F.K)).Nonempty := ⟨⟨0, F.K_pos⟩, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ (F.ratio u) hne with ⟨i, _, hi⟩
  exact ⟨i, fun j ↦ hi j (Finset.mem_univ j)⟩

lemma exists_min_ratio (u : 𝒜) :
    ∃ i : Fin F.K, ∀ j : Fin F.K, F.ratio u i ≤ F.ratio u j := by
  have hne : (Finset.univ : Finset (Fin F.K)).Nonempty := ⟨⟨0, F.K_pos⟩, Finset.mem_univ _⟩
  rcases Finset.exists_min_image Finset.univ (F.ratio u) hne with ⟨i, _, hi⟩
  exact ⟨i, fun j ↦ hi j (Finset.mem_univ j)⟩

/-- Minimal index in `Fin F.K` maximizing the contraction ratio `F.ratio u j` at `u : 𝒜`. -/
noncomputable def maxRatioIndex (u : 𝒜) : Fin F.K := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < F.K, ∀ j : Fin F.K, F.ratio u j ≤ F.ratio u ⟨k, hk⟩ := by
    rcases exists_max_ratio F u with ⟨i, hi⟩; exact ⟨i.1, i.2, hi⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1⟩

/-- Minimal index in `Fin F.K` minimizing the contraction ratio `F.ratio u j` at `u : 𝒜`. -/
noncomputable def minRatioIndex (u : 𝒜) : Fin F.K := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < F.K, ∀ j : Fin F.K, F.ratio u ⟨k, hk⟩ ≤ F.ratio u j := by
    rcases exists_min_ratio F u with ⟨i, hi⟩; exact ⟨i.1, i.2, hi⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1⟩

lemma ratio_le_maxRatioIndex (u : 𝒜) (j : Fin F.K) :
    F.ratio u j ≤ F.ratio u (maxRatioIndex F u) := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < F.K, ∀ l : Fin F.K, F.ratio u l ≤ F.ratio u ⟨k, hk⟩ := by
    rcases exists_max_ratio F u with ⟨i, hi⟩; exact ⟨i.1, i.2, hi⟩
  exact (Nat.find_spec hex).2 j

lemma maxRatioIndex_le_of_forall_le (u : 𝒜) {i : Fin F.K}
    (hi : ∀ j : Fin F.K, F.ratio u j ≤ F.ratio u i) :
    maxRatioIndex F u ≤ i := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < F.K, ∀ l : Fin F.K, F.ratio u l ≤ F.ratio u ⟨k, hk⟩ :=
    ⟨i.1, i.2, hi⟩
  exact Nat.find_min' hex ⟨i.2, hi⟩

lemma minRatioIndex_le_ratio (u : 𝒜) (j : Fin F.K) :
    F.ratio u (minRatioIndex F u) ≤ F.ratio u j := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < F.K, ∀ l : Fin F.K, F.ratio u ⟨k, hk⟩ ≤ F.ratio u l := by
    rcases exists_min_ratio F u with ⟨i, hi⟩; exact ⟨i.1, i.2, hi⟩
  exact (Nat.find_spec hex).2 j

lemma minRatioIndex_le_of_forall_ge (u : 𝒜) {i : Fin F.K}
    (hi : ∀ j : Fin F.K, F.ratio u i ≤ F.ratio u j) :
    minRatioIndex F u ≤ i := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < F.K, ∀ l : Fin F.K, F.ratio u ⟨k, hk⟩ ≤ F.ratio u l :=
    ⟨i.1, i.2, hi⟩
  exact Nat.find_min' hex ⟨i.2, hi⟩

lemma maxRatioIndex_eq_iff (u : 𝒜) (i : Fin F.K) :
    maxRatioIndex F u = i ↔
      (∀ j : Fin F.K, F.ratio u j ≤ F.ratio u i) ∧
      (∀ k : Fin F.K, k < i → F.ratio u k < F.ratio u i) := by
  constructor
  · rintro rfl
    refine ⟨ratio_le_maxRatioIndex F u, fun k hk ↦ ?_⟩
    refine lt_of_le_of_ne (ratio_le_maxRatioIndex F u k) fun heq ↦ ?_
    exact not_le_of_gt hk (maxRatioIndex_le_of_forall_le F u fun j ↦
      (ratio_le_maxRatioIndex F u j).trans_eq heq.symm)
  · rintro ⟨hi, hmin⟩
    apply le_antisymm (maxRatioIndex_le_of_forall_le F u hi)
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge (ratio_le_maxRatioIndex F u i) (hmin _ hlt)

lemma minRatioIndex_eq_iff (u : 𝒜) (i : Fin F.K) :
    minRatioIndex F u = i ↔
      (∀ j : Fin F.K, F.ratio u i ≤ F.ratio u j) ∧
      (∀ k : Fin F.K, k < i → F.ratio u i < F.ratio u k) := by
  constructor
  · rintro rfl
    refine ⟨minRatioIndex_le_ratio F u, fun k hk ↦ ?_⟩
    refine lt_of_le_of_ne (minRatioIndex_le_ratio F u k) fun heq ↦ ?_
    exact not_le_of_gt hk (minRatioIndex_le_of_forall_ge F u fun j ↦
      heq.symm.trans_le (minRatioIndex_le_ratio F u j))
  · rintro ⟨hi, hmin⟩
    apply le_antisymm (minRatioIndex_le_of_forall_ge F u hi)
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge (minRatioIndex_le_ratio F u i) (hmin _ hlt)

private lemma measurable_ratio_apply (j : Fin F.K) : Measurable (fun u ↦ F.ratio u j) := by
  simpa only [MoranIFSFamily.ratio_def] using F.measurable_ratio j

/-- Measurability of `maxRatioIndex F`. -/
lemma measurable_maxRatioIndex : Measurable (maxRatioIndex F) := by
  refine measurable_to_countable' fun i ↦ ?_
  have hset : maxRatioIndex F ⁻¹' {i} =
      (⋂ j : Fin F.K, { u | F.ratio u j ≤ F.ratio u i }) ∩
      (⋂ k : Fin F.K, ⋂ (_ : k < i), { u | F.ratio u k < F.ratio u i }) := by
    ext u; simp [maxRatioIndex_eq_iff]
  rw [hset]
  exact (MeasurableSet.iInter fun j ↦
      measurableSet_le (measurable_ratio_apply F j) (measurable_ratio_apply F i)).inter
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_ratio_apply F k) (measurable_ratio_apply F i))

/-- Measurability of `minRatioIndex F`. -/
lemma measurable_minRatioIndex : Measurable (minRatioIndex F) := by
  refine measurable_to_countable' fun i ↦ ?_
  have hset : minRatioIndex F ⁻¹' {i} =
      (⋂ j : Fin F.K, { u | F.ratio u i ≤ F.ratio u j }) ∩
      (⋂ k : Fin F.K, ⋂ (_ : k < i), { u | F.ratio u i < F.ratio u k }) := by
    ext u; simp [minRatioIndex_eq_iff]
  rw [hset]
  exact (MeasurableSet.iInter fun j ↦
      measurableSet_le (measurable_ratio_apply F i) (measurable_ratio_apply F j)).inter
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_ratio_apply F i) (measurable_ratio_apply F k))

private lemma measurable_select_ratio {χ : 𝒜 → Fin F.K} (hχ : Measurable χ) :
    Measurable (fun u ↦ F.ratio u (χ u)) := by
  have heq : (fun u ↦ F.ratio u (χ u)) =
      fun u ↦ ∑ i : Fin F.K, Set.indicator (χ ⁻¹' {i}) (fun v ↦ F.ratio v i) u := by
    ext u
    have hcongr : ∑ i : Fin F.K, Set.indicator (χ ⁻¹' {i}) (fun v ↦ F.ratio v i) u =
        ∑ i : Fin F.K, if χ u = i then F.ratio u i else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hx : χ u = i
      · rw [ite_eq_left hx, Set.indicator_of_mem (by simpa using hx)]
      · rw [ite_eq_right hx, Set.indicator_of_notMem (by simpa using hx)]
    rw [hcongr, Finset.sum_ite_eq]; simp
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_ratio_apply F i).indicator (hχ (measurableSet_singleton i))

lemma integrable_log_ratio_select {χ : 𝒜 → Fin F.K} (hχ : Measurable χ) :
    Integrable (fun u ↦ Real.log (F.ratio u (χ u))) F.Q := by
  refine Integrable.of_bound
    (Measurable.aestronglyMeasurable (Real.measurable_log.comp (measurable_select_ratio F hχ)))
    |Real.log F.A| (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs]; exact (F.abs_log_ratio_bounds u (χ u)).2

lemma integral_log_ratio_select_neg {χ : 𝒜 → Fin F.K} (hχ : Measurable χ) :
    ∫ u, Real.log (F.ratio u (χ u)) ∂F.Q < 0 := by
  calc ∫ u, Real.log (F.ratio u (χ u)) ∂F.Q
      ≤ ∫ _u, Real.log F.B ∂F.Q :=
        integral_mono (integrable_log_ratio_select F hχ) (integrable_const _) fun u ↦
          F.log_ratio_le_log_B u (χ u)
    _ = Real.log F.B := by simp
    _ < 0 := F.log_B_neg

/-- The threshold parameter `-Real.log F.K / ∫ u, Real.log (F.ratio u (minRatioIndex F u)) ∂F.Q`
appearing in the dependent lower-dimension decomposition. -/
noncomputable def minLowerDimParam : ℝ :=
  -Real.log F.K / ∫ u, Real.log (F.ratio u (minRatioIndex F u)) ∂F.Q

lemma minLowerDimParam_def :
    minLowerDimParam F =
      -Real.log F.K / ∫ u, Real.log (F.ratio u (minRatioIndex F u)) ∂F.Q := rfl

lemma minLowerDimParam_pos : 0 < minLowerDimParam F := by
  rw [minLowerDimParam_def]
  have hK : 0 < Real.log (F.K : ℝ) := by
    apply Real.log_pos; have : (2 : ℝ) ≤ (F.K : ℝ) := by exact_mod_cast F.two_le_K
    linarith
  exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hK)
    (integral_log_ratio_select_neg F (measurable_minRatioIndex F))

lemma minLowerDimParam_le_hausdorffDimParam :
    minLowerDimParam F ≤ hausdorffDimParam F := by
  let D := hausdorffDimParam F
  have hD_pos := hausdorffDimParam_pos F
  have hden := integral_log_ratio_select_neg F (measurable_minRatioIndex F)
  have hpt : ∀ u : 𝒜,
      Real.log (F.K : ℝ) + D * Real.log (F.ratio u (minRatioIndex F u)) ≤
        Real.log (∑ i : Fin F.K, F.ratio u i ^ D) := fun u ↦ by
    have hsum : (F.K : ℝ) * F.ratio u (minRatioIndex F u) ^ D ≤
        ∑ i : Fin F.K, F.ratio u i ^ D := by
      calc (F.K : ℝ) * F.ratio u (minRatioIndex F u) ^ D
          = ∑ _i : Fin F.K, F.ratio u (minRatioIndex F u) ^ D := by simp
        _ ≤ ∑ i : Fin F.K, F.ratio u i ^ D := Finset.sum_le_sum fun i _ ↦
            Real.rpow_le_rpow (F.ratio_pos u _).le (minRatioIndex_le_ratio F u i) hD_pos.le
    calc Real.log (F.K : ℝ) + D * Real.log (F.ratio u (minRatioIndex F u))
        = Real.log ((F.K : ℝ) * F.ratio u (minRatioIndex F u) ^ D) := by
          rw [Real.log_mul (Nat.cast_pos.mpr F.K_pos).ne'
            (Real.rpow_pos_of_pos (F.ratio_pos u _) D).ne',
            Real.log_rpow (F.ratio_pos u _)]
      _ ≤ _ := Real.log_le_log (mul_pos (Nat.cast_pos.mpr F.K_pos)
          (Real.rpow_pos_of_pos (F.ratio_pos u _) D)) hsum
  have hint_min := integrable_log_ratio_select F (measurable_minRatioIndex F)
  have hint_le : ∫ u, (Real.log (F.K : ℝ) + D * Real.log (F.ratio u (minRatioIndex F u))) ∂F.Q ≤
      hausdorffPressure F D := by
    rw [hausdorffPressure_def]
    exact integral_mono ((integrable_const _).add (hint_min.const_mul D))
      (integrable_log_sum_rpow_ratio F D) hpt
  rw [hausdorffPressure_hausdorffDimParam, integral_add (integrable_const _) (hint_min.const_mul D),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hint_le
  have hden_pos : 0 < -∫ u, Real.log (F.ratio u (minRatioIndex F u)) ∂F.Q := neg_pos.mpr hden
  rw [minLowerDimParam_def,
    show -Real.log (F.K : ℝ) / ∫ u, Real.log (F.ratio u (minRatioIndex F u)) ∂F.Q =
      Real.log (F.K : ℝ) / (-∫ u, Real.log (F.ratio u (minRatioIndex F u)) ∂F.Q) by
      rw [div_neg, neg_div],
    div_le_iff₀ hden_pos]
  linarith

end RatioSelectors

/-! ### Dependent models with uniformly bounded-below weights -/

section UniformLowerDependent

variable {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)

lemma neg_moment_of_uniform_lower {p : 𝒜 → Fin F.K → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hp_ge : ∀ u i, δ ≤ p u i) :
    ∃ t : ℝ, 0 < t ∧ ∀ i : Fin F.K, ∫⁻ u, (ENNReal.ofReal (p u i)) ^ (-t) ∂F.Q < ⊤ := by
  refine ⟨1, zero_lt_one, fun i ↦ ?_⟩
  have hle : ∀ u : 𝒜, (ENNReal.ofReal (p u i)) ^ (-1 : ℝ) ≤ (ENNReal.ofReal δ)⁻¹ := fun u ↦ by
    rw [ENNReal.rpow_neg_one]
    exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (hp_ge u i))
  calc ∫⁻ u, (ENNReal.ofReal (p u i)) ^ (-1 : ℝ) ∂F.Q
      ≤ ∫⁻ _u, (ENNReal.ofReal δ)⁻¹ ∂F.Q := lintegral_mono hle
    _ = (ENNReal.ofReal δ)⁻¹ := by rw [lintegral_const, measure_univ, mul_one]
    _ < ⊤ := ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hδ)

/-- Dependent-probability random Moran model constructed from measurable weights `p u i` with
sum `1` and a uniform positive lower bound `δ ≤ p u i`. -/
noncomputable def dependentModelOfUniformLower (p : 𝒜 → Fin F.K → ℝ)
    (hp_meas : ∀ i, Measurable (fun u ↦ p u i))
    (hp_sum : ∀ u, ∑ i : Fin F.K, p u i = 1)
    {δ : ℝ} (hδ : 0 < δ) (hp_ge : ∀ u i, δ ≤ p u i) :
    RandomMoranModel 𝒜 (ProbSimplex F.K) :=
  F.dependentWeightModel p hp_meas (fun u i ↦ le_trans hδ.le (hp_ge u i)) hp_sum
    (neg_moment_of_uniform_lower F hδ hp_ge)

@[simp]
lemma dependentModelOfUniformLower_toMoranIFSFamily (p : 𝒜 → Fin F.K → ℝ)
    (hp_meas : ∀ i, Measurable (fun u ↦ p u i))
    (hp_sum : ∀ u, ∑ i : Fin F.K, p u i = 1)
    {δ : ℝ} (hδ : 0 < δ) (hp_ge : ∀ u i, δ ≤ p u i) :
    (dependentModelOfUniformLower F p hp_meas hp_sum hδ hp_ge).toMoranIFSFamily = F := rfl

/-- Graph embedding `u ↦ (u, ⟨p u, ...⟩)` associated with uniformly bounded-below weights. -/
noncomputable def weightGraphMap (p : 𝒜 → Fin F.K → ℝ)
    (hp_sum : ∀ u, ∑ i : Fin F.K, p u i = 1)
    {δ : ℝ} (hδ : 0 < δ) (hp_ge : ∀ u i, δ ≤ p u i) (u : 𝒜) : 𝒜 × ProbSimplex F.K :=
  (u, ⟨p u, fun i ↦ le_trans hδ.le (hp_ge u i), hp_sum u⟩)

lemma measurable_weightGraphMap {p : 𝒜 → Fin F.K → ℝ}
    (hp_meas : ∀ i, Measurable (fun u ↦ p u i))
    (hp_sum : ∀ u, ∑ i : Fin F.K, p u i = 1)
    {δ : ℝ} (hδ : 0 < δ) (hp_ge : ∀ u i, δ ≤ p u i) :
    Measurable (weightGraphMap F p hp_sum hδ hp_ge) :=
  measurable_id.prodMk (Measurable.subtype_mk (measurable_pi_iff.mpr hp_meas))

lemma dependentModelOfUniformLower_P_eq (p : 𝒜 → Fin F.K → ℝ)
    (hp_meas : ∀ i, Measurable (fun u ↦ p u i))
    (hp_sum : ∀ u, ∑ i : Fin F.K, p u i = 1)
    {δ : ℝ} (hδ : 0 < δ) (hp_ge : ∀ u i, δ ≤ p u i) :
    (dependentModelOfUniformLower F p hp_meas hp_sum hδ hp_ge).P =
      F.Q.map (weightGraphMap F p hp_sum hδ hp_ge) :=
  F.dependentWeightModel_P_def _ _ _ _ _

/-- Almost surely under `(dependentModelOfUniformLower ...).prodMeasure`, the random Moran measure
is locally doubling on its support. -/
theorem ae_isSupportDoubling_dependentModelOfUniformLower (p : 𝒜 → Fin F.K → ℝ)
    (hp_meas : ∀ i, Measurable (fun u ↦ p u i))
    (hp_sum : ∀ u, ∑ i : Fin F.K, p u i = 1)
    {δ : ℝ} (hδ : 0 < δ) (hp_ge : ∀ u i, δ ≤ p u i) :
    ∀ᵐ ω ∂(dependentModelOfUniformLower F p hp_meas hp_sum hδ hp_ge).prodMeasure,
      Metric.IsSupportDoubling
        (moranMeasure (dependentModelOfUniformLower F p hp_meas hp_sum hδ hp_ge) ω) := by
  let M := dependentModelOfUniformLower F p hp_meas hp_sum hδ hp_ge
  let φ := weightGraphMap F p hp_sum hδ hp_ge
  have hφ : Measurable φ := measurable_weightGraphMap F hp_meas hp_sum hδ hp_ge
  have hae_P : ∀ᵐ q ∂M.P, ∀ i : Fin M.K, δ ≤ M.weight q.2 i := by
    let S : Set (𝒜 × ProbSimplex F.K) := { q | ∀ i : Fin F.K, δ ≤ q.2.1 i }
    have hS_meas : MeasurableSet S := by
      have hEq : S = ⋂ i : Fin F.K, { q : 𝒜 × ProbSimplex F.K | δ ≤ q.2.1 i } := by
        ext q; simp [S]
      rw [hEq]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const
        (((measurable_pi_apply i).comp measurable_subtype_coe).comp measurable_snd)
    have hcompl : M.P Sᶜ = 0 := by
      rw [dependentModelOfUniformLower_P_eq, Measure.map_apply hφ hS_meas.compl]
      have hpre : φ ⁻¹' Sᶜ = ∅ := by
        ext u; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
        exact fun i ↦ hp_ge u i
      rw [hpre, measure_empty]
    exact ae_iff.mpr hcompl
  have hae_prod : ∀ᵐ ω ∂M.prodMeasure, ∀ n (i : Fin M.K), δ ≤ M.weight (ω n).2 i :=
    ae_all_iff.mpr fun n ↦
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ M.P) n).quasiMeasurePreserving.ae hae_P
  filter_upwards [hae_prod] with ω hω
  rw [Metric.isSupportDoubling_iff]
  rcases isSupportDoubling_moranMeasure M ω ⟨δ, hδ, hω⟩ with ⟨D, hD, r₀, hr₀, hdoub⟩
  exact ⟨D, hD, r₀, hr₀, fun x hx r hr0 hr_lt ↦ hdoub x hx r hr0 hr_lt⟩

/-- Measure-preserving pullback from `(dependentModelOfUniformLower ...).prodMeasure` to
`Measure.infinitePi (fun _ : ℕ ↦ F.Q)` along the sequence graph section. -/
theorem ae_infinitePi_of_dependentModelOfUniformLower (p : 𝒜 → Fin F.K → ℝ)
    (hp_meas : ∀ i, Measurable (fun u ↦ p u i))
    (hp_sum : ∀ u, ∑ i : Fin F.K, p u i = 1)
    {δ : ℝ} (hδ : 0 < δ) (hp_ge : ∀ u i, δ ≤ p u i)
    {Pred : (ℕ → 𝒜) → Prop}
    (hae : ∀ᵐ ω ∂(dependentModelOfUniformLower F p hp_meas hp_sum hδ hp_ge).prodMeasure,
      Pred (Prod.fst ∘ ω)) :
    ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ ↦ F.Q), Pred u := by
  let M := dependentModelOfUniformLower F p hp_meas hp_sum hδ hp_ge
  let φ := weightGraphMap F p hp_sum hδ hp_ge
  have hφ_meas : Measurable φ := measurable_weightGraphMap F hp_meas hp_sum hδ hp_ge
  have hmp_pi : MeasurePreserving (fun (u : ℕ → 𝒜) (n : ℕ) ↦ φ (u n))
      (Measure.infinitePi (fun _ : ℕ ↦ F.Q)) M.prodMeasure :=
    ⟨measurable_pi_iff.mpr fun n ↦ hφ_meas.comp (measurable_pi_apply n), by
      rw [M.prodMeasure_def, Measure.infinitePi_map_pi (fun _ : ℕ ↦ F.Q) (fun _ : ℕ ↦ hφ_meas)]
      rfl⟩
  filter_upwards [hmp_pi.quasiMeasurePreserving.ae hae] with u hu
  exact hu

lemma integral_P_dependentModelOfUniformLower (p : 𝒜 → Fin F.K → ℝ)
    (hp_meas : ∀ i, Measurable (fun u ↦ p u i))
    (hp_sum : ∀ u, ∑ i : Fin F.K, p u i = 1)
    {δ : ℝ} (hδ : 0 < δ) (hp_ge : ∀ u i, δ ≤ p u i)
    {f : 𝒜 × ProbSimplex F.K → ℝ} (hf : Measurable f) :
    ∫ q, f q ∂(dependentModelOfUniformLower F p hp_meas hp_sum hδ hp_ge).P =
      ∫ u, f (weightGraphMap F p hp_sum hδ hp_ge u) ∂F.Q := by
  have hφ : Measurable (weightGraphMap F p hp_sum hδ hp_ge) :=
    measurable_weightGraphMap F hp_meas hp_sum hδ hp_ge
  rw [dependentModelOfUniformLower_P_eq,
    integral_map hφ.aemeasurable hf.aestronglyMeasurable]

end UniformLowerDependent

/-! ### Gibbs / power-law dependent models (`\label{eq:UpperP}`) -/

section GibbsModels

variable {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)

/-- Power-law probability weights `p_t(u, j) = a(j, u)^t / ∑ i, a(i, u)^t` for `t : ℝ`. -/
noncomputable def gibbsWeight (t : ℝ) (u : 𝒜) (j : Fin F.K) : ℝ :=
  F.ratio u j ^ t / ∑ i : Fin F.K, F.ratio u i ^ t

lemma gibbsWeight_def (t : ℝ) (u : 𝒜) (j : Fin F.K) :
    gibbsWeight F t u j = F.ratio u j ^ t / ∑ i : Fin F.K, F.ratio u i ^ t := rfl

lemma measurable_gibbsWeight (t : ℝ) (j : Fin F.K) :
    Measurable (fun u ↦ gibbsWeight F t u j) := by
  have hm : ∀ i : Fin F.K, Measurable (fun u ↦ F.ratio u i) := fun i ↦ by
    simpa only [MoranIFSFamily.ratio_def] using F.measurable_ratio i
  exact ((hm j).pow_const t).div
    (Finset.measurable_sum Finset.univ fun i _ ↦ (hm i).pow_const t)

lemma sum_gibbsWeight (t : ℝ) (u : 𝒜) : ∑ j : Fin F.K, gibbsWeight F t u j = 1 := by
  simp only [gibbsWeight_def, ← Finset.sum_div]
  exact div_self (sum_rpow_ratio_pos F u t).ne'

/-- Uniform positive lower bound for `gibbsWeight F t`. -/
noncomputable def gibbsLowerBound (t : ℝ) : ℝ :=
  F.A ^ |t| / ((F.K : ℝ) * F.A ^ (-|t|))

lemma gibbsLowerBound_pos (t : ℝ) : 0 < gibbsLowerBound F t :=
  div_pos (Real.rpow_pos_of_pos F.A_pos |t|)
    (mul_pos (Nat.cast_pos.mpr F.K_pos) (Real.rpow_pos_of_pos F.A_pos (-|t|)))

lemma gibbsLowerBound_le_gibbsWeight (t : ℝ) (u : 𝒜) (j : Fin F.K) :
    gibbsLowerBound F t ≤ gibbsWeight F t u j := by
  have hnum : F.A ^ |t| ≤ F.ratio u j ^ t :=
    le_trans (Real.rpow_le_rpow F.A_pos.le (F.A_le_ratio u j) (abs_nonneg t))
      (Real.rpow_le_rpow_of_exponent_ge (F.ratio_pos u j) (F.ratio_lt_one u j).le (le_abs_self t))
  have hden : ∑ i : Fin F.K, F.ratio u i ^ t ≤ (F.K : ℝ) * F.A ^ (-|t|) := by
    calc ∑ i : Fin F.K, F.ratio u i ^ t
        ≤ ∑ _i : Fin F.K, F.A ^ (-|t|) := Finset.sum_le_sum fun i _ ↦
          le_trans (Real.rpow_le_rpow_of_exponent_ge (F.ratio_pos u i) (F.ratio_lt_one u i).le
              (neg_abs_le t))
            (Real.rpow_le_rpow_of_nonpos F.A_pos (F.A_le_ratio u i)
              (neg_nonpos.mpr (abs_nonneg t)))
      _ = (F.K : ℝ) * F.A ^ (-|t|) := by simp
  exact div_le_div₀ (Real.rpow_pos_of_pos (F.ratio_pos u j) t).le hnum
    (sum_rpow_ratio_pos F u t) hden

/-- The dependent random Moran model on `F` with Gibbs weights `gibbsWeight F t`. -/
noncomputable def gibbsModel (t : ℝ) : RandomMoranModel 𝒜 (ProbSimplex F.K) :=
  dependentModelOfUniformLower F (gibbsWeight F t) (measurable_gibbsWeight F t)
    (sum_gibbsWeight F t) (gibbsLowerBound_pos F t) (gibbsLowerBound_le_gibbsWeight F t)

@[simp]
lemma gibbsModel_toMoranIFSFamily (t : ℝ) : (gibbsModel F t).toMoranIFSFamily = F := rfl

/-- Almost surely under `(gibbsModel F t).prodMeasure`, `moranMeasure (gibbsModel F t) ω` is
locally doubling on its support. -/
theorem ae_isSupportDoubling_gibbsModel (t : ℝ) :
    ∀ᵐ ω ∂(gibbsModel F t).prodMeasure,
      Metric.IsSupportDoubling (moranMeasure (gibbsModel F t) ω) :=
  ae_isSupportDoubling_dependentModelOfUniformLower F (gibbsWeight F t)
    (measurable_gibbsWeight F t) (sum_gibbsWeight F t)
    (gibbsLowerBound_pos F t) (gibbsLowerBound_le_gibbsWeight F t)

/-- Dimension curve `t ↦ t - hausdorffPressure F t / ∫ u, log (F.ratio u (minRatioIndex F u))`
achieved by `gibbsModel F t`. -/
noncomputable def gibbsDimCurve (t : ℝ) : ℝ :=
  t - hausdorffPressure F t / ∫ u, Real.log (F.ratio u (minRatioIndex F u)) ∂F.Q

lemma gibbsDimCurve_def (t : ℝ) :
    gibbsDimCurve F t =
      t - hausdorffPressure F t / ∫ u, Real.log (F.ratio u (minRatioIndex F u)) ∂F.Q := rfl

lemma continuous_gibbsDimCurve : Continuous (gibbsDimCurve F) := by
  have hEq : gibbsDimCurve F = fun t ↦
      t - hausdorffPressure F t / ∫ u, Real.log (F.ratio u (minRatioIndex F u)) ∂F.Q :=
    funext (gibbsDimCurve_def F)
  rw [hEq]
  exact continuous_id.sub ((continuous_hausdorffPressure F).div_const _)

lemma gibbsDimCurve_zero : gibbsDimCurve F 0 = minLowerDimParam F := by
  rw [gibbsDimCurve_def, hausdorffPressure_zero, minLowerDimParam_def, zero_sub, neg_div]

lemma gibbsDimCurve_hausdorffDimParam :
    gibbsDimCurve F (hausdorffDimParam F) = hausdorffDimParam F := by
  rw [gibbsDimCurve_def, hausdorffPressure_hausdorffDimParam, zero_div, sub_zero]

private lemma Hfunc_gibbsModel_eq (t : ℝ) {χ : 𝒜 × ProbSimplex F.K → Fin (gibbsModel F t).K}
    (hχ : Measurable χ) :
    let φ := weightGraphMap F (gibbsWeight F t) (sum_gibbsWeight F t)
      (gibbsLowerBound_pos F t) (gibbsLowerBound_le_gibbsWeight F t)
    Hfunc (gibbsModel F t) χ =
      t - hausdorffPressure F t / ∫ u, Real.log (F.ratio u (χ (φ u))) ∂F.Q := by
  intro φ
  have hφ : Measurable φ := measurable_weightGraphMap F (measurable_gibbsWeight F t)
    (sum_gibbsWeight F t) (gibbsLowerBound_pos F t) (gibbsLowerBound_le_gibbsWeight F t)
  have hm_num : Measurable (fun q ↦ Real.log ((gibbsModel F t).weight q.2 (χ q))) :=
    Real.measurable_log.comp (measurable_weight_comp (gibbsModel F t) hχ)
  have hm_den : Measurable (fun q ↦
      Real.log ((gibbsModel F t).toMoranIFSFamily.ratio q.1 (χ q))) :=
    Real.measurable_log.comp (measurable_ratio_comp (gibbsModel F t) hχ)
  have hnum_eq : ∫ q, Real.log ((gibbsModel F t).weight q.2 (χ q)) ∂(gibbsModel F t).P =
      t * (∫ u, Real.log (F.ratio u (χ (φ u))) ∂F.Q) - hausdorffPressure F t := by
    let sel : 𝒜 → Fin F.K := fun u ↦ χ (φ u)
    have hsel : Measurable sel := hχ.comp hφ
    have hP := integral_P_dependentModelOfUniformLower F (gibbsWeight F t)
      (measurable_gibbsWeight F t) (sum_gibbsWeight F t)
      (gibbsLowerBound_pos F t) (gibbsLowerBound_le_gibbsWeight F t) hm_num
    change ∫ q, Real.log ((gibbsModel F t).weight q.2 (χ q)) ∂(gibbsModel F t).P =
      ∫ u, Real.log (gibbsWeight F t u (sel u)) ∂F.Q at hP
    rw [hP]
    have hpt : (fun u ↦ Real.log (gibbsWeight F t u (sel u))) =
        fun u ↦ t * Real.log (F.ratio u (sel u)) -
          Real.log (∑ i : Fin F.K, F.ratio u i ^ t) := by
      ext u
      rw [gibbsWeight_def,
        Real.log_div (Real.rpow_pos_of_pos (F.ratio_pos u (sel u)) t).ne'
          (sum_rpow_ratio_pos F u t).ne',
        Real.log_rpow (F.ratio_pos u (sel u))]
    change ∫ u, Real.log (gibbsWeight F t u (sel u)) ∂F.Q =
      t * (∫ u, Real.log (F.ratio u (sel u)) ∂F.Q) - hausdorffPressure F t
    rw [hpt, integral_sub ((integrable_log_ratio_select F hsel).const_mul t)
      (integrable_log_sum_rpow_ratio F t), integral_const_mul, hausdorffPressure_def]
  have hden_eq :
      ∫ q, Real.log ((gibbsModel F t).toMoranIFSFamily.ratio q.1 (χ q)) ∂(gibbsModel F t).P =
        ∫ u, Real.log (F.ratio u (χ (φ u))) ∂F.Q :=
    integral_P_dependentModelOfUniformLower F (gibbsWeight F t)
      (measurable_gibbsWeight F t) (sum_gibbsWeight F t)
      (gibbsLowerBound_pos F t) (gibbsLowerBound_le_gibbsWeight F t) hm_den
  have hden_neg : ∫ u, Real.log (F.ratio u (χ (φ u))) ∂F.Q < 0 :=
    integral_log_ratio_select_neg F (hχ.comp hφ)
  rw [Hfunc_def, hnum_eq, hden_eq, sub_div, mul_div_cancel_right₀ t hden_neg.ne]

private lemma maxIndex_gibbsModel_zero {t : ℝ} (ht : 0 < t) (u : 𝒜) :
    let φ := weightGraphMap F (gibbsWeight F t) (sum_gibbsWeight F t)
      (gibbsLowerBound_pos F t) (gibbsLowerBound_le_gibbsWeight F t)
    maxIndex (gibbsModel F t) 0 (φ u) = minRatioIndex F u := by
  intro φ
  have hp : ∀ j : Fin (gibbsModel F t).K, 0 < (gibbsModel F t).weight (φ u).2 j := fun j ↦
    lt_of_lt_of_le (gibbsLowerBound_pos F t) (gibbsLowerBound_le_gibbsWeight F t u j)
  have hspec := maxIndex_spec (gibbsModel F t) 0 hp
  have hscore : ∀ j : Fin (gibbsModel F t).K,
      (gibbsModel F t).toMoranIFSFamily.ratio (φ u).1 j ^ (0 : ℝ) /
        (gibbsModel F t).weight (φ u).2 j =
        (∑ i : Fin F.K, F.ratio u i ^ t) / F.ratio u j ^ t := fun j ↦ by
    change F.ratio u j ^ (0 : ℝ) / (F.ratio u j ^ t / ∑ i : Fin F.K, F.ratio u i ^ t) = _
    rw [Real.rpow_zero, one_div_div]
  have hS_pos := sum_rpow_ratio_pos F u t
  have hmax_min : ∀ j : Fin (gibbsModel F t).K,
      (gibbsModel F t).toMoranIFSFamily.ratio (φ u).1 j ^ (0 : ℝ) /
        (gibbsModel F t).weight (φ u).2 j ≤
        (gibbsModel F t).toMoranIFSFamily.ratio (φ u).1 (minRatioIndex F u) ^ (0 : ℝ) /
          (gibbsModel F t).weight (φ u).2 (minRatioIndex F u) := fun j ↦ by
    rw [hscore j, hscore (minRatioIndex F u)]
    exact div_le_div_of_nonneg_left hS_pos.le
      (Real.rpow_pos_of_pos (F.ratio_pos u _) t)
      (Real.rpow_le_rpow (F.ratio_pos u _).le (minRatioIndex_le_ratio F u j) ht.le)
  apply le_antisymm (hspec.2 (minRatioIndex F u) hmax_min)
  refine minRatioIndex_le_of_forall_ge F u fun j ↦ ?_
  let m₀ : Fin F.K := maxIndex (gibbsModel F t) 0 (φ u)
  have hj := hspec.1 j
  rw [hscore j, hscore (maxIndex (gibbsModel F t) 0 (φ u))] at hj
  change (∑ i : Fin F.K, F.ratio u i ^ t) / F.ratio u j ^ t ≤
    (∑ i : Fin F.K, F.ratio u i ^ t) / F.ratio u m₀ ^ t at hj
  have hrpow : F.ratio u m₀ ^ t ≤ F.ratio u j ^ t := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (F.ratio_pos u j) t)
      (Real.rpow_pos_of_pos (F.ratio_pos u m₀) t)] at hj
    exact le_of_mul_le_mul_left hj hS_pos
  exact (Real.rpow_le_rpow_iff (F.ratio_pos u m₀).le (F.ratio_pos u j).le ht).mp hrpow

private lemma minIndex_gibbsModel_add_one (t : ℝ) (u : 𝒜) :
    let φ := weightGraphMap F (gibbsWeight F t) (sum_gibbsWeight F t)
      (gibbsLowerBound_pos F t) (gibbsLowerBound_le_gibbsWeight F t)
    minIndex (gibbsModel F t) (t + 1) (φ u) = minRatioIndex F u := by
  intro φ
  have hp : ∀ j : Fin (gibbsModel F t).K, 0 < (gibbsModel F t).weight (φ u).2 j := fun j ↦
    lt_of_lt_of_le (gibbsLowerBound_pos F t) (gibbsLowerBound_le_gibbsWeight F t u j)
  have hspec := minIndex_spec (gibbsModel F t) (t + 1) hp
  have hscore : ∀ j : Fin (gibbsModel F t).K,
      (gibbsModel F t).toMoranIFSFamily.ratio (φ u).1 j ^ (t + 1) /
        (gibbsModel F t).weight (φ u).2 j =
        (∑ i : Fin F.K, F.ratio u i ^ t) * F.ratio u j := fun j ↦ by
    change F.ratio u j ^ (t + 1) / (F.ratio u j ^ t / ∑ i : Fin F.K, F.ratio u i ^ t) = _
    rw [Real.rpow_add (F.ratio_pos u j), Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos (F.ratio_pos u j) t).ne']
  have hS_pos := sum_rpow_ratio_pos F u t
  have hmin_min : ∀ j : Fin (gibbsModel F t).K,
      (gibbsModel F t).toMoranIFSFamily.ratio (φ u).1 (minRatioIndex F u) ^ (t + 1) /
        (gibbsModel F t).weight (φ u).2 (minRatioIndex F u) ≤
      (gibbsModel F t).toMoranIFSFamily.ratio (φ u).1 j ^ (t + 1) /
        (gibbsModel F t).weight (φ u).2 j := fun j ↦ by
    rw [hscore (minRatioIndex F u), hscore j]
    exact mul_le_mul_of_nonneg_left (minRatioIndex_le_ratio F u j) hS_pos.le
  apply le_antisymm (hspec.2 (minRatioIndex F u) hmin_min)
  refine minRatioIndex_le_of_forall_ge F u fun j ↦ ?_
  have hj := hspec.1 j
  rw [hscore (minIndex (gibbsModel F t) (t + 1) (φ u)), hscore j] at hj
  exact le_of_mul_le_mul_left hj hS_pos

/-- For `t ≥ hausdorffDimParam F`, `supG (gibbsModel F t) = gibbsDimCurve F t`. -/
theorem supG_gibbsModel_eq {t : ℝ} (ht : hausdorffDimParam F ≤ t) :
    supG (gibbsModel F t) = gibbsDimCurve F t := by
  let φ := weightGraphMap F (gibbsWeight F t) (sum_gibbsWeight F t)
    (gibbsLowerBound_pos F t) (gibbsLowerBound_le_gibbsWeight F t)
  have ht_pos : 0 < t := lt_of_lt_of_le (hausdorffDimParam_pos F) ht
  have hP_nonpos : hausdorffPressure F t ≤ 0 := hausdorffPressure_nonpos_of_ge F ht
  apply le_antisymm
  · rw [supG_def]
    refine csSup_le ⟨Gfunc (gibbsModel F t) 0, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨θ, _, rfl⟩
    rw [← Hfunc_maxIndex, Hfunc_gibbsModel_eq F t (measurable_maxIndex (gibbsModel F t) θ),
      gibbsDimCurve_def]
    have hφ : Measurable φ := measurable_weightGraphMap F (measurable_gibbsWeight F t)
      (sum_gibbsWeight F t) (gibbsLowerBound_pos F t) (gibbsLowerBound_le_gibbsWeight F t)
    have hden_m :=
      integral_log_ratio_select_neg F ((measurable_maxIndex (gibbsModel F t) θ).comp hφ)
    have hden_le : ∫ u, Real.log (F.ratio u (minRatioIndex F u)) ∂F.Q ≤
        ∫ u, Real.log (F.ratio u (maxIndex (gibbsModel F t) θ (φ u))) ∂F.Q :=
      integral_mono (integrable_log_ratio_select F (measurable_minRatioIndex F))
        (integrable_log_ratio_select F ((measurable_maxIndex (gibbsModel F t) θ).comp hφ))
        fun u ↦ Real.log_le_log (F.ratio_pos u _) (minRatioIndex_le_ratio F u _)
    have hdiv : -hausdorffPressure F t / (-∫ u, Real.log (F.ratio u (minRatioIndex F u)) ∂F.Q) ≤
        -hausdorffPressure F t /
          (-∫ u, Real.log (F.ratio u (maxIndex (gibbsModel F t) θ (φ u))) ∂F.Q) :=
      div_le_div_of_nonneg_left (neg_nonneg.mpr hP_nonpos) (neg_pos.mpr hden_m) (neg_le_neg hden_le)
    rw [neg_div_neg_eq, neg_div_neg_eq] at hdiv
    linarith
  · have h0 : Gfunc (gibbsModel F t) 0 = gibbsDimCurve F t := by
      rw [← Hfunc_maxIndex, Hfunc_gibbsModel_eq F t (measurable_maxIndex (gibbsModel F t) 0),
        gibbsDimCurve_def]
      simp_rw [maxIndex_gibbsModel_zero F ht_pos]
    exact h0 ▸ Gfunc_le_supG (gibbsModel F t) le_rfl

/-- For `0 ≤ t ≤ hausdorffDimParam F`, `infGprime (gibbsModel F t) = gibbsDimCurve F t`. -/
theorem infGprime_gibbsModel_eq {t : ℝ} (ht0 : 0 ≤ t) (htD : t ≤ hausdorffDimParam F) :
    infGprime (gibbsModel F t) = gibbsDimCurve F t := by
  let φ := weightGraphMap F (gibbsWeight F t) (sum_gibbsWeight F t)
    (gibbsLowerBound_pos F t) (gibbsLowerBound_le_gibbsWeight F t)
  have hP_nonneg : 0 ≤ hausdorffPressure F t := hausdorffPressure_nonneg_of_le F htD
  apply le_antisymm
  · have ht1 : GprimeFunc (gibbsModel F t) (t + 1) = gibbsDimCurve F t := by
      rw [← Hfunc_minIndex,
        Hfunc_gibbsModel_eq F t (measurable_minIndex (gibbsModel F t) (t + 1)),
        gibbsDimCurve_def]
      simp_rw [minIndex_gibbsModel_add_one F t]
    exact ht1 ▸ infGprime_le_GprimeFunc (gibbsModel F t) (by linarith)
  · rw [infGprime_def]
    refine le_csInf ⟨GprimeFunc (gibbsModel F t) 0, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨θ, _, rfl⟩
    rw [← Hfunc_minIndex, Hfunc_gibbsModel_eq F t (measurable_minIndex (gibbsModel F t) θ),
      gibbsDimCurve_def]
    have hφ : Measurable φ := measurable_weightGraphMap F (measurable_gibbsWeight F t)
      (sum_gibbsWeight F t) (gibbsLowerBound_pos F t) (gibbsLowerBound_le_gibbsWeight F t)
    have hden_m :=
      integral_log_ratio_select_neg F ((measurable_minIndex (gibbsModel F t) θ).comp hφ)
    have hden_le : ∫ u, Real.log (F.ratio u (minRatioIndex F u)) ∂F.Q ≤
        ∫ u, Real.log (F.ratio u (minIndex (gibbsModel F t) θ (φ u))) ∂F.Q :=
      integral_mono (integrable_log_ratio_select F (measurable_minRatioIndex F))
        (integrable_log_ratio_select F ((measurable_minIndex (gibbsModel F t) θ).comp hφ))
        fun u ↦ Real.log_le_log (F.ratio_pos u _) (minRatioIndex_le_ratio F u _)
    have hdiv : hausdorffPressure F t / (-∫ u, Real.log (F.ratio u (minRatioIndex F u)) ∂F.Q) ≤
        hausdorffPressure F t /
          (-∫ u, Real.log (F.ratio u (minIndex (gibbsModel F t) θ (φ u))) ∂F.Q) :=
      div_le_div_of_nonneg_left hP_nonneg (neg_pos.mpr hden_m) (neg_le_neg hden_le)
    have hdiv' : -hausdorffPressure F t / ∫ u, Real.log (F.ratio u (minRatioIndex F u)) ∂F.Q ≤
        -hausdorffPressure F t /
          ∫ u, Real.log (F.ratio u (minIndex (gibbsModel F t) θ (φ u))) ∂F.Q := by
      simpa only [div_neg, neg_div] using hdiv
    linarith

lemma supG_gibbsModel_hausdorffDimParam :
    supG (gibbsModel F (hausdorffDimParam F)) = hausdorffDimParam F := by
  rw [supG_gibbsModel_eq F le_rfl, gibbsDimCurve_hausdorffDimParam]

lemma infGprime_gibbsModel_hausdorffDimParam :
    infGprime (gibbsModel F (hausdorffDimParam F)) = hausdorffDimParam F := by
  rw [infGprime_gibbsModel_eq F (hausdorffDimParam_nonneg F) le_rfl,
    gibbsDimCurve_hausdorffDimParam]

/-- When `F.ratio u (minRatioIndex F u) < F.ratio u (maxRatioIndex F u)` with positive
`F.Q`-probability, `gibbsDimCurve F t → +∞` as `t → +∞`. -/
theorem tendsto_gibbsDimCurve_atTop
    (hpos : 0 < F.Q { u | F.ratio u (minRatioIndex F u) < F.ratio u (maxRatioIndex F u) }) :
    Tendsto (gibbsDimCurve F) atTop atTop := by
  let a_min : 𝒜 → ℝ := fun u ↦ F.ratio u (minRatioIndex F u)
  let a_max : 𝒜 → ℝ := fun u ↦ F.ratio u (maxRatioIndex F u)
  have hm_min : Measurable a_min := measurable_select_ratio F (measurable_minRatioIndex F)
  have hm_max : Measurable a_max := measurable_select_ratio F (measurable_maxRatioIndex F)
  let E : ℕ → Set 𝒜 := fun n ↦ { u | (1 + 1 / ((n : ℝ) + 1)) * a_min u ≤ a_max u }
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    measurableSet_le (measurable_const.mul hm_min) hm_max
  have hE_mono : Monotone E := fun m n hmn u hu ↦ by
    have hu' : (1 + 1 / ((m : ℝ) + 1)) * a_min u ≤ a_max u := hu
    change (1 + 1 / ((n : ℝ) + 1)) * a_min u ≤ a_max u
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    have hpos_m : 0 ≤ a_min u := (F.ratio_pos u (minRatioIndex F u)).le
    nlinarith
  have hUnion : (⋃ n : ℕ, E n) = { u | a_min u < a_max u } := by
    ext u; simp only [mem_iUnion, Set.mem_ofPred_eq, E]
    constructor
    · rintro ⟨n, hn⟩
      have hpos_m : 0 < a_min u := F.ratio_pos u _
      have h1 : 0 < (1 / ((n : ℝ) + 1)) * a_min u := mul_pos (by positivity) hpos_m
      linarith
    · intro hlt
      have hpos_m : 0 < a_min u := F.ratio_pos u _
      rcases exists_nat_one_div_lt (div_pos (sub_pos.mpr hlt) hpos_m) with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have hmul := (lt_div_iff₀ hpos_m).mp hn
      linarith
  have htend : Tendsto (fun n ↦ F.Q (E n)) atTop (𝓝 (F.Q (⋃ n : ℕ, E n))) :=
    tendsto_measure_iUnion_atTop hE_mono
  rw [hUnion] at htend
  rcases (htend.eventually (Ioi_mem_nhds hpos)).exists with ⟨n, hn⟩
  let δ : ℝ := 1 / ((n : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  let S : Set 𝒜 := E n
  have hS_meas : MeasurableSet S := hE_meas n
  have hQS_pos : 0 < F.Q.real S :=
    ENNReal.toReal_pos hn.ne' (measure_ne_top F.Q S)
  let L_neg : ℝ := -∫ u, Real.log (a_min u) ∂F.Q
  have hL_neg_val : ∫ u, Real.log (a_min u) ∂F.Q < 0 :=
    integral_log_ratio_select_neg F (measurable_minRatioIndex F)
  have hL_pos : 0 < L_neg := neg_pos.mpr hL_neg_val
  let slope : ℝ := Real.log (1 + δ) * F.Q.real S / L_neg
  have hslope_pos : 0 < slope :=
    div_pos (mul_pos (Real.log_pos (by linarith)) hQS_pos) hL_pos
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop' hslope_pos)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hpt : (fun u ↦ Real.log (∑ i : Fin F.K, (F.ratio u i / a_min u) ^ t)) =
      fun u ↦ Real.log (∑ i : Fin F.K, F.ratio u i ^ t) - t * Real.log (a_min u) := by
    ext u
    have hm_pos : 0 < a_min u := F.ratio_pos u _
    have hdiv_sum : ∑ i : Fin F.K, (F.ratio u i / a_min u) ^ t =
        (∑ i : Fin F.K, F.ratio u i ^ t) / a_min u ^ t := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ Real.div_rpow (F.ratio_pos u i).le hm_pos.le t
    rw [hdiv_sum, Real.log_div (sum_rpow_ratio_pos F u t).ne'
      (Real.rpow_pos_of_pos hm_pos t).ne', Real.log_rpow hm_pos]
  have hcurve_eq : gibbsDimCurve F t =
      (∫ u, Real.log (∑ i : Fin F.K, (F.ratio u i / a_min u) ^ t) ∂F.Q) / L_neg := by
    rw [hpt, integral_sub (integrable_log_sum_rpow_ratio F t)
      ((integrable_log_ratio_select F (measurable_minRatioIndex F)).const_mul t),
      integral_const_mul, ← hausdorffPressure_def, gibbsDimCurve_def]
    change t - hausdorffPressure F t / ∫ u, Real.log (a_min u) ∂F.Q =
      (hausdorffPressure F t - t * ∫ u, Real.log (a_min u) ∂F.Q) / (-∫ u, Real.log (a_min u) ∂F.Q)
    field_simp [hL_neg_val.ne]
    ring
  rw [hcurve_eq]
  have hint_diff : Integrable
      (fun u ↦ Real.log (∑ i : Fin F.K, (F.ratio u i / a_min u) ^ t)) F.Q := by
    rw [hpt]
    exact (integrable_log_sum_rpow_ratio F t).sub
      ((integrable_log_ratio_select F (measurable_minRatioIndex F)).const_mul t)
  have hge_ind : ∀ u : 𝒜,
      S.indicator (fun _ ↦ t * Real.log (1 + δ)) u ≤
        Real.log (∑ i : Fin F.K, (F.ratio u i / a_min u) ^ t) := fun u ↦ by
    have hm_pos : 0 < a_min u := F.ratio_pos u _
    by_cases hu : u ∈ S
    · rw [Set.indicator_of_mem hu]
      have h1δ : 1 + δ ≤ a_max u / a_min u := (le_div_iff₀ hm_pos).mpr hu
      have h1δ_pos : 0 < 1 + δ := by linarith
      have hterm : (1 + δ) ^ t ≤ ∑ i : Fin F.K, (F.ratio u i / a_min u) ^ t := by
        calc (1 + δ) ^ t
            ≤ (a_max u / a_min u) ^ t := Real.rpow_le_rpow h1δ_pos.le h1δ ht
          _ ≤ ∑ i : Fin F.K, (F.ratio u i / a_min u) ^ t :=
              Finset.single_le_sum
                (fun i _ ↦ Real.rpow_nonneg (div_nonneg (F.ratio_pos u i).le hm_pos.le) t)
                (Finset.mem_univ (maxRatioIndex F u))
      calc t * Real.log (1 + δ) = Real.log ((1 + δ) ^ t) :=
            (Real.log_rpow h1δ_pos t).symm
        _ ≤ _ := Real.log_le_log (Real.rpow_pos_of_pos h1δ_pos t) hterm
    · rw [Set.indicator_of_notMem hu]
      have h1 : (1 : ℝ) ≤ ∑ i : Fin F.K, (F.ratio u i / a_min u) ^ t := by
        calc (1 : ℝ) = (a_min u / a_min u) ^ t := by rw [div_self hm_pos.ne', Real.one_rpow]
          _ ≤ ∑ i : Fin F.K, (F.ratio u i / a_min u) ^ t :=
              Finset.single_le_sum
                (fun i _ ↦ Real.rpow_nonneg (div_nonneg (F.ratio_pos u i).le hm_pos.le) t)
                (Finset.mem_univ (minRatioIndex F u))
      exact Real.log_nonneg h1
  have hint_ge : t * Real.log (1 + δ) * F.Q.real S ≤
      ∫ u, Real.log (∑ i : Fin F.K, (F.ratio u i / a_min u) ^ t) ∂F.Q := by
    calc t * Real.log (1 + δ) * F.Q.real S
        = ∫ u, S.indicator (fun _ ↦ t * Real.log (1 + δ)) u ∂F.Q := by
          rw [integral_indicator_const _ hS_meas, smul_eq_mul, mul_comm]
      _ ≤ _ := integral_mono ((integrable_const _).indicator hS_meas) hint_diff hge_ind
  dsimp only [id_eq, slope]
  calc Real.log (1 + δ) * F.Q.real S / L_neg * t
      = (t * Real.log (1 + δ) * F.Q.real S) / L_neg := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hint_ge hL_pos.le

end GibbsModels

/-! ### Selector-biased dependent models -/

section BiasedModels

/-- Probability weight assigning `q` to `χ u` and `(1 - q) / (K - 1)` to all other indices. -/
noncomputable def biasedWeight {𝒜 : Type*} (K : ℕ) (χ : 𝒜 → Fin K) (q : ℝ) (u : 𝒜)
    (j : Fin K) : ℝ :=
  if j = χ u then q else (1 - q) / ((K : ℝ) - 1)

lemma biasedWeight_def {𝒜 : Type*} (K : ℕ) (χ : 𝒜 → Fin K) (q : ℝ) (u : 𝒜) (j : Fin K) :
    biasedWeight K χ q u j = if j = χ u then q else (1 - q) / ((K : ℝ) - 1) := rfl

variable {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)

lemma measurable_biasedWeight {χ : 𝒜 → Fin F.K} (hχ : Measurable χ) (q : ℝ) (j : Fin F.K) :
    Measurable (fun u ↦ biasedWeight F.K χ q u j) := by
  have hEq : (fun u ↦ biasedWeight F.K χ q u j) =
      fun u ↦ (χ ⁻¹' {j}).indicator (fun _ ↦ q) u +
        (χ ⁻¹' {j})ᶜ.indicator (fun _ ↦ (1 - q) / ((F.K : ℝ) - 1)) u := by
    ext u; simp only [biasedWeight_def]
    by_cases h : j = χ u
    · rw [ite_eq_left h, Set.indicator_of_mem (by simpa [eq_comm] using h),
        Set.indicator_of_notMem (by simpa [eq_comm] using h), add_zero]
    · rw [ite_eq_right h, Set.indicator_of_notMem (by simpa [eq_comm] using h),
        Set.indicator_of_mem (by simpa [eq_comm] using h), zero_add]
  rw [hEq]
  exact (measurable_const.indicator (hχ (measurableSet_singleton j))).add
    (measurable_const.indicator (hχ (measurableSet_singleton j)).compl)

lemma sum_biasedWeight (χ : 𝒜 → Fin F.K) (q : ℝ) (u : 𝒜) :
    ∑ j : Fin F.K, biasedWeight F.K χ q u j = 1 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (χ u))]
  have h1 : biasedWeight F.K χ q u (χ u) = q := by simp [biasedWeight_def]
  have h2 : ∑ j ∈ Finset.univ.erase (χ u), biasedWeight F.K χ q u j =
      ∑ _j ∈ Finset.univ.erase (χ u), (1 - q) / ((F.K : ℝ) - 1) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [biasedWeight_def, ite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [h1, h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hK1 : (0 : ℝ) < (F.K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (F.K : ℝ) := by exact_mod_cast F.two_le_K
    linarith
  rw [Nat.cast_sub (le_trans (by norm_num : 1 ≤ 2) F.two_le_K), Nat.cast_one,
    mul_div_cancel₀ _ hK1.ne']
  ring

lemma biasedWeight_lower {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < min q ((1 - q) / ((F.K : ℝ) - 1)) := by
  have hK1 : (0 : ℝ) < (F.K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (F.K : ℝ) := by exact_mod_cast F.two_le_K
    linarith
  exact lt_min hq0 (div_pos (sub_pos.mpr hq1) hK1)

lemma biasedWeight_ge (χ : 𝒜 → Fin F.K) (q : ℝ) (u : 𝒜) (j : Fin F.K) :
    min q ((1 - q) / ((F.K : ℝ) - 1)) ≤ biasedWeight F.K χ q u j := by
  rw [biasedWeight_def]
  split_ifs
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- Dependent random Moran model assigning weight `q ∈ (0, 1)` to `χ u` and `(1 - q) / (K - 1)`
to all other indices. -/
noncomputable def biasedModel (χ : 𝒜 → Fin F.K) (hχ : Measurable χ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : RandomMoranModel 𝒜 (ProbSimplex F.K) :=
  dependentModelOfUniformLower F (biasedWeight F.K χ q) (measurable_biasedWeight F hχ q)
    (sum_biasedWeight F χ q) (biasedWeight_lower F hq0 hq1) (biasedWeight_ge F χ q)

@[simp]
lemma biasedModel_toMoranIFSFamily (χ : 𝒜 → Fin F.K) (hχ : Measurable χ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (biasedModel F χ hχ hq0 hq1).toMoranIFSFamily = F := rfl

/-- Almost surely under `(biasedModel ...).prodMeasure`, `moranMeasure (biasedModel ...) ω` is
locally doubling on its support. -/
theorem ae_isSupportDoubling_biasedModel (χ : 𝒜 → Fin F.K) (hχ : Measurable χ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ᵐ ω ∂(biasedModel F χ hχ hq0 hq1).prodMeasure,
      Metric.IsSupportDoubling (moranMeasure (biasedModel F χ hχ hq0 hq1) ω) :=
  ae_isSupportDoubling_dependentModelOfUniformLower F (biasedWeight F.K χ q)
    (measurable_biasedWeight F hχ q) (sum_biasedWeight F χ q)
    (biasedWeight_lower F hq0 hq1) (biasedWeight_ge F χ q)

lemma integral_P_biasedModel (χ : 𝒜 → Fin F.K) (hχ : Measurable χ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {f : 𝒜 × ProbSimplex F.K → ℝ} (hf : Measurable f) :
    ∫ r, f r ∂(biasedModel F χ hχ hq0 hq1).P =
      ∫ u, f (weightGraphMap F (biasedWeight F.K χ q) (sum_biasedWeight F χ q)
        (biasedWeight_lower F hq0 hq1) (biasedWeight_ge F χ q) u) ∂F.Q :=
  integral_P_dependentModelOfUniformLower F (biasedWeight F.K χ q)
    (measurable_biasedWeight F hχ q) (sum_biasedWeight F χ q)
    (biasedWeight_lower F hq0 hq1) (biasedWeight_ge F χ q) hf

/-- For `q ∈ [1 / F.K, 1)`, biasing along `minRatioIndex F` gives
`infGprime = Real.log q / ∫ u, Real.log (F.ratio u (minRatioIndex F u)) ∂F.Q`. -/
theorem infGprime_biasedModel_minRatioIndex {q : ℝ}
    (hq_ge : 1 / (F.K : ℝ) ≤ q) (hq1 : q < 1) :
    have hq0 : 0 < q := lt_of_lt_of_le (div_pos zero_lt_one (Nat.cast_pos.mpr F.K_pos)) hq_ge
    infGprime (biasedModel F (minRatioIndex F) (measurable_minRatioIndex F) hq0 hq1) =
      Real.log q / ∫ u, Real.log (F.ratio u (minRatioIndex F u)) ∂F.Q := by
  intro hq0
  let χ₀ := minRatioIndex F
  have hχ₀ := measurable_minRatioIndex F
  let φ := weightGraphMap F (biasedWeight F.K χ₀ q) (sum_biasedWeight F χ₀ q)
    (biasedWeight_lower F hq0 hq1) (biasedWeight_ge F χ₀ q)
  have hφ : Measurable φ := measurable_weightGraphMap F (measurable_biasedWeight F hχ₀ q)
    (sum_biasedWeight F χ₀ q) (biasedWeight_lower F hq0 hq1) (biasedWeight_ge F χ₀ q)
  have hK1 : (0 : ℝ) < (F.K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (F.K : ℝ) := by exact_mod_cast F.two_le_K
    linarith
  have hother_le : (1 - q) / ((F.K : ℝ) - 1) ≤ q := by
    rw [div_le_iff₀ hK1]
    have hKq : 1 ≤ q * (F.K : ℝ) := by
      rwa [div_le_iff₀ (Nat.cast_pos.mpr F.K_pos)] at hq_ge
    linarith
  have hw_le_q : ∀ (u : 𝒜) (j : Fin F.K), biasedWeight F.K χ₀ q u j ≤ q := fun u j ↦ by
    rw [biasedWeight_def]; split_ifs; exacts [le_rfl, hother_le]
  apply le_antisymm
  · -- Upper bound via `Hfunc` at `fun r ↦ χ₀ r.1`
    let sel : 𝒜 × ProbSimplex F.K → Fin (biasedModel F χ₀ hχ₀ hq0 hq1).K := fun r ↦ χ₀ r.1
    have hsel : Measurable sel := hχ₀.comp measurable_fst
    have hH : Hfunc (biasedModel F χ₀ hχ₀ hq0 hq1) sel =
        Real.log q / ∫ u, Real.log (F.ratio u (χ₀ u)) ∂F.Q := by
      have hm_num : Measurable (fun r ↦
          Real.log ((biasedModel F χ₀ hχ₀ hq0 hq1).weight r.2 (sel r))) :=
        Real.measurable_log.comp (measurable_weight_comp (biasedModel F χ₀ hχ₀ hq0 hq1) hsel)
      have hm_den : Measurable (fun r ↦
          Real.log ((biasedModel F χ₀ hχ₀ hq0 hq1).toMoranIFSFamily.ratio r.1 (sel r))) :=
        Real.measurable_log.comp (measurable_ratio_comp (biasedModel F χ₀ hχ₀ hq0 hq1) hsel)
      have hnum_P := integral_P_biasedModel F χ₀ hχ₀ hq0 hq1 hm_num
      have hden_P := integral_P_biasedModel F χ₀ hχ₀ hq0 hq1 hm_den
      rw [Hfunc_def, hnum_P, hden_P]
      have hnum : (fun u ↦ Real.log ((biasedModel F χ₀ hχ₀ hq0 hq1).weight (φ u).2 (sel (φ u)))) =
          fun _ ↦ Real.log q := by
        ext u; change Real.log (biasedWeight F.K χ₀ q u (χ₀ u)) = _; simp [biasedWeight_def]
      rw [hnum, integral_const, probReal_univ, one_smul]; rfl
    exact hH ▸ infGprime_le_Hfunc (biasedModel F χ₀ hχ₀ hq0 hq1) hsel
  · -- Lower bound over all `θ ≥ 0`
    rw [infGprime_def]
    refine le_csInf ⟨GprimeFunc (biasedModel F χ₀ hχ₀ hq0 hq1) 0, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨θ, _, rfl⟩
    rw [← Hfunc_minIndex]
    let m' := minIndex (biasedModel F χ₀ hχ₀ hq0 hq1) θ
    have hm' := measurable_minIndex (biasedModel F χ₀ hχ₀ hq0 hq1) θ
    have hm_num : Measurable (fun r ↦
        Real.log ((biasedModel F χ₀ hχ₀ hq0 hq1).weight r.2 (m' r))) :=
      Real.measurable_log.comp (measurable_weight_comp (biasedModel F χ₀ hχ₀ hq0 hq1) hm')
    have hm_den : Measurable (fun r ↦
        Real.log ((biasedModel F χ₀ hχ₀ hq0 hq1).toMoranIFSFamily.ratio r.1 (m' r))) :=
      Real.measurable_log.comp (measurable_ratio_comp (biasedModel F χ₀ hχ₀ hq0 hq1) hm')
    have hnum_P := integral_P_biasedModel F χ₀ hχ₀ hq0 hq1 hm_num
    have hden_P := integral_P_biasedModel F χ₀ hχ₀ hq0 hq1 hm_den
    rw [Hfunc_def, hnum_P, hden_P]
    have hint_w : Integrable
        (fun u ↦ Real.log ((biasedModel F χ₀ hχ₀ hq0 hq1).weight (φ u).2 (m' (φ u)))) F.Q := by
      refine Integrable.of_bound (hm_num.comp hφ).aestronglyMeasurable
        |Real.log (min q ((1 - q) / ((F.K : ℝ) - 1)))| (Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs]
      have hw_pos : 0 < biasedWeight F.K χ₀ q u (m' (φ u)) :=
        lt_of_lt_of_le (biasedWeight_lower F hq0 hq1) (biasedWeight_ge F χ₀ q u _)
      have hw_le1 : biasedWeight F.K χ₀ q u (m' (φ u)) ≤ 1 :=
        le_trans (hw_le_q u _) hq1.le
      change |Real.log (biasedWeight F.K χ₀ q u (m' (φ u)))| ≤ _
      rw [abs_of_nonpos (Real.log_nonpos hw_pos.le hw_le1),
        abs_of_nonpos (Real.log_nonpos (biasedWeight_lower F hq0 hq1).le
          (le_trans (min_le_left _ _) hq1.le))]
      exact neg_le_neg (Real.log_le_log (biasedWeight_lower F hq0 hq1)
        (biasedWeight_ge F χ₀ q u _))
    have hnum_le :
        ∫ u, Real.log ((biasedModel F χ₀ hχ₀ hq0 hq1).weight (φ u).2 (m' (φ u))) ∂F.Q ≤
          Real.log q := by
      calc ∫ u, Real.log ((biasedModel F χ₀ hχ₀ hq0 hq1).weight (φ u).2 (m' (φ u))) ∂F.Q
          ≤ ∫ _u, Real.log q ∂F.Q := integral_mono hint_w (integrable_const _) fun u ↦ by
              have hw_pos : 0 < biasedWeight F.K χ₀ q u (m' (φ u)) :=
                lt_of_lt_of_le (biasedWeight_lower F hq0 hq1) (biasedWeight_ge F χ₀ q u _)
              exact Real.log_le_log hw_pos (hw_le_q u _)
        _ = Real.log q := by simp
    have hden_m := integral_log_ratio_select_neg F (hm'.comp hφ)
    have hden_le : ∫ u, Real.log (F.ratio u (χ₀ u)) ∂F.Q ≤
        ∫ u, Real.log (F.ratio u (m' (φ u))) ∂F.Q :=
      integral_mono (integrable_log_ratio_select F hχ₀)
        (integrable_log_ratio_select F (hm'.comp hφ))
        fun u ↦ Real.log_le_log (F.ratio_pos u _) (minRatioIndex_le_ratio F u _)
    have hlogq_neg : Real.log q < 0 := Real.log_neg hq0 hq1
    change Real.log q / ∫ u, Real.log (F.ratio u (χ₀ u)) ∂F.Q ≤
      (∫ u, Real.log ((biasedModel F χ₀ hχ₀ hq0 hq1).weight (φ u).2 (m' (φ u))) ∂F.Q) /
        (∫ u, Real.log (F.ratio u (m' (φ u))) ∂F.Q)
    rw [show Real.log q / ∫ u, Real.log (F.ratio u (χ₀ u)) ∂F.Q =
        (-Real.log q) / (-∫ u, Real.log (F.ratio u (χ₀ u)) ∂F.Q) by rw [neg_div_neg_eq],
      show (∫ u, Real.log ((biasedModel F χ₀ hχ₀ hq0 hq1).weight (φ u).2 (m' (φ u))) ∂F.Q) /
          (∫ u, Real.log (F.ratio u (m' (φ u))) ∂F.Q) =
        (-∫ u, Real.log ((biasedModel F χ₀ hχ₀ hq0 hq1).weight (φ u).2 (m' (φ u))) ∂F.Q) /
          (-∫ u, Real.log (F.ratio u (m' (φ u))) ∂F.Q) by rw [neg_div_neg_eq]]
    exact div_le_div₀ (le_trans (neg_pos.mpr hlogq_neg).le (neg_le_neg hnum_le))
      (neg_le_neg hnum_le) (neg_pos.mpr hden_m) (neg_le_neg hden_le)

/-- In the `F.Q`-a.e. equicontractive case, biasing index `0` with `q ∈ (0, 1 / F.K]` gives
`supG = Real.log q / ∫ u, Real.log (F.ratio u ⟨0, F.K_pos⟩) ∂F.Q`. -/
theorem supG_biasedModel_equicontractive
    (heq : ∀ᵐ u ∂F.Q, ∀ i j : Fin F.K, F.ratio u i = F.ratio u j)
    {q : ℝ} (hq0 : 0 < q) (hq_le : q ≤ 1 / (F.K : ℝ)) :
    have hq1 : q < 1 := by
      have hK : (2 : ℝ) ≤ (F.K : ℝ) := by exact_mod_cast F.two_le_K
      exact lt_of_le_of_lt hq_le ((div_lt_one (by positivity)).mpr (by linarith))
    supG (biasedModel F (fun _ ↦ ⟨0, F.K_pos⟩) measurable_const hq0 hq1) =
      Real.log q / ∫ u, Real.log (F.ratio u ⟨0, F.K_pos⟩) ∂F.Q := by
  intro hq1
  let i₀ : Fin F.K := ⟨0, F.K_pos⟩
  let φ := weightGraphMap F (biasedWeight F.K (fun _ ↦ i₀) q)
    (sum_biasedWeight F (fun _ ↦ i₀) q)
    (biasedWeight_lower F hq0 hq1) (biasedWeight_ge F (fun _ ↦ i₀) q)
  have hK1 : (0 : ℝ) < (F.K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (F.K : ℝ) := by exact_mod_cast F.two_le_K
    linarith
  have hq_other : q ≤ (1 - q) / ((F.K : ℝ) - 1) := by
    rw [le_div_iff₀ hK1]
    have hKq : q * (F.K : ℝ) ≤ 1 := by
      rwa [le_div_iff₀ (Nat.cast_pos.mpr F.K_pos)] at hq_le
    linarith
  have hq_le_w : ∀ (u : 𝒜) (j : Fin F.K), q ≤ biasedWeight F.K (fun _ ↦ i₀) q u j :=
    fun u j ↦ by rw [biasedWeight_def]; split_ifs; exacts [le_rfl, hq_other]
  have hG_eq : ∀ θ : ℝ,
      Gfunc (biasedModel F (fun _ ↦ i₀) measurable_const hq0 hq1) θ =
        Real.log q / ∫ u, Real.log (F.ratio u i₀) ∂F.Q := fun θ ↦ by
    let m := maxIndex (biasedModel F (fun _ ↦ i₀) measurable_const hq0 hq1) θ
    have hm := measurable_maxIndex (biasedModel F (fun _ ↦ i₀) measurable_const hq0 hq1) θ
    have hm_num : Measurable (fun r ↦
        Real.log ((biasedModel F (fun _ ↦ i₀) measurable_const hq0 hq1).weight r.2 (m r))) :=
      Real.measurable_log.comp
        (measurable_weight_comp (biasedModel F (fun _ ↦ i₀) measurable_const hq0 hq1) hm)
    have hm_den : Measurable (fun r ↦
        Real.log ((biasedModel F (fun _ ↦ i₀) measurable_const hq0 hq1).toMoranIFSFamily.ratio
          r.1 (m r))) :=
      Real.measurable_log.comp
        (measurable_ratio_comp (biasedModel F (fun _ ↦ i₀) measurable_const hq0 hq1) hm)
    have hnum_P := integral_P_biasedModel F (fun _ ↦ i₀) measurable_const hq0 hq1 hm_num
    have hden_P := integral_P_biasedModel F (fun _ ↦ i₀) measurable_const hq0 hq1 hm_den
    rw [← Hfunc_maxIndex, Hfunc_def, hnum_P, hden_P]
    have hae_m : ∀ᵐ u ∂F.Q, m (φ u) = i₀ := by
      filter_upwards [heq] with u hu
      have hp : ∀ j : Fin (biasedModel F (fun _ ↦ i₀) measurable_const hq0 hq1).K,
          0 < (biasedModel F (fun _ ↦ i₀) measurable_const hq0 hq1).weight (φ u).2 j := fun j ↦
        lt_of_lt_of_le (biasedWeight_lower F hq0 hq1)
          (biasedWeight_ge F (fun _ ↦ i₀) q u j)
      have hspec := maxIndex_spec (biasedModel F (fun _ ↦ i₀) measurable_const hq0 hq1) θ hp
      have hmax_i0 : ∀ j : Fin (biasedModel F (fun _ ↦ i₀) measurable_const hq0 hq1).K,
          (biasedModel F (fun _ ↦ i₀) measurable_const hq0 hq1).toMoranIFSFamily.ratio
              (φ u).1 j ^ θ /
            (biasedModel F (fun _ ↦ i₀) measurable_const hq0 hq1).weight (φ u).2 j ≤
          (biasedModel F (fun _ ↦ i₀) measurable_const hq0 hq1).toMoranIFSFamily.ratio
              (φ u).1 i₀ ^ θ /
            (biasedModel F (fun _ ↦ i₀) measurable_const hq0 hq1).weight (φ u).2 i₀ := fun j ↦ by
        change F.ratio u j ^ θ / biasedWeight F.K (fun _ ↦ i₀) q u j ≤
          F.ratio u i₀ ^ θ / biasedWeight F.K (fun _ ↦ i₀) q u i₀
        rw [hu j i₀, show biasedWeight F.K (fun _ ↦ i₀) q u i₀ = q by simp [biasedWeight_def]]
        exact div_le_div_of_nonneg_left (Real.rpow_pos_of_pos (F.ratio_pos u i₀) θ).le
          hq0 (hq_le_w u j)
      have hle0 : m (φ u) ≤ i₀ := hspec.2 i₀ hmax_i0
      exact Fin.ext (Nat.eq_zero_of_le_zero hle0)
    have hnum_ae :
        (fun u ↦ Real.log ((biasedModel F (fun _ ↦ i₀) measurable_const hq0 hq1).weight
          (φ u).2 (m (φ u)))) =ᵐ[F.Q] fun _ ↦ Real.log q := by
      filter_upwards [hae_m] with u hu
      rw [hu]; change Real.log (biasedWeight F.K (fun _ ↦ i₀) q u i₀) = _
      simp [biasedWeight_def]
    have hden_ae :
        (fun u ↦ Real.log
          ((biasedModel F (fun _ ↦ i₀) measurable_const hq0 hq1).toMoranIFSFamily.ratio
            (φ u).1 (m (φ u)))) =ᵐ[F.Q] fun u ↦ Real.log (F.ratio u i₀) := by
      filter_upwards [hae_m] with u hu; rw [hu]; rfl
    rw [integral_congr_ae hnum_ae, integral_const, probReal_univ, one_smul,
      integral_congr_ae hden_ae]
  rw [supG_def]
  have himg : Gfunc (biasedModel F (fun _ ↦ i₀) measurable_const hq0 hq1) '' Ici 0 =
      {Real.log q / ∫ u, Real.log (F.ratio u i₀) ∂F.Q} := by
    ext y; simp only [mem_image, mem_Ici, mem_singleton_iff]
    exact ⟨by rintro ⟨θ, _, rfl⟩; exact hG_eq θ, fun hy ↦ ⟨0, le_rfl, hy ▸ hG_eq 0⟩⟩
  rw [himg, csSup_singleton]

end BiasedModels

/-! ### Full attainment theorems and variational extrema for Section 4 -/

section DependentAttainment

variable {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)

/-- Dependent upper-dimension attainment (`\label{thm:upper_dependent}` at the `supG` level):
for every `d ≥ hausdorffDimParam F`, there exists a dependent random Moran model
`M : RandomMoranModel 𝒜 (ProbSimplex F.K)` extending `F` such that `supG M = d` and
`moranMeasure M ω` is almost surely locally doubling on its support. -/
theorem exists_dependentModel_supG_eq {d : ℝ} (hd : hausdorffDimParam F ≤ d) :
    ∃ M : RandomMoranModel 𝒜 (ProbSimplex F.K),
      M.toMoranIFSFamily = F ∧ supG M = d ∧
        ∀ᵐ ω ∂M.prodMeasure, Metric.IsSupportDoubling (moranMeasure M ω) := by
  let S_neq : Set 𝒜 := { u | F.ratio u (minRatioIndex F u) < F.ratio u (maxRatioIndex F u) }
  by_cases hpos : 0 < F.Q S_neq
  · -- Non-equicontractive case: IVT on `gibbsDimCurve F` over `[D, ∞)`
    rcases eventually_atTop.mp
      ((tendsto_gibbsDimCurve_atTop F hpos).eventually (eventually_ge_atTop d)) with ⟨N₀, hN₀⟩
    let T : ℝ := max N₀ (hausdorffDimParam F)
    have hDT : hausdorffDimParam F ≤ T := le_max_right _ _
    have hmem : d ∈ Icc (gibbsDimCurve F (hausdorffDimParam F)) (gibbsDimCurve F T) :=
      ⟨by rw [gibbsDimCurve_hausdorffDimParam]; exact hd, hN₀ T (le_max_left _ _)⟩
    rcases intermediate_value_Icc hDT (continuous_gibbsDimCurve F).continuousOn hmem with
      ⟨t, ⟨htD, _⟩, ht_eq⟩
    exact ⟨gibbsModel F t, rfl, (supG_gibbsModel_eq F htD).trans ht_eq,
      ae_isSupportDoubling_gibbsModel F t⟩
  · -- Almost surely equicontractive case: explicit weight `q = exp(d * ∫ log a₀)`
    have hQ0 : F.Q S_neq = 0 := le_antisymm (not_lt.mp hpos) zero_le
    have hae_not : ∀ᵐ u ∂F.Q, u ∉ S_neq := compl_mem_ae_iff.mpr hQ0
    have heq : ∀ᵐ u ∂F.Q, ∀ i j : Fin F.K, F.ratio u i = F.ratio u j := by
      filter_upwards [hae_not] with u hu i j
      have hle : F.ratio u (maxRatioIndex F u) ≤ F.ratio u (minRatioIndex F u) :=
        not_lt.mp hu
      linarith [minRatioIndex_le_ratio F u i, ratio_le_maxRatioIndex F u i,
        minRatioIndex_le_ratio F u j, ratio_le_maxRatioIndex F u j]
    let i₀ : Fin F.K := ⟨0, F.K_pos⟩
    let L : ℝ := ∫ u, Real.log (F.ratio u i₀) ∂F.Q
    have hL_neg : L < 0 := integral_log_ratio_select_neg F measurable_const
    have hD_eq := hausdorffDimParam_equicontractive F heq
    let q : ℝ := Real.exp (d * L)
    have hq0 : 0 < q := Real.exp_pos _
    have hq_le : q ≤ 1 / (F.K : ℝ) := by
      have hK_pos : (0 : ℝ) < (F.K : ℝ) := Nat.cast_pos.mpr F.K_pos
      have hdL : d * L ≤ Real.log (1 / (F.K : ℝ)) := by
        rw [one_div, Real.log_inv]
        have hDL : hausdorffDimParam F * L = -Real.log (F.K : ℝ) := by
          rw [hD_eq]; exact div_mul_cancel₀ _ hL_neg.ne
        nlinarith
      calc q = Real.exp (d * L) := rfl
        _ ≤ Real.exp (Real.log (1 / (F.K : ℝ))) := Real.exp_le_exp.mpr hdL
        _ = 1 / (F.K : ℝ) := Real.exp_log (div_pos zero_lt_one hK_pos)
    have hq1 : q < 1 := by
      have hK : (2 : ℝ) ≤ (F.K : ℝ) := by exact_mod_cast F.two_le_K
      exact lt_of_le_of_lt hq_le ((div_lt_one (by positivity)).mpr (by linarith))
    refine ⟨biasedModel F (fun _ ↦ i₀) measurable_const hq0 hq1, rfl, ?_,
      ae_isSupportDoubling_biasedModel F (fun _ ↦ i₀) measurable_const hq0 hq1⟩
    rw [supG_biasedModel_equicontractive F heq hq0 hq_le]
    dsimp only [q, L]
    rw [Real.log_exp, mul_div_cancel_right₀ d hL_neg.ne]

/-- Dependent lower-dimension attainment (`\label{thm:lower_dependent}` at the `infGprime` level):
for every `d ∈ (0, hausdorffDimParam F]`, there exists a dependent random Moran model
`M : RandomMoranModel 𝒜 (ProbSimplex F.K)` extending `F` such that `infGprime M = d` and
`moranMeasure M ω` is almost surely locally doubling on its support. -/
theorem exists_dependentModel_infGprime_eq {d : ℝ} (hd0 : 0 < d) (hdD : d ≤ hausdorffDimParam F) :
    ∃ M : RandomMoranModel 𝒜 (ProbSimplex F.K),
      M.toMoranIFSFamily = F ∧ infGprime M = d ∧
        ∀ᵐ ω ∂M.prodMeasure, Metric.IsSupportDoubling (moranMeasure M ω) := by
  by_cases hd_min : d ≤ minLowerDimParam F
  · -- Range `(0, minLowerDimParam F]`: explicit biased model at `q = exp(d * L_min)`
    let L_min : ℝ := ∫ u, Real.log (F.ratio u (minRatioIndex F u)) ∂F.Q
    have hL_neg : L_min < 0 := integral_log_ratio_select_neg F (measurable_minRatioIndex F)
    let q : ℝ := Real.exp (d * L_min)
    have hq_ge : 1 / (F.K : ℝ) ≤ q := by
      have hK_pos : (0 : ℝ) < (F.K : ℝ) := Nat.cast_pos.mpr F.K_pos
      have hdL : Real.log (1 / (F.K : ℝ)) ≤ d * L_min := by
        rw [one_div, Real.log_inv]
        have hminL : minLowerDimParam F * L_min = -Real.log (F.K : ℝ) := by
          rw [minLowerDimParam_def]; exact div_mul_cancel₀ _ hL_neg.ne
        nlinarith
      calc 1 / (F.K : ℝ) = Real.exp (Real.log (1 / (F.K : ℝ))) :=
            (Real.exp_log (div_pos zero_lt_one hK_pos)).symm
        _ ≤ Real.exp (d * L_min) := Real.exp_le_exp.mpr hdL
    have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hd0 hL_neg)
    have hq0 : 0 < q := Real.exp_pos _
    refine ⟨biasedModel F (minRatioIndex F) (measurable_minRatioIndex F) hq0 hq1, rfl, ?_,
      ae_isSupportDoubling_biasedModel F (minRatioIndex F) (measurable_minRatioIndex F) hq0 hq1⟩
    rw [infGprime_biasedModel_minRatioIndex F hq_ge hq1]
    dsimp only [q, L_min]
    rw [Real.log_exp, mul_div_cancel_right₀ d hL_neg.ne]
  · -- Range `[minLowerDimParam F, hausdorffDimParam F]`: IVT on `gibbsDimCurve F` over `[0, D]`
    push Not at hd_min
    have hmem : d ∈ Icc (gibbsDimCurve F 0) (gibbsDimCurve F (hausdorffDimParam F)) :=
      ⟨by rw [gibbsDimCurve_zero]; exact hd_min.le,
        by rw [gibbsDimCurve_hausdorffDimParam]; exact hdD⟩
    rcases intermediate_value_Icc (hausdorffDimParam_nonneg F)
        (continuous_gibbsDimCurve F).continuousOn hmem with
      ⟨t, ⟨ht0, htD⟩, ht_eq⟩
    exact ⟨gibbsModel F t, rfl, (infGprime_gibbsModel_eq F ht0 htD).trans ht_eq,
      ae_isSupportDoubling_gibbsModel F t⟩

/-- The minimum of `supG M` over all dependent probability models extending `F` equals
`hausdorffDimParam F` (and is attained by `gibbsModel F (hausdorffDimParam F)`). -/
theorem sInf_dependent_supG_eq_hausdorffDimParam :
    sInf { y : ℝ | ∃ M : RandomMoranModel 𝒜 (ProbSimplex F.K),
      M.toMoranIFSFamily = F ∧ supG M = y } = hausdorffDimParam F := by
  let D := hausdorffDimParam F
  apply le_antisymm
  · refine csInf_le ⟨D, ?_⟩
      ⟨gibbsModel F D, rfl, supG_gibbsModel_hausdorffDimParam F⟩
    rintro _ ⟨M, hM, rfl⟩
    exact (congrArg hausdorffDimParam hM).symm.trans_le (hausdorffDimParam_le_supG M)
  · refine le_csInf ⟨D, gibbsModel F D, rfl, supG_gibbsModel_hausdorffDimParam F⟩ ?_
    rintro _ ⟨M, hM, rfl⟩
    exact (congrArg hausdorffDimParam hM).symm.trans_le (hausdorffDimParam_le_supG M)

/-- The maximum of `infGprime M` over all dependent probability models extending `F` equals
`hausdorffDimParam F` (and is attained by `gibbsModel F (hausdorffDimParam F)`). -/
theorem sSup_dependent_infGprime_eq_hausdorffDimParam :
    sSup { y : ℝ | ∃ M : RandomMoranModel 𝒜 (ProbSimplex F.K),
      M.toMoranIFSFamily = F ∧ infGprime M = y } = hausdorffDimParam F := by
  let D := hausdorffDimParam F
  apply le_antisymm
  · refine csSup_le ⟨D, gibbsModel F D, rfl, infGprime_gibbsModel_hausdorffDimParam F⟩ ?_
    rintro _ ⟨M, hM, rfl⟩
    exact (infGprime_le_hausdorffDimParam M).trans_eq (congrArg hausdorffDimParam hM)
  · refine le_csSup ⟨D, ?_⟩
      ⟨gibbsModel F D, rfl, infGprime_gibbsModel_hausdorffDimParam F⟩
    rintro _ ⟨M, hM, rfl⟩
    exact (infGprime_le_hausdorffDimParam M).trans_eq (congrArg hausdorffDimParam hM)

/-- Set-dimension pinch lemma for `\label{cor:asdimF}`: if `Φ` is a dimension function and a
support-doubling Moran measure `moranMeasure M ω` supported on `moranSet F (Prod.fst ∘ ω)` has
both upper and lower `Φ`-dimension equal to `d`, then both `upperPhiDimSet Φ` and
`lowerPhiDimSet Φ` of `moranSet F (Prod.fst ∘ ω)` equal `d`. -/
theorem phiDimSet_moranSet_eq_of_measure_eq {𝒲 : Type*} [MeasurableSpace 𝒲]
    {M : RandomMoranModel 𝒜 𝒲} (hM : M.toMoranIFSFamily = F)
    {Φ : ℝ → ℝ} (hΦ : Metric.IsDimFunction Φ)
    {ω : ℕ → 𝒜 × 𝒲} {d : ℝ≥0∞}
    (hsupp : (moranMeasure M ω).support = moranSet F (Prod.fst ∘ ω))
    (hdoub : Metric.IsSupportDoubling (moranMeasure M ω))
    (hup : Metric.upperPhiDimMeasure Φ (moranMeasure M ω) = d)
    (hlow : Metric.lowerPhiDimMeasure Φ (moranMeasure M ω) = d) :
    Metric.upperPhiDimSet Φ (moranSet F (Prod.fst ∘ ω)) = d ∧
      Metric.lowerPhiDimSet Φ (moranSet F (Prod.fst ∘ ω)) = d := by
  let E := moranSet F (Prod.fst ∘ ω)
  have hcompl : moranMeasure M ω (moranMeasure M ω).supportᶜ = 0 := by
    rw [hsupp, ← hM]; exact moranMeasure_compl_moranSet M ω
  have hup_le : Metric.upperPhiDimSet Φ E ≤ d := by
    calc Metric.upperPhiDimSet Φ E
        = Metric.upperPhiDimSet Φ (moranMeasure M ω).support := by rw [hsupp]
      _ ≤ Metric.upperPhiDimMeasure Φ (moranMeasure M ω) :=
          Metric.upperPhiDimSet_support_le_upperPhiDimMeasure hΦ (moranMeasure M ω)
      _ = d := hup
  have hd_le_low : d ≤ Metric.lowerPhiDimSet Φ E := by
    calc d = Metric.lowerPhiDimMeasure Φ (moranMeasure M ω) := hlow.symm
      _ ≤ Metric.lowerPhiDimSet Φ (moranMeasure M ω).support :=
          Metric.lowerPhiDimMeasure_le_lowerPhiDimSet_support hΦ hdoub hcompl
      _ = Metric.lowerPhiDimSet Φ E := by rw [hsupp]
  have hlow_le_up : Metric.lowerPhiDimSet Φ E ≤ Metric.upperPhiDimSet Φ E :=
    (Metric.lowerPhiDimSet_le_lowerBoxDim hΦ E).trans
      ((Metric.lowerBoxDim_le_upperBoxDim E).trans
        (Metric.upperBoxDim_le_upperPhiDimSet hΦ (moranSet_compact F _).totallyBounded))
  exact ⟨le_antisymm hup_le (hd_le_low.trans hlow_le_up),
    le_antisymm (hlow_le_up.trans hup_le) hd_le_low⟩

end DependentAttainment

end Papers.arxiv_2604_09899
