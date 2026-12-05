module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
El Mahdi Khribch and Badr-Eddine Chérief-Abdellatif,
"Convex Order Comparisons for Sub-Gamma Random Variables",
arXiv:2609.02398 (2026-09-02), https://arxiv.org/abs/2609.02398v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See README.md. -/

public import PaperLib.Probability.Concentration.KearnsSaul
public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2609_02398.Defs
public import Papers.arxiv_2609_02398.SubGammaSpread
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import Papers.arxiv_2609_02398.LaplaceTransport
import Papers.arxiv_2609_02398.SeriesInequalities
import Papers.arxiv_2609_02398.SubExpComparison
import Papers.arxiv_2609_02398.SubGammaStrictness

import all Papers.arxiv_2609_02398.Defs

/-!
# Exact Sub-Gamma Convex Order Comparison, Bounds, and Applications

This module completes the convex-order comparison theory for the bilateral sub-Gamma class
`SG(σ^2, α)` in `arXiv:2609.02398v1` under standard Lean axioms:

1. **Exact comparison, strictness, and extremal pair (`thm:sgexact`, `eqn:sgstrict`,
   `intro.tex:36`)**:
   `max_lt_subGammaOptConst_one`, `max_lt_subGammaOptConst`, `subExpOptConst_lt_subGammaOptConst`,
   `exists_isMaxOn_subGammaRatio`,
   `isConvexOrderLe_laplaceMeasure_subGammaOptConst_of_hasTwoSidedSubGammaMGF`,
   `exists_extremal_twoPoint_hinge_subGamma`, and `hasTwoSidedSubGammaMGF_laplaceMeasure_zero_one`.
2. **Centered Gamma and chi-squared comparisons (`rk:chisq`)**:
   `hasTwoSidedSubGammaMGF_sub_gammaMeasure_scale`,
   `isConvexOrderLe_sub_gammaMeasure_laplaceMeasure`,
   `hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure_real`, and
   `isConvexOrderLe_sub_chiSquaredMeasure_laplaceMeasure`.
3. **Explicit upper bounds and asymptotic ratio limits (`thm:sgbounds`, `eqn:sgbounds`,
   `eqn:sgM`, `eqn:sgratio`)**:
   `subGammaOptConst_one_le_one_add_two_mul`, `subGammaOptConst_one_le_sgUpperFun`,
   `subGammaOptConst_bounds`, `tendsto_subGammaOptConst_one_div_nhdsGT_zero`,
   `tendsto_subGammaOptConst_one_div_atTop`, `tendsto_subGammaOptConst_div_nhdsGT_zero`, and
   `tendsto_subGammaOptConst_div_atTop`.
4. **Sharper computable combined bound (`prop:sgCbar`, `eqn:sgB`, `eqn:sgCbar`)**:
   `sgH`, `sgHInv`, `sgBoundV`, `sgBoundI`, `sgBoundK`, `sgBoundH`, `sgCombinedBound`,
   `subGammaOptConst_one_le_sgCombinedBound`, `sgCombinedBound_le_min_upper`, and
   `subGammaCombinedBound_sandwich`.
5. **Empirical averages of independent sub-Gamma variables (`eqn:avg`)**:
   `isConvexOrderLe_empAvg_laplaceMeasure_of_hasTwoSidedSubGammaMGF`.

## Main declarations

* `max_lt_subGammaOptConst_one`, `max_lt_subGammaOptConst`, `subExpOptConst_lt_subGammaOptConst`,
  `exists_isMaxOn_subGammaRatio`,
  `isConvexOrderLe_laplaceMeasure_subGammaOptConst_of_hasTwoSidedSubGammaMGF`,
  `exists_extremal_twoPoint_hinge_subGamma`, `hasTwoSidedSubGammaMGF_laplaceMeasure_zero_one`
* `hasTwoSidedSubGammaMGF_sub_gammaMeasure_scale`,
  `isConvexOrderLe_sub_gammaMeasure_laplaceMeasure`,
  `hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure_real`,
  `isConvexOrderLe_sub_chiSquaredMeasure_laplaceMeasure`
* `subGammaOptConst_one_le_one_add_two_mul`, `subGammaOptConst_one_le_sgUpperFun`,
  `subGammaOptConst_bounds`, `tendsto_subGammaOptConst_one_div_nhdsGT_zero`,
  `tendsto_subGammaOptConst_one_div_atTop`, `tendsto_subGammaOptConst_div_nhdsGT_zero`,
  `tendsto_subGammaOptConst_div_atTop`
* `sgH`, `sgH_def`, `sgH_apply`, `strictMonoOn_sgH`, `sgH_pos_of_pos`, `tendsto_sgH_atTop`,
  `sgHInv`, `sgHInv_def`, `sgHInv_apply`, `sgH_sgHInv`, `sgHInv_sgH`, `sgH_le_iff_le_sgHInv`,
  `sgBoundV`, `sgBoundV_def`, `sgBoundV_apply`, `sgBoundI`, `sgBoundI_def`, `sgBoundI_apply`,
  `sgBoundK`, `sgBoundK_def`, `sgBoundK_apply`, `sgBoundH`, `sgBoundH_def`, `sgBoundH_apply`,
  `sgCombinedBound`, `sgCombinedBound_def`, `sgCombinedBound_apply`,
  `subGammaOptConst_one_le_sgCombinedBound`, `sgCombinedBound_le_min_upper`,
  `subGammaCombinedBound_sandwich`
* `isConvexOrderLe_empAvg_laplaceMeasure_of_hasTwoSidedSubGammaMGF`

## Source correspondence

Read against `sections/intro.tex`,
`sections/results_sg.tex`,
`sections/app_se.tex`, and
`sections/app_sg.tex` (`arXiv:2609.02398v1`):

* `intro.tex:36`: `hasTwoSidedSubGammaMGF_laplaceMeasure_zero_one`.
* `\label{thm:sgexact}`, `\label{eqn:sgstrict}` (`results_sg.tex:69-85`, `app_sg.tex:397-414`):
  `max_lt_subGammaOptConst_one`, `max_lt_subGammaOptConst`, `subExpOptConst_lt_subGammaOptConst`,
  `exists_isMaxOn_subGammaRatio`,
  `isConvexOrderLe_laplaceMeasure_subGammaOptConst_of_hasTwoSidedSubGammaMGF`,
  `exists_extremal_twoPoint_hinge_subGamma`.
* `\label{rk:chisq}` (`results_sg.tex:92-107`):
  `hasTwoSidedSubGammaMGF_sub_gammaMeasure_scale`,
  `isConvexOrderLe_sub_gammaMeasure_laplaceMeasure`,
  `hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure_real`,
  `isConvexOrderLe_sub_chiSquaredMeasure_laplaceMeasure`.
* `\label{thm:sgbounds}`, `\label{eqn:sgratio}`
  (`results_sg.tex:120-138`, `app_sg.tex:483-513`):
  `subGammaOptConst_one_le_one_add_two_mul`, `subGammaOptConst_one_le_sgUpperFun`,
  `subGammaOptConst_bounds`, `tendsto_subGammaOptConst_one_div_nhdsGT_zero`,
  `tendsto_subGammaOptConst_one_div_atTop`, `tendsto_subGammaOptConst_div_nhdsGT_zero`,
  `tendsto_subGammaOptConst_div_atTop`.
* `\label{prop:sgCbar}`, `\label{eqn:sgCbar}` (`app_sg.tex:515-553`):
  `sgH`, `sgHInv`, `sgBoundV`, `sgBoundI`, `sgBoundK`, `sgBoundH`, `sgCombinedBound`,
  `subGammaOptConst_one_le_sgCombinedBound`, `sgCombinedBound_le_min_upper`,
  `subGammaCombinedBound_sandwich`.
* `results_sg.tex:52-53`, `app_se.tex:1071-1075`:
  `isConvexOrderLe_empAvg_laplaceMeasure_of_hasTwoSidedSubGammaMGF`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2609_02398

/-! ### 1. Exact comparison, strictness, and extremal pair (`thm:sgexact`, `eqn:sgstrict`) -/

section ExactComparison

/-- Strict lower bound `max 1 a < subGammaOptConst 1 a` for `a > 0` (`eqn:sgstrict`). -/
theorem max_lt_subGammaOptConst_one {a : ℝ} (ha : 0 < a) :
    max 1 a < subGammaOptConst 1 a :=
  max_lt (one_lt_subGammaOptConst_one ha) (lt_subGammaOptConst_one ha)

/-- Strict lower bound `max σ α < subGammaOptConst σ α` for `σ > 0`, `α > 0` (`eqn:sgstrict`). -/
theorem max_lt_subGammaOptConst {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    max σ α < subGammaOptConst σ α := by
  rw [subGammaOptConst_eq hσ hα]
  have h := mul_lt_mul_of_pos_left (max_lt_subGammaOptConst_one (div_pos hα hσ)) hσ
  rwa [mul_max_of_nonneg _ _ hσ.le, mul_one, mul_div_cancel₀ α hσ.ne'] at h

/-- Strict gap between the sub-exponential and sub-Gamma comparison constants (`results_sg.tex`):
for `σ > 0` and `α > 0`, `subExpOptConst σ α < subGammaOptConst σ α`. -/
theorem subExpOptConst_lt_subGammaOptConst {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    subExpOptConst σ α < subGammaOptConst σ α := by
  rw [subExpOptConst_eq_max hσ hα]
  exact max_lt_subGammaOptConst hσ hα

/-- Attainment of the supremum in `subGammaOptConst 1 a` at an interior atom weight
`p_a ∈ (0, 1 / 2)` (`thm:sgexact`, `app_sg.tex`). -/
theorem exists_isMaxOn_subGammaRatio {a : ℝ} (ha : 0 < a) :
    ∃ p_a ∈ Set.Ioo (0 : ℝ) (1 / 2),
      subGammaRatio p_a a = subGammaOptConst 1 a ∧
        ∀ p ∈ Set.Ioc (0 : ℝ) (1 / 2), subGammaRatio p a ≤ subGammaRatio p_a a := by
  set c_a : ℝ := subGammaOptConst 1 a
  have h1_lt : 1 < c_a := one_lt_subGammaOptConst_one ha
  have ha_lt : a < c_a := lt_subGammaOptConst_one ha
  set m₁ : ℝ := (a + c_a) / 2
  set m₂ : ℝ := (1 + c_a) / 2
  have hm₁_lt : m₁ < c_a := by dsimp [m₁]; linarith
  have hm₂_lt : m₂ < c_a := by dsimp [m₂]; linarith
  have hev1 : ∀ᶠ p : ℝ in 𝓝 0, p ∈ Set.Ioi (0 : ℝ) → subGammaRatio p a < m₁ :=
    eventually_nhdsWithin_iff.mp
      ((tendsto_subGammaRatio_nhdsGT_zero ha).eventually (gt_mem_nhds (by dsimp [m₁]; linarith)))
  have hev2 : ∀ᶠ p : ℝ in 𝓝 (1 / 2), p ∈ Set.Iio (1 / 2 : ℝ) → subGammaRatio p a < m₂ :=
    eventually_nhdsWithin_iff.mp
      ((tendsto_subGammaRatio_nhdsLT_half ha).eventually (gt_mem_nhds (by dsimp [m₂]; linarith)))
  obtain ⟨ε₁, hε₁, hball1⟩ := Metric.eventually_nhds_iff.mp hev1
  obtain ⟨ε₂, hε₂, hball2⟩ := Metric.eventually_nhds_iff.mp hev2
  set δ₁ : ℝ := min ε₁ (1 / 8)
  set δ₂ : ℝ := min ε₂ (1 / 8)
  have hδ₁_pos : 0 < δ₁ := lt_min hε₁ (by norm_num)
  have hδ₂_pos : 0 < δ₂ := lt_min hε₂ (by norm_num)
  have hδ_ord : δ₁ ≤ 1 / 2 - δ₂ := by
    have h1 : δ₁ ≤ 1 / 8 := min_le_right _ _
    have h2 : δ₂ ≤ 1 / 8 := min_le_right _ _
    linarith
  let K : Set ℝ := Set.Icc δ₁ (1 / 2 - δ₂)
  have hK_sub : K ⊆ Set.Ioo (0 : ℝ) (1 / 2) := fun p hp ↦
    ⟨hδ₁_pos.trans_le hp.1, hp.2.trans_lt (by linarith)⟩
  obtain ⟨p_a, hp_a_K, hp_a_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨δ₁, le_rfl, hδ_ord⟩ ((continuousOn_subGammaRatio ha).mono hK_sub)
  have hp_a_Ioo : p_a ∈ Set.Ioo (0 : ℝ) (1 / 2) := hK_sub hp_a_K
  have hp_a_Ioc : p_a ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hp_a_Ioo.1, hp_a_Ioo.2.le⟩
  have h_le_c : subGammaRatio p_a a ≤ c_a := by
    rw [show c_a = subGammaOptConst 1 a by rfl, subGammaOptConst_one_eq_sSup ha]
    exact le_csSup (bddAbove_subGammaRatio ha) ⟨p_a, hp_a_Ioc, rfl⟩
  have h_c_le : c_a ≤ subGammaRatio p_a a := by
    have hS_ne : ((fun p ↦ subGammaRatio p a) '' Set.Ioc (0 : ℝ) (1 / 2)).Nonempty :=
      ⟨subGammaRatio (1 / 2) a, 1 / 2, by norm_num, rfl⟩
    have hall : ∀ p ∈ Set.Ioc (0 : ℝ) (1 / 2),
        subGammaRatio p a ≤ max (max m₁ m₂) (subGammaRatio p_a a) := fun p hp ↦ by
      rcases lt_or_ge p δ₁ with hlt1 | hge1
      · have hdist : dist p 0 < ε₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hp.1]
          exact hlt1.trans_le (min_le_left _ _)
        exact ((hball1 hdist hp.1).le.trans (le_max_left _ _)).trans (le_max_left _ _)
      · rcases le_or_gt p (1 / 2 - δ₂) with hle2 | hgt2
        · exact (hp_a_max ⟨hge1, hle2⟩).trans (le_max_right _ _)
        · rcases hp.2.eq_or_lt with rfl | hlt_half
          · rw [subGammaRatio_half ha]
            have h1m₂ : (1 : ℝ) ≤ m₂ := by dsimp [m₂]; linarith
            exact (h1m₂.trans (le_max_right _ _)).trans (le_max_left _ _)
          · have hdist : dist p (1 / 2) < ε₂ := by
              rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt_half), neg_sub]
              have : 1 / 2 - p < δ₂ := by linarith
              exact this.trans_le (min_le_left _ _)
            exact ((hball2 hdist hlt_half).le.trans (le_max_right _ _)).trans (le_max_left _ _)
    have hsup : c_a ≤ max (max m₁ m₂) (subGammaRatio p_a a) := by
      rw [show c_a = subGammaOptConst 1 a by rfl, subGammaOptConst_one_eq_sSup ha]
      refine csSup_le hS_ne ?_
      rintro _ ⟨p, hp, rfl⟩
      exact hall p hp
    have hmax_lt : max m₁ m₂ < c_a := max_lt hm₁_lt hm₂_lt
    rcases le_max_iff.mp hsup with hbad | hgood
    · exact absurd hbad (not_le.mpr hmax_lt)
    · exact hgood
  have heq : subGammaRatio p_a a = c_a := le_antisymm h_le_c h_c_le
  refine ⟨p_a, hp_a_Ioo, heq, fun p hp ↦ ?_⟩
  rw [heq, show c_a = subGammaOptConst 1 a by rfl, subGammaOptConst_one_eq_sSup ha]
  exact le_csSup (bddAbove_subGammaRatio ha) ⟨p, hp, rfl⟩

/-- Universe-polymorphic convex-order Laplace comparison for `SG(σ^2, α)` (`thm:sgexact`):
for `σ > 0`, `α > 0`, every `X ∈ SG(σ^2, α)` satisfies
`IsConvexOrderLe (P.map X) (laplaceMeasure 0 (subGammaOptConst σ α))`. -/
theorem isConvexOrderLe_laplaceMeasure_subGammaOptConst_of_hasTwoSidedSubGammaMGF
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hX : HasTwoSidedSubGammaMGF X (Real.toNNReal (σ ^ 2)) (Real.toNNReal α) P) :
    IsConvexOrderLe (P.map X) (TauCeti.Probability.laplaceMeasure 0 (subGammaOptConst σ α)) :=
  (isAdmissibleSubGamma_subGammaOptConst hσ hα).isConvexOrderLe hX

/-- Existence of an explicit two-point extremal pair and saturating hinge test function for
`subGammaOptConst σ α * L` (`thm:sgexact`). -/
theorem exists_extremal_twoPoint_hinge_subGamma {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    ∃ p_a ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ ν_a > 0,
      let Y := twoPointLaw p_a ν_a
      let t := subGammaOptConst σ α * Real.log (1 / (2 * p_a))
      HasTwoSidedSubGammaMGF id (Real.toNNReal (σ ^ 2)) (Real.toNNReal α) Y ∧
        IsExtremalPairSubGamma id σ α Y (fun x ↦ max (x - t) 0) (subGammaOptConst σ α) ∧
        0 ≤ t ∧
        callPriceMeasure Y t =
          callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 (subGammaOptConst σ α)) t := by
  set a : ℝ := α / σ
  have ha : 0 < a := div_pos hα hσ
  obtain ⟨p_a, hp_a, hratio_eq, _⟩ := exists_isMaxOn_subGammaRatio ha
  have hp_Ioo1 : p_a ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp_a.1, by linarith [hp_a.2]⟩
  have hp_Icc : p_a ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp_Ioo1
  set ν₁ : ℝ := subGammaMaxSpread p_a a
  have hν₁_pos : 0 < ν₁ := subGammaMaxSpread_pos hp_Ioo1 ha
  set ν_a : ℝ := σ * ν₁
  have hν_a_pos : 0 < ν_a := mul_pos hσ hν₁_pos
  have hY₁_sg : HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p_a ν₁) :=
    hasTwoSidedSubGammaMGF_twoPointLaw_subGammaMaxSpread hp_Ioo1 ha
  have hdiv_meas : Measurable (fun x : ℝ ↦ x / σ) := measurable_id.div_const σ
  have hY_map_div : (twoPointLaw p_a ν_a).map (fun x ↦ x / σ) = twoPointLaw p_a ν₁ := by
    have hm1 : Measurable (fun x : ℝ ↦ ν_a * (x - p_a)) :=
      measurable_const.mul (measurable_id.sub measurable_const)
    rw [twoPointLaw_eq_map_bernoulliMeasure hp_Icc ν_a,
      twoPointLaw_eq_map_bernoulliMeasure hp_Icc ν₁, Measure.map_map hdiv_meas hm1]
    congr 1; funext x; simp only [Function.comp_apply, ν_a]; field_simp [hσ.ne']
  have hY_sg : HasTwoSidedSubGammaMGF id (Real.toNNReal (σ ^ 2)) (Real.toNNReal α)
      (twoPointLaw p_a ν_a) := by
    rw [← hasTwoSidedSubGammaMGF_div_const_iff hσ hα]
    change HasTwoSidedSubGammaMGF (fun x ↦ x / σ) 1 (Real.toNNReal a) (twoPointLaw p_a ν_a)
    rw [← HasTwoSidedSubGammaMGF.id_map_iff hdiv_meas.aemeasurable, hY_map_div]
    exact hY₁_sg
  have hc_pos : 0 < subGammaOptConst σ α :=
    (lt_max_iff.mpr (Or.inl hσ)).trans (max_lt_subGammaOptConst hσ hα)
  have hden_pos : 0 < 1 + Real.log (1 / (2 * p_a)) :=
    one_add_log_one_div_two_mul_pos hp_a.1 hp_a.2.le
  have hlog_nn : 0 ≤ Real.log (1 / (2 * p_a)) :=
    Real.log_nonneg ((one_le_div (by linarith [hp_a.1] : 0 < 2 * p_a)).mpr (by linarith [hp_a.2]))
  set t : ℝ := subGammaOptConst σ α * Real.log (1 / (2 * p_a))
  have ht_nn : 0 ≤ t := mul_nonneg hc_pos.le hlog_nn
  have h_opt_eq : subGammaOptConst σ α =
      (1 - p_a) * ν_a / (1 + Real.log (1 / (2 * p_a))) := by
    rw [subGammaOptConst_eq hσ hα, ← hratio_eq, subGammaRatio_apply]
    simp only [ν_a, ν₁]; ring
  have h_sat : (1 - p_a) * ν_a = subGammaOptConst σ α + t := by
    have hmul := (div_eq_iff hden_pos.ne').mp h_opt_eq.symm
    dsimp [t]; linarith
  have hcall_Y : callPriceMeasure (twoPointLaw p_a ν_a) t = p_a * subGammaOptConst σ α := by
    rw [callPriceMeasure_twoPointLaw_eq hp_Icc hν_a_pos.le t]
    have hdiff : (1 - p_a) * ν_a - t = subGammaOptConst σ α := by linarith
    rw [hdiff]
    have hnn : 0 ≤ p_a * subGammaOptConst σ α := mul_nonneg hp_a.1.le hc_pos.le
    have hneg_le : -t ≤ p_a * subGammaOptConst σ α := (neg_nonpos.mpr ht_nn).trans hnn
    exact max_eq_right (max_le hnn hneg_le)
  have hcall_L : callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 (subGammaOptConst σ α)) t =
      p_a * subGammaOptConst σ α := by
    rw [callPriceMeasure_laplaceMeasure_eq hc_pos ht_nn]
    have hexp_arg : -t / subGammaOptConst σ α = -Real.log (1 / (2 * p_a)) := by
      dsimp [t]; field_simp [hc_pos.ne']
    rw [hexp_arg, Real.exp_neg, Real.exp_log (div_pos one_pos (by linarith [hp_a.1])),
      one_div, inv_inv]
    ring
  have hcall_eq : callPriceMeasure (twoPointLaw p_a ν_a) t =
      callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 (subGammaOptConst σ α)) t :=
    hcall_Y.trans hcall_L.symm
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ max (x - t) 0) := by
    simpa only [callPayoff_def] using convexOn_callPayoff_right t
  have hnot_aff : ¬ ∃ a b : ℝ, ∀ x : ℝ, max (x - t) 0 = a * x + b := by
    rintro ⟨a', b', hab⟩
    have h1 := hab (t - 1)
    have h2 := hab t
    have h3 := hab (t + 1)
    rw [show t - 1 - t = -1 by ring, max_eq_right (by norm_num)] at h1
    rw [sub_self, max_eq_right le_rfl] at h2
    rw [show t + 1 - t = 1 by ring, max_eq_left (by norm_num)] at h3
    linarith
  have hprobL :
      IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 (subGammaOptConst σ α)) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hc_pos 0
  have hintL : Integrable (fun x : ℝ ↦ max (x - t) 0)
      (TauCeti.Probability.laplaceMeasure 0 (subGammaOptConst σ α)) := by
    simpa only [callPayoff_def] using integrable_callPayoff_of_integrable_id
      (TauCeti.Probability.integrable_id_laplaceMeasure (b := subGammaOptConst σ α) 0) t
  have hintY : Integrable (fun ω : ℝ ↦ max (id ω - t) 0) (twoPointLaw p_a ν_a) :=
    integrable_twoPointLaw _ _ _
  have hint_eq : ∫ ω, max (id ω - t) 0 ∂twoPointLaw p_a ν_a =
      ∫ y, max (y - t) 0 ∂TauCeti.Probability.laplaceMeasure 0 (subGammaOptConst σ α) := by
    simpa only [callPriceMeasure_apply, callPayoff_def, id_eq] using hcall_eq
  exact ⟨p_a, hp_a, ν_a, hν_a_pos, hY_sg,
    ⟨hσ, hα, hc_pos, hY_sg, ⟨hconv, hnot_aff, hintL⟩, hintY, hint_eq⟩, ht_nn, hcall_eq⟩

/-- The standard centered unit Laplace law `laplaceMeasure 0 1` belongs to `SG(2, 1)`
(`intro.tex`). -/
theorem hasTwoSidedSubGammaMGF_laplaceMeasure_zero_one :
    HasTwoSidedSubGammaMGF id 2 1 (TauCeti.Probability.laplaceMeasure 0 1) := by
  have h := hasTwoSidedSubGammaMGF_sub_laplaceMeasure (0 : ℝ) (b := 1) zero_lt_one
  rw [show (2 : ℝ≥0) * 1 ^ 2 = 2 by norm_num] at h
  exact h.congr (.of_forall fun x ↦ by simp)

end ExactComparison

/-! ### 2. Centered Gamma and chi-squared comparisons (`rk:chisq`) -/

section GammaAndChiSquared

/-- Centered Gamma variables with shape `k > 0` and scale `α > 0` (`rate = α⁻¹`) belong to
`SG(k * α ^ 2, α)` (`rk:chisq`). -/
theorem hasTwoSidedSubGammaMGF_sub_gammaMeasure_scale {k α : ℝ} (hk : 0 < k) (hα : 0 < α) :
    HasTwoSidedSubGammaMGF (fun x ↦ x - k * α)
      (Real.toNNReal (k * α ^ 2)) (Real.toNNReal α) (gammaMeasure k α⁻¹) := by
  have h := hasTwoSidedSubGammaMGF_sub_gammaMeasure (a := Real.toNNReal k) (r := Real.toNNReal α⁻¹)
    (Real.toNNReal_pos.mpr hk) (Real.toNNReal_pos.mpr (inv_pos.mpr hα))
  have hk_coe : (Real.toNNReal k : ℝ) = k := Real.coe_toNNReal k hk.le
  have hα_coe : (Real.toNNReal α⁻¹ : ℝ) = α⁻¹ := Real.coe_toNNReal α⁻¹ (inv_pos.mpr hα).le
  have hv : Real.toNNReal k / (Real.toNNReal α⁻¹) ^ 2 = Real.toNNReal (k * α ^ 2) := by
    ext
    simp only [NNReal.coe_div, NNReal.coe_pow, hk_coe, hα_coe,
      Real.coe_toNNReal _ (mul_nonneg hk.le (sq_nonneg α))]
    field_simp [hα.ne']
  have hc : 1 / Real.toNNReal α⁻¹ = Real.toNNReal α := by
    ext
    simp [hα_coe, hα.le]
  rw [hk_coe, hα_coe, div_inv_eq_mul, hv, hc] at h
  exact h

/-- Convex-order Laplace comparison for centered Gamma laws (`rk:chisq`):
for `k > 0` and `α > 0`, `(gammaMeasure k α⁻¹).map (fun x ↦ x - k * α) ≤cx
laplaceMeasure 0 (subGammaOptConst (α * √k) α)`. -/
theorem isConvexOrderLe_sub_gammaMeasure_laplaceMeasure {k α : ℝ} (hk : 0 < k) (hα : 0 < α) :
    IsConvexOrderLe ((gammaMeasure k α⁻¹).map (fun x ↦ x - k * α))
      (TauCeti.Probability.laplaceMeasure 0 (subGammaOptConst (α * Real.sqrt k) α)) := by
  have : IsProbabilityMeasure (gammaMeasure k α⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hk (inv_pos.mpr hα)
  have hσ : 0 < α * Real.sqrt k := mul_pos hα (Real.sqrt_pos.mpr hk)
  have hv : Real.toNNReal ((α * Real.sqrt k) ^ 2) = Real.toNNReal (k * α ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hk.le, mul_comm]
  have hsg := hasTwoSidedSubGammaMGF_sub_gammaMeasure_scale hk hα
  rw [← hv] at hsg
  exact isConvexOrderLe_laplaceMeasure_subGammaOptConst_of_hasTwoSidedSubGammaMGF hσ hα hsg

/-- Centered chi-squared variables with `d > 0` degrees of freedom belong to `SG(2 * d, 2)`
(`rk:chisq`). -/
theorem hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure_real {d : ℝ} (hd : 0 < d) :
    HasTwoSidedSubGammaMGF (fun x ↦ x - d) (Real.toNNReal (2 * d)) (Real.toNNReal 2)
      (TauCeti.Probability.chiSquaredMeasure (Real.toNNReal d)) := by
  have h := hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure (Real.toNNReal d)
  have hd_coe : (Real.toNNReal d : ℝ) = d := Real.coe_toNNReal d hd.le
  have hv : 2 * Real.toNNReal d = Real.toNNReal (2 * d) := by
    ext
    simp [hd_coe, mul_nonneg zero_le_two hd.le]
  have hc : (2 : ℝ≥0) = Real.toNNReal 2 := by ext; simp
  rw [hv, hc] at h
  exact h.congr (.of_forall fun x ↦ by simp [hd_coe])

/-- Convex-order Laplace comparison for centered chi-squared laws (`rk:chisq`):
for `d > 0`, `(chiSquaredMeasure (Real.toNNReal d)).map (fun x ↦ x - d) ≤cx
laplaceMeasure 0 (subGammaOptConst (√(2 * d)) 2)`. -/
theorem isConvexOrderLe_sub_chiSquaredMeasure_laplaceMeasure {d : ℝ} (hd : 0 < d) :
    IsConvexOrderLe
      ((TauCeti.Probability.chiSquaredMeasure (Real.toNNReal d)).map (fun x ↦ x - d))
      (TauCeti.Probability.laplaceMeasure 0 (subGammaOptConst (Real.sqrt (2 * d)) 2)) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (Real.toNNReal d)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (NNReal.coe_nonneg _)
  have hσ : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.mpr (by positivity)
  have hv : Real.toNNReal (Real.sqrt (2 * d) ^ 2) = Real.toNNReal (2 * d) := by
    rw [Real.sq_sqrt (by positivity)]
  have hsg := hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure_real hd
  rw [← hv] at hsg
  exact isConvexOrderLe_laplaceMeasure_subGammaOptConst_of_hasTwoSidedSubGammaMGF hσ
    (by norm_num) hsg

end GammaAndChiSquared

/-! ### 3. Explicit upper bounds and ratio asymptotics (`thm:sgbounds`, `eqn:sgratio`) -/

section ExplicitBoundsAndAsymptotics

private lemma sgBoundK_expr_div_le {p a : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) (ha : 0 < a) :
    (if p = 1 / 2 then (1 : ℝ)
      else (1 - p) * (a * ProbabilityTheory.bernoulliLogOdds p +
        Real.sqrt (a ^ 2 * ProbabilityTheory.bernoulliLogOdds p ^ 2 +
          2 * ProbabilityTheory.bernoulliLogOdds p / (1 - 2 * p)))) /
      (1 + Real.log (1 / (2 * p))) ≤ 1 + 2 * a := by
  have hden : 0 < 1 + Real.log (1 / (2 * p)) := one_add_log_one_div_two_mul_pos hp.1 hp.2
  rw [div_le_iff₀ hden]
  rcases hp.2.eq_or_lt with rfl | hp_lt
  · simp only [↓reduceIte]; norm_num; linarith
  · have hne : p ≠ 1 / 2 := hp_lt.ne
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    set β : ℝ := ProbabilityTheory.bernoulliLogOdds p
    have hβ_pos : 0 < β := bernoulliLogOdds_pos ⟨hp.1, hp_lt⟩
    have hks_nn : 0 ≤ 2 * β / (1 - 2 * p) := div_nonneg (by positivity) (by linarith)
    have hsqrt_le : Real.sqrt (a ^ 2 * β ^ 2 + 2 * β / (1 - 2 * p)) ≤
        a * β + ksSpreadFactor p := by
      have h1 : Real.sqrt (a ^ 2 * β ^ 2 + 2 * β / (1 - 2 * p)) ≤
          Real.sqrt (a ^ 2 * β ^ 2) + Real.sqrt (2 * β / (1 - 2 * p)) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by
          rw [add_pow_two, Real.sq_sqrt (by positivity), Real.sq_sqrt hks_nn]
          nlinarith [Real.sqrt_nonneg (a ^ 2 * β ^ 2), Real.sqrt_nonneg (2 * β / (1 - 2 * p))]⟩
      have hsq : Real.sqrt (a ^ 2 * β ^ 2) = a * β := by
        rw [← mul_pow, Real.sqrt_sq (mul_nonneg ha.le hβ_pos.le)]
      rwa [hsq, ← ksSpreadFactor_of_ne hne] at h1
    have h1p : 0 ≤ 1 - p := by linarith [hp.2]
    have hmul : (1 - p) * (a * β + Real.sqrt (a ^ 2 * β ^ 2 + 2 * β / (1 - 2 * p))) ≤
        2 * a * ((1 - p) * β) + (1 - p) * ksSpreadFactor p := by
      have h := mul_le_mul_of_nonneg_left (add_le_add_left hsqrt_le (a * β)) h1p
      linarith
    have hA := ksSpreadFactor_mul_one_sub_le hp
    have hB :=
      mul_le_mul_of_nonneg_left (one_sub_mul_bernoulliLogOdds_le hp) (by positivity : 0 ≤ 2 * a)
    linarith

/-- Explicit linear upper bound `subGammaOptConst 1 a ≤ 1 + 2 * a` for `a > 0`
(`thm:sgbounds`). -/
theorem subGammaOptConst_one_le_one_add_two_mul {a : ℝ} (ha : 0 < a) :
    subGammaOptConst 1 a ≤ 1 + 2 * a := by
  rw [subGammaOptConst_one_eq_sSup ha]
  refine csSup_le ⟨subGammaRatio (1 / 2) a, 1 / 2, by norm_num, rfl⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  dsimp only
  rw [subGammaRatio_apply]
  have hden : 0 < 1 + Real.log (1 / (2 * p)) := one_add_log_one_div_two_mul_pos hp.1 hp.2
  have hnum : (1 - p) * subGammaMaxSpread p a ≤
      if p = 1 / 2 then (1 : ℝ)
      else (1 - p) * (a * ProbabilityTheory.bernoulliLogOdds p +
        Real.sqrt (a ^ 2 * ProbabilityTheory.bernoulliLogOdds p ^ 2 +
          2 * ProbabilityTheory.bernoulliLogOdds p / (1 - 2 * p))) := by
    have hpIoo1 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
    rcases hp.2.eq_or_lt with rfl | hp_lt
    · simp only [↓reduceIte, subGammaMaxSpread_half ha]; norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp_lt.ne]
      exact mul_le_mul_of_nonneg_left
        (subGamma_spread_le_quadratic ⟨hp.1, hp_lt⟩ (subGammaMaxSpread_pos hpIoo1 ha) ha
          (hasTwoSidedSubGammaMGF_twoPointLaw_subGammaMaxSpread hpIoo1 ha))
        (by linarith [hp.2])
  exact (div_le_div_of_nonneg_right hnum hden.le).trans (sgBoundK_expr_div_le hp ha)

/-- Variational upper bound `subGammaOptConst 1 a ≤ sgUpperFun a` for `a > 0` (`thm:sgbounds`). -/
theorem subGammaOptConst_one_le_sgUpperFun {a : ℝ} (ha : 0 < a) :
    subGammaOptConst 1 a ≤ sgUpperFun a := by
  rw [subGammaOptConst_one_eq_sSup ha]
  refine csSup_le ⟨subGammaRatio (1 / 2) a, 1 / 2, by norm_num, rfl⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  have hpIoo1 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hden : 0 < 1 + Real.log (1 / (2 * p)) := one_add_log_one_div_two_mul_pos hp.1 hp.2
  have hint := subGamma_spread_le_interior hpIoo1 ha
    (hasTwoSidedSubGammaMGF_twoPointLaw_subGammaMaxSpread hpIoo1 ha)
  have h1 : subGammaRatio p a ≤
      (a * Real.log (1 / p) + Real.sqrt (2 * Real.log (1 / p))) /
        (Real.log (1 / p) + (1 - Real.log 2)) := by
    rw [subGammaRatio_apply, one_add_log_one_div_two_mul_eq hp.1]
    exact div_le_div_of_nonneg_right hint
      (hden.trans_eq (one_add_log_one_div_two_mul_eq hp.1)).le
  have hlog_ge : Real.log 2 ≤ Real.log (1 / p) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hp.1).mpr (by linarith [hp.2]))
  exact h1.trans (div_le_sgUpperFun_of_mem_Ici hlog_ge)

/-- Two-sided explicit bounds on `subGammaOptConst σ α` (`eqn:sgbounds`):
for `σ > 0` and `α > 0`,
`max σ α < subGammaOptConst σ α ≤ min (σ + 2 * α) (σ * sgUpperFun (α / σ))`. -/
theorem subGammaOptConst_bounds {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    max σ α < subGammaOptConst σ α ∧
      subGammaOptConst σ α ≤ min (σ + 2 * α) (σ * sgUpperFun (α / σ)) := by
  refine ⟨max_lt_subGammaOptConst hσ hα, le_min ?_ ?_⟩
  · have ha : 0 < α / σ := div_pos hα hσ
    calc subGammaOptConst σ α = σ * subGammaOptConst 1 (α / σ) := subGammaOptConst_eq hσ hα
      _ ≤ σ * (1 + 2 * (α / σ)) :=
          mul_le_mul_of_nonneg_left (subGammaOptConst_one_le_one_add_two_mul ha) hσ.le
      _ = σ + 2 * α := by field_simp [hσ.ne']
  · rw [subGammaOptConst_eq hσ hα]
    exact mul_le_mul_of_nonneg_left (subGammaOptConst_one_le_sgUpperFun (div_pos hα hσ)) hσ.le

/-- Asymptotic ratio limit `subGammaOptConst 1 a / max 1 a → 1` as `a → 0⁺` (`eqn:sgratio`). -/
theorem tendsto_subGammaOptConst_one_div_nhdsGT_zero :
    Tendsto (fun a : ℝ ↦ subGammaOptConst 1 a / max 1 a) (𝓝[>] 0) (𝓝 1) := by
  have hhi : Tendsto (fun a : ℝ ↦ 1 + 2 * a) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun a : ℝ ↦ 1 + 2 * a) 0 := by fun_prop
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
    have hmax : max 1 a = 1 := max_eq_left ha.2.le
    rw [hmax, div_one]
    exact (one_lt_subGammaOptConst_one ha.1).le
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
    have hmax : max 1 a = 1 := max_eq_left ha.2.le
    rw [hmax, div_one]
    exact subGammaOptConst_one_le_one_add_two_mul ha.1

/-- Asymptotic ratio limit `subGammaOptConst 1 a / max 1 a → 1` as `a → ∞` (`eqn:sgratio`). -/
theorem tendsto_subGammaOptConst_one_div_atTop :
    Tendsto (fun a : ℝ ↦ subGammaOptConst 1 a / max 1 a) atTop (𝓝 1) := by
  set d₀ : ℝ := 1 - Real.log 2
  have hd₀_pos : 0 < d₀ := by
    have hlt : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp one_ne_zero]
    exact sub_pos.mpr hlt
  have hhi : Tendsto (fun a : ℝ ↦ 1 + (2 * d₀ * a ^ 2)⁻¹) atTop (𝓝 1) := by
    have hsq : Tendsto (fun a : ℝ ↦ 2 * d₀ * a ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity)
    simpa only [add_zero, Function.comp_apply] using
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hsq)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
    have ha_pos : 0 < a := zero_lt_one.trans_le ha
    have hmax : max 1 a = a := max_eq_right ha
    rw [hmax, one_le_div ha_pos]
    exact (lt_subGammaOptConst_one ha_pos).le
  · filter_upwards [eventually_ge_atTop (max 1 (sgLogThresholdA0 + 1))] with a ha
    have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
    have ha_pos : 0 < a := zero_lt_one.trans_le ha1
    have ha0 : ¬ a ≤ sgLogThresholdA0 := by linarith [(le_max_right _ _).trans ha]
    have hmax : max 1 a = a := max_eq_right ha1
    have hsg := subGammaOptConst_one_le_sgUpperFun ha_pos
    rw [sgUpperFun_eq_piecewise ha_pos, ite_eq_right_iff.mpr fun h ↦ absurd h ha0] at hsg
    have hsqrt_ge : a * d₀ ≤ Real.sqrt (a ^ 2 * d₀ ^ 2 + 2 * d₀) :=
      Real.le_sqrt_of_sq_le (by linarith [show (a * d₀) ^ 2 = a ^ 2 * d₀ ^ 2 by ring])
    have hden_ge : 2 * a * d₀ ≤ a * d₀ + Real.sqrt (a ^ 2 * d₀ ^ 2 + 2 * d₀) := by linarith
    have hinv_le : 1 / (a * d₀ + Real.sqrt (a ^ 2 * d₀ ^ 2 + 2 * d₀)) ≤ 1 / (2 * a * d₀) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hden_ge
    have hdiv_le : subGammaOptConst 1 a / max 1 a ≤ (a + 1 / (2 * a * d₀)) / a := by
      rw [hmax]
      exact div_le_div_of_nonneg_right (hsg.trans (by linarith)) ha_pos.le
    refine hdiv_le.trans_eq ?_
    field_simp [ha_pos.ne', hd₀_pos.ne']

/-- Asymptotic ratio limit `subGammaOptConst σ α / max σ α → 1` for fixed `σ > 0` as `α → 0⁺`
(`eqn:sgratio`). -/
theorem tendsto_subGammaOptConst_div_nhdsGT_zero {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun α : ℝ ↦ subGammaOptConst σ α / max σ α) (𝓝[>] 0) (𝓝 1) := by
  have hcomp : Tendsto (fun α : ℝ ↦ α / σ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun α : ℝ ↦ α / σ) 0 := continuousAt_id.div_const σ
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      exact div_pos hα hσ
  refine (tendsto_subGammaOptConst_one_div_nhdsGT_zero.comp hcomp).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  simp only [Function.comp_apply]
  rw [subGammaOptConst_eq hσ hα,
    show max σ α = σ * max 1 (α / σ) by
      rw [mul_max_of_nonneg _ _ hσ.le, mul_one, mul_div_cancel₀ α hσ.ne']]
  field_simp [hσ.ne']

/-- Asymptotic ratio limit `subGammaOptConst σ α / max σ α → 1` for fixed `σ > 0` as `α → ∞`
(`eqn:sgratio`). -/
theorem tendsto_subGammaOptConst_div_atTop {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun α : ℝ ↦ subGammaOptConst σ α / max σ α) atTop (𝓝 1) := by
  have hcomp : Tendsto (fun α : ℝ ↦ α / σ) atTop atTop := tendsto_id.atTop_div_const hσ
  refine (tendsto_subGammaOptConst_one_div_atTop.comp hcomp).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  simp only [Function.comp_apply]
  rw [subGammaOptConst_eq hσ hα,
    show max σ α = σ * max 1 (α / σ) by
      rw [mul_max_of_nonneg _ _ hσ.le, mul_one, mul_div_cancel₀ α hσ.ne']]
  field_simp [hσ.ne']

end ExplicitBoundsAndAsymptotics

/-! ### 4. Sharper computable bound (`prop:sgCbar`, `eqn:sgB`, `eqn:sgCbar`) -/

section ComputableCombinedBound

/-- Auxiliary convex cumulant bound `H(u) = exp u - 1 - u` (`app_sg.tex`). -/
noncomputable def sgH (u : ℝ) : ℝ := Real.exp u - 1 - u

/-- Function-level definitional unfolding of `sgH`. -/
theorem sgH_def : sgH = fun u ↦ Real.exp u - 1 - u := by rfl

/-- Pointwise evaluation formula for `sgH`. -/
theorem sgH_apply (u : ℝ) : sgH u = Real.exp u - 1 - u := by rfl

private lemma sgH_zero : sgH 0 = 0 := by simp [sgH_apply]

private lemma hasDerivAt_sgH (t : ℝ) : HasDerivAt sgH (Real.exp t - 1) t := by
  rw [sgH_def]
  exact (((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

/-- Strict monotonicity of `sgH` on `[0, ∞)` (`prop:sgCbar`). -/
theorem strictMonoOn_sgH : StrictMonoOn sgH (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by rw [sgH_def]; fun_prop) fun u hu ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hu
  rw [(hasDerivAt_sgH u).deriv]
  exact sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)

/-- Strict positivity of `sgH u` for `u > 0`. -/
theorem sgH_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < sgH u := by
  rw [← sgH_zero]
  exact strictMonoOn_sgH le_rfl hu.le hu

/-- Divergence `sgH u → ∞` as `u → ∞`. -/
theorem tendsto_sgH_atTop : Tendsto sgH atTop atTop := by
  have hsq : ∀ u : ℝ, 0 ≤ u → u ^ 2 / 2 ≤ sgH u := fun u hu ↦ by
    let g : ℝ → ℝ := fun t ↦ sgH t - t ^ 2 / 2
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (sgH t) t := fun t ↦ by
      have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      refine (((hasDerivAt_sgH t).sub hd2).congr_deriv ?_).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      rw [sgH_apply]
    have hg_mono : Monotone g := monotone_of_deriv_nonneg
      (fun t ↦ (hg_deriv t).differentiableAt) fun t ↦ by
        rw [(hg_deriv t).deriv, sgH_apply]; linarith [Real.add_one_le_exp t]
    have h0 : g 0 = 0 := by simp [g, sgH_apply]
    have hgu : 0 ≤ sgH u - u ^ 2 / 2 := h0.symm.trans_le (hg_mono hu)
    linarith
  have hdiv : Tendsto (fun u : ℝ ↦ u ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
  exact tendsto_atTop_mono' atTop (eventually_ge_atTop 0 |>.mono fun u hu ↦ hsq u hu) hdiv

/-- Inverse `H^{-1}(y)` of the restriction of `sgH` to `[0, ∞)` (`prop:sgCbar`). -/
noncomputable def sgHInv (y : ℝ) : ℝ := sInf {u : ℝ | 0 ≤ u ∧ sgH u = y}

/-- Function-level definitional unfolding of `sgHInv`. -/
theorem sgHInv_def : sgHInv = fun y ↦ sInf {u : ℝ | 0 ≤ u ∧ sgH u = y} := by rfl

/-- Pointwise evaluation formula for `sgHInv`. -/
theorem sgHInv_apply (y : ℝ) : sgHInv y = sInf {u : ℝ | 0 ≤ u ∧ sgH u = y} := by rfl

private lemma sgHInv_spec {y : ℝ} (hy : 0 ≤ y) : 0 ≤ sgHInv y ∧ sgH (sgHInv y) = y := by
  obtain ⟨U₀, hU₀⟩ := tendsto_atTop_atTop.mp tendsto_sgH_atTop y
  set U : ℝ := max U₀ 0
  have hcont : Continuous sgH := by rw [sgH_def]; fun_prop
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := intermediate_value_Icc (le_max_right U₀ 0) hcont.continuousOn
    ⟨sgH_zero.symm ▸ hy, hU₀ U (le_max_left U₀ 0)⟩
  have hset : {u : ℝ | 0 ≤ u ∧ sgH u = y} = {u₀} := by
    ext u
    refine ⟨fun ⟨hu, heq⟩ ↦ ?_, fun heq ↦ heq ▸ ⟨hu₀_mem.1, hu₀_eq⟩⟩
    exact strictMonoOn_sgH.injOn hu hu₀_mem.1 (heq.trans hu₀_eq.symm)
  rw [sgHInv_apply, hset, csInf_singleton]
  exact ⟨hu₀_mem.1, hu₀_eq⟩

/-- Right inverse identity `sgH (sgHInv y) = y` for `y ≥ 0`. -/
theorem sgH_sgHInv {y : ℝ} (hy : 0 ≤ y) : sgH (sgHInv y) = y :=
  (sgHInv_spec hy).2

/-- Left inverse identity `sgHInv (sgH u) = u` for `u ≥ 0`. -/
theorem sgHInv_sgH {u : ℝ} (hu : 0 ≤ u) : sgHInv (sgH u) = u := by
  have hy : 0 ≤ sgH u := by rw [sgH_apply]; linarith [Real.add_one_le_exp u]
  have hspec := sgHInv_spec hy
  exact strictMonoOn_sgH.injOn hspec.1 hu hspec.2

/-- Monotone equivalence `sgH u ≤ y ↔ u ≤ sgHInv y` for `u ≥ 0` and `y ≥ 0`. -/
theorem sgH_le_iff_le_sgHInv {u y : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y) : sgH u ≤ y ↔ u ≤ sgHInv y := by
  have hspec := sgHInv_spec hy
  conv_lhs => rw [← hspec.2]
  exact strictMonoOn_sgH.le_iff_le hu hspec.1

/-- Variance component `B_V(p) = √((1 - p) / p)` (`eqn:sgB`). -/
noncomputable def sgBoundV (p : ℝ) : ℝ := Real.sqrt ((1 - p) / p)

/-- Function-level definitional unfolding of `sgBoundV`. -/
theorem sgBoundV_def : sgBoundV = fun p ↦ Real.sqrt ((1 - p) / p) := by rfl

/-- Pointwise evaluation formula for `sgBoundV`. -/
theorem sgBoundV_apply (p : ℝ) : sgBoundV p = Real.sqrt ((1 - p) / p) := by rfl

/-- Interior-frequency component `B_I(p, a) = a * log (1 / p) + √(2 * log (1 / p))` (`eqn:sgB`). -/
noncomputable def sgBoundI (p a : ℝ) : ℝ := a * Real.log (1 / p) + Real.sqrt (2 * Real.log (1 / p))

/-- Function-level definitional unfolding of `sgBoundI`. -/
theorem sgBoundI_def :
    sgBoundI = fun p a ↦ a * Real.log (1 / p) + Real.sqrt (2 * Real.log (1 / p)) := by rfl

/-- Pointwise evaluation formula for `sgBoundI`. -/
theorem sgBoundI_apply (p a : ℝ) :
    sgBoundI p a = a * Real.log (1 / p) + Real.sqrt (2 * Real.log (1 / p)) := by rfl

/-- Kearns–Saul quadratic component `B_K(p, a)`, extended by `1` at `p = 1 / 2` (`eqn:sgB`). -/
noncomputable def sgBoundK (p a : ℝ) : ℝ :=
  if p = 1 / 2 then 1
  else (1 - p) * (a * ProbabilityTheory.bernoulliLogOdds p +
    Real.sqrt (a ^ 2 * ProbabilityTheory.bernoulliLogOdds p ^ 2 +
      2 * ProbabilityTheory.bernoulliLogOdds p / (1 - 2 * p)))

/-- Function-level definitional unfolding of `sgBoundK`. -/
theorem sgBoundK_def :
    sgBoundK = fun p a ↦
      if p = 1 / 2 then 1
      else (1 - p) * (a * ProbabilityTheory.bernoulliLogOdds p +
        Real.sqrt (a ^ 2 * ProbabilityTheory.bernoulliLogOdds p ^ 2 +
          2 * ProbabilityTheory.bernoulliLogOdds p / (1 - 2 * p))) := by rfl

/-- Pointwise evaluation formula for `sgBoundK`. -/
theorem sgBoundK_apply (p a : ℝ) :
    sgBoundK p a =
      if p = 1 / 2 then 1
      else (1 - p) * (a * ProbabilityTheory.bernoulliLogOdds p +
        Real.sqrt (a ^ 2 * ProbabilityTheory.bernoulliLogOdds p ^ 2 +
          2 * ProbabilityTheory.bernoulliLogOdds p / (1 - 2 * p))) := by rfl

/-- Cumulant-inversion component `B_H(p, a)` (`eqn:sgB`). -/
noncomputable def sgBoundH (p a : ℝ) : ℝ :=
  ⨅ θ : Set.Ioo (0 : ℝ) 1,
    (a / (θ : ℝ)) * sgHInv ((Real.exp ((θ : ℝ) ^ 2 / (2 * a ^ 2 * (1 - (θ : ℝ)))) - 1) / p)

/-- Function-level definitional unfolding of `sgBoundH`. -/
theorem sgBoundH_def :
    sgBoundH = fun p a ↦
      ⨅ θ : Set.Ioo (0 : ℝ) 1,
        (a / (θ : ℝ)) *
          sgHInv ((Real.exp ((θ : ℝ) ^ 2 / (2 * a ^ 2 * (1 - (θ : ℝ)))) - 1) / p) := by
  rfl

/-- Pointwise evaluation formula for `sgBoundH`. -/
theorem sgBoundH_apply (p a : ℝ) :
    sgBoundH p a =
      ⨅ θ : Set.Ioo (0 : ℝ) 1,
        (a / (θ : ℝ)) *
          sgHInv ((Real.exp ((θ : ℝ) ^ 2 / (2 * a ^ 2 * (1 - (θ : ℝ)))) - 1) / p) := by
  rfl

/-- Combined computable upper bound `Cbar(a)` (`eqn:sgCbar`). -/
noncomputable def sgCombinedBound (a : ℝ) : ℝ :=
  ⨆ p : Set.Ioc (0 : ℝ) (1 / 2),
    min (sgBoundV p) (min (sgBoundI p a) (min (sgBoundK p a) (sgBoundH p a))) /
      (1 + Real.log (1 / (2 * p)))

/-- Function-level definitional unfolding of `sgCombinedBound`. -/
theorem sgCombinedBound_def :
    sgCombinedBound = fun a ↦
      ⨆ p : Set.Ioc (0 : ℝ) (1 / 2),
        min (sgBoundV p) (min (sgBoundI p a) (min (sgBoundK p a) (sgBoundH p a))) /
          (1 + Real.log (1 / (2 * p))) := by rfl

/-- Pointwise evaluation formula for `sgCombinedBound`. -/
theorem sgCombinedBound_apply (a : ℝ) :
    sgCombinedBound a =
      ⨆ p : Set.Ioc (0 : ℝ) (1 / 2),
        min (sgBoundV p) (min (sgBoundI p a) (min (sgBoundK p a) (sgBoundH p a))) /
          (1 + Real.log (1 / (2 * p))) := by rfl

private lemma one_sub_mul_subGammaMaxSpread_le_sgBoundH {p a : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) (ha : 0 < a) :
    (1 - p) * subGammaMaxSpread p a ≤ sgBoundH p a := by
  have hpIoo1 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hpIoo1
  set ν : ℝ := subGammaMaxSpread p a
  set b : ℝ := (1 - p) * ν
  have hν_pos : 0 < ν := subGammaMaxSpread_pos hpIoo1 ha
  have h1p : 0 < 1 - p := sub_pos.mpr hpIoo1.2
  have hb_nn : 0 ≤ b := mul_nonneg h1p.le hν_pos.le
  have hsg := hasTwoSidedSubGammaMGF_twoPointLaw_subGammaMaxSpread hpIoo1 ha
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num⟩⟩
  rw [sgBoundH_apply]
  refine le_ciInf fun ⟨θ, hθ0, hθ1⟩ ↦ ?_
  set l : ℝ := θ / a
  have hl_pos : 0 < l := div_pos hθ0 ha
  have hl_ca : (Real.toNNReal a : ℝ) * |l| < 1 := by
    rw [Real.coe_toNNReal a ha.le, abs_of_pos hl_pos]
    dsimp [l]; rwa [mul_div_cancel₀ _ ha.ne']
  have hmgf := hsg.mgf_le hl_ca
  rw [Real.coe_toNNReal a ha.le, NNReal.coe_one, one_mul, abs_of_pos hl_pos,
    mgf_id_twoPointLaw hpIcc ν l] at hmgf
  set u : ℝ := θ * b / a
  have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg hθ0.le hb_nn) ha.le
  have harg1 : l * (1 - p) * ν = u := by dsimp [l, b, u]; ring
  have harg2 : -l * p * ν = -(p * u / (1 - p)) := by
    dsimp [l, b, u]; field_simp [h1p.ne']
  have hlow2 : (1 - p) * Real.exp (-l * p * ν) ≥ 1 - p - p * u := by
    rw [harg2]
    have hexp := Real.add_one_le_exp (-(p * u / (1 - p)))
    have hmul := mul_le_mul_of_nonneg_left hexp h1p.le
    refine le_trans (le_of_eq ?_) hmul
    field_simp [h1p.ne']; ring
  have hlow_all :
      1 + p * sgH u ≤ p * Real.exp (l * (1 - p) * ν) + (1 - p) * Real.exp (-l * p * ν) := by
    rw [harg1, sgH_apply]; linarith
  have hden1 : 0 < 1 - θ := sub_pos.mpr hθ1
  have henv_eq : l ^ 2 / (2 * (1 - a * l)) = θ ^ 2 / (2 * a ^ 2 * (1 - θ)) := by
    dsimp [l]; field_simp [ha.ne']
  rw [henv_eq] at hmgf
  have hy_nn : 0 ≤ (Real.exp (θ ^ 2 / (2 * a ^ 2 * (1 - θ))) - 1) / p :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hp.1.le
  have hH_le : sgH u ≤ (Real.exp (θ ^ 2 / (2 * a ^ 2 * (1 - θ))) - 1) / p :=
    (le_div_iff₀' hp.1).mpr (by linarith [hlow_all.trans hmgf])
  have hu_le : u ≤ sgHInv ((Real.exp (θ ^ 2 / (2 * a ^ 2 * (1 - θ))) - 1) / p) :=
    (sgH_le_iff_le_sgHInv hu_nn hy_nn).mp hH_le
  have hmul := mul_le_mul_of_nonneg_left hu_le (div_pos ha hθ0).le
  refine le_trans (le_of_eq ?_) hmul
  dsimp [u]; field_simp [ha.ne', hθ0.ne']

private lemma one_sub_mul_subGammaMaxSpread_le_min_bounds {p a : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) (ha : 0 < a) :
    (1 - p) * subGammaMaxSpread p a ≤
      min (sgBoundV p) (min (sgBoundI p a) (min (sgBoundK p a) (sgBoundH p a))) := by
  have hpIoo1 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have h1p : 0 ≤ 1 - p := by linarith [hp.2]
  have hsg := hasTwoSidedSubGammaMGF_twoPointLaw_subGammaMaxSpread hpIoo1 ha
  have hV : (1 - p) * subGammaMaxSpread p a ≤ sgBoundV p := by
    have hvar := subGamma_spread_le_variance hpIoo1 (subGammaMaxSpread_pos hpIoo1 ha) ha hsg
    have hmul := mul_le_mul_of_nonneg_left hvar h1p
    refine hmul.trans_eq ?_
    rw [sgBoundV_apply]
    have hnn : 0 ≤ (1 - p) * (Real.sqrt (p * (1 - p)))⁻¹ := by positivity
    rw [← Real.sqrt_sq hnn, mul_pow, inv_pow, Real.sq_sqrt (mul_pos hp.1 (by linarith [hp.2])).le]
    congr 1; field_simp [hp.1.ne', (show 1 - p ≠ 0 by linarith [hp.2])]
  have hI : (1 - p) * subGammaMaxSpread p a ≤ sgBoundI p a :=
    (subGamma_spread_le_interior hpIoo1 ha hsg).trans_eq (sgBoundI_apply p a).symm
  have hK : (1 - p) * subGammaMaxSpread p a ≤ sgBoundK p a := by
    rw [sgBoundK_apply]
    rcases hp.2.eq_or_lt with rfl | hp_lt
    · simp only [↓reduceIte, subGammaMaxSpread_half ha]; norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp_lt.ne]
      exact mul_le_mul_of_nonneg_left
        (subGamma_spread_le_quadratic ⟨hp.1, hp_lt⟩ (subGammaMaxSpread_pos hpIoo1 ha) ha hsg) h1p
  exact le_min hV (le_min hI (le_min hK (one_sub_mul_subGammaMaxSpread_le_sgBoundH hp ha)))

private lemma sgCombined_pt_le_min_upper {p a : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) (ha : 0 < a) :
    min (sgBoundV p) (min (sgBoundI p a) (min (sgBoundK p a) (sgBoundH p a))) /
        (1 + Real.log (1 / (2 * p))) ≤
      min (1 + 2 * a) (sgUpperFun a) := by
  have hden : 0 < 1 + Real.log (1 / (2 * p)) := one_add_log_one_div_two_mul_pos hp.1 hp.2
  refine le_min ?_ ?_
  · have hmin : min (sgBoundV p) (min (sgBoundI p a) (min (sgBoundK p a) (sgBoundH p a))) ≤
        sgBoundK p a := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (div_le_div_of_nonneg_right hmin hden.le).trans
      ((sgBoundK_apply p a).symm ▸ sgBoundK_expr_div_le hp ha)
  · have hmin : min (sgBoundV p) (min (sgBoundI p a) (min (sgBoundK p a) (sgBoundH p a))) ≤
        sgBoundI p a := (min_le_right _ _).trans (min_le_left _ _)
    have hlog_ge : Real.log 2 ≤ Real.log (1 / p) :=
      Real.log_le_log (by norm_num) ((le_div_iff₀ hp.1).mpr (by linarith [hp.2]))
    calc min (sgBoundV p) (min (sgBoundI p a) (min (sgBoundK p a) (sgBoundH p a))) /
          (1 + Real.log (1 / (2 * p)))
        ≤ sgBoundI p a / (1 + Real.log (1 / (2 * p))) := div_le_div_of_nonneg_right hmin hden.le
      _ = (a * Real.log (1 / p) + Real.sqrt (2 * Real.log (1 / p))) /
            (Real.log (1 / p) + (1 - Real.log 2)) := by
          rw [sgBoundI_apply, one_add_log_one_div_two_mul_eq hp.1]
      _ ≤ sgUpperFun a := div_le_sgUpperFun_of_mem_Ici hlog_ge

private lemma bddAbove_sgCombinedBound_range {a : ℝ} (ha : 0 < a) :
    BddAbove (Set.range fun p : Set.Ioc (0 : ℝ) (1 / 2) ↦
      min (sgBoundV p) (min (sgBoundI p a) (min (sgBoundK p a) (sgBoundH p a))) /
        (1 + Real.log (1 / (2 * p)))) := by
  refine ⟨min (1 + 2 * a) (sgUpperFun a), ?_⟩
  rintro _ ⟨⟨p, hp⟩, rfl⟩
  exact sgCombined_pt_le_min_upper hp ha

/-- The optimal constant is bounded above by the combined computable bound `sgCombinedBound a`
(`prop:sgCbar`). -/
theorem subGammaOptConst_one_le_sgCombinedBound {a : ℝ} (ha : 0 < a) :
    subGammaOptConst 1 a ≤ sgCombinedBound a := by
  have : Nonempty (Set.Ioc (0 : ℝ) (1 / 2)) := ⟨⟨1 / 2, by norm_num⟩⟩
  rw [subGammaOptConst_one_eq_iSup ha, sgCombinedBound_apply]
  refine ciSup_mono (bddAbove_sgCombinedBound_range ha) fun ⟨p, hp⟩ ↦ ?_
  have hden : 0 < 1 + Real.log (1 / (2 * p)) := one_add_log_one_div_two_mul_pos hp.1 hp.2
  rw [subGammaRatio_apply]
  exact div_le_div_of_nonneg_right (one_sub_mul_subGammaMaxSpread_le_min_bounds hp ha) hden.le

/-- `sgCombinedBound a` is bounded above by `min (1 + 2 * a) (sgUpperFun a)` (`prop:sgCbar`). -/
theorem sgCombinedBound_le_min_upper {a : ℝ} (ha : 0 < a) :
    sgCombinedBound a ≤ min (1 + 2 * a) (sgUpperFun a) := by
  have : Nonempty (Set.Ioc (0 : ℝ) (1 / 2)) := ⟨⟨1 / 2, by norm_num⟩⟩
  rw [sgCombinedBound_apply]
  exact ciSup_le fun ⟨p, hp⟩ ↦ sgCombined_pt_le_min_upper hp ha

/-- Full computable-bound sandwich `max 1 a < subGammaOptConst 1 a ≤ sgCombinedBound a ≤
min (1 + 2 * a) (sgUpperFun a)` for `a > 0` (`prop:sgCbar`). -/
theorem subGammaCombinedBound_sandwich {a : ℝ} (ha : 0 < a) :
    max 1 a < subGammaOptConst 1 a ∧
      subGammaOptConst 1 a ≤ sgCombinedBound a ∧
      sgCombinedBound a ≤ min (1 + 2 * a) (sgUpperFun a) :=
  ⟨max_lt_subGammaOptConst_one ha, subGammaOptConst_one_le_sgCombinedBound ha,
    sgCombinedBound_le_min_upper ha⟩

end ComputableCombinedBound

/-! ### 5. Empirical averages of independent SG members (`results_sg.tex`, `app_se.tex`) -/

section EmpiricalAverage

/-- Convex-order Laplace comparison for empirical averages of independent sub-Gamma random
variables: if `X 0, ..., X (n - 1)` are independent members of `SG(σ^2, α)` (`0 < n`), then
`(n : ℝ)⁻¹ * ∑ i, X i ≤cx subGammaOptConst (σ / √n) (α / n) * L`. -/
theorem isConvexOrderLe_empAvg_laplaceMeasure_of_hasTwoSidedSubGammaMGF
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i : Fin n,
      HasTwoSidedSubGammaMGF (X i) (Real.toNNReal (σ ^ 2)) (Real.toNNReal α) P) :
    IsConvexOrderLe (P.map (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω))
      (TauCeti.Probability.laplaceMeasure 0 (subGammaOptConst (σ / Real.sqrt n) (α / n))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have hsum := HasTwoSidedSubGammaMGF.sum_of_iIndepFun h_indep
    (v := fun _ ↦ Real.toNNReal (σ ^ 2)) (c := fun _ ↦ Real.toNNReal α) (s := Finset.univ)
    fun i _ ↦ hX i
  have hv_sum : ∑ _i ∈ (Finset.univ : Finset (Fin n)), Real.toNNReal (σ ^ 2) =
      n • Real.toNNReal (σ ^ 2) := by
    rw [Finset.sum_const, Finset.card_fin]
  have hc_sup : (Finset.univ : Finset (Fin n)).sup (fun _ ↦ Real.toNNReal α) =
      Real.toNNReal α := Finset.sup_const huniv (Real.toNNReal α)
  rw [hv_sum, hc_sup] at hsum
  have hscale := hsum.const_mul (n : ℝ)⁻¹
  have hv_scaled : ‖(n : ℝ)⁻¹‖₊ ^ 2 * (n • Real.toNNReal (σ ^ 2)) =
      Real.toNNReal ((σ / Real.sqrt n) ^ 2) := by
    ext
    simp only [NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm,
      Real.norm_of_nonneg (inv_pos.mpr hn_pos).le, nsmul_eq_mul,
      NNReal.coe_natCast, Real.coe_toNNReal _ (sq_nonneg _)]
    rw [div_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  have hc_scaled : ‖(n : ℝ)⁻¹‖₊ * Real.toNNReal α = Real.toNNReal (α / n) := by
    ext
    simp only [NNReal.coe_mul, coe_nnNorm, Real.norm_of_nonneg (inv_pos.mpr hn_pos).le,
      Real.coe_toNNReal _ hα.le, Real.coe_toNNReal _ (div_pos hα hn_pos).le, inv_mul_eq_div]
  rw [hv_scaled, hc_scaled] at hscale
  exact isConvexOrderLe_laplaceMeasure_subGammaOptConst_of_hasTwoSidedSubGammaMGF
    (div_pos hσ (Real.sqrt_pos.mpr hn_pos)) (div_pos hα hn_pos) hscale

end EmpiricalAverage

end Papers.arxiv_2609_02398
