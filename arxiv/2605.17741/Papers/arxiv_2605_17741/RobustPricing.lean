module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumin Ma, Daniel Zhuoyu Long, Lijian Lu,
   "From Optimization to Satisficing: Robust Screening under Distributional Ambiguity",
   arXiv:2605.17741, https://arxiv.org/abs/2605.17741. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_17741/README.md.
-/

public import Papers.arxiv_2605_17741.OptimalMechanism
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Robust Pricing, Subdifferential Optimality, and Maximin–Minimax Duality

This module proves the general maximin–minimax pricing duality, subdifferential characterization at
$\pi^*(k)$, optimal randomized-pricing mechanism construction, and the full characterization of
robust satisficing fragility in terms of the minimum fragility-adjusted revenue curve, formalized
under standard Lean axioms.

## Main declarations

- `isoRevStrictSet`, `isoRevWeakSet`: strict and weak upper iso-revenue sets
  $S_+(\pi) = \{x \in (0, 1) \mid \pi / x < \bar{P}_0(x)\}$ and
  $S_-(\pi) = \{x \in (0, 1) \mid \pi / x \le \bar{P}_0(x)\}$.
- `piStar_pos_and_subdiff`: positivity of $\pi^*(k)$ and the subdifferential inequalities
  $k \int_{S_+(\pi^*(k))} x^{-1}\,dx \le 1 \le k \int_{S_-(\pi^*(k))} x^{-1}\,dx$.
- `optimalPriceDensity`, `optimalPriceMeasure`, `optimalDirectMech`: the optimal
  randomized-pricing direct mechanism achieving worst-case fragility-adjusted revenue $\rho^*(k)$.
- `prop1_maximin_eq_minimax`, `prop1_minimax_eq_sInf_ball`: Proposition 1 (`Lm_pricing`) —
  equality of maximin mechanism fragility-adjusted revenue, minimax worst-case monopoly pricing
  revenue, and the Wasserstein-ball radius infimum `\eqref{Eq_robustpricing}`.
- `rs_feasible_iff_le_minFragilityAdjRev`, `rsOptimalFragility_eq_sInf`: Proposition 2
  (`Prop_robustpricing`) — exact characterization of RS feasibility and optimal
  fragility $k_{RS}^*$.

## Source correspondence

- Proposition 1 (`Lm_pricing`, `\eqref{Prob_pricing}` and `\eqref{Eq_robustpricing}`):
  `piStar_pos_and_subdiff`, `prop_robustpricing_and_maximin`, `prop1_maximin_eq_minimax`,
  `prop1_minimax_eq_sInf_ball`.
- Proposition 2 (`Prop_robustpricing`, `\eqref{Eq_optimizationPi}`):
  `expectedRevenue_optimalDirectMech_add_ge`, `rs_feasible_iff_le_minFragilityAdjRev`,
  `rsOptimalFragility_eq_sInf`.
-/

@[expose] public section

namespace Papers.arxiv_2605_17741

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

/-! ### 1. Iso-revenue sets and directional derivatives of `isoRevDist` -/

/-- Strict upper iso-revenue set $\{x \in (0, 1) \mid \pi / x < \bar{P}_0(x)\}$. -/
def isoRevStrictSet (P₀ : Measure ℝ) (pi : ℝ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 | pi / x < ccdf P₀ x}

/-- Weak upper iso-revenue set $\{x \in (0, 1) \mid \pi / x \le \bar{P}_0(x)\}$. -/
def isoRevWeakSet (P₀ : Measure ℝ) (pi : ℝ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 | pi / x ≤ ccdf P₀ x}

/-- Definitional unfolding of `isoRevStrictSet`. -/
theorem isoRevStrictSet_def (P₀ : Measure ℝ) (pi : ℝ) :
    isoRevStrictSet P₀ pi = {x ∈ Ioo (0 : ℝ) 1 | pi / x < ccdf P₀ x} := rfl

/-- Definitional unfolding of `isoRevWeakSet`. -/
theorem isoRevWeakSet_def (P₀ : Measure ℝ) (pi : ℝ) :
    isoRevWeakSet P₀ pi = {x ∈ Ioo (0 : ℝ) 1 | pi / x ≤ ccdf P₀ x} := rfl

/-- `isoRevStrictSet P₀ pi` is Borel measurable. -/
theorem measurableSet_isoRevStrictSet (P₀ : Measure ℝ) (pi : ℝ) :
    MeasurableSet (isoRevStrictSet P₀ pi) :=
  measurableSet_Ioo.inter
    (measurableSet_lt (measurable_const.div measurable_id) (measurable_ccdf P₀))

/-- `isoRevWeakSet P₀ pi` is Borel measurable. -/
theorem measurableSet_isoRevWeakSet (P₀ : Measure ℝ) (pi : ℝ) :
    MeasurableSet (isoRevWeakSet P₀ pi) :=
  measurableSet_Ioo.inter
    (measurableSet_le (measurable_const.div measurable_id) (measurable_ccdf P₀))

/-- `isoRevStrictSet P₀ pi` is contained in `isoRevWeakSet P₀ pi`. -/
theorem isoRevStrictSet_subset_weak (P₀ : Measure ℝ) (pi : ℝ) :
    isoRevStrictSet P₀ pi ⊆ isoRevWeakSet P₀ pi := fun _ hx ↦ ⟨hx.1, hx.2.le⟩

private lemma one_div_le_of_mem_isoRevWeakSet {P₀ : Measure ℝ} {pi : ℝ} (hpi : 0 < pi)
    {x : ℝ} (hx : x ∈ isoRevWeakSet P₀ pi) : 1 / x ≤ 1 / pi := by
  have hpi_le_x : pi ≤ x := (div_le_one hx.1.1).mp (hx.2.trans (ccdf_le_one P₀ x))
  exact one_div_le_one_div_of_le hpi hpi_le_x

/-- For `pi > 0`, `x ↦ 1 / x` is Lebesgue integrable on `isoRevWeakSet P₀ pi`. -/
theorem integrableOn_one_div_isoRevWeakSet (P₀ : Measure ℝ) {pi : ℝ} (hpi : 0 < pi) :
    IntegrableOn (fun x : ℝ ↦ 1 / x) (isoRevWeakSet P₀ pi) volume := by
  have hmeas : MeasurableSet (isoRevWeakSet P₀ pi) := measurableSet_isoRevWeakSet P₀ pi
  have hsub : isoRevWeakSet P₀ pi ⊆ Ioc 0 1 := fun _ hx ↦ ⟨hx.1.1, hx.1.2.le⟩
  have hfin : volume (isoRevWeakSet P₀ pi) ≠ ⊤ :=
    (measure_mono hsub |>.trans_lt measure_Ioc_lt_top).ne
  refine (integrableOn_const (C := 1 / pi) (hs := hfin)).mono'
    (measurable_const.div measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hmeas] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr hx.1.1.le)]
  exact one_div_le_of_mem_isoRevWeakSet hpi hx

/-- For `pi > 0`, `x ↦ 1 / x` is Lebesgue integrable on `isoRevStrictSet P₀ pi`. -/
theorem integrableOn_one_div_isoRevStrictSet (P₀ : Measure ℝ) {pi : ℝ} (hpi : 0 < pi) :
    IntegrableOn (fun x : ℝ ↦ 1 / x) (isoRevStrictSet P₀ pi) volume :=
  (integrableOn_one_div_isoRevWeakSet P₀ hpi).mono_set (isoRevStrictSet_subset_weak P₀ pi)

private lemma isoRevDist_sub_right_lim {P₀ : Measure ℝ} {pi : ℝ} (hpi : 0 < pi) :
    Tendsto (fun t : ℝ ↦ (isoRevDist P₀ pi - isoRevDist P₀ (pi + t)) / t) (𝓝[>] 0)
      (𝓝 (∫ x in isoRevStrictSet P₀ pi, 1 / x)) := by
  let g : ℝ → ℝ → ℝ := fun t x ↦
    (max (ccdf P₀ x - pi / x) 0 - max (ccdf P₀ x - (pi + t) / x) 0) / t
  have heq : ∀ t > (0 : ℝ), (isoRevDist P₀ pi - isoRevDist P₀ (pi + t)) / t =
      ∫ x in Ioo (0 : ℝ) 1, g t x := by
    intro t ht
    rw [isoRevDist_def, isoRevDist_def, ← intervalIntegral.integral_sub
      (intervalIntegrable_isoRevIntegrand P₀ hpi.le)
      (intervalIntegrable_isoRevIntegrand P₀ (by linarith)),
      intervalIntegral.integral_of_le zero_le_one,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_div]
  have hlim_int : ∫ x in Ioo (0 : ℝ) 1, (isoRevStrictSet P₀ pi).indicator (fun x ↦ 1 / x) x =
      ∫ x in isoRevStrictSet P₀ pi, 1 / x := by
    rw [MeasureTheory.integral_indicator (measurableSet_isoRevStrictSet P₀ pi),
      Measure.restrict_restrict (measurableSet_isoRevStrictSet P₀ pi),
      inter_eq_left.mpr (fun _ (hx : _ ∈ isoRevStrictSet P₀ pi) ↦ hx.1)]
  rw [← hlim_int]
  have hlim_g : Tendsto (fun t : ℝ ↦ ∫ x in Ioo (0 : ℝ) 1, g t x) (𝓝[>] 0)
      (𝓝 (∫ x in Ioo (0 : ℝ) 1, (isoRevStrictSet P₀ pi).indicator (fun x ↦ 1 / x) x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ (isoRevStrictSet P₀ pi).indicator (fun x ↦ 1 / x) x) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t _
      exact ((((measurable_ccdf P₀).sub (measurable_const.div measurable_id)).max
          measurable_const).sub
        (((measurable_ccdf P₀).sub (measurable_const.div measurable_id)).max measurable_const)
        |>.div_const t).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := mem_Ioi.mp ht
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      dsimp only [g]
      have hnonneg : 0 ≤ g t x := div_nonneg (sub_nonneg.mpr (max_le_max
        (sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) hx.1.le) _) le_rfl)) ht_pos.le
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      by_cases hmem : x ∈ isoRevStrictSet P₀ pi
      · rw [Set.indicator_of_mem hmem, div_le_iff₀ ht_pos]
        have h1 : 0 ≤ ccdf P₀ x - pi / x := sub_nonneg.mpr hmem.2.le
        rw [max_eq_left h1]
        have hle : ccdf P₀ x - (pi + t) / x ≤ max (ccdf P₀ x - (pi + t) / x) 0 := le_max_left _ _
        have heq' : (ccdf P₀ x - pi / x) - (ccdf P₀ x - (pi + t) / x) = 1 / x * t := by ring
        linarith
      · rw [Set.indicator_of_notMem hmem]
        have hle : ccdf P₀ x ≤ pi / x := by
          by_contra hlt; exact hmem ⟨hx, not_le.mp hlt⟩
        have hle2 : ccdf P₀ x ≤ (pi + t) / x :=
          hle.trans (div_le_div_of_nonneg_right (by linarith) hx.1.le)
        dsimp only [g]
        rw [max_eq_right (sub_nonpos.mpr hle), max_eq_right (sub_nonpos.mpr hle2), sub_self,
          zero_div]
    · change IntegrableOn ((isoRevStrictSet P₀ pi).indicator (fun x ↦ 1 / x)) (Ioo 0 1) volume
      rw [integrableOn_indicator_iff (measurableSet_isoRevStrictSet P₀ pi).nullMeasurableSet,
        inter_eq_left.mpr (fun _ (hx : _ ∈ isoRevStrictSet P₀ pi) ↦ hx.1)]
      exact integrableOn_one_div_isoRevStrictSet P₀ hpi
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      by_cases hmem : x ∈ isoRevStrictSet P₀ pi
      · rw [Set.indicator_of_mem hmem]
        have hpos_diff : 0 < ccdf P₀ x - pi / x := sub_pos.mpr hmem.2
        have hmem_nhds : Ioo (0 : ℝ) (x * (ccdf P₀ x - pi / x)) ∈ 𝓝[>] (0 : ℝ) :=
          inter_mem_nhdsWithin _ (Iio_mem_nhds (mul_pos hx.1 hpos_diff))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin, hmem_nhds] with t ht0 ht_lt
        have ht_pos : 0 < t := mem_Ioi.mp ht0
        have ht_bd : t < (ccdf P₀ x - pi / x) * x :=
          (mem_Iio.mp ht_lt.2).trans_eq (mul_comm _ _)
        have hdiv_bd : t / x < ccdf P₀ x - pi / x := (div_lt_iff₀ hx.1).mpr ht_bd
        have h2 : 0 ≤ ccdf P₀ x - (pi + t) / x := by
          have : ccdf P₀ x - (pi + t) / x = (ccdf P₀ x - pi / x) - t / x := by ring
          linarith
        dsimp only [g]
        rw [max_eq_left hpos_diff.le, max_eq_left h2]
        field_simp [ht_pos.ne', hx.1.ne']; ring
      · rw [Set.indicator_of_notMem hmem]
        have hle : ccdf P₀ x ≤ pi / x := by
          by_contra hlt; exact hmem ⟨hx, not_le.mp hlt⟩
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht0
        have hle2 : ccdf P₀ x ≤ (pi + t) / x :=
          hle.trans (div_le_div_of_nonneg_right (by linarith [mem_Ioi.mp ht0]) hx.1.le)
        dsimp only [g]
        simp [max_eq_right (sub_nonpos.mpr hle), max_eq_right (sub_nonpos.mpr hle2)]
  refine hlim_g.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (heq t (mem_Ioi.mp ht)).symm

private lemma isoRevDist_sub_left_lim {P₀ : Measure ℝ} {pi : ℝ} (hpi : 0 < pi) :
    Tendsto (fun t : ℝ ↦ (isoRevDist P₀ (pi - t) - isoRevDist P₀ pi) / t) (𝓝[>] 0)
      (𝓝 (∫ x in isoRevWeakSet P₀ pi, 1 / x)) := by
  let g : ℝ → ℝ → ℝ := fun t x ↦
    (max (ccdf P₀ x - (pi - t) / x) 0 - max (ccdf P₀ x - pi / x) 0) / t
  have heq : ∀ t ∈ Ioo (0 : ℝ) pi, (isoRevDist P₀ (pi - t) - isoRevDist P₀ pi) / t =
      ∫ x in Ioo (0 : ℝ) 1, g t x := by
    intro t ht
    rw [isoRevDist_def, isoRevDist_def, ← intervalIntegral.integral_sub
      (intervalIntegrable_isoRevIntegrand P₀ (by linarith [ht.2]))
      (intervalIntegrable_isoRevIntegrand P₀ hpi.le),
      intervalIntegral.integral_of_le zero_le_one,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_div]
  have hlim_int : ∫ x in Ioo (0 : ℝ) 1, (isoRevWeakSet P₀ pi).indicator (fun x ↦ 1 / x) x =
      ∫ x in isoRevWeakSet P₀ pi, 1 / x := by
    rw [MeasureTheory.integral_indicator (measurableSet_isoRevWeakSet P₀ pi),
      Measure.restrict_restrict (measurableSet_isoRevWeakSet P₀ pi),
      inter_eq_left.mpr (fun _ (hx : _ ∈ isoRevWeakSet P₀ pi) ↦ hx.1)]
  rw [← hlim_int]
  have hIoo_nhds : Ioo (0 : ℝ) (pi / 2) ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds (half_pos hpi))
  have hlim_g : Tendsto (fun t : ℝ ↦ ∫ x in Ioo (0 : ℝ) 1, g t x) (𝓝[>] 0)
      (𝓝 (∫ x in Ioo (0 : ℝ) 1, (isoRevWeakSet P₀ pi).indicator (fun x ↦ 1 / x) x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ (isoRevWeakSet P₀ (pi / 2)).indicator (fun x ↦ 1 / x) x) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t _
      exact ((((measurable_ccdf P₀).sub (measurable_const.div measurable_id)).max
          measurable_const).sub
        (((measurable_ccdf P₀).sub (measurable_const.div measurable_id)).max measurable_const)
        |>.div_const t).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin, hIoo_nhds] with t ht0 ht_lt
      have ht_pos : 0 < t := mem_Ioi.mp ht0
      have ht_bd : t < pi / 2 := (mem_Iio.mp ht_lt.2)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      dsimp only [g]
      have hnonneg : 0 ≤ g t x := div_nonneg (sub_nonneg.mpr (max_le_max
        (sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) hx.1.le) _) le_rfl)) ht_pos.le
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      by_cases hmem2 : x ∈ isoRevWeakSet P₀ (pi / 2)
      · rw [Set.indicator_of_mem hmem2, div_le_iff₀ ht_pos]
        have h1 : max (ccdf P₀ x - (pi - t) / x) 0 - max (ccdf P₀ x - pi / x) 0 ≤ t / x := by
          have hlip := max_sub_max_le_max (ccdf P₀ x - (pi - t) / x) 0 (ccdf P₀ x - pi / x) 0
          have heq1 : (ccdf P₀ x - (pi - t) / x) - (ccdf P₀ x - pi / x) = t / x := by ring
          rw [heq1, sub_self] at hlip
          exact hlip.trans (max_le le_rfl (div_nonneg ht_pos.le hx.1.le))
        linarith [show 1 / x * t = t / x by ring]
      · rw [Set.indicator_of_notMem hmem2]
        have hlt : ccdf P₀ x < (pi / 2) / x := by
          by_contra hge; exact hmem2 ⟨hx, not_lt.mp hge⟩
        have hlt1 : ccdf P₀ x < (pi - t) / x :=
          hlt.trans (div_lt_div_of_pos_right (by linarith) hx.1)
        have hlt2 : ccdf P₀ x < pi / x := hlt1.trans (div_lt_div_of_pos_right (by linarith) hx.1)
        dsimp only [g]
        rw [max_eq_right (sub_nonpos.mpr hlt1.le), max_eq_right (sub_nonpos.mpr hlt2.le),
          sub_self, zero_div]
    · change IntegrableOn ((isoRevWeakSet P₀ (pi / 2)).indicator (fun x ↦ 1 / x)) (Ioo 0 1) volume
      rw [integrableOn_indicator_iff (measurableSet_isoRevWeakSet P₀ (pi / 2)).nullMeasurableSet,
        inter_eq_left.mpr (fun _ (hx : _ ∈ isoRevWeakSet P₀ (pi / 2)) ↦ hx.1)]
      exact integrableOn_one_div_isoRevWeakSet P₀ (half_pos hpi)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      by_cases hmem : x ∈ isoRevWeakSet P₀ pi
      · rw [Set.indicator_of_mem hmem]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin, hIoo_nhds] with t ht0 _
        have ht_pos : 0 < t := mem_Ioi.mp ht0
        have h1 : 0 ≤ ccdf P₀ x - pi / x := sub_nonneg.mpr hmem.2
        have h2 : 0 ≤ ccdf P₀ x - (pi - t) / x :=
          h1.trans (sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) hx.1.le) _)
        dsimp only [g]
        rw [max_eq_left h2, max_eq_left h1]
        field_simp [ht_pos.ne', hx.1.ne']; ring
      · rw [Set.indicator_of_notMem hmem]
        have hlt : ccdf P₀ x < pi / x := by
          by_contra hge; exact hmem ⟨hx, not_lt.mp hge⟩
        have hpos_diff : 0 < pi / x - ccdf P₀ x := sub_pos.mpr hlt
        have hnhds : Ioo (0 : ℝ) (min (pi / 2) (x * (pi / x - ccdf P₀ x))) ∈ 𝓝[>] (0 : ℝ) :=
          inter_mem_nhdsWithin _ (Iio_mem_nhds (lt_min (half_pos hpi) (mul_pos hx.1 hpos_diff)))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin, hnhds] with t _ ht_lt
        have ht_bd : t < (pi / x - ccdf P₀ x) * x :=
          ((mem_Iio.mp ht_lt.2).trans_le (min_le_right _ _)).trans_eq (mul_comm _ _)
        have hdiv_bd : t / x < pi / x - ccdf P₀ x := (div_lt_iff₀ hx.1).mpr ht_bd
        have hlt1 : ccdf P₀ x < (pi - t) / x := by
          have : (pi - t) / x = pi / x - t / x := by ring
          linarith
        dsimp only [g]
        simp [max_eq_right (sub_nonpos.mpr hlt1.le), max_eq_right (sub_nonpos.mpr hlt.le)]
  refine hlim_g.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hIoo_nhds] with t ht0 ht_lt
  exact (heq t ⟨mem_Ioi.mp ht0, (mem_Iio.mp ht_lt.2).trans (half_lt_self hpi)⟩).symm

/-- First-order optimality (subdifferential) inequalities at $\pi^*(k)$ when $0 < \Pi_0$:
1. $0 < \pi^*(k)$ for all $k > 0$;
2. $k \int_{S_+(\pi^*(k))} x^{-1} \, dx \le 1 \le k \int_{S_-(\pi^*(k))} x^{-1} \, dx$. -/
theorem piStar_pos_and_subdiff {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {k : ℝ} (hk : 0 < k)
    (hmax : 0 < maxPostedRevenue P₀) :
    0 < piStar P₀ k ∧
      k * (∫ x in isoRevStrictSet P₀ (piStar P₀ k), 1 / x) ≤ 1 ∧
      1 ≤ k * (∫ x in isoRevWeakSet P₀ (piStar P₀ k), 1 / x) := by
  have := hP₀.isProbabilityMeasure
  set pi := piStar P₀ k
  have hpi_mem : pi ∈ Icc (0 : ℝ) (maxPostedRevenue P₀) := piStar_mem_Icc hP₀ k
  have hpi_min : IsMinOn (fun x ↦ fragilityAdjRev P₀ x k)
      (Icc (0 : ℝ) (maxPostedRevenue P₀)) pi := isMinOn_piStar hP₀ k
  have hpi_pos : 0 < pi := by
    by_contra hle0
    have hpi0 : pi = 0 := le_antisymm (not_lt.mp hle0) hpi_mem.1
    obtain ⟨x₀, hx₀, hgr⟩ := exists_isGreatest_postedRevenue P₀
    have hx₀_eq : postedRevenue P₀ x₀ = maxPostedRevenue P₀ := hgr.csSup_eq.symm
    have hx₀_pos : 0 < x₀ := by
      by_contra hx0
      have hx0_eq0 : x₀ = 0 := le_antisymm (not_lt.mp hx0) hx₀.1
      rw [← hx₀_eq, postedRevenue_def, hx0_eq0, zero_mul] at hmax
      exact lt_irrefl 0 hmax
    have hx₀_ccdf : maxPostedRevenue P₀ / x₀ ≤ leftCcdf P₀ x₀ := by
      rw [div_le_iff₀ hx₀_pos, mul_comm, ← postedRevenue_def, hx₀_eq]
    let c : ℝ := maxPostedRevenue P₀ / x₀
    have hc_pos : 0 < c := div_pos hmax hx₀_pos
    let N : ℕ := Nat.ceil (2 / k) + 1
    let δ : ℝ := x₀ * Real.exp (-(N : ℝ))
    have hδ_pos : 0 < δ := mul_pos hx₀_pos (Real.exp_pos _)
    have hN_pos : (0 : ℝ) < N := by positivity
    have hδ_lt : δ < x₀ := mul_lt_of_lt_one_right hx₀_pos (Real.exp_lt_one_iff.mpr (by linarith))
    let t : ℝ := min (maxPostedRevenue P₀) (c * δ)
    have ht_pos : 0 < t := lt_min hmax (mul_pos hc_pos hδ_pos)
    have ht_mem : t ∈ Icc (0 : ℝ) (maxPostedRevenue P₀) := ⟨ht_pos.le, min_le_left _ _⟩
    have ht_le_cd : t ≤ c * δ := min_le_right _ _
    have hint_eq : ∫ x in δ..x₀, (1 / x : ℝ) = (N : ℝ) := by
      have heq_inv : ∫ x in δ..x₀, (1 / x : ℝ) = ∫ x in δ..x₀, x⁻¹ :=
        intervalIntegral.integral_congr fun _ _ ↦ one_div _
      rw [heq_inv, integral_inv_of_pos hδ_pos hx₀_pos]
      have hdiv : x₀ / δ = Real.exp (N : ℝ) := by
        dsimp only [δ]
        rw [div_mul_eq_div_div, div_self hx₀_pos.ne', one_div, ← Real.exp_neg, neg_neg]
      rw [hdiv, Real.log_exp]
    have hdiff_ge : t * (N : ℝ) ≤ isoRevDist P₀ 0 - isoRevDist P₀ t := by
      rw [isoRevDist_def, isoRevDist_def, ← intervalIntegral.integral_sub
        (intervalIntegrable_isoRevIntegrand P₀ le_rfl)
        (intervalIntegrable_isoRevIntegrand P₀ ht_pos.le)]
      have hint_ge_ind : t * ∫ x in δ..x₀, (1 / x : ℝ) ≤
          ∫ x in (0 : ℝ)..1, (max (ccdf P₀ x - 0 / x) 0 - max (ccdf P₀ x - t / x) 0) := by
        have hsub_oo : Ioo δ x₀ ⊆ Ioc 0 1 := fun x hx ↦ ⟨hδ_pos.trans hx.1, hx.2.le.trans hx₀.2⟩
        have hf_int : IntegrableOn
            (fun x ↦ max (ccdf P₀ x - 0 / x) 0 - max (ccdf P₀ x - t / x) 0) (Ioc 0 1) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
            ((intervalIntegrable_isoRevIntegrand P₀ le_rfl).sub
              (intervalIntegrable_isoRevIntegrand P₀ ht_pos.le))
        have hg_int : IntegrableOn (fun x : ℝ ↦ t * (1 / x)) (Ioo δ x₀) volume := by
          have hint_x : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume δ x₀ :=
            intervalIntegral.intervalIntegrable_inv (fun y hy ↦ by
              rw [uIcc_of_le hδ_lt.le] at hy; exact (hδ_pos.trans_le hy.1).ne')
              continuousOn_id
          have hmul := hint_x.const_mul t
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_lt.le] at hmul
          have hmul' : IntegrableOn (fun x : ℝ ↦ t * (1 / x)) (Ioc δ x₀) volume := by
            simpa only [one_div] using hmul
          exact hmul'.mono_set Ioo_subset_Ioc_self
        have hmono1 : ∫ x in Ioo δ x₀, t * (1 / x) ≤
            ∫ x in Ioo δ x₀, (max (ccdf P₀ x - 0 / x) 0 - max (ccdf P₀ x - t / x) 0) := by
          refine setIntegral_mono_on hg_int (hf_int.mono_set hsub_oo) measurableSet_Ioo
            fun x hx ↦ ?_
          have hx_pos : 0 < x := hδ_pos.trans hx.1
          have hccdf_ge : c ≤ ccdf P₀ x := hx₀_ccdf.trans (by
            rw [leftCcdf_def, ccdf_eq_measureReal_Ioi]
            exact measureReal_mono (Ici_subset_Ioi.mpr hx.2))
          have ht_div : t / x ≤ c := by
            calc t / x ≤ (c * δ) / x := div_le_div_of_nonneg_right ht_le_cd hx_pos.le
              _ ≤ (c * δ) / δ := div_le_div_of_nonneg_left (mul_pos hc_pos hδ_pos).le hδ_pos hx.1.le
              _ = c := mul_div_cancel_right₀ c hδ_pos.ne'
          have h2 : 0 ≤ ccdf P₀ x - t / x := sub_nonneg.mpr (ht_div.trans hccdf_ge)
          rw [zero_div, sub_zero, max_eq_left (ccdf_nonneg P₀ x), max_eq_left h2]
          linarith [show t * (1 / x) = t / x by ring]
        have hmono2 :
            ∫ x in Ioo δ x₀, (max (ccdf P₀ x - 0 / x) 0 - max (ccdf P₀ x - t / x) 0) ≤
              ∫ x in Ioc (0 : ℝ) 1, (max (ccdf P₀ x - 0 / x) 0 - max (ccdf P₀ x - t / x) 0) := by
          refine setIntegral_mono_set hf_int ?_ (Eventually.of_forall hsub_oo)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact sub_nonneg.mpr (max_le_max
            (sub_le_sub_left (div_le_div_of_nonneg_right ht_pos.le hx.1.le) _) le_rfl)
        rw [intervalIntegral.integral_of_le hδ_lt.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          ← integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
        exact hmono1.trans hmono2
      rw [hint_eq] at hint_ge_ind; exact hint_ge_ind
    have hNk : 2 / k ≤ (N : ℝ) := by
      have hceil := Nat.le_ceil (2 / k)
      have : (Nat.ceil (2 / k) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    have hmin_le : fragilityAdjRev P₀ pi k ≤ fragilityAdjRev P₀ t k := hpi_min ht_mem
    rw [hpi0] at hmin_le
    simp only [fragilityAdjRev_def, zero_add] at hmin_le
    have hcontr : k * (t * (N : ℝ)) ≤ t := by nlinarith [hdiff_ge, hmin_le]
    have hkn : k * (N : ℝ) ≥ 2 := by
      calc k * (N : ℝ) ≥ k * (2 / k) := mul_le_mul_of_nonneg_left hNk hk.le
        _ = 2 := mul_div_cancel₀ 2 hk.ne'
    nlinarith [ht_pos]
  refine ⟨hpi_pos, ?_, ?_⟩
  · by_cases htop : pi = maxPostedRevenue P₀
    · have hempty : isoRevStrictSet P₀ pi = ∅ := by
        ext x
        simp only [isoRevStrictSet, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
          not_lt]
        intro hx
        rw [htop]
        refine (le_div_iff₀ hx.1).mpr ?_
        have h1 : x * ccdf P₀ x ≤ x * leftCcdf P₀ x :=
          mul_le_mul_of_nonneg_left (ccdf_le_leftCcdf P₀ x) hx.1.le
        have h2 : x * leftCcdf P₀ x ≤ maxPostedRevenue P₀ :=
          le_maxPostedRevenue P₀ ⟨hx.1.le, hx.2.le⟩
        linarith
      simp [hempty]
    · have hlt_max : pi < maxPostedRevenue P₀ := lt_of_le_of_ne hpi_mem.2 htop
      have hge0 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          0 ≤ (fragilityAdjRev P₀ (pi + t) k - fragilityAdjRev P₀ pi k) / t := by
        have hnhds : Ioo (0 : ℝ) (maxPostedRevenue P₀ - pi) ∈ 𝓝[>] (0 : ℝ) :=
          inter_mem_nhdsWithin _ (Iio_mem_nhds (sub_pos.mpr hlt_max))
        filter_upwards [self_mem_nhdsWithin, hnhds] with t ht0 ht_lt
        have ht_pos : 0 < t := mem_Ioi.mp ht0
        have hmem_pt : pi + t ∈ Icc (0 : ℝ) (maxPostedRevenue P₀) :=
          ⟨by linarith [hpi_mem.1], by linarith [mem_Iio.mp ht_lt.2]⟩
        exact div_nonneg (sub_nonneg.mpr (hpi_min hmem_pt)) ht_pos.le
      have htend : Tendsto (fun t ↦ (fragilityAdjRev P₀ (pi + t) k - fragilityAdjRev P₀ pi k) / t)
          (𝓝[>] 0) (𝓝 (1 - k * ∫ x in isoRevStrictSet P₀ pi, 1 / x)) := by
        have heq_fun : ∀ᶠ t in 𝓝[>] (0 : ℝ),
            1 - k * ((isoRevDist P₀ pi - isoRevDist P₀ (pi + t)) / t) =
              (fragilityAdjRev P₀ (pi + t) k - fragilityAdjRev P₀ pi k) / t := by
          filter_upwards [self_mem_nhdsWithin] with t ht0
          have ht_pos : 0 < t := mem_Ioi.mp ht0
          simp only [fragilityAdjRev_def]
          field_simp [ht_pos.ne']; ring
        refine Tendsto.congr' heq_fun ?_
        exact tendsto_const_nhds.sub (tendsto_const_nhds.mul (isoRevDist_sub_right_lim hpi_pos))
      have hlim_ge0 : 0 ≤ 1 - k * ∫ x in isoRevStrictSet P₀ pi, 1 / x :=
        ge_of_tendsto htend hge0
      linarith
  · have hge0 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        0 ≤ (fragilityAdjRev P₀ (pi - t) k - fragilityAdjRev P₀ pi k) / t := by
      have hnhds : Ioo (0 : ℝ) pi ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iio_mem_nhds hpi_pos)
      filter_upwards [self_mem_nhdsWithin, hnhds] with t ht0 ht_lt
      have ht_pos : 0 < t := mem_Ioi.mp ht0
      have hmem_pt : pi - t ∈ Icc (0 : ℝ) (maxPostedRevenue P₀) :=
        ⟨by linarith [mem_Iio.mp ht_lt.2], by linarith [hpi_mem.2]⟩
      exact div_nonneg (sub_nonneg.mpr (hpi_min hmem_pt)) ht_pos.le
    have htend : Tendsto (fun t ↦ (fragilityAdjRev P₀ (pi - t) k - fragilityAdjRev P₀ pi k) / t)
        (𝓝[>] 0) (𝓝 (-1 + k * ∫ x in isoRevWeakSet P₀ pi, 1 / x)) := by
      have heq_fun : ∀ᶠ t in 𝓝[>] (0 : ℝ),
            -1 + k * ((isoRevDist P₀ (pi - t) - isoRevDist P₀ pi) / t) =
              (fragilityAdjRev P₀ (pi - t) k - fragilityAdjRev P₀ pi k) / t := by
        filter_upwards [self_mem_nhdsWithin] with t ht0
        have ht_pos : 0 < t := mem_Ioi.mp ht0
        simp only [fragilityAdjRev_def]
        field_simp [ht_pos.ne']; ring
      refine Tendsto.congr' heq_fun ?_
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul (isoRevDist_sub_left_lim hpi_pos))
    have hlim_ge0 : 0 ≤ -1 + k * ∫ x in isoRevWeakSet P₀ pi, 1 / x :=
      ge_of_tendsto htend hge0
    linarith

/-! ### 2. Optimal randomized-pricing mechanism, Proposition 1, and Proposition 2 -/

/-- Interpolation weight $\theta \in [0, 1]$ on $S_-(\pi) \setminus S_+(\pi)$ so that the optimal
price density integrates to $1$. -/
noncomputable def optimalDensityWeight (P₀ : Measure ℝ) (pi k : ℝ) : ℝ :=
  let a := ∫ x in isoRevStrictSet P₀ pi, 1 / x
  let b := ∫ x in isoRevWeakSet P₀ pi, 1 / x
  if b ≤ a then 0 else min 1 (max 0 ((1 / k - a) / (b - a)))

/-- Optimal price density $g(x)$ on `(0, 1)`: equal to $k / x$ on $S_+(\pi)$,
$\theta k / x$ on $S_-(\pi) \setminus S_+(\pi)$, and $0$ elsewhere. -/
noncomputable def optimalPriceDensity (P₀ : Measure ℝ) (pi k x : ℝ) : ℝ :=
  by
    classical
    exact if x ∈ isoRevStrictSet P₀ pi then k / x
      else if x ∈ isoRevWeakSet P₀ pi then (optimalDensityWeight P₀ pi k) * (k / x)
      else 0

/-- On `isoRevStrictSet P₀ pi`, `optimalPriceDensity P₀ pi k x = k / x`. -/
theorem optimalPriceDensity_of_mem_strict {P₀ : Measure ℝ} {pi k x : ℝ}
    (hx : x ∈ isoRevStrictSet P₀ pi) : optimalPriceDensity P₀ pi k x = k / x := by
  classical
  simp [optimalPriceDensity, hx]

/-- On `isoRevWeakSet P₀ pi \ isoRevStrictSet P₀ pi`, `optimalPriceDensity P₀ pi k x` equals
`optimalDensityWeight P₀ pi k * (k / x)`. -/
theorem optimalPriceDensity_of_mem_weak_not_strict {P₀ : Measure ℝ} {pi k x : ℝ}
    (hs : x ∉ isoRevStrictSet P₀ pi) (hw : x ∈ isoRevWeakSet P₀ pi) :
    optimalPriceDensity P₀ pi k x = optimalDensityWeight P₀ pi k * (k / x) := by
  classical
  simp [optimalPriceDensity, hs, hw]

/-- Outside `isoRevWeakSet P₀ pi`, `optimalPriceDensity P₀ pi k x = 0`. -/
theorem optimalPriceDensity_of_notMem_weak {P₀ : Measure ℝ} {pi k x : ℝ}
    (hw : x ∉ isoRevWeakSet P₀ pi) : optimalPriceDensity P₀ pi k x = 0 := by
  classical
  have hs : x ∉ isoRevStrictSet P₀ pi := fun h ↦ hw (isoRevStrictSet_subset_weak P₀ pi h)
  simp [optimalPriceDensity, hs, hw]

private lemma optimalDensityWeight_mem_Icc (P₀ : Measure ℝ) (pi k : ℝ) :
    optimalDensityWeight P₀ pi k ∈ Icc (0 : ℝ) 1 := by
  dsimp only [optimalDensityWeight]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- `optimalPriceDensity P₀ pi k` is Borel measurable. -/
theorem measurable_optimalPriceDensity (P₀ : Measure ℝ) (pi k : ℝ) :
    Measurable (optimalPriceDensity P₀ pi k) := by
  classical
  have hfun : optimalPriceDensity P₀ pi k = fun x ↦
      if x ∈ isoRevStrictSet P₀ pi then k / x
      else if x ∈ isoRevWeakSet P₀ pi then (optimalDensityWeight P₀ pi k) * (k / x)
      else 0 := rfl
  rw [hfun]
  refine Measurable.ite (measurableSet_isoRevStrictSet P₀ pi)
    (measurable_const.div measurable_id) ?_
  exact Measurable.ite (measurableSet_isoRevWeakSet P₀ pi)
    (measurable_const.mul (measurable_const.div measurable_id)) measurable_const

/-- `optimalPriceDensity P₀ pi k` is nonnegative whenever `0 ≤ k`. -/
theorem optimalPriceDensity_nonneg (P₀ : Measure ℝ) {pi k : ℝ} (hk : 0 ≤ k) (x : ℝ) :
    0 ≤ optimalPriceDensity P₀ pi k x := by
  classical
  dsimp only [optimalPriceDensity]
  split_ifs with h1 h2
  · exact div_nonneg hk h1.1.1.le
  · exact mul_nonneg (optimalDensityWeight_mem_Icc P₀ pi k).1 (div_nonneg hk h2.1.1.le)
  · exact le_rfl

private lemma optimalPriceDensity_eq_zero_of_notMem {P₀ : Measure ℝ} {pi k x : ℝ}
    (hx : x ∉ Ioo (0 : ℝ) 1) : optimalPriceDensity P₀ pi k x = 0 := by
  classical
  dsimp only [optimalPriceDensity]
  split_ifs with h1 h2
  · exact absurd h1.1 hx
  · exact absurd h2.1 hx
  · rfl

/-- For `pi > 0`, `optimalPriceDensity P₀ pi k` is Lebesgue integrable on `(0, 1]`. -/
theorem integrableOn_optimalPriceDensity {P₀ : Measure ℝ} {pi k : ℝ} (hpi : 0 < pi) :
    IntegrableOn (optimalPriceDensity P₀ pi k) (Ioc 0 1) volume := by
  classical
  have hint_w : IntegrableOn (fun x ↦ |k| * (1 / x)) (isoRevWeakSet P₀ pi) volume :=
    (integrableOn_one_div_isoRevWeakSet P₀ hpi).const_mul |k|
  have hsub : isoRevWeakSet P₀ pi ⊆ Ioc 0 1 := fun _ hx ↦ ⟨hx.1.1, hx.1.2.le⟩
  have hint_ind : IntegrableOn
      ((isoRevWeakSet P₀ pi).indicator (fun x ↦ |k| * (1 / x))) (Ioc 0 1) volume := by
    rw [integrableOn_indicator_iff (measurableSet_isoRevWeakSet P₀ pi).nullMeasurableSet,
      inter_eq_left.mpr hsub]
    exact hint_w
  refine hint_ind.mono' (measurable_optimalPriceDensity P₀ pi k).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
  dsimp only [optimalPriceDensity]
  split_ifs with h1 h2
  · have hmem : x ∈ isoRevWeakSet P₀ pi := isoRevStrictSet_subset_weak P₀ pi h1
    rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_div, abs_of_pos h1.1.1, mul_one_div]
  · rw [Set.indicator_of_mem h2, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos h2.1.1,
      abs_of_nonneg (optimalDensityWeight_mem_Icc P₀ pi k).1, mul_one_div]
    exact mul_le_of_le_one_left (div_nonneg (abs_nonneg k) h2.1.1.le)
      (optimalDensityWeight_mem_Icc P₀ pi k).2
  · rw [Set.indicator_of_notMem h2, norm_zero]

private lemma integral_optimalPriceDensity_eq_one {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {k : ℝ} (hk : 0 < k) (hmax : 0 < maxPostedRevenue P₀) :
    ∫ x in Ioc (0 : ℝ) 1, optimalPriceDensity P₀ (piStar P₀ k) k x = 1 := by
  classical
  have := hP₀.isProbabilityMeasure
  set pi := piStar P₀ k
  obtain ⟨hpi_pos, hlo, hhi⟩ := piStar_pos_and_subdiff hP₀ hk hmax
  set a := ∫ x in isoRevStrictSet P₀ pi, 1 / x
  set b := ∫ x in isoRevWeakSet P₀ pi, 1 / x
  set θ := optimalDensityWeight P₀ pi k
  have ha_le_b : a ≤ b := setIntegral_mono_set (integrableOn_one_div_isoRevWeakSet P₀ hpi_pos)
    (by
      filter_upwards [ae_restrict_mem (measurableSet_isoRevWeakSet P₀ pi)] with x hx
      exact one_div_nonneg.mpr hx.1.1.le)
    (Eventually.of_forall (isoRevStrictSet_subset_weak P₀ pi))
  have hsub_s : isoRevStrictSet P₀ pi ⊆ Ioc 0 1 := fun _ hx ↦ ⟨hx.1.1, hx.1.2.le⟩
  have hsub_w : isoRevWeakSet P₀ pi ⊆ Ioc 0 1 := fun _ hx ↦ ⟨hx.1.1, hx.1.2.le⟩
  have hdecom : ∀ x ∈ Ioc (0 : ℝ) 1,
      optimalPriceDensity P₀ pi k x =
        k * ((1 - θ) * (isoRevStrictSet P₀ pi).indicator (fun y ↦ 1 / y) x +
          θ * (isoRevWeakSet P₀ pi).indicator (fun y ↦ 1 / y) x) := by
    intro x _
    dsimp only [optimalPriceDensity]
    split_ifs with h1 h2
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (isoRevStrictSet_subset_weak P₀ pi h1)]
      ring
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2]
      ring
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      ring
  have hint_s : IntegrableOn ((isoRevStrictSet P₀ pi).indicator (fun y ↦ 1 / y)) (Ioc 0 1)
      volume := by
    rw [integrableOn_indicator_iff (measurableSet_isoRevStrictSet P₀ pi).nullMeasurableSet,
      inter_eq_left.mpr hsub_s]
    exact integrableOn_one_div_isoRevStrictSet P₀ hpi_pos
  have hint_w : IntegrableOn ((isoRevWeakSet P₀ pi).indicator (fun y ↦ 1 / y)) (Ioc 0 1)
      volume := by
    rw [integrableOn_indicator_iff (measurableSet_isoRevWeakSet P₀ pi).nullMeasurableSet,
      inter_eq_left.mpr hsub_w]
    exact integrableOn_one_div_isoRevWeakSet P₀ hpi_pos
  have hint_comb :
      ∫ x in Ioc (0 : ℝ) 1, optimalPriceDensity P₀ pi k x = k * ((1 - θ) * a + θ * b) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hdecom, integral_const_mul,
      integral_add (hint_s.const_mul (1 - θ)) (hint_w.const_mul θ),
      integral_const_mul, integral_const_mul]
    have hs_eq : ∫ x in Ioc (0 : ℝ) 1, (isoRevStrictSet P₀ pi).indicator (fun y ↦ 1 / y) x = a := by
      rw [MeasureTheory.integral_indicator (measurableSet_isoRevStrictSet P₀ pi),
        Measure.restrict_restrict (measurableSet_isoRevStrictSet P₀ pi),
        inter_eq_left.mpr hsub_s]
    have hw_eq : ∫ x in Ioc (0 : ℝ) 1, (isoRevWeakSet P₀ pi).indicator (fun y ↦ 1 / y) x = b := by
      rw [MeasureTheory.integral_indicator (measurableSet_isoRevWeakSet P₀ pi),
        Measure.restrict_restrict (measurableSet_isoRevWeakSet P₀ pi),
        inter_eq_left.mpr hsub_w]
    rw [hs_eq, hw_eq]
  rw [hint_comb]
  have hθ_val : a + θ * (b - a) = 1 / k := by
    dsimp only [θ, optimalDensityWeight]
    split_ifs with hba
    · have hab : a = b := le_antisymm ha_le_b hba
      rw [hab, sub_self, mul_zero, add_zero]
      have ha1 : k * a = 1 := le_antisymm hlo (hab ▸ hhi)
      rw [← hab]
      exact (eq_one_div_of_mul_eq_one_right ha1)
    · have hba_pos : 0 < b - a := sub_pos.mpr (not_le.mp hba)
      have hlo_inv : a ≤ 1 / k := (le_div_iff₀' hk).mpr hlo
      have hhi_inv : 1 / k ≤ b := (div_le_iff₀' hk).mpr hhi
      have hratio0 : 0 ≤ (1 / k - a) / (b - a) := div_nonneg (sub_nonneg.mpr hlo_inv) hba_pos.le
      have hratio1 : (1 / k - a) / (b - a) ≤ 1 :=
        (div_le_one hba_pos).mpr (sub_le_sub_right hhi_inv a)
      rw [max_eq_right hratio0, min_eq_right hratio1, div_mul_cancel₀ _ hba_pos.ne']
      ring
  calc k * ((1 - θ) * a + θ * b) = k * (a + θ * (b - a)) := by ring
    _ = k * (1 / k) := by rw [hθ_val]
    _ = 1 := mul_one_div_cancel hk.ne'

/-- Price distribution $Q^*(k)$ on `[0, 1]` with Lebesgue density
`optimalPriceDensity P₀ (piStar P₀ k) k` on `(0, 1)`. -/
noncomputable def optimalPriceMeasure (P₀ : Measure ℝ) (k : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
    (fun x ↦ ENNReal.ofReal (optimalPriceDensity P₀ (piStar P₀ k) k x))

/-- Definitional unfolding of `optimalPriceMeasure`. -/
theorem optimalPriceMeasure_def (P₀ : Measure ℝ) (k : ℝ) :
    optimalPriceMeasure P₀ k =
      (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (optimalPriceDensity P₀ (piStar P₀ k) k x)) := rfl

/-- Optimal randomized-pricing direct mechanism associated with `(P₀, k)`. -/
noncomputable def optimalDirectMech (P₀ : Measure ℝ) (k : ℝ) : DirectMechanism :=
  randomizedPriceMech (optimalPriceMeasure P₀ k)

/-- Definitional unfolding of `optimalDirectMech`. -/
theorem optimalDirectMech_def (P₀ : Measure ℝ) (k : ℝ) :
    optimalDirectMech P₀ k = randomizedPriceMech (optimalPriceMeasure P₀ k) := rfl

/-- `optimalPriceMeasure P₀ k` is a unit-interval probability distribution when `k > 0` and
`0 < maxPostedRevenue P₀`. -/
theorem isUnitDist_optimalPriceMeasure {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {k : ℝ}
    (hk : 0 < k) (hmax : 0 < maxPostedRevenue P₀) : IsUnitDist (optimalPriceMeasure P₀ k) := by
  set pi := piStar P₀ k
  have hpi_pos := (piStar_pos_and_subdiff hP₀ hk hmax).1
  let g := optimalPriceDensity P₀ pi k
  have hg_int : IntegrableOn g (Ioc 0 1) volume := integrableOn_optimalPriceDensity hpi_pos
  have hint_1 := integral_optimalPriceDensity_eq_one hP₀ hk hmax
  have hl_1 : ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (g x) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int
      (ae_restrict_of_ae (Eventually.of_forall fun x ↦ optimalPriceDensity_nonneg P₀ hk.le x)),
      hint_1, ENNReal.ofReal_one]
  refine ⟨⟨?_⟩, ?_⟩
  · rw [optimalPriceMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hl_1
  · rw [optimalPriceMeasure, withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl]
    have hempty : (Icc (0 : ℝ) 1)ᶜ ∩ Ioc 0 1 = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp
        (Set.disjoint_compl_left_iff_subset.mpr Ioc_subset_Icc_self)
    rw [hempty, Measure.restrict_empty, lintegral_zero_measure]

/-- Hence `optimalDirectMech P₀ k` is a zero-normalized feasible direct mechanism. -/
theorem isZeroNormalized_optimalDirectMech {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {k : ℝ}
    (hk : 0 < k) (hmax : 0 < maxPostedRevenue P₀) :
    (optimalDirectMech P₀ k).IsZeroNormalized :=
  isZeroNormalized_randomizedPriceMech (isUnitDist_optimalPriceMeasure hP₀ hk hmax)

private lemma integrable_postedRevenue_of_isUnitDist {Q : Measure ℝ} (hQ : IsUnitDist Q)
    (P : Measure ℝ) [IsProbabilityMeasure P] : Integrable (postedRevenue P) Q := by
  have := hQ.isProbabilityMeasure
  exact (integrable_const (1 : ℝ)).mono'
    (measurable_id.mul (antitone_leftCcdf P).measurable).aestronglyMeasurable
    (hQ.ae_mem_Icc.mono fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (postedRevenue_nonneg P hp.1)]
      exact postedRevenue_le_one P hp)

/-- Exact expected-revenue formula for `optimalDirectMech P₀ k`:
`(optimalDirectMech P₀ k).expectedRevenue P = ∫ x in Ioc 0 1, g(x) * (x * ccdf P x)`. -/
private lemma expectedRevenue_optimalDirectMech_eq {P₀ P : Measure ℝ} (hP₀ : IsUnitDist P₀)
    (hP : IsUnitDist P) {k : ℝ} (hk : 0 < k) (hmax : 0 < maxPostedRevenue P₀) :
    (optimalDirectMech P₀ k).expectedRevenue P =
      ∫ x in Ioc (0 : ℝ) 1, optimalPriceDensity P₀ (piStar P₀ k) k x * (x * ccdf P x) := by
  have := hP.isProbabilityMeasure
  have hQ := isUnitDist_optimalPriceMeasure hP₀ hk hmax
  have := hQ.isProbabilityMeasure
  set pi := piStar P₀ k
  have hpi_pos := (piStar_pos_and_subdiff hP₀ hk hmax).1
  let g := optimalPriceDensity P₀ pi k
  have hg_meas : Measurable g := measurable_optimalPriceDensity P₀ pi k
  rw [optimalDirectMech, expectedRevenue_randomizedPriceMech hQ hP, optimalPriceMeasure]
  have htoReal : (fun x ↦ (ENNReal.ofReal (g x)).toReal • postedRevenue P x) =
      (fun x ↦ g x * postedRevenue P x) := by
    funext x
    rw [ENNReal.toReal_ofReal (optimalPriceDensity_nonneg P₀ hk.le x), smul_eq_mul]
  have hwith : ∫ p, postedRevenue P p ∂(volume.restrict (Ioc 0 1)).withDensity
      (fun x ↦ ENNReal.ofReal (g x)) =
      ∫ x in Ioc (0 : ℝ) 1, g x * postedRevenue P x := by
    calc ∫ p, postedRevenue P p ∂(volume.restrict (Ioc 0 1)).withDensity
          (fun x ↦ ENNReal.ofReal (g x))
      _ = ∫ x in Ioc (0 : ℝ) 1, (ENNReal.ofReal (g x)).toReal • postedRevenue P x :=
          integral_withDensity_eq_integral_toReal_smul₀ hg_meas.ennreal_ofReal.aemeasurable
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (postedRevenue P)
      _ = ∫ x in Ioc (0 : ℝ) 1, g x * postedRevenue P x := by rw [htoReal]
  rw [hwith]
  refine integral_congr_ae ?_
  have hcnt : {x : ℝ | ¬ ContinuousAt (ProbabilityTheory.cdf P) x}.Countable :=
    (ProbabilityTheory.cdf P).mono.countable_not_continuousAt
  have hae_cont : ∀ᵐ x ∂volume, ContinuousAt (ProbabilityTheory.cdf P) x :=
    ae_iff.mpr (by simpa only [not_not] using hcnt.measure_zero volume)
  filter_upwards [ae_restrict_of_ae hae_cont, ae_restrict_mem measurableSet_Ioc] with x hx_cont _
  have hleft_eq : leftCcdf P x = ccdf P x := by
    have h2 : Tendsto (ccdf P) (𝓝[<] x) (𝓝 (ccdf P x)) := by
      have hcc : ccdf P = fun t ↦ 1 - ProbabilityTheory.cdf P t := funext (ccdf_def P)
      rw [hcc]
      exact tendsto_const_nhds.sub (hx_cont.tendsto.mono_left nhdsWithin_le_nhds)
    refine le_antisymm ?_ (ccdf_le_leftCcdf P x)
    refine ge_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [leftCcdf_def, ccdf_eq_measureReal_Ioi]
    exact measureReal_mono (Ici_subset_Ioi.mpr (mem_Iio.mp ht))
  rw [postedRevenue_def, hleft_eq]

/-- **Key optimality inequality** for `optimalDirectMech P₀ k`:
for every `P ∈ unitDistSet` (with `0 < maxPostedRevenue P₀`),
`minFragilityAdjRev P₀ k ≤ (optimalDirectMech P₀ k).expectedRevenue P + k * d(P, P₀)`. -/
theorem expectedRevenue_optimalDirectMech_add_ge {P₀ P : Measure ℝ} (hP₀ : IsUnitDist P₀)
    (hP : IsUnitDist P) {k : ℝ} (hk : 0 < k) (hmax : 0 < maxPostedRevenue P₀) :
    minFragilityAdjRev P₀ k ≤
      (optimalDirectMech P₀ k).expectedRevenue P + k * wassersteinDist P P₀ := by
  classical
  have := hP₀.isProbabilityMeasure
  have := hP.isProbabilityMeasure
  set pi := piStar P₀ k
  have hpi_pos := (piStar_pos_and_subdiff hP₀ hk hmax).1
  let g := optimalPriceDensity P₀ pi k
  have hg_int : IntegrableOn g (Ioc 0 1) volume := integrableOn_optimalPriceDensity hpi_pos
  have hint_1 := integral_optimalPriceDensity_eq_one hP₀ hk hmax
  rw [expectedRevenue_optimalDirectMech_eq hP₀ hP hk hmax, wassersteinDist_def,
    intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  have hint_rhs : IntegrableOn (fun x ↦ g x * (x * ccdf P x)) (Ioc 0 1) volume := by
    refine hg_int.mono' ((measurable_optimalPriceDensity P₀ pi k).mul
      (measurable_id.mul (measurable_ccdf P))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp only [Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (optimalPriceDensity_nonneg P₀ hk.le x)]
    have hbd : |x| * |ccdf P x| ≤ 1 := by
      rw [abs_of_nonneg hx.1.le, abs_of_nonneg (ccdf_nonneg P x)]
      exact (mul_le_mul_of_nonneg_left (ccdf_le_one P x) hx.1.le).trans
        ((mul_one x).le.trans hx.2)
    exact mul_le_of_le_one_right (optimalPriceDensity_nonneg P₀ hk.le x) hbd
  have hint_wd : IntegrableOn (fun x ↦ k * |ccdf P x - ccdf P₀ x|) (Ioc 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (((antitone_ccdf P).intervalIntegrable.sub (antitone_ccdf P₀).intervalIntegrable).norm)
      ).const_mul k
  have hint_lhs : IntegrableOn
      (fun x ↦ pi * g x + k * max (ccdf P₀ x - pi / x) 0) (Ioc 0 1) volume :=
    (hg_int.const_mul pi).add
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegrable_isoRevIntegrand P₀ hpi_pos.le)).const_mul k)
  have hpt : ∀ x ∈ Ioc (0 : ℝ) 1,
      pi * g x + k * max (ccdf P₀ x - pi / x) 0 ≤
        g x * (x * ccdf P x) + k * |ccdf P x - ccdf P₀ x| := by
    intro x hx
    have hx_pos : 0 < x := hx.1
    have hgx_nn : 0 ≤ g x * x := mul_nonneg (optimalPriceDensity_nonneg P₀ hk.le x) hx_pos.le
    have hgx_le_k : g x * x ≤ k := by
      dsimp only [g, optimalPriceDensity]
      split_ifs with h1 h2
      · rw [div_mul_cancel₀ _ hx_pos.ne']
      · rw [mul_assoc, div_mul_cancel₀ _ hx_pos.ne']
        exact mul_le_of_le_one_left hk.le (optimalDensityWeight_mem_Icc P₀ pi k).2
      · rw [zero_mul]; exact hk.le
    have hdiff_bd : -(k * |ccdf P x - ccdf P₀ x|) ≤ g x * x * (ccdf P x - ccdf P₀ x) := by
      have h1 : g x * x * (ccdf P x - ccdf P₀ x) ≥ -(g x * x * |ccdf P x - ccdf P₀ x|) := by
        have := neg_abs_le (ccdf P x - ccdf P₀ x)
        nlinarith [mul_le_mul_of_nonneg_left this hgx_nn]
      have h2 : g x * x * |ccdf P x - ccdf P₀ x| ≤ k * |ccdf P x - ccdf P₀ x| :=
        mul_le_mul_of_nonneg_right hgx_le_k (abs_nonneg _)
      linarith
    have hmain_id : pi * g x + k * max (ccdf P₀ x - pi / x) 0 ≤ g x * x * ccdf P₀ x := by
      rcases eq_or_lt_of_le hx.2 with rfl | hx_lt1
      · have hx1_not : (1 : ℝ) ∉ Ioo (0 : ℝ) 1 := fun h ↦ lt_irrefl 1 h.2
        have hg1 : g 1 = 0 := optimalPriceDensity_eq_zero_of_notMem hx1_not
        rw [hg1, mul_zero, zero_add, zero_mul, zero_mul]
        have hccdf1 : ccdf P₀ 1 = 0 := by rw [ccdf_def, cdf_eq_one_of_one_le hP₀ le_rfl, sub_self]
        rw [hccdf1, zero_sub, max_eq_right (neg_nonpos.mpr (div_nonneg hpi_pos.le zero_le_one)),
          mul_zero]
      · have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx_pos, hx_lt1⟩
        dsimp only [g, optimalPriceDensity]
        split_ifs with h1 h2
        · have hge : 0 ≤ ccdf P₀ x - pi / x := sub_nonneg.mpr h1.2.le
          rw [max_eq_left hge, div_mul_cancel₀ _ hx_pos.ne']
          have : pi * (k / x) + k * (ccdf P₀ x - pi / x) = k * ccdf P₀ x := by
            field_simp [hx_pos.ne']; ring
          linarith
        · have hle_pi : ccdf P₀ x ≤ pi / x := by
            by_contra hlt; exact h1 ⟨hx_oo, not_le.mp hlt⟩
          have heq : ccdf P₀ x = pi / x := le_antisymm hle_pi h2.2
          rw [heq, sub_self, max_eq_right le_rfl, mul_zero, add_zero]
          have hcalc : pi * (optimalDensityWeight P₀ pi k * (k / x)) =
              optimalDensityWeight P₀ pi k * (k / x) * x * (pi / x) := by
            field_simp [hx_pos.ne']
          exact hcalc.le
        · have hlt : ccdf P₀ x < pi / x := by
            by_contra hle; exact h2 ⟨hx_oo, not_lt.mp hle⟩
          simp [max_eq_right (sub_nonpos.mpr hlt.le)]
    nlinarith [show g x * (x * ccdf P x) = g x * x * ccdf P₀ x + g x * x * (ccdf P x - ccdf P₀ x)
      by ring]
  have hmono := setIntegral_mono_on hint_lhs (hint_rhs.add hint_wd) measurableSet_Ioc hpt
  change (∫ x in Ioc (0 : ℝ) 1, (pi * g x + k * max (ccdf P₀ x - pi / x) 0)) ≤
      ∫ x in Ioc (0 : ℝ) 1, (g x * (x * ccdf P x) + k * |ccdf P x - ccdf P₀ x|) at hmono
  rw [integral_add (hg_int.const_mul pi)
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_isoRevIntegrand P₀ hpi_pos.le)).const_mul k),
    integral_add hint_rhs hint_wd, integral_const_mul, integral_const_mul, hint_1, mul_one,
    ← intervalIntegral.integral_of_le zero_le_one (f := fun x ↦ max (ccdf P₀ x - pi / x) 0)]
    at hmono
  calc minFragilityAdjRev P₀ k
    _ = fragilityAdjRev P₀ pi k := (fragilityAdjRev_piStar hP₀ k).symm
    _ = pi + k * isoRevDist P₀ pi := rfl
    _ ≤ (∫ x in Ioc (0 : ℝ) 1, g x * (x * ccdf P x)) +
          ∫ x in Ioc (0 : ℝ) 1, k * |ccdf P x - ccdf P₀ x| := hmono

/-- **Proposition 1 (`Lm_pricing`) and Proposition 2 (`Prop_robustpricing`) — Maximin/Minimax
Equivalence and Attainment**: for every unit-interval reference distribution `P₀` and fragility
`k > 0`:
1. Every feasible mechanism `M` has worst-case fragility-adjusted revenue at most
   `minFragilityAdjRev P₀ k`;
2. There exists a zero-normalized mechanism `Mstar` attaining worst-case fragility-adjusted
   revenue `minFragilityAdjRev P₀ k`;
3. `isoRevMeasure P₀ (piStar P₀ k)` minimizes `maxPostedRevenue P + k * wassersteinDist P P₀`
   with minimum `minFragilityAdjRev P₀ k`. -/
theorem prop_robustpricing_and_maximin {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {k : ℝ}
    (hk : 0 < k) :
    (∀ M : DirectMechanism, M.IsFeasible →
      sInf ((fun P ↦ M.expectedRevenue P + k * wassersteinDist P P₀) '' {P | IsUnitDist P}) ≤
        minFragilityAdjRev P₀ k) ∧
    (∃ Mstar : DirectMechanism, Mstar.IsZeroNormalized ∧
      IsLeast ((fun P ↦ Mstar.expectedRevenue P + k * wassersteinDist P P₀) '' {P | IsUnitDist P})
        (minFragilityAdjRev P₀ k)) ∧
    IsLeast ((fun P ↦ maxPostedRevenue P + k * wassersteinDist P P₀) '' {P | IsUnitDist P})
      (minFragilityAdjRev P₀ k) := by
  have := hP₀.isProbabilityMeasure
  have hmax_nn := maxPostedRevenue_nonneg P₀
  let pi := piStar P₀ k
  have hpi_mem := piStar_mem_Icc hP₀ k
  let Ppi := isoRevMeasure P₀ pi
  have hPpi_unit : IsUnitDist Ppi := isUnitDist_isoRevMeasure P₀ hpi_mem.1
  have hPpi_val : maxPostedRevenue Ppi + k * wassersteinDist Ppi P₀ = minFragilityAdjRev P₀ k := by
    rw [maxPostedRevenue_isoRevMeasure P₀ hpi_mem.1 hpi_mem.2,
      wassersteinDist_isoRevMeasure P₀ hpi_mem.1]
    exact fragilityAdjRev_piStar hP₀ k
  have hmin_posted : IsLeast
      ((fun P ↦ maxPostedRevenue P + k * wassersteinDist P P₀) '' {P | IsUnitDist P})
      (minFragilityAdjRev P₀ k) := by
    refine ⟨⟨Ppi, hPpi_unit, hPpi_val⟩, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    have := hP.isProbabilityMeasure
    let piP := min (maxPostedRevenue P) (maxPostedRevenue P₀)
    have hpiP_mem : piP ∈ Icc (0 : ℝ) (maxPostedRevenue P₀) :=
      ⟨le_min (maxPostedRevenue_nonneg P) hmax_nn, min_le_right _ _⟩
    have hdist_ge : isoRevDist P₀ piP ≤ wassersteinDist P P₀ := by
      rcases le_total (maxPostedRevenue P) (maxPostedRevenue P₀) with h | h
      · have hpiP_eq : piP = maxPostedRevenue P := min_eq_left h
        rw [hpiP_eq]
        exact isoRevDist_le_wassersteinDist_of_maxPostedRevenue_le hP (maxPostedRevenue_nonneg P)
          le_rfl
      · have hpiP_eq : piP = maxPostedRevenue P₀ := min_eq_right h
        rw [hpiP_eq, isoRevDist_eq_zero_of_maxPostedRevenue_le hP₀ le_rfl]
        exact wassersteinDist_nonneg P P₀
    have h1 : minFragilityAdjRev P₀ k ≤ fragilityAdjRev P₀ piP k := by
      rw [← fragilityAdjRev_piStar hP₀ k]
      exact isMinOn_piStar hP₀ k hpiP_mem
    have h2 : fragilityAdjRev P₀ piP k ≤ maxPostedRevenue P + k * wassersteinDist P P₀ := by
      dsimp only [fragilityAdjRev_def]
      linarith [min_le_left (maxPostedRevenue P) (maxPostedRevenue P₀),
        mul_le_mul_of_nonneg_left hdist_ge hk.le]
    exact h1.trans h2
  have hle_mech : ∀ M : DirectMechanism, M.IsFeasible →
      sInf ((fun P ↦ M.expectedRevenue P + k * wassersteinDist P P₀) '' {P | IsUnitDist P}) ≤
        minFragilityAdjRev P₀ k := by
    intro M hM
    have hbdd : BddBelow
        ((fun P ↦ M.expectedRevenue P + k * wassersteinDist P P₀) '' {P | IsUnitDist P}) := by
      refine ⟨M.m 0, ?_⟩
      rintro _ ⟨P, hP, rfl⟩
      have := hP.isProbabilityMeasure
      have hrev_ge : M.m 0 ≤ M.expectedRevenue P := by
        rw [DirectMechanism.expectedRevenue_def]
        calc M.m 0 = ∫ _, M.m 0 ∂P := by simp
          _ ≤ ∫ v, M.m v ∂P := integral_mono_ae (integrable_const _) (hM.integrable_m hP)
              (hP.ae_mem_Icc.mono fun v hv ↦ hM.monotoneOn_m ⟨le_rfl, zero_le_one⟩ hv hv.1)
      linarith [mul_nonneg hk.le (wassersteinDist_nonneg P P₀)]
    refine (csInf_le hbdd ⟨Ppi, hPpi_unit, rfl⟩).trans ?_
    have hrev_le : M.expectedRevenue Ppi ≤ maxPostedRevenue Ppi :=
      DirectMechanism.expectedRevenue_le_maxPostedRevenue hM hPpi_unit
    linarith [hPpi_val]
  refine ⟨hle_mech, ?_, hmin_posted⟩
  rcases eq_or_lt_of_le hmax_nn with hmax0 | hmax_pos
  · refine ⟨postedPriceMech 0, isZeroNormalized_postedPriceMech ⟨le_rfl, zero_le_one⟩, ?_⟩
    have hmin0 : minFragilityAdjRev P₀ k = 0 := by
      rw [← fragilityAdjRev_piStar hP₀ k, fragilityAdjRev_def]
      have hpi0 : piStar P₀ k = 0 :=
        le_antisymm ((piStar_mem_Icc hP₀ k).2.trans_eq hmax0.symm) (piStar_mem_Icc hP₀ k).1
      rw [hpi0, zero_add, mul_eq_zero]
      right
      exact isoRevDist_eq_zero_of_maxPostedRevenue_le hP₀ hmax0.symm.le
    rw [hmin0]
    refine ⟨⟨P₀, hP₀, ?_⟩, ?_⟩
    · simp [expectedRevenue_postedPriceMech, postedRevenue_def, wassersteinDist_self]
    · rintro _ ⟨P, hP, rfl⟩
      have := hP.isProbabilityMeasure
      dsimp only
      rw [expectedRevenue_postedPriceMech]
      exact add_nonneg (postedRevenue_nonneg P le_rfl)
        (mul_nonneg hk.le (wassersteinDist_nonneg P P₀))
  · refine ⟨optimalDirectMech P₀ k, isZeroNormalized_optimalDirectMech hP₀ hk hmax_pos, ?_⟩
    have hge_Ppi : minFragilityAdjRev P₀ k ≤
        (optimalDirectMech P₀ k).expectedRevenue Ppi + k * wassersteinDist Ppi P₀ :=
      expectedRevenue_optimalDirectMech_add_ge hP₀ hPpi_unit hk hmax_pos
    have heq_Ppi :
        (optimalDirectMech P₀ k).expectedRevenue Ppi + k * wassersteinDist Ppi P₀ =
          minFragilityAdjRev P₀ k := by
      have hrev_le := DirectMechanism.expectedRevenue_le_maxPostedRevenue
        (isZeroNormalized_optimalDirectMech hP₀ hk hmax_pos).1 hPpi_unit
      linarith [hPpi_val, hge_Ppi]
    exact ⟨⟨Ppi, hPpi_unit, heq_Ppi⟩, fun _ ⟨P, hP, hx⟩ ↦
      hx ▸ expectedRevenue_optimalDirectMech_add_ge hP₀ hP hk hmax_pos⟩

/-- **Proposition 1 (Minimax–Maximin duality on worst-case fragility-adjusted revenue,
`Lm_pricing`, `\eqref{Prob_pricing}`)**:
`sSup_{M feasible} sInf_{P ∈ unitDistSet} (M.expectedRevenue P + k * wassersteinDist P P₀) =
 sInf_{P ∈ unitDistSet} (maxPostedRevenue P + k * wassersteinDist P P₀)`. -/
theorem prop1_maximin_eq_minimax {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {k : ℝ} (hk : 0 < k) :
    sSup ((fun M : DirectMechanism ↦
        sInf ((fun P ↦ M.expectedRevenue P + k * wassersteinDist P P₀) '' {P | IsUnitDist P})) ''
          {M | M.IsFeasible}) =
      sInf ((fun P ↦ maxPostedRevenue P + k * wassersteinDist P P₀) '' {P | IsUnitDist P}) := by
  obtain ⟨hle, ⟨Mstar, hMstar, hleast_M⟩, hleast_P⟩ := prop_robustpricing_and_maximin hP₀ hk
  rw [hleast_P.csInf_eq]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨postedPriceMech 0,
        (isZeroNormalized_postedPriceMech ⟨le_rfl, zero_le_one⟩).1, rfl⟩⟩ ?_
    rintro _ ⟨M, hM, rfl⟩
    exact hle M hM
  · refine le_csSup ⟨minFragilityAdjRev P₀ k, ?_⟩ ⟨Mstar, hMstar.1, hleast_M.csInf_eq⟩
    rintro _ ⟨M, hM, rfl⟩
    exact hle M hM

/-- **Proposition 1 (`Lm_pricing`, `\eqref{Eq_robustpricing}`)**:
`sInf_{P ∈ unitDistSet} (maxPostedRevenue P + k * wassersteinDist P P₀) =
 sInf_{r ≥ 0} (sInf_{P ∈ wassersteinBall P₀ r} maxPostedRevenue P + k * r)`. -/
theorem prop1_minimax_eq_sInf_ball {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {k : ℝ} (hk : 0 < k) :
    sInf ((fun P ↦ maxPostedRevenue P + k * wassersteinDist P P₀) '' {P | IsUnitDist P}) =
      sInf ((fun r : ℝ ↦
        sInf (maxPostedRevenue '' wassersteinBall P₀ r) + k * r) '' Ici (0 : ℝ)) := by
  have hP0_nonneg : ∀ P, IsUnitDist P → 0 ≤ maxPostedRevenue P := fun P hP ↦ by
    have := hP.isProbabilityMeasure; exact maxPostedRevenue_nonneg P
  have hbdd_lhs : BddBelow ((fun P ↦ maxPostedRevenue P + k * wassersteinDist P P₀) ''
      {P | IsUnitDist P}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    exact add_nonneg (hP0_nonneg P hP) (mul_nonneg hk.le (wassersteinDist_nonneg P P₀))
  have hbdd_rhs : BddBelow ((fun r : ℝ ↦
      sInf (maxPostedRevenue '' wassersteinBall P₀ r) + k * r) '' Ici (0 : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have hball_ne : (maxPostedRevenue '' wassersteinBall P₀ r).Nonempty :=
      ⟨maxPostedRevenue P₀, P₀, self_mem_wassersteinBall hP₀ hr, rfl⟩
    have hball_ge0 : 0 ≤ sInf (maxPostedRevenue '' wassersteinBall P₀ r) :=
      le_csInf hball_ne (by rintro _ ⟨P, hP, rfl⟩; exact hP0_nonneg P hP.1)
    exact add_nonneg hball_ge0 (mul_nonneg hk.le hr)
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    have hball_ne : (maxPostedRevenue '' wassersteinBall P₀ r).Nonempty :=
      ⟨maxPostedRevenue P₀, P₀, self_mem_wassersteinBall hP₀ hr, rfl⟩
    have hball_bdd : BddBelow (maxPostedRevenue '' wassersteinBall P₀ r) :=
      ⟨0, by rintro _ ⟨P, hP, rfl⟩; exact hP0_nonneg P hP.1⟩
    have hle_sub : sInf ((fun P ↦ maxPostedRevenue P + k * wassersteinDist P P₀) ''
        {P | IsUnitDist P}) - k * r ≤ sInf (maxPostedRevenue '' wassersteinBall P₀ r) := by
      refine le_csInf hball_ne ?_
      rintro _ ⟨P, hP, rfl⟩
      have h1 := csInf_le hbdd_lhs ⟨P, hP.1, rfl⟩
      have h2 : k * wassersteinDist P P₀ ≤ k * r := mul_le_mul_of_nonneg_left hP.2 hk.le
      linarith
    linarith
  · refine le_csInf ⟨_, P₀, hP₀, rfl⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    set r := wassersteinDist P P₀
    have hr : 0 ≤ r := wassersteinDist_nonneg P P₀
    have hP_mem : P ∈ wassersteinBall P₀ r := ⟨hP, le_rfl⟩
    have hball_bdd : BddBelow (maxPostedRevenue '' wassersteinBall P₀ r) :=
      ⟨0, by rintro _ ⟨Q, hQ, rfl⟩; exact hP0_nonneg Q hQ.1⟩
    have h1 : sInf (maxPostedRevenue '' wassersteinBall P₀ r) ≤ maxPostedRevenue P :=
      csInf_le hball_bdd ⟨P, hP_mem, rfl⟩
    have h2 := csInf_le hbdd_rhs ⟨r, hr, rfl⟩
    dsimp only at h2
    linarith

/-- **Proposition 2 (Optimal RS fragility characterization, `Prop_robustpricing`)**:
for any `P₀` supported on `[0, 1]` and target `τ : ℝ`,
`(∃ M, IsRSFeasible P₀ τ M k) ↔ τ ≤ minFragilityAdjRev P₀ k`. -/
theorem rs_feasible_iff_le_minFragilityAdjRev {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {τ k : ℝ} (hk : 0 < k) :
    (∃ M, IsRSFeasible P₀ τ M k) ↔ τ ≤ minFragilityAdjRev P₀ k := by
  obtain ⟨hle, ⟨Mstar, hMstar, hleast_M⟩, _⟩ := prop_robustpricing_and_maximin hP₀ hk
  constructor
  · rintro ⟨M, hM⟩
    have h1 : τ ≤ sInf ((fun P ↦ M.expectedRevenue P + k * wassersteinDist P P₀) ''
        {P | IsUnitDist P}) :=
      le_csInf ⟨_, P₀, hP₀, rfl⟩ fun _ ⟨P, hP, hx⟩ ↦ hx ▸ by linarith [hM.2.2 P hP]
    exact h1.trans (hle M hM.1)
  · intro hle_min
    refine ⟨Mstar, hMstar.1, hk, fun P hP ↦ ?_⟩
    have h2 : minFragilityAdjRev P₀ k ≤ Mstar.expectedRevenue P + k * wassersteinDist P P₀ :=
      hleast_M.2 ⟨P, hP, rfl⟩
    linarith

/-- **Proposition 2 (`Prop_robustpricing`)**:
`rsOptimalFragility P₀ τ = sInf {k : ℝ | 0 < k ∧ τ ≤ minFragilityAdjRev P₀ k}`. -/
theorem rsOptimalFragility_eq_sInf {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) (τ : ℝ) :
    rsOptimalFragility P₀ τ = sInf {k : ℝ | 0 < k ∧ τ ≤ minFragilityAdjRev P₀ k} := by
  rw [rsOptimalFragility_def]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨hM.2.1, (rs_feasible_iff_le_minFragilityAdjRev hP₀ hM.2.1).mp ⟨M, hM⟩⟩
  · rintro ⟨hk, hle⟩
    exact (rs_feasible_iff_le_minFragilityAdjRev hP₀ hk).mpr hle

end Papers.arxiv_2605_17741
