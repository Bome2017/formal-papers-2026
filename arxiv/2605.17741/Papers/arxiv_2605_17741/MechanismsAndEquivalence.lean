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

public import Papers.arxiv_2605_17741.RobustPricing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Minimax Monopoly Pricing and Closed-Form Optimal Satisficing Mechanisms

Formalization of the minimax monopoly pricing characterization over Wasserstein balls,
monotonicity, continuity, and asymptotic behavior of $\pi^*(k)$ and $\rho^*(k)$, attainment of
the optimal fragility $k_{RS}^* = (\rho^*)^{-1}(\tau)$, and the piecewise logarithmic/linear
closed-form representation of the optimal robust satisficing mechanism under disjoint iso-revenue
intervals, formalized under standard Lean axioms.

## Main declarations

- **Minimax monopoly pricing**: `roMaxPostedRev`, `isoRevDist_roMaxPostedRev_eq`,
  `eq_roMaxPostedRev_of_isoRevDist_eq`, `sInf_maxPostedRevenue_ball_eq_roMaxPostedRev`,
  `isoRevMeasure_isLeast_ball`.
- **Properties of $\pi^*(k)$, $\rho^*(k)$, and $k_{RS}^*$**: `monotoneOn_piStar`,
  `isoRevDist_pos_of_lt_maxPostedRevenue`, `minFragilityAdjRev_le_maxPostedRevenue`,
  `monotoneOn_minFragilityAdjRev`, `minFragilityAdjRev_lt_of_isoRevDist_pos`,
  `strictMono_minFragilityAdjRev_of_lt`, `continuousOn_minFragilityAdjRev`,
  `tendsto_minFragilityAdjRev_atTop`, `exists_isRSFeasible_of_lt_maxPostedRevenue`,
  `minFragilityAdjRev_rsOptimalFragility`, `eq_piStar_of_subdiff`.
- **Disjoint iso-revenue intervals & closed-form optimal RS mechanism**:
  `DisjointIsoIntervals`, `disjointIsoIntervals_integrals`, `prop_optimalPi_closed_form`,
  `eq_piStar_of_disjointIsoIntervals_log_sum`, `optimalDirectMech_eq_sum_clamped`,
  `thm_optimalRS_mechanism`.

## Source correspondence

`robust-mechanism.tex`: Subsection 4.1 (`\label{sec-rs-opt}`,
lines 437–545: Lemma `Lm_chen`, Theorem `Prop_optimalPi`, Theorem `Thm_optimalmechanism`) and
Appendix proofs (lines 1572–1591).

## Formalization Notes

None in this module (note that `DisjointIsoIntervals` models nondegenerate crossings where
$\{x \in (0, 1) \mid x \bar{P}_0(x) = \pi\}$ has Lebesgue measure zero; general distributions
potentially admitting flat iso-revenue plateaus are handled unconditionally in `RobustPricing.lean`
and Section 2 below).
-/

@[expose] public section

namespace Papers.arxiv_2605_17741

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

/-! ### 1. Minimax monopoly pricing and Wasserstein ball-boundary attainment -/

/-- Worst-case monopoly posted-price revenue $\Pi_{RO}^{PP}(r)$ on the Wasserstein ball
$\mathcal{W}(P_0, r)$, defined via the truncated iso-revenue distance threshold
$\inf \{\pi \in [0, \Pi_0] \mid d(\pi) \le r\}$. -/
noncomputable def roMaxPostedRev (P₀ : Measure ℝ) (r : ℝ) : ℝ :=
  sInf {pi ∈ Icc (0 : ℝ) (maxPostedRevenue P₀) | isoRevDist P₀ pi ≤ r}

/-- Definitional unfolding of `roMaxPostedRev`. -/
theorem roMaxPostedRev_def (P₀ : Measure ℝ) (r : ℝ) :
    roMaxPostedRev P₀ r = sInf {pi ∈ Icc (0 : ℝ) (maxPostedRevenue P₀) | isoRevDist P₀ pi ≤ r} :=
  rfl

private lemma roMaxPostedRev_nonempty {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {r : ℝ}
    (hr : 0 ≤ r) :
    ({pi ∈ Icc (0 : ℝ) (maxPostedRevenue P₀) | isoRevDist P₀ pi ≤ r}).Nonempty := by
  have := hP₀.isProbabilityMeasure
  refine ⟨maxPostedRevenue P₀, ⟨maxPostedRevenue_nonneg P₀, le_rfl⟩, ?_⟩
  rw [isoRevDist_eq_zero_of_maxPostedRevenue_le hP₀ le_rfl]
  exact hr

/-- `roMaxPostedRev P₀ r` belongs to `[0, maxPostedRevenue P₀]` whenever `0 ≤ r`. -/
theorem roMaxPostedRev_mem_Icc {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {r : ℝ} (hr : 0 ≤ r) :
    roMaxPostedRev P₀ r ∈ Icc (0 : ℝ) (maxPostedRevenue P₀) := by
  have := hP₀.isProbabilityMeasure
  let S : Set ℝ := {pi ∈ Icc (0 : ℝ) (maxPostedRevenue P₀) | isoRevDist P₀ pi ≤ r}
  have hne : S.Nonempty := roMaxPostedRev_nonempty hP₀ hr
  rw [roMaxPostedRev_def]
  refine ⟨le_csInf hne fun _ h ↦ h.1.1,
    (csInf_le (⟨0, fun _ h ↦ h.1.1⟩ : BddBelow S) hne.some_mem).trans ?_⟩
  exact hne.some_mem.1.2

/-- When `0 ≤ r`, `isoRevDist P₀ (roMaxPostedRev P₀ r) ≤ r`. -/
theorem isoRevDist_roMaxPostedRev_le {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {r : ℝ}
    (hr : 0 ≤ r) : isoRevDist P₀ (roMaxPostedRev P₀ r) ≤ r := by
  have := hP₀.isProbabilityMeasure
  let S : Set ℝ := {pi ∈ Icc (0 : ℝ) (maxPostedRevenue P₀) | isoRevDist P₀ pi ≤ r}
  have hclosed : IsClosed S := by
    have hcont : ContinuousOn (isoRevDist P₀) (Icc (0 : ℝ) (maxPostedRevenue P₀)) :=
      (continuousOn_isoRevDist P₀).mono Icc_subset_Ici_self
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  exact (hclosed.csInf_mem (roMaxPostedRev_nonempty hP₀ hr) ⟨0, fun _ h ↦ h.1.1⟩).2

/-- For `r ∈ [0, distMean P₀]`, `isoRevDist P₀ (roMaxPostedRev P₀ r) = r`. -/
theorem isoRevDist_roMaxPostedRev_eq {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {r : ℝ} (hr0 : 0 ≤ r)
    (hrmu : r ≤ distMean P₀) : isoRevDist P₀ (roMaxPostedRev P₀ r) = r := by
  have := hP₀.isProbabilityMeasure
  set pi := roMaxPostedRev P₀ r
  refine le_antisymm (isoRevDist_roMaxPostedRev_le hP₀ hr0) ?_
  by_contra hlt
  have hlt' : isoRevDist P₀ pi < r := not_le.mp hlt
  have hpi_mem := roMaxPostedRev_mem_Icc hP₀ hr0
  have hpi_pos : 0 < pi := by
    by_contra h0
    have hpi0 : pi = 0 := le_antisymm (not_lt.mp h0) hpi_mem.1
    rw [hpi0, isoRevDist_zero hP₀] at hlt'
    exact hlt'.not_ge hrmu
  have hcont : ContinuousWithinAt (isoRevDist P₀) (Ici (0 : ℝ)) pi :=
    continuousOn_isoRevDist P₀ pi hpi_mem.1
  have hnhds : ∀ᶠ x in 𝓝[Ici (0 : ℝ)] pi, isoRevDist P₀ x < r :=
    hcont.eventually (Iio_mem_nhds hlt')
  rw [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hpi_pos)] at hnhds
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
  let pi' := max 0 (pi - min (pi / 2) (δ / 2))
  have hpi'_lt : pi' < pi := max_lt hpi_pos (by linarith [lt_min (half_pos hpi_pos) (half_pos hδ)])
  have hdist : dist pi' pi < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hpi'_lt)]
    have hsub : pi - pi' ≤ δ / 2 := by
      have : pi - min (pi / 2) (δ / 2) ≤ pi' := le_max_right _ _
      linarith [min_le_right (pi / 2) (δ / 2)]
    linarith
  have hpi'_mem : pi' ∈ {x ∈ Icc (0 : ℝ) (maxPostedRevenue P₀) | isoRevDist P₀ x ≤ r} :=
    ⟨⟨le_max_left _ _, hpi'_lt.le.trans hpi_mem.2⟩, (hball hdist).le⟩
  exact hpi'_lt.not_ge (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hpi'_mem)

/-- Uniqueness of the solution `pi ∈ [0, maxPostedRevenue P₀]` to `isoRevDist P₀ pi = r` when
`0 ≤ r < distMean P₀`. -/
theorem eq_roMaxPostedRev_of_isoRevDist_eq {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {r pi : ℝ}
    (hr0 : 0 ≤ r) (hrmu : r < distMean P₀) (hpi : pi ∈ Icc (0 : ℝ) (maxPostedRevenue P₀))
    (heq : isoRevDist P₀ pi = r) : pi = roMaxPostedRev P₀ r := by
  have := hP₀.isProbabilityMeasure
  set p := roMaxPostedRev P₀ r
  have hp := roMaxPostedRev_mem_Icc hP₀ hr0
  have heq_p : isoRevDist P₀ p = r := isoRevDist_roMaxPostedRev_eq hP₀ hr0 hrmu.le
  have hple : p ≤ pi := csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨hpi, heq.le⟩
  rcases eq_or_lt_of_le hple with h_eq | hlt
  · exact h_eq.symm
  · exfalso
    have hmid : isoRevDist P₀ ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • pi) <
        (1 / 2 : ℝ) • isoRevDist P₀ p + (1 / 2 : ℝ) • isoRevDist P₀ pi :=
      (strictConvexOn_isoRevDist hP₀).2 hp hpi hlt.ne (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have hmid_val : isoRevDist P₀ (1 / 2 * p + 1 / 2 * pi) < r := by linarith
    have hpi_le_mid : (1 / 2 : ℝ) * p + 1 / 2 * pi ≤ pi := by linarith
    have hge : r ≤ isoRevDist P₀ (1 / 2 * p + 1 / 2 * pi) := by
      calc r = isoRevDist P₀ pi := heq.symm
        _ ≤ isoRevDist P₀ (1 / 2 * p + 1 / 2 * pi) :=
          antitoneOn_isoRevDist P₀ (by change (0 : ℝ) ≤ _; linarith [hp.1, hpi.1]) hpi.1 hpi_le_mid
    linarith

/-- Minimax monopoly pricing over a Wasserstein ambiguity ball: for every `P₀ ∈ unitDistSet` and
`r ≥ 0`,
$\inf_{P \in \mathcal{W}(P_0, r)} \max_{x \in [0, 1]} \mathcal{R}_P(x) = \Pi_{RO}^{PP}(r)$. -/
theorem sInf_maxPostedRevenue_ball_eq_roMaxPostedRev {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {r : ℝ} (hr0 : 0 ≤ r) :
    sInf ((fun P ↦ maxPostedRevenue P) '' wassersteinBall P₀ r) = roMaxPostedRev P₀ r := by
  have := hP₀.isProbabilityMeasure
  have hbdd_ball : BddBelow ((fun P ↦ maxPostedRevenue P) '' wassersteinBall P₀ r) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    have := hP.1.isProbabilityMeasure
    exact maxPostedRevenue_nonneg P
  rcases le_or_gt r (distMean P₀) with hrmu | hrmu
  · set pi := roMaxPostedRev P₀ r
    have hpi := roMaxPostedRev_mem_Icc hP₀ hr0
    let Ppi := isoRevMeasure P₀ pi
    have hPpi_unit : IsUnitDist Ppi := isUnitDist_isoRevMeasure P₀ hpi.1
    have hPpi_dist : wassersteinDist Ppi P₀ = r := by
      rw [wassersteinDist_isoRevMeasure P₀ hpi.1]
      exact isoRevDist_roMaxPostedRev_eq hP₀ hr0 hrmu
    have hPpi_ball : Ppi ∈ wassersteinBall P₀ r := ⟨hPpi_unit, hPpi_dist.le⟩
    have hPpi_rev : maxPostedRevenue Ppi = pi := maxPostedRevenue_isoRevMeasure P₀ hpi.1 hpi.2
    refine le_antisymm ?_ ?_
    · exact csInf_le hbdd_ball ⟨Ppi, hPpi_ball, hPpi_rev⟩
    · refine le_csInf ⟨_, Ppi, hPpi_ball, rfl⟩ ?_
      rintro _ ⟨P, hP, rfl⟩
      have := hP.1.isProbabilityMeasure
      rcases le_or_gt (maxPostedRevenue P) (maxPostedRevenue P₀) with hle | hgt
      · have hd : isoRevDist P₀ (maxPostedRevenue P) ≤ r :=
          (isoRevDist_le_wassersteinDist_of_maxPostedRevenue_le hP.1 (maxPostedRevenue_nonneg P)
            le_rfl).trans hP.2
        exact csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨maxPostedRevenue_nonneg P, hle⟩, hd⟩
      · exact hpi.2.trans hgt.le
  · have hdirac : Measure.dirac (0 : ℝ) ∈ wassersteinBall P₀ r := by
      refine ⟨isUnitDist_dirac ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [wassersteinDist_dirac_zero_left hP₀]
      exact hrmu.le
    have hrev0 : maxPostedRevenue (Measure.dirac (0 : ℝ)) = 0 := by
      refine le_antisymm ?_ (maxPostedRevenue_nonneg _)
      rw [maxPostedRevenue_def]
      refine csSup_le ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [postedRevenue_def]⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · simp [postedRevenue_def]
      · simp [postedRevenue_def, leftCcdf_def, hx_pos.not_ge]
    have hinf0 : sInf ((fun P ↦ maxPostedRevenue P) '' wassersteinBall P₀ r) = 0 :=
      le_antisymm (csInf_le hbdd_ball ⟨_, hdirac, hrev0⟩)
        (le_csInf ⟨_, P₀, self_mem_wassersteinBall hP₀ hr0, rfl⟩ fun _ h ↦ hbdd_ball.some_mem
          |> fun _ ↦ by
            rcases h with ⟨P, hP, rfl⟩
            have := hP.1.isProbabilityMeasure
            exact maxPostedRevenue_nonneg P)
    have hro0 : roMaxPostedRev P₀ r = 0 := by
      refine le_antisymm ?_ (roMaxPostedRev_mem_Icc hP₀ hr0).1
      refine csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨le_rfl, maxPostedRevenue_nonneg P₀⟩, ?_⟩
      rw [isoRevDist_zero hP₀]
      exact hrmu.le
    rw [hinf0, hro0]

/-- When `0 ≤ r ≤ distMean P₀`, the truncated iso-revenue distribution
`isoRevMeasure P₀ (roMaxPostedRev P₀ r)` attains the minimax monopoly revenue on the boundary of
`wassersteinBall P₀ r`. -/
theorem isoRevMeasure_isLeast_ball {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {r : ℝ} (hr0 : 0 ≤ r)
    (hrmu : r ≤ distMean P₀) :
    IsLeast ((fun P ↦ maxPostedRevenue P) '' wassersteinBall P₀ r) (roMaxPostedRev P₀ r) ∧
      wassersteinDist (isoRevMeasure P₀ (roMaxPostedRev P₀ r)) P₀ = r := by
  have := hP₀.isProbabilityMeasure
  let pi := roMaxPostedRev P₀ r
  have hpi := roMaxPostedRev_mem_Icc hP₀ hr0
  let Ppi := isoRevMeasure P₀ pi
  have hdist : wassersteinDist Ppi P₀ = r := by
    rw [wassersteinDist_isoRevMeasure P₀ hpi.1]
    exact isoRevDist_roMaxPostedRev_eq hP₀ hr0 hrmu
  refine ⟨⟨⟨Ppi, ⟨isUnitDist_isoRevMeasure P₀ hpi.1, hdist.le⟩,
      maxPostedRevenue_isoRevMeasure P₀ hpi.1 hpi.2⟩, ?_⟩, hdist⟩
  rw [← sInf_maxPostedRevenue_ball_eq_roMaxPostedRev hP₀ hr0]
  refine fun _ hx ↦ csInf_le ⟨0, ?_⟩ hx
  rintro _ ⟨P, hP, rfl⟩
  have := hP.1.isProbabilityMeasure
  exact maxPostedRevenue_nonneg P

/-! ### 2. Monotonicity, continuity, and attainment of $\pi^*(k)$, $\rho^*(k)$, and $k_{RS}^*$ -/

/-- `piStar P₀ k` is monotone nondecreasing in `k` on `(0, ∞)`. -/
theorem monotoneOn_piStar {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) :
    MonotoneOn (piStar P₀) (Ioi (0 : ℝ)) := by
  intro k₁ _ k₂ _ hle
  set pi₁ := piStar P₀ k₁
  set pi₂ := piStar P₀ k₂
  by_contra hgt
  have hlt : pi₂ < pi₁ := not_le.mp hgt
  have hpi₁_mem := piStar_mem_Icc hP₀ k₁
  have hpi₂_mem := piStar_mem_Icc hP₀ k₂
  have hmin1 : fragilityAdjRev P₀ pi₁ k₁ ≤ fragilityAdjRev P₀ pi₂ k₁ :=
    isMinOn_piStar hP₀ k₁ hpi₂_mem
  have hmin2 : fragilityAdjRev P₀ pi₂ k₂ ≤ fragilityAdjRev P₀ pi₁ k₂ :=
    isMinOn_piStar hP₀ k₂ hpi₁_mem
  have hsub : (k₂ - k₁) * (isoRevDist P₀ pi₂ - isoRevDist P₀ pi₁) ≤ 0 := by
    rw [fragilityAdjRev_def, fragilityAdjRev_def] at hmin1 hmin2
    nlinarith
  have hd_gt : isoRevDist P₀ pi₁ < isoRevDist P₀ pi₂ := by
    by_contra hge
    have hd_eq : isoRevDist P₀ pi₂ = isoRevDist P₀ pi₁ :=
      le_antisymm (not_lt.mp hge) (antitoneOn_isoRevDist P₀ hpi₂_mem.1 hpi₁_mem.1 hlt.le)
    have hmin1_lt : fragilityAdjRev P₀ pi₂ k₁ < fragilityAdjRev P₀ pi₁ k₁ := by
      rw [fragilityAdjRev_def, fragilityAdjRev_def, hd_eq]; linarith
    exact hmin1_lt.not_ge hmin1
  rcases eq_or_lt_of_le hle with rfl | hk_lt
  · exact hlt.ne rfl
  · have : 0 < (k₂ - k₁) * (isoRevDist P₀ pi₂ - isoRevDist P₀ pi₁) :=
      mul_pos (sub_pos.mpr hk_lt) (sub_pos.mpr hd_gt)
    linarith

/-- Whenever `0 ≤ pi < maxPostedRevenue P₀`, `0 < isoRevDist P₀ pi`. -/
theorem isoRevDist_pos_of_lt_maxPostedRevenue {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {pi : ℝ}
    (hpi0 : 0 ≤ pi) (hpi_lt : pi < maxPostedRevenue P₀) : 0 < isoRevDist P₀ pi := by
  have := hP₀.isProbabilityMeasure
  obtain ⟨x₀, hx₀, hgr⟩ := exists_isGreatest_postedRevenue P₀
  have hx₀_eq : postedRevenue P₀ x₀ = maxPostedRevenue P₀ := hgr.csSup_eq.symm
  have hx₀_pos : 0 < x₀ := by
    by_contra hx0
    have hx0_0 : x₀ = 0 := le_antisymm (not_lt.mp hx0) hx₀.1
    rw [← hx₀_eq, postedRevenue_def, hx0_0, zero_mul] at hpi_lt
    linarith
  have hpi_lt_rev : pi < x₀ * leftCcdf P₀ x₀ := by
    rw [← postedRevenue_def, hx₀_eq]; exact hpi_lt
  have htend : Tendsto (fun t ↦ t * ccdf P₀ t) (𝓝[<] x₀) (𝓝 (x₀ * leftCcdf P₀ x₀)) :=
    (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      (tendsto_ccdf_nhdsLT P₀ x₀)
  obtain ⟨a, ha_lt, ha_pos, ha_rev⟩ :
      ∃ a < x₀, 0 < a ∧ ∀ t ∈ Ioo a x₀, pi < t * ccdf P₀ t := by
    have hmem : ∀ᶠ t in 𝓝[<] x₀, pi < t * ccdf P₀ t := htend.eventually (Ioi_mem_nhds hpi_lt_rev)
    rw [eventually_nhdsWithin_iff] at hmem
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hmem
    refine ⟨max (x₀ / 2) (x₀ - δ / 2), max_lt (half_lt_self hx₀_pos) (by linarith),
      lt_max_of_lt_left (half_pos hx₀_pos), fun t ht ↦ ?_⟩
    have hdist : dist t x₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
      linarith [le_max_right (x₀ / 2) (x₀ - δ / 2), ht.1]
    exact hball hdist ht.2
  have hsub : Ioo a x₀ ⊆ Ioc (0 : ℝ) 1 := fun t ht ↦ ⟨ha_pos.trans ht.1, ht.2.le.trans hx₀.2⟩
  have hint : IntegrableOn (fun x ↦ max (ccdf P₀ x - pi / x) 0) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_isoRevIntegrand P₀ hpi0)
  rw [isoRevDist_def, intervalIntegral.integral_of_le zero_le_one]
  refine lt_of_lt_of_le ?_ (setIntegral_mono_set hint
    (ae_restrict_of_ae (Eventually.of_forall fun _ ↦ le_max_right _ _))
    (Eventually.of_forall hsub))
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (show (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioo a x₀)] fun x ↦ max (ccdf P₀ x - pi / x) 0 from
      ae_restrict_of_ae (Eventually.of_forall fun _ ↦ le_max_right _ _)) (hint.mono_set hsub)]
  have hsup : Ioo a x₀ ⊆ Function.support (fun x ↦ max (ccdf P₀ x - pi / x) 0) ∩ Ioo a x₀ := by
    intro t ht
    refine ⟨?_, ht⟩
    have ht_pos : 0 < t := ha_pos.trans ht.1
    have hpos : 0 < ccdf P₀ t - pi / t := sub_pos.mpr ((div_lt_iff₀' ht_pos).mpr (ha_rev t ht))
    exact (hpos.trans_le (le_max_left _ _)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsup)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ha_lt)

/-- For all `k : ℝ`, `minFragilityAdjRev P₀ k ≤ maxPostedRevenue P₀`. -/
theorem minFragilityAdjRev_le_maxPostedRevenue {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    (k : ℝ) : minFragilityAdjRev P₀ k ≤ maxPostedRevenue P₀ := by
  have := hP₀.isProbabilityMeasure
  have htop : fragilityAdjRev P₀ (maxPostedRevenue P₀) k = maxPostedRevenue P₀ := by
    rw [fragilityAdjRev_def, isoRevDist_eq_zero_of_maxPostedRevenue_le hP₀ le_rfl, mul_zero,
      add_zero]
  rw [← htop, ← fragilityAdjRev_piStar hP₀ k]
  exact isMinOn_piStar hP₀ k ⟨maxPostedRevenue_nonneg P₀, le_rfl⟩

/-- `minFragilityAdjRev P₀` is monotone nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_minFragilityAdjRev {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) :
    MonotoneOn (minFragilityAdjRev P₀) (Ici (0 : ℝ)) := by
  have := hP₀.isProbabilityMeasure
  intro k₁ _ k₂ _ hle
  rw [← fragilityAdjRev_piStar hP₀ k₁, ← fragilityAdjRev_piStar hP₀ k₂]
  have hmin1 : fragilityAdjRev P₀ (piStar P₀ k₁) k₁ ≤ fragilityAdjRev P₀ (piStar P₀ k₂) k₁ :=
    isMinOn_piStar hP₀ k₁ (piStar_mem_Icc hP₀ k₂)
  calc fragilityAdjRev P₀ (piStar P₀ k₁) k₁
    _ ≤ fragilityAdjRev P₀ (piStar P₀ k₂) k₁ := hmin1
    _ ≤ fragilityAdjRev P₀ (piStar P₀ k₂) k₂ := by
        rw [fragilityAdjRev_def, fragilityAdjRev_def]
        linarith [mul_le_mul_of_nonneg_right hle (isoRevDist_nonneg P₀ (piStar P₀ k₂))]

/-- For `0 ≤ k₁ < k₂`, if `0 < isoRevDist P₀ (piStar P₀ k₂)`, then
`minFragilityAdjRev P₀ k₁ < minFragilityAdjRev P₀ k₂`. -/
theorem minFragilityAdjRev_lt_of_isoRevDist_pos {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {k₁ k₂ : ℝ} (hklt : k₁ < k₂) (hpos : 0 < isoRevDist P₀ (piStar P₀ k₂)) :
    minFragilityAdjRev P₀ k₁ < minFragilityAdjRev P₀ k₂ := by
  have := hP₀.isProbabilityMeasure
  rw [← fragilityAdjRev_piStar hP₀ k₁, ← fragilityAdjRev_piStar hP₀ k₂]
  have hmin1 : fragilityAdjRev P₀ (piStar P₀ k₁) k₁ ≤ fragilityAdjRev P₀ (piStar P₀ k₂) k₁ :=
    isMinOn_piStar hP₀ k₁ (piStar_mem_Icc hP₀ k₂)
  have hlt2 : fragilityAdjRev P₀ (piStar P₀ k₂) k₁ < fragilityAdjRev P₀ (piStar P₀ k₂) k₂ := by
    rw [fragilityAdjRev_def, fragilityAdjRev_def]
    linarith [mul_lt_mul_of_pos_right hklt hpos]
  exact hmin1.trans_lt hlt2

/-- When `minFragilityAdjRev P₀ k < maxPostedRevenue P₀`, `0 < isoRevDist P₀ (piStar P₀ k)`. -/
theorem isoRevDist_piStar_pos_of_lt_maxPostedRevenue {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {k : ℝ} (hlt : minFragilityAdjRev P₀ k < maxPostedRevenue P₀) :
    0 < isoRevDist P₀ (piStar P₀ k) := by
  have := hP₀.isProbabilityMeasure
  have hpi_lt : piStar P₀ k < maxPostedRevenue P₀ := by
    by_contra hge
    have heq : piStar P₀ k = maxPostedRevenue P₀ :=
      le_antisymm (piStar_mem_Icc hP₀ k).2 (not_lt.mp hge)
    rw [← fragilityAdjRev_piStar hP₀ k, fragilityAdjRev_def, heq,
      isoRevDist_eq_zero_of_maxPostedRevenue_le hP₀ le_rfl, mul_zero, add_zero] at hlt
    exact lt_irrefl _ hlt
  exact isoRevDist_pos_of_lt_maxPostedRevenue hP₀ (piStar_mem_Icc hP₀ k).1 hpi_lt

/-- Strict monotonicity of `minFragilityAdjRev P₀` at any pair `k₁ < k₂` where
`minFragilityAdjRev P₀ k₂ < maxPostedRevenue P₀`. -/
theorem strictMono_minFragilityAdjRev_of_lt {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {k₁ k₂ : ℝ} (hklt : k₁ < k₂)
    (hlt : minFragilityAdjRev P₀ k₂ < maxPostedRevenue P₀) :
    minFragilityAdjRev P₀ k₁ < minFragilityAdjRev P₀ k₂ :=
  minFragilityAdjRev_lt_of_isoRevDist_pos hP₀ hklt
    (isoRevDist_piStar_pos_of_lt_maxPostedRevenue hP₀ hlt)

/-- `minFragilityAdjRev P₀` is continuous on `[0, ∞)`. -/
theorem continuousOn_minFragilityAdjRev {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) :
    ContinuousOn (minFragilityAdjRev P₀) (Ici (0 : ℝ)) := by
  have := hP₀.isProbabilityMeasure
  intro k₀ _
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε / 2, half_pos hε, fun k _ hdist ↦ ?_⟩
  have h1 : minFragilityAdjRev P₀ k - minFragilityAdjRev P₀ k₀ ≤ |k - k₀| := by
    rw [← fragilityAdjRev_piStar hP₀ k, ← fragilityAdjRev_piStar hP₀ k₀]
    have hmin : fragilityAdjRev P₀ (piStar P₀ k) k ≤ fragilityAdjRev P₀ (piStar P₀ k₀) k :=
      isMinOn_piStar hP₀ k (piStar_mem_Icc hP₀ k₀)
    rw [fragilityAdjRev_def, fragilityAdjRev_def] at hmin ⊢
    have hle1 : isoRevDist P₀ (piStar P₀ k₀) ≤ 1 := isoRevDist_le_one P₀ (piStar_mem_Icc hP₀ k₀).1
    have hnn1 : 0 ≤ isoRevDist P₀ (piStar P₀ k₀) := isoRevDist_nonneg P₀ _
    nlinarith [le_abs_self (k - k₀), neg_abs_le (k - k₀)]
  have h2 : minFragilityAdjRev P₀ k₀ - minFragilityAdjRev P₀ k ≤ |k - k₀| := by
    rw [← fragilityAdjRev_piStar hP₀ k, ← fragilityAdjRev_piStar hP₀ k₀]
    have hmin : fragilityAdjRev P₀ (piStar P₀ k₀) k₀ ≤ fragilityAdjRev P₀ (piStar P₀ k) k₀ :=
      isMinOn_piStar hP₀ k₀ (piStar_mem_Icc hP₀ k)
    rw [fragilityAdjRev_def, fragilityAdjRev_def] at hmin ⊢
    have hle1 : isoRevDist P₀ (piStar P₀ k) ≤ 1 := isoRevDist_le_one P₀ (piStar_mem_Icc hP₀ k).1
    have hnn1 : 0 ≤ isoRevDist P₀ (piStar P₀ k) := isoRevDist_nonneg P₀ _
    nlinarith [le_abs_self (k - k₀), neg_abs_le (k - k₀)]
  rw [Real.dist_eq] at hdist ⊢
  rw [abs_lt]
  constructor <;> linarith

/-- As `k → ∞`, `minFragilityAdjRev P₀ k` converges to `maxPostedRevenue P₀`. -/
theorem tendsto_minFragilityAdjRev_atTop {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) :
    Tendsto (minFragilityAdjRev P₀) atTop (𝓝 (maxPostedRevenue P₀)) := by
  have := hP₀.isProbabilityMeasure
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases le_or_gt (maxPostedRevenue P₀) (ε / 2) with hsmall | hbig
  · refine ⟨1, fun k hk ↦ ?_⟩
    have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
    have hnn : 0 ≤ minFragilityAdjRev P₀ k := by
      rw [← fragilityAdjRev_piStar hP₀ k, fragilityAdjRev_def]
      exact add_nonneg (piStar_mem_Icc hP₀ k).1 (mul_nonneg hk_pos.le (isoRevDist_nonneg P₀ _))
    have hle := minFragilityAdjRev_le_maxPostedRevenue hP₀ k
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith
  · set pi0 := maxPostedRevenue P₀ - ε / 2 with hpi0_def
    have hpi0_mem : pi0 ∈ Icc (0 : ℝ) (maxPostedRevenue P₀) :=
      ⟨by linarith [hpi0_def], by linarith [hpi0_def]⟩
    have hd_pos : 0 < isoRevDist P₀ pi0 :=
      isoRevDist_pos_of_lt_maxPostedRevenue hP₀ hpi0_mem.1 (by linarith [hpi0_def])
    let K := max 1 ((maxPostedRevenue P₀) / isoRevDist P₀ pi0)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hk)
    have hpi_ge : pi0 ≤ piStar P₀ k := by
      by_contra hlt
      have hpi_lt : piStar P₀ k < pi0 := not_le.mp hlt
      have hd_ge : isoRevDist P₀ pi0 ≤ isoRevDist P₀ (piStar P₀ k) :=
        antitoneOn_isoRevDist P₀ (piStar_mem_Icc hP₀ k).1 hpi0_mem.1 hpi_lt.le
      have hk_bd : maxPostedRevenue P₀ / isoRevDist P₀ pi0 ≤ k :=
        (le_max_right 1 _).trans hk
      have hmul : maxPostedRevenue P₀ ≤ k * isoRevDist P₀ pi0 :=
        (div_le_iff₀ hd_pos).mp hk_bd
      have hmin_ge : maxPostedRevenue P₀ < minFragilityAdjRev P₀ k := by
        rw [← fragilityAdjRev_piStar hP₀ k, fragilityAdjRev_def]
        have hpi_star_pos : 0 < piStar P₀ k :=
          (piStar_pos_and_subdiff hP₀ hk_pos (by linarith)).1
        nlinarith [mul_le_mul_of_nonneg_left hd_ge hk_pos.le]
      exact hmin_ge.not_ge (minFragilityAdjRev_le_maxPostedRevenue hP₀ k)
    have hge_val : pi0 ≤ minFragilityAdjRev P₀ k := by
      rw [← fragilityAdjRev_piStar hP₀ k, fragilityAdjRev_def]
      linarith [mul_nonneg hk_pos.le (isoRevDist_nonneg P₀ (piStar P₀ k))]
    have hle_val := minFragilityAdjRev_le_maxPostedRevenue hP₀ k
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle_val)]
    linarith [hpi0_def]

/-- Whenever `τ < maxPostedRevenue P₀`, there exists a feasible direct mechanism and finite
fragility `k > 0` satisfying `IsRSFeasible P₀ τ M k`. -/
theorem exists_isRSFeasible_of_lt_maxPostedRevenue {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {τ : ℝ} (hτ : τ < maxPostedRevenue P₀) :
    ∃ M k, IsRSFeasible P₀ τ M k := by
  have := hP₀.isProbabilityMeasure
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (tendsto_minFragilityAdjRev_atTop hP₀))
    (maxPostedRevenue P₀ - τ) (sub_pos.mpr hτ)
  let k := max 1 K
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdist := hK k (le_max_right _ _)
  have hle : minFragilityAdjRev P₀ k ≤ maxPostedRevenue P₀ :=
    minFragilityAdjRev_le_maxPostedRevenue hP₀ k
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)] at hdist
  have hτ_le : τ ≤ minFragilityAdjRev P₀ k := by linarith
  obtain ⟨M, hM⟩ := (rs_feasible_iff_le_minFragilityAdjRev hP₀ hk_pos).mpr hτ_le
  exact ⟨M, k, hM⟩

/-- For every target `τ ∈ (0, maxPostedRevenue P₀)`, the optimal fragility
`k* = rsOptimalFragility P₀ τ` is strictly positive, satisfies `minFragilityAdjRev P₀ k* = τ`,
and is the least feasible fragility for `IsRSFeasible P₀ τ`. -/
theorem minFragilityAdjRev_rsOptimalFragility {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ_lt : τ < maxPostedRevenue P₀) :
    0 < rsOptimalFragility P₀ τ ∧
      minFragilityAdjRev P₀ (rsOptimalFragility P₀ τ) = τ ∧
      IsLeast {k : ℝ | ∃ M, IsRSFeasible P₀ τ M k} (rsOptimalFragility P₀ τ) := by
  have := hP₀.isProbabilityMeasure
  let S := {k : ℝ | ∃ M, IsRSFeasible P₀ τ M k}
  have hS_ne : S.Nonempty := by
    obtain ⟨M, k, hMk⟩ := exists_isRSFeasible_of_lt_maxPostedRevenue hP₀ hτ_lt
    exact ⟨k, M, hMk⟩
  have hS_eq : S = {k : ℝ | 0 < k ∧ τ ≤ minFragilityAdjRev P₀ k} := by
    ext k
    simp only [S, mem_ofPred_eq]
    constructor
    · rintro ⟨M, hM⟩
      exact ⟨hM.2.1, (rs_feasible_iff_le_minFragilityAdjRev hP₀ hM.2.1).mp ⟨M, hM⟩⟩
    · rintro ⟨hk, hle⟩
      exact (rs_feasible_iff_le_minFragilityAdjRev hP₀ hk).mpr hle
  have hbdd_S : BddBelow S := ⟨0, fun k hk ↦ by rw [hS_eq] at hk; exact hk.1.le⟩
  have hk0_val : minFragilityAdjRev P₀ 0 = 0 := by
    rw [← fragilityAdjRev_piStar hP₀ 0, fragilityAdjRev_def, zero_mul, add_zero]
    refine le_antisymm ?_ (piStar_mem_Icc hP₀ 0).1
    have hmin0 : fragilityAdjRev P₀ (piStar P₀ 0) 0 ≤ fragilityAdjRev P₀ 0 0 :=
      isMinOn_piStar hP₀ 0 ⟨le_rfl, maxPostedRevenue_nonneg P₀⟩
    rw [fragilityAdjRev_def, fragilityAdjRev_def] at hmin0
    linarith
  have hk_lb : ∃ δ > 0, ∀ k ∈ S, δ ≤ k := by
    have hcont : ContinuousWithinAt (minFragilityAdjRev P₀) (Ici (0 : ℝ)) 0 :=
      continuousOn_minFragilityAdjRev hP₀ 0 le_rfl
    rw [ContinuousWithinAt, hk0_val] at hcont
    have hlt := hcont.eventually (Iio_mem_nhds hτ0)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlt
    obtain ⟨δ, hδ_pos, hball⟩ := hlt
    refine ⟨δ / 2, half_pos hδ_pos, fun k hk ↦ ?_⟩
    rw [hS_eq] at hk
    by_contra hk_lt
    have hk_lt' : k < δ / 2 := not_le.mp hk_lt
    have hdist : dist k 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hk.1]; linarith
    have hval : minFragilityAdjRev P₀ k < τ := hball hdist hk.1.le
    linarith [hk.2]
  obtain ⟨δ, hδ_pos, hδ_lb⟩ := hk_lb
  let kstar := rsOptimalFragility P₀ τ
  have hkstar_pos : 0 < kstar := hδ_pos.trans_le (le_csInf hS_ne hδ_lb)
  have hval_ge : τ ≤ minFragilityAdjRev P₀ kstar := by
    by_contra hlt
    have hlt' : minFragilityAdjRev P₀ kstar < τ := not_le.mp hlt
    have hcont : ContinuousWithinAt (minFragilityAdjRev P₀) (Ici (0 : ℝ)) kstar :=
      continuousOn_minFragilityAdjRev hP₀ kstar hkstar_pos.le
    have hnhds := hcont.eventually (Iio_mem_nhds hlt')
    rw [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hkstar_pos)] at hnhds
    obtain ⟨η, hη_pos, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
    obtain ⟨k, hk_mem, hk_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right kstar hη_pos)
    have hle : kstar ≤ k := csInf_le hbdd_S hk_mem
    have hdist : dist k kstar < η := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
    have hk_val : minFragilityAdjRev P₀ k < τ := hball hdist
    rw [hS_eq] at hk_mem
    linarith [hk_mem.2]
  have hval_eq : minFragilityAdjRev P₀ kstar = τ := by
    refine le_antisymm ?_ hval_ge
    by_contra hgt
    have hgt' : τ < minFragilityAdjRev P₀ kstar := not_le.mp hgt
    have hcont : ContinuousWithinAt (minFragilityAdjRev P₀) (Ici (0 : ℝ)) kstar :=
      continuousOn_minFragilityAdjRev hP₀ kstar hkstar_pos.le
    have hnhds := hcont.eventually (Ioi_mem_nhds hgt')
    rw [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hkstar_pos)] at hnhds
    obtain ⟨η, hη_pos, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
    let k' := kstar - min (kstar / 2) (η / 2)
    have hk'_pos : 0 < k' := by linarith [min_le_left (kstar / 2) (η / 2)]
    have hk'_lt : k' < kstar := by linarith [lt_min (half_pos hkstar_pos) (half_pos hη_pos)]
    have hdist : dist k' kstar < η := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hk'_lt)]
      linarith [min_le_right (kstar / 2) (η / 2)]
    have hk'_val : τ < minFragilityAdjRev P₀ k' := hball hdist
    have hk'_mem : k' ∈ S := by rw [hS_eq]; exact ⟨hk'_pos, hk'_val.le⟩
    exact hk'_lt.not_ge (csInf_le hbdd_S hk'_mem)
  have hkstar_mem : kstar ∈ S := by rw [hS_eq]; exact ⟨hkstar_pos, hval_eq.ge⟩
  exact ⟨hkstar_pos, hval_eq, hkstar_mem, fun k hk ↦ csInf_le hbdd_S hk⟩

/-- Sufficient subdifferential optimality criterion: if `pi ∈ (0, maxPostedRevenue P₀]` satisfies
$k \int_{S_+(\pi)} x^{-1}\,dx \le 1 \le k \int_{S_-(\pi)} x^{-1}\,dx$ for `k > 0`, then
`pi = piStar P₀ k`. -/
theorem eq_piStar_of_subdiff {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {pi k : ℝ} (hk : 0 < k) (hpi0 : 0 < pi) (hpi_le : pi ≤ maxPostedRevenue P₀)
    (hlo : k * (∫ x in isoRevStrictSet P₀ pi, (1 / x : ℝ)) ≤ 1)
    (hhi : 1 ≤ k * (∫ x in isoRevWeakSet P₀ pi, (1 / x : ℝ))) :
    pi = piStar P₀ k := by
  have := hP₀.isProbabilityMeasure
  refine eq_piStar_of_isMinOn hP₀ hk ⟨hpi0.le, hpi_le⟩ fun y hy ↦ ?_
  change fragilityAdjRev P₀ pi k ≤ fragilityAdjRev P₀ y k
  rw [fragilityAdjRev_def, fragilityAdjRev_def]
  have hint_y : IntegrableOn (fun x ↦ max (ccdf P₀ x - y / x) 0) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_isoRevIntegrand P₀ hy.1)
  have hint_pi : IntegrableOn (fun x ↦ max (ccdf P₀ x - pi / x) 0) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_isoRevIntegrand P₀ hpi0.le)
  rcases le_total pi y with hpiy | hypi
  · have hsub : isoRevStrictSet P₀ pi ⊆ Ioc 0 1 := fun _ hx ↦ ⟨hx.1.1, hx.1.2.le⟩
    have hint_s : IntegrableOn ((isoRevStrictSet P₀ pi).indicator fun x ↦ -(y - pi) * (1 / x))
        (Ioc 0 1) volume := by
      rw [integrableOn_indicator_iff (measurableSet_isoRevStrictSet P₀ pi).nullMeasurableSet,
        inter_eq_left.mpr hsub]
      exact (integrableOn_one_div_isoRevStrictSet P₀ hpi0).const_mul (-(y - pi))
    have hpt : ∀ x ∈ Ioc (0 : ℝ) 1,
        (isoRevStrictSet P₀ pi).indicator (fun t ↦ -(y - pi) * (1 / t)) x ≤
          max (ccdf P₀ x - y / x) 0 - max (ccdf P₀ x - pi / x) 0 := by
      intro x hx
      by_cases hs : x ∈ isoRevStrictSet P₀ pi
      · rw [Set.indicator_of_mem hs, max_eq_left (sub_nonneg.mpr hs.2.le)]
        have : ccdf P₀ x - y / x ≤ max (ccdf P₀ x - y / x) 0 := le_max_left _ _
        have hcalc : (ccdf P₀ x - y / x) - (ccdf P₀ x - pi / x) = -(y - pi) * (1 / x) := by ring
        linarith
      · rw [Set.indicator_of_notMem hs]
        rcases eq_or_lt_of_le hx.2 with rfl | hx_lt1
        · have hccdf1 : ccdf P₀ 1 = 0 := by rw [ccdf_def, cdf_eq_one_of_one_le hP₀ le_rfl, sub_self]
          rw [hccdf1, zero_sub, zero_sub,
            max_eq_right (neg_nonpos.mpr (div_nonneg hy.1 zero_le_one)),
            max_eq_right (neg_nonpos.mpr (div_nonneg hpi0.le zero_le_one)), sub_self]
        · have hle : ccdf P₀ x ≤ pi / x := not_lt.mp fun hlt ↦ hs ⟨⟨hx.1, hx_lt1⟩, hlt⟩
          have hle_y : ccdf P₀ x ≤ y / x :=
            hle.trans (div_le_div_of_nonneg_right hpiy hx.1.le)
          rw [max_eq_right (sub_nonpos.mpr hle), max_eq_right (sub_nonpos.mpr hle_y), sub_self]
    have hmono := setIntegral_mono_on hint_s (hint_y.sub hint_pi) measurableSet_Ioc hpt
    simp only [Pi.sub_apply] at hmono
    rw [MeasureTheory.integral_indicator (measurableSet_isoRevStrictSet P₀ pi),
      Measure.restrict_restrict (measurableSet_isoRevStrictSet P₀ pi),
      inter_eq_left.mpr hsub, integral_const_mul, integral_sub hint_y hint_pi,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le zero_le_one] at hmono
    change -(y - pi) * (∫ x in isoRevStrictSet P₀ pi, (1 / x : ℝ)) ≤
      isoRevDist P₀ y - isoRevDist P₀ pi at hmono
    have h1 : -(y - pi) * (k * ∫ x in isoRevStrictSet P₀ pi, (1 / x : ℝ)) ≤
        k * (isoRevDist P₀ y - isoRevDist P₀ pi) := by
      have := mul_le_mul_of_nonneg_left hmono hk.le
      linarith
    have h2 : -(y - pi) * 1 ≤ -(y - pi) * (k * ∫ x in isoRevStrictSet P₀ pi, (1 / x : ℝ)) := by
      nlinarith [sub_nonneg.mpr hpiy]
    linarith
  · have hsub : isoRevWeakSet P₀ pi ⊆ Ioc 0 1 := fun _ hx ↦ ⟨hx.1.1, hx.1.2.le⟩
    have hint_w : IntegrableOn ((isoRevWeakSet P₀ pi).indicator fun x ↦ (pi - y) * (1 / x))
        (Ioc 0 1) volume := by
      rw [integrableOn_indicator_iff (measurableSet_isoRevWeakSet P₀ pi).nullMeasurableSet,
        inter_eq_left.mpr hsub]
      exact (integrableOn_one_div_isoRevWeakSet P₀ hpi0).const_mul (pi - y)
    have hpt : ∀ x ∈ Ioc (0 : ℝ) 1,
        (isoRevWeakSet P₀ pi).indicator (fun t ↦ (pi - y) * (1 / t)) x ≤
          max (ccdf P₀ x - y / x) 0 - max (ccdf P₀ x - pi / x) 0 := by
      intro x hx
      by_cases hw : x ∈ isoRevWeakSet P₀ pi
      · rw [Set.indicator_of_mem hw]
        have hge_pi : 0 ≤ ccdf P₀ x - pi / x := sub_nonneg.mpr hw.2
        have hge_y : 0 ≤ ccdf P₀ x - y / x :=
          sub_nonneg.mpr ((div_le_div_of_nonneg_right hypi hx.1.le).trans hw.2)
        rw [max_eq_left hge_pi, max_eq_left hge_y]
        linarith [show (ccdf P₀ x - y / x) - (ccdf P₀ x - pi / x) = (pi - y) * (1 / x) by ring]
      · rw [Set.indicator_of_notMem hw]
        rcases eq_or_lt_of_le hx.2 with rfl | hx_lt1
        · have hccdf1 : ccdf P₀ 1 = 0 := by rw [ccdf_def, cdf_eq_one_of_one_le hP₀ le_rfl, sub_self]
          rw [hccdf1, zero_sub, zero_sub,
            max_eq_right (neg_nonpos.mpr (div_nonneg hy.1 zero_le_one)),
            max_eq_right (neg_nonpos.mpr (div_nonneg hpi0.le zero_le_one)), sub_self]
        · have hlt : ccdf P₀ x < pi / x := not_le.mp fun hle ↦ hw ⟨⟨hx.1, hx_lt1⟩, hle⟩
          rw [max_eq_right (sub_nonpos.mpr hlt.le), sub_zero]
          exact le_max_right _ _
    have hmono := setIntegral_mono_on hint_w (hint_y.sub hint_pi) measurableSet_Ioc hpt
    simp only [Pi.sub_apply] at hmono
    rw [MeasureTheory.integral_indicator (measurableSet_isoRevWeakSet P₀ pi),
      Measure.restrict_restrict (measurableSet_isoRevWeakSet P₀ pi),
      inter_eq_left.mpr hsub, integral_const_mul, integral_sub hint_y hint_pi,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le zero_le_one] at hmono
    change (pi - y) * (∫ x in isoRevWeakSet P₀ pi, (1 / x : ℝ)) ≤
      isoRevDist P₀ y - isoRevDist P₀ pi at hmono
    have h1 : (pi - y) * (k * ∫ x in isoRevWeakSet P₀ pi, (1 / x : ℝ)) ≤
        k * (isoRevDist P₀ y - isoRevDist P₀ pi) := by
      have := mul_le_mul_of_nonneg_left hmono hk.le
      linarith
    have h2 : (pi - y) * 1 ≤ (pi - y) * (k * ∫ x in isoRevWeakSet P₀ pi, (1 / x : ℝ)) := by
      nlinarith [sub_nonneg.mpr hypi]
    linarith

/-! ### 3. Disjoint iso-revenue intervals and closed-form optimal RS mechanism -/

/-- Finite disjoint-interval decomposition of the upper iso-revenue locus at level `pi`:
there exist `J : ℕ` and endpoints `u, w : Fin J → ℝ` satisfying
`0 < u 0 < w 0 < u 1 < w 1 < ... < w (J - 1) ≤ 1` such that $\pi / x < \bar{P}_0(x)$ holds on
each open interval $(u_j, w_j)$ and $\bar{P}_0(x) < \pi / x$ holds on
$(0, 1) \setminus \bigcup_j [u_j, w_j]$. -/
structure DisjointIsoIntervals (P₀ : Measure ℝ) (pi : ℝ) where
  /-- Number of disjoint intervals $J(\pi)$. -/
  J : ℕ
  /-- Left endpoints $u_j(\pi)$ for $j \in \{0, \dots, J-1\}$. -/
  u : Fin J → ℝ
  /-- Right endpoints $w_j(\pi)$ for $j \in \{0, \dots, J-1\}$. -/
  w : Fin J → ℝ
  /-- Positivity of every left endpoint. -/
  u_pos : ∀ j, 0 < u j
  /-- Nondegeneracy $u_j < w_j$ of each interval. -/
  u_lt_w : ∀ j, u j < w j
  /-- Upper bound $w_j \le 1$. -/
  w_le_one : ∀ j, w j ≤ 1
  /-- Strict separation $w_j < u_{j+1}$ between consecutive intervals. -/
  w_lt_next_u : ∀ (j : Fin J) (h : j.1 + 1 < J), w j < u ⟨j.1 + 1, h⟩
  /-- Strict upper iso-revenue inequality inside $(u_j, w_j)$. -/
  strict_on_Ioo : ∀ j, ∀ x ∈ Ioo (u j) (w j), pi / x < ccdf P₀ x
  /-- Strict lower iso-revenue inequality outside $\bigcup_j [u_j, w_j]$. -/
  le_outside : ∀ x ∈ Ioo (0 : ℝ) 1, (∀ j, x ∉ Icc (u j) (w j)) → ccdf P₀ x < pi / x

/-- Strict ordering `w i < u j` for `i < j` in a `DisjointIsoIntervals` decomposition. -/
theorem DisjointIsoIntervals.w_lt_u_of_lt {P₀ : Measure ℝ} {pi : ℝ}
    (D : DisjointIsoIntervals P₀ pi) {i j : Fin D.J} (hij : i < j) : D.w i < D.u j := by
  rcases Nat.exists_eq_add_of_lt hij with ⟨k, hk⟩
  induction k generalizing i j with
  | zero =>
    have hsucc : i.1 + 1 < D.J := by omega
    have hj : j = ⟨i.1 + 1, hsucc⟩ := Fin.ext (by omega)
    rw [hj]
    exact D.w_lt_next_u i hsucc
  | succ k ih =>
    let m : Fin D.J := ⟨i.1 + k + 1, by omega⟩
    have hm1 : D.w i < D.u m := ih (by change i.1 < i.1 + k + 1; omega) rfl
    have hm2 : D.u m < D.w m := D.u_lt_w m
    have hsucc : m.1 + 1 < D.J := by dsimp [m]; omega
    have hj : j = ⟨m.1 + 1, hsucc⟩ := Fin.ext (by dsimp [m]; omega)
    have hm3 : D.w m < D.u j := by rw [hj]; exact D.w_lt_next_u m hsucc
    linarith

private lemma disjointIsoIntervals_pairwiseDisjoint {P₀ : Measure ℝ} {pi : ℝ}
    (D : DisjointIsoIntervals P₀ pi) :
    Pairwise (fun i j : Fin D.J ↦ Disjoint (Icc (D.u i) (D.w i)) (Icc (D.u j) (D.w j))) := by
  intro i j hne
  rw [Set.disjoint_iff]
  intro x ⟨hxi, hxj⟩
  rcases lt_or_gt_of_ne hne with hij | hji
  · linarith [hxi.2, D.w_lt_u_of_lt hij, hxj.1]
  · linarith [hxj.2, D.w_lt_u_of_lt hji, hxi.1]

private lemma disjointIsoIntervals_ae_eq {P₀ : Measure ℝ} {pi : ℝ}
    (D : DisjointIsoIntervals P₀ pi) :
    isoRevStrictSet P₀ pi =ᵐ[volume] ⋃ j, Ioo (D.u j) (D.w j) ∧
    isoRevWeakSet P₀ pi =ᵐ[volume] ⋃ j, Ioo (D.u j) (D.w j) := by
  have hsub_oo_strict : ⋃ j, Ioo (D.u j) (D.w j) ⊆ isoRevStrictSet P₀ pi :=
    iUnion_subset fun j x hx ↦
      ⟨⟨(D.u_pos j).trans hx.1, hx.2.trans_le (D.w_le_one j)⟩, D.strict_on_Ioo j x hx⟩
  have hsub_weak_cc : isoRevWeakSet P₀ pi ⊆ ⋃ j, Icc (D.u j) (D.w j) := by
    intro x hx
    by_contra hnot
    simp only [mem_iUnion, not_exists] at hnot
    exact hx.2.not_gt (D.le_outside x hx.1 hnot)
  have hsub_strict_cc : isoRevStrictSet P₀ pi ⊆ ⋃ j, Icc (D.u j) (D.w j) :=
    fun _ hx ↦ hsub_weak_cc ⟨hx.1, hx.2.le⟩
  have hsub_oo_weak : ⋃ j, Ioo (D.u j) (D.w j) ⊆ isoRevWeakSet P₀ pi :=
    iUnion_subset fun j x hx ↦ ⟨(hsub_oo_strict (mem_iUnion.mpr ⟨j, hx⟩)).1,
      (hsub_oo_strict (mem_iUnion.mpr ⟨j, hx⟩)).2.le⟩
  have hae_union : (⋃ j, Ioo (D.u j) (D.w j) : Set ℝ) =ᵐ[volume] ⋃ j, Icc (D.u j) (D.w j) :=
    EventuallyEqSet.countable_iUnion fun _ ↦ Ioo_ae_eq_Icc
  have hnull_cc_oo : volume ((⋃ j, Icc (D.u j) (D.w j)) \ ⋃ j, Ioo (D.u j) (D.w j)) = 0 :=
    (MeasureTheory.ae_eq_set.mp hae_union.symm).1
  have hstrict : isoRevStrictSet P₀ pi =ᵐ[volume] ⋃ j, Ioo (D.u j) (D.w j) :=
    MeasureTheory.ae_eq_set.mpr
      ⟨measure_mono_null (show isoRevStrictSet P₀ pi \ ⋃ j, Ioo (D.u j) (D.w j) ⊆
          (⋃ j, Icc (D.u j) (D.w j)) \ ⋃ j, Ioo (D.u j) (D.w j) from
          fun _ hx ↦ ⟨hsub_strict_cc hx.1, hx.2⟩) hnull_cc_oo,
       measure_mono_null (Set.sdiff_eq_empty.mpr hsub_oo_strict).le (by simp)⟩
  have hweak : isoRevWeakSet P₀ pi =ᵐ[volume] ⋃ j, Ioo (D.u j) (D.w j) :=
    MeasureTheory.ae_eq_set.mpr
      ⟨measure_mono_null (show isoRevWeakSet P₀ pi \ ⋃ j, Ioo (D.u j) (D.w j) ⊆
          (⋃ j, Icc (D.u j) (D.w j)) \ ⋃ j, Ioo (D.u j) (D.w j) from
          fun _ hx ↦ ⟨hsub_weak_cc hx.1, hx.2⟩) hnull_cc_oo,
       measure_mono_null (Set.sdiff_eq_empty.mpr hsub_oo_weak).le (by simp)⟩
  exact ⟨hstrict, hweak⟩

/-- Under a `DisjointIsoIntervals` decomposition at `pi`:
1. $\int_{S_+(\pi)} x^{-1}\,dx = \int_{S_-(\pi)} x^{-1}\,dx = \sum_{j} \ln(w_j / u_j)$;
2. $d(\pi) = \sum_j \int_{u_j}^{w_j} \bar{P}_0(x)\,dx - \pi \sum_j \ln(w_j / u_j)$. -/
theorem disjointIsoIntervals_integrals {P₀ : Measure ℝ} {pi : ℝ}
    (D : DisjointIsoIntervals P₀ pi) :
    (∫ x in isoRevStrictSet P₀ pi, (1 / x : ℝ)) = ∑ j : Fin D.J, Real.log (D.w j / D.u j) ∧
    (∫ x in isoRevWeakSet P₀ pi, (1 / x : ℝ)) = ∑ j : Fin D.J, Real.log (D.w j / D.u j) ∧
    isoRevDist P₀ pi =
      (∑ j : Fin D.J, ∫ x in D.u j..D.w j, ccdf P₀ x) -
        pi * ∑ j : Fin D.J, Real.log (D.w j / D.u j) := by
  obtain ⟨hstrict_ae, hweak_ae⟩ := disjointIsoIntervals_ae_eq D
  have hpair : Pairwise (fun i j : Fin D.J ↦
      Disjoint (Ioo (D.u i) (D.w i)) (Ioo (D.u j) (D.w j))) :=
    (disjointIsoIntervals_pairwiseDisjoint D).mono fun _ _ h ↦ h.mono Ioo_subset_Icc_self
      Ioo_subset_Icc_self
  have hint_one_div : ∀ j : Fin D.J, IntegrableOn (fun x : ℝ ↦ 1 / x) (Ioo (D.u j) (D.w j))
      volume := fun j ↦ by
    have hii : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume (D.u j) (D.w j) :=
      intervalIntegral.intervalIntegrable_inv (fun y hy ↦ by
        rw [uIcc_of_le (D.u_lt_w j).le] at hy; exact ((D.u_pos j).trans_le hy.1).ne')
        continuousOn_id
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (D.u_lt_w j).le] at hii
    exact (hii.congr_fun (fun x _ ↦ (one_div x).symm) measurableSet_Ioc).mono_set
      Ioo_subset_Ioc_self
  have hlog_eq : ∀ j : Fin D.J, ∫ x in Ioo (D.u j) (D.w j), (1 / x : ℝ) =
      Real.log (D.w j / D.u j) := fun j ↦ by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (D.u_lt_w j).le,
      show (∫ x in D.u j..D.w j, (1 / x : ℝ)) = ∫ x in D.u j..D.w j, x⁻¹ from
        intervalIntegral.integral_congr fun _ _ ↦ one_div _,
      integral_inv_of_pos (D.u_pos j) ((D.u_pos j).trans (D.u_lt_w j))]
  have hint_sum : ∫ x in ⋃ j, Ioo (D.u j) (D.w j), (1 / x : ℝ) =
      ∑ j : Fin D.J, Real.log (D.w j / D.u j) := by
    rw [integral_iUnion_fintype (fun _ ↦ measurableSet_Ioo) hpair hint_one_div]
    exact Finset.sum_congr rfl fun j _ ↦ hlog_eq j
  refine ⟨?_, ?_, ?_⟩
  · rw [Measure.restrict_congr_set hstrict_ae, hint_sum]
  · rw [Measure.restrict_congr_set hweak_ae, hint_sum]
  · have hind_eq : ∀ x ∈ Ioo (0 : ℝ) 1, max (ccdf P₀ x - pi / x) 0 =
        (isoRevStrictSet P₀ pi).indicator (fun y ↦ ccdf P₀ y - pi / y) x := by
      intro x hx
      by_cases hs : x ∈ isoRevStrictSet P₀ pi
      · rw [Set.indicator_of_mem hs, max_eq_left (sub_nonneg.mpr hs.2.le)]
      · have hle : ccdf P₀ x ≤ pi / x := not_lt.mp fun hlt ↦ hs ⟨hx, hlt⟩
        rw [Set.indicator_of_notMem hs, max_eq_right (sub_nonpos.mpr hle)]
    have hccdf_eq : isoRevDist P₀ pi =
        ∫ x in ⋃ j, Ioo (D.u j) (D.w j), (ccdf P₀ x - pi / x) := by
      rw [isoRevDist_def, intervalIntegral.integral_of_le zero_le_one,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        setIntegral_congr_fun measurableSet_Ioo hind_eq,
        MeasureTheory.integral_indicator (measurableSet_isoRevStrictSet P₀ pi),
        Measure.restrict_restrict (measurableSet_isoRevStrictSet P₀ pi),
        inter_eq_left.mpr (fun _ (hx : _ ∈ isoRevStrictSet P₀ pi) ↦ hx.1),
        Measure.restrict_congr_set hstrict_ae]
    rw [hccdf_eq]
    have hint_diff : ∀ j : Fin D.J,
        IntegrableOn (fun x ↦ ccdf P₀ x - pi / x) (Ioo (D.u j) (D.w j)) volume := fun j ↦ by
      have hc : IntegrableOn (ccdf P₀) (Ioo (D.u j) (D.w j)) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (D.u_lt_w j).le).mp
          (antitone_ccdf P₀).intervalIntegrable).mono_set Ioo_subset_Ioc_self
      have hp0 : IntegrableOn (fun x ↦ pi * (1 / x)) (Ioo (D.u j) (D.w j)) volume :=
        (hint_one_div j).const_mul pi
      have hp : IntegrableOn (fun x ↦ pi / x) (Ioo (D.u j) (D.w j)) volume :=
        hp0.congr_fun (fun x _ ↦ (div_eq_mul_one_div pi x).symm) measurableSet_Ioo
      exact hc.sub hp
    rw [integral_iUnion_fintype (fun _ ↦ measurableSet_Ioo) hpair hint_diff]
    have hterm : ∀ j : Fin D.J,
        ∫ x in Ioo (D.u j) (D.w j), (ccdf P₀ x - pi / x) =
          (∫ x in D.u j..D.w j, ccdf P₀ x) - pi * Real.log (D.w j / D.u j) := fun j ↦ by
      have hc : IntegrableOn (ccdf P₀) (Ioo (D.u j) (D.w j)) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (D.u_lt_w j).le).mp
          (antitone_ccdf P₀).intervalIntegrable).mono_set Ioo_subset_Ioc_self
      have hp : IntegrableOn (fun x ↦ pi * (1 / x)) (Ioo (D.u j) (D.w j)) volume :=
        (hint_one_div j).const_mul pi
      have hcongr : ∫ x in Ioo (D.u j) (D.w j), (ccdf P₀ x - pi / x) =
          ∫ x in Ioo (D.u j) (D.w j), (ccdf P₀ x - pi * (1 / x)) :=
        setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring
      rw [hcongr, integral_sub hc hp, integral_const_mul, hlog_eq j,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (D.u_lt_w j).le]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Closed-form characterization of $\pi^*(k)$ and $\rho^*(k)$ under disjoint iso-revenue
intervals:
1. $\sum_{j=0}^{J-1} \ln(w_j / u_j) = 1 / k$;
2. $\rho^*(k) = k \sum_{j=0}^{J-1} \int_{u_j}^{w_j} \bar{P}_0(x)\,dx$. -/
theorem prop_optimalPi_closed_form {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {k : ℝ} (hk : 0 < k)
    (hmax : 0 < maxPostedRevenue P₀) (D : DisjointIsoIntervals P₀ (piStar P₀ k)) :
    (∑ j : Fin D.J, Real.log (D.w j / D.u j) = 1 / k) ∧
    minFragilityAdjRev P₀ k = k * ∑ j : Fin D.J, ∫ x in D.u j..D.w j, ccdf P₀ x := by
  obtain ⟨_, hlo, hhi⟩ := piStar_pos_and_subdiff hP₀ hk hmax
  obtain ⟨hs, hw, hd⟩ := disjointIsoIntervals_integrals D
  rw [hs] at hlo
  rw [hw] at hhi
  have hk_sum : k * ∑ j : Fin D.J, Real.log (D.w j / D.u j) = 1 := le_antisymm hlo hhi
  have hsum_eq : ∑ j : Fin D.J, Real.log (D.w j / D.u j) = 1 / k :=
    eq_one_div_of_mul_eq_one_right hk_sum
  refine ⟨hsum_eq, ?_⟩
  rw [← fragilityAdjRev_piStar hP₀ k, fragilityAdjRev_def, hd, hsum_eq]
  have hcancel : k * (piStar P₀ k * (1 / k)) = piStar P₀ k := by field_simp [hk.ne']
  linarith

/-- Converse optimality criterion: if `pi ∈ (0, maxPostedRevenue P₀]` admits a
`DisjointIsoIntervals P₀ pi` decomposition `D` with $\sum_j \ln(w_j / u_j) = 1 / k$ (`k > 0`),
then `pi = piStar P₀ k`. -/
theorem eq_piStar_of_disjointIsoIntervals_log_sum {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {k pi : ℝ} (hk : 0 < k) (hpi0 : 0 < pi) (hpi_le : pi ≤ maxPostedRevenue P₀)
    (D : DisjointIsoIntervals P₀ pi)
    (hsum : ∑ j : Fin D.J, Real.log (D.w j / D.u j) = 1 / k) :
    pi = piStar P₀ k := by
  obtain ⟨hs, hw, _⟩ := disjointIsoIntervals_integrals D
  have hk1 : k * ∑ j : Fin D.J, Real.log (D.w j / D.u j) = 1 := by
    rw [hsum, mul_one_div_cancel hk.ne']
  exact eq_piStar_of_subdiff hP₀ hk hpi0 hpi_le (by rw [hs, hk1]) (by rw [hw, hk1])

/-- Clamped-sum allocation and payment formulas for `optimalDirectMech P₀ k` under a
`DisjointIsoIntervals` decomposition at `piStar P₀ k`:
- $q^*(v) = k \sum_j \ln(\min(w_j, \max(u_j, v)) / u_j)$,
- $m^*(v) = k \sum_j (\min(w_j, \max(u_j, v)) - u_j)$. -/
theorem optimalDirectMech_eq_sum_clamped {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {k : ℝ}
    (hk : 0 < k) (hmax : 0 < maxPostedRevenue P₀)
    (D : DisjointIsoIntervals P₀ (piStar P₀ k)) (v : ℝ) :
    (optimalDirectMech P₀ k).q v =
      k * ∑ j : Fin D.J, Real.log (min (D.w j) (max (D.u j) v) / D.u j) ∧
    (optimalDirectMech P₀ k).m v =
      k * ∑ j : Fin D.J, (min (D.w j) (max (D.u j) v) - D.u j) := by
  classical
  have := hP₀.isProbabilityMeasure
  let pi := piStar P₀ k
  have hpi_pos := (piStar_pos_and_subdiff hP₀ hk hmax).1
  obtain ⟨hstrict_ae, hweak_ae⟩ := disjointIsoIntervals_ae_eq D
  let U : Set ℝ := ⋃ j, Ioo (D.u j) (D.w j)
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo
  have hU_sub : U ⊆ Ioc 0 1 := iUnion_subset fun j _ hx ↦
    ⟨(D.u_pos j).trans hx.1, hx.2.le.trans (D.w_le_one j)⟩
  have hg_ae : optimalPriceDensity P₀ pi k =ᵐ[volume.restrict (Ioc 0 1)]
      U.indicator (fun x ↦ k / x) := by
    have hdiff1 : volume (isoRevWeakSet P₀ pi \ isoRevStrictSet P₀ pi) = 0 := by
      have hae_sw : isoRevWeakSet P₀ pi =ᵐ[volume] isoRevStrictSet P₀ pi :=
        hweak_ae.trans hstrict_ae.symm
      exact (MeasureTheory.ae_eq_set.mp hae_sw).1
    have hae_ind : (isoRevStrictSet P₀ pi).indicator (fun x ↦ k / x) =ᵐ[volume]
        U.indicator (fun x ↦ k / x) := indicator_ae_eq_of_ae_eq_set hstrict_ae
    refine ae_restrict_of_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hdiff1, hae_ind] with x hx_not_diff hx_ind
    by_cases h1 : x ∈ isoRevStrictSet P₀ pi
    · rw [optimalPriceDensity_of_mem_strict h1, ← hx_ind, Set.indicator_of_mem h1]
    · have h2 : x ∉ isoRevWeakSet P₀ pi := fun hw ↦ hx_not_diff ⟨hw, h1⟩
      rw [optimalPriceDensity_of_notMem_weak h2, ← hx_ind, Set.indicator_of_notMem h1]
  have hpair : Pairwise (fun i j : Fin D.J ↦
      Disjoint (Ioo (D.u i) (D.w i)) (Ioo (D.u j) (D.w j))) :=
    (disjointIsoIntervals_pairwiseDisjoint D).mono fun _ _ h ↦ h.mono Ioo_subset_Icc_self
      Ioo_subset_Icc_self
  have hpair_v : Pairwise (fun i j : Fin D.J ↦
      Disjoint (Ioo (D.u i) (D.w i) ∩ Iic v) (Ioo (D.u j) (D.w j) ∩ Iic v)) :=
    hpair.mono fun _ _ h ↦ h.mono inter_subset_left inter_subset_left
  have hq_eq : (optimalDirectMech P₀ k).q v =
      k * ∑ j : Fin D.J, Real.log (min (D.w j) (max (D.u j) v) / D.u j) := by
    rw [optimalDirectMech_def, randomizedPriceMech_q, measureReal_def, optimalPriceMeasure_def,
      withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have hg_int_v : IntegrableOn (optimalPriceDensity P₀ pi k) (Iic v ∩ Ioc 0 1) volume :=
      (integrableOn_optimalPriceDensity hpi_pos).mono_set inter_subset_right
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int_v
      (ae_restrict_of_ae (Eventually.of_forall fun x ↦ optimalPriceDensity_nonneg P₀ hk.le x)),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ optimalPriceDensity_nonneg P₀ hk.le x)]
    have hcongr : ∫ x in Iic v ∩ Ioc 0 1, optimalPriceDensity P₀ pi k x =
        ∫ x in Iic v ∩ Ioc 0 1, U.indicator (fun y ↦ k / y) x :=
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_right hg_ae)
    rw [hcongr, MeasureTheory.integral_indicator hU_meas,
      Measure.restrict_restrict hU_meas,
      show U ∩ (Iic v ∩ Ioc 0 1) = ⋃ j, (Ioo (D.u j) (D.w j) ∩ Iic v) by
        ext x; simp only [U, mem_inter_iff, mem_iUnion, mem_Iic, mem_Ioc, mem_Ioo]
        constructor
        · rintro ⟨⟨j, hj1, hj2⟩, hxv, _⟩; exact ⟨j, ⟨hj1, hj2⟩, hxv⟩
        · rintro ⟨j, ⟨hj1, hj2⟩, hxv⟩
          exact ⟨⟨j, hj1, hj2⟩, hxv, (D.u_pos j).trans hj1, hj2.le.trans (D.w_le_one j)⟩]
    have hint_j : ∀ j : Fin D.J,
        IntegrableOn (fun y ↦ k / y) (Ioo (D.u j) (D.w j) ∩ Iic v) volume := fun j ↦ by
      have hii : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume (D.u j) (D.w j) :=
        intervalIntegral.intervalIntegrable_inv (fun t ht ↦ by
          rw [uIcc_of_le (D.u_lt_w j).le] at ht; exact ((D.u_pos j).trans_le ht.1).ne')
          continuousOn_id
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (D.u_lt_w j).le] at hii
      have h1 : IntegrableOn (fun y ↦ k * y⁻¹) (Ioo (D.u j) (D.w j)) volume :=
        (hii.mono_set Ioo_subset_Ioc_self).const_mul k
      exact (h1.congr_fun (fun y _ ↦ (div_eq_mul_inv k y).symm) measurableSet_Ioo).mono_set
        inter_subset_left
    rw [integral_iUnion_fintype (fun _ ↦ measurableSet_Ioo.inter measurableSet_Iic) hpair_v hint_j,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases le_or_gt v (D.u j) with hvu | huv
    · have hempty : Ioo (D.u j) (D.w j) ∩ Iic v = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; linarith [h1.1]
      rw [hempty, setIntegral_empty, max_eq_left hvu, min_eq_right (D.u_lt_w j).le,
        div_self (D.u_pos j).ne', Real.log_one, mul_zero]
    · have hset_eq : (Ioo (D.u j) (D.w j) ∩ Iic v : Set ℝ) =ᵐ[volume]
          Ioc (D.u j) (min (D.w j) v) := by
        rcases le_or_gt (D.w j) v with hwv | hvw
        · have heq1 : Ioo (D.u j) (D.w j) ∩ Iic v = Ioo (D.u j) (D.w j) :=
            inter_eq_left.mpr fun _ hx ↦ hx.2.le.trans hwv
          rw [heq1, min_eq_left hwv]
          exact Ioo_ae_eq_Ioc
        · have heq2 : Ioo (D.u j) (D.w j) ∩ Iic v = Ioc (D.u j) v := by
            ext x; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
            exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_lt hvw⟩, h2⟩⟩
          rw [heq2, min_eq_right hvw.le]
      have hle_min : D.u j < min (D.w j) v := lt_min (D.u_lt_w j) huv
      rw [Measure.restrict_congr_set hset_eq, ← intervalIntegral.integral_of_le hle_min.le,
        show (∫ x in D.u j..min (D.w j) v, k / x) = k * ∫ x in D.u j..min (D.w j) v, x⁻¹ by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ ↦ div_eq_mul_inv k _,
        integral_inv_of_pos (D.u_pos j) ((D.u_pos j).trans hle_min), max_eq_right huv.le]
  have hm_eq : (optimalDirectMech P₀ k).m v =
      k * ∑ j : Fin D.J, (min (D.w j) (max (D.u j) v) - D.u j) := by
    rw [optimalDirectMech_def, randomizedPriceMech_m, ← integral_indicator measurableSet_Iic,
      optimalPriceMeasure_def]
    have hg_meas := measurable_optimalPriceDensity P₀ pi k
    have htoReal : (fun x ↦ (ENNReal.ofReal (optimalPriceDensity P₀ pi k x)).toReal •
        (Iic v).indicator id x) =
        fun x ↦ optimalPriceDensity P₀ pi k x * (Iic v).indicator id x := by
      funext x
      rw [ENNReal.toReal_ofReal (optimalPriceDensity_nonneg P₀ hk.le x), smul_eq_mul]
    have hwith : ∫ p, (Iic v).indicator id p ∂(volume.restrict (Ioc 0 1)).withDensity
          (fun x ↦ ENNReal.ofReal (optimalPriceDensity P₀ pi k x)) =
        ∫ x in Ioc (0 : ℝ) 1, optimalPriceDensity P₀ pi k x * (Iic v).indicator id x := by
      calc ∫ p, (Iic v).indicator id p ∂(volume.restrict (Ioc 0 1)).withDensity
            (fun x ↦ ENNReal.ofReal (optimalPriceDensity P₀ pi k x))
        _ = ∫ x in Ioc (0 : ℝ) 1, (ENNReal.ofReal (optimalPriceDensity P₀ pi k x)).toReal •
              (Iic v).indicator id x :=
            integral_withDensity_eq_integral_toReal_smul₀ hg_meas.ennreal_ofReal.aemeasurable
              (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) ((Iic v).indicator id)
        _ = ∫ x in Ioc (0 : ℝ) 1, optimalPriceDensity P₀ pi k x * (Iic v).indicator id x := by
            rw [htoReal]
    rw [show (fun x : ℝ ↦ x) = id from rfl, hwith]
    have hcongr2 : ∫ x in Ioc (0 : ℝ) 1, optimalPriceDensity P₀ pi k x * (Iic v).indicator id x =
        ∫ x in Ioc (0 : ℝ) 1, (U ∩ Iic v).indicator (fun _ ↦ k) x := by
      refine integral_congr_ae ?_
      filter_upwards [hg_ae, ae_restrict_mem measurableSet_Ioc] with x hx_eq hx_oc
      rw [hx_eq]
      by_cases hxU : x ∈ U
      · by_cases hxv : x ≤ v
        · rw [Set.indicator_of_mem hxU, Set.indicator_of_mem (mem_Iic.mpr hxv), id_eq,
            Set.indicator_of_mem (show x ∈ U ∩ Iic v from ⟨hxU, mem_Iic.mpr hxv⟩),
            div_mul_cancel₀ _ hx_oc.1.ne']
        · rw [Set.indicator_of_mem hxU, Set.indicator_of_notMem hxv, mul_zero,
            Set.indicator_of_notMem (fun (h : x ∈ U ∩ Iic v) ↦ hxv h.2)]
      · rw [Set.indicator_of_notMem hxU, zero_mul,
          Set.indicator_of_notMem (fun (h : x ∈ U ∩ Iic v) ↦ hxU h.1)]
    rw [hcongr2, MeasureTheory.integral_indicator (hU_meas.inter measurableSet_Iic),
      Measure.restrict_restrict (hU_meas.inter measurableSet_Iic),
      inter_eq_left.mpr (inter_subset_left.trans hU_sub),
      show U ∩ Iic v = ⋃ j, (Ioo (D.u j) (D.w j) ∩ Iic v) by
        ext x; simp [U, mem_inter_iff, mem_iUnion]]
    have hint_k : ∀ j : Fin D.J,
        IntegrableOn (fun _ : ℝ ↦ k) (Ioo (D.u j) (D.w j) ∩ Iic v) volume := fun j ↦
      integrableOn_const (hs := ((measure_mono inter_subset_left).trans_lt measure_Ioo_lt_top).ne)
    rw [integral_iUnion_fintype (fun _ ↦ measurableSet_Ioo.inter measurableSet_Iic) hpair_v hint_k,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm _ k]
    congr 1
    rcases le_or_gt v (D.u j) with hvu | huv
    · have hempty : Ioo (D.u j) (D.w j) ∩ Iic v = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; linarith [h1.1]
      rw [hempty, measureReal_empty, max_eq_left hvu, min_eq_right (D.u_lt_w j).le, sub_self]
    · rcases le_or_gt (D.w j) v with hwv | hvw
      · have heq1 : Ioo (D.u j) (D.w j) ∩ Iic v = Ioo (D.u j) (D.w j) :=
          inter_eq_left.mpr fun _ hx ↦ hx.2.le.trans hwv
        rw [heq1, measureReal_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (D.u_lt_w j).le),
          max_eq_right huv.le, min_eq_left hwv]
      · have heq2 : Ioo (D.u j) (D.w j) ∩ Iic v = Ioc (D.u j) v := by
          ext x; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_lt hvw⟩, h2⟩⟩
        rw [heq2, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv.le),
          max_eq_right huv.le, min_eq_right hvw.le]
  exact ⟨hq_eq, hm_eq⟩

/-- Piecewise explicit characterization of the optimal robust satisficing mechanism on `[0, 1]`:
under `0 < τ < maxPostedRevenue P₀`, setting `k* = rsOptimalFragility P₀ τ` and given a
`DisjointIsoIntervals` decomposition `D` at `piStar P₀ k*`:
1. `optimalDirectMech P₀ k*` is RS-feasible at optimal fragility `k*`;
2. Below the first iso-revenue interval (`∀ i, v ≤ D.u i`, corresponding to $j = 0$,
   $v \in [0, u_1^*)$), $q^*(v) = 0$ and $m^*(v) = 0$;
3. For each `j` and `v ∈ [u_j, w_j)`,
   $q^*(v) = k^*(\sum_{i < j} \ln(w_i / u_i) + \ln(v / u_j))$ and
   $m^*(v) = k^*(\sum_{i < j} (w_i - u_i) + (v - u_j))$;
4. For each `j` and `v ≥ w_j` bounded above by `u_{j+1}` (when `j + 1 < J`),
   $q^*(v) = k^* \sum_{i \le j} \ln(w_i / u_i)$ and $m^*(v) = k^* \sum_{i \le j} (w_i - u_i)$;
5. At `v = 1`, $q^*(1) = 1$ and $m^*(1) = k^* \sum_i (w_i - u_i)$. -/
theorem thm_optimalRS_mechanism {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ_lt : τ < maxPostedRevenue P₀)
    (D : DisjointIsoIntervals P₀ (piStar P₀ (rsOptimalFragility P₀ τ))) :
    let kstar := rsOptimalFragility P₀ τ
    let Mstar := optimalDirectMech P₀ kstar
    IsRSFeasible P₀ τ Mstar kstar ∧
    (∀ v, (∀ i : Fin D.J, v ≤ D.u i) → Mstar.q v = 0 ∧ Mstar.m v = 0) ∧
    (∀ j : Fin D.J, ∀ v ∈ Ico (D.u j) (D.w j),
      Mstar.q v = kstar * ((∑ i ∈ Finset.univ.filter (· < j), Real.log (D.w i / D.u i)) +
          Real.log (v / D.u j)) ∧
      Mstar.m v = kstar * ((∑ i ∈ Finset.univ.filter (· < j), (D.w i - D.u i)) +
          (v - D.u j))) ∧
    (∀ j : Fin D.J, ∀ v, D.w j ≤ v → (∀ h : j.1 + 1 < D.J, v ≤ D.u ⟨j.1 + 1, h⟩) →
      Mstar.q v = kstar * (∑ i ∈ Finset.univ.filter (· ≤ j), Real.log (D.w i / D.u i)) ∧
      Mstar.m v = kstar * (∑ i ∈ Finset.univ.filter (· ≤ j), (D.w i - D.u i))) ∧
    (Mstar.q 1 = 1 ∧ Mstar.m 1 = kstar * ∑ i : Fin D.J, (D.w i - D.u i)) := by
  have hmax : 0 < maxPostedRevenue P₀ := hτ0.trans hτ_lt
  obtain ⟨hk_pos, hk_val, _⟩ := minFragilityAdjRev_rsOptimalFragility hP₀ hτ0 hτ_lt
  let kstar := rsOptimalFragility P₀ τ
  let Mstar := optimalDirectMech P₀ kstar
  have hfeas : IsRSFeasible P₀ τ Mstar kstar := by
    refine ⟨(isZeroNormalized_optimalDirectMech hP₀ hk_pos hmax).1, hk_pos, fun P hP ↦ ?_⟩
    have hge := expectedRevenue_optimalDirectMech_add_ge hP₀ hP hk_pos hmax
    linarith [hk_val]
  refine ⟨hfeas, ?_, ?_, ?_, ?_⟩
  · intro v hv_le
    obtain ⟨hq, hm⟩ := optimalDirectMech_eq_sum_clamped hP₀ hk_pos hmax D v
    refine ⟨?_, ?_⟩
    · rw [hq]
      have h0 : ∑ i : Fin D.J, Real.log (min (D.w i) (max (D.u i) v) / D.u i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [max_eq_left (hv_le i), min_eq_right (D.u_lt_w i).le,
            div_self (D.u_pos i).ne', Real.log_one]
      rw [h0, mul_zero]
    · rw [hm]
      have h0 : ∑ i : Fin D.J, (min (D.w i) (max (D.u i) v) - D.u i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [max_eq_left (hv_le i), min_eq_right (D.u_lt_w i).le, sub_self]
      rw [h0, mul_zero]
  · intro j v hv
    obtain ⟨hq, hm⟩ := optimalDirectMech_eq_sum_clamped hP₀ hk_pos hmax D v
    rw [hq, hm]
    have hsplit_q : (∑ i : Fin D.J, Real.log (min (D.w i) (max (D.u i) v) / D.u i)) =
        (∑ i ∈ Finset.univ.filter (· < j), Real.log (D.w i / D.u i)) + Real.log (v / D.u j) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < j)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij := (Finset.mem_filter.mp hi).2
        have hwi_lt : D.w i < v := (D.w_lt_u_of_lt hij).trans_le hv.1
        rw [max_eq_right ((D.u_lt_w i).trans hwi_lt).le, min_eq_left hwi_lt.le]
      · have hfilter_ge : (Finset.univ.filter fun i : Fin D.J ↦ ¬ i < j) =
            insert j (Finset.univ.filter (j < ·)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          omega
        rw [hfilter_ge, Finset.sum_insert (by simp)]
        have h_j : min (D.w j) (max (D.u j) v) = v := by
          rw [max_eq_right hv.1, min_eq_right hv.2.le]
        have h_rest : ∑ i ∈ Finset.univ.filter (j < ·),
            Real.log (min (D.w i) (max (D.u i) v) / D.u i) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hji := (Finset.mem_filter.mp hi).2
          have hv_lt : v < D.u i := hv.2.trans (D.w_lt_u_of_lt hji)
          rw [max_eq_left hv_lt.le, min_eq_right (D.u_lt_w i).le, div_self (D.u_pos i).ne',
            Real.log_one]
        rw [h_j, h_rest, add_zero]
    have hsplit_m : (∑ i : Fin D.J, (min (D.w i) (max (D.u i) v) - D.u i)) =
        (∑ i ∈ Finset.univ.filter (· < j), (D.w i - D.u i)) + (v - D.u j) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < j)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij := (Finset.mem_filter.mp hi).2
        have hwi_lt : D.w i < v := (D.w_lt_u_of_lt hij).trans_le hv.1
        rw [max_eq_right ((D.u_lt_w i).trans hwi_lt).le, min_eq_left hwi_lt.le]
      · have hfilter_ge : (Finset.univ.filter fun i : Fin D.J ↦ ¬ i < j) =
            insert j (Finset.univ.filter (j < ·)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          omega
        rw [hfilter_ge, Finset.sum_insert (by simp)]
        have h_j : min (D.w j) (max (D.u j) v) = v := by
          rw [max_eq_right hv.1, min_eq_right hv.2.le]
        have h_rest : ∑ i ∈ Finset.univ.filter (j < ·),
            (min (D.w i) (max (D.u i) v) - D.u i) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hji := (Finset.mem_filter.mp hi).2
          have hv_lt : v < D.u i := hv.2.trans (D.w_lt_u_of_lt hji)
          rw [max_eq_left hv_lt.le, min_eq_right (D.u_lt_w i).le, sub_self]
        rw [h_j, h_rest, add_zero]
    exact ⟨by rw [hsplit_q], by rw [hsplit_m]⟩
  · intro j v hwv hnext
    obtain ⟨hq, hm⟩ := optimalDirectMech_eq_sum_clamped hP₀ hk_pos hmax D v
    rw [hq, hm]
    have hv_le_gt : ∀ i : Fin D.J, j < i → v ≤ D.u i := by
      intro i hji
      have hsucc : j.1 + 1 < D.J := by omega
      let j1 : Fin D.J := ⟨j.1 + 1, hsucc⟩
      have hv_j1 : v ≤ D.u j1 := hnext hsucc
      rcases eq_or_lt_of_le (show j1 ≤ i by change j.1 + 1 ≤ i.1; omega) with rfl | hlt
      · exact hv_j1
      · exact hv_j1.trans ((D.u_lt_w j1).trans (D.w_lt_u_of_lt hlt)).le
    have hsplit_q : (∑ i : Fin D.J, Real.log (min (D.w i) (max (D.u i) v) / D.u i)) =
        ∑ i ∈ Finset.univ.filter (· ≤ j), Real.log (D.w i / D.u i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ j)]
      have h1 : ∑ i ∈ Finset.univ.filter (· ≤ j),
          Real.log (min (D.w i) (max (D.u i) v) / D.u i) =
          ∑ i ∈ Finset.univ.filter (· ≤ j), Real.log (D.w i / D.u i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij := (Finset.mem_filter.mp hi).2
        have hwi_le : D.w i ≤ v := by
          rcases eq_or_lt_of_le hij with rfl | hlt
          · exact hwv
          · exact ((D.w_lt_u_of_lt hlt).trans (D.u_lt_w j)).le.trans hwv
        rw [max_eq_right ((D.u_lt_w i).le.trans hwi_le), min_eq_left hwi_le]
      have h2 : ∑ i ∈ Finset.univ.filter (fun x ↦ ¬ x ≤ j),
          Real.log (min (D.w i) (max (D.u i) v) / D.u i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hji : j < i := not_le.mp (Finset.mem_filter.mp hi).2
        rw [max_eq_left (hv_le_gt i hji), min_eq_right (D.u_lt_w i).le,
          div_self (D.u_pos i).ne', Real.log_one]
      rw [h1, h2, add_zero]
    have hsplit_m : (∑ i : Fin D.J, (min (D.w i) (max (D.u i) v) - D.u i)) =
        ∑ i ∈ Finset.univ.filter (· ≤ j), (D.w i - D.u i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ j)]
      have h1 : ∑ i ∈ Finset.univ.filter (· ≤ j), (min (D.w i) (max (D.u i) v) - D.u i) =
          ∑ i ∈ Finset.univ.filter (· ≤ j), (D.w i - D.u i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij := (Finset.mem_filter.mp hi).2
        have hwi_le : D.w i ≤ v := by
          rcases eq_or_lt_of_le hij with rfl | hlt
          · exact hwv
          · exact ((D.w_lt_u_of_lt hlt).trans (D.u_lt_w j)).le.trans hwv
        rw [max_eq_right ((D.u_lt_w i).le.trans hwi_le), min_eq_left hwi_le]
      have h2 : ∑ i ∈ Finset.univ.filter (fun x ↦ ¬ x ≤ j),
          (min (D.w i) (max (D.u i) v) - D.u i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hji : j < i := not_le.mp (Finset.mem_filter.mp hi).2
        rw [max_eq_left (hv_le_gt i hji), min_eq_right (D.u_lt_w i).le, sub_self]
      rw [h1, h2, add_zero]
    exact ⟨by rw [hsplit_q], by rw [hsplit_m]⟩
  · obtain ⟨hq1, hm1⟩ := optimalDirectMech_eq_sum_clamped hP₀ hk_pos hmax D 1
    obtain ⟨hsum_log, _⟩ := prop_optimalPi_closed_form hP₀ hk_pos hmax D
    refine ⟨?_, ?_⟩
    · rw [hq1]
      have hclamp1 : ∀ i : Fin D.J, min (D.w i) (max (D.u i) 1) = D.w i := fun i ↦ by
        rw [max_eq_right ((D.u_lt_w i).le.trans (D.w_le_one i)), min_eq_left (D.w_le_one i)]
      simp_rw [hclamp1]
      rw [hsum_log, mul_one_div_cancel hk_pos.ne']
    · rw [hm1]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [max_eq_right ((D.u_lt_w i).le.trans (D.w_le_one i)), min_eq_left (D.w_le_one i)]

end Papers.arxiv_2605_17741
