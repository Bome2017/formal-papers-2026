module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.GartnerEllisSupport
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Papers.arxiv_2603_28853.ClassicalMeasures
public import Papers.arxiv_2603_28853.ClassicalMoments
public import Papers.arxiv_2603_28853.CoherentStates
public import Papers.arxiv_2603_28853.Defs
public import Papers.arxiv_2603_28853.RateFunctions
public import Papers.arxiv_2603_28853.SelfDualMoments

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Matching of $\alpha$-Local and Coherent-State Rate Functions

This module formalizes Section 3.4.1 Theorem 3.16 (`\label{matchinglocalratefunctions}`) and
Appendix G of Poland and Rogelberg, `arXiv:2603.28853v1`, under standard Lean axioms, together
with the verified counterexample at $\alpha = 1$ (and sharp restriction $0 < \beta \le \alpha < 1$).

## Main declarations

- `HasSuperExpTightness`: super-exponential tightness predicate `$(\star)$` at speed
  $\Delta_n^{1 - \beta}$ outside $\delta$-thickenings of $K$.
- `tendsto_alphaLocal_eq_coherentStateRateFn_of_superExpTightness`: forward direction, proving
  convergence in $C(\mathbb{R}^2, \mathbb{R})$ of $\lambda_n(\alpha; \cdot)$ to
  $\tilde{\lambda}_\nu$ for all $\alpha \in [\beta, 1)$ when $0 < \beta < 1$.
- `superExpTightness_of_tendsto_alphaLocal_eq_coherentStateRateFn`: reverse direction via the
  finite-dimensional Gärtner–Ellis upper bound.
- `matching_local_rate_functions`: equivalence theorem (`\label{matchinglocalratefunctions}`) for
  $0 < \beta < 1$ and $\alpha \in [\beta, 1)$.
- `nuPlusHeavying`, `matchingLocalRateFunctions_alpha_one_counterexample`: counterexample on
  `nuPlusCorrelator` showing super-exponential tightness holds at $\beta = 1/2$ while at
  $\alpha = 1$ the regulated limit $\log((1 + e^2)/2)$ strictly differs from
  $\tilde{\lambda}_{\nu^{(+)}}(1, 1) = 2$.

## Source correspondence

- `\label{matchinglocalratefunctions}` (Sec. 3.4.1, App. G): `HasSuperExpTightness`,
  `tendsto_alphaLocal_eq_coherentStateRateFn_of_superExpTightness`,
  `superExpTightness_of_tendsto_alphaLocal_eq_coherentStateRateFn`,
  `matching_local_rate_functions`.
-/

public section

namespace Papers.arxiv_2603_28853

open Complex Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Real InnerProductSpace ENNReal

/-! ### 1. Super-exponential tightness $(\star)$ and continuity of `coherentStateRateFn` -/

/-- Super-exponential tightness condition `$(\star)$` at speed $\Delta_n^{1 - \beta}$ outside
metric $\delta$-neighborhoods of a set $K \subset \mathbb{R}^2$. -/
def HasSuperExpTightness (H : HeavyingSequence) (K : Set R2) (β : ℝ) : Prop :=
  ∀ δ > 0, Tendsto (fun n ↦ ((((H.dim n) ^ (1 - β))⁻¹ : ℝ) : EReal) *
    ENNReal.log (((H.corr n).rescaledMeasure : Measure R2) {η | δ < Metric.infDist η K}))
    atTop (𝓝 ⊥)

theorem hasSuperExpTightness_def (H : HeavyingSequence) (K : Set R2) (β : ℝ) :
    HasSuperExpTightness H K β =
      (∀ δ > 0, Tendsto (fun n ↦ ((((H.dim n) ^ (1 - β))⁻¹ : ℝ) : EReal) *
        ENNReal.log (((H.corr n).rescaledMeasure : Measure R2) {η | δ < Metric.infDist η K}))
        atTop (𝓝 ⊥)) := by rfl

theorem hasSuperExpTightness_iff (H : HeavyingSequence) (K : Set R2) (β : ℝ) :
    HasSuperExpTightness H K β ↔
      ∀ δ > 0, Tendsto (fun n ↦ ((((H.dim n) ^ (1 - β))⁻¹ : ℝ) : EReal) *
        ENNReal.log (((H.corr n).rescaledMeasure : Measure R2) {η | δ < Metric.infDist η K}))
        atTop (𝓝 ⊥) := by rfl

theorem setOf_lt_infDist_eq_compl_cthickening {K : Set R2} (hK : K.Nonempty) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    {η : R2 | δ < Metric.infDist η K} = (Metric.cthickening δ K)ᶜ :=
  (TauCeti.compl_cthickening_eq_setOf_lt_infDist hK hδ).symm

theorem hasSuperExpTightness_iff_cthickening {H : HeavyingSequence} {K : Set R2}
    (hK : K.Nonempty) (β : ℝ) :
    HasSuperExpTightness H K β ↔
      ∀ δ > 0, Tendsto (fun n ↦ ((((H.dim n) ^ (1 - β))⁻¹ : ℝ) : EReal) *
        ENNReal.log (((H.corr n).rescaledMeasure : Measure R2) (Metric.cthickening δ K)ᶜ))
        atTop (𝓝 ⊥) := by
  refine forall₂_congr fun δ hδ ↦ ?_
  rw [setOf_lt_infDist_eq_compl_cthickening hK hδ.le]

private lemma eventually_measure_lt_infDist_le_of_superExpTightness
    {H : HeavyingSequence} {K : Set R2} {β : ℝ} (hβ : β < 1)
    (htight : HasSuperExpTightness H K β) {δ : ℝ} (hδ : 0 < δ) (M : ℝ) :
    ∀ᶠ n in atTop,
      ((H.corr n).rescaledMeasure : Measure R2) {η | δ < Metric.infDist η K} ≤
        ENNReal.ofReal (Real.exp ((H.dim n) ^ (1 - β) * M)) := by
  have hbot := htight δ hδ
  have hs : Tendsto (fun n ↦ (H.dim n) ^ (1 - β)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hβ)).comp H.dim_tendsto
  filter_upwards [(tendsto_order.mp hbot).2 (M : EReal) (EReal.bot_lt_coe M),
    hs.eventually_gt_atTop 0] with n hn hs_pos
  set p := ((H.corr n).rescaledMeasure : Measure R2) {η | δ < Metric.infDist η K}
  by_cases hp0 : p = 0
  · simp [hp0]
  have hp_top : p ≠ ∞ := measure_ne_top _ _
  rw [ENNReal.log_pos_real hp0 hp_top, ← EReal.coe_mul, EReal.coe_lt_coe_iff,
    inv_mul_lt_iff₀ hs_pos] at hn
  have htoReal : p.toReal ≤ Real.exp ((H.dim n) ^ (1 - β) * M) :=
    ((Real.log_lt_iff_lt_exp (ENNReal.toReal_pos hp0 hp_top)).mp hn).le
  simpa only [ENNReal.ofReal_toReal hp_top] using ENNReal.ofReal_le_ofReal htoReal

theorem continuous_coherentStateRateFn {ν : ProbabilityMeasure R2}
    (hν : IsClassicalMeasure ν) : Continuous (coherentStateRateFn ν) := by
  have heq : coherentStateRateFn ν = fun x : R2 ↦
      ProbabilityTheory.supportFunction (ν : Measure R2).support ((Real.sqrt 2)⁻¹ • x) :=
    funext (hν.coherentStateRateFn_eq_supportFunction)
  rw [heq]
  exact (ProbabilityTheory.continuous_supportFunction_of_isCompact hν.isCompact_support).comp
    (continuous_const_smul (Real.sqrt 2)⁻¹)

private lemma abs_coherentStateRateFn_sub_le_norm {ν : ProbabilityMeasure R2}
    (hν : IsClassicalMeasure ν) (x y : R2) :
    |coherentStateRateFn ν x - coherentStateRateFn ν y| ≤ Real.sqrt 2 * ‖x - y‖ := by
  have hK_cpt : IsCompact (ν : Measure R2).support := hν.isCompact_support
  have hKne : (ν : Measure R2).support.Nonempty :=
    Measure.nonempty_support (IsProbabilityMeasure.ne_zero (ν : Measure R2))
  have hnorm_le : ∀ η ∈ (ν : Measure R2).support, ‖η‖ ≤ 2 := fun η hη ↦ by
    have hsq := hν.support_subset_classicalSquare hη
    rw [mem_classicalSquare_iff] at hsq
    rw [r2_norm_eq]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have h0 : η 0 ^ 2 ≤ 2 := by nlinarith [hsq.1.1, hsq.1.2, Real.sqrt_nonneg 2]
    have h1 : η 1 ^ 2 ≤ 2 := by nlinarith [hsq.2.1, hsq.2.2, Real.sqrt_nonneg 2]
    exact (Real.sqrt_le_sqrt (by linarith : η 0 ^ 2 + η 1 ^ 2 ≤ 2 ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have hstep (u v : R2) :
      coherentStateRateFn ν u - coherentStateRateFn ν v ≤ Real.sqrt 2 * ‖u - v‖ := by
    rw [hν.coherentStateRateFn_eq_supportFunction u, hν.coherentStateRateFn_eq_supportFunction v]
    obtain ⟨η, hη, heq⟩ :=
      ProbabilityTheory.exists_mem_supportFunction_eq hKne hK_cpt ((Real.sqrt 2)⁻¹ • u)
    have hle := ProbabilityTheory.le_supportFunction hK_cpt.isBounded
      (θ := (Real.sqrt 2)⁻¹ • v) hη
    rw [← heq]
    have hdiff : ⟪(Real.sqrt 2)⁻¹ • u, η⟫_ℝ - ⟪(Real.sqrt 2)⁻¹ • v, η⟫_ℝ =
        (Real.sqrt 2)⁻¹ * ⟪u - v, η⟫_ℝ := by
      rw [← inner_sub_left, ← smul_sub, inner_smul_left]; simp
    have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    calc ⟪(Real.sqrt 2)⁻¹ • u, η⟫_ℝ -
          ProbabilityTheory.supportFunction (ν : Measure R2).support ((Real.sqrt 2)⁻¹ • v)
        ≤ ⟪(Real.sqrt 2)⁻¹ • u, η⟫_ℝ - ⟪(Real.sqrt 2)⁻¹ • v, η⟫_ℝ := sub_le_sub_left hle _
      _ = (Real.sqrt 2)⁻¹ * ⟪u - v, η⟫_ℝ := hdiff
      _ ≤ (Real.sqrt 2)⁻¹ * (‖u - v‖ * ‖η‖) := mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) (by positivity)
      _ ≤ (Real.sqrt 2)⁻¹ * (‖u - v‖ * 2) := by
          gcongr; exact hnorm_le η hη
      _ = Real.sqrt 2 * ‖u - v‖ := by
          have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
          field_simp [h2pos.ne']; rw [h2]; ring
  rw [abs_le]; constructor
  · have h := hstep y x; rw [norm_sub_rev] at h; linarith
  · exact hstep x y

private lemma tendsto_continuousMap_of_pointwise_of_lipschitz
    {f : ℕ → C(R2, ℝ)} {g : C(R2, ℝ)} (L : ℝ) (hL : 0 < L)
    (hf_lip : ∀ n x y, |f n x - f n y| ≤ L * ‖x - y‖)
    (hg_lip : ∀ x y, |g x - g y| ≤ L * ‖x - y‖)
    (hpt : ∀ x : R2, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto f atTop (𝓝 g) := by
  rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly]
  refine tendstoLocallyUniformly_iff_forall_isCompact.mpr fun K hK ↦ ?_
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact Filter.Eventually.of_forall fun _ _ hx ↦ False.elim (Set.notMem_empty _ hx)
  set r : ℝ := ε / (3 * L)
  have hr : 0 < r := div_pos hε (by positivity)
  obtain ⟨t, hcov⟩ := hK.elim_finite_subcover (fun y : R2 ↦ Metric.ball y r)
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩)
  have ht_ev : ∀ᶠ n in atTop, ∀ y ∈ t, |f n y - g y| < ε / 3 := by
    refine (Filter.eventually_all_finset t).mpr fun y _ ↦ ?_
    filter_upwards [(hpt y).eventually (Metric.ball_mem_nhds (g y)
      (show (0 : ℝ) < ε / 3 by positivity))] with n hn
    simpa [Metric.mem_ball, Real.dist_eq] using hn
  filter_upwards [ht_ev] with n hn x hx
  have hx_cov : x ∈ ⋃ y ∈ t, Metric.ball y r := hcov hx
  simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hx_cov
  obtain ⟨y, hy_t, hy_dist⟩ := hx_cov
  rw [dist_eq_norm] at hy_dist
  have h1 : |f n x - f n y| ≤ L * ‖x - y‖ := hf_lip n x y
  have h2 : |f n y - g y| < ε / 3 := hn y hy_t
  have h3 : |g y - g x| ≤ L * ‖x - y‖ := by rw [abs_sub_comm]; exact hg_lip x y
  have hLr : L * ‖x - y‖ < ε / 3 := by
    calc L * ‖x - y‖ < L * r := mul_lt_mul_of_pos_left hy_dist hL
      _ = ε / 3 := by dsimp [r]; field_simp [hL.ne']
  rw [Real.dist_eq, abs_sub_comm]
  calc |f n x - g x|
      = |(f n x - f n y) + (f n y - g y) + (g y - g x)| := by ring_nf
    _ ≤ |(f n x - f n y) + (f n y - g y)| + |g y - g x| := abs_add_le _ _
    _ ≤ (|f n x - f n y| + |f n y - g y|) + |g y - g x| := by gcongr; exact abs_add_le _ _
    _ < L * ‖x - y‖ + ε / 3 + L * ‖x - y‖ := by linarith
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-! ### 2. Forward direction: super-exponential tightness implies local matching -/

private lemma tendsto_alphaLocal_pointwise_of_superExpTightness
    {H : HeavyingSequence} {ν : ProbabilityMeasure R2}
    (htend_ν : Tendsto (fun n ↦ (H.corr n).rescaledMeasure) atTop (𝓝 ν))
    {β α : ℝ} (hβ : β ∈ Set.Ioo 0 1) (hα : α ∈ Set.Ico β 1)
    (htight : HasSuperExpTightness H (convexHull ℝ (ν : Measure R2).support) β) (x : R2) :
    Tendsto (fun n ↦ (H.corr n).alphaLocalFreeEnergy α x) atTop (𝓝 (coherentStateRateFn ν x)) := by
  have hν_cl : IsClassicalMeasure ν := isClassicalMeasure_of_tendsto strictMono_id htend_ν
  have hK_cpt : IsCompact (ν : Measure R2).support := hν_cl.isCompact_support
  have hK_ne : (ν : Measure R2).support.Nonempty :=
    Measure.nonempty_support (IsProbabilityMeasure.ne_zero (ν : Measure R2))
  set K : Set R2 := convexHull ℝ (ν : Measure R2).support
  have hK_ne' : K.Nonempty := hK_ne.convexHull
  have hK_bdd : Bornology.IsBounded K := hK_cpt.convexHull.isBounded
  set θ : R2 := (Real.sqrt 2)⁻¹ • x
  set h_lim : ℝ := coherentStateRateFn ν x
  have hh_eq : h_lim = ProbabilityTheory.supportFunction (ν : Measure R2).support θ :=
    hν_cl.coherentStateRateFn_eq_supportFunction x
  have hh_conv : h_lim = ProbabilityTheory.supportFunction K θ :=
    coherentStateRateFn_eq_supportFunction_convexHull ν x
  have hα_pos : 0 < α := lt_of_lt_of_le hβ.1 hα.1
  have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hs_tend : Tendsto (fun n ↦ (H.dim n) ^ (1 - α)) atTop atTop :=
    (tendsto_rpow_atTop h1mα_pos).comp H.dim_tendsto
  have h_approx := (H.coherentState_approx_isBigO hα_pos x).trans_tendsto
    ((tendsto_rpow_neg_atTop hα_pos).comp H.dim_tendsto)
  suffices hmgf : Tendsto (fun n ↦ ((H.dim n) ^ (1 - α))⁻¹ *
      Real.log ((H.corr n).mgfRescaled (((H.dim n) ^ (1 - α) / Real.sqrt 2) • x)))
      atTop (𝓝 h_lim) by
    have hadd := hmgf.add h_approx
    rw [add_zero] at hadd
    exact hadd.congr fun n ↦ by ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  -- Lower bound via Portmanteau on a neighborhood of the maximizing support point
  have hlow_ev : ∀ᶠ n in atTop,
      h_lim - ε < ((H.dim n) ^ (1 - α))⁻¹ *
        Real.log ((H.corr n).mgfRescaled (((H.dim n) ^ (1 - α) / Real.sqrt 2) • x)) := by
    obtain ⟨η₀, hη₀_supp, hη₀_eq⟩ :=
      ProbabilityTheory.exists_mem_supportFunction_eq hK_ne hK_cpt θ
    have hη₀_val : ⟪θ, η₀⟫_ℝ = h_lim := by rw [hη₀_eq, ← hh_eq]
    set r : ℝ := (ε / 2) / (‖θ‖ + 1)
    have hr_pos : 0 < r := div_pos (half_pos hε) (by linarith [norm_nonneg θ])
    set B : Set R2 := Metric.ball η₀ r
    have hB_pos : 0 < (ν : Measure R2) B :=
      (Measure.mem_support_iff_forall η₀).mp hη₀_supp B (Metric.ball_mem_nhds η₀ hr_pos)
    have hliminf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto htend_ν
      (Metric.isOpen_ball (x := η₀) (ε := r))
    have hB_half : (ν : Measure R2) B / 2 < (ν : Measure R2) B :=
      ENNReal.half_lt_self hB_pos.ne' (measure_ne_top _ _)
    have hB_ev : ∀ᶠ n in atTop,
        (ν : Measure R2) B / 2 ≤ ((H.corr n).rescaledMeasure : Measure R2) B :=
      (eventually_lt_of_lt_liminf (hB_half.trans_le hliminf)).mono fun _ hn ↦ hn.le
    set c₀ : ℝ := ((ν : Measure R2) B / 2).toReal
    have hc₀_pos : 0 < c₀ :=
      ENNReal.toReal_pos (ENNReal.div_pos_iff.mpr ⟨hB_pos.ne', by norm_num⟩).ne'
        (ENNReal.div_ne_top (measure_ne_top _ _) (by norm_num))
    have hα_atTop : Tendsto (fun n ↦ (H.dim n) ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα_pos).comp H.dim_tendsto
    have hc_lt_ev : ∀ᶠ n in atTop, ∀ i : Fin 2,
        (((H.dim n) ^ (1 - α) / Real.sqrt 2) • x) i < H.dim n * sMax := by
      filter_upwards [hα_atTop.eventually_gt_atTop (max |x 0| |x 1| / (Real.sqrt 2 * sMax))]
        with n hn i
      have hΔ_pos := H.dim_pos n
      have hΔα_pos : 0 < H.dim n ^ α := Real.rpow_pos_of_pos hΔ_pos α
      have hΔ1α_pos : 0 < H.dim n ^ (1 - α) := Real.rpow_pos_of_pos hΔ_pos (1 - α)
      have hpow : H.dim n ^ (1 - α) * H.dim n ^ α = H.dim n := by
        rw [← Real.rpow_add hΔ_pos, sub_add_cancel, Real.rpow_one]
      have hi_le : x i ≤ max |x 0| |x 1| := by
        fin_cases i
        · exact (le_abs_self _).trans (le_max_left _ _)
        · exact (le_abs_self _).trans (le_max_right _ _)
      have hmax_lt : max |x 0| |x 1| < Real.sqrt 2 * sMax * H.dim n ^ α :=
        (div_lt_iff₀ (mul_pos h2pos sMax_pos)).mp hn |>.trans_eq (by ring)
      simp only [PiLp.smul_apply, smul_eq_mul]
      calc H.dim n ^ (1 - α) / Real.sqrt 2 * x i
          ≤ H.dim n ^ (1 - α) / Real.sqrt 2 * max |x 0| |x 1| :=
            mul_le_mul_of_nonneg_left hi_le (div_nonneg hΔ1α_pos.le h2pos.le)
        _ < H.dim n ^ (1 - α) / Real.sqrt 2 * (Real.sqrt 2 * sMax * H.dim n ^ α) :=
            mul_lt_mul_of_pos_left hmax_lt (div_pos hΔ1α_pos h2pos)
        _ = H.dim n * sMax := by
            field_simp [h2pos.ne']; rw [mul_right_comm, hpow, mul_comm]
    have hlog_c₀ : Tendsto (fun n ↦ ((H.dim n) ^ (1 - α))⁻¹ * Real.log c₀) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hs_tend).mul_const (Real.log c₀)
    filter_upwards [hB_ev, hc_lt_ev, hs_tend.eventually_gt_atTop 0,
      hlog_c₀.eventually (Metric.ball_mem_nhds 0 (half_pos hε))] with n hBn hcn hsn hlogn
    set s := (H.dim n) ^ (1 - α)
    set μ := ((H.corr n).rescaledMeasure : Measure R2)
    have hint : Integrable (fun η : R2 ↦ Real.exp ⟪(s / Real.sqrt 2) • x, η⟫_ℝ) μ :=
      (H.corr n).integrable_exp_inner_rescaledMeasure (hcn 0) (hcn 1)
    have hB_le : c₀ ≤ μ.real B := by
      rw [measureReal_def]; exact ENNReal.toReal_mono (measure_ne_top μ B) hBn
    have hint_set : c₀ * Real.exp (s * (h_lim - ε / 2)) ≤
        ∫ η in B, Real.exp ⟪(s / Real.sqrt 2) • x, η⟫_ℝ ∂μ := by
      have hconst : (∫ _ in B, Real.exp (s * (h_lim - ε / 2)) ∂μ) =
          μ.real B * Real.exp (s * (h_lim - ε / 2)) := by simp [Measure.real]
      refine (mul_le_mul_of_nonneg_right hB_le (Real.exp_pos _).le).trans ?_
      rw [← hconst]
      refine setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn
        Metric.isOpen_ball.measurableSet fun η hη ↦ Real.exp_le_exp.mpr ?_
      rw [Metric.mem_ball, dist_eq_norm] at hη
      have hsm : ⟪(s / Real.sqrt 2) • x, η⟫_ℝ = s * ⟪θ, η⟫_ℝ := by
        dsimp [θ]; rw [inner_smul_left, inner_smul_left]; simp [div_eq_inv_mul]; ring
      rw [hsm]
      have hinner_diff : |⟪θ, η⟫_ℝ - h_lim| ≤ ε / 2 := by
        rw [← hη₀_val, ← inner_sub_right]
        calc |⟪θ, η - η₀⟫_ℝ| ≤ ‖θ‖ * ‖η - η₀‖ := abs_real_inner_le_norm θ (η - η₀)
          _ ≤ (‖θ‖ + 1) * r := mul_le_mul (by linarith [norm_nonneg θ]) hη.le
              (norm_nonneg _) (by positivity)
          _ = ε / 2 := by dsimp [r]; field_simp [(by positivity : ‖θ‖ + 1 ≠ 0)]
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hinner_diff).1]) hsn.le
    have h_all := hint_set.trans (setIntegral_le_integral hint
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le))
    have hlog_le := Real.log_le_log (mul_pos hc₀_pos (Real.exp_pos _)) h_all
    rw [Real.log_mul hc₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_le
    have hmul_inv := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hsn.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hsn.ne', one_mul] at hmul_inv
    rw [Real.dist_eq, sub_zero, abs_lt] at hlogn
    rw [CrossingCorrelator.mgfRescaled_def]
    linarith [hlogn.1]
  -- Upper bound via Cauchy–Schwarz and super-exponential tightness on Aᶜ
  have hup_ev : ∀ᶠ n in atTop,
      ((H.dim n) ^ (1 - α))⁻¹ *
        Real.log ((H.corr n).mgfRescaled (((H.dim n) ^ (1 - α) / Real.sqrt 2) • x)) <
        h_lim + ε := by
    set δ : ℝ := (ε / 2) / (‖θ‖ + 1)
    have hδ_pos : 0 < δ := div_pos (half_pos hε) (by linarith [norm_nonneg θ])
    set A : Set R2 := {η : R2 | Metric.infDist η K ≤ δ}
    have hA_closed : IsClosed A := isClosed_le (Metric.continuous_infDist_pt K) continuous_const
    have hA_meas : MeasurableSet A := hA_closed.measurableSet
    have hA_compl : Aᶜ = {η : R2 | δ < Metric.infDist η K} := by ext η; simp [A]
    set B₁ : ℝ := 2 * Real.sqrt 2 * (|θ 0| + |θ 1|)
    set B₂ : ℝ := 16 * (θ 0 ^ 2 + θ 1 ^ 2)
    set M : ℝ := -(B₁ + B₂ + 2 * |h_lim| + 1)
    have htight_M := eventually_measure_lt_infDist_le_of_superExpTightness hβ.2 htight hδ_pos M
    have h_quad_ev : ∀ᶠ n in atTop,
        2 * (H.dim n) ^ (1 - α) * |θ 0| ≤ H.dim n * sMax / 2 ∧
        2 * (H.dim n) ^ (1 - α) * |θ 1| ≤ H.dim n * sMax / 2 := by
      have hα_atTop : Tendsto (fun n ↦ (H.dim n) ^ α) atTop atTop :=
        (tendsto_rpow_atTop hα_pos).comp H.dim_tendsto
      filter_upwards [hα_atTop.eventually_ge_atTop (4 * max |θ 0| |θ 1| / sMax),
        H.dim_tendsto.eventually_gt_atTop 0] with n hn hΔ_pos
      have hpow : H.dim n ^ (1 - α) * H.dim n ^ α = H.dim n := by
        rw [← Real.rpow_add hΔ_pos, sub_add_cancel, Real.rpow_one]
      have hcoord (i : Fin 2) : 2 * H.dim n ^ (1 - α) * |θ i| ≤ H.dim n * sMax / 2 := by
        have hi : |θ i| ≤ max |θ 0| |θ 1| := by
          fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
        have h1 : 4 * |θ i| ≤ sMax * H.dim n ^ α := by
          have := (div_le_iff₀ sMax_pos).mp hn; nlinarith
        calc 2 * H.dim n ^ (1 - α) * |θ i|
            = H.dim n ^ (1 - α) * (4 * |θ i|) / 2 := by ring
          _ ≤ H.dim n ^ (1 - α) * (sMax * H.dim n ^ α) / 2 := by gcongr
          _ = (H.dim n ^ (1 - α) * H.dim n ^ α) * sMax / 2 := by ring
          _ = H.dim n * sMax / 2 := by rw [hpow]
      exact ⟨hcoord 0, hcoord 1⟩
    have h_2int_ev : ∀ᶠ n in atTop,
        Integrable (fun η : R2 ↦ Real.exp (2 * (H.dim n) ^ (1 - α) * ⟪θ, η⟫_ℝ))
          ((H.corr n).rescaledMeasure : Measure R2) := by
      have hα_atTop : Tendsto (fun n ↦ (H.dim n) ^ α) atTop atTop :=
        (tendsto_rpow_atTop hα_pos).comp H.dim_tendsto
      filter_upwards [hα_atTop.eventually_gt_atTop (2 * max |θ 0| |θ 1| / sMax),
        H.dim_tendsto.eventually_gt_atTop 0] with n hn hΔ_pos
      have hpow : H.dim n ^ (1 - α) * H.dim n ^ α = H.dim n := by
        rw [← Real.rpow_add hΔ_pos, sub_add_cancel, Real.rpow_one]
      have hΔ1α_pos : 0 < H.dim n ^ (1 - α) := Real.rpow_pos_of_pos hΔ_pos (1 - α)
      have hcoord (i : Fin 2) : ((2 * (H.dim n) ^ (1 - α)) • θ) i < H.dim n * sMax := by
        simp only [PiLp.smul_apply, smul_eq_mul]
        have hi : θ i ≤ max |θ 0| |θ 1| := by
          fin_cases i
          · exact (le_abs_self _).trans (le_max_left _ _)
          · exact (le_abs_self _).trans (le_max_right _ _)
        have h1 : 2 * max |θ 0| |θ 1| < sMax * H.dim n ^ α :=
          ((div_lt_iff₀ sMax_pos).mp hn).trans_eq (mul_comm _ _)
        calc 2 * (H.dim n) ^ (1 - α) * θ i
            ≤ 2 * (H.dim n) ^ (1 - α) * max |θ 0| |θ 1| :=
              mul_le_mul_of_nonneg_left hi (by positivity)
          _ = (H.dim n) ^ (1 - α) * (2 * max |θ 0| |θ 1|) := by ring
          _ < (H.dim n) ^ (1 - α) * (sMax * H.dim n ^ α) :=
              mul_lt_mul_of_pos_left h1 hΔ1α_pos
          _ = ((H.dim n) ^ (1 - α) * H.dim n ^ α) * sMax := by ring
          _ = H.dim n * sMax := by rw [hpow]
      have hint := (H.corr n).integrable_exp_inner_rescaledMeasure (hcoord 0) (hcoord 1)
      refine hint.congr (Filter.Eventually.of_forall fun η ↦ ?_)
      dsimp only; rw [inner_smul_left]; simp
    have hlog2_tend : Tendsto (fun n ↦ ((H.dim n) ^ (1 - α))⁻¹ * Real.log 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hs_tend).mul_const (Real.log 2)
    filter_upwards [htight_M, h_quad_ev, h_2int_ev, hs_tend.eventually_gt_atTop 0,
      H.dim_tendsto.eventually_ge_atTop 1,
      hlog2_tend.eventually (Metric.ball_mem_nhds 0 (half_pos hε))]
      with n htn hqn h2n hsn hΔ_ge1 hlog2n
    set Δ := H.dim n
    set s := Δ ^ (1 - α)
    set μ := ((H.corr n).rescaledMeasure : Measure R2)
    have hΔ_pos : 0 < Δ := by linarith
    have hint1 : Integrable (fun η : R2 ↦ Real.exp (s * ⟪θ, η⟫_ℝ)) μ := by
      refine (h2n.add (integrable_const 1)).mono'
        (by fun_prop : Continuous _).aestronglyMeasurable (Filter.Eventually.of_forall fun η ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      rcases le_total 0 (s * ⟪θ, η⟫_ℝ) with h | h
      · exact (Real.exp_le_exp.mpr (by linarith)).trans (le_add_of_nonneg_right zero_le_one)
      · exact (Real.exp_le_one_iff.mpr h).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    have hsplit : ∫ η : R2, Real.exp (s * ⟪θ, η⟫_ℝ) ∂μ =
        (∫ η in A, Real.exp (s * ⟪θ, η⟫_ℝ) ∂μ) + (∫ η in Aᶜ, Real.exp (s * ⟪θ, η⟫_ℝ) ∂μ) :=
      (integral_add_compl hA_meas hint1).symm
    have hA_bound : ∫ η in A, Real.exp (s * ⟪θ, η⟫_ℝ) ∂μ ≤
        Real.exp (s * (h_lim + ε / 2)) := by
      have h_on : ∀ η ∈ A, Real.exp (s * ⟪θ, η⟫_ℝ) ≤ Real.exp (s * (h_lim + ε / 2)) := by
        intro η hη
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hsn.le)
        have hinf : Metric.infDist η K ≤ δ := hη
        have hle_eps : ∀ ε' > 0, ⟪θ, η⟫_ℝ ≤ h_lim + ‖θ‖ * (δ + ε') := by
          intro ε' hε'
          obtain ⟨ζ, hζ_mem, hdist⟩ :=
            (Metric.infDist_lt_iff hK_ne').mp (show Metric.infDist η K < δ + ε' by linarith)
          rw [dist_eq_norm] at hdist
          have hζ_le : ⟪θ, ζ⟫_ℝ ≤ h_lim :=
            hh_conv ▸ ProbabilityTheory.le_supportFunction hK_bdd hζ_mem
          calc ⟪θ, η⟫_ℝ = ⟪θ, ζ⟫_ℝ + ⟪θ, η - ζ⟫_ℝ := by rw [inner_sub_right]; ring
            _ ≤ h_lim + ‖θ‖ * ‖η - ζ‖ := add_le_add hζ_le
                ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
            _ ≤ h_lim + ‖θ‖ * (δ + ε') := by gcongr
        have hle_δ : ⟪θ, η⟫_ℝ ≤ h_lim + ‖θ‖ * δ := by
          refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
          have h1 := hle_eps (ε' / (‖θ‖ + 1)) (div_pos hε' (by positivity))
          have hdiv : ‖θ‖ * (ε' / (‖θ‖ + 1)) ≤ ε' := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < ‖θ‖ + 1)]
            nlinarith [norm_nonneg θ]
          linarith
        have hθδ : ‖θ‖ * δ ≤ ε / 2 := by
          dsimp [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < ‖θ‖ + 1)]
          nlinarith [norm_nonneg θ]
        linarith
      have h_int := setIntegral_mono_on hint1.integrableOn (integrable_const _).integrableOn
        hA_meas h_on
      have hconst : (∫ _ in A, Real.exp (s * (h_lim + ε / 2)) ∂μ) =
          μ.real A * Real.exp (s * (h_lim + ε / 2)) := by simp [Measure.real]
      rw [hconst] at h_int
      have hμA : μ.real A ≤ 1 := by
        rw [measureReal_def]
        exact (ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (Set.subset_univ A)).trans
          measure_univ.le)).trans_eq ENNReal.toReal_one
      exact h_int.trans (mul_le_of_le_one_left (Real.exp_pos _).le hμA)
    have hAc_bound : ∫ η in Aᶜ, Real.exp (s * ⟪θ, η⟫_ℝ) ∂μ ≤
        Real.exp (s * (h_lim + ε / 2)) := by
      let f_cs : R2 → ℝ := fun η ↦ Real.exp (s * ⟪θ, η⟫_ℝ)
      let g_cs : R2 → ℝ := Aᶜ.indicator (fun _ ↦ (1 : ℝ))
      have hf_mem : MemLp f_cs 2 μ := by
        refine (memLp_two_iff_integrable_sq
          (by fun_prop : Continuous f_cs).aestronglyMeasurable).mpr ?_
        refine h2n.congr (Filter.Eventually.of_forall fun η ↦ ?_)
        dsimp [f_cs]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hg_mem : MemLp g_cs 2 μ :=
        (memLp_const (1 : ℝ)).indicator hA_meas.compl.nullMeasurableSet
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_mem hg_mem
      have hfg_eq : ∫ η : R2, f_cs η * g_cs η ∂μ = ∫ η in Aᶜ, Real.exp (s * ⟪θ, η⟫_ℝ) ∂μ := by
        rw [← integral_indicator hA_meas.compl]
        congr 1 with η; dsimp [f_cs, g_cs]; simp [Set.indicator_apply]
      have hg_sq : ∫ η : R2, g_cs η ^ 2 ∂μ = μ.real Aᶜ := by
        have hg_eq : (fun η : R2 ↦ g_cs η ^ 2) = Aᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
          ext η; dsimp [g_cs]; by_cases hη : η ∈ Aᶜ <;> simp [hη]
        rw [hg_eq, integral_indicator hA_meas.compl, setIntegral_const, smul_eq_mul, mul_one]
      have hf_sq : ∫ η : R2, f_cs η ^ 2 ∂μ ≤
          Real.exp (B₁ * s + B₂ * s ^ 2 / Δ) := by
        set c₀ : ℝ := 2 * s * |θ 0|
        set c₁ : ℝ := 2 * s * |θ 1|
        have hce : c₀ ∈ Set.Icc 0 (Δ * sMax / 2) := ⟨by positivity, hqn.1⟩
        have hce1 : c₁ ∈ Set.Icc 0 (Δ * sMax / 2) := ⟨by positivity, hqn.2⟩
        have hint_c : Integrable (fun η : R2 ↦ Real.exp ⟪vec2 c₀ c₁, η⟫_ℝ) μ :=
          (H.corr n).integrable_exp_inner_rescaledMeasure
            (by rw [vec2_zero]; exact lt_of_le_of_lt hqn.1 (half_lt_self (mul_pos hΔ_pos sMax_pos)))
            (by rw [vec2_one]; exact lt_of_le_of_lt hqn.2 (half_lt_self (mul_pos hΔ_pos sMax_pos)))
        have h_int2 : Integrable (fun η : R2 ↦ f_cs η ^ 2) μ :=
          (memLp_two_iff_integrable_sq
            (by fun_prop : Continuous f_cs).aestronglyMeasurable).mp hf_mem
        have hmono : ∫ η : R2, f_cs η ^ 2 ∂μ ≤ (H.corr n).mgfRescaled (vec2 c₀ c₁) := by
          rw [CrossingCorrelator.mgfRescaled_def]
          refine integral_mono_ae h_int2 hint_c ?_
          filter_upwards [mem_ae_iff.mpr (H.corr n).rescaledMeasure_support_nonneg] with η hη
          rw [mem_nonnegQuadrant_iff] at hη
          dsimp [f_cs]; rw [← Real.exp_nat_mul]; push_cast
          apply Real.exp_le_exp.mpr
          rw [r2_inner_eq, r2_inner_eq, vec2_zero, vec2_one]
          have h0 : θ 0 * η 0 ≤ |θ 0| * η 0 := mul_le_mul_of_nonneg_right (le_abs_self _) hη.1
          have h1 : θ 1 * η 1 ≤ |θ 1| * η 1 := mul_le_mul_of_nonneg_right (le_abs_self _) hη.2
          nlinarith [hsn.le]
        have hquad := (H.corr n).mgfRescaled_le_exp_quadratic hce hce1
        have hpoly : Real.sqrt 2 * (c₀ + c₁) + 4 * (c₀ ^ 2 + c₁ ^ 2) / Δ =
            B₁ * s + B₂ * s ^ 2 / Δ := by
          dsimp [B₁, B₂, c₀, c₁]; simp only [mul_pow, sq_abs]; ring
        exact hmono.trans (hquad.trans_eq (by rw [hpoly]))
      have hμAc : μ.real Aᶜ ≤ Real.exp (Δ ^ (1 - β) * M) := by
        rw [measureReal_def, hA_compl]
        calc (μ {η : R2 | δ < Metric.infDist η K}).toReal
            ≤ (ENNReal.ofReal (Real.exp (Δ ^ (1 - β) * M))).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top htn
          _ = Real.exp (Δ ^ (1 - β) * M) := ENNReal.toReal_ofReal (Real.exp_pos _).le
      have hexp_le : B₁ * s + B₂ * s ^ 2 / Δ + Δ ^ (1 - β) * M ≤
          2 * s * (h_lim + ε / 2) := by
        have hs_le_β : s ≤ Δ ^ (1 - β) :=
          Real.rpow_le_rpow_of_exponent_le hΔ_ge1 (by linarith [hα.1])
        have hs_le_Δ : s ≤ Δ := by
          simpa using Real.rpow_le_rpow_of_exponent_le hΔ_ge1 (by linarith [hα_pos] : 1 - α ≤ 1)
        have hs2_le : s ^ 2 / Δ ≤ s := by
          rw [div_le_iff₀ hΔ_pos, sq]
          exact mul_le_mul_of_nonneg_left hs_le_Δ hsn.le
        have hB1 : B₁ * s ≤ B₁ * Δ ^ (1 - β) := mul_le_mul_of_nonneg_left hs_le_β (by positivity)
        have hB2 : B₂ * s ^ 2 / Δ ≤ B₂ * Δ ^ (1 - β) := by
          calc B₂ * s ^ 2 / Δ = B₂ * (s ^ 2 / Δ) := by ring
            _ ≤ B₂ * s := mul_le_mul_of_nonneg_left hs2_le (by positivity)
            _ ≤ B₂ * Δ ^ (1 - β) := mul_le_mul_of_nonneg_left hs_le_β (by positivity)
        have hsum_le : B₁ * s + B₂ * s ^ 2 / Δ + Δ ^ (1 - β) * M ≤
            -(2 * |h_lim| + 1) * Δ ^ (1 - β) := by
          dsimp [M]; linarith
        have hneg_le : -(2 * |h_lim| + 1) * Δ ^ (1 - β) ≤ -(2 * |h_lim|) * s := by
          have h1 : (2 * |h_lim|) * s ≤ (2 * |h_lim| + 1) * Δ ^ (1 - β) :=
            mul_le_mul (by linarith) hs_le_β hsn.le (by positivity)
          linarith
        have hlim_le : -(2 * |h_lim|) * s ≤ 2 * s * (h_lim + ε / 2) := by
          have h1 : -|h_lim| ≤ h_lim := neg_abs_le h_lim
          nlinarith [hsn.le, hε]
        linarith
      have hsq_bound : (∫ η in Aᶜ, Real.exp (s * ⟪θ, η⟫_ℝ) ∂μ) ^ 2 ≤
          (Real.exp (s * (h_lim + ε / 2))) ^ 2 := by
        calc (∫ η in Aᶜ, Real.exp (s * ⟪θ, η⟫_ℝ) ∂μ) ^ 2
            = (∫ η : R2, f_cs η * g_cs η ∂μ) ^ 2 := by rw [hfg_eq]
          _ ≤ (∫ η : R2, f_cs η ^ 2 ∂μ) * (∫ η : R2, g_cs η ^ 2 ∂μ) := hcs
          _ = (∫ η : R2, f_cs η ^ 2 ∂μ) * μ.real Aᶜ := by rw [hg_sq]
          _ ≤ Real.exp (B₁ * s + B₂ * s ^ 2 / Δ) * Real.exp (Δ ^ (1 - β) * M) :=
              mul_le_mul hf_sq hμAc measureReal_nonneg (Real.exp_pos _).le
          _ = Real.exp (B₁ * s + B₂ * s ^ 2 / Δ + Δ ^ (1 - β) * M) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (2 * s * (h_lim + ε / 2)) := Real.exp_le_exp.mpr hexp_le
          _ = (Real.exp (s * (h_lim + ε / 2))) ^ 2 := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      exact le_of_sq_le_sq hsq_bound (Real.exp_pos _).le
    have hmgf_eq : (H.corr n).mgfRescaled ((s / Real.sqrt 2) • x) =
        ∫ η : R2, Real.exp (s * ⟪θ, η⟫_ℝ) ∂μ := by
      rw [CrossingCorrelator.mgfRescaled_def]
      congr 1 with η; dsimp [θ]; rw [inner_smul_left, inner_smul_left]; simp [div_eq_inv_mul]; ring
    have hmgf_pos : 0 < (H.corr n).mgfRescaled ((s / Real.sqrt 2) • x) := by
      rw [hmgf_eq]; exact integral_exp_pos hint1
    have hmgf_le : (H.corr n).mgfRescaled ((s / Real.sqrt 2) • x) ≤
        2 * Real.exp (s * (h_lim + ε / 2)) := by
      rw [hmgf_eq, hsplit]; linarith
    have hlog_le := Real.log_le_log hmgf_pos hmgf_le
    rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at hlog_le
    have hmul_inv := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hsn.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hsn.ne', one_mul] at hmul_inv
    rw [Real.dist_eq, sub_zero, abs_lt] at hlog2n
    linarith [hlog2n.2]
  filter_upwards [hlow_ev, hup_ev] with n hn_low hn_up
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Forward direction of Theorem 3.16 (`\label{matchinglocalratefunctions}`)**: if $0 < \beta <
1$, $\nu_n \Rightarrow \nu$, and super-exponential tightness `$(\star)$` holds at speed
$\Delta_n^{1-\beta}$ outside $\mathrm{conv}(\mathrm{supp}\,\nu)$, then for every
$\alpha \in [\beta, 1)$, $\lambda_n(\alpha; \cdot) \to \tilde{\lambda}_\nu$ in
$C(\mathbb{R}^2, \mathbb{R})$. -/
theorem tendsto_alphaLocal_eq_coherentStateRateFn_of_superExpTightness
    {H : HeavyingSequence} {ν : ProbabilityMeasure R2}
    (htend_ν : Tendsto (fun n ↦ (H.corr n).rescaledMeasure) atTop (𝓝 ν))
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (htight : HasSuperExpTightness H (convexHull ℝ (ν : Measure R2).support) β)
    {α : ℝ} (hα : α ∈ Set.Ico β 1) :
    Tendsto ((alphaLocalFreeEnergyReg α H.dim).regulatedSeq H.corr) atTop
      (𝓝 ⟨coherentStateRateFn ν,
        continuous_coherentStateRateFn (isClassicalMeasure_of_tendsto strictMono_id htend_ν)⟩) := by
  have hν_cl : IsClassicalMeasure ν := isClassicalMeasure_of_tendsto strictMono_id htend_ν
  refine tendsto_continuousMap_of_pointwise_of_lipschitz (Real.sqrt 2)
    (Real.sqrt_pos.mpr two_pos) ?_ (abs_coherentStateRateFn_sub_le_norm hν_cl) ?_
  · intro n x y
    rw [Regularization.regulatedSeq_apply, alphaLocalFreeEnergyReg_map, ContinuousMap.coe_mk]
    exact (H.corr n).abs_alphaLocalFreeEnergy_sub_le_norm α x y
  · intro x
    rw [ContinuousMap.coe_mk]
    simpa only [Regularization.regulatedSeq_apply, alphaLocalFreeEnergyReg_map,
      ContinuousMap.coe_mk] using
      tendsto_alphaLocal_pointwise_of_superExpTightness htend_ν hβ hα htight x

/-! ### 3. Reverse direction and Theorem 3.16 equivalence -/

/-- **Reverse direction of Theorem 3.16 (`\label{matchinglocalratefunctions}`)**: if
$0 < \beta < 1$, $\nu_n \Rightarrow \nu$, and $\lambda_n(\beta; \tilde{\boldsymbol{x}}) \to
\tilde{\lambda}_\nu(\tilde{\boldsymbol{x}})$ pointwise on $\mathbb{R}^2$, then super-exponential
tightness `$(\star)$` holds at speed $\Delta_n^{1 - \beta}$ outside
$\mathrm{conv}(\mathrm{supp}\,\nu)$. -/
theorem superExpTightness_of_tendsto_alphaLocal_eq_coherentStateRateFn
    {H : HeavyingSequence} {ν : ProbabilityMeasure R2}
    (htend_ν : Tendsto (fun n ↦ (H.corr n).rescaledMeasure) atTop (𝓝 ν))
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (hmatch : ∀ x : R2, Tendsto (fun n ↦ (H.corr n).alphaLocalFreeEnergy β x) atTop
      (𝓝 (coherentStateRateFn ν x))) :
    HasSuperExpTightness H (convexHull ℝ (ν : Measure R2).support) β := by
  have hν_cl : IsClassicalMeasure ν := isClassicalMeasure_of_tendsto strictMono_id htend_ν
  have hK_cpt_supp : IsCompact (ν : Measure R2).support := hν_cl.isCompact_support
  have hK_ne_supp : (ν : Measure R2).support.Nonempty :=
    Measure.nonempty_support (IsProbabilityMeasure.ne_zero (ν : Measure R2))
  set K : Set R2 := convexHull ℝ (ν : Measure R2).support
  have hKne : K.Nonempty := hK_ne_supp.convexHull
  have hKcpt : IsCompact K := hK_cpt_supp.convexHull
  have hKconv : Convex ℝ K := convex_convexHull ℝ _
  have hs : Tendsto (fun n ↦ (H.dim n) ^ (1 - β)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hβ.2)).comp H.dim_tendsto
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hint : ∀ θ : R2, ∀ᶠ n in atTop,
      Integrable (fun η : R2 ↦ Real.exp ((H.dim n) ^ (1 - β) * ⟪θ, η⟫_ℝ))
        ((H.corr n).rescaledMeasure : Measure R2) := by
    intro θ
    have hβ_atTop : Tendsto (fun n ↦ (H.dim n) ^ β) atTop atTop :=
      (tendsto_rpow_atTop hβ.1).comp H.dim_tendsto
    filter_upwards [hβ_atTop.eventually_gt_atTop (max |θ 0| |θ 1| / sMax),
      H.dim_tendsto.eventually_gt_atTop 0] with n hn hΔ_pos
    have hpow : H.dim n ^ (1 - β) * H.dim n ^ β = H.dim n := by
      rw [← Real.rpow_add hΔ_pos, sub_add_cancel, Real.rpow_one]
    have hΔ1β_pos : 0 < H.dim n ^ (1 - β) := Real.rpow_pos_of_pos hΔ_pos (1 - β)
    have hcoord (i : Fin 2) : ((H.dim n) ^ (1 - β) • θ) i < H.dim n * sMax := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      have hi : θ i ≤ max |θ 0| |θ 1| := by
        fin_cases i
        · exact (le_abs_self _).trans (le_max_left _ _)
        · exact (le_abs_self _).trans (le_max_right _ _)
      have h1 : max |θ 0| |θ 1| < sMax * H.dim n ^ β :=
        (div_lt_iff₀ sMax_pos).mp hn |>.trans_eq (mul_comm _ _)
      calc (H.dim n) ^ (1 - β) * θ i
          ≤ (H.dim n) ^ (1 - β) * max |θ 0| |θ 1| :=
            mul_le_mul_of_nonneg_left hi hΔ1β_pos.le
        _ < (H.dim n) ^ (1 - β) * (sMax * H.dim n ^ β) := mul_lt_mul_of_pos_left h1 hΔ1β_pos
        _ = ((H.dim n) ^ (1 - β) * H.dim n ^ β) * sMax := by ring
        _ = H.dim n * sMax := by rw [hpow]
    refine ((H.corr n).integrable_exp_inner_rescaledMeasure (hcoord 0) (hcoord 1)).congr
      (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only; rw [inner_smul_left]; simp
  have hΛ : ∀ θ : R2, Tendsto (fun n ↦ ((H.dim n) ^ (1 - β))⁻¹ *
      Real.log (∫ η : R2, Real.exp ((H.dim n) ^ (1 - β) * ⟪θ, η⟫_ℝ)
        ∂((H.corr n).rescaledMeasure : Measure R2)))
      atTop (𝓝 (ProbabilityTheory.supportFunction K θ)) := by
    intro θ
    set x : R2 := Real.sqrt 2 • θ
    have hx_eq : coherentStateRateFn ν x = ProbabilityTheory.supportFunction K θ := by
      rw [coherentStateRateFn_eq_supportFunction_convexHull]
      congr 1; dsimp [x]; rw [smul_smul, inv_mul_cancel₀ h2pos.ne', one_smul]
    have h_approx := (H.coherentState_approx_isBigO hβ.1 x).trans_tendsto
      ((tendsto_rpow_neg_atTop hβ.1).comp H.dim_tendsto)
    have hsub := (hmatch x).sub h_approx
    rw [sub_zero, hx_eq] at hsub
    refine hsub.congr fun n ↦ ?_
    have hsm : ((H.dim n) ^ (1 - β) / Real.sqrt 2) • x = (H.dim n) ^ (1 - β) • θ := by
      dsimp [x]; rw [smul_smul, div_mul_cancel₀ _ h2pos.ne']
    rw [show (H.corr n).alphaLocalFreeEnergy β x - ((H.corr n).alphaLocalFreeEnergy β x -
        ((H.dim n) ^ (1 - β))⁻¹ *
          Real.log ((H.corr n).mgfRescaled (((H.dim n) ^ (1 - β) / Real.sqrt 2) • x))) =
        ((H.dim n) ^ (1 - β))⁻¹ *
          Real.log ((H.corr n).mgfRescaled (((H.dim n) ^ (1 - β) / Real.sqrt 2) • x)) by ring,
      hsm, CrossingCorrelator.mgfRescaled_def]
    congr 3 with η; rw [inner_smul_left]; simp
  intro δ hδ
  exact ProbabilityTheory.tendsto_inv_mul_log_measure_lt_infDist_atBot hs hKne hKcpt hKconv
    hint hΛ hδ

/-- **Theorem 3.16 (`\label{matchinglocalratefunctions}`, sharply repaired to
$0 < \beta \le \alpha < 1$)**: under weak convergence $\nu_n \Rightarrow \nu$, local matching of
$\lambda_n(\alpha; \cdot)$ with $\tilde{\lambda}_\nu$ in $C(\mathbb{R}^2, \mathbb{R})$ for all
$\alpha \in [\beta, 1)$ is equivalent to super-exponential tightness `$(\star)$` at speed
$\Delta_n^{1 - \beta}$ outside $\mathrm{conv}(\mathrm{supp}\,\nu)$. -/
theorem matching_local_rate_functions {H : HeavyingSequence} {ν : ProbabilityMeasure R2}
    (htend_ν : Tendsto (fun n ↦ (H.corr n).rescaledMeasure) atTop (𝓝 ν))
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    (∀ α ∈ Set.Ico β 1,
      Tendsto ((alphaLocalFreeEnergyReg α H.dim).regulatedSeq H.corr) atTop
        (𝓝 ⟨coherentStateRateFn ν,
          continuous_coherentStateRateFn (isClassicalMeasure_of_tendsto strictMono_id htend_ν)⟩))
      ↔ HasSuperExpTightness H (convexHull ℝ (ν : Measure R2).support) β := by
  refine ⟨fun hmatch ↦ ?_, fun htight α hα ↦ ?_⟩
  · refine superExpTightness_of_tendsto_alphaLocal_eq_coherentStateRateFn htend_ν hβ fun x ↦ ?_
    have hm := (hmatch β ⟨le_rfl, hβ.2⟩).eval_const x
    simpa only [Regularization.regulatedSeq_apply, alphaLocalFreeEnergyReg_map,
      ContinuousMap.coe_mk] using hm
  · exact tendsto_alphaLocal_eq_coherentStateRateFn_of_superExpTightness htend_ν hβ htight hα

/-! ### 4. Erratum #2 counterexample at $\alpha = 1$ on `nuPlusCorrelator` -/

/-- Exact evaluation of `nuPlusCorrelator hΔ` in logarithmic coordinates $\boldsymbol{x}$. -/
theorem nuPlusCorrelator_evalX {Δ : ℝ} (hΔ : 0 < Δ) (x : R2) :
    (nuPlusCorrelator hΔ).evalX x = (1 + Real.exp (Δ * (x 0 + x 1))) / 2 := by
  rw [CrossingCorrelator.evalX_def, CrossingCorrelator.evalRho_def, nuPlusCorrelator_baseMeasure,
    ← isClassicalMeasure_nuPlus.coherentStateCorrelatorRho_eq_integral_opeMeasure hΔ.le
      (rhoOfX_mem_Ioo _) (rhoOfX_mem_Ioo _),
    ← coherentStateCorrelatorX_eq_rho, coherentStateCorrelatorX_def, nuPlus_toMeasure]
  have hm : Measurable (fun η : R2 ↦ Real.exp (Δ * ⟪x, η⟫_ℝ / Real.sqrt 2)) :=
    (by fun_prop : Continuous _).measurable
  have hint0 : Integrable (fun η : R2 ↦ Real.exp (Δ * ⟪x, η⟫_ℝ / Real.sqrt 2))
      ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (vec2 0 0)) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hint1 : Integrable (fun η : R2 ↦ Real.exp (Δ * ⟪x, η⟫_ℝ / Real.sqrt 2))
      ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (vec2 (Real.sqrt 2) (Real.sqrt 2))) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [integral_add_measure hint0 hint1, integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hm.stronglyMeasurable, integral_dirac' _ _ hm.stronglyMeasurable,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, smul_eq_mul]
  simp only [vec2_zero, vec2_one, r2_inner_eq, mul_zero, add_zero, zero_div, Real.exp_zero]
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [show Δ * (x 0 * Real.sqrt 2 + x 1 * Real.sqrt 2) / Real.sqrt 2 = Δ * (x 0 + x 1) by
    field_simp [h2ne]]
  ring

theorem nuPlusCorrelator_alphaLocalFreeEnergy_one {Δ : ℝ} (hΔ : 0 < Δ) (x : R2) :
    (nuPlusCorrelator hΔ).alphaLocalFreeEnergy 1 x =
      Real.log ((1 + Real.exp (x 0 + x 1)) / 2) := by
  rw [CrossingCorrelator.alphaLocalFreeEnergy_def, sub_self, Real.rpow_zero, inv_one, one_mul,
    Real.rpow_one, nuPlusCorrelator_evalX hΔ]
  simp only [PiLp.smul_apply, smul_eq_mul]
  congr 3
  field_simp [hΔ.ne']

private lemma ascPochhammer_eval_zero (k : ℕ) :
    (ascPochhammer ℝ k).eval 0 = if k = 0 then 1 else 0 := by
  induction k with
  | zero => simp [ascPochhammer_zero]
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp [ascPochhammer_one]
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [ascPochhammer_succ_eval, ih]; simp [hk]

private lemma coherentSelfDualWeight_zero_left (k : ℕ) :
    coherentSelfDualWeight 0 k = if k = 0 then 1 else 0 := by
  rw [coherentSelfDualWeight_apply, coherentRadialCoeff_apply, mul_zero, ascPochhammer_eval_zero,
    zero_add]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp [hk]

private lemma hasSum_coherentRadialCoeff_complex (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ ↦ (coherentRadialCoeff (k : ℝ) j : ℂ) * z ^ (k + j))
      (chiOfRhoComplex z ^ k) := by
  set p : ℂ := ((2 * (k : ℝ) : ℝ) : ℂ)
  set f : ℂ → ℂ := fun w ↦ (1 - w) ^ (-p)
  have hmem : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 - w ∈ Complex.slitPlane := fun w hw ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (by
      have h1 : ‖w‖ < 1 := by simpa using hw
      have h2 : w.re ≤ ‖w‖ := (le_abs_self w.re).trans (Complex.abs_re_le_norm w)
      simp only [Complex.sub_re, Complex.one_re]; linarith))
  have hdiff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := fun w hw ↦
    (((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id' w)).cpow_const
      (hmem w hw)).differentiableAt.differentiableWithinAt
  have hderiv : ∀ (j : ℕ) {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 →
      iteratedDeriv j f w = (ascPochhammer ℂ j).eval p * (1 - w) ^ (-(p + (j : ℂ))) := by
    intro j; induction j with
    | zero => intro w _; simp [f, ascPochhammer_zero]
    | succ j ih =>
      intro w hw; rw [iteratedDeriv_succ]
      have hev : iteratedDeriv j f =ᶠ[𝓝 w] fun u ↦
          (ascPochhammer ℂ j).eval p * (1 - u) ^ (-(p + (j : ℂ))) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with u hu; exact ih hu
      have hd_sub : HasDerivAt (fun u : ℂ ↦ 1 - u) (-1 : ℂ) w :=
        ((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id' w)).congr_deriv (by ring)
      have hd_pow := (hd_sub.cpow_const (hmem w hw) (c := -(p + (j : ℂ)))).const_mul
        ((ascPochhammer ℂ j).eval p)
      rw [hev.deriv_eq, hd_pow.deriv, ascPochhammer_succ_eval, Nat.cast_succ,
        show -(p + (j : ℂ)) - 1 = -(p + ((j : ℂ) + 1)) by ring]
      ring
  have hpoch (x : ℝ) (j : ℕ) :
      (ascPochhammer ℂ j).eval (x : ℂ) = (((ascPochhammer ℝ j).eval x : ℝ) : ℂ) := by
    induction j with
    | zero => simp [ascPochhammer_zero]
    | succ j ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; rfl
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have htay := Complex.hasSum_taylorSeries_on_ball hdiff hz_ball
  have hterm : ∀ j : ℕ, ((j.factorial : ℂ)⁻¹ • (z - 0) ^ j • iteratedDeriv j f 0) =
      (((ascPochhammer ℝ j).eval (2 * (k : ℝ)) / (j.factorial : ℝ) : ℝ) : ℂ) * z ^ j := by
    intro j
    rw [hderiv j (Metric.mem_ball_self one_pos), sub_zero, sub_zero, Complex.one_cpow, mul_one,
      hpoch, smul_eq_mul, smul_eq_mul]
    push_cast; ring
  have hsum1 : HasSum (fun j : ℕ ↦
      (((ascPochhammer ℝ j).eval (2 * (k : ℝ)) / (j.factorial : ℝ) : ℝ) : ℂ) * z ^ j)
      ((1 - z) ^ (-p)) := htay.congr_fun fun j ↦ (hterm j).symm
  have hpow : (1 - z) ^ (-p) = ((1 - z) ^ (2 * k))⁻¹ := by
    dsimp [p]; rw [Complex.cpow_neg, show ((2 * (k : ℝ) : ℝ) : ℂ) = ((2 * k : ℕ) : ℂ) by
      push_cast; rfl, Complex.cpow_natCast]
  have hmul := hsum1.mul_left ((4 : ℂ) ^ k * z ^ k)
  rw [hpow] at hmul
  have hchi : (4 : ℂ) ^ k * z ^ k * ((1 - z) ^ (2 * k))⁻¹ = chiOfRhoComplex z ^ k := by
    rw [chiOfRhoComplex_apply, div_pow, mul_pow, pow_mul, div_eq_mul_inv]
  rw [hchi] at hmul
  refine hmul.congr_fun fun j ↦ ?_
  rw [coherentRadialCoeff_apply, Real.rpow_natCast]; push_cast; rw [pow_add]; ring

private lemma nuPlusCorrelator_opeMeasure_term (N : ℕ) (t : R2) (p : ℕ × ℕ) :
    (∫ h : R2, Complex.exp (Complex.I * (2 * Real.pi * ⟪t, h⟫_ℝ / (N : ℝ)))
      ∂(((nuPlus : Measure R2).withDensity fun η ↦
        ENNReal.ofReal (coherentSelfDualWeight (coherentExpCoord (N : ℝ) (η 0)) p.1 *
          coherentSelfDualWeight (coherentExpCoord (N : ℝ) (η 1)) p.2)).map
        (fun η ↦ vec2 (coherentExpCoord (N : ℝ) (η 0) + p.1)
          (coherentExpCoord (N : ℝ) (η 1) + p.2)))) =
    ((2 : ℝ)⁻¹ : ℂ) * ((if p = (0, 0) then (1 : ℂ) else 0) +
      (((coherentRadialCoeff (N : ℝ) p.1 : ℂ) *
          ((rhoStar : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * t 0 / (N : ℝ)))) ^ (N + p.1)) *
       ((coherentRadialCoeff (N : ℝ) p.2 : ℂ) *
          ((rhoStar : ℂ) *
            Complex.exp (Complex.I * (2 * Real.pi * t 1 / (N : ℝ)))) ^ (N + p.2)))) := by
  set f : R2 → ℂ := fun h ↦ Complex.exp (Complex.I * (2 * Real.pi * ⟪t, h⟫_ℝ / (N : ℝ)))
  set z₀ : ℂ := (rhoStar : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * t 0 / (N : ℝ)))
  set z₁ : ℂ := (rhoStar : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * t 1 / (N : ℝ)))
  set w : R2 → ℝ≥0∞ := fun η ↦ ENNReal.ofReal
    (coherentSelfDualWeight (coherentExpCoord (N : ℝ) (η 0)) p.1 *
      coherentSelfDualWeight (coherentExpCoord (N : ℝ) (η 1)) p.2)
  set sh : R2 → R2 := fun η ↦ vec2 (coherentExpCoord (N : ℝ) (η 0) + p.1)
    (coherentExpCoord (N : ℝ) (η 1) + p.2)
  have hcont_exp (i : Fin 2) : Continuous (fun η : R2 ↦ coherentExpCoord (N : ℝ) (η i)) := by
    simp_rw [coherentExpCoord_apply]; fun_prop
  have hcont_sh : Continuous sh :=
    Continuous.vec2_mk ((hcont_exp 0).add continuous_const) ((hcont_exp 1).add continuous_const)
  have hcont_w : Continuous (fun η : R2 ↦
      coherentSelfDualWeight (coherentExpCoord (N : ℝ) (η 0)) p.1 *
        coherentSelfDualWeight (coherentExpCoord (N : ℝ) (η 1)) p.2) := by
    have hsw (k : ℕ) {g : R2 → ℝ} (hg : Continuous g) :
        Continuous (fun η : R2 ↦ coherentSelfDualWeight (g η) k) := by
      simp_rw [coherentSelfDualWeight_apply, coherentRadialCoeff_apply]
      have hp : Continuous (fun η : R2 ↦ (ascPochhammer ℝ k).eval (2 * g η)) := by
        induction k with
        | zero => simp only [ascPochhammer_zero, Polynomial.eval_one]; exact continuous_const
        | succ k ih =>
            simp_rw [ascPochhammer_succ_eval]; exact ih.mul ((hg.const_mul 2).add continuous_const)
      exact (((continuous_const.rpow hg fun _ ↦ Or.inl (by norm_num)).mul hp).div_const _).mul
        (continuous_const.rpow (hg.add continuous_const) fun _ ↦ Or.inl rhoStar_ne_zero)
    exact (hsw p.1 (hcont_exp 0)).mul (hsw p.2 (hcont_exp 1))
  have hw_meas : Measurable w := hcont_w.measurable.ennreal_ofReal
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hw_lt_top : ∀ η : R2, w η < ⊤ := fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_map hcont_sh.measurable.aemeasurable hf_cont.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw_meas (Filter.Eventually.of_forall hw_lt_top),
    nuPlus_toMeasure]
  have hint_part (q : R2) : Integrable (fun η : R2 ↦ (w η).toReal • f (sh η))
      ((2 : ℝ≥0∞)⁻¹ • Measure.dirac q) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
  have hsm : StronglyMeasurable (fun η : R2 ↦ (w η).toReal • f (sh η)) :=
    hw_meas.ennreal_toReal.stronglyMeasurable.smul (hf_cont.comp hcont_sh).stronglyMeasurable
  rw [integral_add_measure (hint_part _) (hint_part _), integral_smul_measure,
    integral_smul_measure, integral_dirac' _ _ hsm, integral_dirac' _ _ hsm,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have h0_eval : (w (vec2 0 0)).toReal • f (sh (vec2 0 0)) =
      if p = (0, 0) then (1 : ℂ) else 0 := by
    have hexp0 : coherentExpCoord (N : ℝ) 0 = 0 := by simp [coherentExpCoord_apply]
    have hw0 : (w (vec2 0 0)).toReal = if p = (0, 0) then 1 else 0 := by
      dsimp [w]; simp only [vec2_zero, vec2_one, hexp0, coherentSelfDualWeight_zero_left]
      rcases p with ⟨a, b⟩
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
    rw [hw0]
    by_cases hp0 : p = (0, 0)
    · subst hp0
      simp only [↓reduceIte, one_smul]
      dsimp [sh, f]; simp [hexp0]
    · simp [hp0]
  have hN_eval : (w (vec2 (Real.sqrt 2) (Real.sqrt 2))).toReal •
        f (sh (vec2 (Real.sqrt 2) (Real.sqrt 2))) =
      (((coherentRadialCoeff (N : ℝ) p.1 : ℂ) * z₀ ^ (N + p.1)) *
       ((coherentRadialCoeff (N : ℝ) p.2 : ℂ) * z₁ ^ (N + p.2))) := by
    have hexpN : coherentExpCoord (N : ℝ) (Real.sqrt 2) = (N : ℝ) := by
      rw [coherentExpCoord_apply]
      have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      rw [mul_div_cancel_right₀ _ h2ne]; exact max_eq_right (Nat.cast_nonneg N)
    have hwN : (w (vec2 (Real.sqrt 2) (Real.sqrt 2))).toReal =
        coherentSelfDualWeight (N : ℝ) p.1 * coherentSelfDualWeight (N : ℝ) p.2 := by
      dsimp [w]; simp only [vec2_zero, vec2_one, hexpN]
      exact ENNReal.toReal_ofReal (mul_nonneg
        (coherentSelfDualWeight_nonneg (Nat.cast_nonneg _) _)
        (coherentSelfDualWeight_nonneg (Nat.cast_nonneg _) _))
    rw [hwN, Algebra.smul_def, Complex.coe_algebraMap]
    dsimp [sh, f]; simp only [vec2_zero, vec2_one, hexpN, r2_inner_eq]
    have hfactor (k : ℕ) (a : ℝ) :
        ((coherentSelfDualWeight (N : ℝ) k : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((2 * Real.pi * (a * ((N : ℝ) + k)) / (N : ℝ) : ℝ) : ℂ)) =
        (coherentRadialCoeff (N : ℝ) k : ℂ) *
          ((rhoStar : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * a / (N : ℝ)))) ^ (N + k) := by
      rw [coherentSelfDualWeight_apply, mul_pow, ← Complex.exp_nat_mul]
      have hr : ((rhoStar ^ ((N : ℝ) + (k : ℝ)) : ℝ) : ℂ) = (rhoStar : ℂ) ^ (N + k) := by
        rw [← Nat.cast_add, Real.rpow_natCast]; norm_cast
      have harg : ((N + k : ℕ) : ℂ) * (Complex.I * ((2 * Real.pi * a / (N : ℝ) : ℝ) : ℂ)) =
          Complex.I * ((2 * Real.pi * (a * ((N : ℝ) + (k : ℝ))) / (N : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [← harg]; push_cast; rw [← hr]; ring
    have hexp_mul : Complex.exp (Complex.I * (2 * (Real.pi : ℂ) *
          ((t 0 * ((N : ℝ) + p.1) + t 1 * ((N : ℝ) + p.2) : ℝ) : ℂ) / (N : ℂ))) =
        Complex.exp (Complex.I * ((2 * Real.pi * (t 0 * ((N : ℝ) + p.1)) / (N : ℝ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * (t 1 * ((N : ℝ) + p.2)) / (N : ℝ) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp_mul, Complex.ofReal_mul, mul_mul_mul_comm, hfactor p.1 (t 0), hfactor p.2 (t 1)]
  rw [h0_eval, hN_eval, Algebra.smul_def, Algebra.smul_def, Complex.coe_algebraMap]
  push_cast
  ring

private lemma nuPlusCorrelator_charFunRescaled_eq_torus {N : ℕ} (hN : 1 ≤ N) (t : R2) :
    (nuPlusCorrelator (by positivity : (0 : ℝ) < N)).charFunRescaled t =
      coherentStateCorrelatorTorus nuPlus (N : ℝ) t := by
  rw [CrossingCorrelator.charFunRescaled_eq_integral_baseMeasure, nuPlusCorrelator_baseMeasure]
  set f : R2 → ℂ := fun h ↦ Complex.exp (Complex.I * (2 * Real.pi * ⟪t, h⟫_ℝ / (N : ℝ)))
  have hf_int : Integrable f (coherentStateOPEMeasure nuPlus (N : ℝ)) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous f).aestronglyMeasurable
      (Filter.Eventually.of_forall fun h ↦ ?_)
    dsimp [f]
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_div, mul_comm, Complex.norm_exp_ofReal_mul_I]
  change ∫ h : R2, f h ∂(coherentStateOPEMeasure nuPlus (N : ℝ)) = _
  rw [coherentStateOPEMeasure_def] at hf_int ⊢
  rw [integral_sum_measure hf_int]
  set z₀ : ℂ := (rhoStar : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * t 0 / (N : ℝ)))
  set z₁ : ℂ := (rhoStar : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * t 1 / (N : ℝ)))
  have hz_norm (a : ℝ) :
      ‖(rhoStar : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * a / (N : ℝ)))‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg rhoStar_pos.le,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_div, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact rhoStar_lt_one
  simp_rw [show ∀ p : ℕ × ℕ,
      (∫ h : R2, f h ∂(((nuPlus : Measure R2).withDensity fun η ↦
        ENNReal.ofReal (coherentSelfDualWeight (coherentExpCoord (N : ℝ) (η 0)) p.1 *
          coherentSelfDualWeight (coherentExpCoord (N : ℝ) (η 1)) p.2)).map
        (fun η ↦ vec2 (coherentExpCoord (N : ℝ) (η 0) + p.1)
          (coherentExpCoord (N : ℝ) (η 1) + p.2)))) =
      ((2 : ℝ)⁻¹ : ℂ) * ((if p = (0, 0) then (1 : ℂ) else 0) +
        (((coherentRadialCoeff (N : ℝ) p.1 : ℂ) * z₀ ^ (N + p.1)) *
         ((coherentRadialCoeff (N : ℝ) p.2 : ℂ) * z₁ ^ (N + p.2)))) from
    fun p ↦ nuPlusCorrelator_opeMeasure_term N t p, tsum_mul_left]
  have hs0 : HasSum (fun p : ℕ × ℕ ↦ if p = (0, 0) then (1 : ℂ) else 0) 1 := by
    simpa using hasSum_ite_eq ((0, 0) : ℕ × ℕ) (1 : ℂ)
  have hsum_j (a : ℝ) : Summable (fun j : ℕ ↦
      ‖(coherentRadialCoeff (N : ℝ) j : ℂ) *
        ((rhoStar : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * a / (N : ℝ)))) ^ (N + j)‖) := by
    refine (hasSum_coherentRadialCoeff (N : ℝ) rhoStar_mem_Ioo).summable.congr fun j ↦ ?_
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (coherentRadialCoeff_nonneg (Nat.cast_nonneg _) _), norm_pow,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg rhoStar_pos.le,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_div, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one, ← Nat.cast_add, Real.rpow_natCast]
  have hsum_q : Summable (fun p : ℕ × ℕ ↦
      ((coherentRadialCoeff (N : ℝ) p.1 : ℂ) * z₀ ^ (N + p.1)) *
       ((coherentRadialCoeff (N : ℝ) p.2 : ℂ) * z₁ ^ (N + p.2))) :=
    summable_mul_of_summable_norm (hsum_j (t 0)) (hsum_j (t 1))
  have hsN : HasSum (fun p : ℕ × ℕ ↦
      ((coherentRadialCoeff (N : ℝ) p.1 : ℂ) * z₀ ^ (N + p.1)) *
       ((coherentRadialCoeff (N : ℝ) p.2 : ℂ) * z₁ ^ (N + p.2)))
      (chiOfRhoComplex z₀ ^ N * chiOfRhoComplex z₁ ^ N) :=
    (hasSum_coherentRadialCoeff_complex N (hz_norm (t 0))).mul
      (hasSum_coherentRadialCoeff_complex N (hz_norm (t 1))) hsum_q
  rw [(hs0.add hsN).tsum_eq]
  rw [coherentStateCorrelatorTorus_def, nuPlus_toMeasure]
  have hcont_t : Continuous (fun η : R2 ↦
      (chiOfRhoComplex z₀) ^ ((N * η 0 / Real.sqrt 2 : ℝ) : ℂ) *
        (chiOfRhoComplex z₁) ^ ((N * η 1 / Real.sqrt 2 : ℝ) : ℂ)) := by
    have hw0 : chiOfRhoComplex z₀ ≠ 0 := by
      rw [chiOfRhoComplex_apply]; refine div_ne_zero ?_ (pow_ne_zero 2 ?_)
      · exact mul_ne_zero (by norm_num) (mul_ne_zero (Complex.ofReal_ne_zero.mpr rhoStar_ne_zero)
          (Complex.exp_ne_zero _))
      · intro h
        have h1 : ‖z₀‖ < 1 := hz_norm (t 0)
        rw [← sub_eq_zero.mp h, norm_one] at h1; linarith
    have hw1 : chiOfRhoComplex z₁ ≠ 0 := by
      rw [chiOfRhoComplex_apply]; refine div_ne_zero ?_ (pow_ne_zero 2 ?_)
      · exact mul_ne_zero (by norm_num) (mul_ne_zero (Complex.ofReal_ne_zero.mpr rhoStar_ne_zero)
          (Complex.exp_ne_zero _))
      · intro h
        have h1 : ‖z₁‖ < 1 := hz_norm (t 1)
        rw [← sub_eq_zero.mp h, norm_one] at h1; linarith
    have hc (i : Fin 2) : Continuous (fun η : R2 ↦ ((N * η i / Real.sqrt 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).const_mul (N : ℝ)).div_const _)
    rw [show (fun η : R2 ↦
          (chiOfRhoComplex z₀) ^ ((N * η 0 / Real.sqrt 2 : ℝ) : ℂ) *
            (chiOfRhoComplex z₁) ^ ((N * η 1 / Real.sqrt 2 : ℝ) : ℂ)) =
        fun η : R2 ↦ Complex.exp (Complex.log (chiOfRhoComplex z₀) *
            ((N * η 0 / Real.sqrt 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.log (chiOfRhoComplex z₁) *
            ((N * η 1 / Real.sqrt 2 : ℝ) : ℂ)) by
      ext η; rw [Complex.cpow_def_of_ne_zero hw0, Complex.cpow_def_of_ne_zero hw1]]
    exact (Complex.continuous_exp.comp (continuous_const.mul (hc 0))).mul
      (Complex.continuous_exp.comp (continuous_const.mul (hc 1)))
  have hint_t (q : R2) : Integrable (fun η : R2 ↦
      (chiOfRhoComplex z₀) ^ ((N * η 0 / Real.sqrt 2 : ℝ) : ℂ) *
        (chiOfRhoComplex z₁) ^ ((N * η 1 / Real.sqrt 2 : ℝ) : ℂ))
      ((2 : ℝ≥0∞)⁻¹ • Measure.dirac q) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
  dsimp [z₀, z₁] at hcont_t hint_t ⊢
  rw [integral_add_measure (hint_t _) (hint_t _), integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hcont_t.stronglyMeasurable,
    integral_dirac' _ _ hcont_t.stronglyMeasurable, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    Algebra.smul_def, Algebra.smul_def, Complex.coe_algebraMap]
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hcancel : (N : ℝ) * Real.sqrt 2 / Real.sqrt 2 = (N : ℝ) := mul_div_cancel_right₀ _ h2ne
  simp only [vec2_zero, vec2_one, mul_zero, zero_div, Complex.ofReal_zero, Complex.cpow_zero,
    mul_one, hcancel, Complex.ofReal_natCast, Complex.cpow_natCast]
  push_cast
  ring

/-- Canonical heavying sequence built from `nuPlusCorrelator` with $\Delta_n = n + 1$. -/
@[expose] noncomputable def nuPlusHeavying : HeavyingSequence where
  dim n := ((n + 1 : ℕ) : ℝ)
  dim_mono := fun _ _ h ↦ Nat.cast_le.mpr (Nat.succ_le_succ h)
  dim_tendsto := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  corr n := nuPlusCorrelator (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))

theorem nuPlusHeavying_dim (n : ℕ) : nuPlusHeavying.dim n = ((n + 1 : ℕ) : ℝ) := rfl
theorem nuPlusHeavying_corr (n : ℕ) :
    nuPlusHeavying.corr n =
      nuPlusCorrelator (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) := rfl

private lemma nuPlusHeavying_corr_evalX (n : ℕ) (x : R2) :
    (nuPlusHeavying.corr n).evalX x =
      (1 + Real.exp (((n + 1 : ℕ) : ℝ) * (x 0 + x 1))) / 2 :=
  nuPlusCorrelator_evalX (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) x

private lemma nuPlusHeavying_corr_alphaLocalFreeEnergy (n : ℕ) (α : ℝ) (x : R2) :
    (nuPlusHeavying.corr n).alphaLocalFreeEnergy α x =
      ((((n + 1 : ℕ) : ℝ) ^ (1 - α))⁻¹) *
        Real.log ((nuPlusCorrelator (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).evalX
          (((((n + 1 : ℕ) : ℝ) ^ α)⁻¹) • x)) := by
  rw [CrossingCorrelator.alphaLocalFreeEnergy_def]; rfl

theorem nuPlusHeavying_rescaledMeasure_tendsto :
    Tendsto (fun n ↦ (nuPlusHeavying.corr n).rescaledMeasure) atTop (𝓝 nuPlus) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro u
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  set t : R2 := (2 * Real.pi)⁻¹ • u
  have hsub := isClassicalMeasure_nuPlus.coherentStateTorus_sub_charFunClassical_tendsto
    nuPlusHeavying (by norm_num : (0 : ℝ) < 1 / 2) t
  simp only [Real.rpow_zero, one_smul] at hsub
  have heq : (fun n ↦ (nuPlusHeavying.corr n).charFunRescaled t) =
      fun n ↦ coherentStateCorrelatorTorus nuPlus (nuPlusHeavying.dim n) t := by
    ext n
    change (nuPlusCorrelator (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).charFunRescaled t = _
    rw [nuPlusHeavying_dim]
    exact nuPlusCorrelator_charFunRescaled_eq_torus (N := n + 1) (by omega) t
  have hlim : Tendsto (fun n ↦ (nuPlusHeavying.corr n).charFunRescaled t) atTop
      (𝓝 (charFunClassical nuPlus t)) := by
    rw [heq]
    simpa using hsub.add (tendsto_const_nhds (x := charFunClassical nuPlus t))
  rw [charFunClassical_eq_charFun] at hlim
  have hlim' : Tendsto (fun n ↦ (nuPlusHeavying.corr n).charFunRescaled t) atTop
      (𝓝 (MeasureTheory.charFun (nuPlus : Measure R2) u)) := by
    rw [show u = (2 * Real.pi) • t by
      dsimp [t]; rw [smul_smul, mul_inv_cancel₀ hpi, one_smul]]
    exact hlim
  refine hlim'.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [CrossingCorrelator.charFunRescaled_eq_charFun]
  dsimp [t]; rw [smul_smul, mul_inv_cancel₀ hpi, one_smul]

theorem coherentStateRateFn_nuPlus (x : R2) :
    coherentStateRateFn nuPlus x = max 0 (x 0 + x 1) := by
  rw [isClassicalMeasure_nuPlus.coherentStateRateFn_eq_supportFunction,
    ProbabilityTheory.supportFunction_apply]
  have hsupp : (nuPlus : Measure R2).support =
      {vec2 0 0, vec2 (Real.sqrt 2) (Real.sqrt 2)} := by
    rw [nuPlus_toMeasure]
    have h1 : (2 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (by norm_num)
    have h2 : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
    ext p
    simp only [Measure.mem_support_iff_forall, add_apply, smul_apply, smul_eq_mul,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hp
      by_contra hnot
      push Not at hnot
      set d := min (dist p (vec2 0 0)) (dist p (vec2 (Real.sqrt 2) (Real.sqrt 2)))
      have hd : 0 < d := lt_min (dist_pos.mpr hnot.1) (dist_pos.mpr hnot.2)
      have hpos := hp (Metric.ball p d) (Metric.ball_mem_nhds p hd)
      have hm0 : (0 : R2) ∉ Metric.ball p d := by
        rw [Metric.mem_ball, not_lt, dist_comm, ← vec2_zero_zero]; exact min_le_left _ _
      have hm2 : vec2 (Real.sqrt 2) (Real.sqrt 2) ∉ Metric.ball p d := by
        rw [Metric.mem_ball, not_lt, dist_comm]; exact min_le_right _ _
      simp [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet, hm0, hm2] at hpos
    · rintro (rfl | rfl) U hU
      · refine lt_of_lt_of_le (ENNReal.mul_pos h1 ?_) le_self_add
        rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]; exact one_ne_zero
      · refine lt_of_lt_of_le (ENNReal.mul_pos h1 ?_) le_add_self
        rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]; exact one_ne_zero
  have himg : (fun η : R2 ↦ ⟪(Real.sqrt 2)⁻¹ • x, η⟫_ℝ) '' (nuPlus : Measure R2).support =
      {0, x 0 + x 1} := by
    rw [hsupp, Set.image_insert_eq, Set.image_singleton]
    have h0 : ⟪(Real.sqrt 2)⁻¹ • x, vec2 0 0⟫_ℝ = 0 := by simp
    have h1 : ⟪(Real.sqrt 2)⁻¹ • x, vec2 (Real.sqrt 2) (Real.sqrt 2)⟫_ℝ = x 0 + x 1 := by
      rw [inner_smul_left, r2_inner_eq, vec2_zero, vec2_one]
      have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      simp only [conj_trivial]; field_simp [h2ne]
    rw [h0, h1]
  rw [himg, csSup_pair]

/-- **Erratum #2 counterexample (Section 3.4.1 Theorem 3.16 & Appendix G at $\alpha = 1$)**:
`nuPlusHeavying` converges weakly to `nuPlus` and satisfies super-exponential tightness `$(\star)$`
for $\beta = 1 / 2$ (and matches $\tilde{\lambda}_{\nu^{(+)}}$ for all $\alpha \in (0, 1)$), yet at
$\alpha = 1$ the regulated $\alpha$-local free energy equals
$\log((1 + e^{x_0 + x_1})/2)$, which strictly differs from
$\tilde{\lambda}_{\nu^{(+)}}(1, 1) = 2$. -/
theorem matchingLocalRateFunctions_alpha_one_counterexample :
    Tendsto (fun n ↦ (nuPlusHeavying.corr n).rescaledMeasure) atTop (𝓝 nuPlus) ∧
      HasSuperExpTightness nuPlusHeavying (convexHull ℝ (nuPlus : Measure R2).support) (1 / 2) ∧
      (∀ α ∈ Set.Ico (1 / 2 : ℝ) 1,
        Tendsto ((alphaLocalFreeEnergyReg α nuPlusHeavying.dim).regulatedSeq nuPlusHeavying.corr)
          atTop (𝓝 ⟨coherentStateRateFn nuPlus,
            continuous_coherentStateRateFn isClassicalMeasure_nuPlus⟩)) ∧
      (∀ n, (nuPlusHeavying.corr n).alphaLocalFreeEnergy 1 (vec2 1 1) =
        Real.log ((1 + Real.exp 2) / 2)) ∧
      coherentStateRateFn nuPlus (vec2 1 1) = 2 ∧
      Real.log ((1 + Real.exp 2) / 2) < coherentStateRateFn nuPlus (vec2 1 1) := by
  have htend := nuPlusHeavying_rescaledMeasure_tendsto
  have htight : HasSuperExpTightness nuPlusHeavying
      (convexHull ℝ (nuPlus : Measure R2).support) (1 / 2) := by
    refine superExpTightness_of_tendsto_alphaLocal_eq_coherentStateRateFn htend
      ⟨by norm_num, by norm_num⟩ fun x ↦ ?_
    have hcoh := isClassicalMeasure_nuPlus.tendsto_alphaLocal_coherentStateRateFn
      (by norm_num : (1 / 2 : ℝ) < 1) x
    have hcomp := hcoh.comp nuPlusHeavying.dim_tendsto
    refine hcomp.congr fun n ↦ ?_
    dsimp [Function.comp_apply]
    rw [nuPlusHeavying_corr_alphaLocalFreeEnergy, nuPlusHeavying_dim,
      CrossingCorrelator.evalX_def, CrossingCorrelator.evalRho_def, nuPlusCorrelator_baseMeasure,
      coherentStateCorrelatorX_eq_rho,
      isClassicalMeasure_nuPlus.coherentStateCorrelatorRho_eq_integral_opeMeasure
        (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) (rhoOfX_mem_Ioo _) (rhoOfX_mem_Ioo _)]
  have hmatch : ∀ α ∈ Set.Ico (1 / 2 : ℝ) 1,
      Tendsto ((alphaLocalFreeEnergyReg α nuPlusHeavying.dim).regulatedSeq nuPlusHeavying.corr)
        atTop (𝓝 ⟨coherentStateRateFn nuPlus,
          continuous_coherentStateRateFn isClassicalMeasure_nuPlus⟩) :=
    fun {α} hα ↦ tendsto_alphaLocal_eq_coherentStateRateFn_of_superExpTightness htend
      ⟨by norm_num, by norm_num⟩ htight hα
  have halpha1 (n : ℕ) :
      (nuPlusHeavying.corr n).alphaLocalFreeEnergy 1 (vec2 1 1) =
        Real.log ((1 + Real.exp 2) / 2) := by
    rw [nuPlusHeavying_corr_alphaLocalFreeEnergy, sub_self, Real.rpow_zero, inv_one, one_mul,
      Real.rpow_one, nuPlusCorrelator_evalX]
    simp only [PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one]
    have hexp : ((n + 1 : ℕ) : ℝ) *
        (((n + 1 : ℕ) : ℝ)⁻¹ * 1 + ((n + 1 : ℕ) : ℝ)⁻¹ * 1) = 2 := by
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn]; ring
    rw [hexp]
  have hrate : coherentStateRateFn nuPlus (vec2 1 1) = 2 := by
    rw [coherentStateRateFn_nuPlus, vec2_zero, vec2_one]; norm_num
  have hlt : Real.log ((1 + Real.exp 2) / 2) < coherentStateRateFn nuPlus (vec2 1 1) := by
    rw [hrate, Real.log_lt_iff_lt_exp (by positivity)]
    have hexp : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  exact ⟨htend, htight, hmatch, halpha1, hrate, hlt⟩

/-- Non-vacuity witness for the convolution condition: `nuPlusHeavying` satisfies
`HasConvolutionCondition nuPlusHeavying nuPlus α` for every $\alpha < 1 / 2$. -/
theorem hasConvolutionCondition_nuPlusHeavying {α : ℝ} (hα : α < 1 / 2) :
    HasConvolutionCondition nuPlusHeavying nuPlus α := by
  rw [hasConvolutionCondition_iff]
  have hexp_neg : α - 1 / 2 < 0 := by linarith
  have htend_rpow : Tendsto (fun n : ℕ ↦ (nuPlusHeavying.dim n) ^ (α - 1 / 2)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (neg_pos.mpr hexp_neg)).comp nuPlusHeavying.dim_tendsto).congr
      fun n ↦ by dsimp; rw [neg_neg]
  have hupper : Tendsto (fun n : ℕ ↦ Real.sqrt (1 / 2) * (nuPlusHeavying.dim n) ^ (α - 1 / 2))
      atTop (𝓝 0) := by
    simpa using htend_rpow.const_mul (Real.sqrt (1 / 2))
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hupper
  have hΔ_pos : 0 < nuPlusHeavying.dim n := nuPlusHeavying.dim_pos n
  have hσ_pos : 0 < (nuPlusHeavying.dim n) ^ (1 - α) := Real.rpow_pos_of_pos hΔ_pos (1 - α)
  have hbound := integral_abs_gaussianSmoothDensity_nuPlusCorrelator_sub_le hΔ_pos hσ_pos
  refine hbound.trans_eq ?_
  have hsqrt_half : (1 : ℝ) / Real.sqrt 2 = Real.sqrt (1 / 2) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [Real.sqrt_div hΔ_pos.le, Real.sqrt_eq_rpow (nuPlusHeavying.dim n),
    div_eq_mul_inv _ ((nuPlusHeavying.dim n) ^ (1 - α)), ← Real.rpow_neg hΔ_pos.le,
    show (nuPlusHeavying.dim n) ^ (1 / 2 : ℝ) / Real.sqrt 2 *
        (nuPlusHeavying.dim n) ^ (-(1 - α)) =
      (1 / Real.sqrt 2) * ((nuPlusHeavying.dim n) ^ (1 / 2 : ℝ) *
        (nuPlusHeavying.dim n) ^ (-(1 - α))) by ring,
    hsqrt_half, ← Real.rpow_add hΔ_pos]
  congr 2
  ring

end Papers.arxiv_2603_28853
