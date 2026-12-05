module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei ShuAng, "A Proof for Generalized
   Egalitarianism", arXiv:2610.40312 (v1), https://arxiv.org/abs/2610.40312v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40312.BilinearCompatibility
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Boundary-Layer Exclusion, Area Representation, and the Direct Gini Characterization

This module formalizes Subsection 4.2 and the main characterization theorem of `arXiv:2610.40312v1`,
excluding both endpoint-slope functional candidates by uniform-norm boundary-layer perturbations of
the equality curve $E$, extending the resulting normalized Lorenz-area representation from smooth
curves to all of $\mathcal{L}$ by shape-preserving Bernstein density, deducing the rigid
characterization of Lorenz-curve preference orderings, and verifying converse satisfaction and
intended-domain non-vacuity of all six axioms for the Lorenz-area and Gini orderings. All results
are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_40312.boundaryBump`, `Papers.arxiv_2610_40312.boundaryMoment`,
  `Papers.arxiv_2610_40312.rescaledBoundaryBump`,
  `Papers.arxiv_2610_40312.rescaledBoundaryMoment`, and
  `Papers.arxiv_2610_40312.boundaryLayerGap`: the compactly-supported smooth bump profile
  $\omega \in C_c^\infty((0, 1))$, its rescalings $\omega_r(x) = r^{-1}\omega(x / r)$ and first
  moments $\mu_r = r\mu \in (0, r)$, and the smooth concave boundary-layer gap $b_r \in V$
  satisfying $b_r'(0) = 1$, $b_r'(1) = -\mu_r / (1 - \mu_r)$, and $\|b_r\|_\infty \le \mu r$.
* `Papers.arxiv_2610_40312.leftBoundaryCurve`, `Papers.arxiv_2610_40312.rightBoundaryCurve`,
  and `Papers.arxiv_2610_40312.boundaryWidthBound`: the left and right boundary-layer Lorenz
  curves $L_r^{\mathrm{left}}(x) = x - \eta b_r(x)$ and
  $L_r^{\mathrm{right}}(x) = x - \eta b_r(1 - x)$ in $\mathcal{L}^\uparrow \cap C^\infty([0, 1])$.
* `Papers.arxiv_2610_40312.normPrimalFunctional_ne_leftEndpoint`,
  `Papers.arxiv_2610_40312.normPrimalFunctional_ne_rightEndpoint`, and
  `Papers.arxiv_2610_40312.endpoint_alternatives_excluded`: exclusion of both endpoint-slope
  candidates $T_{\mathrm{left}}$ and $T_{\mathrm{right}}$ via uniform continuity of $U$ at $E$.
* `Papers.arxiv_2610_40312.all_curves_area_representation`: affine Lorenz-area formula
  $U(L) = U(E) + \frac{\sigma_U}{A(q)}(A(L) - A(E))$ on the entire Lorenz domain $\mathcal{L}$.
* `Papers.arxiv_2610_40312.lorenz_preference_iff_affine_area`,
  `Papers.arxiv_2610_40312.direct_gini_characterization`, and
  `Papers.arxiv_2610_40312.lorenz_preference_iff_lorenzArea_and_giniIndex`: characterization of
  every preference relation satisfying Axioms 1–6 by positive affine Lorenz-area evaluation and
  equivalently by the Lorenz-area and Gini-index orderings.
* `Papers.arxiv_2610_40312.lorenzAreaOrder`, `Papers.arxiv_2610_40312.giniOrder`,
  `Papers.arxiv_2610_40312.lorenzArea_curveInv`,
  `Papers.arxiv_2610_40312.lorenzArea_dualMixture`,
  `Papers.arxiv_2610_40312.isLorenzPreferenceRel_lorenzAreaOrder`,
  `Papers.arxiv_2610_40312.isLorenzPreferenceRel_giniOrder`, and
  `Papers.arxiv_2610_40312.isLorenzPreferenceRel_iff_lorenzArea`: intended-domain non-vacuity and
  full necessity-and-sufficiency equivalence on $\mathcal{L}$.

## Source correspondence

* Subsection 4.2 (`\label{subsec:area-identification}`, lines 3239–3647 of `arXiv:2610.40312v1`):
  * Proposition 3 (`\label{prop:endpoint-exclusion}`, lines 3250–3536), including
    `\eqref{eq:boundary-layer-uniform-limit}` and `\eqref{eq:fixed-slope-deviations}`:
    `boundaryBump`, `rescaledBoundaryBump`, `boundaryLayerGap`, `leftBoundaryCurve`,
    `rightBoundaryCurve`, `norm_leftBoundaryCurve_sub_le`, `norm_rightBoundaryCurve_sub_le`,
    `derivIcc_leftBoundaryCurve_zero`, `derivIcc_rightBoundaryCurve_one`,
    `normPrimalFunctional_ne_leftEndpoint`, `normPrimalFunctional_ne_rightEndpoint`,
    `endpoint_alternatives_excluded`.
  * Proposition 4 (`\label{prop:all-curves-area}`, lines 3543–3627):
    `bilinearCoeff_eq_zero`, `normPrimalFunctional_eq_areaDirFunctional`,
    `all_curves_area_representation`.
* Main Theorem 1 (`\label{thm:direct-gini}`, lines 275–288 and 3629–3646):
  `lorenz_preference_iff_affine_area`, `direct_gini_characterization`,
  `lorenz_preference_iff_lorenzArea_and_giniIndex`, `isLorenzPreferenceRel_lorenzAreaOrder`,
  `isLorenzPreferenceRel_giniOrder`, `isLorenzPreferenceRel_iff_lorenzArea`,
  `isLorenzPreferenceRel_iff_giniIndex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_40312

open MeasureTheory Filter Set
open scoped unitInterval Topology ContDiff

/-! ### 1. Smooth Boundary-Layer Bump Profile and Concave Boundary-Layer Gap $b_r \in V$ -/

/-- Unnormalized smooth bump $u \mapsto \exp(-1 / ((u - 1/4)(3/4 - u))) \mathbf{1}_{(1/4, 3/4)}(u)$
compactly supported in $(1/4, 3/4) \subset (0, 1)$. -/
noncomputable def boundaryBumpRaw (u : ℝ) : ℝ :=
  expNegInvGlue ((u - 1 / 4) * (3 / 4 - u))

private theorem contDiff_boundaryBumpRaw : ContDiff ℝ ∞ boundaryBumpRaw :=
  expNegInvGlue.contDiff.comp
    ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id))

private theorem boundaryBumpRaw_nonneg (u : ℝ) : 0 ≤ boundaryBumpRaw u :=
  expNegInvGlue.nonneg _

private theorem boundaryBumpRaw_eq_zero_of_notMem_Ioo {u : ℝ}
    (hu : u ∉ Set.Ioo (1 / 4 : ℝ) (3 / 4)) : boundaryBumpRaw u = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  rcases le_or_gt u (1 / 4) with hle | hgt
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith)
  · have hge : (3 / 4 : ℝ) ≤ u := le_of_not_gt fun hlt ↦ hu ⟨hgt, hlt⟩
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hge)

private theorem integral_boundaryBumpRaw_pos : 0 < ∫ u in (0 : ℝ)..1, boundaryBumpRaw u := by
  have hcont : Continuous boundaryBumpRaw := contDiff_boundaryBumpRaw.continuous
  have hint : ∀ a b : ℝ, IntervalIntegrable boundaryBumpRaw volume a b :=
    fun a b ↦ hcont.intervalIntegrable a b
  have hsplit1 :=
    intervalIntegral.integral_add_adjacent_intervals (hint 0 (3 / 8)) (hint (3 / 8) 1)
  have hsplit2 :=
    intervalIntegral.integral_add_adjacent_intervals (hint (3 / 8) (5 / 8)) (hint (5 / 8) 1)
  have hleft : 0 ≤ ∫ u in (0 : ℝ)..(3 / 8), boundaryBumpRaw u :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦ boundaryBumpRaw_nonneg u
  have hright : 0 ≤ ∫ u in (5 / 8 : ℝ)..1, boundaryBumpRaw u :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦ boundaryBumpRaw_nonneg u
  let c : ℝ := expNegInvGlue (1 / 64)
  have hc_pos : 0 < c := expNegInvGlue.pos_of_pos (by norm_num)
  have hmid : (1 / 4 : ℝ) * c ≤ ∫ u in (3 / 8 : ℝ)..(5 / 8), boundaryBumpRaw u := by
    have hle := intervalIntegral.integral_mono_on (by norm_num : (3 / 8 : ℝ) ≤ 5 / 8)
      (intervalIntegrable_const (μ := volume) (c := c)) (hint (3 / 8) (5 / 8)) fun u hu ↦ by
        dsimp [c, boundaryBumpRaw]
        exact expNegInvGlue.monotone (by nlinarith [hu.1, hu.2])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 4) hc_pos]

/-- Normalized smooth compactly-supported bump profile $\omega \in C_c^\infty((0, 1))$ satisfying
$\omega \ge 0$ and $\int_0^1 \omega(u)\,du = 1$. -/
noncomputable def boundaryBump (u : ℝ) : ℝ :=
  boundaryBumpRaw u / ∫ t in (0 : ℝ)..1, boundaryBumpRaw t

theorem contDiff_boundaryBump : ContDiff ℝ ∞ boundaryBump :=
  contDiff_boundaryBumpRaw.div_const _

theorem boundaryBump_nonneg (u : ℝ) : 0 ≤ boundaryBump u :=
  div_nonneg (boundaryBumpRaw_nonneg u) integral_boundaryBumpRaw_pos.le

theorem boundaryBump_eq_zero_of_notMem_Ioo {u : ℝ} (hu : u ∉ Set.Ioo (1 / 4 : ℝ) (3 / 4)) :
    boundaryBump u = 0 := by
  simp [boundaryBump, boundaryBumpRaw_eq_zero_of_notMem_Ioo hu]

/-- Unit-mass normalization $\int_0^1 \omega(u)\,du = 1$. -/
theorem integral_boundaryBump : ∫ u in (0 : ℝ)..1, boundaryBump u = 1 := by
  change (∫ u in (0 : ℝ)..1, boundaryBumpRaw u / ∫ t in (0 : ℝ)..1, boundaryBumpRaw t) = 1
  rw [intervalIntegral.integral_div, div_self integral_boundaryBumpRaw_pos.ne']

/-- First moment $\mu := \int_0^1 u\,\omega(u)\,du$ of the normalized bump profile $\omega$. -/
noncomputable def boundaryMoment : ℝ :=
  ∫ u in (0 : ℝ)..1, u * boundaryBump u

/-- Strict interior bounds $0 < \mu < 1$ for the first moment $\mu$ of $\omega$. -/
theorem boundaryMoment_mem_Ioo : boundaryMoment ∈ Set.Ioo (0 : ℝ) 1 := by
  have hcont_b : Continuous boundaryBump := contDiff_boundaryBump.continuous
  have hcont_ub : Continuous (fun u : ℝ ↦ u * boundaryBump u) := continuous_id.mul hcont_b
  have h_pt_lo : ∀ u : ℝ, (1 / 4 : ℝ) * boundaryBump u ≤ u * boundaryBump u := fun u ↦ by
    by_cases hu : u ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4)
    · nlinarith [hu.1, boundaryBump_nonneg u]
    · rw [boundaryBump_eq_zero_of_notMem_Ioo hu]; simp
  have h_pt_hi : ∀ u : ℝ, u * boundaryBump u ≤ (3 / 4 : ℝ) * boundaryBump u := fun u ↦ by
    by_cases hu : u ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4)
    · nlinarith [hu.2, boundaryBump_nonneg u]
    · rw [boundaryBump_eq_zero_of_notMem_Ioo hu]; simp
  have hlo := intervalIntegral.integral_mono_on zero_le_one
    ((hcont_b.const_mul (1 / 4)).intervalIntegrable (μ := volume) 0 1)
    (hcont_ub.intervalIntegrable (μ := volume) 0 1) fun u _ ↦ h_pt_lo u
  have hhi := intervalIntegral.integral_mono_on zero_le_one
    (hcont_ub.intervalIntegrable (μ := volume) 0 1)
    ((hcont_b.const_mul (3 / 4)).intervalIntegrable (μ := volume) 0 1) fun u _ ↦ h_pt_hi u
  rw [intervalIntegral.integral_const_mul, integral_boundaryBump, mul_one] at hlo hhi
  exact ⟨by dsimp [boundaryMoment]; linarith, by dsimp [boundaryMoment]; linarith⟩

theorem boundaryMoment_pos : 0 < boundaryMoment :=
  boundaryMoment_mem_Ioo.1

/-- Rescaled smooth bump $\omega_r(x) := r^{-1}\,\omega(x / r)$ concentrating curvature on
$(0, r)$. -/
noncomputable def rescaledBoundaryBump (r x : ℝ) : ℝ :=
  r⁻¹ * boundaryBump (x / r)

theorem contDiff_rescaledBoundaryBump (r : ℝ) : ContDiff ℝ ∞ (rescaledBoundaryBump r) :=
  contDiff_const.mul (contDiff_boundaryBump.comp (contDiff_id.div_const r))

theorem rescaledBoundaryBump_nonneg {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    0 ≤ rescaledBoundaryBump r x :=
  mul_nonneg (inv_nonneg.mpr hr) (boundaryBump_nonneg _)

/-- Compact support of $\omega_r$ inside $(0, r)$: $\omega_r(x) = 0$ for all $x \notin (0, r)$
when $r > 0$. -/
theorem rescaledBoundaryBump_eq_zero_of_notMem_Ioo {r x : ℝ} (hr : 0 < r)
    (hx : x ∉ Set.Ioo 0 r) : rescaledBoundaryBump r x = 0 := by
  have hdiv : x / r ∉ Set.Ioo (1 / 4 : ℝ) (3 / 4) := fun hmem ↦ hx <| by
    have h1 : 0 < x := by
      have := (lt_div_iff₀ hr).mp hmem.1; linarith
    have h2 : x < r := by
      have := (div_lt_iff₀ hr).mp hmem.2; linarith
    exact ⟨h1, h2⟩
  simp [rescaledBoundaryBump, boundaryBump_eq_zero_of_notMem_Ioo hdiv]

/-- Unit-mass identity $\int_0^1 \omega_r(x)\,dx = 1$ for $r \in (0, 1)$. -/
theorem integral_rescaledBoundaryBump {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..1, rescaledBoundaryBump r x = 1 := by
  have hcont : Continuous (rescaledBoundaryBump r) :=
    (contDiff_rescaledBoundaryBump r).continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 r) (hcont.intervalIntegrable r 1)]
  have htail : ∫ x in r..1, rescaledBoundaryBump r x = 0 := by
    have hcongr : Set.EqOn (rescaledBoundaryBump r) (fun _ ↦ 0) (Set.uIcc r 1) := fun x hx ↦ by
      rw [Set.uIcc_of_le hr.2.le] at hx
      exact rescaledBoundaryBump_eq_zero_of_notMem_Ioo hr.1 fun h ↦ not_lt_of_ge hx.1 h.2
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  let G : ℝ → ℝ := fun y ↦ ∫ u in (0 : ℝ)..(y / r), boundaryBump u
  have hG_deriv : ∀ y : ℝ, HasDerivAt G (rescaledBoundaryBump r y) y := fun y ↦ by
    have hb_cont : Continuous boundaryBump := contDiff_boundaryBump.continuous
    have houter : HasDerivAt (fun w : ℝ ↦ ∫ u in (0 : ℝ)..w, boundaryBump u)
        (boundaryBump (y / r)) (y / r) :=
      intervalIntegral.integral_hasDerivAt_right (hb_cont.intervalIntegrable 0 (y / r))
        (hb_cont.stronglyMeasurableAtFilter volume (𝓝 (y / r))) hb_cont.continuousAt
    have hinner : HasDerivAt (fun z : ℝ ↦ z / r) (1 / r) y := by
      simpa [one_div] using (hasDerivAt_id' y).div_const r
    exact (houter.scomp y hinner).congr_deriv (by rw [smul_eq_mul, one_div])
  have hhead : ∫ x in (0 : ℝ)..r, rescaledBoundaryBump r x = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hG_deriv y)
      (hcont.intervalIntegrable 0 r)]
    dsimp [G]
    rw [div_self hr.1.ne', zero_div, intervalIntegral.integral_same, sub_zero,
      integral_boundaryBump]
  rw [hhead, htail, add_zero]

/-- First moment $\mu_r := \int_0^1 x\,\omega_r(x)\,dx$ of the rescaled bump $\omega_r$. -/
noncomputable def rescaledBoundaryMoment (r : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x * rescaledBoundaryBump r x

/-- Scaling identity $\mu_r = r \mu$ for $r \in (0, 1)$. -/
theorem rescaledBoundaryMoment_eq {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    rescaledBoundaryMoment r = r * boundaryMoment := by
  have hcont : Continuous (fun x : ℝ ↦ x * rescaledBoundaryBump r x) :=
    continuous_id.mul (contDiff_rescaledBoundaryBump r).continuous
  rw [rescaledBoundaryMoment, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 r) (hcont.intervalIntegrable r 1)]
  have htail : ∫ x in r..1, x * rescaledBoundaryBump r x = 0 := by
    have hcongr :
        Set.EqOn (fun x : ℝ ↦ x * rescaledBoundaryBump r x) (fun _ ↦ 0) (Set.uIcc r 1) :=
      fun x hx ↦ by
        rw [Set.uIcc_of_le hr.2.le] at hx
        simp [rescaledBoundaryBump_eq_zero_of_notMem_Ioo hr.1 fun h ↦ not_lt_of_ge hx.1 h.2]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  let G₁ : ℝ → ℝ := fun y ↦ r * ∫ u in (0 : ℝ)..(y / r), u * boundaryBump u
  have hG₁_deriv : ∀ y : ℝ, HasDerivAt G₁ (y * rescaledBoundaryBump r y) y := fun y ↦ by
    have hub_cont : Continuous (fun u : ℝ ↦ u * boundaryBump u) :=
      continuous_id.mul contDiff_boundaryBump.continuous
    have houter : HasDerivAt (fun w : ℝ ↦ ∫ u in (0 : ℝ)..w, u * boundaryBump u)
        ((y / r) * boundaryBump (y / r)) (y / r) :=
      intervalIntegral.integral_hasDerivAt_right (hub_cont.intervalIntegrable 0 (y / r))
        (hub_cont.stronglyMeasurableAtFilter volume (𝓝 (y / r))) hub_cont.continuousAt
    have hinner : HasDerivAt (fun z : ℝ ↦ z / r) (1 / r) y := by
      simpa [one_div] using (hasDerivAt_id' y).div_const r
    refine ((houter.scomp y hinner).const_mul r).congr_deriv ?_
    rw [smul_eq_mul, one_div]
    dsimp [rescaledBoundaryBump]
    calc r * (r⁻¹ * (y / r * boundaryBump (y / r)))
        = (r * r⁻¹) * (y * r⁻¹ * boundaryBump (y / r)) := by rw [div_eq_mul_inv]; ring
      _ = y * (r⁻¹ * boundaryBump (y / r)) := by rw [mul_inv_cancel₀ hr.1.ne']; ring
  have hhead : ∫ x in (0 : ℝ)..r, x * rescaledBoundaryBump r x = r * boundaryMoment := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hG₁_deriv y)
      (hcont.intervalIntegrable 0 r)]
    dsimp [G₁]
    rw [div_self hr.1.ne', zero_div, intervalIntegral.integral_same, mul_zero, sub_zero,
      ← boundaryMoment]
  rw [hhead, htail, add_zero]

/-- Strict bounds $0 < \mu_r < r$ for $r \in (0, 1)$. -/
theorem rescaledBoundaryMoment_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    rescaledBoundaryMoment r ∈ Set.Ioo 0 r := by
  rw [rescaledBoundaryMoment_eq hr]
  obtain ⟨hμ0, hμ1⟩ := boundaryMoment_mem_Ioo
  exact ⟨mul_pos hr.1 hμ0, by nlinarith [hr.1]⟩

private theorem hasDerivAt_integral_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ∫ u in (0 : ℝ)..y, g u) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
    (hg.stronglyMeasurableAtFilter volume (𝓝 x)) hg.continuousAt

private theorem contDiffOn_integral_of_contDiffOn {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_sm : ContDiffOn ℝ ∞ g (Set.Icc 0 1)) :
    ContDiffOn ℝ ∞ (fun y : ℝ ↦ ∫ u in (0 : ℝ)..y, g u) (Set.Icc 0 1) := by
  have hP_cont : Continuous (fun y : ℝ ↦ ∫ u in (0 : ℝ)..y, g u) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_integral_of_continuous hg_cont x).continuousAt
  refine contDiffOn_infty.mpr fun n ↦ ?_
  rcases n with _ | n
  · exact contDiffOn_zero.mpr hP_cont.continuousOn
  · rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin uniqueDiffOn_Icc_zero_one]
    refine ⟨fun x _ ↦
      (hasDerivAt_integral_of_continuous hg_cont x).differentiableAt.differentiableWithinAt,
      by simp, (hg_sm.of_le (by simp)).congr fun x hx ↦
        (hasDerivAt_integral_of_continuous hg_cont x).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc_zero_one x hx)⟩

/-- Raw derivative profile $1 - (1 - \mu_r)^{-1} \int_0^x \omega_r(u)\,du$ of the boundary-layer
gap on $\mathbb{R}$. -/
noncomputable def boundaryGapDerivRaw (r x : ℝ) : ℝ :=
  1 - (1 / (1 - rescaledBoundaryMoment r)) * ∫ u in (0 : ℝ)..x, rescaledBoundaryBump r u

/-- Raw double-integral profile $\int_0^x b_r'(v)\,dv$ of the boundary-layer gap on
$\mathbb{R}$. -/
noncomputable def boundaryGapRaw (r x : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..x, boundaryGapDerivRaw r v

theorem continuous_boundaryGapDerivRaw (r : ℝ) : Continuous (boundaryGapDerivRaw r) := by
  have hω : Continuous (rescaledBoundaryBump r) := (contDiff_rescaledBoundaryBump r).continuous
  have hint : Continuous (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, rescaledBoundaryBump r u) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_integral_of_continuous hω x).continuousAt
  exact continuous_const.sub (continuous_const.mul hint)

theorem continuous_boundaryGapRaw (r : ℝ) : Continuous (boundaryGapRaw r) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_integral_of_continuous (continuous_boundaryGapDerivRaw r) x).continuousAt

/-- The smooth boundary-layer gap $b_r \in V$ on $[0, 1]$ constructed by double integration of
$-(1 - \mu_r)^{-1} \omega_r$ with $b_r(0) = 0$ and $b_r'(0) = 1$. -/
noncomputable def boundaryLayerGap (r : ℝ) : C(unitInterval, ℝ) :=
  ofContinuousOn (boundaryGapRaw r) (continuous_boundaryGapRaw r).continuousOn

private theorem boundaryGapRaw_eq_explicit (r x : ℝ) :
    boundaryGapRaw r x =
      x - (1 / (1 - rescaledBoundaryMoment r)) *
        (x * (∫ u in (0 : ℝ)..x, rescaledBoundaryBump r u) -
          ∫ u in (0 : ℝ)..x, u * rescaledBoundaryBump r u) := by
  let hω := (contDiff_rescaledBoundaryBump r).continuous
  let huω : Continuous (fun u : ℝ ↦ u * rescaledBoundaryBump r u) := continuous_id.mul hω
  let a := 1 / (1 - rescaledBoundaryMoment r)
  let RHS : ℝ → ℝ := fun y ↦
    y - a * (y * (∫ u in (0 : ℝ)..y, rescaledBoundaryBump r u) -
      ∫ u in (0 : ℝ)..y, u * rescaledBoundaryBump r u)
  have hRHS_deriv : ∀ y : ℝ, HasDerivAt RHS (boundaryGapDerivRaw r y) y := fun y ↦ by
    have hd1 := (hasDerivAt_id' y).fun_mul (hasDerivAt_integral_of_continuous hω y)
    have hd2 := hasDerivAt_integral_of_continuous huω y
    exact ((hasDerivAt_id' y).fun_sub ((hd1.fun_sub hd2).const_mul a)).congr_deriv
      (by dsimp [boundaryGapDerivRaw, a]; ring)
  rw [boundaryGapRaw, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hRHS_deriv y)
    ((continuous_boundaryGapDerivRaw r).intervalIntegrable 0 x)]
  dsimp [RHS]
  simp only [intervalIntegral.integral_same]
  ring

/-- Membership $b_r \in V$ (`SmoothDirection`) for every $r \in (0, 1)$. -/
theorem boundaryLayerGap_mem_smoothDirection {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    boundaryLayerGap r ∈ SmoothDirection := by
  have hω_cont : Continuous (rescaledBoundaryBump r) :=
    (contDiff_rescaledBoundaryBump r).continuous
  have hω_sm : ContDiffOn ℝ ∞ (rescaledBoundaryBump r) (Set.Icc 0 1) :=
    (contDiff_rescaledBoundaryBump r).contDiffOn
  have hprim1_sm : ContDiffOn ℝ ∞ (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, rescaledBoundaryBump r u)
      (Set.Icc 0 1) :=
    contDiffOn_integral_of_contDiffOn hω_cont hω_sm
  have hderiv_sm : ContDiffOn ℝ ∞ (boundaryGapDerivRaw r) (Set.Icc 0 1) :=
    contDiffOn_const.sub (contDiffOn_const.mul hprim1_sm)
  have hraw_sm : ContDiffOn ℝ ∞ (boundaryGapRaw r) (Set.Icc 0 1) :=
    contDiffOn_integral_of_contDiffOn (continuous_boundaryGapDerivRaw r) hderiv_sm
  refine ⟨hraw_sm.congr (fun x hx ↦ extendIcc_ofContinuousOn_eq_on _ _ hx), ?_, ?_⟩
  · change boundaryGapRaw r 0 = 0
    simp [boundaryGapRaw]
  · change boundaryGapRaw r 1 = 0
    have hμr := rescaledBoundaryMoment_mem_Ioo hr
    have hden_ne : 1 - rescaledBoundaryMoment r ≠ 0 := by linarith [hμr.2, hr.2]
    rw [boundaryGapRaw_eq_explicit r 1, integral_rescaledBoundaryBump hr, ← rescaledBoundaryMoment,
      one_mul, one_div, inv_mul_cancel₀ hden_ne, sub_self]

/-- First derivative formula $b_r'(x) = 1 - (1 - \mu_r)^{-1} \int_0^x \omega_r(u)\,du$ on
$[0, 1]$. -/
theorem derivIcc_boundaryLayerGap (r : ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    derivIcc (boundaryLayerGap r) x =
      1 - (1 / (1 - rescaledBoundaryMoment r)) *
        ∫ u in (0 : ℝ)..x, rescaledBoundaryBump r u := by
  rw [derivIcc_def, boundaryLayerGap, derivWithin_congr
    (fun y hy ↦ extendIcc_ofContinuousOn_eq_on _ _ hy)
    (extendIcc_ofContinuousOn_eq_on _ _ hx)]
  exact (hasDerivAt_integral_of_continuous (continuous_boundaryGapDerivRaw r) x).hasDerivWithinAt
    |>.derivWithin (uniqueDiffOn_Icc_zero_one x hx)

/-- Second derivative formula $b_r''(x) = -\frac{\omega_r(x)}{1 - \mu_r}$ on $[0, 1]$ for
$r \in (0, 1)$. -/
theorem iteratedDerivIcc_two_boundaryLayerGap {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    iteratedDerivIcc 2 (boundaryLayerGap r) x =
      -rescaledBoundaryBump r x / (1 - rescaledBoundaryMoment r) := by
  have hb_sm : boundaryLayerGap r ∈ SmoothIcc := (boundaryLayerGap_mem_smoothDirection hr).1
  rw [← derivIcc_smoothDeriv hb_sm hx, derivIcc_def, derivWithin_congr
    (fun y hy ↦ (extendIcc_smoothDeriv_of_mem_smoothIcc hb_sm hy).trans
      (derivIcc_boundaryLayerGap r hy))
    ((extendIcc_smoothDeriv_of_mem_smoothIcc hb_sm hx).trans
      (derivIcc_boundaryLayerGap r hx))]
  have hω : Continuous (rescaledBoundaryBump r) := (contDiff_rescaledBoundaryBump r).continuous
  have hd : HasDerivAt
      (fun y : ℝ ↦ 1 - (1 / (1 - rescaledBoundaryMoment r)) *
        ∫ u in (0 : ℝ)..y, rescaledBoundaryBump r u)
      (-rescaledBoundaryBump r x / (1 - rescaledBoundaryMoment r)) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_sub
      ((hasDerivAt_integral_of_continuous hω x).const_mul
        (1 / (1 - rescaledBoundaryMoment r)))).congr_deriv (by ring)
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one x hx)

/-- Nonpositivity $b_r''(x) \le 0$ on $[0, 1]$ for $r \in (0, 1)$. -/
theorem iteratedDerivIcc_two_boundaryLayerGap_nonpos {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    iteratedDerivIcc 2 (boundaryLayerGap r) x ≤ 0 := by
  rw [iteratedDerivIcc_two_boundaryLayerGap hr hx]
  have hμr := rescaledBoundaryMoment_mem_Ioo hr
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (rescaledBoundaryBump_nonneg hr.1.le x)) (by linarith [hμr.2, hr.2])

/-- Left-endpoint slope $b_r'(0) = 1$. -/
theorem derivIcc_boundaryLayerGap_zero (r : ℝ) :
    derivIcc (boundaryLayerGap r) 0 = 1 := by
  rw [derivIcc_boundaryLayerGap r ⟨le_rfl, zero_le_one⟩, intervalIntegral.integral_same,
    mul_zero, sub_zero]

/-- Right-endpoint slope $b_r'(1) = -\frac{\mu_r}{1 - \mu_r}$ for $r \in (0, 1)$. -/
theorem derivIcc_boundaryLayerGap_one {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    derivIcc (boundaryLayerGap r) 1 =
      -rescaledBoundaryMoment r / (1 - rescaledBoundaryMoment r) := by
  have hμr := rescaledBoundaryMoment_mem_Ioo hr
  have hden_ne : 1 - rescaledBoundaryMoment r ≠ 0 := by linarith [hμr.2, hr.2]
  rw [derivIcc_boundaryLayerGap r ⟨zero_le_one, le_rfl⟩, integral_rescaledBoundaryBump hr,
    eq_div_iff hden_ne]
  have hmul := one_div_mul_cancel hden_ne
  linear_combination -hmul

/-- Uniform slope bounds $-\frac{\mu_r}{1 - \mu_r} \le b_r'(x) \le 1$ on $[0, 1]$ for
$r \in (0, 1)$. -/
theorem derivIcc_boundaryLayerGap_bounds {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    -rescaledBoundaryMoment r / (1 - rescaledBoundaryMoment r) ≤
        derivIcc (boundaryLayerGap r) x ∧
      derivIcc (boundaryLayerGap r) x ≤ 1 := by
  have hμr := rescaledBoundaryMoment_mem_Ioo hr
  have hden_pos : 0 < 1 - rescaledBoundaryMoment r := by linarith [hμr.2, hr.2]
  have hω_cont : Continuous (rescaledBoundaryBump r) :=
    (contDiff_rescaledBoundaryBump r).continuous
  have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..x, rescaledBoundaryBump r u :=
    intervalIntegral.integral_nonneg hx.1 fun u _ ↦ rescaledBoundaryBump_nonneg hr.1.le u
  have hint_le_one : ∫ u in (0 : ℝ)..x, rescaledBoundaryBump r u ≤ 1 := by
    rw [← integral_rescaledBoundaryBump hr, ← intervalIntegral.integral_add_adjacent_intervals
      (hω_cont.intervalIntegrable 0 x) (hω_cont.intervalIntegrable x 1)]
    have htail : 0 ≤ ∫ u in x..1, rescaledBoundaryBump r u :=
      intervalIntegral.integral_nonneg hx.2 fun u _ ↦ rescaledBoundaryBump_nonneg hr.1.le u
    linarith
  rw [derivIcc_boundaryLayerGap r hx]
  refine ⟨?_, ?_⟩
  · have hmul : (1 / (1 - rescaledBoundaryMoment r)) *
        (∫ u in (0 : ℝ)..x, rescaledBoundaryBump r u) ≤ 1 / (1 - rescaledBoundaryMoment r) := by
      simpa using mul_le_mul_of_nonneg_left hint_le_one (one_div_pos.mpr hden_pos).le
    have h1 : 1 - 1 / (1 - rescaledBoundaryMoment r) =
        -rescaledBoundaryMoment r / (1 - rescaledBoundaryMoment r) := by
      rw [eq_div_iff hden_pos.ne']
      have hmul1 := one_div_mul_cancel hden_pos.ne'
      linear_combination -hmul1
    linarith
  · have hnn : 0 ≤ (1 / (1 - rescaledBoundaryMoment r)) *
        ∫ u in (0 : ℝ)..x, rescaledBoundaryBump r u :=
      mul_nonneg (one_div_pos.mpr hden_pos).le hint_nn
    linarith

/-- Pointwise bounds $0 \le b_r(x) \le \mu r$ on $[0, 1]$ for $r \in (0, 1)$. -/
theorem boundaryLayerGap_bounds {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (x : unitInterval) :
    0 ≤ boundaryLayerGap r x ∧ boundaryLayerGap r x ≤ boundaryMoment * r := by
  have hb_dir := boundaryLayerGap_mem_smoothDirection hr
  have hconc : ConcaveOn ℝ (Set.Icc 0 1) (extendIcc (boundaryLayerGap r)) :=
    concaveOn_extendIcc_of_second_deriv_nonpos hb_dir.1
      fun y hy ↦ iteratedDerivIcc_two_boundaryLayerGap_nonpos hr hy
  have hnn : 0 ≤ boundaryLayerGap r x := by
    have hcomb := hconc.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (sub_nonneg.mpr x.2.2) x.2.1 (sub_add_cancel 1 (x : ℝ))
    have hpt : (1 - (x : ℝ)) • (0 : ℝ) + (x : ℝ) • (1 : ℝ) = (x : ℝ) := by simp [smul_eq_mul]
    rw [hpt, extendIcc_coe, extendIcc_of_le_zero _ le_rfl, extendIcc_of_one_le _ le_rfl,
      hb_dir.2.1, hb_dir.2.2, smul_zero, smul_zero, add_zero] at hcomb
    exact hcomb
  have hle_x : boundaryLayerGap r x ≤ (x : ℝ) := by
    have hftc := integral_derivIcc hb_dir.1 ⟨le_rfl, zero_le_one⟩ x.2
    rw [extendIcc_coe, extendIcc_of_le_zero _ le_rfl, hb_dir.2.1, sub_zero] at hftc
    rw [← hftc]
    have hmono := intervalIntegral.integral_mono_on x.2.1
      (((continuousOn_derivIcc hb_dir.1).mono
        (Set.Icc_subset_Icc le_rfl x.2.2)).intervalIntegrable_of_Icc x.2.1)
      (intervalIntegrable_const (μ := volume)) fun u hu ↦
        (derivIcc_boundaryLayerGap_bounds hr ⟨hu.1, le_trans hu.2 x.2.2⟩).2
    simpa using hmono
  have hμr := rescaledBoundaryMoment_mem_Ioo hr
  have hden_pos : 0 < 1 - rescaledBoundaryMoment r := by linarith [hμr.2, hr.2]
  have hle_right :
      boundaryLayerGap r x ≤
        (rescaledBoundaryMoment r / (1 - rescaledBoundaryMoment r)) * (1 - (x : ℝ)) := by
    have hftc := integral_derivIcc hb_dir.1 x.2 ⟨zero_le_one, le_rfl⟩
    rw [extendIcc_of_one_le _ le_rfl, hb_dir.2.2, extendIcc_coe, zero_sub] at hftc
    have hmono := intervalIntegral.integral_mono_on x.2.2
      (intervalIntegrable_const (μ := volume))
      (((continuousOn_derivIcc hb_dir.1).mono
        (Set.Icc_subset_Icc x.2.1 le_rfl)).intervalIntegrable_of_Icc x.2.2) fun u hu ↦
        (derivIcc_boundaryLayerGap_bounds hr ⟨le_trans x.2.1 hu.1, hu.2⟩).1
    rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hmono
    have heq_prod : (1 - (x : ℝ)) * (-rescaledBoundaryMoment r / (1 - rescaledBoundaryMoment r)) =
        -((rescaledBoundaryMoment r / (1 - rescaledBoundaryMoment r)) * (1 - (x : ℝ))) := by ring
    linarith
  refine ⟨hnn, ?_⟩
  rw [mul_comm, ← rescaledBoundaryMoment_eq hr]
  rcases le_or_gt (x : ℝ) (rescaledBoundaryMoment r) with hx_le | hx_gt
  · exact le_trans hle_x hx_le
  · refine le_trans hle_right ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    nlinarith [hμr.1, hx_gt]

/-- Uniform height bound $\|b_r\|_\infty \le \mu r$ for $r \in (0, 1)$. -/
theorem norm_boundaryLayerGap_le {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ‖boundaryLayerGap r‖ ≤ boundaryMoment * r := by
  have hC : 0 ≤ boundaryMoment * r := mul_nonneg boundaryMoment_pos.le hr.1.le
  refine (ContinuousMap.norm_le _ hC).mpr fun x ↦ ?_
  obtain ⟨h0, h1⟩ := boundaryLayerGap_bounds hr x
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

/-! ### 2. Left and Right Boundary-Layer Curves and Endpoint Exclusion (Proposition 3) -/

/-- Spatial reflection $f^{\mathrm{rev}}(x) := f(1 - x)$ on $C([0, 1])$. -/
noncomputable def reflectCurve (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  ofContinuousOn (fun x : ℝ ↦ extendIcc f (1 - x))
    ((continuous_extendIcc f).comp (continuous_const.sub continuous_id)).continuousOn

private theorem one_sub_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 - x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩

private theorem extendIcc_reflectCurve_of_mem (f : C(unitInterval, ℝ))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    extendIcc (reflectCurve f) x = extendIcc f (1 - x) :=
  extendIcc_ofContinuousOn_eq_on _ _ hx

private theorem reflectCurve_mem_smoothIcc {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) :
    reflectCurve f ∈ SmoothIcc :=
  (hf.comp (contDiffOn_const.sub contDiffOn_id) fun _ hx ↦ one_sub_mem_Icc hx).congr
    fun _ hx ↦ extendIcc_reflectCurve_of_mem f hx

private theorem reflectCurve_mem_smoothDirection {h : C(unitInterval, ℝ)}
    (hh : h ∈ SmoothDirection) : reflectCurve h ∈ SmoothDirection := by
  refine ⟨reflectCurve_mem_smoothIcc hh.1, ?_, ?_⟩
  · change extendIcc h (1 - 0) = 0
    rw [sub_zero, extendIcc_of_one_le _ le_rfl, hh.2.2]
  · change extendIcc h (1 - 1) = 0
    rw [sub_self, extendIcc_of_le_zero _ le_rfl, hh.2.1]

private theorem derivIcc_reflectCurve {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    derivIcc (reflectCurve f) x = -derivIcc f (1 - x) := by
  rw [derivIcc_def, derivWithin_congr (fun y hy ↦ extendIcc_reflectCurve_of_mem f hy)
    (extendIcc_reflectCurve_of_mem f hx)]
  have hmaps : Set.MapsTo (fun y : ℝ ↦ 1 - y) (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun _ hy ↦ one_sub_mem_Icc hy
  have hinner : HasDerivWithinAt (fun y : ℝ ↦ 1 - y) (-1) (Set.Icc 0 1) x := by
    simpa using ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).hasDerivWithinAt
  have houter := hasDerivWithinAt_extendIcc hf (one_sub_mem_Icc hx)
  exact ((houter.scomp x hinner hmaps).congr_deriv (by simp)).derivWithin
    (uniqueDiffOn_Icc_zero_one x hx)

private theorem smoothDeriv_reflectCurve {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) :
    smoothDeriv (reflectCurve f) = -reflectCurve (smoothDeriv f) := by
  ext x
  rw [smoothDeriv_apply_of_mem_smoothIcc (reflectCurve_mem_smoothIcc hf),
    derivIcc_reflectCurve hf x.2, ContinuousMap.neg_apply, ← extendIcc_coe (reflectCurve _) x,
    extendIcc_reflectCurve_of_mem _ x.2,
    extendIcc_smoothDeriv_of_mem_smoothIcc hf (one_sub_mem_Icc x.2)]

private theorem iteratedDerivIcc_two_reflectCurve {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivIcc 2 (reflectCurve f) x = iteratedDerivIcc 2 f (1 - x) := by
  rw [← derivIcc_smoothDeriv (reflectCurve_mem_smoothIcc hf) hx, smoothDeriv_reflectCurve hf,
    derivIcc_neg (reflectCurve_mem_smoothIcc (smoothDeriv_mem_smoothIcc f)) hx,
    derivIcc_reflectCurve (smoothDeriv_mem_smoothIcc f) hx, neg_neg,
    derivIcc_smoothDeriv hf (one_sub_mem_Icc hx)]

private theorem norm_reflectCurve_le (f : C(unitInterval, ℝ)) : ‖reflectCurve f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ by
    rw [Real.norm_eq_abs]; exact abs_extendIcc_le_norm f (1 - (x : ℝ))

/-- Admissible width threshold $R_\eta := \min\bigl\{1,\, \frac{1}{(1 + \eta)\mu}\bigr\}$ for
boundary-layer perturbations of slope deviation $\eta \in (0, 1)$. -/
noncomputable def boundaryWidthBound (η : ℝ) : ℝ :=
  min 1 (1 / ((1 + η) * boundaryMoment))

theorem boundaryWidthBound_pos {η : ℝ} (hη : 0 < η) : 0 < boundaryWidthBound η := by
  have hμ : 0 < boundaryMoment := boundaryMoment_pos
  exact lt_min zero_lt_one (one_div_pos.mpr (mul_pos (by linarith) hμ))

/-- Left boundary-layer Lorenz curve $L_r^{\mathrm{left}}(x) := x - \eta b_r(x)$. -/
noncomputable def leftBoundaryCurve (η r : ℝ) : C(unitInterval, ℝ) :=
  equalityCurve - η • boundaryLayerGap r

/-- Right boundary-layer Lorenz curve $L_r^{\mathrm{right}}(x) := x - \eta b_r(1 - x)$. -/
noncomputable def rightBoundaryCurve (η r : ℝ) : C(unitInterval, ℝ) :=
  equalityCurve - η • reflectCurve (boundaryLayerGap r)

private theorem mem_Ioo_zero_one_of_lt_boundaryWidthBound {η r : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hr : r ∈ Set.Ioo 0 (boundaryWidthBound η)) :
    r ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 + η) * boundaryMoment * r < 1 := by
  have hμ : 0 < boundaryMoment := boundaryMoment_pos
  have hr1 : r < 1 := lt_of_lt_of_le hr.2 (min_le_left _ _)
  have hr2 : r < 1 / ((1 + η) * boundaryMoment) := lt_of_lt_of_le hr.2 (min_le_right _ _)
  have hden : 0 < (1 + η) * boundaryMoment := mul_pos (by linarith [hη.1]) hμ
  exact ⟨⟨hr.1, hr1⟩, by linarith [(lt_div_iff₀ hden).mp hr2]⟩

/-- Admissibility $L_r^{\mathrm{left}} \in \mathcal{L}^\uparrow \cap C^\infty([0, 1])$ for
$\eta \in (0, 1)$ and $0 < r < R_\eta$. -/
theorem leftBoundaryCurve_mem_strictLorenzDomain {η r : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hr : r ∈ Set.Ioo 0 (boundaryWidthBound η)) :
    leftBoundaryCurve η r ∈ StrictLorenzDomain ∩ SmoothIcc := by
  obtain ⟨hr01, _⟩ := mem_Ioo_zero_one_of_lt_boundaryWidthBound hη hr
  have hb_dir := boundaryLayerGap_mem_smoothDirection hr01
  have hsm : leftBoundaryCurve η r ∈ SmoothIcc :=
    sub_mem_smoothIcc equalityCurve_mem_smoothIcc (smul_mem_smoothIcc η hb_dir.1)
  refine ⟨mem_strictLorenzDomain_of_smooth hsm
    (by simp [leftBoundaryCurve, hb_dir.2.1]) (by simp [leftBoundaryCurve, hb_dir.2.2])
    (fun x hx ↦ ?_) (fun x hx ↦ ?_), hsm⟩
  · dsimp [leftBoundaryCurve]
    rw [derivIcc_sub equalityCurve_mem_smoothIcc (smul_mem_smoothIcc η hb_dir.1) hx,
      derivIcc_equalityCurve hx, derivIcc_smul η hb_dir.1 hx]
    have hle := (derivIcc_boundaryLayerGap_bounds hr01 hx).2
    linarith [mul_le_mul_of_nonneg_left hle hη.1.le, hη.2]
  · rw [← derivIcc_smoothDeriv hsm hx]
    dsimp [leftBoundaryCurve]
    rw [smoothDeriv_sub equalityCurve_mem_smoothIcc (smul_mem_smoothIcc η hb_dir.1),
      smoothDeriv_equalityCurve, smoothDeriv_smul η hb_dir.1,
      derivIcc_sub one_mem_smoothIcc (smul_mem_smoothIcc η (smoothDeriv_mem_smoothIcc _)) hx,
      derivIcc_one hx, derivIcc_smul η (smoothDeriv_mem_smoothIcc _) hx,
      derivIcc_smoothDeriv hb_dir.1 hx]
    nlinarith [iteratedDerivIcc_two_boundaryLayerGap_nonpos hr01 hx, hη.1]

/-- Admissibility $L_r^{\mathrm{right}} \in \mathcal{L}^\uparrow \cap C^\infty([0, 1])$ for
$\eta \in (0, 1)$ and $0 < r < R_\eta$. -/
theorem rightBoundaryCurve_mem_strictLorenzDomain {η r : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hr : r ∈ Set.Ioo 0 (boundaryWidthBound η)) :
    rightBoundaryCurve η r ∈ StrictLorenzDomain ∩ SmoothIcc := by
  obtain ⟨hr01, hprod_lt⟩ := mem_Ioo_zero_one_of_lt_boundaryWidthBound hη hr
  have hb_dir := boundaryLayerGap_mem_smoothDirection hr01
  have href_dir := reflectCurve_mem_smoothDirection hb_dir
  have hsm : rightBoundaryCurve η r ∈ SmoothIcc :=
    sub_mem_smoothIcc equalityCurve_mem_smoothIcc (smul_mem_smoothIcc η href_dir.1)
  refine ⟨mem_strictLorenzDomain_of_smooth hsm
    (by simp [rightBoundaryCurve, href_dir.2.1]) (by simp [rightBoundaryCurve, href_dir.2.2])
    (fun x hx ↦ ?_) (fun x hx ↦ ?_), hsm⟩
  · dsimp [rightBoundaryCurve]
    rw [derivIcc_sub equalityCurve_mem_smoothIcc (smul_mem_smoothIcc η href_dir.1) hx,
      derivIcc_equalityCurve hx, derivIcc_smul η href_dir.1 hx,
      derivIcc_reflectCurve hb_dir.1 hx]
    have hge := (derivIcc_boundaryLayerGap_bounds hr01 (one_sub_mem_Icc hx)).1
    have hμr := rescaledBoundaryMoment_mem_Ioo hr01
    have hden_pos : 0 < 1 - rescaledBoundaryMoment r := by linarith [hμr.2, hr01.2]
    have hstep1 : 1 - η * (rescaledBoundaryMoment r / (1 - rescaledBoundaryMoment r)) ≤
        1 - η * (-derivIcc (boundaryLayerGap r) (1 - x)) := by
      have : -derivIcc (boundaryLayerGap r) (1 - x) ≤
          rescaledBoundaryMoment r / (1 - rescaledBoundaryMoment r) := by
        rw [neg_div] at hge; linarith
      linarith [mul_le_mul_of_nonneg_left this hη.1.le]
    have hstep2 : 0 < 1 - η * (rescaledBoundaryMoment r / (1 - rescaledBoundaryMoment r)) := by
      have heq : 1 - η * (rescaledBoundaryMoment r / (1 - rescaledBoundaryMoment r)) =
          (1 - (1 + η) * boundaryMoment * r) / (1 - rescaledBoundaryMoment r) := by
        symm
        rw [div_eq_iff hden_pos.ne']
        calc 1 - (1 + η) * boundaryMoment * r
            = (1 - r * boundaryMoment) - η * (r * boundaryMoment) := by ring
          _ = (1 - rescaledBoundaryMoment r) - η * rescaledBoundaryMoment r := by
              rw [rescaledBoundaryMoment_eq hr01]
          _ = (1 - η * (rescaledBoundaryMoment r / (1 - rescaledBoundaryMoment r))) *
                (1 - rescaledBoundaryMoment r) := by
              have hmul := div_mul_cancel₀ (rescaledBoundaryMoment r) hden_pos.ne'
              linear_combination η * hmul
      rw [heq]
      exact div_pos (by linarith) hden_pos
    linarith
  · rw [← derivIcc_smoothDeriv hsm hx]
    dsimp [rightBoundaryCurve]
    rw [smoothDeriv_sub equalityCurve_mem_smoothIcc (smul_mem_smoothIcc η href_dir.1),
      smoothDeriv_equalityCurve, smoothDeriv_smul η href_dir.1,
      derivIcc_sub one_mem_smoothIcc (smul_mem_smoothIcc η (smoothDeriv_mem_smoothIcc _)) hx,
      derivIcc_one hx, derivIcc_smul η (smoothDeriv_mem_smoothIcc _) hx,
      derivIcc_smoothDeriv href_dir.1 hx, iteratedDerivIcc_two_reflectCurve hb_dir.1 hx]
    nlinarith [iteratedDerivIcc_two_boundaryLayerGap_nonpos hr01 (one_sub_mem_Icc hx), hη.1]

/-- Uniform proximity $\|L_r^{\mathrm{left}} - E\|_\infty \le \eta \mu r$ for $\eta \ge 0$ and
$r \in (0, 1)$. -/
theorem norm_leftBoundaryCurve_sub_le {η r : ℝ} (hη : 0 ≤ η) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ‖leftBoundaryCurve η r - equalityCurve‖ ≤ η * boundaryMoment * r := by
  have hsub : leftBoundaryCurve η r - equalityCurve = -(η • boundaryLayerGap r) := by
    ext x; simp [leftBoundaryCurve]
  rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_boundaryLayerGap_le hr) hη

/-- Uniform proximity $\|L_r^{\mathrm{right}} - E\|_\infty \le \eta \mu r$ for $\eta \ge 0$ and
$r \in (0, 1)$. -/
theorem norm_rightBoundaryCurve_sub_le {η r : ℝ} (hη : 0 ≤ η) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ‖rightBoundaryCurve η r - equalityCurve‖ ≤ η * boundaryMoment * r := by
  have hsub : rightBoundaryCurve η r - equalityCurve =
      -(η • reflectCurve (boundaryLayerGap r)) := by
    ext x; simp [rightBoundaryCurve]
  rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (le_trans (norm_reflectCurve_le _) (norm_boundaryLayerGap_le hr)) hη

/-- Fixed left-endpoint slope $(L_r^{\mathrm{left}})'(0) = 1 - \eta$ for $r \in (0, 1)$. -/
theorem derivIcc_leftBoundaryCurve_zero (η : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    derivIcc (leftBoundaryCurve η r) 0 = 1 - η := by
  have hb_sm := (boundaryLayerGap_mem_smoothDirection hr).1
  dsimp [leftBoundaryCurve]
  rw [derivIcc_sub equalityCurve_mem_smoothIcc (smul_mem_smoothIcc η hb_sm)
      ⟨le_rfl, zero_le_one⟩,
    derivIcc_equalityCurve ⟨le_rfl, zero_le_one⟩,
    derivIcc_smul η hb_sm ⟨le_rfl, zero_le_one⟩, derivIcc_boundaryLayerGap_zero, mul_one]

/-- Fixed right-endpoint slope $(L_r^{\mathrm{right}})'(1) = 1 + \eta$ for $r \in (0, 1)$. -/
theorem derivIcc_rightBoundaryCurve_one (η : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    derivIcc (rightBoundaryCurve η r) 1 = 1 + η := by
  have hb_sm := (boundaryLayerGap_mem_smoothDirection hr).1
  have href_sm := reflectCurve_mem_smoothIcc hb_sm
  dsimp [rightBoundaryCurve]
  rw [derivIcc_sub equalityCurve_mem_smoothIcc (smul_mem_smoothIcc η href_sm)
      ⟨zero_le_one, le_rfl⟩,
    derivIcc_equalityCurve ⟨zero_le_one, le_rfl⟩,
    derivIcc_smul η href_sm ⟨zero_le_one, le_rfl⟩,
    derivIcc_reflectCurve hb_sm ⟨zero_le_one, le_rfl⟩, sub_self,
    derivIcc_boundaryLayerGap_zero]
  ring

section EndpointExclusionAndArea

variable {rel : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop}

/-- Continuity of $U$ at $E$ excludes the left-endpoint slope candidate
$T_{\mathrm{left}}(h) = h'(0) / q'(0)$. -/
theorem normPrimalFunctional_ne_leftEndpoint (hr : IsLorenzPreferenceRel rel)
    (reps : AffineReps rel) {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    normPrimalFunctional reps q ≠ leftEndpointDirFunctional q := by
  intro hleft
  let η : ℝ := 1 / 2
  have hη : η ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hσ : 0 < primalScale reps q := primalScale_pos hr reps hq
  have hq0 : 0 < derivIcc q 0 := refGap_deriv_zero_pos hq
  let G_left : ℝ := primalScale reps q * η / derivIcc q 0
  have hG_pos : 0 < G_left := div_pos (mul_pos hσ hη.1) hq0
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_delta_of_continuousOn reps.continuousOn_U equalityCurve_mem_lorenzDomain hG_pos
  have hμ : 0 < boundaryMoment := boundaryMoment_pos
  have hR_pos : 0 < boundaryWidthBound η := boundaryWidthBound_pos hη.1
  let r₀ : ℝ := (1 / 2) * min (boundaryWidthBound η) (δ / (η * boundaryMoment))
  have hr₀_pos : 0 < r₀ :=
    mul_pos (by norm_num) (lt_min hR_pos (div_pos hδ_pos (mul_pos hη.1 hμ)))
  have hr₀_R : r₀ < boundaryWidthBound η := by
    have hle := min_le_left (boundaryWidthBound η) (δ / (η * boundaryMoment))
    dsimp [r₀]; linarith
  have hr₀_mem : r₀ ∈ Set.Ioo 0 (boundaryWidthBound η) := ⟨hr₀_pos, hr₀_R⟩
  obtain ⟨hr₀_01, _⟩ := mem_Ioo_zero_one_of_lt_boundaryWidthBound hη hr₀_mem
  obtain ⟨hL_strict, hL_sm⟩ := leftBoundaryCurve_mem_strictLorenzDomain hη hr₀_mem
  have hnorm_lt : ‖leftBoundaryCurve η r₀ - equalityCurve‖ < δ := by
    have hle1 := norm_leftBoundaryCurve_sub_le hη.1.le hr₀_01
    have hle2 : r₀ < δ / (η * boundaryMoment) := by
      have hle := min_le_right (boundaryWidthBound η) (δ / (η * boundaryMoment))
      have hpos : 0 < δ / (η * boundaryMoment) := div_pos hδ_pos (mul_pos hη.1 hμ)
      dsimp [r₀]; linarith
    linarith [hle1, (lt_div_iff₀ (mul_pos hη.1 hμ)).mp hle2]
  have hcont_lt : |reps.U (leftBoundaryCurve η r₀) - reps.U equalityCurve| < G_left :=
    hδ hL_strict.1 hnorm_lt
  have hgap_eq : primalDeficiency reps (leftBoundaryCurve η r₀) = G_left := by
    rw [primalDeficiency_eq_primalScale_mul_normPrimalFunctional hr reps hq hL_strict.1 hL_sm,
      hleft, leftEndpointDirFunctional_apply]
    have hdir_deriv :
        derivIcc (equalityCurve - leftBoundaryCurve η r₀) 0 = η := by
      rw [derivIcc_sub equalityCurve_mem_smoothIcc hL_sm ⟨le_rfl, zero_le_one⟩,
        derivIcc_equalityCurve ⟨le_rfl, zero_le_one⟩, derivIcc_leftBoundaryCurve_zero η hr₀_01]
      ring
    change primalScale reps q * (derivIcc (equalityCurve - leftBoundaryCurve η r₀) 0 /
      derivIcc q 0) = G_left
    rw [hdir_deriv, ← mul_div_assoc]
  rw [primalDeficiency_def] at hgap_eq
  have habs_eq : |reps.U (leftBoundaryCurve η r₀) - reps.U equalityCurve| = G_left := by
    rw [abs_sub_comm, hgap_eq, abs_of_pos hG_pos]
  linarith

/-- Continuity of $U$ at $E$ excludes the right-endpoint slope candidate
$T_{\mathrm{right}}(h) = h'(1) / q'(1)$. -/
theorem normPrimalFunctional_ne_rightEndpoint (hr : IsLorenzPreferenceRel rel)
    (reps : AffineReps rel) {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    normPrimalFunctional reps q ≠ rightEndpointDirFunctional q := by
  intro hright
  let η : ℝ := 1 / 2
  have hη : η ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hσ : 0 < primalScale reps q := primalScale_pos hr reps hq
  have hq1 : 0 < -derivIcc q 1 := neg_pos.mpr (refGap_deriv_one_neg hq)
  let G_right : ℝ := primalScale reps q * η / (-derivIcc q 1)
  have hG_pos : 0 < G_right := div_pos (mul_pos hσ hη.1) hq1
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_delta_of_continuousOn reps.continuousOn_U equalityCurve_mem_lorenzDomain hG_pos
  have hμ : 0 < boundaryMoment := boundaryMoment_pos
  have hR_pos : 0 < boundaryWidthBound η := boundaryWidthBound_pos hη.1
  let r₀ : ℝ := (1 / 2) * min (boundaryWidthBound η) (δ / (η * boundaryMoment))
  have hr₀_pos : 0 < r₀ :=
    mul_pos (by norm_num) (lt_min hR_pos (div_pos hδ_pos (mul_pos hη.1 hμ)))
  have hr₀_R : r₀ < boundaryWidthBound η := by
    have hle := min_le_left (boundaryWidthBound η) (δ / (η * boundaryMoment))
    dsimp [r₀]; linarith
  have hr₀_mem : r₀ ∈ Set.Ioo 0 (boundaryWidthBound η) := ⟨hr₀_pos, hr₀_R⟩
  obtain ⟨hr₀_01, _⟩ := mem_Ioo_zero_one_of_lt_boundaryWidthBound hη hr₀_mem
  obtain ⟨hR_strict, hR_sm⟩ := rightBoundaryCurve_mem_strictLorenzDomain hη hr₀_mem
  have hnorm_lt : ‖rightBoundaryCurve η r₀ - equalityCurve‖ < δ := by
    have hle1 := norm_rightBoundaryCurve_sub_le hη.1.le hr₀_01
    have hle2 : r₀ < δ / (η * boundaryMoment) := by
      have hle := min_le_right (boundaryWidthBound η) (δ / (η * boundaryMoment))
      have hpos : 0 < δ / (η * boundaryMoment) := div_pos hδ_pos (mul_pos hη.1 hμ)
      dsimp [r₀]; linarith
    linarith [hle1, (lt_div_iff₀ (mul_pos hη.1 hμ)).mp hle2]
  have hcont_lt : |reps.U (rightBoundaryCurve η r₀) - reps.U equalityCurve| < G_right :=
    hδ hR_strict.1 hnorm_lt
  have hgap_eq : primalDeficiency reps (rightBoundaryCurve η r₀) = G_right := by
    rw [primalDeficiency_eq_primalScale_mul_normPrimalFunctional hr reps hq hR_strict.1 hR_sm,
      hright, rightEndpointDirFunctional_apply]
    have hdir_deriv :
        derivIcc (equalityCurve - rightBoundaryCurve η r₀) 1 = -η := by
      rw [derivIcc_sub equalityCurve_mem_smoothIcc hR_sm ⟨zero_le_one, le_rfl⟩,
        derivIcc_equalityCurve ⟨zero_le_one, le_rfl⟩, derivIcc_rightBoundaryCurve_one η hr₀_01]
      ring
    change primalScale reps q * (derivIcc (equalityCurve - rightBoundaryCurve η r₀) 1 /
      derivIcc q 1) = G_right
    rw [hdir_deriv]
    dsimp [G_right]
    have hq1_ne : derivIcc q 1 ≠ 0 := (refGap_deriv_one_neg hq).ne
    field_simp [hq1_ne]
  rw [primalDeficiency_def] at hgap_eq
  have habs_eq : |reps.U (rightBoundaryCurve η r₀) - reps.U equalityCurve| = G_right := by
    rw [abs_sub_comm, hgap_eq, abs_of_pos hG_pos]
  linarith

/-- Continuity at $E$ excludes both endpoint-slope alternatives $T_{\mathrm{left}}$ and
$T_{\mathrm{right}}$. -/
theorem endpoint_alternatives_excluded (hr : IsLorenzPreferenceRel rel) (reps : AffineReps rel)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    normPrimalFunctional reps q ≠ leftEndpointDirFunctional q ∧
      normPrimalFunctional reps q ≠ rightEndpointDirFunctional q :=
  ⟨normPrimalFunctional_ne_leftEndpoint hr reps hq,
    normPrimalFunctional_ne_rightEndpoint hr reps hq⟩

/-! ### 3. Area Identification on $V$ and on All of $\mathcal{L}$ (Proposition 4 & Theorem 1) -/

/-- Vanishing $c = 0$ of the bilinear compatibility coefficient and identification $T = T_A$ on
$V$. -/
theorem bilinearCoeff_eq_zero_and_normPrimalFunctional_eq_area (hr : IsLorenzPreferenceRel rel)
    (reps : AffineReps rel) {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    bilinearCoeff reps q = 0 ∧ normPrimalFunctional reps q = areaDirFunctional q :=
  eq_areaDirFunctional_of_ne_endpoints hq
    (isNormalizedBilinearDirFunctional_normPrimalFunctional hr reps hq)
    (normPrimalFunctional_ne_leftEndpoint hr reps hq)
    (normPrimalFunctional_ne_rightEndpoint hr reps hq)

/-- Vanishing $c = 0$ of the bilinear compatibility coefficient. -/
theorem bilinearCoeff_eq_zero (hr : IsLorenzPreferenceRel rel) (reps : AffineReps rel)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    bilinearCoeff reps q = 0 :=
  (bilinearCoeff_eq_zero_and_normPrimalFunctional_eq_area hr reps hq).1

/-- Identification $T(h) = A(h) / A(q)$ of the normalized primal functional on $V$. -/
theorem normPrimalFunctional_eq_areaDirFunctional (hr : IsLorenzPreferenceRel rel)
    (reps : AffineReps rel) {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    normPrimalFunctional reps q = areaDirFunctional q :=
  (bilinearCoeff_eq_zero_and_normPrimalFunctional_eq_area hr reps hq).2

/-- Identification $m(h) = A(h) / A(q)$ of the normalized dual functional on $V$. -/
theorem normDualFunctional_eq_areaDirFunctional (hr : IsLorenzPreferenceRel rel)
    (reps : AffineReps rel) {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    normDualFunctional reps q = areaDirFunctional q :=
  (normDualFunctional_eq_normPrimalFunctional hr reps hq).trans
    (normPrimalFunctional_eq_areaDirFunctional hr reps hq)

private theorem smooth_curves_area_representation (hr : IsLorenzPreferenceRel rel)
    (reps : AffineReps rel) {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {L : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain) (hSmooth : L ∈ SmoothIcc) :
    reps.U L - reps.U equalityCurve =
      (primalScale reps q / lorenzArea q) * (lorenzArea L - lorenzArea equalityCurve) := by
  rw [U_sub_equalityCurve_eq_primalScale_mul_normPrimalFunctional hr reps hq hL hSmooth,
    normPrimalFunctional_eq_areaDirFunctional hr reps hq, areaDirFunctional_apply]
  change primalScale reps q * (lorenzArea (L - equalityCurve) / lorenzArea q) = _
  rw [lorenzArea_sub]
  ring

/-- Affine Lorenz-area representation $U(L) = U(E) + \frac{\sigma_U}{A(q)}(A(L) - A(E))$ for every
Lorenz curve $L \in \mathcal{L}$. -/
theorem all_curves_area_representation (hr : IsLorenzPreferenceRel rel) (reps : AffineReps rel)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) {L : C(unitInterval, ℝ)}
    (hL : L ∈ LorenzDomain) :
    reps.U L =
      reps.U equalityCurve +
        (primalScale reps q / lorenzArea q) * (lorenzArea L - lorenzArea equalityCurve) := by
  let c₁ : ℝ := primalScale reps q / lorenzArea q
  have hc₁_pos : 0 < c₁ := div_pos (primalScale_pos hr reps hq) (lorenzArea_refGap_pos hq)
  let R_val : ℝ :=
    reps.U L - reps.U equalityCurve - c₁ * (lorenzArea L - lorenzArea equalityCurve)
  have hR_zero : R_val = 0 := by
    by_contra hne
    have hε : 0 < |R_val| := abs_pos.mpr hne
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      exists_delta_of_continuousOn reps.continuousOn_U hL (half_pos hε)
    let rad : ℝ := min δ ((|R_val| / 2) / c₁)
    have hrad_pos : 0 < rad := lt_min hδ_pos (div_pos (half_pos hε) hc₁_pos)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_norm_bernsteinCurve_sub L).eventually (Iio_mem_nhds hrad_pos))
    let n : ℕ := max N 2
    have hBn_dom : bernsteinCurve n L ∈ LorenzDomain :=
      bernsteinCurve_mem_lorenzDomain hL (le_max_right N 2)
    have hBn_sm : bernsteinCurve n L ∈ SmoothIcc := bernsteinCurve_mem_smoothIcc n L
    have hBn_norm : ‖bernsteinCurve n L - L‖ < rad := hN n (le_max_left N 2)
    have hBn_eq :
        reps.U (bernsteinCurve n L) - reps.U equalityCurve =
          c₁ * (lorenzArea (bernsteinCurve n L) - lorenzArea equalityCurve) :=
      smooth_curves_area_representation hr reps hq hBn_dom hBn_sm
    have hR_diff :
        R_val = (reps.U L - reps.U (bernsteinCurve n L)) +
          c₁ * (lorenzArea (bernsteinCurve n L) - lorenzArea L) := by
      dsimp [R_val]; linarith
    have hU_diff : |reps.U L - reps.U (bernsteinCurve n L)| < |R_val| / 2 := by
      rw [abs_sub_comm]
      exact hδ hBn_dom (lt_of_lt_of_le hBn_norm (min_le_left _ _))
    have hA_diff : c₁ * |lorenzArea (bernsteinCurve n L) - lorenzArea L| < |R_val| / 2 := by
      have h1 : |lorenzArea (bernsteinCurve n L) - lorenzArea L| ≤ ‖bernsteinCurve n L - L‖ :=
        abs_lorenzArea_sub_le (bernsteinCurve n L) L
      have h2 : ‖bernsteinCurve n L - L‖ < (|R_val| / 2) / c₁ :=
        lt_of_lt_of_le hBn_norm (min_le_right _ _)
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 hc₁_pos.le)
        (by rw [mul_comm]; exact (lt_div_iff₀ hc₁_pos).mp h2)
    have htri : |R_val| ≤ |reps.U L - reps.U (bernsteinCurve n L)| +
        c₁ * |lorenzArea (bernsteinCurve n L) - lorenzArea L| := by
      rw [hR_diff]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_of_pos hc₁_pos]
    linarith
  dsimp [R_val, c₁] at hR_zero
  linarith

end EndpointExclusionAndArea

/-- **Affine Lorenz-area characterization**: for any preference relation $r$ on $\mathcal{L}$
satisfying `IsLorenzPreferenceRel r`, there exist constants $c_0 \in \mathbb{R}$ and $c_1 > 0$ such
that $r(L_1, L_2) \iff c_0 + c_1 A(L_2) \le c_0 + c_1 A(L_1)$ for all $L_1, L_2 \in \mathcal{L}$.
-/
theorem lorenz_preference_iff_affine_area {r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop}
    (hr : IsLorenzPreferenceRel r) :
    ∃ (c₀ c₁ : ℝ), 0 < c₁ ∧
      ∀ ⦃L₁ L₂ : C(unitInterval, ℝ)⦄, L₁ ∈ LorenzDomain → L₂ ∈ LorenzDomain →
        (r L₁ L₂ ↔ c₀ + c₁ * lorenzArea L₂ ≤ c₀ + c₁ * lorenzArea L₁) := by
  obtain ⟨reps⟩ := nonempty_affineReps hr
  let q := defaultReferenceGap
  have hq : IsReferenceGap q := isReferenceGap_defaultReferenceGap
  let c₁ : ℝ := primalScale reps q / lorenzArea q
  have hc₁_pos : 0 < c₁ := div_pos (primalScale_pos hr reps hq) (lorenzArea_refGap_pos hq)
  let c₀ : ℝ := reps.U equalityCurve - c₁ * lorenzArea equalityCurve
  refine ⟨c₀, c₁, hc₁_pos, fun L₁ L₂ hL₁ hL₂ ↦ ?_⟩
  have hU₁ : reps.U L₁ = c₀ + c₁ * lorenzArea L₁ := by
    have h := all_curves_area_representation hr reps hq hL₁
    dsimp [c₀, c₁]; linarith
  have hU₂ : reps.U L₂ = c₀ + c₁ * lorenzArea L₂ := by
    have h := all_curves_area_representation hr reps hq hL₂
    dsimp [c₀, c₁]; linarith
  rw [reps.represents_U hL₁ hL₂, hU₁, hU₂]

/-- Equivalent unscaled Lorenz-area and Gini-index characterizations: any preference relation $r$
satisfying `IsLorenzPreferenceRel r` coincides on $\mathcal{L}$ with the Lorenz-area ordering
$A(L_1) \ge A(L_2)$ and equivalently with the opposite Gini-index ordering $J(L_1) \le J(L_2)$. -/
theorem lorenz_preference_iff_lorenzArea_and_giniIndex
    {r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop} (hr : IsLorenzPreferenceRel r)
    {L₁ L₂ : C(unitInterval, ℝ)} (hL₁ : L₁ ∈ LorenzDomain) (hL₂ : L₂ ∈ LorenzDomain) :
    (r L₁ L₂ ↔ lorenzArea L₂ ≤ lorenzArea L₁) ∧ (r L₁ L₂ ↔ giniIndex L₁ ≤ giniIndex L₂) := by
  obtain ⟨c₀, c₁, hc₁_pos, hchar⟩ := lorenz_preference_iff_affine_area hr
  have harea : r L₁ L₂ ↔ lorenzArea L₂ ≤ lorenzArea L₁ := by
    rw [hchar hL₁ hL₂]
    exact ⟨fun h ↦ le_of_mul_le_mul_left (by linarith) hc₁_pos,
      fun h ↦ by linarith [mul_le_mul_of_nonneg_left h hc₁_pos.le]⟩
  exact ⟨harea, harea.trans (giniIndex_le_giniIndex_iff L₁ L₂).symm⟩

/-- Complete rigid characterization of Lorenz-curve preference orderings from primal and dual
mixture structures, combining the positive affine area representation with the equivalent
Lorenz-area and Gini-index orderings on $\mathcal{L}$. -/
theorem direct_gini_characterization {r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop}
    (hr : IsLorenzPreferenceRel r) :
    (∃ (c₀ c₁ : ℝ), 0 < c₁ ∧
      ∀ ⦃L₁ L₂ : C(unitInterval, ℝ)⦄, L₁ ∈ LorenzDomain → L₂ ∈ LorenzDomain →
        (r L₁ L₂ ↔ c₀ + c₁ * lorenzArea L₂ ≤ c₀ + c₁ * lorenzArea L₁)) ∧
      (∀ ⦃L₁ L₂ : C(unitInterval, ℝ)⦄, L₁ ∈ LorenzDomain → L₂ ∈ LorenzDomain →
        (r L₁ L₂ ↔ lorenzArea L₂ ≤ lorenzArea L₁) ∧
          (r L₁ L₂ ↔ giniIndex L₁ ≤ giniIndex L₂)) :=
  ⟨lorenz_preference_iff_affine_area hr,
    fun _ _ hL₁ hL₂ ↦ lorenz_preference_iff_lorenzArea_and_giniIndex hr hL₁ hL₂⟩

/-! ### 4. Converse Satisfaction of Axioms 1–6 and Intended-Domain Non-Vacuity -/

/-- The canonical Lorenz-area preference ordering $L_1 \succsim_A L_2 :\iff A(L_2) \le A(L_1)$. -/
def lorenzAreaOrder (L₁ L₂ : C(unitInterval, ℝ)) : Prop :=
  lorenzArea L₂ ≤ lorenzArea L₁

@[simp, grind =]
theorem lorenzAreaOrder_iff (L₁ L₂ : C(unitInterval, ℝ)) :
    lorenzAreaOrder L₁ L₂ ↔ lorenzArea L₂ ≤ lorenzArea L₁ := Iff.rfl

/-- The canonical Gini-index preference ordering $L_1 \succsim_J L_2 :\iff J(L_1) \le J(L_2)$. -/
def giniOrder (L₁ L₂ : C(unitInterval, ℝ)) : Prop :=
  giniIndex L₁ ≤ giniIndex L₂

@[simp, grind =]
theorem giniOrder_iff (L₁ L₂ : C(unitInterval, ℝ)) :
    giniOrder L₁ L₂ ↔ giniIndex L₁ ≤ giniIndex L₂ := Iff.rfl

theorem giniOrder_eq_lorenzAreaOrder : giniOrder = lorenzAreaOrder := by
  ext L₁ L₂
  exact giniIndex_le_giniIndex_iff L₁ L₂

private theorem extendIcc_mem_Ioo_of_invertible {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    extendIcc f u ∈ Set.Ioo (0 : ℝ) 1 := by
  let u₀ : unitInterval := ⟨u, ⟨hu.1.le, hu.2.le⟩⟩
  have h0 : (0 : unitInterval) < u₀ := Subtype.coe_lt_coe.mp hu.1
  have h1 : u₀ < (1 : unitInterval) := Subtype.coe_lt_coe.mp hu.2
  rw [extendIcc_of_mem f ⟨hu.1.le, hu.2.le⟩]
  exact ⟨lt_of_eq_of_lt hf.1.symm (hf.2.2 h0), lt_of_lt_of_eq (hf.2.2 h1) hf.2.1⟩

/-- Horizontal-slice area complementarity $A(f) = 1 - A(f^{-1})$ for any strictly increasing
continuous bijection $f \in C([0, 1])$ fixing $0$ and $1$. -/
theorem lorenzArea_eq_one_sub_lorenzArea_curveInv {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) :
    lorenzArea f = 1 - lorenzArea (curveInv f) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let F := curveInv f
  have hinvF : F 0 = 0 ∧ F 1 = 1 ∧ StrictMono F := invertible_curveInv hf
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ extendIcc f p.1}
  let K : ℝ × ℝ → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_snd ((continuous_extendIcc f).measurable.comp measurable_fst)
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) :=
    aestronglyMeasurable_const.indicator hS_meas
  have hK_nonneg : ∀ p : ℝ × ℝ, 0 ≤ K p :=
    fun p ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p
  have h_slice_u : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun t ↦ K (u, t)) μ ∧ ∫ t, K (u, t) ∂μ = extendIcc f u := by
    intro u hu
    have hfu := extendIcc_mem_Ioo_of_invertible hf hu
    have h_eq_on : Set.EqOn (fun t ↦ K (u, t))
        ((Set.Ioc 0 (extendIcc f u)).indicator (fun _ ↦ (1 : ℝ))) (Set.Ioo 0 1) := by
      intro t ht
      simp only [K, S, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioc]
      by_cases htle : t ≤ extendIcc f u
      · have hm : 0 < t ∧ t ≤ extendIcc f u := ⟨ht.1, htle⟩
        simp [htle, hm]
      · simp [htle]
    have hint : Integrable (fun t ↦ K (u, t)) μ :=
      ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).indicator measurableSet_Ioc).congr_fun
        h_eq_on.symm measurableSet_Ioo
    have hsub_u : Set.Ioc 0 (extendIcc f u) ⊆ Set.Ioo (0 : ℝ) 1 :=
      fun x hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 hfu.2⟩
    have hint_val : ∫ t, K (u, t) ∂μ = extendIcc f u := by
      dsimp [μ]
      rw [setIntegral_congr_fun measurableSet_Ioo h_eq_on,
        setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_self_of_subset_right hsub_u]
      simp [hfu.1.le]
    exact ⟨hint, hint_val⟩
  have hf_int : Integrable (extendIcc f) μ :=
    (intervalIntegrable_extendIcc f 0 1).1.mono_set Set.Ioo_subset_Ioc_self
  have hK_int : Integrable K (μ.prod μ) := by
    rw [integrable_prod_iff hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact (h_slice_u u hu).1
    · refine hf_int.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [← (h_slice_u u hu).2]
      exact integral_congr_ae (Eventually.of_forall fun t ↦
        (Real.norm_of_nonneg (hK_nonneg (u, t))).symm)
  have h_slice_t : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∫ u, K (u, t) ∂μ = 1 - extendIcc F t := by
    intro t ht
    have hFt := extendIcc_mem_Ioo_of_invertible hinvF ht
    have hfFt : extendIcc f (extendIcc F t) = t :=
      extendIcc_extendIcc_curveInv hf ⟨ht.1.le, ht.2.le⟩
    have hmonof := strictMonoOn_extendIcc hf.2.2
    have h_eq_on : Set.EqOn (fun u ↦ K (u, t))
        ((Set.Ico (extendIcc F t) 1).indicator (fun _ ↦ (1 : ℝ))) (Set.Ioo 0 1) := by
      intro u hu
      have hiff : t ≤ extendIcc f u ↔ extendIcc F t ≤ u := by
        nth_rw 1 [← hfFt]
        exact hmonof.le_iff_le ⟨hFt.1.le, hFt.2.le⟩ ⟨hu.1.le, hu.2.le⟩
      simp only [K, S, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ico]
      by_cases htle : t ≤ extendIcc f u
      · have hm : extendIcc F t ≤ u ∧ u < 1 := ⟨hiff.mp htle, hu.2⟩
        simp [htle, hm]
      · have hnot : ¬(extendIcc F t ≤ u ∧ u < 1) := fun hm ↦ htle (hiff.mpr hm.1)
        simp [htle, hnot]
    have hsub_t : Set.Ico (extendIcc F t) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
      fun x hx ↦ ⟨lt_of_lt_of_le hFt.1 hx.1, hx.2⟩
    dsimp [μ]
    rw [setIntegral_congr_fun measurableSet_Ioo h_eq_on,
      setIntegral_indicator measurableSet_Ico,
      Set.inter_eq_self_of_subset_right hsub_t]
    simp [hFt.2.le]
  have hswap := integral_integral_swap (μ := μ) (ν := μ) (f := fun u t ↦ K (u, t)) hK_int
  have hlhs : ∫ u, (∫ t, K (u, t) ∂μ) ∂μ = lorenzArea f := by
    rw [lorenzArea_def, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ (h_slice_u u hu).2
  have hrhs : ∫ t, (∫ u, K (u, t) ∂μ) ∂μ = 1 - lorenzArea F := by
    have hdiff : ∫ t in (0 : ℝ)..1, (1 - extendIcc F t) = 1 - lorenzArea F := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
          (intervalIntegrable_extendIcc F 0 1),
        intervalIntegral.integral_const, ← lorenzArea_def]
      simp
    rw [← hdiff, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ h_slice_t t ht
  exact hlhs.symm.trans (hswap.trans hrhs)

/-- Area complementarity $A(L) = 1 - A(L^{-1})$ on the strictly increasing Lorenz domain
$\mathcal{L}^\uparrow$. -/
theorem lorenzArea_curveInv {L : C(unitInterval, ℝ)} (hL : L ∈ StrictLorenzDomain) :
    lorenzArea L = 1 - lorenzArea (curveInv L) :=
  lorenzArea_eq_one_sub_lorenzArea_curveInv (invertible_of_mem_strictLorenzDomain hL)

/-- Dual-mixture affinity $A(L \oplus_\lambda N) = \lambda A(L) + (1 - \lambda) A(N)$ of the Lorenz
area functional on $\mathcal{L}^\uparrow$. -/
theorem lorenzArea_dualMixture {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    {L N : C(unitInterval, ℝ)} (hL : L ∈ StrictLorenzDomain) (hN : N ∈ StrictLorenzDomain) :
    lorenzArea (dualMixture l L N) = l * lorenzArea L + (1 - l) * lorenzArea N := by
  rw [lorenzArea_curveInv (dualMixture_mem_strictLorenzDomain hl hL hN),
    curveInv_dualMixture hl hL hN, lorenzArea_primalMixture, lorenzArea_curveInv hL,
    lorenzArea_curveInv hN]
  ring

/-- Joint intended-domain non-vacuity and converse verification: the Lorenz-area ordering
`lorenzAreaOrder` satisfies all six preference axioms (`IsLorenzPreferenceRel`). -/
theorem isLorenzPreferenceRel_lorenzAreaOrder : IsLorenzPreferenceRel lorenzAreaOrder where
  completePreorder :=
    ⟨fun _ _ _ _ ↦ (le_total (lorenzArea _) (lorenzArea _)).symm,
      fun _ _ _ _ _ _ hLM hMN ↦ le_trans hMN hLM⟩
  primalIndependence L M N _ _ _ l hl := by
    rw [lorenzAreaOrder_iff, lorenzAreaOrder_iff, lorenzArea_primalMixture,
      lorenzArea_primalMixture]
    exact ⟨fun h ↦ by linarith [mul_le_mul_of_nonneg_left h hl.1.le],
      fun h ↦ le_of_mul_le_mul_left (by linarith) hl.1⟩
  uniformContinuity :=
    isClosed_le (continuous_lorenzArea.comp (continuous_subtype_val.comp continuous_snd))
      (continuous_lorenzArea.comp (continuous_subtype_val.comp continuous_fst))
  weakDominance L M _ _ hLM :=
    intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_extendIcc M 0 1)
      (intervalIntegrable_extendIcc L 0 1) fun x hx ↦ by
        rw [extendIcc_of_mem M hx, extendIcc_of_mem L hx]; exact hLM ⟨x, hx⟩
  nontriviality := by
    let M := equalityCurve - (1 / 2 : ℝ) • defaultReferenceGap
    have hM_strict : M ∈ StrictLorenzDomain :=
      equalityCurve_sub_smul_refGap_mem_strictLorenzDomain isReferenceGap_defaultReferenceGap
        ⟨by norm_num, by norm_num⟩
    have hstrict : StrictRel lorenzAreaOrder equalityCurve M := by
      rw [strictRel_iff, lorenzAreaOrder_iff, lorenzAreaOrder_iff]
      have hA_M : lorenzArea M = 5 / 12 := by
        dsimp [M]
        rw [lorenzArea_sub, lorenzArea_equalityCurve, lorenzArea_smul,
          lorenzArea_defaultReferenceGap]
        norm_num
      rw [hA_M, lorenzArea_equalityCurve]
      norm_num
    exact ⟨⟨equalityCurve, equalityCurve_mem_lorenzDomain, M, hM_strict.1, hstrict⟩,
      ⟨equalityCurve, equalityCurve_mem_strictLorenzDomain, M, hM_strict, hstrict⟩⟩
  dualIndependence L M N hL hM hN l hl := by
    have hl_Icc : l ∈ Set.Icc (0 : ℝ) 1 := ⟨hl.1.le, hl.2.le⟩
    rw [lorenzAreaOrder_iff, lorenzAreaOrder_iff, lorenzArea_dualMixture hl_Icc hL hN,
      lorenzArea_dualMixture hl_Icc hM hN]
    exact ⟨fun h ↦ by linarith [mul_le_mul_of_nonneg_left h hl.1.le],
      fun h ↦ le_of_mul_le_mul_left (by linarith) hl.1⟩

/-- The Gini-index ordering `giniOrder` satisfies all six preference axioms
(`IsLorenzPreferenceRel`). -/
theorem isLorenzPreferenceRel_giniOrder : IsLorenzPreferenceRel giniOrder :=
  giniOrder_eq_lorenzAreaOrder ▸ isLorenzPreferenceRel_lorenzAreaOrder

/-- Necessity and sufficiency of the Lorenz-area ordering on $\mathcal{L}$: a binary relation $r$
satisfies `IsLorenzPreferenceRel r` if and only if $r(L_1, L_2) \iff A(L_2) \le A(L_1)$ for all
$L_1, L_2 \in \mathcal{L}$. -/
theorem isLorenzPreferenceRel_iff_lorenzArea
    (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) :
    IsLorenzPreferenceRel r ↔
      ∀ ⦃L₁ L₂ : C(unitInterval, ℝ)⦄, L₁ ∈ LorenzDomain → L₂ ∈ LorenzDomain →
        (r L₁ L₂ ↔ lorenzArea L₂ ≤ lorenzArea L₁) := by
  refine ⟨fun hr _ _ hL₁ hL₂ ↦
      (lorenz_preference_iff_lorenzArea_and_giniIndex hr hL₁ hL₂).1,
    fun heq ↦ ?_⟩
  have hA := isLorenzPreferenceRel_lorenzAreaOrder
  have hStrict_eq : ∀ ⦃L M : C(unitInterval, ℝ)⦄, L ∈ LorenzDomain → M ∈ LorenzDomain →
      (StrictRel r L M ↔ StrictRel lorenzAreaOrder L M) :=
    fun _ _ hL hM ↦ by rw [strictRel_iff, strictRel_iff, heq hL hM, heq hM hL]; rfl
  refine
    { completePreorder :=
        ⟨fun _ _ hL hM ↦ by
            rw [heq hL hM, heq hM hL]; exact hA.completePreorder.1 hL hM,
          fun _ _ _ hL hM hN hLM hMN ↦
            (heq hL hN).mpr (hA.completePreorder.2 hL hM hN
              ((heq hL hM).mp hLM) ((heq hM hN).mp hMN))⟩
      primalIndependence := fun _ _ _ hL hM hN _ hl ↦ by
        have hl_Icc : _ ∈ Set.Icc (0 : ℝ) 1 := ⟨hl.1.le, hl.2.le⟩
        rw [heq hL hM,
          heq (primalMixture_mem_lorenzDomain hl_Icc hL hN)
            (primalMixture_mem_lorenzDomain hl_Icc hM hN)]
        exact hA.primalIndependence hL hM hN hl
      uniformContinuity := by
        have hset : {p : LorenzDomain × LorenzDomain | r p.1.1 p.2.1} =
            {p : LorenzDomain × LorenzDomain | lorenzAreaOrder p.1.1 p.2.1} := by
          ext p; exact heq p.1.2 p.2.2
        change IsClosed {p : LorenzDomain × LorenzDomain | r p.1.1 p.2.1}
        rw [hset]
        exact hA.uniformContinuity
      weakDominance := fun _ _ hL hM hLM ↦
        (heq hL hM).mpr (hA.weakDominance hL hM hLM)
      nontriviality := by
        obtain ⟨⟨L₁, hL₁, M₁, hM₁, hs₁⟩, ⟨L₂, hL₂, M₂, hM₂, hs₂⟩⟩ := hA.nontriviality
        exact ⟨⟨L₁, hL₁, M₁, hM₁, (hStrict_eq hL₁ hM₁).mpr hs₁⟩,
          ⟨L₂, hL₂, M₂, hM₂, (hStrict_eq hL₂.1 hM₂.1).mpr hs₂⟩⟩
      dualIndependence := fun _ _ _ hL hM hN _ hl ↦ by
        have hl_Icc : _ ∈ Set.Icc (0 : ℝ) 1 := ⟨hl.1.le, hl.2.le⟩
        rw [heq hL.1 hM.1,
          heq (dualMixture_mem_strictLorenzDomain hl_Icc hL hN).1
            (dualMixture_mem_strictLorenzDomain hl_Icc hM hN).1]
        exact hA.dualIndependence hL hM hN hl }

/-- Necessity and sufficiency of the Gini-index ordering on $\mathcal{L}$: a binary relation $r$
satisfies `IsLorenzPreferenceRel r` if and only if $r(L_1, L_2) \iff J(L_1) \le J(L_2)$ for all
$L_1, L_2 \in \mathcal{L}$. -/
theorem isLorenzPreferenceRel_iff_giniIndex
    (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) :
    IsLorenzPreferenceRel r ↔
      ∀ ⦃L₁ L₂ : C(unitInterval, ℝ)⦄, L₁ ∈ LorenzDomain → L₂ ∈ LorenzDomain →
        (r L₁ L₂ ↔ giniIndex L₁ ≤ giniIndex L₂) := by
  rw [isLorenzPreferenceRel_iff_lorenzArea]
  refine forall₄_congr fun L₁ L₂ _ _ ↦ ?_
  rw [giniIndex_le_giniIndex_iff]

end Papers.arxiv_2610_40312
