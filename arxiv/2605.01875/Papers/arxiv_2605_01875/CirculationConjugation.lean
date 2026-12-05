module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov, "Hardy Criticality in
   Axisymmetric Swirl", arXiv:2605.01875, https://arxiv.org/abs/2605.01875. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01875.Defs
public import Papers.arxiv_2605_01875.WeightedCalculus
public import Papers.arxiv_2605_01875.DiffusionIdentity

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Conjugation to Weighted Circulation Energies and Cancellation Endpoint

Conjugation between power-weighted swirl-rate energies $Z_{\alpha, p}[F] = \int |F|^p\,d\mu_\alpha$
and weighted circulation energies $\int |\Gamma|^p\,d\mu_\beta$ under $\Gamma = r^2 F$ and
$\beta = \alpha - 2p$, for all $p > 1$ (including $1 < p < 2$) and arbitrary
$\alpha \in \mathbb{R}$, proved entirely under standard Lean axioms. Establishes the
weighted circulation energy identity, its exact term-by-term equivalence with the swirl-rate
energy identity, the characterization of radial-strain cancellation at $\beta = 1$
($\alpha = 2p + 1$), and the endpoint identification with the classical physical-space $L^p$
circulation dissipation identity.

## Main declarations

* `Papers.arxiv_2605_01875.swirlEnergy_eq_circulationEnergy`,
  `Papers.arxiv_2605_01875.halfPower_swirlCirculation_apply`,
  `Papers.arxiv_2605_01875.integral_radialStrain_circulation_eq`,
  `Papers.arxiv_2605_01875.integral_halfPower_sq_circulation_eq`:
  algebraic conjugation of weighted moments and half-power amplitudes under $\Gamma = r^2 F$.
* `Papers.arxiv_2605_01875.integral_partialRho_circulation_halfPower_sq`,
  `Papers.arxiv_2605_01875.integral_partialZ_circulation_halfPower_sq`,
  `Papers.arxiv_2605_01875.circulation_dissipation_conjugate`:
  radial, axial, and full dissipation-form conjugation for all $p > 1$ via the almost-everywhere
  half-power derivative identity and radial integration by parts.
* `Papers.arxiv_2605_01875.hasDerivAt_swirlEnergy_circ`,
  `Papers.arxiv_2605_01875.tendsto_circulation_boundary_iff_swirl`,
  `Papers.arxiv_2605_01875.tendsto_circulation_boundary_of_swirl`:
  Leibniz time differentiation of weighted $L^p$ energies and axis boundary vanishing of
  $|\Gamma|^p r^{\beta - 1}$ for $\Gamma = r^2 F$ even when $\beta \le 1$.
* `Papers.arxiv_2605_01875.circulation_weighted_energy_identity`,
  `Papers.arxiv_2605_01875.circulation_weighted_energy_equiv_swirl`,
  `Papers.arxiv_2605_01875.circulation_strain_coeff_eq_zero_iff`,
  `Papers.arxiv_2605_01875.circulation_weight_eq_one_iff`,
  `Papers.arxiv_2605_01875.circulation_strain_coeff_swirl_eq_zero_iff`:
  weighted circulation energy identity, exact equivalence with the swirl-rate identity, and
  strain-cancellation characterization at $\beta = 1$ ($\alpha = 2p + 1$).
* `Papers.arxiv_2605_01875.circulation_endpoint_energy_conjugate`,
  `Papers.arxiv_2605_01875.circulation_endpoint_radial_grad_conjugate`,
  `Papers.arxiv_2605_01875.circulation_endpoint_diss_conjugate`,
  `Papers.arxiv_2605_01875.circulation_endpoint_Lp_identity`,
  `Papers.arxiv_2605_01875.circulation_endpoint_Lp_equiv_swirl`,
  `Papers.arxiv_2605_01875.circulation_endpoint_Lp_identity_of_swirl`:
  endpoint energy and dissipation conjugation at $\alpha = 2p + 1$ ($\beta = 1$) and the classical
  $L^p$ circulation identity.
* `Papers.arxiv_2605_01875.circulation_endpoint_quadratic`,
  `Papers.arxiv_2605_01875.tendsto_cancellation_weight_at_one`:
  quadratic $L^2$ specialization ($\alpha = 5$) and formal limit $2p + 1 \to 3$ as $p \downarrow 1$.

## Source correspondence

* `main.tex` (`arXiv:2605.01875`):
  * Section 4, equation `\eqref{eq:general-energy-conjugate}`:
    `swirlEnergy_eq_circulationEnergy`.
  * Section 4, Theorem 4.1 (`\label{thm:Gammaweighted}`, `\eqref{eq:Gammaweighted-general}`):
    `circulation_dissipation_conjugate`, `tendsto_circulation_boundary_of_swirl`,
    `circulation_weighted_energy_identity`, `circulation_weighted_energy_equiv_swirl`,
    `circulation_strain_coeff_eq_zero_iff`, `circulation_weight_eq_one_iff`,
    `circulation_strain_coeff_swirl_eq_zero_iff`.
  * Section 5, Theorem 5.1 (`\label{thm:circulationendpoint}`, `\eqref{eq:energy-conjugate}`,
    `\eqref{eq:diss-conjugate}`, `\eqref{eq:GammaLp}`):
    `circulation_endpoint_energy_conjugate`, `circulation_endpoint_radial_grad_conjugate`,
    `circulation_endpoint_diss_conjugate`, `circulation_endpoint_Lp_identity`,
    `circulation_endpoint_Lp_equiv_swirl`, `circulation_endpoint_Lp_identity_of_swirl`.
  * Section 5, Remark 5.2: `circulation_endpoint_quadratic`,
    `tendsto_cancellation_weight_at_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.PDE Topology
open scoped ContDiff ENNReal

namespace Papers.arxiv_2605_01875

/-! ### 1. Energy and moment conjugation under $\Gamma = r^2 F$ -/

private lemma abs_swirlCirculation_rpow {p : ℝ} (F : ℝ × ℝ → ℝ) {q : ℝ × ℝ}
    (hq : q ∈ meridionalHalfPlane) :
    |swirlCirculation F q| ^ p = q.1 ^ (2 * p) * |F q| ^ p := by
  have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
  rw [swirlCirculation_apply, abs_mul, abs_of_nonneg (sq_nonneg q.1),
    Real.mul_rpow (sq_nonneg q.1) (abs_nonneg (F q)), ← Real.rpow_natCast q.1 2,
    ← Real.rpow_mul hr.le]
  congr 2

private lemma abs_swirlCirculation_rpow_mul {α p : ℝ} (F : ℝ × ℝ → ℝ) {q : ℝ × ℝ}
    (hq : q ∈ meridionalHalfPlane) :
    |swirlCirculation F q| ^ p * q.1 ^ (α - 2 * p) = |F q| ^ p * q.1 ^ α := by
  have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
  rw [abs_swirlCirculation_rpow F hq]
  calc q.1 ^ (2 * p) * |F q| ^ p * q.1 ^ (α - 2 * p)
      = |F q| ^ p * (q.1 ^ (2 * p) * q.1 ^ (α - 2 * p)) := by ring
    _ = |F q| ^ p * q.1 ^ (2 * p + (α - 2 * p)) := by rw [← Real.rpow_add hr]
    _ = |F q| ^ p * q.1 ^ α := by congr 2; ring

/-- Power-weighted energy conjugation under $\Gamma = r^2 F$ and $\beta = \alpha - 2p$:
$\int |F|^p\,d\mu_\alpha = \int |\Gamma|^p\,d\mu_{\alpha - 2p}$. -/
theorem swirlEnergy_eq_circulationEnergy {α p : ℝ} (F : ℝ × ℝ → ℝ) :
    swirlEnergy α p F = swirlEnergy (α - 2 * p) p (swirlCirculation F) := by
  rw [swirlEnergy_def, swirlEnergy_def, integral_meridionalMeasure_eq,
    integral_meridionalMeasure_eq]
  exact setIntegral_congr_fun measurableSet_meridionalHalfPlane fun q hq ↦
    (abs_swirlCirculation_rpow_mul F hq).symm

/-- Pointwise conjugation of half-power amplitudes on the meridional half-plane:
$|\Gamma(q)|^{p/2} = r^p |F(q)|^{p/2}$ for $\Gamma = r^2 F$. -/
theorem halfPower_swirlCirculation_apply {p : ℝ} {F : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hq : q ∈ meridionalHalfPlane) :
    halfPower p (swirlCirculation F) q = q.1 ^ p * halfPower p F q := by
  rw [halfPower_apply, halfPower_apply, abs_swirlCirculation_rpow F hq,
    show 2 * (p / 2) = p by ring]

/-- Conjugation of the radial-strain moment under $\Gamma = r^2 F$ and $\beta = \alpha - 2p$:
$\int U |\Gamma|^p\,d\mu_{\alpha - 2p} = \int U |F|^p\,d\mu_\alpha$. -/
theorem integral_radialStrain_circulation_eq {α p : ℝ} (uR F : ℝ × ℝ → ℝ) :
    ∫ q, radialStrain uR q * |swirlCirculation F q| ^ p ∂(meridionalMeasure (α - 2 * p)) =
      ∫ q, radialStrain uR q * |F q| ^ p ∂(meridionalMeasure α) := by
  rw [integral_meridionalMeasure_eq, integral_meridionalMeasure_eq]
  refine setIntegral_congr_fun measurableSet_meridionalHalfPlane fun q hq ↦ ?_
  rw [mul_assoc, abs_swirlCirculation_rpow_mul F hq, ← mul_assoc]

/-- Conjugation of the lower-order half-power mass integral under $\Gamma = r^2 F$:
$\int |\Gamma|^{p}\,d\mu_{\alpha - 2p - 2} = \int |F|^p\,d\mu_{\alpha - 2}$. -/
theorem integral_halfPower_sq_circulation_eq {α p : ℝ} (F : ℝ × ℝ → ℝ) :
    ∫ q, halfPower p (swirlCirculation F) q ^ 2 ∂(meridionalMeasure (α - 2 * p - 2)) =
      ∫ q, halfPower p F q ^ 2 ∂(meridionalMeasure (α - 2)) := by
  rw [integral_meridionalMeasure_eq, integral_meridionalMeasure_eq]
  refine setIntegral_congr_fun measurableSet_meridionalHalfPlane fun q hq ↦ ?_
  rw [halfPower_sq, halfPower_sq, show α - 2 * p - 2 = (α - 2) - 2 * p by ring]
  exact abs_swirlCirculation_rpow_mul (α := α - 2) F hq

/-! ### 2. General gradient and dissipation conjugation for all $p > 1$ -/

private lemma abs_rpow_sub_two_mul_abs_eq {p : ℝ} (hp : 1 < p) (s : ℝ) :
    |(|s| ^ (p - 2) * s)| = |s| ^ (p - 1) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · have hpos : 0 < |s| := abs_pos.mpr hs
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le (p - 2))]
    conv_lhs => arg 2; rw [← Real.rpow_one |s|]
    rw [← Real.rpow_add hpos]
    congr 1; ring

private lemma abs_rpow_sub_two_mul_self_eq {p : ℝ} (hp : 1 < p) (s : ℝ) :
    |s| ^ (p - 2) * s * s = |s| ^ p := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · have hpos : 0 < |s| := abs_pos.mpr hs
    calc |s| ^ (p - 2) * s * s = |s| ^ (p - 2) * |s| ^ (2 : ℝ) := by
          rw [Real.rpow_two, sq_abs]; ring
      _ = |s| ^ (p - 2 + 2) := (Real.rpow_add hpos (p - 2) 2).symm
      _ = |s| ^ p := by congr 1; ring

private lemma continuous_abs_rpow_sub_two_mul {p : ℝ} (hp : 1 < p) :
    Continuous (fun s : ℝ ↦ |s| ^ (p - 2) * s) := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases eq_or_ne s 0 with rfl | hs
  · rw [ContinuousAt, mul_zero]
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hlim : Tendsto (fun x : ℝ ↦ |x| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ |x| ^ (p - 1)) 0 :=
        continuous_abs.continuousAt.rpow_const (Or.inr hp1.le)
      simpa [abs_zero, Real.zero_rpow hp1.ne'] using hc.tendsto
    exact squeeze_zero_norm (fun x ↦ by
      rw [Real.norm_eq_abs, abs_rpow_sub_two_mul_abs_eq hp]) hlim
  · exact (continuous_abs.continuousAt.rpow_const (Or.inl (abs_ne_zero.mpr hs))).mul
      continuousAt_id

private lemma hasDerivAt_abs_rpow_loc {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ p) (p * (|s| ^ (p - 2) * s)) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hneg : (fun x : ℝ ↦ |x| ^ p) =ᶠ[𝓝 s] fun x ↦ (-x) ^ p :=
      Filter.eventually_of_mem (Iio_mem_nhds hs) fun x hx ↦ by dsimp only; rw [abs_of_neg hx]
    have hd := (Real.hasDerivAt_rpow_const (x := -s) (p := p)
      (Or.inl (neg_pos.mpr hs).ne')).comp s (hasDerivAt_id s).neg
    refine (hd.congr_of_eventuallyEq hneg).congr_deriv ?_
    rw [abs_of_neg hs, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add (neg_pos.mpr hs),
      Real.rpow_one]
    ring
  · rw [mul_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ |t| ^ (p - 1)) 0 :=
        continuous_abs.continuousAt.rpow_const (Or.inr hp1.le)
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
      rwa [abs_zero, Real.zero_rpow hp1.ne'] at ht
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have ht_pos : 0 < |t| := abs_pos.mpr ht
    rw [zero_add, abs_zero, Real.zero_rpow (by linarith : p ≠ 0), sub_zero, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg ht_pos.le p),
      ← Real.rpow_neg_one |t|, ← Real.rpow_add ht_pos, show -1 + p = p - 1 by ring]
  · have hpos : (fun x : ℝ ↦ |x| ^ p) =ᶠ[𝓝 s] fun x ↦ x ^ p :=
      Filter.eventually_of_mem (Ioi_mem_nhds hs) fun x hx ↦ by dsimp only; rw [abs_of_pos hx]
    have hd := Real.hasDerivAt_rpow_const (x := s) (p := p) (Or.inl hs.ne')
    refine (hd.congr_of_eventuallyEq hpos).congr_deriv ?_
    rw [abs_of_pos hs, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hs, Real.rpow_one]

private lemma hasDerivAt_halfPower_of_zero_deriv_zero_loc {p x₀ : ℝ} (hp : 1 < p) {g : ℝ → ℝ}
    (hg : ContDiffAt ℝ 2 g x₀) (hg0 : g x₀ = 0) (hdg0 : deriv g x₀ = 0) :
    HasDerivAt (fun x : ℝ ↦ |g x| ^ (p / 2)) 0 x₀ := by
  have hg1 : ContDiffAt ℝ 1 (deriv g) x₀ :=
    ((hg.fderiv_right (m := 1) (by norm_num)).continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hdg_diff : DifferentiableAt ℝ (deriv g) x₀ := hg1.differentiableAt one_ne_zero
  let M : ℝ := |deriv (deriv g) x₀| + 1
  have hM_pos : 0 < M := by positivity
  have hdg_bound : ∀ᶠ y in 𝓝 x₀, |deriv g y| ≤ M * |y - x₀| := by
    have ho := (hasDerivAt_iff_isLittleO.mp hdg_diff.hasDerivAt).bound zero_lt_one
    filter_upwards [ho] with y hy
    rw [hdg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, one_mul, smul_eq_mul] at hy
    have htri := abs_sub_abs_le_abs_sub (deriv g y) ((y - x₀) * deriv (deriv g) x₀)
    rw [abs_mul] at htri
    dsimp only [M]
    nlinarith [abs_nonneg (y - x₀), abs_nonneg (deriv (deriv g) x₀)]
  have hg_diff_ev : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp : (2 : ℕ∞ω) ≠ (∞ : ℕ∞ω))).mono fun y hy ↦
      hy.differentiableAt (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hg_diff_ev.and hdg_bound)
  have hquad : ∀ y ∈ Metric.ball x₀ δ, |g y| ≤ M * |y - x₀| ^ 2 := by
    intro y hy
    have hy_lt : |y - x₀| < δ := by rwa [Metric.mem_ball, Real.dist_eq] at hy
    have hsub : Metric.closedBall x₀ |y - x₀| ⊆ Metric.ball x₀ δ := fun c hc ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq] at hc
      rw [Metric.mem_ball, Real.dist_eq]
      exact hc.trans_lt hy_lt
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (f := g) (C := M * |y - x₀|) (s := Metric.closedBall x₀ |y - x₀|)
      (fun c hc ↦ (hball (hsub hc)).1)
      (fun c hc ↦ by
        rw [Real.norm_eq_abs]
        have hcb := (hball (hsub hc)).2
        rw [Metric.mem_closedBall, Real.dist_eq] at hc
        exact hcb.trans (mul_le_mul_of_nonneg_left hc hM_pos.le))
      (convex_closedBall x₀ |y - x₀|) (Metric.mem_closedBall_self (abs_nonneg _))
      (by rw [Metric.mem_closedBall, Real.dist_eq])
    rw [hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    linarith [show M * |y - x₀| * |y - x₀| = M * |y - x₀| ^ 2 by ring]
  rw [hasDerivAt_iff_tendsto_slope]
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hlim : Tendsto (fun y : ℝ ↦ M ^ (p / 2) * |y - x₀| ^ (p - 1)) (𝓝[≠] x₀) (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℝ ↦ M ^ (p / 2) * |y - x₀| ^ (p - 1)) x₀ :=
      continuousAt_const.mul
        ((continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.rpow_const
          (Or.inr hp1.le))
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({x₀} : Set ℝ)ᶜ))
    rwa [sub_self, abs_zero, Real.zero_rpow hp1.ne', mul_zero] at ht
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hδ),
    self_mem_nhdsWithin] with y hy (hyx : y ≠ x₀)
  have hsub_pos : 0 < |y - x₀| := abs_pos.mpr (sub_ne_zero.mpr hyx)
  have hrp : |g y| ^ (p / 2) ≤ M ^ (p / 2) * |y - x₀| ^ p := calc
    |g y| ^ (p / 2) ≤ (M * |y - x₀| ^ 2) ^ (p / 2) :=
        Real.rpow_le_rpow (abs_nonneg _) (hquad y hy) (by linarith)
    _ = M ^ (p / 2) * |y - x₀| ^ p := by
        rw [Real.mul_rpow hM_pos.le (sq_nonneg _), ← Real.rpow_natCast |y - x₀| 2,
          ← Real.rpow_mul hsub_pos.le]
        congr 2; push_cast; ring
  rw [slope_def_field, hg0, abs_zero, Real.zero_rpow (by linarith : p / 2 ≠ 0), sub_zero,
    Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc |g y| ^ (p / 2) / |y - x₀| ≤ (M ^ (p / 2) * |y - x₀| ^ p) / |y - x₀| :=
        div_le_div_of_nonneg_right hrp hsub_pos.le
    _ = M ^ (p / 2) * |y - x₀| ^ (p - 1) := by
        rw [mul_div_assoc, ← Real.rpow_sub_one hsub_pos.ne']

private lemma ae_halfPower_slices {p : ℝ} (hp : 1 < p) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F meridionalHalfPlane) :
    ∀ᵐ q ∂(volume.restrict meridionalHalfPlane),
      HasDerivAt (fun r ↦ halfPower p F (r, q.2)) (partialRho (halfPower p F) q) q.1 ∧
      HasDerivAt (fun z ↦ halfPower p F (q.1, z)) (partialZ (halfPower p F) q) q.2 ∧
      partialRho (halfPower p F) q ^ 2 = (p ^ 2 / 4) * |F q| ^ (p - 2) * partialRho F q ^ 2 ∧
      partialZ (halfPower p F) q ^ 2 = (p ^ 2 / 4) * |F q| ^ (p - 2) * partialZ F q ^ 2 := by
  filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane,
    ae_ne_zero_or_gradSq2D_eq_zero hF] with q hq hcase
  have hFq_cd : ContDiffAt ℝ 2 F q := hF.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq)
  have hFq_diff : DifferentiableAt ℝ F q := hFq_cd.differentiableAt (by norm_num)
  have hhp_r : (fun r ↦ halfPower p F (r, q.2)) = (fun x : ℝ ↦ |x| ^ (p / 2)) ∘
      fun r ↦ F (r, q.2) := funext fun r ↦ halfPower_apply p F (r, q.2)
  have hhp_z : (fun z ↦ halfPower p F (q.1, z)) = (fun x : ℝ ↦ |x| ^ (p / 2)) ∘
      fun z ↦ F (q.1, z) := funext fun z ↦ halfPower_apply p F (q.1, z)
  by_cases hFq0 : F q = 0
  · have hsum0 : partialRho F q ^ 2 + partialZ F q ^ 2 = 0 := by
      rw [← gradSq2D_apply]; exact hcase.resolve_left (not_not.mpr hFq0)
    have hFr0 : partialRho F q = 0 := by
      nlinarith [sq_nonneg (partialRho F q), sq_nonneg (partialZ F q)]
    have hFz0 : partialZ F q = 0 := by
      nlinarith [sq_nonneg (partialRho F q), sq_nonneg (partialZ F q)]
    have hdr0 : HasDerivAt (fun r ↦ halfPower p F (r, q.2)) 0 q.1 := hhp_r ▸
      hasDerivAt_halfPower_of_zero_deriv_zero_loc hp
        (hFq_cd.comp q.1 (contDiffAt_id.prodMk contDiffAt_const)) hFq0
        (by rwa [partialRho_def] at hFr0)
    have hdz0 : HasDerivAt (fun z ↦ halfPower p F (q.1, z)) 0 q.2 := hhp_z ▸
      hasDerivAt_halfPower_of_zero_deriv_zero_loc hp
        (hFq_cd.comp q.2 (contDiffAt_const.prodMk contDiffAt_id)) hFq0
        (by rwa [partialZ_def] at hFz0)
    have hpr0 : partialRho (halfPower p F) q = 0 := by rw [partialRho_def]; exact hdr0.deriv
    have hpz0 : partialZ (halfPower p F) q = 0 := by rw [partialZ_def]; exact hdz0.deriv
    refine ⟨hpr0.symm ▸ hdr0, hpz0.symm ▸ hdz0, by rw [hpr0, hFr0]; ring,
      by rw [hpz0, hFz0]; ring⟩
  · have habs_pos : 0 < |F q| := abs_pos.mpr hFq0
    have hpow_sq : (|F q| ^ (p / 2 - 1)) ^ 2 = |F q| ^ (p - 2) := by
      rw [← Real.rpow_natCast (|F q| ^ (p / 2 - 1)) 2, ← Real.rpow_mul habs_pos.le]
      congr 1; push_cast; ring
    have hd_abs : ∃ sgn : ℝ, sgn ^ 2 = 1 ∧
        HasDerivAt (fun x : ℝ ↦ |x| ^ (p / 2)) (sgn * (p / 2) * |F q| ^ (p / 2 - 1)) (F q) := by
      rcases lt_or_gt_of_ne hFq0 with hs | hs
      · refine ⟨-1, by norm_num, ?_⟩
        have hneg : (fun x : ℝ ↦ |x| ^ (p / 2)) =ᶠ[𝓝 (F q)] fun x ↦ (-x) ^ (p / 2) :=
          Filter.eventually_of_mem (Iio_mem_nhds hs) fun x hx ↦ by dsimp only; rw [abs_of_neg hx]
        have hd := (Real.hasDerivAt_rpow_const (x := -F q) (p := p / 2)
          (Or.inl (neg_pos.mpr hs).ne')).comp (F q) (hasDerivAt_id (F q)).neg
        refine (hd.congr_of_eventuallyEq hneg).congr_deriv ?_
        rw [abs_of_neg hs]; ring
      · refine ⟨1, by norm_num, ?_⟩
        have hpos : (fun x : ℝ ↦ |x| ^ (p / 2)) =ᶠ[𝓝 (F q)] fun x ↦ x ^ (p / 2) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hs) fun x hx ↦ by dsimp only; rw [abs_of_pos hx]
        have hd := Real.hasDerivAt_rpow_const (x := F q) (p := p / 2) (Or.inl hs.ne')
        refine (hd.congr_of_eventuallyEq hpos).congr_deriv ?_
        rw [abs_of_pos hs]; ring
    obtain ⟨sgn, hsgn, hd_abs⟩ := hd_abs
    have hdr : HasDerivAt (fun r ↦ halfPower p F (r, q.2))
        (sgn * (p / 2) * |F q| ^ (p / 2 - 1) * partialRho F q) q.1 :=
      hhp_r ▸ hd_abs.comp q.1 (hasDerivAt_partialRho_slice hFq_diff)
    have hdz : HasDerivAt (fun z ↦ halfPower p F (q.1, z))
        (sgn * (p / 2) * |F q| ^ (p / 2 - 1) * partialZ F q) q.2 :=
      hhp_z ▸ hd_abs.comp q.2 (hasDerivAt_partialZ_slice hFq_diff)
    have hpr : partialRho (halfPower p F) q =
        sgn * (p / 2) * |F q| ^ (p / 2 - 1) * partialRho F q := by
      rw [partialRho_def]; exact hdr.deriv
    have hpz : partialZ (halfPower p F) q =
        sgn * (p / 2) * |F q| ^ (p / 2 - 1) * partialZ F q := by
      rw [partialZ_def]; exact hdz.deriv
    refine ⟨hpr.symm ▸ hdr, hpz.symm ▸ hdz, ?_, ?_⟩
    · rw [hpr, mul_pow, mul_pow, mul_pow, hsgn, hpow_sq]; ring
    · rw [hpz, mul_pow, mul_pow, mul_pow, hsgn, hpow_sq]; ring

private lemma ae_circulation_halfPower_derivs {α p : ℝ} (hp : 1 < p) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F meridionalHalfPlane) :
    ∀ᵐ q ∂(volume.restrict meridionalHalfPlane),
      partialRho (halfPower p (swirlCirculation F)) q ^ 2 * q.1 ^ (α - 2 * p) =
        p ^ 2 * (|F q| ^ p * q.1 ^ (α - 2)) +
          p * (partialRho (fun x ↦ |F x| ^ p) q * q.1 ^ (α - 1)) +
          partialRho (halfPower p F) q ^ 2 * q.1 ^ α ∧
      partialZ (halfPower p (swirlCirculation F)) q ^ 2 * q.1 ^ (α - 2 * p) =
        partialZ (halfPower p F) q ^ 2 * q.1 ^ α := by
  filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane,
    ae_halfPower_slices hp hF] with q hq ⟨hdr, hdz, _, _⟩
  have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
  have hev_r : (fun r ↦ halfPower p (swirlCirculation F) (r, q.2)) =ᶠ[𝓝 q.1]
      fun r ↦ r ^ p * halfPower p F (r, q.2) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hr) fun r (hr' : 0 < r) ↦
      halfPower_swirlCirculation_apply ((mem_meridionalHalfPlane_iff (r, q.2)).mpr hr')
  have hdr_Q : partialRho (halfPower p (swirlCirculation F)) q =
      p * q.1 ^ (p - 1) * halfPower p F q + q.1 ^ p * partialRho (halfPower p F) q := by
    have hrp : HasDerivAt (fun r : ℝ ↦ r ^ p) (p * q.1 ^ (p - 1)) q.1 := by
      simpa using Real.hasDerivAt_rpow_const (x := q.1) (p := p) (Or.inl hr.ne')
    have hmul : HasDerivAt (fun r ↦ r ^ p * halfPower p F (r, q.2))
        (p * q.1 ^ (p - 1) * halfPower p F q + q.1 ^ p * partialRho (halfPower p F) q) q.1 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hrp.fun_mul hdr
    rw [partialRho_def, hev_r.deriv_eq]; exact hmul.deriv
  have hdz_Q : partialZ (halfPower p (swirlCirculation F)) q =
      q.1 ^ p * partialZ (halfPower p F) q := by
    have heq_z : (fun z ↦ halfPower p (swirlCirculation F) (q.1, z)) =
        fun z ↦ q.1 ^ p * halfPower p F (q.1, z) :=
      funext fun z ↦
        halfPower_swirlCirculation_apply ((mem_meridionalHalfPlane_iff (q.1, z)).mpr hr)
    rw [partialZ_def, heq_z]; exact (hdz.const_mul (q.1 ^ p)).deriv
  have hcross : 2 * halfPower p F q * partialRho (halfPower p F) q =
      partialRho (fun x ↦ |F x| ^ p) q := by
    have hsq : HasDerivAt (fun r ↦ (halfPower p F (r, q.2)) ^ 2)
        (2 * halfPower p F q * partialRho (halfPower p F) q) q.1 := by
      convert hdr.pow 2 using 1; ring
    have hfun : (fun r ↦ halfPower p F (r, q.2) ^ 2) = fun r ↦ |F (r, q.2)| ^ p :=
      funext fun r ↦ halfPower_sq F (r, q.2)
    rw [hfun] at hsq
    rw [partialRho_def]; exact hsq.deriv.symm
  have hpow2 : (q.1 ^ (p - 1)) ^ 2 * q.1 ^ (α - 2 * p) = q.1 ^ (α - 2) := by
    rw [← Real.rpow_natCast (q.1 ^ (p - 1)) 2, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    congr 1; push_cast; ring
  have hpow1 : q.1 ^ (p - 1) * q.1 ^ p * q.1 ^ (α - 2 * p) = q.1 ^ (α - 1) := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
  have hpow0 : (q.1 ^ p) ^ 2 * q.1 ^ (α - 2 * p) = q.1 ^ α := by
    rw [← Real.rpow_natCast (q.1 ^ p) 2, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    congr 1; push_cast; ring
  constructor
  · rw [hdr_Q]
    calc (p * q.1 ^ (p - 1) * halfPower p F q + q.1 ^ p * partialRho (halfPower p F) q) ^ 2 *
            q.1 ^ (α - 2 * p)
        = p ^ 2 * (halfPower p F q ^ 2 * ((q.1 ^ (p - 1)) ^ 2 * q.1 ^ (α - 2 * p))) +
            p * ((2 * halfPower p F q * partialRho (halfPower p F) q) *
              (q.1 ^ (p - 1) * q.1 ^ p * q.1 ^ (α - 2 * p))) +
            partialRho (halfPower p F) q ^ 2 * ((q.1 ^ p) ^ 2 * q.1 ^ (α - 2 * p)) := by ring
      _ = p ^ 2 * (|F q| ^ p * q.1 ^ (α - 2)) +
            p * (partialRho (fun x ↦ |F x| ^ p) q * q.1 ^ (α - 1)) +
            partialRho (halfPower p F) q ^ 2 * q.1 ^ α := by
          rw [halfPower_sq, hpow2, hcross, hpow1, hpow0]
  · rw [hdz_Q, mul_pow]
    calc (q.1 ^ p) ^ 2 * partialZ (halfPower p F) q ^ 2 * q.1 ^ (α - 2 * p)
        = partialZ (halfPower p F) q ^ 2 * ((q.1 ^ p) ^ 2 * q.1 ^ (α - 2 * p)) := by ring
      _ = partialZ (halfPower p F) q ^ 2 * q.1 ^ α := by rw [hpow0]

private lemma integrableOn_partialRho_abs_rpow {α p : ℝ} (hp : 1 < p) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F meridionalHalfPlane)
    (hint_Fr : IntegrableOn (fun q ↦ |F q| ^ (p - 1) * |partialRho F q| * q.1 ^ (α - 1))
      meridionalHalfPlane) :
    IntegrableOn (fun q ↦ partialRho (fun x ↦ |F x| ^ p) q * q.1 ^ (α - 1))
      meridionalHalfPlane := by
  have hp0 : 0 < p := by linarith
  have hFr_cont : ContinuousOn (partialRho F) meridionalHalfPlane := fun q hq ↦
    (contDiffAt_partialRho (hF.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq))
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt.continuousWithinAt
  have hr_cont : ContinuousOn (fun q : ℝ × ℝ ↦ q.1 ^ (α - 1)) meridionalHalfPlane := fun q hq ↦
    (continuousAt_fst.rpow_const
      (Or.inl ((mem_meridionalHalfPlane_iff q).mp hq).ne')).continuousWithinAt
  have hformula : ∀ q ∈ meridionalHalfPlane, partialRho (fun x ↦ |F x| ^ p) q =
      p * (|F q| ^ (p - 2) * F q) * partialRho F q := fun q hq ↦ by
    have hFq_diff : DifferentiableAt ℝ F q :=
      (hF.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq)).differentiableAt (by norm_num)
    change deriv (fun r ↦ |F (r, q.2)| ^ p) q.1 = _
    exact ((hasDerivAt_abs_rpow_loc hp (F q)).comp q.1 (hasDerivAt_partialRho_slice hFq_diff)).deriv
  have hcont : ContinuousOn (fun q ↦ p * (|F q| ^ (p - 2) * F q) * partialRho F q * q.1 ^ (α - 1))
      meridionalHalfPlane :=
    (((continuousOn_const.mul
      ((continuous_abs_rpow_sub_two_mul hp).comp_continuousOn hF.continuousOn)).mul hFr_cont).mul
      hr_cont)
  have hmeas : AEStronglyMeasurable (fun q ↦ partialRho (fun x ↦ |F x| ^ p) q * q.1 ^ (α - 1))
      (volume.restrict meridionalHalfPlane) := by
    refine (hcont.aestronglyMeasurable measurableSet_meridionalHalfPlane).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq
    exact congrArg (· * q.1 ^ (α - 1)) (hformula q hq).symm
  refine (hint_Fr.const_mul p).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq
  have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
  rw [Real.norm_eq_abs, hformula q hq, abs_mul, abs_mul, abs_mul, abs_of_pos hp0,
    abs_rpow_sub_two_mul_abs_eq hp, abs_of_nonneg (Real.rpow_nonneg hr.le (α - 1))]
  exact le_of_eq (by ring)

private lemma integral_partialRho_abs_rpow_eq {α p : ℝ} (hp : 1 < p) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F meridionalHalfPlane)
    (hint_Fr : IntegrableOn (fun q ↦ |F q| ^ (p - 1) * |partialRho F q| * q.1 ^ (α - 1))
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |F q| ^ p * q.1 ^ (α - 2)) meridionalHalfPlane)
    (h0_F : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F (r, z)| ^ p * r ^ (α - 1)) (𝓝[>] 0) (𝓝 0))
    (htop_F : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F (r, z)| ^ p * r ^ (α - 1)) atTop (𝓝 0)) :
    ∫ q, partialRho (fun x ↦ |F x| ^ p) q ∂(meridionalMeasure (α - 1)) =
      -(α - 1) * ∫ q, |F q| ^ p ∂(meridionalMeasure (α - 2)) := by
  have hF_diff : DifferentiableOn ℝ F meridionalHalfPlane := fun q hq ↦
    ((hF.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq)).differentiableAt
      (by norm_num)).differentiableWithinAt
  have hv_diff : DifferentiableOn ℝ (fun x ↦ |F x| ^ p) meridionalHalfPlane := fun q hq ↦
    (hasDerivAt_abs_rpow_loc hp (F q)).differentiableAt.comp_differentiableWithinAt q (hF_diff q hq)
  have hconst_pr0 : ∀ q : ℝ × ℝ, partialRho (fun _ : ℝ × ℝ ↦ (1 : ℝ)) q = 0 := fun q ↦ by
    rw [partialRho_def, deriv_const]
  have hint1 : IntegrableOn (fun q ↦ partialRho (fun _ : ℝ × ℝ ↦ (1 : ℝ)) q * |F q| ^ p *
      q.1 ^ (α - 1)) meridionalHalfPlane :=
    integrableOn_zero.congr (Eventually.of_forall fun q ↦ by simp [hconst_pr0])
  have hint2 : IntegrableOn (fun q ↦ (1 : ℝ) * partialRho (fun x ↦ |F x| ^ p) q * q.1 ^ (α - 1))
      meridionalHalfPlane :=
    (integrableOn_partialRho_abs_rpow hp hF hint_Fr).congr (Eventually.of_forall fun _ ↦ by ring)
  have hint3 : IntegrableOn (fun q ↦ (1 : ℝ) * |F q| ^ p * q.1 ^ (α - 1 - 1))
      meridionalHalfPlane :=
    hint_mass.congr (Eventually.of_forall fun q ↦ by
      dsimp only; rw [one_mul, show α - 1 - 1 = α - 2 by ring])
  have hibp := integral_meridional_partialRho_mul_eq (α := α - 1)
    (differentiableOn_const (1 : ℝ)) hv_diff hint1 hint2 hint3
    (h0_F.mono fun _ hz ↦ by simpa using hz) (htop_F.mono fun _ hz ↦ by simpa using hz)
  have hlhs : ∫ q, (1 : ℝ) * partialRho (fun x ↦ |F x| ^ p) q ∂(meridionalMeasure (α - 1)) =
      ∫ q, partialRho (fun x ↦ |F x| ^ p) q ∂(meridionalMeasure (α - 1)) :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ one_mul _)
  have hzero_int : ∫ q, partialRho (fun _ : ℝ × ℝ ↦ (1 : ℝ)) q * |F q| ^ p
      ∂(meridionalMeasure (α - 1)) = 0 := by
    simp [hconst_pr0]
  have hrhs : ∫ q, (1 : ℝ) * |F q| ^ p ∂(meridionalMeasure (α - 1 - 1)) =
      ∫ q, |F q| ^ p ∂(meridionalMeasure (α - 2)) := by
    rw [show α - 1 - 1 = α - 2 by ring]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ one_mul _)
  rw [hlhs, hzero_int, hrhs] at hibp
  linarith

/-- Radial gradient conjugation for half-power amplitudes under $\Gamma = r^2 F$ and
$\beta = \alpha - 2p$, valid for all $p > 1$ and arbitrary $\alpha \in \mathbb{R}$:
$$\int |\partial_r Q|^2\,d\mu_{\alpha - 2p}
= \int |\partial_r H|^2\,d\mu_\alpha + p(p + 1 - \alpha) \int H^2\,d\mu_{\alpha - 2}.$$ -/
theorem integral_partialRho_circulation_halfPower_sq {α p : ℝ} (hp : 1 < p) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F meridionalHalfPlane)
    (hint_Hr : IntegrableOn (fun q ↦ partialRho (halfPower p F) q ^ 2 * q.1 ^ α)
      meridionalHalfPlane)
    (hint_Fr : IntegrableOn (fun q ↦ |F q| ^ (p - 1) * |partialRho F q| * q.1 ^ (α - 1))
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |F q| ^ p * q.1 ^ (α - 2)) meridionalHalfPlane)
    (h0_F : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F (r, z)| ^ p * r ^ (α - 1)) (𝓝[>] 0) (𝓝 0))
    (htop_F : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F (r, z)| ^ p * r ^ (α - 1)) atTop (𝓝 0)) :
    ∫ q, partialRho (halfPower p (swirlCirculation F)) q ^ 2 ∂(meridionalMeasure (α - 2 * p)) =
      ∫ q, partialRho (halfPower p F) q ^ 2 ∂(meridionalMeasure α) +
        p * (p + 1 - α) * ∫ q, halfPower p F q ^ 2 ∂(meridionalMeasure (α - 2)) := by
  have hint_mid := integrableOn_partialRho_abs_rpow hp hF hint_Fr
  have h1 : IntegrableOn (fun q ↦ p ^ 2 * (|F q| ^ p * q.1 ^ (α - 2))) meridionalHalfPlane :=
    hint_mass.const_mul (p ^ 2)
  have h2 : IntegrableOn (fun q ↦ p * (partialRho (fun x ↦ |F x| ^ p) q * q.1 ^ (α - 1)))
      meridionalHalfPlane := hint_mid.const_mul p
  have hadd1 := integral_add (h1.add h2) hint_Hr
  have hadd2 := integral_add h1 h2
  have hsplit : ∫ q, partialRho (halfPower p (swirlCirculation F)) q ^ 2
        ∂(meridionalMeasure (α - 2 * p)) =
      p ^ 2 * ∫ q, |F q| ^ p ∂(meridionalMeasure (α - 2)) +
        p * ∫ q, partialRho (fun x ↦ |F x| ^ p) q ∂(meridionalMeasure (α - 1)) +
        ∫ q, partialRho (halfPower p F) q ^ 2 ∂(meridionalMeasure α) := by
    rw [integral_meridionalMeasure_eq,
      integral_congr_ae ((ae_circulation_halfPower_derivs (α := α) hp hF).mono fun _ h ↦ h.1)]
    change ∫ q in meridionalHalfPlane, _ + _ = _
    rw [show ∫ q in meridionalHalfPlane,
          (p ^ 2 * (|F q| ^ p * q.1 ^ (α - 2)) +
            p * (partialRho (fun x ↦ |F x| ^ p) q * q.1 ^ (α - 1)) +
            partialRho (halfPower p F) q ^ 2 * q.1 ^ α) =
        (∫ q in meridionalHalfPlane, p ^ 2 * (|F q| ^ p * q.1 ^ (α - 2))) +
          (∫ q in meridionalHalfPlane, p * (partialRho (fun x ↦ |F x| ^ p) q * q.1 ^ (α - 1))) +
          ∫ q in meridionalHalfPlane, partialRho (halfPower p F) q ^ 2 * q.1 ^ α from by
      simpa [Pi.add_apply] using hadd1.trans (congrArg (· + _) hadd2)]
    rw [integral_const_mul, integral_const_mul, ← integral_meridionalMeasure_eq,
      ← integral_meridionalMeasure_eq, ← integral_meridionalMeasure_eq]
  have hmid := integral_partialRho_abs_rpow_eq hp hF hint_Fr hint_mass h0_F htop_F
  have hmass_eq : ∫ q, |F q| ^ p ∂(meridionalMeasure (α - 2)) =
      ∫ q, halfPower p F q ^ 2 ∂(meridionalMeasure (α - 2)) :=
    integral_congr_ae (Eventually.of_forall fun q ↦ (halfPower_sq F q).symm)
  rw [hsplit, hmid, hmass_eq]; ring

/-- Axial gradient conjugation for half-power amplitudes under $\Gamma = r^2 F$ and
$\beta = \alpha - 2p$:
$\int |\partial_z Q|^2\,d\mu_{\alpha - 2p} = \int |\partial_z H|^2\,d\mu_\alpha$. -/
theorem integral_partialZ_circulation_halfPower_sq {α p : ℝ} (hp : 1 < p) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F meridionalHalfPlane) :
    ∫ q, partialZ (halfPower p (swirlCirculation F)) q ^ 2 ∂(meridionalMeasure (α - 2 * p)) =
      ∫ q, partialZ (halfPower p F) q ^ 2 ∂(meridionalMeasure α) := by
  rw [integral_meridionalMeasure_eq, integral_meridionalMeasure_eq]
  exact integral_congr_ae ((ae_circulation_halfPower_derivs (α := α) hp hF).mono fun _ h ↦ h.2)

private lemma integrableOn_halfPower_components {α p : ℝ} (hp : 1 < p) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (halfPower p F) q * q.1 ^ α)
      meridionalHalfPlane) :
    IntegrableOn (fun q ↦ partialRho (halfPower p F) q ^ 2 * q.1 ^ α) meridionalHalfPlane ∧
    IntegrableOn (fun q ↦ partialZ (halfPower p F) q ^ 2 * q.1 ^ α) meridionalHalfPlane := by
  have hF_m : AEMeasurable F (volume.restrict meridionalHalfPlane) :=
    hF.continuousOn.aemeasurable measurableSet_meridionalHalfPlane
  have hFr_m : AEMeasurable (partialRho F) (volume.restrict meridionalHalfPlane) :=
    ContinuousOn.aemeasurable (fun q hq ↦
      (contDiffAt_partialRho (hF.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq))
        (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt.continuousWithinAt)
      measurableSet_meridionalHalfPlane
  have hFz_m : AEMeasurable (partialZ F) (volume.restrict meridionalHalfPlane) :=
    ContinuousOn.aemeasurable (fun q hq ↦
      (contDiffAt_partialZ (hF.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq))
        (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt.continuousWithinAt)
      measurableSet_meridionalHalfPlane
  have hr_m : AEMeasurable (fun q : ℝ × ℝ ↦ q.1 ^ α) (volume.restrict meridionalHalfPlane) :=
    (measurable_fst.pow_const α).aemeasurable
  have hpow_m : AEMeasurable (fun q ↦ |F q| ^ (p - 2)) (volume.restrict meridionalHalfPlane) :=
    (continuous_abs.measurable.pow_const (p - 2)).comp_aemeasurable hF_m
  have hmeas_r : AEStronglyMeasurable (fun q ↦ partialRho (halfPower p F) q ^ 2 * q.1 ^ α)
      (volume.restrict meridionalHalfPlane) := by
    have hbase : AEStronglyMeasurable
        (fun q ↦ (p ^ 2 / 4) * |F q| ^ (p - 2) * partialRho F q ^ 2 * q.1 ^ α)
        (volume.restrict meridionalHalfPlane) :=
      (((aemeasurable_const.mul hpow_m).mul (hFr_m.pow_const 2)).mul
        hr_m).aestronglyMeasurable
    refine hbase.congr ?_
    filter_upwards [ae_halfPower_slices hp hF] with q ⟨_, _, hpr, _⟩
    rw [hpr]
  have hmeas_z : AEStronglyMeasurable (fun q ↦ partialZ (halfPower p F) q ^ 2 * q.1 ^ α)
      (volume.restrict meridionalHalfPlane) := by
    have hbase : AEStronglyMeasurable
        (fun q ↦ (p ^ 2 / 4) * |F q| ^ (p - 2) * partialZ F q ^ 2 * q.1 ^ α)
        (volume.restrict meridionalHalfPlane) :=
      (((aemeasurable_const.mul hpow_m).mul (hFz_m.pow_const 2)).mul
        hr_m).aestronglyMeasurable
    refine hbase.congr ?_
    filter_upwards [ae_halfPower_slices hp hF] with q ⟨_, _, _, hpz⟩
    rw [hpz]
  refine ⟨hint_grad.mono' hmeas_r ?_, hint_grad.mono' hmeas_z ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq
    have hr : 0 ≤ q.1 ^ α := Real.rpow_nonneg ((mem_meridionalHalfPlane_iff q).mp hq).le α
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hr), gradSq2D_apply]
    exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (partialZ (halfPower p F) q)]) hr
  · filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq
    have hr : 0 ≤ q.1 ^ α := Real.rpow_nonneg ((mem_meridionalHalfPlane_iff q).mp hq).le α
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hr), gradSq2D_apply]
    exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (partialRho (halfPower p F) q)]) hr

/-- Full dissipation-form conjugation between circulation $Q = |\Gamma|^{p/2}$ at weight
$\beta = \alpha - 2p$ and swirl rate $H = |F|^{p/2}$ at weight $\alpha$, for all $p > 1$ and
arbitrary $\alpha \in \mathbb{R}$:
$$\frac{4(p-1)}{p^2}\int |\nabla Q|^2\,d\mu_{\alpha - 2p}
  - \frac{(\alpha - 2p - 1)(\alpha - 2p + 1)}{p}\int Q^2\,d\mu_{\alpha - 2p - 2}
= \mathcal{D}_{\alpha, p}[H].$$ -/
theorem circulation_dissipation_conjugate {α p : ℝ} (hp : 1 < p) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (halfPower p F) q * q.1 ^ α)
      meridionalHalfPlane)
    (hint_Fr : IntegrableOn (fun q ↦ |F q| ^ (p - 1) * |partialRho F q| * q.1 ^ (α - 1))
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |F q| ^ p * q.1 ^ (α - 2)) meridionalHalfPlane)
    (h0_F : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F (r, z)| ^ p * r ^ (α - 1)) (𝓝[>] 0) (𝓝 0))
    (htop_F : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F (r, z)| ^ p * r ^ (α - 1)) atTop (𝓝 0)) :
    (4 * (p - 1) / p ^ 2) *
        ∫ q, gradSq2D (halfPower p (swirlCirculation F)) q ∂(meridionalMeasure (α - 2 * p)) -
      (((α - 2 * p) - 1) * ((α - 2 * p) + 1) / p) *
        ∫ q, halfPower p (swirlCirculation F) q ^ 2 ∂(meridionalMeasure (α - 2 * p - 2)) =
      diffusionForm α p (halfPower p F) := by
  have hp_ne : p ≠ 0 := by linarith
  obtain ⟨hint_Hr, hint_Hz⟩ := integrableOn_halfPower_components hp hF hint_grad
  have hint_mid := integrableOn_partialRho_abs_rpow hp hF hint_Fr
  have hint_Qr : IntegrableOn
      (fun q ↦ partialRho (halfPower p (swirlCirculation F)) q ^ 2 * q.1 ^ (α - 2 * p))
      meridionalHalfPlane :=
    (((hint_mass.const_mul (p ^ 2)).add (hint_mid.const_mul p)).add hint_Hr).congr
      ((ae_circulation_halfPower_derivs (α := α) hp hF).mono fun _ h ↦ h.1.symm)
  have hint_Qz : IntegrableOn
      (fun q ↦ partialZ (halfPower p (swirlCirculation F)) q ^ 2 * q.1 ^ (α - 2 * p))
      meridionalHalfPlane :=
    hint_Hz.congr ((ae_circulation_halfPower_derivs (α := α) hp hF).mono fun _ h ↦ h.2.symm)
  have hQ_split :
      ∫ q, gradSq2D (halfPower p (swirlCirculation F)) q ∂(meridionalMeasure (α - 2 * p)) =
        ∫ q, partialRho (halfPower p (swirlCirculation F)) q ^ 2 ∂(meridionalMeasure (α - 2 * p)) +
          ∫ q, partialZ (halfPower p (swirlCirculation F)) q ^ 2
            ∂(meridionalMeasure (α - 2 * p)) := by
    rw [← integral_add ((integrable_meridionalMeasure_iff (α - 2 * p) _).mpr hint_Qr)
      ((integrable_meridionalMeasure_iff (α - 2 * p) _).mpr hint_Qz)]
    exact integral_congr_ae (Eventually.of_forall fun q ↦ gradSq2D_apply _ q)
  have hH_split :
      ∫ q, gradSq2D (halfPower p F) q ∂(meridionalMeasure α) =
        ∫ q, partialRho (halfPower p F) q ^ 2 ∂(meridionalMeasure α) +
          ∫ q, partialZ (halfPower p F) q ^ 2 ∂(meridionalMeasure α) := by
    rw [← integral_add ((integrable_meridionalMeasure_iff α _).mpr hint_Hr)
      ((integrable_meridionalMeasure_iff α _).mpr hint_Hz)]
    exact integral_congr_ae (Eventually.of_forall fun q ↦ gradSq2D_apply _ q)
  rw [hQ_split, integral_partialRho_circulation_halfPower_sq hp hF hint_Hr hint_Fr hint_mass
      h0_F htop_F,
    integral_partialZ_circulation_halfPower_sq hp hF, integral_halfPower_sq_circulation_eq,
    diffusionForm_def, hH_split]
  field_simp [hp_ne]; ring

/-! ### 3. Weighted circulation energy identity and equivalence with swirl rate -/

private lemma meridionalMeasure_absolutelyContinuous (β : ℝ) :
    meridionalMeasure β ≪ volume.restrict meridionalHalfPlane := by
  rw [meridionalMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- Leibniz differentiation under the integral sign for the power-weighted energy
$t \mapsto \int |\Gamma(t)|^p\,d\mu_\beta$ for $p > 1$, yielding both the time derivative
$p \int |\Gamma|^{p-2} \Gamma \Gamma_t\,d\mu_\beta$ and integrability of the derivative
integrand. -/
theorem hasDerivAt_swirlEnergy_circ {β p : ℝ} (hp : 1 < p) {Γ : ℝ → ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hΓ_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (Γ t) (volume.restrict meridionalHalfPlane))
    (hΓ_int : IntegrableOn (fun q ↦ |Γ t₀ q| ^ p * q.1 ^ β) meridionalHalfPlane)
    (hΓt_meas : AEStronglyMeasurable (fun q ↦ deriv (fun t ↦ Γ t q) t₀)
      (volume.restrict meridionalHalfPlane))
    (hΓ_dom : ∃ s ∈ 𝓝 t₀,
      (∀ q ∈ meridionalHalfPlane, ∀ t ∈ s, DifferentiableAt ℝ (fun τ ↦ Γ τ q) t) ∧
      ∃ bound : ℝ × ℝ → ℝ, IntegrableOn (fun q ↦ bound q * q.1 ^ β) meridionalHalfPlane ∧
        ∀ q ∈ meridionalHalfPlane, ∀ t ∈ s,
          |Γ t q| ^ (p - 1) * |deriv (fun τ ↦ Γ τ q) t| ≤ bound q) :
    Integrable (fun q ↦ |Γ t₀ q| ^ (p - 2) * Γ t₀ q * deriv (fun t ↦ Γ t q) t₀)
        (meridionalMeasure β) ∧
      HasDerivAt (fun t ↦ swirlEnergy β p (Γ t))
        (p * ∫ q, |Γ t₀ q| ^ (p - 2) * Γ t₀ q * deriv (fun t ↦ Γ t q) t₀
          ∂(meridionalMeasure β)) t₀ := by
  have hp0 : 0 < p := by linarith
  have hac := meridionalMeasure_absolutelyContinuous β
  obtain ⟨s, hs, hdiff, bound, hbound_int, hbound⟩ := hΓ_dom
  have hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun q ↦ |Γ t q| ^ p) (meridionalMeasure β) :=
    hΓ_meas.mono fun _ ht ↦
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable ht).mono_ac hac
  have hF_int : Integrable (fun q ↦ |Γ t₀ q| ^ p) (meridionalMeasure β) :=
    (integrable_meridionalMeasure_iff β _).mpr hΓ_int
  have hF'_meas : AEStronglyMeasurable
      (fun q ↦ p * (|Γ t₀ q| ^ (p - 2) * Γ t₀ q * deriv (fun t ↦ Γ t q) t₀))
      (meridionalMeasure β) :=
    ((((continuous_abs_rpow_sub_two_mul hp).comp_aestronglyMeasurable
      hΓ_meas.self_of_nhds).mul hΓt_meas).const_mul p).mono_ac hac
  have hbound_meas : ∀ᵐ q ∂(meridionalMeasure β), ∀ t ∈ s,
      ‖p * (|Γ t q| ^ (p - 2) * Γ t q * deriv (fun τ ↦ Γ τ q) t)‖ ≤ p * bound q := by
    refine hac.ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp0, abs_mul, abs_rpow_sub_two_mul_abs_eq hp]
    exact mul_le_mul_of_nonneg_left (hbound q hq t ht) hp0.le
  have hbound_int' : Integrable (fun q ↦ p * bound q) (meridionalMeasure β) :=
    ((integrable_meridionalMeasure_iff β _).mpr hbound_int).const_mul p
  have hdiff_ae : ∀ᵐ q ∂(meridionalMeasure β), ∀ t ∈ s,
      HasDerivAt (fun τ ↦ |Γ τ q| ^ p)
        (p * (|Γ t q| ^ (p - 2) * Γ t q * deriv (fun τ ↦ Γ τ q) t)) t := by
    refine hac.ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq t ht
    simpa [Function.comp_def, mul_assoc] using
      (hasDerivAt_abs_rpow_loc hp (Γ t q)).comp t (hdiff q hq t ht).hasDerivAt
  have hleib := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    hbound_meas hbound_int' hdiff_ae
  refine ⟨(hleib.1.const_mul p⁻¹).congr (Eventually.of_forall fun _ ↦ by
    dsimp only; field_simp [hp0.ne']), ?_⟩
  have hfun : (fun t ↦ swirlEnergy β p (Γ t)) =
      fun t ↦ ∫ q, |Γ t q| ^ p ∂(meridionalMeasure β) :=
    funext fun t ↦ swirlEnergy_def β p (Γ t)
  rw [hfun]
  simpa [integral_const_mul] using hleib.2

/-- Axis boundary equivalence under $\Gamma = r^2 F$ and $\beta = \alpha - 2p$:
$|\Gamma(r, z)|^p r^{\alpha - 2p - 1} \to 0$ as $r \downarrow 0$ if and only if
$|F(r, z)|^p r^{\alpha - 1} \to 0$ as $r \downarrow 0$. -/
theorem tendsto_circulation_boundary_iff_swirl {α p : ℝ} {F : ℝ × ℝ → ℝ} {z : ℝ} :
    Tendsto (fun r ↦ |swirlCirculation F (r, z)| ^ p * r ^ (α - 2 * p - 1)) (𝓝[>] 0) (𝓝 0) ↔
      Tendsto (fun r ↦ |F (r, z)| ^ p * r ^ (α - 1)) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [show α - 2 * p - 1 = (α - 1) - 2 * p by ring]
  exact abs_swirlCirculation_rpow_mul (α := α - 1) F
    ((mem_meridionalHalfPlane_iff (r, z)).mpr hr)

/-- Axis boundary vanishing of $|\Gamma(r, z)|^p r^{\beta - 1}$ for $\Gamma = r^2 F$ and
$\beta = \alpha - 2p$ whenever $\alpha > 1$, $p > 0$, and $F(\cdot, z)$ is locally bounded near
$r = 0^+$, even when $\beta \le 1$. -/
theorem tendsto_circulation_boundary_of_swirl {α p : ℝ} (hα : 1 < α) (hp : 0 < p)
    {F : ℝ × ℝ → ℝ} {z : ℝ} (hF : ∃ C, ∀ᶠ r in 𝓝[>] (0 : ℝ), |F (r, z)| ≤ C) :
    Tendsto (fun r ↦ |swirlCirculation F (r, z)| ^ p * r ^ (α - 2 * p - 1)) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_circulation_boundary_iff_swirl]
  obtain ⟨C, hC⟩ := hF
  let C' : ℝ := max C 0
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hlim : Tendsto (fun r : ℝ ↦ C' ^ p * r ^ (α - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ ↦ C' ^ p * r ^ (α - 1)) 0 :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hα1.le))
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [Real.zero_rpow hα1.ne', mul_zero] at ht
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin, hC] with r (hr : 0 < r) hFr
  have hr' : 0 ≤ r ^ (α - 1) := Real.rpow_nonneg hr.le (α - 1)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) hr')]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) (hFr.trans (le_max_left C 0)) hp.le) hr'

private lemma continuousOn_gradShafranovOp {Γ : ℝ × ℝ → ℝ}
    (hΓ : ContDiffOn ℝ 2 Γ meridionalHalfPlane) :
    ContinuousOn (gradShafranovOp Γ) meridionalHalfPlane := by
  have hrr : ContinuousOn (partialRho (partialRho Γ)) meridionalHalfPlane := fun q hq ↦
    (contDiffAt_partialRho
      (contDiffAt_partialRho (hΓ.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq))
        (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))
      (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt.continuousWithinAt
  have hzz : ContinuousOn (partialZ (partialZ Γ)) meridionalHalfPlane := fun q hq ↦
    (contDiffAt_partialZ
      (contDiffAt_partialZ (hΓ.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq))
        (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))
      (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt.continuousWithinAt
  have hr1 : ContinuousOn (partialRho Γ) meridionalHalfPlane := fun q hq ↦
    (contDiffAt_partialRho (hΓ.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq))
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt.continuousWithinAt
  have hsum : ContinuousOn (fun q ↦ partialRho (partialRho Γ) q + partialZ (partialZ Γ) q -
      partialRho Γ q / q.1) meridionalHalfPlane :=
    (hrr.add hzz).sub (hr1.div continuous_fst.continuousOn fun q hq ↦
      ((mem_meridionalHalfPlane_iff q).mp hq).ne')
  exact hsum.congr fun q _ ↦ gradShafranovOp_def Γ q

/-- Weighted $L^p$ circulation energy identity for all $p > 1$ and arbitrary $\beta \in \mathbb{R}$,
with $Q = |\Gamma|^{p/2}$:
$$\frac{1}{p}\frac{d}{dt}\int |\Gamma|^p\,d\mu_\beta
  + \nu\frac{4(p-1)}{p^2}\int |\nabla Q|^2\,d\mu_\beta
  - \nu\frac{(\beta - 1)(\beta + 1)}{p}\int Q^2\,d\mu_{\beta - 2}
= \frac{\beta - 1}{p}\int U |\Gamma|^p\,d\mu_\beta.$$ -/
theorem circulation_weighted_energy_identity {β p ν : ℝ} (hp : 1 < p)
    {uR uZ : ℝ × ℝ → ℝ} {Γ : ℝ → ℝ × ℝ → ℝ} {t₀ : ℝ}
    (huR : DifferentiableOn ℝ uR meridionalHalfPlane)
    (huZ : DifferentiableOn ℝ uZ meridionalHalfPlane)
    (hΓx : ContDiffOn ℝ 2 (Γ t₀) meridionalHalfPlane)
    (hdiv : ∀ q ∈ meridionalHalfPlane, IsAxisymmetricDivergenceFreeAt uR uZ q)
    (hpde : ∀ q ∈ meridionalHalfPlane, SatisfiesCirculationEqAt ν uR uZ Γ t₀ q)
    (hΓ_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (Γ t) (volume.restrict meridionalHalfPlane))
    (hΓ_int : IntegrableOn (fun q ↦ |Γ t₀ q| ^ p * q.1 ^ β) meridionalHalfPlane)
    (hΓ_dom : ∃ s ∈ 𝓝 t₀,
      (∀ q ∈ meridionalHalfPlane, ∀ t ∈ s, DifferentiableAt ℝ (fun τ ↦ Γ τ q) t) ∧
      ∃ bound : ℝ × ℝ → ℝ, IntegrableOn (fun q ↦ bound q * q.1 ^ β) meridionalHalfPlane ∧
        ∀ q ∈ meridionalHalfPlane, ∀ t ∈ s,
          |Γ t q| ^ (p - 1) * |deriv (fun τ ↦ Γ τ q) t| ≤ bound q)
    (hint_tr_r1 : IntegrableOn (fun q ↦ partialRho uR q * |Γ t₀ q| ^ p * q.1 ^ β)
      meridionalHalfPlane)
    (hint_tr_r2 : IntegrableOn (fun q ↦ uR q * (|Γ t₀ q| ^ (p - 2) * Γ t₀ q *
      partialRho (Γ t₀) q) * q.1 ^ β) meridionalHalfPlane)
    (hint_tr_r3 : IntegrableOn (fun q ↦ uR q * |Γ t₀ q| ^ p * q.1 ^ (β - 1))
      meridionalHalfPlane)
    (hint_tr_z0 : IntegrableOn (fun q ↦ uZ q * |Γ t₀ q| ^ p * q.1 ^ β) meridionalHalfPlane)
    (hint_tr_z1 : IntegrableOn (fun q ↦ partialZ uZ q * |Γ t₀ q| ^ p * q.1 ^ β)
      meridionalHalfPlane)
    (hint_tr_z2 : IntegrableOn (fun q ↦ uZ q * (|Γ t₀ q| ^ (p - 2) * Γ t₀ q *
      partialZ (Γ t₀) q) * q.1 ^ β) meridionalHalfPlane)
    (h0_tr : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * |Γ t₀ (r, z)| ^ p * r ^ β) (𝓝[>] 0) (𝓝 0))
    (htop_tr : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * |Γ t₀ (r, z)| ^ p * r ^ β) atTop (𝓝 0))
    (hint_rr : IntegrableOn (fun q ↦ |Γ t₀ q| ^ (p - 1) * |partialRho (partialRho (Γ t₀)) q| *
      q.1 ^ β) meridionalHalfPlane)
    (hint_r1 : IntegrableOn (fun q ↦ |Γ t₀ q| ^ (p - 1) * |partialRho (Γ t₀) q| *
      q.1 ^ (β - 1)) meridionalHalfPlane)
    (hint_zz : IntegrableOn (fun q ↦ |Γ t₀ q| ^ (p - 1) * |partialZ (partialZ (Γ t₀)) q| *
      q.1 ^ β) meridionalHalfPlane)
    (hint_z0 : IntegrableOn (fun q ↦ |Γ t₀ q| ^ (p - 1) * |partialZ (Γ t₀) q| * q.1 ^ β)
      meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (halfPower p (Γ t₀)) q * q.1 ^ β)
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |Γ t₀ q| ^ p * q.1 ^ (β - 2)) meridionalHalfPlane)
    (h0_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |Γ t₀ (r, z)| ^ (p - 1) * |partialRho (Γ t₀) (r, z)| *
      r ^ β) (𝓝[>] 0) (𝓝 0))
    (htop_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |Γ t₀ (r, z)| ^ (p - 1) * |partialRho (Γ t₀) (r, z)| *
      r ^ β) atTop (𝓝 0))
    (h0_Γ : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |Γ t₀ (r, z)| ^ p * r ^ (β - 1)) (𝓝[>] 0) (𝓝 0))
    (htop_Γ : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |Γ t₀ (r, z)| ^ p * r ^ (β - 1)) atTop (𝓝 0)) :
    (1 / p) * deriv (fun t ↦ swirlEnergy β p (Γ t)) t₀ +
        ν * (4 * (p - 1) / p ^ 2) *
          ∫ q, gradSq2D (halfPower p (Γ t₀)) q ∂(meridionalMeasure β) -
        ν * ((β - 1) * (β + 1) / p) *
          ∫ q, halfPower p (Γ t₀) q ^ 2 ∂(meridionalMeasure (β - 2)) =
      ((β - 1) / p) * ∫ q, radialStrain uR q * |Γ t₀ q| ^ p ∂(meridionalMeasure β) := by
  have hp_ne : p ≠ 0 := by linarith
  have hΓ_diff : DifferentiableOn ℝ (Γ t₀) meridionalHalfPlane := fun q hq ↦
    ((hΓx.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq)).differentiableAt
      (by norm_num)).differentiableWithinAt
  have hΓt_cont : ContinuousOn (fun q ↦ deriv (fun t ↦ Γ t q) t₀) meridionalHalfPlane := by
    have hpr_cont : ContinuousOn (partialRho (Γ t₀)) meridionalHalfPlane := fun q hq ↦
      (contDiffAt_partialRho (hΓx.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq))
        (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt.continuousWithinAt
    have hpz_cont : ContinuousOn (partialZ (Γ t₀)) meridionalHalfPlane := fun q hq ↦
      (contDiffAt_partialZ (hΓx.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq))
        (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt.continuousWithinAt
    have hrhs_cont : ContinuousOn
        (fun q ↦ ν * gradShafranovOp (Γ t₀) q - uR q * partialRho (Γ t₀) q -
          uZ q * partialZ (Γ t₀) q) meridionalHalfPlane :=
      ((continuousOn_const.mul (continuousOn_gradShafranovOp hΓx)).sub
        (huR.continuousOn.mul hpr_cont)).sub (huZ.continuousOn.mul hpz_cont)
    refine hrhs_cont.congr fun q hq ↦ ?_
    have heq := (satisfiesCirculationEqAt_iff ν uR uZ Γ t₀ q).mp (hpde q hq)
    linarith
  obtain ⟨hint_time, hderiv⟩ := hasDerivAt_swirlEnergy_circ hp hΓ_meas hΓ_int
    (hΓt_cont.aestronglyMeasurable measurableSet_meridionalHalfPlane) hΓ_dom
  have htime : (1 / p) * deriv (fun t ↦ swirlEnergy β p (Γ t)) t₀ =
      ∫ q, |Γ t₀ q| ^ (p - 2) * Γ t₀ q * deriv (fun t ↦ Γ t q) t₀ ∂(meridionalMeasure β) := by
    rw [hderiv.deriv]; field_simp [hp_ne]
  have htrans := weighted_transport_rpow_eq (α := β) hp huR huZ hΓ_diff hdiv
    hint_tr_r1 hint_tr_r2 hint_tr_r3 hint_tr_z0 hint_tr_z1 hint_tr_z2 h0_tr htop_tr
  have hdiff := gradShafranov_diffusion_identity (β := β) hp hΓx
    hint_rr hint_r1 hint_zz hint_z0 hint_grad hint_mass h0_r htop_r h0_Γ htop_Γ
  have hint_trans : Integrable
      (fun q ↦ (uR q * partialRho (Γ t₀) q + uZ q * partialZ (Γ t₀) q) *
        (|Γ t₀ q| ^ (p - 2) * Γ t₀ q)) (meridionalMeasure β) :=
    (((integrable_meridionalMeasure_iff β _).mpr hint_tr_r2).add
      ((integrable_meridionalMeasure_iff β _).mpr hint_tr_z2)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  have hbalance :
      ∫ q, |Γ t₀ q| ^ (p - 2) * Γ t₀ q * deriv (fun t ↦ Γ t q) t₀ ∂(meridionalMeasure β) +
        ∫ q, (uR q * partialRho (Γ t₀) q + uZ q * partialZ (Γ t₀) q) *
          (|Γ t₀ q| ^ (p - 2) * Γ t₀ q) ∂(meridionalMeasure β) =
      ν * ∫ q, |Γ t₀ q| ^ (p - 2) * Γ t₀ q * gradShafranovOp (Γ t₀) q ∂(meridionalMeasure β) := by
    rw [← integral_add hint_time hint_trans, ← integral_const_mul]
    refine integral_congr_ae ((meridionalMeasure_absolutelyContinuous β).ae_le ?_)
    filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq
    have heq := (satisfiesCirculationEqAt_iff ν uR uZ Γ t₀ q).mp (hpde q hq)
    linear_combination (|Γ t₀ q| ^ (p - 2) * Γ t₀ q) * heq
  rw [htime, show ∫ q, |Γ t₀ q| ^ (p - 2) * Γ t₀ q * deriv (fun t ↦ Γ t q) t₀
        ∂(meridionalMeasure β) =
      ν * ∫ q, |Γ t₀ q| ^ (p - 2) * Γ t₀ q * gradShafranovOp (Γ t₀) q ∂(meridionalMeasure β) -
        ∫ q, (uR q * partialRho (Γ t₀) q + uZ q * partialZ (Γ t₀) q) *
          (|Γ t₀ q| ^ (p - 2) * Γ t₀ q) ∂(meridionalMeasure β) by linarith [hbalance],
    htrans, hdiff]
  ring

/-- Exact term-by-term equivalence between the weighted circulation energy identity at
$\beta = \alpha - 2p$ for $\Gamma = r^2 F$ and the weighted swirl-rate energy identity at
weight $\alpha$ for $F$. -/
theorem circulation_weighted_energy_equiv_swirl {α p ν : ℝ} (hp : 1 < p)
    {uR : ℝ × ℝ → ℝ} {F : ℝ → ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hF : ContDiffOn ℝ 2 (F t₀) meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (halfPower p (F t₀)) q * q.1 ^ α)
      meridionalHalfPlane)
    (hint_Fr : IntegrableOn (fun q ↦ |F t₀ q| ^ (p - 1) * |partialRho (F t₀) q| * q.1 ^ (α - 1))
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |F t₀ q| ^ p * q.1 ^ (α - 2)) meridionalHalfPlane)
    (h0_F : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F t₀ (r, z)| ^ p * r ^ (α - 1)) (𝓝[>] 0) (𝓝 0))
    (htop_F : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F t₀ (r, z)| ^ p * r ^ (α - 1)) atTop (𝓝 0)) :
    ((1 / p) * deriv (fun t ↦ swirlEnergy (α - 2 * p) p (swirlCirculation (F t))) t₀ +
        ν * (4 * (p - 1) / p ^ 2) *
          ∫ q, gradSq2D (halfPower p (swirlCirculation (F t₀))) q
            ∂(meridionalMeasure (α - 2 * p)) -
        ν * (((α - 2 * p) - 1) * ((α - 2 * p) + 1) / p) *
          ∫ q, halfPower p (swirlCirculation (F t₀)) q ^ 2
            ∂(meridionalMeasure (α - 2 * p - 2)) =
      (((α - 2 * p) - 1) / p) *
        ∫ q, radialStrain uR q * |swirlCirculation (F t₀) q| ^ p
          ∂(meridionalMeasure (α - 2 * p))) ↔
    ((1 / p) * deriv (fun t ↦ swirlEnergy α p (F t)) t₀ +
        ν * (4 * (p - 1) / p ^ 2) *
          ∫ q, gradSq2D (halfPower p (F t₀)) q ∂(meridionalMeasure α) +
        ν * ((3 - α) * (α - 1) / p) *
          ∫ q, halfPower p (F t₀) q ^ 2 ∂(meridionalMeasure (α - 2)) =
      ((α - (2 * p + 1)) / p) *
        ∫ q, radialStrain uR q * |F t₀ q| ^ p ∂(meridionalMeasure α)) := by
  have hE : (fun t ↦ swirlEnergy (α - 2 * p) p (swirlCirculation (F t))) =
      fun t ↦ swirlEnergy α p (F t) :=
    funext fun t ↦ (swirlEnergy_eq_circulationEnergy (F t)).symm
  have hdiss := circulation_dissipation_conjugate hp hF hint_grad hint_Fr hint_mass h0_F htop_F
  rw [diffusionForm_def] at hdiss
  have hstrain := integral_radialStrain_circulation_eq (α := α) (p := p) uR (F t₀)
  have hlhs_eq :
      (1 / p) * deriv (fun t ↦ swirlEnergy (α - 2 * p) p (swirlCirculation (F t))) t₀ +
          ν * (4 * (p - 1) / p ^ 2) *
            ∫ q, gradSq2D (halfPower p (swirlCirculation (F t₀))) q
              ∂(meridionalMeasure (α - 2 * p)) -
          ν * (((α - 2 * p) - 1) * ((α - 2 * p) + 1) / p) *
            ∫ q, halfPower p (swirlCirculation (F t₀)) q ^ 2
              ∂(meridionalMeasure (α - 2 * p - 2)) =
        (1 / p) * deriv (fun t ↦ swirlEnergy α p (F t)) t₀ +
          ν * (4 * (p - 1) / p ^ 2) *
            ∫ q, gradSq2D (halfPower p (F t₀)) q ∂(meridionalMeasure α) +
          ν * ((3 - α) * (α - 1) / p) *
            ∫ q, halfPower p (F t₀) q ^ 2 ∂(meridionalMeasure (α - 2)) := by
    rw [hE]; linear_combination ν * hdiss
  have hrhs_eq :
      (((α - 2 * p) - 1) / p) *
          ∫ q, radialStrain uR q * |swirlCirculation (F t₀) q| ^ p
            ∂(meridionalMeasure (α - 2 * p)) =
        ((α - (2 * p + 1)) / p) *
          ∫ q, radialStrain uR q * |F t₀ q| ^ p ∂(meridionalMeasure α) := by
    rw [hstrain]; ring
  rw [hlhs_eq, hrhs_eq]

/-- Cancellation of the radial-strain coefficient $(\beta - 1) / p$ in the weighted circulation
energy identity occurs precisely at $\beta = 1$. -/
theorem circulation_strain_coeff_eq_zero_iff {β p : ℝ} (hp : 1 < p) :
    (β - 1) / p = 0 ↔ β = 1 := by
  have hp_ne : p ≠ 0 := by linarith
  rw [div_eq_zero_iff]
  simp [hp_ne, sub_eq_zero]

/-- Under $\beta = \alpha - 2p$, the physical-space circulation weight $\beta = 1$ corresponds
precisely to the cancellation swirl weight $\alpha = 2p + 1$. -/
theorem circulation_weight_eq_one_iff {α p : ℝ} :
    α - 2 * p = 1 ↔ α = 2 * p + 1 := by
  constructor <;> intro h <;> linarith

/-- Under $\beta = \alpha - 2p$ and $p > 1$, the radial-strain coefficient vanishes precisely at
$\alpha = 2p + 1$. -/
theorem circulation_strain_coeff_swirl_eq_zero_iff {α p : ℝ} (hp : 1 < p) :
    ((α - 2 * p) - 1) / p = 0 ↔ α = 2 * p + 1 :=
  (circulation_strain_coeff_eq_zero_iff hp).trans circulation_weight_eq_one_iff

/-! ### 4. Cancellation endpoint and physical-space $L^p$ circulation identity -/

/-- Endpoint energy conjugation at $\alpha = 2p + 1$ ($\beta = 1$):
$\int |F|^p r^{2p + 1}\,dr\,dz = \int |\Gamma|^p r\,dr\,dz$. -/
theorem circulation_endpoint_energy_conjugate {p : ℝ} (F : ℝ × ℝ → ℝ) :
    swirlEnergy (2 * p + 1) p F = swirlEnergy 1 p (swirlCirculation F) := by
  have h := swirlEnergy_eq_circulationEnergy (α := 2 * p + 1) (p := p) F
  rwa [show 2 * p + 1 - 2 * p = 1 by ring] at h

/-- Endpoint radial-gradient conjugation at $\alpha = 2p + 1$ ($\beta = 1$):
$\int |\partial_r |\Gamma|^{p/2}|^2\,d\mu_1
= \int |\partial_r |F|^{p/2}|^2\,d\mu_{2p + 1} - p^2 \int |F|^p\,d\mu_{2p - 1}$. -/
theorem circulation_endpoint_radial_grad_conjugate {p : ℝ} (hp : 1 < p) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F meridionalHalfPlane)
    (hint_Hr : IntegrableOn (fun q ↦ partialRho (halfPower p F) q ^ 2 * q.1 ^ (2 * p + 1))
      meridionalHalfPlane)
    (hint_Fr : IntegrableOn (fun q ↦ |F q| ^ (p - 1) * |partialRho F q| * q.1 ^ (2 * p))
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |F q| ^ p * q.1 ^ (2 * p - 1)) meridionalHalfPlane)
    (h0_F : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F (r, z)| ^ p * r ^ (2 * p)) (𝓝[>] 0) (𝓝 0))
    (htop_F : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F (r, z)| ^ p * r ^ (2 * p)) atTop (𝓝 0)) :
    ∫ q, partialRho (halfPower p (swirlCirculation F)) q ^ 2 ∂(meridionalMeasure 1) =
      ∫ q, partialRho (halfPower p F) q ^ 2 ∂(meridionalMeasure (2 * p + 1)) -
        p ^ 2 * ∫ q, halfPower p F q ^ 2 ∂(meridionalMeasure (2 * p - 1)) := by
  have h1 : (2 * p + 1) - 1 = 2 * p := by ring
  have h2 : (2 * p + 1) - 2 = 2 * p - 1 := by ring
  have h := integral_partialRho_circulation_halfPower_sq (α := 2 * p + 1) hp hF hint_Hr
    (by rwa [h1]) (by rwa [h2]) (by rwa [h1]) (by rwa [h1])
  rw [show (2 * p + 1) - 2 * p = 1 by ring, h2] at h
  rw [h]; ring

/-- Endpoint dissipation conjugation at $\alpha = 2p + 1$ ($\beta = 1$) for all $p > 1$:
$$\frac{4(p-1)}{p^2}\int |\nabla |F|^{p/2}|^2\,d\mu_{2p + 1}
  - 4(p-1)\int |F|^p\,d\mu_{2p - 1}
= \frac{4(p-1)}{p^2}\int |\nabla |\Gamma|^{p/2}|^2\,d\mu_1.$$ -/
theorem circulation_endpoint_diss_conjugate {p : ℝ} (hp : 1 < p) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (halfPower p F) q * q.1 ^ (2 * p + 1))
      meridionalHalfPlane)
    (hint_Fr : IntegrableOn (fun q ↦ |F q| ^ (p - 1) * |partialRho F q| * q.1 ^ (2 * p))
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |F q| ^ p * q.1 ^ (2 * p - 1)) meridionalHalfPlane)
    (h0_F : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F (r, z)| ^ p * r ^ (2 * p)) (𝓝[>] 0) (𝓝 0))
    (htop_F : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F (r, z)| ^ p * r ^ (2 * p)) atTop (𝓝 0)) :
    (4 * (p - 1) / p ^ 2) *
        ∫ q, gradSq2D (halfPower p F) q ∂(meridionalMeasure (2 * p + 1)) -
      4 * (p - 1) * ∫ q, |F q| ^ p ∂(meridionalMeasure (2 * p - 1)) =
    (4 * (p - 1) / p ^ 2) *
      ∫ q, gradSq2D (halfPower p (swirlCirculation F)) q ∂(meridionalMeasure 1) := by
  have hp_ne : p ≠ 0 := by linarith
  have h1 : (2 * p + 1) - 1 = 2 * p := by ring
  have h2 : (2 * p + 1) - 2 = 2 * p - 1 := by ring
  have h := circulation_dissipation_conjugate (α := 2 * p + 1) hp hF hint_grad
    (by rwa [h1]) (by rwa [h2]) (by rwa [h1]) (by rwa [h1])
  rw [diffusionForm_def, show (2 * p + 1) - 2 * p = 1 by ring, h2] at h
  have hmass_eq : ∫ q, halfPower p F q ^ 2 ∂(meridionalMeasure (2 * p - 1)) =
      ∫ q, |F q| ^ p ∂(meridionalMeasure (2 * p - 1)) :=
    integral_congr_ae (Eventually.of_forall fun q ↦ halfPower_sq F q)
  rw [hmass_eq, show ((1 : ℝ) - 1) * ((1 : ℝ) + 1) / p = 0 by ring, zero_mul, sub_zero,
    show (3 - (2 * p + 1)) * (2 * p + 1 - 1) / p = -(4 * (p - 1)) by
      field_simp [hp_ne]; ring] at h
  linarith

/-- Classical physical-space $L^p$ circulation dissipation identity obtained directly by testing
the circulation PDE against $|\Gamma|^{p - 2} \Gamma r$ (the $\beta = 1$ specialization):
$$\frac{1}{p}\frac{d}{dt}\int |\Gamma|^p\,d\mu_1
  + \nu\frac{4(p-1)}{p^2}\int |\nabla |\Gamma|^{p/2}|^2\,d\mu_1 = 0.$$ -/
theorem circulation_endpoint_Lp_identity {p ν : ℝ} (hp : 1 < p)
    {uR uZ : ℝ × ℝ → ℝ} {Γ : ℝ → ℝ × ℝ → ℝ} {t₀ : ℝ}
    (huR : DifferentiableOn ℝ uR meridionalHalfPlane)
    (huZ : DifferentiableOn ℝ uZ meridionalHalfPlane)
    (hΓx : ContDiffOn ℝ 2 (Γ t₀) meridionalHalfPlane)
    (hdiv : ∀ q ∈ meridionalHalfPlane, IsAxisymmetricDivergenceFreeAt uR uZ q)
    (hpde : ∀ q ∈ meridionalHalfPlane, SatisfiesCirculationEqAt ν uR uZ Γ t₀ q)
    (hΓ_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (Γ t) (volume.restrict meridionalHalfPlane))
    (hΓ_int : IntegrableOn (fun q ↦ |Γ t₀ q| ^ p * q.1 ^ (1 : ℝ)) meridionalHalfPlane)
    (hΓ_dom : ∃ s ∈ 𝓝 t₀,
      (∀ q ∈ meridionalHalfPlane, ∀ t ∈ s, DifferentiableAt ℝ (fun τ ↦ Γ τ q) t) ∧
      ∃ bound : ℝ × ℝ → ℝ, IntegrableOn (fun q ↦ bound q * q.1 ^ (1 : ℝ)) meridionalHalfPlane ∧
        ∀ q ∈ meridionalHalfPlane, ∀ t ∈ s,
          |Γ t q| ^ (p - 1) * |deriv (fun τ ↦ Γ τ q) t| ≤ bound q)
    (hint_tr_r1 : IntegrableOn (fun q ↦ partialRho uR q * |Γ t₀ q| ^ p * q.1 ^ (1 : ℝ))
      meridionalHalfPlane)
    (hint_tr_r2 : IntegrableOn (fun q ↦ uR q * (|Γ t₀ q| ^ (p - 2) * Γ t₀ q *
      partialRho (Γ t₀) q) * q.1 ^ (1 : ℝ)) meridionalHalfPlane)
    (hint_tr_r3 : IntegrableOn (fun q ↦ uR q * |Γ t₀ q| ^ p * q.1 ^ (0 : ℝ))
      meridionalHalfPlane)
    (hint_tr_z0 : IntegrableOn (fun q ↦ uZ q * |Γ t₀ q| ^ p * q.1 ^ (1 : ℝ)) meridionalHalfPlane)
    (hint_tr_z1 : IntegrableOn (fun q ↦ partialZ uZ q * |Γ t₀ q| ^ p * q.1 ^ (1 : ℝ))
      meridionalHalfPlane)
    (hint_tr_z2 : IntegrableOn (fun q ↦ uZ q * (|Γ t₀ q| ^ (p - 2) * Γ t₀ q *
      partialZ (Γ t₀) q) * q.1 ^ (1 : ℝ)) meridionalHalfPlane)
    (h0_tr : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * |Γ t₀ (r, z)| ^ p * r ^ (1 : ℝ))
      (𝓝[>] 0) (𝓝 0))
    (htop_tr : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * |Γ t₀ (r, z)| ^ p * r ^ (1 : ℝ))
      atTop (𝓝 0))
    (hint_rr : IntegrableOn (fun q ↦ |Γ t₀ q| ^ (p - 1) * |partialRho (partialRho (Γ t₀)) q| *
      q.1 ^ (1 : ℝ)) meridionalHalfPlane)
    (hint_r1 : IntegrableOn (fun q ↦ |Γ t₀ q| ^ (p - 1) * |partialRho (Γ t₀) q| *
      q.1 ^ (0 : ℝ)) meridionalHalfPlane)
    (hint_zz : IntegrableOn (fun q ↦ |Γ t₀ q| ^ (p - 1) * |partialZ (partialZ (Γ t₀)) q| *
      q.1 ^ (1 : ℝ)) meridionalHalfPlane)
    (hint_z0 : IntegrableOn (fun q ↦ |Γ t₀ q| ^ (p - 1) * |partialZ (Γ t₀) q| * q.1 ^ (1 : ℝ))
      meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (halfPower p (Γ t₀)) q * q.1 ^ (1 : ℝ))
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |Γ t₀ q| ^ p * q.1 ^ (-1 : ℝ)) meridionalHalfPlane)
    (h0_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |Γ t₀ (r, z)| ^ (p - 1) * |partialRho (Γ t₀) (r, z)| *
      r ^ (1 : ℝ)) (𝓝[>] 0) (𝓝 0))
    (htop_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |Γ t₀ (r, z)| ^ (p - 1) * |partialRho (Γ t₀) (r, z)| *
      r ^ (1 : ℝ)) atTop (𝓝 0))
    (h0_Γ : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |Γ t₀ (r, z)| ^ p) (𝓝[>] 0) (𝓝 0))
    (htop_Γ : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |Γ t₀ (r, z)| ^ p) atTop (𝓝 0)) :
    (1 / p) * deriv (fun t ↦ swirlEnergy 1 p (Γ t)) t₀ +
        ν * (4 * (p - 1) / p ^ 2) *
          ∫ q, gradSq2D (halfPower p (Γ t₀)) q ∂(meridionalMeasure 1) = 0 := by
  have h10 : (1 : ℝ) - 1 = 0 := by norm_num
  have h12 : (1 : ℝ) - 2 = -1 := by norm_num
  have h := circulation_weighted_energy_identity (β := 1) hp huR huZ hΓx hdiv hpde
    hΓ_meas hΓ_int hΓ_dom hint_tr_r1 hint_tr_r2 (by rwa [h10]) hint_tr_z0 hint_tr_z1 hint_tr_z2
    h0_tr htop_tr hint_rr (by rwa [h10]) hint_zz hint_z0 hint_grad (by rwa [h12])
    h0_r htop_r (h0_Γ.mono fun _ hz ↦ by simpa [h10] using hz)
    (htop_Γ.mono fun _ hz ↦ by simpa [h10] using hz)
  simpa using h

/-- Exact equivalence at the cancellation endpoint $\alpha = 2p + 1$: the weighted swirl-rate
identity for $F$ at $\alpha = 2p + 1$ holds if and only if the classical physical-space $L^p$
circulation dissipation identity holds for $\Gamma = r^2 F$. -/
theorem circulation_endpoint_Lp_equiv_swirl {p ν : ℝ} (hp : 1 < p)
    {uR : ℝ × ℝ → ℝ} {F : ℝ → ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hF : ContDiffOn ℝ 2 (F t₀) meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (halfPower p (F t₀)) q * q.1 ^ (2 * p + 1))
      meridionalHalfPlane)
    (hint_Fr : IntegrableOn (fun q ↦ |F t₀ q| ^ (p - 1) * |partialRho (F t₀) q| * q.1 ^ (2 * p))
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |F t₀ q| ^ p * q.1 ^ (2 * p - 1)) meridionalHalfPlane)
    (h0_F : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F t₀ (r, z)| ^ p * r ^ (2 * p)) (𝓝[>] 0) (𝓝 0))
    (htop_F : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F t₀ (r, z)| ^ p * r ^ (2 * p)) atTop (𝓝 0)) :
    ((1 / p) * deriv (fun t ↦ swirlEnergy 1 p (swirlCirculation (F t))) t₀ +
        ν * (4 * (p - 1) / p ^ 2) *
          ∫ q, gradSq2D (halfPower p (swirlCirculation (F t₀))) q ∂(meridionalMeasure 1) = 0) ↔
    ((1 / p) * deriv (fun t ↦ swirlEnergy (2 * p + 1) p (F t)) t₀ +
        ν * (4 * (p - 1) / p ^ 2) *
          ∫ q, gradSq2D (halfPower p (F t₀)) q ∂(meridionalMeasure (2 * p + 1)) +
        ν * ((3 - (2 * p + 1)) * ((2 * p + 1) - 1) / p) *
          ∫ q, halfPower p (F t₀) q ^ 2 ∂(meridionalMeasure (2 * p - 1)) =
      ((2 * p + 1 - (2 * p + 1)) / p) *
        ∫ q, radialStrain uR q * |F t₀ q| ^ p ∂(meridionalMeasure (2 * p + 1))) := by
  have h1 : (2 * p + 1) - 1 = 2 * p := by ring
  have h2 : (2 * p + 1) - 2 = 2 * p - 1 := by ring
  have heq := circulation_weighted_energy_equiv_swirl (α := 2 * p + 1) (ν := ν) (uR := uR) hp hF
    hint_grad (by rwa [h1]) (by rwa [h2]) (by rwa [h1]) (by rwa [h1])
  rw [show (2 * p + 1) - 2 * p = 1 by ring, h2] at heq
  simpa [show ((1 : ℝ) - 1) * ((1 : ℝ) + 1) / p = 0 by ring,
    show ((1 : ℝ) - 1) / p = 0 by ring] using heq

private lemma continuousOn_besselLaplacian5 {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F meridionalHalfPlane) :
    ContinuousOn (besselLaplacian5 F) meridionalHalfPlane := by
  have hrr : ContinuousOn (partialRho (partialRho F)) meridionalHalfPlane := fun q hq ↦
    (contDiffAt_partialRho
      (contDiffAt_partialRho (hF.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq))
        (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))
      (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt.continuousWithinAt
  have hzz : ContinuousOn (partialZ (partialZ F)) meridionalHalfPlane := fun q hq ↦
    (contDiffAt_partialZ
      (contDiffAt_partialZ (hF.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq))
        (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))
      (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt.continuousWithinAt
  have hr1 : ContinuousOn (partialRho F) meridionalHalfPlane := fun q hq ↦
    (contDiffAt_partialRho (hF.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq))
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt.continuousWithinAt
  have hinv : ContinuousOn (fun q : ℝ × ℝ ↦ (3 : ℝ) / q.1) meridionalHalfPlane := fun q hq ↦
    (continuousAt_const.div continuousAt_fst
      ((mem_meridionalHalfPlane_iff q).mp hq).ne').continuousWithinAt
  exact ((hrr.add (hinv.mul hr1)).add hzz).congr fun q _ ↦ besselLaplacian5_apply F q

/-- Classical physical-space $L^p$ circulation identity derived from the swirl-rate PDE at the
cancellation weight $\alpha = 2p + 1$ via energy and dissipation conjugation for $\Gamma = r^2 F$:
$$\frac{1}{p}\frac{d}{dt}\int |\Gamma|^p\,d\mu_1
  + \nu\frac{4(p-1)}{p^2}\int |\nabla |\Gamma|^{p/2}|^2\,d\mu_1 = 0.$$ -/
theorem circulation_endpoint_Lp_identity_of_swirl {p ν : ℝ} (hp : 1 < p)
    {uR uZ : ℝ × ℝ → ℝ} {F : ℝ → ℝ × ℝ → ℝ} {t₀ : ℝ}
    (huR : DifferentiableOn ℝ uR meridionalHalfPlane)
    (huZ : DifferentiableOn ℝ uZ meridionalHalfPlane)
    (hFx : ContDiffOn ℝ 2 (F t₀) meridionalHalfPlane)
    (hdiv : ∀ q ∈ meridionalHalfPlane, IsAxisymmetricDivergenceFreeAt uR uZ q)
    (hpde : ∀ q ∈ meridionalHalfPlane, SatisfiesSwirlEqAt ν uR uZ F t₀ q)
    (hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) (volume.restrict meridionalHalfPlane))
    (hF_int : IntegrableOn (fun q ↦ |F t₀ q| ^ p * q.1 ^ (2 * p + 1)) meridionalHalfPlane)
    (hF_dom : ∃ s ∈ 𝓝 t₀,
      (∀ q ∈ meridionalHalfPlane, ∀ t ∈ s, DifferentiableAt ℝ (fun τ ↦ F τ q) t) ∧
      ∃ bound : ℝ × ℝ → ℝ, IntegrableOn (fun q ↦ bound q * q.1 ^ (2 * p + 1))
          meridionalHalfPlane ∧
        ∀ q ∈ meridionalHalfPlane, ∀ t ∈ s,
          |F t q| ^ (p - 1) * |deriv (fun τ ↦ F τ q) t| ≤ bound q)
    (hint_tr_r1 : IntegrableOn (fun q ↦ partialRho uR q * |F t₀ q| ^ p * q.1 ^ (2 * p + 1))
      meridionalHalfPlane)
    (hint_tr_r2 : IntegrableOn (fun q ↦ uR q * (|F t₀ q| ^ (p - 2) * F t₀ q *
      partialRho (F t₀) q) * q.1 ^ (2 * p + 1)) meridionalHalfPlane)
    (hint_tr_r3 : IntegrableOn (fun q ↦ uR q * |F t₀ q| ^ p * q.1 ^ (2 * p))
      meridionalHalfPlane)
    (hint_tr_z0 : IntegrableOn (fun q ↦ uZ q * |F t₀ q| ^ p * q.1 ^ (2 * p + 1))
      meridionalHalfPlane)
    (hint_tr_z1 : IntegrableOn (fun q ↦ partialZ uZ q * |F t₀ q| ^ p * q.1 ^ (2 * p + 1))
      meridionalHalfPlane)
    (hint_tr_z2 : IntegrableOn (fun q ↦ uZ q * (|F t₀ q| ^ (p - 2) * F t₀ q *
      partialZ (F t₀) q) * q.1 ^ (2 * p + 1)) meridionalHalfPlane)
    (h0_tr : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * |F t₀ (r, z)| ^ p * r ^ (2 * p + 1))
      (𝓝[>] 0) (𝓝 0))
    (htop_tr : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * |F t₀ (r, z)| ^ p * r ^ (2 * p + 1))
      atTop (𝓝 0))
    (hint_rr : IntegrableOn (fun q ↦ |F t₀ q| ^ (p - 1) * |partialRho (partialRho (F t₀)) q| *
      q.1 ^ (2 * p + 1)) meridionalHalfPlane)
    (hint_r1 : IntegrableOn (fun q ↦ |F t₀ q| ^ (p - 1) * |partialRho (F t₀) q| *
      q.1 ^ (2 * p)) meridionalHalfPlane)
    (hint_zz : IntegrableOn (fun q ↦ |F t₀ q| ^ (p - 1) * |partialZ (partialZ (F t₀)) q| *
      q.1 ^ (2 * p + 1)) meridionalHalfPlane)
    (hint_z0 : IntegrableOn (fun q ↦ |F t₀ q| ^ (p - 1) * |partialZ (F t₀) q| *
      q.1 ^ (2 * p + 1)) meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (halfPower p (F t₀)) q * q.1 ^ (2 * p + 1))
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |F t₀ q| ^ p * q.1 ^ (2 * p - 1)) meridionalHalfPlane)
    (h0_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F t₀ (r, z)| ^ (p - 1) * |partialRho (F t₀) (r, z)| *
      r ^ (2 * p + 1)) (𝓝[>] 0) (𝓝 0))
    (htop_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F t₀ (r, z)| ^ (p - 1) * |partialRho (F t₀) (r, z)| *
      r ^ (2 * p + 1)) atTop (𝓝 0))
    (h0_F : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F t₀ (r, z)| ^ p * r ^ (2 * p)) (𝓝[>] 0) (𝓝 0))
    (htop_F : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F t₀ (r, z)| ^ p * r ^ (2 * p)) atTop (𝓝 0)) :
    (1 / p) * deriv (fun t ↦ swirlEnergy 1 p (swirlCirculation (F t))) t₀ +
        ν * (4 * (p - 1) / p ^ 2) *
          ∫ q, gradSq2D (halfPower p (swirlCirculation (F t₀))) q ∂(meridionalMeasure 1) = 0 := by
  have hp_ne : p ≠ 0 := by linarith
  have h1 : (2 * p + 1) - 1 = 2 * p := by ring
  have h2 : (2 * p + 1) - 2 = 2 * p - 1 := by ring
  have hF_diff : DifferentiableOn ℝ (F t₀) meridionalHalfPlane := fun q hq ↦
    ((hFx.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq)).differentiableAt
      (by norm_num)).differentiableWithinAt
  have hFt_cont : ContinuousOn (fun q ↦ deriv (fun t ↦ F t q) t₀) meridionalHalfPlane := by
    have hpr_cont : ContinuousOn (partialRho (F t₀)) meridionalHalfPlane := fun q hq ↦
      (contDiffAt_partialRho (hFx.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq))
        (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt.continuousWithinAt
    have hpz_cont : ContinuousOn (partialZ (F t₀)) meridionalHalfPlane := fun q hq ↦
      (contDiffAt_partialZ (hFx.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq))
        (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt.continuousWithinAt
    have hU_cont : ContinuousOn (radialStrain uR) meridionalHalfPlane :=
      (huR.continuousOn.div continuous_fst.continuousOn fun q hq ↦
        ((mem_meridionalHalfPlane_iff q).mp hq).ne').congr fun _ _ ↦ radialStrain_apply uR _
    have hrhs_cont : ContinuousOn
        (fun q ↦ ν * besselLaplacian5 (F t₀) q - 2 * radialStrain uR q * F t₀ q -
          uR q * partialRho (F t₀) q - uZ q * partialZ (F t₀) q) meridionalHalfPlane :=
      (((continuousOn_const.mul (continuousOn_besselLaplacian5 hFx)).sub
        ((continuousOn_const.mul hU_cont).mul hFx.continuousOn)).sub
        (huR.continuousOn.mul hpr_cont)).sub (huZ.continuousOn.mul hpz_cont)
    refine hrhs_cont.congr fun q hq ↦ ?_
    have heq := (satisfiesSwirlEqAt_iff ν uR uZ F t₀ q).mp (hpde q hq)
    linarith
  obtain ⟨hint_time, hderiv⟩ := hasDerivAt_swirlEnergy_circ (β := 2 * p + 1) hp hF_meas hF_int
    (hFt_cont.aestronglyMeasurable measurableSet_meridionalHalfPlane) hF_dom
  have htime : (1 / p) * deriv (fun t ↦ swirlEnergy (2 * p + 1) p (F t)) t₀ =
      ∫ q, |F t₀ q| ^ (p - 2) * F t₀ q * deriv (fun t ↦ F t q) t₀
        ∂(meridionalMeasure (2 * p + 1)) := by
    rw [hderiv.deriv]; field_simp [hp_ne]
  have htrans := weighted_transport_rpow_eq (α := 2 * p + 1) hp huR huZ hF_diff hdiv
    hint_tr_r1 hint_tr_r2 (by rwa [h1]) hint_tr_z0 hint_tr_z1 hint_tr_z2 h0_tr htop_tr
  have hdiff := diffusion_identity (α := 2 * p + 1) hp hFx hint_rr (by rwa [h1]) hint_zz hint_z0
    hint_grad (by rwa [h2]) h0_r htop_r (by rwa [h1]) (by rwa [h1])
  have hint_trans : Integrable
      (fun q ↦ (uR q * partialRho (F t₀) q + uZ q * partialZ (F t₀) q) *
        (|F t₀ q| ^ (p - 2) * F t₀ q)) (meridionalMeasure (2 * p + 1)) :=
    (((integrable_meridionalMeasure_iff (2 * p + 1) _).mpr hint_tr_r2).add
      ((integrable_meridionalMeasure_iff (2 * p + 1) _).mpr hint_tr_z2)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  have hint_stretch : Integrable (fun q ↦ 2 * (radialStrain uR q * |F t₀ q| ^ p))
      (meridionalMeasure (2 * p + 1)) := by
    rw [integrable_meridionalMeasure_iff]
    refine (hint_tr_r3.const_mul (2 : ℝ)).congr
      (ae_restrict_of_forall_mem measurableSet_meridionalHalfPlane fun q hq ↦ ?_)
    have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
    dsimp only; rw [radialStrain_apply, Real.rpow_add hr, Real.rpow_one]; field_simp [hr.ne']
  have hbalance :
      ∫ q, |F t₀ q| ^ (p - 2) * F t₀ q * deriv (fun t ↦ F t q) t₀
          ∂(meridionalMeasure (2 * p + 1)) +
        ∫ q, (uR q * partialRho (F t₀) q + uZ q * partialZ (F t₀) q) *
          (|F t₀ q| ^ (p - 2) * F t₀ q) ∂(meridionalMeasure (2 * p + 1)) +
        2 * ∫ q, radialStrain uR q * |F t₀ q| ^ p ∂(meridionalMeasure (2 * p + 1)) =
      ν * ∫ q, |F t₀ q| ^ (p - 2) * F t₀ q * besselLaplacian5 (F t₀) q
        ∂(meridionalMeasure (2 * p + 1)) := by
    have h12 : Integrable
        (fun q ↦ |F t₀ q| ^ (p - 2) * F t₀ q * deriv (fun t ↦ F t q) t₀ +
          (uR q * partialRho (F t₀) q + uZ q * partialZ (F t₀) q) *
            (|F t₀ q| ^ (p - 2) * F t₀ q)) (meridionalMeasure (2 * p + 1)) :=
      hint_time.add hint_trans
    rw [← integral_add hint_time hint_trans, ← integral_const_mul,
      ← integral_add h12 hint_stretch, ← integral_const_mul]
    refine integral_congr_ae ((meridionalMeasure_absolutelyContinuous (2 * p + 1)).ae_le ?_)
    filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq
    have heq := (satisfiesSwirlEqAt_iff ν uR uZ F t₀ q).mp (hpde q hq)
    have hpow := abs_rpow_sub_two_mul_self_eq hp (F t₀ q)
    linear_combination (|F t₀ q| ^ (p - 2) * F t₀ q) * heq -
      2 * radialStrain uR q * hpow
  have hswirl :
      (1 / p) * deriv (fun t ↦ swirlEnergy (2 * p + 1) p (F t)) t₀ +
          ν * (4 * (p - 1) / p ^ 2) *
            ∫ q, gradSq2D (halfPower p (F t₀)) q ∂(meridionalMeasure (2 * p + 1)) +
          ν * ((3 - (2 * p + 1)) * ((2 * p + 1) - 1) / p) *
            ∫ q, halfPower p (F t₀) q ^ 2 ∂(meridionalMeasure (2 * p - 1)) =
        ((2 * p + 1 - (2 * p + 1)) / p) *
          ∫ q, radialStrain uR q * |F t₀ q| ^ p ∂(meridionalMeasure (2 * p + 1)) := by
    rw [show -((2 * p + 1 - 1) / p) = -2 by field_simp [hp_ne]; ring] at htrans
    rw [h2] at hdiff
    have htime' :
        ∫ q, |F t₀ q| ^ (p - 2) * F t₀ q * deriv (fun t ↦ F t q) t₀
            ∂(meridionalMeasure (2 * p + 1)) =
          ν * ∫ q, |F t₀ q| ^ (p - 2) * F t₀ q * besselLaplacian5 (F t₀) q
              ∂(meridionalMeasure (2 * p + 1)) -
            ∫ q, (uR q * partialRho (F t₀) q + uZ q * partialZ (F t₀) q) *
              (|F t₀ q| ^ (p - 2) * F t₀ q) ∂(meridionalMeasure (2 * p + 1)) -
            2 * ∫ q, radialStrain uR q * |F t₀ q| ^ p ∂(meridionalMeasure (2 * p + 1)) := by
      linarith [hbalance]
    rw [htime, htime', htrans, hdiff]; ring
  exact (circulation_endpoint_Lp_equiv_swirl (uR := uR) hp hFx hint_grad hint_r1 hint_mass
    h0_F htop_F).mpr hswirl

/-! ### 5. Quadratic specialization and $p \downarrow 1$ endpoint limit -/

/-- At $p = 2$, the cancellation swirl energy at $\alpha = 5$ coincides with the three-dimensional
$L^2$ circulation norm $\int \Gamma^2\,d\mu_1$:
$\int F^2\,d\mu_5 = \int \Gamma^2\,d\mu_1$. -/
theorem circulation_endpoint_quadratic (F : ℝ × ℝ → ℝ) :
    ∫ q, F q ^ 2 ∂(meridionalMeasure 5) =
      ∫ q, swirlCirculation F q ^ 2 ∂(meridionalMeasure 1) := by
  have h := circulation_endpoint_energy_conjugate (p := 2) F
  rw [show (2 : ℝ) * 2 + 1 = 5 by norm_num, swirlEnergy_def, swirlEnergy_def] at h
  have hF : (fun q ↦ |F q| ^ (2 : ℝ)) = fun q ↦ F q ^ 2 :=
    funext fun q ↦ by rw [Real.rpow_two, sq_abs]
  have hΓ : (fun q ↦ |swirlCirculation F q| ^ (2 : ℝ)) = fun q ↦ swirlCirculation F q ^ 2 :=
    funext fun q ↦ by rw [Real.rpow_two, sq_abs]
  rwa [hF, hΓ] at h

/-- As $p \downarrow 1$, the radial-strain cancellation weight $\alpha = 2p + 1$ tends to the
five-dimensional conservative weight $\alpha = 3$. -/
theorem tendsto_cancellation_weight_at_one :
    Tendsto (fun p : ℝ ↦ 2 * p + 1) (𝓝[>] 1) (𝓝 3) := by
  have hc : Continuous (fun p : ℝ ↦ (2 : ℝ) * p + 1) := by fun_prop
  have h := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
  norm_num at h
  exact h

end Papers.arxiv_2605_01875
