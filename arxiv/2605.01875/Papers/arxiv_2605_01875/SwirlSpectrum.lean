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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Papers.arxiv_2605_01875.DiffusionIdentity
import Papers.arxiv_2605_01875.HardyInequality
import Papers.arxiv_2605_01875.WeightedCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The Power-Weight Spectrum for the Swirl Rate

Power-weighted swirl-rate energy identity, parameter dictionary, sharp two-parameter coercivity
phase diagram, compression-to-coercivity ratio, radial-strain form-bound threshold, and
Navier--Stokes scaling gap on $(0, \infty) \times \mathbb{R}$, proved under standard Lean axioms.

## Main declarations

* `hasDerivAt_swirlEnergy`, `one_div_mul_deriv_swirlEnergy`, `swirl_weighted_energy_identity`,
  `swirl_weighted_energy_identity_diffusionForm`, `swirl_radial_strain_coeff_eq_zero_iff`:
  time differentiation, weighted $F^p$ energy identity, and uniqueness of $\alpha = 2p + 1$.
* `parameter_dictionary_d_iff`, `parameter_dictionary_d_critical`,
  `parameter_dictionary_weighted_swirl_norm`, `parameter_dictionary_weighted_circ_norm`,
  `parameter_dictionary_scale_balanced`: weighted-swirl and weighted-circulation dictionary.
* `diffusionForm_coercive_le_three`, `diffusionForm_coercive_le_three_sharp`,
  `diffusionForm_anisotropic_lower_bound`, `diffusionForm_anisotropic_lower_bound_of_integrable`,
  `weighted_hardy_halfPower`, `diffusionForm_anisotropic_lower_bound_halfPower`,
  `diffusionForm_coercive_gap`, `diffusionForm_coercive_gap_sharp`,
  `diffusionForm_critical_nonneg`, `diffusionForm_critical_no_gap`,
  `diffusionForm_supercritical_indefinite`, `no_power_weight_cancels_strain_and_retains_gap`:
  sharp phase diagram for $\mathcal{D}_{\alpha, p}$ and the power-weight no-go principle.
* `compressionCoercivityRatio`, `compressionCoercivityRatio_eq`,
  `compressionCoercivityRatio_strictMono`, `compressionCoercivityRatio_at_three`,
  `compressionCoercivityRatio_min_at_three`: compression-to-coercivity ratio and $\alpha = 3$
  minimality.
* `swirlFormBoundThreshold`, `swirl_formbound_threshold_iff`,
  `swirl_formbound_threshold_strictAnti`, `swirl_formbound_threshold_at_three`,
  `swirl_formbound_threshold_max_at_three`, `swirl_formbound_absorption`: optimal form-bound
  threshold and closed weighted energy dissipation inequality.
* `navierStokesScaling`, `swirlEnergy_navierStokesScaling`, `scaling_exponent_eq_zero_iff`,
  `scaling_vs_cancellation_gap`, `no_scale_invariant_weight_cancels_strain`: Navier--Stokes
  scaling law for $Z_{\alpha, p}$ and the three-power gap $\alpha_{\mathrm{can}} -
  \alpha_{\mathrm{sc}} = 3$.

## Source correspondence

* `main.tex` (`arXiv:2605.01875`), Section 3:
  * Theorem 3.1 (`thm:Fidentity`, `\eqref{eq:Fweighted}`): `hasDerivAt_swirlEnergy`,
    `swirl_weighted_energy_identity`, `swirl_weighted_energy_identity_diffusionForm`,
    `swirl_radial_strain_coeff_eq_zero_iff`.
  * Remark 3.2 (`rem:parameter-dictionary`, `\eqref{eq:d-dictionary}`):
    `parameter_dictionary_d_iff`, `parameter_dictionary_d_critical`,
    `parameter_dictionary_weighted_swirl_norm`, `parameter_dictionary_weighted_circ_norm`,
    `parameter_dictionary_scale_balanced`.
  * Theorem 3.3 (`thm:phase`, `\eqref{eq:radgap}`): `diffusionForm_coercive_le_three`,
    `diffusionForm_coercive_le_three_sharp`, `diffusionForm_anisotropic_lower_bound`,
    `diffusionForm_coercive_gap`, `diffusionForm_coercive_gap_sharp`,
    `diffusionForm_critical_nonneg`, `diffusionForm_critical_no_gap`,
    `diffusionForm_supercritical_indefinite`, `no_power_weight_cancels_strain_and_retains_gap`.
  * Corollary 3.4 (`cor:ratio`, `\eqref{eq:ratio}`): `compressionCoercivityRatio`,
    `compressionCoercivityRatio_eq`, `compressionCoercivityRatio_strictMono`,
    `compressionCoercivityRatio_min_at_three`.
  * Corollary 3.5 (`cor:F-formbound`, `\eqref{eq:F-formbound}`, `\eqref{eq:F-formbound-threshold}`):
    `swirlFormBoundThreshold`, `swirl_formbound_threshold_iff`,
    `swirl_formbound_threshold_strictAnti`, `swirl_formbound_threshold_max_at_three`,
    `swirl_formbound_absorption`.
  * Corollary 3.6 (`cor:scaling-gap`): `navierStokesScaling`, `swirlEnergy_navierStokesScaling`,
    `scaling_exponent_eq_zero_iff`, `scaling_vs_cancellation_gap`,
    `no_scale_invariant_weight_cancels_strain`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.PDE Topology
open scoped ENNReal

namespace Papers.arxiv_2605_01875

/-! ### 1. Time differentiation of weighted swirl energy and the weighted energy identity -/

private lemma hasDerivAt_abs_rpow_gt_one {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ p) (p * |s| ^ (p - 2) * s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hneg : (fun x : ℝ ↦ |x| ^ p) =ᶠ[𝓝 s] fun x ↦ (-x) ^ p :=
      Filter.eventually_of_mem (Iio_mem_nhds hs) fun x hx ↦ by dsimp only; rw [abs_of_neg hx]
    have hd : HasDerivAt (fun x : ℝ ↦ (-x) ^ p) (p * (-s) ^ (p - 1) * (-1)) s := by
      have h2 := (Real.hasDerivAt_rpow_const (x := -s) (p := p) (Or.inl (neg_pos.mpr hs).ne')).comp
        s (hasDerivAt_id s).neg
      simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using h2
    refine (hd.congr_of_eventuallyEq hneg).congr_deriv ?_
    rw [abs_of_neg hs, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add (neg_pos.mpr hs),
      Real.rpow_one]
    ring
  · rw [mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have ht := ((continuous_abs.continuousAt (x := (0 : ℝ))).rpow_const
        (Or.inr hp1.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      rwa [abs_zero, Real.zero_rpow hp1.ne'] at ht
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have ht_pos : 0 < |t| := abs_pos.mpr ht
    rw [zero_add, abs_zero, Real.zero_rpow (by linarith : p ≠ 0), sub_zero, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg ht_pos.le p),
      ← Real.rpow_neg_one |t|, ← Real.rpow_add ht_pos, show -1 + p = p - 1 by ring]
  · have hpos : (fun x : ℝ ↦ |x| ^ p) =ᶠ[𝓝 s] fun x ↦ x ^ p :=
      Filter.eventually_of_mem (Ioi_mem_nhds hs) fun x hx ↦ by dsimp only; rw [abs_of_pos hx]
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * s ^ (p - 1)) s := by
      simpa using Real.hasDerivAt_rpow_const (x := s) (p := p) (Or.inl hs.ne')
    refine (hd.congr_of_eventuallyEq hpos).congr_deriv ?_
    rw [abs_of_pos hs, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hs, Real.rpow_one]
    ring

private lemma abs_rpow_sub_two_mul_self_mul {p : ℝ} (hp : 1 < p) (s : ℝ) :
    |s| ^ (p - 2) * s * s = |s| ^ p := by
  by_cases hs : s = 0
  · subst hs; rw [mul_zero, abs_zero, Real.zero_rpow (by linarith : p ≠ 0)]
  · have hpos : 0 < |s| := abs_pos.mpr hs
    calc
      |s| ^ (p - 2) * s * s = |s| ^ (p - 2) * |s| ^ (2 : ℝ) := by
        rw [Real.rpow_two, sq_abs]; ring
      _ = |s| ^ (p - 2 + 2) := (Real.rpow_add hpos (p - 2) 2).symm
      _ = |s| ^ p := by ring_nf

private lemma abs_signed_rpow_sub_two {p : ℝ} (hp : 1 < p) (s : ℝ) :
    |(|s| ^ (p - 2) * s)| = |s| ^ (p - 1) := by
  by_cases hs : s = 0
  · subst hs; rw [mul_zero, abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne']
  · have hpos : 0 < |s| := abs_pos.mpr hs
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le (p - 2)),
      ← Real.rpow_add_one hpos.ne']
    ring_nf

private lemma ae_mem_meridionalHalfPlane (α : ℝ) :
    ∀ᵐ q ∂(meridionalMeasure α), q ∈ meridionalHalfPlane := by
  rw [meridionalMeasure_def]
  exact withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_meridionalHalfPlane)

private lemma continuousOn_partialRho_of_contDiffOn {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane) :
    ContinuousOn (partialRho f) meridionalHalfPlane := fun q hq ↦ by
  have h1 : ContDiffAt ℝ 1 (partialRho f) q :=
    contDiffAt_partialRho (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq)) (by norm_num)
  exact h1.continuousAt.continuousWithinAt

private lemma continuousOn_partialZ_of_contDiffOn {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane) :
    ContinuousOn (partialZ f) meridionalHalfPlane := fun q hq ↦ by
  have h1 : ContDiffAt ℝ 1 (partialZ f) q :=
    contDiffAt_partialZ (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq)) (by norm_num)
  exact h1.continuousAt.continuousWithinAt

private lemma continuousOn_besselLaplacian5 {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane) :
    ContinuousOn (besselLaplacian5 f) meridionalHalfPlane := by
  have hrr : ContinuousOn (partialRho (partialRho f)) meridionalHalfPlane := fun q hq ↦ by
    have h1 : ContDiffAt ℝ 1 (partialRho f) q :=
      contDiffAt_partialRho (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq)) (by norm_num)
    have h0 : ContDiffAt ℝ 0 (partialRho (partialRho f)) q := contDiffAt_partialRho h1 (by norm_num)
    exact h0.continuousAt.continuousWithinAt
  have hzz : ContinuousOn (partialZ (partialZ f)) meridionalHalfPlane := fun q hq ↦ by
    have h1 : ContDiffAt ℝ 1 (partialZ f) q :=
      contDiffAt_partialZ (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq)) (by norm_num)
    have h0 : ContDiffAt ℝ 0 (partialZ (partialZ f)) q := contDiffAt_partialZ h1 (by norm_num)
    exact h0.continuousAt.continuousWithinAt
  have hdiv : ContinuousOn (fun q : ℝ × ℝ ↦ (3 : ℝ) / q.1) meridionalHalfPlane :=
    continuousOn_const.div continuous_fst.continuousOn fun q hq ↦
      ((mem_meridionalHalfPlane_iff q).mp hq).ne'
  refine ((hrr.add (hdiv.mul (continuousOn_partialRho_of_contDiffOn hf))).add hzz).congr
    fun q _ ↦ ?_
  rw [besselLaplacian5_apply]; rfl

private lemma aestronglyMeasurable_abs_rpow {f : ℝ × ℝ → ℝ} {μ : Measure (ℝ × ℝ)}
    (hf : AEStronglyMeasurable f μ) (γ : ℝ) :
    AEStronglyMeasurable (fun q ↦ |f q| ^ γ) μ :=
  ((hf.aemeasurable.norm.pow_const γ).aestronglyMeasurable).congr
    (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])

private lemma integrable_besselLaplacian5_mul_signed_rpow {α p : ℝ} (hp : 1 < p)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f meridionalHalfPlane)
    (hint_rr : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialRho (partialRho f) q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_r1 : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialRho f q| * q.1 ^ (α - 1))
      meridionalHalfPlane)
    (hint_zz : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialZ (partialZ f) q| * q.1 ^ α)
      meridionalHalfPlane) :
    Integrable (fun q ↦ |f q| ^ (p - 2) * f q * besselLaplacian5 f q) (meridionalMeasure α) := by
  rw [integrable_meridionalMeasure_iff]
  have hf_m : AEStronglyMeasurable f (volume.restrict meridionalHalfPlane) :=
    hf.continuousOn.aestronglyMeasurable measurableSet_meridionalHalfPlane
  have hmeas : AEStronglyMeasurable
      (fun q ↦ |f q| ^ (p - 2) * f q * besselLaplacian5 f q * q.1 ^ α)
      (volume.restrict meridionalHalfPlane) :=
    (((aestronglyMeasurable_abs_rpow hf_m (p - 2)).mul hf_m).mul
      ((continuousOn_besselLaplacian5 hf).aestronglyMeasurable
        measurableSet_meridionalHalfPlane)).mul
      (measurable_fst.pow_const α).aestronglyMeasurable
  refine ((hint_rr.add (hint_r1.const_mul 3)).add hint_zz).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq
  have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_signed_rpow_sub_two hp,
    abs_of_nonneg (Real.rpow_nonneg hr.le α), besselLaplacian5_apply]
  have htri :
      |partialRho (partialRho f) q + 3 / q.1 * partialRho f q + partialZ (partialZ f) q| ≤
        |partialRho (partialRho f) q| + (3 / q.1) * |partialRho f q| +
          |partialZ (partialZ f) q| := by
    have h1 := abs_add_le (partialRho (partialRho f) q + 3 / q.1 * partialRho f q)
      (partialZ (partialZ f) q)
    have h2 := abs_add_le (partialRho (partialRho f) q) (3 / q.1 * partialRho f q)
    rw [abs_mul, abs_of_pos (div_pos (by norm_num) hr)] at h2
    linarith
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (abs_nonneg (f q)) (p - 1)))
    (Real.rpow_nonneg hr.le α)
  have hpow : (3 / q.1) * q.1 ^ α = 3 * q.1 ^ (α - 1) := by
    rw [Real.rpow_sub hr, Real.rpow_one]; field_simp [hr.ne']
  calc
    |f q| ^ (p - 1) *
        |partialRho (partialRho f) q + 3 / q.1 * partialRho f q + partialZ (partialZ f) q| *
        q.1 ^ α
      ≤ |f q| ^ (p - 1) *
          (|partialRho (partialRho f) q| + (3 / q.1) * |partialRho f q| +
            |partialZ (partialZ f) q|) * q.1 ^ α := hstep
    _ = |f q| ^ (p - 1) * |partialRho (partialRho f) q| * q.1 ^ α +
          |f q| ^ (p - 1) * |partialRho f q| * ((3 / q.1) * q.1 ^ α) +
          |f q| ^ (p - 1) * |partialZ (partialZ f) q| * q.1 ^ α := by ring
    _ = |f q| ^ (p - 1) * |partialRho (partialRho f) q| * q.1 ^ α +
          3 * (|f q| ^ (p - 1) * |partialRho f q| * q.1 ^ (α - 1)) +
          |f q| ^ (p - 1) * |partialZ (partialZ f) q| * q.1 ^ α := by rw [hpow]; ring

/-- Leibniz differentiation in time of the power-weighted swirl energy
$Z_{\alpha, p}[F(t)] = \int |F(t)|^p\,d\mu_\alpha$ for every $p > 1$. -/
theorem hasDerivAt_swirlEnergy {α p t₀ ε : ℝ} (hp : 1 < p) (hε : 0 < ε)
    {F : ℝ → ℝ × ℝ → ℝ} {bound : ℝ × ℝ → ℝ}
    (hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun q ↦ |F t q| ^ p) (meridionalMeasure α))
    (hF_int : Integrable (fun q ↦ |F t₀ q| ^ p) (meridionalMeasure α))
    (hF'_meas : AEStronglyMeasurable
      (fun q ↦ |F t₀ q| ^ (p - 2) * F t₀ q * deriv (fun s ↦ F s q) t₀) (meridionalMeasure α))
    (hbound_int : Integrable bound (meridionalMeasure α))
    (hbound : ∀ᵐ q ∂(meridionalMeasure α), ∀ t ∈ Metric.ball t₀ ε,
      ‖p * |F t q| ^ (p - 2) * F t q * deriv (fun s ↦ F s q) t‖ ≤ bound q)
    (hdiff : ∀ᵐ q ∂(meridionalMeasure α), ∀ t ∈ Metric.ball t₀ ε,
      HasDerivAt (fun s ↦ F s q) (deriv (fun s ↦ F s q) t) t) :
    HasDerivAt (fun t ↦ swirlEnergy α p (F t))
      (p * ∫ q, |F t₀ q| ^ (p - 2) * F t₀ q * deriv (fun s ↦ F s q) t₀
        ∂(meridionalMeasure α)) t₀ := by
  have hF'_meas_p : AEStronglyMeasurable
      (fun q ↦ p * |F t₀ q| ^ (p - 2) * F t₀ q * deriv (fun s ↦ F s q) t₀)
      (meridionalMeasure α) :=
    (hF'_meas.const_mul p).congr (Eventually.of_forall fun _ ↦ by ring)
  have hdiff_pow : ∀ᵐ q ∂(meridionalMeasure α), ∀ t ∈ Metric.ball t₀ ε,
      HasDerivAt (fun s ↦ |F s q| ^ p)
        (p * |F t q| ^ (p - 2) * F t q * deriv (fun s ↦ F s q) t) t := by
    filter_upwards [hdiff] with q hq t ht
    exact (hasDerivAt_abs_rpow_gt_one hp (F t q)).comp t (hq t ht)
  have hleib := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ hε) hF_meas hF_int hF'_meas_p hbound hbound_int hdiff_pow
  have hpull :
      (∫ q, p * |F t₀ q| ^ (p - 2) * F t₀ q * deriv (fun s ↦ F s q) t₀
          ∂(meridionalMeasure α)) =
        p * ∫ q, |F t₀ q| ^ (p - 2) * F t₀ q * deriv (fun s ↦ F s q) t₀
          ∂(meridionalMeasure α) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  simpa only [swirlEnergy_def, hpull] using hleib.2

/-- Normalized time derivative of the weighted swirl energy:
$\frac{1}{p} \frac{d}{dt} Z_{\alpha, p}[F(t)]
= \int |F|^{p - 2} F F_t\,d\mu_\alpha$. -/
theorem one_div_mul_deriv_swirlEnergy {α p t₀ ε : ℝ} (hp : 1 < p) (hε : 0 < ε)
    {F : ℝ → ℝ × ℝ → ℝ} {bound : ℝ × ℝ → ℝ}
    (hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun q ↦ |F t q| ^ p) (meridionalMeasure α))
    (hF_int : Integrable (fun q ↦ |F t₀ q| ^ p) (meridionalMeasure α))
    (hF'_meas : AEStronglyMeasurable
      (fun q ↦ |F t₀ q| ^ (p - 2) * F t₀ q * deriv (fun s ↦ F s q) t₀) (meridionalMeasure α))
    (hbound_int : Integrable bound (meridionalMeasure α))
    (hbound : ∀ᵐ q ∂(meridionalMeasure α), ∀ t ∈ Metric.ball t₀ ε,
      ‖p * |F t q| ^ (p - 2) * F t q * deriv (fun s ↦ F s q) t‖ ≤ bound q)
    (hdiff : ∀ᵐ q ∂(meridionalMeasure α), ∀ t ∈ Metric.ball t₀ ε,
      HasDerivAt (fun s ↦ F s q) (deriv (fun s ↦ F s q) t) t) :
    (1 / p) * deriv (fun t ↦ swirlEnergy α p (F t)) t₀ =
      ∫ q, |F t₀ q| ^ (p - 2) * F t₀ q * deriv (fun s ↦ F s q) t₀
        ∂(meridionalMeasure α) := by
  have hp0 : p ≠ 0 := by linarith
  rw [(hasDerivAt_swirlEnergy hp hε hF_meas hF_int hF'_meas hbound_int hbound hdiff).deriv]
  field_simp [hp0]

/-- Power-weighted swirl-rate energy identity for every $p > 1$ and $\alpha \in \mathbb{R}$:
$$\frac{1}{p}\frac{d}{dt} Z_{\alpha, p}
  + \nu \frac{4(p-1)}{p^2} \int |\nabla H|^2\,d\mu_\alpha
  + \nu \frac{(3-\alpha)(\alpha-1)}{p} \int H^2\,d\mu_{\alpha-2}
  = \frac{\alpha - (2p+1)}{p} \int U |F|^p\,d\mu_\alpha, \qquad H = |F|^{p/2}.$$ -/
theorem swirl_weighted_energy_identity {α p ν t₀ ε : ℝ} (hp : 1 < p) (hε : 0 < ε)
    {uR uZ : ℝ × ℝ → ℝ} {F : ℝ → ℝ × ℝ → ℝ} {bound : ℝ × ℝ → ℝ}
    (huR : DifferentiableOn ℝ uR meridionalHalfPlane)
    (huZ : DifferentiableOn ℝ uZ meridionalHalfPlane)
    (hF_sp : ContDiffOn ℝ 2 (F t₀) meridionalHalfPlane)
    (hdiv : ∀ q ∈ meridionalHalfPlane, IsAxisymmetricDivergenceFreeAt uR uZ q)
    (hswirl : ∀ q ∈ meridionalHalfPlane, SatisfiesSwirlEqAt ν uR uZ F t₀ q)
    (hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun q ↦ |F t q| ^ p) (meridionalMeasure α))
    (hF_int : Integrable (fun q ↦ |F t₀ q| ^ p) (meridionalMeasure α))
    (hF'_meas : AEStronglyMeasurable
      (fun q ↦ |F t₀ q| ^ (p - 2) * F t₀ q * deriv (fun s ↦ F s q) t₀) (meridionalMeasure α))
    (hbound_int : Integrable bound (meridionalMeasure α))
    (hbound : ∀ᵐ q ∂(meridionalMeasure α), ∀ t ∈ Metric.ball t₀ ε,
      ‖p * |F t q| ^ (p - 2) * F t q * deriv (fun s ↦ F s q) t‖ ≤ bound q)
    (hdiff : ∀ᵐ q ∂(meridionalMeasure α), ∀ t ∈ Metric.ball t₀ ε,
      HasDerivAt (fun s ↦ F s q) (deriv (fun s ↦ F s q) t) t)
    (hint_ur1 : IntegrableOn (fun q ↦ partialRho uR q * |F t₀ q| ^ p * q.1 ^ α)
      meridionalHalfPlane)
    (hint_ur2 : IntegrableOn
      (fun q ↦ uR q * (|F t₀ q| ^ (p - 2) * F t₀ q * partialRho (F t₀) q) * q.1 ^ α)
      meridionalHalfPlane)
    (hint_ur3 : IntegrableOn (fun q ↦ uR q * |F t₀ q| ^ p * q.1 ^ (α - 1)) meridionalHalfPlane)
    (hint_uz0 : IntegrableOn (fun q ↦ uZ q * |F t₀ q| ^ p * q.1 ^ α) meridionalHalfPlane)
    (hint_uz1 : IntegrableOn (fun q ↦ partialZ uZ q * |F t₀ q| ^ p * q.1 ^ α)
      meridionalHalfPlane)
    (hint_uz2 : IntegrableOn
      (fun q ↦ uZ q * (|F t₀ q| ^ (p - 2) * F t₀ q * partialZ (F t₀) q) * q.1 ^ α)
      meridionalHalfPlane)
    (h0_u : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * |F t₀ (r, z)| ^ p * r ^ α) (𝓝[>] 0) (𝓝 0))
    (htop_u : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * |F t₀ (r, z)| ^ p * r ^ α) atTop (𝓝 0))
    (hint_rr : IntegrableOn
      (fun q ↦ |F t₀ q| ^ (p - 1) * |partialRho (partialRho (F t₀)) q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_r1 : IntegrableOn
      (fun q ↦ |F t₀ q| ^ (p - 1) * |partialRho (F t₀) q| * q.1 ^ (α - 1)) meridionalHalfPlane)
    (hint_zz : IntegrableOn
      (fun q ↦ |F t₀ q| ^ (p - 1) * |partialZ (partialZ (F t₀)) q| * q.1 ^ α) meridionalHalfPlane)
    (hint_z0 : IntegrableOn
      (fun q ↦ |F t₀ q| ^ (p - 1) * |partialZ (F t₀) q| * q.1 ^ α) meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (halfPower p (F t₀)) q * q.1 ^ α)
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |F t₀ q| ^ p * q.1 ^ (α - 2)) meridionalHalfPlane)
    (h0_r : ∀ᵐ z : ℝ, Tendsto
      (fun r ↦ |F t₀ (r, z)| ^ (p - 1) * |partialRho (F t₀) (r, z)| * r ^ α) (𝓝[>] 0) (𝓝 0))
    (htop_r : ∀ᵐ z : ℝ, Tendsto
      (fun r ↦ |F t₀ (r, z)| ^ (p - 1) * |partialRho (F t₀) (r, z)| * r ^ α) atTop (𝓝 0))
    (h0_f : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F t₀ (r, z)| ^ p * r ^ (α - 1)) (𝓝[>] 0) (𝓝 0))
    (htop_f : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F t₀ (r, z)| ^ p * r ^ (α - 1)) atTop (𝓝 0)) :
    (1 / p) * deriv (fun t ↦ swirlEnergy α p (F t)) t₀ +
        ν * (4 * (p - 1) / p ^ 2) *
          ∫ q, gradSq2D (halfPower p (F t₀)) q ∂(meridionalMeasure α) +
        ν * ((3 - α) * (α - 1) / p) *
          ∫ q, halfPower p (F t₀) q ^ 2 ∂(meridionalMeasure (α - 2)) =
      ((α - (2 * p + 1)) / p) *
        ∫ q, radialStrain uR q * |F t₀ q| ^ p ∂(meridionalMeasure α) := by
  have hp0 : p ≠ 0 := by linarith
  have hp_pos : 0 < p := by linarith
  have hdt := one_div_mul_deriv_swirlEnergy hp hε hF_meas hF_int hF'_meas hbound_int hbound hdiff
  have htrans := weighted_transport_rpow_eq hp huR huZ (hF_sp.differentiableOn (by norm_num)) hdiv
    hint_ur1 hint_ur2 hint_ur3 hint_uz0 hint_uz1 hint_uz2 h0_u htop_u
  have hdiff_id := diffusion_identity hp hF_sp hint_rr hint_r1 hint_zz hint_z0 hint_grad hint_mass
    h0_r htop_r h0_f htop_f
  have hint_dt : Integrable
      (fun q ↦ |F t₀ q| ^ (p - 2) * F t₀ q * deriv (fun s ↦ F s q) t₀) (meridionalMeasure α) := by
    refine (hbound_int.div_const p).mono' hF'_meas ?_
    filter_upwards [hbound] with q hq
    have hqt0 := hq t₀ (Metric.mem_ball_self hε)
    rw [Real.norm_eq_abs] at hqt0 ⊢
    have heq : |p * |F t₀ q| ^ (p - 2) * F t₀ q * deriv (fun s ↦ F s q) t₀| =
        p * |(|F t₀ q| ^ (p - 2) * F t₀ q * deriv (fun s ↦ F s q) t₀)| := by
      rw [show p * |F t₀ q| ^ (p - 2) * F t₀ q * deriv (fun s ↦ F s q) t₀ =
          p * (|F t₀ q| ^ (p - 2) * F t₀ q * deriv (fun s ↦ F s q) t₀) by ring,
        abs_mul, abs_of_pos hp_pos]
    exact (le_div_iff₀' hp_pos).mpr (heq ▸ hqt0)
  have hint_trans : Integrable
      (fun q ↦ (uR q * partialRho (F t₀) q + uZ q * partialZ (F t₀) q) *
        (|F t₀ q| ^ (p - 2) * F t₀ q)) (meridionalMeasure α) := by
    rw [integrable_meridionalMeasure_iff]
    exact (hint_ur2.add hint_uz2).congr (Eventually.of_forall fun _ ↦ by
      dsimp only [Pi.add_apply]; ring)
  have hint_lap : Integrable
      (fun q ↦ ν * (|F t₀ q| ^ (p - 2) * F t₀ q * besselLaplacian5 (F t₀) q))
      (meridionalMeasure α) :=
    (integrable_besselLaplacian5_mul_signed_rpow hp hF_sp hint_rr hint_r1 hint_zz).const_mul ν
  have hint_strain : Integrable (fun q ↦ 2 * (radialStrain uR q * |F t₀ q| ^ p))
      (meridionalMeasure α) := by
    refine Integrable.const_mul ?_ 2
    rw [integrable_meridionalMeasure_iff]
    refine hint_ur3.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq
    have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
    rw [radialStrain_apply, Real.rpow_sub hr, Real.rpow_one]
    field_simp [hr.ne']
  have hpointwise : ∀ᵐ q ∂(meridionalMeasure α),
      |F t₀ q| ^ (p - 2) * F t₀ q * deriv (fun s ↦ F s q) t₀ +
          (uR q * partialRho (F t₀) q + uZ q * partialZ (F t₀) q) *
            (|F t₀ q| ^ (p - 2) * F t₀ q) =
        ν * (|F t₀ q| ^ (p - 2) * F t₀ q * besselLaplacian5 (F t₀) q) -
          2 * (radialStrain uR q * |F t₀ q| ^ p) := by
    filter_upwards [ae_mem_meridionalHalfPlane α] with q hq
    have hsw := (satisfiesSwirlEqAt_iff ν uR uZ F t₀ q).mp (hswirl q hq)
    have hmul := congrArg (fun x ↦ |F t₀ q| ^ (p - 2) * F t₀ q * x) hsw
    have hpow := abs_rpow_sub_two_mul_self_mul hp (F t₀ q)
    calc
      |F t₀ q| ^ (p - 2) * F t₀ q * deriv (fun s ↦ F s q) t₀ +
          (uR q * partialRho (F t₀) q + uZ q * partialZ (F t₀) q) *
            (|F t₀ q| ^ (p - 2) * F t₀ q)
        = |F t₀ q| ^ (p - 2) * F t₀ q *
            (deriv (fun s ↦ F s q) t₀ + uR q * partialRho (F t₀) q +
              uZ q * partialZ (F t₀) q) := by ring
      _ = |F t₀ q| ^ (p - 2) * F t₀ q *
            (ν * besselLaplacian5 (F t₀) q - 2 * radialStrain uR q * F t₀ q) := hmul
      _ = ν * (|F t₀ q| ^ (p - 2) * F t₀ q * besselLaplacian5 (F t₀) q) -
            2 * (radialStrain uR q * (|F t₀ q| ^ (p - 2) * F t₀ q * F t₀ q)) := by ring
      _ = ν * (|F t₀ q| ^ (p - 2) * F t₀ q * besselLaplacian5 (F t₀) q) -
            2 * (radialStrain uR q * |F t₀ q| ^ p) := by rw [hpow]
  have hint_eq := integral_congr_ae hpointwise
  rw [integral_add hint_dt hint_trans, integral_sub hint_lap hint_strain,
    integral_const_mul, integral_const_mul, ← hdt, htrans, hdiff_id] at hint_eq
  have hcoeff : (α - 1) / p - 2 = (α - (2 * p + 1)) / p := by field_simp [hp0]; ring
  rw [← hcoeff]
  linarith [hint_eq]

/-- Companion form of `swirl_weighted_energy_identity` grouping the two viscous terms into the full
diffusion quadratic form `diffusionForm α p (halfPower p (F t₀))`. -/
theorem swirl_weighted_energy_identity_diffusionForm {α p ν t₀ ε : ℝ} (hp : 1 < p) (hε : 0 < ε)
    {uR uZ : ℝ × ℝ → ℝ} {F : ℝ → ℝ × ℝ → ℝ} {bound : ℝ × ℝ → ℝ}
    (huR : DifferentiableOn ℝ uR meridionalHalfPlane)
    (huZ : DifferentiableOn ℝ uZ meridionalHalfPlane)
    (hF_sp : ContDiffOn ℝ 2 (F t₀) meridionalHalfPlane)
    (hdiv : ∀ q ∈ meridionalHalfPlane, IsAxisymmetricDivergenceFreeAt uR uZ q)
    (hswirl : ∀ q ∈ meridionalHalfPlane, SatisfiesSwirlEqAt ν uR uZ F t₀ q)
    (hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun q ↦ |F t q| ^ p) (meridionalMeasure α))
    (hF_int : Integrable (fun q ↦ |F t₀ q| ^ p) (meridionalMeasure α))
    (hF'_meas : AEStronglyMeasurable
      (fun q ↦ |F t₀ q| ^ (p - 2) * F t₀ q * deriv (fun s ↦ F s q) t₀) (meridionalMeasure α))
    (hbound_int : Integrable bound (meridionalMeasure α))
    (hbound : ∀ᵐ q ∂(meridionalMeasure α), ∀ t ∈ Metric.ball t₀ ε,
      ‖p * |F t q| ^ (p - 2) * F t q * deriv (fun s ↦ F s q) t‖ ≤ bound q)
    (hdiff : ∀ᵐ q ∂(meridionalMeasure α), ∀ t ∈ Metric.ball t₀ ε,
      HasDerivAt (fun s ↦ F s q) (deriv (fun s ↦ F s q) t) t)
    (hint_ur1 : IntegrableOn (fun q ↦ partialRho uR q * |F t₀ q| ^ p * q.1 ^ α)
      meridionalHalfPlane)
    (hint_ur2 : IntegrableOn
      (fun q ↦ uR q * (|F t₀ q| ^ (p - 2) * F t₀ q * partialRho (F t₀) q) * q.1 ^ α)
      meridionalHalfPlane)
    (hint_ur3 : IntegrableOn (fun q ↦ uR q * |F t₀ q| ^ p * q.1 ^ (α - 1)) meridionalHalfPlane)
    (hint_uz0 : IntegrableOn (fun q ↦ uZ q * |F t₀ q| ^ p * q.1 ^ α) meridionalHalfPlane)
    (hint_uz1 : IntegrableOn (fun q ↦ partialZ uZ q * |F t₀ q| ^ p * q.1 ^ α)
      meridionalHalfPlane)
    (hint_uz2 : IntegrableOn
      (fun q ↦ uZ q * (|F t₀ q| ^ (p - 2) * F t₀ q * partialZ (F t₀) q) * q.1 ^ α)
      meridionalHalfPlane)
    (h0_u : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * |F t₀ (r, z)| ^ p * r ^ α) (𝓝[>] 0) (𝓝 0))
    (htop_u : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * |F t₀ (r, z)| ^ p * r ^ α) atTop (𝓝 0))
    (hint_rr : IntegrableOn
      (fun q ↦ |F t₀ q| ^ (p - 1) * |partialRho (partialRho (F t₀)) q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_r1 : IntegrableOn
      (fun q ↦ |F t₀ q| ^ (p - 1) * |partialRho (F t₀) q| * q.1 ^ (α - 1)) meridionalHalfPlane)
    (hint_zz : IntegrableOn
      (fun q ↦ |F t₀ q| ^ (p - 1) * |partialZ (partialZ (F t₀)) q| * q.1 ^ α) meridionalHalfPlane)
    (hint_z0 : IntegrableOn
      (fun q ↦ |F t₀ q| ^ (p - 1) * |partialZ (F t₀) q| * q.1 ^ α) meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (halfPower p (F t₀)) q * q.1 ^ α)
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |F t₀ q| ^ p * q.1 ^ (α - 2)) meridionalHalfPlane)
    (h0_r : ∀ᵐ z : ℝ, Tendsto
      (fun r ↦ |F t₀ (r, z)| ^ (p - 1) * |partialRho (F t₀) (r, z)| * r ^ α) (𝓝[>] 0) (𝓝 0))
    (htop_r : ∀ᵐ z : ℝ, Tendsto
      (fun r ↦ |F t₀ (r, z)| ^ (p - 1) * |partialRho (F t₀) (r, z)| * r ^ α) atTop (𝓝 0))
    (h0_f : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F t₀ (r, z)| ^ p * r ^ (α - 1)) (𝓝[>] 0) (𝓝 0))
    (htop_f : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F t₀ (r, z)| ^ p * r ^ (α - 1)) atTop (𝓝 0)) :
    (1 / p) * deriv (fun t ↦ swirlEnergy α p (F t)) t₀ +
        ν * diffusionForm α p (halfPower p (F t₀)) =
      ((α - (2 * p + 1)) / p) *
        ∫ q, radialStrain uR q * |F t₀ q| ^ p ∂(meridionalMeasure α) := by
  have hid := swirl_weighted_energy_identity hp hε huR huZ hF_sp hdiv hswirl hF_meas hF_int
    hF'_meas hbound_int hbound hdiff hint_ur1 hint_ur2 hint_ur3 hint_uz0 hint_uz1 hint_uz2
    h0_u htop_u hint_rr hint_r1 hint_zz hint_z0 hint_grad hint_mass h0_r htop_r h0_f htop_f
  rw [diffusionForm_def]
  linarith

/-- Uniqueness of the radial-strain cancellation weight: for $p > 1$, the stretching coefficient
$(\alpha - (2p + 1)) / p$ vanishes if and only if $\alpha = 2p + 1$. -/
theorem swirl_radial_strain_coeff_eq_zero_iff {α p : ℝ} (hp : 1 < p) :
    (α - (2 * p + 1)) / p = 0 ↔ α = 2 * p + 1 := by
  have hp0 : p ≠ 0 := by linarith
  rw [div_eq_zero_iff]
  simp [hp0, sub_eq_zero]

/-! ### 2. Parameter dictionary for weighted swirl and weighted circulation norms -/

/-- Algebraic dictionary between radial exponent $\alpha$ and the weighted angular-velocity
exponent $d$: $\alpha = p(d + 1) + 1 \iff d = (\alpha - p - 1)/p$. -/
theorem parameter_dictionary_d_iff {α p d : ℝ} (hp : 1 < p) :
    α = p * (d + 1) + 1 ↔ d = (α - p - 1) / p := by
  have hp0 : p ≠ 0 := by linarith
  constructor <;> intro h <;> rw [h] <;> field_simp [hp0] <;> ring

/-- The stretching-cancellation line $\alpha = 2p + 1$ corresponds precisely to $d = 1$. -/
theorem parameter_dictionary_d_critical {p d : ℝ} (hp : 1 < p) :
    p * (d + 1) + 1 = 2 * p + 1 ↔ d = 1 := by
  have hp0 : p ≠ 0 := by linarith
  constructor <;> intro h
  · exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : p * (d - 1) = 0)).resolve_left hp0)
  · rw [h]; ring

/-- Identification of the three-dimensional weighted angular-velocity $L^p$ energy (suppressing
$2\pi$) with $Z_{p(d+1)+1, p}[F]$, where $u^\theta = r F$. -/
theorem parameter_dictionary_weighted_swirl_norm {p d : ℝ} (F : ℝ × ℝ → ℝ) :
    ∫ q, |q.1 ^ d * (q.1 * F q)| ^ p ∂(meridionalMeasure 1) =
      swirlEnergy (p * (d + 1) + 1) p F := by
  rw [swirlEnergy_def, integral_meridionalMeasure_eq, integral_meridionalMeasure_eq]
  refine setIntegral_congr_fun measurableSet_meridionalHalfPlane fun q hq ↦ ?_
  have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
  have hr1 : q.1 ^ d * q.1 = q.1 ^ (d + 1) := (Real.rpow_add_one hr.ne' d).symm
  have habs : |q.1 ^ d * (q.1 * F q)| = q.1 ^ (d + 1) * |F q| := by
    rw [← mul_assoc, hr1, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr (d + 1))]
  rw [habs, Real.mul_rpow (Real.rpow_nonneg hr.le (d + 1)) (abs_nonneg (F q)),
    ← Real.rpow_mul hr.le, mul_right_comm, ← Real.rpow_add hr, mul_comm]
  congr 2
  ring

/-- Identification of the three-dimensional weighted circulation $L^p$ energy of
$u_a = \Gamma / r^a$ (suppressing $2\pi$) with $Z_{2p + 1 - ap, p}[F]$. -/
theorem parameter_dictionary_weighted_circ_norm {p a : ℝ} (F : ℝ × ℝ → ℝ) :
    ∫ q, |swirlCirculation F q / q.1 ^ a| ^ p ∂(meridionalMeasure 1) =
      swirlEnergy (2 * p + 1 - a * p) p F := by
  rw [swirlEnergy_def, integral_meridionalMeasure_eq, integral_meridionalMeasure_eq]
  refine setIntegral_congr_fun measurableSet_meridionalHalfPlane fun q hq ↦ ?_
  have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
  have hdiv : swirlCirculation F q / q.1 ^ a = q.1 ^ (2 - a) * F q := by
    rw [swirlCirculation_apply, mul_div_right_comm, ← Real.rpow_two q.1, ← Real.rpow_sub hr]
  have habs : |swirlCirculation F q / q.1 ^ a| = q.1 ^ (2 - a) * |F q| := by
    rw [hdiv, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr (2 - a))]
  rw [habs, Real.mul_rpow (Real.rpow_nonneg hr.le (2 - a)) (abs_nonneg (F q)),
    ← Real.rpow_mul hr.le, mul_right_comm, ← Real.rpow_add hr, mul_comm]
  congr 2
  ring

/-- In the weighted circulation parametrization $\alpha = 2p + 1 - ap$, the scale-invariant line
$\alpha = 2p - 2$ coincides with the scale-balanced relation $a p = 3$. -/
theorem parameter_dictionary_scale_balanced {p a : ℝ} :
    2 * p + 1 - a * p = 2 * p - 2 ↔ a * p = 3 := by
  constructor <;> intro h <;> linarith

/-! ### 3. Sharp two-parameter phase diagram for the full diffusion form -/

/-- Exact algebraic difference between the axial diffusion coefficient $4(p-1)/p^2$ and the sharp
Hardy coercive gap $c_{\alpha, p}$ for $\alpha > 1$ and $p > 1$. -/
theorem full_coeff_sub_coercivityGap {α p : ℝ} (hα : 1 < α) (hp : 1 < p) :
    4 * (p - 1) / p ^ 2 - coercivityGap α p = 4 * (α - 3) / (p * (α - 1)) := by
  have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  have hp0 : p ≠ 0 := by linarith
  rw [coercivityGap_apply]
  field_simp [hα1, hp0]
  ring

/-- For $\alpha \ge 3$ and $p > 1$, the radial Hardy gap never exceeds the full axial diffusion
coefficient $4(p-1)/p^2$. -/
theorem coercivityGap_le_full_coeff {α p : ℝ} (hα3 : 3 ≤ α) (hp : 1 < p) :
    coercivityGap α p ≤ 4 * (p - 1) / p ^ 2 := by
  have hα1 : 1 < α := by linarith
  have hdiff := full_coeff_sub_coercivityGap hα1 hp
  have hnn : 0 ≤ 4 * (α - 3) / (p * (α - 1)) := by
    have h1 : 0 ≤ α - 3 := sub_nonneg.mpr hα3
    have h2 : 0 < p := by linarith
    have h3 : 0 < α - 1 := sub_pos.mpr hα1
    positivity
  linarith

/-- Strict positivity of the coercive gap $c_{\alpha, p}$ on the subcritical interval
$1 < \alpha < 2p + 1$. -/
theorem coercivityGap_pos {α p : ℝ} (hα1 : 1 < α) (hα_lt : α < 2 * p + 1) (hp : 1 < p) :
    0 < coercivityGap α p := by
  rw [coercivityGap_apply]
  have h1 : 0 < 2 * p + 1 - α := sub_pos.mpr hα_lt
  have h2 : 0 < p := by linarith
  have h3 : 0 < α - 1 := sub_pos.mpr hα1
  positivity

/-- Vanishing of the coercive gap at the critical line $\alpha = 2p + 1$. -/
theorem coercivityGap_critical (p : ℝ) : coercivityGap (2 * p + 1) p = 0 := by
  rw [coercivityGap_apply]; ring

/-- Strict negativity of the asymptotic diffusion ratio $c_{\alpha, p}$ in the supercritical regime
$\alpha > 2p + 1$. -/
theorem coercivityGap_neg {α p : ℝ} (hp : 1 < p) (hα : 2 * p + 1 < α) :
    coercivityGap α p < 0 := by
  rw [coercivityGap_apply]
  have hp0 : 0 < p := by linarith
  have hα1 : 0 < α - 1 := by linarith
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Sub-threshold regime ($1 < \alpha \le 3$): the zero-order term in $\mathcal{D}_{\alpha, p}$ is
nonnegative, yielding full coercivity with constant $4(p - 1) / p^2$. -/
theorem diffusionForm_coercive_le_three {α p : ℝ} (hα1 : 1 < α) (hα3 : α ≤ 3)
    (hp : 1 < p) (H : ℝ × ℝ → ℝ) :
    (4 * (p - 1) / p ^ 2) * ∫ q, gradSq2D H q ∂(meridionalMeasure α) ≤
      diffusionForm α p H := by
  rw [diffusionForm_def]
  have hcoeff : 0 ≤ (3 - α) * (α - 1) / p := by
    have h1 : 0 ≤ 3 - α := sub_nonneg.mpr hα3
    have h2 : 0 ≤ α - 1 := (sub_pos.mpr hα1).le
    have h3 : 0 < p := by linarith
    positivity
  have hprod : 0 ≤ ((3 - α) * (α - 1) / p) * ∫ q, H q ^ 2 ∂(meridionalMeasure (α - 2)) :=
    mul_nonneg hcoeff (integral_nonneg fun q ↦ sq_nonneg (H q))
  linarith

/-- Sharpness of the coercive constant $4(p - 1) / p^2$: for every $c > 4(p - 1) / p^2$, axially
compressed test functions $H_{4, L}$ ($L \downarrow 0$) achieve
$\mathcal{D}_{\alpha, p}[H] < c \int |\nabla H|^2\,d\mu_\alpha$. -/
theorem diffusionForm_coercive_le_three_sharp {α p c : ℝ}
    (hc : 4 * (p - 1) / p ^ 2 < c) :
    ∃ H, IsSmoothCompactMeridional H ∧
      diffusionForm α p H < c * ∫ q, gradSq2D H q ∂(meridionalMeasure α) := by
  have hev : ∀ᶠ L in 𝓝[>] (0 : ℝ),
      diffusionForm α p (hardyNearExtremizer α 4 L) /
        ∫ q, gradSq2D (hardyNearExtremizer α 4 L) q ∂(meridionalMeasure α) < c :=
    (tendsto_diffusionForm_div_grad_hardyNearExtremizer_small_axial α p).eventually
      (Iio_mem_nhds hc)
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hpos_ev : ∀ᶠ L in 𝓝[>] (0 : ℝ), 0 < L := self_mem_nhdsWithin
  obtain ⟨L, hL_pos, hlt⟩ := (hpos_ev.and hev).exists
  refine ⟨hardyNearExtremizer α 4 L,
    isSmoothCompactMeridional_hardyNearExtremizer le_rfl hL_pos, ?_⟩
  exact (div_lt_iff₀ (hardyNearExtremizer_grad_pos le_rfl hL_pos)).mp hlt

private lemma diffusionForm_anisotropic_of_hardy {α p : ℝ} (hα3 : 3 ≤ α) (hp : 1 < p)
    {H : ℝ × ℝ → ℝ}
    (hhardy : ∫ q, H q ^ 2 ∂(meridionalMeasure (α - 2)) ≤
      (4 / (α - 1) ^ 2) * ∫ q, partialRho H q ^ 2 ∂(meridionalMeasure α))
    (hint_r : IntegrableOn (fun q ↦ partialRho H q ^ 2 * q.1 ^ α) meridionalHalfPlane)
    (hint_z : IntegrableOn (fun q ↦ partialZ H q ^ 2 * q.1 ^ α) meridionalHalfPlane) :
    (4 * (p - 1) / p ^ 2) * ∫ q, partialZ H q ^ 2 ∂(meridionalMeasure α) +
        coercivityGap α p * ∫ q, partialRho H q ^ 2 ∂(meridionalMeasure α) ≤
      diffusionForm α p H := by
  have hα1 : 1 < α := by linarith
  have hα_ne : α - 1 ≠ 0 := (sub_pos.mpr hα1).ne'
  have hp0 : p ≠ 0 := by linarith
  have hcoeff_nonpos : (3 - α) * (α - 1) / p ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hα3) (sub_pos.mpr hα1).le) (by linarith)
  have hzero_lb := mul_le_mul_of_nonpos_left hhardy hcoeff_nonpos
  have hsplit : ∫ q, gradSq2D H q ∂(meridionalMeasure α) =
      (∫ q, partialRho H q ^ 2 ∂(meridionalMeasure α)) +
        ∫ q, partialZ H q ^ 2 ∂(meridionalMeasure α) := by
    have hcongr : (fun q ↦ gradSq2D H q) = fun q ↦ partialRho H q ^ 2 + partialZ H q ^ 2 :=
      funext fun q ↦ gradSq2D_apply H q
    rw [hcongr, integral_add ((integrable_meridionalMeasure_iff α _).mpr hint_r)
      ((integrable_meridionalMeasure_iff α _).mpr hint_z)]
  have hrad_coeff :
      4 * (p - 1) / p ^ 2 + ((3 - α) * (α - 1) / p) * (4 / (α - 1) ^ 2) =
        coercivityGap α p := by
    rw [coercivityGap_apply]; field_simp [hα_ne, hp0]; ring
  rw [diffusionForm_def, hsplit, ← hrad_coeff]
  linarith

/-- Anisotropic lower bound on the full diffusion form for $\alpha \ge 3$ and any sufficiently
regular, weighted-integrable amplitude $H$:
$$\frac{4(p-1)}{p^2} \int |H_z|^2\,d\mu_\alpha
  + c_{\alpha, p} \int |H_r|^2\,d\mu_\alpha
  \le \mathcal{D}_{\alpha, p}[H].$$ -/
theorem diffusionForm_anisotropic_lower_bound_of_integrable {α p : ℝ}
    (hα3 : 3 ≤ α) (hp : 1 < p) {H : ℝ × ℝ → ℝ}
    (hH_diff : ∀ q ∈ meridionalHalfPlane, DifferentiableAt ℝ H q)
    (hH_cont : ∀ z : ℝ, ContinuousOn (fun r ↦ partialRho H (r, z)) (Ioi (0 : ℝ)))
    (hint0 : IntegrableOn (fun q ↦ H q ^ 2 * q.1 ^ (α - 2)) meridionalHalfPlane)
    (hint_r : IntegrableOn (fun q ↦ partialRho H q ^ 2 * q.1 ^ α) meridionalHalfPlane)
    (hint_z : IntegrableOn (fun q ↦ partialZ H q ^ 2 * q.1 ^ α) meridionalHalfPlane) :
    (4 * (p - 1) / p ^ 2) * ∫ q, partialZ H q ^ 2 ∂(meridionalMeasure α) +
        coercivityGap α p * ∫ q, partialRho H q ^ 2 ∂(meridionalMeasure α) ≤
      diffusionForm α p H :=
  diffusionForm_anisotropic_of_hardy hα3 hp
    (weighted_hardy_inequality_of_integrable (by linarith) hH_diff hH_cont hint0 hint_r)
    hint_r hint_z

/-- Anisotropic lower bound on the full diffusion form for $\alpha \ge 3$ and smooth compactly
supported meridional test functions $H \in C_c^\infty((0, \infty) \times \mathbb{R})$. -/
theorem diffusionForm_anisotropic_lower_bound {α p : ℝ} (hα3 : 3 ≤ α) (hp : 1 < p)
    {H : ℝ × ℝ → ℝ} (hH : IsSmoothCompactMeridional H) :
    (4 * (p - 1) / p ^ 2) * ∫ q, partialZ H q ^ 2 ∂(meridionalMeasure α) +
        coercivityGap α p * ∫ q, partialRho H q ^ 2 ∂(meridionalMeasure α) ≤
      diffusionForm α p H :=
  diffusionForm_anisotropic_of_hardy hα3 hp (weighted_hardy_inequality (by linarith) hH)
    (hH.partialRho_mem.integrableOn_sq_mul_rpow α) (hH.partialZ_mem.integrableOn_sq_mul_rpow α)

/-! #### Half-power Hardy and anisotropic diffusion bounds for general $C^2$ fields -/

private lemma partialRho_sq_halfPower_ae_eq {p : ℝ} (hp : 1 < p) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane) :
    ∀ᵐ q ∂(volume.restrict meridionalHalfPlane),
      partialRho (halfPower p f) q ^ 2 = (p / 2) ^ 2 * |f q| ^ (p - 2) * partialRho f q ^ 2 ∧
        partialZ (halfPower p f) q ^ 2 = (p / 2) ^ 2 * |f q| ^ (p - 2) * partialZ f q ^ 2 := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := by linarith
  have hc_pos : 0 < 4 * (p - 1) / p ^ 2 := by positivity
  filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane,
    ae_ne_zero_or_gradSq2D_eq_zero hf, gradSq2D_halfPower_ae_eq hp hf] with q hq hcase hgrad_eq
  rcases hcase with hne | hgrad0
  · have hfq_diff : DifferentiableAt ℝ f q :=
      (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq)).differentiableAt (by norm_num)
    have hpow_sq : (|f q| ^ (p / 2 - 1)) ^ 2 = |f q| ^ (p - 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring
    have hd_abs : ∃ sgn : ℝ, sgn ^ 2 = 1 ∧
        HasDerivAt (fun x : ℝ ↦ |x| ^ (p / 2)) (sgn * (p / 2) * |f q| ^ (p / 2 - 1)) (f q) := by
      rcases lt_or_gt_of_ne hne with hs | hs
      · refine ⟨-1, by norm_num, ?_⟩
        have hneg : (fun x : ℝ ↦ |x| ^ (p / 2)) =ᶠ[𝓝 (f q)] fun x ↦ (-x) ^ (p / 2) :=
          Filter.eventually_of_mem (Iio_mem_nhds hs) fun x hx ↦ by dsimp only; rw [abs_of_neg hx]
        have hd := (Real.hasDerivAt_rpow_const (x := -f q) (p := p / 2)
          (Or.inl (neg_pos.mpr hs).ne')).comp (f q) (hasDerivAt_id (f q)).neg
        refine (hd.congr_of_eventuallyEq hneg).congr_deriv ?_
        rw [abs_of_neg hs]; ring
      · refine ⟨1, by norm_num, ?_⟩
        have hpos : (fun x : ℝ ↦ |x| ^ (p / 2)) =ᶠ[𝓝 (f q)] fun x ↦ x ^ (p / 2) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hs) fun x hx ↦ by dsimp only; rw [abs_of_pos hx]
        have hd := Real.hasDerivAt_rpow_const (x := f q) (p := p / 2) (Or.inl hs.ne')
        refine (hd.congr_of_eventuallyEq hpos).congr_deriv ?_
        rw [abs_of_pos hs]; ring
    obtain ⟨sgn, hsgn, hd_abs⟩ := hd_abs
    have hpr : partialRho (halfPower p f) q =
        sgn * (p / 2) * |f q| ^ (p / 2 - 1) * partialRho f q := by
      rw [partialRho_def, show (fun r ↦ halfPower p f (r, q.2)) =
          (fun x : ℝ ↦ |x| ^ (p / 2)) ∘ fun r ↦ f (r, q.2) from funext fun _ ↦ halfPower_apply ..]
      exact (hd_abs.comp q.1 (hasDerivAt_partialRho_slice hfq_diff)).deriv
    have hpz : partialZ (halfPower p f) q =
        sgn * (p / 2) * |f q| ^ (p / 2 - 1) * partialZ f q := by
      rw [partialZ_def, show (fun z ↦ halfPower p f (q.1, z)) =
          (fun x : ℝ ↦ |x| ^ (p / 2)) ∘ fun z ↦ f (q.1, z) from funext fun _ ↦ halfPower_apply ..]
      exact (hd_abs.comp q.2 (hasDerivAt_partialZ_slice hfq_diff)).deriv
    constructor
    · rw [hpr]; calc
        (sgn * (p / 2) * |f q| ^ (p / 2 - 1) * partialRho f q) ^ 2
          = sgn ^ 2 * (p / 2) ^ 2 * (|f q| ^ (p / 2 - 1)) ^ 2 * partialRho f q ^ 2 := by ring
        _ = (p / 2) ^ 2 * |f q| ^ (p - 2) * partialRho f q ^ 2 := by rw [hsgn, hpow_sq]; ring
    · rw [hpz]; calc
        (sgn * (p / 2) * |f q| ^ (p / 2 - 1) * partialZ f q) ^ 2
          = sgn ^ 2 * (p / 2) ^ 2 * (|f q| ^ (p / 2 - 1)) ^ 2 * partialZ f q ^ 2 := by ring
        _ = (p / 2) ^ 2 * |f q| ^ (p - 2) * partialZ f q ^ 2 := by rw [hsgn, hpow_sq]; ring
  · rw [hgrad0, mul_zero] at hgrad_eq
    have hH0 : gradSq2D (halfPower p f) q = 0 := (mul_eq_zero.mp hgrad_eq).resolve_left hc_pos.ne'
    rw [gradSq2D_apply] at hgrad0 hH0
    have hfr0 : partialRho f q ^ 2 = 0 := by
      nlinarith [sq_nonneg (partialRho f q), sq_nonneg (partialZ f q)]
    have hfz0 : partialZ f q ^ 2 = 0 := by
      nlinarith [sq_nonneg (partialRho f q), sq_nonneg (partialZ f q)]
    have hHr0 : partialRho (halfPower p f) q ^ 2 = 0 := by
      nlinarith [sq_nonneg (partialRho (halfPower p f) q), sq_nonneg (partialZ (halfPower p f) q)]
    have hHz0 : partialZ (halfPower p f) q ^ 2 = 0 := by
      nlinarith [sq_nonneg (partialRho (halfPower p f) q), sq_nonneg (partialZ (halfPower p f) q)]
    rw [hfr0, hfz0, hHr0, hHz0]; exact ⟨by ring, by ring⟩

private lemma integrableOn_partial_sq_halfPower {α p : ℝ} (hp : 1 < p) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (halfPower p f) q * q.1 ^ α)
      meridionalHalfPlane) :
    IntegrableOn (fun q ↦ partialRho (halfPower p f) q ^ 2 * q.1 ^ α) meridionalHalfPlane ∧
      IntegrableOn (fun q ↦ partialZ (halfPower p f) q ^ 2 * q.1 ^ α) meridionalHalfPlane := by
  have hf_m : AEStronglyMeasurable f (volume.restrict meridionalHalfPlane) :=
    hf.continuousOn.aestronglyMeasurable measurableSet_meridionalHalfPlane
  have hfr_m : AEStronglyMeasurable (partialRho f) (volume.restrict meridionalHalfPlane) :=
    (continuousOn_partialRho_of_contDiffOn hf).aestronglyMeasurable
      measurableSet_meridionalHalfPlane
  have hfz_m : AEStronglyMeasurable (partialZ f) (volume.restrict meridionalHalfPlane) :=
    (continuousOn_partialZ_of_contDiffOn hf).aestronglyMeasurable
      measurableSet_meridionalHalfPlane
  have hrpow_m : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ q.1 ^ α)
      (volume.restrict meridionalHalfPlane) := (measurable_fst.pow_const α).aestronglyMeasurable
  have hpow_m := aestronglyMeasurable_abs_rpow hf_m (p - 2)
  have hHr_m : AEStronglyMeasurable (fun q ↦ partialRho (halfPower p f) q ^ 2 * q.1 ^ α)
      (volume.restrict meridionalHalfPlane) :=
    (((hpow_m.const_mul ((p / 2) ^ 2)).mul (hfr_m.pow 2)).mul hrpow_m).congr <| by
      filter_upwards [partialRho_sq_halfPower_ae_eq hp hf] with q hq; rw [hq.1]; rfl
  have hHz_m : AEStronglyMeasurable (fun q ↦ partialZ (halfPower p f) q ^ 2 * q.1 ^ α)
      (volume.restrict meridionalHalfPlane) :=
    (((hpow_m.const_mul ((p / 2) ^ 2)).mul (hfz_m.pow 2)).mul hrpow_m).congr <| by
      filter_upwards [partialRho_sq_halfPower_ae_eq hp hf] with q hq; rw [hq.2]; rfl
  refine ⟨hint_grad.mono' hHr_m ?_, hint_grad.mono' hHz_m ?_⟩ <;>
  · filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq
    have hrα : 0 ≤ q.1 ^ α := Real.rpow_nonneg ((mem_meridionalHalfPlane_iff q).mp hq).le α
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hrα), gradSq2D_apply]
    first
    | exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) hrα
    | exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) hrα

private lemma rpow_add_le_add_rpow_of_le_one {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ1 : θ ≤ 1) : (a + b) ^ θ ≤ a ^ θ + b ^ θ := by
  by_cases ha0 : a = 0
  · subst ha0; rw [zero_add]; linarith [Real.rpow_nonneg le_rfl θ]
  by_cases hb0 : b = 0
  · subst hb0; rw [add_zero]; linarith [Real.rpow_nonneg le_rfl θ]
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
  have hle_u : a / (a + b) ≤ (a / (a + b)) ^ θ := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (div_pos ha_pos hab_pos) ((div_le_one hab_pos).mpr (by linarith)) hθ1
  have hle_v : b / (a + b) ≤ (b / (a + b)) ^ θ := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (div_pos hb_pos hab_pos) ((div_le_one hab_pos).mpr (by linarith)) hθ1
  have h1 : 1 ≤ a ^ θ / (a + b) ^ θ + b ^ θ / (a + b) ^ θ := by
    rw [← Real.div_rpow ha hab_pos.le, ← Real.div_rpow hb hab_pos.le]
    have hsum1 : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab_pos.ne']
    linarith
  have hpos_pow : 0 < (a + b) ^ θ := Real.rpow_pos_of_pos hab_pos θ
  have h2 := mul_le_mul_of_nonneg_right h1 hpos_pow.le
  rw [one_mul, add_mul, div_mul_cancel₀ _ hpos_pow.ne', div_mul_cancel₀ _ hpos_pow.ne'] at h2
  exact h2

private lemma continuous_signed_rpow_of_gt_one {q : ℝ} (hq : 1 < q) :
    Continuous (fun s : ℝ ↦ |s| ^ (q - 2) * s) := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s = 0
  · subst hs; rw [ContinuousAt, mul_zero]
    have hq1 : 0 < q - 1 := sub_pos.mpr hq
    have hlim : Tendsto (fun x : ℝ ↦ |x| ^ (q - 1)) (𝓝 0) (𝓝 0) := by
      simpa [abs_zero, Real.zero_rpow hq1.ne'] using
        ((continuous_abs.continuousAt (x := (0 : ℝ))).rpow_const (Or.inr hq1.le)).tendsto
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_signed_rpow_sub_two hq]
  · exact (continuous_abs.continuousAt.rpow_const (Or.inl (abs_ne_zero.mpr hs))).mul
      continuousAt_id

/-- Weighted Hardy inequality for the half-power amplitude $H = |f|^{p/2}$ of any $C^2$ field $f$
on $(0, \infty) \times \mathbb{R}$, valid for all $p > 1$ (including $1 < p \le 2$ with sign
changes) and all $\alpha > 1$. -/
theorem weighted_hardy_halfPower {α p : ℝ} (hα : 1 < α) (hp : 1 < p) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (halfPower p f) q * q.1 ^ α)
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |f q| ^ p * q.1 ^ (α - 2)) meridionalHalfPlane) :
    ∫ q, halfPower p f q ^ 2 ∂(meridionalMeasure (α - 2)) ≤
      (4 / (α - 1) ^ 2) * ∫ q, partialRho (halfPower p f) q ^ 2 ∂(meridionalMeasure α) := by
  have hint0 : IntegrableOn (fun q ↦ halfPower p f q ^ 2 * q.1 ^ (α - 2)) meridionalHalfPlane :=
    hint_mass.congr (Eventually.of_forall fun q ↦ by dsimp only; rw [halfPower_sq])
  have hint_r : IntegrableOn (fun q ↦ partialRho (halfPower p f) q ^ 2 * q.1 ^ α)
      meridionalHalfPlane := (integrableOn_partial_sq_halfPower hp hf hint_grad).1
  have hpow_f : ∀ q, (f q ^ 2) ^ (p / 4) = halfPower p f q := fun q ↦ by
    rw [halfPower_apply, ← sq_abs, ← Real.rpow_natCast |f q| 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; push_cast; ring
  rcases le_or_gt p 2 with hp2 | hp2
  · let Hε : ℝ → ℝ × ℝ → ℝ := fun ε q ↦ (f q ^ 2 + ε ^ 2) ^ (p / 4) - ε ^ (p / 2)
    have hHε_bound : ∀ {ε : ℝ}, 0 < ε → ∀ q, 0 ≤ Hε ε q ∧ Hε ε q ≤ halfPower p f q := by
      intro ε hε q; dsimp only [Hε]
      have hpow_eps : (ε ^ 2) ^ (p / 4) = ε ^ (p / 2) := by
        rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]; congr 1; push_cast; ring
      refine ⟨?_, ?_⟩
      · linarith [Real.rpow_le_rpow (sq_nonneg ε) (le_add_of_nonneg_left (sq_nonneg (f q)))
          (by linarith : (0 : ℝ) ≤ p / 4), hpow_eps]
      · linarith [rpow_add_le_add_rpow_of_le_one (sq_nonneg (f q)) (sq_nonneg ε)
          (by linarith : p / 4 ≤ 1), hpow_eps, hpow_f q]
    have hHε_diff : ∀ {ε : ℝ}, 0 < ε → ∀ q ∈ meridionalHalfPlane, DifferentiableAt ℝ (Hε ε) q := by
      intro ε hε q hq
      have hpos : f q ^ 2 + ε ^ 2 ≠ 0 := by positivity
      exact (((((hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq)).differentiableAt
        (by norm_num)).pow 2).add_const (ε ^ 2)).rpow_const (Or.inl hpos)).sub_const _
    have hHε_cont2 : ∀ {ε : ℝ}, 0 < ε → ContinuousOn (Hε ε) meridionalHalfPlane :=
      fun hε q hq ↦ (hHε_diff hε q hq).continuousAt.continuousWithinAt
    have hHε_hardy : ∀ {ε : ℝ}, 0 < ε →
        ∫ q, Hε ε q ^ 2 ∂(meridionalMeasure (α - 2)) ≤
          (4 / (α - 1) ^ 2) * ∫ q, partialRho (halfPower p f) q ^ 2 ∂(meridionalMeasure α) := by
      intro ε hε
      have hHε_pr : ∀ q ∈ meridionalHalfPlane,
          partialRho (Hε ε) q =
            (p / 2) * (f q ^ 2 + ε ^ 2) ^ (p / 4 - 1) * f q * partialRho f q := by
        intro q hq
        have hfd := (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq)).differentiableAt
          (by norm_num)
        have h1 : HasDerivAt (fun r ↦ f (r, q.2) ^ 2 + ε ^ 2) (2 * f q * partialRho f q) q.1 := by
          simpa [pow_one, mul_comm, mul_left_comm, mul_assoc] using
            ((hasDerivAt_partialRho_slice hfd).pow 2).add_const (ε ^ 2)
        have h2 : HasDerivAt (fun r ↦ Hε ε (r, q.2))
            ((p / 4) * (f q ^ 2 + ε ^ 2) ^ (p / 4 - 1) * (2 * f q * partialRho f q)) q.1 := by
          simpa [Hε, Function.comp_def] using
            ((Real.hasDerivAt_rpow_const (x := f q ^ 2 + ε ^ 2) (p := p / 4)
              (Or.inl (by positivity))).comp q.1 h1).sub_const (ε ^ (p / 2))
        rw [partialRho_def, h2.deriv]; ring
      have hHε_pr_cont : ContinuousOn (partialRho (Hε ε)) meridionalHalfPlane := by
        refine ContinuousOn.congr ?_ hHε_pr
        exact (((continuousOn_const.mul (((hf.continuousOn.pow 2).add continuousOn_const).rpow_const
          fun q _ ↦ Or.inl (by dsimp only [Pi.add_apply, Pi.pow_apply]; positivity))).mul
          hf.continuousOn).mul (continuousOn_partialRho_of_contDiffOn hf))
      have hHε_cont : ∀ z : ℝ, ContinuousOn (fun r ↦ partialRho (Hε ε) (r, z)) (Ioi (0 : ℝ)) :=
        fun z ↦ hHε_pr_cont.comp (continuousOn_id.prodMk continuousOn_const) fun r hr ↦
          (mem_meridionalHalfPlane_iff (r, z)).mpr hr
      have hint0_ε : IntegrableOn (fun q ↦ Hε ε q ^ 2 * q.1 ^ (α - 2)) meridionalHalfPlane := by
        refine hint0.mono' (((hHε_cont2 hε).pow 2).aestronglyMeasurable
          measurableSet_meridionalHalfPlane |>.mul
          (measurable_fst.pow_const (α - 2)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq
        have hr := (mem_meridionalHalfPlane_iff q).mp hq
        have hb := hHε_bound hε q
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hr.le _))]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.1 hb.2 2) (Real.rpow_nonneg hr.le _)
      have hpr_le_ae : ∀ᵐ q ∂(volume.restrict meridionalHalfPlane),
          partialRho (Hε ε) q ^ 2 ≤ partialRho (halfPower p f) q ^ 2 := by
        filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane,
          partialRho_sq_halfPower_ae_eq hp hf] with q hq hpeq
        rw [hHε_pr q hq, hpeq.1]
        by_cases hfq : f q = 0
        · rw [hfq]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, mul_zero,
            zero_mul, abs_zero]
          positivity
        · have hf2_pos : 0 < f q ^ 2 := sq_pos_of_ne_zero hfq
          have hsum_pos : 0 < f q ^ 2 + ε ^ 2 := by positivity
          have hpow2 : ((f q ^ 2 + ε ^ 2) ^ (p / 4 - 1)) ^ 2 = (f q ^ 2 + ε ^ 2) ^ (p / 2 - 2) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hsum_pos.le]; congr 1; push_cast; ring
          have hsplit_pow : (f q ^ 2 + ε ^ 2) ^ (p / 2 - 2) * f q ^ 2 =
              (f q ^ 2 + ε ^ 2) ^ (p / 2 - 1) * (f q ^ 2 / (f q ^ 2 + ε ^ 2)) := by
            rw [show p / 2 - 2 = (p / 2 - 1) - 1 by ring, Real.rpow_sub hsum_pos, Real.rpow_one]
            field_simp [hsum_pos.ne']
          have hpow_abs : (f q ^ 2) ^ (p / 2 - 1) = |f q| ^ (p - 2) := by
            rw [← sq_abs, ← Real.rpow_natCast |f q| 2, ← Real.rpow_mul (abs_nonneg _)]
            congr 1; push_cast; ring
          have hcore : (f q ^ 2 + ε ^ 2) ^ (p / 2 - 2) * f q ^ 2 ≤ |f q| ^ (p - 2) := by
            rw [hsplit_pow, ← hpow_abs]
            calc
              (f q ^ 2 + ε ^ 2) ^ (p / 2 - 1) * (f q ^ 2 / (f q ^ 2 + ε ^ 2))
                ≤ (f q ^ 2) ^ (p / 2 - 1) * 1 :=
                  mul_le_mul (Real.rpow_le_rpow_of_nonpos hf2_pos
                      (le_add_of_nonneg_right (sq_nonneg ε)) (by linarith))
                    ((div_le_one hsum_pos).mpr (le_add_of_nonneg_right (sq_nonneg ε)))
                    (div_nonneg hf2_pos.le hsum_pos.le) (Real.rpow_nonneg hf2_pos.le _)
              _ = (f q ^ 2) ^ (p / 2 - 1) := mul_one _
          calc
            ((p / 2) * (f q ^ 2 + ε ^ 2) ^ (p / 4 - 1) * f q * partialRho f q) ^ 2
              = (p / 2) ^ 2 * ((f q ^ 2 + ε ^ 2) ^ (p / 2 - 2) * f q ^ 2) *
                  partialRho f q ^ 2 := by rw [← hpow2]; ring
            _ ≤ (p / 2) ^ 2 * |f q| ^ (p - 2) * partialRho f q ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcore (sq_nonneg _))
                  (sq_nonneg _)
      have hint_r_ε : IntegrableOn (fun q ↦ partialRho (Hε ε) q ^ 2 * q.1 ^ α)
          meridionalHalfPlane := by
        refine hint_r.mono' ((hHε_pr_cont.pow 2).aestronglyMeasurable
          measurableSet_meridionalHalfPlane |>.mul
          (measurable_fst.pow_const α).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane, hpr_le_ae] with q hq hle
        have hr := (mem_meridionalHalfPlane_iff q).mp hq
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hr.le _))]
        exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hr.le _)
      have hmono : ∫ q, partialRho (Hε ε) q ^ 2 ∂(meridionalMeasure α) ≤
          ∫ q, partialRho (halfPower p f) q ^ 2 ∂(meridionalMeasure α) := by
        rw [integral_meridionalMeasure_eq, integral_meridionalMeasure_eq]
        refine integral_mono_ae hint_r_ε hint_r ?_
        filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane, hpr_le_ae] with q hq hle
        exact mul_le_mul_of_nonneg_right hle
          (Real.rpow_nonneg ((mem_meridionalHalfPlane_iff q).mp hq).le _)
      exact (weighted_hardy_inequality_of_integrable hα (hHε_diff hε) hHε_cont hint0_ε
        hint_r_ε).trans (mul_le_mul_of_nonneg_left hmono (by positivity))
    let εn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hεn_pos : ∀ n, 0 < εn n := fun n ↦ by positivity
    have hlim : Tendsto (fun n ↦ ∫ q, Hε (εn n) q ^ 2 ∂(meridionalMeasure (α - 2))) atTop
        (𝓝 (∫ q, halfPower p f q ^ 2 ∂(meridionalMeasure (α - 2)))) := by
      simp_rw [integral_meridionalMeasure_eq]
      refine tendsto_integral_of_dominated_convergence
        (fun q ↦ halfPower p f q ^ 2 * q.1 ^ (α - 2)) ?_ hint0 ?_ ?_
      · intro n
        exact ((hHε_cont2 (hεn_pos n)).pow 2).aestronglyMeasurable
          measurableSet_meridionalHalfPlane |>.mul
          (measurable_fst.pow_const (α - 2)).aestronglyMeasurable
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq
        have hr := (mem_meridionalHalfPlane_iff q).mp hq
        have hb := hHε_bound (hεn_pos n) q
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hr.le _))]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.1 hb.2 2) (Real.rpow_nonneg hr.le _)
      · filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q _
        have h1 := ((tendsto_const_nhds (x := f q ^ 2)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2)).rpow_const
          (Or.inr (by linarith : (0 : ℝ) ≤ p / 4))
        have h2 := tendsto_one_div_add_atTop_nhds_zero_nat.rpow_const
          (Or.inr (by linarith : (0 : ℝ) ≤ p / 2))
        have hsub := h1.sub h2
        rw [zero_pow two_ne_zero, add_zero, Real.zero_rpow (by linarith : p / 2 ≠ 0), sub_zero,
          hpow_f q] at hsub
        exact (hsub.pow 2).mul_const _
    exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ hHε_hardy (hεn_pos n))
  · have hq1 : 1 < p / 2 := by linarith
    have hfun : halfPower p f = (fun x : ℝ ↦ |x| ^ (p / 2)) ∘ f := funext (halfPower_apply p f)
    have hH_diff : ∀ q ∈ meridionalHalfPlane, DifferentiableAt ℝ (halfPower p f) q := fun q hq ↦ by
      rw [hfun]
      exact (hasDerivAt_abs_rpow_gt_one hq1 (f q)).differentiableAt.comp q
        ((hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq)).differentiableAt (by norm_num))
    have hH_pr : ∀ q ∈ meridionalHalfPlane,
        partialRho (halfPower p f) q =
          (p / 2) * (|f q| ^ (p / 2 - 2) * f q) * partialRho f q := fun q hq ↦ by
      have hfd := (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq)).differentiableAt
        (by norm_num)
      have hcomp :=
        (hasDerivAt_abs_rpow_gt_one hq1 (f q)).comp q.1 (hasDerivAt_partialRho_slice hfd)
      rw [partialRho_def, show (fun r ↦ halfPower p f (r, q.2)) =
          (fun x : ℝ ↦ |x| ^ (p / 2)) ∘ fun r ↦ f (r, q.2) from funext fun _ ↦ halfPower_apply ..,
        hcomp.deriv]
      ring
    have hH_pr_cont : ContinuousOn (partialRho (halfPower p f)) meridionalHalfPlane :=
      ContinuousOn.congr ((continuousOn_const.mul ((continuous_signed_rpow_of_gt_one
        hq1).comp_continuousOn hf.continuousOn)).mul (continuousOn_partialRho_of_contDiffOn hf))
        hH_pr
    have hH_cont : ∀ z : ℝ, ContinuousOn (fun r ↦ partialRho (halfPower p f) (r, z)) (Ioi 0) :=
      fun z ↦ hH_pr_cont.comp (continuousOn_id.prodMk continuousOn_const) fun r hr ↦
        (mem_meridionalHalfPlane_iff (r, z)).mpr hr
    exact weighted_hardy_inequality_of_integrable hα hH_diff hH_cont hint0 hint_r

/-- Anisotropic lower bound on the diffusion form evaluated at $H = |f|^{p/2}$ for any $C^2$
meridional field $f$, all $p > 1$, and all $\alpha \ge 3$. -/
theorem diffusionForm_anisotropic_lower_bound_halfPower {α p : ℝ} (hα3 : 3 ≤ α) (hp : 1 < p)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (halfPower p f) q * q.1 ^ α)
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |f q| ^ p * q.1 ^ (α - 2)) meridionalHalfPlane) :
    (4 * (p - 1) / p ^ 2) * ∫ q, partialZ (halfPower p f) q ^ 2 ∂(meridionalMeasure α) +
        coercivityGap α p * ∫ q, partialRho (halfPower p f) q ^ 2 ∂(meridionalMeasure α) ≤
      diffusionForm α p (halfPower p f) := by
  obtain ⟨hint_r, hint_z⟩ := integrableOn_partial_sq_halfPower hp hf hint_grad
  exact diffusionForm_anisotropic_of_hardy hα3 hp
    (weighted_hardy_halfPower (by linarith) hp hf hint_grad hint_mass) hint_r hint_z

/-- Full-gradient coercive lower bound for $\alpha \ge 3$ and $p > 1$:
$c_{\alpha, p} \int |\nabla H|^2\,d\mu_\alpha \le \mathcal{D}_{\alpha, p}[H]$ for every
$H \in C_c^\infty((0, \infty) \times \mathbb{R})$. -/
theorem diffusionForm_coercive_gap {α p : ℝ} (hα3 : 3 ≤ α) (hp : 1 < p)
    {H : ℝ × ℝ → ℝ} (hH : IsSmoothCompactMeridional H) :
    coercivityGap α p * ∫ q, gradSq2D H q ∂(meridionalMeasure α) ≤
      diffusionForm α p H := by
  have haniso := diffusionForm_anisotropic_lower_bound hα3 hp hH
  have hcle := coercivityGap_le_full_coeff hα3 hp
  have hz_nn : 0 ≤ ∫ q, partialZ H q ^ 2 ∂(meridionalMeasure α) :=
    integral_nonneg fun q ↦ sq_nonneg (partialZ H q)
  have hsplit : ∫ q, gradSq2D H q ∂(meridionalMeasure α) =
      (∫ q, partialRho H q ^ 2 ∂(meridionalMeasure α)) +
        ∫ q, partialZ H q ^ 2 ∂(meridionalMeasure α) := by
    have hcongr : (fun q ↦ gradSq2D H q) = fun q ↦ partialRho H q ^ 2 + partialZ H q ^ 2 :=
      funext fun q ↦ gradSq2D_apply H q
    rw [hcongr, integral_add
      ((integrable_meridionalMeasure_iff α _).mpr (hH.partialRho_mem.integrableOn_sq_mul_rpow α))
      ((integrable_meridionalMeasure_iff α _).mpr (hH.partialZ_mem.integrableOn_sq_mul_rpow α))]
  rw [hsplit]
  linarith [mul_le_mul_of_nonneg_right hcle hz_nn]

/-- Sharpness of the coercive gap $c_{\alpha, p}$ for every $\alpha > 1$ and $p > 1$: for any
$c > c_{\alpha, p}$, balanced Hardy near-extremizers $H_{R, R}$ ($R \to \infty$) satisfy
$\mathcal{D}_{\alpha, p}[H] < c \int |\nabla H|^2\,d\mu_\alpha$. -/
theorem diffusionForm_coercive_gap_sharp {α p c : ℝ} (hα : 1 < α) (hp : 1 < p)
    (hc : coercivityGap α p < c) :
    ∃ H, IsSmoothCompactMeridional H ∧
      diffusionForm α p H < c * ∫ q, gradSq2D H q ∂(meridionalMeasure α) := by
  have hev : ∀ᶠ R in atTop,
      diffusionForm α p (hardyNearExtremizer α R R) /
        ∫ q, gradSq2D (hardyNearExtremizer α R R) q ∂(meridionalMeasure α) < c :=
    (tendsto_diffusionForm_div_grad_hardyNearExtremizer_large hα hp).eventually (Iio_mem_nhds hc)
  obtain ⟨R, hR4, hlt⟩ := ((eventually_ge_atTop (4 : ℝ)).and hev).exists
  have hR_pos : 0 < R := by linarith
  refine ⟨hardyNearExtremizer α R R, isSmoothCompactMeridional_hardyNearExtremizer hR4 hR_pos, ?_⟩
  exact (div_lt_iff₀ (hardyNearExtremizer_grad_pos hR4 hR_pos)).mp hlt

/-- Critical endpoint ($\alpha = 2p + 1$): the full diffusion form remains nonnegative on
$C_c^\infty((0, \infty) \times \mathbb{R})$. -/
theorem diffusionForm_critical_nonneg {p : ℝ} (hp : 1 < p) {H : ℝ × ℝ → ℝ}
    (hH : IsSmoothCompactMeridional H) :
    0 ≤ diffusionForm (2 * p + 1) p H := by
  have hle := diffusionForm_coercive_gap (α := 2 * p + 1) (by linarith) hp hH
  rwa [coercivityGap_critical, zero_mul] at hle

/-- Critical endpoint ($\alpha = 2p + 1$): no positive uniform full-gradient coercive constant
survives on $C_c^\infty((0, \infty) \times \mathbb{R})$. -/
theorem diffusionForm_critical_no_gap {p : ℝ} (hp : 1 < p) :
    ¬ ∃ c > 0, ∀ H, IsSmoothCompactMeridional H →
      c * ∫ q, gradSq2D H q ∂(meridionalMeasure (2 * p + 1)) ≤
        diffusionForm (2 * p + 1) p H := by
  rintro ⟨c, hc_pos, hbound⟩
  have hc_gt : coercivityGap (2 * p + 1) p < c := by rwa [coercivityGap_critical]
  obtain ⟨H, hH, hlt⟩ := diffusionForm_coercive_gap_sharp (by linarith : 1 < 2 * p + 1) hp hc_gt
  linarith [hbound H hH]

/-- Supercritical regime ($\alpha > 2p + 1$): the full diffusion form is indefinite on
$C_c^\infty((0, \infty) \times \mathbb{R})$. -/
theorem diffusionForm_supercritical_indefinite {α p : ℝ} (hp : 1 < p) (hα : 2 * p + 1 < α) :
    ∃ H, IsSmoothCompactMeridional H ∧ diffusionForm α p H < 0 := by
  obtain ⟨H, hH, hlt⟩ := diffusionForm_coercive_gap_sharp (by linarith) hp (coercivityGap_neg hp hα)
  rw [zero_mul] at hlt
  exact ⟨H, hH, hlt⟩

/-- No-go principle for power weights: for $p > 1$, no power $\alpha > 1$ simultaneously cancels
the radial-strain coefficient $(\alpha - (2p + 1)) / p$ and retains a positive uniform coercive gap
for $\mathcal{D}_{\alpha, p}$ in the full weighted gradient. -/
theorem no_power_weight_cancels_strain_and_retains_gap {p : ℝ} (hp : 1 < p) :
    ¬ ∃ α > 1, (α - (2 * p + 1)) / p = 0 ∧
      ∃ c > 0, ∀ H, IsSmoothCompactMeridional H →
        c * ∫ q, gradSq2D H q ∂(meridionalMeasure α) ≤ diffusionForm α p H := by
  rintro ⟨α, _, hcancel, hgap⟩
  have hα_eq : α = 2 * p + 1 := (swirl_radial_strain_coeff_eq_zero_iff hp).mp hcancel
  subst hα_eq
  exact diffusionForm_critical_no_gap hp hgap

/-! ### 4. Compression-to-coercivity ratio -/

/-- Ratio of the inward radial-compression coefficient $(2p + 1 - \alpha) / p$ to the sharp
coercive gap $c_{\alpha, p}$. -/
def compressionCoercivityRatio (α p : ℝ) : ℝ :=
  ((2 * p + 1 - α) / p) / coercivityGap α p

@[simp, grind =]
lemma compressionCoercivityRatio_apply (α p : ℝ) :
    compressionCoercivityRatio α p = ((2 * p + 1 - α) / p) / coercivityGap α p := by
  rfl

/-- Exact closed form of the compression-to-coercivity ratio on $1 < \alpha < 2p + 1$:
$((2p + 1 - \alpha) / p) / c_{\alpha, p} = p (\alpha - 1) / 4$. -/
theorem compressionCoercivityRatio_eq {α p : ℝ} (hα : 1 < α) (hα_lt : α < 2 * p + 1)
    (hp : 1 < p) :
    compressionCoercivityRatio α p = p * (α - 1) / 4 := by
  have h1 : 2 * p + 1 - α ≠ 0 := (sub_pos.mpr hα_lt).ne'
  have h2 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  have hp0 : p ≠ 0 := by linarith
  rw [compressionCoercivityRatio_apply, coercivityGap_apply]
  field_simp [h1, h2, hp0]

/-- Strict monotonicity of the compression-to-coercivity ratio across the Hardy-coercive range
$\alpha \in [3, 2p + 1)$. -/
theorem compressionCoercivityRatio_strictMono {p : ℝ} (hp : 1 < p) :
    StrictMonoOn (fun α ↦ compressionCoercivityRatio α p) (Ico 3 (2 * p + 1)) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  dsimp only
  rw [compressionCoercivityRatio_eq (by linarith [hα₁.1]) hα₁.2 hp,
    compressionCoercivityRatio_eq (by linarith [hα₂.1]) hα₂.2 hp]
  have hp_pos : 0 < p := by linarith
  nlinarith

/-- Value of the compression-to-coercivity ratio at the optimal five-dimensional power
$\alpha = 3$. -/
theorem compressionCoercivityRatio_at_three {p : ℝ} (hp : 1 < p) :
    compressionCoercivityRatio 3 p = p / 2 := by
  rw [compressionCoercivityRatio_eq (by norm_num) (by linarith) hp]; ring

/-- Minimality of the compression-to-coercivity ratio at $\alpha = 3$ over all
$\alpha \in [3, 2p + 1)$. -/
theorem compressionCoercivityRatio_min_at_three {α p : ℝ} (hp : 1 < p)
    (hα3 : 3 ≤ α) (hα_lt : α < 2 * p + 1) :
    compressionCoercivityRatio 3 p ≤ compressionCoercivityRatio α p :=
  (compressionCoercivityRatio_strictMono hp).monotoneOn ⟨le_rfl, by linarith⟩ ⟨hα3, hα_lt⟩ hα3

/-- Strict suboptimality of every power $\alpha \in (3, 2p + 1)$ relative to $\alpha = 3$ for the
compression-to-coercivity ratio. -/
theorem compressionCoercivityRatio_lt_of_three_lt {α p : ℝ} (hp : 1 < p)
    (hα3 : 3 < α) (hα_lt : α < 2 * p + 1) :
    compressionCoercivityRatio 3 p < compressionCoercivityRatio α p :=
  compressionCoercivityRatio_strictMono hp ⟨le_rfl, by linarith⟩ ⟨hα3.le, hα_lt⟩ hα3

/-! ### 5. Radial-strain form-bound threshold and energy absorption -/

/-- Optimal admissible radial-strain form-bound threshold
$\Lambda_{\mathrm{crit}}(\nu, \alpha, p) = \frac{4\nu}{p(\alpha - 1)}$. -/
def swirlFormBoundThreshold (ν α p : ℝ) : ℝ :=
  4 * ν / (p * (α - 1))

@[simp, grind =]
lemma swirlFormBoundThreshold_apply (ν α p : ℝ) :
    swirlFormBoundThreshold ν α p = 4 * ν / (p * (α - 1)) := by
  rfl

/-- Exact equivalence between strict absorption of the inward radial-strain coefficient by the
sharp Hardy diffusion gap and the threshold $\Lambda < 4\nu / (p(\alpha - 1))$. -/
theorem swirl_formbound_threshold_iff {ν α p Λ : ℝ} (hp : 1 < p)
    (hα : 1 < α) (hα_lt : α < 2 * p + 1) :
    ((2 * p + 1 - α) / p) * Λ < ν * coercivityGap α p ↔
      Λ < swirlFormBoundThreshold ν α p := by
  have h1 : 0 < 2 * p + 1 - α := sub_pos.mpr hα_lt
  have h2 : 0 < α - 1 := sub_pos.mpr hα
  have hp_pos : 0 < p := by linarith
  have hc_pos : 0 < (2 * p + 1 - α) / p := div_pos h1 hp_pos
  have hrewrite :
      ν * coercivityGap α p = ((2 * p + 1 - α) / p) * swirlFormBoundThreshold ν α p := by
    rw [coercivityGap_apply, swirlFormBoundThreshold_apply]
    field_simp [hp_pos.ne', h2.ne']
  rw [hrewrite, mul_lt_mul_iff_right₀ hc_pos]

/-- Strict antitonicity of the admissible form-bound threshold across $\alpha \in [3, 2p + 1)$. -/
theorem swirl_formbound_threshold_strictAnti {ν p : ℝ} (hν : 0 < ν) (hp : 1 < p) :
    StrictAntiOn (fun α ↦ swirlFormBoundThreshold ν α p) (Ico 3 (2 * p + 1)) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  simp only [swirlFormBoundThreshold_apply]
  have hp_pos : 0 < p := by linarith
  exact div_lt_div_of_pos_left (by linarith) (mul_pos hp_pos (by linarith [hα₁.1])) (by nlinarith)

/-- Value of the admissible form-bound threshold at $\alpha = 3$: $2\nu / p$. -/
theorem swirl_formbound_threshold_at_three (ν p : ℝ) :
    swirlFormBoundThreshold ν 3 p = 2 * ν / p := by
  rw [swirlFormBoundThreshold_apply]
  by_cases hp : p = 0
  · simp [hp]
  · field_simp [hp]; ring

/-- Maximality of the admissible form-bound threshold at $\alpha = 3$ over all
$\alpha \in [3, 2p + 1)$. -/
theorem swirl_formbound_threshold_max_at_three {ν α p : ℝ} (hν : 0 < ν) (hp : 1 < p)
    (hα3 : 3 ≤ α) (hα_lt : α < 2 * p + 1) :
    swirlFormBoundThreshold ν α p ≤ swirlFormBoundThreshold ν 3 p :=
  (swirl_formbound_threshold_strictAnti hν hp).antitoneOn ⟨le_rfl, by linarith⟩ ⟨hα3, hα_lt⟩ hα3

/-- Strict decrease of the admissible form-bound threshold for every $\alpha \in (3, 2p + 1)$
relative to $\alpha = 3$. -/
theorem swirl_formbound_threshold_lt_of_three_lt {ν α p : ℝ} (hν : 0 < ν) (hp : 1 < p)
    (hα3 : 3 < α) (hα_lt : α < 2 * p + 1) :
    swirlFormBoundThreshold ν α p < swirlFormBoundThreshold ν 3 p :=
  swirl_formbound_threshold_strictAnti hν hp ⟨le_rfl, by linarith⟩ ⟨hα3.le, hα_lt⟩ hα3

/-- Energy-dissipation absorption under a radial-strain form bound: for $3 \le \alpha < 2p + 1$,
$p > 1$, $\nu > 0$, and $\Lambda < 4\nu / (p(\alpha - 1))$, if the negative part $U_- = (-U)_+$
obeys $\int U_- H^2\,d\mu_\alpha \le \Lambda \int |H_r|^2\,d\mu_\alpha$, then the net radial
dissipation coefficient $\nu c_{\alpha, p} - \frac{2p + 1 - \alpha}{p} \Lambda$ is strictly
positive and the weighted swirl energy obeys a closed dissipation inequality. -/
theorem swirl_formbound_absorption {α p ν t₀ ε Λ : ℝ}
    (hα3 : 3 ≤ α) (hα_lt : α < 2 * p + 1) (hp : 1 < p) (hν : 0 < ν) (hε : 0 < ε)
    (hΛ : Λ < swirlFormBoundThreshold ν α p)
    {uR uZ : ℝ × ℝ → ℝ} {F : ℝ → ℝ × ℝ → ℝ} {bound : ℝ × ℝ → ℝ}
    (huR : DifferentiableOn ℝ uR meridionalHalfPlane)
    (huZ : DifferentiableOn ℝ uZ meridionalHalfPlane)
    (hF_sp : ContDiffOn ℝ 2 (F t₀) meridionalHalfPlane)
    (hdiv : ∀ q ∈ meridionalHalfPlane, IsAxisymmetricDivergenceFreeAt uR uZ q)
    (hswirl : ∀ q ∈ meridionalHalfPlane, SatisfiesSwirlEqAt ν uR uZ F t₀ q)
    (hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun q ↦ |F t q| ^ p) (meridionalMeasure α))
    (hF_int : Integrable (fun q ↦ |F t₀ q| ^ p) (meridionalMeasure α))
    (hF'_meas : AEStronglyMeasurable
      (fun q ↦ |F t₀ q| ^ (p - 2) * F t₀ q * deriv (fun s ↦ F s q) t₀) (meridionalMeasure α))
    (hbound_int : Integrable bound (meridionalMeasure α))
    (hbound : ∀ᵐ q ∂(meridionalMeasure α), ∀ t ∈ Metric.ball t₀ ε,
      ‖p * |F t q| ^ (p - 2) * F t q * deriv (fun s ↦ F s q) t‖ ≤ bound q)
    (hdiff : ∀ᵐ q ∂(meridionalMeasure α), ∀ t ∈ Metric.ball t₀ ε,
      HasDerivAt (fun s ↦ F s q) (deriv (fun s ↦ F s q) t) t)
    (hint_ur1 : IntegrableOn (fun q ↦ partialRho uR q * |F t₀ q| ^ p * q.1 ^ α)
      meridionalHalfPlane)
    (hint_ur2 : IntegrableOn
      (fun q ↦ uR q * (|F t₀ q| ^ (p - 2) * F t₀ q * partialRho (F t₀) q) * q.1 ^ α)
      meridionalHalfPlane)
    (hint_ur3 : IntegrableOn (fun q ↦ uR q * |F t₀ q| ^ p * q.1 ^ (α - 1)) meridionalHalfPlane)
    (hint_uz0 : IntegrableOn (fun q ↦ uZ q * |F t₀ q| ^ p * q.1 ^ α) meridionalHalfPlane)
    (hint_uz1 : IntegrableOn (fun q ↦ partialZ uZ q * |F t₀ q| ^ p * q.1 ^ α)
      meridionalHalfPlane)
    (hint_uz2 : IntegrableOn
      (fun q ↦ uZ q * (|F t₀ q| ^ (p - 2) * F t₀ q * partialZ (F t₀) q) * q.1 ^ α)
      meridionalHalfPlane)
    (h0_u : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * |F t₀ (r, z)| ^ p * r ^ α) (𝓝[>] 0) (𝓝 0))
    (htop_u : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * |F t₀ (r, z)| ^ p * r ^ α) atTop (𝓝 0))
    (hint_rr : IntegrableOn
      (fun q ↦ |F t₀ q| ^ (p - 1) * |partialRho (partialRho (F t₀)) q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_r1 : IntegrableOn
      (fun q ↦ |F t₀ q| ^ (p - 1) * |partialRho (F t₀) q| * q.1 ^ (α - 1)) meridionalHalfPlane)
    (hint_zz : IntegrableOn
      (fun q ↦ |F t₀ q| ^ (p - 1) * |partialZ (partialZ (F t₀)) q| * q.1 ^ α) meridionalHalfPlane)
    (hint_z0 : IntegrableOn
      (fun q ↦ |F t₀ q| ^ (p - 1) * |partialZ (F t₀) q| * q.1 ^ α) meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (halfPower p (F t₀)) q * q.1 ^ α)
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |F t₀ q| ^ p * q.1 ^ (α - 2)) meridionalHalfPlane)
    (h0_r : ∀ᵐ z : ℝ, Tendsto
      (fun r ↦ |F t₀ (r, z)| ^ (p - 1) * |partialRho (F t₀) (r, z)| * r ^ α) (𝓝[>] 0) (𝓝 0))
    (htop_r : ∀ᵐ z : ℝ, Tendsto
      (fun r ↦ |F t₀ (r, z)| ^ (p - 1) * |partialRho (F t₀) (r, z)| * r ^ α) atTop (𝓝 0))
    (h0_f : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F t₀ (r, z)| ^ p * r ^ (α - 1)) (𝓝[>] 0) (𝓝 0))
    (htop_f : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |F t₀ (r, z)| ^ p * r ^ (α - 1)) atTop (𝓝 0))
    (hfb : ∫ q, negPart (radialStrain uR) q * halfPower p (F t₀) q ^ 2 ∂(meridionalMeasure α) ≤
      Λ * ∫ q, partialRho (halfPower p (F t₀)) q ^ 2 ∂(meridionalMeasure α)) :
    0 < ν * coercivityGap α p - ((2 * p + 1 - α) / p) * Λ ∧
      (1 / p) * deriv (fun t ↦ swirlEnergy α p (F t)) t₀ +
          ν * (4 * (p - 1) / p ^ 2) *
            ∫ q, partialZ (halfPower p (F t₀)) q ^ 2 ∂(meridionalMeasure α) +
          (ν * coercivityGap α p - ((2 * p + 1 - α) / p) * Λ) *
            ∫ q, partialRho (halfPower p (F t₀)) q ^ 2 ∂(meridionalMeasure α) ≤ 0 := by
  have hδ_pos : 0 < ν * coercivityGap α p - ((2 * p + 1 - α) / p) * Λ :=
    sub_pos.mpr ((swirl_formbound_threshold_iff hp (by linarith) hα_lt).mpr hΛ)
  refine ⟨hδ_pos, ?_⟩
  have hid := swirl_weighted_energy_identity_diffusionForm hp hε huR huZ hF_sp hdiv hswirl
    hF_meas hF_int hF'_meas hbound_int hbound hdiff hint_ur1 hint_ur2 hint_ur3 hint_uz0 hint_uz1
    hint_uz2 h0_u htop_u hint_rr hint_r1 hint_zz hint_z0 hint_grad hint_mass h0_r htop_r h0_f
    htop_f
  have haniso := diffusionForm_anisotropic_lower_bound_halfPower hα3 hp hF_sp hint_grad hint_mass
  have hdiff_lb :
      ν * (4 * (p - 1) / p ^ 2) *
          ∫ q, partialZ (halfPower p (F t₀)) q ^ 2 ∂(meridionalMeasure α) +
        ν * coercivityGap α p *
          ∫ q, partialRho (halfPower p (F t₀)) q ^ 2 ∂(meridionalMeasure α) ≤
        ν * diffusionForm α p (halfPower p (F t₀)) := by
    linarith [mul_le_mul_of_nonneg_left haniso hν.le]
  have hint_strain : Integrable (fun q ↦ radialStrain uR q * |F t₀ q| ^ p)
      (meridionalMeasure α) := by
    rw [integrable_meridionalMeasure_iff]
    refine hint_ur3.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq
    have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
    rw [radialStrain_apply, Real.rpow_sub hr, Real.rpow_one]
    field_simp [hr.ne']
  have hint_pos : Integrable (fun q ↦ posPart (radialStrain uR) q * halfPower p (F t₀) q ^ 2)
      (meridionalMeasure α) := by
    refine (hint_strain.sup (integrable_zero _ _ _)).congr (Eventually.of_forall fun q ↦ ?_)
    have hnn : 0 ≤ |F t₀ q| ^ p := Real.rpow_nonneg (abs_nonneg _) p
    change max (radialStrain uR q * |F t₀ q| ^ p) 0 =
      posPart (radialStrain uR) q * halfPower p (F t₀) q ^ 2
    rw [halfPower_sq, posPart_apply, max_mul_of_nonneg _ _ hnn, zero_mul]
  have hint_neg : Integrable (fun q ↦ negPart (radialStrain uR) q * halfPower p (F t₀) q ^ 2)
      (meridionalMeasure α) := by
    refine (hint_strain.neg.sup (integrable_zero _ _ _)).congr (Eventually.of_forall fun q ↦ ?_)
    have hnn : 0 ≤ |F t₀ q| ^ p := Real.rpow_nonneg (abs_nonneg _) p
    change max (-(radialStrain uR q * |F t₀ q| ^ p)) 0 =
      negPart (radialStrain uR) q * halfPower p (F t₀) q ^ 2
    rw [halfPower_sq, negPart_apply, ← neg_mul, max_mul_of_nonneg _ _ hnn, zero_mul]
  have hsplit_strain :
      ∫ q, radialStrain uR q * |F t₀ q| ^ p ∂(meridionalMeasure α) =
        (∫ q, posPart (radialStrain uR) q * halfPower p (F t₀) q ^ 2 ∂(meridionalMeasure α)) -
          ∫ q, negPart (radialStrain uR) q * halfPower p (F t₀) q ^ 2 ∂(meridionalMeasure α) := by
    rw [← integral_sub hint_pos hint_neg]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [halfPower_sq, ← sub_mul, posPart_sub_negPart]
  have hpos_nn :
      0 ≤ ∫ q, posPart (radialStrain uR) q * halfPower p (F t₀) q ^ 2 ∂(meridionalMeasure α) :=
    integral_nonneg fun q ↦ mul_nonneg (posPart_nonneg _ _) (sq_nonneg _)
  have hc_pos : 0 < (2 * p + 1 - α) / p := div_pos (sub_pos.mpr hα_lt) (by linarith)
  have hrhs_le :
      ((α - (2 * p + 1)) / p) *
          ∫ q, radialStrain uR q * |F t₀ q| ^ p ∂(meridionalMeasure α) ≤
        ((2 * p + 1 - α) / p) * Λ *
          ∫ q, partialRho (halfPower p (F t₀)) q ^ 2 ∂(meridionalMeasure α) := by
    rw [hsplit_strain, show (α - (2 * p + 1)) / p = -((2 * p + 1 - α) / p) by ring]
    linarith [mul_le_mul_of_nonneg_left hfb hc_pos.le, mul_nonneg hc_pos.le hpos_nn]
  linarith

/-! ### 6. Navier--Stokes scaling gap -/

/-- Parabolic Navier--Stokes rescaling of the swirl rate:
$F_\lambda(t; r, z) = \lambda^2 F(\lambda^2 t; \lambda r, \lambda z)$. -/
def navierStokesScaling (lam : ℝ) (F : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) : ℝ :=
  lam ^ 2 * F (lam ^ 2 * t) (lam * q.1, lam * q.2)

@[simp, grind =]
lemma navierStokesScaling_apply (lam : ℝ) (F : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) :
    navierStokesScaling lam F t q = lam ^ 2 * F (lam ^ 2 * t) (lam * q.1, lam * q.2) := by
  rfl

/-- Exact scaling law for the power-weighted swirl energy under the Navier--Stokes rescaling:
$Z_{\alpha, p}[F_\lambda](t) = \lambda^{2p - \alpha - 2} Z_{\alpha, p}[F](\lambda^2 t)$ for every
$\lambda > 0$. -/
theorem swirlEnergy_navierStokesScaling {α p lam : ℝ} (hlam : 0 < lam)
    (F : ℝ → ℝ × ℝ → ℝ) (t : ℝ) :
    swirlEnergy α p (navierStokesScaling lam F t) =
      lam ^ (2 * p - α - 2) * swirlEnergy α p (F (lam ^ 2 * t)) := by
  rw [swirlEnergy_def, swirlEnergy_def, integral_meridionalMeasure_eq,
    integral_meridionalMeasure_eq]
  let e1 : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ lam hlam.ne').toMeasurableEquiv
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := e1.prodCongr e1
  have hcongr :
      ∫ q in meridionalHalfPlane, |navierStokesScaling lam F t q| ^ p * q.1 ^ α =
        ∫ q in meridionalHalfPlane,
          lam ^ (2 * p - α) * (|F (lam ^ 2 * t) (e q)| ^ p * (e q).1 ^ α) := by
    refine setIntegral_congr_fun measurableSet_meridionalHalfPlane fun q hq ↦ ?_
    have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
    have heq : e q = (lam * q.1, lam * q.2) := rfl
    have habs : |navierStokesScaling lam F t q| = lam ^ 2 * |F (lam ^ 2 * t) (e q)| := by
      rw [navierStokesScaling_apply, ← heq, abs_mul, abs_of_pos (sq_pos_of_pos hlam)]
    have hpow2 : (lam ^ 2) ^ p = lam ^ (2 * p) := by
      rw [← Real.rpow_natCast lam 2, ← Real.rpow_mul hlam.le]; norm_cast
    have hpow_r : (e q).1 ^ α = lam ^ α * q.1 ^ α := by
      rw [heq]; exact Real.mul_rpow hlam.le hr.le
    rw [habs, Real.mul_rpow (sq_nonneg lam) (abs_nonneg _), hpow2, hpow_r, Real.rpow_sub hlam]
    have hlamα : lam ^ α ≠ 0 := (Real.rpow_pos_of_pos hlam α).ne'
    field_simp [hlamα]
  have hmap_vol : Measure.map e (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (lam ^ 2)⁻¹ • (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    change Measure.map (Prod.map (lam * ·) (lam * ·)) (volume.prod volume) = _
    rw [← Measure.map_prod_map volume volume (measurable_const_mul lam) (measurable_const_mul lam),
      Real.map_volume_mul_left hlam.ne', abs_of_pos (inv_pos.mpr hlam),
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le), ← mul_inv, ← sq]
  have hpre : e ⁻¹' meridionalHalfPlane = meridionalHalfPlane := by
    ext ⟨r, z⟩
    simp only [mem_preimage, mem_meridionalHalfPlane_iff]
    exact mul_pos_iff_of_pos_left hlam
  have hmap_rest : Measure.map e (volume.restrict meridionalHalfPlane) =
      ENNReal.ofReal (lam ^ 2)⁻¹ • (volume.restrict meridionalHalfPlane) := by
    calc
      Measure.map e (volume.restrict meridionalHalfPlane)
        = Measure.map e (volume.restrict (e ⁻¹' meridionalHalfPlane)) := by rw [hpre]
      _ = (Measure.map e volume).restrict meridionalHalfPlane :=
          (Measure.restrict_map e.measurable measurableSet_meridionalHalfPlane).symm
      _ = ENNReal.ofReal (lam ^ 2)⁻¹ • (volume.restrict meridionalHalfPlane) := by
          rw [hmap_vol, Measure.restrict_smul]
  have hchg : ∫ q in meridionalHalfPlane, |F (lam ^ 2 * t) (e q)| ^ p * (e q).1 ^ α =
      (lam ^ 2)⁻¹ * ∫ q in meridionalHalfPlane, |F (lam ^ 2 * t) q| ^ p * q.1 ^ α := by
    have hmap := integral_map_equiv e (μ := volume.restrict meridionalHalfPlane)
      (fun q' : ℝ × ℝ ↦ |F (lam ^ 2 * t) q'| ^ p * q'.1 ^ α)
    rw [hmap_rest, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg lam)), smul_eq_mul] at hmap
    exact hmap.symm
  rw [hcongr, integral_const_mul, hchg, ← mul_assoc]
  congr 1
  rw [← Real.rpow_two lam, ← Real.rpow_neg hlam.le, ← Real.rpow_add hlam]
  congr 1

/-- Scale invariance of $Z_{\alpha, p}$ holds precisely on the line $\alpha = 2p - 2$. -/
theorem scaling_exponent_eq_zero_iff (α p : ℝ) :
    2 * p - α - 2 = 0 ↔ α = 2 * p - 2 := by
  constructor <;> intro h <;> linarith

/-- Exact three-power separation between the stretching-cancellation line
$\alpha_{\mathrm{can}} = 2p + 1$ and the Navier--Stokes scale-invariant line
$\alpha_{\mathrm{sc}} = 2p - 2$. -/
theorem scaling_vs_cancellation_gap (p : ℝ) :
    (2 * p + 1) - (2 * p - 2) = 3 := by
  ring

/-- No Navier--Stokes scale-invariant power-weighted $F^p$ energy can also cancel the radial-strain
term. -/
theorem no_scale_invariant_weight_cancels_strain (p : ℝ) :
    ¬ ∃ α : ℝ, 2 * p - α - 2 = 0 ∧ α = 2 * p + 1 := by
  rintro ⟨α, hsc, hcan⟩
  linarith

end Papers.arxiv_2605_01875
