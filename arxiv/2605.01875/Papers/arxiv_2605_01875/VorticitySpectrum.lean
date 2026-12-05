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

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2605_01875.DiffusionIdentity
import Papers.arxiv_2605_01875.HardyInequality
import Papers.arxiv_2605_01875.WeightedCalculus

/-!
# Weighted Spectrum of the Axisymmetric Vorticity Ratio

Power-weighted quadratic energy analysis for the axisymmetric vorticity ratio $G = \omega^\theta/r$
on the open meridional half-plane $(0, \infty) \times \mathbb{R}$ equipped with
$d\mu_\alpha = r^\alpha\,dr\,dz$. Establishes the swirl-circulation source factorization, the
weighted $G^2$-energy identity, the full phase diagram of the quadratic diffusion form
$\mathcal{D}_{\alpha, 2}$ across $1 < \alpha \le 3$, $3 < \alpha < 5$, the Hardy-critical
endpoint $\alpha = 5$, and the supercritical indefinite regime $\alpha > 5$, the monotonicity and
$\alpha = 3$ optimality of the compression-to-gap ratio and expansive-strain form-bound absorption
threshold, and the three distinguished quadratic weights $\alpha \in \{2, 3, 5\}$.

## Main declarations

* `Papers.arxiv_2605_01875.partialZ_sq_swirlRate_eq`,
  `Papers.arxiv_2605_01875.integral_vorticityRatio_source_eq`:
  source factorization $\partial_z(F^2) = 2 \Gamma W / r^3$ and weighted source pairing.
* `Papers.arxiv_2605_01875.hasDerivAt_vorticityRatio_energy`,
  `Papers.arxiv_2605_01875.vorticityRatio_weighted_energy_identity`:
  Leibniz time differentiation and weighted $G^2$-energy identity.
* `Papers.arxiv_2605_01875.diffusionForm_two_eq`,
  `Papers.arxiv_2605_01875.coercivityGap_two_eq`,
  `Papers.arxiv_2605_01875.vorticityRatio_diffusion_coercive_le_three`,
  `Papers.arxiv_2605_01875.vorticityRatio_diffusion_coercive_le_three_sharp`,
  `Papers.arxiv_2605_01875.vorticityRatio_diffusion_anisotropic_lower_bound_of_integrable`,
  `Papers.arxiv_2605_01875.vorticityRatio_diffusion_anisotropic_lower_bound`,
  `Papers.arxiv_2605_01875.vorticityRatio_diffusion_coercive_gap`,
  `Papers.arxiv_2605_01875.vorticityRatio_diffusion_coercive_gap_sharp`,
  `Papers.arxiv_2605_01875.vorticityRatio_diffusion_critical_nonneg`,
  `Papers.arxiv_2605_01875.vorticityRatio_diffusion_critical_no_gap`,
  `Papers.arxiv_2605_01875.vorticityRatio_diffusion_supercritical_indefinite`,
  `Papers.arxiv_2605_01875.vorticityRatio_diffusion_exists_pos`:
  sharp coercivity, endpoint loss of gap, and supercritical indefiniteness of
  $\mathcal{D}_{\alpha, 2}$.
* `Papers.arxiv_2605_01875.vorticityCompressionRatio`,
  `Papers.arxiv_2605_01875.vorticityCompressionRatio_eq`,
  `Papers.arxiv_2605_01875.vorticityCompressionRatio_strictMono`,
  `Papers.arxiv_2605_01875.vorticityCompressionRatio_three`,
  `Papers.arxiv_2605_01875.vorticityCompressionRatio_min_at_three`,
  `Papers.arxiv_2605_01875.vorticityCompressionRatio_gt_one`:
  strict monotonicity and $\alpha = 3$ minimality of the compression-to-gap ratio.
* `Papers.arxiv_2605_01875.vorticityFormBoundThreshold`,
  `Papers.arxiv_2605_01875.vorticity_formbound_threshold_iff`,
  `Papers.arxiv_2605_01875.vorticity_formbound_threshold_strictAnti`,
  `Papers.arxiv_2605_01875.vorticity_formbound_threshold_three`,
  `Papers.arxiv_2605_01875.vorticity_formbound_threshold_max_at_three`,
  `Papers.arxiv_2605_01875.vorticity_formbound_threshold_lt_nu`,
  `Papers.arxiv_2605_01875.vorticity_formbound_absorption`:
  expansive-strain form-bound absorption threshold and energy-dissipation absorption inequality.
* `Papers.arxiv_2605_01875.swirlEnergy_two_scale_invariant`,
  `Papers.arxiv_2605_01875.swirl_transport_stretching_cancel_five`,
  `Papers.arxiv_2605_01875.three_weights_quadratic`:
  characterization of the three distinguished quadratic weights $\alpha \in \{2, 3, 5\}$.

## Source correspondence

* `main.tex` (`arXiv:2605.01875`):
  * Section 6, equation `(6.1)`: `partialZ_sq_swirlRate_eq`,
    `integral_vorticityRatio_source_eq`.
  * Section 6, Theorem 6.1:
    `hasDerivAt_vorticityRatio_energy`, `vorticityRatio_weighted_energy_identity`,
    `diffusionForm_two_eq`, `coercivityGap_two_eq`, `vorticityRatio_diffusion_coercive_le_three`,
    `vorticityRatio_diffusion_coercive_le_three_sharp`,
    `vorticityRatio_diffusion_anisotropic_lower_bound_of_integrable`,
    `vorticityRatio_diffusion_anisotropic_lower_bound`, `vorticityRatio_diffusion_coercive_gap`,
    `vorticityRatio_diffusion_coercive_gap_sharp`, `vorticityRatio_diffusion_critical_nonneg`,
    `vorticityRatio_diffusion_critical_no_gap`,
    `vorticityRatio_diffusion_supercritical_indefinite`, `vorticityRatio_diffusion_exists_pos`.
  * Section 6, Corollary 6.2: `vorticityCompressionRatio`,
    `vorticityCompressionRatio_eq`, `vorticityCompressionRatio_strictMono`,
    `vorticityCompressionRatio_three`, `vorticityCompressionRatio_min_at_three`,
    `vorticityCompressionRatio_gt_one`.
  * Section 6, Corollary 6.3: `vorticityFormBoundThreshold`,
    `vorticity_formbound_threshold_iff`, `vorticity_formbound_threshold_strictAnti`,
    `vorticity_formbound_threshold_three`, `vorticity_formbound_threshold_max_at_three`,
    `vorticity_formbound_threshold_lt_nu`, `vorticity_formbound_absorption`.
  * Section 6, Remark 6.4: `swirlEnergy_two_scale_invariant`,
    `swirl_transport_stretching_cancel_five`, `three_weights_quadratic`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.PDE Topology
open scoped ContDiff ENNReal

namespace Papers.arxiv_2605_01875

/-! ### 1. Source factor identity -/

/-- Pointwise source-factor identity $\partial_z(F^2) = 2 \Gamma W / r^3$ on the open meridional
half-plane, where $\Gamma = r^2 F$ is the swirl circulation and $W = \Gamma_z / r$. -/
theorem partialZ_sq_swirlRate_eq {F : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hq : q ∈ meridionalHalfPlane) (hF : DifferentiableAt ℝ F q) :
    partialZ (fun x ↦ F x ^ 2) q =
      2 * swirlCirculation F q * axialCircDeriv (swirlCirculation F) q / q.1 ^ 3 := by
  have hr : q.1 ≠ 0 := ((mem_meridionalHalfPlane_iff q).mp hq).ne'
  have hdz : HasDerivAt (fun z ↦ F (q.1, z) ^ 2) (2 * F q * partialZ F q) q.2 := by
    have hd := (hasDerivAt_partialZ_slice hF).pow 2
    convert hd using 1
    ring
  have hpl : partialZ (fun x ↦ F x ^ 2) q = 2 * F q * partialZ F q := by
    rw [partialZ_def]
    exact hdz.deriv
  rw [hpl, swirlCirculation_apply, axialCircDeriv_apply, partialZ_swirlCirculation hF]
  field_simp [hr]

/-- Weighted source-pairing identity
$\int G\,\partial_z(F^2)\,d\mu_\alpha = 2 \int \Gamma W G\,d\mu_{\alpha - 3}$ for any swirl rate
$F$ differentiable on the open meridional half-plane. -/
theorem integral_vorticityRatio_source_eq {α : ℝ} {F G : ℝ × ℝ → ℝ}
    (hF : DifferentiableOn ℝ F meridionalHalfPlane) :
    ∫ q, G q * partialZ (fun x ↦ F x ^ 2) q ∂(meridionalMeasure α) =
      2 * ∫ q, swirlCirculation F q * axialCircDeriv (swirlCirculation F) q * G q
        ∂(meridionalMeasure (α - 3)) := by
  rw [integral_meridionalMeasure_eq, integral_meridionalMeasure_eq, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_meridionalHalfPlane fun q hq ↦ ?_
  have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
  have hFq : DifferentiableAt ℝ F q :=
    (hF q hq).differentiableAt (isOpen_meridionalHalfPlane.mem_nhds hq)
  have hr3 : q.1 ^ (α - 3) = q.1 ^ α / q.1 ^ 3 := by
    rw [Real.rpow_sub hr, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [partialZ_sq_swirlRate_eq hq hFq, hr3]
  field_simp [hr.ne']

/-! ### 2. Weighted quadratic energy identity and diffusion coercivity -/

/-- Leibniz differentiation under the integral sign for the weighted quadratic energy
$t \mapsto \int G(t, q)^2\,d\mu_\alpha$: under local measurability, integrability at $t_0$, and a
locally uniform integrable bound on $|G\,\partial_t G|$, the time derivative equals
$2 \int G(t_0, q)\,\partial_t G(t_0, q)\,d\mu_\alpha$. -/
theorem hasDerivAt_vorticityRatio_energy {α t₀ : ℝ} {G : ℝ → ℝ × ℝ → ℝ}
    {s : Set ℝ} {bound : ℝ × ℝ → ℝ}
    (hs : s ∈ 𝓝 t₀)
    (hG_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (G t) (meridionalMeasure α))
    (hG_int : Integrable (fun q ↦ G t₀ q ^ 2) (meridionalMeasure α))
    (hGt_meas : AEStronglyMeasurable (fun q ↦ deriv (fun τ ↦ G τ q) t₀) (meridionalMeasure α))
    (hG_diff : ∀ᵐ q ∂(meridionalMeasure α), ∀ t ∈ s, DifferentiableAt ℝ (fun τ ↦ G τ q) t)
    (hbound_int : Integrable bound (meridionalMeasure α))
    (hbound : ∀ᵐ q ∂(meridionalMeasure α),
      ∀ t ∈ s, |G t q * deriv (fun τ ↦ G τ q) t| ≤ bound q) :
    HasDerivAt (fun t ↦ ∫ q, G t q ^ 2 ∂(meridionalMeasure α))
      (2 * ∫ q, G t₀ q * deriv (fun τ ↦ G τ q) t₀ ∂(meridionalMeasure α)) t₀ := by
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun q ↦ G t q ^ 2) (meridionalMeasure α) :=
    hG_meas.mono fun t ht ↦ ht.pow 2
  have hF'_meas : AEStronglyMeasurable
      (fun q ↦ 2 * (G t₀ q * deriv (fun τ ↦ G τ q) t₀)) (meridionalMeasure α) :=
    (hG_meas.self_of_nhds.mul hGt_meas).const_mul 2
  have h_bound : ∀ᵐ q ∂(meridionalMeasure α),
      ∀ t ∈ s, ‖2 * (G t q * deriv (fun τ ↦ G τ q) t)‖ ≤ 2 * bound q := by
    filter_upwards [hbound] with q hq t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (hq t ht) (by norm_num)
  have h_diff : ∀ᵐ q ∂(meridionalMeasure α),
      ∀ t ∈ s, HasDerivAt (fun τ ↦ G τ q ^ 2)
        (2 * (G t q * deriv (fun τ ↦ G τ q) t)) t := by
    filter_upwards [hG_diff] with q hq t ht
    have hd := (hq t ht).hasDerivAt.pow 2
    convert hd using 1
    ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hG_int hF'_meas
    h_bound (hbound_int.const_mul 2) h_diff
  rw [integral_const_mul] at hmain
  exact hmain.2

private lemma continuousOn_fst_rpow (β : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ q.1 ^ β) meridionalHalfPlane := fun q hq ↦
  ContinuousAt.continuousWithinAt
    (continuousAt_fst.rpow_const (Or.inl ((mem_meridionalHalfPlane_iff q).mp hq).ne'))

private lemma differentiableOn_partialRho_of_contDiffOn {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane) :
    DifferentiableOn ℝ (partialRho f) meridionalHalfPlane := fun q hq ↦
  ((contDiffAt_partialRho (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq))
    (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero).differentiableWithinAt

private lemma differentiableOn_partialZ_of_contDiffOn {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane) :
    DifferentiableOn ℝ (partialZ f) meridionalHalfPlane := fun q hq ↦
  ((contDiffAt_partialZ (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq))
    (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero).differentiableWithinAt

private lemma integrableOn_partialRho_sq_of_gradSq2D {α : ℝ} {G : ℝ × ℝ → ℝ}
    (hG : ContDiffOn ℝ 2 G meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D G q * q.1 ^ α) meridionalHalfPlane) :
    IntegrableOn (fun q ↦ partialRho G q ^ 2 * q.1 ^ α) meridionalHalfPlane := by
  have hmeas : AEStronglyMeasurable (fun q ↦ partialRho G q ^ 2 * q.1 ^ α)
      (volume.restrict meridionalHalfPlane) :=
    (((differentiableOn_partialRho_of_contDiffOn hG).continuousOn.pow 2).mul
      (continuousOn_fst_rpow α)).aestronglyMeasurable measurableSet_meridionalHalfPlane
  refine hint_grad.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq
  have hr : 0 ≤ q.1 ^ α := Real.rpow_nonneg ((mem_meridionalHalfPlane_iff q).mp hq).le α
  have hnn : 0 ≤ partialRho G q ^ 2 * q.1 ^ α := mul_nonneg (sq_nonneg _) hr
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hle : partialRho G q ^ 2 ≤ gradSq2D G q := by
    rw [gradSq2D_apply]
    linarith [sq_nonneg (partialZ G q)]
  exact mul_le_mul_of_nonneg_right hle hr

private lemma integrableOn_partialZ_sq_of_gradSq2D {α : ℝ} {G : ℝ × ℝ → ℝ}
    (hG : ContDiffOn ℝ 2 G meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D G q * q.1 ^ α) meridionalHalfPlane) :
    IntegrableOn (fun q ↦ partialZ G q ^ 2 * q.1 ^ α) meridionalHalfPlane := by
  have hmeas : AEStronglyMeasurable (fun q ↦ partialZ G q ^ 2 * q.1 ^ α)
      (volume.restrict meridionalHalfPlane) :=
    (((differentiableOn_partialZ_of_contDiffOn hG).continuousOn.pow 2).mul
      (continuousOn_fst_rpow α)).aestronglyMeasurable measurableSet_meridionalHalfPlane
  refine hint_grad.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq
  have hr : 0 ≤ q.1 ^ α := Real.rpow_nonneg ((mem_meridionalHalfPlane_iff q).mp hq).le α
  have hnn : 0 ≤ partialZ G q ^ 2 * q.1 ^ α := mul_nonneg (sq_nonneg _) hr
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hle : partialZ G q ^ 2 ≤ gradSq2D G q := by
    rw [gradSq2D_apply]
    linarith [sq_nonneg (partialRho G q)]
  exact mul_le_mul_of_nonneg_right hle hr

/-- Weighted quadratic energy identity for the axisymmetric vorticity ratio $G$:
$$\frac{1}{2}\frac{d}{dt}\int G^2\,d\mu_\alpha
  + \nu \int |\nabla G|^2\,d\mu_\alpha
  + \nu \frac{(3 - \alpha)(\alpha - 1)}{2} \int G^2\,d\mu_{\alpha - 2}
  = \frac{\alpha - 1}{2} \int U G^2\,d\mu_\alpha
  + 2 \int \Gamma W G\,d\mu_{\alpha - 3}.$$ -/
theorem vorticityRatio_weighted_energy_identity {ν α t₀ : ℝ}
    {uR uZ : ℝ × ℝ → ℝ} {F G : ℝ → ℝ × ℝ → ℝ}
    {s : Set ℝ} {bound : ℝ × ℝ → ℝ}
    (hs : s ∈ 𝓝 t₀)
    (hG_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (G t) (meridionalMeasure α))
    (hG_int : Integrable (fun q ↦ G t₀ q ^ 2) (meridionalMeasure α))
    (hGt_meas : AEStronglyMeasurable (fun q ↦ deriv (fun τ ↦ G τ q) t₀) (meridionalMeasure α))
    (hG_tdiff : ∀ᵐ q ∂(meridionalMeasure α), ∀ t ∈ s, DifferentiableAt ℝ (fun τ ↦ G τ q) t)
    (hbound_int : Integrable bound (meridionalMeasure α))
    (hbound : ∀ᵐ q ∂(meridionalMeasure α),
      ∀ t ∈ s, |G t q * deriv (fun τ ↦ G τ q) t| ≤ bound q)
    (huR : DifferentiableOn ℝ uR meridionalHalfPlane)
    (huZ : DifferentiableOn ℝ uZ meridionalHalfPlane)
    (hF : DifferentiableOn ℝ (F t₀) meridionalHalfPlane)
    (hG_x : ContDiffOn ℝ 2 (G t₀) meridionalHalfPlane)
    (hdiv : ∀ q ∈ meridionalHalfPlane, IsAxisymmetricDivergenceFreeAt uR uZ q)
    (hpde : ∀ q ∈ meridionalHalfPlane, SatisfiesVorticityRatioEqAt ν uR uZ F G t₀ q)
    (hint_tr_r1 : IntegrableOn (fun q ↦ partialRho uR q * G t₀ q ^ 2 * q.1 ^ α)
      meridionalHalfPlane)
    (hint_tr_r2 : IntegrableOn (fun q ↦ uR q * (G t₀ q * partialRho (G t₀) q) * q.1 ^ α)
      meridionalHalfPlane)
    (hint_tr_r3 : IntegrableOn (fun q ↦ uR q * G t₀ q ^ 2 * q.1 ^ (α - 1)) meridionalHalfPlane)
    (hint_tr_z0 : IntegrableOn (fun q ↦ uZ q * G t₀ q ^ 2 * q.1 ^ α) meridionalHalfPlane)
    (hint_tr_z1 : IntegrableOn (fun q ↦ partialZ uZ q * G t₀ q ^ 2 * q.1 ^ α) meridionalHalfPlane)
    (hint_tr_z2 : IntegrableOn (fun q ↦ uZ q * (G t₀ q * partialZ (G t₀) q) * q.1 ^ α)
      meridionalHalfPlane)
    (h0_tr : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * G t₀ (r, z) ^ 2 * r ^ α) (𝓝[>] 0) (𝓝 0))
    (htop_tr : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * G t₀ (r, z) ^ 2 * r ^ α) atTop (𝓝 0))
    (hint_rr : IntegrableOn (fun q ↦ G t₀ q * partialRho (partialRho (G t₀)) q * q.1 ^ α)
      meridionalHalfPlane)
    (hint_r1 : IntegrableOn (fun q ↦ G t₀ q * partialRho (G t₀) q * q.1 ^ (α - 1))
      meridionalHalfPlane)
    (hint_zz : IntegrableOn (fun q ↦ G t₀ q * partialZ (partialZ (G t₀)) q * q.1 ^ α)
      meridionalHalfPlane)
    (hint_z0 : IntegrableOn (fun q ↦ G t₀ q * partialZ (G t₀) q * q.1 ^ α) meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (G t₀) q * q.1 ^ α) meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ G t₀ q ^ 2 * q.1 ^ (α - 2)) meridionalHalfPlane)
    (h0_r : ∀ᵐ z : ℝ,
      Tendsto (fun r ↦ G t₀ (r, z) * partialRho (G t₀) (r, z) * r ^ α) (𝓝[>] 0) (𝓝 0))
    (htop_r : ∀ᵐ z : ℝ,
      Tendsto (fun r ↦ G t₀ (r, z) * partialRho (G t₀) (r, z) * r ^ α) atTop (𝓝 0))
    (h0_G : ∀ᵐ z : ℝ, Tendsto (fun r ↦ G t₀ (r, z) ^ 2 * r ^ (α - 1)) (𝓝[>] 0) (𝓝 0))
    (htop_G : ∀ᵐ z : ℝ, Tendsto (fun r ↦ G t₀ (r, z) ^ 2 * r ^ (α - 1)) atTop (𝓝 0))
    (hint_src : IntegrableOn (fun q ↦ G t₀ q * partialZ (fun x ↦ F t₀ x ^ 2) q * q.1 ^ α)
      meridionalHalfPlane) :
    (1 / 2) * deriv (fun t ↦ ∫ q, G t q ^ 2 ∂(meridionalMeasure α)) t₀ +
        ν * ∫ q, gradSq2D (G t₀) q ∂(meridionalMeasure α) +
        ν * ((3 - α) * (α - 1) / 2) * ∫ q, G t₀ q ^ 2 ∂(meridionalMeasure (α - 2)) =
      ((α - 1) / 2) * ∫ q, radialStrain uR q * G t₀ q ^ 2 ∂(meridionalMeasure α) +
        2 * ∫ q, swirlCirculation (F t₀) q * axialCircDeriv (swirlCirculation (F t₀)) q * G t₀ q
          ∂(meridionalMeasure (α - 3)) := by
  have hdt : deriv (fun t ↦ ∫ q, G t q ^ 2 ∂(meridionalMeasure α)) t₀ =
      2 * ∫ q, G t₀ q * deriv (fun τ ↦ G τ q) t₀ ∂(meridionalMeasure α) :=
    (hasDerivAt_vorticityRatio_energy hs hG_meas hG_int hGt_meas hG_tdiff hbound_int hbound).deriv
  have hG_diff : DifferentiableOn ℝ (G t₀) meridionalHalfPlane := fun q hq ↦
    ((hG_x.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq)).differentiableAt
      (by norm_num)).differentiableWithinAt
  have htr := weighted_transport_integral_eq (α := α) huR huZ hG_diff hdiv
    hint_tr_r1 hint_tr_r2 hint_tr_r3 hint_tr_z0 hint_tr_z1 hint_tr_z2 h0_tr htop_tr
  have hdiff := diffusion_identity_sq (α := α) hG_x
    hint_rr hint_r1 hint_zz hint_z0 hint_grad hint_mass h0_r htop_r h0_G htop_G
  have hsrc := integral_vorticityRatio_source_eq (α := α) (G := G t₀) hF
  have hint_t : Integrable (fun q ↦ G t₀ q * deriv (fun τ ↦ G τ q) t₀) (meridionalMeasure α) := by
    refine hbound_int.mono' (hG_meas.self_of_nhds.mul hGt_meas) ?_
    filter_upwards [hbound] with q hq
    rw [Real.norm_eq_abs]
    exact hq t₀ (mem_of_mem_nhds hs)
  have hint_tr : Integrable
      (fun q ↦ (uR q * partialRho (G t₀) q + uZ q * partialZ (G t₀) q) * G t₀ q)
      (meridionalMeasure α) := by
    rw [integrable_meridionalMeasure_iff]
    refine (hint_tr_r2.add hint_tr_z2).congr (Eventually.of_forall fun q ↦ ?_)
    dsimp only [Pi.add_apply]
    ring
  have hint_lap : Integrable (fun q ↦ ν * (G t₀ q * besselLaplacian5 (G t₀) q))
      (meridionalMeasure α) := by
    refine Integrable.const_mul ?_ ν
    rw [integrable_meridionalMeasure_iff]
    have hsum : IntegrableOn
        (fun q ↦ G t₀ q * partialRho (partialRho (G t₀)) q * q.1 ^ α +
          3 * (G t₀ q * partialRho (G t₀) q * q.1 ^ (α - 1)) +
          G t₀ q * partialZ (partialZ (G t₀)) q * q.1 ^ α) meridionalHalfPlane :=
      (hint_rr.add (hint_r1.const_mul 3)).add hint_zz
    refine hsum.congr_fun (fun q hq ↦ ?_) measurableSet_meridionalHalfPlane
    have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
    have hsub : q.1 ^ (α - 1) = q.1 ^ α / q.1 := by
      rw [Real.rpow_sub hr, Real.rpow_one]
    rw [besselLaplacian5_apply]
    dsimp only
    rw [hsub]
    field_simp [hr.ne']
  have hint_src' : Integrable (fun q ↦ G t₀ q * partialZ (fun x ↦ F t₀ x ^ 2) q)
      (meridionalMeasure α) :=
    (integrable_meridionalMeasure_iff α _).mpr hint_src
  have hpde_int :
      ∫ q, (G t₀ q * deriv (fun τ ↦ G τ q) t₀ +
          (uR q * partialRho (G t₀) q + uZ q * partialZ (G t₀) q) * G t₀ q)
        ∂(meridionalMeasure α) =
      ∫ q, (ν * (G t₀ q * besselLaplacian5 (G t₀) q) +
          G t₀ q * partialZ (fun x ↦ F t₀ x ^ 2) q)
        ∂(meridionalMeasure α) := by
    rw [integral_meridionalMeasure_eq, integral_meridionalMeasure_eq]
    refine setIntegral_congr_fun measurableSet_meridionalHalfPlane fun q hq ↦ ?_
    have heq := (satisfiesVorticityRatioEqAt_iff ν uR uZ F G t₀ q).mp (hpde q hq)
    have hmul : (deriv (fun τ ↦ G τ q) t₀ + uR q * partialRho (G t₀) q +
          uZ q * partialZ (G t₀) q) * G t₀ q =
        (ν * besselLaplacian5 (G t₀) q + partialZ (fun x ↦ F t₀ x ^ 2) q) * G t₀ q :=
      congrArg (· * G t₀ q) heq
    linarith [congrArg (· * q.1 ^ α) hmul]
  rw [integral_add hint_t hint_tr, integral_add hint_lap hint_src', integral_const_mul] at hpde_int
  change ∫ q, G t₀ q * deriv (fun τ ↦ G τ q) t₀ ∂(meridionalMeasure α) +
        ∫ p, (uR p * partialRho (G t₀) p + uZ p * partialZ (G t₀) p) * G t₀ p
          ∂(meridionalMeasure α) =
      ν * ∫ q, G t₀ q * besselLaplacian5 (G t₀) q ∂(meridionalMeasure α) +
        ∫ q, G t₀ q * partialZ (fun x ↦ F t₀ x ^ 2) q ∂(meridionalMeasure α) at hpde_int
  rw [htr, hdiff, hsrc] at hpde_int
  rw [hdt]
  linarith

/-- Quadratic ($p = 2$) specialization of the full diffusion form $\mathcal{D}_{\alpha, 2}$. -/
lemma diffusionForm_two_eq (α : ℝ) (G : ℝ × ℝ → ℝ) :
    diffusionForm α 2 G =
      ∫ q, gradSq2D G q ∂(meridionalMeasure α) +
        ((3 - α) * (α - 1) / 2) * ∫ q, G q ^ 2 ∂(meridionalMeasure (α - 2)) := by
  rw [diffusionForm_def]
  norm_num

/-- Quadratic ($p = 2$) specialization of the sharp coercive gap $c_{\alpha, 2}$. -/
lemma coercivityGap_two_eq (α : ℝ) :
    coercivityGap α 2 = (5 - α) / (α - 1) := by
  rw [coercivityGap_apply]
  have h2 : (2 : ℝ) ^ 2 = 4 := by norm_num
  have hnum : 2 * (2 : ℝ) + 1 - α = 5 - α := by ring
  rw [h2, hnum, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]

/-- Full-gradient coercivity of $\mathcal{D}_{\alpha, 2}$ with unit constant for
$1 < \alpha \le 3$. -/
theorem vorticityRatio_diffusion_coercive_le_three {α : ℝ} (hα1 : 1 < α) (hα3 : α ≤ 3)
    (G : ℝ × ℝ → ℝ) :
    ∫ q, gradSq2D G q ∂(meridionalMeasure α) ≤ diffusionForm α 2 G := by
  rw [diffusionForm_two_eq]
  have hcoeff : 0 ≤ (3 - α) * (α - 1) / 2 := by
    have h1 : 0 ≤ 3 - α := sub_nonneg.mpr hα3
    have h2 : 0 ≤ α - 1 := sub_nonneg.mpr hα1.le
    positivity
  have hmass : 0 ≤ ∫ q, G q ^ 2 ∂(meridionalMeasure (α - 2)) :=
    integral_nonneg fun q ↦ sq_nonneg (G q)
  linarith [mul_nonneg hcoeff hmass]

/-- Sharpness of the unit full-gradient coercivity constant for $\mathcal{D}_{\alpha, 2}$: for
every $c > 1$, axially compressed test functions yield
$\mathcal{D}_{\alpha, 2}[G] < c \int |\nabla G|^2\,d\mu_\alpha$. -/
theorem vorticityRatio_diffusion_coercive_le_three_sharp {α c : ℝ} (hc : 1 < c) :
    ∃ G : ℝ × ℝ → ℝ, IsSmoothCompactMeridional G ∧
      diffusionForm α 2 G < c * ∫ q, gradSq2D G q ∂(meridionalMeasure α) := by
  have ht := tendsto_diffusionForm_div_grad_hardyNearExtremizer_small_axial α 2
  have hlim : (4 * ((2 : ℝ) - 1) / (2 : ℝ) ^ 2) = 1 := by norm_num
  rw [hlim] at ht
  obtain ⟨L, hlt, hL⟩ := ((ht.eventually (Iio_mem_nhds hc)).and self_mem_nhdsWithin).exists
  refine ⟨hardyNearExtremizer α 4 L, isSmoothCompactMeridional_hardyNearExtremizer le_rfl hL, ?_⟩
  exact (div_lt_iff₀ (hardyNearExtremizer_grad_pos (α := α) le_rfl hL)).mp hlt

/-- Anisotropic Hardy lower bound for the quadratic $G$-diffusion form when $\alpha \ge 3$ and $G$
has finite weighted $L^2$ and gradient integrals:
$$\int G_z^2\,d\mu_\alpha + \frac{5 - \alpha}{\alpha - 1} \int G_r^2\,d\mu_\alpha
  \le \mathcal{D}_{\alpha, 2}[G].$$ -/
theorem vorticityRatio_diffusion_anisotropic_lower_bound_of_integrable {α : ℝ} (hα3 : 3 ≤ α)
    {G : ℝ × ℝ → ℝ}
    (hG_diff : ∀ q ∈ meridionalHalfPlane, DifferentiableAt ℝ G q)
    (hG_cont : ∀ z : ℝ, ContinuousOn (fun r ↦ partialRho G (r, z)) (Ioi (0 : ℝ)))
    (hint_mass : IntegrableOn (fun q ↦ G q ^ 2 * q.1 ^ (α - 2)) meridionalHalfPlane)
    (hint_r : IntegrableOn (fun q ↦ partialRho G q ^ 2 * q.1 ^ α) meridionalHalfPlane)
    (hint_z : IntegrableOn (fun q ↦ partialZ G q ^ 2 * q.1 ^ α) meridionalHalfPlane) :
    ∫ q, partialZ G q ^ 2 ∂(meridionalMeasure α) +
        ((5 - α) / (α - 1)) * ∫ q, partialRho G q ^ 2 ∂(meridionalMeasure α) ≤
      diffusionForm α 2 G := by
  have hα1 : 1 < α := by linarith
  have hα1_ne : α - 1 ≠ 0 := (sub_pos.mpr hα1).ne'
  have hhardy := weighted_hardy_inequality_of_integrable hα1 hG_diff hG_cont hint_mass hint_r
  have hcoeff_nonpos : (3 - α) * (α - 1) / 2 ≤ 0 := by
    have h1 : 3 - α ≤ 0 := sub_nonpos.mpr hα3
    have h2 : 0 ≤ α - 1 := sub_nonneg.mpr hα1.le
    nlinarith
  have hmul := mul_le_mul_of_nonpos_left hhardy hcoeff_nonpos
  have hgrad_split :
      ∫ q, gradSq2D G q ∂(meridionalMeasure α) =
        ∫ q, partialRho G q ^ 2 ∂(meridionalMeasure α) +
          ∫ q, partialZ G q ^ 2 ∂(meridionalMeasure α) := by
    have hr_int : Integrable (fun q ↦ partialRho G q ^ 2) (meridionalMeasure α) :=
      (integrable_meridionalMeasure_iff α _).mpr hint_r
    have hz_int : Integrable (fun q ↦ partialZ G q ^ 2) (meridionalMeasure α) :=
      (integrable_meridionalMeasure_iff α _).mpr hint_z
    rw [← integral_add hr_int hz_int]
    exact integral_congr_ae (Eventually.of_forall fun q ↦ gradSq2D_apply G q)
  have halg : 1 + ((3 - α) * (α - 1) / 2) * (4 / (α - 1) ^ 2) = (5 - α) / (α - 1) := by
    field_simp [hα1_ne]
    ring
  rw [diffusionForm_two_eq, hgrad_split]
  have hcomb :
      ((5 - α) / (α - 1)) * ∫ q, partialRho G q ^ 2 ∂(meridionalMeasure α) =
        ∫ q, partialRho G q ^ 2 ∂(meridionalMeasure α) +
          ((3 - α) * (α - 1) / 2) *
            ((4 / (α - 1) ^ 2) * ∫ q, partialRho G q ^ 2 ∂(meridionalMeasure α)) := by
    rw [← halg]
    ring
  linarith

/-- Anisotropic Hardy lower bound for $\mathcal{D}_{\alpha, 2}$ on
$C_c^\infty((0, \infty) \times \mathbb{R})$ when $\alpha \ge 3$. -/
theorem vorticityRatio_diffusion_anisotropic_lower_bound {α : ℝ} (hα3 : 3 ≤ α)
    {G : ℝ × ℝ → ℝ} (hG : IsSmoothCompactMeridional G) :
    ∫ q, partialZ G q ^ 2 ∂(meridionalMeasure α) +
        ((5 - α) / (α - 1)) * ∫ q, partialRho G q ^ 2 ∂(meridionalMeasure α) ≤
      diffusionForm α 2 G :=
  vorticityRatio_diffusion_anisotropic_lower_bound_of_integrable hα3
    (fun q _ ↦ hG.contDiff.differentiable (by simp) q)
    (fun _ ↦ (hG.partialRho_mem.contDiff.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn)
    (hG.integrableOn_sq_mul_rpow (α - 2))
    (hG.partialRho_mem.integrableOn_sq_mul_rpow α)
    (hG.partialZ_mem.integrableOn_sq_mul_rpow α)

/-- Full-gradient coercivity gap for $\mathcal{D}_{\alpha, 2}$ when $\alpha \ge 3$ (in particular
yielding strict coercivity for $3 < \alpha < 5$):
$$\frac{5 - \alpha}{\alpha - 1} \int |\nabla G|^2\,d\mu_\alpha \le \mathcal{D}_{\alpha, 2}[G].$$ -/
theorem vorticityRatio_diffusion_coercive_gap {α : ℝ} (hα3 : 3 ≤ α)
    {G : ℝ × ℝ → ℝ} (hG : IsSmoothCompactMeridional G) :
    ((5 - α) / (α - 1)) * ∫ q, gradSq2D G q ∂(meridionalMeasure α) ≤ diffusionForm α 2 G := by
  have haniso := vorticityRatio_diffusion_anisotropic_lower_bound hα3 hG
  have hgrad_split :
      ∫ q, gradSq2D G q ∂(meridionalMeasure α) =
        ∫ q, partialRho G q ^ 2 ∂(meridionalMeasure α) +
          ∫ q, partialZ G q ^ 2 ∂(meridionalMeasure α) := by
    have hr_int : Integrable (fun q ↦ partialRho G q ^ 2) (meridionalMeasure α) :=
      (integrable_meridionalMeasure_iff α _).mpr (hG.partialRho_mem.integrableOn_sq_mul_rpow α)
    have hz_int : Integrable (fun q ↦ partialZ G q ^ 2) (meridionalMeasure α) :=
      (integrable_meridionalMeasure_iff α _).mpr (hG.partialZ_mem.integrableOn_sq_mul_rpow α)
    rw [← integral_add hr_int hz_int]
    exact integral_congr_ae (Eventually.of_forall fun q ↦ gradSq2D_apply G q)
  have hgap_le_one : (5 - α) / (α - 1) ≤ 1 := by
    rw [div_le_one (by linarith : 0 < α - 1)]
    linarith
  have hz_nn : 0 ≤ ∫ q, partialZ G q ^ 2 ∂(meridionalMeasure α) :=
    integral_nonneg fun q ↦ sq_nonneg (partialZ G q)
  have hz_mul : ((5 - α) / (α - 1)) * ∫ q, partialZ G q ^ 2 ∂(meridionalMeasure α) ≤
      1 * ∫ q, partialZ G q ^ 2 ∂(meridionalMeasure α) :=
    mul_le_mul_of_nonneg_right hgap_le_one hz_nn
  rw [hgrad_split, mul_add]
  linarith

/-- Sharpness of the coercive gap $(5 - \alpha)/(\alpha - 1)$ for $\mathcal{D}_{\alpha, 2}$: for
every $\alpha > 1$ and $c > (5 - \alpha)/(\alpha - 1)$, Hardy near-extremizers satisfy
$\mathcal{D}_{\alpha, 2}[G] < c \int |\nabla G|^2\,d\mu_\alpha$. -/
theorem vorticityRatio_diffusion_coercive_gap_sharp {α c : ℝ} (hα : 1 < α)
    (hc : (5 - α) / (α - 1) < c) :
    ∃ G : ℝ × ℝ → ℝ, IsSmoothCompactMeridional G ∧
      diffusionForm α 2 G < c * ∫ q, gradSq2D G q ∂(meridionalMeasure α) := by
  have ht := tendsto_diffusionForm_div_grad_hardyNearExtremizer_large hα (by norm_num : (1 : ℝ) < 2)
  rw [coercivityGap_two_eq] at ht
  obtain ⟨R, hlt, hR⟩ :=
    ((ht.eventually (Iio_mem_nhds hc)).and (eventually_ge_atTop (4 : ℝ))).exists
  have hRpos : 0 < R := by linarith
  refine ⟨hardyNearExtremizer α R R, isSmoothCompactMeridional_hardyNearExtremizer hR hRpos, ?_⟩
  exact (div_lt_iff₀ (hardyNearExtremizer_grad_pos (α := α) hR hRpos)).mp hlt

/-- At the Hardy-critical weight $\alpha = 5$, the quadratic diffusion form $\mathcal{D}_{5, 2}$ is
nonnegative on $C_c^\infty((0, \infty) \times \mathbb{R})$. -/
theorem vorticityRatio_diffusion_critical_nonneg {G : ℝ × ℝ → ℝ}
    (hG : IsSmoothCompactMeridional G) :
    0 ≤ diffusionForm 5 2 G := by
  have h := vorticityRatio_diffusion_coercive_gap (α := 5) (by norm_num) hG
  simpa using h

/-- At the Hardy-critical weight $\alpha = 5$, $\mathcal{D}_{5, 2}$ has no positive full-gradient
coercivity gap on $C_c^\infty((0, \infty) \times \mathbb{R})$. -/
theorem vorticityRatio_diffusion_critical_no_gap :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ G : ℝ × ℝ → ℝ, IsSmoothCompactMeridional G →
      c * ∫ q, gradSq2D G q ∂(meridionalMeasure 5) ≤ diffusionForm 5 2 G := by
  rintro ⟨c, hc, hbound⟩
  have hc' : ((5 : ℝ) - 5) / ((5 : ℝ) - 1) < c := by simpa using hc
  obtain ⟨G, hG, hlt⟩ := vorticityRatio_diffusion_coercive_gap_sharp (α := 5) (by norm_num) hc'
  linarith [hbound G hG]

/-- For every supercritical weight $\alpha > 5$, $\mathcal{D}_{\alpha, 2}$ takes strictly negative
values on $C_c^\infty((0, \infty) \times \mathbb{R})$. -/
theorem vorticityRatio_diffusion_supercritical_indefinite {α : ℝ} (hα5 : 5 < α) :
    ∃ G : ℝ × ℝ → ℝ, IsSmoothCompactMeridional G ∧ diffusionForm α 2 G < 0 := by
  have hneg : (5 - α) / (α - 1) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  obtain ⟨G, hG, hlt⟩ := vorticityRatio_diffusion_coercive_gap_sharp (by linarith : 1 < α) hneg
  exact ⟨G, hG, by simpa using hlt⟩

/-- For every weight $\alpha \in \mathbb{R}$, $\mathcal{D}_{\alpha, 2}$ takes strictly positive
values on $C_c^\infty((0, \infty) \times \mathbb{R})$ (together with negative values for
$\alpha > 5$, this establishes full sign indefiniteness above the Hardy threshold). -/
theorem vorticityRatio_diffusion_exists_pos (α : ℝ) :
    ∃ G : ℝ × ℝ → ℝ, IsSmoothCompactMeridional G ∧ 0 < diffusionForm α 2 G := by
  have ht := tendsto_diffusionForm_div_grad_hardyNearExtremizer_small_axial α 2
  have hlim : (4 * ((2 : ℝ) - 1) / (2 : ℝ) ^ 2) = 1 := by norm_num
  rw [hlim] at ht
  obtain ⟨L, hgt, hL⟩ :=
    ((ht.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))).and self_mem_nhdsWithin).exists
  refine ⟨hardyNearExtremizer α 4 L, isSmoothCompactMeridional_hardyNearExtremizer le_rfl hL, ?_⟩
  have hpos := hardyNearExtremizer_grad_pos (α := α) le_rfl hL
  have hmul := (lt_div_iff₀ hpos).mp hgt
  simpa using hmul

/-! ### 3. Compression-to-gap ratio optimality -/

/-- Ratio of the explicit compression coefficient $(\alpha - 1)/2$ in the weighted $G^2$-energy
identity to the sharp radial coercivity gap $(5 - \alpha)/(\alpha - 1)$. -/
def vorticityCompressionRatio (α : ℝ) : ℝ :=
  ((α - 1) / 2) / ((5 - α) / (α - 1))

@[simp, grind =]
lemma vorticityCompressionRatio_apply (α : ℝ) :
    vorticityCompressionRatio α = ((α - 1) / 2) / ((5 - α) / (α - 1)) := by
  rfl

/-- Simplified closed form of `vorticityCompressionRatio` on $(1, 5)$:
$\frac{(\alpha - 1)/2}{(5 - \alpha)/(\alpha - 1)} = \frac{(\alpha - 1)^2}{2(5 - \alpha)}$. -/
theorem vorticityCompressionRatio_eq {α : ℝ} (hα1 : 1 < α) (hα5 : α < 5) :
    vorticityCompressionRatio α = (α - 1) ^ 2 / (2 * (5 - α)) := by
  rw [vorticityCompressionRatio_apply]
  have h1 : α - 1 ≠ 0 := (sub_pos.mpr hα1).ne'
  have h5 : 5 - α ≠ 0 := (sub_pos.mpr hα5).ne'
  field_simp [h1, h5]

/-- The compression-to-gap ratio is strictly increasing on $[3, 5)$. -/
theorem vorticityCompressionRatio_strictMono :
    StrictMonoOn vorticityCompressionRatio (Ico 3 5) := by
  intro α hα β hβ hαβ
  rw [vorticityCompressionRatio_eq (by linarith [hα.1]) hα.2,
    vorticityCompressionRatio_eq (by linarith [hβ.1]) hβ.2,
    div_lt_div_iff₀ (by linarith [hα.2]) (by linarith [hβ.2])]
  have hnum : (α - 1) ^ 2 < (β - 1) ^ 2 := by
    have h0 : 0 < α - 1 := by linarith [hα.1]
    nlinarith
  have hden : 2 * (5 - β) < 2 * (5 - α) := by linarith
  have hden_pos : 0 < 2 * (5 - β) := by linarith [hβ.2]
  have hnum_pos : 0 < (β - 1) ^ 2 := by nlinarith [hβ.1]
  nlinarith

/-- At the five-dimensional weight $\alpha = 3$, the compression-to-gap ratio equals $1$. -/
theorem vorticityCompressionRatio_three : vorticityCompressionRatio 3 = 1 := by
  rw [vorticityCompressionRatio_apply]
  norm_num

/-- On $[3, 5)$, the compression-to-gap ratio attains its minimum value $1$ at $\alpha = 3$. -/
theorem vorticityCompressionRatio_min_at_three {α : ℝ} (hα3 : 3 ≤ α) (hα5 : α < 5) :
    1 ≤ vorticityCompressionRatio α := by
  rcases eq_or_lt_of_le hα3 with rfl | hlt
  · rw [vorticityCompressionRatio_three]
  · rw [← vorticityCompressionRatio_three]
    exact (vorticityCompressionRatio_strictMono ⟨le_rfl, by norm_num⟩ ⟨hα3, hα5⟩ hlt).le

/-- For every $\alpha \in (3, 5)$, the compression-to-gap ratio is strictly greater than $1$. -/
theorem vorticityCompressionRatio_gt_one {α : ℝ} (hα3 : 3 < α) (hα5 : α < 5) :
    1 < vorticityCompressionRatio α := by
  rw [← vorticityCompressionRatio_three]
  exact vorticityCompressionRatio_strictMono ⟨le_rfl, by norm_num⟩ ⟨hα3.le, hα5⟩ hα3

/-! ### 4. Expansive-strain form-bound absorption -/

/-- Admissible form-bound threshold $\Lambda_{\max}(\nu, \alpha) = \frac{2\nu(5 - \alpha)}
{(\alpha - 1)^2}$ for strict radial-diffusion absorption of the expansive radial strain in the
weighted $G^2$-energy identity. -/
def vorticityFormBoundThreshold (ν α : ℝ) : ℝ :=
  2 * ν * (5 - α) / (α - 1) ^ 2

@[simp, grind =]
lemma vorticityFormBoundThreshold_apply (ν α : ℝ) :
    vorticityFormBoundThreshold ν α = 2 * ν * (5 - α) / (α - 1) ^ 2 := by
  rfl

/-- Characterization of strict radial-diffusion dominance over the expansive-strain compression
term: $\frac{\alpha - 1}{2}\Lambda < \nu\frac{5 - \alpha}{\alpha - 1}$ holds if and only if
$\Lambda < \frac{2\nu(5 - \alpha)}{(\alpha - 1)^2}$. -/
theorem vorticity_formbound_threshold_iff {ν α Λ : ℝ} (hα1 : 1 < α) :
    ((α - 1) / 2) * Λ < ν * ((5 - α) / (α - 1)) ↔ Λ < vorticityFormBoundThreshold ν α := by
  have hc : 0 < (α - 1) / 2 := by linarith
  have h1 : α - 1 ≠ 0 := (sub_pos.mpr hα1).ne'
  rw [vorticityFormBoundThreshold_apply]
  constructor
  · intro h
    have hdiv := (lt_div_iff₀' hc).mpr h
    have heq : ν * ((5 - α) / (α - 1)) / ((α - 1) / 2) = 2 * ν * (5 - α) / (α - 1) ^ 2 := by
      field_simp [h1]
    rwa [heq] at hdiv
  · intro h
    have hmul := mul_lt_mul_of_pos_left h hc
    have heq : (α - 1) / 2 * (2 * ν * (5 - α) / (α - 1) ^ 2) = ν * ((5 - α) / (α - 1)) := by
      field_simp [h1]
    rwa [heq] at hmul

/-- For $\nu > 0$, the admissible form-bound threshold is strictly decreasing on $[3, 5)$. -/
theorem vorticity_formbound_threshold_strictAnti {ν : ℝ} (hν : 0 < ν) :
    StrictAntiOn (vorticityFormBoundThreshold ν) (Ico 3 5) := by
  intro α hα β hβ hαβ
  have hα_pos : 0 < (α - 1) ^ 2 := by nlinarith [hα.1]
  have hβ_pos : 0 < (β - 1) ^ 2 := by nlinarith [hβ.1]
  rw [vorticityFormBoundThreshold_apply, vorticityFormBoundThreshold_apply,
    div_lt_div_iff₀ hβ_pos hα_pos]
  have hnum : 2 * ν * (5 - β) < 2 * ν * (5 - α) := by nlinarith
  have hden : (α - 1) ^ 2 < (β - 1) ^ 2 := by nlinarith [hα.1]
  have hnum_pos : 0 < 2 * ν * (5 - β) := by nlinarith [hβ.2]
  nlinarith

/-- At $\alpha = 3$, the admissible form-bound threshold equals the viscosity $\nu$. -/
theorem vorticity_formbound_threshold_three (ν : ℝ) :
    vorticityFormBoundThreshold ν 3 = ν := by
  rw [vorticityFormBoundThreshold_apply]
  ring

/-- For $\nu > 0$ and $\alpha \in [3, 5)$, the admissible form-bound threshold is maximized at
$\alpha = 3$, where it equals $\nu$. -/
theorem vorticity_formbound_threshold_max_at_three {ν α : ℝ} (hν : 0 < ν)
    (hα3 : 3 ≤ α) (hα5 : α < 5) :
    vorticityFormBoundThreshold ν α ≤ ν := by
  rcases eq_or_lt_of_le hα3 with rfl | hlt
  · rw [vorticity_formbound_threshold_three]
  · calc
      vorticityFormBoundThreshold ν α ≤ vorticityFormBoundThreshold ν 3 :=
        (vorticity_formbound_threshold_strictAnti hν ⟨le_rfl, by norm_num⟩ ⟨hα3, hα5⟩ hlt).le
      _ = ν := vorticity_formbound_threshold_three ν

/-- For $\nu > 0$ and $\alpha \in (3, 5)$, the admissible form-bound threshold is strictly below
$\nu$. -/
theorem vorticity_formbound_threshold_lt_nu {ν α : ℝ} (hν : 0 < ν)
    (hα3 : 3 < α) (hα5 : α < 5) :
    vorticityFormBoundThreshold ν α < ν := by
  calc
    vorticityFormBoundThreshold ν α < vorticityFormBoundThreshold ν 3 :=
      vorticity_formbound_threshold_strictAnti hν ⟨le_rfl, by norm_num⟩ ⟨hα3.le, hα5⟩ hα3
    _ = ν := vorticity_formbound_threshold_three ν

/-- Strict absorption of the transport/compression term in the weighted $G^2$-energy identity by
the radial Hardy diffusion gap under the expansive-strain form bound
$\int U_+ G^2\,d\mu_\alpha \le \Lambda \int G_r^2\,d\mu_\alpha$ with
$\Lambda < 2\nu(5 - \alpha)/(\alpha - 1)^2$ for $3 \le \alpha < 5$ and $\nu > 0$. -/
theorem vorticity_formbound_absorption {ν α Λ t₀ : ℝ}
    (hν : 0 < ν) (hα3 : 3 ≤ α) (hα5 : α < 5)
    (hΛ : Λ < vorticityFormBoundThreshold ν α)
    {uR uZ : ℝ × ℝ → ℝ} {F G : ℝ → ℝ × ℝ → ℝ}
    {s : Set ℝ} {bound : ℝ × ℝ → ℝ}
    (hs : s ∈ 𝓝 t₀)
    (hG_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (G t) (meridionalMeasure α))
    (hG_int : Integrable (fun q ↦ G t₀ q ^ 2) (meridionalMeasure α))
    (hGt_meas : AEStronglyMeasurable (fun q ↦ deriv (fun τ ↦ G τ q) t₀) (meridionalMeasure α))
    (hG_tdiff : ∀ᵐ q ∂(meridionalMeasure α), ∀ t ∈ s, DifferentiableAt ℝ (fun τ ↦ G τ q) t)
    (hbound_int : Integrable bound (meridionalMeasure α))
    (hbound : ∀ᵐ q ∂(meridionalMeasure α),
      ∀ t ∈ s, |G t q * deriv (fun τ ↦ G τ q) t| ≤ bound q)
    (huR : DifferentiableOn ℝ uR meridionalHalfPlane)
    (huZ : DifferentiableOn ℝ uZ meridionalHalfPlane)
    (hF : DifferentiableOn ℝ (F t₀) meridionalHalfPlane)
    (hG_x : ContDiffOn ℝ 2 (G t₀) meridionalHalfPlane)
    (hdiv : ∀ q ∈ meridionalHalfPlane, IsAxisymmetricDivergenceFreeAt uR uZ q)
    (hpde : ∀ q ∈ meridionalHalfPlane, SatisfiesVorticityRatioEqAt ν uR uZ F G t₀ q)
    (hint_tr_r1 : IntegrableOn (fun q ↦ partialRho uR q * G t₀ q ^ 2 * q.1 ^ α)
      meridionalHalfPlane)
    (hint_tr_r2 : IntegrableOn (fun q ↦ uR q * (G t₀ q * partialRho (G t₀) q) * q.1 ^ α)
      meridionalHalfPlane)
    (hint_tr_r3 : IntegrableOn (fun q ↦ uR q * G t₀ q ^ 2 * q.1 ^ (α - 1)) meridionalHalfPlane)
    (hint_tr_z0 : IntegrableOn (fun q ↦ uZ q * G t₀ q ^ 2 * q.1 ^ α) meridionalHalfPlane)
    (hint_tr_z1 : IntegrableOn (fun q ↦ partialZ uZ q * G t₀ q ^ 2 * q.1 ^ α) meridionalHalfPlane)
    (hint_tr_z2 : IntegrableOn (fun q ↦ uZ q * (G t₀ q * partialZ (G t₀) q) * q.1 ^ α)
      meridionalHalfPlane)
    (h0_tr : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * G t₀ (r, z) ^ 2 * r ^ α) (𝓝[>] 0) (𝓝 0))
    (htop_tr : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * G t₀ (r, z) ^ 2 * r ^ α) atTop (𝓝 0))
    (hint_rr : IntegrableOn (fun q ↦ G t₀ q * partialRho (partialRho (G t₀)) q * q.1 ^ α)
      meridionalHalfPlane)
    (hint_r1 : IntegrableOn (fun q ↦ G t₀ q * partialRho (G t₀) q * q.1 ^ (α - 1))
      meridionalHalfPlane)
    (hint_zz : IntegrableOn (fun q ↦ G t₀ q * partialZ (partialZ (G t₀)) q * q.1 ^ α)
      meridionalHalfPlane)
    (hint_z0 : IntegrableOn (fun q ↦ G t₀ q * partialZ (G t₀) q * q.1 ^ α) meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (G t₀) q * q.1 ^ α) meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ G t₀ q ^ 2 * q.1 ^ (α - 2)) meridionalHalfPlane)
    (h0_r : ∀ᵐ z : ℝ,
      Tendsto (fun r ↦ G t₀ (r, z) * partialRho (G t₀) (r, z) * r ^ α) (𝓝[>] 0) (𝓝 0))
    (htop_r : ∀ᵐ z : ℝ,
      Tendsto (fun r ↦ G t₀ (r, z) * partialRho (G t₀) (r, z) * r ^ α) atTop (𝓝 0))
    (h0_G : ∀ᵐ z : ℝ, Tendsto (fun r ↦ G t₀ (r, z) ^ 2 * r ^ (α - 1)) (𝓝[>] 0) (𝓝 0))
    (htop_G : ∀ᵐ z : ℝ, Tendsto (fun r ↦ G t₀ (r, z) ^ 2 * r ^ (α - 1)) atTop (𝓝 0))
    (hint_src : IntegrableOn (fun q ↦ G t₀ q * partialZ (fun x ↦ F t₀ x ^ 2) q * q.1 ^ α)
      meridionalHalfPlane)
    (hform : ∫ q, posPart (radialStrain uR) q * G t₀ q ^ 2 ∂(meridionalMeasure α) ≤
      Λ * ∫ q, partialRho (G t₀) q ^ 2 ∂(meridionalMeasure α)) :
    0 < vorticityFormBoundThreshold ν α ∧
      0 < ν * ((5 - α) / (α - 1)) - ((α - 1) / 2) * Λ ∧
      (1 / 2) * deriv (fun t ↦ ∫ q, G t q ^ 2 ∂(meridionalMeasure α)) t₀ +
          ν * ∫ q, partialZ (G t₀) q ^ 2 ∂(meridionalMeasure α) +
          (ν * ((5 - α) / (α - 1)) - ((α - 1) / 2) * Λ) *
            ∫ q, partialRho (G t₀) q ^ 2 ∂(meridionalMeasure α) ≤
        2 * ∫ q, swirlCirculation (F t₀) q * axialCircDeriv (swirlCirculation (F t₀)) q * G t₀ q
          ∂(meridionalMeasure (α - 3)) := by
  have hα1 : 1 < α := by linarith
  have hthresh_pos : 0 < vorticityFormBoundThreshold ν α := by
    rw [vorticityFormBoundThreshold_apply]
    have h5 : 0 < 5 - α := sub_pos.mpr hα5
    have h1 : 0 < α - 1 := sub_pos.mpr hα1
    positivity
  have hδ_pos : 0 < ν * ((5 - α) / (α - 1)) - ((α - 1) / 2) * Λ :=
    sub_pos.mpr ((vorticity_formbound_threshold_iff hα1).mpr hΛ)
  refine ⟨hthresh_pos, hδ_pos, ?_⟩
  have hid := vorticityRatio_weighted_energy_identity hs hG_meas hG_int hGt_meas hG_tdiff
    hbound_int hbound huR huZ hF hG_x hdiv hpde hint_tr_r1 hint_tr_r2 hint_tr_r3 hint_tr_z0
    hint_tr_z1 hint_tr_z2 h0_tr htop_tr hint_rr hint_r1 hint_zz hint_z0 hint_grad hint_mass
    h0_r htop_r h0_G htop_G hint_src
  have hG_diff : ∀ q ∈ meridionalHalfPlane, DifferentiableAt ℝ (G t₀) q := fun q hq ↦
    (hG_x.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq)).differentiableAt (by norm_num)
  have hG_cont : ∀ z : ℝ, ContinuousOn (fun r ↦ partialRho (G t₀) (r, z)) (Ioi (0 : ℝ)) := fun z ↦
    (differentiableOn_partialRho_of_contDiffOn hG_x).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun r (hr : 0 < r) ↦ (mem_meridionalHalfPlane_iff (r, z)).mpr hr)
  have hint_r := integrableOn_partialRho_sq_of_gradSq2D hG_x hint_grad
  have hint_z := integrableOn_partialZ_sq_of_gradSq2D hG_x hint_grad
  have haniso := vorticityRatio_diffusion_anisotropic_lower_bound_of_integrable hα3
    hG_diff hG_cont hint_mass hint_r hint_z
  rw [diffusionForm_two_eq] at haniso
  have haniso_ν := mul_le_mul_of_nonneg_left haniso hν.le
  have hint_U : Integrable (fun q ↦ radialStrain uR q * G t₀ q ^ 2) (meridionalMeasure α) := by
    rw [integrable_meridionalMeasure_iff]
    refine hint_tr_r3.congr_fun (fun q hq ↦ ?_) measurableSet_meridionalHalfPlane
    have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
    have hsub : q.1 ^ (α - 1) = q.1 ^ α / q.1 := by
      rw [Real.rpow_sub hr, Real.rpow_one]
    dsimp only
    rw [radialStrain_apply, hsub]
    ring
  have hint_Upos : Integrable (fun q ↦ posPart (radialStrain uR) q * G t₀ q ^ 2)
      (meridionalMeasure α) := by
    have hmax_eq : (fun q ↦ posPart (radialStrain uR) q * G t₀ q ^ 2) =
        fun q ↦ max (radialStrain uR q * G t₀ q ^ 2) 0 := by
      funext q
      rw [posPart_apply, max_mul_of_nonneg _ _ (sq_nonneg (G t₀ q)), zero_mul]
    rw [hmax_eq]
    have hmeas : AEStronglyMeasurable (fun q ↦ max (radialStrain uR q * G t₀ q ^ 2) 0)
        (meridionalMeasure α) :=
      (continuous_id.max continuous_const).comp_aestronglyMeasurable hint_U.aestronglyMeasurable
    refine hint_U.norm.mono' hmeas (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hU_le : ∫ q, radialStrain uR q * G t₀ q ^ 2 ∂(meridionalMeasure α) ≤
      ∫ q, posPart (radialStrain uR) q * G t₀ q ^ 2 ∂(meridionalMeasure α) := by
    refine integral_mono hint_U hint_Upos fun q ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg (G t₀ q))
    rw [posPart_apply]
    exact le_max_left (radialStrain uR q) 0
  have hcoeff_nn : 0 ≤ (α - 1) / 2 := by linarith
  have htr_bound :
      ((α - 1) / 2) * ∫ q, radialStrain uR q * G t₀ q ^ 2 ∂(meridionalMeasure α) ≤
        ((α - 1) / 2) * Λ * ∫ q, partialRho (G t₀) q ^ 2 ∂(meridionalMeasure α) := by
    calc
      ((α - 1) / 2) * ∫ q, radialStrain uR q * G t₀ q ^ 2 ∂(meridionalMeasure α)
          ≤ ((α - 1) / 2) * ∫ q, posPart (radialStrain uR) q * G t₀ q ^ 2 ∂(meridionalMeasure α) :=
        mul_le_mul_of_nonneg_left hU_le hcoeff_nn
      _ ≤ ((α - 1) / 2) * (Λ * ∫ q, partialRho (G t₀) q ^ 2 ∂(meridionalMeasure α)) :=
        mul_le_mul_of_nonneg_left hform hcoeff_nn
      _ = ((α - 1) / 2) * Λ * ∫ q, partialRho (G t₀) q ^ 2 ∂(meridionalMeasure α) := by ring
  linarith

/-! ### 5. The three distinguished quadratic weights -/

/-- Navier--Stokes scale invariance of the quadratic $\alpha = 2$ swirl energy: for every
$\lambda > 0$, rescaling $F_\lambda(r, z) = \lambda^2 F(\lambda r, \lambda z)$ preserves
$\int F^2\,d\mu_2$. -/
theorem swirlEnergy_two_scale_invariant {lam : ℝ} (hlam : 0 < lam) (F : ℝ × ℝ → ℝ) :
    ∫ q, (lam ^ 2 * F (lam * q.1, lam * q.2)) ^ 2 ∂(meridionalMeasure 2) =
      ∫ q, F q ^ 2 ∂(meridionalMeasure 2) := by
  let T : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    ((Homeomorph.mulLeft₀ lam hlam.ne').prodCongr
      (Homeomorph.mulLeft₀ lam hlam.ne')).toMeasurableEquiv
  have hmap : Measure.map T (volume : Measure (ℝ × ℝ)) =
      (ENNReal.ofReal |lam⁻¹| * ENNReal.ofReal |lam⁻¹|) • (volume : Measure (ℝ × ℝ)) := by
    have hT : (T : ℝ × ℝ → ℝ × ℝ) = Prod.map (lam * ·) (lam * ·) := rfl
    rw [hT, Measure.volume_eq_prod, ← Measure.map_prod_map _ _
      (measurable_const_mul lam) (measurable_const_mul lam),
      Real.map_volume_mul_left hlam.ne', Measure.prod_smul_left, Measure.prod_smul_right,
      smul_smul]
  have hpre : T ⁻¹' meridionalHalfPlane = meridionalHalfPlane := by
    ext q
    simp only [mem_preimage, mem_meridionalHalfPlane_iff]
    change 0 < lam * q.1 ↔ 0 < q.1
    exact mul_pos_iff_of_pos_left hlam
  have hint_rew :
      ∫ q in meridionalHalfPlane, (lam ^ 2 * F (lam * q.1, lam * q.2)) ^ 2 * q.1 ^ (2 : ℝ) =
        lam ^ 2 * ∫ q in T ⁻¹' meridionalHalfPlane, F (T q) ^ 2 * (T q).1 ^ (2 : ℝ) := by
    rw [hpre, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_meridionalHalfPlane fun q _ ↦ ?_
    have hTq : T q = (lam * q.1, lam * q.2) := rfl
    rw [hTq, Real.rpow_two, Real.rpow_two]
    ring
  have hmap_int :
      ∫ q in T ⁻¹' meridionalHalfPlane, F (T q) ^ 2 * (T q).1 ^ (2 : ℝ) =
        ∫ q in meridionalHalfPlane, F q ^ 2 * q.1 ^ (2 : ℝ)
          ∂(Measure.map T (volume : Measure (ℝ × ℝ))) := by
    have heq := setIntegral_map_equiv (μ := (volume : Measure (ℝ × ℝ))) T
      (fun q ↦ F q ^ 2 * q.1 ^ (2 : ℝ)) meridionalHalfPlane
    simpa [T.symm_apply_apply] using heq.symm
  rw [integral_meridionalMeasure_eq, integral_meridionalMeasure_eq, hint_rew, hmap_int, hmap,
    Measure.restrict_smul, integral_smul_measure, smul_eq_mul, ENNReal.toReal_mul,
    abs_of_pos (inv_pos.mpr hlam), ENNReal.toReal_ofReal (inv_pos.mpr hlam).le, ← mul_assoc]
  field_simp [hlam.ne']

/-- Exact cancellation of transport and swirl stretching at the quadratic weight $\alpha = 5$:
for any axisymmetric divergence-free meridional velocity field $(u^r, u^z)$ and differentiable
swirl rate $F$ satisfying the radial and axial transport integrability and boundary conditions,
$\int (u^r F_r + u^z F_z + 2 U F)\,F\,d\mu_5 = 0$. -/
theorem swirl_transport_stretching_cancel_five {uR uZ F : ℝ × ℝ → ℝ}
    (huR : DifferentiableOn ℝ uR meridionalHalfPlane)
    (huZ : DifferentiableOn ℝ uZ meridionalHalfPlane)
    (hF : DifferentiableOn ℝ F meridionalHalfPlane)
    (hdiv : ∀ q ∈ meridionalHalfPlane, IsAxisymmetricDivergenceFreeAt uR uZ q)
    (hint_r1 : IntegrableOn (fun q ↦ partialRho uR q * F q ^ 2 * q.1 ^ (5 : ℝ)) meridionalHalfPlane)
    (hint_r2 : IntegrableOn (fun q ↦ uR q * (F q * partialRho F q) * q.1 ^ (5 : ℝ))
      meridionalHalfPlane)
    (hint_r3 : IntegrableOn (fun q ↦ uR q * F q ^ 2 * q.1 ^ ((5 : ℝ) - 1)) meridionalHalfPlane)
    (hint_z0 : IntegrableOn (fun q ↦ uZ q * F q ^ 2 * q.1 ^ (5 : ℝ)) meridionalHalfPlane)
    (hint_z1 : IntegrableOn (fun q ↦ partialZ uZ q * F q ^ 2 * q.1 ^ (5 : ℝ)) meridionalHalfPlane)
    (hint_z2 : IntegrableOn (fun q ↦ uZ q * (F q * partialZ F q) * q.1 ^ (5 : ℝ))
      meridionalHalfPlane)
    (h0 : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * F (r, z) ^ 2 * r ^ (5 : ℝ)) (𝓝[>] 0) (𝓝 0))
    (htop : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * F (r, z) ^ 2 * r ^ (5 : ℝ)) atTop (𝓝 0)) :
    ∫ q, (uR q * partialRho F q + uZ q * partialZ F q + 2 * radialStrain uR q * F q) * F q
        ∂(meridionalMeasure 5) = 0 := by
  have htr := weighted_transport_integral_eq (α := 5) huR huZ hF hdiv
    hint_r1 hint_r2 hint_r3 hint_z0 hint_z1 hint_z2 h0 htop
  have hint_tr : Integrable (fun q ↦ (uR q * partialRho F q + uZ q * partialZ F q) * F q)
      (meridionalMeasure 5) := by
    rw [integrable_meridionalMeasure_iff]
    refine (hint_r2.add hint_z2).congr (Eventually.of_forall fun q ↦ ?_)
    dsimp only [Pi.add_apply]
    ring
  have hint_st : Integrable (fun q ↦ 2 * (radialStrain uR q * F q ^ 2)) (meridionalMeasure 5) := by
    refine Integrable.const_mul ?_ 2
    rw [integrable_meridionalMeasure_iff]
    refine hint_r3.congr_fun (fun q hq ↦ ?_) measurableSet_meridionalHalfPlane
    have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
    have hsub : q.1 ^ ((5 : ℝ) - 1) = q.1 ^ (5 : ℝ) / q.1 := by
      rw [Real.rpow_sub hr, Real.rpow_one]
    dsimp only
    rw [radialStrain_apply, hsub]
    ring
  have hsplit :
      ∫ q, (uR q * partialRho F q + uZ q * partialZ F q + 2 * radialStrain uR q * F q) * F q
          ∂(meridionalMeasure 5) =
        ∫ q, (uR q * partialRho F q + uZ q * partialZ F q) * F q ∂(meridionalMeasure 5) +
          2 * ∫ q, radialStrain uR q * F q ^ 2 ∂(meridionalMeasure 5) := by
    rw [← integral_const_mul, ← integral_add hint_tr hint_st]
    exact integral_congr_ae (Eventually.of_forall fun q ↦ by ring)
  rw [hsplit, htr]
  ring

/-- Characterization of the three distinguished quadratic weights $\alpha \in \{2, 3, 5\}$:
* $\alpha = 2$: Navier--Stokes scale invariance of $\int F^2\,d\mu_2$;
* $\alpha = 3$: physical swirl kinetic energy $\int (r F)^2\,d\mu_1$ and pure $\Delta_5$
  Dirichlet form $\mathcal{D}_{3, 2}[F] = \int |\nabla F|^2\,d\mu_3$;
* $\alpha = 5$: three-dimensional $L^2$ circulation norm $\int \Gamma^2\,d\mu_1$ and vanishing
  Hardy-critical coercivity gap $c_{5, 2} = 0$. -/
theorem three_weights_quadratic (F : ℝ × ℝ → ℝ) :
    ((2 * (2 : ℝ) - 2 - 2 = 0 ∧
        ∀ {lam : ℝ}, 0 < lam →
          ∫ q, (lam ^ 2 * F (lam * q.1, lam * q.2)) ^ 2 ∂(meridionalMeasure 2) =
            ∫ q, F q ^ 2 ∂(meridionalMeasure 2)) ∧
      (∫ q, F q ^ 2 ∂(meridionalMeasure 3) =
          ∫ q, (q.1 * F q) ^ 2 ∂(meridionalMeasure 1) ∧
        diffusionForm 3 2 F = ∫ q, gradSq2D F q ∂(meridionalMeasure 3))) ∧
      (∫ q, F q ^ 2 ∂(meridionalMeasure 5) =
          ∫ q, swirlCirculation F q ^ 2 ∂(meridionalMeasure 1) ∧
        ((5 - (2 * (2 : ℝ) + 1)) / 2 = 0 ∧ coercivityGap 5 2 = 0)) := by
  refine ⟨⟨⟨by norm_num, fun hlam ↦ swirlEnergy_two_scale_invariant hlam F⟩, ?_, ?_⟩,
    ⟨?_, by norm_num, ?_⟩⟩
  · rw [integral_meridionalMeasure_eq, integral_meridionalMeasure_eq]
    refine setIntegral_congr_fun measurableSet_meridionalHalfPlane fun q _ ↦ ?_
    have h3 : q.1 ^ (3 : ℝ) = q.1 ^ 2 * q.1 ^ (1 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one]
      ring
    rw [h3]
    ring
  · rw [diffusionForm_two_eq]
    norm_num
  · rw [integral_meridionalMeasure_eq, integral_meridionalMeasure_eq]
    refine setIntegral_congr_fun measurableSet_meridionalHalfPlane fun q _ ↦ ?_
    have h5 : q.1 ^ (5 : ℝ) = (q.1 ^ 2) ^ 2 * q.1 ^ (1 : ℝ) := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one]
      ring
    rw [swirlCirculation_apply, h5]
    ring
  · rw [coercivityGap_two_eq]
    norm_num

end Papers.arxiv_2605_01875
