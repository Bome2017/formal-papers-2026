module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Han, Vicki Modisette, Ting Li, Akidul
   Haque, "Empirical-Bayes Elastic-Net Computation for Exponential Random Graph Models",
   arXiv:2608.25280 (v1), https://arxiv.org/abs/2608.25280. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25280.ERGMModel
public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Latent Scale Representation, Population Exchange–Gibbs Invariance, and Perturbation Bounds

This module formalizes the hierarchical latent-scale representation of the elastic-net prior,
the generalized inverse Gaussian (GIG) local-scale conditional law, the ideal population
exchange–Gibbs MCMC kernel invariance machinery, and the conditional total-variation perturbation
bounds for finite auxiliary ERGM simulation from Sections 2.4 and 3 of Han, Modisette, Li, and
Haque (`arXiv:2608.25280v1`).

## Main declarations

* `laplaceScaleMixIntegral`, `laplaceScaleMixIntegral_eq`: Andrews–Mallows Gaussian scale-mixture
  representation of the Laplace density on $(0, \infty)$.
* `elasticNetPrior1D_eq_latent_integral`, `elasticNetPrior_eq_latent_prod`: **Theorem 2**,
  expressing the joint elastic-net prior
  $\pi(\theta \mid \lambda_1, \lambda_2)$ as a $p$-fold product of truncated-Gamma scale mixtures
  of zero-mean Gaussians over $t_j \in (1, \infty)$.
* `latentScaleGIG_eq_gigKernel`, `latentScaleGIG_div_integral_eq_gigPDFReal`,
  `latentVariance_eq_u_div`: exact identification of the shifted local-scale conditional weights
  in Algorithm 1 with `ProbabilityTheory.gigKernel` and `ProbabilityTheory.gigPDFReal`.
* `admissiblePairs`, `card_admissiblePairs`, `popDEProposalDensity`, `popDEProposalDensity_symm`,
  `integral_popDEProposalDensity_eq_one`: uniform ordered-pair differential-evolution proposal
  density for $H \ge 3$ parallel chains and conditional proposal symmetry.
* `auxExpectedAcceptProb`, `exchangeMCMCProposalKernel`, `exchangeMCMCKernel`,
  `idealExchangeKernel`, `isReversible_idealExchangeKernel_posterior`,
  `invariant_idealExchangeKernel_posterior`: ideal and approximate exchange-MCMC transition kernels
  on $\mathbb{R}^p$, exact detailed balance, and stationarity under `ergmPosteriorMeasure`.
* `stageOneThetaKernel`, `stageTwoLatentKernel`, `singleChainGibbsKernel`,
  `invariant_stageOneThetaKernel`, `invariant_stageTwoLatentKernel`,
  `invariant_singleChainGibbsKernel`, `coordUpdateKernel`, `invariant_coordUpdateKernel_pi`,
  `sequentialPopKernel`, `invariant_sequentialPopKernel_pi`: **Theorem 3**, invariance of
  two-stage Gibbs and sequential
  $H$-chain coordinate-update kernels under product augmented targets $\Pi_H$.
* `tvDist_acceptRejectKernel_le`, `abs_sum_mul_sub_le_half_tvDist`, `tvDist_exchangeMCMCKernel_le`,
  `tvDist_comp_measure_le`, `tvDist_sequentialPopKernel_le`,
  `tvDist_invariant_le_of_kernel_perturbation`: **Proposition 2**, single-chain and sequential
  $H$-chain total-variation
  perturbation bounds via `ProbabilityTheory.dobrushinCoeff`.

## Source correspondence

* `main.tex` (`\label{sec:model}`, Section 2.4;
  `\label{sec:algorithms}`, Section 3):
  - Eq. `\eqref{laplace_andrew}`: `laplaceScaleMixIntegral`, `laplaceScaleMixIntegral_eq`.
  - Theorem 2, eq. `\eqref{lemma1}`:
    `elasticNetPrior1D_eq_latent_integral`, `elasticNetPrior_eq_latent_prod`.
  - Eqs. `\eqref{eq:theta_given_t}`–`\eqref{eq:gig_update}` & Algorithm 1:
    `latentScaleGIG_eq_gigKernel`,
    `latentScaleGIG_div_integral_eq_gigPDFReal`, `latentVariance_eq_u_div`, `admissiblePairs`,
    `popDEProposalDensity`.
  - Theorem 3:
    `isReversible_idealExchangeKernel_posterior`, `invariant_idealExchangeKernel_posterior`,
    `invariant_stageOneThetaKernel`, `invariant_stageTwoLatentKernel`,
    `invariant_singleChainGibbsKernel`, `invariant_coordUpdateKernel_pi`,
    `invariant_sequentialPopKernel_pi` (instantiated on the concrete $H$-chain population
    exchange–Gibbs kernel in `AugmentedPosterior.lean` and `PopulationMCMC.lean`).
  - Proposition 2:
    `tvDist_acceptRejectKernel_le`, `tvDist_exchangeMCMCKernel_le`, `tvDist_sequentialPopKernel_le`,
    `tvDist_invariant_le_of_kernel_perturbation` (see `PopulationMCMC.lean` and
    `PerturbationSharpness.lean` for the $H$-chain scaling factor $H$ and sharpness).

## Formalization Notes

* Proposition 2 (`\label{prop:auxiliary-perturbation}`, Section 3, p. 11 of `arXiv:2608.25280v1`)
  omits the factor $H$ when passing from a single-chain perturbation $\varepsilon_L$ to the
  sequential $H$-chain sweep ($H \ge 3$), and assumes $\tau(P) < 1$ on unbounded $\mathbb{R}^p$;
  see `Papers/arxiv_2608_25280/README.md` (`## Formalization Notes`),
  `PerturbationSharpness.lean`, and `CompactDomainContraction.lean`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_25280

/-! ### 1. Latent-Scale Representation and GIG Conditional Density -/

/-- The Andrews–Mallows Gaussian scale-mixture integral for the Laplace density:
$\int_0^\infty (2\pi s)^{-1/2} \exp(-z^2/(2s)) (a^2/2) \exp(-a^2 s/2)\,ds$. -/
def laplaceScaleMixIntegral (a z : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ),
    (1 / Real.sqrt (2 * Real.pi * s)) * Real.exp (-(z ^ 2 / (2 * s))) *
      ((a ^ 2 / 2) * Real.exp (-(a ^ 2 * s / 2)))
theorem laplaceScaleMixIntegral_def (a z : ℝ) :
    laplaceScaleMixIntegral a z =
      ∫ s in Ioi (0 : ℝ),
        (1 / Real.sqrt (2 * Real.pi * s)) * Real.exp (-(z ^ 2 / (2 * s))) *
          ((a ^ 2 / 2) * Real.exp (-(a ^ 2 * s / 2))) := rfl

private lemma integral_Ioi_exp_neg_half_mul_sub_div_sq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ u in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * (a * u - r / u) ^ 2)) =
      Real.sqrt (2 * Real.pi) / (2 * a) := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-(1 / 2 : ℝ) * (a * u - r / u) ^ 2)
  let φ : ℝ → ℝ := fun u ↦ r / (a * u)
  let φ' : ℝ → ℝ := fun u ↦ -(r / (a * u ^ 2))
  have hφ' : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' u) (Ioi 0) u := fun u hu ↦ by
    have hu0 : u ≠ 0 := (mem_Ioi.mp hu).ne'
    have h1 := (((hasDerivAt_id u).const_mul a).inv (mul_ne_zero ha.ne' hu0)).const_mul r
    convert h1.hasDerivWithinAt using 1
    · ext y; rfl
    · dsimp only [φ, φ']; change -(r / (a * u ^ 2)) = r * (-(a * 1) / (a * u) ^ 2)
      field_simp [ha.ne', hu0]
  have hφ_inj : InjOn φ (Ioi 0) := fun u hu v hv huv ↦ by
    have hu0 : u ≠ 0 := (mem_Ioi.mp hu).ne'; have hv0 : v ≠ 0 := (mem_Ioi.mp hv).ne'
    dsimp only [φ] at huv
    exact mul_left_cancel₀ ha.ne' (mul_left_cancel₀ hr.ne'
      ((div_eq_div_iff (mul_ne_zero ha.ne' hu0) (mul_ne_zero ha.ne' hv0)).mp huv)).symm
  have hφ_img : φ '' Ioi 0 = Ioi 0 := by
    ext v; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ by dsimp only [φ]; positivity,
      fun hv ↦ ⟨r / (a * v), by positivity, by dsimp only [φ]; field_simp [ha.ne', hr.ne', hv.ne']⟩⟩
  have hφ_eq : ∫ u in Ioi (0 : ℝ), g u = ∫ u in Ioi (0 : ℝ), (r / (a * u ^ 2)) * g (φ u) := by
    conv_lhs => rw [← hφ_img]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ' hφ_inj g]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := mem_Ioi.mp hu
    rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity : 0 < r / (a * u ^ 2))]
  have hgφ : ∀ u ∈ Ioi (0 : ℝ), g (φ u) = g u := fun u hu ↦ by
    have hu0 : u ≠ 0 := (mem_Ioi.mp hu).ne'; dsimp only [g, φ]; congr 2
    rw [show a * (r / (a * u)) - r / (r / (a * u)) = -(a * u - r / u) by
      field_simp [ha.ne', hr.ne', hu0]; ring, neg_sq]
  let ψ : ℝ → ℝ := fun u ↦ a * u - r / u
  let ψ' : ℝ → ℝ := fun u ↦ a + r / u ^ 2
  have hψ' : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' u) (Ioi 0) u := fun u hu ↦ by
    have hu0 : u ≠ 0 := (mem_Ioi.mp hu).ne'
    have hmul : HasDerivAt (fun t : ℝ ↦ a * t) a u := by
      simpa using (hasDerivAt_id u).const_mul a
    have hr_inv : HasDerivAt (fun t : ℝ ↦ r * t⁻¹) (r * -(u ^ 2)⁻¹) u :=
      (hasDerivAt_inv hu0).const_mul r
    convert (hmul.fun_sub hr_inv).hasDerivWithinAt using 1
    · rfl
    · dsimp only [ψ']; field_simp [hu0]; ring
  have hψ_inj : InjOn ψ (Ioi 0) := fun u hu v hv huv ↦ by
    have hu0 : 0 < u := mem_Ioi.mp hu; have hv0 : 0 < v := mem_Ioi.mp hv
    dsimp only [ψ] at huv
    have hmul : (u - v) * (a * (u * v) + r) = 0 := by
      calc (u - v) * (a * (u * v) + r)
        _ = (a * u - r / u - (a * v - r / v)) * (u * v) := by
            field_simp [hu0.ne', hv0.ne']; ring
        _ = 0 := by rw [sub_eq_zero.mpr huv, zero_mul]
    rcases mul_eq_zero.mp hmul with hsub | hpos
    · exact sub_eq_zero.mp hsub
    · exfalso; linarith [show 0 < a * (u * v) + r by positivity]
  have hψ_img : ψ '' Ioi 0 = univ := by
    ext w; simp only [mem_image, mem_Ioi, mem_univ, iff_true]
    have hdisc : 0 < w ^ 2 + 4 * a * r := by positivity
    have hnum_pos : 0 < w + Real.sqrt (w ^ 2 + 4 * a * r) := by
      have hw : |w| < Real.sqrt (w ^ 2 + 4 * a * r) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg w) (by linarith [show 0 < 4 * a * r by positivity])
      linarith [neg_abs_le w]
    let u : ℝ := (w + Real.sqrt (w ^ 2 + 4 * a * r)) / (2 * a)
    refine ⟨u, by dsimp only [u]; positivity, ?_⟩
    have hsq : Real.sqrt (w ^ 2 + 4 * a * r) ^ 2 = w ^ 2 + 4 * a * r := Real.sq_sqrt hdisc.le
    dsimp only [ψ, u]; field_simp [ha.ne', hnum_pos.ne']
    have hrew : w ^ 2 + a * 4 * r = w ^ 2 + 4 * a * r := by ring
    have hden : w + Real.sqrt (w ^ 2 + a * 4 * r) ≠ 0 := by rw [hrew]; exact hnum_pos.ne'
    rw [div_eq_iff hden, hrew]; nlinarith [hsq]
  let h : ℝ → ℝ := fun w ↦ Real.exp (-(1 / 2 : ℝ) * w ^ 2)
  have hh_int : IntegrableOn h (ψ '' Ioi 0) := by
    rw [hψ_img, integrableOn_univ]; exact integrable_exp_neg_mul_sq (by norm_num)
  have hcomp_int : IntegrableOn (fun u ↦ |ψ' u| • h (ψ u)) (Ioi 0) :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hψ' hψ_inj h).mp hh_int
  have hpt_eq : (fun u ↦ |ψ' u| • h (ψ u)) = fun u ↦ a * g u + (r / u ^ 2) * g u := by
    ext u
    have hψ'_pos : 0 < ψ' u := add_pos_of_pos_of_nonneg ha (div_nonneg hr.le (sq_nonneg u))
    rw [smul_eq_mul, abs_of_pos hψ'_pos]; dsimp only [ψ', h, g, ψ]; ring
  have hg_int : IntegrableOn g (Ioi 0) := by
    have hdom : ∀ u ∈ Ioi (0 : ℝ), ‖g u‖ ≤ (1 / a) * (|ψ' u| • h (ψ u)) := fun u _ ↦ by
      have hψ'_pos : 0 < ψ' u := add_pos_of_pos_of_nonneg ha (div_nonneg hr.le (sq_nonneg u))
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, smul_eq_mul, abs_of_pos hψ'_pos]
      dsimp only [ψ', h, g, ψ]
      have ha_le : a ≤ a + r / u ^ 2 := le_add_of_nonneg_right (div_nonneg hr.le (sq_nonneg u))
      calc Real.exp (-(1 / 2 : ℝ) * (a * u - r / u) ^ 2)
        _ = (1 / a) * (a * Real.exp (-(1 / 2 : ℝ) * (a * u - r / u) ^ 2)) := by field_simp [ha.ne']
        _ ≤ (1 / a) * ((a + r / u ^ 2) * Real.exp (-(1 / 2 : ℝ) * (a * u - r / u) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha_le (Real.exp_pos _).le)
              (by positivity)
    exact (hcomp_int.const_mul (1 / a)).mono'
      (Real.continuous_exp.measurable.comp (by fun_prop)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono hdom)
  have hrg_int : IntegrableOn (fun u ↦ (r / u ^ 2) * g u) (Ioi 0) := by
    rw [show (fun u ↦ (r / u ^ 2) * g u) = fun u ↦ (|ψ' u| • h (ψ u)) - a * g u from
      funext fun u ↦ eq_sub_of_add_eq' (congrFun hpt_eq u).symm]
    exact hcomp_int.sub (hg_int.const_mul a)
  have hJ0 : (∫ u in Ioi (0 : ℝ), (r / (a * u ^ 2)) * g u) = ∫ u in Ioi (0 : ℝ), g u := by
    rw [hφ_eq]; exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [hgφ u hu]
  have hJ_eq_I : (∫ u in Ioi (0 : ℝ), (r / u ^ 2) * g u) = a * ∫ u in Ioi (0 : ℝ), g u := by
    rw [show (fun u : ℝ ↦ (r / u ^ 2) * g u) = fun u ↦ a * ((r / (a * u ^ 2)) * g u) from
      funext fun u ↦ by field_simp [ha.ne'], integral_const_mul, hJ0]
  have hgauss : ∫ w : ℝ, h w = Real.sqrt (2 * Real.pi) := by
    dsimp only [h]; rw [integral_gaussian (1 / 2 : ℝ)]; congr 1; field_simp
  have hfull : ∫ w : ℝ, h w = 2 * a * ∫ u in Ioi (0 : ℝ), g u := by
    rw [← setIntegral_univ, ← hψ_img,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hψ' hψ_inj h,
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ congrFun hpt_eq u,
      integral_add (hg_int.const_mul a) hrg_int, integral_const_mul, hJ_eq_I]
    ring
  rw [hfull] at hgauss
  linarith [show ∫ u in Ioi (0 : ℝ), g u = Real.sqrt (2 * Real.pi) / (2 * a) by
    field_simp [ha.ne'] at hgauss ⊢; linarith]

/-- Andrews–Mallows (1974) Gaussian scale-mixture representation of the Laplace density
(eq. `\eqref{laplace_andrew}`): for `0 < a` and `z : ℝ`,
`laplaceScaleMixIntegral a z = (a / 2) * Real.exp (-a * |z|)`. -/
theorem laplaceScaleMixIntegral_eq {a : ℝ} (ha : 0 < a) (z : ℝ) :
    laplaceScaleMixIntegral a z = (a / 2) * Real.exp (-a * |z|) := by
  rw [laplaceScaleMixIntegral_def]
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero, mul_one, abs_zero, mul_zero]
    let f : ℝ → ℝ := fun u ↦ 2 * u ^ 2 / a ^ 2
    let f' : ℝ → ℝ := fun u ↦ 4 * u / a ^ 2
    have hf' : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' u) (Ioi 0) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_id u).fun_pow 2
      convert ((h1.const_mul 2).div_const (a ^ 2)).hasDerivWithinAt using 1
      dsimp only [f, f']; ring
    have hf_inj : InjOn f (Ioi 0) := fun u hu v hv huv ↦ by
      dsimp only [f] at huv
      have hsq : u ^ 2 = v ^ 2 := by
        have := congrArg (· * (a ^ 2 / 2)) huv; field_simp [ha.ne'] at this; exact this
      exact (sq_eq_sq₀ (mem_Ioi.mp hu).le (mem_Ioi.mp hv).le).mp hsq
    have hf_img : f '' Ioi 0 = Ioi 0 := by
      ext s; simp only [mem_image, mem_Ioi]
      refine ⟨fun ⟨u, hu, h⟩ ↦ h ▸ by dsimp only [f]; positivity,
        fun hs ↦ ⟨a * Real.sqrt (s / 2), by positivity, ?_⟩⟩
      dsimp only [f]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [ha.ne']
    let g : ℝ → ℝ := fun s ↦
      (1 / Real.sqrt (2 * Real.pi * s)) * ((a ^ 2 / 2) * Real.exp (-(a ^ 2 * s / 2)))
    conv_lhs => rw [← hf_img]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hf_inj g]
    have hpt : ∀ u ∈ Ioi (0 : ℝ),
        |f' u| • g (f u) = (a / Real.sqrt Real.pi) * Real.exp (-(1 : ℝ) * u ^ 2) := fun u hu ↦ by
      have hu0 : 0 < u := mem_Ioi.mp hu
      rw [smul_eq_mul, abs_of_pos (by positivity : 0 < f' u)]; dsimp only [f', g, f]
      have hsqrt :
          Real.sqrt (2 * Real.pi * (2 * u ^ 2 / a ^ 2)) = 2 * Real.sqrt Real.pi * u / a := by
        rw [show 2 * Real.pi * (2 * u ^ 2 / a ^ 2) = Real.pi * (2 * u / a) ^ 2 by ring,
          Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (by positivity)]; ring
      rw [hsqrt, show -(a ^ 2 * (2 * u ^ 2 / a ^ 2) / 2) = -(1 : ℝ) * u ^ 2 by field_simp [ha.ne']]
      field_simp [ha.ne', Real.sqrt_pos.mpr Real.pi_pos, hu0.ne']; norm_num
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, integral_gaussian_Ioi 1,
      div_one]
    field_simp [Real.sqrt_pos.mpr Real.pi_pos]
  · have hr : 0 < |z| := abs_pos.mpr hz
    let f : ℝ → ℝ := fun u ↦ u ^ 2; let f' : ℝ → ℝ := fun u ↦ 2 * u
    have hf' : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' u) (Ioi 0) u := fun u _ ↦ by
      simpa using ((hasDerivAt_id u).fun_pow 2).hasDerivWithinAt
    have hf_inj : InjOn f (Ioi 0) := fun u hu v hv huv ↦
      (sq_eq_sq₀ (mem_Ioi.mp hu).le (mem_Ioi.mp hv).le).mp huv
    have hf_img : f '' Ioi 0 = Ioi 0 := by
      ext s; simp only [mem_image, mem_Ioi]
      exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ sq_pos_of_pos hu,
        fun hs ↦ ⟨Real.sqrt s, Real.sqrt_pos.mpr hs, Real.sq_sqrt hs.le⟩⟩
    let g : ℝ → ℝ := fun s ↦ (1 / Real.sqrt (2 * Real.pi * s)) *
      Real.exp (-(z ^ 2 / (2 * s))) * ((a ^ 2 / 2) * Real.exp (-(a ^ 2 * s / 2)))
    conv_lhs => rw [← hf_img]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hf_inj g]
    have hpt : ∀ u ∈ Ioi (0 : ℝ), |f' u| • g (f u) =
        ((a ^ 2 / Real.sqrt (2 * Real.pi)) * Real.exp (-a * |z|)) *
          Real.exp (-(1 / 2 : ℝ) * (a * u - |z| / u) ^ 2) := fun u hu ↦ by
      have hu0 : 0 < u := mem_Ioi.mp hu
      rw [smul_eq_mul, abs_of_pos (by positivity : 0 < f' u)]; dsimp only [f', g, f]
      have hsqrt : Real.sqrt (2 * Real.pi * u ^ 2) = Real.sqrt (2 * Real.pi) * u := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hu0.le]
      have hexp_sum : Real.exp (-(z ^ 2 / (2 * u ^ 2))) * Real.exp (-(a ^ 2 * u ^ 2 / 2)) =
          Real.exp (-a * |z|) * Real.exp (-(1 / 2 : ℝ) * (a * u - |z| / u) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1
        field_simp [hu0.ne']; nlinarith [sq_abs z]
      rw [hsqrt]
      calc 2 * u * (1 / (Real.sqrt (2 * Real.pi) * u) *
            Real.exp (-(z ^ 2 / (2 * u ^ 2))) * (a ^ 2 / 2 * Real.exp (-(a ^ 2 * u ^ 2 / 2))))
        _ = (a ^ 2 / Real.sqrt (2 * Real.pi)) *
              (Real.exp (-(z ^ 2 / (2 * u ^ 2))) * Real.exp (-(a ^ 2 * u ^ 2 / 2))) := by
            field_simp [Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi), hu0.ne']
        _ = (a ^ 2 / Real.sqrt (2 * Real.pi)) * Real.exp (-a * |z|) *
              Real.exp (-(1 / 2 : ℝ) * (a * u - |z| / u) ^ 2) := by rw [hexp_sum]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
      integral_Ioi_exp_neg_half_mul_sub_div_sq ha hr]
    field_simp [ha.ne', Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)]

/-- One-dimensional latent truncated-Gamma Gaussian scale-mixture representation of
`elasticNetPrior1D lam1 lam2 x` for `0 < lam1` and `0 < lam2`. -/
theorem elasticNetPrior1D_eq_latent_integral {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (x : ℝ) :
    elasticNetPrior1D lam1 lam2 x =
      (lam1 / (2 * Real.sqrt Real.pi * Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)))) *
        ∫ t in Ioi (1 : ℝ),
          (t - 1) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((lam2 * t / (t - 1)) * x ^ 2) - (lam1 ^ 2 / (4 * lam2)) * t) := by
  let f : ℝ → ℝ := fun s ↦ 1 + 2 * lam2 * s
  let f' : ℝ → ℝ := fun _ ↦ 2 * lam2
  have hf' : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' s) (Ioi 0) s := fun s _ ↦ by
    have hmul : HasDerivAt (fun t : ℝ ↦ 2 * lam2 * t) (2 * lam2) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * lam2)
    simpa [f, f'] using (hmul.const_add 1).hasDerivWithinAt
  have hf_inj : InjOn f (Ioi 0) := fun s _ t _ hst ↦ by
    dsimp only [f] at hst
    have h2 : 2 * lam2 * s = 2 * lam2 * t := by linarith
    exact mul_left_cancel₀ (by positivity : 2 * lam2 ≠ 0) h2
  have hf_img : f '' Ioi 0 = Ioi 1 := by
    ext t; simp only [mem_image, mem_Ioi]
    refine ⟨?_, fun ht ↦ ⟨(t - 1) / (2 * lam2), by positivity, ?_⟩⟩
    · rintro ⟨s, hs, rfl⟩; dsimp only [f]; linarith [show 0 < 2 * lam2 * s by positivity]
    · dsimp only [f]; field_simp [hlam2.ne']; ring
  let g : ℝ → ℝ := fun t ↦ (t - 1) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-((lam2 * t / (t - 1)) * x ^ 2) - (lam1 ^ 2 / (4 * lam2)) * t)
  have hsub :
      (∫ t in Ioi (1 : ℝ), g t) =
        ∫ s in Ioi (0 : ℝ),
          (2 * lam2) * ((2 * lam2 * s) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((lam2 * (1 + 2 * lam2 * s) / (2 * lam2 * s)) * x ^ 2) -
              (lam1 ^ 2 / (4 * lam2)) * (1 + 2 * lam2 * s))) := by
    rw [← hf_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hf_inj g]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [smul_eq_mul, abs_of_pos (by positivity : 0 < f' s)]
    dsimp only [f', g, f]; ring_nf
  have hscale : Real.exp (-lam1 * |x|) = (2 / lam1) * laplaceScaleMixIntegral lam1 x := by
    rw [laplaceScaleMixIntegral_eq hlam1 x]; field_simp [hlam1.ne']
  rw [elasticNetPrior1D_def, elasticNetNormConst_def, Real.exp_sub, hscale,
    laplaceScaleMixIntegral_def, hsub]
  have hL :
      Real.sqrt lam2 * Real.exp (-(lam1 ^ 2 / (4 * lam2))) *
          (Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)))⁻¹ *
        ((2 / lam1 * ∫ s in Ioi (0 : ℝ),
          (1 / Real.sqrt (2 * Real.pi * s)) * Real.exp (-(x ^ 2 / (2 * s))) *
            ((lam1 ^ 2 / 2) * Real.exp (-(lam1 ^ 2 * s / 2)))) /
          Real.exp (lam2 * x ^ 2)) =
      (Real.sqrt lam2 * Real.exp (-(lam1 ^ 2 / (4 * lam2))) *
          (Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)))⁻¹ *
          Real.exp (-(lam2 * x ^ 2)) * (2 / lam1)) *
        ∫ s in Ioi (0 : ℝ),
          (1 / Real.sqrt (2 * Real.pi * s)) * Real.exp (-(x ^ 2 / (2 * s))) *
            ((lam1 ^ 2 / 2) * Real.exp (-(lam1 ^ 2 * s / 2))) := by
    rw [Real.exp_neg (lam2 * x ^ 2)]; ring
  rw [hL, ← integral_const_mul (f := fun s : ℝ ↦ (1 / Real.sqrt (2 * Real.pi * s)) *
      Real.exp (-(x ^ 2 / (2 * s))) * ((lam1 ^ 2 / 2) * Real.exp (-(lam1 ^ 2 * s / 2))))
      (μ := volume.restrict (Ioi 0)),
    ← integral_const_mul (f := fun s : ℝ ↦ (2 * lam2) * ((2 * lam2 * s) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-((lam2 * (1 + 2 * lam2 * s) / (2 * lam2 * s)) * x ^ 2) -
        (lam1 ^ 2 / (4 * lam2)) * (1 + 2 * lam2 * s)))) (μ := volume.restrict (Ioi 0))]
  have hgamma : 0 < Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)) :=
    Real.upperIncompleteGamma_pos_of_pos_right (by positivity)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlam2_sqrt : 0 < Real.sqrt lam2 := Real.sqrt_pos.mpr hlam2
  refine setIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun s hs ↦ ?_
  have hs0 : 0 < s := mem_Ioi.mp hs
  have hrpow : (2 * lam2 * s) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (2 * lam2 * s))⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  have hsqrt1 : Real.sqrt (2 * lam2 * s) = Real.sqrt 2 * Real.sqrt lam2 * Real.sqrt s := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hsqrt2 : Real.sqrt (2 * Real.pi * s) = Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt s := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hexp_eq :
      Real.exp (-((lam2 * (1 + 2 * lam2 * s) / (2 * lam2 * s)) * x ^ 2) -
        (lam1 ^ 2 / (4 * lam2)) * (1 + 2 * lam2 * s)) =
      Real.exp (-(lam1 ^ 2 / (4 * lam2))) * Real.exp (-(x ^ 2 / (2 * s))) *
        Real.exp (-(lam1 ^ 2 * s / 2)) * Real.exp (-(lam2 * x ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
    field_simp [hlam2.ne', hs0.ne']; ring
  rw [hrpow, hsqrt1, hsqrt2, hexp_eq]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrts_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
  field_simp [hlam1.ne', hlam2.ne', hgamma.ne', hpi.ne', hlam2_sqrt.ne',
    hsqrt2_pos.ne', hsqrts_pos.ne']
  exact Real.sq_sqrt hlam2.le

/-- **Theorem 2** (`\label{thm:latent-representation}`, eq. `\eqref{lemma1}`): for `0 < lam1` and
`0 < lam2`, the joint $p$-dimensional elastic-net prior density admits the latent truncated-Gamma
Gaussian scale-mixture product representation over $t_j \in (1, \infty)$. -/
theorem elasticNetPrior_eq_latent_prod {p : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (θ : Fin p → ℝ) :
    elasticNetPrior lam1 lam2 θ =
      (lam1 / (2 * Real.sqrt Real.pi *
        Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)))) ^ p *
        ∏ j : Fin p, ∫ t in Ioi (1 : ℝ), (t - 1) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((lam2 * t / (t - 1)) * (θ j) ^ 2) - (lam1 ^ 2 / (4 * lam2)) * t) := by
  rw [elasticNetPrior_eq_prod]; simp_rw [elasticNetPrior1D_eq_latent_integral hlam1 hlam2]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

/-- Exact identification of the shifted local-scale conditional weight in $u_j = t_j - 1 > 0$
with `ProbabilityTheory.gigKernel (1 / 2) (lam1 ^ 2 / (2 * lam2)) (2 * lam2 * (θj - μj) ^ 2) u`
(Algorithm 1 line 12, eq. `\eqref{eq:gig_update}`). -/
theorem latentScaleGIG_eq_gigKernel {lam1 lam2 : ℝ} (hlam2 : 0 < lam2) (θj μj : ℝ) {u : ℝ}
    (hu : 0 < u) :
    u ^ (-(1 / 2 : ℝ)) *
      Real.exp (-((lam2 * (1 + u) / u) * (θj - μj) ^ 2) - (lam1 ^ 2 / (4 * lam2)) * (1 + u)) =
      Real.exp (-(lam2 * (θj - μj) ^ 2 + lam1 ^ 2 / (4 * lam2))) *
        ProbabilityTheory.gigKernel (1 / 2) (lam1 ^ 2 / (2 * lam2))
          (2 * lam2 * (θj - μj) ^ 2) u := by
  rw [ProbabilityTheory.gigKernel_of_pos _ _ _ hu, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
  rw [mul_left_comm, ← Real.exp_add]; congr 2; field_simp [hlam2.ne', hu.ne']; ring

/-- Exact normalization of the shifted local-scale conditional density in $u_j = t_j - 1 > 0$
to `ProbabilityTheory.gigPDFReal (1 / 2) (lam1 ^ 2 / (2 * lam2)) (2 * lam2 * (θj - μj) ^ 2) u`
via Basset's modified Bessel function normalization (`ProbabilityTheory.integral_gigKernel_Ioi`). -/
theorem latentScaleGIG_div_integral_eq_gigPDFReal {lam1 lam2 : ℝ} (hlam1 : 0 < lam1)
    (hlam2 : 0 < lam2) {θj μj : ℝ} (hne : θj ≠ μj) {u : ℝ} (hu : 0 < u) :
    (u ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((lam2 * (1 + u) / u) * (θj - μj) ^ 2) - (lam1 ^ 2 / (4 * lam2)) * (1 + u))) /
      (∫ v in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((lam2 * (1 + v) / v) * (θj - μj) ^ 2) - (lam1 ^ 2 / (4 * lam2)) * (1 + v))) =
      ProbabilityTheory.gigPDFReal (1 / 2) (lam1 ^ 2 / (2 * lam2))
        (2 * lam2 * (θj - μj) ^ 2) u := by
  have ha : 0 < lam1 ^ 2 / (2 * lam2) := by positivity
  have hb : 0 < 2 * lam2 * (θj - μj) ^ 2 :=
    mul_pos (mul_pos two_pos hlam2) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have hc : 0 < Real.exp (-(lam2 * (θj - μj) ^ 2 + lam1 ^ 2 / (4 * lam2))) := Real.exp_pos _
  have hint :
      (∫ v in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((lam2 * (1 + v) / v) * (θj - μj) ^ 2) - (lam1 ^ 2 / (4 * lam2)) * (1 + v))) =
      Real.exp (-(lam2 * (θj - μj) ^ 2 + lam1 ^ 2 / (4 * lam2))) *
        ProbabilityTheory.gigNormConst (1 / 2) (lam1 ^ 2 / (2 * lam2))
          (2 * lam2 * (θj - μj) ^ 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioi
        (fun v hv ↦ latentScaleGIG_eq_gigKernel hlam2 θj μj hv),
      integral_const_mul, ProbabilityTheory.integral_gigKernel_Ioi (1 / 2) ha hb]
  rw [latentScaleGIG_eq_gigKernel hlam2 θj μj hu, hint, mul_div_mul_left _ _ hc.ne',
    ProbabilityTheory.gigPDFReal_eq_div_of_pos (1 / 2) ha hb hu]

/-- Latent Gaussian conditional variance identity $V_{jh} = u_{jh}/(2(1 + u_{jh})\lambda_2)$
for $t_{jh} = 1 + u_{jh}$ (Algorithm 1 line 8). -/
theorem latentVariance_eq_u_div (lam2 u : ℝ) :
    ((1 + u) - 1) / (2 * (1 + u) * lam2) = u / (2 * (1 + u) * lam2) := by ring

/-! ### 2. Population Differential-Evolution Proposal Symmetry and Exchange–Gibbs Invariance -/

/-- Admissible ordered partner pairs $(h_1, h_2)$ for chain $h$ in population MCMC:
$h_1 \neq h_2$, $h_1 \neq h$, and $h_2 \neq h$ (Algorithm 1 line 6). -/
def admissiblePairs (H : ℕ) (h : Fin H) : Finset (Fin H × Fin H) :=
  Finset.univ.filter fun q : Fin H × Fin H ↦ q.1 ≠ q.2 ∧ q.1 ≠ h ∧ q.2 ≠ h
theorem admissiblePairs_def (H : ℕ) (h : Fin H) :
    admissiblePairs H h =
      Finset.univ.filter fun q : Fin H × Fin H ↦ q.1 ≠ q.2 ∧ q.1 ≠ h ∧ q.2 ≠ h := rfl

@[simp, grind =]
theorem mem_admissiblePairs {H : ℕ} {h : Fin H} {q : Fin H × Fin H} :
    q ∈ admissiblePairs H h ↔ q.1 ≠ q.2 ∧ q.1 ≠ h ∧ q.2 ≠ h := by simp [admissiblePairs_def]

/-- Exact cardinality `(H - 1) * (H - 2)` of `admissiblePairs H h` for `1 ≤ H`. -/
theorem card_admissiblePairs {H : ℕ} (hH : 1 ≤ H) (h : Fin H) :
    (admissiblePairs H h).card = (H - 1) * (H - 2) := by
  have heq : admissiblePairs H h = (Finset.univ.erase h).offDiag := by
    ext ⟨h₁, h₂⟩; simp [and_left_comm, and_comm]
  rw [heq, Finset.offDiag_card, Finset.card_erase_of_mem (Finset.mem_univ h),
    Finset.card_univ, Fintype.card_fin]
  rcases H with _ | _ | H
  · omega
  · simp
  · rw [show H + 1 + 1 - 1 = H + 1 by omega, show H + 1 + 1 - 2 = H by omega]
    zify [show H + 1 ≤ (H + 1) * (H + 1) by nlinarith]; ring

/-- Nonemptiness of `admissiblePairs H h` whenever `3 ≤ H`. -/
theorem admissiblePairs_nonempty {H : ℕ} (hH : 3 ≤ H) (h : Fin H) :
    (admissiblePairs H h).Nonempty := by
  rw [← Finset.card_pos, card_admissiblePairs (by omega) h]; exact Nat.mul_pos (by omega) (by omega)

/-- Conditional population differential-evolution proposal density for chain $h$
(Algorithm 1 line 6). -/
def popDEProposalDensity {H p : ℕ} (γ : ℝ) (φ : (Fin p → ℝ) → ℝ)
    (θpop : Fin H → Fin p → ℝ) (h : Fin H) (θh θh' : Fin p → ℝ) : ℝ :=
  ((admissiblePairs H h).card : ℝ)⁻¹ *
    ∑ q ∈ admissiblePairs H h, φ (θh' - θh - γ • (θpop q.1 - θpop q.2))
theorem popDEProposalDensity_def {H p : ℕ} (γ : ℝ) (φ : (Fin p → ℝ) → ℝ)
    (θpop : Fin H → Fin p → ℝ) (h : Fin H) (θh θh' : Fin p → ℝ) :
    popDEProposalDensity γ φ θpop h θh θh' = ((admissiblePairs H h).card : ℝ)⁻¹ *
      ∑ q ∈ admissiblePairs H h, φ (θh' - θh - γ • (θpop q.1 - θpop q.2)) := rfl

/-- Nonnegativity of `popDEProposalDensity` for a nonnegative innovation density `φ`. -/
theorem popDEProposalDensity_nonneg {H p : ℕ} (γ : ℝ) {φ : (Fin p → ℝ) → ℝ}
    (hφ : ∀ u, 0 ≤ φ u) (θpop : Fin H → Fin p → ℝ) (h : Fin H) (θh θh' : Fin p → ℝ) :
    0 ≤ popDEProposalDensity γ φ θpop h θh θh' :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ hφ _)

/-- Symmetry $q_h(\theta_h, \theta'_h) = q_h(\theta'_h, \theta_h)$ when $\varphi(-u) = \varphi(u)$
(Theorem 3). -/
theorem popDEProposalDensity_symm {H p : ℕ} (γ : ℝ) {φ : (Fin p → ℝ) → ℝ}
    (hφ_symm : ∀ u, φ (-u) = φ u) (θpop : Fin H → Fin p → ℝ) (h : Fin H) (θh θh' : Fin p → ℝ) :
    popDEProposalDensity γ φ θpop h θh θh' = popDEProposalDensity γ φ θpop h θh' θh := by
  rw [popDEProposalDensity_def, popDEProposalDensity_def]; congr 1
  refine Finset.sum_bij (fun q _ ↦ (q.2, q.1))
    (fun q hq ↦ by rw [mem_admissiblePairs] at hq ⊢; exact ⟨hq.1.symm, hq.2.2, hq.2.1⟩)
    (fun _ _ _ _ heq ↦ Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)
    (fun q hq ↦ ⟨(q.2, q.1), by rw [mem_admissiblePairs] at hq ⊢; exact ⟨hq.1.symm, hq.2.2, hq.2.1⟩,
      Prod.mk.eta.symm⟩)
    (fun q _ ↦ ?_)
  rw [show θh - θh' - γ • (θpop q.2 - θpop q.1) = -(θh' - θh - γ • (θpop q.1 - θpop q.2)) by
    ext j; simp; ring, hφ_symm]

/-- Unit normalization
$\int_{\mathbb{R}^p} q_h(\theta'_h \mid \theta_h, \theta_{-h})\,d\theta'_h = 1$
for `3 ≤ H` when $\int_{\mathbb{R}^p} \varphi(u)\,du = 1$. -/
theorem integral_popDEProposalDensity_eq_one {H p : ℕ} (hH : 3 ≤ H) (γ : ℝ)
    {φ : (Fin p → ℝ) → ℝ} (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    (θpop : Fin H → Fin p → ℝ) (h : Fin H) (θh : Fin p → ℝ) :
    ∫ θh' : Fin p → ℝ, popDEProposalDensity γ φ θpop h θh θh' = 1 := by
  simp_rw [popDEProposalDensity_def]
  have hshift : ∀ q : Fin H × Fin H,
      (fun θh' : Fin p → ℝ ↦ φ (θh' - θh - γ • (θpop q.1 - θpop q.2))) =
        fun θh' ↦ φ (θh' - (θh + γ • (θpop q.1 - θpop q.2))) := fun q ↦ by
    ext θh'; congr 1; simp only [sub_eq_add_neg]; abel
  rw [integral_const_mul, integral_finsetSum (admissiblePairs H h) fun q _ ↦ by
    rw [hshift q]; exact hφ_int.comp_sub_right _]
  have heach : ∀ q ∈ admissiblePairs H h,
      (∫ θh' : Fin p → ℝ, φ (θh' - θh - γ • (θpop q.1 - θpop q.2))) = 1 := fun q _ ↦ by
    rw [hshift q, integral_sub_right_eq_self, hφ_one]
  rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀
    (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (admissiblePairs_nonempty hH h)).ne')

/-- Expected exchange acceptance probability averaged over an auxiliary network law
$\mu_{\mathrm{aux}}(\theta')$:
$\bar{\alpha}(\theta, \theta') = \sum_{y' \in \mathcal{Y}} \mu_{\mathrm{aux}}(\theta', y')\,
\alpha_{\mathrm{ex}}(\theta, \theta'; y')$. -/
def auxExpectedAcceptProb {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ)
    (q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) (μ_aux : (Fin p → ℝ) → 𝒴 → ℝ) (θ θ' : Fin p → ℝ) : ℝ :=
  ∑ y' : 𝒴, μ_aux θ' y' * exchangeAcceptProb s y y' (elasticNetPrior lam1 lam2) q θ θ'
theorem auxExpectedAcceptProb_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ)
    (q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) (μ_aux : (Fin p → ℝ) → 𝒴 → ℝ) (θ θ' : Fin p → ℝ) :
    auxExpectedAcceptProb s y lam1 lam2 q μ_aux θ θ' =
      ∑ y' : 𝒴, μ_aux θ' y' * exchangeAcceptProb s y y' (elasticNetPrior lam1 lam2) q θ θ' := rfl

/-- Nonnegativity of `auxExpectedAcceptProb` for `0 < lam1`, `0 < lam2`, nonnegative proposal `q`,
and nonnegative auxiliary probabilities `μ_aux`. -/
theorem auxExpectedAcceptProb_nonneg {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hq : ∀ θ θ', 0 ≤ q θ θ')
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ : ∀ θ' y', 0 ≤ μ_aux θ' y') (θ θ' : Fin p → ℝ) :
    0 ≤ auxExpectedAcceptProb s y lam1 lam2 q μ_aux θ θ' :=
  Finset.sum_nonneg fun y' _ ↦ mul_nonneg (hμ θ' y')
    (exchangeAcceptProb_nonneg s y y' (elasticNetPrior_pos hlam1 hlam2 θ).le
      (elasticNetPrior_pos hlam1 hlam2 θ').le (hq θ θ') (hq θ' θ))

/-- Unit upper bound `auxExpectedAcceptProb ≤ 1` when `∑ y', μ_aux θ' y' = 1`. -/
theorem auxExpectedAcceptProb_le_one {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) (q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y')
    (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1) (θ θ' : Fin p → ℝ) :
    auxExpectedAcceptProb s y lam1 lam2 q μ_aux θ θ' ≤ 1 := by
  rw [auxExpectedAcceptProb_def]
  calc ∑ y' : 𝒴, μ_aux θ' y' * exchangeAcceptProb s y y' (elasticNetPrior lam1 lam2) q θ θ'
    _ ≤ ∑ y' : 𝒴, μ_aux θ' y' * 1 := Finset.sum_le_sum fun y' _ ↦
        mul_le_mul_of_nonneg_left (exchangeAcceptProb_le_one s y y' _ q θ θ') (hμ_nn θ' y')
    _ = 1 := by simp [hμ_sum θ']

/-- Joint measurability of `auxExpectedAcceptProb` when `q` and `μ_aux` are measurable. -/
theorem measurable_auxExpectedAcceptProb {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ)
    {q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hq : Measurable (Function.uncurry q))
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y')) :
    Measurable (Function.uncurry (auxExpectedAcceptProb s y lam1 lam2 q μ_aux)) := by
  unfold Function.uncurry auxExpectedAcceptProb
  refine Finset.measurable_sum Finset.univ fun y' _ ↦ (hμ y' |>.comp measurable_snd).mul ?_
  simp only [exchangeAcceptProb_def, exchangeRatio_def]
  refine measurable_const.min ((Real.continuous_exp.measurable.comp
      ((Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_pi_apply j).mul measurable_const).comp (measurable_fst.sub measurable_snd))).mul
    (((continuous_elasticNetPrior lam1 lam2).measurable.comp measurable_snd).div
      ((continuous_elasticNetPrior lam1 lam2).measurable.comp measurable_fst)) |>.mul
    ((hq.comp measurable_swap).div hq))

/-- Proposal kernel on $\mathbb{R}^p$ induced by proposal density $q(\theta, \theta') \ge 0$
with respect to Lebesgue measure `volume`. -/
def exchangeMCMCProposalKernel {p : ℕ} (q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) :
    Kernel (Fin p → ℝ) (Fin p → ℝ) :=
  proposalDensityKernel volume (fun θ θ' ↦ ENNReal.ofReal (q θ θ'))
theorem exchangeMCMCProposalKernel_def {p : ℕ} (q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) :
    exchangeMCMCProposalKernel q =
      proposalDensityKernel volume (fun θ θ' ↦ ENNReal.ofReal (q θ θ')) := rfl

/-- `exchangeMCMCProposalKernel q` is a Markov kernel whenever $q$ is jointly measurable,
nonnegative, and integrates to $1$ on $\mathbb{R}^p$. -/
theorem isMarkovKernel_exchangeMCMCProposalKernel {p : ℕ}
    {q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hq_meas : Measurable (Function.uncurry q))
    (hq_nn : ∀ θ θ', 0 ≤ q θ θ') (hq_int : ∀ θ, Integrable (q θ))
    (hq_one : ∀ θ, ∫ θ', q θ θ' = 1) :
    IsMarkovKernel (exchangeMCMCProposalKernel q) := by
  refine isMarkovKernel_proposalDensityKernel volume (ENNReal.measurable_ofReal.comp hq_meas)
    fun θ ↦ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hq_int θ) (Eventually.of_forall (hq_nn θ)),
    hq_one θ, ENNReal.ofReal_one]

/-- Marginal exchange-MCMC transition kernel on $\mathbb{R}^p$ with auxiliary law `μ_aux`. -/
def exchangeMCMCKernel {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ)
    (q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) (μ_aux : (Fin p → ℝ) → 𝒴 → ℝ) :
    Kernel (Fin p → ℝ) (Fin p → ℝ) :=
  acceptRejectKernel (exchangeMCMCProposalKernel q)
    (fun θ θ' ↦ ENNReal.ofReal (auxExpectedAcceptProb s y lam1 lam2 q μ_aux θ θ'))
theorem exchangeMCMCKernel_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ)
    (q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) (μ_aux : (Fin p → ℝ) → 𝒴 → ℝ) :
    exchangeMCMCKernel s y lam1 lam2 q μ_aux = acceptRejectKernel (exchangeMCMCProposalKernel q)
      (fun θ θ' ↦ ENNReal.ofReal (auxExpectedAcceptProb s y lam1 lam2 q μ_aux θ θ')) := rfl

/-- Ideal exchange-MCMC transition kernel using exact auxiliary draws `ergmProb s θ'`. -/
def idealExchangeKernel {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) (q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) :
    Kernel (Fin p → ℝ) (Fin p → ℝ) :=
  exchangeMCMCKernel s y lam1 lam2 q (fun θ' y' ↦ ergmProb s θ' y')
theorem idealExchangeKernel_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) (q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) :
    idealExchangeKernel s y lam1 lam2 q =
      exchangeMCMCKernel s y lam1 lam2 q (fun θ' y' ↦ ergmProb s θ' y') := rfl

/-- `exchangeMCMCKernel` is a Markov kernel whenever the proposal kernel is Markov and
$\mu_{\mathrm{aux}}(\theta')$ is a probability vector on $\mathcal{Y}$. -/
theorem isMarkovKernel_exchangeMCMCKernel {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ)
    {q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hq_meas : Measurable (Function.uncurry q))
    (hq_nn : ∀ θ θ', 0 ≤ q θ θ') (hq_int : ∀ θ, Integrable (q θ))
    (hq_one : ∀ θ, ∫ θ', q θ θ' = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1) :
    IsMarkovKernel (exchangeMCMCKernel s y lam1 lam2 q μ_aux) := by
  have : IsMarkovKernel (exchangeMCMCProposalKernel q) :=
    isMarkovKernel_exchangeMCMCProposalKernel hq_meas hq_nn hq_int hq_one
  refine isMarkovKernel_acceptRejectKernel _
    (ENNReal.measurable_ofReal.comp
      (measurable_auxExpectedAcceptProb s y lam1 lam2 hq_meas hμ_meas))
    fun θ θ' ↦ ENNReal.ofReal_le_one.mpr
      (auxExpectedAcceptProb_le_one s y lam1 lam2 q hμ_nn hμ_sum θ θ')

/-- `idealExchangeKernel` is a Markov kernel on $\mathbb{R}^p$. -/
theorem isMarkovKernel_idealExchangeKernel {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ)
    {q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hq_meas : Measurable (Function.uncurry q))
    (hq_nn : ∀ θ θ', 0 ≤ q θ θ') (hq_int : ∀ θ, Integrable (q θ))
    (hq_one : ∀ θ, ∫ θ', q θ θ' = 1) :
    IsMarkovKernel (idealExchangeKernel s y lam1 lam2 q) :=
  isMarkovKernel_exchangeMCMCKernel s y lam1 lam2 hq_meas hq_nn hq_int hq_one
    (fun y' ↦ (continuous_ergmProb s y').measurable)
    (fun θ' y' ↦ (ergmProb_pos s θ' y').le) (fun θ' ↦ sum_ergmProb s θ')

private lemma exchange_flux_symm {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hq_nn : ∀ θ θ', 0 ≤ q θ θ')
    (hq_symm : ∀ θ θ', q θ θ' = q θ' θ) (θ θ' : Fin p → ℝ) :
    ergmUnnormPosterior s y lam1 lam2 θ * q θ θ' *
        auxExpectedAcceptProb s y lam1 lam2 q (fun u v ↦ ergmProb s u v) θ θ' =
      ergmUnnormPosterior s y lam1 lam2 θ' * q θ' θ *
        auxExpectedAcceptProb s y lam1 lam2 q (fun u v ↦ ergmProb s u v) θ' θ := by
  have hterm : ∀ u v : Fin p → ℝ, ∀ y' : 𝒴,
      ergmUnnormPosterior s y lam1 lam2 u * q u v *
        (ergmProb s v y' * exchangeAcceptProb s y y' (elasticNetPrior lam1 lam2) q u v) =
      min (ergmUnnormPosterior s y lam1 lam2 u * q u v * ergmProb s v y')
        (ergmUnnormPosterior s y lam1 lam2 v * q v u * ergmProb s u y') := fun u v y' ↦ by
    rw [← mul_assoc, exchangeAcceptProb_def, exchangeRatio_def, mul_min_of_nonneg _ _
      (mul_nonneg (mul_nonneg (ergmUnnormPosterior_pos s y hlam1 hlam2 u).le (hq_nn u v))
        (ergmProb_pos s v y').le), mul_one]
    congr 1
    rcases eq_or_lt_of_le (hq_nn u v) with hq0 | hq_pos
    · simp [← hq0, ← hq_symm u v]
    · have hq'_pos : 0 < q v u := by rwa [← hq_symm u v]
      have hπu := (elasticNetPrior_pos hlam1 hlam2 u).ne'
      have hZu := ergmPartition_ne_zero s u; have hZv := ergmPartition_ne_zero s v
      have hexp_id :
          Real.exp (dotProduct (u - v) (s y' - s y)) *
            Real.exp (dotProduct u (s y)) * Real.exp (dotProduct v (s y')) =
          Real.exp (dotProduct v (s y)) * Real.exp (dotProduct u (s y')) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]; ring
      rw [ergmUnnormPosterior_def, ergmUnnormPosterior_def, ergmProb_def, ergmProb_def,
        ergmProb_def, ergmProb_def]
      calc (Real.exp (dotProduct u (s y)) / ergmPartition s u * elasticNetPrior lam1 lam2 u) *
            q u v * (Real.exp (dotProduct v (s y')) / ergmPartition s v) *
            (Real.exp (dotProduct (u - v) (s y' - s y)) *
              (elasticNetPrior lam1 lam2 v / elasticNetPrior lam1 lam2 u) * (q v u / q u v))
        _ = (Real.exp (dotProduct (u - v) (s y' - s y)) *
              Real.exp (dotProduct u (s y)) * Real.exp (dotProduct v (s y'))) *
              elasticNetPrior lam1 lam2 v * q v u / (ergmPartition s u * ergmPartition s v) := by
            field_simp [hZu, hZv, hπu, hq_pos.ne']
        _ = (Real.exp (dotProduct v (s y)) / ergmPartition s v * elasticNetPrior lam1 lam2 v) *
              q v u * (Real.exp (dotProduct u (s y')) / ergmPartition s u) := by
            rw [hexp_id]; field_simp [hZu, hZv]
  simp_rw [auxExpectedAcceptProb_def, Finset.mul_sum, hterm]
  exact Finset.sum_congr rfl fun y' _ ↦ min_comm _ _

/-- Detailed balance (reversibility) of `idealExchangeKernel` with respect to the elastic-net ERGM
posterior measure `ergmPosteriorMeasure s y lam1 lam2` when the proposal density
$q(\theta, \theta')$ is symmetric (Theorem 3). -/
theorem isReversible_idealExchangeKernel_posterior {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hq_meas : Measurable (Function.uncurry q))
    (hq_nn : ∀ θ θ', 0 ≤ q θ θ') (hq_symm : ∀ θ θ', q θ θ' = q θ' θ) :
    (idealExchangeKernel s y lam1 lam2 q).IsReversible (ergmPosteriorMeasure s y lam1 lam2) := by
  rw [ergmPosteriorMeasure_eq_withDensity s y hlam1 hlam2]
  have hm_pos := ergmMarginalLik_pos s y hlam1 hlam2
  have hunnorm_eq :
      volume.withDensity (fun θ ↦ ENNReal.ofReal (ergmPosteriorDensity s y lam1 lam2 θ)) =
        ENNReal.ofReal (ergmMarginalLik s y lam1 lam2)⁻¹ •
          volume.withDensity (fun θ ↦ ENNReal.ofReal (ergmUnnormPosterior s y lam1 lam2 θ)) := by
    have hmeas : Measurable (fun θ ↦ ENNReal.ofReal (ergmUnnormPosterior s y lam1 lam2 θ)) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_ergmProb s y).mul (continuous_elasticNetPrior lam1 lam2)).measurable
    rw [← withDensity_smul _ hmeas]
    refine withDensity_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only; rw [Pi.smul_apply, smul_eq_mul, ergmPosteriorDensity_def, div_eq_inv_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le)]
  rw [hunnorm_eq]; refine isReversible_smul_measure ?_ _
  let qE : (Fin p → ℝ) → (Fin p → ℝ) → ℝ≥0∞ := fun θ θ' ↦ ENNReal.ofReal (q θ θ')
  let αE : (Fin p → ℝ) → (Fin p → ℝ) → ℝ≥0∞ := fun θ θ' ↦
    ENNReal.ofReal (auxExpectedAcceptProb s y lam1 lam2 q (fun u v ↦ ergmProb s u v) θ θ')
  let wE : (Fin p → ℝ) → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal (ergmUnnormPosterior s y lam1 lam2 θ)
  have hqE : Measurable (Function.uncurry qE) := ENNReal.measurable_ofReal.comp hq_meas
  have hαE : Measurable (Function.uncurry αE) := ENNReal.measurable_ofReal.comp
    (measurable_auxExpectedAcceptProb s y lam1 lam2 hq_meas fun y' ↦
      (continuous_ergmProb s y').measurable)
  have hwE : Measurable wE := ENNReal.measurable_ofReal.comp
    ((continuous_ergmProb s y).mul (continuous_elasticNetPrior lam1 lam2)).measurable
  have : IsSFiniteKernel (proposalDensityKernel volume qE) :=
    isSFiniteKernel_proposalDensityKernel volume (fun _ _ ↦ ENNReal.ofReal_ne_top)
  rw [idealExchangeKernel_def, exchangeMCMCKernel_def, exchangeMCMCProposalKernel_def]
  refine isReversible_acceptRejectKernel_of_accepted hαE fun A B hA hB ↦ ?_
  have h_inner : ∀ (S : Set (Fin p → ℝ)) (hS : MeasurableSet S) (θ : Fin p → ℝ),
      (∫⁻ θ' in S, αE θ θ' ∂(proposalDensityKernel volume qE θ)) =
        ∫⁻ θ' in S, qE θ θ' * αE θ θ' ∂volume := fun S hS θ ↦ by
    rw [proposalDensityKernel_apply volume hqE θ,
      setLIntegral_withDensity_eq_setLIntegral_mul volume hqE.of_uncurry_left
        hαE.of_uncurry_left hS]; rfl
  have hm_int : ∀ (S : Set (Fin p → ℝ)),
      Measurable (fun θ ↦ ∫⁻ θ' in S, qE θ θ' * αE θ θ' ∂volume) :=
    fun S ↦ (hqE.mul hαE).lintegral_prod_right' (ν := volume.restrict S)
  have hpull : ∀ (S T : Set (Fin p → ℝ)),
      (∫⁻ θ in S, wE θ * ∫⁻ θ' in T, qE θ θ' * αE θ θ' ∂volume ∂volume) =
        ∫⁻ θ in S, ∫⁻ θ' in T, wE θ * qE θ θ' * αE θ θ' ∂volume ∂volume := fun S T ↦
    lintegral_congr fun θ ↦ by
      rw [← lintegral_const_mul (wE θ) (f := fun θ' ↦ qE θ θ' * αE θ θ')
        (hqE.of_uncurry_left.mul hαE.of_uncurry_left)]
      exact lintegral_congr fun θ' ↦ (mul_assoc _ _ _).symm
  rw [lintegral_congr fun θ ↦ h_inner B hB θ, lintegral_congr fun θ ↦ h_inner A hA θ,
    setLIntegral_withDensity_eq_setLIntegral_mul volume hwE (hm_int B) hA,
    setLIntegral_withDensity_eq_setLIntegral_mul volume hwE (hm_int A) hB]
  simp only [Pi.mul_apply]; rw [hpull A B, hpull B A]
  rw [show (∫⁻ θ in A, ∫⁻ θ' in B, wE θ * qE θ θ' * αE θ θ' ∂volume ∂volume) =
      ∫⁻ θ in A, ∫⁻ θ' in B, wE θ' * qE θ' θ * αE θ' θ ∂volume ∂volume from
    lintegral_congr fun θ ↦ lintegral_congr fun θ' ↦ by
      have hw_nn := (ergmUnnormPosterior_pos s y hlam1 hlam2 θ).le
      have hw'_nn := (ergmUnnormPosterior_pos s y hlam1 hlam2 θ').le
      dsimp only [wE, qE, αE]
      rw [← ENNReal.ofReal_mul hw_nn, ← ENNReal.ofReal_mul (mul_nonneg hw_nn (hq_nn θ θ')),
        ← ENNReal.ofReal_mul hw'_nn, ← ENNReal.ofReal_mul (mul_nonneg hw'_nn (hq_nn θ' θ)),
        exchange_flux_symm s y hlam1 hlam2 hq_nn hq_symm θ θ']]
  exact lintegral_lintegral_swap
    ((((hwE.comp measurable_snd).mul (hqE.comp measurable_swap)).mul
      (hαE.comp measurable_swap)).aemeasurable)

/-- Stationarity (`Kernel.Invariant`) of `ergmPosteriorMeasure s y lam1 lam2` under
`idealExchangeKernel` (Theorem 3). -/
theorem invariant_idealExchangeKernel_posterior {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hq_meas : Measurable (Function.uncurry q))
    (hq_nn : ∀ θ θ', 0 ≤ q θ θ') (hq_int : ∀ θ, Integrable (q θ))
    (hq_one : ∀ θ, ∫ θ', q θ θ' = 1) (hq_symm : ∀ θ θ', q θ θ' = q θ' θ) :
    (idealExchangeKernel s y lam1 lam2 q).Invariant (ergmPosteriorMeasure s y lam1 lam2) := by
  have : IsMarkovKernel (idealExchangeKernel s y lam1 lam2 q) :=
    isMarkovKernel_idealExchangeKernel s y lam1 lam2 hq_meas hq_nn hq_int hq_one
  exact (isReversible_idealExchangeKernel_posterior s y hlam1 hlam2 hq_meas hq_nn hq_symm).invariant

private lemma measurable_map_param {A α β : Type*} [MeasurableSpace A] [MeasurableSpace α]
    [MeasurableSpace β] {μ : A → Measure α} (hμ : Measurable μ) [∀ a, IsProbabilityMeasure (μ a)]
    {g : A → α → β} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun a : A ↦ (μ a).map (g a)) := by
  let M : Kernel A α := ⟨μ, hμ⟩
  have : IsMarkovKernel M := ⟨‹_›⟩
  let K : Kernel A β := Kernel.deterministic (Function.uncurry g) hg ∘ₖ (Kernel.id ×ₖ M)
  have heq : (fun a : A ↦ (μ a).map (g a)) = K := by
    ext a s hs
    have hga : Measurable (g a) := hg.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hga hs]
    dsimp only [K, M]
    rw [Kernel.comp_apply' _ _ _ hs, Kernel.prod_apply]
    simp_rw [Kernel.id_apply, Kernel.deterministic_apply' hg _ hs]
    let F : A × α → ℝ≥0∞ := fun b ↦ s.indicator (fun _ ↦ 1) (Function.uncurry g b)
    have hF : Measurable F := (measurable_const.indicator hs).comp hg
    change (μ a) (g a ⁻¹' s) = ∫⁻ b, F b ∂(Measure.dirac a).prod (μ a)
    rw [lintegral_prod F hF.aemeasurable, lintegral_dirac' _ hF.lintegral_prod_right']
    simp only [F, Function.uncurry_apply_pair]
    have hpre : (fun x : α ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g a x)) =
        (g a ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x; by_cases hx : g a x ∈ s <;> simp [hx]
    rw [hpre, lintegral_indicator_const (hga hs), one_mul]
  rw [heq]; exact K.measurable

/-- Stage-1 coordinate update kernel on `Θ × T`: updates `θ` given `t` via `κ_θ t θ` while
leaving `t` fixed (Algorithm 1 lines 5–10). -/
def stageOneThetaKernel {Θ T : Type*} [MeasurableSpace Θ] [MeasurableSpace T]
    (κ_θ : T → Kernel Θ Θ) [∀ t, IsMarkovKernel (κ_θ t)]
    (hθ : Measurable (Function.uncurry fun t θ ↦ κ_θ t θ)) : Kernel (Θ × T) (Θ × T) where
  toFun p := (κ_θ p.2 p.1).map (fun θ' ↦ (θ', p.2))
  measurable' := by
    exact measurable_map_param (μ := fun p : Θ × T ↦ κ_θ p.2 p.1)
      (hθ.comp (measurable_snd.prodMk measurable_fst))
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))

theorem stageOneThetaKernel_apply {Θ T : Type*} [MeasurableSpace Θ] [MeasurableSpace T]
    (κ_θ : T → Kernel Θ Θ) [∀ t, IsMarkovKernel (κ_θ t)]
    (hθ : Measurable (Function.uncurry fun t θ ↦ κ_θ t θ)) (p : Θ × T) :
    stageOneThetaKernel κ_θ hθ p = (κ_θ p.2 p.1).map (fun θ' ↦ (θ', p.2)) := rfl

/-- Stage-2 coordinate update kernel on `Θ × T`: updates `t` given `θ` via `κ_t θ t` while
leaving `θ` fixed (Algorithm 1 lines 11–13). -/
def stageTwoLatentKernel {Θ T : Type*} [MeasurableSpace Θ] [MeasurableSpace T]
    (κ_t : Θ → Kernel T T) [∀ θ, IsMarkovKernel (κ_t θ)]
    (ht : Measurable (Function.uncurry fun θ t ↦ κ_t θ t)) : Kernel (Θ × T) (Θ × T) where
  toFun p := (κ_t p.1 p.2).map (fun t' ↦ (p.1, t'))
  measurable' := by
    exact measurable_map_param (μ := fun p : Θ × T ↦ κ_t p.1 p.2)
      (ht.comp (measurable_fst.prodMk measurable_snd))
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

theorem stageTwoLatentKernel_apply {Θ T : Type*} [MeasurableSpace Θ] [MeasurableSpace T]
    (κ_t : Θ → Kernel T T) [∀ θ, IsMarkovKernel (κ_t θ)]
    (ht : Measurable (Function.uncurry fun θ t ↦ κ_t θ t)) (p : Θ × T) :
    stageTwoLatentKernel κ_t ht p = (κ_t p.1 p.2).map (fun t' ↦ (p.1, t')) := rfl

/-- `stageOneThetaKernel` is a Markov kernel whenever each `κ_θ t` is Markov. -/
theorem isMarkovKernel_stageOneThetaKernel {Θ T : Type*} [MeasurableSpace Θ] [MeasurableSpace T]
    (κ_θ : T → Kernel Θ Θ) [∀ t, IsMarkovKernel (κ_θ t)]
    (hθ : Measurable (Function.uncurry fun t θ ↦ κ_θ t θ)) :
    IsMarkovKernel (stageOneThetaKernel κ_θ hθ) :=
  ⟨fun _ ↦ ⟨by rw [stageOneThetaKernel_apply,
    Measure.map_apply measurable_prodMk_right MeasurableSet.univ]; exact measure_univ⟩⟩

/-- `stageTwoLatentKernel` is a Markov kernel whenever each `κ_t θ` is Markov. -/
theorem isMarkovKernel_stageTwoLatentKernel {Θ T : Type*} [MeasurableSpace Θ] [MeasurableSpace T]
    (κ_t : Θ → Kernel T T) [∀ θ, IsMarkovKernel (κ_t θ)]
    (ht : Measurable (Function.uncurry fun θ t ↦ κ_t θ t)) :
    IsMarkovKernel (stageTwoLatentKernel κ_t ht) :=
  ⟨fun _ ↦ ⟨by rw [stageTwoLatentKernel_apply,
    Measure.map_apply measurable_prodMk_left MeasurableSet.univ]; exact measure_univ⟩⟩

/-- Stage-2 latent-scale update leaves the augmented measure `μ_Θ ⊗ₘ κ_lat` invariant whenever
`κ_t θ` leaves the conditional law `κ_lat θ` invariant for every `θ` (Theorem 3). -/
theorem invariant_stageTwoLatentKernel {Θ T : Type*} [MeasurableSpace Θ] [MeasurableSpace T]
    {μ_Θ : Measure Θ} [IsProbabilityMeasure μ_Θ]
    {κ_lat : Kernel Θ T} [IsMarkovKernel κ_lat]
    {κ_t : Θ → Kernel T T} [∀ θ, IsMarkovKernel (κ_t θ)]
    (ht : Measurable (Function.uncurry fun θ t ↦ κ_t θ t))
    (hinv : ∀ θ : Θ, (κ_t θ).Invariant (κ_lat θ)) :
    (stageTwoLatentKernel κ_t ht).Invariant (μ_Θ ⊗ₘ κ_lat) := by
  have : IsMarkovKernel (stageTwoLatentKernel κ_t ht) := isMarkovKernel_stageTwoLatentKernel κ_t ht
  have hF : (μ_Θ ⊗ₘ κ_lat).FiniteSpanningSetsIn
      (image2 (· ×ˢ ·) {s : Set Θ | MeasurableSet s} {t : Set T | MeasurableSet t}) :=
    ⟨fun _ ↦ univ ×ˢ univ, fun _ ↦ ⟨univ, MeasurableSet.univ, univ, MeasurableSet.univ, rfl⟩,
      fun _ ↦ measure_lt_top _ _, by ext ⟨x, y⟩; simp⟩
  refine (hF.ext generateFrom_prod.symm isPiSystem_prod ?_).symm
  rintro _ ⟨A, hA, B, hB, rfl⟩
  rw [Measure.bind_apply (hA.prod hB) (stageTwoLatentKernel κ_t ht).aemeasurable,
    Measure.compProd_apply_prod hA hB,
    Measure.lintegral_compProd ((stageTwoLatentKernel κ_t ht).measurable_coe (hA.prod hB)),
    ← lintegral_indicator hA]
  refine lintegral_congr fun θ ↦ ?_
  have hinner : ∀ t : T, (stageTwoLatentKernel κ_t ht (θ, t)) (A ×ˢ B) =
      A.indicator (1 : Θ → ℝ≥0∞) θ * κ_t θ t B := fun t ↦ by
    rw [stageTwoLatentKernel_apply, Measure.map_apply measurable_prodMk_left (hA.prod hB)]
    by_cases hθ : θ ∈ A
    · rw [show (fun t' : T ↦ (θ, t')) ⁻¹' (A ×ˢ B) = B by ext t'; simp [hθ],
        indicator_of_mem hθ, Pi.one_apply, one_mul]
    · rw [show (fun t' : T ↦ (θ, t')) ⁻¹' (A ×ˢ B) = ∅ by ext t'; simp [hθ],
        measure_empty, indicator_of_notMem hθ, zero_mul]
  have hm : Measurable (fun t : T ↦ κ_t θ t B) :=
    (Measure.measurable_coe hB).comp ht.of_uncurry_left
  rw [lintegral_congr hinner, lintegral_const_mul _ hm,
    ← Measure.bind_apply hB (κ_t θ).aemeasurable, (hinv θ).def]
  by_cases hθ : θ ∈ A <;> simp [hθ]

/-- Stage-1 parameter update leaves `(μ_T ⊗ₘ κ_condΘ).map Prod.swap` invariant whenever
`κ_θ t` leaves `κ_condΘ t` invariant for every `t` (Theorem 3). -/
theorem invariant_stageOneThetaKernel {Θ T : Type*} [MeasurableSpace Θ] [MeasurableSpace T]
    {μ_T : Measure T} [IsProbabilityMeasure μ_T]
    {κ_condΘ : Kernel T Θ} [IsMarkovKernel κ_condΘ]
    {κ_θ : T → Kernel Θ Θ} [∀ t, IsMarkovKernel (κ_θ t)]
    (hθ : Measurable (Function.uncurry fun t θ ↦ κ_θ t θ))
    (hinv : ∀ t : T, (κ_θ t).Invariant (κ_condΘ t)) :
    (stageOneThetaKernel κ_θ hθ).Invariant ((μ_T ⊗ₘ κ_condΘ).map Prod.swap) := by
  have : IsMarkovKernel (stageOneThetaKernel κ_θ hθ) := isMarkovKernel_stageOneThetaKernel κ_θ hθ
  let π := (μ_T ⊗ₘ κ_condΘ).map Prod.swap
  have : IsProbabilityMeasure π := ⟨by
    dsimp only [π]; rw [Measure.map_apply measurable_swap MeasurableSet.univ]; exact measure_univ⟩
  have hF : π.FiniteSpanningSetsIn
      (image2 (· ×ˢ ·) {s : Set Θ | MeasurableSet s} {t : Set T | MeasurableSet t}) :=
    ⟨fun _ ↦ univ ×ˢ univ, fun _ ↦ ⟨univ, MeasurableSet.univ, univ, MeasurableSet.univ, rfl⟩,
      fun _ ↦ measure_lt_top π _, by ext ⟨x, y⟩; simp⟩
  refine (hF.ext generateFrom_prod.symm isPiSystem_prod ?_).symm
  rintro _ ⟨A, hA, B, hB, rfl⟩
  have hπ_rect : π (A ×ˢ B) = ∫⁻ t in B, κ_condΘ t A ∂μ_T := by
    dsimp only [π]
    rw [Measure.map_apply measurable_swap (hA.prod hB), preimage_swap_prod,
      Measure.compProd_apply_prod hB hA]
  rw [Measure.bind_apply (hA.prod hB) (stageOneThetaKernel κ_θ hθ).aemeasurable, hπ_rect,
    ← lintegral_indicator hB]; symm
  change (∫⁻ p, (stageOneThetaKernel κ_θ hθ p) (A ×ˢ B) ∂((μ_T ⊗ₘ κ_condΘ).map Prod.swap)) = _
  have hmeas_swap : Measurable (fun a : T × Θ ↦ (stageOneThetaKernel κ_θ hθ a.swap) (A ×ˢ B)) :=
    ((stageOneThetaKernel κ_θ hθ).measurable_coe (hA.prod hB)).comp measurable_swap
  rw [lintegral_map ((stageOneThetaKernel κ_θ hθ).measurable_coe (hA.prod hB)) measurable_swap,
    Measure.lintegral_compProd hmeas_swap]
  refine lintegral_congr fun t ↦ ?_
  have hinner : ∀ θ : Θ, (stageOneThetaKernel κ_θ hθ (θ, t)) (A ×ˢ B) =
      B.indicator (1 : T → ℝ≥0∞) t * κ_θ t θ A := fun θ ↦ by
    rw [stageOneThetaKernel_apply, Measure.map_apply measurable_prodMk_right (hA.prod hB)]
    by_cases ht : t ∈ B
    · rw [show (fun θ' : Θ ↦ (θ', t)) ⁻¹' (A ×ˢ B) = A by ext θ'; simp [ht],
        indicator_of_mem ht, Pi.one_apply, one_mul]
    · rw [show (fun θ' : Θ ↦ (θ', t)) ⁻¹' (A ×ˢ B) = ∅ by ext θ'; simp [ht],
        measure_empty, indicator_of_notMem ht, zero_mul]
  have hm : Measurable (fun θ : Θ ↦ κ_θ t θ A) :=
    (Measure.measurable_coe hA).comp hθ.of_uncurry_left
  rw [show (fun θ : Θ ↦ (stageOneThetaKernel κ_θ hθ (t, θ).swap) (A ×ˢ B)) =
      fun θ ↦ B.indicator (1 : T → ℝ≥0∞) t * κ_θ t θ A from funext fun θ ↦ hinner θ,
    lintegral_const_mul _ hm, ← Measure.bind_apply hA (κ_θ t).aemeasurable, (hinv t).def]
  by_cases ht : t ∈ B <;> simp [ht]

/-- Composite single-chain augmented exchange–Gibbs transition kernel
`stageTwoLatentKernel κ_t ht ∘ₖ stageOneThetaKernel κ_θ hθ` on `Θ × T`. -/
def singleChainGibbsKernel {Θ T : Type*} [MeasurableSpace Θ] [MeasurableSpace T]
    (κ_θ : T → Kernel Θ Θ) [∀ t, IsMarkovKernel (κ_θ t)]
    (hθ : Measurable (Function.uncurry fun t θ ↦ κ_θ t θ))
    (κ_t : Θ → Kernel T T) [∀ θ, IsMarkovKernel (κ_t θ)]
    (ht : Measurable (Function.uncurry fun θ t ↦ κ_t θ t)) : Kernel (Θ × T) (Θ × T) :=
  stageTwoLatentKernel κ_t ht ∘ₖ stageOneThetaKernel κ_θ hθ

theorem singleChainGibbsKernel_def {Θ T : Type*} [MeasurableSpace Θ] [MeasurableSpace T]
    (κ_θ : T → Kernel Θ Θ) [∀ t, IsMarkovKernel (κ_θ t)]
    (hθ : Measurable (Function.uncurry fun t θ ↦ κ_θ t θ))
    (κ_t : Θ → Kernel T T) [∀ θ, IsMarkovKernel (κ_t θ)]
    (ht : Measurable (Function.uncurry fun θ t ↦ κ_t θ t)) :
    singleChainGibbsKernel κ_θ hθ κ_t ht =
      stageTwoLatentKernel κ_t ht ∘ₖ stageOneThetaKernel κ_θ hθ := rfl

theorem isMarkovKernel_singleChainGibbsKernel {Θ T : Type*} [MeasurableSpace Θ]
    [MeasurableSpace T] (κ_θ : T → Kernel Θ Θ) [∀ t, IsMarkovKernel (κ_θ t)]
    (hθ : Measurable (Function.uncurry fun t θ ↦ κ_θ t θ))
    (κ_t : Θ → Kernel T T) [∀ θ, IsMarkovKernel (κ_t θ)]
    (ht : Measurable (Function.uncurry fun θ t ↦ κ_t θ t)) :
    IsMarkovKernel (singleChainGibbsKernel κ_θ hθ κ_t ht) := by
  have : IsMarkovKernel (stageOneThetaKernel κ_θ hθ) := isMarkovKernel_stageOneThetaKernel _ _
  have : IsMarkovKernel (stageTwoLatentKernel κ_t ht) := isMarkovKernel_stageTwoLatentKernel _ _
  rw [singleChainGibbsKernel_def]; infer_instance

/-- Stationarity of the single-chain augmented target `π_chain` under `singleChainGibbsKernel`
whenever both stages leave `π_chain` invariant (Theorem 3). -/
theorem invariant_singleChainGibbsKernel {Θ T : Type*} [MeasurableSpace Θ] [MeasurableSpace T]
    {π_chain : Measure (Θ × T)}
    {κ_θ : T → Kernel Θ Θ} [∀ t, IsMarkovKernel (κ_θ t)]
    (hθ : Measurable (Function.uncurry fun t θ ↦ κ_θ t θ))
    {κ_t : Θ → Kernel T T} [∀ θ, IsMarkovKernel (κ_t θ)]
    (ht : Measurable (Function.uncurry fun θ t ↦ κ_t θ t))
    (h1 : (stageOneThetaKernel κ_θ hθ).Invariant π_chain)
    (h2 : (stageTwoLatentKernel κ_t ht).Invariant π_chain) :
    (singleChainGibbsKernel κ_θ hθ κ_t ht).Invariant π_chain := h2.comp h1

/-- Coordinate-`h` update kernel on an `H`-chain population state `Fin H → E`: updates coordinate
`h` via `κ z (z h)` while keeping all other coordinates $i \neq h$ unchanged. -/
def coordUpdateKernel {H : ℕ} {E : Type*} [MeasurableSpace E]
    (h : Fin H) (κ : (Fin H → E) → Kernel E E) [∀ z, IsMarkovKernel (κ z)]
    (hκ : Measurable (fun z : Fin H → E ↦ κ z (z h))) : Kernel (Fin H → E) (Fin H → E) where
  toFun z := (κ z (z h)).map (Function.update z h)
  measurable' := by
    exact measurable_map_param hκ (measurable_pi_iff.mpr fun i ↦ by
      dsimp only [Function.uncurry]; by_cases hi : i = h
      · subst hi; simp [measurable_snd]
      · simp only [Function.update_of_ne hi]; exact (measurable_pi_apply i).comp measurable_fst)

theorem coordUpdateKernel_apply {H : ℕ} {E : Type*} [MeasurableSpace E]
    (h : Fin H) (κ : (Fin H → E) → Kernel E E) [∀ z, IsMarkovKernel (κ z)]
    (hκ : Measurable (fun z : Fin H → E ↦ κ z (z h))) (z : Fin H → E) :
    coordUpdateKernel h κ hκ z = (κ z (z h)).map (Function.update z h) := rfl

/-- `coordUpdateKernel` is a Markov kernel whenever each slice kernel `κ z` is Markov. -/
theorem isMarkovKernel_coordUpdateKernel {H : ℕ} {E : Type*} [MeasurableSpace E]
    (h : Fin H) (κ : (Fin H → E) → Kernel E E) [∀ z, IsMarkovKernel (κ z)]
    (hκ : Measurable (fun z : Fin H → E ↦ κ z (z h))) :
    IsMarkovKernel (coordUpdateKernel h κ hκ) :=
  ⟨fun z ↦ ⟨by
    rw [coordUpdateKernel_apply, Measure.map_apply (measurable_pi_iff.mpr fun i ↦ by
      by_cases hi : i = h
      · subst hi; simp only [Function.update_self]; exact measurable_id
      · simp only [Function.update_of_ne hi]; exact measurable_const) MeasurableSet.univ]
    exact measure_univ⟩⟩

/-- Coordinate-`h` update leaves the $H$-fold product measure $\Pi_H = \bigotimes_{i=1}^H \pi_1$
invariant whenever `κ z` depends on `z` only through coordinates $i \neq h$ and leaves $\pi_1$
invariant (Theorem 3). -/
theorem invariant_coordUpdateKernel_pi {H : ℕ} {E : Type*} [MeasurableSpace E]
    {π₁ : Measure E} [IsProbabilityMeasure π₁]
    (h : Fin H) (κ : (Fin H → E) → Kernel E E) [∀ z, IsMarkovKernel (κ z)]
    (hκ : Measurable (fun z : Fin H → E ↦ κ z (z h)))
    (hindep : ∀ z x, κ (Function.update z h x) = κ z)
    (hinv : ∀ z, (κ z).Invariant π₁) :
    (coordUpdateKernel h κ hκ).Invariant (Measure.pi fun _ : Fin H ↦ π₁) := by
  classical
  rcases isEmpty_or_nonempty E with hE | ⟨⟨x₀⟩⟩
  · exfalso; exact one_ne_zero
      ((measure_univ (μ := π₁)).symm.trans (Set.univ_eq_empty_iff.mpr hE ▸ measure_empty))
  let PiH : Measure (Fin H → E) := Measure.pi fun _ : Fin H ↦ π₁
  have : IsProbabilityMeasure PiH := Measure.pi.instIsProbabilityMeasure _
  have : IsMarkovKernel (coordUpdateKernel h κ hκ) := isMarkovKernel_coordUpdateKernel h κ hκ
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.bind_apply (MeasurableSet.univ_pi hs) (coordUpdateKernel h κ hκ).aemeasurable]
  let e : (Fin H → E) ≃ᵐ E × ({i : Fin H // ¬ (i = h)} → E) :=
    { toFun := fun z ↦ (z h, fun i ↦ z i.1)
      invFun := fun q i ↦ if hi : i = h then q.1 else q.2 ⟨i, hi⟩
      left_inv := fun z ↦ by ext i; by_cases hi : i = h <;> simp [hi]
      right_inv := fun ⟨x, y⟩ ↦ Prod.ext (by simp) (funext fun ⟨i, hi⟩ ↦ by simp [hi])
      measurable_toFun := (measurable_pi_apply h).prodMk
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
      measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
        change Measurable fun q : E × ({i : Fin H // ¬ (i = h)} → E) ↦
          if hi : i = h then q.1 else q.2 ⟨i, hi⟩
        split_ifs with hi
        · exact measurable_fst
        · exact (measurable_pi_apply (⟨i, hi⟩ : {i : Fin H // ¬ (i = h)})).comp measurable_snd }
  let μ_rem : Measure ({i : Fin H // ¬ (i = h)} → E) := Measure.pi fun _ ↦ π₁
  let S_rem : Set ({i : Fin H // ¬ (i = h)} → E) := Set.univ.pi (fun i ↦ s i.1)
  have hS_rem : MeasurableSet S_rem := MeasurableSet.univ_pi (fun i ↦ hs i.1)
  have hmem_symm : ∀ (t : Fin H → Set E) (x' : E) (y : {i : Fin H // ¬ (i = h)} → E),
      e.symm (x', y) ∈ Set.univ.pi t ↔
        x' ∈ t h ∧ y ∈ Set.univ.pi (fun i : {i : Fin H // ¬ (i = h)} ↦ t i.1) := fun t x' y ↦ by
    simp only [mem_univ_pi]
    refine ⟨fun hall ↦ ⟨by simpa [e] using hall h, fun ⟨i, hi⟩ ↦ by simpa [e, hi] using hall i⟩,
      fun ⟨hh, hrem⟩ i ↦ ?_⟩
    by_cases hi : i = h
    · subst hi; simpa [e] using hh
    · simpa [e, hi] using hrem ⟨i, hi⟩
  have hprod_split : ∀ t : Fin H → ℝ≥0∞,
      t h * ∏ i : {i : Fin H // ¬ (i = h)}, t i.1 = ∏ i : Fin H, t i := fun t ↦ by
    rw [← Finset.prod_subtype (Finset.univ.filter (fun i : Fin H ↦ ¬ (i = h)))
      (fun _ ↦ by simp) t]
    have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin H))
      (fun i : Fin H ↦ i = h) t
    have hfilt : (Finset.univ.filter (fun i : Fin H ↦ i = h)) = {h} := by ext i; simp
    rwa [hfilt, Finset.prod_singleton] at hsplit
  have he_symm_mp : MeasurePreserving e.symm (π₁.prod μ_rem) PiH := by
    refine ⟨e.symm.measurable, (Measure.pi_eq fun t ht ↦ ?_).symm⟩
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi ht),
      show e.symm ⁻¹' Set.univ.pi t =
        t h ×ˢ Set.univ.pi (fun i : {i : Fin H // ¬ (i = h)} ↦ t i.1) by
          ext ⟨x, y⟩; exact hmem_symm t x y,
      Measure.prod_prod]
    dsimp only [μ_rem]; rw [Measure.pi_pi]; exact hprod_split (fun i ↦ π₁ (t i))
  let f : (Fin H → E) → ℝ≥0∞ := fun z ↦ (coordUpdateKernel h κ hκ z) (Set.univ.pi s)
  have hf_meas : Measurable f :=
    (coordUpdateKernel h κ hκ).measurable_coe (MeasurableSet.univ_pi hs)
  have hmap_f : ∫⁻ z, f z ∂PiH = ∫⁻ q, f (e.symm q) ∂(π₁.prod μ_rem) := by
    rw [← he_symm_mp.lintegral_comp_emb e.symm.measurableEmbedding]
  rw [hmap_f]; change (∫⁻ q, (f ∘ e.symm) q ∂(π₁.prod μ_rem)) = _
  rw [lintegral_prod_symm _ (hf_meas.comp e.symm.measurable).aemeasurable]
  simp only [Function.comp_apply]
  have hupdate_symm : ∀ (x x' : E) (y : {i : Fin H // ¬ (i = h)} → E),
      Function.update (e.symm (x, y)) h x' = e.symm (x', y) := fun x x' y ↦ by
    ext i; by_cases hi : i = h <;> simp [e, hi]
  have hinner : ∀ y : {i : Fin H // ¬ (i = h)} → E,
      (∫⁻ x : E, f (e.symm (x, y)) ∂π₁) =
        S_rem.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * π₁ (s h) := fun y ↦ by
    let z₀ : Fin H → E := e.symm (x₀, y)
    have hpt : ∀ x : E, f (e.symm (x, y)) =
        S_rem.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * κ z₀ x (s h) := fun x ↦ by
      rw [show f (e.symm (x, y)) = ((κ (e.symm (x, y)) (e.symm (x, y) h)).map
        (Function.update (e.symm (x, y)) h)) (Set.univ.pi s) from rfl]
      have hmeas_upd : Measurable (Function.update (e.symm (x, y)) h) :=
        measurable_pi_iff.mpr fun i ↦ by
          by_cases hi : i = h
          · subst hi; simp only [Function.update_self]; exact measurable_id
          · simp only [Function.update_of_ne hi]; exact measurable_const
      rw [Measure.map_apply hmeas_upd (MeasurableSet.univ_pi hs),
        show κ (e.symm (x, y)) = κ z₀ by rw [← hupdate_symm x₀ x y, hindep z₀ x],
        show e.symm (x, y) h = x by simp [e]]
      have hpre : Function.update (e.symm (x, y)) h ⁻¹' Set.univ.pi s =
          if y ∈ S_rem then s h else ∅ := by
        ext x'; simp only [mem_preimage, hupdate_symm, hmem_symm s x' y]
        change x' ∈ s h ∧ y ∈ S_rem ↔ _; split_ifs with hy <;> simp [hy]
      rw [hpre]; split_ifs with hy <;> simp [hy]
    have hm_κ : Measurable (fun x : E ↦ κ z₀ x (s h)) := (κ z₀).measurable_coe (hs h)
    rw [lintegral_congr hpt, lintegral_const_mul _ hm_κ,
      ← Measure.bind_apply (hs h) (κ z₀).aemeasurable, (hinv z₀).def]
  rw [lintegral_congr hinner, lintegral_mul_const _ (measurable_const.indicator hS_rem),
    lintegral_indicator hS_rem, setLIntegral_const, one_mul]
  dsimp only [μ_rem, S_rem]; rw [Measure.pi_pi, mul_comm]; exact hprod_split (fun i ↦ π₁ (s i))

/-- Sequential composition of coordinate-update kernels over a list of chain indices `L`. -/
def sequentialPopKernel {H : ℕ} {E : Type*} [MeasurableSpace E]
    (κs : ∀ _ : Fin H, (Fin H → E) → Kernel E E) [∀ h z, IsMarkovKernel (κs h z)]
    (hκs : ∀ h : Fin H, Measurable (fun z : Fin H → E ↦ κs h z (z h))) :
    List (Fin H) → Kernel (Fin H → E) (Fin H → E)
  | [] => Kernel.id
  | h :: hs => sequentialPopKernel κs hκs hs ∘ₖ coordUpdateKernel h (κs h) (hκs h)

theorem sequentialPopKernel_nil {H : ℕ} {E : Type*} [MeasurableSpace E]
    (κs : ∀ _ : Fin H, (Fin H → E) → Kernel E E) [∀ h z, IsMarkovKernel (κs h z)]
    (hκs : ∀ h : Fin H, Measurable (fun z : Fin H → E ↦ κs h z (z h))) :
    sequentialPopKernel κs hκs [] = Kernel.id := rfl

theorem sequentialPopKernel_cons {H : ℕ} {E : Type*} [MeasurableSpace E]
    (κs : ∀ _ : Fin H, (Fin H → E) → Kernel E E) [∀ h z, IsMarkovKernel (κs h z)]
    (hκs : ∀ h : Fin H, Measurable (fun z : Fin H → E ↦ κs h z (z h)))
    (h : Fin H) (hs : List (Fin H)) :
    sequentialPopKernel κs hκs (h :: hs) =
      sequentialPopKernel κs hκs hs ∘ₖ coordUpdateKernel h (κs h) (hκs h) := rfl

/-- **Theorem 3** (`\label{thm:ideal-population-invariance}`, sequential composition):
for any sequence of single-chain updates (in particular `List.finRange H`), if each chain update
`κs h z` depends only on chains $i \neq h$ and preserves the single-chain augmented target `π₁`,
then the sequential population kernel preserves the $H$-fold product target
$\Pi_H(d\theta_{1:H}, dt_{1:H}) = \prod_{h=1}^H \pi(\theta_h, t_h \mid y, \lambda_1, \lambda_2)$. -/
theorem invariant_sequentialPopKernel_pi {H : ℕ} {E : Type*} [MeasurableSpace E]
    {π₁ : Measure E} [IsProbabilityMeasure π₁]
    (κs : ∀ _ : Fin H, (Fin H → E) → Kernel E E) [∀ h z, IsMarkovKernel (κs h z)]
    (hκs : ∀ h : Fin H, Measurable (fun z : Fin H → E ↦ κs h z (z h)))
    (hindep : ∀ h z x, κs h (Function.update z h x) = κs h z)
    (hinv : ∀ h z, (κs h z).Invariant π₁) :
    ∀ L : List (Fin H),
      (sequentialPopKernel κs hκs L).Invariant (Measure.pi fun _ : Fin H ↦ π₁)
  | [] => by
      dsimp only [sequentialPopKernel, Kernel.Invariant]; ext s hs
      rw [Measure.bind_apply hs Kernel.id.aemeasurable]
      simp_rw [Kernel.id_apply, Measure.dirac_apply' _ hs]
      rw [show s.indicator (1 : (Fin H → E) → ℝ≥0∞) = s.indicator (fun _ ↦ 1) from rfl,
        lintegral_indicator_const hs, one_mul]
  | h :: hs =>
      (invariant_sequentialPopKernel_pi κs hκs hindep hinv hs).comp
        (invariant_coordUpdateKernel_pi h (κs h) (hκs h) (hindep h) (hinv h))

/-! ### 3. Conditional Total-Variation Perturbation Bounds (Proposition 2) -/

private lemma isFiniteMeasure_comp_kernel {E : Type*} [MeasurableSpace E]
    (P : Kernel E E) [IsMarkovKernel P] (μ : Measure E) [IsProbabilityMeasure μ] :
    IsFiniteMeasure (P ∘ₘ μ) :=
  ⟨by rw [Measure.bind_apply MeasurableSet.univ P.aemeasurable]; simp⟩

/-- General total-variation perturbation bound for accept–reject kernels sharing the same
Markov proposal kernel `P`: if `|α₁(θ, θ').toReal - α₂(θ, θ').toReal| ≤ δ` everywhere with
`α₁, α₂ ≤ 1`, then `tvDist (acceptRejectKernel P α₁ θ) (acceptRejectKernel P α₂ θ) ≤ 2 * δ`. -/
theorem tvDist_acceptRejectKernel_le {Θ : Type*} [MeasurableSpace Θ]
    (P : Kernel Θ Θ) [IsMarkovKernel P] {α₁ α₂ : Θ → Θ → ℝ≥0∞}
    (hα₁ : Measurable (Function.uncurry α₁)) (hα₂ : Measurable (Function.uncurry α₂))
    (hle₁ : ∀ θ θ', α₁ θ θ' ≤ 1) (hle₂ : ∀ θ θ', α₂ θ θ' ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hdiff : ∀ θ θ', |(α₁ θ θ').toReal - (α₂ θ θ').toReal| ≤ δ) (θ : Θ) :
    tvDist (acceptRejectKernel P α₁ θ) (acceptRejectKernel P α₂ θ) ≤ 2 * δ := by
  have := isMarkovKernel_acceptRejectKernel P hα₁ hle₁
  have := isMarkovKernel_acceptRejectKernel P hα₂ hle₂
  have hnotmem : ∀ (β₁ β₂ : Θ → Θ → ℝ≥0∞),
      Measurable (Function.uncurry β₁) → Measurable (Function.uncurry β₂) →
      (∀ θ', β₁ θ θ' ≤ 1) → (∀ θ', β₂ θ θ' ≤ 1) →
      (∀ θ', |(β₁ θ θ').toReal - (β₂ θ θ').toReal| ≤ δ) →
      ∀ S : Set Θ, MeasurableSet S → θ ∉ S →
        acceptRejectKernel P β₁ θ S ≤ acceptRejectKernel P β₂ θ S + ENNReal.ofReal δ :=
    fun β₁ β₂ hm₁ hm₂ hb₁ hb₂ hbd S hS hθS ↦ by
      rw [acceptRejectKernel_apply' P hm₁ θ hS, acceptRejectKernel_apply' P hm₂ θ hS]
      simp only [hθS, not_false_eq_true, indicator_of_notMem, zero_mul, add_zero]
      calc ∫⁻ θ' in S, β₁ θ θ' ∂(P θ)
        _ ≤ ∫⁻ θ' in S, (β₂ θ θ' + ENNReal.ofReal δ) ∂(P θ) :=
            setLIntegral_mono (hm₂.of_uncurry_left.add measurable_const) fun θ' _ ↦ by
              rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hb₁ θ')),
                ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hb₂ θ')),
                ← ENNReal.ofReal_add ENNReal.toReal_nonneg hδ]
              exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (hbd θ')).2])
        _ ≤ (∫⁻ θ' in S, β₂ θ θ' ∂(P θ)) + ENNReal.ofReal δ := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const]
            exact add_le_add_right ((mul_le_mul_of_nonneg_left
              (prob_le_one (μ := P θ)) bot_le).trans_eq (mul_one _)) _
  have hetv : etvDist (acceptRejectKernel P α₁ θ) (acceptRejectKernel P α₂ θ) ≤
      2 * ENNReal.ofReal δ := by
    rw [etvDist_le_two_mul_iff (by rw [measure_univ, measure_univ])]
    intro A hA; by_cases hθA : θ ∈ A
    · have hcompl := hnotmem α₂ α₁ hα₂ hα₁ (hle₂ θ) (hle₁ θ)
        (fun θ' ↦ by rw [abs_sub_comm]; exact hdiff θ θ') Aᶜ hA.compl (not_not.mpr hθA)
      have h1 := measure_add_measure_compl (μ := acceptRejectKernel P α₁ θ) hA
      have h2 := measure_add_measure_compl (μ := acceptRejectKernel P α₂ θ) hA
      rw [measure_univ] at h1 h2
      refine (ENNReal.add_le_add_iff_right (measure_ne_top (acceptRejectKernel P α₁ θ) Aᶜ)).mp ?_
      calc acceptRejectKernel P α₁ θ A + acceptRejectKernel P α₁ θ Aᶜ
        _ = acceptRejectKernel P α₂ θ A + acceptRejectKernel P α₂ θ Aᶜ := h1.trans h2.symm
        _ ≤ (acceptRejectKernel P α₂ θ A + ENNReal.ofReal δ) + acceptRejectKernel P α₁ θ Aᶜ :=
            (add_le_add le_rfl hcompl).trans_eq (by ac_rfl)
    · exact hnotmem α₁ α₂ hα₁ hα₂ (hle₁ θ) (hle₂ θ) (hdiff θ) A hA hθA
  rw [tvDist]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
    hetv).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ]; norm_num)

/-- Total-variation bound on expected acceptance probabilities: for any two probability vectors
$\mu_1, \mu_2$ on a finite space $\mathcal{Y}$ (with induced measures $P_1, P_2$) and any
acceptance function $0 \le \alpha(y') \le 1$,
$\left|\sum_{y'} \mu_1(y') \alpha(y') - \sum_{y'} \mu_2(y') \alpha(y')\right| \le
\frac{1}{2}\,\mathrm{tvDist}(P_1, P_2)$. -/
theorem abs_sum_mul_sub_le_half_tvDist {𝒴 : Type*} [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴]
    {μ₁ μ₂ : 𝒴 → ℝ} (hμ₁ : ∀ y', 0 ≤ μ₁ y') (hsum₁ : ∑ y' : 𝒴, μ₁ y' = 1)
    (hμ₂ : ∀ y', 0 ≤ μ₂ y') (hsum₂ : ∑ y' : 𝒴, μ₂ y' = 1)
    {w : 𝒴 → ℝ} (hw₀ : ∀ y', 0 ≤ w y') (hw₁ : ∀ y', w y' ≤ 1) :
    let P₁ : Measure 𝒴 := (PMF.ofFintype (fun y' ↦ ENNReal.ofReal (μ₁ y')) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun y' _ ↦ hμ₁ y'), hsum₁, ENNReal.ofReal_one])).toMeasure
    let P₂ : Measure 𝒴 := (PMF.ofFintype (fun y' ↦ ENNReal.ofReal (μ₂ y')) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun y' _ ↦ hμ₂ y'), hsum₂, ENNReal.ofReal_one])).toMeasure
    |∑ y' : 𝒴, μ₁ y' * w y' - ∑ y' : 𝒴, μ₂ y' * w y'| ≤ (1 / 2 : ℝ) * tvDist P₁ P₂ := by
  intro P₁ P₂
  have hreal : ∀ (μ : 𝒴 → ℝ) (hμ : ∀ y', 0 ≤ μ y') (hsum : ∑ y' : 𝒴, μ y' = 1) (S : Finset 𝒴),
      ((PMF.ofFintype (fun y' ↦ ENNReal.ofReal (μ y')) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun y' _ ↦ hμ y'), hsum,
          ENNReal.ofReal_one])).toMeasure).real (S : Set 𝒴) = ∑ y' ∈ S, μ y' :=
    fun μ hμ hsum S ↦ by
      rw [measureReal_def, PMF.toMeasure_apply_fintype]
      have hsumS : (∑ y' : 𝒴, (S : Set 𝒴).indicator (⇑(PMF.ofFintype
          (fun y' ↦ ENNReal.ofReal (μ y')) (by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun y' _ ↦ hμ y'), hsum,
              ENNReal.ofReal_one]))) y') = ∑ y' ∈ S, ENNReal.ofReal (μ y') := by
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun y' _ hy' ↦
          Set.indicator_of_notMem (by simpa using hy') _)]
        exact Finset.sum_congr rfl fun y' hy' ↦ by simp [Finset.mem_coe.mpr hy']
      rw [hsumS, ← ENNReal.ofReal_sum_of_nonneg (fun y' _ ↦ hμ y'),
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun y' _ ↦ hμ y')]
  have hsub_tv : ∀ (Q₁ Q₂ : Measure 𝒴) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
      (S : Set 𝒴), MeasurableSet S → Q₁.real S - Q₂.real S ≤ (1 / 2 : ℝ) * tvDist Q₁ Q₂ :=
    fun Q₁ Q₂ _ _ S hS ↦ by
      have hetv : 2 * (Q₁ S - Q₂ S) ≤ etvDist Q₁ Q₂ := by
        rw [etvDist_eq_two_mul_iSup_sub (by rw [measure_univ, measure_univ])]
        exact mul_le_mul_of_nonneg_left
          (le_iSup₂ (f := fun (A : Set 𝒴) (_ : MeasurableSet A) ↦ Q₁ A - Q₂ A) S hS) (by norm_num)
      have hto := ENNReal.toReal_mono (etvDist_ne_top Q₁ Q₂) hetv
      rw [tvDist]
      rcases le_or_gt (Q₁ S) (Q₂ S) with hle | hgt
      · have hle' : Q₁.real S ≤ Q₂.real S := ENNReal.toReal_mono (measure_ne_top Q₂ S) hle
        linarith [hle', show 0 ≤ (etvDist Q₁ Q₂).toReal from ENNReal.toReal_nonneg]
      · rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hgt.le (measure_ne_top Q₁ S)] at hto
        simp only [ENNReal.toReal_ofNat] at hto
        linarith [show Q₁.real S = (Q₁ S).toReal from rfl, show Q₂.real S = (Q₂ S).toReal from rfl]
  have h_one_side : ∀ (ν₁ ν₂ : 𝒴 → ℝ) (hν₁ : ∀ y', 0 ≤ ν₁ y') (hν₂ : ∀ y', 0 ≤ ν₂ y')
      (hs₁ : ∑ y' : 𝒴, ν₁ y' = 1) (hs₂ : ∑ y' : 𝒴, ν₂ y' = 1) (Q₁ Q₂ : Measure 𝒴)
      [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂],
      (∀ S : Finset 𝒴, Q₁.real (S : Set 𝒴) = ∑ y' ∈ S, ν₁ y') →
      (∀ S : Finset 𝒴, Q₂.real (S : Set 𝒴) = ∑ y' ∈ S, ν₂ y') →
      ∑ y' : 𝒴, ν₁ y' * w y' - ∑ y' : 𝒴, ν₂ y' * w y' ≤ (1 / 2 : ℝ) * tvDist Q₁ Q₂ :=
    fun ν₁ ν₂ _ _ _ _ Q₁ Q₂ _ _ hr₁ hr₂ ↦ by
      classical
      let Sp : Finset 𝒴 := Finset.univ.filter fun y' ↦ ν₂ y' ≤ ν₁ y'
      rw [← Finset.sum_sub_distrib]
      calc ∑ y' : 𝒴, (ν₁ y' * w y' - ν₂ y' * w y')
        _ = (∑ y' ∈ Sp, (ν₁ y' - ν₂ y') * w y') +
              ∑ y' ∈ Finset.univ.filter (fun y' ↦ ¬ ν₂ y' ≤ ν₁ y'), (ν₁ y' - ν₂ y') * w y' := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y' ↦ ν₂ y' ≤ ν₁ y')]
            refine congrArg₂ (· + ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun y' _ ↦ by ring
        _ ≤ ∑ y' ∈ Sp, (ν₁ y' - ν₂ y') * 1 + 0 := add_le_add
            (Finset.sum_le_sum fun y' hy' ↦
              mul_le_mul_of_nonneg_left (hw₁ y') (sub_nonneg.mpr (Finset.mem_filter.mp hy').2))
            (Finset.sum_nonpos fun y' hy' ↦ mul_nonpos_of_nonpos_of_nonneg
              (sub_nonpos.mpr (not_le.mp (Finset.mem_filter.mp hy').2).le) (hw₀ y'))
        _ = Q₁.real (Sp : Set 𝒴) - Q₂.real (Sp : Set 𝒴) := by
            rw [add_zero]; simp only [mul_one]; rw [Finset.sum_sub_distrib, hr₁ Sp, hr₂ Sp]
        _ ≤ (1 / 2 : ℝ) * tvDist Q₁ Q₂ := hsub_tv Q₁ Q₂ (Sp : Set 𝒴) Sp.measurableSet
  have h1 := h_one_side μ₁ μ₂ hμ₁ hμ₂ hsum₁ hsum₂ P₁ P₂ (hreal μ₁ hμ₁ hsum₁) (hreal μ₂ hμ₂ hsum₂)
  have h2 := h_one_side μ₂ μ₁ hμ₂ hμ₁ hsum₂ hsum₁ P₂ P₁ (hreal μ₂ hμ₂ hsum₂) (hreal μ₁ hμ₁ hsum₁)
  rw [tvDist_comm] at h2; exact abs_le.mpr ⟨by linarith, h1⟩

/-- **Proposition 2** (`\label{prop:auxiliary-perturbation}`, one-step exchange-kernel perturbation
bound): if the $L$-step auxiliary ERGM MCMC law $\mu_L(\theta')$ approximates the exact ERGM
likelihood $\pi(\cdot \mid \theta')$ within $\varepsilon_L \ge 0$ in total variation uniformly in
$\theta'$, then the approximate exchange kernel $P_L$ and ideal exchange kernel $P$ satisfy
$\mathrm{tvDist}(P_L(\theta), P(\theta)) \le \varepsilon_L$ for every $\theta \in \mathbb{R}^p$. -/
theorem tvDist_exchangeMCMCKernel_le {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hq_meas : Measurable (Function.uncurry q))
    (hq_nn : ∀ θ θ', 0 ≤ q θ θ') (hq_int : ∀ θ, Integrable (q θ))
    (hq_one : ∀ θ, ∫ θ', q θ θ' = 1)
    {μ_L : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_L θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_L θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_L θ' y' = 1)
    {ε_L : ℝ} (hε : 0 ≤ ε_L)
    (htv_aux : ∀ θ' : Fin p → ℝ,
      let P_L_aux : Measure 𝒴 := (PMF.ofFintype (fun y' ↦ ENNReal.ofReal (μ_L θ' y')) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun y' _ ↦ hμ_nn θ' y'), hμ_sum θ',
          ENNReal.ofReal_one])).toMeasure
      tvDist P_L_aux (ergmMeasure s θ') ≤ ε_L)
    (θ : Fin p → ℝ) :
    tvDist (exchangeMCMCKernel s y lam1 lam2 q μ_L θ)
      (idealExchangeKernel s y lam1 lam2 q θ) ≤ ε_L := by
  have : IsMarkovKernel (exchangeMCMCProposalKernel q) :=
    isMarkovKernel_exchangeMCMCProposalKernel hq_meas hq_nn hq_int hq_one
  have hα₁_meas : Measurable (Function.uncurry fun θ θ' ↦
      ENNReal.ofReal (auxExpectedAcceptProb s y lam1 lam2 q μ_L θ θ')) :=
    ENNReal.measurable_ofReal.comp (measurable_auxExpectedAcceptProb s y lam1 lam2 hq_meas hμ_meas)
  have hα₂_meas : Measurable (Function.uncurry fun θ θ' ↦
      ENNReal.ofReal (auxExpectedAcceptProb s y lam1 lam2 q (fun u v ↦ ergmProb s u v) θ θ')) :=
    ENNReal.measurable_ofReal.comp (measurable_auxExpectedAcceptProb s y lam1 lam2 hq_meas
      fun y' ↦ (continuous_ergmProb s y').measurable)
  have hle₁ : ∀ θ θ', ENNReal.ofReal (auxExpectedAcceptProb s y lam1 lam2 q μ_L θ θ') ≤ 1 :=
    fun θ θ' ↦ ENNReal.ofReal_le_one.mpr
      (auxExpectedAcceptProb_le_one s y lam1 lam2 q hμ_nn hμ_sum θ θ')
  have hle₂ : ∀ θ θ',
      ENNReal.ofReal (auxExpectedAcceptProb s y lam1 lam2 q (fun u v ↦ ergmProb s u v) θ θ') ≤ 1 :=
    fun θ θ' ↦ ENNReal.ofReal_le_one.mpr (auxExpectedAcceptProb_le_one s y lam1 lam2 q
      (fun u v ↦ (ergmProb_pos s u v).le) (fun u ↦ sum_ergmProb s u) θ θ')
  have hdiff : ∀ θ θ',
      |(ENNReal.ofReal (auxExpectedAcceptProb s y lam1 lam2 q μ_L θ θ')).toReal -
        (ENNReal.ofReal (auxExpectedAcceptProb s y lam1 lam2 q
          (fun u v ↦ ergmProb s u v) θ θ')).toReal| ≤ ε_L / 2 := fun θ θ' ↦ by
    rw [ENNReal.toReal_ofReal (auxExpectedAcceptProb_nonneg s y hlam1 hlam2 hq_nn hμ_nn θ θ'),
      ENNReal.toReal_ofReal (auxExpectedAcceptProb_nonneg s y hlam1 hlam2 hq_nn
        (fun u v ↦ (ergmProb_pos s u v).le) θ θ')]
    have hbound := abs_sum_mul_sub_le_half_tvDist (hμ_nn θ') (hμ_sum θ')
      (fun y' ↦ (ergmProb_pos s θ' y').le) (sum_ergmProb s θ')
      (fun y' ↦ exchangeAcceptProb_nonneg s y y' (elasticNetPrior_pos hlam1 hlam2 θ).le
        (elasticNetPrior_pos hlam1 hlam2 θ').le (hq_nn θ θ') (hq_nn θ' θ))
      (fun y' ↦ exchangeAcceptProb_le_one s y y' _ q θ θ')
    have hergm_eq : (PMF.ofFintype (fun y' ↦ ENNReal.ofReal (ergmProb s θ' y')) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun y' _ ↦ (ergmProb_pos s θ' y').le),
          sum_ergmProb s θ', ENNReal.ofReal_one])).toMeasure = ergmMeasure s θ' := rfl
    rw [hergm_eq] at hbound; exact hbound.trans (by linarith [htv_aux θ'])
  rw [idealExchangeKernel_def, exchangeMCMCKernel_def, exchangeMCMCKernel_def]
  exact (tvDist_acceptRejectKernel_le (exchangeMCMCProposalKernel q) hα₁_meas hα₂_meas
    hle₁ hle₂ (by positivity) hdiff θ).trans_eq (by ring)

/-- Total-variation contraction under measurable pushforward of probability measures. -/
theorem tvDist_map_le {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : E → F} (hf : Measurable f) :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  have : IsProbabilityMeasure (μ.map f) := ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure (ν.map f) := ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩
  have hetv : etvDist (μ.map f) (ν.map f) ≤ 2 * ENNReal.ofReal (tvDist μ ν / 2) := by
    rw [etvDist_le_two_mul_iff (by rw [measure_univ, measure_univ])]
    intro A hA; rw [Measure.map_apply hf hA, Measure.map_apply hf hA]
    have hetv0 : etvDist μ ν ≤ 2 * ENNReal.ofReal (tvDist μ ν / 2) := by
      rw [← ENNReal.ofReal_toReal (etvDist_ne_top μ ν),
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      have htv0 : tvDist μ ν = (etvDist μ ν).toReal := rfl
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (etvDist_le_two_mul_iff (by rw [measure_univ, measure_univ])).mp hetv0 (f ⁻¹' A) (hf hA)
  rw [tvDist]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
    hetv).trans_eq (by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg tvDist_nonneg (by norm_num))]
      norm_num; ring)

/-- Kernel-perturbation bound under composition with a fixed probability measure `μ`. -/
theorem tvDist_kernel_comp_measure_le {E : Type*} [MeasurableSpace E]
    (P_L P : Kernel E E) [IsMarkovKernel P_L] [IsMarkovKernel P]
    (μ : Measure E) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 ≤ ε) (hpert : ∀ z : E, tvDist (P_L z) (P z) ≤ ε) :
    tvDist (P_L ∘ₘ μ) (P ∘ₘ μ) ≤ ε := by
  have huniv : (P_L ∘ₘ μ) univ = (P ∘ₘ μ) univ := by
    simp [Measure.bind_apply MeasurableSet.univ P_L.aemeasurable,
      Measure.bind_apply MeasurableSet.univ P.aemeasurable]
  have hetv : etvDist (P_L ∘ₘ μ) (P ∘ₘ μ) ≤ 2 * ENNReal.ofReal (ε / 2) := by
    rw [@etvDist_le_two_mul_iff E _ (P_L ∘ₘ μ) (P ∘ₘ μ) (isFiniteMeasure_comp_kernel P_L μ) huniv]
    intro A hA; rw [Measure.bind_apply hA P_L.aemeasurable, Measure.bind_apply hA P.aemeasurable]
    calc ∫⁻ z, P_L z A ∂μ
      _ ≤ ∫⁻ z, (P z A + ENNReal.ofReal (ε / 2)) ∂μ := lintegral_mono fun z ↦ by
          have hetv_z : etvDist (P_L z) (P z) ≤ 2 * ENNReal.ofReal (ε / 2) := by
            rw [← ENNReal.ofReal_toReal (etvDist_ne_top (P_L z) (P z)),
              ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
            have hz := hpert z; rw [tvDist] at hz
            exact ENNReal.ofReal_le_ofReal (by linarith)
          exact (etvDist_le_two_mul_iff (by rw [measure_univ, measure_univ])).mp hetv_z A hA
      _ = (∫⁻ z, P z A ∂μ) + ENNReal.ofReal (ε / 2) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  rw [tvDist]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
    hetv).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; norm_num; ring)

/-- Joint kernel-and-measure total-variation perturbation bound under `∘ₘ`:
`tvDist (K₁ ∘ₘ μ₁) (K₂ ∘ₘ μ₂) ≤ δ + tvDist μ₁ μ₂`. -/
theorem tvDist_comp_measure_le {E : Type*} [MeasurableSpace E]
    (K₁ K₂ : Kernel E E) [IsMarkovKernel K₁] [IsMarkovKernel K₂]
    (μ₁ μ₂ : Measure E) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {δ : ℝ} (hδ : 0 ≤ δ) (hpert : ∀ z : E, tvDist (K₁ z) (K₂ z) ≤ δ) :
    tvDist (K₁ ∘ₘ μ₁) (K₂ ∘ₘ μ₂) ≤ δ + tvDist μ₁ μ₂ := by
  have : IsFiniteMeasure (K₁ ∘ₘ μ₁) := isFiniteMeasure_comp_kernel K₁ μ₁
  have : IsFiniteMeasure (K₂ ∘ₘ μ₁) := isFiniteMeasure_comp_kernel K₂ μ₁
  have : IsFiniteMeasure (K₂ ∘ₘ μ₂) := isFiniteMeasure_comp_kernel K₂ μ₂
  exact (tvDist_triangle (K₁ ∘ₘ μ₁) (K₂ ∘ₘ μ₁) (K₂ ∘ₘ μ₂)).trans
    (add_le_add (tvDist_kernel_comp_measure_le K₁ K₂ μ₁ hδ hpert)
      (ProbabilityTheory.tvDist_comp_le K₂ (by simp)))

/-- `sequentialPopKernel` is a Markov kernel whenever every coordinate slice kernel is Markov. -/
theorem isMarkovKernel_sequentialPopKernel {H : ℕ} {E : Type*} [MeasurableSpace E]
    (κs : ∀ _ : Fin H, (Fin H → E) → Kernel E E) [∀ h z, IsMarkovKernel (κs h z)]
    (hκs : ∀ h : Fin H, Measurable (fun z : Fin H → E ↦ κs h z (z h))) :
    ∀ L : List (Fin H), IsMarkovKernel (sequentialPopKernel κs hκs L)
  | [] => by rw [sequentialPopKernel_nil]; infer_instance
  | h :: hs => by
      have := isMarkovKernel_coordUpdateKernel h (κs h) (hκs h)
      have := isMarkovKernel_sequentialPopKernel κs hκs hs
      rw [sequentialPopKernel_cons]; infer_instance

/-- Single-coordinate perturbation bound for `coordUpdateKernel`: if each slice kernel satisfies
$\mathrm{tvDist}(\kappa_1(z)(z_h), \kappa_2(z)(z_h)) \le \delta$, then
$\mathrm{tvDist}(\mathrm{coordUpdateKernel}\;h\;\kappa_1\;z,
\mathrm{coordUpdateKernel}\;h\;\kappa_2\;z) \le \delta$. -/
theorem tvDist_coordUpdateKernel_le {H : ℕ} {E : Type*} [MeasurableSpace E]
    (h : Fin H) (κ₁ κ₂ : (Fin H → E) → Kernel E E)
    [∀ z, IsMarkovKernel (κ₁ z)] [∀ z, IsMarkovKernel (κ₂ z)]
    (hκ₁ : Measurable (fun z : Fin H → E ↦ κ₁ z (z h)))
    (hκ₂ : Measurable (fun z : Fin H → E ↦ κ₂ z (z h)))
    {δ : ℝ} (hpert : ∀ z : Fin H → E, tvDist (κ₁ z (z h)) (κ₂ z (z h)) ≤ δ)
    (z : Fin H → E) :
    tvDist (coordUpdateKernel h κ₁ hκ₁ z) (coordUpdateKernel h κ₂ hκ₂ z) ≤ δ := by
  have hupd_meas : Measurable (Function.update z h) := measurable_pi_iff.mpr fun i ↦ by
    by_cases hi : i = h
    · subst hi; simp only [Function.update_self]; exact measurable_id
    · simp only [Function.update_of_ne hi]; exact measurable_const
  exact (tvDist_map_le (κ₁ z (z h)) (κ₂ z (z h)) hupd_meas).trans (hpert z)

/-- **Proposition 2** (`\label{prop:auxiliary-perturbation}`, sequential $H$-chain perturbation
bound): if each coordinate update satisfies
$\mathrm{tvDist}(\kappa_1(h, z)(z_h), \kappa_2(h, z)(z_h)) \le \delta$ with $\delta \ge 0$, then
updating along a list `L : List (Fin H)` accumulates at most `L.length * δ` in total variation
(in particular `H * δ` for a full sweep `L = List.finRange H`). -/
theorem tvDist_sequentialPopKernel_le {H : ℕ} {E : Type*} [MeasurableSpace E]
    (κ₁ κ₂ : ∀ _ : Fin H, (Fin H → E) → Kernel E E)
    [∀ h z, IsMarkovKernel (κ₁ h z)] [∀ h z, IsMarkovKernel (κ₂ h z)]
    (hκ₁ : ∀ h : Fin H, Measurable (fun z : Fin H → E ↦ κ₁ h z (z h)))
    (hκ₂ : ∀ h : Fin H, Measurable (fun z : Fin H → E ↦ κ₂ h z (z h)))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hpert : ∀ (h : Fin H) (z : Fin H → E), tvDist (κ₁ h z (z h)) (κ₂ h z (z h)) ≤ δ) :
    ∀ (L : List (Fin H)) (z : Fin H → E),
      tvDist (sequentialPopKernel κ₁ hκ₁ L z) (sequentialPopKernel κ₂ hκ₂ L z) ≤
        (L.length : ℝ) * δ
  | [], z => by simp [sequentialPopKernel_nil, tvDist]
  | h :: hs, z => by
      have := isMarkovKernel_coordUpdateKernel h (κ₁ h) (hκ₁ h)
      have := isMarkovKernel_coordUpdateKernel h (κ₂ h) (hκ₂ h)
      have := isMarkovKernel_sequentialPopKernel κ₁ hκ₁ hs
      have := isMarkovKernel_sequentialPopKernel κ₂ hκ₂ hs
      have hstep := tvDist_comp_measure_le
        (sequentialPopKernel κ₁ hκ₁ hs) (sequentialPopKernel κ₂ hκ₂ hs)
        (coordUpdateKernel h (κ₁ h) (hκ₁ h) z) (coordUpdateKernel h (κ₂ h) (hκ₂ h) z)
        (mul_nonneg (Nat.cast_nonneg _) hδ)
        (tvDist_sequentialPopKernel_le κ₁ κ₂ hκ₁ hκ₂ hδ hpert hs)
      have hcoord := tvDist_coordUpdateKernel_le h (κ₁ h) (κ₂ h) (hκ₁ h) (hκ₂ h) (hpert h) z
      simp only [sequentialPopKernel_cons, Kernel.comp_apply, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      linarith

/-- **Proposition 2** (`\label{prop:auxiliary-perturbation}`, stationary-law perturbation bound):
let $P$ and $P_L$ be Markov kernels with invariant probability measures $\Pi_H$ and $\Pi_L$,
respectively. If $\sup_z \mathrm{tvDist}(P_L(z), P(z)) \le \varepsilon$ and the Dobrushin
contraction coefficient satisfies `ProbabilityTheory.dobrushinCoeff P < 1`, then
$\mathrm{tvDist}(\Pi_L, \Pi_H) \le \frac{\varepsilon}{1 - \tau(P)}$. -/
theorem tvDist_invariant_le_of_kernel_perturbation {E : Type*} [MeasurableSpace E]
    {P P_L : Kernel E E} [IsMarkovKernel P] [IsMarkovKernel P_L]
    {PiH PiL : Measure E} [IsProbabilityMeasure PiH] [IsProbabilityMeasure PiL]
    (hinv_H : P.Invariant PiH) (hinv_L : P_L.Invariant PiL)
    {ε : ℝ} (hε : 0 ≤ ε) (hpert : ∀ z : E, tvDist (P_L z) (P z) ≤ ε)
    (hτ : ProbabilityTheory.dobrushinCoeff P < 1) :
    tvDist PiL PiH ≤ ε / (1 - ProbabilityTheory.dobrushinCoeff P) := by
  have hstep1 := tvDist_kernel_comp_measure_le P_L P PiL hε hpert
  have htri : tvDist PiL PiH ≤ ε + ProbabilityTheory.dobrushinCoeff P * tvDist PiL PiH := by
    conv_lhs => rw [← hinv_L.def, ← hinv_H.def]
    exact (tvDist_triangle (P_L ∘ₘ PiL) (P ∘ₘ PiL) (P ∘ₘ PiH)).trans (add_le_add hstep1
      (ProbabilityTheory.tvDist_comp_le_mul_dobrushinCoeff P (by rw [measure_univ, measure_univ])))
  rw [le_div_iff₀ (sub_pos.mpr hτ)]; linarith

end Papers.arxiv_2608_25280

end
