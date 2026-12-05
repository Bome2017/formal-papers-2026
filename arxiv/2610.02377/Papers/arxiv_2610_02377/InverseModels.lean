module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Blechschmidt, Oliver G. Ernst, Moritz
   Poguntke, Björn Sprungk, "Flow Matching for Fast Posterior Sampling in Bayesian Inverse
   Problems", arXiv:2610.02377, https://arxiv.org/abs/2610.02377. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import PaperLib.Probability.MonteCarlo.PreconditionedCrankNicolson
public import PaperLib.Statistics.Bayesian.HilbertInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2610_02377.FlowMatching
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.ConditionalExpectation

/-!
# Bayesian Inverse Problem Models, pCN Invariance, and Exact Gaussian Velocity Head

This module formalizes the covariance-weighted Bayesian inverse problem formulation, preconditioned
Crank–Nicolson (pCN) acceptance and invariance, explicit one-dimensional diffusion boundary value
problems, and the exact Gaussian velocity head from Blechschmidt, Ernst, Poguntke, and Sprungk
(`arXiv:2610.02377`), verified under standard Lean axioms.

## Main declarations

* `covMisfitPotential`, `covMisfitPotential_isotropic`,
  `isProbabilityMeasure_gibbsPosterior_covMisfitPotential`,
  `rnDeriv_gibbsPosterior_covMisfitPotential`, `gibbsPosterior_covMisfitPotential_withDensity`,
  `rnDeriv_gibbsPosterior_covMisfitPotential_volume`: covariance-weighted quadratic misfit
  potential and Gibbs posterior Radon–Nikodym / density representations.
* `gibbsAcceptProb_covMisfitPotential_toReal`, `isMarkovKernel_pcnKernel_zero_covMisfitPotential`,
  `isReversible_pcnKernel_zero_covMisfitPotential`,
  `invariant_pcnKernel_zero_covMisfitPotential`: pCN acceptance probability reduction,
  reversibility, and posterior invariance for centered Gaussian priors.
* `toyDiffusionSol`, `toyDiffusionSol_ode`, `eq_toyDiffusionSol_of_ode`: closed-form solution and
  uniqueness for the two-parameter 1D diffusion BVP.
* `distributedDiffusionSol`, `sigma_mul_deriv_distributedDiffusionSol`,
  `deriv_sigma_mul_deriv_distributedDiffusionSol`, `distributedDiffusionSol_exp_bvp`:
  closed-form integral solution and constant-flux verification for the distributed-conductivity
  1D diffusion BVP.
* `gaussHeadDenom`, `gaussHeadOmega`, `gaussHeadVelocity`, `gaussHeadFlow`,
  `hasDerivAt_gaussHeadFlow`, `map_gaussHeadFlow_gaussianReal`,
  `map_gaussHeadFlow_one_gaussianReal`, `gaussHeadVelocity_eq_condExp`: exact affine Gaussian
  velocity head, ODE flow pushforward, and conditional-expectation characterization.

## Source correspondence

* `paper.tex` (`arXiv:2610.02377`):
  * `\label{eq:rn_posterior}`, `\label{eq:posterior}` (lines 285–300): `covMisfitPotential`,
    `rnDeriv_gibbsPosterior_covMisfitPotential`, `gibbsPosterior_covMisfitPotential_withDensity`,
    `rnDeriv_gibbsPosterior_covMisfitPotential_volume`.
  * `\label{subsec:mcmc_variants}` (lines 388–397): `gibbsAcceptProb_covMisfitPotential_toReal`,
    `isReversible_pcnKernel_zero_covMisfitPotential`,
    `invariant_pcnKernel_zero_covMisfitPotential`.
  * `\label{eq:toy_pde}` (lines 822–828): `toyDiffusionSol`, `toyDiffusionSol_ode`,
    `eq_toyDiffusionSol_of_ode`.
  * `\label{eq:bvp}` (lines 929–950): `distributedDiffusionSol`, `distributedDiffusionSol_exp_bvp`.
  * `\label{eq:gauss_head}` (lines 1046–1055): `gaussHeadOmega`, `gaussHeadVelocity`,
    `gaussHeadFlow`, `hasDerivAt_gaussHeadFlow`, `map_gaussHeadFlow_one_gaussianReal`,
    `gaussHeadVelocity_eq_condExp`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology Complex

namespace Papers.arxiv_2610_02377

/-! ### Section 1: Covariance-Weighted Bayesian Misfit Potential and Posterior -/

section BayesianInverse

variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- General covariance-weighted Bayesian quadratic misfit potential
`Φ(x) = (1 / 2) * ‖Γ^{-1/2} (y - F(x))‖²`. -/
noncomputable def covMisfitPotential (invSqrtCov : F →L[ℝ] F) (fwd : E → F) (y : F) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ‖invSqrtCov (y - fwd x)‖ ^ 2

/-- Definitional expansion of `covMisfitPotential`. -/
theorem covMisfitPotential_def (invSqrtCov : F →L[ℝ] F) (fwd : E → F) (y : F) :
    covMisfitPotential invSqrtCov fwd y = fun x ↦ (1 / 2 : ℝ) * ‖invSqrtCov (y - fwd x)‖ ^ 2 := by
  rfl

/-- Evaluation formula for `covMisfitPotential`. -/
@[simp]
theorem covMisfitPotential_apply (invSqrtCov : F →L[ℝ] F) (fwd : E → F) (y : F) (x : E) :
    covMisfitPotential invSqrtCov fwd y x = (1 / 2 : ℝ) * ‖invSqrtCov (y - fwd x)‖ ^ 2 := by
  rfl

/-- The covariance-weighted misfit potential is everywhere nonnegative. -/
theorem covMisfitPotential_nonneg (invSqrtCov : F →L[ℝ] F) (fwd : E → F) (y : F) (x : E) :
    0 ≤ covMisfitPotential invSqrtCov fwd y x := by
  rw [covMisfitPotential_apply]
  positivity

/-- For isotropic noise `Γ^{-1/2} = σ⁻¹ I`, `covMisfitPotential` reduces to the canonical
isotropic potential `gaussianMisfitPotential`. -/
theorem covMisfitPotential_isotropic (σ : ℝ) (fwd : E → F) (y : F) (x : E) :
    covMisfitPotential (σ⁻¹ • ContinuousLinearMap.id ℝ F) fwd y x =
      gaussianMisfitPotential σ fwd y x := by
  rw [covMisfitPotential_apply, gaussianMisfitPotential_apply, smul_apply,
    ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
  ring

/-- Continuity of `covMisfitPotential` for a continuous forward operator. -/
theorem continuous_covMisfitPotential [TopologicalSpace E] (invSqrtCov : F →L[ℝ] F)
    {fwd : E → F} (hfwd : Continuous fwd) (y : F) :
    Continuous (covMisfitPotential invSqrtCov fwd y) := by
  rw [covMisfitPotential_def]
  fun_prop

/-- Measurability of `covMisfitPotential` for a measurable forward operator. -/
theorem measurable_covMisfitPotential [MeasurableSpace E] [MeasurableSpace F] [BorelSpace F]
    (invSqrtCov : F →L[ℝ] F) {fwd : E → F} (hfwd : Measurable fwd) (y : F) :
    Measurable (covMisfitPotential invSqrtCov fwd y) := by
  rw [covMisfitPotential_def]
  have hsub : Measurable (fun x ↦ y - fwd x) :=
    (continuous_const.sub continuous_id).measurable.comp hfwd
  exact (((invSqrtCov.continuous.measurable.comp hsub).norm).pow_const 2).const_mul (1 / 2 : ℝ)

section Posterior

variable [MeasurableSpace E] [MeasurableSpace F] [BorelSpace F]

/-- The unnormalized Gaussian likelihood `x ↦ exp(-covMisfitPotential ... x)` is integrable
with respect to any finite prior measure `πX` whenever `fwd` is measurable. -/
theorem integrable_exp_neg_covMisfitPotential {πX : Measure E} [IsFiniteMeasure πX]
    (invSqrtCov : F →L[ℝ] F) {fwd : E → F} (hfwd : Measurable fwd) (y : F) :
    Integrable (fun x ↦ Real.exp (-covMisfitPotential invSqrtCov fwd y x)) πX := by
  have hmeas : Measurable (fun x ↦ Real.exp (-covMisfitPotential invSqrtCov fwd y x)) :=
    Real.continuous_exp.measurable.comp (measurable_covMisfitPotential invSqrtCov hfwd y).neg
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (covMisfitPotential_nonneg invSqrtCov fwd y x))

/-- The normalizing constant `Z(y) = ∫ exp(-Φ(x)) dπX` is strictly positive for any nonzero
finite prior measure `πX` and measurable forward operator `fwd`. -/
theorem gibbsPartition_covMisfitPotential_pos {πX : Measure E} [IsFiniteMeasure πX] [NeZero πX]
    (invSqrtCov : F →L[ℝ] F) {fwd : E → F} (hfwd : Measurable fwd) (y : F) :
    0 < gibbsPartition πX (covMisfitPotential invSqrtCov fwd y) :=
  gibbsPartition_pos (integrable_exp_neg_covMisfitPotential invSqrtCov hfwd y)

/-- The normalizing constant `Z(y)` is at most `1` for any probability prior `πX`. -/
theorem gibbsPartition_covMisfitPotential_le_one {πX : Measure E} [IsProbabilityMeasure πX]
    (invSqrtCov : F →L[ℝ] F) {fwd : E → F} (hfwd : Measurable fwd) (y : F) :
    gibbsPartition πX (covMisfitPotential invSqrtCov fwd y) ≤ 1 := by
  rw [gibbsPartition_eq_integral]
  calc
    ∫ x, Real.exp (-covMisfitPotential invSqrtCov fwd y x) ∂πX
        ≤ ∫ _x, (1 : ℝ) ∂πX := by
      refine integral_mono (integrable_exp_neg_covMisfitPotential invSqrtCov hfwd y)
        (integrable_const (1 : ℝ)) fun x ↦ ?_
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (covMisfitPotential_nonneg invSqrtCov fwd y x))
    _ = 1 := by simp

/-- The covariance-weighted Bayes posterior is a probability measure. -/
theorem isProbabilityMeasure_gibbsPosterior_covMisfitPotential {πX : Measure E}
    [IsFiniteMeasure πX] [NeZero πX] (invSqrtCov : F →L[ℝ] F)
    {fwd : E → F} (hfwd : Measurable fwd) (y : F) :
    IsProbabilityMeasure (gibbsPosterior πX (covMisfitPotential invSqrtCov fwd y)) :=
  isProbabilityMeasure_gibbsPosterior (integrable_exp_neg_covMisfitPotential invSqrtCov hfwd y)

/-- The covariance-weighted Gibbs posterior agrees with `normalizedDensityMeasure` applied to the
unnormalized Gaussian likelihood. -/
theorem gibbsPosterior_covMisfitPotential_eq_normalizedDensityMeasure {πX : Measure E}
    [IsFiniteMeasure πX] [NeZero πX] (invSqrtCov : F →L[ℝ] F)
    {fwd : E → F} (hfwd : Measurable fwd) (y : F) :
    gibbsPosterior πX (covMisfitPotential invSqrtCov fwd y) =
      normalizedDensityMeasure πX
        (fun x ↦ ENNReal.ofReal (Real.exp (-covMisfitPotential invSqrtCov fwd y x))) := by
  set Φ := covMisfitPotential invSqrtCov fwd y
  have hΦ : Measurable Φ := measurable_covMisfitPotential invSqrtCov hfwd y
  have hint := integrable_exp_neg_covMisfitPotential (πX := πX) invSqrtCov hfwd y
  have hZpos : 0 < gibbsPartition πX Φ := gibbsPartition_pos hint
  rw [gibbsPosterior_eq_smul_withDensity πX hΦ, normalizedDensityMeasure_def]
  congr 1
  have hlint :
      ∫⁻ x, ENNReal.ofReal (Real.exp (-Φ x)) ∂πX = ENNReal.ofReal (gibbsPartition πX Φ) := by
    rw [gibbsPartition_eq_integral, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x ↦ (Real.exp_pos _).le)]
  rw [hlint, ENNReal.ofReal_inv_of_pos hZpos]

/-- **Radon–Nikodym density of the Gibbs posterior (`dπ^y / dπX`).** For a finite prior `πX` and
measurable forward operator `fwd`, the Radon–Nikodym derivative of
`gibbsPosterior πX (covMisfitPotential invSqrtCov fwd y)` with respect to `πX` equals
`(Z(y))⁻¹ * exp(-(1/2) ‖Γ^{-1/2}(y - F(x))‖²)` almost everywhere under `πX`. -/
theorem rnDeriv_gibbsPosterior_covMisfitPotential {πX : Measure E} [IsFiniteMeasure πX]
    (invSqrtCov : F →L[ℝ] F) {fwd : E → F} (hfwd : Measurable fwd) (y : F) :
    (gibbsPosterior πX (covMisfitPotential invSqrtCov fwd y)).rnDeriv πX =ᵐ[πX]
      fun x ↦ ENNReal.ofReal
        ((gibbsPartition πX (covMisfitPotential invSqrtCov fwd y))⁻¹ *
          Real.exp (-covMisfitPotential invSqrtCov fwd y x)) := by
  set Φ := covMisfitPotential invSqrtCov fwd y
  have hΦ : Measurable Φ := measurable_covMisfitPotential invSqrtCov hfwd y
  have hdens : Measurable (fun x ↦ ENNReal.ofReal (gibbsDensity πX Φ x)) :=
    ENNReal.measurable_ofReal.comp (measurable_gibbsDensity πX hΦ)
  have hpost : gibbsPosterior πX Φ =
      πX.withDensity (fun x ↦ ENNReal.ofReal (gibbsDensity πX Φ x)) := by
    rw [gibbsPosterior_def, weightedGibbsPosterior_def, ← gibbsDensity_def]
  rw [hpost]
  filter_upwards [Measure.rnDeriv_withDensity πX hdens] with x hx
  rw [hx, gibbsDensity_apply]

/-- **Posterior density for an absolutely continuous prior.** When the prior admits density
`ρX : E → ℝ` (`ρX ≥ 0`) with respect to a reference measure `μ`, the Bayes posterior has density
`(Z(y))⁻¹ * exp(-covMisfitPotential ... x) * ρX x` with respect to `μ`. -/
theorem gibbsPosterior_covMisfitPotential_withDensity (μ : Measure E) {ρX : E → ℝ}
    (hρ_meas : Measurable ρX) (hρ_nn : ∀ x, 0 ≤ ρX x)
    (invSqrtCov : F →L[ℝ] F) {fwd : E → F} (hfwd : Measurable fwd) (y : F) :
    gibbsPosterior (μ.withDensity (ENNReal.ofReal ∘ ρX)) (covMisfitPotential invSqrtCov fwd y) =
      μ.withDensity (fun x ↦ ENNReal.ofReal
        ((gibbsPartition (μ.withDensity (ENNReal.ofReal ∘ ρX))
            (covMisfitPotential invSqrtCov fwd y))⁻¹ *
          Real.exp (-covMisfitPotential invSqrtCov fwd y x) * ρX x)) := by
  set πX := μ.withDensity (ENNReal.ofReal ∘ ρX)
  set Φ := covMisfitPotential invSqrtCov fwd y
  have hΦ : Measurable Φ := measurable_covMisfitPotential invSqrtCov hfwd y
  have hpost : gibbsPosterior πX Φ =
      πX.withDensity (fun x ↦ ENNReal.ofReal (gibbsDensity πX Φ x)) := by
    rw [gibbsPosterior_def, weightedGibbsPosterior_def, ← gibbsDensity_def]
  have hf : Measurable (ENNReal.ofReal ∘ ρX) := ENNReal.measurable_ofReal.comp hρ_meas
  have hg : Measurable (fun x ↦ ENNReal.ofReal (gibbsDensity πX Φ x)) :=
    ENNReal.measurable_ofReal.comp (measurable_gibbsDensity πX hΦ)
  rw [hpost, ← withDensity_mul μ hf hg]
  congr 1
  ext x
  rw [Pi.mul_apply, Function.comp_apply, gibbsDensity_apply,
    ← ENNReal.ofReal_mul (hρ_nn x), mul_comm (ρX x)]

end Posterior

/-- **Lebesgue posterior density.** When the prior `πX = volume.withDensity (ENNReal.ofReal ∘ ρX)`
admits a nonnegative measurable Lebesgue density `ρX`, the Radon–Nikodym derivative of the Bayes
posterior with respect to `volume` is `(Z(y))⁻¹ * exp(-½ ‖Γ^{-1/2}(y - F(x))‖²) * ρX x`
almost everywhere. -/
theorem rnDeriv_gibbsPosterior_covMisfitPotential_volume [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] [MeasurableSpace F] [BorelSpace F] {ρX : E → ℝ}
    (hρ_meas : Measurable ρX) (hρ_nn : ∀ x, 0 ≤ ρX x)
    (invSqrtCov : F →L[ℝ] F) {fwd : E → F} (hfwd : Measurable fwd) (y : F) :
    (gibbsPosterior (volume.withDensity (ENNReal.ofReal ∘ ρX))
        (covMisfitPotential invSqrtCov fwd y)).rnDeriv volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal
        ((gibbsPartition (volume.withDensity (ENNReal.ofReal ∘ ρX))
            (covMisfitPotential invSqrtCov fwd y))⁻¹ *
          Real.exp (-covMisfitPotential invSqrtCov fwd y x) * ρX x) := by
  rw [gibbsPosterior_covMisfitPotential_withDensity volume hρ_meas hρ_nn invSqrtCov hfwd y]
  have hΦ : Measurable (covMisfitPotential invSqrtCov fwd y) :=
    measurable_covMisfitPotential invSqrtCov hfwd y
  have hmeas : Measurable (fun x ↦ ENNReal.ofReal
      ((gibbsPartition (volume.withDensity (ENNReal.ofReal ∘ ρX))
          (covMisfitPotential invSqrtCov fwd y))⁻¹ *
        Real.exp (-covMisfitPotential invSqrtCov fwd y x) * ρX x)) :=
    ENNReal.measurable_ofReal.comp
      (((Real.continuous_exp.measurable.comp hΦ.neg).const_mul _).mul hρ_meas)
  exact Measure.rnDeriv_withDensity volume hmeas

end BayesianInverse

/-! ### Section 2: Preconditioned Crank–Nicolson (pCN) Acceptance and Invariance -/

section PCN

variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Likelihood-ratio acceptance probability of pCN.** For the covariance-weighted misfit
potential `Φ(x) = (1 / 2) * ‖Γ^{-1/2}(y - F(x))‖²`, the pCN acceptance probability reduces to
`min 1 (exp ((1 / 2) ‖Γ^{-1/2}(y - F(x))‖² - (1 / 2) ‖Γ^{-1/2}(y - F(x'))‖²))`. -/
theorem gibbsAcceptProb_covMisfitPotential_toReal (invSqrtCov : F →L[ℝ] F) (fwd : E → F)
    (y : F) (x x' : E) :
    (gibbsAcceptProb (covMisfitPotential invSqrtCov fwd y) x x').toReal =
      min 1 (Real.exp ((1 / 2 : ℝ) * ‖invSqrtCov (y - fwd x)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖invSqrtCov (y - fwd x')‖ ^ 2)) := by
  rw [gibbsAcceptProb_apply, covMisfitPotential_apply, covMisfitPotential_apply,
    ENNReal.toReal_ofReal (le_min zero_le_one (Real.exp_pos _).le)]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [MeasurableSpace F] [BorelSpace F]

/-- The centered pCN transition kernel for the covariance-weighted Bayesian inverse problem is a
Markov kernel. -/
theorem isMarkovKernel_pcnKernel_zero_covMisfitPotential {πX : Measure E} [IsGaussian πX]
    (β : ℝ) (invSqrtCov : F →L[ℝ] F) {fwd : E → F} (hfwd : Measurable fwd) (y : F) :
    IsMarkovKernel (pcnKernel πX β 0 (covMisfitPotential invSqrtCov fwd y)) :=
  isMarkovKernel_pcnKernel πX β 0 (measurable_covMisfitPotential invSqrtCov hfwd y)

variable [CompleteSpace E]

/-- **pCN reversibility for the covariance-weighted Bayes posterior.** For a centered Gaussian
prior `πX` on a separable real Banach space `E` and any step size `β` with `|β| ≤ 1`, the pCN
kernel is reversible with respect to `gibbsPosterior πX (covMisfitPotential invSqrtCov fwd y)`. -/
theorem isReversible_pcnKernel_zero_covMisfitPotential {πX : Measure E} [IsGaussian πX]
    (hmean : ∫ x, x ∂πX = 0) {β : ℝ} (hβ : |β| ≤ 1)
    (invSqrtCov : F →L[ℝ] F) {fwd : E → F} (hfwd : Measurable fwd) (y : F) :
    (pcnKernel πX β 0 (covMisfitPotential invSqrtCov fwd y)).IsReversible
      (gibbsPosterior πX (covMisfitPotential invSqrtCov fwd y)) :=
  isReversible_pcnKernel_zero_gibbsPosterior hmean hβ
    (measurable_covMisfitPotential invSqrtCov hfwd y)

/-- **pCN posterior invariance for the covariance-weighted Bayes posterior.** Under the same
assumptions, the covariance-weighted Bayes posterior is an invariant distribution of the centered
pCN Markov kernel. -/
theorem invariant_pcnKernel_zero_covMisfitPotential {πX : Measure E} [IsGaussian πX]
    (hmean : ∫ x, x ∂πX = 0) {β : ℝ} (hβ : |β| ≤ 1)
    (invSqrtCov : F →L[ℝ] F) {fwd : E → F} (hfwd : Measurable fwd) (y : F) :
    (pcnKernel πX β 0 (covMisfitPotential invSqrtCov fwd y)).Invariant
      (gibbsPosterior πX (covMisfitPotential invSqrtCov fwd y)) :=
  invariant_pcnKernel_zero_gibbsPosterior hmean hβ
    (measurable_covMisfitPotential invSqrtCov hfwd y)

end PCN

/-! ### Section 3: Two-Dimensional Diffusion Boundary Value Problem -/

section ToyDiffusionBVP

/-- Closed-form solution `u(z) = (1 / 2) * exp(-ξ₀) * z * (1 - z) + ξ₁ * z` to the
two-dimensional-parameter diffusion boundary value problem `-exp(ξ₀) u''(z) = 1`, `u(0) = 0`,
`u(1) = ξ₁`. -/
noncomputable def toyDiffusionSol (ξ₀ ξ₁ z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-ξ₀) * z * (1 - z) + ξ₁ * z

/-- Definitional expansion of `toyDiffusionSol`. -/
theorem toyDiffusionSol_def (ξ₀ ξ₁ : ℝ) :
    toyDiffusionSol ξ₀ ξ₁ = fun z ↦ (1 / 2 : ℝ) * Real.exp (-ξ₀) * z * (1 - z) + ξ₁ * z := by
  rfl

/-- Evaluation formula for `toyDiffusionSol`. -/
@[simp]
theorem toyDiffusionSol_apply (ξ₀ ξ₁ z : ℝ) :
    toyDiffusionSol ξ₀ ξ₁ z = (1 / 2 : ℝ) * Real.exp (-ξ₀) * z * (1 - z) + ξ₁ * z := by
  rfl

/-- Left Dirichlet boundary condition `u(0) = 0`. -/
theorem toyDiffusionSol_zero (ξ₀ ξ₁ : ℝ) : toyDiffusionSol ξ₀ ξ₁ 0 = 0 := by
  simp [toyDiffusionSol_apply]

/-- Right Dirichlet boundary condition `u(1) = ξ₁`. -/
theorem toyDiffusionSol_one (ξ₀ ξ₁ : ℝ) : toyDiffusionSol ξ₀ ξ₁ 1 = ξ₁ := by
  simp [toyDiffusionSol_apply]

/-- First spatial derivative of `toyDiffusionSol ξ₀ ξ₁`. -/
theorem hasDerivAt_toyDiffusionSol (ξ₀ ξ₁ z : ℝ) :
    HasDerivAt (toyDiffusionSol ξ₀ ξ₁) ((1 / 2 : ℝ) * Real.exp (-ξ₀) * (1 - 2 * z) + ξ₁) z := by
  rw [toyDiffusionSol_def]
  have hid : HasDerivAt (fun w : ℝ ↦ w) 1 z := hasDerivAt_id z
  have h1 : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-ξ₀) * w * (1 - w))
      ((1 / 2 : ℝ) * Real.exp (-ξ₀) * (1 - 2 * z)) z := by
    have hmul := (hid.const_mul ((1 / 2 : ℝ) * Real.exp (-ξ₀))).fun_mul
      ((hasDerivAt_const z (1 : ℝ)).fun_sub hid)
    convert hmul using 1
    ring
  have h2 : HasDerivAt (fun w : ℝ ↦ ξ₁ * w) ξ₁ z := by
    simpa using hid.const_mul ξ₁
  exact h1.fun_add h2

/-- Second spatial derivative of `toyDiffusionSol ξ₀ ξ₁`. -/
theorem hasDerivAt_deriv_toyDiffusionSol (ξ₀ ξ₁ z : ℝ) :
    HasDerivAt (deriv (toyDiffusionSol ξ₀ ξ₁)) (-Real.exp (-ξ₀)) z := by
  have hderiv : deriv (toyDiffusionSol ξ₀ ξ₁) =
      fun w ↦ (1 / 2 : ℝ) * Real.exp (-ξ₀) * (1 - 2 * w) + ξ₁ := by
    ext w
    exact (hasDerivAt_toyDiffusionSol ξ₀ ξ₁ w).deriv
  rw [hderiv]
  have hid : HasDerivAt (fun w : ℝ ↦ w) 1 z := hasDerivAt_id z
  have h1 := ((((hasDerivAt_const z (1 : ℝ)).fun_sub (hid.const_mul 2)).const_mul
    ((1 / 2 : ℝ) * Real.exp (-ξ₀))).fun_add (hasDerivAt_const z ξ₁))
  convert h1 using 1
  ring

/-- `toyDiffusionSol ξ₀ ξ₁` satisfies `-exp(ξ₀) * u''(z) = 1` at every `z : ℝ`. -/
theorem toyDiffusionSol_ode (ξ₀ ξ₁ z : ℝ) :
    -Real.exp ξ₀ * deriv (deriv (toyDiffusionSol ξ₀ ξ₁)) z = 1 := by
  rw [(hasDerivAt_deriv_toyDiffusionSol ξ₀ ξ₁ z).deriv,
    neg_mul_neg, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- **Uniqueness for the two-dimensional diffusion BVP.** Any twice-differentiable function
`u : ℝ → ℝ` satisfying `u(0) = 0`, `u(1) = ξ₁`, and `-exp(ξ₀) u''(z) = 1` for all `z : ℝ`
coincides with `toyDiffusionSol ξ₀ ξ₁` everywhere. -/
theorem eq_toyDiffusionSol_of_ode {ξ₀ ξ₁ : ℝ} {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hdu : Differentiable ℝ (deriv u))
    (h0 : u 0 = 0) (h1 : u 1 = ξ₁)
    (hode : ∀ z : ℝ, -Real.exp ξ₀ * deriv (deriv u) z = 1) :
    u = toyDiffusionSol ξ₀ ξ₁ := by
  set v : ℝ → ℝ := toyDiffusionSol ξ₀ ξ₁
  have hv : Differentiable ℝ v := fun z ↦ (hasDerivAt_toyDiffusionSol ξ₀ ξ₁ z).differentiableAt
  have hdv : Differentiable ℝ (deriv v) :=
    fun z ↦ (hasDerivAt_deriv_toyDiffusionSol ξ₀ ξ₁ z).differentiableAt
  have hw_deriv : deriv (fun z ↦ u z - v z) = fun z ↦ deriv u z - deriv v z := by
    ext z
    exact deriv_fun_sub (hu z) (hv z)
  have hdw_zero : ∀ z : ℝ, deriv (fun z ↦ deriv u z - deriv v z) z = 0 := by
    intro z
    rw [deriv_fun_sub (hdu z) (hdv z)]
    have heq : -Real.exp ξ₀ * deriv (deriv u) z = -Real.exp ξ₀ * deriv (deriv v) z := by
      rw [hode z, toyDiffusionSol_ode ξ₀ ξ₁ z]
    exact sub_eq_zero.mpr (mul_left_cancel₀ (neg_ne_zero.mpr (Real.exp_pos ξ₀).ne') heq)
  have hdw_const : ∀ z : ℝ, deriv u z - deriv v z = deriv u 0 - deriv v 0 := fun z ↦
    is_const_of_deriv_eq_zero (hdu.sub hdv) hdw_zero z 0
  set c : ℝ := deriv u 0 - deriv v 0
  have hg_zero : ∀ z : ℝ, deriv (fun w ↦ u w - v w - c * w) z = 0 := by
    intro z
    have hdiff_uv : DifferentiableAt ℝ (fun w ↦ u w - v w) z := (hu z).fun_sub (hv z)
    have hdiff_c : DifferentiableAt ℝ (fun w ↦ c * w) z := differentiableAt_fun_id.const_mul c
    rw [deriv_fun_sub hdiff_uv hdiff_c, congr_fun hw_deriv z, hdw_const z,
      show deriv (fun w ↦ c * w) z = c by simp, sub_self]
  have hg_const : ∀ z : ℝ, u z - v z - c * z = 0 := by
    intro z
    have hEq := is_const_of_deriv_eq_zero
      ((hu.sub hv).sub (differentiable_id.const_mul c)) hg_zero z 0
    simpa [v, h0, toyDiffusionSol_zero] using hEq
  have hc : c = 0 := by
    have h1' := hg_const 1
    simp only [v, h1, toyDiffusionSol_one, sub_self, zero_sub, mul_one, neg_eq_zero] at h1'
    exact h1'
  ext z
  have hz := hg_const z
  rw [hc, zero_mul, sub_zero] at hz
  exact sub_eq_zero.mp hz

end ToyDiffusionBVP

/-! ### Section 4: 1D Distributed-Parameter Diffusion Boundary Value Problem -/

section DistributedDiffusionBVP

/-- Closed-form solution `u(z) = 2 * (∫₀ᶻ σ(s)⁻¹ ds) / (∫₀¹ σ(s)⁻¹ ds)` to the
one-dimensional distributed-parameter diffusion BVP `-(σ(z) u'(z))' = 0`, `u(0) = 0`, `u(1) = 2`. -/
noncomputable def distributedDiffusionSol (σ : ℝ → ℝ) (z : ℝ) : ℝ :=
  2 * (∫ s in (0 : ℝ)..z, (σ s)⁻¹) / (∫ s in (0 : ℝ)..1, (σ s)⁻¹)

/-- Definitional expansion of `distributedDiffusionSol`. -/
theorem distributedDiffusionSol_def (σ : ℝ → ℝ) :
    distributedDiffusionSol σ =
      fun z ↦ 2 * (∫ s in (0 : ℝ)..z, (σ s)⁻¹) / (∫ s in (0 : ℝ)..1, (σ s)⁻¹) := by
  rfl

/-- Evaluation formula for `distributedDiffusionSol`. -/
@[simp]
theorem distributedDiffusionSol_apply (σ : ℝ → ℝ) (z : ℝ) :
    distributedDiffusionSol σ z =
      2 * (∫ s in (0 : ℝ)..z, (σ s)⁻¹) / (∫ s in (0 : ℝ)..1, (σ s)⁻¹) := by
  rfl

/-- Left Dirichlet boundary condition `u(0) = 0`. -/
theorem distributedDiffusionSol_zero (σ : ℝ → ℝ) : distributedDiffusionSol σ 0 = 0 := by
  simp [distributedDiffusionSol_apply]

/-- For continuous strictly positive conductivity `σ`, the integrated resistance
`∫₀¹ σ(s)⁻¹ ds` is strictly positive. -/
theorem intervalIntegral_inv_pos {σ : ℝ → ℝ} (hσ_cont : Continuous σ)
    (hσ_pos : ∀ s : ℝ, 0 < σ s) :
    0 < ∫ s in (0 : ℝ)..1, (σ s)⁻¹ := by
  refine intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
    (hσ_cont.inv₀ fun s ↦ (hσ_pos s).ne').continuousOn
    (fun s _ ↦ (inv_pos.mpr (hσ_pos s)).le) ?_
  exact ⟨0, left_mem_Icc.mpr (by norm_num), inv_pos.mpr (hσ_pos 0)⟩

/-- Right Dirichlet boundary condition `u(1) = 2` for continuous strictly positive `σ`. -/
theorem distributedDiffusionSol_one {σ : ℝ → ℝ} (hσ_cont : Continuous σ)
    (hσ_pos : ∀ s : ℝ, 0 < σ s) :
    distributedDiffusionSol σ 1 = 2 := by
  rw [distributedDiffusionSol_apply]
  exact mul_div_cancel_right₀ 2 (intervalIntegral_inv_pos hσ_cont hσ_pos).ne'

/-- Derivative of `distributedDiffusionSol σ` by the fundamental theorem of calculus. -/
theorem hasDerivAt_distributedDiffusionSol {σ : ℝ → ℝ} (hσ_cont : Continuous σ)
    (hσ_pos : ∀ s : ℝ, 0 < σ s) (z : ℝ) :
    HasDerivAt (distributedDiffusionSol σ)
      (2 / ((∫ s in (0 : ℝ)..1, (σ s)⁻¹) * σ z)) z := by
  rw [distributedDiffusionSol_def]
  have hinv_cont : Continuous (fun s ↦ (σ s)⁻¹) := hσ_cont.inv₀ fun s ↦ (hσ_pos s).ne'
  have hint : HasDerivAt (fun w ↦ ∫ s in (0 : ℝ)..w, (σ s)⁻¹) (σ z)⁻¹ z :=
    intervalIntegral.integral_hasDerivAt_right
      (hinv_cont.intervalIntegrable 0 z)
      (hinv_cont.stronglyMeasurableAtFilter volume (𝓝 z))
      hinv_cont.continuousAt
  have hscaled := (hint.const_mul (2 : ℝ)).div_const (∫ s in (0 : ℝ)..1, (σ s)⁻¹)
  convert hscaled using 1
  rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
  ring

/-- **Constant flux property.** For continuous strictly positive `σ`, the flux
`σ(z) * u'(z)` equals the constant `2 / ∫₀¹ σ(s)⁻¹ ds` at every `z : ℝ`. -/
theorem sigma_mul_deriv_distributedDiffusionSol {σ : ℝ → ℝ} (hσ_cont : Continuous σ)
    (hσ_pos : ∀ s : ℝ, 0 < σ s) (z : ℝ) :
    σ z * deriv (distributedDiffusionSol σ) z = 2 / ∫ s in (0 : ℝ)..1, (σ s)⁻¹ := by
  rw [(hasDerivAt_distributedDiffusionSol hσ_cont hσ_pos z).deriv]
  have hσz : σ z ≠ 0 := (hσ_pos z).ne'
  have hI : ∫ s in (0 : ℝ)..1, (σ s)⁻¹ ≠ 0 := (intervalIntegral_inv_pos hσ_cont hσ_pos).ne'
  field_simp [hσz, hI]

/-- The distributed-parameter diffusion solution satisfies `(σ u')'(z) = 0` at every `z : ℝ`. -/
theorem deriv_sigma_mul_deriv_distributedDiffusionSol {σ : ℝ → ℝ} (hσ_cont : Continuous σ)
    (hσ_pos : ∀ s : ℝ, 0 < σ s) (z : ℝ) :
    deriv (fun w ↦ σ w * deriv (distributedDiffusionSol σ) w) z = 0 := by
  have hconst : (fun w ↦ σ w * deriv (distributedDiffusionSol σ) w) =
      fun _ ↦ 2 / ∫ s in (0 : ℝ)..1, (σ s)⁻¹ := by
    ext w
    exact sigma_mul_deriv_distributedDiffusionSol hσ_cont hσ_pos w
  rw [hconst, deriv_const]

/-- Specialization of the distributed-parameter BVP to log-conductivity `σ(z) = exp(x(z))`
for any continuous function `x : ℝ → ℝ`. -/
theorem distributedDiffusionSol_exp_bvp {x : ℝ → ℝ} (hx : Continuous x) :
    distributedDiffusionSol (fun s ↦ Real.exp (x s)) 0 = 0 ∧
      distributedDiffusionSol (fun s ↦ Real.exp (x s)) 1 = 2 ∧
      ∀ z : ℝ,
        -deriv (fun w ↦ Real.exp (x w) *
          deriv (distributedDiffusionSol (fun s ↦ Real.exp (x s))) w) z = 0 := by
  have hcont : Continuous (fun s ↦ Real.exp (x s)) := Real.continuous_exp.comp hx
  have hpos : ∀ s : ℝ, 0 < Real.exp (x s) := fun s ↦ Real.exp_pos (x s)
  refine ⟨distributedDiffusionSol_zero _, distributedDiffusionSol_one hcont hpos, fun z ↦ ?_⟩
  rw [deriv_sigma_mul_deriv_distributedDiffusionSol hcont hpos z, neg_zero]

end DistributedDiffusionBVP

/-! ### Section 5: Exact Gaussian Velocity Head -/

section GaussianHead

/-- Denominator `D(ψ, t) = t² ψ² + (1 - t)²` of the exact Gaussian velocity head, equal to the
variance of the linear interpolant between `𝒩(0, 1)` and `𝒩(μ, ψ²)`. -/
def gaussHeadDenom (ψ t : ℝ) : ℝ :=
  t ^ 2 * ψ ^ 2 + (1 - t) ^ 2

/-- Definitional expansion of `gaussHeadDenom`. -/
theorem gaussHeadDenom_def (ψ : ℝ) :
    gaussHeadDenom ψ = fun t ↦ t ^ 2 * ψ ^ 2 + (1 - t) ^ 2 := by
  rfl

/-- Evaluation formula for `gaussHeadDenom`. -/
@[simp]
theorem gaussHeadDenom_apply (ψ t : ℝ) :
    gaussHeadDenom ψ t = t ^ 2 * ψ ^ 2 + (1 - t) ^ 2 := by
  rfl

/-- Contraction rate `ω(ψ, t) = (t ψ² - (1 - t)) / (t² ψ² + (1 - t)²)` of the exact Gaussian
velocity head. -/
noncomputable def gaussHeadOmega (ψ t : ℝ) : ℝ :=
  (t * ψ ^ 2 - (1 - t)) / gaussHeadDenom ψ t

/-- Definitional expansion of `gaussHeadOmega`. -/
theorem gaussHeadOmega_def (ψ : ℝ) :
    gaussHeadOmega ψ = fun t ↦ (t * ψ ^ 2 - (1 - t)) / gaussHeadDenom ψ t := by
  rfl

/-- Evaluation formula for `gaussHeadOmega`. -/
@[simp]
theorem gaussHeadOmega_apply (ψ t : ℝ) :
    gaussHeadOmega ψ t = (t * ψ ^ 2 - (1 - t)) / gaussHeadDenom ψ t := by
  rfl

/-- Exact Gaussian velocity head `v(t, x) = ω(t) x + (1 - t ω(t)) μ` for a 1D Gaussian target
`𝒩(μ, ψ²)`. -/
noncomputable def gaussHeadVelocity (μ ψ t x : ℝ) : ℝ :=
  gaussHeadOmega ψ t * x + (1 - t * gaussHeadOmega ψ t) * μ

/-- Definitional expansion of `gaussHeadVelocity`. -/
theorem gaussHeadVelocity_def (μ ψ t : ℝ) :
    gaussHeadVelocity μ ψ t =
      fun x ↦ gaussHeadOmega ψ t * x + (1 - t * gaussHeadOmega ψ t) * μ := by
  rfl

/-- Evaluation formula for `gaussHeadVelocity`. -/
@[simp]
theorem gaussHeadVelocity_apply (μ ψ t x : ℝ) :
    gaussHeadVelocity μ ψ t x = gaussHeadOmega ψ t * x + (1 - t * gaussHeadOmega ψ t) * μ := by
  rfl

/-- Exact ODE flow map `Φ_t(x₀) = √(t² ψ² + (1 - t)²) x₀ + t μ` generated by
`gaussHeadVelocity μ ψ`. -/
noncomputable def gaussHeadFlow (μ ψ t x₀ : ℝ) : ℝ :=
  √(gaussHeadDenom ψ t) * x₀ + t * μ

/-- Definitional expansion of `gaussHeadFlow`. -/
theorem gaussHeadFlow_def (μ ψ t : ℝ) :
    gaussHeadFlow μ ψ t = fun x₀ ↦ √(gaussHeadDenom ψ t) * x₀ + t * μ := by
  rfl

/-- Evaluation formula for `gaussHeadFlow`. -/
@[simp]
theorem gaussHeadFlow_apply (μ ψ t x₀ : ℝ) :
    gaussHeadFlow μ ψ t x₀ = √(gaussHeadDenom ψ t) * x₀ + t * μ := by
  rfl

/-- For `ψ > 0`, the variance denominator `t² ψ² + (1 - t)²` is strictly positive for every
`t : ℝ`. -/
theorem gaussHeadDenom_pos {ψ : ℝ} (hψ : 0 < ψ) (t : ℝ) : 0 < gaussHeadDenom ψ t := by
  rw [gaussHeadDenom_apply]
  by_cases ht : t = 0
  · subst ht
    norm_num
  · have h1 : 0 < t ^ 2 * ψ ^ 2 := mul_pos (sq_pos_of_ne_zero ht) (sq_pos_of_pos hψ)
    linarith [sq_nonneg (1 - t)]

/-- At `t = 0`, `gaussHeadFlow` is the identity map. -/
theorem gaussHeadFlow_zero (μ ψ x₀ : ℝ) : gaussHeadFlow μ ψ 0 x₀ = x₀ := by
  simp [gaussHeadFlow_apply, gaussHeadDenom_apply]

/-- At `t = 1`, for `ψ > 0`, `gaussHeadFlow` maps `x₀` to `ψ * x₀ + μ`. -/
theorem gaussHeadFlow_one (μ : ℝ) {ψ : ℝ} (hψ : 0 < ψ) (x₀ : ℝ) :
    gaussHeadFlow μ ψ 1 x₀ = ψ * x₀ + μ := by
  simp [gaussHeadFlow_apply, gaussHeadDenom_apply, Real.sqrt_sq hψ.le]

/-- **Exact ODE solution for the Gaussian velocity head.** For `ψ > 0`, the trajectory
`s ↦ gaussHeadFlow μ ψ s x₀` solves the ODE `d/ds Φ_s(x₀) = gaussHeadVelocity μ ψ s (Φ_s(x₀))`
at every `t : ℝ`. -/
theorem hasDerivAt_gaussHeadFlow (μ : ℝ) {ψ : ℝ} (hψ : 0 < ψ) (t x₀ : ℝ) :
    HasDerivAt (fun s ↦ gaussHeadFlow μ ψ s x₀)
      (gaussHeadVelocity μ ψ t (gaussHeadFlow μ ψ t x₀)) t := by
  have hD_pos : 0 < gaussHeadDenom ψ t := gaussHeadDenom_pos hψ t
  have hD_deriv : HasDerivAt (gaussHeadDenom ψ) (2 * (t * ψ ^ 2 - (1 - t))) t := by
    rw [gaussHeadDenom_def]
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * ψ ^ 2) (2 * t * ψ ^ 2) t := by
      simpa using (hasDerivAt_pow 2 t).mul_const (ψ ^ 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - t) * (-1)) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      simpa using hsub.fun_pow 2
    convert h1.fun_add h2 using 1
    ring
  have hsqrt : HasDerivAt (fun s ↦ √(gaussHeadDenom ψ s))
      (1 / (2 * √(gaussHeadDenom ψ t)) * (2 * (t * ψ ^ 2 - (1 - t)))) t :=
    (Real.hasDerivAt_sqrt hD_pos.ne').comp t hD_deriv
  have hflow : HasDerivAt (fun s ↦ √(gaussHeadDenom ψ s) * x₀ + s * μ)
      (1 / (2 * √(gaussHeadDenom ψ t)) * (2 * (t * ψ ^ 2 - (1 - t))) * x₀ + μ) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ s * μ) μ t := by
      simpa using (hasDerivAt_id t).mul_const μ
    exact (hsqrt.mul_const x₀).fun_add hlin
  have hfun : (fun s ↦ gaussHeadFlow μ ψ s x₀) = fun s ↦ √(gaussHeadDenom ψ s) * x₀ + s * μ := by
    ext s
    exact gaussHeadFlow_apply μ ψ s x₀
  rw [hfun]
  convert hflow using 1
  rw [gaussHeadVelocity_apply, gaussHeadFlow_apply, gaussHeadOmega_apply]
  set r : ℝ := √(gaussHeadDenom ψ t)
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
  have hD_eq : gaussHeadDenom ψ t = r ^ 2 := (Real.sq_sqrt hD_pos.le).symm
  rw [hD_eq]
  field_simp [hr_ne]
  ring

/-- **Exact Gaussian pushforward along the flow.** For every `t : ℝ`, pushing the standard normal
`𝒩(0, 1)` forward by `gaussHeadFlow μ ψ t` yields `𝒩(t μ, t² ψ² + (1 - t)²)`. -/
theorem map_gaussHeadFlow_gaussianReal (μ : ℝ) {ψ : ℝ} (hψ : 0 < ψ) (t : ℝ) :
    (gaussianReal 0 1).map (gaussHeadFlow μ ψ t) =
      gaussianReal (t * μ) (NNReal.mk (gaussHeadDenom ψ t) (gaussHeadDenom_pos hψ t).le) := by
  have hfun : gaussHeadFlow μ ψ t =
      (fun z ↦ z + t * μ) ∘ (fun x₀ ↦ √(gaussHeadDenom ψ t) * x₀) := by
    ext x₀
    exact gaussHeadFlow_apply μ ψ t x₀
  rw [hfun, ← Measure.map_map (measurable_add_const _) (measurable_const_mul _),
    gaussianReal_map_const_mul, gaussianReal_map_add_const]
  congr 1
  · ring
  · ext
    simp only [NNReal.coe_mk, mul_one]
    exact Real.sq_sqrt (gaussHeadDenom_pos hψ t).le

/-- At `t = 1`, `gaussHeadFlow μ ψ 1` pushes `𝒩(0, 1)` forward to the target Gaussian
`𝒩(μ, ψ²)`. -/
theorem map_gaussHeadFlow_one_gaussianReal (μ : ℝ) {ψ : ℝ} (hψ : 0 < ψ) :
    (gaussianReal 0 1).map (gaussHeadFlow μ ψ 1) =
      gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ)) := by
  simpa [gaussHeadDenom_apply] using map_gaussHeadFlow_gaussianReal μ hψ 1

/-- Orthogonal rotation invariance of the bivariate standard normal `𝒩(0, 1) ⊗ 𝒩(0, 1)`. -/
private lemma map_rotation_stdGaussianProd {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun q : ℝ × ℝ ↦ (c * q.1 + s * q.2, -s * q.1 + c * q.2)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let O : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ + s • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((-s) • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hO : (fun q : ℝ × ℝ ↦ (c * q.1 + s * q.2, -s * q.1 + c * q.2)) = (O : ℝ × ℝ → ℝ × ℝ) := by
    ext q <;> simp [O]
  rw [hO]
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [charFunDual_map, charFunDual_prod, charFunDual_prod]
  have hgauss : ∀ M : StrongDual ℝ ℝ,
      charFunDual (gaussianReal 0 1) M = Complex.exp (-((M 1 : ℂ) ^ 2) / 2) := by
    intro M
    rw [charFunDual_eq_charFun_map_one, gaussianReal_map_continuousLinearMap, charFun_gaussianReal]
    simp only [map_zero, mul_zero, Complex.ofReal_zero, zero_mul, zero_sub, mul_one,
      Real.coe_toNNReal _ (sq_nonneg _), Complex.ofReal_one, one_pow, Complex.ofReal_pow]
    congr 1
    ring
  rw [hgauss, hgauss, hgauss, hgauss, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  set a : ℝ := L (1, 0)
  set b : ℝ := L (0, 1)
  have hL1 : L.comp (.inl ℝ ℝ ℝ) 1 = a := rfl
  have hL2 : L.comp (.inr ℝ ℝ ℝ) 1 = b := rfl
  have h1 : (L.comp O).comp (.inl ℝ ℝ ℝ) 1 = c * a - s * b := by
    have hsplit : (c, -s) = c • (1, (0 : ℝ)) + (-s) • ((0 : ℝ), 1) := by ext <;> simp
    change L (O (1, 0)) = c * a - s * b
    have hO1 : O (1, 0) = (c, -s) := by simp [O]
    rw [hO1, hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have h2 : (L.comp O).comp (.inr ℝ ℝ ℝ) 1 = s * a + c * b := by
    have hsplit : (s, c) = s • (1, (0 : ℝ)) + c • ((0 : ℝ), 1) := by ext <;> simp
    change L (O (0, 1)) = s * a + c * b
    have hO2 : O (0, 1) = (s, c) := by simp [O]
    rw [hO2, hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [h1, h2, hL1, hL2]
  push_cast
  have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  linear_combination -((a : ℂ) ^ 2 + (b : ℂ) ^ 2) / 2 * hcsC

/-- Joint law of the velocity residual `(x₁ - x₀) - gaussHeadVelocity μ ψ t (X_t)` and the
linear interpolant `X_t` under the independent coupling `𝒩(0, 1) ⊗ 𝒩(μ, ψ²)`: they form a
product of two Gaussian laws. -/
private lemma map_gaussHeadResidual_prod_linearInterpolant (μ : ℝ) {ψ : ℝ} (hψ : 0 < ψ) (t : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ)))).map
        (fun p : ℝ × ℝ ↦
          ((p.2 - p.1) - gaussHeadVelocity μ ψ t (linearInterpolant t p.1 p.2),
            linearInterpolant t p.1 p.2)) =
      (gaussianReal 0 (NNReal.mk (ψ ^ 2 / gaussHeadDenom ψ t)
          (div_nonneg (sq_nonneg ψ) (gaussHeadDenom_pos hψ t).le))).prod
        (gaussianReal (t * μ) (NNReal.mk (gaussHeadDenom ψ t) (gaussHeadDenom_pos hψ t).le)) := by
  set D : ℝ := gaussHeadDenom ψ t
  have hD_pos : 0 < D := gaussHeadDenom_pos hψ t
  have hD_ne : D ≠ 0 := hD_pos.ne'
  set r : ℝ := √D
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
  have hr_sq : D = r ^ 2 := (Real.sq_sqrt hD_pos.le).symm
  set c : ℝ := (1 - t) / r
  set s : ℝ := t * ψ / r
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    rw [div_pow, div_pow, ← add_div, ← hr_sq,
      show (1 - t) ^ 2 + (t * ψ) ^ 2 = D by dsimp [D]; rw [gaussHeadDenom_apply]; ring,
      div_self hD_ne]
  let Q : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, ψ * q.2 + μ)
  have hP : (gaussianReal 0 1).prod (gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ))) =
      Q.map Φ := by
    have hΦ : Φ = Prod.map id (fun z ↦ ψ * z + μ) := rfl
    rw [hΦ, ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id]
    congr 1
    have haff : (fun z : ℝ ↦ ψ * z + μ) = (· + μ) ∘ (ψ * ·) := rfl
    rw [haff, ← Measure.map_map (measurable_add_const _) (measurable_const_mul _),
      gaussianReal_map_const_mul, gaussianReal_map_add_const]
    simp
  let G : ℝ × ℝ → ℝ × ℝ := fun p ↦
    ((p.2 - p.1) - gaussHeadVelocity μ ψ t (linearInterpolant t p.1 p.2),
      linearInterpolant t p.1 p.2)
  let rot : ℝ × ℝ → ℝ × ℝ := fun q ↦ (c * q.1 + s * q.2, -s * q.1 + c * q.2)
  let scale : ℝ × ℝ → ℝ × ℝ := Prod.map (fun u ↦ (ψ / r) * u) (fun u ↦ r * u + t * μ)
  have hcomp : G ∘ Φ = scale ∘ Prod.swap ∘ rot := by
    ext q
    · dsimp [G, Φ, scale, rot]
      rw [gaussHeadVelocity_apply, gaussHeadOmega_apply, linearInterpolant_apply, smul_eq_mul,
        smul_eq_mul]
      change (ψ * q.2 + μ - q.1) -
          ((t * ψ ^ 2 - (1 - t)) / D * ((1 - t) * q.1 + t * (ψ * q.2 + μ)) +
            (1 - t * ((t * ψ ^ 2 - (1 - t)) / D)) * μ) =
        ψ / r * (-(t * ψ / r) * q.1 + (1 - t) / r * q.2)
      have hrhs : ψ / r * (-(t * ψ / r) * q.1 + (1 - t) / r * q.2) =
          ψ * (-(t * ψ) * q.1 + (1 - t) * q.2) / D := by
        rw [hr_sq]
        field_simp [hr_ne]
      rw [hrhs]
      field_simp [hD_ne]
      rw [show D = t ^ 2 * ψ ^ 2 + (1 - t) ^ 2 from gaussHeadDenom_apply ψ t]
      ring
    · dsimp [G, Φ, scale, rot]
      rw [linearInterpolant_apply, smul_eq_mul, smul_eq_mul]
      change (1 - t) * q.1 + t * (ψ * q.2 + μ) =
        r * ((1 - t) / r * q.1 + t * ψ / r * q.2) + t * μ
      field_simp [hr_ne]
      ring
  have hG_meas : Measurable G := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦ linearInterpolant t p.1 p.2) := by
      have : (fun p : ℝ × ℝ ↦ linearInterpolant t p.1 p.2) = fun p ↦ (1 - t) * p.1 + t * p.2 := by
        ext p; simp [linearInterpolant_apply]
      rw [this]; fun_prop
    have h2 : Measurable (fun p : ℝ × ℝ ↦ gaussHeadVelocity μ ψ t (linearInterpolant t p.1 p.2)) :=
      ((measurable_id.const_mul _).add_const _).comp h1
    exact ((measurable_snd.sub measurable_fst).sub h2).prodMk h1
  have hΦ_meas : Measurable Φ := measurable_fst.prodMk ((measurable_snd.const_mul ψ).add_const μ)
  have hrot_meas : Measurable rot := by fun_prop
  have hscale_meas : Measurable scale :=
    (measurable_const_mul _).prodMap ((measurable_const_mul _).add_const _)
  change ((gaussianReal 0 1).prod (gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ)))).map G = _
  rw [hP, Measure.map_map hG_meas hΦ_meas, hcomp,
    ← Measure.map_map hscale_meas (measurable_swap.comp hrot_meas),
    ← Measure.map_map measurable_swap hrot_meas,
    map_rotation_stdGaussianProd hcs, Measure.prod_swap]
  dsimp only [scale]
  rw [← Measure.map_prod_map _ _ (measurable_const_mul _) ((measurable_const_mul _).add_const _)]
  congr 1
  · rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext
      simp only [NNReal.coe_mk, mul_one, div_pow, ← hr_sq]
      rfl
  · have haff : (fun u : ℝ ↦ r * u + t * μ) = (· + t * μ) ∘ (r * ·) := rfl
    rw [haff, ← Measure.map_map (measurable_add_const _) (measurable_const_mul _),
      gaussianReal_map_const_mul, gaussianReal_map_add_const]
    congr 1
    · ring
    · ext
      simp only [NNReal.coe_mk, mul_one, ← hr_sq]
      rfl

/-- Measurability helper for the 1D linear interpolant on `ℝ × ℝ`. -/
private lemma measurable_linearInterpolant_real (t : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ linearInterpolant t p.1 p.2) := by
  have : (fun p : ℝ × ℝ ↦ linearInterpolant t p.1 p.2) = fun p ↦ (1 - t) * p.1 + t * p.2 := by
    ext p; simp [linearInterpolant_apply]
  rw [this]; fun_prop

/-- Measurability helper for the Gaussian head residual on `ℝ × ℝ`. -/
private lemma measurable_gaussHeadResidual (μ ψ t : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦
      (p.2 - p.1) - gaussHeadVelocity μ ψ t (linearInterpolant t p.1 p.2)) :=
  (measurable_snd.sub measurable_fst).sub
    (((measurable_id.const_mul _).add_const _).comp (measurable_linearInterpolant_real t))

/-- Pushforward law of the Gaussian velocity residual under `𝒩(0, 1) ⊗ 𝒩(μ, ψ²)`. -/
private lemma map_gaussHeadResidual_eq (μ : ℝ) {ψ : ℝ} (hψ : 0 < ψ) (t : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ)))).map
        (fun p : ℝ × ℝ ↦ (p.2 - p.1) - gaussHeadVelocity μ ψ t (linearInterpolant t p.1 p.2)) =
      gaussianReal 0 (NNReal.mk (ψ ^ 2 / gaussHeadDenom ψ t)
        (div_nonneg (sq_nonneg ψ) (gaussHeadDenom_pos hψ t).le)) := by
  have h1 : ((gaussianReal 0 1).prod (gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ)))).map
      (fun p : ℝ × ℝ ↦ (p.2 - p.1) - gaussHeadVelocity μ ψ t (linearInterpolant t p.1 p.2)) =
      (((gaussianReal 0 1).prod (gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ)))).map
        (fun p : ℝ × ℝ ↦
          ((p.2 - p.1) - gaussHeadVelocity μ ψ t (linearInterpolant t p.1 p.2),
            linearInterpolant t p.1 p.2))).map Prod.fst := by
    rw [Measure.map_map measurable_fst
      ((measurable_gaussHeadResidual μ ψ t).prodMk (measurable_linearInterpolant_real t))]
    rfl
  rw [h1, map_gaussHeadResidual_prod_linearInterpolant μ hψ t, Measure.map_fst_prod,
    measure_univ, one_smul]

/-- **Independence of the Gaussian velocity residual from the linear interpolant.** Under the
independent coupling `P = 𝒩(0, 1) ⊗ 𝒩(μ, ψ²)`, the residual
`(x₁ - x₀) - gaussHeadVelocity μ ψ t (linearInterpolant t x₀ x₁)` is independent of
`linearInterpolant t x₀ x₁`. -/
theorem indepFun_gaussHeadResidual_linearInterpolant (μ : ℝ) {ψ : ℝ} (hψ : 0 < ψ) (t : ℝ) :
    IndepFun
      (fun p : ℝ × ℝ ↦ (p.2 - p.1) - gaussHeadVelocity μ ψ t (linearInterpolant t p.1 p.2))
      (fun p : ℝ × ℝ ↦ linearInterpolant t p.1 p.2)
      ((gaussianReal 0 1).prod (gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ)))) := by
  have hR_meas := measurable_gaussHeadResidual μ ψ t
  have hX_meas := measurable_linearInterpolant_real t
  rw [indepFun_iff_map_prod_eq_prod_map_map hR_meas.aemeasurable hX_meas.aemeasurable]
  have hjoint := map_gaussHeadResidual_prod_linearInterpolant μ hψ t
  have hmapR := map_gaussHeadResidual_eq μ hψ t
  have hmapX : ((gaussianReal 0 1).prod (gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ)))).map
      (fun p : ℝ × ℝ ↦ linearInterpolant t p.1 p.2) =
      gaussianReal (t * μ) (NNReal.mk (gaussHeadDenom ψ t) (gaussHeadDenom_pos hψ t).le) := by
    have h1 : ((gaussianReal 0 1).prod (gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ)))).map
        (fun p : ℝ × ℝ ↦ linearInterpolant t p.1 p.2) =
        (((gaussianReal 0 1).prod (gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ)))).map
          (fun p : ℝ × ℝ ↦
            ((p.2 - p.1) - gaussHeadVelocity μ ψ t (linearInterpolant t p.1 p.2),
              linearInterpolant t p.1 p.2))).map Prod.snd := by
      rw [Measure.map_map measurable_snd (hR_meas.prodMk hX_meas)]
      rfl
    rw [h1, hjoint, Measure.map_snd_prod, measure_univ, one_smul]
  rw [hjoint, hmapR, hmapX]

/-- The Gaussian velocity residual has zero expectation under `𝒩(0, 1) ⊗ 𝒩(μ, ψ²)`. -/
theorem integral_gaussHeadResidual_eq_zero (μ : ℝ) {ψ : ℝ} (hψ : 0 < ψ) (t : ℝ) :
    ∫ p : ℝ × ℝ,
      ((p.2 - p.1) - gaussHeadVelocity μ ψ t (linearInterpolant t p.1 p.2))
        ∂((gaussianReal 0 1).prod (gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ)))) = 0 := by
  have hint :
      ∫ p : ℝ × ℝ,
        ((p.2 - p.1) - gaussHeadVelocity μ ψ t (linearInterpolant t p.1 p.2))
          ∂((gaussianReal 0 1).prod (gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ)))) =
        ∫ x : ℝ, x
          ∂(((gaussianReal 0 1).prod (gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ)))).map
            (fun p : ℝ × ℝ ↦
              (p.2 - p.1) - gaussHeadVelocity μ ψ t (linearInterpolant t p.1 p.2))) := by
    simpa only [id_eq] using
      (integral_map (measurable_gaussHeadResidual μ ψ t).aemeasurable
        (aestronglyMeasurable_id (μ := ((gaussianReal 0 1).prod
          (gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ)))).map
          (fun p : ℝ × ℝ ↦
            (p.2 - p.1) - gaussHeadVelocity μ ψ t (linearInterpolant t p.1 p.2))))).symm
  rw [hint, map_gaussHeadResidual_eq μ hψ t, integral_id_gaussianReal]

/-- **Exact conditional expectation velocity field for the Gaussian head.** For independent
`X₀ ~ 𝒩(0, 1)` and `X₁ ~ 𝒩(μ, ψ²)` with `ψ > 0` and linear interpolant
`X_t = linearInterpolant t X₀ X₁`, the analytic Gaussian velocity head
`gaussHeadVelocity μ ψ t (X_t)` equals the conditional expectation `𝔼[X₁ - X₀ | X_t]` almost
surely. -/
theorem gaussHeadVelocity_eq_condExp (μ : ℝ) {ψ : ℝ} (hψ : 0 < ψ) (t : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ))))[
        fun p : ℝ × ℝ ↦ p.2 - p.1 |
        MeasurableSpace.comap (fun p : ℝ × ℝ ↦ linearInterpolant t p.1 p.2) inferInstance]
      =ᵐ[(gaussianReal 0 1).prod (gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ)))]
    fun p ↦ gaussHeadVelocity μ ψ t (linearInterpolant t p.1 p.2) := by
  set X : ℝ × ℝ → ℝ := fun p ↦ linearInterpolant t p.1 p.2
  set V : ℝ × ℝ → ℝ := fun p ↦ gaussHeadVelocity μ ψ t (X p)
  set R : ℝ × ℝ → ℝ := fun p ↦ (p.2 - p.1) - V p
  have hX_meas : Measurable X := measurable_linearInterpolant_real t
  have hR_meas : Measurable R := measurable_gaussHeadResidual μ ψ t
  have hV_mX : StronglyMeasurable[MeasurableSpace.comap X inferInstance] V :=
    (((continuous_const.mul continuous_id).add continuous_const).measurable.comp
      (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hfst_int : Integrable (fun p : ℝ × ℝ ↦ p.1)
      ((gaussianReal 0 1).prod (gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ)))) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).comp_fst _
  have hsnd_int : Integrable (fun p : ℝ × ℝ ↦ p.2)
      ((gaussianReal 0 1).prod (gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ)))) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).comp_snd _
  have hX_int : Integrable X
      ((gaussianReal 0 1).prod (gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ)))) := by
    have hXeq : X = fun p : ℝ × ℝ ↦ (1 - t) * p.1 + t * p.2 := by
      ext p; simp [X, linearInterpolant_apply]
    rw [hXeq]
    exact (hfst_int.const_mul (1 - t)).add (hsnd_int.const_mul t)
  have hV_int : Integrable V
      ((gaussianReal 0 1).prod (gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ)))) := by
    have hVeq : V = fun p ↦ gaussHeadOmega ψ t * X p + (1 - t * gaussHeadOmega ψ t) * μ := by
      ext p; exact gaussHeadVelocity_apply μ ψ t (X p)
    rw [hVeq]
    exact (hX_int.const_mul _).add (integrable_const _)
  have hR_int : Integrable R
      ((gaussianReal 0 1).prod (gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ)))) :=
    (hsnd_int.sub hfst_int).sub hV_int
  have hsplit : (fun p : ℝ × ℝ ↦ p.2 - p.1) = V + R := by
    ext p; simp [R]
  have hindep :
      Indep (MeasurableSpace.comap R inferInstance) (MeasurableSpace.comap X inferInstance)
        ((gaussianReal 0 1).prod (gaussianReal μ (NNReal.mk (ψ ^ 2) (sq_nonneg ψ)))) :=
    indepFun_gaussHeadResidual_linearInterpolant μ hψ t
  have hcond_R :=
    condExp_indep_eq hR_meas.comap_le hX_meas.comap_le
      (Measurable.of_comap_le le_rfl).stronglyMeasurable hindep
  have hcond_V := condExp_of_stronglyMeasurable hX_meas.comap_le hV_mX hV_int
  have hR_zero := integral_gaussHeadResidual_eq_zero μ hψ t
  rw [hsplit]
  filter_upwards [condExp_add hV_int hR_int (MeasurableSpace.comap X inferInstance),
    hcond_R] with p hadd hR_p
  rw [hadd, Pi.add_apply, hcond_V, hR_p, hR_zero, add_zero]

end GaussianHead

end Papers.arxiv_2610_02377
