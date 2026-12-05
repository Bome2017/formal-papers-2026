module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Jangid, Aman Kumbhakar, Juliane U.
   Klamser, Tridib Sadhu, "Current fluctuations in a gas of active Ornstein-Uhlenbeck
   particles", arXiv:2608.25916 (v1), https://arxiv.org/abs/2608.25916. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck
public import PaperLib.Probability.Distributions.BivariateGaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Active Ornstein–Uhlenbeck Gas: Model Definitions and Generating Functions

This module defines the physical parameters, time-dependent variance scales, single-particle
propagators, domain-wall initial profile, and single-time and two-time cumulant generating
functions (CGFs) for a one-dimensional gas of non-interacting active Ornstein–Uhlenbeck
particles (AOUPs).

## Main declarations

* `stationarySpeed`, `diffusiveLength`, `peclet_identity` — stationary speed `\hat{v}`, diffusive
  length `\ell_d`, and Péclet relation `\hat{v} \ell_d / D = \mathrm{Pe}`.
* `maxwellBoltzmannPDF`, `integral_maxwellBoltzmannPDF` — stationary Maxwell–Boltzmann velocity
  density and its normalization.
* `driftCoeff`, `meanPos`, `annealedVar`, `quenchedVar`, `annealedStd`, `quenchedStd` — the
  time-dependent drift factor `a_t`, mean position `b_t`, and variances `\tilde{\sigma}_t^2` and
  `\sigma_t^2`, together with strict positivity and ordering lemmas.
* `phaseSpacePropagator`, `quenchedPropagator`, `annealedPropagator` — single-particle phase-space
  and marginal position propagators.
* `singleParticleFactor`, `annealedParticleFactor` — single-particle current generating factors.
* `cgfAnAn`, `cgfAnQu`, `cgfQuAn`, `cgfQuQu`, `cgfQuZero` — single-time cumulant generating
  functions across the five initial position/velocity ensembles.
* `quenchedCov12`, `annealedCov12`, `twoTimeQuenchedPropagator`, `twoTimeAnnealedPropagator`,
  `twoTimeParticleFactor`, `twoTimeAnnealedFactor`, `twoTimeCgfAnAn`, `twoTimeCgfAnQu`,
  `twoTimeCgfQuAn`, `twoTimeCgfQuQu`, `twoTimeCgfQuZero` — two-time propagators and CGFs.

## Source correspondence

* `Main.tex` (`arXiv:2608.25916v1`), Section "Model" (`eq: langevin equation x`,
  `eq: langevin equation v`, `eq: Maxwell Boltzmann`), Section "Setup" (`eq:ensemble_defs`),
  Section "Main results" (`eq: result aa`, `eq: tilda_sigma`, `eq: result mu_qa`,
  `eq: 1t_mu_QQ`, `eq: sigma`, `eq: result mu_q, u=0`, `eq: 2t_mu_AA`, `eq:correlations`),
  Section "Derivation" (`eq: evolution average`, `eq: annealed annealed average`, `eq:F g tilde`,
  `eq: A Q average`, `eq: Q A average`, `eq: Q Q average`, `eq: Single Particle Propagator`,
  `eq: tilde propagator`), Section "Two-time statistics" (`eq:t12 gf`, `eq:F12`,
  `eq:bi_variate_gauss`, `eq:R12`, `eq: Q Q average two-time`,
  `eq: annealed annealed average two-time`, `eq:tidleC12`).
* `Supp_Mat.tex` (`arXiv:2608.25916v1`), Section "The AOUP Propagator" (`eq: Joint Propagator`,
  `eq: nu_t`, `eq: gamma_t`, `eq: kappa_t`) and Section "Two-time current statistics"
  (`eq: 2t_qq`, `eq: 2t_qa`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Real ProbabilityTheory
open scoped NNReal

namespace Papers.arxiv_2608_25916

/-! ### Microscopic parameters and stationary velocity distribution -/

/-- Stationary root-mean-square self-propulsion speed `\hat{v} = \mathrm{Pe}\sqrt{D/\tau}`. -/
def stationarySpeed (D τ pe : ℝ) : ℝ :=
  pe * √(D / τ)

@[simp]
theorem stationarySpeed_apply (D τ pe : ℝ) :
    stationarySpeed D τ pe = pe * √(D / τ) := (rfl)

/-- Diffusive length scale `\ell_d = \sqrt{D \tau}`. -/
def diffusiveLength (D τ : ℝ) : ℝ :=
  √(D * τ)

@[simp]
theorem diffusiveLength_apply (D τ : ℝ) :
    diffusiveLength D τ = √(D * τ) := (rfl)

/-- Dimensionless Péclet identity `\hat{v} \ell_d / D = \mathrm{Pe}` for `D > 0` and `τ > 0`. -/
theorem peclet_identity {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) :
    stationarySpeed D τ pe * diffusiveLength D τ / D = pe := by
  simp only [stationarySpeed_apply, diffusiveLength_apply]
  have h1 : √(D / τ) * √(D * τ) = D := by
    rw [← Real.sqrt_mul (div_nonneg hD.le hτ.le)]
    have h2 : D / τ * (D * τ) = D ^ 2 := by
      field_simp
    rw [h2, Real.sqrt_sq hD.le]
  calc
    pe * √(D / τ) * √(D * τ) / D = pe * (√(D / τ) * √(D * τ)) / D := by ring
    _ = pe * D / D := by rw [h1]
    _ = pe := mul_div_cancel_right₀ pe hD.ne'

/-- Stationary Maxwell–Boltzmann probability density `p(u)` of the initial self-propulsion
velocity `v_0 = u`, with mean `0` and variance `D \mathrm{Pe}^2 / \tau`. -/
def maxwellBoltzmannPDF (D τ pe u : ℝ) : ℝ :=
  gaussianPDFReal 0 (Real.toNNReal (D * pe ^ 2 / τ)) u

@[simp]
theorem maxwellBoltzmannPDF_apply (D τ pe u : ℝ) :
    maxwellBoltzmannPDF D τ pe u =
      gaussianPDFReal 0 (Real.toNNReal (D * pe ^ 2 / τ)) u := (rfl)

/-- Explicit exponential form of the stationary velocity density when `D, τ, \mathrm{Pe} > 0`. -/
theorem maxwellBoltzmannPDF_eq {D τ pe : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (u : ℝ) :
    maxwellBoltzmannPDF D τ pe u =
      √(τ / (2 * π * pe ^ 2 * D)) * Real.exp (-τ * u ^ 2 / (2 * pe ^ 2 * D)) := by
  have hv_pos : 0 < D * pe ^ 2 / τ := by positivity
  rw [maxwellBoltzmannPDF_apply, gaussianPDFReal_def]
  dsimp only
  rw [Real.coe_toNNReal _ hv_pos.le]
  have hpi : 0 < π := Real.pi_pos
  have h1 : (√(2 * π * (D * pe ^ 2 / τ)))⁻¹ = √(τ / (2 * π * pe ^ 2 * D)) := by
    rw [← Real.sqrt_inv]
    congr 1
    field_simp
  have h2 : -(u - 0) ^ 2 / (2 * (D * pe ^ 2 / τ)) = -τ * u ^ 2 / (2 * pe ^ 2 * D) := by
    field_simp
    ring
  rw [h1, h2]

/-- The Maxwell–Boltzmann velocity density is nonnegative everywhere. -/
theorem maxwellBoltzmannPDF_nonneg (D τ pe u : ℝ) :
    0 ≤ maxwellBoltzmannPDF D τ pe u :=
  gaussianPDFReal_nonneg 0 _ u

/-- Even symmetry `p(-u) = p(u)` of the stationary velocity density. -/
theorem maxwellBoltzmannPDF_neg (D τ pe u : ℝ) :
    maxwellBoltzmannPDF D τ pe (-u) = maxwellBoltzmannPDF D τ pe u :=
  TauCeti.Probability.gaussianPDFReal_zero_neg _ u

/-- The stationary velocity density integrates to `1` on `ℝ` when `D, τ, \mathrm{Pe} > 0`. -/
theorem integral_maxwellBoltzmannPDF {D τ pe : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) :
    ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u = 1 := by
  have hv_ne : Real.toNNReal (D * pe ^ 2 / τ) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    positivity
  simpa only [maxwellBoltzmannPDF_apply] using integral_gaussianPDFReal_eq_one 0 hv_ne

/-- Identification of the AOUP velocity process
`\tau \dot{v}_t = -v_t + \mathrm{Pe}\sqrt{2D}\,\xi_t` with `ornsteinUhlenbeckVar`. -/
theorem ornsteinUhlenbeckVar_aoup {D τ pe t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (ht : 0 ≤ t) :
    (ornsteinUhlenbeckVar (1 / τ) (pe * √(2 * D) / τ) t : ℝ) =
      (D / τ) * pe ^ 2 * (1 - Real.exp (-2 * t / τ)) := by
  rw [coe_ornsteinUhlenbeckVar (one_div_pos.mpr hτ) ht]
  have hsq : (pe * √(2 * D) / τ) ^ 2 = pe ^ 2 * (2 * D) / τ ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  rw [hsq]
  have hexp : -2 * (1 / τ) * t = -2 * t / τ := by ring
  rw [hexp]
  field_simp

/-- Identification of the AOUP stationary velocity measure with `ornsteinUhlenbeckStationaryMeasure`
for `\gamma = 1/\tau` and `\sigma = \mathrm{Pe}\sqrt{2D}/\tau`. -/
theorem ornsteinUhlenbeckStationaryMeasure_aoup {D τ pe : ℝ} (hD : 0 < D) (hτ : 0 < τ) :
    ornsteinUhlenbeckStationaryMeasure (1 / τ) 0 (pe * √(2 * D) / τ) =
      gaussianReal 0 (Real.toNNReal (D * pe ^ 2 / τ)) := by
  rw [ornsteinUhlenbeckStationaryMeasure_def]
  congr 2
  have hsq : (pe * √(2 * D) / τ) ^ 2 = pe ^ 2 * (2 * D) / τ ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  rw [hsq]
  field_simp

/-! ### Time-dependent scaling parameters and variances -/

/-- Velocity-memory drift coefficient `a_t = \mathrm{Pe}\sqrt{D\tau}(1 - e^{-t/\tau})`. -/
def driftCoeff (D τ pe t : ℝ) : ℝ :=
  pe * √(D * τ) * (1 - Real.exp (-t / τ))

@[simp]
theorem driftCoeff_apply (D τ pe t : ℝ) :
    driftCoeff D τ pe t = pe * √(D * τ) * (1 - Real.exp (-t / τ)) := (rfl)

/-- Mean position `b_t = y + u \tau (1 - e^{-t/\tau})` at time `t` starting from `(y, u)`. -/
def meanPos (τ y u t : ℝ) : ℝ :=
  y + u * τ * (1 - Real.exp (-t / τ))

@[simp]
theorem meanPos_apply (τ y u t : ℝ) :
    meanPos τ y u t = y + u * τ * (1 - Real.exp (-t / τ)) := (rfl)

/-- Velocity-averaged mean-square displacement
`\tilde{\sigma}_t^2 = 2Dt(1 + \mathrm{Pe}^2) - 2D\tau\mathrm{Pe}^2(1 - e^{-t/\tau})`. -/
def annealedVar (D τ pe t : ℝ) : ℝ :=
  2 * D * t * (1 + pe ^ 2) - 2 * D * τ * pe ^ 2 * (1 - Real.exp (-t / τ))

@[simp]
theorem annealedVar_apply (D τ pe t : ℝ) :
    annealedVar D τ pe t =
      2 * D * t * (1 + pe ^ 2) - 2 * D * τ * pe ^ 2 * (1 - Real.exp (-t / τ)) := (rfl)

/-- Fixed-initial-velocity mean-square displacement `\sigma_t^2 = \tilde{\sigma}_t^2 - a_t^2`. -/
def quenchedVar (D τ pe t : ℝ) : ℝ :=
  annealedVar D τ pe t - (driftCoeff D τ pe t) ^ 2

@[simp]
theorem quenchedVar_apply (D τ pe t : ℝ) :
    quenchedVar D τ pe t = annealedVar D τ pe t - (driftCoeff D τ pe t) ^ 2 := (rfl)

/-- Velocity-averaged root-mean-square displacement
`\tilde{\sigma}_t = \sqrt{\tilde{\sigma}_t^2}`. -/
def annealedStd (D τ pe t : ℝ) : ℝ :=
  √(annealedVar D τ pe t)

@[simp]
theorem annealedStd_apply (D τ pe t : ℝ) :
    annealedStd D τ pe t = √(annealedVar D τ pe t) := (rfl)

/-- Fixed-initial-velocity root-mean-square displacement `\sigma_t = \sqrt{\sigma_t^2}`. -/
def quenchedStd (D τ pe t : ℝ) : ℝ :=
  √(quenchedVar D τ pe t)

@[simp]
theorem quenchedStd_apply (D τ pe t : ℝ) :
    quenchedStd D τ pe t = √(quenchedVar D τ pe t) := (rfl)

/-- Density prefactor `\Gamma_{ab} = (\rho_a + \rho_b) / \sqrt{8\pi}` in two-time correlations. -/
def correlationPrefactor (ρa ρb : ℝ) : ℝ :=
  (ρa + ρb) / √(8 * π)

@[simp]
theorem correlationPrefactor_apply (ρa ρb : ℝ) :
    correlationPrefactor ρa ρb = (ρa + ρb) / √(8 * π) := (rfl)

/-- Expanded exponential formula for `\sigma_t^2` when `D > 0` and `τ > 0`. -/
theorem quenchedVar_eq {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe t : ℝ) :
    quenchedVar D τ pe t =
      2 * D * t +
        D * pe ^ 2 * (2 * t - 3 * τ + 4 * τ * Real.exp (-t / τ) - τ * Real.exp (-2 * t / τ)) := by
  simp only [quenchedVar_apply, annealedVar_apply, driftCoeff_apply]
  have hsq : (pe * √(D * τ) * (1 - Real.exp (-t / τ))) ^ 2 =
      D * τ * pe ^ 2 * (1 - Real.exp (-t / τ)) ^ 2 := by
    calc
      (pe * √(D * τ) * (1 - Real.exp (-t / τ))) ^ 2
        = pe ^ 2 * (√(D * τ)) ^ 2 * (1 - Real.exp (-t / τ)) ^ 2 := by ring
      _ = pe ^ 2 * (D * τ) * (1 - Real.exp (-t / τ)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
      _ = D * τ * pe ^ 2 * (1 - Real.exp (-t / τ)) ^ 2 := by ring
  have hexp : Real.exp (-2 * t / τ) = (Real.exp (-t / τ)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hsq, hexp]
  ring

private lemma active_kernel_pos {s : ℝ} (hs : 0 < s) :
    0 < 2 * s - 3 + 4 * Real.exp (-s) - Real.exp (-2 * s) := by
  let f : ℝ → ℝ := fun x => 2 * x - 3 + 4 * Real.exp (-x) - Real.exp (-2 * x)
  have hf0 : f 0 = 0 := by
    dsimp [f]
    norm_num
  have hderiv : ∀ x : ℝ, HasDerivAt f (2 * (1 - Real.exp (-x)) ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ => 2 * u - 3) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const (3 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ => 4 * Real.exp (-u)) (4 * (Real.exp (-x) * -1)) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul 4
    have h3 : HasDerivAt (fun u : ℝ => Real.exp (-2 * u)) (Real.exp (-2 * x) * -2) x := by
      have hlin : HasDerivAt (fun u : ℝ => -2 * u) (-2) x := by
        simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
      exact (Real.hasDerivAt_exp (-2 * x)).comp x hlin
    have htot := (h1.add h2).sub h3
    convert htot using 1
    have hexp : Real.exp (-2 * x) = (Real.exp (-x)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp]
    ring
  have hmono : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    rw [(hderiv x).deriv]
    have hne : 1 - Real.exp (-x) ≠ 0 := by
      have hlt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hsq : 0 < (1 - Real.exp (-x)) ^ 2 := sq_pos_of_ne_zero hne
    positivity
  have hlt := hmono (le_refl 0) hs.le hs
  rwa [hf0] at hlt

/-- Strict positivity `\sigma_t^2 > 0` for all `t > 0` when `D > 0` and `τ > 0`. -/
theorem quenchedVar_pos {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) (ht : 0 < t) :
    0 < quenchedVar D τ pe t := by
  rw [quenchedVar_eq hD hτ]
  have hs : 0 < t / τ := div_pos ht hτ
  have hk := active_kernel_pos hs
  have hrew : 2 * t - 3 * τ + 4 * τ * Real.exp (-t / τ) - τ * Real.exp (-2 * t / τ) =
      τ * (2 * (t / τ) - 3 + 4 * Real.exp (-(t / τ)) - Real.exp (-2 * (t / τ))) := by
    have h1 : -(t / τ) = -t / τ := by ring
    have h2 : -2 * (t / τ) = -2 * t / τ := by ring
    rw [h1, h2]
    field_simp
  rw [hrew]
  have hnonneg : 0 ≤ D * pe ^ 2 *
      (τ * (2 * (t / τ) - 3 + 4 * Real.exp (-(t / τ)) - Real.exp (-2 * (t / τ)))) := by
    positivity
  linarith [mul_pos (mul_pos two_pos hD) ht]

/-- Strict positivity `a_t > 0` for `D, τ, \mathrm{Pe}, t > 0`. -/
theorem driftCoeff_pos {D τ pe t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (ht : 0 < t) :
    0 < driftCoeff D τ pe t := by
  rw [driftCoeff_apply]
  have hexp : Real.exp (-t / τ) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hτ)
  have h1 : 0 < 1 - Real.exp (-t / τ) := sub_pos.mpr hexp
  positivity

/-- Strict inequality `\sigma_t^2 < \tilde{\sigma}_t^2` for `D, τ, \mathrm{Pe}, t > 0`. -/
theorem quenchedVar_lt_annealedVar {D τ pe t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (ht : 0 < t) :
    quenchedVar D τ pe t < annealedVar D τ pe t := by
  rw [quenchedVar_apply]
  have ha := driftCoeff_pos hD hτ hpe ht
  linarith [sq_pos_of_pos ha]

/-- Strict positivity `\tilde{\sigma}_t^2 > 0` for all `t > 0` when `D > 0` and `τ > 0`. -/
theorem annealedVar_pos {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) (ht : 0 < t) :
    0 < annealedVar D τ pe t := by
  have hq := quenchedVar_pos hD hτ pe ht
  rw [quenchedVar_apply] at hq
  linarith [sq_nonneg (driftCoeff D τ pe t)]

/-- Strict positivity `\sigma_t > 0` for all `t > 0` when `D > 0` and `τ > 0`. -/
theorem quenchedStd_pos {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) (ht : 0 < t) :
    0 < quenchedStd D τ pe t :=
  Real.sqrt_pos.mpr (quenchedVar_pos hD hτ pe ht)

/-- Strict positivity `\tilde{\sigma}_t > 0` for all `t > 0` when `D > 0` and `τ > 0`. -/
theorem annealedStd_pos {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) (ht : 0 < t) :
    0 < annealedStd D τ pe t :=
  Real.sqrt_pos.mpr (annealedVar_pos hD hτ pe ht)

/-- Strict ordering `\sigma_t < \tilde{\sigma}_t` for `D, τ, \mathrm{Pe}, t > 0`. -/
theorem quenchedStd_lt_annealedStd {D τ pe t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (ht : 0 < t) :
    quenchedStd D τ pe t < annealedStd D τ pe t :=
  Real.sqrt_lt_sqrt (quenchedVar_pos hD hτ pe ht).le
    (quenchedVar_lt_annealedVar hD hτ hpe ht)

/-! ### Single-particle propagators and single-time CGFs -/

/-- Phase-space auxiliary time scale `\theta_t = \tau \tanh(t / (2\tau))`. -/
def phaseSpaceTheta (τ t : ℝ) : ℝ :=
  τ * Real.tanh (t / (2 * τ))

@[simp]
theorem phaseSpaceTheta_apply (τ t : ℝ) :
    phaseSpaceTheta τ t = τ * Real.tanh (t / (2 * τ)) := (rfl)

/-- Phase-space conditional position variance
`\beta_t^2 = 2Dt(1+\mathrm{Pe}^2) - 4D\theta_t\mathrm{Pe}^2`. -/
def phaseSpacePosVar (D τ pe t : ℝ) : ℝ :=
  2 * D * t * (1 + pe ^ 2) - 4 * D * phaseSpaceTheta τ t * pe ^ 2

@[simp]
theorem phaseSpacePosVar_apply (D τ pe t : ℝ) :
    phaseSpacePosVar D τ pe t =
      2 * D * t * (1 + pe ^ 2) - 4 * D * phaseSpaceTheta τ t * pe ^ 2 := (rfl)

/-- Phase-space velocity variance `\omega_t^2 = \frac{D}{\tau}\mathrm{Pe}^2(1 - e^{-2t/\tau})`. -/
def phaseSpaceVelVar (D τ pe t : ℝ) : ℝ :=
  (D / τ) * pe ^ 2 * (1 - Real.exp (-2 * t / τ))

@[simp]
theorem phaseSpaceVelVar_apply (D τ pe t : ℝ) :
    phaseSpaceVelVar D τ pe t =
      (D / τ) * pe ^ 2 * (1 - Real.exp (-2 * t / τ)) := (rfl)

/-- Joint phase-space propagator `g_t(x, v \mid y, u)` of a single AOUP. -/
def phaseSpacePropagator (D τ pe t y u x v : ℝ) : ℝ :=
  gaussianPDFReal (y + (u + v) * phaseSpaceTheta τ t)
    (Real.toNNReal (phaseSpacePosVar D τ pe t)) x *
    gaussianPDFReal (u * Real.exp (-t / τ)) (Real.toNNReal (phaseSpaceVelVar D τ pe t)) v

@[simp]
theorem phaseSpacePropagator_apply (D τ pe t y u x v : ℝ) :
    phaseSpacePropagator D τ pe t y u x v =
      gaussianPDFReal (y + (u + v) * phaseSpaceTheta τ t)
        (Real.toNNReal (phaseSpacePosVar D τ pe t)) x *
      gaussianPDFReal (u * Real.exp (-t / τ)) (Real.toNNReal (phaseSpaceVelVar D τ pe t)) v := (rfl)

/-- Single-particle position propagator `g_t(x \mid y, u) = \mathcal{N}(b_t, \sigma_t^2)(x)`. -/
def quenchedPropagator (D τ pe t y u x : ℝ) : ℝ :=
  gaussianPDFReal (meanPos τ y u t) (Real.toNNReal (quenchedVar D τ pe t)) x

@[simp]
theorem quenchedPropagator_apply (D τ pe t y u x : ℝ) :
    quenchedPropagator D τ pe t y u x =
      gaussianPDFReal (meanPos τ y u t) (Real.toNNReal (quenchedVar D τ pe t)) x := (rfl)

/-- Initial-velocity-averaged position propagator
`\tilde{g}_t(x \mid y) = \mathcal{N}(y, \tilde{\sigma}_t^2)(x)`. -/
def annealedPropagator (D τ pe t y x : ℝ) : ℝ :=
  gaussianPDFReal y (Real.toNNReal (annealedVar D τ pe t)) x

@[simp]
theorem annealedPropagator_apply (D τ pe t y x : ℝ) :
    annealedPropagator D τ pe t y x =
      gaussianPDFReal y (Real.toNNReal (annealedVar D τ pe t)) x := (rfl)

/-- Step-function domain-wall density profile `\rho(y) = \rho_a` for `y \le 0` and `\rho_b`
for `y > 0`. -/
def domainWallDensity (ρa ρb y : ℝ) : ℝ :=
  if y ≤ 0 then ρa else ρb

@[simp]
theorem domainWallDensity_of_nonpos {ρa ρb y : ℝ} (hy : y ≤ 0) :
    domainWallDensity ρa ρb y = ρa :=
  ite_eq_left hy

@[simp]
theorem domainWallDensity_of_pos {ρa ρb y : ℝ} (hy : 0 < y) :
    domainWallDensity ρa ρb y = ρb :=
  ite_eq_right (not_le.mpr hy)

theorem domainWallDensity_def (ρa ρb y : ℝ) :
    domainWallDensity ρa ρb y = if y ≤ 0 then ρa else ρb := (rfl)

theorem measurable_domainWallDensity (ρa ρb : ℝ) :
    Measurable (fun y : ℝ => domainWallDensity ρa ρb y) := by
  simp_rw [domainWallDensity_def]
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    measurable_const measurable_const

/-- Single-particle current generating factor `F_t(\lambda, y, u)` for a particle starting at
position `y` with initial velocity `u`. -/
def singleParticleFactor (D τ pe t lam y u : ℝ) : ℝ :=
  if y ≤ 0 then
    1 + (Real.exp lam - 1) * ∫ x in Ioi (0 : ℝ), quenchedPropagator D τ pe t y u x
  else
    1 + (Real.exp (-lam) - 1) * ∫ x in Iic (0 : ℝ), quenchedPropagator D τ pe t y u x

theorem singleParticleFactor_def (D τ pe t lam y u : ℝ) :
    singleParticleFactor D τ pe t lam y u =
      if y ≤ 0 then
        1 + (Real.exp lam - 1) * ∫ x in Ioi (0 : ℝ), quenchedPropagator D τ pe t y u x
      else
        1 + (Real.exp (-lam) - 1) * ∫ x in Iic (0 : ℝ), quenchedPropagator D τ pe t y u x := (rfl)

@[simp]
theorem singleParticleFactor_of_nonpos {D τ pe t lam y u : ℝ} (hy : y ≤ 0) :
    singleParticleFactor D τ pe t lam y u =
      1 + (Real.exp lam - 1) * ∫ x in Ioi (0 : ℝ), quenchedPropagator D τ pe t y u x :=
  ite_eq_left hy

@[simp]
theorem singleParticleFactor_of_pos {D τ pe t lam y u : ℝ} (hy : 0 < y) :
    singleParticleFactor D τ pe t lam y u =
      1 + (Real.exp (-lam) - 1) * ∫ x in Iic (0 : ℝ), quenchedPropagator D τ pe t y u x :=
  ite_eq_right (not_le.mpr hy)

/-- Velocity-averaged single-particle current generating factor `F_t(\lambda, y)`. -/
def annealedParticleFactor (D τ pe t lam y : ℝ) : ℝ :=
  if y ≤ 0 then
    1 + (Real.exp lam - 1) * ∫ x in Ioi (0 : ℝ), annealedPropagator D τ pe t y x
  else
    1 + (Real.exp (-lam) - 1) * ∫ x in Iic (0 : ℝ), annealedPropagator D τ pe t y x

theorem annealedParticleFactor_def (D τ pe t lam y : ℝ) :
    annealedParticleFactor D τ pe t lam y =
      if y ≤ 0 then
        1 + (Real.exp lam - 1) * ∫ x in Ioi (0 : ℝ), annealedPropagator D τ pe t y x
      else
        1 + (Real.exp (-lam) - 1) * ∫ x in Iic (0 : ℝ), annealedPropagator D τ pe t y x := (rfl)

@[simp]
theorem annealedParticleFactor_of_nonpos {D τ pe t lam y : ℝ} (hy : y ≤ 0) :
    annealedParticleFactor D τ pe t lam y =
      1 + (Real.exp lam - 1) * ∫ x in Ioi (0 : ℝ), annealedPropagator D τ pe t y x :=
  ite_eq_left hy

@[simp]
theorem annealedParticleFactor_of_pos {D τ pe t lam y : ℝ} (hy : 0 < y) :
    annealedParticleFactor D τ pe t lam y =
      1 + (Real.exp (-lam) - 1) * ∫ x in Iic (0 : ℝ), annealedPropagator D τ pe t y x :=
  ite_eq_right (not_le.mpr hy)

/-- Single-time CGF `\mu_{\mathrm{an},\mathrm{an}}(\lambda)` in the annealed-position,
annealed-velocity ensemble. -/
def cgfAnAn (D τ pe ρa ρb t lam : ℝ) : ℝ :=
  ∫ y : ℝ, domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t lam y - 1)

@[simp]
theorem cgfAnAn_apply (D τ pe ρa ρb t lam : ℝ) :
    cgfAnAn D τ pe ρa ρb t lam =
      ∫ y : ℝ, domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t lam y - 1) := (rfl)

/-- Single-time CGF `\mu_{\mathrm{an},\mathrm{qu}}(\lambda)` in the annealed-position,
quenched-velocity ensemble. -/
def cgfAnQu (D τ pe ρa ρb t lam : ℝ) : ℝ :=
  ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
    ∫ y : ℝ, domainWallDensity ρa ρb y * (singleParticleFactor D τ pe t lam y u - 1)

@[simp]
theorem cgfAnQu_apply (D τ pe ρa ρb t lam : ℝ) :
    cgfAnQu D τ pe ρa ρb t lam =
      ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        ∫ y : ℝ, domainWallDensity ρa ρb y * (singleParticleFactor D τ pe t lam y u - 1) := (rfl)

/-- Single-time CGF `\mu_{\mathrm{qu},\mathrm{an}}(\lambda)` in the quenched-position,
annealed-velocity ensemble. -/
def cgfQuAn (D τ pe ρa ρb t lam : ℝ) : ℝ :=
  ∫ y : ℝ, domainWallDensity ρa ρb y * Real.log (annealedParticleFactor D τ pe t lam y)

@[simp]
theorem cgfQuAn_apply (D τ pe ρa ρb t lam : ℝ) :
    cgfQuAn D τ pe ρa ρb t lam =
      ∫ y : ℝ, domainWallDensity ρa ρb y * Real.log (annealedParticleFactor D τ pe t lam y) := (rfl)

/-- Single-time CGF `\mu_{\mathrm{qu},\mathrm{qu}}(\lambda)` in the quenched-position,
quenched-velocity ensemble. -/
def cgfQuQu (D τ pe ρa ρb t lam : ℝ) : ℝ :=
  ∫ y : ℝ, domainWallDensity ρa ρb y *
    ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * Real.log (singleParticleFactor D τ pe t lam y u)

@[simp]
theorem cgfQuQu_apply (D τ pe ρa ρb t lam : ℝ) :
    cgfQuQu D τ pe ρa ρb t lam =
      ∫ y : ℝ, domainWallDensity ρa ρb y *
        ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
          Real.log (singleParticleFactor D τ pe t lam y u) := (rfl)

/-- Single-time CGF `\mu_{\mathrm{qu},0}(\lambda)` in the quenched-position, zero-velocity
(`u = 0`) ensemble. -/
def cgfQuZero (D τ pe ρa ρb t lam : ℝ) : ℝ :=
  ∫ y : ℝ, domainWallDensity ρa ρb y * Real.log (singleParticleFactor D τ pe t lam y 0)

@[simp]
theorem cgfQuZero_apply (D τ pe ρa ρb t lam : ℝ) :
    cgfQuZero D τ pe ρa ρb t lam =
      ∫ y : ℝ, domainWallDensity ρa ρb y * Real.log (singleParticleFactor D τ pe t lam y 0) := (rfl)

/-! ### Two-time covariances, propagators, and generating functions -/

/-- Off-diagonal element `\Sigma_{1,2} = \sigma_{t_1}^2 + a_{t_1}^2 (1 - e^{-(t_2 - t_1)/\tau})`
of the fixed-initial-velocity two-time position covariance matrix. -/
def quenchedCov12 (D τ pe t1 t2 : ℝ) : ℝ :=
  quenchedVar D τ pe t1 + (driftCoeff D τ pe t1) ^ 2 * (1 - Real.exp (-(t2 - t1) / τ))

@[simp]
theorem quenchedCov12_apply (D τ pe t1 t2 : ℝ) :
    quenchedCov12 D τ pe t1 t2 =
      quenchedVar D τ pe t1 +
        (driftCoeff D τ pe t1) ^ 2 * (1 - Real.exp (-(t2 - t1) / τ)) := (rfl)

/-- Off-diagonal element
`\tilde{\Sigma}_{1,2} = \frac{1}{2}(\tilde{\sigma}_{t_1}^2 + \tilde{\sigma}_{t_2}^2`
`- \tilde{\sigma}_{t_2 - t_1}^2)` of the velocity-averaged two-time position covariance matrix. -/
def annealedCov12 (D τ pe t1 t2 : ℝ) : ℝ :=
  (annealedVar D τ pe t1 + annealedVar D τ pe t2 - annealedVar D τ pe (t2 - t1)) / 2

@[simp]
theorem annealedCov12_apply (D τ pe t1 t2 : ℝ) :
    annealedCov12 D τ pe t1 t2 =
      (annealedVar D τ pe t1 + annealedVar D τ pe t2 - annealedVar D τ pe (t2 - t1)) / 2 := (rfl)

/-- Two-time correlation coefficient `R = \Sigma_{1,2} / (\sigma_{t_1} \sigma_{t_2})` for fixed
initial velocity. -/
def quenchedCorrCoeff (D τ pe t1 t2 : ℝ) : ℝ :=
  quenchedCov12 D τ pe t1 t2 / (quenchedStd D τ pe t1 * quenchedStd D τ pe t2)

@[simp]
theorem quenchedCorrCoeff_apply (D τ pe t1 t2 : ℝ) :
    quenchedCorrCoeff D τ pe t1 t2 =
      quenchedCov12 D τ pe t1 t2 / (quenchedStd D τ pe t1 * quenchedStd D τ pe t2) := (rfl)

/-- Two-time correlation coefficient
`\tilde{R} = \tilde{\Sigma}_{1,2} / (\tilde{\sigma}_{t_1} \tilde{\sigma}_{t_2})`
for velocity-averaged initial states. -/
def annealedCorrCoeff (D τ pe t1 t2 : ℝ) : ℝ :=
  annealedCov12 D τ pe t1 t2 / (annealedStd D τ pe t1 * annealedStd D τ pe t2)

@[simp]
theorem annealedCorrCoeff_apply (D τ pe t1 t2 : ℝ) :
    annealedCorrCoeff D τ pe t1 t2 =
      annealedCov12 D τ pe t1 t2 / (annealedStd D τ pe t1 * annealedStd D τ pe t2) := (rfl)

/-- Bivariate Gaussian two-time position propagator `g_{(t_1, t_2)}((x_1, x_2) \mid y, u)`
for a single AOUP with fixed initial velocity `u`. -/
def twoTimeQuenchedPropagator (D τ pe t1 t2 y u x1 x2 : ℝ) : ℝ :=
  bivariateStdGaussianPDF
    ((x1 - meanPos τ y u t1) / quenchedStd D τ pe t1)
    ((x2 - meanPos τ y u t2) / quenchedStd D τ pe t2)
    (quenchedCorrCoeff D τ pe t1 t2) /
    (quenchedStd D τ pe t1 * quenchedStd D τ pe t2)

@[simp]
theorem twoTimeQuenchedPropagator_apply (D τ pe t1 t2 y u x1 x2 : ℝ) :
    twoTimeQuenchedPropagator D τ pe t1 t2 y u x1 x2 =
      bivariateStdGaussianPDF
        ((x1 - meanPos τ y u t1) / quenchedStd D τ pe t1)
        ((x2 - meanPos τ y u t2) / quenchedStd D τ pe t2)
        (quenchedCorrCoeff D τ pe t1 t2) /
        (quenchedStd D τ pe t1 * quenchedStd D τ pe t2) := (rfl)

/-- Bivariate Gaussian two-time velocity-averaged propagator
`\tilde{g}_{(t_1, t_2)}((x_1, x_2) \mid y)`. -/
def twoTimeAnnealedPropagator (D τ pe t1 t2 y x1 x2 : ℝ) : ℝ :=
  bivariateStdGaussianPDF
    ((x1 - y) / annealedStd D τ pe t1)
    ((x2 - y) / annealedStd D τ pe t2)
    (annealedCorrCoeff D τ pe t1 t2) /
    (annealedStd D τ pe t1 * annealedStd D τ pe t2)

@[simp]
theorem twoTimeAnnealedPropagator_apply (D τ pe t1 t2 y x1 x2 : ℝ) :
    twoTimeAnnealedPropagator D τ pe t1 t2 y x1 x2 =
      bivariateStdGaussianPDF
        ((x1 - y) / annealedStd D τ pe t1)
        ((x2 - y) / annealedStd D τ pe t2)
        (annealedCorrCoeff D τ pe t1 t2) /
        (annealedStd D τ pe t1 * annealedStd D τ pe t2) := (rfl)

/-- Two-time single-particle current generating factor
`F_{(t_1, t_2)}((\lambda_1, \lambda_2), y, u)`. -/
def twoTimeParticleFactor (D τ pe t1 t2 lam1 lam2 y u : ℝ) : ℝ :=
  if y ≤ 0 then
    -1 + singleParticleFactor D τ pe t1 lam1 y u + singleParticleFactor D τ pe t2 lam2 y u +
      (Real.exp lam1 - 1) * (Real.exp lam2 - 1) *
        ∫ x1 in Ioi (0 : ℝ), ∫ x2 in Ioi (0 : ℝ),
          twoTimeQuenchedPropagator D τ pe t1 t2 y u x1 x2
  else
    -1 + singleParticleFactor D τ pe t1 lam1 y u + singleParticleFactor D τ pe t2 lam2 y u +
      (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) *
        ∫ x1 in Iic (0 : ℝ), ∫ x2 in Iic (0 : ℝ),
          twoTimeQuenchedPropagator D τ pe t1 t2 y u x1 x2

@[simp]
theorem twoTimeParticleFactor_of_nonpos {D τ pe t1 t2 lam1 lam2 y u : ℝ} (hy : y ≤ 0) :
    twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u =
      -1 + singleParticleFactor D τ pe t1 lam1 y u + singleParticleFactor D τ pe t2 lam2 y u +
        (Real.exp lam1 - 1) * (Real.exp lam2 - 1) *
          ∫ x1 in Ioi (0 : ℝ), ∫ x2 in Ioi (0 : ℝ),
            twoTimeQuenchedPropagator D τ pe t1 t2 y u x1 x2 :=
  ite_eq_left hy

@[simp]
theorem twoTimeParticleFactor_of_pos {D τ pe t1 t2 lam1 lam2 y u : ℝ} (hy : 0 < y) :
    twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u =
      -1 + singleParticleFactor D τ pe t1 lam1 y u + singleParticleFactor D τ pe t2 lam2 y u +
        (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) *
          ∫ x1 in Iic (0 : ℝ), ∫ x2 in Iic (0 : ℝ),
            twoTimeQuenchedPropagator D τ pe t1 t2 y u x1 x2 :=
  ite_eq_right (not_le.mpr hy)

/-- Velocity-averaged two-time single-particle current generating factor
`F_{(t_1, t_2)}(\boldsymbol{\lambda}, y)`. -/
def twoTimeAnnealedFactor (D τ pe t1 t2 lam1 lam2 y : ℝ) : ℝ :=
  if y ≤ 0 then
    -1 + annealedParticleFactor D τ pe t1 lam1 y + annealedParticleFactor D τ pe t2 lam2 y +
      (Real.exp lam1 - 1) * (Real.exp lam2 - 1) *
        ∫ x1 in Ioi (0 : ℝ), ∫ x2 in Ioi (0 : ℝ),
          twoTimeAnnealedPropagator D τ pe t1 t2 y x1 x2
  else
    -1 + annealedParticleFactor D τ pe t1 lam1 y + annealedParticleFactor D τ pe t2 lam2 y +
      (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) *
        ∫ x1 in Iic (0 : ℝ), ∫ x2 in Iic (0 : ℝ),
          twoTimeAnnealedPropagator D τ pe t1 t2 y x1 x2

@[simp]
theorem twoTimeAnnealedFactor_of_nonpos {D τ pe t1 t2 lam1 lam2 y : ℝ} (hy : y ≤ 0) :
    twoTimeAnnealedFactor D τ pe t1 t2 lam1 lam2 y =
      -1 + annealedParticleFactor D τ pe t1 lam1 y + annealedParticleFactor D τ pe t2 lam2 y +
        (Real.exp lam1 - 1) * (Real.exp lam2 - 1) *
          ∫ x1 in Ioi (0 : ℝ), ∫ x2 in Ioi (0 : ℝ),
            twoTimeAnnealedPropagator D τ pe t1 t2 y x1 x2 :=
  ite_eq_left hy

@[simp]
theorem twoTimeAnnealedFactor_of_pos {D τ pe t1 t2 lam1 lam2 y : ℝ} (hy : 0 < y) :
    twoTimeAnnealedFactor D τ pe t1 t2 lam1 lam2 y =
      -1 + annealedParticleFactor D τ pe t1 lam1 y + annealedParticleFactor D τ pe t2 lam2 y +
        (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) *
          ∫ x1 in Iic (0 : ℝ), ∫ x2 in Iic (0 : ℝ),
            twoTimeAnnealedPropagator D τ pe t1 t2 y x1 x2 :=
  ite_eq_right (not_le.mpr hy)

/-- Two-time CGF `\mu_{\mathrm{an},\mathrm{an}}(\lambda_1, \lambda_2)`. -/
def twoTimeCgfAnAn (D τ pe ρa ρb t1 t2 lam1 lam2 : ℝ) : ℝ :=
  ∫ y : ℝ, domainWallDensity ρa ρb y * (twoTimeAnnealedFactor D τ pe t1 t2 lam1 lam2 y - 1)

@[simp]
theorem twoTimeCgfAnAn_apply (D τ pe ρa ρb t1 t2 lam1 lam2 : ℝ) :
    twoTimeCgfAnAn D τ pe ρa ρb t1 t2 lam1 lam2 =
      ∫ y : ℝ, domainWallDensity ρa ρb y *
        (twoTimeAnnealedFactor D τ pe t1 t2 lam1 lam2 y - 1) := (rfl)

/-- Two-time CGF `\mu_{\mathrm{an},\mathrm{qu}}(\lambda_1, \lambda_2)`. -/
def twoTimeCgfAnQu (D τ pe ρa ρb t1 t2 lam1 lam2 : ℝ) : ℝ :=
  ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
    ∫ y : ℝ, domainWallDensity ρa ρb y * (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u - 1)

@[simp]
theorem twoTimeCgfAnQu_apply (D τ pe ρa ρb t1 t2 lam1 lam2 : ℝ) :
    twoTimeCgfAnQu D τ pe ρa ρb t1 t2 lam1 lam2 =
      ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        ∫ y : ℝ, domainWallDensity ρa ρb y *
          (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u - 1) := (rfl)

/-- Two-time CGF `\mu_{\mathrm{qu},\mathrm{an}}(\lambda_1, \lambda_2)`. -/
def twoTimeCgfQuAn (D τ pe ρa ρb t1 t2 lam1 lam2 : ℝ) : ℝ :=
  ∫ y : ℝ, domainWallDensity ρa ρb y * Real.log (twoTimeAnnealedFactor D τ pe t1 t2 lam1 lam2 y)

@[simp]
theorem twoTimeCgfQuAn_apply (D τ pe ρa ρb t1 t2 lam1 lam2 : ℝ) :
    twoTimeCgfQuAn D τ pe ρa ρb t1 t2 lam1 lam2 =
      ∫ y : ℝ, domainWallDensity ρa ρb y *
        Real.log (twoTimeAnnealedFactor D τ pe t1 t2 lam1 lam2 y) := (rfl)

/-- Two-time CGF `\mu_{\mathrm{qu},\mathrm{qu}}(\lambda_1, \lambda_2)`. -/
def twoTimeCgfQuQu (D τ pe ρa ρb t1 t2 lam1 lam2 : ℝ) : ℝ :=
  ∫ y : ℝ, domainWallDensity ρa ρb y *
    ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
      Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u)

@[simp]
theorem twoTimeCgfQuQu_apply (D τ pe ρa ρb t1 t2 lam1 lam2 : ℝ) :
    twoTimeCgfQuQu D τ pe ρa ρb t1 t2 lam1 lam2 =
      ∫ y : ℝ, domainWallDensity ρa ρb y *
        ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
          Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u) := (rfl)

/-- Two-time CGF `\mu_{\mathrm{qu},0}(\lambda_1, \lambda_2)` for zero initial velocity (`u = 0`). -/
def twoTimeCgfQuZero (D τ pe ρa ρb t1 t2 lam1 lam2 : ℝ) : ℝ :=
  ∫ y : ℝ, domainWallDensity ρa ρb y *
    Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y 0)

@[simp]
theorem twoTimeCgfQuZero_apply (D τ pe ρa ρb t1 t2 lam1 lam2 : ℝ) :
    twoTimeCgfQuZero D τ pe ρa ρb t1 t2 lam1 lam2 =
      ∫ y : ℝ, domainWallDensity ρa ρb y *
        Real.log (twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y 0) := (rfl)

end Papers.arxiv_2608_25916
