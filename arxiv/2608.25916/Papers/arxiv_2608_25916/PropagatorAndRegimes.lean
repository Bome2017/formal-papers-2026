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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2608_25916.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Moments.Variance

/-!
# Single-Particle AOUP Propagator Marginalizations and Dynamical Scaling Regimes

This module proves the phase-space marginalization identities, stationary relaxation,
normalization, mean-square displacement formulas, non-asymptotic Taylor remainder bounds, and
short-, intermediate-, and long-time scaling regimes for a single active Ornstein–Uhlenbeck
particle (AOUP).

## Main declarations

* `phaseSpacePosVar_pos`, `phaseSpaceVelVar_pos`, `phaseSpacePosVar_add_mul_phaseSpaceVelVar`,
  `meanPos_eq_phaseSpaceTheta` — strict positivity and algebraic identities relating
  `(\beta_t^2, \theta_t, \omega_t^2)` to `(\sigma_t^2, b_t)`.
* `integral_phaseSpacePropagator_vel`, `integral_phaseSpacePropagator_pos`,
  `tendsto_phaseSpaceVelocity_atTop`, `integral_maxwellBoltzmann_mul_quenchedPropagator` —
  marginalization of the joint phase-space propagator over final velocity and final position,
  relaxation of the velocity marginal to `maxwellBoltzmannPDF`, and initial-velocity averaging.
* `integral_quenchedPropagator`, `integral_annealedPropagator`,
  `msd_quenchedPropagator_zero_vel`, `msd_annealedPropagator` — normalization and mean-square
  displacement identities for `\sigma_t^2` and `\tilde{\sigma}_t^2`.
* `annealedVar_sub_diffusive_bound`, `quenchedVar_sub_diffusive_bound` — global Taylor remainder
  bounds for `\tilde{\sigma}_t^2` and `\sigma_t^2` on `[0, \infty)`.
* `tendsto_annealedVar_div_shortTime`, `tendsto_quenchedVar_div_shortTime`,
  `tendsto_annealedVar_div_atTop`, `tendsto_quenchedVar_div_atTop`,
  `tendsto_annealedVar_intermediate`, `tendsto_quenchedVar_intermediate` — short-time
  (`t \to 0^+`), long-time (`t \to +\infty`), and intermediate active (`t^2` and `t^3`) scaling
  limits and asymptotic equivalences.

## Source correspondence

* `Main.tex` (`arXiv:2608.25916v1`), Section "Model" (`eq: langevin equation x`,
  `eq: langevin equation v`, `eq: Maxwell Boltzmann`), Section "Main results" (`eq: tilda_sigma`,
  `eq: sigma`, and the three dynamical regimes discussion), and Section "Derivation"
  (`eq: Single Particle Propagator`, `eq: tilde propagator`).
* `Supp_Mat.tex` (`arXiv:2608.25916v1`), Section "The AOUP Propagator" (`eq: Joint Propagator`,
  `eq: nu_t`, `eq: gamma_t`, `eq: kappa_t`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Asymptotics NNReal Topology

namespace Papers.arxiv_2608_25916

/-! ### Phase-space parameter positivity and algebraic identities -/

private lemma hasDerivAt_const_mul_pow (c : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun u : ℝ => c * u ^ n) (c * n * x ^ (n - 1)) x := by
  convert ((hasDerivAt_id x).pow n).const_mul c using 1
  · ext u; simp
  · simp; ring

private lemma hasDerivAt_exp_const_mul (c x : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (c * u)) (c * Real.exp (c * x)) x := by
  convert (Real.hasDerivAt_exp (c * x)).comp x ((hasDerivAt_id x).const_mul c) using 1
  · ext u; simp
  · simp; ring

private lemma tanh_eq_one_sub_exp_div (x : ℝ) :
    Real.tanh x = (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := by
  rw [Real.tanh_eq]
  have hexp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have hsum : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  have hsum2 : 1 + Real.exp (-2 * x) ≠ 0 := by positivity
  have hrew : Real.exp (-2 * x) = Real.exp (-x) / Real.exp x := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [hrew]; field_simp

private lemma tanh_lt_self {s : ℝ} (hs : 0 < s) : Real.tanh s < s := by
  rw [Real.tanh_eq, div_lt_iff₀ (by positivity)]
  let f : ℝ → ℝ := fun x => x * (Real.exp x + Real.exp (-x)) - (Real.exp x - Real.exp (-x))
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ x : ℝ, HasDerivAt f (x * (Real.exp x - Real.exp (-x))) x := fun x => by
    have he1 := Real.hasDerivAt_exp x
    have he2 := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    convert ((hasDerivAt_id x).mul (he1.add he2)).sub (he1.sub he2) using 1
    · ext u; simp [f]
    · dsimp only [id_eq, Pi.add_apply, Function.comp_apply]; ring
  have hmono : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ici, mem_Ioi] at hx; rw [(hderiv x).deriv]
    exact mul_pos hx (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
  have hlt := hmono (le_refl 0) hs.le hs
  rw [hf0] at hlt; dsimp [f] at hlt; linarith

/-- Exponential rational form `\theta_t = \tau (1 - e^{-t/\tau}) / (1 + e^{-t/\tau})` of the
phase-space auxiliary time scale for `\tau \ne 0`. -/
theorem phaseSpaceTheta_eq_exp {τ : ℝ} (hτ : τ ≠ 0) (t : ℝ) :
    phaseSpaceTheta τ t = τ * (1 - Real.exp (-t / τ)) / (1 + Real.exp (-t / τ)) := by
  rw [phaseSpaceTheta_apply, tanh_eq_one_sub_exp_div]
  have harg : -2 * (t / (2 * τ)) = -t / τ := by field_simp
  rw [harg, mul_div_assoc]

/-- Strict positivity `\theta_t > 0` for `\tau > 0` and `t > 0`. -/
theorem phaseSpaceTheta_pos {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t) :
    0 < phaseSpaceTheta τ t := by
  rw [phaseSpaceTheta_eq_exp hτ.ne']
  have hexp : Real.exp (-t / τ) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hτ)
  have hnum : 0 < 1 - Real.exp (-t / τ) := sub_pos.mpr hexp
  positivity

/-- Strict positivity `\beta_t^2 > 0` of the conditional phase-space position variance for all
`D > 0`, `\tau > 0`, `t > 0`, and arbitrary `\mathrm{Pe}`. -/
theorem phaseSpacePosVar_pos {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) (ht : 0 < t) :
    0 < phaseSpacePosVar D τ pe t := by
  rw [phaseSpacePosVar_apply, phaseSpaceTheta_apply]
  have hs : 0 < t / (2 * τ) := div_pos ht (by positivity)
  have hdiff : 0 ≤ t / (2 * τ) - Real.tanh (t / (2 * τ)) := (sub_pos.mpr (tanh_lt_self hs)).le
  have hrew : 2 * D * t * (1 + pe ^ 2) - 4 * D * (τ * Real.tanh (t / (2 * τ))) * pe ^ 2 =
      2 * D * t + 4 * D * τ * pe ^ 2 * (t / (2 * τ) - Real.tanh (t / (2 * τ))) := by
    field_simp; ring
  rw [hrew]
  have hnn : 0 ≤ 4 * D * τ * pe ^ 2 * (t / (2 * τ) - Real.tanh (t / (2 * τ))) := by positivity
  linarith [mul_pos (mul_pos two_pos hD) ht]

/-- Strict positivity `\omega_t^2 > 0` of the phase-space velocity variance for `D > 0`,
`\tau > 0`, `\mathrm{Pe} > 0`, and `t > 0`. -/
theorem phaseSpaceVelVar_pos {D τ pe t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (ht : 0 < t) :
    0 < phaseSpaceVelVar D τ pe t := by
  rw [phaseSpaceVelVar_apply]
  have hexp : Real.exp (-2 * t / τ) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hτ)
  have hsub : 0 < 1 - Real.exp (-2 * t / τ) := sub_pos.mpr hexp
  positivity

/-- Identification of `phaseSpaceVelVar` with `ornsteinUhlenbeckVar`. -/
theorem phaseSpaceVelVar_eq_ornsteinUhlenbeckVar {D τ pe t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (ht : 0 ≤ t) :
    phaseSpaceVelVar D τ pe t =
      (ornsteinUhlenbeckVar (1 / τ) (pe * √(2 * D) / τ) t : ℝ) := by
  rw [phaseSpaceVelVar_apply, ornsteinUhlenbeckVar_aoup hD hτ ht]

/-- Mean-position consistency identity `y + (u + u e^{-t/\tau}) \theta_t = b_t`. -/
theorem meanPos_eq_phaseSpaceTheta {τ : ℝ} (hτ : 0 < τ) (y u t : ℝ) :
    y + (u + u * Real.exp (-t / τ)) * phaseSpaceTheta τ t = meanPos τ y u t := by
  rw [phaseSpaceTheta_eq_exp hτ.ne', meanPos_apply]
  have hden : 1 + Real.exp (-t / τ) ≠ 0 := by positivity
  field_simp

/-- Conditional-to-marginal position variance identity
`\beta_t^2 + \theta_t^2 \omega_t^2 = \sigma_t^2`. -/
theorem phaseSpacePosVar_add_mul_phaseSpaceVelVar {D τ : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (pe t : ℝ) :
    phaseSpacePosVar D τ pe t + (phaseSpaceTheta τ t) ^ 2 * phaseSpaceVelVar D τ pe t =
      quenchedVar D τ pe t := by
  rw [phaseSpacePosVar_apply, phaseSpaceVelVar_apply, phaseSpaceTheta_eq_exp hτ.ne',
    quenchedVar_eq hD hτ]
  have hexp2 : Real.exp (-2 * t / τ) = (Real.exp (-t / τ)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hden : 1 + Real.exp (-t / τ) ≠ 0 := by positivity
  rw [hexp2]; field_simp; ring

/-- Marginal-to-annealed variance identity
`\sigma_t^2 + (\tau (1 - e^{-t/\tau}))^2 (D \mathrm{Pe}^2 / \tau) = \tilde{\sigma}_t^2`. -/
theorem quenchedVar_add_velVar_eq_annealedVar {D τ : ℝ}
    (hD : 0 ≤ D) (hτ : 0 < τ) (pe t : ℝ) :
    quenchedVar D τ pe t + (τ * (1 - Real.exp (-t / τ))) ^ 2 * (D * pe ^ 2 / τ) =
      annealedVar D τ pe t := by
  rw [quenchedVar_apply, driftCoeff_apply]
  have hsq : (pe * √(D * τ) * (1 - Real.exp (-t / τ))) ^ 2 =
      (τ * (1 - Real.exp (-t / τ))) ^ 2 * (D * pe ^ 2 / τ) := by
    have h1 : (pe * √(D * τ) * (1 - Real.exp (-t / τ))) ^ 2 =
        pe ^ 2 * (√(D * τ)) ^ 2 * (1 - Real.exp (-t / τ)) ^ 2 := by ring
    rw [h1, Real.sq_sqrt (mul_nonneg hD hτ.le)]; field_simp
  rw [hsq]; ring

/-! ### Gaussian conditioning identity and propagator marginalizations -/

private lemma gaussianPDFReal_mul_linear {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (m₁ m₂ θ x v : ℝ) :
    gaussianPDFReal (m₁ + θ * v) (Real.toNNReal v₁) x *
      gaussianPDFReal m₂ (Real.toNNReal v₂) v =
    gaussianPDFReal (m₁ + θ * m₂) (Real.toNNReal (v₁ + θ ^ 2 * v₂)) x *
      gaussianPDFReal (m₂ + θ * v₂ * (x - (m₁ + θ * m₂)) / (v₁ + θ ^ 2 * v₂))
        (Real.toNNReal (v₁ * v₂ / (v₁ + θ ^ 2 * v₂))) v := by
  set V : ℝ := v₁ + θ ^ 2 * v₂
  have hV : 0 < V := by dsimp [V]; positivity
  set w : ℝ := v₁ * v₂ / V
  have hw : 0 < w := div_pos (mul_pos hv₁ hv₂) hV
  set μ : ℝ := m₂ + θ * v₂ * (x - (m₁ + θ * m₂)) / V
  simp only [gaussianPDFReal_def, Real.coe_toNNReal v₁ hv₁.le, Real.coe_toNNReal v₂ hv₂.le,
    Real.coe_toNNReal V hV.le, Real.coe_toNNReal w hw.le]
  have hpref : (√(2 * π * v₁))⁻¹ * (√(2 * π * v₂))⁻¹ =
      (√(2 * π * V))⁻¹ * (√(2 * π * w))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2; dsimp [w]; field_simp
  have hexp : -(x - (m₁ + θ * v)) ^ 2 / (2 * v₁) + -(v - m₂) ^ 2 / (2 * v₂) =
      -(x - (m₁ + θ * m₂)) ^ 2 / (2 * V) + -(v - μ) ^ 2 / (2 * w) := by
    dsimp [V, w, μ]
    have hVne : v₁ + θ ^ 2 * v₂ ≠ 0 := hV.ne'
    field_simp; ring
  rw [mul_mul_mul_comm, ← Real.exp_add, hpref, hexp, Real.exp_add, mul_mul_mul_comm]

private lemma integrable_gaussianPDFReal_mul_linear {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (m₁ m₂ θ x : ℝ) :
    Integrable (fun v : ℝ =>
      gaussianPDFReal (m₁ + θ * v) (Real.toNNReal v₁) x *
        gaussianPDFReal m₂ (Real.toNNReal v₂) v) := by
  simp_rw [gaussianPDFReal_mul_linear hv₁ hv₂ m₁ m₂ θ x]
  exact (integrable_gaussianPDFReal _ _).const_mul _

private lemma integral_gaussianPDFReal_mul_linear {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (m₁ m₂ θ x : ℝ) :
    (∫ v : ℝ, gaussianPDFReal (m₁ + θ * v) (Real.toNNReal v₁) x *
        gaussianPDFReal m₂ (Real.toNNReal v₂) v) =
      gaussianPDFReal (m₁ + θ * m₂) (Real.toNNReal (v₁ + θ ^ 2 * v₂)) x := by
  simp_rw [gaussianPDFReal_mul_linear hv₁ hv₂ m₁ m₂ θ x]
  rw [MeasureTheory.integral_const_mul]
  have hw_ne : Real.toNNReal (v₁ * v₂ / (v₁ + θ ^ 2 * v₂)) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    exact div_pos (mul_pos hv₁ hv₂) (by positivity)
  rw [integral_gaussianPDFReal_eq_one _ hw_ne, mul_one]

/-- Nonnegativity of the joint phase-space propagator everywhere. -/
theorem phaseSpacePropagator_nonneg (D τ pe t y u x v : ℝ) :
    0 ≤ phaseSpacePropagator D τ pe t y u x v := by
  rw [phaseSpacePropagator_apply]
  exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)

/-- Nonnegativity of the fixed-initial-velocity position propagator everywhere. -/
theorem quenchedPropagator_nonneg (D τ pe t y u x : ℝ) :
    0 ≤ quenchedPropagator D τ pe t y u x := by
  rw [quenchedPropagator_apply]; exact gaussianPDFReal_nonneg _ _ _

/-- Nonnegativity of the velocity-averaged position propagator everywhere. -/
theorem annealedPropagator_nonneg (D τ pe t y x : ℝ) :
    0 ≤ annealedPropagator D τ pe t y x := by
  rw [annealedPropagator_apply]; exact gaussianPDFReal_nonneg _ _ _

private lemma phaseSpacePropagator_eq_linear (D τ pe t y u x v : ℝ) :
    phaseSpacePropagator D τ pe t y u x v =
      gaussianPDFReal ((y + u * phaseSpaceTheta τ t) + phaseSpaceTheta τ t * v)
        (Real.toNNReal (phaseSpacePosVar D τ pe t)) x *
      gaussianPDFReal (u * Real.exp (-t / τ))
        (Real.toNNReal (phaseSpaceVelVar D τ pe t)) v := by
  rw [phaseSpacePropagator_apply]; congr 2; ring

/-- Integrability of `v ↦ phaseSpacePropagator D τ pe t y u x v` for
`D, \tau, \mathrm{Pe}, t > 0`. -/
theorem integrable_phaseSpacePropagator_vel {D τ pe t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (ht : 0 < t) (y u x : ℝ) :
    Integrable (fun v : ℝ => phaseSpacePropagator D τ pe t y u x v) := by
  simp_rw [phaseSpacePropagator_eq_linear]
  exact integrable_gaussianPDFReal_mul_linear
    (phaseSpacePosVar_pos hD hτ pe ht) (phaseSpaceVelVar_pos hD hτ hpe ht) _ _ _ _

/-- Integrating the joint phase-space propagator over final velocity `v` recovers the
single-particle position propagator `quenchedPropagator`. -/
theorem integral_phaseSpacePropagator_vel {D τ pe t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (ht : 0 < t) (y u x : ℝ) :
    (∫ v : ℝ, phaseSpacePropagator D τ pe t y u x v) = quenchedPropagator D τ pe t y u x := by
  simp_rw [phaseSpacePropagator_eq_linear]
  rw [integral_gaussianPDFReal_mul_linear
    (phaseSpacePosVar_pos hD hτ pe ht) (phaseSpaceVelVar_pos hD hτ hpe ht),
    quenchedPropagator_apply]
  have hmean : (y + u * phaseSpaceTheta τ t) + phaseSpaceTheta τ t * (u * Real.exp (-t / τ)) =
      meanPos τ y u t := by rw [← meanPos_eq_phaseSpaceTheta hτ y u t]; ring
  rw [hmean, phaseSpacePosVar_add_mul_phaseSpaceVelVar hD hτ pe t]

/-- Integrability of `x ↦ phaseSpacePropagator D τ pe t y u x v`. -/
theorem integrable_phaseSpacePropagator_pos (D τ pe t y u v : ℝ) :
    Integrable (fun x : ℝ => phaseSpacePropagator D τ pe t y u x v) := by
  simp_rw [phaseSpacePropagator_apply]; exact (integrable_gaussianPDFReal _ _).mul_const _

/-- Integrating the joint phase-space propagator over final position `x` gives the Ornstein–
Uhlenbeck transition velocity density at time `t`. -/
theorem integral_phaseSpacePropagator_pos {D τ t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) (ht : 0 < t) (y u v : ℝ) :
    (∫ x : ℝ, phaseSpacePropagator D τ pe t y u x v) =
      gaussianPDFReal (u * Real.exp (-t / τ))
        (Real.toNNReal (phaseSpaceVelVar D τ pe t)) v := by
  simp_rw [phaseSpacePropagator_apply]
  rw [MeasureTheory.integral_mul_const]
  have hv_ne : Real.toNNReal (phaseSpacePosVar D τ pe t) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact phaseSpacePosVar_pos hD hτ pe ht
  rw [integral_gaussianPDFReal_eq_one _ hv_ne, one_mul]

/-- Pointwise convergence of the Ornstein–Uhlenbeck velocity density to `maxwellBoltzmannPDF`
as `t \to +\infty`. -/
theorem tendsto_phaseSpaceVelPDF_atTop {D τ pe : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (u v : ℝ) :
    Tendsto
      (fun t : ℝ => gaussianPDFReal (u * Real.exp (-t / τ))
        (Real.toNNReal (phaseSpaceVelVar D τ pe t)) v)
      atTop (𝓝 (maxwellBoltzmannPDF D τ pe v)) := by
  have hv_lim_pos : 0 < D * pe ^ 2 / τ := by positivity
  rw [maxwellBoltzmannPDF_apply, gaussianPDFReal_def]; dsimp only
  rw [Real.coe_toNNReal _ hv_lim_pos.le]
  have hexp1 : Tendsto (fun t : ℝ => Real.exp (-t / τ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_div_const hτ)).congr fun t => by dsimp [Function.comp_apply]; ring)
  have hexp2 : Tendsto (fun t : ℝ => Real.exp (-2 * t / τ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (div_pos two_pos hτ))).congr
      fun t => by dsimp [Function.comp_apply]; ring)
  have hmean : Tendsto (fun t : ℝ => u * Real.exp (-t / τ)) atTop (𝓝 0) := by
    simpa using hexp1.const_mul u
  have hvar : Tendsto (fun t : ℝ => phaseSpaceVelVar D τ pe t) atTop (𝓝 (D * pe ^ 2 / τ)) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp2).const_mul ((D / τ) * pe ^ 2))
    have hrew : (D / τ) * pe ^ 2 * (1 - 0) = D * pe ^ 2 / τ := by ring
    rw [hrew] at h1
    exact h1.congr fun t => (phaseSpaceVelVar_apply D τ pe t).symm
  have hpref : Tendsto (fun t : ℝ => (√(2 * π * phaseSpaceVelVar D τ pe t))⁻¹)
      atTop (𝓝 ((√(2 * π * (D * pe ^ 2 / τ)))⁻¹)) :=
    ((Real.continuous_sqrt.tendsto _).comp (hvar.const_mul (2 * π))).inv₀
      (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp_term : Tendsto
      (fun t : ℝ => Real.exp (-(v - u * Real.exp (-t / τ)) ^ 2 / (2 * phaseSpaceVelVar D τ pe t)))
      atTop (𝓝 (Real.exp (-(v - 0) ^ 2 / (2 * (D * pe ^ 2 / τ))))) := by
    have hnum := (((tendsto_const_nhds (x := v)).sub hmean).pow 2).neg
    exact Real.continuous_exp.continuousAt.tendsto.comp
      (hnum.div (hvar.const_mul 2) (by positivity))
  refine (hpref.mul hexp_term).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [gaussianPDFReal_def]; dsimp only
  rw [Real.coe_toNNReal _ (phaseSpaceVelVar_pos hD hτ hpe ht).le]

/-- As `t \to +\infty`, the position-marginalized phase-space propagator converges pointwise to
the stationary Maxwell–Boltzmann velocity distribution `maxwellBoltzmannPDF`. -/
theorem tendsto_phaseSpaceVelocity_atTop {D τ pe : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (y u v : ℝ) :
    Tendsto (fun t : ℝ => ∫ x : ℝ, phaseSpacePropagator D τ pe t y u x v)
      atTop (𝓝 (maxwellBoltzmannPDF D τ pe v)) := by
  refine (tendsto_phaseSpaceVelPDF_atTop hD hτ hpe u v).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (integral_phaseSpacePropagator_pos hD hτ pe ht y u v).symm

private lemma mb_mul_quenched_eq_linear (D τ pe t y u x : ℝ) :
    maxwellBoltzmannPDF D τ pe u * quenchedPropagator D τ pe t y u x =
      gaussianPDFReal (y + (τ * (1 - Real.exp (-t / τ))) * u)
        (Real.toNNReal (quenchedVar D τ pe t)) x *
      gaussianPDFReal 0 (Real.toNNReal (D * pe ^ 2 / τ)) u := by
  rw [maxwellBoltzmannPDF_apply, quenchedPropagator_apply, meanPos_apply, mul_comm]
  congr 3; ring

/-- Integrability of `u ↦ maxwellBoltzmannPDF D τ pe u * quenchedPropagator D τ pe t y u x`
for `D, \tau, \mathrm{Pe}, t > 0`. -/
theorem integrable_maxwellBoltzmann_mul_quenchedPropagator {D τ pe t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (ht : 0 < t) (y x : ℝ) :
    Integrable (fun u : ℝ => maxwellBoltzmannPDF D τ pe u * quenchedPropagator D τ pe t y u x) := by
  simp_rw [mb_mul_quenched_eq_linear]
  exact integrable_gaussianPDFReal_mul_linear
    (quenchedVar_pos hD hτ pe ht) (by positivity) _ _ _ _

/-- Averaging the fixed-velocity single-particle propagator `quenchedPropagator` over the
stationary Maxwell–Boltzmann initial velocity distribution yields `annealedPropagator`. -/
theorem integral_maxwellBoltzmann_mul_quenchedPropagator {D τ pe t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (ht : 0 < t) (y x : ℝ) :
    (∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * quenchedPropagator D τ pe t y u x) =
      annealedPropagator D τ pe t y x := by
  simp_rw [mb_mul_quenched_eq_linear]
  rw [integral_gaussianPDFReal_mul_linear (quenchedVar_pos hD hτ pe ht) (by positivity),
    annealedPropagator_apply, mul_zero, add_zero, quenchedVar_add_velVar_eq_annealedVar hD.le hτ]

/-- Normalization `\int g_t(x \mid y, u)\, \mathrm{d}x = 1` of `quenchedPropagator`. -/
theorem integral_quenchedPropagator {D τ t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) (ht : 0 < t) (y u : ℝ) :
    (∫ x : ℝ, quenchedPropagator D τ pe t y u x) = 1 := by
  simp_rw [quenchedPropagator_apply]
  have hv_ne : Real.toNNReal (quenchedVar D τ pe t) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact quenchedVar_pos hD hτ pe ht
  exact integral_gaussianPDFReal_eq_one _ hv_ne

/-- Normalization `\int \tilde{g}_t(x \mid y)\, \mathrm{d}x = 1` of `annealedPropagator`. -/
theorem integral_annealedPropagator {D τ t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) (ht : 0 < t) (y : ℝ) :
    (∫ x : ℝ, annealedPropagator D τ pe t y x) = 1 := by
  simp_rw [annealedPropagator_apply]
  have hv_ne : Real.toNNReal (annealedVar D τ pe t) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact annealedVar_pos hD hτ pe ht
  exact integral_gaussianPDFReal_eq_one _ hv_ne

/-- Joint normalization `\iint g_t(x, v \mid y, u)\, \mathrm{d}v\, \mathrm{d}x = 1` of
`phaseSpacePropagator`. -/
theorem integral_integral_phaseSpacePropagator {D τ pe t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (ht : 0 < t) (y u : ℝ) :
    (∫ x : ℝ, ∫ v : ℝ, phaseSpacePropagator D τ pe t y u x v) = 1 := by
  simp_rw [integral_phaseSpacePropagator_vel hD hτ hpe ht y u]
  exact integral_quenchedPropagator hD hτ pe ht y u

private lemma integral_sq_sub_gaussianPDFReal {v : ℝ} (hv : 0 < v) (m : ℝ) :
    (∫ x : ℝ, (x - m) ^ 2 * gaussianPDFReal m (Real.toNNReal v) x) = v := by
  set vn : ℝ≥0 := Real.toNNReal v
  have hvn : vn ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hv
  have hvar : Var[fun x : ℝ => x; gaussianReal m vn] = (vn : ℝ) := variance_fun_id_gaussianReal
  rw [variance_eq_integral aemeasurable_id', integral_id_gaussianReal,
    integral_gaussianReal_eq_integral_smul hvn, Real.coe_toNNReal v hv.le] at hvar
  simpa [smul_eq_mul, mul_comm] using hvar

/-- Mean-square displacement identity for a single AOUP with zero initial velocity (`u = 0`):
`\int (x - y)^2 g_t(x \mid y, 0)\, \mathrm{d}x = \sigma_t^2`. -/
theorem msd_quenchedPropagator_zero_vel {D τ t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) (ht : 0 < t) (y : ℝ) :
    (∫ x : ℝ, (x - y) ^ 2 * quenchedPropagator D τ pe t y 0 x) = quenchedVar D τ pe t := by
  have hm : meanPos τ y 0 t = y := by simp [meanPos_apply]
  simp_rw [quenchedPropagator_apply, hm]
  exact integral_sq_sub_gaussianPDFReal (quenchedVar_pos hD hτ pe ht) y

/-- Mean-square displacement identity for a single AOUP averaged over stationary initial
velocities: `\int (x - y)^2 \tilde{g}_t(x \mid y)\, \mathrm{d}x = \tilde{\sigma}_t^2`. -/
theorem msd_annealedPropagator {D τ t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) (ht : 0 < t) (y : ℝ) :
    (∫ x : ℝ, (x - y) ^ 2 * annealedPropagator D τ pe t y x) = annealedVar D τ pe t := by
  simp_rw [annealedPropagator_apply]
  exact integral_sq_sub_gaussianPDFReal (annealedVar_pos hD hτ pe ht) y

/-! ### Non-asymptotic Taylor remainder bounds on `\tilde{\sigma}_t^2` and `\sigma_t^2` -/

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x > 0, 0 ≤ f' x) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ f s := by
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => by
      rw [interior_Ici, mem_Ioi] at hx; rw [(hd x).deriv]; exact hpos x hx
  simpa [hf0] using hm (le_refl 0) hs hs

private lemma exp_neg_ge_one_sub (s : ℝ) : 1 - s ≤ Real.exp (-s) := by
  linarith [Real.add_one_le_exp (-s)]

private lemma exp_neg_le_quadratic {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-s) ≤ 1 - s + s ^ 2 / 2 := by
  have hle : 0 ≤ 1 - s + s ^ 2 / 2 - Real.exp (-s) := by
    refine nonneg_of_deriv_nonneg
      (f := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x))
      (f' := fun x => -1 + x + Real.exp (-x))
      (by norm_num) (fun x => ?_)
      (fun x _ => by linarith [exp_neg_ge_one_sub x]) hs
    have hpoly : HasDerivAt (fun u : ℝ => 1 - u + u ^ 2 / 2) (-1 + x) x := by
      have hd := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
        (hasDerivAt_const_mul_pow (1 / 2) 2 x)
      exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun u => by
        dsimp only [Pi.add_apply, Pi.sub_apply, id_eq]; ring)).congr_deriv (by norm_num)
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-x)) x := by
      have hd := hasDerivAt_exp_const_mul (-1) x
      exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun u => by
        dsimp only; congr 1; ring)).congr_deriv (by ring_nf)
    exact (hpoly.sub hexp).congr_deriv (by ring)
  linarith

private lemma exp_neg_ge_cubic {s : ℝ} (hs : 0 ≤ s) :
    1 - s + s ^ 2 / 2 - s ^ 3 / 6 ≤ Real.exp (-s) := by
  have hle : 0 ≤ Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6) := by
    refine nonneg_of_deriv_nonneg
      (f := fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6))
      (f' := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x))
      (by norm_num) (fun x => ?_)
      (fun x hx => by linarith [exp_neg_le_quadratic hx.le]) hs
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-x)) x := by
      have hd := hasDerivAt_exp_const_mul (-1) x
      exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun u => by
        dsimp only; congr 1; ring)).congr_deriv (by ring_nf)
    have hpoly : HasDerivAt (fun u : ℝ => 1 - u + u ^ 2 / 2 - u ^ 3 / 6)
        (-1 + x - x ^ 2 / 2) x := by
      have hd := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
        (hasDerivAt_const_mul_pow (1 / 2) 2 x)).sub (hasDerivAt_const_mul_pow (1 / 6) 3 x)
      exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun u => by
        dsimp only [Pi.add_apply, Pi.sub_apply, id_eq]; ring)).congr_deriv (by norm_num; ring)
    exact (hexp.sub hpoly).congr_deriv (by ring)
  linarith

private lemma quenched_kernel_bounds {s : ℝ} (hs : 0 ≤ s) :
    (2 / 3 : ℝ) * s ^ 3 - (1 / 2 : ℝ) * s ^ 4 ≤
        2 * s - 3 + 4 * Real.exp (-s) - Real.exp (-2 * s) ∧
      2 * s - 3 + 4 * Real.exp (-s) - Real.exp (-2 * s) ≤ (2 / 3 : ℝ) * s ^ 3 := by
  let K : ℝ → ℝ := fun x => 2 * x - 3 + 4 * Real.exp (-x) - Real.exp (-2 * x)
  have hKderiv : ∀ x : ℝ, HasDerivAt K (2 * (1 - Real.exp (-x)) ^ 2) x := fun x => by
    have h1 : HasDerivAt (fun u : ℝ => 2 * u - 3) 2 x := by
      have hd := (hasDerivAt_const_mul_pow 2 1 x).sub_const 3
      exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun u => by
        dsimp only; ring)).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun u : ℝ => 4 * Real.exp (-u)) (4 * -Real.exp (-x)) x :=
      (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)).const_mul 4
    have h3 : HasDerivAt (fun u : ℝ => Real.exp (-2 * u)) (-2 * Real.exp (-2 * x)) x :=
      hasDerivAt_exp_const_mul (-2) x
    have hexp : Real.exp (-2 * x) = (Real.exp (-x)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    exact ((h1.add h2).sub h3).congr_deriv (by rw [hexp]; ring)
  constructor
  · have hle : 0 ≤ K s - ((2 / 3 : ℝ) * s ^ 3 - (1 / 2 : ℝ) * s ^ 4) := by
      refine nonneg_of_deriv_nonneg
        (f := fun x => K x - ((2 / 3 : ℝ) * x ^ 3 - (1 / 2 : ℝ) * x ^ 4))
        (f' := fun x => 2 * (1 - Real.exp (-x)) ^ 2 - (2 * x ^ 2 - 2 * x ^ 3))
        (by dsimp [K]; norm_num) (fun x => ?_) (fun x hx => ?_) hs
      · have hp : HasDerivAt (fun u : ℝ => (2 / 3 : ℝ) * u ^ 3 - (1 / 2 : ℝ) * u ^ 4)
            (2 * x ^ 2 - 2 * x ^ 3) x :=
          ((hasDerivAt_const_mul_pow (2 / 3) 3 x).sub
            (hasDerivAt_const_mul_pow (1 / 2) 4 x)).congr_deriv (by norm_num)
        exact (hKderiv x).sub hp
      · by_cases hx1 : x ≤ 1
        · have hlow : x - x ^ 2 / 2 ≤ 1 - Real.exp (-x) := by
            linarith [exp_neg_le_quadratic hx.le]
          nlinarith [pow_le_pow_left₀ (by nlinarith) hlow 2, sq_nonneg (x ^ 2)]
        · push Not at hx1
          nlinarith [sq_nonneg x, hx1, sq_nonneg (1 - Real.exp (-x))]
    dsimp [K] at hle; linarith
  · have hle : 0 ≤ (2 / 3 : ℝ) * s ^ 3 - K s := by
      refine nonneg_of_deriv_nonneg
        (f := fun x => (2 / 3 : ℝ) * x ^ 3 - K x)
        (f' := fun x => 2 * x ^ 2 - 2 * (1 - Real.exp (-x)) ^ 2)
        (by dsimp [K]; norm_num) (fun x => ?_) (fun x hx => ?_) hs
      · have hp : HasDerivAt (fun u : ℝ => (2 / 3 : ℝ) * u ^ 3) (2 * x ^ 2) x :=
          (hasDerivAt_const_mul_pow (2 / 3) 3 x).congr_deriv (by norm_num)
        exact hp.sub (hKderiv x)
      · have h1 : 0 ≤ 1 - Real.exp (-x) := by
          linarith [Real.exp_le_one_iff.mpr (by linarith : -x ≤ 0)]
        have h2 : 1 - Real.exp (-x) ≤ x := by linarith [exp_neg_ge_one_sub x]
        linarith [pow_le_pow_left₀ h1 h2 2]
    dsimp [K] at hle; linarith

/-- Global upper bound `\tilde{\sigma}_t^2 \le 2 D t + (D \mathrm{Pe}^2 / \tau) t^2`
for `t \ge 0`. -/
theorem annealedVar_le_quadratic {D τ t : ℝ} (hD : 0 ≤ D) (hτ : 0 < τ) (pe : ℝ) (ht : 0 ≤ t) :
    annealedVar D τ pe t ≤ 2 * D * t + (D * pe ^ 2 / τ) * t ^ 2 := by
  rw [annealedVar_apply]
  have hq := exp_neg_le_quadratic (div_nonneg ht hτ.le)
  have harg : -(t / τ) = -t / τ := by ring
  rw [harg] at hq
  have hmul := mul_le_mul_of_nonneg_left (by linarith : Real.exp (-t / τ) - (1 - t / τ) ≤
    (t / τ) ^ 2 / 2) (by positivity : 0 ≤ 2 * D * τ * pe ^ 2)
  have hlhs : 2 * D * t * (1 + pe ^ 2) - 2 * D * τ * pe ^ 2 * (1 - Real.exp (-t / τ)) =
      2 * D * t + 2 * D * τ * pe ^ 2 * (Real.exp (-t / τ) - (1 - t / τ)) := by field_simp; ring
  have hrhs : 2 * D * τ * pe ^ 2 * ((t / τ) ^ 2 / 2) = (D * pe ^ 2 / τ) * t ^ 2 := by field_simp
  linarith

/-- Global lower bound
`2 D t + (D \mathrm{Pe}^2 / \tau) t^2 - (D \mathrm{Pe}^2 / (3 \tau^2)) t^3 \le \tilde{\sigma}_t^2`
for `t \ge 0`. -/
theorem quadratic_sub_cubic_le_annealedVar {D τ t : ℝ}
    (hD : 0 ≤ D) (hτ : 0 < τ) (pe : ℝ) (ht : 0 ≤ t) :
    2 * D * t + (D * pe ^ 2 / τ) * t ^ 2 - (D * pe ^ 2 / (3 * τ ^ 2)) * t ^ 3 ≤
      annealedVar D τ pe t := by
  rw [annealedVar_apply]
  have hc := exp_neg_ge_cubic (div_nonneg ht hτ.le)
  have harg : -(t / τ) = -t / τ := by ring
  rw [harg] at hc
  have hmul := mul_le_mul_of_nonneg_left (by linarith : (t / τ) ^ 2 / 2 - (t / τ) ^ 3 / 6 ≤
    Real.exp (-t / τ) - (1 - t / τ)) (by positivity : 0 ≤ 2 * D * τ * pe ^ 2)
  have hlhs : 2 * D * τ * pe ^ 2 * ((t / τ) ^ 2 / 2 - (t / τ) ^ 3 / 6) =
      (D * pe ^ 2 / τ) * t ^ 2 - (D * pe ^ 2 / (3 * τ ^ 2)) * t ^ 3 := by field_simp; ring
  have hrhs : 2 * D * t * (1 + pe ^ 2) - 2 * D * τ * pe ^ 2 * (1 - Real.exp (-t / τ)) =
      2 * D * t + 2 * D * τ * pe ^ 2 * (Real.exp (-t / τ) - (1 - t / τ)) := by field_simp; ring
  linarith

/-- Non-asymptotic Taylor remainder bound for `\tilde{\sigma}_t^2` valid for all `t \ge 0`:
`|\tilde{\sigma}_t^2 - (2 D t + (D \mathrm{Pe}^2 / \tau) t^2)|`
`\le (D \mathrm{Pe}^2 / (3 \tau^2)) t^3`. -/
theorem annealedVar_sub_diffusive_bound {D τ t : ℝ}
    (hD : 0 ≤ D) (hτ : 0 < τ) (pe : ℝ) (ht : 0 ≤ t) :
    |annealedVar D τ pe t - (2 * D * t + (D * pe ^ 2 / τ) * t ^ 2)| ≤
      (D * pe ^ 2 / (3 * τ ^ 2)) * t ^ 3 := by
  rw [abs_le]
  constructor <;> linarith [annealedVar_le_quadratic hD hτ pe ht,
    quadratic_sub_cubic_le_annealedVar hD hτ pe ht]

private lemma quenched_kernel_scale {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    2 * t - 3 * τ + 4 * τ * Real.exp (-t / τ) - τ * Real.exp (-2 * t / τ) =
      τ * (2 * (t / τ) - 3 + 4 * Real.exp (-(t / τ)) - Real.exp (-2 * (t / τ))) := by
  have h1 : -(t / τ) = -t / τ := by ring
  have h2 : -2 * (t / τ) = -2 * t / τ := by ring
  have hne : τ ≠ 0 := hτ.ne'
  rw [h1, h2]; field_simp

/-- Global upper bound `\sigma_t^2 \le 2 D t + (2 D \mathrm{Pe}^2 / (3 \tau^2)) t^3`
for `t \ge 0`. -/
theorem quenchedVar_le_cubic {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) (ht : 0 ≤ t) :
    quenchedVar D τ pe t ≤ 2 * D * t + (2 * D * pe ^ 2 / (3 * τ ^ 2)) * t ^ 3 := by
  rw [quenchedVar_eq hD hτ, quenched_kernel_scale hτ]
  have hkub := (quenched_kernel_bounds (div_nonneg ht hτ.le)).2
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkub hτ.le)
    (by positivity : 0 ≤ D * pe ^ 2)
  have hrhs : D * pe ^ 2 * (τ * ((2 / 3 : ℝ) * (t / τ) ^ 3)) =
      (2 * D * pe ^ 2 / (3 * τ ^ 2)) * t ^ 3 := by field_simp
  linarith

/-- Global lower bound
`2 D t + (2 D \mathrm{Pe}^2 / (3 \tau^2)) t^3 - (D \mathrm{Pe}^2 / (2 \tau^3)) t^4 \le \sigma_t^2`
for `t \ge 0`. -/
theorem cubic_sub_quartic_le_quenchedVar {D τ t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) (ht : 0 ≤ t) :
    2 * D * t + (2 * D * pe ^ 2 / (3 * τ ^ 2)) * t ^ 3 - (D * pe ^ 2 / (2 * τ ^ 3)) * t ^ 4 ≤
      quenchedVar D τ pe t := by
  rw [quenchedVar_eq hD hτ, quenched_kernel_scale hτ]
  have hklb := (quenched_kernel_bounds (div_nonneg ht hτ.le)).1
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hklb hτ.le)
    (by positivity : 0 ≤ D * pe ^ 2)
  have hlhs : D * pe ^ 2 * (τ * ((2 / 3 : ℝ) * (t / τ) ^ 3 - (1 / 2 : ℝ) * (t / τ) ^ 4)) =
      (2 * D * pe ^ 2 / (3 * τ ^ 2)) * t ^ 3 - (D * pe ^ 2 / (2 * τ ^ 3)) * t ^ 4 := by field_simp
  linarith

/-- Non-asymptotic Taylor remainder bound for `\sigma_t^2` valid for all `t \ge 0`:
`|\sigma_t^2 - (2 D t + (2 D \mathrm{Pe}^2 / (3 \tau^2)) t^3)|`
`\le (D \mathrm{Pe}^2 / (2 \tau^3)) t^4`. -/
theorem quenchedVar_sub_diffusive_bound {D τ t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) (ht : 0 ≤ t) :
    |quenchedVar D τ pe t - (2 * D * t + (2 * D * pe ^ 2 / (3 * τ ^ 2)) * t ^ 3)| ≤
      (D * pe ^ 2 / (2 * τ ^ 3)) * t ^ 4 := by
  rw [abs_le]
  constructor <;> linarith [quenchedVar_le_cubic hD hτ pe ht,
    cubic_sub_quartic_le_quenchedVar hD hτ pe ht]

/-! ### Short-time, intermediate-time, and long-time scaling regimes -/

private lemma tendsto_of_abs_sub_le {α : Type*} {l : Filter α} {f g : α → ℝ} {c : ℝ}
    (hg : Tendsto g l (𝓝 0)) (hle : ∀ᶠ x in l, |f x - c| ≤ g x) :
    Tendsto f l (𝓝 c) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg)
  filter_upwards [hle] with x hx
  simpa [Real.norm_eq_abs] using hx

private lemma tendsto_id_nhdsGT_zero : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt

/-- Short-time thermal diffusive limit `\tilde{\sigma}_t^2 / (2 D t) \to 1` as `t \to 0^+`. -/
theorem tendsto_annealedVar_div_shortTime {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) :
    Tendsto (fun t : ℝ => annealedVar D τ pe t / (2 * D * t)) (𝓝[>] 0) (𝓝 1) := by
  have hg : Tendsto (fun t : ℝ => (pe ^ 2 / (2 * τ)) * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_id_nhdsGT_zero.const_mul (pe ^ 2 / (2 * τ))
  refine tendsto_of_abs_sub_le hg ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hden : 0 < 2 * D * t := by positivity
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hden, div_le_iff₀ hden]
  have hup := annealedVar_le_quadratic hD.le hτ pe ht.le
  have hge := exp_neg_ge_one_sub (t / τ)
  have harg : -(t / τ) = -t / τ := by ring
  rw [harg] at hge
  have hnn : 0 ≤ 2 * D * τ * pe ^ 2 * (Real.exp (-t / τ) - (1 - t / τ)) :=
    mul_nonneg (by positivity) (by linarith)
  have hrew1 : annealedVar D τ pe t =
      2 * D * t + 2 * D * τ * pe ^ 2 * (Real.exp (-t / τ) - (1 - t / τ)) := by
    rw [annealedVar_apply]; field_simp; ring
  have hrew2 : (pe ^ 2 / (2 * τ) * t + 1) * (2 * D * t) =
      2 * D * t + (D * pe ^ 2 / τ) * t ^ 2 := by field_simp; ring
  have hpe_nn : 0 ≤ pe ^ 2 / (2 * τ) * t * (2 * D * t) := by positivity
  constructor <;> linarith

/-- Short-time asymptotic equivalence `\tilde{\sigma}_t^2 \sim 2 D t` as `t \to 0^+`. -/
theorem isEquivalent_annealedVar_shortTime {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) :
    (fun t : ℝ => annealedVar D τ pe t) ~[𝓝[>] 0] (fun t : ℝ => 2 * D * t) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_annealedVar_div_shortTime hD hτ pe)

/-- Short-time thermal diffusive limit `\sigma_t^2 / (2 D t) \to 1` as `t \to 0^+`. -/
theorem tendsto_quenchedVar_div_shortTime {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) :
    Tendsto (fun t : ℝ => quenchedVar D τ pe t / (2 * D * t)) (𝓝[>] 0) (𝓝 1) := by
  have hg : Tendsto (fun t : ℝ => (pe ^ 2 / (3 * τ ^ 2)) * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id_nhdsGT_zero.pow 2).const_mul (pe ^ 2 / (3 * τ ^ 2))
  refine tendsto_of_abs_sub_le hg ?_
  filter_upwards [Ioo_mem_nhdsGT hτ] with t ⟨ht0, htτ⟩
  have hden : 0 < 2 * D * t := by positivity
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hden, div_le_iff₀ hden]
  have hup := quenchedVar_le_cubic hD hτ pe ht0.le
  have hlow := cubic_sub_quartic_le_quenchedVar hD hτ pe ht0.le
  have hpos_cubic :
      0 ≤ (2 * D * pe ^ 2 / (3 * τ ^ 2)) * t ^ 3 - (D * pe ^ 2 / (2 * τ ^ 3)) * t ^ 4 := by
    have hrew : (2 * D * pe ^ 2 / (3 * τ ^ 2)) * t ^ 3 - (D * pe ^ 2 / (2 * τ ^ 3)) * t ^ 4 =
        (D * pe ^ 2 * t ^ 3 / (6 * τ ^ 3)) * (4 * τ - 3 * t) := by field_simp; ring
    rw [hrew]; exact mul_nonneg (by positivity) (by linarith)
  have hrew2 : (pe ^ 2 / (3 * τ ^ 2) * t ^ 2 + 1) * (2 * D * t) =
      2 * D * t + (2 * D * pe ^ 2 / (3 * τ ^ 2)) * t ^ 3 := by field_simp; ring
  have hpe_nn : 0 ≤ pe ^ 2 / (3 * τ ^ 2) * t ^ 2 * (2 * D * t) := by positivity
  constructor <;> linarith

/-- Short-time asymptotic equivalence `\sigma_t^2 \sim 2 D t` as `t \to 0^+`. -/
theorem isEquivalent_quenchedVar_shortTime {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) :
    (fun t : ℝ => quenchedVar D τ pe t) ~[𝓝[>] 0] (fun t : ℝ => 2 * D * t) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_quenchedVar_div_shortTime hD hτ pe)

/-- Active excess over thermal diffusion in `\tilde{\sigma}_t^2` scales as
`(D \mathrm{Pe}^2 / \tau) t^2` as `t \to 0^+`. -/
theorem tendsto_annealedVar_sub_diffusive_shortTime {D τ pe : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) :
    Tendsto
      (fun t : ℝ => (annealedVar D τ pe t - 2 * D * t) / ((D * pe ^ 2 / τ) * t ^ 2))
      (𝓝[>] 0) (𝓝 1) := by
  have hg : Tendsto (fun t : ℝ => t / (3 * τ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_id_nhdsGT_zero.div_const (3 * τ)
  refine tendsto_of_abs_sub_le hg ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hden : 0 < (D * pe ^ 2 / τ) * t ^ 2 := by positivity
  rw [div_sub_one hden.ne', abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have hb := annealedVar_sub_diffusive_bound hD.le hτ pe ht.le
  have hrew : t / (3 * τ) * ((D * pe ^ 2 / τ) * t ^ 2) =
      (D * pe ^ 2 / (3 * τ ^ 2)) * t ^ 3 := by field_simp
  have heq : annealedVar D τ pe t - 2 * D * t - (D * pe ^ 2 / τ) * t ^ 2 =
      annealedVar D τ pe t - (2 * D * t + (D * pe ^ 2 / τ) * t ^ 2) := by ring
  rw [heq]; linarith

/-- Active excess over thermal diffusion in `\sigma_t^2` scales as
`(2 D \mathrm{Pe}^2 / (3 \tau^2)) t^3` as `t \to 0^+`. -/
theorem tendsto_quenchedVar_sub_diffusive_shortTime {D τ pe : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) :
    Tendsto
      (fun t : ℝ => (quenchedVar D τ pe t - 2 * D * t) / ((2 * D * pe ^ 2 / (3 * τ ^ 2)) * t ^ 3))
      (𝓝[>] 0) (𝓝 1) := by
  have hg : Tendsto (fun t : ℝ => (3 * t) / (4 * τ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id_nhdsGT_zero.const_mul 3).div_const (4 * τ)
  refine tendsto_of_abs_sub_le hg ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hden : 0 < (2 * D * pe ^ 2 / (3 * τ ^ 2)) * t ^ 3 := by positivity
  rw [div_sub_one hden.ne', abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have hb := quenchedVar_sub_diffusive_bound hD hτ pe ht.le
  have hrew : 3 * t / (4 * τ) * ((2 * D * pe ^ 2 / (3 * τ ^ 2)) * t ^ 3) =
      (D * pe ^ 2 / (2 * τ ^ 3)) * t ^ 4 := by field_simp; ring
  have heq : quenchedVar D τ pe t - 2 * D * t - (2 * D * pe ^ 2 / (3 * τ ^ 2)) * t ^ 3 =
      quenchedVar D τ pe t - (2 * D * t + (2 * D * pe ^ 2 / (3 * τ ^ 2)) * t ^ 3) := by ring
  rw [heq]; linarith

/-- Long-time effective diffusive limit
`\tilde{\sigma}_t^2 / (2 D (1 + \mathrm{Pe}^2) t) \to 1` as `t \to +\infty`. -/
theorem tendsto_annealedVar_div_atTop {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) :
    Tendsto (fun t : ℝ => annealedVar D τ pe t / (2 * D * (1 + pe ^ 2) * t)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hg : Tendsto (fun t : ℝ => (τ * pe ^ 2 / (1 + pe ^ 2)) * t⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul (τ * pe ^ 2 / (1 + pe ^ 2))
  refine tendsto_of_abs_sub_le hg ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hden : 0 < 2 * D * (1 + pe ^ 2) * t := by positivity
  rw [div_sub_one hden.ne', abs_div, abs_of_pos hden, div_le_iff₀ hden, annealedVar_apply]
  have hexp_pos : 0 ≤ Real.exp (-t / τ) := (Real.exp_pos _).le
  have hexp_le : Real.exp (-t / τ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le)
  have hle : |-(2 * D * τ * pe ^ 2 * (1 - Real.exp (-t / τ)))| ≤ 2 * D * τ * pe ^ 2 := by
    rw [abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have heq : 2 * D * t * (1 + pe ^ 2) - 2 * D * τ * pe ^ 2 * (1 - Real.exp (-t / τ)) -
      2 * D * (1 + pe ^ 2) * t = -(2 * D * τ * pe ^ 2 * (1 - Real.exp (-t / τ))) := by ring
  have hrew : τ * pe ^ 2 / (1 + pe ^ 2) * t⁻¹ * (2 * D * (1 + pe ^ 2) * t) =
      2 * D * τ * pe ^ 2 := by
    have ht_ne : t ≠ 0 := ht.ne'
    have h1pe : 1 + pe ^ 2 ≠ 0 := by positivity
    field_simp
  rw [heq]; linarith

/-- Long-time asymptotic equivalence `\tilde{\sigma}_t^2 \sim 2 D (1 + \mathrm{Pe}^2) t`
as `t \to +\infty`. -/
theorem isEquivalent_annealedVar_atTop {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) :
    (fun t : ℝ => annealedVar D τ pe t) ~[atTop] (fun t : ℝ => 2 * D * (1 + pe ^ 2) * t) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_annealedVar_div_atTop hD hτ pe)

/-- Long-time effective diffusive limit
`\sigma_t^2 / (2 D (1 + \mathrm{Pe}^2) t) \to 1` as `t \to +\infty`. -/
theorem tendsto_quenchedVar_div_atTop {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) :
    Tendsto (fun t : ℝ => quenchedVar D τ pe t / (2 * D * (1 + pe ^ 2) * t)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hg : Tendsto (fun t : ℝ => (3 * τ * pe ^ 2 / (2 * (1 + pe ^ 2))) * t⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul (3 * τ * pe ^ 2 / (2 * (1 + pe ^ 2)))
  refine tendsto_of_abs_sub_le hg ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hden : 0 < 2 * D * (1 + pe ^ 2) * t := by positivity
  rw [div_sub_one hden.ne', abs_div, abs_of_pos hden, div_le_iff₀ hden,
    quenchedVar_apply, annealedVar_apply, driftCoeff_apply]
  have hexp_pos : 0 ≤ Real.exp (-t / τ) := (Real.exp_pos _).le
  have hexp_le : Real.exp (-t / τ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le)
  have h1 : 2 * D * τ * pe ^ 2 * (1 - Real.exp (-t / τ)) ≤ 2 * D * τ * pe ^ 2 :=
    mul_le_of_le_one_right (by positivity) (by linarith)
  have h2 : (pe * √(D * τ) * (1 - Real.exp (-t / τ))) ^ 2 ≤ D * τ * pe ^ 2 := by
    have hsq : (pe * √(D * τ) * (1 - Real.exp (-t / τ))) ^ 2 =
        D * τ * pe ^ 2 * (1 - Real.exp (-t / τ)) ^ 2 := by
      have hr : (pe * √(D * τ) * (1 - Real.exp (-t / τ))) ^ 2 =
          pe ^ 2 * (√(D * τ)) ^ 2 * (1 - Real.exp (-t / τ)) ^ 2 := by ring
      rw [hr, Real.sq_sqrt (by positivity)]; ring
    rw [hsq]; exact mul_le_of_le_one_right (by positivity) (by nlinarith)
  have hnn : 0 ≤ 2 * D * τ * pe ^ 2 * (1 - Real.exp (-t / τ)) +
      (pe * √(D * τ) * (1 - Real.exp (-t / τ))) ^ 2 :=
    add_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)
  have heq : 2 * D * t * (1 + pe ^ 2) - 2 * D * τ * pe ^ 2 * (1 - Real.exp (-t / τ)) -
      (pe * √(D * τ) * (1 - Real.exp (-t / τ))) ^ 2 - 2 * D * (1 + pe ^ 2) * t =
      -(2 * D * τ * pe ^ 2 * (1 - Real.exp (-t / τ)) +
        (pe * √(D * τ) * (1 - Real.exp (-t / τ))) ^ 2) := by ring
  have hrew : 3 * τ * pe ^ 2 / (2 * (1 + pe ^ 2)) * t⁻¹ * (2 * D * (1 + pe ^ 2) * t) =
      3 * D * τ * pe ^ 2 := by
    have ht_ne : t ≠ 0 := ht.ne'
    have h1pe : 1 + pe ^ 2 ≠ 0 := by positivity
    field_simp
  rw [heq, abs_neg, abs_of_nonneg hnn]; linarith

/-- Long-time asymptotic equivalence `\sigma_t^2 \sim 2 D (1 + \mathrm{Pe}^2) t`
as `t \to +\infty`. -/
theorem isEquivalent_quenchedVar_atTop {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) :
    (fun t : ℝ => quenchedVar D τ pe t) ~[atTop] (fun t : ℝ => 2 * D * (1 + pe ^ 2) * t) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_quenchedVar_div_atTop hD hτ pe)

private lemma rpow_cancel_two {pe α : ℝ} (hpe : 0 < pe) :
    pe ^ (-(2 - α)) * pe ^ (2 : ℕ) * (pe ^ (-α)) ^ 2 = pe ^ (-α) := by
  rw [← Real.rpow_natCast pe 2, ← Real.rpow_natCast (pe ^ (-α)) 2, ← Real.rpow_mul hpe.le,
    ← Real.rpow_add hpe, ← Real.rpow_add hpe]
  congr 1; push_cast; ring

private lemma rpow_cancel_three {pe α : ℝ} (hpe : 0 < pe) :
    pe ^ (-(2 - 2 * α)) * pe ^ (2 : ℕ) * (pe ^ (-α)) ^ 3 = pe ^ (-α) := by
  rw [← Real.rpow_natCast pe 2, ← Real.rpow_natCast (pe ^ (-α)) 3, ← Real.rpow_mul hpe.le,
    ← Real.rpow_add hpe, ← Real.rpow_add hpe]
  congr 1; push_cast; ring

/-- Intermediate ballistic regime (`\tau / \mathrm{Pe}^2 \ll t \ll \tau`): along any time scale
`t = \tau \mathrm{Pe}^{-\alpha}` with `0 < \alpha < 2`, `\tilde{\sigma}_t^2` scales as the
ballistic `(D \mathrm{Pe}^2 / \tau) t^2` law as `\mathrm{Pe} \to +\infty`. -/
theorem tendsto_annealedVar_intermediate {D τ α : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hα0 : 0 < α) (hα2 : α < 2) :
    Tendsto
      (fun pe : ℝ => annealedVar D τ pe (τ * pe ^ (-α)) /
        ((D * pe ^ 2 / τ) * (τ * pe ^ (-α)) ^ 2))
      atTop (𝓝 1) := by
  have hg : Tendsto (fun pe : ℝ => 2 * pe ^ (-(2 - α)) + (1 / 3 : ℝ) * pe ^ (-α))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 - α)).const_mul 2).add
      ((tendsto_rpow_neg_atTop hα0).const_mul (1 / 3 : ℝ))
  refine tendsto_of_abs_sub_le hg ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with pe hpe
  set t : ℝ := τ * pe ^ (-α)
  have ht : 0 < t := mul_pos hτ (Real.rpow_pos_of_pos hpe (-α))
  have hden : 0 < (D * pe ^ 2 / τ) * t ^ 2 := by positivity
  rw [div_sub_one hden.ne', abs_div, abs_of_pos hden, div_le_iff₀ hden]
  obtain ⟨hb1, hb2⟩ := abs_le.mp (annealedVar_sub_diffusive_bound hD.le hτ pe ht.le)
  have hdt : 0 ≤ 2 * D * t := by positivity
  have htri : |annealedVar D τ pe t - (D * pe ^ 2 / τ) * t ^ 2| ≤
      2 * D * t + (D * pe ^ 2 / (3 * τ ^ 2)) * t ^ 3 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have halg : (2 * pe ^ (-(2 - α)) + (1 / 3 : ℝ) * pe ^ (-α)) * ((D * pe ^ 2 / τ) * t ^ 2) =
      2 * D * t + (D * pe ^ 2 / (3 * τ ^ 2)) * t ^ 3 := by
    dsimp [t]
    have h1 : (2 * pe ^ (-(2 - α)) + (1 / 3 : ℝ) * pe ^ (-α)) *
        ((D * pe ^ 2 / τ) * (τ * pe ^ (-α)) ^ 2) =
        2 * D * τ * (pe ^ (-(2 - α)) * pe ^ (2 : ℕ) * (pe ^ (-α)) ^ 2) +
          (D * pe ^ 2 / (3 * τ ^ 2)) * (τ * pe ^ (-α)) ^ 3 := by field_simp
    rw [h1, rpow_cancel_two hpe]; ring
  linarith

/-- Asymptotic equivalence `\tilde{\sigma}_t^2 \sim (D \mathrm{Pe}^2 / \tau) t^2` along
`t = \tau \mathrm{Pe}^{-\alpha}` (`0 < \alpha < 2`) as `\mathrm{Pe} \to +\infty`. -/
theorem isEquivalent_annealedVar_intermediate {D τ α : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hα0 : 0 < α) (hα2 : α < 2) :
    (fun pe : ℝ => annealedVar D τ pe (τ * pe ^ (-α))) ~[atTop]
      (fun pe : ℝ => (D * pe ^ 2 / τ) * (τ * pe ^ (-α)) ^ 2) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_annealedVar_intermediate hD hτ hα0 hα2)

/-- Intermediate super-diffusive `t^3` regime (`\tau / \mathrm{Pe} \ll t \ll \tau`): along any
time scale `t = \tau \mathrm{Pe}^{-\alpha}` with `0 < \alpha < 1`, `\sigma_t^2` scales as
`(2 D \mathrm{Pe}^2 / (3 \tau^2)) t^3` as `\mathrm{Pe} \to +\infty`. -/
theorem tendsto_quenchedVar_intermediate {D τ α : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto
      (fun pe : ℝ => quenchedVar D τ pe (τ * pe ^ (-α)) /
        ((2 * D * pe ^ 2 / (3 * τ ^ 2)) * (τ * pe ^ (-α)) ^ 3))
      atTop (𝓝 1) := by
  have hg : Tendsto (fun pe : ℝ => 3 * pe ^ (-(2 - 2 * α)) + (3 / 4 : ℝ) * pe ^ (-α))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 - 2 * α)).const_mul 3).add
      ((tendsto_rpow_neg_atTop hα0).const_mul (3 / 4 : ℝ))
  refine tendsto_of_abs_sub_le hg ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with pe hpe
  set t : ℝ := τ * pe ^ (-α)
  have ht : 0 < t := mul_pos hτ (Real.rpow_pos_of_pos hpe (-α))
  have hden : 0 < (2 * D * pe ^ 2 / (3 * τ ^ 2)) * t ^ 3 := by positivity
  rw [div_sub_one hden.ne', abs_div, abs_of_pos hden, div_le_iff₀ hden]
  obtain ⟨hb1, hb2⟩ := abs_le.mp (quenchedVar_sub_diffusive_bound hD hτ pe ht.le)
  have hdt : 0 ≤ 2 * D * t := by positivity
  have htri : |quenchedVar D τ pe t - (2 * D * pe ^ 2 / (3 * τ ^ 2)) * t ^ 3| ≤
      2 * D * t + (D * pe ^ 2 / (2 * τ ^ 3)) * t ^ 4 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have halg : (3 * pe ^ (-(2 - 2 * α)) + (3 / 4 : ℝ) * pe ^ (-α)) *
        ((2 * D * pe ^ 2 / (3 * τ ^ 2)) * t ^ 3) =
      2 * D * t + (D * pe ^ 2 / (2 * τ ^ 3)) * t ^ 4 := by
    dsimp [t]
    have h1 : (3 * pe ^ (-(2 - 2 * α)) + (3 / 4 : ℝ) * pe ^ (-α)) *
        ((2 * D * pe ^ 2 / (3 * τ ^ 2)) * (τ * pe ^ (-α)) ^ 3) =
        2 * D * τ * (pe ^ (-(2 - 2 * α)) * pe ^ (2 : ℕ) * (pe ^ (-α)) ^ 3) +
          (D * pe ^ 2 / (2 * τ ^ 3)) * (τ * pe ^ (-α)) ^ 4 := by field_simp; ring
    rw [h1, rpow_cancel_three hpe]; ring
  linarith

/-- Asymptotic equivalence `\sigma_t^2 \sim (2 D \mathrm{Pe}^2 / (3 \tau^2)) t^3` along
`t = \tau \mathrm{Pe}^{-\alpha}` (`0 < \alpha < 1`) as `\mathrm{Pe} \to +\infty`. -/
theorem isEquivalent_quenchedVar_intermediate {D τ α : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hα0 : 0 < α) (hα1 : α < 1) :
    (fun pe : ℝ => quenchedVar D τ pe (τ * pe ^ (-α))) ~[atTop]
      (fun pe : ℝ => (2 * D * pe ^ 2 / (3 * τ ^ 2)) * (τ * pe ^ (-α)) ^ 3) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_quenchedVar_intermediate hD hτ hα0 hα1)

end Papers.arxiv_2608_25916
