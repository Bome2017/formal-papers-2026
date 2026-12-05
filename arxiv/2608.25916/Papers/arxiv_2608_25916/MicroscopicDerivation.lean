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

public import Papers.arxiv_2608_25916.Defs
public import Papers.arxiv_2608_25916.PropagatorAndRegimes
public import Papers.arxiv_2608_25916.SingleTimeFactors
public import Papers.arxiv_2608_25916.TwoTimeAnnealed
public import Papers.arxiv_2608_25916.TwoTimeIntegrals
public import Papers.arxiv_2608_25916.TwoTimePropagators

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Microscopic Propagator Marginalizations and Trajectory Factorizations for AOUPs

This module formalizes the two-time phase-space Chapman–Kolmogorov marginalization, stationary
velocity averaging of propagators and generating factors, and independent `N`-particle trajectory
generating-function factorizations in `Main.tex` (Sections "Derivation" and "Two-time statistics"):

* `integral_phaseSpacePropagator_twoTime_eq`: integrating the Markov product
  `g_{t₂ - t₁}(x₂, v₂ | x₁, v₁) g_{t₁}(x₁, v₁ | y, u)` over `(v₁, v₂)` recovers
  `twoTimeQuenchedPropagator` (`Main.tex` Eqs. (25a)–(25b)).
* `integral_maxwellBoltzmannPDF_twoTimeQuenchedPropagator`: averaging `twoTimeQuenchedPropagator`
  over `maxwellBoltzmannPDF` yields `twoTimeAnnealedPropagator` (`Main.tex` Eq. (28)).
* `integral_maxwellBoltzmannPDF_singleParticleFactor` and
  `integral_maxwellBoltzmannPDF_twoTimeParticleFactor`: velocity-averaging identities for
  `singleParticleFactor` and `twoTimeParticleFactor` (`Main.tex` Eq. (17), line 325).
* `rightCrossIndicator`, `leftCrossIndicator`, `crossingCurrent`, `rightCrossCount`,
  `leftCrossCount`, `totalCurrent`, and `totalCurrent_eq_sub` (`Q_t = R_t - L_t`, `Main.tex`
  line 228).
* `quenchedPosMeasure`, `integral_exp_crossingCurrent_quenchedPosMeasure`,
  `integral_exp_totalCurrent_pi`, `twoTimeQuenchedPosMeasure`,
  `integral_exp_twoTimeCrossing_twoTimeQuenchedPosMeasure`, and `integral_exp_twoTimeCurrent_pi`:
  independent `N`-particle trajectory generating-function factorizations on `Measure.pi`
  (`Main.tex` Eqs. (15a), (23)).

## Source correspondence

* `Main.tex` (`arXiv:2608.25916v1`), Section "Derivation" (`eq: evolution average`, `eq:F g tilde`)
  and Section "Two-time statistics" (`eq:t12 gf`, `eq:F12`, `eq:bi_variate_gauss`, `eq:R12`,
  `eq:tidleC12`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_25916

/-! ### 1. Two-time phase-space Chapman–Kolmogorov marginalization and velocity averaging -/

section PropagatorDerivation

private lemma gaussianPDFReal_mul_linear' {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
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

private lemma integral_gaussianPDFReal_mul_linear' {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (m₁ m₂ θ x : ℝ) :
    (∫ v : ℝ, gaussianPDFReal (m₁ + θ * v) (Real.toNNReal v₁) x *
        gaussianPDFReal m₂ (Real.toNNReal v₂) v) =
      gaussianPDFReal (m₁ + θ * m₂) (Real.toNNReal (v₁ + θ ^ 2 * v₂)) x := by
  simp_rw [gaussianPDFReal_mul_linear' hv₁ hv₂ m₁ m₂ θ x]
  rw [MeasureTheory.integral_const_mul]
  have hw_ne : Real.toNNReal (v₁ * v₂ / (v₁ + θ ^ 2 * v₂)) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    exact div_pos (mul_pos hv₁ hv₂) (by positivity)
  rw [integral_gaussianPDFReal_eq_one _ hw_ne, mul_one]

/-- Integrability of the intermediate-velocity integrand in the two-time Chapman–Kolmogorov
marginalization for `D, \tau, \mathrm{Pe} > 0` and `0 < t_1 < t_2`. -/
theorem integrable_phaseSpacePropagator_twoTime {D τ pe t1 t2 : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (ht1 : 0 < t1) (ht12 : t1 < t2)
    (y u x1 x2 : ℝ) :
    Integrable (fun v1 : ℝ =>
      (∫ v2 : ℝ, phaseSpacePropagator D τ pe (t2 - t1) x1 v1 x2 v2) *
        phaseSpacePropagator D τ pe t1 y u x1 v1) := by
  have ht21 : 0 < t2 - t1 := sub_pos.mpr ht12
  simp_rw [integral_phaseSpacePropagator_vel hD hτ hpe ht21 x1 _ x2]
  have hβ : 0 < phaseSpacePosVar D τ pe t1 := phaseSpacePosVar_pos hD hτ pe ht1
  have hω : 0 < phaseSpaceVelVar D τ pe t1 := phaseSpaceVelVar_pos hD hτ hpe ht1
  have hv21 : 0 < quenchedVar D τ pe (t2 - t1) := quenchedVar_pos hD hτ pe ht21
  let θ1 : ℝ := phaseSpaceTheta τ t1
  let V1 : ℝ := phaseSpacePosVar D τ pe t1 + θ1 ^ 2 * phaseSpaceVelVar D τ pe t1
  have hV1 : 0 < V1 := by dsimp [V1]; positivity
  let μ1 : ℝ := u * Real.exp (-t1 / τ) +
    θ1 * phaseSpaceVelVar D τ pe t1 *
      (x1 - ((y + u * θ1) + θ1 * (u * Real.exp (-t1 / τ)))) / V1
  let w1 : ℝ := phaseSpacePosVar D τ pe t1 * phaseSpaceVelVar D τ pe t1 / V1
  have hw1 : 0 < w1 := div_pos (mul_pos hβ hω) hV1
  let c21 : ℝ := τ * (1 - Real.exp (-(t2 - t1) / τ))
  have hfac : ∀ v1 : ℝ, quenchedPropagator D τ pe (t2 - t1) x1 v1 x2 *
      phaseSpacePropagator D τ pe t1 y u x1 v1 =
      gaussianPDFReal ((y + u * θ1) + θ1 * (u * Real.exp (-t1 / τ))) (Real.toNNReal V1) x1 *
        (gaussianPDFReal (x1 + c21 * μ1)
            (Real.toNNReal (quenchedVar D τ pe (t2 - t1) + c21 ^ 2 * w1)) x2 *
          gaussianPDFReal
            (μ1 + c21 * w1 * (x2 - (x1 + c21 * μ1)) /
              (quenchedVar D τ pe (t2 - t1) + c21 ^ 2 * w1))
            (Real.toNNReal (quenchedVar D τ pe (t2 - t1) * w1 /
              (quenchedVar D τ pe (t2 - t1) + c21 ^ 2 * w1))) v1) := fun v1 => by
    have hp1 : phaseSpacePropagator D τ pe t1 y u x1 v1 =
        gaussianPDFReal ((y + u * θ1) + θ1 * (u * Real.exp (-t1 / τ))) (Real.toNNReal V1) x1 *
          gaussianPDFReal μ1 (Real.toNNReal w1) v1 := by
      rw [phaseSpacePropagator_apply,
        show y + (u + v1) * phaseSpaceTheta τ t1 = (y + u * θ1) + θ1 * v1 by dsimp [θ1]; ring]
      exact gaussianPDFReal_mul_linear' hβ hω _ _ _ x1 v1
    have hq21 : quenchedPropagator D τ pe (t2 - t1) x1 v1 x2 =
        gaussianPDFReal (x1 + c21 * v1) (Real.toNNReal (quenchedVar D τ pe (t2 - t1))) x2 := by
      rw [quenchedPropagator_apply, meanPos_apply]; congr 2; dsimp [c21]; ring
    rw [hp1, hq21,
      show gaussianPDFReal (x1 + c21 * v1) (Real.toNNReal (quenchedVar D τ pe (t2 - t1))) x2 *
        (gaussianPDFReal ((y + u * θ1) + θ1 * (u * Real.exp (-t1 / τ))) (Real.toNNReal V1) x1 *
          gaussianPDFReal μ1 (Real.toNNReal w1) v1) =
        gaussianPDFReal ((y + u * θ1) + θ1 * (u * Real.exp (-t1 / τ))) (Real.toNNReal V1) x1 *
          (gaussianPDFReal (x1 + c21 * v1) (Real.toNNReal (quenchedVar D τ pe (t2 - t1))) x2 *
            gaussianPDFReal μ1 (Real.toNNReal w1) v1) by ring,
      gaussianPDFReal_mul_linear' hv21 hw1 x1 μ1 c21 x2 v1]
  simp_rw [hfac]
  exact ((integrable_gaussianPDFReal _ _).const_mul _).const_mul _

/-- Two-time phase-space Chapman–Kolmogorov marginalization (`Main.tex` lines 305–315,
Eqs. `eq:bi_variate_gauss` and `eq:R12`): integrating the Markov transition product
`g_{t₂ - t₁}(x₂, v₂ | x₁, v₁) g_{t₁}(x₁, v₁ | y, u)` over both velocities `(v₁, v₂)` recovers the
bivariate Gaussian position propagator `twoTimeQuenchedPropagator`. -/
theorem integral_phaseSpacePropagator_twoTime_eq {D τ pe t1 t2 : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (ht1 : 0 < t1) (ht12 : t1 < t2)
    (y u x1 x2 : ℝ) :
    (∫ v1 : ℝ, (∫ v2 : ℝ, phaseSpacePropagator D τ pe (t2 - t1) x1 v1 x2 v2) *
        phaseSpacePropagator D τ pe t1 y u x1 v1) =
      twoTimeQuenchedPropagator D τ pe t1 t2 y u x1 x2 := by
  have ht21 : 0 < t2 - t1 := sub_pos.mpr ht12
  have ht2 : 0 < t2 := ht1.trans ht12
  simp_rw [integral_phaseSpacePropagator_vel hD hτ hpe ht21 x1 _ x2]
  have hβ : 0 < phaseSpacePosVar D τ pe t1 := phaseSpacePosVar_pos hD hτ pe ht1
  have hω : 0 < phaseSpaceVelVar D τ pe t1 := phaseSpaceVelVar_pos hD hτ hpe ht1
  have hv21 : 0 < quenchedVar D τ pe (t2 - t1) := quenchedVar_pos hD hτ pe ht21
  have hS1_pos : 0 < quenchedVar D τ pe t1 := quenchedVar_pos hD hτ pe ht1
  have hS2_pos : 0 < quenchedVar D τ pe t2 := quenchedVar_pos hD hτ pe ht2
  have hs1_pos : 0 < quenchedStd D τ pe t1 := quenchedStd_pos hD hτ pe ht1
  have hs2_pos : 0 < quenchedStd D τ pe t2 := quenchedStd_pos hD hτ pe ht2
  have hR_lt : |quenchedCorrCoeff D τ pe t1 t2| < 1 :=
    abs_quenchedCorrCoeff_lt_one hD hτ pe ht1 ht12
  let θ1 : ℝ := phaseSpaceTheta τ t1
  let S1 : ℝ := quenchedVar D τ pe t1
  have hV1_eq : phaseSpacePosVar D τ pe t1 + θ1 ^ 2 * phaseSpaceVelVar D τ pe t1 = S1 :=
    phaseSpacePosVar_add_mul_phaseSpaceVelVar hD hτ pe t1
  have hmean1_eq : (y + u * θ1) + θ1 * (u * Real.exp (-t1 / τ)) = meanPos τ y u t1 := by
    rw [← meanPos_eq_phaseSpaceTheta hτ y u t1]; dsimp [θ1]; ring
  let μ1 : ℝ := u * Real.exp (-t1 / τ) +
    θ1 * phaseSpaceVelVar D τ pe t1 * (x1 - meanPos τ y u t1) / S1
  let w1 : ℝ := phaseSpacePosVar D τ pe t1 * phaseSpaceVelVar D τ pe t1 / S1
  have hw1 : 0 < w1 := div_pos (mul_pos hβ hω) hS1_pos
  let c21 : ℝ := τ * (1 - Real.exp (-(t2 - t1) / τ))
  have hstep1 : ∀ v1 : ℝ, quenchedPropagator D τ pe (t2 - t1) x1 v1 x2 *
      phaseSpacePropagator D τ pe t1 y u x1 v1 =
      quenchedPropagator D τ pe t1 y u x1 *
        (gaussianPDFReal (x1 + c21 * v1) (Real.toNNReal (quenchedVar D τ pe (t2 - t1))) x2 *
          gaussianPDFReal μ1 (Real.toNNReal w1) v1) := fun v1 => by
    have hp1 : phaseSpacePropagator D τ pe t1 y u x1 v1 =
        quenchedPropagator D τ pe t1 y u x1 * gaussianPDFReal μ1 (Real.toNNReal w1) v1 := by
      rw [phaseSpacePropagator_apply,
        show y + (u + v1) * phaseSpaceTheta τ t1 = (y + u * θ1) + θ1 * v1 by dsimp [θ1]; ring,
        gaussianPDFReal_mul_linear' hβ hω _ _ _ x1 v1, hV1_eq, hmean1_eq,
        quenchedPropagator_apply]
    have hq21 : quenchedPropagator D τ pe (t2 - t1) x1 v1 x2 =
        gaussianPDFReal (x1 + c21 * v1) (Real.toNNReal (quenchedVar D τ pe (t2 - t1))) x2 := by
      rw [quenchedPropagator_apply, meanPos_apply]; congr 2; dsimp [c21]; ring
    rw [hp1, hq21]; ring
  simp_rw [hstep1]
  rw [integral_const_mul, integral_gaussianPDFReal_mul_linear' hv21 hw1 x1 μ1 c21 x2]
  -- Algebraic identification of `θ1 * ω1^2` and `c21 * θ1 * ω1^2`:
  have htheta_rel : (1 + Real.exp (-t1 / τ)) * θ1 = τ * (1 - Real.exp (-t1 / τ)) := by
    have hm := meanPos_eq_phaseSpaceTheta hτ 0 1 t1
    rw [meanPos_apply] at hm
    dsimp [θ1]; linarith
  have htheta_omega : θ1 * phaseSpaceVelVar D τ pe t1 =
      D * pe ^ 2 * (1 - Real.exp (-t1 / τ)) ^ 2 := by
    have hexp2 : Real.exp (-2 * t1 / τ) = (Real.exp (-t1 / τ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hfac2 : 1 - Real.exp (-2 * t1 / τ) =
        (1 - Real.exp (-t1 / τ)) * (1 + Real.exp (-t1 / τ)) := by rw [hexp2]; ring
    rw [phaseSpaceVelVar_apply, hfac2]
    calc θ1 * (D / τ * pe ^ 2 * ((1 - Real.exp (-t1 / τ)) * (1 + Real.exp (-t1 / τ))))
        = ((1 + Real.exp (-t1 / τ)) * θ1) * (D / τ * pe ^ 2 * (1 - Real.exp (-t1 / τ))) := by ring
      _ = (τ * (1 - Real.exp (-t1 / τ))) * (D / τ * pe ^ 2 * (1 - Real.exp (-t1 / τ))) := by
          rw [htheta_rel]
      _ = D * pe ^ 2 * (1 - Real.exp (-t1 / τ)) ^ 2 := by field_simp [hτ.ne']
  have ha1_sq : (driftCoeff D τ pe t1) ^ 2 =
      D * τ * pe ^ 2 * (1 - Real.exp (-t1 / τ)) ^ 2 := by
    rw [driftCoeff_apply, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hc_to : c21 * (θ1 * phaseSpaceVelVar D τ pe t1) =
      quenchedCov12 D τ pe t1 t2 - S1 := by
    rw [htheta_omega, quenchedCov12_apply, ha1_sq]; dsimp [c21, S1]; ring
  have hexp_prod : Real.exp (-(t2 - t1) / τ) * Real.exp (-t1 / τ) = Real.exp (-t2 / τ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmean_cond : x1 + c21 * μ1 =
      meanPos τ y u t2 +
        quenchedCov12 D τ pe t1 t2 * (x1 - meanPos τ y u t1) / S1 := by
    have hb_diff : meanPos τ y u t1 + c21 * (u * Real.exp (-t1 / τ)) = meanPos τ y u t2 := by
      rw [meanPos_apply, meanPos_apply]; dsimp [c21]
      calc y + u * τ * (1 - Real.exp (-t1 / τ)) +
            τ * (1 - Real.exp (-(t2 - t1) / τ)) * (u * Real.exp (-t1 / τ))
          = y + u * τ * (1 - Real.exp (-(t2 - t1) / τ) * Real.exp (-t1 / τ)) := by ring
        _ = y + u * τ * (1 - Real.exp (-t2 / τ)) := by rw [hexp_prod]
    dsimp only [μ1]
    have hS1_ne : S1 ≠ 0 := hS1_pos.ne'
    have hmul_c : c21 * (u * Real.exp (-t1 / τ) +
        θ1 * phaseSpaceVelVar D τ pe t1 * (x1 - meanPos τ y u t1) / S1) =
        c21 * (u * Real.exp (-t1 / τ)) +
          (c21 * (θ1 * phaseSpaceVelVar D τ pe t1)) * (x1 - meanPos τ y u t1) / S1 := by ring
    rw [hmul_c, hc_to, ← hb_diff]
    field_simp [hS1_ne]; ring
  have hvar_sum : quenchedVar D τ pe (t2 - t1) + c21 ^ 2 * phaseSpaceVelVar D τ pe t1 =
      S1 + quenchedVar D τ pe t2 - 2 * quenchedCov12 D τ pe t1 t2 := by
    rw [quenchedVar_sub_two_mul_quenchedCov12_add hD.le hτ pe t1 t2]
    rw [quenchedVar_apply, driftCoeff_apply, driftCoeff_apply, driftCoeff_apply,
      phaseSpaceVelVar_apply]
    have hsq21 : (pe * √(D * τ) * (1 - Real.exp (-(t2 - t1) / τ))) ^ 2 =
        D * τ * pe ^ 2 * (1 - Real.exp (-(t2 - t1) / τ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hsq_diff : (pe * √(D * τ) * (1 - Real.exp (-t1 / τ)) -
        pe * √(D * τ) * (1 - Real.exp (-t2 / τ))) ^ 2 =
        D * τ * pe ^ 2 * (Real.exp (-t2 / τ) - Real.exp (-t1 / τ)) ^ 2 := by
      have h1 : pe * √(D * τ) * (1 - Real.exp (-t1 / τ)) -
          pe * √(D * τ) * (1 - Real.exp (-t2 / τ)) =
          pe * √(D * τ) * (Real.exp (-t2 / τ) - Real.exp (-t1 / τ)) := by ring
      rw [h1, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hexp2 : Real.exp (-2 * t1 / τ) = (Real.exp (-t1 / τ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hsq21, hsq_diff, hexp2, ← hexp_prod]
    dsimp [c21]
    field_simp [hτ.ne']; ring
  have hvar_cond : quenchedVar D τ pe (t2 - t1) + c21 ^ 2 * w1 =
      (S1 * quenchedVar D τ pe t2 - quenchedCov12 D τ pe t1 t2 ^ 2) / S1 := by
    have hS1_ne : S1 ≠ 0 := hS1_pos.ne'
    have hβ_eq : phaseSpacePosVar D τ pe t1 = S1 - θ1 ^ 2 * phaseSpaceVelVar D τ pe t1 := by
      linarith [hV1_eq]
    dsimp only [w1]
    rw [hβ_eq]
    have hnum : c21 ^ 2 * ((S1 - θ1 ^ 2 * phaseSpaceVelVar D τ pe t1) *
        phaseSpaceVelVar D τ pe t1 / S1) =
        c21 ^ 2 * phaseSpaceVelVar D τ pe t1 -
          (c21 * (θ1 * phaseSpaceVelVar D τ pe t1)) ^ 2 / S1 := by
      field_simp [hS1_ne]
    rw [hnum, hc_to,
      show quenchedVar D τ pe (t2 - t1) +
          (c21 ^ 2 * phaseSpaceVelVar D τ pe t1 -
            (quenchedCov12 D τ pe t1 t2 - S1) ^ 2 / S1) =
        (quenchedVar D τ pe (t2 - t1) + c21 ^ 2 * phaseSpaceVelVar D τ pe t1) -
          (quenchedCov12 D τ pe t1 t2 - S1) ^ 2 / S1 by ring,
      hvar_sum]
    field_simp [hS1_ne]; ring
  rw [hmean_cond, hvar_cond]
  -- Match with `twoTimeQuenchedPropagator` via `bivariateStdGaussianPDF_eq_std_conditional_mul`:
  let R : ℝ := quenchedCorrCoeff D τ pe t1 t2
  let s1 : ℝ := quenchedStd D τ pe t1
  let s2 : ℝ := quenchedStd D τ pe t2
  have hS1_ne : S1 ≠ 0 := hS1_pos.ne'
  have hs1_ne : s1 ≠ 0 := hs1_pos.ne'
  have hs2_ne : s2 ≠ 0 := hs2_pos.ne'
  have hs1_sq : s1 ^ 2 = S1 := by
    dsimp only [s1, S1]; rw [quenchedStd_apply]; exact Real.sq_sqrt hS1_pos.le
  have hs2_sq : s2 ^ 2 = quenchedVar D τ pe t2 := by
    dsimp only [s2]; rw [quenchedStd_apply]; exact Real.sq_sqrt hS2_pos.le
  have h1R : 0 < 1 - R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg R]
  have hsig_pos : 0 < s2 * √(1 - R ^ 2) := mul_pos hs2_pos (Real.sqrt_pos.mpr h1R)
  rw [twoTimeQuenchedPropagator_apply,
    bivariateStdGaussianPDF_eq_std_conditional_mul _ _ hR_lt]
  have hp1_std : quenchedPropagator D τ pe t1 y u x1 =
      gaussianPDFReal 0 1 ((x1 - meanPos τ y u t1) / s1) / s1 := by
    rw [quenchedPropagator_apply, gaussianPDFReal_eq_gaussianPDFReal_zero_one,
      Real.coe_toNNReal _ hS1_pos.le, ← quenchedStd_apply]
  have hm_eq : meanPos τ y u t2 + quenchedCov12 D τ pe t1 t2 * (x1 - meanPos τ y u t1) / S1 =
      meanPos τ y u t2 + s2 * R * ((x1 - meanPos τ y u t1) / s1) := by
    rw [show R = quenchedCorrCoeff D τ pe t1 t2 from rfl, quenchedCorrCoeff_apply]
    change meanPos τ y u t2 + quenchedCov12 D τ pe t1 t2 * (x1 - meanPos τ y u t1) / S1 =
      meanPos τ y u t2 + s2 * (quenchedCov12 D τ pe t1 t2 / (s1 * s2)) *
        ((x1 - meanPos τ y u t1) / s1)
    rw [← hs1_sq]
    field_simp [hs1_ne, hs2_ne]
  have hv_eq : (S1 * quenchedVar D τ pe t2 - quenchedCov12 D τ pe t1 t2 ^ 2) / S1 =
      (s2 * √(1 - R ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1R.le, hs2_sq,
      show R = quenchedCorrCoeff D τ pe t1 t2 from rfl, quenchedCorrCoeff_apply]
    change (S1 * quenchedVar D τ pe t2 - quenchedCov12 D τ pe t1 t2 ^ 2) / S1 =
      quenchedVar D τ pe t2 * (1 - (quenchedCov12 D τ pe t1 t2 / (s1 * s2)) ^ 2)
    rw [div_pow, mul_pow, hs1_sq, hs2_sq]
    field_simp [hS1_ne, hS2_pos.ne']
  rw [hm_eq, hv_eq, gaussianPDFReal_eq_gaussianPDFReal_zero_one,
    Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq hsig_pos.le, hp1_std]
  have harg : (x2 - (meanPos τ y u t2 + s2 * R * ((x1 - meanPos τ y u t1) / s1))) /
      (s2 * √(1 - R ^ 2)) =
      ((x2 - meanPos τ y u t2) / s2 - R * ((x1 - meanPos τ y u t1) / s1)) / √(1 - R ^ 2) := by
    field_simp [hs1_ne, hs2_ne, (Real.sqrt_pos.mpr h1R).ne']; ring
  rw [harg]; dsimp only [s1, s2]; ring

private lemma bivariatePDF_div_eq_quad {m1 m2 s1 s2 K x1 x2 : ℝ}
    (hs1 : 0 < s1) (hs2 : 0 < s2) (hK : K ^ 2 < s1 ^ 2 * s2 ^ 2) :
    bivariateStdGaussianPDF ((x1 - m1) / s1) ((x2 - m2) / s2) (K / (s1 * s2)) / (s1 * s2) =
      (2 * π * √(s1 ^ 2 * s2 ^ 2 - K ^ 2))⁻¹ *
        Real.exp (-(s2 ^ 2 * (x1 - m1) ^ 2 - 2 * K * (x1 - m1) * (x2 - m2) +
          s1 ^ 2 * (x2 - m2) ^ 2) / (2 * (s1 ^ 2 * s2 ^ 2 - K ^ 2))) := by
  have hs12 : 0 < s1 * s2 := mul_pos hs1 hs2
  have hΔ : 0 < s1 ^ 2 * s2 ^ 2 - K ^ 2 := sub_pos.mpr hK
  have hρ : |K / (s1 * s2)| < 1 := by
    rw [abs_div, abs_of_pos hs12, div_lt_one hs12]
    have hsq : K ^ 2 < (s1 * s2) ^ 2 := by rw [mul_pow]; exact hK
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq hs12.le)
  rw [bivariateStdGaussianPDF_of_abs_lt_one hρ]
  have h1ρ : 1 - (K / (s1 * s2)) ^ 2 = (s1 ^ 2 * s2 ^ 2 - K ^ 2) / (s1 * s2) ^ 2 := by
    rw [div_pow, mul_pow]; field_simp [hs1.ne', hs2.ne']
  have hpref : (2 * π * √(1 - (K / (s1 * s2)) ^ 2))⁻¹ / (s1 * s2) =
      (2 * π * √(s1 ^ 2 * s2 ^ 2 - K ^ 2))⁻¹ := by
    rw [h1ρ, Real.sqrt_div hΔ.le, Real.sqrt_sq hs12.le]
    field_simp [hs12.ne', (Real.sqrt_pos.mpr hΔ).ne', pi_pos.ne']
  have hexp : -(((x1 - m1) / s1) ^ 2 - 2 * (K / (s1 * s2)) * ((x1 - m1) / s1) * ((x2 - m2) / s2) +
      ((x2 - m2) / s2) ^ 2) / (2 * (1 - (K / (s1 * s2)) ^ 2)) =
      -(s2 ^ 2 * (x1 - m1) ^ 2 - 2 * K * (x1 - m1) * (x2 - m2) +
        s1 ^ 2 * (x2 - m2) ^ 2) / (2 * (s1 ^ 2 * s2 ^ 2 - K ^ 2)) := by
    rw [h1ρ]
    field_simp [hs1.ne', hs2.ne', hΔ.ne']
  rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, hpref, hexp]

/-- Pointwise factorization of `maxwellBoltzmannPDF * twoTimeQuenchedPropagator` into
`twoTimeAnnealedPropagator` times the conditional Gaussian density of the initial velocity `u`. -/
private lemma mb_mul_twoTimeQuenchedPropagator_eq {D τ pe t1 t2 : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (ht1 : 0 < t1) (ht12 : t1 < t2)
    (y u x1 x2 : ℝ) :
    let vu := D * pe ^ 2 / τ
    let S1 := quenchedVar D τ pe t1
    let S2 := quenchedVar D τ pe t2
    let C := quenchedCov12 D τ pe t1 t2
    let Δ := S1 * S2 - C ^ 2
    let Δt := annealedVar D τ pe t1 * annealedVar D τ pe t2 - annealedCov12 D τ pe t1 t2 ^ 2
    let c1 := τ * (1 - Real.exp (-t1 / τ))
    let c2 := τ * (1 - Real.exp (-t2 / τ))
    let d1 := x1 - y
    let d2 := x2 - y
    let μu := vu * (S2 * d1 * c1 - C * (d1 * c2 + d2 * c1) + S1 * d2 * c2) / Δt
    let wu := vu * Δ / Δt
    maxwellBoltzmannPDF D τ pe u * twoTimeQuenchedPropagator D τ pe t1 t2 y u x1 x2 =
      twoTimeAnnealedPropagator D τ pe t1 t2 y x1 x2 *
        gaussianPDFReal μu (Real.toNNReal wu) u := by
  intro vu S1 S2 C Δ Δt c1 c2 d1 d2 μu wu
  have ht2 : 0 < t2 := ht1.trans ht12
  have hvu : 0 < vu := by dsimp [vu]; positivity
  have hS1 : 0 < S1 := quenchedVar_pos hD hτ pe ht1
  have hS2 : 0 < S2 := quenchedVar_pos hD hτ pe ht2
  have hs1 : 0 < quenchedStd D τ pe t1 := quenchedStd_pos hD hτ pe ht1
  have hs2 : 0 < quenchedStd D τ pe t2 := quenchedStd_pos hD hτ pe ht2
  have hs1a : 0 < annealedStd D τ pe t1 := annealedStd_pos hD hτ pe ht1
  have hs2a : 0 < annealedStd D τ pe t2 := annealedStd_pos hD hτ pe ht2
  have hS1a : 0 < annealedVar D τ pe t1 := annealedVar_pos hD hτ pe ht1
  have hS2a : 0 < annealedVar D τ pe t2 := annealedVar_pos hD hτ pe ht2
  have hΔ : 0 < Δ := sub_pos.mpr (quenchedCov12_sq_lt hD hτ pe ht1 ht12)
  have hΔt : 0 < Δt := sub_pos.mpr (annealedCov12_sq_lt hD hτ pe ht1 ht12)
  have hwu : 0 < wu := div_pos (mul_pos hvu hΔ) hΔt
  have hq_quad : twoTimeQuenchedPropagator D τ pe t1 t2 y u x1 x2 =
      (2 * π * √Δ)⁻¹ * Real.exp (-(S2 * (d1 - c1 * u) ^ 2 -
        2 * C * (d1 - c1 * u) * (d2 - c2 * u) + S1 * (d2 - c2 * u) ^ 2) / (2 * Δ)) := by
    rw [twoTimeQuenchedPropagator_apply, quenchedCorrCoeff_apply]
    have hsq1 : quenchedStd D τ pe t1 ^ 2 = S1 := by
      rw [quenchedStd_apply]; exact Real.sq_sqrt hS1.le
    have hsq2 : quenchedStd D τ pe t2 ^ 2 = S2 := by
      rw [quenchedStd_apply]; exact Real.sq_sqrt hS2.le
    have hK : C ^ 2 < quenchedStd D τ pe t1 ^ 2 * quenchedStd D τ pe t2 ^ 2 := by
      rw [hsq1, hsq2]; exact quenchedCov12_sq_lt hD hτ pe ht1 ht12
    rw [bivariatePDF_div_eq_quad hs1 hs2 hK, hsq1, hsq2]
    have hd1 : x1 - meanPos τ y u t1 = d1 - c1 * u := by
      rw [meanPos_apply]; dsimp [d1, c1]; ring
    have hd2 : x2 - meanPos τ y u t2 = d2 - c2 * u := by
      rw [meanPos_apply]; dsimp [d2, c2]; ring
    rw [hd1, hd2]
  have ha_quad : twoTimeAnnealedPropagator D τ pe t1 t2 y x1 x2 =
      (2 * π * √Δt)⁻¹ * Real.exp (-(annealedVar D τ pe t2 * d1 ^ 2 -
        2 * annealedCov12 D τ pe t1 t2 * d1 * d2 +
        annealedVar D τ pe t1 * d2 ^ 2) / (2 * Δt)) := by
    rw [twoTimeAnnealedPropagator_apply, annealedCorrCoeff_apply]
    have hsq1 : annealedStd D τ pe t1 ^ 2 = annealedVar D τ pe t1 := by
      rw [annealedStd_apply]; exact Real.sq_sqrt hS1a.le
    have hsq2 : annealedStd D τ pe t2 ^ 2 = annealedVar D τ pe t2 := by
      rw [annealedStd_apply]; exact Real.sq_sqrt hS2a.le
    have hK : annealedCov12 D τ pe t1 t2 ^ 2 <
        annealedStd D τ pe t1 ^ 2 * annealedStd D τ pe t2 ^ 2 := by
      rw [hsq1, hsq2]; exact annealedCov12_sq_lt hD hτ pe ht1 ht12
    rw [bivariatePDF_div_eq_quad hs1a hs2a hK, hsq1, hsq2]
  have hmb_vu : maxwellBoltzmannPDF D τ pe u = gaussianPDFReal 0 (Real.toNNReal vu) u :=
    maxwellBoltzmannPDF_apply D τ pe u
  rw [hq_quad, ha_quad, hmb_vu, gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [Real.coe_toNNReal vu hvu.le, Real.coe_toNNReal wu hwu.le, sub_zero]
  have hpref : (√(2 * π * vu))⁻¹ * (2 * π * √Δ)⁻¹ =
      (2 * π * √Δt)⁻¹ * (√(2 * π * wu))⁻¹ := by
    have h1 : √(2 * π * vu) * √Δ = √(2 * π * wu) * √Δt := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1; dsimp [wu]; field_simp [hΔt.ne']
    rw [← mul_inv, ← mul_inv]
    congr 1
    calc √(2 * π * vu) * (2 * π * √Δ)
        = 2 * π * (√(2 * π * vu) * √Δ) := by ring
      _ = 2 * π * (√(2 * π * wu) * √Δt) := by rw [h1]
      _ = 2 * π * √Δt * √(2 * π * wu) := by ring
  have hS1t_eq : annealedVar D τ pe t1 = S1 + c1 ^ 2 * vu := by
    have h := quenchedVar_add_velVar_eq_annealedVar hD.le hτ pe t1
    dsimp [S1, c1, vu]; linarith
  have hS2t_eq : annealedVar D τ pe t2 = S2 + c2 ^ 2 * vu := by
    have h := quenchedVar_add_velVar_eq_annealedVar hD.le hτ pe t2
    dsimp [S2, c2, vu]; linarith
  have hCt_eq : annealedCov12 D τ pe t1 t2 = C + c1 * c2 * vu := by
    rw [annealedCov12_eq_quenchedCov12_add hD.le hτ pe t1 t2]
    have hprod : driftCoeff D τ pe t1 * driftCoeff D τ pe t2 = c1 * c2 * vu := by
      rw [driftCoeff_apply, driftCoeff_apply]; dsimp [c1, c2, vu]
      calc pe * √(D * τ) * (1 - Real.exp (-t1 / τ)) *
            (pe * √(D * τ) * (1 - Real.exp (-t2 / τ)))
          = pe ^ 2 * (√(D * τ) * √(D * τ)) *
              (1 - Real.exp (-t1 / τ)) * (1 - Real.exp (-t2 / τ)) := by ring
        _ = pe ^ 2 * (D * τ) * (1 - Real.exp (-t1 / τ)) * (1 - Real.exp (-t2 / τ)) := by
            rw [Real.mul_self_sqrt (by positivity)]
        _ = τ * (1 - Real.exp (-t1 / τ)) * (τ * (1 - Real.exp (-t2 / τ))) *
              (D * pe ^ 2 / τ) := by field_simp [hτ.ne']
    dsimp [C]; rw [hprod]
  have hΔt_eq : Δt = (S1 + c1 ^ 2 * vu) * (S2 + c2 ^ 2 * vu) - (C + c1 * c2 * vu) ^ 2 := by
    dsimp only [Δt]; rw [hS1t_eq, hS2t_eq, hCt_eq]
  have hexp : -u ^ 2 / (2 * vu) + -(S2 * (d1 - c1 * u) ^ 2 -
      2 * C * (d1 - c1 * u) * (d2 - c2 * u) + S1 * (d2 - c2 * u) ^ 2) / (2 * Δ) =
      -(annealedVar D τ pe t2 * d1 ^ 2 - 2 * annealedCov12 D τ pe t1 t2 * d1 * d2 +
        annealedVar D τ pe t1 * d2 ^ 2) / (2 * Δt) + -(u - μu) ^ 2 / (2 * wu) := by
    dsimp only [μu, wu]
    rw [hS1t_eq, hS2t_eq, hCt_eq]
    field_simp [hvu.ne', hΔ.ne', hΔt.ne']
    rw [hΔt_eq]; dsimp only [Δ]; ring
  rw [mul_mul_mul_comm, ← Real.exp_add, hpref, hexp, Real.exp_add, mul_mul_mul_comm]

/-- Integrability of `u ↦ maxwellBoltzmannPDF D τ pe u * twoTimeQuenchedPropagator ... u x1 x2`. -/
theorem integrable_maxwellBoltzmannPDF_twoTimeQuenchedPropagator {D τ pe t1 t2 : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (ht1 : 0 < t1) (ht12 : t1 < t2)
    (y x1 x2 : ℝ) :
    Integrable (fun u : ℝ =>
      maxwellBoltzmannPDF D τ pe u * twoTimeQuenchedPropagator D τ pe t1 t2 y u x1 x2) := by
  simp_rw [mb_mul_twoTimeQuenchedPropagator_eq hD hτ hpe ht1 ht12 y _ x1 x2]
  exact (integrable_gaussianPDFReal _ _).const_mul _

/-- Averaging `twoTimeQuenchedPropagator` over the stationary Maxwell–Boltzmann initial velocity
distribution yields `twoTimeAnnealedPropagator` (`Main.tex` lines 325–328, `eq:tidleC12`). -/
theorem integral_maxwellBoltzmannPDF_twoTimeQuenchedPropagator {D τ pe t1 t2 : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (ht1 : 0 < t1) (ht12 : t1 < t2)
    (y x1 x2 : ℝ) :
    (∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        twoTimeQuenchedPropagator D τ pe t1 t2 y u x1 x2) =
      twoTimeAnnealedPropagator D τ pe t1 t2 y x1 x2 := by
  simp_rw [mb_mul_twoTimeQuenchedPropagator_eq hD hτ hpe ht1 ht12 y _ x1 x2]
  rw [integral_const_mul]
  have hwu_pos : 0 < (D * pe ^ 2 / τ) *
      (quenchedVar D τ pe t1 * quenchedVar D τ pe t2 - quenchedCov12 D τ pe t1 t2 ^ 2) /
      (annealedVar D τ pe t1 * annealedVar D τ pe t2 - annealedCov12 D τ pe t1 t2 ^ 2) :=
    div_pos (mul_pos (by positivity) (sub_pos.mpr (quenchedCov12_sq_lt hD hτ pe ht1 ht12)))
      (sub_pos.mpr (annealedCov12_sq_lt hD hτ pe ht1 ht12))
  have hwu_ne : Real.toNNReal ((D * pe ^ 2 / τ) *
      (quenchedVar D τ pe t1 * quenchedVar D τ pe t2 - quenchedCov12 D τ pe t1 t2 ^ 2) /
      (annealedVar D τ pe t1 * annealedVar D τ pe t2 - annealedCov12 D τ pe t1 t2 ^ 2)) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hwu_pos
  rw [integral_gaussianPDFReal_eq_one _ hwu_ne, mul_one]

private lemma integral_add4 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f1 f2 f3 f4 : α → ℝ} (h1 : Integrable f1 μ) (h2 : Integrable f2 μ)
    (h3 : Integrable f3 μ) (h4 : Integrable f4 μ) :
    (∫ x, f1 x + f2 x + f3 x + f4 x ∂μ) =
      (∫ x, f1 x ∂μ) + (∫ x, f2 x ∂μ) + (∫ x, f3 x ∂μ) + (∫ x, f4 x ∂μ) := by
  have h12 : Integrable (fun x => f1 x + f2 x) μ := h1.add h2
  have h123 : Integrable (fun x => f1 x + f2 x + f3 x) μ := h12.add h3
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]

/-- Velocity-averaging identity `\int p(u)\,F_{(t_1, t_2)}(\boldsymbol{\lambda}, y, u)\,du =
F_{(t_1, t_2)}(\boldsymbol{\lambda}, y)` (`Main.tex` line 325). -/
theorem integral_maxwellBoltzmannPDF_twoTimeParticleFactor {D τ pe t1 t2 : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (ht1 : 0 < t1) (ht12 : t1 < t2)
    (lam1 lam2 y : ℝ) :
    (∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u) =
      twoTimeAnnealedFactor D τ pe t1 t2 lam1 lam2 y := by
  have ht2 : 0 < t2 := ht1.trans ht12
  have hs1 := quenchedStd_pos hD hτ pe ht1
  have hs2 := quenchedStd_pos hD hτ pe ht2
  have hR := (abs_quenchedCorrCoeff_lt_one hD hτ pe ht1 ht12).le
  have hmb : Integrable (fun u : ℝ => maxwellBoltzmannPDF D τ pe u) := by
    simp_rw [maxwellBoltzmannPDF_apply]; exact integrable_gaussianPDFReal 0 _
  have hmb_m : Measurable (maxwellBoltzmannPDF D τ pe) := by
    rw [funext (maxwellBoltzmannPDF_apply D τ pe)]; exact measurable_gaussianPDFReal 0 _
  let s0 : ℝ := √(D * pe ^ 2 / τ)
  have hs0 : 0 < s0 := Real.sqrt_pos.mpr (by positivity)
  have hbranch : ∀ {sgn : ℝ}, sgn ^ 2 = 1 → ∀ l1 l2 : ℝ,
      (∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        (1 + (Real.exp l1 - 1) * cdf (gaussianReal 0 1)
            (sgn * meanPos τ y u t1 / quenchedStd D τ pe t1) +
         (Real.exp l2 - 1) * cdf (gaussianReal 0 1)
            (sgn * meanPos τ y u t2 / quenchedStd D τ pe t2) +
         (Real.exp l1 - 1) * (Real.exp l2 - 1) *
            bivariateStdGaussianCDF (sgn * meanPos τ y u t1 / quenchedStd D τ pe t1)
              (sgn * meanPos τ y u t2 / quenchedStd D τ pe t2)
              (quenchedCorrCoeff D τ pe t1 t2))) =
      1 + (Real.exp l1 - 1) * cdf (gaussianReal 0 1) (sgn * y / annealedStd D τ pe t1) +
      (Real.exp l2 - 1) * cdf (gaussianReal 0 1) (sgn * y / annealedStd D τ pe t2) +
      (Real.exp l1 - 1) * (Real.exp l2 - 1) *
        bivariateStdGaussianCDF (sgn * y / annealedStd D τ pe t1)
          (sgn * y / annealedStd D τ pe t2) (annealedCorrCoeff D τ pe t1 t2) := by
    intro sgn hsgn l1 l2
    let f1 : ℝ → ℝ := fun u =>
      cdf (gaussianReal 0 1) (sgn * meanPos τ y u t1 / quenchedStd D τ pe t1)
    let f2 : ℝ → ℝ := fun u =>
      cdf (gaussianReal 0 1) (sgn * meanPos τ y u t2 / quenchedStd D τ pe t2)
    let f12 : ℝ → ℝ := fun u => bivariateStdGaussianCDF
      (sgn * meanPos τ y u t1 / quenchedStd D τ pe t1)
      (sgn * meanPos τ y u t2 / quenchedStd D τ pe t2) (quenchedCorrCoeff D τ pe t1 t2)
    have hf1_m : Measurable f1 :=
      (monotone_cdf _).measurable.comp (by simp only [meanPos_apply]; fun_prop)
    have hf2_m : Measurable f2 :=
      (monotone_cdf _).measurable.comp (by simp only [meanPos_apply]; fun_prop)
    have hf12_m : Measurable f12 := (measurable_bivariateStdGaussianCDF _).comp
      (Measurable.prodMk (by simp only [meanPos_apply]; fun_prop)
        (by simp only [meanPos_apply]; fun_prop))
    have hbdd_int : ∀ {g : ℝ → ℝ}, Measurable g → (∀ u, 0 ≤ g u ∧ g u ≤ 1) →
        Integrable (fun u => maxwellBoltzmannPDF D τ pe u * g u) := fun {g} hg hgb =>
      hmb.mono' (hmb_m.mul hg).aestronglyMeasurable (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (maxwellBoltzmannPDF_nonneg D τ pe u),
          abs_of_nonneg (hgb u).1]
        exact mul_le_of_le_one_right (maxwellBoltzmannPDF_nonneg D τ pe u) (hgb u).2)
    have hi1 := hbdd_int hf1_m (fun _ => ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
    have hi2 := hbdd_int hf2_m (fun _ => ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
    have hi12 := hbdd_int hf12_m
      (fun _ => ⟨bivariateStdGaussianCDF_nonneg _ _ _, bivariateStdGaussianCDF_le_one _ _ _⟩)
    have hstd : ∀ {g : ℝ → ℝ}, Measurable g →
        (∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * g u) =
          ∫ z : ℝ, gaussianPDFReal 0 1 z * g (s0 * z) := fun {g} _ => by
      have hs0_ne : s0 ≠ 0 := hs0.ne'
      have hsc := Measure.integral_comp_mul_left
        (fun u : ℝ => maxwellBoltzmannPDF D τ pe u * g u) s0
      rw [abs_of_pos (inv_pos.mpr hs0), smul_eq_mul] at hsc
      have hsc' : (∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * g u) =
          s0 * ∫ z : ℝ, maxwellBoltzmannPDF D τ pe (s0 * z) * g (s0 * z) := by
        rw [hsc, ← mul_assoc, mul_inv_cancel₀ hs0_ne, one_mul]
      rw [hsc', ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      rw [maxwellBoltzmannPDF_apply, gaussianPDFReal_eq_gaussianPDFReal_zero_one,
        Real.coe_toNNReal _ (by positivity), sub_zero]
      change s0 * (gaussianPDFReal 0 1 (s0 * z / s0) / s0 * g (s0 * z)) =
        gaussianPDFReal 0 1 z * g (s0 * z)
      rw [mul_div_cancel_left₀ z hs0_ne]
      field_simp [hs0_ne]
    have hs_var : ∀ t : ℝ, quenchedVar D τ pe t + (-sgn * driftCoeff D τ pe t) ^ 2 =
        annealedVar D τ pe t := fun t => by
      rw [mul_pow, neg_sq, hsgn, one_mul, quenchedVar_apply]; ring
    have hd_eq : ∀ t z : ℝ, τ * (1 - Real.exp (-t / τ)) * (s0 * z) =
        driftCoeff D τ pe t * z := fun t z => by
      dsimp only [s0]; rw [driftCoeff_apply]
      have hsq_r : τ * √(D * pe ^ 2 / τ) = pe * √(D * τ) := by
        have h1 : √(D * pe ^ 2 / τ) = pe * √(D / τ) := by
          rw [show D * pe ^ 2 / τ = pe ^ 2 * (D / τ) by ring,
            Real.sqrt_mul (sq_nonneg pe), Real.sqrt_sq hpe.le]
        rw [h1, mul_left_comm τ pe]
        nth_rw 1 [← Real.sqrt_sq hτ.le]
        rw [← Real.sqrt_mul (sq_nonneg τ)]
        congr 2; field_simp [hτ.ne']
      calc τ * (1 - Real.exp (-t / τ)) * (√(D * pe ^ 2 / τ) * z)
          = (τ * √(D * pe ^ 2 / τ)) * (1 - Real.exp (-t / τ)) * z := by ring
        _ = pe * √(D * τ) * (1 - Real.exp (-t / τ)) * z := by rw [hsq_r]
    have hv1 : ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * f1 u =
        cdf (gaussianReal 0 1) (sgn * y / annealedStd D τ pe t1) := by
      rw [hstd hf1_m]
      have hrew : (fun z : ℝ => gaussianPDFReal 0 1 z * f1 (s0 * z)) = fun z =>
          gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1)
            ((sgn * y - (-sgn * driftCoeff D τ pe t1) * z) / quenchedStd D τ pe t1) := by
        ext z; dsimp only [f1]; rw [meanPos_apply]
        have hm := hd_eq t1 z; congr 3; linear_combination sgn * hm
      rw [hrew, integral_gaussianReal_cdf hs1 (-sgn * driftCoeff D τ pe t1) (sgn * y),
        quenchedStd_apply, Real.sq_sqrt (quenchedVar_pos hD hτ pe ht1).le, hs_var t1,
        ← annealedStd_apply]
    have hv2 : ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * f2 u =
        cdf (gaussianReal 0 1) (sgn * y / annealedStd D τ pe t2) := by
      rw [hstd hf2_m]
      have hrew : (fun z : ℝ => gaussianPDFReal 0 1 z * f2 (s0 * z)) = fun z =>
          gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1)
            ((sgn * y - (-sgn * driftCoeff D τ pe t2) * z) / quenchedStd D τ pe t2) := by
        ext z; dsimp only [f2]; rw [meanPos_apply]
        have hm := hd_eq t2 z; congr 3; linear_combination sgn * hm
      rw [hrew, integral_gaussianReal_cdf hs2 (-sgn * driftCoeff D τ pe t2) (sgn * y),
        quenchedStd_apply, Real.sq_sqrt (quenchedVar_pos hD hτ pe ht2).le, hs_var t2,
        ← annealedStd_apply]
    have hv12 : ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * f12 u =
        bivariateStdGaussianCDF (sgn * y / annealedStd D τ pe t1)
          (sgn * y / annealedStd D τ pe t2) (annealedCorrCoeff D τ pe t1 t2) := by
      rw [hstd hf12_m]
      have hrew : (fun z : ℝ => gaussianPDFReal 0 1 z * f12 (s0 * z)) = fun z =>
          gaussianPDFReal 0 1 z * bivariateStdGaussianCDF
            ((sgn * y - (-sgn * driftCoeff D τ pe t1) * z) / quenchedStd D τ pe t1)
            ((sgn * y - (-sgn * driftCoeff D τ pe t2) * z) / quenchedStd D τ pe t2)
            (quenchedCorrCoeff D τ pe t1 t2) := by
        ext z; dsimp only [f12]; rw [meanPos_apply, meanPos_apply]
        have hm1 := hd_eq t1 z; have hm2 := hd_eq t2 z
        congr 2
        · congr 1; linear_combination sgn * hm1
        · congr 1; linear_combination sgn * hm2
      rw [hrew, integral_gaussianReal_bivariateStdGaussianCDF hs1 hs2 hR
        (-sgn * driftCoeff D τ pe t1) (-sgn * driftCoeff D τ pe t2) (sgn * y) (sgn * y),
        quenchedStd_apply, quenchedStd_apply,
        Real.sq_sqrt (quenchedVar_pos hD hτ pe ht1).le,
        Real.sq_sqrt (quenchedVar_pos hD hτ pe ht2).le, hs_var t1, hs_var t2,
        ← annealedStd_apply, ← annealedStd_apply, ← quenchedStd_apply, ← quenchedStd_apply]
      have hcov : quenchedCorrCoeff D τ pe t1 t2 * quenchedStd D τ pe t1 * quenchedStd D τ pe t2 +
          (-sgn * driftCoeff D τ pe t1) * (-sgn * driftCoeff D τ pe t2) =
          annealedCov12 D τ pe t1 t2 := by
        rw [quenchedCorrCoeff_apply, mul_assoc (quenchedCov12 D τ pe t1 t2 / _),
          div_mul_cancel₀ _ (mul_pos hs1 hs2).ne',
          show (-sgn * driftCoeff D τ pe t1) * (-sgn * driftCoeff D τ pe t2) =
            sgn ^ 2 * (driftCoeff D τ pe t1 * driftCoeff D τ pe t2) by ring, hsgn, one_mul,
          annealedCov12_eq_quenchedCov12_add hD.le hτ pe t1 t2]
      rw [hcov, ← annealedCorrCoeff_apply]
    have hexpand : (fun u : ℝ => maxwellBoltzmannPDF D τ pe u *
        (1 + (Real.exp l1 - 1) * f1 u + (Real.exp l2 - 1) * f2 u +
          (Real.exp l1 - 1) * (Real.exp l2 - 1) * f12 u)) =
        fun u : ℝ => maxwellBoltzmannPDF D τ pe u +
          (Real.exp l1 - 1) * (maxwellBoltzmannPDF D τ pe u * f1 u) +
          (Real.exp l2 - 1) * (maxwellBoltzmannPDF D τ pe u * f2 u) +
          ((Real.exp l1 - 1) * (Real.exp l2 - 1)) *
            (maxwellBoltzmannPDF D τ pe u * f12 u) := funext fun _ => by ring
    change ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
      (1 + (Real.exp l1 - 1) * f1 u + (Real.exp l2 - 1) * f2 u +
        (Real.exp l1 - 1) * (Real.exp l2 - 1) * f12 u) = _
    rw [hexpand, integral_add4 hmb (hi1.const_mul _) (hi2.const_mul _) (hi12.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_const_mul, integral_maxwellBoltzmannPDF hD hτ hpe, hv1, hv2, hv12]
  by_cases hy : y ≤ 0
  · have hbr := hbranch (by norm_num : (1 : ℝ) ^ 2 = 1) lam1 lam2
    simp_rw [one_mul] at hbr
    calc _ = _ := integral_congr_ae (ae_of_all _ fun u => by
          rw [twoTimeParticleFactor_of_nonpos hy, singleParticleFactor_of_nonpos hy,
            singleParticleFactor_of_nonpos hy,
            integral_Ioi_quenchedPropagator_eq_cdf hD hτ pe ht1 y u,
            integral_Ioi_quenchedPropagator_eq_cdf hD hτ pe ht2 y u,
            integral_Ioi_twoTimeQuenchedPropagator hD hτ pe ht1 ht12 y u]; ring)
      _ = _ := hbr
      _ = _ := by
          rw [twoTimeAnnealedFactor_of_nonpos hy, annealedParticleFactor_of_nonpos hy,
            annealedParticleFactor_of_nonpos hy,
            integral_Ioi_annealedPropagator_eq_cdf hD hτ pe ht1 y,
            integral_Ioi_annealedPropagator_eq_cdf hD hτ pe ht2 y,
            integral_Ioi_twoTimeAnnealedPropagator hD hτ pe ht1 ht12 y]; ring
  · have hy' : 0 < y := lt_of_not_ge hy
    have hbr := hbranch (by norm_num : (-1 : ℝ) ^ 2 = 1) (-lam1) (-lam2)
    simp_rw [neg_one_mul] at hbr
    calc _ = _ := integral_congr_ae (ae_of_all _ fun u => by
          rw [twoTimeParticleFactor_of_pos hy', singleParticleFactor_of_pos hy',
            singleParticleFactor_of_pos hy',
            integral_Iic_quenchedPropagator_eq_cdf hD hτ pe ht1 y u,
            integral_Iic_quenchedPropagator_eq_cdf hD hτ pe ht2 y u,
            integral_Iic_twoTimeQuenchedPropagator hD hτ pe ht1 ht12 y u]; ring)
      _ = _ := hbr
      _ = _ := by
          rw [twoTimeAnnealedFactor_of_pos hy', annealedParticleFactor_of_pos hy',
            annealedParticleFactor_of_pos hy',
            integral_Iic_annealedPropagator_eq_cdf hD hτ pe ht1 y,
            integral_Iic_annealedPropagator_eq_cdf hD hτ pe ht2 y,
            integral_Iic_twoTimeAnnealedPropagator hD hτ pe ht1 ht12 y]; ring

/-- Single-time velocity-averaging identity `\int p(u)\,F_t(\lambda, y, u)\,du = F_t(\lambda, y)`
(`Main.tex` line 249 and Eq. `eq:F g tilde`). -/
theorem integral_maxwellBoltzmannPDF_singleParticleFactor {D τ pe t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (ht : 0 < t) (lam y : ℝ) :
    (∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * singleParticleFactor D τ pe t lam y u) =
      annealedParticleFactor D τ pe t lam y := by
  have h2 := integral_maxwellBoltzmannPDF_twoTimeParticleFactor hD hτ hpe ht
    (lt_add_one t) lam 0 y
  simpa only [twoTimeParticleFactor_zero_right, twoTimeAnnealedFactor_zero_right] using h2

end PropagatorDerivation

/-! ### 2. Microscopic current observables and `Measure.pi` trajectory factorizations -/

section MicroscopicCurrentAndEnsembles

/-- Indicator that a particle starting on `(-\infty, 0]` has crossed into `(0, \infty)`. -/
def rightCrossIndicator (y x : ℝ) : ℝ :=
  if y ≤ 0 ∧ 0 < x then 1 else 0

/-- Indicator that a particle starting on `(0, \infty)` has crossed into `(-\infty, 0]`. -/
def leftCrossIndicator (y x : ℝ) : ℝ :=
  if 0 < y ∧ x ≤ 0 then 1 else 0

/-- Single-particle net current contribution across the origin (`+1`, `-1`, or `0`). -/
def crossingCurrent (y x : ℝ) : ℝ :=
  rightCrossIndicator y x - leftCrossIndicator y x

/-- Total number `R_t` of right-moving origin crossings among `N` particles
(`Main.tex` line 228). -/
def rightCrossCount (N : ℕ) (y x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, rightCrossIndicator (y i) (x i)

/-- Total number `L_t` of left-moving origin crossings among `N` particles (`Main.tex` line 228). -/
def leftCrossCount (N : ℕ) (y x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, leftCrossIndicator (y i) (x i)

/-- Total `N`-particle integrated current `Q_t = \sum_{i=1}^N I_i` (`Main.tex` line 228). -/
def totalCurrent (N : ℕ) (y x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, crossingCurrent (y i) (x i)

/-- Explicit sum expansion of `totalCurrent`. -/
theorem totalCurrent_apply (N : ℕ) (y x : Fin N → ℝ) :
    totalCurrent N y x = ∑ i : Fin N, crossingCurrent (y i) (x i) := by
  rfl

/-- Decomposition `Q_t = R_t - L_t` (`Main.tex` line 228). -/
theorem totalCurrent_eq_sub (N : ℕ) (y x : Fin N → ℝ) :
    totalCurrent N y x = rightCrossCount N y x - leftCrossCount N y x := by
  simp only [totalCurrent, rightCrossCount, leftCrossCount, crossingCurrent, Finset.sum_sub_distrib]

/-- For `y ≤ 0`, `crossingCurrent y x` equals the indicator `\mathbf{1}_{(0, \infty)}(x)`. -/
theorem crossingCurrent_of_nonpos {y : ℝ} (hy : y ≤ 0) (x : ℝ) :
    crossingCurrent y x = (Ioi (0 : ℝ)).indicator 1 x := by
  have hy' : ¬ (0 < y) := not_lt.mpr hy
  by_cases hx : 0 < x <;>
    simp [crossingCurrent, rightCrossIndicator, leftCrossIndicator, hy, hy', hx, mem_Ioi]

/-- For `y > 0`, `crossingCurrent y x` equals `-\mathbf{1}_{(-\infty, 0]}(x)`. -/
theorem crossingCurrent_of_pos {y : ℝ} (hy : 0 < y) (x : ℝ) :
    crossingCurrent y x = -(Iic (0 : ℝ)).indicator 1 x := by
  have hy' : ¬ (y ≤ 0) := not_le.mpr hy
  by_cases hx : x ≤ 0 <;>
    simp [crossingCurrent, rightCrossIndicator, leftCrossIndicator, hy, hy', hx, mem_Iic]

/-- Every single-particle crossing current lies in `[-1, 1]`. -/
theorem abs_crossingCurrent_le_one (y x : ℝ) : |crossingCurrent y x| ≤ 1 := by
  unfold crossingCurrent rightCrossIndicator leftCrossIndicator
  split_ifs <;> norm_num

/-- Measurability of `crossingCurrent y` in the final position `x`. -/
theorem measurable_crossingCurrent (y : ℝ) : Measurable (crossingCurrent y) := by
  unfold crossingCurrent rightCrossIndicator leftCrossIndicator
  by_cases hy : y ≤ 0
  · have hy' : ¬ (0 < y) := not_lt.mpr hy
    simp only [hy, hy', true_and, false_and, ite_false, sub_zero]
    exact Measurable.ite measurableSet_Ioi measurable_const measurable_const
  · have hy' : 0 < y := lt_of_not_ge hy
    simp only [hy, hy', false_and, true_and, ite_false, zero_sub]
    exact (Measurable.ite measurableSet_Iic measurable_const measurable_const).neg

/-- Single-particle trajectory position measure at time `t` starting from `(y, u)`. -/
def quenchedPosMeasure (D τ pe t y u : ℝ) : Measure ℝ :=
  gaussianReal (meanPos τ y u t) (Real.toNNReal (quenchedVar D τ pe t))

instance instIsProbabilityMeasureQuenchedPosMeasure (D τ pe t y u : ℝ) :
    IsProbabilityMeasure (quenchedPosMeasure D τ pe t y u) := by
  unfold quenchedPosMeasure; infer_instance

/-- Single-particle expectation `\langle e^{\lambda I_t}\rangle_{y, u} = F_t(\lambda, y, u)`. -/
theorem integral_exp_crossingCurrent_quenchedPosMeasure {D τ t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) (ht : 0 < t) (lam y u : ℝ) :
    (∫ x : ℝ, Real.exp (lam * crossingCurrent y x) ∂quenchedPosMeasure D τ pe t y u) =
      singleParticleFactor D τ pe t lam y u := by
  have hv_pos : 0 < quenchedVar D τ pe t := quenchedVar_pos hD hτ pe ht
  have hv_ne : Real.toNNReal (quenchedVar D τ pe t) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hv_pos
  rw [quenchedPosMeasure, integral_gaussianReal_eq_integral_smul hv_ne]
  simp_rw [smul_eq_mul, ← quenchedPropagator_apply]
  have hprop_int : Integrable (quenchedPropagator D τ pe t y u) := by
    change Integrable (fun x => quenchedPropagator D τ pe t y u x)
    simp_rw [quenchedPropagator_apply]; exact integrable_gaussianPDFReal _ _
  have hprop_one : ∫ x : ℝ, quenchedPropagator D τ pe t y u x = 1 :=
    integral_quenchedPropagator hD hτ pe ht y u
  by_cases hy : y ≤ 0
  · have hrew : (fun x : ℝ => quenchedPropagator D τ pe t y u x *
        Real.exp (lam * crossingCurrent y x)) = fun x =>
        quenchedPropagator D τ pe t y u x +
          (Real.exp lam - 1) * (Ioi (0 : ℝ)).indicator (quenchedPropagator D τ pe t y u) x := by
      ext x
      have hy' : ¬ (0 < y) := not_lt.mpr hy
      by_cases hx : 0 < x
      · simp [crossingCurrent, rightCrossIndicator, leftCrossIndicator, hy, hy', hx, mem_Ioi]; ring
      · simp [crossingCurrent, rightCrossIndicator, leftCrossIndicator, hy, hy', hx, mem_Ioi]
    rw [hrew, integral_add hprop_int
      ((hprop_int.indicator measurableSet_Ioi).const_mul _),
      integral_const_mul, integral_indicator measurableSet_Ioi, hprop_one,
      singleParticleFactor_of_nonpos hy]
  · have hy' : 0 < y := lt_of_not_ge hy
    have hrew : (fun x : ℝ => quenchedPropagator D τ pe t y u x *
        Real.exp (lam * crossingCurrent y x)) = fun x =>
        quenchedPropagator D τ pe t y u x +
          (Real.exp (-lam) - 1) * (Iic (0 : ℝ)).indicator (quenchedPropagator D τ pe t y u) x := by
      ext x
      by_cases hx : x ≤ 0
      · simp [crossingCurrent, rightCrossIndicator, leftCrossIndicator, hy, hy', hx, mem_Iic]; ring
      · simp [crossingCurrent, rightCrossIndicator, leftCrossIndicator, hy, hy', hx, mem_Iic]
    rw [hrew, integral_add hprop_int
      ((hprop_int.indicator measurableSet_Iic).const_mul _),
      integral_const_mul, integral_indicator measurableSet_Iic, hprop_one,
      singleParticleFactor_of_pos hy']

/-- Exact `N`-particle trajectory factorization `\langle e^{\lambda Q_t}\rangle =
\prod_{i=1}^N F_t(\lambda, y_i, u_i)` (`Main.tex` Eq. `eq: evolution average`). -/
theorem integral_exp_totalCurrent_pi {D τ t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) (ht : 0 < t)
    (N : ℕ) (y u : Fin N → ℝ) (lam : ℝ) :
    (∫ x : Fin N → ℝ, Real.exp (lam * totalCurrent N y x)
        ∂Measure.pi (fun i => quenchedPosMeasure D τ pe t (y i) (u i))) =
      ∏ i : Fin N, singleParticleFactor D τ pe t lam (y i) (u i) := by
  have hexp_prod : ∀ x : Fin N → ℝ,
      Real.exp (lam * totalCurrent N y x) =
        ∏ i : Fin N, Real.exp (lam * crossingCurrent (y i) (x i)) := fun x => by
    rw [totalCurrent, Finset.mul_sum, Real.exp_sum]
  simp_rw [hexp_prod]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun i x => Real.exp (lam * crossingCurrent (y i) x))]
  exact Finset.prod_congr rfl fun i _ =>
    integral_exp_crossingCurrent_quenchedPosMeasure hD hτ pe ht lam (y i) (u i)

/-- Single-particle two-time trajectory position measure on `ℝ × ℝ` at `(t₁, t₂)` starting from
`(y, u)`. -/
def twoTimeQuenchedPosMeasure (D τ pe t1 t2 y u : ℝ) : Measure (ℝ × ℝ) :=
  (bivariateStdNormal (quenchedCorrCoeff D τ pe t1 t2)).map
    (fun z : ℝ × ℝ =>
      (meanPos τ y u t1 + quenchedStd D τ pe t1 * z.1,
        meanPos τ y u t2 + quenchedStd D τ pe t2 * z.2))

instance instIsProbabilityMeasureTwoTimeQuenchedPosMeasure (D τ pe t1 t2 y u : ℝ) :
    IsProbabilityMeasure (twoTimeQuenchedPosMeasure D τ pe t1 t2 y u) := by
  unfold twoTimeQuenchedPosMeasure
  infer_instance

/-- Single-particle two-time expectation `\langle e^{\lambda_1 I_{t_1} + \lambda_2 I_{t_2}}\rangle =
F_{(t_1, t_2)}((\lambda_1, \lambda_2), y, u)` (`Main.tex` Eq. `eq:F12`). -/
theorem integral_exp_twoTimeCrossing_twoTimeQuenchedPosMeasure {D τ t1 t2 : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) (ht1 : 0 < t1) (ht12 : t1 < t2)
    (lam1 lam2 y u : ℝ) :
    (∫ p : ℝ × ℝ, Real.exp (lam1 * crossingCurrent y p.1 + lam2 * crossingCurrent y p.2)
        ∂twoTimeQuenchedPosMeasure D τ pe t1 t2 y u) =
      twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 y u := by
  have ht2 : 0 < t2 := ht1.trans ht12
  have hs1 : 0 < quenchedStd D τ pe t1 := quenchedStd_pos hD hτ pe ht1
  have hs2 : 0 < quenchedStd D τ pe t2 := quenchedStd_pos hD hτ pe ht2
  have hR_lt : |quenchedCorrCoeff D τ pe t1 t2| < 1 :=
    abs_quenchedCorrCoeff_lt_one hD hτ pe ht1 ht12
  let R : ℝ := quenchedCorrCoeff D τ pe t1 t2
  let P : Measure (ℝ × ℝ) := bivariateStdNormal R
  have : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (bivariateStdNormal R))
  have hm_f : Measurable (fun p : ℝ × ℝ =>
      Real.exp (lam1 * crossingCurrent y p.1 + lam2 * crossingCurrent y p.2)) :=
    Real.continuous_exp.measurable.comp
      ((measurable_const.mul ((measurable_crossingCurrent y).comp measurable_fst)).add
        (measurable_const.mul ((measurable_crossingCurrent y).comp measurable_snd)))
  rw [twoTimeQuenchedPosMeasure, integral_map (by fun_prop) hm_f.aestronglyMeasurable]
  have hfst_map : P.map Prod.fst = gaussianReal 0 1 := by
    rw [show P = bivariateStdNormal R from rfl,
      bivariateStdGaussian_eq_map_prod_gaussianReal hR_lt.le,
      Measure.map_map measurable_fst (by fun_prop)]
    simp [Function.comp_def]
  have hsnd_map : P.map Prod.snd = gaussianReal 0 1 := by
    rw [show P = bivariateStdNormal R from rfl, ← bivariateStdGaussian_map_swap R,
      Measure.map_map measurable_snd measurable_swap]
    simpa [Function.comp_def] using hfst_map
  have hp_fst : ∀ s : Set ℝ, MeasurableSet s → P.real (s ×ˢ univ) = (gaussianReal 0 1).real s := by
    intro s hs
    have hm := congr_arg (fun m : Measure ℝ => m.real s) hfst_map
    rw [measureReal_def, Measure.map_apply measurable_fst hs,
      show Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) by ext q; simp, ← measureReal_def] at hm
    exact hm
  have hp_snd : ∀ s : Set ℝ, MeasurableSet s → P.real (univ ×ˢ s) = (gaussianReal 0 1).real s := by
    intro s hs
    have hm := congr_arg (fun m : Measure ℝ => m.real s) hsnd_map
    rw [measureReal_def, Measure.map_apply measurable_snd hs,
      show Prod.snd ⁻¹' s = (univ : Set ℝ) ×ˢ s by ext q; simp, ← measureReal_def] at hm
    exact hm
  let c1 : ℝ := -meanPos τ y u t1 / quenchedStd D τ pe t1
  let c2 : ℝ := -meanPos τ y u t2 / quenchedStd D τ pe t2
  by_cases hy : y ≤ 0
  · let A1 : Set (ℝ × ℝ) := Ioi c1 ×ˢ univ
    let A2 : Set (ℝ × ℝ) := univ ×ˢ Ioi c2
    have hA1 : MeasurableSet A1 := measurableSet_Ioi.prod MeasurableSet.univ
    have hA2 : MeasurableSet A2 := MeasurableSet.univ.prod measurableSet_Ioi
    have hpt : ∀ z : ℝ × ℝ,
        Real.exp (lam1 * crossingCurrent y (meanPos τ y u t1 + quenchedStd D τ pe t1 * z.1) +
          lam2 * crossingCurrent y (meanPos τ y u t2 + quenchedStd D τ pe t2 * z.2)) =
        1 + (Real.exp lam1 - 1) * A1.indicator 1 z + (Real.exp lam2 - 1) * A2.indicator 1 z +
          (Real.exp lam1 - 1) * (Real.exp lam2 - 1) * (A1 ∩ A2).indicator 1 z := fun z => by
      have hc_iff1 : 0 < meanPos τ y u t1 + quenchedStd D τ pe t1 * z.1 ↔ c1 < z.1 := by
        dsimp only [c1]; rw [div_lt_iff₀ hs1]; constructor <;> (intro h; linarith)
      have hc_iff2 : 0 < meanPos τ y u t2 + quenchedStd D τ pe t2 * z.2 ↔ c2 < z.2 := by
        dsimp only [c2]; rw [div_lt_iff₀ hs2]; constructor <;> (intro h; linarith)
      have hmA1 : z ∈ A1 ↔ c1 < z.1 := by simp [A1]
      have hmA2 : z ∈ A2 ↔ c2 < z.2 := by simp [A2]
      have hm12 : z ∈ A1 ∩ A2 ↔ c1 < z.1 ∧ c2 < z.2 := by simp [A1, A2]
      rw [crossingCurrent_of_nonpos hy, crossingCurrent_of_nonpos hy]
      by_cases hz1 : c1 < z.1 <;> by_cases hz2 : c2 < z.2
      · rw [indicator_of_mem (mem_Ioi.mpr (hc_iff1.mpr hz1)),
          indicator_of_mem (mem_Ioi.mpr (hc_iff2.mpr hz2)),
          indicator_of_mem (hmA1.mpr hz1), indicator_of_mem (hmA2.mpr hz2),
          indicator_of_mem (hm12.mpr ⟨hz1, hz2⟩)]
        simp only [Pi.one_apply, mul_one, Real.exp_add]; ring
      · rw [indicator_of_mem (mem_Ioi.mpr (hc_iff1.mpr hz1)),
          indicator_of_notMem (mt mem_Ioi.mp (mt hc_iff2.mp hz2)),
          indicator_of_mem (hmA1.mpr hz1), indicator_of_notMem (mt hmA2.mp hz2),
          indicator_of_notMem (fun h => hz2 (hm12.mp h).2)]
        simp only [Pi.one_apply, mul_one, mul_zero, add_zero]; ring
      · rw [indicator_of_notMem (mt mem_Ioi.mp (mt hc_iff1.mp hz1)),
          indicator_of_mem (mem_Ioi.mpr (hc_iff2.mpr hz2)),
          indicator_of_notMem (mt hmA1.mp hz1), indicator_of_mem (hmA2.mpr hz2),
          indicator_of_notMem (fun h => hz1 (hm12.mp h).1)]
        simp only [Pi.one_apply, mul_one, mul_zero, zero_add]; ring
      · rw [indicator_of_notMem (mt mem_Ioi.mp (mt hc_iff1.mp hz1)),
          indicator_of_notMem (mt mem_Ioi.mp (mt hc_iff2.mp hz2)),
          indicator_of_notMem (mt hmA1.mp hz1), indicator_of_notMem (mt hmA2.mp hz2),
          indicator_of_notMem (fun h => hz1 (hm12.mp h).1)]
        simp
    simp_rw [hpt]
    have hi1 : Integrable (A1.indicator (1 : ℝ × ℝ → ℝ)) P := integrable_indicator_iff hA1 |>.mpr
      integrableOn_const
    have hi2 : Integrable (A2.indicator (1 : ℝ × ℝ → ℝ)) P := integrable_indicator_iff hA2 |>.mpr
      integrableOn_const
    have hi12 : Integrable ((A1 ∩ A2).indicator (1 : ℝ × ℝ → ℝ)) P :=
      integrable_indicator_iff (hA1.inter hA2) |>.mpr integrableOn_const
    rw [integral_add4 (integrable_const (1 : ℝ)) (hi1.const_mul _)
      (hi2.const_mul _) (hi12.const_mul _),
      integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_indicator_one hA1, integral_indicator_one hA2,
      integral_indicator_one (hA1.inter hA2)]
    have hinter : A1 ∩ A2 = Ioi c1 ×ˢ Ioi c2 := by ext ⟨a, b⟩; simp [A1, A2]
    have htail1 : (gaussianReal 0 1).real (Ioi c1) =
        cdf (gaussianReal 0 1) (-c1) := by
      have hm : Measure.map (fun x : ℝ => -x) (gaussianReal 0 1) = gaussianReal (-0) 1 :=
        gaussianReal_map_neg
      simp only [neg_zero] at hm
      conv_lhs => rw [← hm, map_measureReal_apply measurable_neg measurableSet_Ioi]
      have hpre : Neg.neg ⁻¹' Ioi c1 = Iio (-c1) := by ext w; simp
      have h0 : (gaussianReal 0 1) {-c1} = 0 :=
        gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton)
      rw [hpre, measureReal_congr (Iio_ae_eq_Iic' h0), ← ProbabilityTheory.cdf_eq_real]
    have htail2 : (gaussianReal 0 1).real (Ioi c2) =
        cdf (gaussianReal 0 1) (-c2) := by
      have hm : Measure.map (fun x : ℝ => -x) (gaussianReal 0 1) = gaussianReal (-0) 1 :=
        gaussianReal_map_neg
      simp only [neg_zero] at hm
      conv_lhs => rw [← hm, map_measureReal_apply measurable_neg measurableSet_Ioi]
      have hpre : Neg.neg ⁻¹' Ioi c2 = Iio (-c2) := by ext w; simp
      have h0 : (gaussianReal 0 1) {-c2} = 0 :=
        gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton)
      rw [hpre, measureReal_congr (Iio_ae_eq_Iic' h0), ← ProbabilityTheory.cdf_eq_real]
    rw [hp_fst (Ioi c1) measurableSet_Ioi, hp_snd (Ioi c2) measurableSet_Ioi, htail1, htail2,
      hinter, ← bivariateStdGaussianCDF_eq_measureReal_Ioi c1 c2 hR_lt.le]
    have hnc1 : -c1 = meanPos τ y u t1 / quenchedStd D τ pe t1 := by dsimp [c1]; ring
    have hnc2 : -c2 = meanPos τ y u t2 / quenchedStd D τ pe t2 := by dsimp [c2]; ring
    rw [hnc1, hnc2, twoTimeParticleFactor_of_nonpos hy, singleParticleFactor_of_nonpos hy,
      singleParticleFactor_of_nonpos hy,
      integral_Ioi_quenchedPropagator_eq_cdf hD hτ pe ht1 y u,
      integral_Ioi_quenchedPropagator_eq_cdf hD hτ pe ht2 y u,
      integral_Ioi_twoTimeQuenchedPropagator hD hτ pe ht1 ht12 y u]
    ring
  · have hy' : 0 < y := lt_of_not_ge hy
    let B1 : Set (ℝ × ℝ) := Iic c1 ×ˢ univ
    let B2 : Set (ℝ × ℝ) := univ ×ˢ Iic c2
    have hB1 : MeasurableSet B1 := measurableSet_Iic.prod MeasurableSet.univ
    have hB2 : MeasurableSet B2 := MeasurableSet.univ.prod measurableSet_Iic
    have hpt : ∀ z : ℝ × ℝ,
        Real.exp (lam1 * crossingCurrent y (meanPos τ y u t1 + quenchedStd D τ pe t1 * z.1) +
          lam2 * crossingCurrent y (meanPos τ y u t2 + quenchedStd D τ pe t2 * z.2)) =
        1 + (Real.exp (-lam1) - 1) * B1.indicator 1 z +
          (Real.exp (-lam2) - 1) * B2.indicator 1 z +
          (Real.exp (-lam1) - 1) * (Real.exp (-lam2) - 1) * (B1 ∩ B2).indicator 1 z := fun z => by
      have hc_iff1 : meanPos τ y u t1 + quenchedStd D τ pe t1 * z.1 ≤ 0 ↔ z.1 ≤ c1 := by
        dsimp only [c1]; rw [le_div_iff₀ hs1]; constructor <;> (intro h; linarith)
      have hc_iff2 : meanPos τ y u t2 + quenchedStd D τ pe t2 * z.2 ≤ 0 ↔ z.2 ≤ c2 := by
        dsimp only [c2]; rw [le_div_iff₀ hs2]; constructor <;> (intro h; linarith)
      have hmB1 : z ∈ B1 ↔ z.1 ≤ c1 := by simp [B1]
      have hmB2 : z ∈ B2 ↔ z.2 ≤ c2 := by simp [B2]
      have hm12 : z ∈ B1 ∩ B2 ↔ z.1 ≤ c1 ∧ z.2 ≤ c2 := by simp [B1, B2]
      rw [crossingCurrent_of_pos hy', crossingCurrent_of_pos hy']
      by_cases hz1 : z.1 ≤ c1 <;> by_cases hz2 : z.2 ≤ c2
      · rw [indicator_of_mem (mem_Iic.mpr (hc_iff1.mpr hz1)),
          indicator_of_mem (mem_Iic.mpr (hc_iff2.mpr hz2)),
          indicator_of_mem (hmB1.mpr hz1), indicator_of_mem (hmB2.mpr hz2),
          indicator_of_mem (hm12.mpr ⟨hz1, hz2⟩)]
        simp only [Pi.one_apply, mul_neg, mul_one]
        rw [Real.exp_add]; ring
      · rw [indicator_of_mem (mem_Iic.mpr (hc_iff1.mpr hz1)),
          indicator_of_notMem (mt mem_Iic.mp (mt hc_iff2.mp hz2)),
          indicator_of_mem (hmB1.mpr hz1), indicator_of_notMem (mt hmB2.mp hz2),
          indicator_of_notMem (fun h => hz2 (hm12.mp h).2)]
        simp only [Pi.one_apply, mul_neg, mul_one, neg_zero, mul_zero, add_zero]; ring
      · rw [indicator_of_notMem (mt mem_Iic.mp (mt hc_iff1.mp hz1)),
          indicator_of_mem (mem_Iic.mpr (hc_iff2.mpr hz2)),
          indicator_of_notMem (mt hmB1.mp hz1), indicator_of_mem (hmB2.mpr hz2),
          indicator_of_notMem (fun h => hz1 (hm12.mp h).1)]
        simp only [Pi.one_apply, mul_neg, mul_one, neg_zero, mul_zero, zero_add]; ring
      · rw [indicator_of_notMem (mt mem_Iic.mp (mt hc_iff1.mp hz1)),
          indicator_of_notMem (mt mem_Iic.mp (mt hc_iff2.mp hz2)),
          indicator_of_notMem (mt hmB1.mp hz1), indicator_of_notMem (mt hmB2.mp hz2),
          indicator_of_notMem (fun h => hz1 (hm12.mp h).1)]
        simp
    simp_rw [hpt]
    have hi1 : Integrable (B1.indicator (1 : ℝ × ℝ → ℝ)) P := integrable_indicator_iff hB1 |>.mpr
      integrableOn_const
    have hi2 : Integrable (B2.indicator (1 : ℝ × ℝ → ℝ)) P := integrable_indicator_iff hB2 |>.mpr
      integrableOn_const
    have hi12 : Integrable ((B1 ∩ B2).indicator (1 : ℝ × ℝ → ℝ)) P :=
      integrable_indicator_iff (hB1.inter hB2) |>.mpr integrableOn_const
    rw [integral_add4 (integrable_const (1 : ℝ)) (hi1.const_mul _)
      (hi2.const_mul _) (hi12.const_mul _),
      integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_indicator_one hB1, integral_indicator_one hB2,
      integral_indicator_one (hB1.inter hB2)]
    have hinter : B1 ∩ B2 = Iic c1 ×ˢ Iic c2 := by ext ⟨a, b⟩; simp [B1, B2]
    rw [hp_fst (Iic c1) measurableSet_Iic, hp_snd (Iic c2) measurableSet_Iic,
      ← ProbabilityTheory.cdf_eq_real, ← ProbabilityTheory.cdf_eq_real,
      hinter, ← bivariateStdGaussianCDF_def,
      twoTimeParticleFactor_of_pos hy', singleParticleFactor_of_pos hy',
      singleParticleFactor_of_pos hy',
      integral_Iic_quenchedPropagator_eq_cdf hD hτ pe ht1 y u,
      integral_Iic_quenchedPropagator_eq_cdf hD hτ pe ht2 y u,
      integral_Iic_twoTimeQuenchedPropagator hD hτ pe ht1 ht12 y u]
    dsimp [c1, c2, R]; ring

/-- Exact `N`-particle two-time trajectory factorization `\langle e^{\lambda_1 Q_{t_1} +
\lambda_2 Q_{t_2}}\rangle = \prod_{i=1}^N F_{(t_1, t_2)}(\boldsymbol{\lambda}, y_i, u_i)`
(`Main.tex` Eq. `eq:t12 gf`). -/
theorem integral_exp_twoTimeCurrent_pi {D τ t1 t2 : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) (ht1 : 0 < t1) (ht12 : t1 < t2)
    (N : ℕ) (y u : Fin N → ℝ) (lam1 lam2 : ℝ) :
    (∫ p : Fin N → ℝ × ℝ,
        Real.exp (lam1 * totalCurrent N y (fun i => (p i).1) +
          lam2 * totalCurrent N y (fun i => (p i).2))
        ∂Measure.pi (fun i => twoTimeQuenchedPosMeasure D τ pe t1 t2 (y i) (u i))) =
      ∏ i : Fin N, twoTimeParticleFactor D τ pe t1 t2 lam1 lam2 (y i) (u i) := by
  have hexp_prod : ∀ p : Fin N → ℝ × ℝ,
      Real.exp (lam1 * totalCurrent N y (fun i => (p i).1) +
        lam2 * totalCurrent N y (fun i => (p i).2)) =
      ∏ i : Fin N,
        Real.exp (lam1 * crossingCurrent (y i) (p i).1 +
          lam2 * crossingCurrent (y i) (p i).2) := fun p => by
    rw [totalCurrent, totalCurrent, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Real.exp_sum]
  simp_rw [hexp_prod]
  exact (MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun i => twoTimeQuenchedPosMeasure D τ pe t1 t2 (y i) (u i))
    (fun i q => Real.exp (lam1 * crossingCurrent (y i) q.1 +
      lam2 * crossingCurrent (y i) q.2))).trans
    (Finset.prod_congr rfl fun i _ =>
      integral_exp_twoTimeCrossing_twoTimeQuenchedPosMeasure hD hτ pe ht1 ht12 lam1 lam2 (y i)
        (u i))

end MicroscopicCurrentAndEnsembles

end Papers.arxiv_2608_25916
