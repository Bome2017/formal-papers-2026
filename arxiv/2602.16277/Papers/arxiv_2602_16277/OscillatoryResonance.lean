module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Zigelman, Gilad Israel, Yizhar Or,
   Yuli Starosvetsky, "Passive Vibration-Driven Locomotion", arXiv:2602.16277 (v1),
   https://arxiv.org/abs/2602.16277v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2602_16277.AsymmetricDampingFourier
public import Papers.arxiv_2602_16277.OscillatorySlowFlow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Oscillatory (2:1) Parametric Resonance: Bifurcations, Stability, and Envelopes

Formalization of Subsections 4.2–4.3, Appendix B, and the oscillatory parameter benchmarks of
Section 3 from Anna Zigelman, Gilad Israel, Yizhar Or, and Yuli Starosvetsky,
*Passive Vibration-Driven Locomotion* (`arXiv:2602.16277v1`, `2026-02-18`,
`manuscript.tex`) under standard Lean axioms.
The Subsection 4.1 complexification and multi-scale derivation of the slow-flow model is formalized
in `Papers.arxiv_2602_16277.OscillatorySlowFlow`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2602_16277`:
* **Stationary points & bifurcation classification**: `oscBifurcationSigma1`,
  `oscBifurcationSigma2`, `oscAmpBranch1`, `oscAmpBranch2`, `oscBranch1Angle`, `oscBranch2Angle`,
  `oscBranch1FixedPoint`, `oscBranch2FixedPoint`, `oscSlowFlowRHS_eq_zero_rearrange`,
  `oscSlowFlowRHS_eq_zero_norm_sextic`, `oscSlowFlowRHS_branch1FixedPoint`,
  `oscSlowFlowRHS_branch2FixedPoint`, `oscSlowFlowRHS_eq_zero_unique_up_to_sign`,
  `oscSlowFlowRHS_regionI_iff`, `oscSlowFlowRHS_regionII_classification`,
  `oscSlowFlowRHS_regionIII_classification`, `oscSaddleNode_coalescence_at_two_xi`.
* **Polar slow-flow, spectral stability, & global decay**: `oscPolarRadialRHS`,
  `oscPolarAngleRHS`, `hasDerivAt_oscSlowFlow_of_polar`, `matrix_two_eigenvalue_charpoly`,
  `matrix_two_eigenvalue_re_neg_of_trace_neg_det_pos`, `matrix_two_saddle_eigenvalues_of_det_neg`,
  `oscSlowFlowVec`, `oscTrivialJacobian`, `hasFDerivAt_oscSlowFlowVec_zero`,
  `trace_oscTrivialJacobian`, `det_oscTrivialJacobian`, `det_oscTrivialJacobian_pos_iff`,
  `det_oscTrivialJacobian_neg_iff`, `det_oscTrivialJacobian_eq_zero_iff`, `oscPolarVec`,
  `oscPolarJacobian`, `hasFDerivAt_oscPolarVec_of_eq`, `trace_oscPolarJacobian`,
  `det_oscPolarJacobian`, `oscBranch1_linearly_stable`, `oscBranch2_saddle_unstable`,
  `hasDerivAt_norm_sq_oscSlowFlow`, `norm_le_exp_of_oscSlowFlow`, `tendsto_zero_of_oscSlowFlow`.
* **Steady capsule velocity, envelopes, & benchmark witnesses**: `oscSteadyVelocity1`,
  `oscSteadyVelocity2`, `driftFourierD0_oscSteadyVelocity1_eq_zero`,
  `driftFourierD0_oscSteadyVelocity2_eq_zero`, `oscAmpBranch1_strictAntiOn`,
  `oscSteadyVelocity1_strictAntiOn`, `oscSteadyVelocity2_lt_velocity1`, `oscMeanVelocity`,
  `oscVelEnvelope`, `oscAngleEnvelope`, `oscMeanVelocity_eq_sqrt_mul`,
  `capsuleVel_le_oscVelEnvelope`, `abs_pendulumAngle_le_oscAngleEnvelope`,
  `oscEnvelope_slowTime_and_modulus_witness`, `oscBenchmark_case2_pendulum_bridge`,
  `oscBenchmark_case1_regionI`, `oscBenchmark_case2_regionII`, `oscBenchmark_case34_regionIII`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2602.16277v1`):
- Section 3 (`\label{S:3}`, lines 253–270): Cases 1–4 parameter witnesses
  (`oscBenchmark_case2_pendulum_bridge`, `oscBenchmark_case1_regionI`,
  `oscBenchmark_case2_regionII`, `oscBenchmark_case34_regionIII`).
- Subsection 4.2, Section 6, & Appendix B (`\label{E:31}`–`\label{E:33}`,
  `\label{E:70}`–`\label{E:71}`, lines 425–495, 793–795, 883–908): stationary points, Regions I–III,
  saddle-node coalescence along $P = 2\xi$, polar linearization, and velocity monotonicity.
- Subsection 4.3 (`\label{E:AV}`–`\label{E:mean_V}`, lines 496–522): mean velocity and amplitude
  envelopes (`oscMeanVelocity`, `oscVelEnvelope`, `oscAngleEnvelope`, and
  `oscEnvelope_slowTime_and_modulus_witness`).
- Subsection 4.1 (`\label{E:13}`–`\label{E:30}`, lines 306–422): imported from
  `Papers.arxiv_2602_16277.OscillatorySlowFlow`.

## Formalization Notes

Statement discrepancy in Subsection 4.3 of `manuscript.tex`
(`arXiv:2602.16277v1`):
- **Eqs. (34)–(36) (`\label{E:AV}`, lines 513–520)**:
  print $t_1/\varepsilon$ for $\varepsilon t$ and $\phi$ for $|\phi|$ in the real amplitude
  envelopes; formalized with the slow-time argument $\varepsilon t$ and modulus $\|\phi\|$, and
  witnessed by `oscEnvelope_slowTime_and_modulus_witness` at the Fig. 10 / Case 2 parameters.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2602_16277

open Dynamics

/-! ### 1. Stationary Points of the Slow-Flow and Exact Bifurcation Classification -/

section StationaryPointsAndBifurcations

private lemma complex_mul_star_eq_norm_sq (Ψ : ℂ) : Ψ * star Ψ = (‖Ψ‖ ^ 2 : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast

private lemma star_cexp_I_ofReal (t : ℝ) :
    star (Complex.exp (Complex.I * (t : ℂ))) = Complex.exp (-Complex.I * (t : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp

/-- Upper (supercritical pitchfork) bifurcation detuning threshold
$\sigma_{B1} = 1 + \frac{1}{2}\sqrt{P^2 - 4\xi^2}$. -/
noncomputable def oscBifurcationSigma1 (P ξ : ℝ) : ℝ :=
  1 + (1 / 2) * Real.sqrt (P ^ 2 - 4 * ξ ^ 2)

/-- Lower (subcritical pitchfork) bifurcation detuning threshold
$\sigma_{B2} = 1 - \frac{1}{2}\sqrt{P^2 - 4\xi^2}$. -/
noncomputable def oscBifurcationSigma2 (P ξ : ℝ) : ℝ :=
  1 - (1 / 2) * Real.sqrt (P ^ 2 - 4 * ξ ^ 2)

theorem oscBifurcationSigma1_def (P ξ : ℝ) :
    oscBifurcationSigma1 P ξ = 1 + (1 / 2) * Real.sqrt (P ^ 2 - 4 * ξ ^ 2) := by rfl

theorem oscBifurcationSigma2_def (P ξ : ℝ) :
    oscBifurcationSigma2 P ξ = 1 - (1 / 2) * Real.sqrt (P ^ 2 - 4 * ξ ^ 2) := by rfl

/-- Upper (stable) nontrivial stationary pendulum amplitude branch $|\phi_1|$. -/
noncomputable def oscAmpBranch1 (P ξ σ : ℝ) : ℝ :=
  Real.sqrt (8 * (1 - σ) + 4 * Real.sqrt (P ^ 2 - (2 * ξ) ^ 2))

/-- Lower (unstable) nontrivial stationary pendulum amplitude branch $|\phi_2|$. -/
noncomputable def oscAmpBranch2 (P ξ σ : ℝ) : ℝ :=
  Real.sqrt (8 * (1 - σ) - 4 * Real.sqrt (P ^ 2 - (2 * ξ) ^ 2))

theorem oscAmpBranch1_def (P ξ σ : ℝ) :
    oscAmpBranch1 P ξ σ = Real.sqrt (8 * (1 - σ) + 4 * Real.sqrt (P ^ 2 - (2 * ξ) ^ 2)) := by rfl

theorem oscAmpBranch2_def (P ξ σ : ℝ) :
    oscAmpBranch2 P ξ σ = Real.sqrt (8 * (1 - σ) - 4 * Real.sqrt (P ^ 2 - (2 * ξ) ^ 2)) := by rfl

private lemma oscAmpBranch1_radicand (P ξ σ : ℝ) :
    8 * (1 - σ) + 4 * Real.sqrt (P ^ 2 - (2 * ξ) ^ 2) = 8 * (oscBifurcationSigma1 P ξ - σ) := by
  rw [oscBifurcationSigma1_def, show (2 * ξ) ^ 2 = 4 * ξ ^ 2 by ring]; ring

private lemma oscAmpBranch2_radicand (P ξ σ : ℝ) :
    8 * (1 - σ) - 4 * Real.sqrt (P ^ 2 - (2 * ξ) ^ 2) = 8 * (oscBifurcationSigma2 P ξ - σ) := by
  rw [oscBifurcationSigma2_def, show (2 * ξ) ^ 2 = 4 * ξ ^ 2 by ring]; ring

/-- Whenever $P > 2\xi \ge 0$, the two bifurcation thresholds satisfy $\sigma_{B2} < \sigma_{B1}$.
-/
theorem oscBifurcationSigma2_lt_sigma1 {P ξ : ℝ} (hξ : 0 ≤ ξ) (hP : 2 * ξ < P) :
    oscBifurcationSigma2 P ξ < oscBifurcationSigma1 P ξ := by
  rw [oscBifurcationSigma1_def, oscBifurcationSigma2_def]
  have hpos : 0 < Real.sqrt (P ^ 2 - 4 * ξ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  linarith

theorem oscAmpBranch1_nonneg (P ξ σ : ℝ) : 0 ≤ oscAmpBranch1 P ξ σ := Real.sqrt_nonneg _
theorem oscAmpBranch2_nonneg (P ξ σ : ℝ) : 0 ≤ oscAmpBranch2 P ξ σ := Real.sqrt_nonneg _

theorem oscAmpBranch1_sq {P ξ σ : ℝ} (hσ : σ ≤ oscBifurcationSigma1 P ξ) :
    oscAmpBranch1 P ξ σ ^ 2 = 8 * (1 - σ) + 4 * Real.sqrt (P ^ 2 - 4 * ξ ^ 2) := by
  rw [oscAmpBranch1_def, oscAmpBranch1_radicand, Real.sq_sqrt (by linarith),
    oscBifurcationSigma1_def]; ring

theorem oscAmpBranch2_sq {P ξ σ : ℝ} (hσ : σ ≤ oscBifurcationSigma2 P ξ) :
    oscAmpBranch2 P ξ σ ^ 2 = 8 * (1 - σ) - 4 * Real.sqrt (P ^ 2 - 4 * ξ ^ 2) := by
  rw [oscAmpBranch2_def, oscAmpBranch2_radicand, Real.sq_sqrt (by linarith),
    oscBifurcationSigma2_def]; ring

theorem oscAmpBranch1_pos {P ξ σ : ℝ} (hσ : σ < oscBifurcationSigma1 P ξ) :
    0 < oscAmpBranch1 P ξ σ := by
  rw [oscAmpBranch1_def, oscAmpBranch1_radicand]; exact Real.sqrt_pos.mpr (by linarith)

theorem oscAmpBranch2_pos {P ξ σ : ℝ} (hσ : σ < oscBifurcationSigma2 P ξ) :
    0 < oscAmpBranch2 P ξ σ := by
  rw [oscAmpBranch2_def, oscAmpBranch2_radicand]; exact Real.sqrt_pos.mpr (by linarith)

/-- In Region III ($P > 2\xi \ge 0$, $\sigma < \sigma_{B2}$), the lower branch sits strictly
below the upper branch: $|\phi_2| < |\phi_1|$. -/
theorem oscAmpBranch2_lt_branch1 {P ξ σ : ℝ} (hξ : 0 ≤ ξ) (hP : 2 * ξ < P)
    (hσ : σ < oscBifurcationSigma2 P ξ) :
    oscAmpBranch2 P ξ σ < oscAmpBranch1 P ξ σ := by
  rw [oscAmpBranch1_def, oscAmpBranch2_def, oscAmpBranch1_radicand, oscAmpBranch2_radicand]
  have hlt := oscBifurcationSigma2_lt_sigma1 hξ hP
  exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

/-- Rearranged stationary slow-flow equation for `oscSlowFlowRHS P ξ σ φ = 0`. -/
theorem oscSlowFlowRHS_eq_zero_rearrange (P ξ σ : ℝ) (φ : ℂ) :
    oscSlowFlowRHS P ξ σ φ = 0 ↔
      (8 * Complex.I * ((1 - σ : ℝ) : ℂ) - Complex.I * ((‖φ‖ ^ 2 : ℝ) : ℂ) - 8 * (ξ : ℂ)) * φ =
        -4 * Complex.I * (P : ℂ) * star φ := by
  rw [oscSlowFlowRHS_def]
  constructor
  · intro h
    have h16 : (16 : ℂ) * ((Complex.I / 2) * ((1 - σ : ℝ) : ℂ) * φ +
        (Complex.I / 4) * (P : ℂ) * star φ - (Complex.I / 16) * (‖φ‖ ^ 2 : ℂ) * φ -
        ((ξ / 2 : ℝ) : ℂ) * φ) = 0 := by rw [h, mul_zero]
    push_cast at h16 ⊢; linear_combination h16
  · intro h
    have h16 : (16 : ℂ) * ((Complex.I / 2) * ((1 - σ : ℝ) : ℂ) * φ +
        (Complex.I / 4) * (P : ℂ) * star φ - (Complex.I / 16) * (‖φ‖ ^ 2 : ℂ) * φ -
        ((ξ / 2 : ℝ) : ℂ) * φ) = 0 := by push_cast at h ⊢; linear_combination h
    exact (mul_eq_zero.mp h16).resolve_left (by norm_num)

/-- Sextic norm identity satisfied by every stationary point of the autonomous slow-flow:
$|\phi|^6 - 16(1 - \sigma)|\phi|^4 + 64[(1 - \sigma)^2 + \xi^2]|\phi|^2 = 16 P^2 |\phi|^2$. -/
theorem oscSlowFlowRHS_eq_zero_norm_sextic {P ξ σ : ℝ} {φ : ℂ}
    (h : oscSlowFlowRHS P ξ σ φ = 0) :
    ‖φ‖ ^ 6 - 16 * (1 - σ) * ‖φ‖ ^ 4 + 64 * ((1 - σ) ^ 2 + ξ ^ 2) * ‖φ‖ ^ 2 =
      16 * P ^ 2 * ‖φ‖ ^ 2 := by
  have h1 := (oscSlowFlowRHS_eq_zero_rearrange P ξ σ φ).mp h
  have h2 := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) h1
  simp only [norm_mul, mul_pow, norm_neg, Complex.norm_I, Complex.norm_ofNat, Real.norm_eq_abs,
    sq_abs, one_pow, Complex.norm_real, norm_star] at h2
  have hc : ‖8 * Complex.I * ((1 - σ : ℝ) : ℂ) - Complex.I * ((‖φ‖ ^ 2 : ℝ) : ℂ) -
      8 * (ξ : ℂ)‖ ^ 2 = (8 * (1 - σ) - ‖φ‖ ^ 2) ^ 2 + (8 * ξ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat]
    ring
  rw [hc] at h2
  linarith

/-- Explicit stationary phase angle $\alpha_1 = \frac{1}{2}\arcsin(2\xi / P)$ on Branch 1. -/
noncomputable def oscBranch1Angle (P ξ : ℝ) : ℝ := (1 / 2) * Real.arcsin (2 * ξ / P)

/-- Explicit stationary phase angle $\alpha_2 = \frac{\pi}{2} - \frac{1}{2}\arcsin(2\xi / P)$ on
Branch 2. -/
noncomputable def oscBranch2Angle (P ξ : ℝ) : ℝ := Real.pi / 2 - (1 / 2) * Real.arcsin (2 * ξ / P)

theorem oscBranch1Angle_def (P ξ : ℝ) :
    oscBranch1Angle P ξ = (1 / 2) * Real.arcsin (2 * ξ / P) := by rfl

theorem oscBranch2Angle_def (P ξ : ℝ) :
    oscBranch2Angle P ξ = Real.pi / 2 - (1 / 2) * Real.arcsin (2 * ξ / P) := by rfl

/-- Explicit complex fixed point on Branch 1 with modulus `oscAmpBranch1 P ξ σ`. -/
noncomputable def oscBranch1FixedPoint (P ξ σ : ℝ) : ℂ :=
  (oscAmpBranch1 P ξ σ : ℂ) * Complex.exp (Complex.I * (oscBranch1Angle P ξ : ℂ))

/-- Explicit complex fixed point on Branch 2 with modulus `oscAmpBranch2 P ξ σ`. -/
noncomputable def oscBranch2FixedPoint (P ξ σ : ℝ) : ℂ :=
  (oscAmpBranch2 P ξ σ : ℂ) * Complex.exp (Complex.I * (oscBranch2Angle P ξ : ℂ))

theorem oscBranch1FixedPoint_def (P ξ σ : ℝ) :
    oscBranch1FixedPoint P ξ σ =
      (oscAmpBranch1 P ξ σ : ℂ) * Complex.exp (Complex.I * (oscBranch1Angle P ξ : ℂ)) := by rfl

theorem oscBranch2FixedPoint_def (P ξ σ : ℝ) :
    oscBranch2FixedPoint P ξ σ =
      (oscAmpBranch2 P ξ σ : ℂ) * Complex.exp (Complex.I * (oscBranch2Angle P ξ : ℂ)) := by rfl

private lemma branch1Angle_trig {P ξ : ℝ} (hξ : 0 < ξ) (hP : 2 * ξ ≤ P) :
    P * Real.sin (2 * oscBranch1Angle P ξ) = 2 * ξ ∧
      P * Real.cos (2 * oscBranch1Angle P ξ) = Real.sqrt (P ^ 2 - 4 * ξ ^ 2) := by
  have hPpos : 0 < P := by linarith
  have h2 : 2 * oscBranch1Angle P ξ = Real.arcsin (2 * ξ / P) := by rw [oscBranch1Angle_def]; ring
  have hle : 2 * ξ / P ≤ 1 := (div_le_one hPpos).mpr hP
  have hge : -1 ≤ 2 * ξ / P := by linarith [div_pos (by linarith : 0 < 2 * ξ) hPpos]
  rw [h2, Real.sin_arcsin hge hle, Real.cos_arcsin, mul_div_cancel₀ _ hPpos.ne']
  refine ⟨rfl, ?_⟩
  have hdiv : 1 - (2 * ξ / P) ^ 2 = (P ^ 2 - 4 * ξ ^ 2) / P ^ 2 := by field_simp [hPpos.ne']; ring
  rw [hdiv, Real.sqrt_div' _ (sq_nonneg P), Real.sqrt_sq hPpos.le, mul_div_cancel₀ _ hPpos.ne']

private lemma branch2Angle_trig {P ξ : ℝ} (hξ : 0 < ξ) (hP : 2 * ξ ≤ P) :
    P * Real.sin (2 * oscBranch2Angle P ξ) = 2 * ξ ∧
      P * Real.cos (2 * oscBranch2Angle P ξ) = -Real.sqrt (P ^ 2 - 4 * ξ ^ 2) := by
  obtain ⟨hs, hc⟩ := branch1Angle_trig hξ hP
  have h2 : 2 * oscBranch2Angle P ξ = Real.pi - 2 * oscBranch1Angle P ξ := by
    rw [oscBranch1Angle_def, oscBranch2Angle_def]; ring
  rw [h2, Real.sin_pi_sub, Real.cos_pi_sub, mul_neg]
  exact ⟨hs, by rw [hc]⟩

private lemma oscSlowFlowRHS_polar_eval (P ξ σ r α : ℝ) :
    oscSlowFlowRHS P ξ σ ((r : ℂ) * Complex.exp (Complex.I * (α : ℂ))) =
      (((((P / 4) * Real.sin (2 * α) - ξ / 2) * r : ℝ) : ℂ) +
        Complex.I * ((((1 - σ) / 2 + (P / 4) * Real.cos (2 * α) - r ^ 2 / 16) * r : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (α : ℂ)) := by
  rw [oscSlowFlowRHS_def, star_mul, star_cexp_I_ofReal, Complex.star_def, Complex.conj_ofReal]
  have hnorm : ((‖(r : ℂ) * Complex.exp (Complex.I * (α : ℂ))‖ : ℂ) ^ 2) = ((r ^ 2 : ℝ) : ℂ) := by
    norm_cast
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hstar_e : Complex.exp (-Complex.I * (α : ℂ)) =
      (((Real.cos (2 * α) : ℝ) : ℂ) - Complex.I * ((Real.sin (2 * α) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (α : ℂ)) := by
    have htrig : ((Real.cos (2 * α) : ℝ) : ℂ) - Complex.I * ((Real.sin (2 * α) : ℝ) : ℂ) =
        Complex.exp (-Complex.I * ((2 * α : ℝ) : ℂ)) := by
      have h := Complex.exp_mul_I (-((2 * α : ℝ) : ℂ))
      rw [show -((2 * α : ℝ) : ℂ) * Complex.I = -Complex.I * ((2 * α : ℝ) : ℂ) by ring,
        Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
      rw [h]; ring
    rw [htrig, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hnorm, hstar_e]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  linear_combination -((P : ℂ) * Complex.sin (2 * (α : ℂ)) * (r : ℂ) *
    Complex.exp (Complex.I * (α : ℂ)) / 4) * hI2

/-- `oscBranch1FixedPoint` is an exact stationary point of `oscSlowFlowRHS` with modulus
`oscAmpBranch1 P ξ σ` whenever $\xi > 0$, $P \ge 2\xi$, and $\sigma \le \sigma_{B1}$. -/
theorem oscSlowFlowRHS_branch1FixedPoint {P ξ σ : ℝ} (hξ : 0 < ξ) (hP : 2 * ξ ≤ P)
    (hσ : σ ≤ oscBifurcationSigma1 P ξ) :
    oscSlowFlowRHS P ξ σ (oscBranch1FixedPoint P ξ σ) = 0 ∧
      ‖oscBranch1FixedPoint P ξ σ‖ = oscAmpBranch1 P ξ σ := by
  obtain ⟨hs, hc⟩ := branch1Angle_trig hξ hP
  have hr2 := oscAmpBranch1_sq hσ
  refine ⟨?_, ?_⟩
  · rw [oscBranch1FixedPoint_def, oscSlowFlowRHS_polar_eval]
    have hre1 : (P / 4) * Real.sin (2 * oscBranch1Angle P ξ) - ξ / 2 = 0 := by linarith
    have him1 : (1 - σ) / 2 + (P / 4) * Real.cos (2 * oscBranch1Angle P ξ) -
        oscAmpBranch1 P ξ σ ^ 2 / 16 = 0 := by linarith
    rw [hre1, him1]; simp
  · rw [oscBranch1FixedPoint_def, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (oscAmpBranch1_nonneg P ξ σ)]

/-- `oscBranch2FixedPoint` is an exact stationary point of `oscSlowFlowRHS` with modulus
`oscAmpBranch2 P ξ σ` whenever $\xi > 0$, $P \ge 2\xi$, and $\sigma \le \sigma_{B2}$. -/
theorem oscSlowFlowRHS_branch2FixedPoint {P ξ σ : ℝ} (hξ : 0 < ξ) (hP : 2 * ξ ≤ P)
    (hσ : σ ≤ oscBifurcationSigma2 P ξ) :
    oscSlowFlowRHS P ξ σ (oscBranch2FixedPoint P ξ σ) = 0 ∧
      ‖oscBranch2FixedPoint P ξ σ‖ = oscAmpBranch2 P ξ σ := by
  obtain ⟨hs, hc⟩ := branch2Angle_trig hξ hP
  have hr2 := oscAmpBranch2_sq hσ
  refine ⟨?_, ?_⟩
  · rw [oscBranch2FixedPoint_def, oscSlowFlowRHS_polar_eval]
    have hre1 : (P / 4) * Real.sin (2 * oscBranch2Angle P ξ) - ξ / 2 = 0 := by linarith
    have him1 : (1 - σ) / 2 + (P / 4) * Real.cos (2 * oscBranch2Angle P ξ) -
        oscAmpBranch2 P ξ σ ^ 2 / 16 = 0 := by linarith
    rw [hre1, him1]; simp
  · rw [oscBranch2FixedPoint_def, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (oscAmpBranch2_nonneg P ξ σ)]

/-- Uniqueness up to sign ($\phi \mapsto -\phi$) on each stationary amplitude circle whenever
$\xi \ne 0$. -/
theorem oscSlowFlowRHS_eq_zero_unique_up_to_sign {P ξ σ : ℝ} (hξ : ξ ≠ 0) {φ ψ : ℂ}
    (hφ : oscSlowFlowRHS P ξ σ φ = 0) (hψ : oscSlowFlowRHS P ξ σ ψ = 0) (hnorm : ‖φ‖ = ‖ψ‖) :
    φ = ψ ∨ φ = -ψ := by
  have h1 := (oscSlowFlowRHS_eq_zero_rearrange P ξ σ φ).mp hφ
  have h2 := (oscSlowFlowRHS_eq_zero_rearrange P ξ σ ψ).mp hψ
  set c : ℂ := 8 * Complex.I * ((1 - σ : ℝ) : ℂ) - Complex.I * ((‖φ‖ ^ 2 : ℝ) : ℂ) - 8 * (ξ : ℂ)
  have hc_ne : c ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [c, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.zero_re] at hre
    exact hξ (by linarith)
  have hsq1 : c * φ ^ 2 = -4 * Complex.I * (P : ℂ) * (‖φ‖ ^ 2 : ℂ) := by
    calc c * φ ^ 2 = (c * φ) * φ := by ring
      _ = (-4 * Complex.I * (P : ℂ) * star φ) * φ := by rw [h1]
      _ = -4 * Complex.I * (P : ℂ) * (φ * star φ) := by ring
      _ = -4 * Complex.I * (P : ℂ) * (‖φ‖ ^ 2 : ℂ) := by rw [complex_mul_star_eq_norm_sq]
  have hsq2 : c * ψ ^ 2 = -4 * Complex.I * (P : ℂ) * (‖φ‖ ^ 2 : ℂ) := by
    have hc_eq : c =
        8 * Complex.I * ((1 - σ : ℝ) : ℂ) - Complex.I * ((‖ψ‖ ^ 2 : ℝ) : ℂ) - 8 * (ξ : ℂ) := by
      dsimp [c]; rw [hnorm]
    calc c * ψ ^ 2
        = ((8 * Complex.I * ((1 - σ : ℝ) : ℂ) - Complex.I * ((‖ψ‖ ^ 2 : ℝ) : ℂ) -
            8 * (ξ : ℂ)) * ψ) * ψ := by rw [hc_eq]; ring
      _ = (-4 * Complex.I * (P : ℂ) * star ψ) * ψ := by rw [h2]
      _ = -4 * Complex.I * (P : ℂ) * (ψ * star ψ) := by ring
      _ = -4 * Complex.I * (P : ℂ) * (‖φ‖ ^ 2 : ℂ) := by rw [complex_mul_star_eq_norm_sq, hnorm]
  have hdiff : c * ((φ - ψ) * (φ + ψ)) = 0 := by linear_combination hsq1 - hsq2
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hc_ne) with hsub | hadd
  · exact Or.inl (sub_eq_zero.mp hsub)
  · exact Or.inr (eq_neg_of_add_eq_zero_left hadd)

private lemma oscSlowFlowRHS_nonzero_norm_sq_cases {P ξ σ : ℝ} {φ : ℂ}
    (h : oscSlowFlowRHS P ξ σ φ = 0) (hφ : φ ≠ 0) :
    4 * ξ ^ 2 ≤ P ^ 2 ∧
      (‖φ‖ ^ 2 = 8 * (1 - σ) + 4 * Real.sqrt (P ^ 2 - 4 * ξ ^ 2) ∨
        ‖φ‖ ^ 2 = 8 * (1 - σ) - 4 * Real.sqrt (P ^ 2 - 4 * ξ ^ 2)) := by
  have hsext := oscSlowFlowRHS_eq_zero_norm_sextic h
  have hn2 : 0 < ‖φ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hφ)
  have hquad : (‖φ‖ ^ 2 - 8 * (1 - σ)) ^ 2 = 16 * (P ^ 2 - 4 * ξ ^ 2) := by
    have hfac : ‖φ‖ ^ 2 * ((‖φ‖ ^ 2 - 8 * (1 - σ)) ^ 2 - 16 * (P ^ 2 - 4 * ξ ^ 2)) = 0 := by
      linarith
    linarith [(mul_eq_zero.mp hfac).resolve_left hn2.ne']
  have hnonneg : 0 ≤ P ^ 2 - 4 * ξ ^ 2 := by nlinarith [sq_nonneg (‖φ‖ ^ 2 - 8 * (1 - σ))]
  have hsq : (‖φ‖ ^ 2 - 8 * (1 - σ)) ^ 2 = (4 * Real.sqrt (P ^ 2 - 4 * ξ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnonneg]; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact ⟨by linarith, Or.inl (by linarith)⟩
  · exact ⟨by linarith, Or.inr (by linarith)⟩

/-- **Region I** ($P < 2\xi$, or $P \ge 2\xi$ and $\sigma \ge \sigma_{B1}$): the trivial state
$\phi = 0$ is the unique stationary point of the autonomous slow-flow. -/
theorem oscSlowFlowRHS_regionI_iff {P ξ σ : ℝ} (hξ : 0 < ξ) (hP0 : 0 ≤ P)
    (hreg : P < 2 * ξ ∨ (2 * ξ ≤ P ∧ oscBifurcationSigma1 P ξ ≤ σ)) (φ : ℂ) :
    oscSlowFlowRHS P ξ σ φ = 0 ↔ φ = 0 := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ by rw [h, oscSlowFlowRHS_zero]⟩
  obtain ⟨hdisc, hcases⟩ := oscSlowFlowRHS_nonzero_norm_sq_cases h hne
  have hn2 : 0 < ‖φ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rcases hreg with hlt | ⟨_, hσ⟩
  · nlinarith
  · rw [oscBifurcationSigma1_def] at hσ
    have hsr : 0 ≤ Real.sqrt (P ^ 2 - 4 * ξ ^ 2) := Real.sqrt_nonneg _
    rcases hcases with h1 | h2 <;> linarith

/-- **Region II** ($P > 2\xi > 0$, $\sigma_{B2} \le \sigma < \sigma_{B1}$): the exact fixed-point
set is $\{0, \pm \phi_1\}$ with strictly positive amplitude
$\|\phi_1\| = \mathrm{oscAmpBranch1}$. -/
theorem oscSlowFlowRHS_regionII_classification {P ξ σ : ℝ} (hξ : 0 < ξ) (hP : 2 * ξ < P)
    (hσ2 : oscBifurcationSigma2 P ξ ≤ σ) (hσ1 : σ < oscBifurcationSigma1 P ξ) :
    oscBranch1FixedPoint P ξ σ ≠ 0 ∧
      ‖oscBranch1FixedPoint P ξ σ‖ = oscAmpBranch1 P ξ σ ∧
      (∀ φ : ℂ, oscSlowFlowRHS P ξ σ φ = 0 ↔
        φ = 0 ∨ φ = oscBranch1FixedPoint P ξ σ ∨ φ = -oscBranch1FixedPoint P ξ σ) := by
  obtain ⟨hfp1, hnorm1⟩ := oscSlowFlowRHS_branch1FixedPoint hξ hP.le hσ1.le
  have hpos1 := oscAmpBranch1_pos hσ1
  have hne1 : oscBranch1FixedPoint P ξ σ ≠ 0 := norm_pos_iff.mp (by rwa [hnorm1])
  refine ⟨hne1, hnorm1, fun φ ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · by_cases hφ : φ = 0
    · exact Or.inl hφ
    · obtain ⟨_, h1 | h2⟩ := oscSlowFlowRHS_nonzero_norm_sq_cases h hφ
      · have hnorm_eq : ‖φ‖ = ‖oscBranch1FixedPoint P ξ σ‖ := by
          rw [hnorm1]
          have hsq : ‖φ‖ ^ 2 = oscAmpBranch1 P ξ σ ^ 2 := by rw [h1, oscAmpBranch1_sq hσ1.le]
          nlinarith [norm_nonneg φ, oscAmpBranch1_nonneg P ξ σ]
        exact Or.inr (oscSlowFlowRHS_eq_zero_unique_up_to_sign hξ.ne' h hfp1 hnorm_eq)
      · rw [oscBifurcationSigma2_def] at hσ2
        have hn2 : 0 < ‖φ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hφ)
        linarith
  · rintro (rfl | rfl | rfl)
    · exact oscSlowFlowRHS_zero P ξ σ
    · exact hfp1
    · rw [oscSlowFlowRHS_neg, hfp1, neg_zero]

/-- **Region III** ($P > 2\xi > 0$, $\sigma < \sigma_{B2}$): the exact fixed-point set is
$\{0, \pm \phi_1, \pm \phi_2\}$ with $0 < |\phi_2| < |\phi_1|$. -/
theorem oscSlowFlowRHS_regionIII_classification {P ξ σ : ℝ} (hξ : 0 < ξ) (hP : 2 * ξ < P)
    (hσ2 : σ < oscBifurcationSigma2 P ξ) :
    0 < oscAmpBranch2 P ξ σ ∧
      oscAmpBranch2 P ξ σ < oscAmpBranch1 P ξ σ ∧
      oscBranch1FixedPoint P ξ σ ≠ 0 ∧
      oscBranch2FixedPoint P ξ σ ≠ 0 ∧
      (∀ φ : ℂ, oscSlowFlowRHS P ξ σ φ = 0 ↔
        φ = 0 ∨ φ = oscBranch1FixedPoint P ξ σ ∨ φ = -oscBranch1FixedPoint P ξ σ ∨
          φ = oscBranch2FixedPoint P ξ σ ∨ φ = -oscBranch2FixedPoint P ξ σ) := by
  have hσ1 : σ < oscBifurcationSigma1 P ξ := hσ2.trans (oscBifurcationSigma2_lt_sigma1 hξ.le hP)
  obtain ⟨hfp1, hnorm1⟩ := oscSlowFlowRHS_branch1FixedPoint hξ hP.le hσ1.le
  obtain ⟨hfp2, hnorm2⟩ := oscSlowFlowRHS_branch2FixedPoint hξ hP.le hσ2.le
  have hpos2 := oscAmpBranch2_pos hσ2
  have hlt := oscAmpBranch2_lt_branch1 hξ.le hP hσ2
  have hne1 : oscBranch1FixedPoint P ξ σ ≠ 0 := norm_pos_iff.mp (by rw [hnorm1]; linarith)
  have hne2 : oscBranch2FixedPoint P ξ σ ≠ 0 := norm_pos_iff.mp (by rw [hnorm2]; exact hpos2)
  refine ⟨hpos2, hlt, hne1, hne2, fun φ ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · by_cases hφ : φ = 0
    · exact Or.inl hφ
    · obtain ⟨_, h1 | h2⟩ := oscSlowFlowRHS_nonzero_norm_sq_cases h hφ
      · have hnorm_eq : ‖φ‖ = ‖oscBranch1FixedPoint P ξ σ‖ := by
          rw [hnorm1]
          have hsq : ‖φ‖ ^ 2 = oscAmpBranch1 P ξ σ ^ 2 := by rw [h1, oscAmpBranch1_sq hσ1.le]
          nlinarith [norm_nonneg φ, oscAmpBranch1_nonneg P ξ σ]
        rcases oscSlowFlowRHS_eq_zero_unique_up_to_sign hξ.ne' h hfp1 hnorm_eq with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · have hnorm_eq : ‖φ‖ = ‖oscBranch2FixedPoint P ξ σ‖ := by
          rw [hnorm2]
          have hsq : ‖φ‖ ^ 2 = oscAmpBranch2 P ξ σ ^ 2 := by rw [h2, oscAmpBranch2_sq hσ2.le]
          nlinarith [norm_nonneg φ, oscAmpBranch2_nonneg P ξ σ]
        rcases oscSlowFlowRHS_eq_zero_unique_up_to_sign hξ.ne' h hfp2 hnorm_eq with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact oscSlowFlowRHS_zero P ξ σ
    · exact hfp1
    · rw [oscSlowFlowRHS_neg, hfp1, neg_zero]
    · exact hfp2
    · rw [oscSlowFlowRHS_neg, hfp2, neg_zero]

/-- Along the saddle-node boundary curve $P = 2\xi$ ($\xi > 0$, $\sigma < 1$), the two pitchfork
thresholds coincide at $1$ and the nontrivial stationary branches coalesce:
$|\phi_1| = |\phi_2| = \sqrt{8(1 - \sigma)} > 0$ and $\phi_1 = \phi_2$. -/
theorem oscSaddleNode_coalescence_at_two_xi {ξ σ : ℝ} (hξ : 0 < ξ) (hσ : σ < 1) :
    oscBifurcationSigma1 (2 * ξ) ξ = 1 ∧
      oscBifurcationSigma2 (2 * ξ) ξ = 1 ∧
      oscAmpBranch1 (2 * ξ) ξ σ = Real.sqrt (8 * (1 - σ)) ∧
      oscAmpBranch2 (2 * ξ) ξ σ = Real.sqrt (8 * (1 - σ)) ∧
      0 < oscAmpBranch1 (2 * ξ) ξ σ ∧
      oscBranch1FixedPoint (2 * ξ) ξ σ = oscBranch2FixedPoint (2 * ξ) ξ σ := by
  have hrad : (2 * ξ) ^ 2 - 4 * ξ ^ 2 = 0 := by ring
  have hσ1 : oscBifurcationSigma1 (2 * ξ) ξ = 1 := by
    rw [oscBifurcationSigma1_def, hrad, Real.sqrt_zero, mul_zero, add_zero]
  have hσ2 : oscBifurcationSigma2 (2 * ξ) ξ = 1 := by
    rw [oscBifurcationSigma2_def, hrad, Real.sqrt_zero, mul_zero, sub_zero]
  have ha1 : oscAmpBranch1 (2 * ξ) ξ σ = Real.sqrt (8 * (1 - σ)) := by
    rw [oscAmpBranch1_def, sub_self, Real.sqrt_zero, mul_zero, add_zero]
  have ha2 : oscAmpBranch2 (2 * ξ) ξ σ = Real.sqrt (8 * (1 - σ)) := by
    rw [oscAmpBranch2_def, sub_self, Real.sqrt_zero, mul_zero, sub_zero]
  have hang : oscBranch1Angle (2 * ξ) ξ = oscBranch2Angle (2 * ξ) ξ := by
    rw [oscBranch1Angle_def, oscBranch2Angle_def, div_self (by positivity), Real.arcsin_one]; ring
  exact ⟨hσ1, hσ2, ha1, ha2, ha1 ▸ Real.sqrt_pos.mpr (by linarith),
    by rw [oscBranch1FixedPoint_def, oscBranch2FixedPoint_def, ha1, ha2, hang]⟩

end StationaryPointsAndBifurcations

/-! ### 2. Polar Slow-Flow, Linear Stability, and Global Exponential Decay -/

section PolarStabilityAndDecay

/-- Radial component $r' = (\frac{P}{4}\sin(2\alpha) - \frac{\xi}{2}) r$ of the polar slow-flow. -/
noncomputable def oscPolarRadialRHS (P ξ r α : ℝ) : ℝ :=
  ((P / 4) * Real.sin (2 * α) - ξ / 2) * r

/-- Angular component $\alpha' = \frac{1 - \sigma}{2} + \frac{P}{4}\cos(2\alpha) - \frac{r^2}{16}$
of the polar slow-flow. -/
noncomputable def oscPolarAngleRHS (P σ r α : ℝ) : ℝ :=
  (1 - σ) / 2 + (P / 4) * Real.cos (2 * α) - r ^ 2 / 16

theorem oscPolarRadialRHS_def (P ξ r α : ℝ) :
    oscPolarRadialRHS P ξ r α = ((P / 4) * Real.sin (2 * α) - ξ / 2) * r := by rfl

theorem oscPolarAngleRHS_def (P σ r α : ℝ) :
    oscPolarAngleRHS P σ r α = (1 - σ) / 2 + (P / 4) * Real.cos (2 * α) - r ^ 2 / 16 := by rfl

/-- Exact ODE correspondence between the polar slow-flow $(r, \alpha)$ and the complex autonomous
slow-flow for $\phi(t) = r(t) e^{i\alpha(t)}$. -/
theorem hasDerivAt_oscSlowFlow_of_polar {P ξ σ t : ℝ} {r α : ℝ → ℝ}
    (hr : HasDerivAt r (oscPolarRadialRHS P ξ (r t) (α t)) t)
    (hα : HasDerivAt α (oscPolarAngleRHS P σ (r t) (α t)) t) :
    HasDerivAt (fun s : ℝ ↦ (r s : ℂ) * Complex.exp (Complex.I * (α s : ℂ)))
      (oscSlowFlowRHS P ξ σ ((r t : ℂ) * Complex.exp (Complex.I * (α t : ℂ)))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (r s : ℂ)) ((oscPolarRadialRHS P ξ (r t) (α t) : ℝ) : ℂ) t :=
    hr.ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (α s : ℂ)))
      (Complex.exp (Complex.I * (α t : ℂ)) *
        (Complex.I * ((oscPolarAngleRHS P σ (r t) (α t) : ℝ) : ℂ))) t :=
    (hα.ofReal_comp.const_mul Complex.I).cexp
  refine (h1.mul h2).congr_deriv ?_
  rw [oscSlowFlowRHS_polar_eval, oscPolarRadialRHS_def, oscPolarAngleRHS_def]
  push_cast; ring

/-- Characteristic-polynomial equation for any complex eigenvalue $\mu$ of a $2 \times 2$ real
matrix $J$. -/
theorem matrix_two_eigenvalue_charpoly (J : Matrix (Fin 2) (Fin 2) ℝ) {μ : ℂ} {v : Fin 2 → ℂ}
    (hv : v ≠ 0) (heig : (J.map Complex.ofReal).mulVec v = μ • v) :
    μ ^ 2 - (J.trace : ℂ) * μ + (J.det : ℂ) = 0 := by
  have h0 := congrFun heig 0
  have h1 := congrFun heig 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Pi.smul_apply,
    smul_eq_mul] at h0 h1
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  push_cast
  have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext fun i ↦ Fin.cases h.1 (fun j ↦ Fin.cases h.2 (fun k ↦ k.elim0) j) i)
  rcases hv01 with hv0 | hv1
  · have hmul : (μ ^ 2 - ((J 0 0 : ℂ) + (J 1 1 : ℂ)) * μ +
        ((J 0 0 : ℂ) * (J 1 1 : ℂ) - (J 0 1 : ℂ) * (J 1 0 : ℂ))) * v 0 = 0 := by
      linear_combination (J 1 1 - μ) * h0 - (J 0 1) * h1
    exact (mul_eq_zero.mp hmul).resolve_right hv0
  · have hmul : (μ ^ 2 - ((J 0 0 : ℂ) + (J 1 1 : ℂ)) * μ +
        ((J 0 0 : ℂ) * (J 1 1 : ℂ) - (J 0 1 : ℂ) * (J 1 0 : ℂ))) * v 1 = 0 := by
      linear_combination -(J 1 0) * h0 + (J 0 0 - μ) * h1
    exact (mul_eq_zero.mp hmul).resolve_right hv1

/-- Routh–Hurwitz criterion for $2 \times 2$ real matrices: if $\mathrm{tr}(J) < 0$ and
$\det(J) > 0$, then every root $\mu \in \mathbb{C}$ of $\mu^2 - \mathrm{tr}(J)\mu + \det(J) = 0$
satisfies $\mathrm{Re}(\mu) < 0$. -/
theorem matrix_two_eigenvalue_re_neg_of_trace_neg_det_pos {J : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : J.trace < 0) (hdet : 0 < J.det) {μ : ℂ}
    (hchar : μ ^ 2 - (J.trace : ℂ) * μ + (J.det : ℂ) = 0) :
    μ.re < 0 := by
  have hre := congrArg Complex.re hchar
  have him := congrArg Complex.im hchar
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, sq, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.zero_im, zero_mul, sub_zero, add_zero] at hre him
  by_cases hbi : μ.im = 0
  · rw [hbi, mul_zero, sub_zero] at hre
    nlinarith [sq_nonneg μ.re]
  · have h2 : (2 * μ.re - J.trace) * μ.im = 0 := by linarith
    have hre_eq : 2 * μ.re - J.trace = 0 := (mul_eq_zero.mp h2).resolve_right hbi
    linarith

/-- Saddle criterion for $2 \times 2$ real matrices: if $\det(J) < 0$, then the characteristic
polynomial has one strictly negative and one strictly positive real root. -/
theorem matrix_two_saddle_eigenvalues_of_det_neg {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : J.det < 0) :
    ∃ ev₁ ev₂ : ℝ, ev₁ < 0 ∧ 0 < ev₂ ∧
      ∀ μ : ℂ, μ ^ 2 - (J.trace : ℂ) * μ + (J.det : ℂ) = 0 ↔ μ = (ev₁ : ℂ) ∨ μ = (ev₂ : ℂ) := by
  set Δ := J.trace ^ 2 - 4 * J.det
  have hΔ : 0 < Δ := by dsimp [Δ]; nlinarith [sq_nonneg J.trace]
  set s := Real.sqrt Δ
  have hs2 : s ^ 2 = Δ := Real.sq_sqrt hΔ.le
  have hs_gt : |J.trace| < s := by
    have hsq : |J.trace| ^ 2 < s ^ 2 := by rw [sq_abs, hs2]; dsimp [Δ]; linarith
    nlinarith [Real.sqrt_nonneg Δ, abs_nonneg J.trace]
  refine ⟨(J.trace - s) / 2, (J.trace + s) / 2, by linarith [le_abs_self J.trace],
    by linarith [neg_le_abs J.trace], fun μ ↦ ?_⟩
  have hfac : μ ^ 2 - (J.trace : ℂ) * μ + (J.det : ℂ) =
      (μ - (((J.trace - s) / 2 : ℝ) : ℂ)) * (μ - (((J.trace + s) / 2 : ℝ) : ℂ)) := by
    have hs2c : (s : ℂ) ^ 2 = (J.trace : ℂ) ^ 2 - 4 * (J.det : ℂ) := by exact_mod_cast hs2
    push_cast; linear_combination hs2c / 4
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Real coordinate representation of the autonomous slow-flow `oscSlowFlowRHS` on
$\mathbb{R}^2 \cong \mathrm{Fin}\,2 \to \mathbb{R}$. -/
noncomputable def oscSlowFlowVec (P ξ σ : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(oscSlowFlowRHS P ξ σ ⟨v 0, v 1⟩).re, (oscSlowFlowRHS P ξ σ ⟨v 0, v 1⟩).im]

theorem oscSlowFlowVec_def (P ξ σ : ℝ) (v : Fin 2 → ℝ) :
    oscSlowFlowVec P ξ σ v =
      ![(oscSlowFlowRHS P ξ σ ⟨v 0, v 1⟩).re, (oscSlowFlowRHS P ξ σ ⟨v 0, v 1⟩).im] := by rfl

/-- Exact $2 \times 2$ Jacobian matrix of the autonomous slow-flow at the trivial equilibrium
$\phi = 0$. -/
noncomputable def oscTrivialJacobian (P ξ σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-ξ / 2, (σ - 1) / 2 + P / 4], ![(1 - σ) / 2 + P / 4, -ξ / 2]]

theorem oscTrivialJacobian_def (P ξ σ : ℝ) :
    oscTrivialJacobian P ξ σ =
      Matrix.of ![![-ξ / 2, (σ - 1) / 2 + P / 4], ![(1 - σ) / 2 + P / 4, -ξ / 2]] := by rfl

private lemma oscSlowFlowVec_coords (P ξ σ : ℝ) (v : Fin 2 → ℝ) :
    oscSlowFlowVec P ξ σ v 0 =
        -(ξ / 2) * v 0 + ((σ - 1) / 2 + P / 4) * v 1 + (1 / 16) * (v 0 ^ 2 + v 1 ^ 2) * v 1 ∧
      oscSlowFlowVec P ξ σ v 1 =
        ((1 - σ) / 2 + P / 4) * v 0 - (ξ / 2) * v 1 - (1 / 16) * (v 0 ^ 2 + v 1 ^ 2) * v 0 := by
  have hnorm : ((‖(⟨v 0, v 1⟩ : ℂ)‖ : ℂ) ^ 2) = (((v 0 ^ 2 + v 1 ^ 2 : ℝ) : ℂ)) := by
    norm_cast
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [oscSlowFlowVec_def]
  constructor
  · change (oscSlowFlowRHS P ξ σ ⟨v 0, v 1⟩).re = _
    rw [oscSlowFlowRHS_def, hnorm]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  · change (oscSlowFlowRHS P ξ σ ⟨v 0, v 1⟩).im = _
    rw [oscSlowFlowRHS_def, hnorm]
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring

/-- Fréchet differentiability of `oscSlowFlowVec` at $0$ with derivative `oscTrivialJacobian`. -/
theorem hasFDerivAt_oscSlowFlowVec_zero (P ξ σ : ℝ) :
    HasFDerivAt (oscSlowFlowVec P ξ σ)
      (Matrix.toLin' (oscTrivialJacobian P ξ σ)).toContinuousLinearMap 0 := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hp0 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0) p0 0 := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 1) p1 0 := p1.hasFDerivAt
  have hq : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0 ^ 2 + v 1 ^ 2) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
    convert (hp0.pow 2).add (hp1.pow 2) using 1; simp
  have hcub1 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ (1 / 16 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) * v 1)
      (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
    convert ((hq.const_mul (1 / 16 : ℝ)).mul hp1) using 1; simp
  have hcub0 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ (1 / 16 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) * v 0)
      (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
    convert ((hq.const_mul (1 / 16 : ℝ)).mul hp0) using 1; simp
  refine hasFDerivAt_pi'.mpr fun i ↦ ?_
  fin_cases i
  · change HasFDerivAt (fun v : Fin 2 → ℝ ↦ oscSlowFlowVec P ξ σ v 0) _ 0
    have hfn : (fun v : Fin 2 → ℝ ↦ oscSlowFlowVec P ξ σ v 0) =
        fun v ↦ -(ξ / 2) * v 0 + ((σ - 1) / 2 + P / 4) * v 1 +
          (1 / 16) * (v 0 ^ 2 + v 1 ^ 2) * v 1 :=
      funext fun v ↦ (oscSlowFlowVec_coords P ξ σ v).1
    rw [hfn]
    have hd := ((hp0.const_mul (-(ξ / 2))).add (hp1.const_mul ((σ - 1) / 2 + P / 4))).add hcub1
    refine hd.congr_fderiv ?_
    ext w
    simp [p0, p1, oscTrivialJacobian_def, dotProduct, Fin.sum_univ_two]; ring
  · change HasFDerivAt (fun v : Fin 2 → ℝ ↦ oscSlowFlowVec P ξ σ v 1) _ 0
    have hfn : (fun v : Fin 2 → ℝ ↦ oscSlowFlowVec P ξ σ v 1) =
        fun v ↦ ((1 - σ) / 2 + P / 4) * v 0 - (ξ / 2) * v 1 -
          (1 / 16) * (v 0 ^ 2 + v 1 ^ 2) * v 0 :=
      funext fun v ↦ (oscSlowFlowVec_coords P ξ σ v).2
    rw [hfn]
    have hd := ((hp0.const_mul ((1 - σ) / 2 + P / 4)).sub (hp1.const_mul (ξ / 2))).sub hcub0
    refine hd.congr_fderiv ?_
    ext w
    simp [p0, p1, oscTrivialJacobian_def, dotProduct, Fin.sum_univ_two]; ring

/-- Trace of the trivial-equilibrium Jacobian equals $-\xi$. -/
@[simp, grind =]
theorem trace_oscTrivialJacobian (P ξ σ : ℝ) : (oscTrivialJacobian P ξ σ).trace = -ξ := by
  rw [Matrix.trace_fin_two, oscTrivialJacobian_def]; simp

/-- Determinant of the trivial-equilibrium Jacobian equals
$\frac{1}{4}[(1 - \sigma)^2 + \xi^2 - P^2 / 4]$. -/
theorem det_oscTrivialJacobian (P ξ σ : ℝ) :
    (oscTrivialJacobian P ξ σ).det = (1 / 4) * ((1 - σ) ^ 2 + ξ ^ 2 - P ^ 2 / 4) := by
  rw [Matrix.det_fin_two, oscTrivialJacobian_def]; simp; ring

private lemma det_oscTrivialJacobian_factor {P ξ σ : ℝ} (hP : 2 * ξ ≤ P) (hξ : 0 ≤ ξ) :
    (oscTrivialJacobian P ξ σ).det =
      (1 / 4) * (σ - oscBifurcationSigma1 P ξ) * (σ - oscBifurcationSigma2 P ξ) := by
  rw [det_oscTrivialJacobian, oscBifurcationSigma1_def, oscBifurcationSigma2_def]
  have hnonneg : 0 ≤ P ^ 2 - 4 * ξ ^ 2 := by nlinarith
  have hsq : Real.sqrt (P ^ 2 - 4 * ξ ^ 2) ^ 2 = P ^ 2 - 4 * ξ ^ 2 := Real.sq_sqrt hnonneg
  linear_combination hsq / 16

/-- Exact characterization of asymptotic stability ($\det > 0$, both eigenvalues with
$\mathrm{Re}\,\mu < 0$) at the trivial equilibrium $\phi = 0$ (Regions I and III). -/
theorem det_oscTrivialJacobian_pos_iff {P ξ σ : ℝ} (hξ : 0 < ξ) (hP0 : 0 ≤ P) :
    0 < (oscTrivialJacobian P ξ σ).det ↔
      P < 2 * ξ ∨ oscBifurcationSigma1 P ξ < σ ∨ σ < oscBifurcationSigma2 P ξ := by
  by_cases hP : P < 2 * ξ
  · refine ⟨fun _ ↦ Or.inl hP, fun _ ↦ ?_⟩
    rw [det_oscTrivialJacobian]; nlinarith [sq_nonneg (1 - σ)]
  · push Not at hP
    rw [det_oscTrivialJacobian_factor hP hξ.le]
    have hle : oscBifurcationSigma2 P ξ ≤ oscBifurcationSigma1 P ξ := by
      rw [oscBifurcationSigma1_def, oscBifurcationSigma2_def]
      linarith [Real.sqrt_nonneg (P ^ 2 - 4 * ξ ^ 2)]
    constructor
    · intro hpos
      refine Or.inr ?_
      by_contra h
      push Not at h
      nlinarith
    · rintro (hlt | h1 | h2)
      · exact absurd hlt (not_lt.mpr hP)
      · nlinarith
      · nlinarith

/-- Exact characterization of saddle instability ($\det < 0$, one positive and one negative real
eigenvalue) at the trivial equilibrium $\phi = 0$ (interior of Region II). -/
theorem det_oscTrivialJacobian_neg_iff {P ξ σ : ℝ} (hξ : 0 < ξ) (hP0 : 0 ≤ P) :
    (oscTrivialJacobian P ξ σ).det < 0 ↔
      2 * ξ < P ∧ oscBifurcationSigma2 P ξ < σ ∧ σ < oscBifurcationSigma1 P ξ := by
  constructor
  · intro hneg
    have hP : 2 * ξ < P := by
      rw [det_oscTrivialJacobian] at hneg
      nlinarith [sq_nonneg (1 - σ)]
    rw [det_oscTrivialJacobian_factor hP.le hξ.le] at hneg
    have hlt := oscBifurcationSigma2_lt_sigma1 hξ.le hP
    exact ⟨hP, by nlinarith, by nlinarith⟩
  · rintro ⟨hP, h2, h1⟩
    rw [det_oscTrivialJacobian_factor hP.le hξ.le]; nlinarith

/-- Exact characterization of the pitchfork bifurcation locus ($\det = 0$) at $\phi = 0$. -/
theorem det_oscTrivialJacobian_eq_zero_iff {P ξ σ : ℝ} (hξ : 0 < ξ) (hP0 : 0 ≤ P) :
    (oscTrivialJacobian P ξ σ).det = 0 ↔
      2 * ξ ≤ P ∧ (σ = oscBifurcationSigma1 P ξ ∨ σ = oscBifurcationSigma2 P ξ) := by
  constructor
  · intro h0
    have hP : 2 * ξ ≤ P := by
      rw [det_oscTrivialJacobian] at h0
      nlinarith [sq_nonneg (1 - σ)]
    rw [det_oscTrivialJacobian_factor hP hξ.le] at h0
    have hfac : (σ - oscBifurcationSigma1 P ξ) * (σ - oscBifurcationSigma2 P ξ) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact ⟨hP, Or.inl (sub_eq_zero.mp h1)⟩
    · exact ⟨hP, Or.inr (sub_eq_zero.mp h2)⟩
  · rintro ⟨hP, rfl | rfl⟩ <;> rw [det_oscTrivialJacobian_factor hP hξ.le] <;> ring

/-- Polar slow-flow vector field $(r, \alpha) \mapsto (r', \alpha')$ on
$\mathrm{Fin}\,2 \to \mathbb{R}$. -/
noncomputable def oscPolarVec (P ξ σ : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![oscPolarRadialRHS P ξ (v 0) (v 1), oscPolarAngleRHS P σ (v 0) (v 1)]

theorem oscPolarVec_def (P ξ σ : ℝ) (v : Fin 2 → ℝ) :
    oscPolarVec P ξ σ v =
      ![oscPolarRadialRHS P ξ (v 0) (v 1), oscPolarAngleRHS P σ (v 0) (v 1)] := by rfl

/-- Exact $2 \times 2$ Jacobian matrix of the polar slow-flow at a nontrivial equilibrium
$(r, \alpha)$ with $r \ne 0$ and $\frac{P}{2}\sin(2\alpha) = \xi$. -/
noncomputable def oscPolarJacobian (P ξ r α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, (P / 2) * r * Real.cos (2 * α)], ![-r / 8, -ξ]]

theorem oscPolarJacobian_def (P ξ r α : ℝ) :
    oscPolarJacobian P ξ r α =
      Matrix.of ![![0, (P / 2) * r * Real.cos (2 * α)], ![-r / 8, -ξ]] := by rfl

/-- Fréchet differentiability of the polar slow-flow `oscPolarVec` at any nontrivial equilibrium
$(r, \alpha)$ with $r \ne 0$ and `oscPolarRadialRHS P ξ r α = 0`. -/
theorem hasFDerivAt_oscPolarVec_of_eq {P ξ σ r α : ℝ} (hr : r ≠ 0)
    (heq : oscPolarRadialRHS P ξ r α = 0) :
    HasFDerivAt (oscPolarVec P ξ σ)
      (Matrix.toLin' (oscPolarJacobian P ξ r α)).toContinuousLinearMap ![r, α] := by
  have hsin : (P / 4) * Real.sin (2 * α) - ξ / 2 = 0 :=
    (mul_eq_zero.mp (by rwa [oscPolarRadialRHS_def] at heq)).resolve_right hr
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hp0 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0) p0 ![r, α] := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 1) p1 ![r, α] := p1.hasFDerivAt
  have h2α : HasFDerivAt (fun v : Fin 2 → ℝ ↦ 2 * v 1) ((2 : ℝ) • p1) ![r, α] :=
    hp1.const_mul 2
  have hsin_d : HasFDerivAt (fun v : Fin 2 → ℝ ↦ Real.sin (2 * v 1))
      (Real.cos (2 * α) • ((2 : ℝ) • p1)) ![r, α] := by
    simpa [Function.comp_def, Matrix.cons_val_one] using
      (Real.hasDerivAt_sin (2 * α)).comp_hasFDerivAt ![r, α] h2α
  have hcos_d : HasFDerivAt (fun v : Fin 2 → ℝ ↦ Real.cos (2 * v 1))
      ((-Real.sin (2 * α)) • ((2 : ℝ) • p1)) ![r, α] := by
    simpa [Function.comp_def, Matrix.cons_val_one] using
      (Real.hasDerivAt_cos (2 * α)).comp_hasFDerivAt ![r, α] h2α
  refine hasFDerivAt_pi'.mpr fun i ↦ ?_
  fin_cases i
  · change HasFDerivAt (fun v : Fin 2 → ℝ ↦ oscPolarVec P ξ σ v 0) _ ![r, α]
    have hfn : (fun v : Fin 2 → ℝ ↦ oscPolarVec P ξ σ v 0) =
        fun v ↦ ((P / 4) * Real.sin (2 * v 1) - ξ / 2) * v 0 :=
      funext fun v ↦ by simp [oscPolarVec_def, oscPolarRadialRHS_def]
    rw [hfn]
    have hd := ((hsin_d.const_mul (P / 4)).sub_const (ξ / 2)).mul hp0
    refine hd.congr_fderiv ?_
    ext w
    simp [p0, p1, oscPolarJacobian_def, dotProduct, Fin.sum_univ_two]
    linear_combination (w 0) * hsin
  · change HasFDerivAt (fun v : Fin 2 → ℝ ↦ oscPolarVec P ξ σ v 1) _ ![r, α]
    have hfn : (fun v : Fin 2 → ℝ ↦ oscPolarVec P ξ σ v 1) =
        fun v ↦ (1 - σ) / 2 + (P / 4) * Real.cos (2 * v 1) - v 0 ^ 2 / 16 :=
      funext fun v ↦ by simp [oscPolarVec_def, oscPolarAngleRHS_def]
    rw [hfn]
    have hsq : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0 ^ 2 / 16)
        (((2 * r) / 16 : ℝ) • p0) ![r, α] := by
      simpa [div_eq_mul_inv, smul_smul, mul_comm, mul_left_comm, mul_assoc] using
        ((hp0.pow 2).const_mul (1 / 16 : ℝ))
    have hd := ((hcos_d.const_mul (P / 4)).const_add ((1 - σ) / 2)).sub hsq
    refine hd.congr_fderiv ?_
    ext w
    simp [p0, p1, oscPolarJacobian_def, dotProduct, Fin.sum_univ_two]
    linear_combination -2 * w 1 * hsin

/-- Trace of the nontrivial-equilibrium polar Jacobian equals $-\xi$. -/
@[simp, grind =]
theorem trace_oscPolarJacobian (P ξ r α : ℝ) : (oscPolarJacobian P ξ r α).trace = -ξ := by
  rw [Matrix.trace_fin_two, oscPolarJacobian_def]; simp

/-- Determinant of the nontrivial-equilibrium polar Jacobian equals
$(r^2 / 16) P \cos(2\alpha)$. -/
theorem det_oscPolarJacobian (P ξ r α : ℝ) :
    (oscPolarJacobian P ξ r α).det = (r ^ 2 / 16) * (P * Real.cos (2 * α)) := by
  rw [Matrix.det_fin_two, oscPolarJacobian_def]; simp; ring

/-- **Linear asymptotic stability of Branch 1**: for $P > 2\xi > 0$ and $\sigma < \sigma_{B1}$,
`(oscAmpBranch1 P ξ σ, oscBranch1Angle P ξ)` is a polar equilibrium with $\mathrm{tr} = -\xi < 0$,
$\det = \frac{r_1^2}{16}\sqrt{P^2 - 4\xi^2} > 0$, and every Jacobian eigenvalue has strictly
negative real part. -/
theorem oscBranch1_linearly_stable {P ξ σ : ℝ} (hξ : 0 < ξ) (hP : 2 * ξ < P)
    (hσ : σ < oscBifurcationSigma1 P ξ) :
    oscPolarRadialRHS P ξ (oscAmpBranch1 P ξ σ) (oscBranch1Angle P ξ) = 0 ∧
      oscPolarAngleRHS P σ (oscAmpBranch1 P ξ σ) (oscBranch1Angle P ξ) = 0 ∧
      (oscPolarJacobian P ξ (oscAmpBranch1 P ξ σ) (oscBranch1Angle P ξ)).trace = -ξ ∧
      (oscPolarJacobian P ξ (oscAmpBranch1 P ξ σ) (oscBranch1Angle P ξ)).det =
        (oscAmpBranch1 P ξ σ ^ 2 / 16) * Real.sqrt (P ^ 2 - 4 * ξ ^ 2) ∧
      0 < (oscPolarJacobian P ξ (oscAmpBranch1 P ξ σ) (oscBranch1Angle P ξ)).det ∧
      ∀ μ : ℂ, μ ^ 2 - ((oscPolarJacobian P ξ (oscAmpBranch1 P ξ σ)
          (oscBranch1Angle P ξ)).trace : ℂ) * μ +
          ((oscPolarJacobian P ξ (oscAmpBranch1 P ξ σ) (oscBranch1Angle P ξ)).det : ℂ) = 0 →
        μ.re < 0 := by
  obtain ⟨hs, hc⟩ := branch1Angle_trig hξ hP.le
  have hr_pos := oscAmpBranch1_pos hσ
  have hr2 := oscAmpBranch1_sq hσ.le
  have hsr_pos : 0 < Real.sqrt (P ^ 2 - 4 * ξ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have htr : (oscPolarJacobian P ξ (oscAmpBranch1 P ξ σ) (oscBranch1Angle P ξ)).trace = -ξ :=
    trace_oscPolarJacobian _ _ _ _
  have hdet : (oscPolarJacobian P ξ (oscAmpBranch1 P ξ σ) (oscBranch1Angle P ξ)).det =
      (oscAmpBranch1 P ξ σ ^ 2 / 16) * Real.sqrt (P ^ 2 - 4 * ξ ^ 2) := by
    rw [det_oscPolarJacobian, hc]
  have hdet_pos : 0 < (oscPolarJacobian P ξ (oscAmpBranch1 P ξ σ) (oscBranch1Angle P ξ)).det := by
    rw [hdet]; positivity
  refine ⟨by rw [oscPolarRadialRHS_def]; rw [show (P / 4) * Real.sin (2 * oscBranch1Angle P ξ) -
      ξ / 2 = 0 by linarith]; ring,
    by rw [oscPolarAngleRHS_def]; linarith, htr, hdet, hdet_pos, fun μ hchar ↦
      matrix_two_eigenvalue_re_neg_of_trace_neg_det_pos (by linarith) hdet_pos hchar⟩

/-- **Saddle instability of Branch 2**: for $P > 2\xi > 0$ and $\sigma < \sigma_{B2}$,
`(oscAmpBranch2 P ξ σ, oscBranch2Angle P ξ)` is a polar equilibrium with
$\det = -\frac{r_2^2}{16}\sqrt{P^2 - 4\xi^2} < 0$, admitting one negative and one positive real
eigenvalue. -/
theorem oscBranch2_saddle_unstable {P ξ σ : ℝ} (hξ : 0 < ξ) (hP : 2 * ξ < P)
    (hσ : σ < oscBifurcationSigma2 P ξ) :
    oscPolarRadialRHS P ξ (oscAmpBranch2 P ξ σ) (oscBranch2Angle P ξ) = 0 ∧
      oscPolarAngleRHS P σ (oscAmpBranch2 P ξ σ) (oscBranch2Angle P ξ) = 0 ∧
      (oscPolarJacobian P ξ (oscAmpBranch2 P ξ σ) (oscBranch2Angle P ξ)).det =
        -((oscAmpBranch2 P ξ σ ^ 2 / 16) * Real.sqrt (P ^ 2 - 4 * ξ ^ 2)) ∧
      (oscPolarJacobian P ξ (oscAmpBranch2 P ξ σ) (oscBranch2Angle P ξ)).det < 0 ∧
      ∃ ev₁ ev₂ : ℝ, ev₁ < 0 ∧ 0 < ev₂ ∧
        ∀ μ : ℂ, μ ^ 2 - ((oscPolarJacobian P ξ (oscAmpBranch2 P ξ σ)
            (oscBranch2Angle P ξ)).trace : ℂ) * μ +
            ((oscPolarJacobian P ξ (oscAmpBranch2 P ξ σ) (oscBranch2Angle P ξ)).det : ℂ) = 0 ↔
          μ = (ev₁ : ℂ) ∨ μ = (ev₂ : ℂ) := by
  obtain ⟨hs, hc⟩ := branch2Angle_trig hξ hP.le
  have hr_pos := oscAmpBranch2_pos hσ
  have hr2 := oscAmpBranch2_sq hσ.le
  have hsr_pos : 0 < Real.sqrt (P ^ 2 - 4 * ξ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hdet : (oscPolarJacobian P ξ (oscAmpBranch2 P ξ σ) (oscBranch2Angle P ξ)).det =
      -((oscAmpBranch2 P ξ σ ^ 2 / 16) * Real.sqrt (P ^ 2 - 4 * ξ ^ 2)) := by
    rw [det_oscPolarJacobian, hc]; ring
  have hdet_neg : (oscPolarJacobian P ξ (oscAmpBranch2 P ξ σ) (oscBranch2Angle P ξ)).det < 0 := by
    rw [hdet]; nlinarith [sq_pos_of_pos hr_pos]
  exact ⟨by rw [oscPolarRadialRHS_def]; rw [show (P / 4) * Real.sin (2 * oscBranch2Angle P ξ) -
      ξ / 2 = 0 by linarith]; ring,
    by rw [oscPolarAngleRHS_def]; linarith, hdet, hdet_neg,
    matrix_two_saddle_eigenvalues_of_det_neg hdet_neg⟩

/-- Exact energy dissipation identity $\frac{d}{dt}\|\phi(t)\|^2 =
P\,\mathrm{Re}(\phi)\,\mathrm{Im}(\phi) - \xi\|\phi(t)\|^2$ along any slow-flow solution. -/
theorem hasDerivAt_norm_sq_oscSlowFlow {P ξ σ t : ℝ} {φ : ℝ → ℂ}
    (hφ : HasDerivAt φ (oscSlowFlowRHS P ξ σ (φ t)) t) :
    HasDerivAt (fun s : ℝ ↦ ‖φ s‖ ^ 2) (P * (φ t).re * (φ t).im - ξ * ‖φ t‖ ^ 2) t := by
  have hre : HasDerivAt (fun s ↦ (φ s).re) (oscSlowFlowRHS P ξ σ (φ t)).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hφ
  have him : HasDerivAt (fun s ↦ (φ s).im) (oscSlowFlowRHS P ξ σ (φ t)).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hφ
  have hfun : (fun s : ℝ ↦ ‖φ s‖ ^ 2) = fun s ↦ (φ s).re ^ 2 + (φ s).im ^ 2 := funext fun s ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hfun]
  refine ((hre.pow 2).add (him.pow 2)).congr_deriv ?_
  have hco := oscSlowFlowVec_coords P ξ σ ![(φ t).re, (φ t).im]
  have hre_rhs : (oscSlowFlowRHS P ξ σ (φ t)).re =
      -(ξ / 2) * (φ t).re + ((σ - 1) / 2 + P / 4) * (φ t).im +
        (1 / 16) * ((φ t).re ^ 2 + (φ t).im ^ 2) * (φ t).im := by
    simpa [oscSlowFlowVec_def] using hco.1
  have him_rhs : (oscSlowFlowRHS P ξ σ (φ t)).im =
      ((1 - σ) / 2 + P / 4) * (φ t).re - (ξ / 2) * (φ t).im -
        (1 / 16) * ((φ t).re ^ 2 + (φ t).im ^ 2) * (φ t).re := by
    simpa [oscSlowFlowVec_def] using hco.2
  have hnorm : ‖φ t‖ ^ 2 = (φ t).re ^ 2 + (φ t).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hre_rhs, him_rhs, hnorm]; ring

/-- **Global exponential bound** for every solution of the autonomous slow-flow with $P \ge 0$:
$\|\phi(t)\| \le \|\phi(0)\| \exp\bigl(-\frac{\xi - P/2}{2} t\bigr)$ for all $t \ge 0$. -/
theorem norm_le_exp_of_oscSlowFlow {P ξ σ : ℝ} (hP0 : 0 ≤ P) {φ : ℝ → ℂ}
    (hφ : ∀ t ≥ 0, HasDerivAt φ (oscSlowFlowRHS P ξ σ (φ t)) t) {t : ℝ} (ht : 0 ≤ t) :
    ‖φ t‖ ≤ ‖φ 0‖ * Real.exp (-((ξ - P / 2) / 2) * t) := by
  let E : ℝ → ℝ := fun s ↦ ‖φ s‖ ^ 2
  let E' : ℝ → ℝ := fun s ↦ P * (φ s).re * (φ s).im - ξ * ‖φ s‖ ^ 2
  have hE_cont : ContinuousOn E (Set.Icc 0 t) := fun s hs ↦
    ((hφ s hs.1).continuousAt.norm.pow 2).continuousWithinAt
  have hE_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt E (E' s) s := fun s hs ↦
    hasDerivAt_norm_sq_oscSlowFlow (hφ s hs.1.le)
  have hineq : ∀ s ∈ Set.Ioo 0 t, E' s ≤ -(ξ - P / 2) * E s := fun s _ ↦ by
    have hnorm : ‖φ s‖ ^ 2 = (φ s).re ^ 2 + (φ s).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hxy : 2 * ((φ s).re * (φ s).im) ≤ (φ s).re ^ 2 + (φ s).im ^ 2 := by
      nlinarith [sq_nonneg ((φ s).re - (φ s).im)]
    dsimp [E, E']
    rw [hnorm]
    nlinarith
  have hcomp := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht hE_cont continuousOn_const
    intervalIntegrable_const hE_deriv hineq
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hcomp
  have hsq : ‖φ t‖ ^ 2 ≤ (‖φ 0‖ * Real.exp (-((ξ - P / 2) / 2) * t)) ^ 2 := by
    have hrhs : (‖φ 0‖ * Real.exp (-((ξ - P / 2) / 2) * t)) ^ 2 =
        ‖φ 0‖ ^ 2 * Real.exp (t * -(ξ - P / 2)) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    rwa [hrhs]
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq
    (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)] using Real.sqrt_le_sqrt hsq

/-- Global asymptotic convergence $\phi(t) \to 0$ as $t \to +\infty$ whenever $0 \le P < 2\xi$. -/
theorem tendsto_zero_of_oscSlowFlow {P ξ σ : ℝ} (hP0 : 0 ≤ P) (hP : P < 2 * ξ) {φ : ℝ → ℂ}
    (hφ : ∀ t ≥ 0, HasDerivAt φ (oscSlowFlowRHS P ξ σ (φ t)) t) :
    Tendsto φ atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hrate : 0 < (ξ - P / 2) / 2 := by linarith
  have hlim : Tendsto (fun t : ℝ ↦ ‖φ 0‖ * Real.exp (-((ξ - P / 2) / 2) * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate))).const_mul ‖φ 0‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact norm_le_exp_of_oscSlowFlow hP0 hφ ht

end PolarStabilityAndDecay

/-! ### 3. Coupled Steady Capsule Velocity, Envelopes, and Benchmark Witnesses -/

section VelocityEnvelopesAndBenchmarks

/-- Steady-state average capsule drift velocity $D_1 = D^*(|\phi_1|)$ on the stable Branch 1. -/
noncomputable def oscSteadyVelocity1 (P ξ μ₁ μ₂ σ : ℝ) : ℝ :=
  steadyDriftVelocity μ₁ μ₂ (oscAmpBranch1 P ξ σ)

/-- Steady-state average capsule drift velocity $D_2 = D^*(|\phi_2|)$ on the unstable Branch 2. -/
noncomputable def oscSteadyVelocity2 (P ξ μ₁ μ₂ σ : ℝ) : ℝ :=
  steadyDriftVelocity μ₁ μ₂ (oscAmpBranch2 P ξ σ)

theorem oscSteadyVelocity1_def (P ξ μ₁ μ₂ σ : ℝ) :
    oscSteadyVelocity1 P ξ μ₁ μ₂ σ = steadyDriftVelocity μ₁ μ₂ (oscAmpBranch1 P ξ σ) := by rfl

theorem oscSteadyVelocity2_def (P ξ μ₁ μ₂ σ : ℝ) :
    oscSteadyVelocity2 P ξ μ₁ μ₂ σ = steadyDriftVelocity μ₁ μ₂ (oscAmpBranch2 P ξ σ) := by rfl

/-- Branch 1 steady-state velocity solves $d_0(\mu_1, \mu_2, |\phi_1|, D_1) = 0$. -/
theorem driftFourierD0_oscSteadyVelocity1_eq_zero {P ξ μ₁ μ₂ σ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hσ : σ < oscBifurcationSigma1 P ξ) :
    driftFourierD0 μ₁ μ₂ (oscAmpBranch1 P ξ σ) (oscSteadyVelocity1 P ξ μ₁ μ₂ σ) = 0 :=
  driftFourierD0_steadyDriftVelocity_eq_zero hμ₁ hμ₂ (oscAmpBranch1_pos hσ)

/-- Branch 2 steady-state velocity solves $d_0(\mu_1, \mu_2, |\phi_2|, D_2) = 0$. -/
theorem driftFourierD0_oscSteadyVelocity2_eq_zero {P ξ μ₁ μ₂ σ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hσ : σ < oscBifurcationSigma2 P ξ) :
    driftFourierD0 μ₁ μ₂ (oscAmpBranch2 P ξ σ) (oscSteadyVelocity2 P ξ μ₁ μ₂ σ) = 0 :=
  driftFourierD0_steadyDriftVelocity_eq_zero hμ₁ hμ₂ (oscAmpBranch2_pos hσ)

/-- On $(-\infty, \sigma_{B1}]$, the stable pendulum amplitude `oscAmpBranch1 P ξ` is strictly
decreasing in the frequency detuning $\sigma$ (decreasing $\sigma$ strictly increases amplitude). -/
theorem oscAmpBranch1_strictAntiOn (P ξ : ℝ) :
    StrictAntiOn (oscAmpBranch1 P ξ) (Set.Iic (oscBifurcationSigma1 P ξ)) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  rw [oscAmpBranch1_def, oscAmpBranch1_def, oscAmpBranch1_radicand, oscAmpBranch1_radicand]
  exact Real.sqrt_lt_sqrt (by linarith [Set.mem_Iic.mp hσ₂]) (by linarith)

/-- For $0 < \mu_1 < \mu_2$, the stable steady-state forward capsule velocity
`oscSteadyVelocity1 P ξ μ₁ μ₂` is strictly decreasing in the detuning $\sigma$ on
$(-\infty, \sigma_{B1}]$. -/
theorem oscSteadyVelocity1_strictAntiOn {P ξ μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ : μ₁ < μ₂) :
    StrictAntiOn (oscSteadyVelocity1 P ξ μ₁ μ₂) (Set.Iic (oscBifurcationSigma1 P ξ)) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  rw [oscSteadyVelocity1_def, oscSteadyVelocity1_def]
  exact steadyDriftVelocity_strictMono_amplitude hμ₁ hμ (oscAmpBranch1_nonneg P ξ σ₂)
    (oscAmpBranch1_nonneg P ξ σ₁) (oscAmpBranch1_strictAntiOn P ξ hσ₁ hσ₂ hlt)

/-- In Region III ($P > 2\xi > 0$, $\sigma < \sigma_{B2}$) with $0 < \mu_1 < \mu_2$, both
nontrivial branches yield strictly positive forward drift and $0 < D_2 < D_1$. -/
theorem oscSteadyVelocity2_lt_velocity1 {P ξ μ₁ μ₂ σ : ℝ} (hμ₁ : 0 < μ₁) (hμ : μ₁ < μ₂)
    (hξ : 0 < ξ) (hP : 2 * ξ < P) (hσ : σ < oscBifurcationSigma2 P ξ) :
    0 < oscSteadyVelocity2 P ξ μ₁ μ₂ σ ∧
      oscSteadyVelocity2 P ξ μ₁ μ₂ σ < oscSteadyVelocity1 P ξ μ₁ μ₂ σ := by
  have hpos2 := oscAmpBranch2_pos hσ
  have hlt := oscAmpBranch2_lt_branch1 hξ.le hP hσ
  refine ⟨?_, ?_⟩
  · rw [oscSteadyVelocity2_def]
    exact (steadyDriftVelocity_pos_iff hμ₁ (hμ₁.trans hμ) hpos2).mpr hμ
  · rw [oscSteadyVelocity2_def, oscSteadyVelocity1_def]
    exact steadyDriftVelocity_strictMono_amplitude hμ₁ hμ hpos2.le (hpos2.trans hlt).le hlt

/-- Slow-flow mean capsule velocity $\bar{V}(t) = \varepsilon^{3/2} D(\varepsilon t)$ with
slow-time argument $t_1 = \varepsilon t$. -/
noncomputable def oscMeanVelocity (ε : ℝ) (D : ℝ → ℝ) (t : ℝ) : ℝ :=
  ε ^ (3 / 2 : ℝ) * D (ε * t)

/-- Slow-flow upper amplitude envelope of capsule velocity
$A_V(t) = \varepsilon^{3/2}(D(\varepsilon t) + \|\phi(\varepsilon t)\|)$. -/
noncomputable def oscVelEnvelope (ε : ℝ) (D : ℝ → ℝ) (φ : ℝ → ℂ) (t : ℝ) : ℝ :=
  ε ^ (3 / 2 : ℝ) * (D (ε * t) + ‖φ (ε * t)‖)

/-- Slow-flow amplitude envelope of pendulum oscillations
$A_\theta(t) = \sqrt{\varepsilon}\,\|\phi(\varepsilon t)\|$. -/
noncomputable def oscAngleEnvelope (ε : ℝ) (φ : ℝ → ℂ) (t : ℝ) : ℝ :=
  Real.sqrt ε * ‖φ (ε * t)‖

theorem oscMeanVelocity_def (ε : ℝ) (D : ℝ → ℝ) (t : ℝ) :
    oscMeanVelocity ε D t = ε ^ (3 / 2 : ℝ) * D (ε * t) := by rfl

theorem oscVelEnvelope_def (ε : ℝ) (D : ℝ → ℝ) (φ : ℝ → ℂ) (t : ℝ) :
    oscVelEnvelope ε D φ t = ε ^ (3 / 2 : ℝ) * (D (ε * t) + ‖φ (ε * t)‖) := by rfl

theorem oscAngleEnvelope_def (ε : ℝ) (φ : ℝ → ℂ) (t : ℝ) :
    oscAngleEnvelope ε φ t = Real.sqrt ε * ‖φ (ε * t)‖ := by rfl

private lemma rpow_three_halves_eq_sqrt_mul {ε : ℝ} (hε : 0 ≤ ε) :
    ε ^ (3 / 2 : ℝ) = Real.sqrt ε * ε := by
  rcases hε.eq_or_lt with rfl | hpos
  · simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.rpow_add hpos, Real.rpow_one]

/-- Exact scaling bridge between $v(t) = \sqrt{\varepsilon} \cdot \varepsilon D(\varepsilon t)$
and `oscMeanVelocity`. -/
theorem oscMeanVelocity_eq_sqrt_mul {ε : ℝ} (hε : 0 ≤ ε) (D : ℝ → ℝ) (t : ℝ) :
    oscMeanVelocity ε D t = Real.sqrt ε * (ε * D (ε * t)) := by
  rw [oscMeanVelocity_def, rpow_three_halves_eq_sqrt_mul hε, mul_assoc]

/-- The leading-order asymptotic capsule velocity $\sqrt{\varepsilon}\varepsilon(D(\varepsilon t) -
\|\phi(\varepsilon t)\|\cos(t + \delta))$ is bounded above by `oscVelEnvelope`. -/
theorem capsuleVel_le_oscVelEnvelope {ε : ℝ} (hε : 0 ≤ ε) (D : ℝ → ℝ) (φ : ℝ → ℂ) (δ t : ℝ) :
    Real.sqrt ε * (ε * (D (ε * t) - ‖φ (ε * t)‖ * Real.cos (t + δ))) ≤
      oscVelEnvelope ε D φ t := by
  rw [oscVelEnvelope_def, rpow_three_halves_eq_sqrt_mul hε, mul_assoc]
  have hcos : -1 ≤ Real.cos (t + δ) := Real.neg_one_le_cos (t + δ)
  have hle : D (ε * t) - ‖φ (ε * t)‖ * Real.cos (t + δ) ≤ D (ε * t) + ‖φ (ε * t)‖ := by
    nlinarith [norm_nonneg (φ (ε * t))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hε) (Real.sqrt_nonneg ε)

/-- The leading-order asymptotic pendulum angle
$\sqrt{\varepsilon}\,\mathrm{Im}(\phi(\varepsilon t) e^{i t})$ is bounded in absolute value by
`oscAngleEnvelope`. -/
theorem abs_pendulumAngle_le_oscAngleEnvelope (ε : ℝ) (φ : ℝ → ℂ) (t : ℝ) :
    |Real.sqrt ε * (φ (ε * t) * Complex.exp (Complex.I * (t : ℂ))).im| ≤
      oscAngleEnvelope ε φ t := by
  rw [oscAngleEnvelope_def, fastTimeMode_im_eq_norm_sin, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg ε), abs_mul, abs_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)) (Real.sqrt_nonneg ε)

/-- Concrete witness showing at benchmark parameters $\varepsilon = 0.01, P = 8, \xi = 1,
\sigma = 0, t = 1$ that (a) for slow time $t_1 = \varepsilon t$,
$t_1 / \varepsilon \ne \varepsilon t$, and (b) the steady complex amplitude
`oscBranch1FixedPoint 8 1 0` has nonzero imaginary part, so real amplitude envelopes require slow
time $\varepsilon t$ and modulus $\|\phi\|$. -/
theorem oscEnvelope_slowTime_and_modulus_witness :
    let ε : ℝ := 0.01
    let t : ℝ := 1
    let t₁ : ℝ := ε * t
    t₁ / ε ≠ ε * t ∧ (oscBranch1FixedPoint 8 1 0).im ≠ 0 := by
  constructor
  · norm_num
  · rw [oscBranch1FixedPoint_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    have hσ1 : (0 : ℝ) < oscBifurcationSigma1 8 1 := by
      rw [oscBifurcationSigma1_def]; positivity
    have hamp_pos : 0 < oscAmpBranch1 8 1 0 := oscAmpBranch1_pos hσ1
    have harg_pos : 0 < Real.arcsin (2 * 1 / 8) := Real.arcsin_pos.mpr (by norm_num)
    have harg_lt : Real.arcsin (2 * 1 / 8) < Real.pi / 2 :=
      Real.arcsin_lt_pi_div_two.mpr (by norm_num)
    have hsin_pos : 0 < Real.sin (oscBranch1Angle 8 1) := by
      rw [oscBranch1Angle_def]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    exact (mul_pos hamp_pos hsin_pos).ne'

/-- Identification between `oscillatoryCase2Pendulum.toNondim` and the Case 2 oscillatory benchmark
configuration `oscNondimPendulum 0.01 8 1 1 2 2`. -/
theorem oscBenchmark_case2_pendulum_bridge :
    oscillatoryCase2Pendulum.toNondim = oscNondimPendulum 0.01 8 1 1 2 2 := by
  rw [oscillatoryCase2_toNondim, oscNondimPendulum_def]; ext <;> norm_num

/-- **Case 1 Region I benchmark witness** ($P = 1, \xi = 1, \sigma = 0, \mu_1 = 1, \mu_2 = 2$):
$\phi = 0$ is the unique fixed point, linearly asymptotically stable, and globally exponentially
attracting at rate $1/4$. -/
theorem oscBenchmark_case1_regionI :
    (∀ φ : ℂ, oscSlowFlowRHS 1 1 0 φ = 0 ↔ φ = 0) ∧
      (oscTrivialJacobian 1 1 0).trace = -1 ∧
      0 < (oscTrivialJacobian 1 1 0).det ∧
      ∀ (φ : ℝ → ℂ), (∀ t ≥ 0, HasDerivAt φ (oscSlowFlowRHS 1 1 0 (φ t)) t) →
        (∀ t ≥ 0, ‖φ t‖ ≤ ‖φ 0‖ * Real.exp (-(1 / 4 : ℝ) * t)) ∧ Tendsto φ atTop (𝓝 0) := by
  refine ⟨fun φ ↦ oscSlowFlowRHS_regionI_iff (by norm_num) (by norm_num) (Or.inl (by norm_num)) φ,
    trace_oscTrivialJacobian 1 1 0,
    (det_oscTrivialJacobian_pos_iff (by norm_num) (by norm_num)).mpr (Or.inl (by norm_num)),
    fun φ hφ ↦ ⟨fun t ht ↦ ?_, tendsto_zero_of_oscSlowFlow (by norm_num) (by norm_num) hφ⟩⟩
  have h := norm_le_exp_of_oscSlowFlow (P := 1) (ξ := 1) (σ := 0) (by norm_num) hφ ht
  norm_num at h ⊢; exact h

/-- **Case 2 Region II benchmark witness** ($P = 8, \xi = 1, \sigma = 0, \mu_1 = 1, \mu_2 = 2$):
lies in Region II ($\sigma_{B2} < 0 < \sigma_{B1}$), where $\phi = 0$ is an unstable saddle and
Branch 1 is asymptotically stable with strictly positive forward capsule velocity $D_1 > 0$. -/
theorem oscBenchmark_case2_regionII :
    oscBifurcationSigma2 8 1 < 0 ∧
      0 < oscBifurcationSigma1 8 1 ∧
      (oscTrivialJacobian 8 1 0).det < 0 ∧
      (oscPolarJacobian 8 1 (oscAmpBranch1 8 1 0) (oscBranch1Angle 8 1)).trace = -1 ∧
      0 < (oscPolarJacobian 8 1 (oscAmpBranch1 8 1 0) (oscBranch1Angle 8 1)).det ∧
      0 < oscSteadyVelocity1 8 1 1 2 0 := by
  have hsr : (2 : ℝ) < Real.sqrt 60 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hσ2 : oscBifurcationSigma2 8 1 < 0 := by
    rw [oscBifurcationSigma2_def]
    rw [show (8 : ℝ) ^ 2 - 4 * (1 : ℝ) ^ 2 = 60 by norm_num]
    linarith
  have hσ1 : 0 < oscBifurcationSigma1 8 1 := by
    rw [oscBifurcationSigma1_def]
    rw [show (8 : ℝ) ^ 2 - 4 * (1 : ℝ) ^ 2 = 60 by norm_num]
    linarith [Real.sqrt_nonneg 60]
  have hdet0 : (oscTrivialJacobian 8 1 0).det < 0 :=
    (det_oscTrivialJacobian_neg_iff (by norm_num) (by norm_num)).mpr ⟨by norm_num, hσ2, hσ1⟩
  obtain ⟨_, _, htr1, _, hdet1, _⟩ :=
    oscBranch1_linearly_stable (P := 8) (ξ := 1) (σ := 0) (by norm_num) (by norm_num) hσ1
  have hvel : 0 < oscSteadyVelocity1 8 1 1 2 0 := by
    rw [oscSteadyVelocity1_def]
    exact (steadyDriftVelocity_pos_iff (by norm_num) (by norm_num) (oscAmpBranch1_pos hσ1)).mpr
      (by norm_num)
  exact ⟨hσ2, hσ1, hdet0, htr1, hdet1, hvel⟩

/-- **Cases 3 & 4 Region III benchmark witness** ($P = 8, \xi = 1, \sigma = -6, \mu_1 = 1,
\mu_2 = 2$): lies in bistable Region III ($-6 < \sigma_{B2}$), where both $\phi = 0$ and Branch 1
are asymptotically stable, Branch 2 is an unstable saddle, $0 < D_2 < D_1$, and Case 3 achieves a
strictly higher steady capsule velocity than Case 2. -/
theorem oscBenchmark_case34_regionIII :
    (-6 : ℝ) < oscBifurcationSigma2 8 1 ∧
      0 < (oscTrivialJacobian 8 1 (-6)).det ∧
      (oscPolarJacobian 8 1 (oscAmpBranch2 8 1 (-6)) (oscBranch2Angle 8 1)).det < 0 ∧
      0 < (oscPolarJacobian 8 1 (oscAmpBranch1 8 1 (-6)) (oscBranch1Angle 8 1)).det ∧
      0 < oscSteadyVelocity2 8 1 1 2 (-6) ∧
      oscSteadyVelocity2 8 1 1 2 (-6) < oscSteadyVelocity1 8 1 1 2 (-6) ∧
      oscSteadyVelocity1 8 1 1 2 0 < oscSteadyVelocity1 8 1 1 2 (-6) := by
  have hsr_lt : Real.sqrt 60 < 8 := by
    rw [show (8 : ℝ) = Real.sqrt (8 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hσ2 : (-6 : ℝ) < oscBifurcationSigma2 8 1 := by
    rw [oscBifurcationSigma2_def]
    rw [show (8 : ℝ) ^ 2 - 4 * (1 : ℝ) ^ 2 = 60 by norm_num]
    linarith
  have hσ1 : (-6 : ℝ) < oscBifurcationSigma1 8 1 :=
    hσ2.trans (oscBifurcationSigma2_lt_sigma1 (by norm_num) (by norm_num))
  have hσ1_0 : (0 : ℝ) ≤ oscBifurcationSigma1 8 1 := by
    rw [oscBifurcationSigma1_def]
    rw [show (8 : ℝ) ^ 2 - 4 * (1 : ℝ) ^ 2 = 60 by norm_num]
    linarith [Real.sqrt_nonneg 60]
  have hdet0 : 0 < (oscTrivialJacobian 8 1 (-6)).det :=
    (det_oscTrivialJacobian_pos_iff (by norm_num) (by norm_num)).mpr (Or.inr (Or.inr hσ2))
  obtain ⟨_, _, _, hdet2, _⟩ :=
    oscBranch2_saddle_unstable (P := 8) (ξ := 1) (σ := -6) (by norm_num) (by norm_num) hσ2
  obtain ⟨_, _, _, _, hdet1, _⟩ :=
    oscBranch1_linearly_stable (P := 8) (ξ := 1) (σ := -6) (by norm_num) (by norm_num) hσ1
  obtain ⟨hv2_pos, hv2_lt_v1⟩ := oscSteadyVelocity2_lt_velocity1 (P := 8) (ξ := 1) (μ₁ := 1)
    (μ₂ := 2) (σ := -6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hσ2
  have hv_mono : oscSteadyVelocity1 8 1 1 2 0 < oscSteadyVelocity1 8 1 1 2 (-6) :=
    oscSteadyVelocity1_strictAntiOn (P := 8) (ξ := 1) (by norm_num) (by norm_num)
      hσ1.le hσ1_0 (by norm_num)
  exact ⟨hσ2, hdet0, hdet2, hdet1, hv2_pos, hv2_lt_v1, hv_mono⟩

end VelocityEnvelopesAndBenchmarks

end Papers.arxiv_2602_16277

end
