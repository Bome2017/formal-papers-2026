module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Jacimovic, "Maximum Entropy
   Probability Distributions on Spheres with Fixed Mean Busemann Function and
   Holomorphic-Information-Geometric Model of Cognition", arXiv:2609.20410 (v1),
   https://arxiv.org/abs/2609.20410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20410.Entropy
public import Papers.arxiv_2609_20410.Hypergeometric
public import Papers.arxiv_2609_20410.CircleMaxEnt
public import Papers.arxiv_2609_20410.PoincareSphere
public import Papers.arxiv_2609_20410.BergmanSphere
public import Papers.arxiv_2609_20410.CognitionRKHS

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Source Statement Discrepancies and Sharp Repairs

This module records formal counterexamples on genuine carriers satisfying all standing assumptions
of Vladimir Jacimovic's preprint *Maximum Entropy Probability Distributions on Spheres with Fixed
Mean Busemann Function and Holomorphic-Information-Geometric Model of Cognition*
(`arXiv:2609.20410v1`), paired with sharp repaired theorems for six statement discrepancies in
`Manuscript.tex`:

1. **Sign of canonical Busemann energy levels and log-partition derivatives** (Sections 2.2.2 and
   2.3.3, lines 380, 394, 407, 556, 564, 569): under the positive-exponent Boltzmann weight
   `exp (lam * beta)`, differentiating `+log Z` yields `E[beta] = +∂_lam log Z`, which is
   `-log(1 - r^2) ≥ 0` rather than `log(1 - r^2) ≤ 0`.
2. **Missing exponent `d` in the Poincaré Möbius Jacobian** (Section 2.2.1, eq.
   `\label{Poincare_Jacobian}`, line 298): raising `1 - ‖h_b(x)‖^2` to the `d`-th power gives
   numerator `(1 - ‖b‖^2)^d` rather than `1 - ‖b‖^2`.
3. **Quadratic term sign at `d = 4` and Appendix Proposition 2 for `d ≥ 3`** (Section 2.2.3,
   line 411; Appendix, eq. (892), lines 889–939): `-P_1(‖w‖^2)` yields `+2 ‖w‖^2 - ‖w‖^4 / 2`
   (not `+‖w‖^4 / 2`), and the closed form in eq. (892) holds only for `d = 2`.
4. **Exponents in the Bhattacharyya–Berezin identity and normalized Bergman kernel** (Section 3.2,
   eqs. `\label{Bhatt_coef_Poisson_Szego}` and `\label{normal_Bergman_kernel}`, lines 660 and 670):
   the Bhattacharyya overlap has exponent `m / 2` (equaling `Real.sqrt (berezinKernel m z₁ z₂)`),
   and the normalized Bergman kernel has square-root numerator and exponent `m + 1`.
5. **Leading sign in Appendix Proposition 1** (eq. `\label{hyp_diff}`, line 861): differentiating
   `lam ↦ ₂F₁ lam lam m (r^2)` at `lam = m` yields `-2 log(1 - r^2) / (1 - r^2)^m`.
6. **Laplace–Beltrami operator and `M`-harmonicity of interior Berezin sections** (Section 3.3,
   eq. (691), lines 689–693): the invariant Laplacian contracts the mixed complex Hessian
   `∂²f / (∂z_j ∂z̄_k)` (not `∂²f / (∂z_j ∂z_k)`), and annihilates boundary Poisson–Szegő kernels
   `p(ξ | ·)` (`ξ ∈ Metric.sphere 0 1`), whereas interior Berezin sections `B(·, u)` satisfy
   `△_M (B(·, u))(z) = -4 m² (1 - ‖m_u(z)‖²) B(z, u) ≠ 0`.

## Main declarations

* `Papers.arxiv_2609_20410.erratum1_circle_energy_sign_counterexample`,
  `Papers.arxiv_2609_20410.erratum1_circle_energy_repaired`,
  `Papers.arxiv_2609_20410.erratum1_poincare_disc_log_partition_deriv`,
  `Papers.arxiv_2609_20410.erratum1_bergman_log_partition_deriv`: counterexample and sharp
  repairs for the canonical energy level and log-partition derivative signs.
* `Papers.arxiv_2609_20410.erratum2_poincare_jacobian_counterexample`,
  `Papers.arxiv_2609_20410.erratum2_poincare_jacobian_repaired`: counterexample and sharp repair
  for the Poincaré Möbius Jacobian numerator exponent `d`.
* `Papers.arxiv_2609_20410.erratum3_dim4_energy_counterexample`,
  `Papers.arxiv_2609_20410.erratum3_dim4_energy_repaired`,
  `Papers.arxiv_2609_20410.erratum3_appendix_prop2_counterexample`,
  `Papers.arxiv_2609_20410.erratum3_appendix_prop2_repaired`,
  `Papers.arxiv_2609_20410.erratum3_appendix_prop2_dim4_repaired`: counterexamples and sharp
  repairs for `d = 4` canonical energy and Appendix Proposition 2.
* `Papers.arxiv_2609_20410.erratum4_bhattacharyya_berezin_counterexample`,
  `Papers.arxiv_2609_20410.erratum4_bhattacharyya_berezin_repaired`,
  `Papers.arxiv_2609_20410.erratum4_normalized_bergman_counterexample`,
  `Papers.arxiv_2609_20410.erratum4_normalized_bergman_repaired`: counterexamples and sharp
  repairs for the Bhattacharyya–Berezin overlap and normalized Bergman kernel exponents.
* `Papers.arxiv_2609_20410.erratum5_appendix_prop1_counterexample`,
  `Papers.arxiv_2609_20410.erratum5_appendix_prop1_repaired`: counterexample and sharp repair
  for the diagonal hypergeometric derivative sign in Appendix Proposition 1.

## Source correspondence

* `Manuscript.tex`, Section 2.2.1, eq. `\label{Poincare_Jacobian}` (line 298).
* `Manuscript.tex`, Section 2.2.3, eqs. `\label{energy_level_log_partition}`–
  `\label{energy_level_log_partition1}` and itemized dimension list (lines 380, 394, 407, 411).
* `Manuscript.tex`, Section 2.3.3, eq. `\label{energy_level_Bergman}` and Proposition 5
  (lines 556, 564, 569).
* `Manuscript.tex`, Section 3.2, eqs. `\label{Bhatt_coef_Poisson_Szego}` and
  `\label{normal_Bergman_kernel}` (lines 660, 670).
* `Manuscript.tex`, Appendix Propositions 1 and 2, eq. `\label{hyp_diff}` and eq. (892)
  (lines 861, 889–939).

## Formalization Notes

* Formalizes and repairs the six source statement discrepancies summarized above; all statements
  compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_2609_20410

/-! ### Erratum 1: Canonical Busemann Energy Level and Log-Partition Derivative Sign -/

section Erratum1

private lemma circleDenom_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    0 < 1 + r ^ 2 - 2 * r * Real.cos θ := by
  have h1 : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
  have h2 : 0 ≤ 2 * r * (1 - Real.cos θ) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one θ))
  linarith [show 1 + r ^ 2 - 2 * r * Real.cos θ = (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) by ring]

private lemma circleDenom_ne_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    1 + r ^ 2 - 2 * r * Real.cos θ ≠ 0 :=
  (circleDenom_pos hr0 hr1 θ).ne'

private lemma one_sub_mul_circle_ne_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 1 - (r : ℂ) * z ≠ 0 := by
  intro z hz hzero
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hnorm : ‖(r : ℂ) * z‖ ≤ r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    nlinarith
  have h1 : (r : ℂ) * z = 1 := (sub_eq_zero.mp hzero).symm
  rw [h1, norm_one] at hnorm
  linarith

private lemma clog_one_sub_mul_differentiableOn {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    DifferentiableOn ℂ (fun z : ℂ ↦ Complex.log (1 - (r : ℂ) * z))
      (Metric.closedBall (0 : ℂ) 1) := by
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ {z : ℂ | 1 - (r : ℂ) * z ∈ Complex.slitPlane} := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    apply Complex.mem_slitPlane_iff.mpr
    left
    have hre_le : ((r : ℂ) * z).re ≤ r := by
      calc ((r : ℂ) * z).re = r * z.re := by simp
        _ ≤ r * ‖z‖ := mul_le_mul_of_nonneg_left (Complex.re_le_norm z) hr0
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left hz hr0
        _ = r := mul_one r
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  exact DifferentiableOn.clog (by fun_prop) hsub

private lemma clog_one_sub_mul_diffContOnCl {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    DiffContOnCl ℂ (fun z : ℂ ↦ Complex.log (1 - (r : ℂ) * z)) (Metric.ball (0 : ℂ) 1) :=
  ((clog_one_sub_mul_differentiableOn hr0 hr1).mono
    Metric.closure_ball_subset_closedBall).diffContOnCl

private lemma circleDenom_complex_factor (r θ : ℝ) :
    ((1 + r ^ 2 - 2 * r * Real.cos θ : ℝ) : ℂ) =
      (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) *
        (1 - (r : ℂ) * Complex.exp (-Complex.I * θ)) := by
  have hcos : ((Real.cos θ : ℝ) : ℂ) =
      (Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    congr 1; congr 1 <;> · congr 1; ring
  have hexp : Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) = 1 := by
    rw [← Complex.exp_add, show Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 by ring,
      Complex.exp_zero]
  rw [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, hcos]
  calc
    1 + (r : ℂ) ^ 2 - 2 * (r : ℂ) *
        ((Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ)) / 2)
      = 1 - (r : ℂ) * Complex.exp (Complex.I * θ) - (r : ℂ) * Complex.exp (-Complex.I * θ) +
          (r : ℂ) ^ 2 * (Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ)) := by
        rw [hexp]; ring
    _ = (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) *
          (1 - (r : ℂ) * Complex.exp (-Complex.I * θ)) := by ring

private lemma integral_circle_wrappedCauchy_busemann {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (Φ : ℝ) :
    ∫ t in (0 : ℝ)..2 * Real.pi,
      ((2 * Real.pi)⁻¹ * ((1 - r ^ 2) / (1 - 2 * r * Real.cos (t - Φ) + r ^ 2))) *
        Real.log ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos (t - Φ))) =
      -Real.log (1 - r ^ 2) := by
  let g : ℝ → ℝ := fun θ ↦
    (2 * Real.pi)⁻¹ * ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ)) *
      (Real.log (1 - r ^ 2) - Real.log (1 + r ^ 2 - 2 * r * Real.cos θ))
  have hper : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    simp [g, Real.cos_add_two_pi]
  have heq :
      (fun t ↦
        ((2 * Real.pi)⁻¹ * ((1 - r ^ 2) / (1 - 2 * r * Real.cos (t - Φ) + r ^ 2))) *
          Real.log ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos (t - Φ)))) =
      fun t ↦ g (t - Φ) := by
    ext t
    rw [Real.log_div (sub_pos.mpr (by nlinarith)).ne' (circleDenom_ne_zero hr0 hr1 (t - Φ))]
    simp only [g]
    rw [show 1 - 2 * r * Real.cos (t - Φ) + r ^ 2 =
      1 + r ^ 2 - 2 * r * Real.cos (t - Φ) by ring]
  rw [heq, intervalIntegral.integral_comp_sub_right g Φ, zero_sub, sub_eq_add_neg]
  have hper_eq := hper.intervalIntegral_add_eq (-Φ) 0
  rw [add_comm (-Φ) (2 * Real.pi), zero_add] at hper_eq
  rw [hper_eq]
  let h : ℂ → ℂ := fun z ↦ Complex.log (1 - (r : ℂ) * z)
  have hh_dc : DiffContOnCl ℂ h (Metric.ball (0 : ℂ) 1) := clog_one_sub_mul_diffContOnCl hr0 hr1
  have h1rz_dc : DiffContOnCl ℂ (fun z : ℂ ↦ (r : ℂ) * h z / (1 - (r : ℂ) * z))
      (Metric.ball (0 : ℂ) 1) := by
    have hnum : DifferentiableOn ℂ (fun z : ℂ ↦ (r : ℂ) * h z) (Metric.closedBall 0 1) :=
      (clog_one_sub_mul_differentiableOn hr0 hr1).const_mul (r : ℂ)
    exact ((hnum.div (by fun_prop) (one_sub_mul_circle_ne_zero hr0 hr1)).mono
      Metric.closure_ball_subset_closedBall).diffContOnCl
  have hc1 : (∮ z in C((0 : ℂ), 1), (r : ℂ) * h z / (1 - (r : ℂ) * z)) = 0 :=
    h1rz_dc.circleIntegral_eq_zero zero_le_one
  have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  have hc2 : (∮ z in C((0 : ℂ), 1), (z - (r : ℂ))⁻¹ • h z) =
      (2 * Real.pi * Complex.I : ℂ) • h (r : ℂ) :=
    hh_dc.circleIntegral_sub_inv_smul hr_mem
  have hdcm_cont : Continuous (deriv (circleMap 0 1)) := by
    have hderiv : deriv (circleMap 0 1) = fun θ : ℝ ↦ Complex.I * Complex.exp (Complex.I * θ) := by
      ext θ
      rw [deriv_circleMap, circleMap]
      simp [mul_comm]
    rw [hderiv]
    fun_prop
  have hsum_ci :
      (∮ z in C((0 : ℂ), 1),
        ((r : ℂ) * h z / (1 - (r : ℂ) * z) + (z - (r : ℂ))⁻¹ • h z)) =
      (2 * Real.pi * Complex.I : ℂ) * h (r : ℂ) := by
    rw [circleIntegral.integral_add, hc1, hc2, zero_add, smul_eq_mul]
    · rw [circleIntegrable_iff]
      have hcomp : ContinuousOn (fun θ : ℝ ↦
          (r : ℂ) * h (circleMap 0 1 θ) / (1 - (r : ℂ) * circleMap 0 1 θ)) Set.univ :=
        h1rz_dc.continuousOn_ball.comp (continuous_circleMap 0 1).continuousOn
          (fun θ _ ↦ by simp [Metric.mem_closedBall, norm_circleMap_zero])
      have hcont : Continuous (fun θ : ℝ ↦
          deriv (circleMap 0 1) θ •
            ((r : ℂ) * h (circleMap 0 1 θ) / (1 - (r : ℂ) * circleMap 0 1 θ))) := by
        rw [← continuousOn_univ]
        exact hdcm_cont.continuousOn.smul hcomp
      exact hcont.intervalIntegrable _ _
    · rw [circleIntegrable_iff]
      have hne : ∀ θ : ℝ, circleMap 0 1 θ - (r : ℂ) ≠ 0 := by
        intro θ h0
        have hnorm := congr_arg norm (sub_eq_zero.mp h0)
        simp [norm_circleMap_zero, abs_of_nonneg hr0] at hnorm
        linarith
      have hh_circ : Continuous (fun θ : ℝ ↦ h (circleMap 0 1 θ)) := by
        rw [← continuousOn_univ]
        exact hh_dc.continuousOn_ball.comp (continuous_circleMap 0 1).continuousOn
          (fun θ _ ↦ by simp [Metric.mem_closedBall, norm_circleMap_zero])
      have hcont : Continuous (fun θ : ℝ ↦
          deriv (circleMap 0 1) θ •
            ((circleMap 0 1 θ - (r : ℂ))⁻¹ • h (circleMap 0 1 θ))) :=
        hdcm_cont.smul
          (((continuous_circleMap 0 1).sub continuous_const).inv₀ hne |>.smul hh_circ)
      exact hcont.intervalIntegrable _ _
  have hpt : ∀ θ : ℝ,
      deriv (circleMap 0 1) θ •
        ((r : ℂ) * h (circleMap 0 1 θ) / (1 - (r : ℂ) * circleMap 0 1 θ) +
          (circleMap 0 1 θ - (r : ℂ))⁻¹ • h (circleMap 0 1 θ)) =
      Complex.I * (((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) *
        h (Complex.exp (Complex.I * θ)) := by
    intro θ
    have hcm : circleMap 0 1 θ = Complex.exp (Complex.I * θ) := by
      simp [circleMap, mul_comm (θ : ℂ) Complex.I]
    have hdcm : deriv (circleMap 0 1) θ = Complex.I * Complex.exp (Complex.I * θ) := by
      rw [deriv_circleMap, hcm, mul_comm]
    have h1rz : 1 - (r : ℂ) * Complex.exp (Complex.I * θ) ≠ 0 :=
      one_sub_mul_circle_ne_zero hr0 hr1 (Complex.exp (Complex.I * θ))
        (by simp [Metric.mem_closedBall, Complex.norm_exp_I_mul_ofReal])
    have h1rz' : 1 - Complex.exp (Complex.I * θ) * (r : ℂ) ≠ 0 := by
      simpa [mul_comm] using h1rz
    have hzr : Complex.exp (Complex.I * θ) - (r : ℂ) ≠ 0 := by
      intro h0
      have hnorm := congr_arg norm (sub_eq_zero.mp h0)
      simp [Complex.norm_exp_I_mul_ofReal, abs_of_nonneg hr0] at hnorm
      linarith
    have hexp_inv : Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) = 1 := by
      rw [← Complex.exp_add, show Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 by ring,
        Complex.exp_zero]
    have hexp_inv' : Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * θ)) = 1 := by
      simpa only [neg_mul] using hexp_inv
    have hfac : ((1 + r ^ 2 - 2 * r * Real.cos θ : ℝ) : ℂ) =
        (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) *
          (Complex.exp (Complex.I * θ) - (r : ℂ)) * Complex.exp (-Complex.I * θ) := by
      rw [circleDenom_complex_factor r θ]
      calc
        (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) *
            (1 - (r : ℂ) * Complex.exp (-Complex.I * θ))
          = (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) *
              (Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) -
                (r : ℂ) * Complex.exp (-Complex.I * θ)) := by rw [hexp_inv]
        _ = (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) *
              (Complex.exp (Complex.I * θ) - (r : ℂ)) * Complex.exp (-Complex.I * θ) := by ring
    have hexp_ne : Complex.exp (-Complex.I * θ) ≠ 0 := Complex.exp_ne_zero _
    rw [hdcm, hcm, smul_eq_mul, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_pow, hfac]
    field_simp
    calc
      Complex.exp (Complex.I * θ) * h (Complex.exp (Complex.I * θ)) *
          ((r : ℂ) * (Complex.exp (Complex.I * θ) - (r : ℂ)) +
            (1 - Complex.exp (Complex.I * θ) * (r : ℂ))) *
          Complex.exp (-(Complex.I * θ))
        = h (Complex.exp (Complex.I * θ)) * (1 - (r : ℂ) ^ 2) *
            (Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * θ))) := by ring
      _ = h (Complex.exp (Complex.I * θ)) * (1 - (r : ℂ) ^ 2) := by
          rw [hexp_inv', mul_one]
  change ∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 1) θ •
    ((r : ℂ) * h (circleMap 0 1 θ) / (1 - (r : ℂ) * circleMap 0 1 θ) +
      (circleMap 0 1 θ - (r : ℂ))⁻¹ • h (circleMap 0 1 θ)) = _ at hsum_ci
  simp_rw [hpt] at hsum_ci
  have hre_eq : (∫ θ in (0 : ℝ)..2 * Real.pi,
      (((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) *
        h (Complex.exp (Complex.I * θ))).re =
      2 * Real.pi * (h (r : ℂ)).re := by
    have hmul : Complex.I * ∫ θ in (0 : ℝ)..2 * Real.pi,
        (((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) *
          h (Complex.exp (Complex.I * θ)) =
        (2 * Real.pi * Complex.I : ℂ) * h (r : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      simpa only [mul_assoc] using hsum_ci
    have hdiv : ∫ θ in (0 : ℝ)..2 * Real.pi,
        (((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) *
          h (Complex.exp (Complex.I * θ)) =
        (2 * Real.pi : ℂ) * h (r : ℂ) := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      calc
        Complex.I * ∫ θ in (0 : ℝ)..2 * Real.pi,
            (((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) *
              h (Complex.exp (Complex.I * θ))
          = (2 * Real.pi * Complex.I : ℂ) * h (r : ℂ) := hmul
        _ = Complex.I * ((2 * Real.pi : ℂ) * h (r : ℂ)) := by ring
    rw [hdiv]
    simp
  have hlog_re : ∀ θ : ℝ,
      2 * (h (Complex.exp (Complex.I * θ))).re =
        Real.log (1 + r ^ 2 - 2 * r * Real.cos θ) := by
    intro θ
    simp only [h, Complex.log_re]
    have hnorm_sq : ‖1 - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2 =
        1 + r ^ 2 - 2 * r * Real.cos θ := by
      rw [Complex.sq_norm, Complex.normSq_apply, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.cos_ofReal_re,
        Complex.sin_ofReal_re, Complex.I_re, mul_zero, add_zero, Complex.sub_im, Complex.one_im,
        Complex.mul_im, Complex.add_im, Complex.cos_ofReal_im, Complex.sin_ofReal_im,
        Complex.I_im, mul_one, zero_add]
      calc
        (1 - r * Real.cos θ) * (1 - r * Real.cos θ) +
            (0 - r * Real.sin θ) * (0 - r * Real.sin θ)
          = 1 - 2 * r * Real.cos θ + r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = 1 + r ^ 2 - 2 * r * Real.cos θ := by rw [Real.sin_sq_add_cos_sq]; ring
    rw [← hnorm_sq, Real.log_pow]
    norm_num
  have hhr_re : (h (r : ℂ)).re = Real.log (1 - r ^ 2) := by
    simp only [h, Complex.log_re]
    have hpos : 0 < 1 - r ^ 2 := sub_pos.mpr (by nlinarith)
    have heq : 1 - (r : ℂ) * (r : ℂ) = ((1 - r ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have hh_circ : Continuous (fun θ : ℝ ↦ h (Complex.exp (Complex.I * θ))) := by
    rw [← continuousOn_univ]
    exact hh_dc.continuousOn_ball.comp
      (by fun_prop : Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * θ))).continuousOn
      (fun θ _ ↦ by simp [Metric.mem_closedBall, Complex.norm_exp_I_mul_ofReal])
  have hint_real : ∫ θ in (0 : ℝ)..2 * Real.pi,
      ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ)) *
        (h (Complex.exp (Complex.I * θ))).re =
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        (((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) *
          h (Complex.exp (Complex.I * θ))).re := by
    have hcont : Continuous (fun θ : ℝ ↦
        (((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) *
          h (Complex.exp (Complex.I * θ))) :=
      (Complex.continuous_ofReal.comp (continuous_const.div
        (continuous_const.sub (continuous_const.mul Real.continuous_cos))
        (circleDenom_ne_zero hr0 hr1))).mul hh_circ
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    simpa only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using hcomm
  have hint_log : ∫ θ in (0 : ℝ)..2 * Real.pi,
      ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ)) *
        Real.log (1 + r ^ 2 - 2 * r * Real.cos θ) =
      4 * Real.pi * Real.log (1 - r ^ 2) := by
    calc
      ∫ θ in (0 : ℝ)..2 * Real.pi,
          ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ)) *
            Real.log (1 + r ^ 2 - 2 * r * Real.cos θ)
        = ∫ θ in (0 : ℝ)..2 * Real.pi,
            2 * (((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ)) *
              (h (Complex.exp (Complex.I * θ))).re) := by
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          rw [← hlog_re θ]; ring
      _ = 2 * ∫ θ in (0 : ℝ)..2 * Real.pi,
            ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ)) *
              (h (Complex.exp (Complex.I * θ))).re := by
          rw [intervalIntegral.integral_const_mul]
      _ = 2 * (2 * Real.pi * Real.log (1 - r ^ 2)) := by
          rw [hint_real, hre_eq, hhr_re]
      _ = 4 * Real.pi * Real.log (1 - r ^ 2) := by ring
  have hint_norm : ∫ θ in (0 : ℝ)..2 * Real.pi,
      (2 * Real.pi)⁻¹ * ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ)) = 1 := by
    have h1 : ∫ θ in (0 : ℝ)..2 * Real.pi,
        ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ)) = 2 * Real.pi := by
      have hre1 : (∫ θ in (0 : ℝ)..2 * Real.pi,
          (((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ)).re = 2 * Real.pi := by
        have hpt1 : ∀ θ : ℝ,
            deriv (circleMap 0 1) θ •
              ((r : ℂ) / (1 - (r : ℂ) * circleMap 0 1 θ) +
                (circleMap 0 1 θ - (r : ℂ))⁻¹) =
            Complex.I * (((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) := by
          intro θ
          have hcm : circleMap 0 1 θ = Complex.exp (Complex.I * θ) := by
            simp [circleMap, mul_comm (θ : ℂ) Complex.I]
          have hdcm : deriv (circleMap 0 1) θ = Complex.I * Complex.exp (Complex.I * θ) := by
            rw [deriv_circleMap, hcm, mul_comm]
          have h1rz : 1 - (r : ℂ) * Complex.exp (Complex.I * θ) ≠ 0 :=
            one_sub_mul_circle_ne_zero hr0 hr1 (Complex.exp (Complex.I * θ))
              (by simp [Metric.mem_closedBall, Complex.norm_exp_I_mul_ofReal])
          have h1rz' : 1 - Complex.exp (Complex.I * θ) * (r : ℂ) ≠ 0 := by
            simpa [mul_comm] using h1rz
          have hzr : Complex.exp (Complex.I * θ) - (r : ℂ) ≠ 0 := by
            intro h0
            have hnorm := congr_arg norm (sub_eq_zero.mp h0)
            simp [Complex.norm_exp_I_mul_ofReal, abs_of_nonneg hr0] at hnorm
            linarith
          have hexp_inv : Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) = 1 := by
            rw [← Complex.exp_add, show Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 by ring,
              Complex.exp_zero]
          have hexp_inv' : Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * θ)) = 1 := by
            simpa only [neg_mul] using hexp_inv
          have hfac : ((1 + r ^ 2 - 2 * r * Real.cos θ : ℝ) : ℂ) =
              (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) *
                (Complex.exp (Complex.I * θ) - (r : ℂ)) * Complex.exp (-Complex.I * θ) := by
            rw [circleDenom_complex_factor r θ]
            calc
              (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) *
                  (1 - (r : ℂ) * Complex.exp (-Complex.I * θ))
                = (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) *
                    (Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) -
                      (r : ℂ) * Complex.exp (-Complex.I * θ)) := by rw [hexp_inv]
              _ = (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) *
                    (Complex.exp (Complex.I * θ) - (r : ℂ)) * Complex.exp (-Complex.I * θ) := by
                  ring
          have hexp_ne : Complex.exp (-Complex.I * θ) ≠ 0 := Complex.exp_ne_zero _
          rw [hdcm, hcm, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_sub,
            Complex.ofReal_one, Complex.ofReal_pow, hfac]
          field_simp
          calc
            Complex.exp (Complex.I * θ) *
                ((r : ℂ) * (Complex.exp (Complex.I * θ) - (r : ℂ)) +
                  (1 - Complex.exp (Complex.I * θ) * (r : ℂ))) *
                Complex.exp (-(Complex.I * θ))
              = (1 - (r : ℂ) ^ 2) *
                  (Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * θ))) := by ring
            _ = 1 - (r : ℂ) ^ 2 := by rw [hexp_inv', mul_one]
        have hd1 : DiffContOnCl ℂ (fun z : ℂ ↦ (r : ℂ) / (1 - (r : ℂ) * z))
            (Metric.ball (0 : ℂ) 1) :=
          (((differentiableOn_const _).div (by fun_prop)
            (one_sub_mul_circle_ne_zero hr0 hr1)).mono
            Metric.closure_ball_subset_closedBall).diffContOnCl
        have hci0 : (∮ z in C((0 : ℂ), 1), (r : ℂ) / (1 - (r : ℂ) * z)) = 0 :=
          hd1.circleIntegral_eq_zero zero_le_one
        have hci1 : (∮ z in C((0 : ℂ), 1), (z - (r : ℂ))⁻¹ • (1 : ℂ)) =
            (2 * Real.pi * Complex.I : ℂ) • (1 : ℂ) :=
          (differentiableOn_const (1 : ℂ)).diffContOnCl.circleIntegral_sub_inv_smul hr_mem
        have hci_sum : (∮ z in C((0 : ℂ), 1),
            ((r : ℂ) / (1 - (r : ℂ) * z) + (z - (r : ℂ))⁻¹)) =
            (2 * Real.pi * Complex.I : ℂ) := by
          have hci1' : (∮ z in C((0 : ℂ), 1), (z - (r : ℂ))⁻¹) =
              (2 * Real.pi * Complex.I : ℂ) := by
            simpa only [smul_eq_mul, mul_one] using hci1
          rw [circleIntegral.integral_add, hci0, hci1', zero_add]
          · rw [circleIntegrable_iff]
            have hcomp : ContinuousOn (fun θ : ℝ ↦
                (r : ℂ) / (1 - (r : ℂ) * circleMap 0 1 θ)) Set.univ :=
              hd1.continuousOn_ball.comp (continuous_circleMap 0 1).continuousOn
                (fun θ _ ↦ by simp [Metric.mem_closedBall, norm_circleMap_zero])
            have hcont : Continuous (fun θ : ℝ ↦
                deriv (circleMap 0 1) θ • ((r : ℂ) / (1 - (r : ℂ) * circleMap 0 1 θ))) := by
              rw [← continuousOn_univ]
              exact hdcm_cont.continuousOn.smul hcomp
            exact hcont.intervalIntegrable _ _
          · rw [circleIntegrable_iff]
            have hne : ∀ θ : ℝ, circleMap 0 1 θ - (r : ℂ) ≠ 0 := by
              intro θ h0
              have hnorm := congr_arg norm (sub_eq_zero.mp h0)
              simp [norm_circleMap_zero, abs_of_nonneg hr0] at hnorm
              linarith
            exact (hdcm_cont.smul
              (((continuous_circleMap 0 1).sub continuous_const).inv₀ hne)).intervalIntegrable
              _ _
        change ∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 1) θ •
          ((r : ℂ) / (1 - (r : ℂ) * circleMap 0 1 θ) +
            (circleMap 0 1 θ - (r : ℂ))⁻¹) = _ at hci_sum
        simp_rw [hpt1] at hci_sum
        rw [intervalIntegral.integral_const_mul] at hci_sum
        have hdiv : ∫ θ in (0 : ℝ)..2 * Real.pi,
            (((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) =
            (2 * Real.pi : ℂ) := by
          apply mul_left_cancel₀ Complex.I_ne_zero
          calc
            Complex.I * ∫ θ in (0 : ℝ)..2 * Real.pi,
                (((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ)
              = (2 * Real.pi * Complex.I : ℂ) := hci_sum
            _ = Complex.I * (2 * Real.pi : ℂ) := by ring
        rw [hdiv]
        simp
      have hcont_re : Continuous (fun θ : ℝ ↦
          (1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ)) :=
        continuous_const.div (continuous_const.sub (continuous_const.mul Real.continuous_cos))
          (circleDenom_ne_zero hr0 hr1)
      have hcomm := Complex.reCLM.intervalIntegral_comp_comm
        ((Complex.continuous_ofReal.comp hcont_re).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      simpa only [Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re] using
        hcomm.trans hre1
    rw [intervalIntegral.integral_const_mul, h1, inv_mul_cancel₀ (by positivity)]
  have hsplit : g = fun θ ↦
      Real.log (1 - r ^ 2) *
          ((2 * Real.pi)⁻¹ * ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ))) -
        (2 * Real.pi)⁻¹ * (((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ)) *
          Real.log (1 + r ^ 2 - 2 * r * Real.cos θ)) := by
    ext θ
    dsimp only [g]
    ring
  have hc1_cont : Continuous (fun θ : ℝ ↦
      (2 * Real.pi)⁻¹ * ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ))) :=
    continuous_const.mul (continuous_const.div
      (continuous_const.sub (continuous_const.mul Real.continuous_cos))
      (circleDenom_ne_zero hr0 hr1))
  have hc2_cont : Continuous (fun θ : ℝ ↦
      ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ)) *
        Real.log (1 + r ^ 2 - 2 * r * Real.cos θ)) :=
    (continuous_const.div (continuous_const.sub (continuous_const.mul Real.continuous_cos))
      (circleDenom_ne_zero hr0 hr1)).mul
      ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).log
        (circleDenom_ne_zero hr0 hr1))
  rw [hsplit, intervalIntegral.integral_sub
      ((hc1_cont.const_mul _).intervalIntegrable _ _)
      ((hc2_cont.const_mul _).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul (Real.log (1 - r ^ 2)), hint_norm,
    intervalIntegral.integral_const_mul (2 * Real.pi)⁻¹, hint_log]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- At `r = 1 / 2` and `Φ = 0` (`0 ≤ r < 1`), the expected Busemann distance under the wrapped
Cauchy density (`-Real.log (3 / 4) > 0`) disagrees in sign with `poincareCanonicalEnergy 2 (r ^ 2)`
(`Real.log (3 / 4) < 0`), refuting the sign in eq. `\label{energy_level_log_partition1}` and
its specialization at `d = 2` (lines 394 and 407 of `arXiv:2609.20410v1`). -/
theorem erratum1_circle_energy_sign_counterexample :
    let r : ℝ := 1 / 2
    0 ≤ r ∧ r < 1 ∧
      (∫ t in (0 : ℝ)..2 * Real.pi,
        ((2 * Real.pi)⁻¹ * ((1 - r ^ 2) / (1 - 2 * r * Real.cos (t - 0) + r ^ 2))) *
          Real.log ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos (t - 0)))) ≠
        poincareCanonicalEnergy 2 (r ^ 2) := by
  intro r
  refine ⟨by norm_num [r], by norm_num [r], ?_⟩
  rw [integral_circle_wrappedCauchy_busemann (by norm_num [r]) (by norm_num [r]) 0,
    poincareCanonicalEnergy_two]
  have hlog : Real.log (1 - r ^ 2) < 0 := Real.log_neg (by norm_num [r]) (by norm_num [r])
  linarith

/-- Sharp repair of the canonical energy level for `d = 2` (wrapped Cauchy on the circle,
Section 2.2.2, lines 380, 394, 407 of `arXiv:2609.20410v1`): for every `0 ≤ r < 1` and `Φ : ℝ`,
the expected Busemann distance equals `-poincareCanonicalEnergy 2 (r ^ 2) = -Real.log (1 - r ^ 2)`.
-/
theorem erratum1_circle_energy_repaired {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (Φ : ℝ) :
    ∫ t in (0 : ℝ)..2 * Real.pi,
      ((2 * Real.pi)⁻¹ * ((1 - r ^ 2) / (1 - 2 * r * Real.cos (t - Φ) + r ^ 2))) *
        Real.log ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos (t - Φ))) =
      -poincareCanonicalEnergy 2 (r ^ 2) := by
  rw [integral_circle_wrappedCauchy_busemann hr0 hr1 Φ, poincareCanonicalEnergy_two]

/-- Derivative of the log-partition function `lam ↦ Real.log (poincareNormConst 2 lam (r ^ 2))`
at `lam = 1` for `r ^ 2 < 1`: because the Boltzmann weight is `exp (+lam * beta)`, the mean
Busemann energy is `+∂_lam log Z = -poincareCanonicalEnergy 2 (r ^ 2) = -Real.log (1 - r ^ 2)`,
explaining the sign discrepancy in eqs. `\label{energy_level_log_partition}` and
`\label{energy_level_log_partition1}` (lines 380, 394, 407 of `arXiv:2609.20410v1`). -/
theorem erratum1_poincare_disc_log_partition_deriv {r : ℝ} (hr : r ^ 2 < 1) :
    HasDerivAt (fun lam : ℝ ↦ Real.log (poincareNormConst 2 lam (r ^ 2)))
      (-poincareCanonicalEnergy 2 (r ^ 2)) ((2 : ℕ) - 1) := by
  have hZ := hasDerivAt_poincareNormConst_two r hr
  have hr_abs : |r ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg r)]
    exact hr
  have hZ1 : poincareNormConst 2 ((2 : ℕ) - 1) (r ^ 2) = 1 :=
    poincareNormConst_canonical 2 (by omega) hr_abs
  convert hZ.log (by rw [hZ1]; exact one_ne_zero) using 1
  rw [hZ1, div_one]

/-- Derivative of the Bergman log-partition function
`lam ↦ Real.log (bergmanNormConst m lam (r ^ 2))` at `lam = m` for `1 ≤ m` and `r ^ 2 < 1`
(Section 2.3.3, eq. `\label{energy_level_Bergman}`, lines 556, 564, 569 of `arXiv:2609.20410v1`):
`+∂_lam log Z = -Real.log (1 - r ^ 2) ≥ 0`, opposite in sign to `Real.log (1 - r ^ 2)` in lines
564 and 569. -/
theorem erratum1_bergman_log_partition_deriv {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : r ^ 2 < 1) :
    HasDerivAt (fun lam : ℝ ↦ Real.log (bergmanNormConst m lam (r ^ 2)))
      (-Real.log (1 - r ^ 2)) (m : ℝ) :=
  hasDerivAt_log_bergmanNormConst m hm r hr

end Erratum1

/-! ### Erratum 2: Missing Exponent `d` in the Poincaré Möbius Jacobian -/

section Erratum2

/-- Counterexample in dimension `d = 2` at `x = 0`, `b = (1 / 2, 0)`, and `Q = id` (`‖b‖ < 1`,
`‖x‖ < 1`): the middle expression `(1 - ‖b‖ ^ 2) / (poincareRho x b) ^ 2 = 3 / 4` in eq.
`\label{Poincare_Jacobian}` (line 298 of `arXiv:2609.20410v1`) does not equal the Jacobian
determinant `((1 - ‖poincareMobius Q b x‖ ^ 2) / (1 - ‖x‖ ^ 2)) ^ 2 = 9 / 16`. -/
theorem erratum2_poincare_jacobian_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let b : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 0]
    let Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
    ‖b‖ < 1 ∧ ‖x‖ < 1 ∧
      (1 - ‖b‖ ^ 2) / (poincareRho x b) ^ 2 ≠
        ((1 - ‖poincareMobius Q b x‖ ^ 2) / (1 - ‖x‖ ^ 2)) ^ 2 := by
  intro x b Q
  have hb_sq : ‖b‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [b, Fin.sum_univ_two]
    norm_num
  have hb : ‖b‖ < 1 := by nlinarith [norm_nonneg b]
  have hx : ‖x‖ < 1 := by simp [x]
  have hrho : poincareRho x b = 1 := by
    rw [poincareRho_eq_inner]
    simp [x]
  have hb_mem : b ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hb
  have hx_mem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hx
  refine ⟨hb, hx, ?_⟩
  rw [poincareJacobian_eq Q hb_mem hx_mem, hb_sq, hrho]
  norm_num

/-- Sharp repair of eq. `\label{Poincare_Jacobian}` (Section 2.2.1, line 298 of
`arXiv:2609.20410v1`): raising `1 - ‖h_b(x)‖ ^ 2 = (1 - ‖b‖ ^ 2)(1 - ‖x‖ ^ 2) / ρ(x, b)` to
the `d`-th power yields numerator `(1 - ‖b‖ ^ 2) ^ d`. -/
theorem erratum2_poincare_jacobian_repaired {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {b x : EuclideanSpace ℝ (Fin d)}
    (hb : b ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ((1 - ‖poincareMobius Q b x‖ ^ 2) / (1 - ‖x‖ ^ 2)) ^ d =
      (1 - ‖b‖ ^ 2) ^ d / (poincareRho x b) ^ d :=
  poincareJacobian_eq Q hb hx

end Erratum2

/-! ### Erratum 3: Dimension `d = 4` Energy Sign and Appendix Proposition 2 for `d ≥ 3` -/

section Erratum3

/-- At `rSq = 1 / 2` (`0 ≤ rSq < 1`), `poincareCanonicalEnergy 4 (1 / 2)` does not equal the
formula `Real.log (1 - 1 / 2) + 2 * (1 / 2) + (1 / 2) ^ 2 / 2` stated on line 411 of
`arXiv:2609.20410v1` (which reverses the sign of the quadratic term `-rSq ^ 2 / 2`). -/
theorem erratum3_dim4_energy_counterexample :
    let rSq : ℝ := 1 / 2
    0 ≤ rSq ∧ rSq < 1 ∧
      poincareCanonicalEnergy 4 rSq ≠ Real.log (1 - rSq) + 2 * rSq + rSq ^ 2 / 2 := by
  intro rSq
  refine ⟨by norm_num [rSq], by norm_num [rSq], ?_⟩
  rw [poincareCanonicalEnergy_four]
  intro h
  norm_num [rSq] at h
  linarith

/-- Sharp repair of the `d = 4` canonical energy expression (Section 2.2.3, line 411 of
`arXiv:2609.20410v1`): `poincareCanonicalEnergy 4 rSq = Real.log (1 - rSq) + 2 * rSq - rSq ^ 2 / 2`.
-/
theorem erratum3_dim4_energy_repaired (rSq : ℝ) :
    poincareCanonicalEnergy 4 rSq = Real.log (1 - rSq) + 2 * rSq - rSq ^ 2 / 2 :=
  poincareCanonicalEnergy_four rSq

/-- Counterexample at `d = 3, r = 1 / 2` to Appendix Proposition 2 (eq. (892), lines 889–939 of
`arXiv:2609.20410v1`): the closed-form polynomial formula with `canonicalEnergyPoly 3` does not
equal the parameter derivative of `λ ↦ ₂F₁ λ (λ - (3 - 2) / 2) (3 / 2) ((1 / 2) ^ 2)` at
`λ = 3 - 1`. -/
theorem erratum3_appendix_prop2_counterexample :
    ¬ HasDerivAt
      (fun lam : ℝ ↦ ₂F₁ lam (lam - ((3 : ℕ) - 2) / 2) ((3 : ℕ) / 2) ((1 / 2 : ℝ) ^ 2))
      (-2 * Real.log (1 - (1 / 2 : ℝ) ^ 2) / (1 - (1 / 2 : ℝ) ^ 2) ^ (3 - 1) +
        canonicalEnergyPoly 3 ((1 / 2 : ℝ) ^ 2) / (1 - (1 / 2 : ℝ) ^ 2) ^ (3 - 1))
      ((3 : ℕ) - 1) :=
  not_hasDerivAt_twoF1_poincare_paper_three

/-- Sharp repair of Appendix Proposition 2 (eqs. `\label{derivative_a}`–`\label{derivative_b}`,
lines 889–939 of `arXiv:2609.20410v1`) for all `2 ≤ d` and `r ^ 2 < 1`: differentiating
`λ ↦ ₂F₁ λ (λ - (d - 2) / 2) (d / 2) (r ^ 2)` at `λ = d - 1` yields
`-Real.log (1 - r ^ 2) / (1 - r ^ 2) ^ (d - 1)` plus the harmonic Pochhammer series. -/
theorem erratum3_appendix_prop2_repaired (d : ℕ) (hd : 2 ≤ d) (r : ℝ) (hr : r ^ 2 < 1) :
    HasDerivAt
      (fun lam : ℝ ↦ ₂F₁ lam (lam - ((d : ℝ) - 2) / 2) ((d : ℝ) / 2) (r ^ 2))
      (-Real.log (1 - r ^ 2) / (1 - r ^ 2) ^ (d - 1) +
        ∑' n : ℕ,
          ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval ((d : ℝ) - 1) *
            ∑ k ∈ Finset.range n, ((d : ℝ) / 2 + (k : ℝ))⁻¹) * (r ^ 2) ^ n)
      ((d : ℝ) - 1) :=
  hasDerivAt_twoF1_poincare d hd r hr

/-- Closed-form specialization of Appendix Proposition 2 in dimension `d = 4` for `r ^ 2 < 1`:
the rational correction term is `(r ^ 2 / 2) / (1 - r ^ 2) ^ 3`, rather than
`canonicalEnergyPoly 4 (r ^ 2) / (1 - r ^ 2) ^ 3`. -/
theorem erratum3_appendix_prop2_dim4_repaired (r : ℝ) (hr : r ^ 2 < 1) :
    HasDerivAt
      (fun lam : ℝ ↦ ₂F₁ lam (lam - ((4 : ℕ) - 2) / 2) ((4 : ℕ) / 2) (r ^ 2))
      (-2 * Real.log (1 - r ^ 2) / (1 - r ^ 2) ^ 3 + (r ^ 2 / 2) / (1 - r ^ 2) ^ 3)
      ((4 : ℕ) - 1) :=
  hasDerivAt_twoF1_poincare_four r hr

end Erratum3

/-! ### Erratum 4: Exponents in the Bhattacharyya–Berezin Identity and Normalized Bergman Kernel -/

section Erratum4

private lemma berezinKernel_eq (m : ℕ) (z zeta : EuclideanSpace ℂ (Fin m)) :
    berezinKernel m z zeta =
      ((1 - ‖z‖ ^ 2) * (1 - ‖zeta‖ ^ 2) / Complex.normSq (1 - @inner ℂ _ _ z zeta)) ^ m :=
  rfl

/-- Counterexample in dimension `m = 1` at `z₁ = 0` and `z₂ = 1 / 2` (`‖z₁‖ < 1`, `‖z₂‖ < 1`):
the Bhattacharyya overlap exponent `m / 2 = 1 / 2` in eq. `\label{Bhatt_coef_Poisson_Szego}`
(line 660 of `arXiv:2609.20410v1`) gives `Real.sqrt (3 / 4)`, which does not equal the Berezin
kernel `berezinKernel 1 z₁ z₂ = 3 / 4`. -/
theorem erratum4_bhattacharyya_berezin_counterexample :
    let z₁ : EuclideanSpace ℂ (Fin 1) := 0
    let z₂ : EuclideanSpace ℂ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℂ).symm ![(1 / 2 : ℂ)]
    ‖z₁‖ < 1 ∧ ‖z₂‖ < 1 ∧
      ((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) / Complex.normSq (1 - @inner ℂ _ _ z₁ z₂)) ^
          ((1 : ℝ) / 2) ≠
        berezinKernel 1 z₁ z₂ := by
  intro z₁ z₂
  have hz₁ : ‖z₁‖ < 1 := by simp [z₁]
  have hz₂_sq : ‖z₂‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [z₂]
    norm_num
  have hz₂ : ‖z₂‖ < 1 := by nlinarith [norm_nonneg z₂]
  refine ⟨hz₁, hz₂, ?_⟩
  rw [berezinKernel_eq, hz₂_sq]
  simp only [z₁, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    one_mul, inner_zero_left, Complex.normSq_one, div_one, pow_one]
  intro heq
  rw [← Real.sqrt_eq_rpow] at heq
  have hsq : Real.sqrt (1 - 1 / 4) ^ 2 = (1 - 1 / 4) ^ 2 := congr_arg (· ^ 2) heq
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Sharp repair of eq. `\label{Bhatt_coef_Poisson_Szego}` (Section 3.2, line 660 of
`arXiv:2609.20410v1`): for all `m : ℕ` and `z₁, z₂ ∈ Metric.ball 0 1`, the `m / 2` power equals
`Real.sqrt (berezinKernel m z₁ z₂)` rather than `berezinKernel m z₁ z₂`. -/
theorem erratum4_bhattacharyya_berezin_repaired (m : ℕ) {z₁ z₂ : EuclideanSpace ℂ (Fin m)}
    (hz₁ : ‖z₁‖ < 1) (hz₂ : ‖z₂‖ < 1) :
    ((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) / Complex.normSq (1 - @inner ℂ _ _ z₁ z₂)) ^
        ((m : ℝ) / 2) =
      Real.sqrt (berezinKernel m z₁ z₂) := by
  have h1z₁ : 0 < 1 - ‖z₁‖ ^ 2 := by nlinarith [norm_nonneg z₁]
  have h1z₂ : 0 < 1 - ‖z₂‖ ^ 2 := by nlinarith [norm_nonneg z₂]
  have hq : 0 ≤ (1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) / Complex.normSq (1 - @inner ℂ _ _ z₁ z₂) :=
    div_nonneg (mul_nonneg h1z₁.le h1z₂.le) (Complex.normSq_nonneg _)
  rw [berezinKernel_eq, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ m, ← Real.rpow_mul hq]
  congr 1
  ring

/-- Counterexample in dimension `m = 1` at `z₁ = z₂ = 1 / 2` (`‖z₁‖ < 1`, `‖z₂‖ < 1`):
`normalizedBergmanKernel 1 z₁ z₂ = 1`, whereas the formula
`(((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) : ℂ) / (1 - @inner ℂ _ _ z₁ z₂)) ^ 1` in Remark 7
(eq. `\label{normal_Bergman_kernel}`, line 670 of `arXiv:2609.20410v1`) evaluates to `3 / 4`. -/
theorem erratum4_normalized_bergman_counterexample :
    let z₁ : EuclideanSpace ℂ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℂ).symm ![(1 / 2 : ℂ)]
    let z₂ : EuclideanSpace ℂ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℂ).symm ![(1 / 2 : ℂ)]
    ‖z₁‖ < 1 ∧ ‖z₂‖ < 1 ∧
      normalizedBergmanKernel 1 z₁ z₂ ≠
        (((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) : ℂ) / (1 - @inner ℂ _ _ z₁ z₂)) ^ 1 := by
  intro z₁ z₂
  have hz₁_sq : ‖z₁‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [z₁]
    norm_num
  have hz₁_c : (‖z₁‖ : ℂ) ^ 2 = (1 / 4 : ℂ) := by
    rw [← Complex.ofReal_pow, hz₁_sq]
    norm_num
  have hz₁ : ‖z₁‖ < 1 := by nlinarith [norm_nonneg z₁]
  have hz₂ : ‖z₂‖ < 1 := hz₁
  have hinner : @inner ℂ _ _ z₁ z₁ = (1 / 4 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    exact hz₁_c
  refine ⟨hz₁, hz₂, ?_⟩
  change normalizedBergmanKernel 1 z₁ z₁ ≠
    (((1 - ‖z₁‖ ^ 2) * (1 - ‖z₁‖ ^ 2) : ℂ) / (1 - @inner ℂ _ _ z₁ z₁)) ^ 1
  rw [normalizedBergmanKernel_eq_pow 1 hz₁ hz₁, hz₁_sq, hz₁_c, hinner]
  have hsqrt : Real.sqrt ((1 - 1 / 4) * (1 - 1 / 4)) = 3 / 4 := by
    rw [show (1 - 1 / 4 : ℝ) * (1 - 1 / 4) = (3 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

/-- Sharp repair of eq. `\label{normal_Bergman_kernel}` (Section 3.2, Remark 7, line 670 of
`arXiv:2609.20410v1`): for all `m : ℕ` and `z, zeta ∈ Metric.ball 0 1`, the normalized Bergman
kernel has square-root numerator and exponent `m + 1`. -/
theorem erratum4_normalized_bergman_repaired (m : ℕ) {z zeta : EuclideanSpace ℂ (Fin m)}
    (hz : ‖z‖ < 1) (hzeta : ‖zeta‖ < 1) :
    normalizedBergmanKernel m z zeta =
      (((Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖zeta‖ ^ 2)) : ℝ) : ℂ) /
        (1 - @inner ℂ _ _ zeta z)) ^ (m + 1) :=
  normalizedBergmanKernel_eq_pow m hz hzeta

/-- Sharp Szegő-overlap repair for Section 3.2 (eqs. (655)–(660) of `arXiv:2609.20410v1`):
the squared modulus of the holomorphic Szegő overlap `szegoOverlap m z₁ z₂` equals the Berezin
kernel `berezinKernel m z₁ z₂` identically on `Metric.ball 0 1`. -/
theorem erratum4_szego_overlap_repaired (m : ℕ) {z₁ z₂ : EuclideanSpace ℂ (Fin m)}
    (hz₁ : ‖z₁‖ < 1) (hz₂ : ‖z₂‖ < 1) :
    Complex.normSq (szegoOverlap m z₁ z₂) = berezinKernel m z₁ z₂ :=
  normSq_szegoOverlap_eq_berezinKernel m hz₁.le hz₂.le

end Erratum4

/-! ### Erratum 5: Diagonal Hypergeometric Derivative Sign in Appendix Proposition 1 -/

section Erratum5

/-- Counterexample at `m = 1, r = 1 / 2` to Appendix Proposition 1 (eq. `\label{hyp_diff}`,
line 861 of `arXiv:2609.20410v1`): omitting the minus sign gives
`2 * Real.log (1 - (1 / 2) ^ 2) / (1 - (1 / 2) ^ 2) ^ 1 < 0`, contradicting the true derivative
`-2 * Real.log (1 - (1 / 2) ^ 2) / (1 - (1 / 2) ^ 2) ^ 1 > 0`. -/
theorem erratum5_appendix_prop1_counterexample :
    ¬ HasDerivAt (fun lam : ℝ ↦ ₂F₁ lam lam (1 : ℝ) ((1 / 2 : ℝ) ^ 2))
      (2 * Real.log (1 - (1 / 2 : ℝ) ^ 2) / (1 - (1 / 2 : ℝ) ^ 2) ^ 1) 1 := by
  intro hpaper
  have htrue := hasDerivAt_twoF1_diag 1 le_rfl (1 / 2 : ℝ) (by norm_num)
  simp only [Nat.cast_one] at htrue
  have heq := htrue.unique hpaper
  have hlog : Real.log (1 - (1 / 2 : ℝ) ^ 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
  norm_num at heq hlog
  linarith

/-- Sharp repair of Appendix Proposition 1 (eq. `\label{hyp_diff}`, line 861 of
`arXiv:2609.20410v1`): for every `1 ≤ m` and `r ^ 2 < 1`, differentiating
`lam ↦ ₂F₁ lam lam m (r ^ 2)` at `lam = m` yields `-2 * Real.log (1 - r ^ 2) / (1 - r ^ 2) ^ m`.
-/
theorem erratum5_appendix_prop1_repaired (m : ℕ) (hm : 1 ≤ m) (r : ℝ) (hr : r ^ 2 < 1) :
    HasDerivAt (fun lam : ℝ ↦ ₂F₁ lam lam (m : ℝ) (r ^ 2))
      (-2 * Real.log (1 - r ^ 2) / (1 - r ^ 2) ^ m) (m : ℝ) :=
  hasDerivAt_twoF1_diag m hm r hr

end Erratum5

/-! ### Erratum 6: Laplace–Beltrami Operator and Interior Berezin Sections in Section 3.3 -/

section Erratum6

/-- Counterexample at `m = 1`, `z = u = 0 ∈ Metric.ball 0 1` to the claim in Section 3.3
(lines 689–693 of `arXiv:2609.20410v1`) that interior Berezin kernel sections `B(·, u)` are
annihilated by the invariant Laplacian `△_M`: at `z = u = 0`, `△_M (B(·, 0))(0) = -4 ≠ 0`. -/
theorem erratum6_mLaplacian_berezinKernel_counterexample :
    let u : Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1 := ⟨0, by simp⟩
    mLaplacianSymbol 1 (0 : EuclideanSpace ℂ (Fin 1))
      (complexHessian (fun w ↦ berezinKernel 1 w u.1) (0 : EuclideanSpace ℂ (Fin 1))) ≠ 0 := by
  intro u
  have hz : (0 : EuclideanSpace ℂ (Fin 1)) ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1 := by
    simp
  rw [mLaplacianSymbol_berezinKernel_eq 1 hz u]
  simp [u, berezinKernel_self]

/-- Sharp repair for Section 3.3 (eq. (691), lines 689–693 of `arXiv:2609.20410v1`): under the
mixed complex Hessian `∂²f / (∂z_j ∂z̄_k)`, boundary Poisson–Szegő / Cauchy–Bergman kernels
`z ↦ p(ξ | z)` (`ξ ∈ Metric.sphere 0 1`) are `M`-harmonic (`△_M (p(ξ | ·))(z) = 0`), whereas
interior Berezin sections satisfy `△_M (B(·, u))(z) = -4 m² (1 - ‖m_u(z)‖²) B(z, u)`. -/
theorem erratum6_mLaplacian_cauchyBergman_repaired (m : ℕ)
    {z : EuclideanSpace ℂ (Fin m)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1)
    (xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1) :
    mLaplacianSymbol m z (complexHessian (fun w ↦ cauchyBergmanDensity m w xi.1) z) = 0 :=
  mLaplacianSymbol_cauchyBergman_vanishes m hz xi

end Erratum6

end Papers.arxiv_2609_20410
