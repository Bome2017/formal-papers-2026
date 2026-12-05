module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alisson M. Silva, "Finite
   Rodriguez-Villegas Approximants to the Riemann $ξ$-Function", arXiv:2609.25564 (v1),
   https://arxiv.org/abs/2609.25564. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25564.Defs
public import TauCeti.Analysis.CompletelyMonotone.Basic
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The Theta--Logistic Profile

This module formalizes the analytic theory of the theta--logistic profile $P_\xi$ and its
Stieltjes representation $G$ from Alisson M. Silva, *Finite Rodríguez-Villegas Approximants to
the Riemann $\xi$-Function* (`arXiv:2609.25564v1`), under standard Lean axioms:

1. **Logarithmic Riemann theta kernel**: positivity, evenness, super-exponential decay at every
   exponential rate, bilateral Laplace identity, and Fourier representation of $\Xi(t)$.
2. **Hyperbolic-secant kernel and convolution**: bilateral Laplace identity
   $\int_{\mathbb{R}} k(u) e^{(s - 1/2)u}\,\mathrm{d}u
   = \int_0^\infty \frac{y^{s-1}}{1 + y}\,\mathrm{d}y = \frac{\pi}{\sin(\pi s)}$
   for $0 < \mathrm{Re}\,s < 1$, Fourier transform $\widehat{k}(t)$, and bilateral Laplace
   identity for $w_\xi = \Phi * k$.
3. **Logistic coordinate and theta--logistic profile**: mutual inverse identities between
   `Real.sigmoid` and `logitCoord`, continuous extension of $P_\xi$ to $[0, 1]$, positivity,
   symmetry $P_\xi(1 - x) = P_\xi(x)$, continuum Rodríguez-Villegas Beta-type integral for
   $\xi(s)$, theta-kernel integral representation, Stieltjes representation $P_\xi(x) = G(x(1-x))$,
   `TauCeti.IsStieltjesFunction stieltjesProfile`, and `TauCeti.IsCompletelyMonotone` on
   $[0, \infty)$ with exact $n$-th derivative integrals and strict positivity.

## Main declarations

- `thetaLogKernel_pos`, `thetaLogKernel_neg`, `integrable_exp_mul_abs_thetaLogKernel`,
  `integral_thetaLogKernel_mul_cexp`, `riemannBigXi_eq_fourier_thetaLogKernel`
- `sechKernel_pos`, `sechKernel_neg`, `integral_Ioi_cpow_div_one_add`,
  `integral_sechKernel_mul_cexp_eq_integral_Ioi`, `integral_sechKernel_mul_cexp`,
  `fourier_sechKernel`, `integral_xiConvolvedWeight_mul_cexp`
- `sigmoid_eq_exp_div`, `logitCoord_sigmoid`, `sigmoid_logitCoord`, `sechKernel_logitCoord`
- `thetaLogisticProfile_eq_theta_integral`, `thetaLogisticProfile_eq_open`,
  `continuousOn_thetaLogisticProfile`, `thetaLogisticProfileContinuousMap`,
  `thetaLogisticProfile_pos`, `thetaLogisticProfile_symm`
- `riemannXi_eq_continuum_rv_integral`, `riemannXi_eq_intervalIntegral_thetaLogisticProfile`
- `thetaLogisticProfile_eq_stieltjesProfile`, `isStieltjesFunction_stieltjesProfile`,
  `contDiffOn_stieltjesProfile`, `stieltjesProfile_iteratedDerivWithin_eq`,
  `stieltjesProfile_complete_monotonicity`, `stieltjesProfile_iteratedDeriv_eq`,
  `isCompletelyMonotone_stieltjesProfile`, `thetaLogisticProfile_properties`

## Source correspondence

- `main.tex` (`arXiv:2609.25564v1`, Section 2, lines 113--215):
  - Equation `(eq:riemann-fourier)`: `riemannBigXi_eq_fourier_thetaLogKernel`
  - Equation `(eq:sech-kernel)`: `fourier_sechKernel`
  - Equation `(eq:logistic-coordinate)`: `sigmoid_eq_exp_div`, `logitCoord_sigmoid`,
    `sigmoid_logitCoord`, `sechKernel_logitCoord`
  - Equation `(eq:k-laplace)` and Eq. (196): `integral_sechKernel_mul_cexp_eq_integral_Ioi`,
    `integral_Ioi_cpow_div_one_add`, `integral_sechKernel_mul_cexp`,
    `integral_xiConvolvedWeight_mul_cexp`
  - Theorem 2.1 (`\label{thm:profile}`), `(eq:continuum-rv)`, `(eq:theta-profile)`,
    `(eq:stieltjes-profile)`, `(eq:rho-lambda)`, and `(eq:complete-monotonicity)`:
    `continuousOn_thetaLogisticProfile`, `thetaLogisticProfile_pos`,
    `thetaLogisticProfile_symm`, `riemannXi_eq_continuum_rv_integral`,
    `thetaLogisticProfile_eq_theta_integral`, `thetaLogisticProfile_eq_stieltjesProfile`,
    `isStieltjesFunction_stieltjesProfile`, `isCompletelyMonotone_stieltjesProfile`,
    `stieltjesProfile_iteratedDerivWithin_eq`, `stieltjesProfile_complete_monotonicity`,
    `thetaLogisticProfile_properties`
-/

public section

namespace Papers.arxiv_2609_25564

open Complex Real Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff Convolution NNReal Topology

/-! ### 1. Logarithmic Riemann theta kernel and Fourier representation -/

/-- The logarithmic Riemann theta kernel $\Phi(u) = e^{u/2}\Phi_{\mathrm{M}}(e^u)$ is strictly
positive everywhere on $\mathbb{R}$. -/
theorem thetaLogKernel_pos (u : ℝ) : 0 < thetaLogKernel u := by
  rw [thetaLogKernel_apply]
  exact mul_pos (Real.exp_pos _) (riemannXiKernel_pos (Real.exp_pos u))

/-- Nonnegativity of `thetaLogKernel` on $\mathbb{R}$. -/
theorem thetaLogKernel_nonneg (u : ℝ) : 0 ≤ thetaLogKernel u :=
  (thetaLogKernel_pos u).le

/-- Evenness $\Phi(-u) = \Phi(u)$ of `thetaLogKernel` on $\mathbb{R}$. -/
theorem thetaLogKernel_neg (u : ℝ) : thetaLogKernel (-u) = thetaLogKernel u := by
  rw [thetaLogKernel_apply, thetaLogKernel_apply, exp_half_mul_riemannXiKernel_exp_neg]

private lemma thetaLogKernel_abs (u : ℝ) : thetaLogKernel |u| = thetaLogKernel u := by
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_neg hu, thetaLogKernel_neg]

/-- Continuity of `thetaLogKernel` on $\mathbb{R}$. -/
theorem continuous_thetaLogKernel : Continuous thetaLogKernel := by
  rw [thetaLogKernel_def]
  exact (Real.continuous_exp.comp (continuous_id.div_const 2)).mul
    (continuousOn_riemannXiKernel.comp_continuous Real.continuous_exp fun u ↦ Real.exp_pos u)

private lemma exists_thetaLogKernel_le_exp_neg_abs (c : ℝ) :
    ∃ M > 0, ∀ u : ℝ, Real.exp (c * |u|) * thetaLogKernel u ≤ M * Real.exp (-|u|) := by
  obtain ⟨C, hC, hbd⟩ := exists_riemannXiKernel_le_exp_neg_sq zero_lt_one
  refine ⟨C * Real.exp ((c + 3 / 2) ^ 2 / 8), by positivity, fun u ↦ ?_⟩
  set v : ℝ := |u|
  have hv : 0 ≤ v := abs_nonneg u
  rw [← thetaLogKernel_abs u, thetaLogKernel_apply]
  have hphi : riemannXiKernel (Real.exp v) ≤ C * Real.exp (-Real.exp v ^ 2) :=
    hbd (Real.exp v) (Real.one_le_exp hv)
  have hsq_exp : 2 * v ^ 2 ≤ Real.exp v ^ 2 := by
    rw [← Real.exp_nat_mul]
    have h2 := Real.pow_div_factorial_le_exp (2 * v) (by positivity) 2
    simp only [Nat.factorial_two, Nat.cast_ofNat] at h2
    push_cast
    linarith
  have hquad : c * v + v / 2 - 2 * v ^ 2 ≤ (c + 3 / 2) ^ 2 / 8 - v := by
    nlinarith [sq_nonneg (2 * v - (c + 3 / 2) / 2)]
  calc Real.exp (c * v) * (Real.exp (v / 2) * riemannXiKernel (Real.exp v))
      ≤ Real.exp (c * v) * (Real.exp (v / 2) * (C * Real.exp (-Real.exp v ^ 2))) := by gcongr
    _ ≤ Real.exp (c * v) * (Real.exp (v / 2) * (C * Real.exp (-(2 * v ^ 2)))) := by gcongr
    _ = C * Real.exp (c * v + v / 2 - 2 * v ^ 2) := by
        rw [show c * v + v / 2 - 2 * v ^ 2 = c * v + (v / 2 + -(2 * v ^ 2)) by ring,
          Real.exp_add, Real.exp_add]
        ring
    _ ≤ C * Real.exp ((c + 3 / 2) ^ 2 / 8 - v) := by gcongr
    _ = C * Real.exp ((c + 3 / 2) ^ 2 / 8) * Real.exp (-v) := by
        rw [sub_eq_add_neg, Real.exp_add]
        ring

/-- Rapid super-exponential decay of `thetaLogKernel`: for every real growth rate
$c \in \mathbb{R}$, $u \mapsto e^{c|u|}\Phi(u)$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_exp_mul_abs_thetaLogKernel (c : ℝ) :
    Integrable (fun u : ℝ ↦ Real.exp (c * |u|) * thetaLogKernel u) := by
  obtain ⟨M, _, hM⟩ := exists_thetaLogKernel_le_exp_neg_abs c
  have hdom : Integrable (fun u : ℝ ↦ M * Real.exp (-1 * |u|)) :=
    (ExplicitPrimeAbundancy.integrable_exp_neg_mul_abs zero_lt_one).const_mul M
  have hcont : Continuous (fun u : ℝ ↦ Real.exp (c * |u|) * thetaLogKernel u) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul continuous_thetaLogKernel
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (thetaLogKernel_nonneg u)), neg_one_mul]
  exact hM u

/-- `thetaLogKernel` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_thetaLogKernel : Integrable thetaLogKernel := by
  simpa [-thetaLogKernel_apply] using integrable_exp_mul_abs_thetaLogKernel 0

private lemma integrable_thetaLogKernel_mul_cexp (s : ℂ) :
    Integrable (fun u : ℝ ↦ (thetaLogKernel u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))) := by
  have hcont : Continuous
      (fun u : ℝ ↦ (thetaLogKernel u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))) :=
    (Complex.continuous_ofReal.comp continuous_thetaLogKernel).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  refine (integrable_exp_mul_abs_thetaLogKernel ‖s - 1 / 2‖).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (thetaLogKernel_nonneg u),
    Complex.norm_exp, mul_comm]
  have hre : ((s - 1 / 2) * (u : ℂ)).re ≤ ‖s - 1 / 2‖ * |u| :=
    (Complex.re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) (thetaLogKernel_nonneg u)

/-- Bilateral Laplace representation of `riemannXi` in terms of `thetaLogKernel`:
$$\int_{\mathbb{R}} \Phi(u) e^{(s - 1/2)u}\,\mathrm{d}u = \xi(s).$$ -/
theorem integral_thetaLogKernel_mul_cexp (s : ℂ) :
    ∫ u : ℝ, (thetaLogKernel u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ)) = riemannXi s := by
  rw [← integral_Ioi_cpow_mul_riemannXiKernel s]
  have himage : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
    rw [image_univ, Real.range_exp]
  have hderiv : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp u) univ u :=
    fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt
  rw [← himage, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv
    Real.exp_injective.injOn, Measure.restrict_univ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [abs_of_pos (Real.exp_pos u), Complex.real_smul, thetaLogKernel_apply,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
  push_cast
  have hexp : Complex.exp (u : ℂ) * Complex.exp ((u : ℂ) * (s - 1)) =
      Complex.exp ((u : ℂ) / 2) * Complex.exp ((s - 1 / 2) * (u : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  symm
  calc Complex.exp (u : ℂ) *
          (Complex.exp ((u : ℂ) * (s - 1)) * (riemannXiKernel (Real.exp u) : ℂ))
      = (Complex.exp (u : ℂ) * Complex.exp ((u : ℂ) * (s - 1))) *
          (riemannXiKernel (Real.exp u) : ℂ) := by ring
    _ = (Complex.exp ((u : ℂ) / 2) * Complex.exp ((s - 1 / 2) * (u : ℂ))) *
          (riemannXiKernel (Real.exp u) : ℂ) := by rw [hexp]
    _ = Complex.exp ((u : ℂ) / 2) * (riemannXiKernel (Real.exp u) : ℂ) *
          Complex.exp ((s - 1 / 2) * (u : ℂ)) := by ring

/-- Fourier representation of Riemann's centered $\Xi$-function:
$$\Xi(t) = \int_{\mathbb{R}} \Phi(u) e^{i t u}\,\mathrm{d}u.$$ -/
theorem riemannBigXi_eq_fourier_thetaLogKernel (t : ℝ) :
    riemannBigXi (t : ℂ) =
      ∫ u : ℝ, (thetaLogKernel u : ℂ) * Complex.exp (I * (t : ℂ) * (u : ℂ)) := by
  rw [riemannBigXi_def, ← integral_thetaLogKernel_mul_cexp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  congr 1
  congr 1
  ring

/-! ### 2. Hyperbolic-secant kernel, Laplace transform, and convolution identity -/

/-- Strict positivity $k(u) > 0$ of `sechKernel` on $\mathbb{R}$. -/
theorem sechKernel_pos (u : ℝ) : 0 < sechKernel u := by
  rw [sechKernel_apply]
  have h := Real.cosh_pos (u / 2)
  positivity

/-- Nonnegativity of `sechKernel` on $\mathbb{R}$. -/
theorem sechKernel_nonneg (u : ℝ) : 0 ≤ sechKernel u :=
  (sechKernel_pos u).le

/-- Evenness $k(-u) = k(u)$ of `sechKernel` on $\mathbb{R}$. -/
theorem sechKernel_neg (u : ℝ) : sechKernel (-u) = sechKernel u := by
  rw [sechKernel_apply, sechKernel_apply, neg_div, Real.cosh_neg]

/-- Exponential rational form $k(u) = \frac{e^{u/2}}{1 + e^u}$ of `sechKernel`. -/
theorem sechKernel_eq_exp_div (u : ℝ) :
    sechKernel u = Real.exp (u / 2) / (1 + Real.exp u) := by
  rw [sechKernel_apply, Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero]
  have h1 : 0 < Real.exp (u / 2) := Real.exp_pos _
  have h2 : 0 < Real.exp (u / 2) + Real.exp (-(u / 2)) := by positivity
  have h3 : 0 < 1 + Real.exp u := by positivity
  have hmul : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
    rw [← Real.exp_add]
    ring_nf
  have hinv : Real.exp (-(u / 2)) * Real.exp (u / 2) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [div_eq_div_iff h2.ne' h3.ne']
  calc 1 * (1 + Real.exp u)
      = Real.exp (-(u / 2)) * Real.exp (u / 2) + Real.exp (u / 2) * Real.exp (u / 2) := by
          rw [hinv, hmul]; ring
    _ = Real.exp (u / 2) * (Real.exp (u / 2) + Real.exp (-(u / 2))) := by ring

/-- Exponential decay bound $k(u) \le e^{-|u|/2}$ on $\mathbb{R}$. -/
theorem sechKernel_le_exp_neg_abs_div_two (u : ℝ) :
    sechKernel u ≤ Real.exp (-|u| / 2) := by
  have habs : sechKernel |u| = sechKernel u := by
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_neg hu, sechKernel_neg]
  rw [← habs, sechKernel_apply, Real.cosh_eq]
  have hpos : 0 < Real.exp (|u| / 2) := Real.exp_pos _
  have hle : Real.exp (|u| / 2) ≤ 2 * ((Real.exp (|u| / 2) + Real.exp (-(|u| / 2))) / 2) := by
    have := Real.exp_pos (-(|u| / 2))
    linarith
  conv_rhs => rw [show -|u| / 2 = -(|u| / 2) by ring, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hpos hle

/-- Continuity of `sechKernel` on $\mathbb{R}$. -/
theorem continuous_sechKernel : Continuous sechKernel := by
  rw [sechKernel_def]
  exact continuous_const.div
    (continuous_const.mul (Real.continuous_cosh.comp (continuous_id.div_const 2)))
    fun u ↦ by positivity

/-- Lebesgue integrability of `sechKernel` on $\mathbb{R}$. -/
theorem integrable_sechKernel : Integrable sechKernel := by
  have hdom : Integrable (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * |u|)) :=
    ExplicitPrimeAbundancy.integrable_exp_neg_mul_abs (by positivity)
  refine hdom.mono' continuous_sechKernel.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sechKernel_nonneg u), show -(1 / 2 : ℝ) * |u| = -|u| / 2 by ring]
  exact sechKernel_le_exp_neg_abs_div_two u

/-- On the critical strip $0 < \mathrm{Re}\,s < 1$, the bilateral Laplace integrand
$u \mapsto k(u) e^{(s - 1/2)u}$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_sechKernel_mul_cexp {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Integrable (fun u : ℝ ↦ (sechKernel u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))) := by
  set δ : ℝ := min s.re (1 - s.re)
  have hδ : 0 < δ := lt_min hs0 (sub_pos.mpr hs1)
  have hdom : Integrable (fun u : ℝ ↦ Real.exp (-δ * |u|)) :=
    ExplicitPrimeAbundancy.integrable_exp_neg_mul_abs hδ
  have hcont : Continuous
      (fun u : ℝ ↦ (sechKernel u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))) :=
    (Complex.continuous_ofReal.comp continuous_sechKernel).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sechKernel_nonneg u), Complex.norm_exp]
  have hre : ((s - 1 / 2) * (u : ℂ)).re = (s.re - 1 / 2) * u := by simp
  rw [hre]
  calc sechKernel u * Real.exp ((s.re - 1 / 2) * u)
      ≤ Real.exp (-|u| / 2) * Real.exp ((s.re - 1 / 2) * u) := by
          gcongr; exact sechKernel_le_exp_neg_abs_div_two u
    _ = Real.exp (-|u| / 2 + (s.re - 1 / 2) * u) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-δ * |u|) := by
        gcongr
        rcases le_or_gt 0 u with hu | hu
        · rw [abs_of_nonneg hu]
          have hle : δ ≤ 1 - s.re := min_le_right _ _
          nlinarith
        · rw [abs_of_neg hu]
          have hle : δ ≤ s.re := min_le_left _ _
          nlinarith

private lemma sechKernel_mul_cexp_eq_jacobian_smul (s : ℂ) (u : ℝ) :
    |(Real.exp u)| •
        ((Real.exp u : ℂ) ^ (s - 1) / (1 + (Real.exp u : ℂ))) =
      (sechKernel u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ)) := by
  rw [abs_of_pos (Real.exp_pos u), Complex.real_smul, sechKernel_eq_exp_div,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
  push_cast
  have hexp : Complex.exp ((u : ℂ) / 2) * Complex.exp ((s - 1 / 2) * (u : ℂ)) =
      Complex.exp (u : ℂ) * Complex.exp ((u : ℂ) * (s - 1)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  calc Complex.exp (u : ℂ) * (Complex.exp ((u : ℂ) * (s - 1)) / (1 + Complex.exp (u : ℂ)))
      = (Complex.exp (u : ℂ) * Complex.exp ((u : ℂ) * (s - 1))) /
          (1 + Complex.exp (u : ℂ)) := by ring
    _ = (Complex.exp ((u : ℂ) / 2) * Complex.exp ((s - 1 / 2) * (u : ℂ))) /
          (1 + Complex.exp (u : ℂ)) := by rw [← hexp]
    _ = Complex.exp ((u : ℂ) / 2) / (1 + Complex.exp (u : ℂ)) *
          Complex.exp ((s - 1 / 2) * (u : ℂ)) := by ring

/-- On the critical strip $0 < \mathrm{Re}\,s < 1$, the Euler--Mellin integrand
$y \mapsto y^{s - 1} / (1 + y)$ is Lebesgue integrable on $(0, \infty)$. -/
theorem integrableOn_Ioi_cpow_div_one_add {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) / (1 + (y : ℂ))) (Ioi (0 : ℝ)) := by
  have himage : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
    rw [image_univ, Real.range_exp]
  have hderiv : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp u) univ u :=
    fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt
  rw [← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hderiv
    Real.exp_injective.injOn, integrableOn_univ]
  exact (integrable_sechKernel_mul_cexp hs0 hs1).congr
    (Filter.Eventually.of_forall fun u ↦ (sechKernel_mul_cexp_eq_jacobian_smul s u).symm)

/-- Change of variables $y = e^u$ identifying the convergent bilateral Laplace integral of
`sechKernel` with the convergent Mellin integral
$\int_0^\infty \frac{y^{s - 1}}{1 + y}\,\mathrm{d}y$ on the critical strip $0 < \mathrm{Re}\,s < 1$.
-/
theorem integral_sechKernel_mul_cexp_eq_integral_Ioi {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) / (1 + (y : ℂ))) (Ioi (0 : ℝ)) ∧
      ∫ u : ℝ, (sechKernel u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ)) =
        ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) / (1 + (y : ℂ)) := by
  refine ⟨integrableOn_Ioi_cpow_div_one_add hs0 hs1, ?_⟩
  have himage : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
    rw [image_univ, Real.range_exp]
  have hderiv : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp u) univ u :=
    fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt
  rw [← himage, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv
    Real.exp_injective.injOn, Measure.restrict_univ]
  exact integral_congr_ae
    (Filter.Eventually.of_forall fun u ↦ (sechKernel_mul_cexp_eq_jacobian_smul s u).symm)

/-! ### 3. Logistic coordinate identities and evaluation of the Mellin--Laplace integrals -/

/-- Forward logistic identity $\mathrm{sigmoid}(u) = \frac{e^u}{1 + e^u}$ on $\mathbb{R}$. -/
theorem sigmoid_eq_exp_div (u : ℝ) :
    Real.sigmoid u = Real.exp u / (1 + Real.exp u) := by
  rw [Real.sigmoid_def]
  have h1 : 0 < 1 + Real.exp (-u) := by positivity
  have h2 : 0 < 1 + Real.exp u := by positivity
  have hinv : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add]
    simp
  rw [inv_eq_one_div, div_eq_div_iff h1.ne' h2.ne']
  calc 1 * (1 + Real.exp u)
      = Real.exp u + Real.exp (-u) * Real.exp u := by rw [hinv]; ring
    _ = Real.exp u * (1 + Real.exp (-u)) := by ring

private lemma one_sub_sigmoid_eq (u : ℝ) :
    1 - Real.sigmoid u = 1 / (1 + Real.exp u) := by
  rw [sigmoid_eq_exp_div]
  have h : 0 < 1 + Real.exp u := by positivity
  field_simp [h.ne']
  ring

/-- Left inverse law $\log\bigl(\frac{\mathrm{sigmoid}(u)}{1 - \mathrm{sigmoid}(u)}\bigr) = u$. -/
theorem logitCoord_sigmoid (u : ℝ) : logitCoord (Real.sigmoid u) = u := by
  rw [logitCoord_apply, one_sub_sigmoid_eq, sigmoid_eq_exp_div]
  have h : 0 < 1 + Real.exp u := by positivity
  have hdiv : (Real.exp u / (1 + Real.exp u)) / (1 / (1 + Real.exp u)) = Real.exp u := by
    field_simp [h.ne']
  rw [hdiv, Real.log_exp]

/-- Right inverse law $\mathrm{sigmoid}(\log(x / (1 - x))) = x$ for $x \in (0, 1)$. -/
theorem sigmoid_logitCoord {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.sigmoid (logitCoord x) = x := by
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  rw [logitCoord_apply, sigmoid_eq_exp_div, Real.exp_log (div_pos hx0 hx1)]
  field_simp [hx1.ne']
  ring

/-- Identity $k(u) = \sqrt{\mathrm{sigmoid}(u)\,(1 - \mathrm{sigmoid}(u))}$ on $\mathbb{R}$. -/
theorem sechKernel_sigmoid (u : ℝ) :
    sechKernel u = Real.sqrt (Real.sigmoid u * (1 - Real.sigmoid u)) := by
  rw [sechKernel_eq_exp_div, one_sub_sigmoid_eq, sigmoid_eq_exp_div]
  have hsq : (Real.exp u / (1 + Real.exp u)) * (1 / (1 + Real.exp u)) =
      (Real.exp (u / 2) / (1 + Real.exp u)) ^ 2 := by
    have hexp : Real.exp (u / 2) ^ 2 = Real.exp u := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    calc (Real.exp u / (1 + Real.exp u)) * (1 / (1 + Real.exp u))
        = Real.exp u / (1 + Real.exp u) ^ 2 := by rw [div_mul_div_comm, mul_one, sq]
      _ = Real.exp (u / 2) ^ 2 / (1 + Real.exp u) ^ 2 := by rw [hexp]
      _ = (Real.exp (u / 2) / (1 + Real.exp u)) ^ 2 := (div_pow _ _ 2).symm
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Identity $k(\log(x / (1 - x))) = \sqrt{x(1 - x)}$ for $x \in (0, 1)$. -/
theorem sechKernel_logitCoord {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    sechKernel (logitCoord x) = Real.sqrt (x * (1 - x)) := by
  rw [sechKernel_sigmoid, sigmoid_logitCoord hx]

private lemma sigmoid_jacobian_cpow (s : ℂ) (u : ℝ) :
    ((Real.sigmoid u * (1 - Real.sigmoid u) : ℝ) : ℂ) *
        ((Real.sigmoid u : ℂ) ^ (s - 1) * (1 - (Real.sigmoid u : ℂ)) ^ (-s)) =
      (sechKernel u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ)) := by
  have hx0 : 0 < Real.sigmoid u := Real.sigmoid_pos u
  have hx1 : 0 < 1 - Real.sigmoid u := sub_pos.mpr (Real.sigmoid_lt_one u)
  have hden : 0 < 1 + Real.exp u := by positivity
  have hlog1 : Real.log (Real.sigmoid u) = u - Real.log (1 + Real.exp u) := by
    rw [sigmoid_eq_exp_div, Real.log_div (Real.exp_pos u).ne' hden.ne', Real.log_exp]
  have hlog2 : Real.log (1 - Real.sigmoid u) = -Real.log (1 + Real.exp u) := by
    rw [one_sub_sigmoid_eq, Real.log_div one_ne_zero hden.ne', Real.log_one, zero_sub]
  have hc1 : (Real.sigmoid u : ℂ) * (Real.sigmoid u : ℂ) ^ (s - 1) =
      Complex.exp (s * (Real.log (Real.sigmoid u) : ℂ)) := by
    have he0 : (Real.sigmoid u : ℂ) = Complex.exp (Real.log (Real.sigmoid u)) := by
      rw [← Complex.ofReal_exp, Real.exp_log hx0]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
      ← Complex.ofReal_log hx0.le]
    conv_lhs => arg 1; rw [he0]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hc2 : ((1 - Real.sigmoid u : ℝ) : ℂ) * (1 - (Real.sigmoid u : ℂ)) ^ (-s) =
      Complex.exp ((1 - s) * (Real.log (1 - Real.sigmoid u) : ℂ)) := by
    have hsub : (1 - (Real.sigmoid u : ℂ)) = ((1 - Real.sigmoid u : ℝ) : ℂ) := by push_cast; rfl
    have he1 : ((1 - Real.sigmoid u : ℝ) : ℂ) =
        Complex.exp (Real.log (1 - Real.sigmoid u)) := by
      rw [← Complex.ofReal_exp, Real.exp_log hx1]
    rw [hsub, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx1.ne'),
      ← Complex.ofReal_log hx1.le]
    conv_lhs => arg 1; rw [he1]
    rw [← Complex.exp_add]
    congr 1
    ring
  calc ((Real.sigmoid u * (1 - Real.sigmoid u) : ℝ) : ℂ) *
          ((Real.sigmoid u : ℂ) ^ (s - 1) * (1 - (Real.sigmoid u : ℂ)) ^ (-s))
      = ((Real.sigmoid u : ℂ) * (Real.sigmoid u : ℂ) ^ (s - 1)) *
          (((1 - Real.sigmoid u : ℝ) : ℂ) * (1 - (Real.sigmoid u : ℂ)) ^ (-s)) := by
        push_cast; ring
    _ = Complex.exp (s * (Real.log (Real.sigmoid u) : ℂ) +
          (1 - s) * (Real.log (1 - Real.sigmoid u) : ℂ)) := by
        rw [hc1, hc2, Complex.exp_add]
    _ = Complex.exp (s * (u : ℂ) - (Real.log (1 + Real.exp u) : ℂ)) := by
        congr 1
        rw [hlog1, hlog2]
        push_cast
        ring
    _ = Complex.exp (s * (u : ℂ)) / ((1 + Real.exp u : ℝ) : ℂ) := by
        rw [Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hden]
    _ = (sechKernel u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ)) := by
        rw [sechKernel_eq_exp_div]
        push_cast
        rw [div_mul_eq_mul_div, ← Complex.exp_add]
        congr 2
        ring

/-- Bilateral Laplace identity $\int_{\mathbb{R}} k(u) e^{(s - 1/2)u}\,\mathrm{d}u =
\frac{\pi}{\sin(\pi s)}$ on the critical strip $0 < \mathrm{Re}\,s < 1$. -/
theorem integral_sechKernel_mul_cexp {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ∫ u : ℝ, (sechKernel u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ)) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) := by
  have hbeta : Complex.betaIntegral s (1 - s) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) := by
    have hv : 0 < (1 - s).re := by simp [hs1]
    rw [Complex.betaIntegral_eq_Gamma_mul_div s (1 - s) hs0 hv, add_sub_cancel,
      Complex.Gamma_one, div_one, Complex.Gamma_mul_Gamma_one_sub]
  rw [← hbeta, Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have himage : Real.sigmoid '' (univ : Set ℝ) = Ioo (0 : ℝ) 1 := by
    rw [image_univ, Real.range_sigmoid]
  have hderiv : ∀ u ∈ (univ : Set ℝ),
      HasDerivWithinAt Real.sigmoid (Real.sigmoid u * (1 - Real.sigmoid u)) univ u :=
    fun u _ ↦ (Real.hasDerivAt_sigmoid u).hasDerivWithinAt
  rw [← himage, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv
    Real.sigmoid_injective.injOn, Measure.restrict_univ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hpos : 0 < Real.sigmoid u * (1 - Real.sigmoid u) :=
    mul_pos (Real.sigmoid_pos u) (sub_pos.mpr (Real.sigmoid_lt_one u))
  rw [abs_of_pos hpos, Complex.real_smul, show (1 - s) - 1 = -s by ring,
    sigmoid_jacobian_cpow s u]

/-- Euler--Mellin integral $\int_0^\infty \frac{y^{s-1}}{1 + y}\,\mathrm{d}y =
\frac{\pi}{\sin(\pi s)}$ for $0 < \mathrm{Re}\,s < 1$. -/
theorem integral_Ioi_cpow_div_one_add {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) / (1 + (y : ℂ)) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) := by
  rw [← (integral_sechKernel_mul_cexp_eq_integral_Ioi hs0 hs1).2,
    integral_sechKernel_mul_cexp hs0 hs1]

/-- Fourier transform of `sechKernel`:
$$\int_{\mathbb{R}} k(u) e^{i t u}\,\mathrm{d}u = \frac{\pi}{\cosh(\pi t)}.$$ -/
theorem fourier_sechKernel (t : ℝ) :
    ∫ u : ℝ, (sechKernel u : ℂ) * Complex.exp (I * (t : ℂ) * (u : ℂ)) =
      (sechFourierKernel t : ℂ) := by
  set s : ℂ := 1 / 2 + I * (t : ℂ)
  have hs0 : 0 < s.re := by simp [s]
  have hs1 : s.re < 1 := by simp [s]; norm_num
  have h := integral_sechKernel_mul_cexp hs0 hs1
  have hsin : Complex.sin ((Real.pi : ℂ) * s) = (Real.cosh (Real.pi * t) : ℂ) := by
    have harg : (Real.pi : ℂ) * s = ((Real.pi : ℂ) / 2) + ((Real.pi * t : ℝ) : ℂ) * I := by
      simp only [s]; push_cast; ring
    rw [harg, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, one_mul, zero_mul,
      add_zero, Complex.cos_mul_I, Complex.ofReal_cosh]
  rw [hsin] at h
  rw [sechFourierKernel_apply, Complex.ofReal_div, ← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  congr 1
  congr 1
  simp only [s]
  ring

/-- Bilateral Laplace identity for the convolved weight $w_\xi = \Phi * k$ on
$0 < \mathrm{Re}\,s < 1$:
$$\int_{\mathbb{R}} w_\xi(u) e^{(s - 1/2)u}\,\mathrm{d}u = \frac{\pi}{\sin(\pi s)}\,\xi(s).$$ -/
theorem integral_xiConvolvedWeight_mul_cexp {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ∫ u : ℝ, (xiConvolvedWeight u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ)) =
      ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s)) * riemannXi s := by
  let F : ℝ → ℂ := fun v ↦ (thetaLogKernel v : ℂ) * Complex.exp ((s - 1 / 2) * (v : ℂ))
  let G : ℝ → ℂ := fun w ↦ (sechKernel w : ℂ) * Complex.exp ((s - 1 / 2) * (w : ℂ))
  have hF : Integrable F volume := integrable_thetaLogKernel_mul_cexp s
  have hG : Integrable G volume := integrable_sechKernel_mul_cexp hs0 hs1
  have hconv_pt : ∀ u : ℝ,
      (xiConvolvedWeight u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ)) =
        (F ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] G) u := fun u ↦ by
    have hof :
        ((∫ v : ℝ, thetaLogKernel v * sechKernel (u - v) : ℝ) : ℂ) =
          ∫ v : ℝ, ((thetaLogKernel v * sechKernel (u - v) : ℝ) : ℂ) :=
      integral_ofReal.symm
    rw [xiConvolvedWeight_apply, hof, ← integral_mul_const, convolution_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only
    simp only [F, G, ContinuousLinearMap.mul_apply']
    have hexp : Complex.exp ((s - 1 / 2) * (u : ℂ)) =
        Complex.exp ((s - 1 / 2) * (v : ℂ)) * Complex.exp ((s - 1 / 2) * ((u - v : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    push_cast
    ring
  simp_rw [hconv_pt]
  rw [MeasureTheory.integral_convolution (ContinuousLinearMap.mul ℝ ℂ) hF hG,
    ContinuousLinearMap.mul_apply', integral_thetaLogKernel_mul_cexp,
    integral_sechKernel_mul_cexp hs0 hs1, mul_comm]

/-! ### 4. Theta integral, continuous extension, symmetry, and continuum RV formula -/

private noncomputable def thetaProfileIntegral (x : ℝ) : ℝ :=
  ∫ v : ℝ, thetaLogKernel v * (Real.exp (v / 2) / (x + (1 - x) * Real.exp v))

private lemma exp_neg_abs_le_denom {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (v : ℝ) :
    Real.exp (-|v|) ≤ x + (1 - x) * Real.exp v := by
  rcases le_or_gt 0 v with hv | hv
  · rw [abs_of_nonneg hv]
    have h1 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 1 ≤ Real.exp v := Real.one_le_exp hv
    have h3 : 1 - x ≤ (1 - x) * Real.exp v :=
      le_mul_of_one_le_right (sub_nonneg.mpr hx.2) h2
    linarith
  · rw [abs_of_neg hv, neg_neg]
    have h1 : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr hv.le
    have h2 : x * Real.exp v ≤ x * 1 := mul_le_mul_of_nonneg_left h1 hx.1
    linarith

private lemma denom_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (v : ℝ) :
    0 < x + (1 - x) * Real.exp v :=
  (Real.exp_pos (-|v|)).trans_le (exp_neg_abs_le_denom hx v)

private lemma thetaProfileIntegrand_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (v : ℝ) :
    thetaLogKernel v * (Real.exp (v / 2) / (x + (1 - x) * Real.exp v)) ≤
      Real.exp ((3 / 2 : ℝ) * |v|) * thetaLogKernel v := by
  have hden := exp_neg_abs_le_denom hx v
  have hpos_exp : 0 < Real.exp (-|v|) := Real.exp_pos _
  have hdiv : Real.exp (v / 2) / (x + (1 - x) * Real.exp v) ≤
      Real.exp ((3 / 2 : ℝ) * |v|) := by
    calc Real.exp (v / 2) / (x + (1 - x) * Real.exp v)
        ≤ Real.exp (v / 2) / Real.exp (-|v|) :=
          div_le_div_of_nonneg_left (Real.exp_nonneg _) hpos_exp hden
      _ = Real.exp (v / 2 - -|v|) := (Real.exp_sub _ _).symm
      _ ≤ Real.exp ((3 / 2 : ℝ) * |v|) := by
          gcongr
          have hv : v ≤ |v| := le_abs_self v
          linarith
  calc thetaLogKernel v * (Real.exp (v / 2) / (x + (1 - x) * Real.exp v))
      ≤ thetaLogKernel v * Real.exp ((3 / 2 : ℝ) * |v|) :=
        mul_le_mul_of_nonneg_left hdiv (thetaLogKernel_nonneg v)
    _ = Real.exp ((3 / 2 : ℝ) * |v|) * thetaLogKernel v := mul_comm _ _

private lemma integrable_thetaProfileIntegrand {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Integrable
      (fun v : ℝ ↦ thetaLogKernel v * (Real.exp (v / 2) / (x + (1 - x) * Real.exp v))) := by
  have hcont : Continuous
      (fun v : ℝ ↦ thetaLogKernel v * (Real.exp (v / 2) / (x + (1 - x) * Real.exp v))) :=
    continuous_thetaLogKernel.mul
      ((Real.continuous_exp.comp (continuous_id.div_const 2)).div
        (continuous_const.add (continuous_const.mul Real.continuous_exp))
        fun v ↦ (denom_pos hx v).ne')
  refine (integrable_exp_mul_abs_thetaLogKernel (3 / 2)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ ?_)
  have hpos : 0 ≤ thetaLogKernel v * (Real.exp (v / 2) / (x + (1 - x) * Real.exp v)) :=
    mul_nonneg (thetaLogKernel_nonneg v) (div_nonneg (Real.exp_nonneg _) (denom_pos hx v).le)
  rw [Real.norm_of_nonneg hpos]
  exact thetaProfileIntegrand_le hx v

private lemma continuousOn_thetaProfileIntegral :
    ContinuousOn thetaProfileIntegral (Icc (0 : ℝ) 1) := by
  refine MeasureTheory.continuousOn_of_dominated
    (bound := fun v ↦ Real.exp ((3 / 2 : ℝ) * |v|) * thetaLogKernel v) ?_ ?_
    (integrable_exp_mul_abs_thetaLogKernel (3 / 2)) ?_
  · intro x hx
    exact (integrable_thetaProfileIntegrand hx).aestronglyMeasurable
  · intro x hx
    refine Filter.Eventually.of_forall fun v ↦ ?_
    have hpos : 0 ≤ thetaLogKernel v * (Real.exp (v / 2) / (x + (1 - x) * Real.exp v)) :=
      mul_nonneg (thetaLogKernel_nonneg v) (div_nonneg (Real.exp_nonneg _) (denom_pos hx v).le)
    rw [Real.norm_of_nonneg hpos]
    exact thetaProfileIntegrand_le hx v
  · refine Filter.Eventually.of_forall fun v ↦ ?_
    exact continuousOn_const.mul
      (continuousOn_const.div
        (continuousOn_id.add ((continuousOn_const.sub continuousOn_id).mul continuousOn_const))
        fun x hx ↦ (denom_pos hx v).ne')

/-- Theta-kernel integral formula for `thetaLogisticProfileOpen` on $(0, 1)$. -/
theorem thetaLogisticProfileOpen_eq_theta_integral {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    thetaLogisticProfileOpen x =
      ∫ v : ℝ, thetaLogKernel v * (Real.exp (v / 2) / (x + (1 - x) * Real.exp v)) := by
  rw [thetaLogisticProfileOpen_apply, ← sechKernel_logitCoord hx, xiConvolvedWeight_apply,
    ← integral_div]
  set u : ℝ := logitCoord x
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hexp_u : Real.exp u = x / (1 - x) := by
    dsimp only [u]
    rw [logitCoord_apply, Real.exp_log (div_pos hx0 hx1)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [mul_div_assoc]
  congr 1
  rw [sechKernel_eq_exp_div (u - v), sechKernel_eq_exp_div u]
  have hsub : Real.exp ((u - v) / 2) = Real.exp (u / 2) / Real.exp (v / 2) := by
    rw [sub_div, Real.exp_sub]
  have hsub2 : Real.exp (u - v) = Real.exp u / Real.exp v := Real.exp_sub u v
  have hv_sq : Real.exp v = Real.exp (v / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hden4 : x + (1 - x) * Real.exp (v / 2) ^ 2 ≠ 0 := by
    rw [← hv_sq]
    exact (denom_pos (Ioo_subset_Icc_self hx) v).ne'
  rw [hsub, hsub2, hexp_u, hv_sq]
  have hden1 : Real.exp (v / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hden2 : Real.exp (v / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden1
  have hden3 : Real.exp (u / 2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hx1.ne', hden1, hden2, hden3, hden4]
  ring

/-- Theta-kernel integral representation of `thetaLogisticProfile` throughout $[0, 1]$:
$$P_\xi(x) = \int_{\mathbb{R}} \Phi(v) \frac{e^{v/2}}{x + (1 - x) e^v}\,\mathrm{d}v.$$ -/
theorem thetaLogisticProfile_eq_theta_integral {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    thetaLogisticProfile x =
      ∫ v : ℝ, thetaLogKernel v * (Real.exp (v / 2) / (x + (1 - x) * Real.exp v)) := by
  rw [thetaLogisticProfile_apply]
  have hclos : x ∈ closure (Ioo (0 : ℝ) 1) := by
    rwa [closure_Ioo (zero_ne_one' ℝ)]
  have hne : (𝓝[Ioo (0 : ℝ) 1] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hclos
  have htend_J : Tendsto thetaProfileIntegral (𝓝[Ioo (0 : ℝ) 1] x) (𝓝 (thetaProfileIntegral x)) :=
    (continuousOn_thetaProfileIntegral x hx).mono Ioo_subset_Icc_self
  have heq : thetaLogisticProfileOpen =ᶠ[𝓝[Ioo (0 : ℝ) 1] x] thetaProfileIntegral := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact thetaLogisticProfileOpen_eq_theta_integral hy
  exact (htend_J.congr' heq.symm).limUnder_eq

/-- On the open interval $(0, 1)$, `thetaLogisticProfile` agrees with `thetaLogisticProfileOpen`. -/
theorem thetaLogisticProfile_eq_open {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    thetaLogisticProfile x = thetaLogisticProfileOpen x := by
  rw [thetaLogisticProfile_eq_theta_integral (Ioo_subset_Icc_self hx),
    thetaLogisticProfileOpen_eq_theta_integral hx]

/-- Continuity of `thetaLogisticProfile` on the closed interval $[0, 1]$. -/
theorem continuousOn_thetaLogisticProfile :
    ContinuousOn thetaLogisticProfile (Icc (0 : ℝ) 1) :=
  continuousOn_thetaProfileIntegral.congr fun _ hx ↦ thetaLogisticProfile_eq_theta_integral hx

/-- Bundled continuous map $P_\xi \in C([0, 1], \mathbb{R})$ on `unitInterval`. -/
noncomputable def thetaLogisticProfileContinuousMap : C(unitInterval, ℝ) :=
  ⟨fun x : unitInterval ↦ thetaLogisticProfile (x : ℝ),
    continuousOn_iff_continuous_domRestrict.mp continuousOn_thetaLogisticProfile⟩

theorem thetaLogisticProfileContinuousMap_def :
    thetaLogisticProfileContinuousMap =
      ⟨fun x : unitInterval ↦ thetaLogisticProfile (x : ℝ),
        continuousOn_iff_continuous_domRestrict.mp continuousOn_thetaLogisticProfile⟩ := by
  rfl

@[simp, grind =]
theorem thetaLogisticProfileContinuousMap_apply (x : unitInterval) :
    thetaLogisticProfileContinuousMap x = thetaLogisticProfile (x : ℝ) := by
  rfl

private lemma sin_pi_mul_ne_zero {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := by
  intro hzero
  have hrefl := Complex.Gamma_mul_Gamma_one_sub s
  rw [hzero, div_zero] at hrefl
  have h1 : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  have h2 : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hs1])
  exact mul_ne_zero h1 h2 hrefl

/-- Continuum Rodríguez-Villegas Beta-type integral representation of `riemannXi` on
$0 < \mathrm{Re}\,s < 1$:
$$\xi(s) = \frac{\sin(\pi s)}{\pi} \int_0^1 P_\xi(x)\, x^{s - 1} (1 - x)^{-s}\,\mathrm{d}x.$$ -/
theorem riemannXi_eq_continuum_rv_integral {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    riemannXi s =
      (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
        ∫ x in Ioo (0 : ℝ) 1,
          (thetaLogisticProfile x : ℂ) * (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s) := by
  have himage : Real.sigmoid '' (univ : Set ℝ) = Ioo (0 : ℝ) 1 := by
    rw [image_univ, Real.range_sigmoid]
  have hderiv : ∀ u ∈ (univ : Set ℝ),
      HasDerivWithinAt Real.sigmoid (Real.sigmoid u * (1 - Real.sigmoid u)) univ u :=
    fun u _ ↦ (Real.hasDerivAt_sigmoid u).hasDerivWithinAt
  have hint_eq :
      (∫ x in Ioo (0 : ℝ) 1,
          (thetaLogisticProfile x : ℂ) * (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s)) =
        ∫ u : ℝ, (xiConvolvedWeight u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ)) := by
    rw [← himage, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv
      Real.sigmoid_injective.injOn, Measure.restrict_univ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have hmem : Real.sigmoid u ∈ Ioo (0 : ℝ) 1 := ⟨Real.sigmoid_pos u, Real.sigmoid_lt_one u⟩
    have hpos : 0 < Real.sigmoid u * (1 - Real.sigmoid u) :=
      mul_pos hmem.1 (sub_pos.mpr hmem.2)
    rw [abs_of_pos hpos, Complex.real_smul, thetaLogisticProfile_eq_open hmem,
      thetaLogisticProfileOpen_apply, logitCoord_sigmoid, ← sechKernel_sigmoid u]
    have hsech_ne : (sechKernel u : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sechKernel_pos u).ne'
    calc ((Real.sigmoid u * (1 - Real.sigmoid u) : ℝ) : ℂ) *
            (((xiConvolvedWeight u / sechKernel u : ℝ) : ℂ) *
              (Real.sigmoid u : ℂ) ^ (s - 1) * (1 - (Real.sigmoid u : ℂ)) ^ (-s))
        = ((xiConvolvedWeight u : ℂ) / (sechKernel u : ℂ)) *
            (((Real.sigmoid u * (1 - Real.sigmoid u) : ℝ) : ℂ) *
              ((Real.sigmoid u : ℂ) ^ (s - 1) * (1 - (Real.sigmoid u : ℂ)) ^ (-s))) := by
          push_cast; ring
      _ = ((xiConvolvedWeight u : ℂ) / (sechKernel u : ℂ)) *
            ((sechKernel u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))) := by
          rw [sigmoid_jacobian_cpow s u]
      _ = (xiConvolvedWeight u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ)) := by
          field_simp [hsech_ne]
  rw [hint_eq, integral_xiConvolvedWeight_mul_cexp hs0 hs1]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsin : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := sin_pi_mul_ne_zero hs0 hs1
  field_simp [hpi, hsin]

/-- Interval-integral form of the continuum Rodríguez-Villegas identity on
$0 < \mathrm{Re}\,s < 1$. -/
theorem riemannXi_eq_intervalIntegral_thetaLogisticProfile
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    riemannXi s =
      (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
        ∫ x in (0 : ℝ)..1,
          (thetaLogisticProfile x : ℂ) * (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s) := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact riemannXi_eq_continuum_rv_integral hs0 hs1

/-! ### 5. Stieltjes representation, positivity, symmetry, and complete monotonicity -/

private lemma integral_eq_integral_Ioi_add_neg {f : ℝ → ℝ} (hf : Integrable f) :
    ∫ v : ℝ, f v = ∫ v in Ioi (0 : ℝ), (f v + f (-v)) := by
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi (0 : ℝ)) :=
    Set.disjoint_iff.mpr fun _ ⟨hx1, hx2⟩ ↦ not_lt_of_ge hx1 hx2
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union hdisj measurableSet_Ioi hf.integrableOn hf.integrableOn,
    MeasureTheory.integral_Iic_eq_integral_Iio]
  have himage : (fun v : ℝ ↦ -v) '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
    ext v
    simp only [mem_image, mem_Ioi, mem_Iio]
    exact ⟨fun ⟨u, hu, huv⟩ ↦ by linarith, fun hv ↦ ⟨-v, neg_pos.mpr hv, neg_neg v⟩⟩
  have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ ↦ -u) (-1) (Ioi 0) v :=
    fun v _ ↦ (hasDerivAt_id v).neg.hasDerivWithinAt
  have hinj : InjOn (fun v : ℝ ↦ -v) (Ioi 0) := neg_injective.injOn
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  simp only [abs_neg, abs_one, one_smul]
  have hneg_int : IntegrableOn (fun v : ℝ ↦ f (-v)) (Ioi 0) :=
    hf.comp_neg.integrableOn
  rw [add_comm, ← integral_add hf.integrableOn hneg_int]

/-- Stieltjes representation $P_\xi(x) = G(x(1 - x))$ of `thetaLogisticProfile` on $[0, 1]$. -/
theorem thetaLogisticProfile_eq_stieltjesProfile {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    thetaLogisticProfile x = stieltjesProfile (x * (1 - x)) := by
  rw [thetaLogisticProfile_eq_theta_integral hx, stieltjesProfile_apply,
    integral_eq_integral_Ioi_add_neg (integrable_thetaProfileIntegrand hx)]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  rw [thetaLogKernel_neg, stieltjesDensity_apply, stieltjesRate_apply]
  set a : ℝ := Real.exp (v / 2)
  have ha : 0 < a := Real.exp_pos _
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hexp_v : Real.exp v = a ^ 2 := by
    dsimp only [a]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hd1 : 0 < x + (1 - x) * a ^ 2 := by
    rw [← hexp_v]
    exact denom_pos hx v
  have hd2 : 0 < x * a ^ 2 + (1 - x) := by
    have h := denom_pos ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩ v
    rw [hexp_v] at h
    linarith
  have ht2 : Real.exp (-v / 2) / (x + (1 - x) * Real.exp (-v)) =
      a / (x * a ^ 2 + (1 - x)) := by
    rw [neg_div, Real.exp_neg, Real.exp_neg, hexp_v]
    have hd_a : x + (1 - x) * (a ^ 2)⁻¹ ≠ 0 := by
      rw [← hexp_v, ← Real.exp_neg]
      exact (denom_pos hx (-v)).ne'
    field_simp [ha.ne', ha2.ne', hd_a, hd2.ne']
    ring
  have hcosh : 2 * thetaLogKernel v * Real.cosh (v / 2) =
      thetaLogKernel v * ((a ^ 2 + 1) / a) := by
    rw [Real.cosh_eq, Real.exp_neg]
    field_simp [ha.ne']
    ring
  have hsinh : 4 * Real.sinh (v / 2) ^ 2 = (a ^ 2 - 1) ^ 2 / a ^ 2 := by
    rw [Real.sinh_eq, Real.exp_neg]
    field_simp [ha.ne']
    ring
  have hp : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hd3 : 0 < a ^ 2 + x * (1 - x) * (a ^ 2 - 1) ^ 2 := by positivity
  have hd4 : 0 < 1 + x * (1 - x) * ((a ^ 2 - 1) ^ 2 / a ^ 2) := by positivity
  rw [ht2, hexp_v, hcosh, hsinh]
  have hrhs : thetaLogKernel v * ((a ^ 2 + 1) / a) /
        (1 + x * (1 - x) * ((a ^ 2 - 1) ^ 2 / a ^ 2)) =
      thetaLogKernel v * a * (a ^ 2 + 1) / (a ^ 2 + x * (1 - x) * (a ^ 2 - 1) ^ 2) := by
    field_simp [ha.ne', ha2.ne', hd3.ne', hd4.ne']
  rw [hrhs, ← mul_add, div_add_div _ _ hd1.ne' hd2.ne', mul_div_assoc',
    div_eq_div_iff (mul_ne_zero hd1.ne' hd2.ne') hd3.ne']
  ring

/-- Symmetry $P_\xi(1 - x) = P_\xi(x)$ of `thetaLogisticProfile` on $[0, 1]$. -/
theorem thetaLogisticProfile_symm {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    thetaLogisticProfile (1 - x) = thetaLogisticProfile x := by
  have hx' : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩
  rw [thetaLogisticProfile_eq_stieltjesProfile hx', thetaLogisticProfile_eq_stieltjesProfile hx]
  congr 1
  ring

private noncomputable def stieltjesMomentDom (n : ℕ) (v : ℝ) : ℝ :=
  stieltjesRate v ^ n * stieltjesDensity v

private lemma stieltjesRate_nonneg (v : ℝ) : 0 ≤ stieltjesRate v := by
  rw [stieltjesRate_apply]
  positivity

private lemma stieltjesRate_pos {v : ℝ} (hv : 0 < v) : 0 < stieltjesRate v := by
  rw [stieltjesRate_apply]
  have hsinh : 0 < Real.sinh (v / 2) := by
    rw [Real.sinh_eq]
    have hexp : Real.exp (-(v / 2)) < Real.exp (v / 2) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  positivity

private lemma stieltjesDensity_pos (v : ℝ) : 0 < stieltjesDensity v := by
  rw [stieltjesDensity_apply]
  have h1 := thetaLogKernel_pos v
  have h2 := Real.cosh_pos (v / 2)
  positivity

private lemma continuous_stieltjesRate : Continuous stieltjesRate := by
  rw [stieltjesRate_def]
  exact continuous_const.mul ((Real.continuous_sinh.comp (continuous_id.div_const 2)).pow 2)

private lemma continuous_stieltjesDensity : Continuous stieltjesDensity := by
  rw [stieltjesDensity_def]
  exact (continuous_const.mul continuous_thetaLogKernel).mul
    (Real.continuous_cosh.comp (continuous_id.div_const 2))

private lemma integrableOn_stieltjesMomentDom (n : ℕ) :
    IntegrableOn (stieltjesMomentDom n) (Ioi (0 : ℝ)) := by
  have hcont : Continuous (stieltjesMomentDom n) :=
    (continuous_stieltjesRate.pow n).mul continuous_stieltjesDensity
  have hdom : IntegrableOn
      (fun v : ℝ ↦ 2 * (Real.exp (((n : ℝ) + 1 / 2) * |v|) * thetaLogKernel v)) (Ioi 0) :=
    ((integrable_exp_mul_abs_thetaLogKernel ((n : ℝ) + 1 / 2)).const_mul 2).integrableOn
  refine hdom.mono' (hcont.continuousOn.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_)
  have hm_nonneg : 0 ≤ stieltjesMomentDom n v :=
    mul_nonneg (pow_nonneg (stieltjesRate_nonneg v) n) (stieltjesDensity_pos v).le
  rw [Real.norm_of_nonneg hm_nonneg, stieltjesMomentDom, stieltjesRate_apply,
    stieltjesDensity_apply, abs_of_pos hv]
  have hrate_le : 4 * Real.sinh (v / 2) ^ 2 ≤ Real.exp v := by
    rw [Real.sinh_eq]
    have hpos1 : 0 < Real.exp (-(v / 2)) := Real.exp_pos _
    have hle1 : Real.exp (-(v / 2)) ≤ Real.exp (v / 2) := by gcongr; linarith
    have hsq : 4 * ((Real.exp (v / 2) - Real.exp (-(v / 2))) / 2) ^ 2 =
        (Real.exp (v / 2) - Real.exp (-(v / 2))) ^ 2 := by ring
    have hexp2 : Real.exp (v / 2) ^ 2 = Real.exp v := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hsq, ← hexp2]
    nlinarith
  have hcosh_le : Real.cosh (v / 2) ≤ Real.exp (v / 2) := by
    rw [Real.cosh_eq]
    have hle1 : Real.exp (-(v / 2)) ≤ Real.exp (v / 2) := by gcongr; linarith
    linarith
  have hexp_pow : Real.exp v ^ n * Real.exp (v / 2) = Real.exp (((n : ℝ) + 1 / 2) * v) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hphi_nn : 0 ≤ 2 * thetaLogKernel v := by
    have := thetaLogKernel_pos v
    positivity
  have hcosh_nn : 0 ≤ Real.cosh (v / 2) := (Real.cosh_pos (v / 2)).le
  calc (4 * Real.sinh (v / 2) ^ 2) ^ n * (2 * thetaLogKernel v * Real.cosh (v / 2))
      ≤ Real.exp v ^ n * (2 * thetaLogKernel v * Real.exp (v / 2)) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hrate_le n)
          (mul_le_mul_of_nonneg_left hcosh_le hphi_nn)
          (mul_nonneg hphi_nn hcosh_nn) (by positivity)
    _ = 2 * ((Real.exp v ^ n * Real.exp (v / 2)) * thetaLogKernel v) := by ring
    _ = 2 * (Real.exp (((n : ℝ) + 1 / 2) * v) * thetaLogKernel v) := by rw [hexp_pow]

private noncomputable def stieltjesKernel (n : ℕ) (p v : ℝ) : ℝ :=
  stieltjesMomentDom n v / (1 + p * stieltjesRate v) ^ (n + 1)

private lemma stieltjesKernel_pos (n : ℕ) {p v : ℝ} (hp : 0 ≤ p) (hv : 0 < v) :
    0 < stieltjesKernel n p v := by
  have hm : 0 < stieltjesMomentDom n v :=
    mul_pos (pow_pos (stieltjesRate_pos hv) n) (stieltjesDensity_pos v)
  have hden : 0 < 1 + p * stieltjesRate v := by
    have := mul_nonneg hp (stieltjesRate_nonneg v)
    linarith
  exact div_pos hm (pow_pos hden (n + 1))

private lemma stieltjesKernel_le_dom (n : ℕ) {p v : ℝ} (hp : 0 ≤ p) :
    stieltjesKernel n p v ≤ stieltjesMomentDom n v := by
  have hm : 0 ≤ stieltjesMomentDom n v :=
    mul_nonneg (pow_nonneg (stieltjesRate_nonneg v) n) (stieltjesDensity_pos v).le
  have hden1 : 1 ≤ 1 + p * stieltjesRate v :=
    le_add_of_nonneg_right (mul_nonneg hp (stieltjesRate_nonneg v))
  have hpow : 1 ≤ (1 + p * stieltjesRate v) ^ (n + 1) := one_le_pow₀ hden1
  exact div_le_self hm hpow

private lemma integrableOn_stieltjesKernel (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    IntegrableOn (stieltjesKernel n p) (Ioi (0 : ℝ)) := by
  have hcont : Continuous (stieltjesKernel n p) :=
    ((continuous_stieltjesRate.pow n).mul continuous_stieltjesDensity).div
      ((continuous_const.add (continuous_const.mul continuous_stieltjesRate)).pow (n + 1))
      fun v ↦ by
        have hden : 0 < 1 + p * stieltjesRate v :=
          add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hp (stieltjesRate_nonneg v))
        exact (pow_pos hden (n + 1)).ne'
  refine (integrableOn_stieltjesMomentDom n).mono'
    (hcont.continuousOn.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_)
  rw [Real.norm_of_nonneg (stieltjesKernel_pos n hp hv).le]
  exact stieltjesKernel_le_dom n hp

private lemma setIntegral_stieltjesKernel_pos (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 < ∫ v in Ioi (0 : ℝ), stieltjesKernel n p v := by
  have hint := integrableOn_stieltjesKernel n hp
  have hnonneg : ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ stieltjesKernel n p v :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ (stieltjesKernel_pos n hp hv).le
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
  have hsupp : Function.support (stieltjesKernel n p) ∩ Ioi (0 : ℝ) = Ioi (0 : ℝ) :=
    inter_eq_right.mpr fun v hv ↦ (stieltjesKernel_pos n hp hv).ne'
  rw [hsupp, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- Strict positivity $G(p) > 0$ of `stieltjesProfile` for all $p \ge 0$. -/
theorem stieltjesProfile_pos {p : ℝ} (hp : 0 ≤ p) : 0 < stieltjesProfile p := by
  have h0 : stieltjesProfile p = ∫ v in Ioi (0 : ℝ), stieltjesKernel 0 p v := by
    rw [stieltjesProfile_apply]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    simp [stieltjesKernel, stieltjesMomentDom]
  rw [h0]
  exact setIntegral_stieltjesKernel_pos 0 hp

/-- Strict positivity $P_\xi(x) > 0$ of `thetaLogisticProfile` throughout $[0, 1]$. -/
theorem thetaLogisticProfile_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < thetaLogisticProfile x := by
  rw [thetaLogisticProfile_eq_stieltjesProfile hx]
  exact stieltjesProfile_pos (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))

/-- `stieltjesProfile` is a Stieltjes function (`TauCeti.IsStieltjesFunction`). -/
theorem isStieltjesFunction_stieltjesProfile :
    TauCeti.IsStieltjesFunction stieltjesProfile := by
  let φ : ℝ → ℝ≥0 := fun v ↦ Real.toNNReal (stieltjesRate v)⁻¹
  have hφ_meas : Measurable φ :=
    (by fun_prop : Continuous Real.toNNReal).measurable.comp
      continuous_stieltjesRate.measurable.inv
  let ν : Measure ℝ :=
    (volume.restrict (Ioi (0 : ℝ))).withDensity
      fun v ↦ ENNReal.ofReal (stieltjesDensity v / stieltjesRate v)
  let μ : Measure ℝ≥0 := ν.map φ
  have hw_meas : Measurable (fun v : ℝ ↦ stieltjesDensity v / stieltjesRate v) :=
    continuous_stieltjesDensity.measurable.div continuous_stieltjesRate.measurable
  have hw_nn : ∀ v : ℝ, 0 ≤ stieltjesDensity v / stieltjesRate v :=
    fun v ↦ div_nonneg (stieltjesDensity_pos v).le (stieltjesRate_nonneg v)
  have hrep_int : ∀ t : ℝ, 0 < t →
      ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ = stieltjesProfile t := fun t ht ↦ by
    have hg_cont : Continuous (fun x : ℝ≥0 ↦ (t + (x : ℝ))⁻¹) :=
      (continuous_const.add NNReal.continuous_coe).inv₀
        fun x ↦ (add_pos_of_pos_of_nonneg ht x.coe_nonneg).ne'
    rw [integral_map hφ_meas.aemeasurable hg_cont.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ ENNReal.ofReal_lt_top),
      stieltjesProfile_apply]
    refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
    have hr_pos : 0 < stieltjesRate v := stieltjesRate_pos hv
    rw [ENNReal.toReal_ofReal (hw_nn v), smul_eq_mul]
    dsimp only [φ]
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hr_pos.le)]
    have hden1 : t + (stieltjesRate v)⁻¹ ≠ 0 := by positivity
    have hden2 : 1 + t * stieltjesRate v ≠ 0 := by positivity
    field_simp [hr_pos.ne', hden1, hden2]
    ring
  rw [TauCeti.isStieltjesFunction_iff]
  refine ⟨0, 0, μ, TauCeti.representsStieltjes_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [Measure.map_apply hφ_meas (measurableSet_singleton 0)]
    have hempty : φ ⁻¹' {(0 : ℝ≥0)} ∩ Ioi (0 : ℝ) = ∅ := by
      ext v
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Ioi, mem_empty_iff_false,
        iff_false, not_and]
      intro h0 hv
      exact not_le_of_gt (inv_pos.mpr (stieltjesRate_pos hv)) (Real.toNNReal_eq_zero.mp h0)
    have hvol0 : (volume.restrict (Ioi (0 : ℝ))) (φ ⁻¹' {(0 : ℝ≥0)}) = 0 := by
      rw [Measure.restrict_apply' measurableSet_Ioi, hempty, measure_empty]
    exact withDensity_absolutelyContinuous _ _ hvol0
  · have hwt_eq : TauCeti.stieltjesWeight = fun x : ℝ≥0 ↦ ((1 : ℝ) + (x : ℝ))⁻¹ :=
      funext TauCeti.stieltjesWeight_apply
    rw [hwt_eq]
    have hg_cont : Continuous (fun x : ℝ≥0 ↦ ((1 : ℝ) + (x : ℝ))⁻¹) :=
      (continuous_const.add NNReal.continuous_coe).inv₀
        fun x ↦ (add_pos_of_pos_of_nonneg zero_lt_one x.coe_nonneg).ne'
    rw [integrable_map_measure hg_cont.aestronglyMeasurable hφ_meas.aemeasurable,
      integrable_withDensity_iff hw_meas.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integrableOn_stieltjesKernel 0 zero_le_one).congr_fun (fun v (hv : 0 < v) ↦ ?_)
      measurableSet_Ioi
    have hr_pos : 0 < stieltjesRate v := stieltjesRate_pos hv
    rw [ENNReal.toReal_ofReal (hw_nn v)]
    dsimp only [stieltjesKernel, stieltjesMomentDom, Function.comp_apply, φ]
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hr_pos.le), pow_zero, one_mul, zero_add, pow_one]
    have hden1 : (1 : ℝ) + (stieltjesRate v)⁻¹ ≠ 0 := by positivity
    have hden2 : 1 + 1 * stieltjesRate v ≠ 0 := by positivity
    field_simp [hr_pos.ne', hden1, hden2]
    ring
  · intro t ht
    simp [hrep_int t ht]

/-! ### 6. Iterated derivatives under the integral sign and complete monotonicity -/

private noncomputable def stieltjesDerivIntegral (n : ℕ) (p : ℝ) : ℝ :=
  (-1 : ℝ) ^ n * (n.factorial : ℝ) * ∫ v in Ioi (0 : ℝ), stieltjesKernel n p v

private lemma stieltjesDerivIntegral_zero :
    stieltjesDerivIntegral 0 = stieltjesProfile := by
  ext p
  rw [stieltjesDerivIntegral, stieltjesProfile_apply]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  simp [stieltjesKernel, stieltjesMomentDom]

private lemma continuousOn_stieltjesDerivIntegral (n : ℕ) :
    ContinuousOn (stieltjesDerivIntegral n) (Ici (0 : ℝ)) := by
  refine continuousOn_const.mul ?_
  refine MeasureTheory.continuousOn_of_dominated (bound := stieltjesMomentDom n) ?_ ?_
    (integrableOn_stieltjesMomentDom n) ?_
  · intro p hp
    exact (integrableOn_stieltjesKernel n hp).aestronglyMeasurable
  · intro p hp
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_
    rw [Real.norm_of_nonneg (stieltjesKernel_pos n hp hv).le]
    exact stieltjesKernel_le_dom n hp
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun v _ ↦ ?_
    exact continuousOn_const.div
      ((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).pow (n + 1))
      fun p (hp : 0 ≤ p) ↦ by
        have hden : 0 < 1 + p * stieltjesRate v :=
          add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hp (stieltjesRate_nonneg v))
        exact (pow_pos hden (n + 1)).ne'

private lemma hasDerivAt_stieltjesKernel (n : ℕ) {p v : ℝ} (hp : 0 ≤ p) :
    HasDerivAt (fun q : ℝ ↦ stieltjesKernel n q v)
      (-((n + 1 : ℕ) : ℝ) * stieltjesKernel (n + 1) p v) p := by
  have hden : 0 < 1 + p * stieltjesRate v :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hp (stieltjesRate_nonneg v))
  have hd_lin : HasDerivAt (fun q : ℝ ↦ 1 + q * stieltjesRate v) (stieltjesRate v) p := by
    have h1 := ((hasDerivAt_id p).mul_const (stieltjesRate v)).const_add (1 : ℝ)
    simpa only [id_eq, one_mul] using h1
  have hd_pow : HasDerivAt (fun q : ℝ ↦ (1 + q * stieltjesRate v) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * (1 + p * stieltjesRate v) ^ n * stieltjesRate v) p :=
    hd_lin.pow (n + 1)
  have hd_div :=
    (hasDerivAt_const p (stieltjesMomentDom n v)).div hd_pow (pow_pos hden (n + 1)).ne'
  convert hd_div using 1
  · rfl
  · dsimp only [stieltjesKernel, stieltjesMomentDom]
    have hp1 : (1 + p * stieltjesRate v) ^ (n + 1) ≠ 0 := (pow_pos hden (n + 1)).ne'
    have hp2 : (1 + p * stieltjesRate v) ^ (n + 1 + 1) ≠ 0 := (pow_pos hden (n + 2)).ne'
    field_simp [hp1, hp2]
    ring

private lemma hasDerivWithinAt_stieltjesDerivIntegral (n : ℕ) {p₀ : ℝ} (hp₀ : 0 ≤ p₀) :
    HasDerivWithinAt (stieltjesDerivIntegral n)
      (stieltjesDerivIntegral (n + 1) p₀) (Ici (0 : ℝ)) p₀ := by
  suffices hkern : HasDerivWithinAt (fun p : ℝ ↦ ∫ v in Ioi (0 : ℝ), stieltjesKernel n p v)
      (∫ v in Ioi (0 : ℝ), -((n + 1 : ℕ) : ℝ) * stieltjesKernel (n + 1) p₀ v) (Ici 0) p₀ by
    have hmul := hkern.const_mul ((-1 : ℝ) ^ n * (n.factorial : ℝ))
    have hfun : (fun x : ℝ ↦ ((-1 : ℝ) ^ n * (n.factorial : ℝ)) *
        ∫ v in Ioi (0 : ℝ), stieltjesKernel n x v) = stieltjesDerivIntegral n := rfl
    rw [hfun] at hmul
    convert hmul using 1
    rw [stieltjesDerivIntegral, integral_const_mul, Nat.factorial_succ]
    push_cast
    ring
  rw [hasDerivWithinAt_iff_tendsto_slope]
  set l : Filter ℝ := 𝓝[Ici (0 : ℝ) \ {p₀}] p₀
  have hslope_eq :
      slope (fun p : ℝ ↦ ∫ v in Ioi (0 : ℝ), stieltjesKernel n p v) p₀ =ᶠ[l]
        fun p : ℝ ↦ ∫ v in Ioi (0 : ℝ), slope (fun q : ℝ ↦ stieltjesKernel n q v) p₀ p := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    simp only [slope_def_module, smul_eq_mul,
      ← integral_sub (integrableOn_stieltjesKernel n hp.1) (integrableOn_stieltjesKernel n hp₀),
      ← integral_const_mul]
  rw [tendsto_congr' hslope_eq]
  let B : ℝ → ℝ := fun v ↦ ((n + 1 : ℕ) : ℝ) * stieltjesMomentDom (n + 1) v
  have hB_int : IntegrableOn B (Ioi (0 : ℝ)) :=
    (integrableOn_stieltjesMomentDom (n + 1)).const_mul _
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int ?_
  · filter_upwards [self_mem_nhdsWithin] with p hp
    have hd := (integrableOn_stieltjesKernel n hp.1).sub (integrableOn_stieltjesKernel n hp₀)
    exact (hd.const_mul (p - p₀)⁻¹).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with p hp
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_
    have hB_nn : 0 ≤ B v := by
      dsimp only [B]
      have := (stieltjesKernel_pos (n + 1) (le_refl 0) hv).le.trans
        (stieltjesKernel_le_dom (n + 1) (le_refl 0))
      positivity
    have hlip : LipschitzOnWith (Real.nnabs (B v))
        (fun q : ℝ ↦ stieltjesKernel n q v) (Ici 0) := by
      refine (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun q hq ↦ (hasDerivAt_stieltjesKernel n hq).hasDerivWithinAt) fun q hq ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs, abs_of_nonneg hB_nn,
        Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_pos (stieltjesKernel_pos (n + 1) hq hv)]
      exact mul_le_mul_of_nonneg_left (stieltjesKernel_le_dom (n + 1) hq) (Nat.cast_nonneg _)
    have hsub : ‖stieltjesKernel n p v - stieltjesKernel n p₀ v‖ ≤ B v * ‖p - p₀‖ := by
      simpa [Real.coe_nnabs, abs_of_nonneg hB_nn] using hlip.norm_sub_le hp.1 hp₀
    have hp_ne : ‖p - p₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp.2)
    rw [slope_def_module, norm_smul, norm_inv]
    calc ‖p - p₀‖⁻¹ * ‖stieltjesKernel n p v - stieltjesKernel n p₀ v‖
        ≤ ‖p - p₀‖⁻¹ * (B v * ‖p - p₀‖) :=
          mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (norm_nonneg _))
      _ = B v := by field_simp [hp_ne]
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun v _ ↦ ?_
    exact hasDerivWithinAt_iff_tendsto_slope.mp
      (hasDerivAt_stieltjesKernel n hp₀).hasDerivWithinAt

private lemma contDiffOn_stieltjesDerivIntegral (k n : ℕ) :
    ContDiffOn ℝ k (stieltjesDerivIntegral n) (Ici (0 : ℝ)) := by
  induction k generalizing n with
  | zero => exact contDiffOn_zero.mpr (continuousOn_stieltjesDerivIntegral n)
  | succ k ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
      refine ⟨fun p hp ↦ (hasDerivWithinAt_stieltjesDerivIntegral n hp).differentiableWithinAt,
        by simp, ?_⟩
      exact (ih (n + 1)).congr fun p hp ↦
        (hasDerivWithinAt_stieltjesDerivIntegral n hp).derivWithin (uniqueDiffOn_Ici 0 p hp)

/-- Smoothness ($C^\infty$) of `stieltjesProfile` on the closed half-line $[0, \infty)$. -/
theorem contDiffOn_stieltjesProfile :
    ContDiffOn ℝ ∞ stieltjesProfile (Ici (0 : ℝ)) := by
  rw [← stieltjesDerivIntegral_zero, contDiffOn_infty]
  exact fun k ↦ contDiffOn_stieltjesDerivIntegral k 0

private lemma iteratedDerivWithin_stieltjesProfile_eq_aux (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    iteratedDerivWithin n stieltjesProfile (Ici (0 : ℝ)) p = stieltjesDerivIntegral n p := by
  induction n generalizing p with
  | zero => simp [iteratedDerivWithin_zero, stieltjesDerivIntegral_zero]
  | succ n ih =>
      rw [iteratedDerivWithin_succ]
      have heq : EqOn (iteratedDerivWithin n stieltjesProfile (Ici (0 : ℝ)))
          (stieltjesDerivIntegral n) (Ici (0 : ℝ)) := fun q hq ↦ ih hq
      have hd := (hasDerivWithinAt_stieltjesDerivIntegral n hp).congr heq (ih hp)
      exact hd.derivWithin (uniqueDiffOn_Ici 0 p hp)

/-- Exact $n$-th right-derivative formula for `stieltjesProfile` on $[0, \infty)$:
$$(-1)^n G^{(n)}(p) = n! \int_0^\infty
  \frac{\lambda(v)^n \rho(v)}{(1 + p\lambda(v))^{n + 1}}\,\mathrm{d}v.$$ -/
theorem stieltjesProfile_iteratedDerivWithin_eq (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (-1 : ℝ) ^ n * iteratedDerivWithin n stieltjesProfile (Ici (0 : ℝ)) p =
      (n.factorial : ℝ) *
        ∫ v in Ioi (0 : ℝ),
          stieltjesRate v ^ n * stieltjesDensity v / (1 + p * stieltjesRate v) ^ (n + 1) := by
  rw [iteratedDerivWithin_stieltjesProfile_eq_aux n hp, stieltjesDerivIntegral]
  have h1 : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n * (n.factorial : ℝ) *
      ∫ v in Ioi (0 : ℝ), stieltjesKernel n p v) =
      (n.factorial : ℝ) * ∫ v in Ioi (0 : ℝ), stieltjesKernel n p v := by
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    calc ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n * (n.factorial : ℝ) *
            ∫ v in Ioi (0 : ℝ), stieltjesKernel n p v)
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((n.factorial : ℝ) *
            ∫ v in Ioi (0 : ℝ), stieltjesKernel n p v) := by ring
      _ = (n.factorial : ℝ) * ∫ v in Ioi (0 : ℝ), stieltjesKernel n p v := by
          rw [hsign, one_mul]
  rw [h1]
  rfl

/-- Strict positivity $(-1)^n G^{(n)}(p) > 0$ of the alternating iterated derivatives of
`stieltjesProfile` on $[0, \infty)$. -/
theorem stieltjesProfile_complete_monotonicity (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 < (-1 : ℝ) ^ n * iteratedDerivWithin n stieltjesProfile (Ici (0 : ℝ)) p := by
  rw [stieltjesProfile_iteratedDerivWithin_eq n hp]
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (setIntegral_stieltjesKernel_pos n hp)

/-- Exact $n$-th ordinary derivative formula for `stieltjesProfile` on $(0, \infty)$. -/
theorem stieltjesProfile_iteratedDeriv_eq (n : ℕ) {p : ℝ} (hp : 0 < p) :
    (-1 : ℝ) ^ n * iteratedDeriv n stieltjesProfile p =
      (n.factorial : ℝ) *
        ∫ v in Ioi (0 : ℝ),
          stieltjesRate v ^ n * stieltjesDensity v / (1 + p * stieltjesRate v) ^ (n + 1) := by
  have hcont : ContDiffAt ℝ (n : WithTop ℕ∞) stieltjesProfile p :=
    (contDiffOn_stieltjesProfile.contDiffAt (Ici_mem_nhds hp)).of_le (by exact_mod_cast le_top)
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hcont (mem_Ici.mpr hp.le)]
  exact stieltjesProfile_iteratedDerivWithin_eq n hp.le

/-- Strict positivity $(-1)^n G^{(n)}(p) > 0$ for ordinary derivatives on $(0, \infty)$. -/
theorem stieltjesProfile_iteratedDeriv_pos (n : ℕ) {p : ℝ} (hp : 0 < p) :
    0 < (-1 : ℝ) ^ n * iteratedDeriv n stieltjesProfile p := by
  rw [stieltjesProfile_iteratedDeriv_eq n hp]
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
    (setIntegral_stieltjesKernel_pos n hp.le)

/-- `stieltjesProfile` is completely monotone on $[0, \infty)$ (`TauCeti.IsCompletelyMonotone`). -/
theorem isCompletelyMonotone_stieltjesProfile :
    TauCeti.IsCompletelyMonotone stieltjesProfile :=
  TauCeti.isCompletelyMonotone_iff.mpr
    ⟨contDiffOn_stieltjesProfile,
      fun n _ ht ↦ (stieltjesProfile_complete_monotonicity n ht).le⟩

/-- Combined summary of the analytic, integral, Stieltjes, and complete-monotonicity properties of
`thetaLogisticProfile` and `stieltjesProfile`. -/
theorem thetaLogisticProfile_properties :
    (ContinuousOn thetaLogisticProfile (Icc (0 : ℝ) 1) ∧
      EqOn thetaLogisticProfile thetaLogisticProfileOpen (Ioo (0 : ℝ) 1)) ∧
    ((∀ x ∈ Icc (0 : ℝ) 1, 0 < thetaLogisticProfile x) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, thetaLogisticProfile (1 - x) = thetaLogisticProfile x) ∧
    (∀ s : ℂ, 0 < s.re → s.re < 1 →
      riemannXi s =
        (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
          ∫ x in Ioo (0 : ℝ) 1,
            (thetaLogisticProfile x : ℂ) * (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s)) ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      thetaLogisticProfile x =
        ∫ v : ℝ, thetaLogKernel v * (Real.exp (v / 2) / (x + (1 - x) * Real.exp v))) ∧
    ((∀ x ∈ Icc (0 : ℝ) 1, thetaLogisticProfile x = stieltjesProfile (x * (1 - x))) ∧
      TauCeti.IsStieltjesFunction stieltjesProfile) ∧
    (TauCeti.IsCompletelyMonotone stieltjesProfile ∧
      ∀ (n : ℕ) {p : ℝ}, 0 ≤ p →
        (-1 : ℝ) ^ n * iteratedDerivWithin n stieltjesProfile (Ici (0 : ℝ)) p =
          (n.factorial : ℝ) *
            (∫ v in Ioi (0 : ℝ),
              stieltjesRate v ^ n * stieltjesDensity v / (1 + p * stieltjesRate v) ^ (n + 1)) ∧
        0 < (-1 : ℝ) ^ n * iteratedDerivWithin n stieltjesProfile (Ici (0 : ℝ)) p) :=
  ⟨⟨continuousOn_thetaLogisticProfile, fun _ hx ↦ thetaLogisticProfile_eq_open hx⟩,
    ⟨fun _ hx ↦ thetaLogisticProfile_pos hx, fun _ hx ↦ thetaLogisticProfile_symm hx⟩,
    fun _ hs0 hs1 ↦ riemannXi_eq_continuum_rv_integral hs0 hs1,
    fun _ hx ↦ thetaLogisticProfile_eq_theta_integral hx,
    ⟨fun _ hx ↦ thetaLogisticProfile_eq_stieltjesProfile hx, isStieltjesFunction_stieltjesProfile⟩,
    ⟨isCompletelyMonotone_stieltjesProfile,
      fun n _ hp ↦ ⟨stieltjesProfile_iteratedDerivWithin_eq n hp,
        stieltjesProfile_complete_monotonicity n hp⟩⟩⟩

end Papers.arxiv_2609_25564
